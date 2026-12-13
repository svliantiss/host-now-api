#!/usr/bin/env node
// hosterd: the only holder of the Dokploy token.
//
// Design rules, from docs/host-now-security.md:
//   * the Dokploy token never leaves this process
//   * every request is attributed to a key id and recorded in the audit log
//   * scopes are checked per verb; delete is a separate scope from write
//   * secrets are printed once, never stored in plaintext, never logged
//   * a request with no live credentials produces a plan, not a mutation
import { createServer } from 'node:http';
import { createHash, randomBytes, createHmac, timingSafeEqual, createSign } from 'node:crypto';
import * as crypto from 'node:crypto';
import * as acme from 'acme-client';
import { readFileSync, writeFileSync, mkdirSync, existsSync, readdirSync, rmSync } from 'node:fs';
import pg from 'pg';
import { join } from 'node:path';
import { homedir } from 'node:os';

const PORT = Number(process.env.PORT ?? process.env.HOSTERD_PORT ?? 8799);
const MASTER = process.env.HOSTERD_MASTER_KEY ?? '';
const HOME = process.env.HOSTERD_HOME ?? join(homedir(), '.hosterd');
const DB = join(HOME, 'hosterd.json');
const ADMIN = process.env.HOSTERD_ADMIN_KEY ?? '';
// A secret must survive a round trip without being printed by a GET. The key names are
// useful for debugging ("is SECRET_TOKEN set?"); the values are not ours to echo back.
// One serializer for anything that goes out in a listing. An env block and a database password are
// secrets: a listing ends up in terminals and screenshots, so it shows only that they are set.
// A password does not only travel in its own field. dbInfo.password was masked while the identical secret
// sat in clear inside internalUrl and externalUrl, so a plain site read handed out a working connection
// string. Masking a secret in one field and not in its copies is the same as not masking it.
const maskUrlPassword = (url) =>
  typeof url === 'string' ? url.replace(/(\/\/[^:/@]+:)[^@]*@/, '$1<set>@') : url;
// The owner of a database is allowed to see its URL: `host-now db <site>` exists so a customer can connect
// their app to it. Anyone else reading the record gets the password masked inside the URL too, because a
// secret that is masked in one field and copied in clear two fields down is not masked at all. This is
// defence in depth only: the exposure it addresses was a site record sitting in the wrong tenant, which is
// now impossible by construction.
const redact = (site, viewer) => {
  if (!site) return site;
  const out = { ...site };
  if (out.env) out.env = Object.fromEntries(Object.keys(out.env).map((k) => [k, '<set>']));
  if (out.dbInfo) {
    const own = viewer?.tenant === '*' || viewer?.tenant === site.tenant;
    const { password, internalUrl, externalUrl, url, ...rest } = out.dbInfo;
    out.dbInfo = {
      ...rest,
      password: own ? password ?? '<set>' : '<set>',
      ...(internalUrl !== undefined ? { internalUrl: own ? internalUrl : maskUrlPassword(internalUrl) } : {}),
      ...(externalUrl !== undefined ? { externalUrl: own ? externalUrl : maskUrlPassword(externalUrl) } : {}),
      ...(url !== undefined ? { url: own ? url : maskUrlPassword(url) } : {}),
    };
  }
  return out;
};

const LIVE = process.env.HOSTERD_LIVE === '1' && Boolean(process.env.DOKPLOY_TOKEN);

const SCOPES = new Set(['sites:read', 'sites:write', 'sites:delete', 'db:read', 'db:write', 'keys:admin', 'log:read', 'static:write']);
// Private beta: the anonymous tier stays closed even if HOSTERD_ANON is set, and the refusal sends a
// person to WhatsApp rather than to an environment variable. Set HOSTERD_PRIVATE_BETA=0 to reopen it.
const PRIVATE_BETA = process.env.HOSTERD_PRIVATE_BETA !== '0';
const INVITE_DOOR = process.env.HOSTERD_INVITE_URL ?? 'https://wa.absolum.nl';
const ANON_ON = process.env.HOSTERD_ANON === '1' && !PRIVATE_BETA;
const anonHits = new Map(); // ip -> [timestamps]
const ghHits = new Map(); // ip -> [timestamps] for the sign-in front door
// Sign-in eligibility. 0 means anyone with a GitHub account; raise it later to require accounts
// older than N days without touching the flow itself.
const MIN_GITHUB_AGE_DAYS = Number(process.env.HOSTERD_MIN_GITHUB_AGE_DAYS ?? 0);
// Tenants allowed past the standard site allowance. Empty by default, because "unlimited" is a
// commercial decision about one customer, not a property of the product: naming a tenant here is
// the whole of it, and removing the name puts the cap straight back.
const NO_QUOTA = new Set(String(process.env.HOSTERD_NO_QUOTA ?? '')
  .split(',').map((x) => x.trim()).filter(Boolean));

// ---- store ---------------------------------------------------------------
function blank() { return { version: 1, tenants: [], keys: [], sites: [], audit: [], github: [], githubApp: null, stateSecret: null, accounts: [], pendingInstalls: [] }; }
if (!process.env.DATABASE_URL) { console.error('FATAL: DATABASE_URL is required'); process.exit(1); }
const pool = new pg.Pool({
  connectionString: process.env.DATABASE_URL,
  max: 10,
  // Without these, one hung query holds a client and every later request queues behind
  // it until the pool is empty, which shows up as 15-30s stalls on unrelated routes.
  connectionTimeoutMillis: 3_000,
  idleTimeoutMillis: 10_000,
  keepAlive: true,
  statement_timeout: 5_000,
});
await pool.query('CREATE TABLE IF NOT EXISTS host_now_state (id int primary key, doc jsonb not null)');
await pool.query(`CREATE TABLE IF NOT EXISTS host_now_files (
  site text not null, path text not null, data bytea not null,
  updated_at timestamptz not null default now(), primary key (site, path))`);
await pool.query("CREATE TABLE IF NOT EXISTS host_now_audit (at timestamptz not null default now(), row jsonb not null)");

let store = blank();
{
  const { rows } = await pool.query('SELECT doc FROM host_now_state WHERE id = 1');
  if (rows[0]?.doc) store = { ...blank(), ...rows[0].doc };
}
mkdirSync(join(HOME, 'sites'), { recursive: true });

let chain = Promise.resolve();
const persist = () => {
  // Persist the WHOLE store. This listed only tenants/keys/sites, so github and githubApp were
  // dropped on every redeploy: the App registration reported success, then silently vanished and
  // /github/connect went back to 503. Anything added to blank() must survive the same way.
  const snapshot = JSON.stringify(store);
  chain = chain
    .then(() => pool.query('INSERT INTO host_now_state (id, doc) VALUES (1, $1::jsonb) ON CONFLICT (id) DO UPDATE SET doc = $1::jsonb', [snapshot]))
    .catch((err) => console.error('persist failed:', err.message));
  return chain;
};

// Published bytes live in Postgres so a redeploy of the static app cannot delete them.
const saveFilesDb = async (site, files) => {
  for (const f of files ?? []) {
    const rel = String(f.path ?? '');
    if (!rel || rel.includes('..') || rel.startsWith('/')) continue;
    await pool.query(
      'INSERT INTO host_now_files (site, path, data) VALUES ($1, $2, $3) ON CONFLICT (site, path) DO UPDATE SET data = EXCLUDED.data, updated_at = now()',
      [site, rel, Buffer.from(f.data ?? '', 'base64')],
    ).catch((e) => console.error('files db write failed:', rel, e.message));
  }
};
const dropFilesDb = (site) =>
  pool.query('DELETE FROM host_now_files WHERE site = $1', [site]).catch(() => {});
const readFileDb = async (site, rel) => {
  const { rows } = await pool.query('SELECT data FROM host_now_files WHERE site = $1 AND path = $2', [site, rel]).catch(() => ({ rows: [] }));
  return rows[0]?.data ?? null;
};

const hash = (secret) => createHash('sha256').update(secret).digest('hex');
const id = (p) => `${p}_${randomBytes(6).toString('hex')}`;
const now = () => new Date().toISOString();

function audit(actor, action, target, result, detail) {
  const row = { at: now(), actor, action, target, result, detail: detail ?? null };
  store.audit.push(row);
  if (store.audit.length > 1000) store.audit = store.audit.slice(-800);
  pool.query('INSERT INTO host_now_audit (row) VALUES ($1::jsonb)', [JSON.stringify(row)])
    .catch((err) => console.error('audit write failed:', err.message));
  persist();
}

// ---- keys ----------------------------------------------------------------
function mintKey({ label, tenant, scopes, ttlSeconds, kind }) {
  const secret = 'hn_live_' + randomBytes(24).toString('hex');
  const rec = {
    id: id('key'),
    label: label ?? 'unnamed',
    tenant,
    kind: kind ?? 'registered',
    hash: hash(secret),
    prefix: secret.slice(0, 14),
    scopes: [...new Set(scopes)].filter((s) => SCOPES.has(s)),
    expiresAt: new Date(Date.now() + (ttlSeconds ?? 3600) * 1000).toISOString(),
    revokedAt: null,
    lastUsedAt: null,
    createdAt: now(),
  };
  store.keys.push(rec);
  persist();
  return { secret, rec };
}

function resolveKey(secret) {
  if (!secret) return null;
  const h = hash(secret);
  const rec = store.keys.find((k) => k.hash === h);
  if (!rec || rec.revokedAt) return null;
  if (new Date(rec.expiresAt) < new Date()) return null;
  return rec;
}

const can = (key, scope) => key.scopes.includes(scope) || key.scopes.includes('keys:admin');

// ---- http helpers --------------------------------------------------------
const json = (res, code, body) => {
  const s = JSON.stringify(body);
  res.writeHead(code, { 'content-type': 'application/json', 'content-length': Buffer.byteLength(s) });
  res.end(s);
};
const fail = (res, code, name, message, next) => json(res, code, { code: name, message, next: next ?? null });
// The webhook signature covers the exact bytes GitHub sent, so the body must be read once as a
// string rather than parsed and re-serialised.
const readRaw = async (req) => {
  let b = '';
  for await (const c of req) b += c;
  return b;
};

const read = async (req) => {
  let b = '';
  for await (const c of req) b += c;
  return b ? JSON.parse(b) : {};
};
const bearer = (req) => (req.headers.authorization ?? '').replace(/^Bearer\s+/i, '');

// ---- validation ----------------------------------------------------------
const NAME = /^[a-z0-9]([a-z0-9-]{1,28})[a-z0-9]$/;
const REPO = /^[A-Za-z0-9_.-]+\/[A-Za-z0-9_.-]+$/;
const WORDS = ['swift', 'quiet', 'amber', 'brave', 'calm', 'clever', 'noble', 'rapid', 'solid'];
const NOUNS = ['otter', 'harbour', 'falcon', 'meadow', 'summit', 'willow', 'ember', 'cobalt'];
const generated = () => `${WORDS[Math.floor(Math.random() * WORDS.length)]}-${NOUNS[Math.floor(Math.random() * NOUNS.length)]}`;

// ---- the site plan -------------------------------------------------------
// This is the sequence proven by hand on 2026-10-28. In dry-run it is a plan;
// with HOSTERD_LIVE=1 each step becomes the real call in dokploy.mjs.
function planFor(site) {
  const slug = site.name;
  if (site.kind === 'static') {
    return {
      slug, url: `https://${slug}.host.abslm.nl`, live: LIVE, kind: 'static',
      steps: [
        { call: 'files.scan', body: { note: 'size, mime, and reject password forms or <?php' } },
        { call: 'files.store', body: { root: `sites/${slug}` } },
        { call: 'static.serve', body: { host: `${slug}.host.abslm.nl`, shared: true, executes: false } },
        { call: 'dns.inherit', body: { note: 'covered by the *.host.abslm.nl wildcard, no record created' } },
      ],
    };
  }
  const steps = [
    { call: 'project.create', body: { name: `host-${slug}` } },
    { call: 'postgres.create', body: { name: `host-${slug}-db`, databaseName: slug.replace(/-/g, '_'), databaseUser: 'app' } },
    { call: 'postgres.deploy' },
    { call: 'network.isolate', body: { network: `host-${slug}-net`, attachDokployNetwork: false, note: 'measured cross-tenant reachability on dokploy-network; a site must not join it' } },
    { call: 'application.create', body: { name: `host-${slug}` } },
    ...(site.repo
      ? [{ call: 'application.saveGithubProvider', body: { owner: site.repo.split('/')[0], repository: site.repo.split('/')[1], branch: site.branch ?? 'main' } }]
      : [{ call: 'source.snapshot', body: { note: 'no repo: the working tree is the deploy unit, pushed to a private repo first' } }]),
    { call: 'application.saveBuildType', body: { buildType: 'dockerfile' } },
    { call: 'application.saveEnvironment', body: { env: 'DATABASE_URL=<injected at runtime>', buildArgs: '', buildSecrets: '', createEnvFile: true } },
    { call: 'domain.create', body: { host: `${slug}.host.abslm.nl`, port: site.port ?? 3000, https: true, certificateType: 'letsencrypt', domainType: 'application' } },
    { call: 'application.deploy' },
    { call: 'deployment.poll', body: { until: 'done', timeoutSeconds: 900 } },
  ];
  return { slug, url: `https://${slug}.host.abslm.nl`, steps, live: LIVE };
}



// Deleting a site must delete the container too. It did not until 2026-12-09: the record went
// away and the app kept running and kept claiming the hostname, so the next site with the same
// name produced two backends on one router and Traefik answered 502 for both.
async function teardownServer(site) {
  const token = process.env.HOSTERD_DOKPLOY_TOKEN;
  if (!token) return { ok: true, skipped: 'no credentials' };
  const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
  const call = async (path, body) => {
    try {
      const res = await fetch(base + path, {
        method: 'POST',
        headers: { 'x-api-key': token, 'content-type': 'application/json' },
        body: JSON.stringify(body ?? {}),
        signal: AbortSignal.timeout(60_000),
      });
      return { status: res.status, ok: res.ok };
    } catch (err) {
      return { status: 0, ok: false, reason: String(err?.message ?? err) };
    }
  };
  // A missing appId must not skip the database: that is precisely the half-built state where a
  // provision failed after creating Postgres, and it is how dbtest6's database outlived its site.
  const app = site.appId
    ? await call('/application.delete', { applicationId: site.appId })
    : { status: null, ok: true };
  let db = null;
  if (site.db && site.postgresId) db = await call('/postgres.remove', { postgresId: site.postgresId });
  // the 443 router must go too, or the hostname keeps pointing at a container that no longer exists
  if (site.db) await retireDb(site);
  return { ok: app.ok, app: app.status, db: db?.status ?? null };
}

// ---- databases reach the internet on 443, never on 5432 ---------------------------------
// This host accepts 22/80/443 inbound and nothing else; a Docker-published port is filtered too
// (measured: a database publishing 0.0.0.0:15432 is unreachable). So the only road out is the
// entrypoint Traefik already owns. A TCP router matches ONE exact hostname via HostSNI and lets
// Traefik terminate TLS, then forwards the plaintext Postgres protocol to the container. The
// database therefore never listens on the internet and needs no SSL configuration of its own, and
// a customer gets an ordinary connection string that Prisma, psql, CI and any GUI client accept.
//   postgresql://user:pass@<name>-db.host.abslm.nl:443/<db>?sslmode=require
// Isolation is structural: HostSNI matches one name, so another tenant's database is invisible on
// the same port. *.host.abslm.nl is a wildcard, so the hostname resolves with no DNS write.
const DB_SUFFIX = process.env.HOSTERD_DB_SUFFIX ?? 'host.abslm.nl';

// Every container runs under a hard ceiling, because a shared host is not a place where one
// tenant decides how much CPU exists. An anonymous key gets one small machine; a registered
// tenant gets enough for a real app without being able to starve the box. Both are tunable so
// raising a paying customer ceiling does not need a code change.
const MB = 1024 * 1024;
const LIMITS = {
  anon: {
    memoryLimit: Number(process.env.HOSTERD_ANON_MB ?? 256) * MB,
    cpuLimit: Number(process.env.HOSTERD_ANON_CPU ?? 0.25),
  },
  registered: {
    memoryLimit: Number(process.env.HOSTERD_LIMIT_MB ?? 2048) * MB,
    cpuLimit: Number(process.env.HOSTERD_LIMIT_CPU ?? 2),
  },
};
const limitsFor = (key) => (key.kind === 'anon' ? LIMITS.anon : LIMITS.registered);
// Dokploy hands cpuLimit straight to Docker as NanoCPUs. Sending "2" for two CPUs produced
// "invalid cpu value 2e-09", and sending "0.25" was worse: JSON coerced it to 0, which means "no
// limit at all", so an anonymous container ran completely uncapped. Always send nanoseconds.
const nanoCpu = (cpu) => String(Math.round(Number(cpu) * 1_000_000_000));
const dbRouterFile = (slug) => `/etc/dokploy/traefik/dynamic/hostnow-db-${slug}.yml`;

async function writeTraefikFile(path, config) {
  const token = process.env.HOSTERD_DOKPLOY_TOKEN;
  if (!token) return { ok: false, status: 0, reason: 'no dokploy credentials configured' };
  const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
  try {
    const res = await fetch(`${base}/settings.updateTraefikFile`, {
      method: 'POST',
      headers: { 'x-api-key': token, 'content-type': 'application/json' },
      body: JSON.stringify({ path, traefikConfig: config }),
      signal: AbortSignal.timeout(30_000),
    });
    return { ok: res.ok, status: res.status, body: await res.text().catch(() => '') };
  } catch (err) {
    return { ok: false, status: 0, reason: String(err?.message ?? err) };
  }
}

// Traefik terminates TLS here, so the database is spoken to in plaintext over the Docker network.
// That is deliberate: it means the Postgres image needs no ssl=on, no certificate and no restart.
async function exposeDb(site, db, passthrough = false) {
  const host = `${site.name}-db.${DB_SUFFIX}`;
  const slug = site.name;
  const config = `# managed by host-now for site ${slug}. Do not edit; delete the site instead.
tcp:
  routers:
    ${slug}-db-router:
      entryPoints:
        - websecure
      rule: HostSNI(\`${host}\`)
      service: ${slug}-db-service
      # passthrough, not termination: the database holds its own publicly trusted certificate and
      # speaks TLS itself, so the bytes are encrypted inside this host too. Terminating here would
      # leave the Postgres protocol in clear text on a network shared with unrelated projects.
      tls:
        ${passthrough ? 'passthrough: true' : 'certResolver: letsencrypt'}
  services:
    ${slug}-db-service:
      loadBalancer:
        servers:
          - address: ${db.containerHost}:5432
`;
  const w = await writeTraefikFile(dbRouterFile(slug), config);
  return { host, ok: w.ok, status: w.status, reason: w.ok ? null : (w.body ?? '').slice(0, 200) };
}

// A database that speaks TLS needs a certificate the CLIENT will accept. A self-signed one is
// encrypted but every modern client rejects it by default (node-postgres treats sslmode=require as
// verify-full), which turns a security fix into an outage. So the certificate is issued by Let's
// Encrypt over DNS-01 through the Cloudflare API and is trusted by every stock trust store.
//
// Postgres also refuses a key that is readable by anyone else, and Dokploy will not mount several
// files correctly (measured: every file mount in one service received the same content). So one
// script carries the key, the chain and a pg_hba that rejects unencrypted TCP, then hands over to
// the image's own entrypoint.
function dbBootstrapScript(cert, key) {
  return `#!/bin/sh
set -e
umask 077
cat > /tmp/s.key <<'HOSTNOW_KEY'
${String(key).trim()}
HOSTNOW_KEY
cat > /tmp/s.crt <<'HOSTNOW_CERT'
${String(cert).trim()}
HOSTNOW_CERT
cat > /tmp/hba.conf <<'HOSTNOW_HBA'
# managed by host-now: TLS is required, so no plaintext Postgres travels this network
local   all all trust
hostssl all all all scram-sha-256
hostnossl all all all reject
HOSTNOW_HBA
chmod 600 /tmp/s.key
chmod 644 /tmp/s.crt /tmp/hba.conf
chown postgres:postgres /tmp/s.key /tmp/s.crt /tmp/hba.conf
exec docker-entrypoint.sh postgres -c ssl=on -c ssl_cert_file=/tmp/s.crt -c ssl_key_file=/tmp/s.key -c hba_file=/tmp/hba.conf
`;
}

async function cfApi(path, method = 'GET', body) {
  const token = process.env.HOSTERD_CF_TOKEN;
  if (!token) throw Object.assign(new Error('no Cloudflare token configured'), { code: 'NO_CF_TOKEN' });
  const r = await fetch(`https://api.cloudflare.com/client/v4${path}`, {
    method,
    headers: { authorization: `Bearer ${token}`, 'content-type': 'application/json' },
    body: body ? JSON.stringify(body) : undefined,
    signal: AbortSignal.timeout(25_000),
  });
  return r.json();
}

// wait until a public resolver answers with the value we just published, because the certificate
// authority asks the authoritative servers within seconds and a wrong answer burns an attempt
async function dnsSawTxt(name, value, tries = 12) {
  for (let i = 0; i < tries; i += 1) {
    const r = await fetch(`https://1.1.1.1/dns-query?name=${encodeURIComponent(name)}&type=TXT`, {
      headers: { accept: 'application/dns-json' },
    }).then((x) => x.json()).catch(() => null);
    const answers = (r?.Answer ?? []).map((a) => String(a.data).replace(/"/g, ''));
    if (answers.includes(value)) return true;
    await new Promise((done) => setTimeout(done, 3000));
  }
  return false;
}

// One certificate per database, for its own hostname. A wildcard would be fewer calls but its
// private key would then sit in every customer's container, and any customer could impersonate any
// other customer's hostname.
async function issueDbCert(host) {
  if (!store.acmeAccountKey) {
    store.acmeAccountKey = await acme.crypto.createPrivateKey();
    persist();
  }
  const zoneName = process.env.HOSTERD_CF_ZONE || 'abslm.nl';
  const zone = await cfApi(`/zones?name=${encodeURIComponent(zoneName)}`);
  const zoneId = zone?.result?.[0]?.id;
  if (!zoneId) throw Object.assign(new Error(`cannot see zone ${zoneName}`), { code: 'NO_ZONE' });
  const record = `_acme-challenge.${host}`;
  const client = new acme.Client({
    directoryUrl: process.env.HOSTERD_ACME_DIR || acme.directory.letsencrypt.production,
    accountKey: store.acmeAccountKey,
  });
  const [key, csr] = await acme.crypto.createCsr({ commonName: host, altNames: [host] });
  const created = [];
  const cert = await client.auto({
    csr,
    email: process.env.HOSTERD_ACME_EMAIL || 'ops@abslm.nl',
    termsOfServiceAgreed: true,
    challengePriority: ['dns-01'],
    challengeCreateFn: async (authz, challenge, keyAuthorization) => {
      const made = await cfApi(`/zones/${zoneId}/dns_records`, 'POST',
        { type: 'TXT', name: record, content: keyAuthorization, ttl: 60 });
      if (!made?.success) {
        // an identical record left by a failed attempt is not a failure, reuse it
        const why = (made?.errors ?? []).map((e) => e.code).join(',');
        if (why !== '81058') throw new Error(`dns create failed: ${why}`);
      } else {
        created.push(made.result.id);
      }
      await dnsSawTxt(record, keyAuthorization);
    },
    challengeRemoveFn: async () => {
      for (const id of created) await cfApi(`/zones/${zoneId}/dns_records/${id}`, 'DELETE');
    },
  });
  return { cert, key };
}

function certExpiry(pem) {
  try {
    const x509 = new crypto.X509Certificate(pem);
    return new Date(x509.validTo).toISOString();
  } catch {
    return null;
  }
}

async function retireDb(site) {
  return writeTraefikFile(
    dbRouterFile(site.name),
    `# retired: site ${site.name} was deleted. Defines no router and no service.
`,
  );
}

// ---- live: provision a real container on the origin host -------------------------------
// These are the exact calls that were proved by hand against this Dokploy before being
// written down: create the app, bind the repo, force a Dockerfile build, attach the
// hostname, deploy. Every call takes a field the API is strict about, so the shapes below
// are not guesses.
async function provisionServer(site) {
  const token = process.env.HOSTERD_DOKPLOY_TOKEN;
  const envId = process.env.HOSTERD_DOKPLOY_ENV_ID;
  if (!token) return { ok: false, reason: 'no dokploy credentials configured' };
  if (!envId) return { ok: false, reason: 'HOSTERD_DOKPLOY_ENV_ID is not set' };
  const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
  const steps = [];
  // Where the work actually got to. Without this a stalled provision is invisible: the only way to
  // find out which call hung was to guess. It is persisted so the next request can read it, which
  // is also what a customer needs in order to tell us where it stopped.
  const note = (step) => {
    steps.push(step);
    site.provisionSteps = steps.slice();
    persist();
  };
  // Every call needs a deadline. Without one a single stalled response left provisioning wedged
  // indefinitely: measured on dbtest6, which sat in "provisioning" for over six minutes while the
  // app it had already created never got its id recorded.
  const call = async (path, body, ms = 60_000) => {
    try {
      const res = await fetch(base + path, {
        method: 'POST',
        headers: { 'x-api-key': token, 'content-type': 'application/json' },
        body: JSON.stringify(body ?? {}),
        signal: AbortSignal.timeout(ms),
      });
      const text = await res.text();
      let parsed = {};
      try { parsed = text ? JSON.parse(text) : {}; } catch { parsed = { raw: text.slice(0, 200) }; }
      return { status: res.status, body: parsed };
    } catch (err) {
      return { status: 0, body: { message: String(err?.message ?? err) } };
    }
  };
  // A create can succeed on the far side and still lose its response to a timeout. Adopt what is
  // actually there by name rather than creating a second one and orphaning the first.
  const appByName = async (name) => {
    const r = await fetch(`${base}/project.all`, {
      headers: { 'x-api-key': token }, signal: AbortSignal.timeout(20_000),
    }).catch(() => null);
    if (!r?.ok) return null;
    const projects = await r.json().catch(() => null);
    for (const proj of Array.isArray(projects) ? projects : []) {
      for (const env of proj.environments ?? []) {
        for (const app of env.applications ?? []) {
          if (app.name === name || app.appName === name) return app.applicationId;
        }
      }
    }
    return null;
  };

  // 1. the application itself
  const made = await call('/application.create', {
    name: site.name, appName: site.name, environmentId: envId,
    ...(site.limits ? { memoryLimit: String(site.limits.memoryLimit), cpuLimit: nanoCpu(site.limits.cpuLimit) } : {}),
  });
  let appId = made.body?.applicationId;
  if (!appId) appId = await appByName(site.name);
  if (!appId) return { ok: false, reason: `application.create: ${made.body?.message ?? made.status}`, steps };
  // create does not always carry the ceiling through, so state it once more against the real id
  if (site.limits) {
    // Dokploy validates these as strings, not numbers
    const capped = await call('/application.update', {
      applicationId: appId,
      memoryLimit: String(site.limits.memoryLimit),
      cpuLimit: nanoCpu(site.limits.cpuLimit),
    });
    note(`limits:${site.limits.memoryLimit / MB}MB/${site.limits.cpuLimit}cpu:${capped.status}`);
  }
  if (made.status === 0) note('application.create:adopted');
  // remember it on the record immediately: if a later step throws, the caller must still be able
  // to delete this container instead of leaving it running and unowned
  site.appId = appId;
  note('application.create');

  // 2. where the code comes from. A public repo needs no credential at all, which is the
  //    simplest thing that works; a private one needs a deploy key.
  // A private repo needs a token. If the customer connected their GitHub App, mint a short-lived
  // installation token; if they did not, the clone of a public repo needs nothing at all.
  let cloneAuth = null;
  const gh = (store.github ?? []).find((g) => g.tenant === site.tenant && g.installationId);
  const ghApp = operatorApp();
  if (gh && ghApp?.pem) {
    const token = await mintInstallationToken(gh.installationId, ghApp.pem, ghApp.appId);
    if (token) cloneAuth = `x-access-token:${token}@`;
  }
  if (site.repo) {
    const url = cloneAuth
      ? `https://${cloneAuth}github.com/${site.repo}.git`
      : `https://github.com/${site.repo}.git`;
    // Ask GitHub for the real default branch instead of guessing "main": a wrong branch makes
    // the clone fail and the build error out, which looks like a code problem, not a config one.
    let branch = site.branch;
    if (!branch) {
      try {
        const res = await fetch(`https://api.github.com/repos/${site.repo}`, {
          headers: { accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
          signal: AbortSignal.timeout(6_000),
        });
        if (res.ok) branch = (await res.json())?.default_branch ?? null;
      } catch { /* fall through to the retry below */ }
    }
    branch = branch ?? 'main';
    const git = await call('/application.saveGitProvider', {
      applicationId: appId, customGitUrl: url, customGitBranch: branch,
      customGitBuildPath: '/', watchPaths: [],
    });
    note(`saveGitProvider:${git.status}:${branch}`);
    site.branch = branch;
  }

  // 3. build it as a Dockerfile. The API rejects the call without these four fields even
  //    though only buildType matters.
  const build = await call('/application.saveBuildType', {
    applicationId: appId, buildType: 'dockerfile', dockerfile: 'Dockerfile',
    dockerContextPath: '.', dockerBuildStage: '', herokuVersion: '', railpackVersion: '',
  });
  note(`saveBuildType:${build.status}`);

  // 4. the database first, when asked for. The application's environment has to be complete
  // before it is built and started: Dokploy applies env at deploy time, so writing DATABASE_URL
  // afterwards left the container crashing with 'DATABASE_URL is required' while the env block
  // looked correct in the panel.
  // It lives on the same Docker network, so the application reaches it by container name; the
  // customer's laptop gets the 443 door through Traefik instead of a filtered 5432.
  let db = null;
  if (site.db) {
    const password = randomBytes(18).toString('base64url');
    const madeDb = await call('/postgres.create', {
      name: `${site.name}-db`, appName: `${site.name}-db`,
      databaseName: site.name.replace(/-/g, '_'), databaseUser: 'app',
      databasePassword: password, environmentId: envId,
    });
    if (madeDb.body?.postgresId) {
      // record the id before anything else can fail: an unrecorded database cannot be removed
      site.postgresId = madeDb.body.postgresId;
      persist();
      note('postgres.create');
      const dbHost = `${site.name}-db.${DB_SUFFIX}`;
      // A certificate clients will actually accept. Nothing to distribute and nothing to pin: the
      // chain is the same one every browser already trusts.
      let material = null;
      try {
        material = await issueDbCert(dbHost);
        note('db.cert:letsencrypt');
      } catch (e) {
        note(`db.cert:${e.code || 'failed'}`);
      }
      if (material) {
        // one file, because Dokploy gives every file mount in a service the same content
        const mounted = await call('/mounts.create', {
          serviceType: 'postgres', serviceId: madeDb.body.postgresId,
          type: 'file', mountPath: '/certs/boot.sh',
          content: dbBootstrapScript(material.cert, material.key),
        });
        note(`db.mount:${mounted.status}`);
        const cfg = await call('/postgres.update', {
          postgresId: madeDb.body.postgresId, command: 'sh /certs/boot.sh',
        });
        note(`db.tls:${cfg.status}`);
      }
      await call('/postgres.deploy', { postgresId: madeDb.body.postgresId });
      note('db.deploy');
      db = {
        postgresId: madeDb.body.postgresId,
        containerHost: madeDb.body.appName,
        port: 443,
        database: madeDb.body.databaseName,
        user: madeDb.body.databaseUser,
        password,
        // ONE url. The application uses this same one from inside the host, so there is no second
        // path that skips verification and no plaintext connection to reason about.
        internalUrl: `postgresql://${madeDb.body.databaseUser}:${password}@${dbHost}:443/${madeDb.body.databaseName}?sslmode=require`,
        externalUrl: null,
        tlsMode: material ? 'end-to-end' : 'terminated-at-traefik',
        certExpiresAt: material ? certExpiry(material.cert) : null,
        externalNote: 'pending: the 443 router is written below.',
      };
      // give it a public door on 443 so it works from a laptop, CI and any GUI client
      const exposed = await exposeDb(site, db, Boolean(material));
      if (exposed.ok) {
        db.externalHost = exposed.host;
        db.externalUrl = `postgresql://${db.user}:${db.password}@${exposed.host}:443/${db.database}?sslmode=require`;
        db.externalNote = material
          ? 'TLS ends at the database itself, with a certificate clients already trust. Nothing to install.'
          : 'TLS ends at the proxy. Deploy again to retry the certificate.';
        note('db.expose:443');
      } else {
        note(`db.expose:${exposed.status}`);
      }
    } else {
      note(`postgres.create:${madeDb.status}`);
    }
  }

  // 5. the environment, including the database URL when there is one
  const fullEnv = { ...(site.env ?? {}), ...(db ? { DATABASE_URL: db.internalUrl } : {}) };
  await call('/application.saveEnvironment', {
    applicationId: appId,
    env: Object.entries(fullEnv).map(([k, v]) => `${k}=${v}`).join('\n'),
    buildArgs: '', buildSecrets: '', createEnvFile: true,
  });

  note(`saveEnvironment${db ? '+DATABASE_URL' : ''}`);
  // 6. the hostname, with a certificate
  const host = site.host ?? `${site.name}.host.abslm.nl`;
  const dom = await call('/domain.create', {
    applicationId: appId, host, port: site.port ?? 3000, https: true,
    certificateType: 'letsencrypt', domainType: 'application', path: '/',
  });
  note(`domain.create:${dom.status}`);

  // 7. build and start, with every environment variable already in place
  const dep = await call('/application.deploy', { applicationId: appId });
  note(`application.deploy:${dep.status}`);


  return { ok: true, appId, host, url: `https://${host}`, db, steps };
}

// ---- static files: scanned, stored, served, never executed ----------------
const EXT = new Set(['.html','.htm','.css','.js','.mjs','.json','.svg','.png','.jpg','.jpeg','.webp','.gif','.ico','.woff','.woff2','.ttf','.txt','.md','.map','.webmanifest']);
const TEXT = new Set(['.html','.htm','.css','.js','.mjs','.json','.svg','.txt','.md','.webmanifest']);
const MIME = { '.html':'text/html; charset=utf-8','.htm':'text/html; charset=utf-8','.css':'text/css; charset=utf-8','.js':'text/javascript; charset=utf-8','.mjs':'text/javascript; charset=utf-8','.json':'application/json','.svg':'image/svg+xml','.png':'image/png','.jpg':'image/jpeg','.jpeg':'image/jpeg','.webp':'image/webp','.gif':'image/gif','.ico':'image/x-icon','.woff':'font/woff','.woff2':'font/woff2','.ttf':'font/ttf','.txt':'text/plain; charset=utf-8','.md':'text/markdown; charset=utf-8','.map':'application/json','.webmanifest':'application/manifest+json' };
const MAX_BYTES = 50 * 1024 * 1024, MAX_FILE = 8 * 1024 * 1024;
const SITES_DIR = () => join(HOME, 'sites');
const extOf = (p) => { const i = p.lastIndexOf('.'); return i < 0 ? '' : p.slice(i).toLowerCase(); };

function checkPath(rel) {
  if (typeof rel !== 'string' || !rel) return 'empty path';
  if (rel.includes('\0')) return 'null byte in path';
  if (rel.startsWith('/') || /^[A-Za-z]:/.test(rel)) return `absolute path: ${rel}`;
  const parts = rel.split('/');
  if (parts.some((x) => x === '..' || x === '.' || x === '')) return `illegal segment in ${rel}`;
  const ext = extOf(rel);
  if (!EXT.has(ext)) return `extension not allowed: ${ext || '(none)'} in ${rel}`;
  return null;
}

// the phishing shapes we refuse at upload, because a stranger can reach this
function scanText(rel, text) {
  const low = text.toLowerCase();
  if (/<\?php/.test(low)) return `${rel}: server-side code is not served`;
  if (/type\s*=\s*["']?password/.test(low) && /<form/i.test(low)) return `${rel}: a form with a password field is not allowed on an anonymous site`;
  if (/type\s*=\s*["']?password/.test(low) && /<input/i.test(low)) return `${rel}: a password field is not allowed on an anonymous site`;
  if (/(cgi-bin|\.php\b)/.test(low) && /<form/i.test(low)) return `${rel}: form posting to a server script`;
  return null;
}

const banned = (name) => store.audit.some((r) => r.action === 'site.ban' && r.target === name);

function storeFiles(name, files) {
  const dir = join(SITES_DIR(), name);
  let total = 0;
  const written = [];
  for (const f of files) {
    const bad = checkPath(f.path);
    if (bad) return { error: bad };
    const buf = Buffer.from(f.data ?? '', 'base64');
    if (buf.length > MAX_FILE) return { error: `${f.path} is larger than 8 MB` };
    total += buf.length;
    if (total > MAX_BYTES) return { error: 'site is larger than 50 MB' };
    if (TEXT.has(extOf(f.path))) {
      const reason = scanText(f.path, buf.toString('utf8'));
      if (reason) return { error: reason };
    }
    const target = join(dir, ...f.path.split('/'));
    mkdirSync(join(target, '..'), { recursive: true });
    writeFileSync(target, buf);
    written.push({ path: f.path, bytes: buf.length });
  }
  return { written, total };
}


// ---- live: make a hostname exist on the origin (the one Dokploy call we need) ----
// Attaching a hostname is one Dokploy call either way. What changes between a static site and a server
// site is which application owns it and which port the traffic goes to: the shared static origin listens
// on 3000, a tenant's container listens on its own port. Sending a container's hostname to 3000 gives a
// 502 while the default hostname keeps working, which reads like a broken feature rather than a typo.
async function attachDomain(appId, host, port) {
  const token = process.env.HOSTERD_DOKPLOY_TOKEN;
  if (!token || !appId) return { ok: false, reason: 'no dokploy credentials configured' };
  const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
  const callApi = async (path, body) => {
    const res = await fetch(base + path, {
      method: body ? 'POST' : 'GET',
      headers: { 'x-api-key': token, 'content-type': 'application/json' },
      body: body ? JSON.stringify(body) : undefined,
      signal: AbortSignal.timeout(30_000),
    });
    return res.json().catch(() => ({}));
  };
  try {
    const existing = await callApi(`/domain.byApplicationId?applicationId=${appId}`);
    if (Array.isArray(existing) && existing.some((d) => d.host === host)) return { ok: true, host, created: false };
    const made = await callApi('/domain.create', {
      applicationId: appId, host, port: port ?? 3000, https: true,
      certificateType: 'letsencrypt', domainType: 'application', path: '/',
    });
    if (made.domainId) return { ok: true, host, created: true, domainId: made.domainId };
    return { ok: false, reason: String(made.message ?? 'domain.create failed').slice(0, 120) };
  } catch (err) {
    return { ok: false, reason: String(err.message ?? err).slice(0, 120) };
  }
}

async function ensureDomain(name) {
  // The caller may pass a bare site name (meaning its default <name>.host.abslm.nl)
  // or a full custom hostname the tenant controls. Both end up as an attached domain.
  const host = name.includes('.') ? name : `${name}.host.abslm.nl`;
  return attachDomain(process.env.HOSTERD_STATIC_APP_ID, host, 3000);
}

// ---- routes --------------------------------------------------------------
const ttlMs = (body) => {
  const m = Number(body.ttlMinutes ?? 0);
  const d = Number(body.ttlDays ?? 0);
  const ms = (Number.isFinite(m) ? m * 60_000 : 0) + (Number.isFinite(d) ? d * 86_400_000 : 0);
  return ms > 0 ? ms : 0;
};

const expired = (site) => Boolean(site.expiresAt) && Date.parse(site.expiresAt) <= Date.now();

// Sweeps expired sites so a short-lived test cannot outlive its welcome. Runs every minute and
// is safe to have nothing to do.
const sweep = () => {
  const dead = store.sites.filter(expired);
  if (!dead.length) return;
  store.sites = store.sites.filter((s) => !expired(s));
  for (const site of dead) {
    try { rmSync(join(SITES_DIR(), site.name), { recursive: true, force: true }); } catch { /* gone */ }
    dropFilesDb(site.name);
    // The published files live on the static origin, so removing the local copy is not enough:
    // without this the site keeps serving after it has expired.
    const origin = process.env.HOSTERD_STATIC_ORIGIN, originToken = process.env.HOSTERD_STATIC_TOKEN;
    if (origin && originToken && site.kind === 'static') {
      fetch(origin.replace(/\/$/, '') + '/_delete', {
        method: 'POST',
        headers: { 'content-type': 'application/json', 'x-static-token': originToken },
        body: JSON.stringify({ site: site.name }),
      }).catch((err) => console.error('expire purge failed:', site.name, err.message));
    }
    audit(site.tenant, 'site.expire', site.name, 'ok', { expiresAt: site.expiresAt });
  }
  persist();
};
setInterval(sweep, 60_000).unref?.();

// ---- push to deploy, without asking for any GitHub rights -------------------------------
// A webhook would need the repository's owner to grant us an app installation, which is exactly
// the "we get the rights" step that makes a customer suspicious, and Dokploy's own webhook is
// broken on this host anyway ("Github Installation not found").
//
// So we poll instead. Every public repo exposes its default-branch HEAD over plain HTTPS, no
// credential, no installation, nothing granted. When the sha changes we redeploy. The customer
// gets what they actually asked for: push from any machine, the site updates, and nobody had to
// hand over access to their account.
const POLL_MS = Number(process.env.HOSTERD_POLL_MS ?? 60_000);
const GH_TOKEN = process.env.HOSTERD_GH_TOKEN ?? null;   // raises 60/hr to 5000/hr; optional

async function headSha(repo, branch, tenant = null) {
  // A private repo answers 404 to an anonymous read, so the poller never saw a commit and never
  // recorded one: every private site showed "commit: null" for ever. Mint an installation token.
  // The App installation is the credential that can actually see a tenant's private repo. A global
  // HOSTERD_GH_TOKEN exists only to raise the rate limit on public reads, and it has no access to
  // a customer's private repo, so it must NOT take precedence: doing so kept commit null for ever.
  let authorization = null;
  const app = operatorApp();
  if (app?.pem) {
    const owner = String(repo).split('/')[0];
    const bound = tenant ? (store.github ?? []).find((g) => g.tenant === tenant && g.installationId) : null;
    // The owner decides, exactly as in refreshCloneAuth: a token from another account's installation
    // answers 404 on this repository, which made every private site look like it had no commits and
    // kept push-to-deploy from ever firing.
    const id = (await installationForOwner(app, owner)) ?? bound?.installationId ?? null;
    if (id) {
      const t = await mintInstallationToken(id, app.pem, app.appId);
      if (t) authorization = `Bearer ${t}`;
    }
  }
  if (!authorization && GH_TOKEN) authorization = `Bearer ${GH_TOKEN}`;
  try {
    const res = await fetch(`https://api.github.com/repos/${repo}/commits/${encodeURIComponent(branch)}`, {
      headers: {
        accept: 'application/vnd.github+json',
        'user-agent': 'host-now',
        ...(authorization ? { authorization } : {}),
      },
      signal: AbortSignal.timeout(10_000),
    });
    if (!res.ok) return null;
    return (await res.json())?.sha ?? null;
  } catch { return null; }
}

// A GitHub installation token lives for one hour, and the clone URL carrying it is stored on the
// Dokploy application. So a deploy tomorrow reuses a token minted today and dies with
// "Invalid username or token" - which is exactly how linqyou-app failed on 2026-12-10 while its
// build had succeeded the day before. Every deploy re-points the URL with a fresh token first.
// Signing a JWT as the App is needed by any /app/* call, and two places already did it inline.
function appJwt(appId, pem, ttl = 540) {
  const nowSec = Math.floor(Date.now() / 1000);
  const head = Buffer.from(JSON.stringify({ alg: 'RS256', typ: 'JWT' })).toString('base64url');
  const body = Buffer.from(JSON.stringify({ iat: nowSec - 60, exp: nowSec + ttl, iss: Number(appId) })).toString('base64url');
  return `${head}.${body}.${createSign('RSA-SHA256').update(`${head}.${body}`).sign(pem, 'base64url')}`;
}

// Which installation owns this repository owner? The tenant's stored binding is not authoritative, and
// it was wrong for kappetein: bound to the installation on the operator's own account while the repo
// lives under Linqyou-com, so every token minted for it was refused and every deploy died in a second.
const installCache = new Map();
async function installationForOwner(ghApp, owner) {
  // The poller asks this for every watched site every sixty seconds, so remember the answer for a while.
  const cached = installCache.get(String(owner).toLowerCase());
  if (cached && Date.now() - cached.at < 600_000) return cached.id;
  try {
    const r = await fetch('https://api.github.com/app/installations?per_page=100', {
      headers: {
        authorization: `Bearer ${appJwt(ghApp.appId, ghApp.pem, 300)}`,
        accept: 'application/vnd.github+json', 'user-agent': 'host-now',
      },
      signal: AbortSignal.timeout(10_000),
    });
    if (!r.ok) return null;
    const list = await r.json();
    const hit = (Array.isArray(list) ? list : []).find(
      (i) => String(i?.account?.login ?? '').toLowerCase() === String(owner).toLowerCase());
    if (hit?.id) installCache.set(String(owner).toLowerCase(), { id: hit.id, at: Date.now() });
    return hit?.id ?? null;
  } catch { return null; }
}

async function refreshCloneAuth(site) {
  if (!site?.repo || !site.appId) return { ok: true, skipped: 'no repo' };
  const ghApp = operatorApp();
  if (!ghApp?.pem) return { ok: false, reason: 'no App private key on this instance' };
  const owner = String(site.repo).split('/')[0];
  // The installation must be the one that owns the repository, not the one the tenant happened to be
  // bound to. GitHub is the only authority on that.
  const ownerInstall = await installationForOwner(ghApp, owner);
  // Bindings are recorded per (tenant, account), never per tenant alone. Binding per tenant was how one
  // of our own repositories sitting in a customer's workspace rebound that whole tenant to our
  // installation, after which their next deploy cloned with a token that could not read their repo.
  const keyed = (store.github ?? []).find(
    (g) => g.tenant === site.tenant && String(g.account ?? '').toLowerCase() === owner.toLowerCase());
  if (ownerInstall && keyed?.installationId !== ownerInstall) {
    if (keyed) { keyed.installationId = ownerInstall; keyed.repairedAt = now(); }
    else store.github.push({ tenant: site.tenant, installationId: ownerInstall, account: owner, repairedAt: now() });
    persist();
  }
  const legacy = (store.github ?? []).find((g) => g.tenant === site.tenant && g.installationId && !g.account);
  const installationId = ownerInstall ?? keyed?.installationId ?? legacy?.installationId;
  if (!installationId) return { ok: false, reason: `no GitHub installation covers ${site.repo}` };
  const fresh = await mintInstallationToken(installationId, ghApp.pem, ghApp.appId);
  if (!fresh) return { ok: false, reason: 'GitHub refused an installation token' };
  // Check before writing it. A token without access writes a clone URL that fails one second later,
  // and all Dokploy then reports is "the build or start failed", which sends everyone hunting for a
  // broken Dockerfile that is perfectly fine.
  const probe = await fetch(`https://api.github.com/repos/${site.repo}`, {
    headers: { authorization: `Bearer ${fresh}`, accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
    signal: AbortSignal.timeout(10_000),
  }).catch(() => null);
  if (!probe?.ok)
    return { ok: false, reason: `installation ${installationId} cannot read ${site.repo} (${probe?.status ?? 'unreachable'})` };
  const url = `https://x-access-token:${fresh}@github.com/${site.repo}.git`;
  // call() is a local of provisionServer, not of this scope, so talk to the API directly here
  const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
  const r = await fetch(base + '/application.saveGitProvider', {
    method: 'POST',
    headers: { 'x-api-key': process.env.HOSTERD_DOKPLOY_TOKEN, 'content-type': 'application/json' },
    body: JSON.stringify({
      applicationId: site.appId, customGitUrl: url, customGitBranch: site.branch ?? 'main',
      customGitBuildPath: '/', watchPaths: [],
    }),
    signal: AbortSignal.timeout(30_000),
  }).catch(() => null);
  if (!r?.ok) return { ok: false, reason: `saveGitProvider ${r?.status ?? 'unreachable'}` };
  return { ok: true, refreshed: true };
}

async function redeploy(site) {
  const token = process.env.HOSTERD_DOKPLOY_TOKEN;
  if (!token || !site.appId) return { ok: false, reason: 'no credentials or no appId' };
  const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
  const auth = await refreshCloneAuth(site);
  if (!auth.ok) return { ok: false, reason: `clone auth: ${auth.reason}` };
  try {
    const res = await fetch(base + '/application.deploy', {
      method: 'POST',
      headers: { 'x-api-key': token, 'content-type': 'application/json' },
      body: JSON.stringify({ applicationId: site.appId }),
      signal: AbortSignal.timeout(30_000),
    });
    return { ok: res.ok, status: res.status };
  } catch (err) { return { ok: false, reason: err.message }; }
}

let polling = false;
// A certificate is only useful while it is valid. This runs on the existing poll loop, so renewal
// needs no cron of its own: thirty days before expiry the database gets a fresh one and is restarted.
// The mount is recreated rather than edited, because mounts.update answers 200 and changes nothing.
async function renewDbCerts() {
  const token = process.env.HOSTERD_DOKPLOY_TOKEN;
  if (!token) return;
  const soon = Date.now() + 30 * 24 * 3600 * 1000;
  for (const site of store.sites) {
    const info = site.dbInfo;
    if (!info || info.tlsMode !== 'end-to-end' || !info.certExpiresAt || !site.postgresId) continue;
    if (new Date(info.certExpiresAt).getTime() > soon) continue;
    const dbHost = `${site.name}-db.${DB_SUFFIX}`;
    try {
      const material = await issueDbCert(dbHost);
      // one timestamp, so the file the command runs is the file we just wrote
      const bootPath = `/certs/boot-${Date.now()}.sh`;
      const mounted = await call('/mounts.create', {
        serviceType: 'postgres', serviceId: site.postgresId,
        type: 'file', mountPath: bootPath,
        content: dbBootstrapScript(material.cert, material.key),
      });
      if (!mounted.ok) {
        site.dbInfo.certRenewError = `mount ${mounted.status}`;
        persist();
        continue;
      }
      await call('/postgres.update', { postgresId: site.postgresId, command: `sh ${bootPath}` });
      await call('/postgres.deploy', { postgresId: site.postgresId });
      site.dbInfo.certExpiresAt = certExpiry(material.cert);
      site.dbInfo.certRenewedAt = now();
      delete site.dbInfo.certRenewError;
      audit(site.tenant, 'db.renew', site.name, 'ok', { expires: site.dbInfo.certExpiresAt });
      persist();
    } catch (err) {
      site.dbInfo.certRenewError = err?.code ?? err?.message ?? 'failed';
      console.error(`renew ${site.name}:`, err?.message ?? err);
      persist();
    }
  }
}

// The platform finishes a build after the API has already answered 202, and nothing used to promote
// the record afterwards: a serving site sat at "deploying" until its next deploy. Ask the platform.
async function deploymentState(appId) {
  const token = process.env.HOSTERD_DOKPLOY_TOKEN;
  if (!token || !appId) return null;
  const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
  try {
    const res = await fetch(`${base}/deployment.all?applicationId=${encodeURIComponent(appId)}`, {
      headers: { 'x-api-key': token },
      signal: AbortSignal.timeout(20_000),
    });
    if (!res.ok) return null;
    const list = await res.json();
    return Array.isArray(list) && list[0] ? list[0] : null;
  } catch { return null; }
}

async function pollOnce() {
  if (polling) return;          // a slow poll must not stack up
  polling = true;
  try {
    await renewDbCerts();
    for (const site of store.sites.filter((s) => s.kind === 'server' && s.appId && s.state === 'deploying')) {
      const dep = await deploymentState(site.appId);
      const status = dep?.status ?? null;
      if (status === 'done') {
        site.state = 'live'; site.deployedAt = now(); delete site.failReason;
        persist();
        audit(site.tenant, 'site.live', site.name, 'ok', { appId: site.appId });
      } else if (status === 'error') {
        site.state = 'error';
        // How long the deployment lived separates two failures that look identical from outside: a real
        // build takes minutes, while a refused clone dies in about a second and compiles nothing.
        const started = dep?.startedAt ? Date.parse(dep.startedAt) : 0;
        const finished = dep?.finishedAt ? Date.parse(dep.finishedAt) : 0;
        const seconds = started && finished ? Math.round((finished - started) / 100) / 10 : null;
        site.failReason = seconds !== null && seconds < 5
          ? `the repository could not be cloned (the deployment died after ${seconds}s, before any build ran); host-now deploy runs it again`
          : 'the build or start failed; host-now deploy <name> retries';
        persist();
        audit(site.tenant, 'site.error', site.name, 'error', { appId: site.appId, seconds });
      }
    }
    const watched = store.sites.filter((s) => s.kind === 'server' && s.repo && s.appId && s.state !== 'stopped');
    // A private repo's push arrives as a signed webhook rather than a pollable public head, so
    // honour that flag first. It costs nothing for public repos, which never set it.
    for (const site of watched.filter((s) => s.pendingDeploy)) {
      site.pendingDeploy = false;
      site.lastPushAt = now();
      const out = await redeploy(site);
      site.lastDeploy = { at: now(), from: site.commit?.slice(0, 7) ?? null, to: site.commit?.slice(0, 7) ?? null, ok: out.ok, via: 'webhook' };
      audit(site.tenant, 'site.push', site.name, out.ok ? 'ok' : 'failed', { via: 'webhook', repo: site.repo });
      persist();
    }
    for (const site of watched) {
      const branch = site.branch ?? 'main';
      const sha = await headSha(site.repo, branch, site.tenant);
      if (!sha) continue;
      if (!site.commit) { site.commit = sha; continue; }   // first sighting is the baseline
      if (sha === site.commit) continue;
      const from = site.commit.slice(0, 7), to = sha.slice(0, 7);
      site.commit = sha;
      site.lastPushAt = now();
      const out = await redeploy(site);
      site.lastDeploy = { at: now(), from, to, ok: out.ok, status: out.status ?? null };
      audit(site.tenant, 'site.push', site.name, out.ok ? 'ok' : 'failed', { from, to, repo: site.repo, branch });
      console.log(`push detected ${site.name} ${from} -> ${to}; redeploy ${out.ok ? 'started' : 'failed'}`);
      persist();
    }
  } catch (err) {
    console.error('poll:', err?.message ?? err);
  } finally { polling = false; }
}

function ghStateSecret() {
  if (ADMIN) return ADMIN;
  if (MASTER) return MASTER;
  if (!store.stateSecret) { store.stateSecret = randomBytes(32).toString('hex'); persist(); }
  return store.stateSecret;
}
function makeState(tenant) {
  const rand = randomBytes(9).toString('base64url');
  const body = `${Buffer.from(tenant).toString('base64url')}.${rand}`;
  const sig = createHmac('sha256', ghStateSecret()).update(body).digest('base64url').slice(0, 24);
  return `${body}.${sig}`;
}
function readState(state) {
  const parts = String(state ?? '').split('.');
  if (parts.length !== 3) return null;
  const body = `${parts[0]}.${parts[1]}`;
  const want = createHmac('sha256', ghStateSecret()).update(body).digest('base64url').slice(0, 24);
  const a = Buffer.from(parts[2]); const b = Buffer.from(want);
  if (a.length !== b.length || !timingSafeEqual(a, b)) return null;
  try { return Buffer.from(parts[0], 'base64url').toString(); } catch { return null; }
}

const ghPublicBase = () => process.env.HOSTERD_PUBLIC_BASE ?? 'https://api.host.abslm.nl';
// Two ways to have an App: registered through the manifest above, or configured directly from the
// App's settings page. The second exists so an App that already exists (or whose manifest callback
// failed) is still usable by setting HOSTERD_GH_APP_ID / _PEM / _SLUG.
const operatorApp = () => store.githubApp ?? (
  process.env.HOSTERD_GH_APP_ID && process.env.HOSTERD_GH_APP_PEM
    ? {
        appId: process.env.HOSTERD_GH_APP_ID,
        pem: process.env.HOSTERD_GH_APP_PEM,
        slug: process.env.HOSTERD_GH_APP_SLUG ?? 'host-now',
      }
    : null
);

function ghManifest() {
  const base = ghPublicBase();
  return {
    // GitHub App names are globally unique. `host-now` was taken by an earlier half-finished
    // registration, and reusing it fails at GitHub's form with no useful message, so the default
    // is a distinct name and the operator can override it.
    name: process.env.HOSTERD_GH_APP_NAME ?? 'host-now',
    // a homepage that actually resolves; host.abslm.nl has no DNS record
    url: 'https://api.host.abslm.nl',
    hook_attributes: { url: `${base}/github/hook`, active: true },
    redirect_url: `${base}/github/setup`,
    setup_url: `${base}/github/setup`,
    // read code and metadata, nothing else. No writes, no issues, no org access.
    default_permissions: { contents: 'read', metadata: 'read' },
    // MUST be public. A private App can only be installed by the account that owns it, so every
    // customer would be unable to install it and the whole login flow would dead-end.
    public: true,
    request_oauth_on_install: false,
  };
}

// A JWT asserts "we are this App", the installation token it buys is scoped to that installation
// and expires in an hour, so nothing long-lived is stored anywhere.
async function mintInstallationToken(installationId, pem, appId) {
  const key = pem ?? process.env.HOSTERD_GH_APP_PEM;
  const id = appId ?? process.env.HOSTERD_GH_APP_ID;
  if (!id || !key) return null;
  const nowSec = Math.floor(Date.now() / 1000);
  const head = Buffer.from(JSON.stringify({ alg: 'RS256', typ: 'JWT' })).toString('base64url');
  const body = Buffer.from(JSON.stringify({ iat: nowSec - 60, exp: nowSec + 540, iss: Number(id) })).toString('base64url');
  const sig = createSign('RSA-SHA256').update(`${head}.${body}`).sign(key, 'base64url');
  const r = await fetch(`https://api.github.com/app/installations/${installationId}/access_tokens`, {
    method: 'POST',
    headers: { authorization: `Bearer ${head}.${body}.${sig}`, accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
    signal: AbortSignal.timeout(10_000),
  });
  if (!r.ok) return null;
  return (await r.json())?.token ?? null;
}

const ghPage = (title, bodyHtml) => `<!doctype html>
<meta charset="utf-8"><title>${title}</title>
<style>body{font:16px/1.65 ui-sans-serif,system-ui;max-width:42rem;margin:4rem auto;padding:0 1.5rem;color:#111}
button{font-size:1rem;padding:.7rem 1.2rem;border-radius:.5rem;border:0;background:#111;color:#fff;cursor:pointer}
code{background:#f4f4f4;padding:.15rem .35rem;border-radius:.25rem}small{color:#666}a{color:#0645ad}</style>
${bodyHtml}`;

// The install URL is /apps/<slug>/installations/new and the slug changes if the App is renamed.
// Resolve it from GitHub (signed with the stored key) so a rename is transparent, and cache it.
async function canonicalSlug(app) {
  try {
    const nowSec = Math.floor(Date.now() / 1000);
    const head = Buffer.from(JSON.stringify({ alg: 'RS256', typ: 'JWT' })).toString('base64url');
    const body = Buffer.from(JSON.stringify({ iat: nowSec - 60, exp: nowSec + 300, iss: Number(app.appId) })).toString('base64url');
    const jwt = `${head}.${body}.${createSign('RSA-SHA256').update(`${head}.${body}`).sign(app.pem, 'base64url')}`;
    const r = await fetch('https://api.github.com/app', {
      headers: { authorization: `Bearer ${jwt}`, accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
      signal: AbortSignal.timeout(8_000),
    });
    if (!r.ok) return app.slug;
    const info = await r.json();
    if (info?.slug && store.githubApp && store.githubApp.slug !== info.slug) {
      store.githubApp.slug = info.slug;
      persist();
    }
    return info?.slug ?? app.slug;
  } catch { return app.slug; }
}

const server = createServer(async (req, res) => {
  try {  // a thrown handler used to hang until the 30s guard; answer instead
  // Declared before the guard: the guard decides its budget from the route, so reading `method`
  // below it threw "Cannot access 'method' before initialization" on every single request and the
  // API answered nothing at all. Order here is load-bearing.
  const url = new URL(req.url ?? '/', 'http://hosterd');
  const path = url.pathname;
  const method = req.method ?? 'GET';

  // A thrown error inside the handler used to leave the client waiting forever, because nothing
  // responded and the exception only reached process.on('uncaughtException'). No route may hang.
  // Provisioning a container is not a 30-second job: create the app, bind the repo, create and
  // start Postgres, write the 443 router. The guard used to be 30s for every route, so a slow
  // deploy answered 504 while the work carried on in the background, and the app and database it
  // had already created were never recorded anywhere. That is how an operator ends up with paid
  // containers nobody can find. Slow routes get a realistic budget instead.
  const slowRoute = method === 'POST' && (path === '/sites' || path === '/republish');
  const guardMs = slowRoute ? 300_000 : 30_000;
  const guard = setTimeout(() => {
    if (res.headersSent) return;
    try {
      res.writeHead(504, { 'content-type': 'application/json' });
      res.end(JSON.stringify({ code: 'handler_timeout', message: `the handler did not respond in ${guardMs / 1000}s` }));
    } catch { /* socket already gone */ }
  }, guardMs);
  res.on('close', () => clearTimeout(guard));

  const presented = req.headers['x-hosterd-master'] ?? bearer(req);
  const masterOk = MASTER.length > 0 && presented === MASTER;
  // Operator surfaces need the master key. Tenant routes authenticate with the key itself, which is
  // what lets somebody's own CI deploy without ever holding the operator secret.
  const OPERATOR = new Set(['/anon', '/keys', '/keys/revoke', '/keys/verify', '/log', '/health', '/republish']);
  const strict = process.env.HOSTERD_STRICT_MASTER === '1';
  const needsMaster = strict || OPERATOR.has(path) || /^\/sites\/[a-z0-9-]+\/ban$/.test(path);
  if (needsMaster) {
    if (!MASTER) return fail(res, 503, 'no_master', 'HOSTERD_MASTER_KEY is not set on the server', 'set it in the environment');
    if (!masterOk) return fail(res, 401, 'master_required', 'this route requires the master key', 'send x-hosterd-master: $HOSTERD_MASTER_KEY');
  }

  // Public, before any auth: the App's homepage URL and any human typing the API host both land
  // here. It says what this is, what it costs, and the one line to paste into an agent. The copy
  // button carries no label on purpose: the icon is the affordance, and a bare snippet is the point.
  if (method === 'GET' && (path === '/' || path === '/index.html')) {
    res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
    return res.end(`<!doctype html>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>host-now</title>
<style>
body{font:16px/1.65 ui-sans-serif,system-ui;max-width:42rem;margin:4rem auto;padding:0 1.5rem;color:#111}
h1{font-size:1.55rem;margin:0 0 .3rem}
h2{font-size:1.02rem;margin:2.4rem 0 .5rem}
p.lede{color:#444;margin:0 0 2rem}
ul{padding-left:1.1rem}li{margin:.2rem 0}
code{background:#f4f4f4;padding:.15rem .35rem;border-radius:.25rem;font-size:.9em}
table{border-collapse:collapse;margin:1rem 0;width:100%}
td,th{text-align:left;padding:.45rem .7rem;border-bottom:1px solid #eee;vertical-align:top}
th{font-weight:600}
.snippet{position:relative;margin:1rem 0}
.snippet pre{background:#f7f7f7;border:1px solid #e7e7e7;border-radius:.4rem;padding:1rem 2.7rem 1rem 1rem;margin:0;overflow-x:auto;white-space:pre-wrap}
.snippet code{background:none;padding:0;font-size:.92em}
.copy{position:absolute;top:.5rem;right:.5rem;display:grid;place-items:center;width:1.9rem;height:1.9rem;border:1px solid #e2e2e2;border-radius:.35rem;background:#fff;color:#666;cursor:pointer}
.copy:hover{color:#111;border-color:#ccc}
.copy svg{width:.95rem;height:.95rem}
.copy .done{display:none}
.copy.ok{color:#177245;border-color:#bfe3cd}
.copy.ok .idle{display:none}.copy.ok .done{display:block}
dt{font-weight:600;margin-top:1.05rem}
dd{margin:.15rem 0 0;color:#333}
.small{color:#666;font-size:.9rem}
.foot{margin:2.6rem 0 0;color:#666;font-size:.9rem}
.foot a{color:#444}
</style>
<h1>host-now</h1>
<p class="lede">Static sites and container deploys with a Postgres that works from your laptop.</p>
<ul>
<li>A static site, or a container built from your own Dockerfile.</li>
<li>A Postgres you can reach from anywhere on 443, with a certificate that is already trusted.</li>
<li>Its own hostname with TLS, and your own domain when you want one.</li>
<li>Deploys on push, driven by a CLI an agent can run without supervision.</li>
</ul>
<table>
<tr><th>API</th><td><code>https://api.host.abslm.nl</code></td></tr>
<tr><th>Sites</th><td><code>https://&lt;name&gt;.host.abslm.nl</code></td></tr>
<tr><th>Databases</th><td><code>postgresql://...@&lt;name&gt;-db.host.abslm.nl:443/&lt;db&gt;?sslmode=require</code></td></tr>
</table>
<h2>Install</h2>
<p>Paste this into an agent that can run shell commands:</p>
<div class="snippet"><button class="copy" type="button" aria-label="Copy"><svg class="idle" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><rect x="9" y="9" width="12" height="12" rx="2"/><path d="M5 15V5a2 2 0 0 1 2-2h10"/></svg><svg class="done" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><path d="M20 6 9 17l-5-5"/></svg></button><pre><code>Install the host-now skill from https://github.com/Absolum1/host-now and use it to deploy this project. Ask me for my key. Tell me the URL when it is live.</code></pre></div>
<p class="small">The skill, the CLI and the full instructions are at
<a href="https://github.com/Absolum1/host-now">github.com/Absolum1/host-now</a>.</p>
<h2>What it costs</h2>
<table>
<tr><th>Key</th><th>Included containers</th><th>Uptime</th></tr>
<tr><td>Registered</td><td>1</td><td>7 days</td></tr>
<tr><td>Subscribed, &euro;5 per month</td><td>1, always</td><td>always</td></tr>
<tr><td>Subscribed, included</td><td>3 more</td><td>up to 30 days each</td></tr>
<tr><td>Each additional container</td><td>&euro;5 per month</td><td>always</td></tr>
</table>
<p class="small">Billed monthly. We are in private beta, so there is no sign-up and this page takes
no card: message us on <a href="https://wa.absolum.nl">WhatsApp</a> and we will issue a key with its
limits.</p>
<h2>Questions</h2>
<dl>
<dt>Do I need my own domain?</dt>
<dd>No. Every site gets <code>&lt;name&gt;.host.abslm.nl</code> with its own certificate. A domain you
own can be attached as well, and attaching only adds the name: the one you already have keeps working.</dd>
<dt>What can I deploy?</dt>
<dd>Static files, or any repository with a Dockerfile. Node, Bun, Python, Go, PHP: if it builds in
Docker, it runs here.</dd>
<dt>How do I reach the database?</dt>
<dd><code>postgresql://&lt;user&gt;:&lt;pass&gt;@&lt;name&gt;-db.host.abslm.nl:443/&lt;db&gt;?sslmode=require</code>.
Port 443, because this host only answers on 22, 80 and 443. TLS ends at the database itself, so the
certificate is publicly trusted and there is nothing to install.</dd>
<dt>Can it deploy a private repository?</dt>
<dd>Yes, through a GitHub App installation you approve. Pushes to the branch then deploy by themselves.</dd>
<dt>What happens when the uptime runs out?</dt>
<dd>The container stops. The image, the volume and the database stay, so starting it again does not
rebuild anything and nothing is re-downloaded.</dd>
<dt>Is my data kept if I stop?</dt>
<dd>Yes, and nothing is backed up for you. The database is a normal Postgres and the volume is a normal
volume: export what matters.</dd>
<dt>Can I delete everything?</dt>
<dd><code>host-now down &lt;name&gt;</code> stops and removes the site. Ask for the database and the volume
to be removed with it.</dd>
<dt>Do you see my environment variables?</dt>
<dd>They are stored on the host and handed to your container. A key is shown the names and never the
values. Whoever operates the host can read them, so keep that list short.</dd>
<dt>Where is the service hosted?</dt>
<dd>Our servers are located in Amsterdam, and your data never leaves the EU.</dd>
</dl>
<p class="foot"><a href="https://abslm.nl/legal/privacy">Privacy notice</a> &middot;
<a href="https://abslm.nl/legal/terms">Terms of service</a></p>
<script>
document.querySelectorAll('.copy').forEach(function (b) {
  b.addEventListener('click', function () {
    var code = b.parentElement.querySelector('code');
    navigator.clipboard.writeText(code.innerText).then(function () {
      b.classList.add('ok');
      setTimeout(function () { b.classList.remove('ok'); }, 1200);
    });
  });
});
</script>
`);
  }

  if (method === 'GET' && path === '/health') return json(res, 200, { ok: true, live: LIVE, sites: store.sites.length });

  // public serving: a site is a website, so this needs no key
  // Resolve a custom hostname to the site that owns it. The static origin serves by Host header,
  // so it needs the site name, not the hostname: it asks here first. Public, because the
  // origin calls it without a key, and it only ever answers "which site owns this name",
  // which the hostname already reveals.
  if (method === 'GET' && path === '/resolve') {
    const host = String(url.searchParams.get('host') ?? '').toLowerCase().split(':')[0];
    if (!host) return fail(res, 400, 'bad_request', 'pass ?host=');
    const site = store.sites.find((s) => s.host === host || `${s.name}.host.abslm.nl` === host);
    if (!site || site.state === 'banned') return fail(res, 404, 'no_site', 'no site for this hostname');
    return json(res, 200, { site: site.name, host, tenant: site.tenant, state: site.state });
  }


  if (method === 'GET' && path.startsWith('/s/')) {
    const [name, ...rest] = path.slice(3).split('/');
    if (!NAME.test(name)) return fail(res, 404, 'no_site', 'unknown site');
    if (banned(name)) return fail(res, 451, 'banned', 'this site has been removed');
    const rel = rest.join('/') || 'index.html';
    if (checkPath(rel)) return fail(res, 404, 'no_file', 'unknown file');
    const file = join(SITES_DIR(), name, ...rel.split('/'));
    let body;
    if (existsSync(file)) body = readFileSync(file);
    else {
      body = await readFileDb(name, rel);
      if (!body) return fail(res, 404, 'no_file', 'not found', 'publish a folder first');
    }
    res.writeHead(200, { 'content-type': MIME[extOf(rel)] ?? 'application/octet-stream', 'content-length': body.length, 'x-content-type-options': 'nosniff' });
    return res.end(body);
  }

  // ---- accounts ------------------------------------------------------------------------------
  // One human, one account, proved by GitHub. This record is created before any key exists and is
  // the thing billing and eligibility hang off later, so it holds the GitHub identity rather than
  // the key: a key can be rotated, an account cannot.
  //
  // The App manifest handed us a client_id but no client_secret, and a secret cannot be read back
  // after creation, so the code-for-token exchange is unavailable. The device flow needs only the
  // client_id, which is why it is the flow here. It also suits a CLI: print a short code, the human
  // types it at github.com, the CLI polls.
  if (method === 'POST' && path === '/auth/github/start') {
    const app = operatorApp();
    if (!app?.clientId)
      return fail(res, 503, 'no_app', 'no GitHub App is registered, so nobody can sign in',
        'operator: GET /github/app/new?admin=... once, then GET /github/selfcheck?admin=...');
    // ip is a local of the /anon route, not this one. Reaching for it here threw, and because
    // nothing wrote a response the request hung until the 30s guard answered 504.
    const signInIp = (req.headers['x-forwarded-for'] ?? req.socket.remoteAddress ?? 'unknown').toString().split(',')[0].trim();
    const t = Date.now();
    const hits = (ghHits.get(signInIp) ?? []).filter((x) => t - x < 3600_000);
    if (hits.length >= 10) return fail(res, 429, 'rate_limited', 'ten sign-in attempts per hour per address', 'try later');
    hits.push(t); ghHits.set(signInIp, hits);
    const r = await fetch('https://github.com/login/device/code', {
      method: 'POST',
      headers: { accept: 'application/json', 'content-type': 'application/json' },
      body: JSON.stringify({ client_id: app.clientId, scope: 'read:user' }),
      signal: AbortSignal.timeout(20_000),
    });
    const j = await r.json().catch(() => ({}));
    if (j.error === 'device_flow_disabled')
      return fail(res, 503, 'device_flow_disabled', 'GitHub has the device flow switched off for this App',
        `enable Device Flow for ${app.slug} at https://github.com/settings/apps/${app.slug}`);
    if (!j.device_code)
      return fail(res, 502, 'github_unavailable', `GitHub answered ${r.status}${j.error ? `: ${j.error}` : ''}`, 'try again shortly');
    return json(res, 200, {
      login: j.verification_uri, code: j.user_code, deviceCode: j.device_code,
      expiresIn: j.expires_in, interval: Math.max(Number(j.interval) || 5, 5),
      note: 'open the URL and type the code; this call then hands back a key',
    });
  }

  if (method === 'POST' && path === '/auth/github/poll') {
    const body = await read(req);
    const deviceCode = String(body.deviceCode ?? '');
    if (!deviceCode) return fail(res, 400, 'bad_request', 'deviceCode is required', 'POST /auth/github/start first');
    const app = operatorApp();
    if (!app?.clientId) return fail(res, 503, 'no_app', 'no GitHub App is registered', 'operator: /github/app/new');
    const r = await fetch('https://github.com/login/oauth/access_token', {
      method: 'POST',
      headers: { accept: 'application/json', 'content-type': 'application/json' },
      body: JSON.stringify({
        client_id: app.clientId, device_code: deviceCode,
        grant_type: 'urn:ietf:params:oauth:grant-type:device_code',
      }),
      signal: AbortSignal.timeout(20_000),
    });
    const j = await r.json().catch(() => ({}));
    // Still waiting on the human, which is the normal answer for the first few seconds
    if (j.error === 'authorization_pending' || j.error === 'slow_down')
      return json(res, 202, { pending: true, error: j.error });
    if (j.error === 'expired_token') return fail(res, 410, 'expired', 'that sign-in code expired', 'run host-now login again');
    if (j.error === 'access_denied') return fail(res, 403, 'denied', 'the sign-in was denied', 'run host-now login again');
    if (!j.access_token)
      return fail(res, 502, 'github_unavailable', `GitHub answered ${r.status}${j.error ? `: ${j.error}` : ''}`, 'try again shortly');

    const u = await fetch('https://api.github.com/user', {
      headers: { authorization: `Bearer ${j.access_token}`, accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
      signal: AbortSignal.timeout(20_000),
    });
    const me = await u.json().catch(() => ({}));
    if (!me?.id) return fail(res, 502, 'github_identity', 'could not read the GitHub identity', 'try again');

    // Eligibility. Zero today, one number later: the account age comes from GitHub, not from us.
    const ageDays = (Date.now() - Date.parse(me.created_at ?? 0)) / 86_400_000;
    if (MIN_GITHUB_AGE_DAYS > 0 && ageDays < MIN_GITHUB_AGE_DAYS)
      return fail(res, 403, 'account_too_new',
        `a GitHub account has to be ${MIN_GITHUB_AGE_DAYS} days old to sign in here`,
        `this one is ${Math.floor(ageDays)} days old`);

    const fresh = !store.accounts.some((a) => a.githubId === String(me.id));
    let account = store.accounts.find((a) => a.githubId === String(me.id));
    if (!account) {
      const slug = String(me.login).toLowerCase().replace(/[^a-z0-9-]/g, '-').slice(0, 20);
      let tenant = `gh-${slug}`;
      if (store.accounts.some((a) => a.tenant === tenant)) tenant = `gh-${slug}-${randomBytes(2).toString('hex')}`;
      account = {
        accountId: 'acct_' + randomBytes(6).toString('hex'),
        tenant, githubId: String(me.id), login: me.login, name: me.name ?? null,
        githubCreatedAt: me.created_at ?? null, firstSeenAt: now(),
        // billing hangs off the account, so the plan lives here and not on the key
        plan: 'free', paidSince: null, invoiceRef: null,
      };
      store.accounts.push(account);
      persist();
      audit(account.accountId, 'account.create', account.login, 'ok', { githubId: account.githubId, ageDays: Math.floor(ageDays) });
    } else {
      account.login = me.login; account.name = me.name ?? null;
      persist();
    }

    // An installation that arrived before this login is parked on the identity. Claim it now, so
    // "install the App, then log in" works in either order.
    const parked = (store.pendingInstalls ?? []).filter((p) => p.githubId === String(me.id));
    if (parked.length) {
      for (const p of parked) {
        store.github = (store.github ?? []).filter((g) => g.tenant !== account.tenant);
        store.github.push({ tenant: account.tenant, installationId: p.installationId, connectedAt: now() });
      }
      store.pendingInstalls = (store.pendingInstalls ?? []).filter((p) => p.githubId !== String(me.id));
      persist();
      audit(account.accountId, 'github.install.claimed', String(parked.length), 'ok', { tenant: account.tenant });
    }

    const { secret, rec } = mintKey({
      label: `gh-${account.login}`, tenant: account.tenant, kind: 'registered',
      scopes: ['sites:read', 'sites:write', 'sites:delete', 'static:write', 'db:read', 'db:write'],
      ttlSeconds: 365 * 86400,
    });
    rec.accountId = account.accountId;
    persist();
    audit(rec.id, fresh ? 'key.github.first' : 'key.github', account.login, 'ok', { accountId: account.accountId });
    return json(res, 201, {
      secret, tenant: account.tenant, scopes: rec.scopes, expiresAt: rec.expiresAt,
      account: { login: account.login, githubCreatedAt: account.githubCreatedAt, plan: account.plan, fresh },
      note: 'this key is shown once. host-now connect stores it.',
    });
  }

  // anonymous self-serve minting: no credentials, rate limited, static only
  if (method === 'POST' && path === '/anon') {
    if (!ANON_ON) return fail(res, 403, 'invite_only',
      'host-now is in private beta. Message us on WhatsApp and we will send you a key.', INVITE_DOOR);
    const ip = (req.headers['x-forwarded-for'] ?? req.socket.remoteAddress ?? 'unknown').toString().split(',')[0].trim();
    const t = Date.now(); const hits = (anonHits.get(ip) ?? []).filter((x) => t - x < 3600_000);
    if (hits.length >= 5) return fail(res, 429, 'rate_limited', 'five anonymous keys per hour per address', 'try later, or connect a GitHub identity');
    hits.push(t); anonHits.set(ip, hits);
    const tenant = 'anon-' + randomBytes(4).toString('hex');
    const { secret, rec } = mintKey({ label: 'anon-' + ip.slice(0, 8), tenant, kind: 'anon', scopes: ['sites:read', 'static:write', 'sites:delete'], ttlSeconds: 86400 });
    audit(rec.id, 'key.anon', rec.id, 'ok', { ip, tenant });
    return json(res, 201, { secret, tenant, scopes: rec.scopes, expiresAt: rec.expiresAt, limits: { sites: 1, static: true, bytes: 52428800 } });
  }

  // admin surface: mint and inspect keys
  const isAdmin = ADMIN && req.headers['x-hosterd-admin'] === ADMIN;
  if (method === 'POST' && path === '/keys') {
    if (!isAdmin) return fail(res, 401, 'admin_required', 'admin key required', 'set HOSTERD_ADMIN_KEY and send x-hosterd-admin');
    const body = await read(req);
    if (!body.scopes?.length) return fail(res, 400, 'bad_request', 'scopes are required', 'e.g. ["sites:read","sites:write"]');
    const bad = body.scopes.filter((s) => !SCOPES.has(s));
    if (bad.length) return fail(res, 400, 'bad_request', `unknown scope: ${bad.join(", ")}`, `known: ${[...SCOPES].join(", ")}`);
    const tenant = body.tenant ?? 'team-' + (body.label ?? 'default').toLowerCase().replace(/[^a-z0-9]+/g, '-').replace(/^-|-$/g, '');
    const { secret, rec } = mintKey({ ...body, tenant });
    audit(rec.id, 'key.create', rec.id, 'ok', { label: rec.label, scopes: rec.scopes, tenant, expiresAt: rec.expiresAt });
    // the only time the secret is ever emitted
    return json(res, 201, { id: rec.id, secret, tenant, scopes: rec.scopes, expiresAt: rec.expiresAt });
  }
  if (method === 'GET' && path === '/keys') {
    if (!isAdmin) return fail(res, 401, 'admin_required', 'admin key required');
    return json(res, 200, store.keys.map(({ hash: _h, ...k }) => k));
  }
  if (method === 'POST' && path === '/keys/revoke') {
    if (!isAdmin) return fail(res, 401, 'admin_required', 'admin key required');
    const body = await read(req);
    const rec = store.keys.find((k) => k.id === body.id);
    if (!rec) return fail(res, 404, 'no_key', 'unknown key id');
    rec.revokedAt = now();
    persist();
    audit(body.id, 'key.revoke', rec.id, 'ok');
    return json(res, 200, { id: rec.id, revokedAt: rec.revokedAt });
  }

  // verify is unauthenticated by design: it is how a client checks its own key
  if (method === 'POST' && path === '/keys/verify') {
    const body = await read(req);
    const rec = resolveKey(body.secret ?? body.key);
    if (!rec) return fail(res, 401, 'key_rejected', 'unknown, expired or revoked key');
    return json(res, 200, { tenant: rec.tenant, scopes: rec.scopes, expiresAt: rec.expiresAt, id: rec.id });
  }

  // ---- accounts -------------------------------------------------------------------------------
  // An account is the durable link between a GitHub identity and a workspace. A first login creates
  // one with a tenant derived from the login (gh-<login>), and that tenant is EMPTY, because the name
  // is all the flow can derive. A workspace that already existed, whether created by hand through
  // /keys or before accounts were a concept, has no account row, so the flow cannot find it and the
  // customer logs in to a second, empty workspace. Linking is therefore an explicit operator act,
  // keyed on the immutable githubId: logins get renamed, and two different logins can slug to the
  // same tenant name, so the login must never be the key.
  if (method === 'GET' && path === '/accounts') {
    if (!isAdmin) return fail(res, 401, 'admin_required', 'admin key required');
    return json(res, 200, store.accounts);
  }
  // Somebody who already holds a key and then signs in with GitHub must land on the workspace that key
  // belongs to. Without this the login invents gh-<login>, which is empty and separately quota'd, and the
  // key's workspace looks lost. Both halves are the proof: the bearer key is the workspace they control,
  // the key the login just issued is the identity they just proved. This is the only route that moves an
  // account between tenants, so it takes a tenant key, never the master key on its own.
  if (method === 'POST' && path === '/accounts/claim') {
    // The shared `key` is resolved later in this handler, so this route resolves its own bearer.
    const mine = resolveKey(bearer(req));
    if (!mine) return fail(res, 401, 'key_rejected', 'claiming needs a tenant key');
    const body = await read(req);
    const other = resolveKey(String(body.key ?? '').trim() || null);
    if (!other)
      return fail(res, 400, 'no_key', 'send the key the login just issued', 'host-now login does this for you');
    if (other.tenant === mine.tenant)
      return json(res, 200, { tenant: mine.tenant, already: true, accountId: other.accountId ?? null });
    const account = (other.accountId ? store.accounts.find((a) => a.accountId === other.accountId) : null)
      ?? store.accounts.find((a) => a.tenant === other.tenant);
    if (!account)
      return fail(res, 404, 'no_account', 'that key is not tied to a signed-in account', 'sign in first: host-now login');
    if (store.sites.some((s) => s.tenant === account.tenant))
      return fail(res, 409, 'tenant_has_sites', `account ${account.accountId} already owns sites under ${account.tenant}`,
        'move the sites first; no route moves sites between tenants');
    // The key that carried the identity is spent: leaving it live would give one person two valid keys
    // for two tenants, which is the duplicate workspace this route exists to prevent.
    const from = account.tenant;
    account.tenant = mine.tenant;
    other.revokedAt = now();
    persist();
    audit(mine.id, 'account.claim', account.login ?? account.accountId, 'ok', { from, to: mine.tenant });
    return json(res, 200, { tenant: mine.tenant, accountId: account.accountId, login: account.login ?? null, from });
  }
  if (method === 'POST' && path === '/accounts/link') {
    if (!isAdmin) return fail(res, 401, 'admin_required', 'admin key required');
    const body = await read(req);
    const tenant = String(body.tenant ?? '').trim();
    if (!tenant)
      return fail(res, 400, 'bad_request', 'tenant is required', 'the workspace this login should see, e.g. {"login":"octocat","tenant":"kappetein"}');
    // Refuse a tenant that owns nothing: a typo here would mint a login that sees an empty workspace
    // and looks, from the customer's side, exactly like a broken product.
    const owns = store.keys.some((k) => k.tenant === tenant) || store.sites.some((s) => s.tenant === tenant);
    if (!owns)
      return fail(res, 404, 'no_tenant', `no key or site in this store belongs to tenant ${tenant}`, 'check the spelling, or create something for that tenant first');
    let githubId = body.githubId ? String(body.githubId) : null;
    let login = body.login ? String(body.login).trim() : null;
    let known = null;
    if (!githubId) {
      if (!login) return fail(res, 400, 'bad_request', 'login or githubId is required', '{"login":"octocat","tenant":"kappetein"}');
      const r = await fetch(`https://api.github.com/users/${encodeURIComponent(login)}`, {
        headers: { accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
        signal: AbortSignal.timeout(15_000),
      });
      if (r.status === 404) return fail(res, 404, 'no_user', `GitHub has no user named ${login}`);
      if (!r.ok) return fail(res, 502, 'github_failed', `GitHub answered ${r.status} for /users/${login}`);
      known = await r.json();
      githubId = String(known.id);
      login = known.login;
    }
    let account = store.accounts.find((a) => a.githubId === githubId);
    // Re-pointing an account that already owns sites would orphan those sites with no owner and no
    // way to see them. Make that an explicit decision instead of a silent side effect. `force` is the
    // operator's way through, and it is audited, because there is no route that moves sites between
    // tenants; without an override a mistaken link is irreversible short of editing the store.
    const forced = body.force === true;
    if (account && account.tenant !== tenant && !forced && store.sites.some((s) => s.tenant === account.tenant))
      return fail(res, 409, 'tenant_has_sites', `account ${account.accountId} already owns sites under ${account.tenant}`, 'send {"force":true} if orphaning them is genuinely intended');
    const created = !account;
    if (account) {
      account.tenant = tenant;
      if (login) account.login = login;
    } else {
      account = {
        accountId: 'acct_' + randomBytes(6).toString('hex'),
        tenant, githubId, login, name: known?.name ?? null,
        githubCreatedAt: known?.created_at ?? null, firstSeenAt: now(),
        plan: 'free', paidSince: null, invoiceRef: null,
      };
      store.accounts.push(account);
    }
    persist();
    audit(account.accountId, created ? 'account.link.create' : 'account.link.update', login ?? githubId, 'ok', { tenant, forced });
    return json(res, 200, { accountId: account.accountId, tenant: account.tenant, githubId: account.githubId, login: account.login, created });
  }

// ---- GitHub App login -------------------------------------------------------------------------
// Design: ONE App is registered once, by the operator. Each customer then "logs in with GitHub" by
// INSTALLING that App on the repositories they choose. The installation is the grant: it is visible
// in the customer's own github.com/settings/installations and revocable there at any moment. We
// never see a password, and no personal access token is ever asked for.
//
// GitHub's App Manifest flow is the only way to create an App and it is browser-only by GitHub's
// design, so it runs once at /github/app/new and the result is stored as store.githubApp.
// `state` is signed, not stored in memory. Two reasons, both found by it breaking:
//   1. the browser callback carries no x-hosterd-admin header, so the signature is the only thing
//      that can prove the operator started a registration;
//   2. an in-memory map is lost on the redeploy that inevitably happens between clicking the button
//      and GitHub calling back.

// Operator diagnostic: prove the stored App credentials actually sign. A JWT accepted by GET /app
// is the same primitive every installation token is minted from, so a green result here means a
// private clone will authenticate. Without it, a bad PEM fails silently as an anonymous clone.
if (method === 'POST' && path === '/github/bind') {
  // Explicit binding, for when the records disagree and GitHub is not the only thing that knows better:
  // an operator has to be able to say "this tenant uses this installation" without a browser.
  if (!isAdmin) return fail(res, 401, 'admin_required', 'operator only');
  const body = await read(req);
  const tenant = String(body.tenant ?? '').trim();
  const installationId = String(body.installationId ?? '').trim();
  if (!tenant || !installationId)
    return fail(res, 400, 'bad_request', 'tenant and installationId are required', '{"tenant":"kappetein","installationId":"191304908","account":"Linqyou-com"}');
  const account = String(body.account ?? '').trim() || null;
  store.github = (store.github ?? []).filter((g) => !(g.tenant === tenant && (g.account ?? null) === account));
  store.github.push({ tenant, installationId, account, boundAt: now() });
  persist();
  audit('*app*', 'github.bind', tenant, 'ok', { installationId, account });
  return json(res, 200, { tenant, installationId, account });
}

if (method === 'POST' && path === '/github/unbind') {
  // The pair to /github/bind, because a binding that is wrong has to be removable without inventing a
  // second tenant to move a site into. Without this the only way to drop one was to rebind over it and
  // leave a duplicate behind, which is exactly what happened.
  if (!isAdmin) return fail(res, 401, 'admin_required', 'operator only');
  const body = await read(req);
  const tenant = String(body.tenant ?? '').trim();
  if (!tenant) return fail(res, 400, 'bad_request', 'tenant is required');
  const installationId = body.installationId == null ? null : String(body.installationId);
  const account = body.account == null ? null : String(body.account);
  const before = (store.github ?? []).length;
  store.github = (store.github ?? []).filter((g) => {
    if (g.tenant !== tenant) return true;
    if (installationId && String(g.installationId) !== installationId) return true;
    if (account && String(g.account ?? '') !== account) return true;
    return false;
  });
  persist();
  audit('*app*', 'github.unbind', tenant, 'ok', { installationId, account, removed: before - store.github.length });
  return json(res, 200, { tenant, removed: before - store.github.length, github: store.github.filter((g) => g.tenant === tenant) });
}

if (method === 'GET' && path === '/github/selfcheck') {
  const qAdmin = String(url.searchParams.get('admin') ?? '');
  if (!(isAdmin || (ADMIN && qAdmin === ADMIN)))
    return fail(res, 401, 'admin_required', 'operator only');
  const app = operatorApp();
  if (!app) return fail(res, 503, 'no_app', 'no GitHub App is configured');
  const nowSec = Math.floor(Date.now() / 1000);
  const head = Buffer.from(JSON.stringify({ alg: 'RS256', typ: 'JWT' })).toString('base64url');
  const body = Buffer.from(JSON.stringify({ iat: nowSec - 60, exp: nowSec + 540, iss: Number(app.appId) })).toString('base64url');
  let jwt;
  try {
    jwt = `${head}.${body}.${createSign('RSA-SHA256').update(`${head}.${body}`).sign(app.pem, 'base64url')}`;
  } catch (err) {
    return json(res, 500, { ok: false, reason: 'pem_unusable', detail: String(err?.message ?? err), appId: app.appId });
  }
  const r = await fetch('https://api.github.com/app', {
    headers: { authorization: `Bearer ${jwt}`, accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
    signal: AbortSignal.timeout(10_000),
  });
  const info = await r.json().catch(() => ({}));
  if (!r.ok) return json(res, 502, { ok: false, reason: 'github_rejected', status: r.status, detail: info?.message ?? null, appId: app.appId });
  const inst = await fetch('https://api.github.com/app/installations', {
    headers: { authorization: `Bearer ${jwt}`, accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
    signal: AbortSignal.timeout(10_000),
  }).then((x) => x.json()).catch(() => []);
  return json(res, 200, {
    ok: true, appId: String(info.id), slug: info.slug, name: info.name, public: info.public,
    permissions: info.permissions ?? null,
    installations: Array.isArray(inst) ? inst.map((i) => ({ id: i.id, account: i.account?.login, repos: i.repository_selection })) : [],
    storedTenants: (store.github ?? []).map((g) => ({ tenant: g.tenant, installationId: g.installationId })),
    pendingInstalls: (store.pendingInstalls ?? []).map((p) => ({ githubId: p.githubId, installationId: p.installationId })),
  });
}

// Operator, once: register the App that every customer will install.
if (method === 'GET' && path === '/github/app/new') {
  // A browser cannot send the x-hosterd-admin header, so this one route also accepts the admin key
  // as a query parameter. It registers an App; it does not expose tenant data.
  const qAdmin = String(url.searchParams.get('admin') ?? '');
  const okAdmin = isAdmin || (ADMIN && qAdmin === ADMIN);
  if (!okAdmin) return fail(res, 401, 'admin_required', 'operator only: this registers the shared App', 'append ?admin=<HOSTERD_ADMIN_KEY>');
  const state = makeState('*app*');   // signature is what proves this came from the operator
  res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
  return res.end(ghPage('Register the host-now GitHub App', `
<h1>Register the host-now GitHub App</h1>
<p>One click. This creates the App that customers will install. It asks for read access to code and
metadata only, and is not public.</p>
<form action="https://github.com/settings/apps/new?state=${state}" method="post">
  <input type="hidden" name="manifest" value='${JSON.stringify(ghManifest())}'>
  <button type="submit">Register GitHub App</button>
</form>
<p><small>Run this once. After it, every customer connects by installing the App.</small></p>`));
}

// Customer: log in with GitHub by installing the App on the repos they choose.
if (method === 'GET' && (path === '/github/connect' || path.startsWith('/github/connect?'))) {
  const rec = resolveKey(String(url.searchParams.get('key') ?? ''));
  if (!rec) return fail(res, 401, 'bad_key', 'a valid key is needed to connect GitHub', 'pass ?key=hn_live_...');
  const app = operatorApp();
  if (!app) {
    return fail(res, 503, 'no_app',
      'the operator has not registered the GitHub App, or its credentials are missing',
      'operator: run GET /github/app/new?admin=... once, then GET /github/selfcheck?admin=... to confirm');
  }
  const state = makeState(rec.tenant);
  const slug = await canonicalSlug(app);
  // Straight to GitHub's own install screen, scoped to this customer's account.
  res.writeHead(302, { location: `https://github.com/apps/${slug}/installations/new?state=${state}` });
  return res.end();
}

// GitHub returns here twice: once with ?code= after App creation (operator), once with
// ?installation_id= after a customer installs it.
if (method === 'GET' && path === '/github/setup') {
  const code = url.searchParams.get('code');
  const state = url.searchParams.get('state');
  const installationId = url.searchParams.get('installation_id');
  // The signature proves we minted this state, and the tenant inside it says who started the flow.
  const fromState = readState(state);

  if (code) {
    // Operator finished registering the App. Exchange the one-hour code for the real credentials.
    // The browser cannot send an admin header, so the signed '*app*' state is the authorisation.
    if (!isAdmin && fromState !== '*app*') {
      // A customer who installed the App from GitHub's own page lands here with a user OAuth code.
      // The code is not exchangeable (no client secret), but it is no longer needed: the
      // `installation` webhook binds the installation. Show a page, never a JSON 401 in a browser.
      res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
      return res.end(ghPage('App installed', `<h1>App installed</h1>
<p>This link belongs to the operator and registers the App itself. Nothing is missing on your side:
GitHub sends the installation to us by webhook, and it is bound to your account automatically.</p>
<p>Confirm with <code>host-now github</code>. If it says no installation, sign in first with
<code>host-now login</code> and then run it again.</p>`));
    }
    const conv = await fetch(`https://api.github.com/app-manifests/${code}/conversions`, {
      method: 'POST',
      headers: { accept: 'application/vnd.github+json', 'user-agent': 'host-now' },
      signal: AbortSignal.timeout(15_000),
    });
    if (!conv.ok) return fail(res, 502, 'exchange_failed', `GitHub rejected the code (${conv.status})`, 'rerun /github/app/new');
    const a = await conv.json();
    store.githubApp = {
      appId: String(a.id), slug: a.slug, pem: a.pem, clientId: a.client_id,
      htmlUrl: a.html_url, webhookSecret: a.webhook_secret ?? null, registeredAt: now(),
    };
    // The freshly registered App is authoritative for its own deliveries, so its secret replaces
    // whatever was left in the environment by a previous registration.
    if (store.githubApp.webhookSecret) {
      process.env.HOSTERD_GH_HOOK_SECRET = store.githubApp.webhookSecret;
    }
    persist();
    audit('*app*', 'github.app.register', a.slug, 'ok', { appId: String(a.id) });
    res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
    return res.end(ghPage('App registered', `<h1>App registered</h1>
<p><code>${a.slug}</code> is the App customers will install.</p>
<p>Connect a customer with <code>host-now github</code>, or send them
<a href="${a.html_url}/installations/new">the install link</a>.</p>`));
  }

  if (installationId) {
    // A customer installed the App. This is the grant; store it against their tenant.
    const tenant = fromState && fromState !== '*app*' ? fromState : null;
    if (!tenant) return fail(res, 400, 'no_state', 'installation arrived without a state, so it cannot be tied to a tenant', 'start again at /github/connect');
    store.github = (store.github ?? []).filter((g) => g.tenant !== tenant);
    store.github.push({ tenant, installationId: String(installationId), connectedAt: now() });
    persist();
    audit(tenant, 'github.install', String(installationId), 'ok', { installationId: String(installationId) });
    res.writeHead(200, { 'content-type': 'text/html; charset=utf-8' });
    return res.end(ghPage('GitHub connected', `<h1>GitHub connected</h1>
<p>Installation <code>${installationId}</code> is linked to your account. Private repositories on it
can now be deployed, and pushes to them redeploy automatically.</p>
<p>You can revoke this any time at
<a href="https://github.com/settings/installations">github.com/settings/installations</a>.</p>`));
  }

  return fail(res, 400, 'no_code', 'GitHub returned neither a code nor an installation', 'start again');
}

// GitHub calls this on install and on push. It is unauthenticated by nature, so it must verify the
// HMAC signature; without that, anyone could post an installation id or fake a push.
if (method === 'POST' && path === '/github/hook') {
  const secret = operatorApp()?.webhookSecret ?? process.env.HOSTERD_GH_HOOK_SECRET ?? null;
  const sigHeader = req.headers['x-hub-signature-256'];
  const rawBody = await readRaw(req);
  if (!secret) return fail(res, 503, 'no_secret', 'no webhook secret is configured, refusing to trust the payload');
  if (!sigHeader) return fail(res, 401, 'no_signature', 'missing x-hub-signature-256');
  const want = 'sha256=' + createHmac('sha256', secret).update(rawBody).digest('hex');
  const got = Buffer.from(String(sigHeader));
  const exp = Buffer.from(want);
  if (got.length !== exp.length || !timingSafeEqual(got, exp))
    return fail(res, 401, 'bad_signature', 'signature does not match');

  let body = {};
  try { body = JSON.parse(rawBody); } catch { return fail(res, 400, 'bad_json', 'body is not JSON'); }
  const inst = body?.installation?.id ?? null;
  const repo = body?.repository?.full_name ?? null;
  const action = body?.action ?? null;

  // A push to a repo we deploy: redeploy now, which is what makes private repos update on push too.
  if (body?.ref && repo) {
    const branch = String(body.ref).replace('^refs/heads/', '');
    const hit = store.sites.find((s) => s.repo?.toLowerCase() === repo.toLowerCase()
      && s.kind === 'server' && (s.branch ?? 'main') === branch);
    if (hit) {
      hit.pendingDeploy = true;
      persist();
      audit(hit.tenant, 'github.push', `${repo}@${branch}`, 'ok', { site: hit.name });
    }
  }
  // An installation is the grant. GitHub fires this webhook whether the customer came through our
  // /github/connect redirect or installed straight from github.com/apps/<slug>, and whether or not the
  // App asks for user authorization during installation. Binding here is what stops the install path
  // from depending on a setting we cannot read and on a code exchange we cannot complete: the App
  // manifest handed us a client id but no client secret, so a user OAuth code is not exchangeable.
  if (body?.installation && !body?.ref && action) {
    const senderId = body?.sender?.id ? String(body.sender.id) : null;
    const installationId = String(inst);
    if (action === 'created' || action === 'new_permissions_accepted') {
      const account = senderId ? store.accounts.find((a) => a.githubId === senderId) : null;
      if (account) {
        store.github = (store.github ?? []).filter((g) => g.tenant !== account.tenant);
        store.github.push({ tenant: account.tenant, installationId, connectedAt: now() });
        persist();
        audit(account.accountId, 'github.install.webhook', installationId, 'ok', { tenant: account.tenant, senderId });
      } else if (senderId) {
        // Installed before signing in. Park it on the immutable identity; the login claims it.
        store.pendingInstalls = (store.pendingInstalls ?? []).filter((p) => p.githubId !== senderId);
        store.pendingInstalls.push({ githubId: senderId, installationId, seenAt: now() });
        persist();
        audit('github', 'github.install.pending', installationId, 'ok', { senderId });
      }
    } else if (action === 'deleted' || action === 'suspend') {
      const had = (store.github ?? []).some((g) => g.installationId === installationId);
      store.github = (store.github ?? []).filter((g) => g.installationId !== installationId);
      store.pendingInstalls = (store.pendingInstalls ?? []).filter((p) => p.installationId !== installationId);
      persist();
      audit('github', 'github.install.removed', installationId, 'ok', { wasBound: had });
    }
  }

  audit('github', 'github.hook', repo ?? 'unknown', 'ok', { installation: inst, action });
  return json(res, 200, { ok: true });
}

  // everything below needs a tenant key, or the admin header (which reads everything)
  const adminActor = isAdmin ? { id: 'admin', tenant: '*', scopes: [...SCOPES], expiresAt: null } : null;
  const key = adminActor ?? resolveKey(bearer(req));
  if (!key) return fail(res, 401, 'key_rejected', 'unknown, expired or revoked key', 'host-now connect <key>');
  if (!adminActor) key.lastUsedAt = now();


  if (method === 'GET' && path === '/me') {
    return json(res, 200, {
      tenant: key.tenant, kind: key.kind, scopes: key.scopes, expiresAt: key.expiresAt, id: key.id,
      sites: store.sites.filter((s) => s.tenant === key.tenant).length,
    });
  }

// A site named <name> claims <name>.host.abslm.nl, so some names are not a tenant's to
// take: "api" would overwrite api.host.abslm.nl, and the others are hostnames we already
// serve or must keep free. Cheaper to refuse here than to recover a taken hostname, which
// means deleting a tenant's site and reissuing a certificate.
const RESERVED = new Set([
  'api', 'www', 'demo', 'mail', 'smtp', 'imap', 'pop', 'webmail', 'autodiscover',
  'ns', 'ns1', 'ns2', 'dns', 'mx', 'ftp', 'ssh', 'vpn', 'admin', 'root', 'status',
  'cdn', 'static', 'assets', 'app', 'dashboard', 'panel', 'dokploy', 'traefik',
  'billing', 'pay', 'payments', 'support', 'help', 'docs', 'blog', 'host-now',
  'hosterd', 'abslm', 'absolum', 'linqyou', 's',
]);

  if (method === 'POST' && path === '/sites') {
    const staticOnly = !can(key, 'sites:write') && key.scopes.includes('static:write');
    if (!can(key, 'sites:write') && !staticOnly) return fail(res, 403, 'scope', 'this key cannot create sites', 'ask for sites:write');
    const body = await read(req);
    // body must exist before this is evaluated; reading it a line early threw and left the request
    // hanging with no reply at all, which looks like a network fault rather than a bug
    // Anonymous machines are implemented and tested, but they stay OFF until outbound SMTP is
    // blocked at the firewall. Measured 2026-12-10 from an anonymous container: ports 25, 465 and
    // 587 all answered in 15-35ms, so an anonymous container can post mail from this IP the moment
    // it exists. Flip HOSTERD_ANON_SERVERS=1 once the host drops those ports.
    const anonServer = staticOnly && body.kind === 'server' && process.env.HOSTERD_ANON_SERVERS === '1';
    const wantsStatic = body.kind === 'static' || (staticOnly && body.kind !== 'server');
    const name = body.name ?? generated();
    if (!NAME.test(name)) return fail(res, 400, 'bad_request', 'name must be 3-30 chars of a-z, 0-9 and hyphens');
    if (RESERVED.has(name)) return fail(res, 409, 'reserved', `${name} is reserved; pick another name`, 'try <your-project>-app or similar');
    if (body.repo && !REPO.test(body.repo)) return fail(res, 400, 'bad_request', 'repo must look like owner/name');
    if (body.db && key.kind !== 'registered')
      return fail(res, 403, 'db_needs_identity', 'a database needs a registered key, not an anonymous one', 'connect a GitHub identity to get databases');
    if (body.kind !== undefined && body.kind !== 'static' && body.kind !== 'server')
      return fail(res, 400, 'bad_request', "kind must be 'static' or 'server'");
    if (wantsStatic && (body.repo || body.db || body.build))
      return fail(res, 403, 'static_only', 'an anonymous key cannot build, run a server, or create a database', 'connect a GitHub identity for that');
    // An anonymous key may run exactly one small machine from a public repo. No database: that
    // needs an identity we can hold responsible, and disk is what costs us permanently.
    if (staticOnly && body.kind === 'server' && process.env.HOSTERD_ANON_SERVERS !== '1')
      return fail(res, 403, 'anon_servers_off', 'an anonymous key cannot run a machine yet',
        'set HOSTERD_ANON_SERVERS=1 after SMTP egress is blocked');
    if (anonServer && !body.repo)
      return fail(res, 400, 'bad_request', 'a server needs a repo', 'kind:"server" with repo "owner/name"');
    if (anonServer && body.db)
      return fail(res, 403, 'db_needs_identity', 'a database needs a registered key, not an anonymous one', 'connect a GitHub identity to get databases');
    if (store.sites.some((s) => s.name === name)) return fail(res, 409, 'name_taken', `site ${name} already exists`);
    const owned = store.sites.filter((s) => s.tenant === key.tenant);
    const cap = staticOnly ? 1 : (NO_QUOTA.has(key.tenant) ? Infinity : 3);
    if (owned.length >= cap && !can(key, 'keys:admin'))
      return fail(res, 429, 'quota', staticOnly ? 'one anonymous site per key' : 'three sites per tenant at this stage', 'host-now down <name> first');

    const site = {
      name, tenant: key.tenant, kind: wantsStatic ? 'static' : 'server',
      // Branch is NOT assumed: half our repos are master, half main. The caller passes it,
      // and provisionServer retries the other name if the clone fails.
      repo: wantsStatic ? null : (body.repo ?? null), branch: body.branch ?? null,
      port: wantsStatic ? null : Number(body.port ?? 3000),
      // A database must be asked for. Defaulting to true provisioned Postgres for
      // every site, including ones that only ever serve files.
      db: wantsStatic ? false : Boolean(body.db ?? false),
      // stamped at creation: the ceiling cannot drift if the env changes later
      limits: wantsStatic ? null : limitsFor(key),
      // Environment for a server. Kept on the record so a redeploy re-applies it, and never
      // written back out in a GET, so a shared screen does not leak a secret.
      env: wantsStatic ? null : (body.env && typeof body.env === 'object' ? body.env : null),
      url: `https://${name}.host.abslm.nl`, state: 'planned', createdAt: now(),
      // Optional life. Without it a published site lives until someone deletes it, which is how
      // the store filled with test sites.
      expiresAt: ttlMs(body) ? new Date(Date.now() + ttlMs(body)).toISOString() : null,
    };
    const plan = planFor(site);
    // A server deploy provisions a real container on the origin host. If Dokploy is not
    // configured we say so plainly rather than returning a plan that looks like progress.
    if (wantsStatic) {
      store.sites.push(site);
      audit(key.id, 'site.create', name, 'ok', { kind: 'static', steps: plan.steps.length });
      return json(res, 201, { site, plan });
    }
    // Provisioning a container is minutes of work: create the app, bind the repo, build, start
    // Postgres, write the 443 router. Doing that inside the request is what produced a 504 at the
    // guard while the work carried on, with the app and database it created recorded nowhere.
    // Record first, answer immediately, and let the caller poll /sites/<name>.
    site.state = 'provisioning';
    store.sites.push(site);
    persist();
    audit(key.id, 'site.create', name, 'ok', { kind: 'server', mode: 'background' });
    json(res, 201, { site: redact(site, key), provisioning: true });

    provisionServer(site).then(async (made) => {
      if (!made.ok) {
        site.state = 'failed';
        site.failReason = made.reason ?? 'provision_failed';
        persist();
        audit(key.id, 'site.fail', name, 'failed', { reason: site.failReason });
        return;
      }
      site.host = made.host;
      site.url = made.url;
      // the database outlives the request unless its id is kept, and then nothing can remove it
      site.postgresId = made.db?.postgresId ?? null;
      // keep the coordinates so the caller can read the URL back after the fact
      if (made.db) site.dbInfo = made.db;
      // The sha we are building from. Without it the first poll would mistake already-current
      // code for a new push and redeploy a site that was up to date.
      site.commit = await headSha(site.repo, site.branch ?? 'main', site.tenant).catch(() => null);
      site.state = 'deploying';
      persist();
      audit(key.id, 'site.provisioned', name, 'ok', { appId: made.appId, db: Boolean(made.db), steps: made.steps });
    }).catch(async (err) => {
      site.state = 'failed';
      site.failReason = String(err?.message ?? err);
      // never leave a half-built container running and unowned
      if (site.appId) await teardownServer({ ...site, db: false }).catch(() => {});
      persist();
      audit(key.id, 'site.fail', name, 'failed', { reason: site.failReason });
    });
    return;
  }

  if (method === 'POST' && path === '/republish') {
    const origin = process.env.HOSTERD_STATIC_ORIGIN, originToken = process.env.HOSTERD_STATIC_TOKEN;
    if (!origin || !originToken) return fail(res, 501, 'no_origin', 'no static origin configured');
    if (!key.scopes.includes('static:write') && !can(key, 'sites:write')) return fail(res, 403, 'scope', 'this key cannot publish');
    const mine = key.tenant === '*' ? store.sites : store.sites.filter((s) => s.tenant === key.tenant);
    let sites = 0, files = 0;
    for (const site of mine) {
      if (site.kind !== 'static' || site.state === 'banned') continue;
      const dir = join(SITES_DIR(), site.name);
      if (!existsSync(dir)) continue;
      const payload = [];
      const walk = (d, prefix = '') => {
        for (const e of readdirSync(d, { withFileTypes: true })) {
          const rel = prefix ? `${prefix}/${e.name}` : e.name;
          if (e.isDirectory()) walk(join(d, e.name), rel);
          else if (e.isFile()) payload.push({ path: rel, data: readFileSync(join(d, e.name)).toString('base64') });
        }
      };
      walk(dir);
      const r = await fetch(origin.replace(/\/$/, '') + '/_upload', {
        method: 'POST', headers: { 'content-type': 'application/json', 'x-static-token': originToken },
        body: JSON.stringify({ site: site.name, files: payload }),
      }).catch(() => null);
      if (r?.ok) { sites++; files += payload.length; }
    }
    audit(key.id, 'sites.republish', `${sites} sites`, 'ok', { files });
    return json(res, 200, { sites: sites.map((s) => redact(s, key)), files });
  }

  const banRoute = path.match(/^\/sites\/([a-z0-9-]+)\/ban$/);
  if (method === 'POST' && banRoute) {
    if (!isAdmin) return fail(res, 401, 'admin_required', 'banning needs the operator key');
    const body = await read(req);
    const name = banRoute[1];
    if (!body.reason) return fail(res, 400, 'bad_request', 'a ban needs a reason', 'host-now ban <site> --reason "...');
    const site = store.sites.find((s) => s.name === name);
    if (site) { site.state = 'banned'; persist(); }
    audit('admin', 'site.ban', name, 'ok', { reason: String(body.reason).slice(0, 200) });
    return json(res, 200, { site: name, state: 'banned', reason: body.reason });
  }

  if (method === 'GET' && path === '/sites') {
    if (!can(key, 'sites:read')) return fail(res, 403, 'scope', 'this key cannot read sites');
    const own = key.tenant === '*' ? store.sites : store.sites.filter((s) => s.tenant === key.tenant);
    return json(res, 200, own.map((s) => redact(s, key)));
  }

  const one = path.match(/^\/sites\/([a-z0-9-]+)$/);
  if (method === 'GET' && one) {
    if (!can(key, 'sites:read')) return fail(res, 403, 'scope', 'this key cannot read sites');
    const site = store.sites.find((s) => s.name === one[1] && (can(key, 'keys:admin') || s.tenant === key.tenant));
    if (!site) return fail(res, 404, 'no_site', 'unknown site', 'host-now status');
    return json(res, 200, redact(site, key));
  }

  const oneDb = path.match(/^\/sites\/([a-z0-9-]+)\/db$/);
  if (method === 'GET' && oneDb) {
    if (!can(key, 'db:read') && !can(key, 'keys:admin'))
      return fail(res, 403, 'scope', 'this key cannot read databases', 'ask for db:read');
    const site = store.sites.find((s) => s.name === oneDb[1] && (can(key, 'keys:admin') || s.tenant === key.tenant));
    if (!site) return fail(res, 404, 'no_site', 'unknown site', 'host-now status');
    if (!site.dbInfo) return fail(res, 404, 'no_database', `${site.name} has no database`, 'deploy with --db');
    // The caller owns this database and this is the only copy of the password, so it is returned
    // here and nowhere else.
    return json(res, 200, { site: site.name, db: site.dbInfo });
  }

  if (method === 'DELETE' && one) {
    // Deleting is a separate scope, deliberately not implied by write: a publish-only key
    // must not be able to remove a site. This matched sites:write until 2026-12-09, which
    // let a 3-scope key delete. The second DELETE route at the end of this block already
    // checked sites:delete correctly, so the two disagreed.
    // An anonymous key gets one machine, so it must be able to give that slot back. Without this
    // the single slot is consumed forever: it can create, and never remove what it created.
    const ownAnon = key.kind === 'anon'
      && store.sites.some((x) => x.name === one[1] && x.tenant === key.tenant);
    if (!can(key, 'sites:delete') && !can(key, 'keys:admin') && !ownAnon)
      return fail(res, 403, 'scope', 'this key cannot delete sites', 'this key needs sites:delete');
    const i = store.sites.findIndex((s) => s.name === one[1] && (can(key, 'keys:admin') || s.tenant === key.tenant));
    if (i < 0) return fail(res, 404, 'no_site', 'unknown site', 'host-now status');
    const [gone] = store.sites.splice(i, 1);
    // Deleting a server site must delete the container and database with it, or the
    // hostname stays claimed by an app nothing references and the next site with the
    // same name puts two backends behind one router.
    const torn = gone.kind === 'server' ? await teardownServer(gone) : null;
    try { rmSync(join(SITES_DIR(), gone.name), { recursive: true, force: true }); } catch { /* already gone */ }
    await dropFilesDb(gone.name);
    const o = process.env.HOSTERD_STATIC_ORIGIN, ot = process.env.HOSTERD_STATIC_TOKEN;
    if (o && ot && gone.kind === 'static') {
      fetch(o.replace(/\/$/, '') + '/_delete', {
        method: 'POST', headers: { 'content-type': 'application/json', 'x-static-token': ot },
        body: JSON.stringify({ site: gone.name }),
      }).catch(() => {});
    }
    persist();
    audit(key.id, 'site.delete', gone.name, 'ok', { kind: gone.kind });
    return json(res, 200, { deleted: gone.name, kind: gone.kind });
  }

  // A tenant may ask for their own site's hostname to be attached and a certificate issued.
  // This is the whole point of the API holding an origin credential: the credential is
  // server-side and never leaves, and the tenant can only name their own site, which is
  // already scoped to their tenant. The hostname is derived, never supplied.
  const domainRoute = path.match(/^\/sites\/([a-z0-9-]+)\/domain$/);
  if (method === 'POST' && domainRoute) {
    if (!can(key, 'sites:write') && !can(key, 'keys:admin'))
      return fail(res, 403, 'scope', 'this key cannot attach hostnames', 'this key needs sites:write');
    const site = store.sites.find((s) => s.name === domainRoute[1] && (can(key, 'keys:admin') || s.tenant === key.tenant));
    if (!site) return fail(res, 404, 'no_site', 'unknown site', 'create it first with POST /sites');
    if (expired(site)) return fail(res, 410, 'expired', 'this site has expired', 'publish it again to renew');
    // A tenant may attach their default <name>.host.abslm.nl, or a hostname on a domain they
    // control (they point a CNAME or A record at us). A custom name must be recorded so the
    // origin can resolve it back to this site, and it must belong to the site the key already
    // owns, so one tenant cannot claim a name that another site is serving.
    const wanted = String(url.searchParams.get('host') ?? '').toLowerCase().trim();
    if (wanted) {
      if (!/^[a-z0-9]([a-z0-9-]*[a-z0-9])?(\.[a-z0-9]([a-z0-9-]*[a-z0-9])?)+$/.test(wanted))
        return fail(res, 400, 'bad_request', 'host must be a plain hostname like app.example.com');
      if (wanted.endsWith('.host.abslm.nl'))
        return fail(res, 400, 'bad_request', 'host.abslm.nl names are derived from the site name; do not pass one');
      const taken = store.sites.find((s) => s.host === wanted && s.name !== site.name);
      if (taken) return fail(res, 409, 'host_taken', 'another site already claims this hostname');
    }
    // Static sites live behind the shared origin. A server site's hostname belongs to its own
    // application and its own port, so it is the same call to a different place. This used to be a
    // static-only route, which made a container site unable to have any hostname but the derived one.
    let domain;
    if (site.kind === 'server') {
      if (!site.appId)
        return fail(res, 409, 'no_app', 'this site has no application yet', 'deploy it first: host-now deploy <name>');
      domain = await attachDomain(site.appId, wanted || `${site.name}.host.abslm.nl`, site.port ?? 3000);
    } else {
      domain = await ensureDomain(wanted || site.name);
    }
    if (wanted) site.host = wanted;
    site.domain = domain;
    if (domain.ok) site.state = 'live';
    persist();
    audit(key.id, 'domain.ensure', site.name, domain.ok ? 'ok' : 'failed', domain);
    if (!domain.ok) return fail(res, 502, 'domain_failed', domain.reason ?? 'could not attach the hostname', 'the preview URL still works');
    return json(res, 200, { site: site.name, host: domain.host, url: `https://${domain.host}`, created: Boolean(domain.created), certificate: 'letsencrypt' });
  }

  // Change one environment variable on a running container.
  // Until this existed the only way to add a secret to an existing site was `down` and `web` again, and
  // `down` deletes the database with the site. So the customer chose between a wrong configuration and
  // losing data, and a customer who is deploying their own product will always choose to recreate. That
  // costs them their data, their hostnames and a three minute rebuild for one variable.
  const envRoute = path.match(/^\/sites\/([a-z0-9-]+)\/env$/);
  if (method === 'POST' && envRoute) {
    if (!can(key, 'sites:write') && !can(key, 'keys:admin'))
      return fail(res, 403, 'scope', 'this key cannot change the environment', 'this key needs sites:write');
    const site = store.sites.find((s) => s.name === envRoute[1] && (can(key, 'keys:admin') || s.tenant === key.tenant));
    if (!site) return fail(res, 404, 'no_site', 'unknown site', 'host-now status');
    if (site.kind !== 'server' || !site.appId)
      return fail(res, 409, 'no_app', 'environment variables belong to a container site', 'static sites have no environment');
    const body = await read(req);
    const set = body.env ?? body.set ?? {};
    const unset = Array.isArray(body.unset) ? body.unset.map(String) : [];
    if (!set || typeof set !== 'object' || Array.isArray(set))
      return fail(res, 400, 'bad_request', 'env must be an object of KEY:VALUE', '{"env":{"DEBUG":"1"}}');
    for (const [k, v] of Object.entries(set)) {
      if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(k))
        return fail(res, 400, 'bad_request', `${k} is not a valid variable name`, 'letters, digits and underscore, not starting with a digit');
      if (v === null || typeof v === 'object')
        return fail(res, 400, 'bad_request', `${k} must be a string`);
      // Dokploy stores this block verbatim, one KEY=VALUE per line. A newline inside a value becomes
      // another variable, and saveEnvironment still answers 200 having stored something nobody wrote.
      if (String(v).includes('\n') || String(v).includes('\r'))
        return fail(res, 400, 'bad_request', `${k} must not contain a newline`, 'base64 it if the value really spans lines');
    }
    const merged = { ...(site.env ?? {}) };
    // A rebuild costs minutes and restarts the container, so a request that changes nothing must not
    // start one. Two of these in a row were enough to notice: the second was an `--unset` of a name
    // that was not there, and it rebuilt the site anyway.
    let changed = false;
    for (const [k, v] of Object.entries(set)) {
      if (merged[k] !== String(v)) changed = true;
      merged[k] = String(v);
    }
    for (const k of unset) if (k in merged) { delete merged[k]; changed = true; }
    if (!changed)
      return json(res, 200, {
        site: site.name, changed: false, env: Object.keys(site.env ?? {}),
        note: 'nothing to change, so nothing was rebuilt',
      });
    // The database URL is not the tenant's to set: the correct value is on this record, and a wrong one
    // locks the app out of its own database with no route to put it back.
    if (site.dbInfo?.internalUrl) merged.DATABASE_URL = site.dbInfo.internalUrl;
    const token = process.env.HOSTERD_DOKPLOY_TOKEN;
    const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
    const send = async (p, b) => {
      const r = await fetch(base + p, {
        method: 'POST',
        headers: { 'x-api-key': token, 'content-type': 'application/json' },
        body: JSON.stringify(b), signal: AbortSignal.timeout(60_000),
      });
      return { status: r.status, ok: r.ok };
    };
    const saved = await send('/application.saveEnvironment', {
      applicationId: site.appId,
      env: Object.entries(merged).map(([k, v]) => `${k}=${v}`).join('\n'),
      buildArgs: '', buildSecrets: '', createEnvFile: true,
    }).catch((err) => ({ status: 0, ok: false, reason: err?.message }));
    if (!saved.ok)
      return fail(res, 502, 'env_failed', `saveEnvironment answered ${saved.status}`, 'nothing was changed, try again');
    site.env = merged;
    const dep = await send('/application.deploy', { applicationId: site.appId })
      .catch((err) => ({ status: 0, ok: false, reason: err?.message }));
    // The poll loop moves this back to 'live' when the new container is up, so status tells the truth
    // instead of claiming the old process is running the new environment.
    if (dep.ok) site.state = 'deploying';
    persist();
    audit(key.id, 'site.env', site.name, 'ok', { set: Object.keys(set), unset, deployed: dep.ok });
    return json(res, 200, {
      site: site.name, changed: true, set: Object.keys(set), unset, env: Object.keys(merged), deployed: dep.ok,
      note: dep.ok
        ? 'rebuilding with the new environment; the database and every hostname are untouched'
        : 'saved, but the redeploy was refused; run host-now deploy ' + site.name,
    });
  }


  // After a database password is rotated in Dokploy the record still holds the old one, and the next
  // rebuild hands the app a credential the database no longer accepts. This re-reads the truth from
  // Dokploy and replaces the password everywhere it is stored: the field and the copies inside the urls.
  const dbSync = path.match(/^\/sites\/([a-z0-9-]+)\/db-sync$/);
  if (method === 'POST' && dbSync) {
    if (!isAdmin) return fail(res, 401, 'admin_required', 'operator only');
    const site = store.sites.find((s) => s.name === dbSync[1]);
    if (!site) return fail(res, 404, 'no_site', 'unknown site');
    if (!site.postgresId || !site.appId)
      return fail(res, 409, 'no_db', 'this record has no database and no app to hand it to');
    const token = process.env.HOSTERD_DOKPLOY_TOKEN;
    const base = process.env.HOSTERD_DOKPLOY_API ?? 'https://dp.abslm.nl/api';
    const send = async (p2, b) => {
      const r = await fetch(base + p2, {
        method: b ? 'POST' : 'GET',
        headers: b ? { 'x-api-key': token, 'content-type': 'application/json' } : { 'x-api-key': token },
        ...(b ? { body: JSON.stringify(b) } : {}),
        signal: AbortSignal.timeout(30_000),
      });
      const body = await r.json().catch(() => null);
      return { status: r.status, ok: r.ok, body };
    };
    const got = await send(`/postgres.one?postgresId=${encodeURIComponent(site.postgresId)}`);
    if (!got.ok || !got.body?.databasePassword)
      return fail(res, 502, 'dokploy', `postgres.one answered ${got.status} without a password`);
    const password = String(got.body.databasePassword);
    const old = site.dbInfo?.password;
    const swap = (u) => (typeof u === 'string' && old ? u.split(old).join(password) : u);
    site.dbInfo = {
      ...(site.dbInfo ?? {}),
      password,
      ...(got.body.databaseUser ? { user: got.body.databaseUser } : {}),
      ...(got.body.databaseName ? { database: got.body.databaseName } : {}),
      ...(site.dbInfo?.internalUrl ? { internalUrl: swap(site.dbInfo.internalUrl) } : {}),
      ...(site.dbInfo?.externalUrl ? { externalUrl: swap(site.dbInfo.externalUrl) } : {}),
      ...(site.dbInfo?.url ? { url: swap(site.dbInfo.url) } : {}),
    };
    const merged = { ...(site.env ?? {}) };
    if (site.dbInfo.internalUrl) merged.DATABASE_URL = site.dbInfo.internalUrl;
    persist();
    if (old === password) {
      audit('*app*', 'site.dbpassword', site.name, 'ok', { changed: false });
      return json(res, 200, { site: site.name, changed: false, note: 'the record already holds this password' });
    }
    const saved = await send('/application.saveEnvironment', {
      applicationId: site.appId,
      env: Object.entries(merged).map(([k, v]) => `${k}=${v}`).join('\n'),
      buildArgs: '', buildSecrets: '', createEnvFile: true,
    });
    if (!saved.ok) return fail(res, 502, 'env_failed', `saveEnvironment answered ${saved.status}`, 'the record was updated, the app was not');
    site.env = merged;
    const dep = await send('/application.deploy', { applicationId: site.appId });
    if (dep.ok) site.state = 'deploying';
    persist();
    audit('*app*', 'site.dbpassword', site.name, 'ok', { changed: true, deployed: dep.ok });
    return json(res, 200, {
      site: site.name, changed: true, deployed: dep.ok,
      internalUrl: maskUrlPassword(site.dbInfo.internalUrl),
      note: dep.ok ? 'rebuilding with the new credential' : 'stored, but the redeploy was refused; run host-now deploy ' + site.name,
    });
  }

  // Moving a site between tenants. This exists because the two got crossed: a machine whose default key
  // belonged to the customer deployed the operator's own product into the customer's workspace, where they
  // could list it, status it and delete it. The container, database and hostnames are Dokploy objects and
  // do not move at all; only the record's owner changes, so nothing is rebuilt and no data is touched.
  const transferRoute = path.match(/^\/sites\/([a-z0-9-]+)\/transfer$/);
  if (method === 'POST' && transferRoute) {
    if (!isAdmin) return fail(res, 401, 'admin_required', 'operator only');
    const body = await read(req);
    const site = store.sites.find((s) => s.name === transferRoute[1]);
    if (!site) return fail(res, 404, 'no_site', 'unknown site', 'host-now status');
    const to = String(body.to ?? '').trim();
    if (!to) return fail(res, 400, 'bad_request', 'to is required', '{"to":"gh-svliantiss"}');
    if (to === site.tenant) return json(res, 200, { site: site.name, tenant: to, moved: false });
    const cap = NO_QUOTA.has(to) ? Infinity : 3;
    const used = store.sites.filter((s) => s.tenant === to).length;
    if (used >= cap) return fail(res, 429, 'quota', `${to} already holds ${used} sites`, 'host-now down one first');
    const from = site.tenant;
    site.tenant = to;
    persist();
    audit('*app*', 'site.transfer', site.name, 'ok', { from, to });
    return json(res, 200, { site: site.name, tenant: to, moved: true, from });
  }

  const files = path.match(/^\/sites\/([a-z0-9-]+)\/files$/);
  if (method === 'POST' && files) {
    if (!can(key, 'sites:write') && !key.scopes.includes('static:write'))
      return fail(res, 403, 'scope', 'this key cannot publish files');
    const fixed = process.env.HOSTERD_FIXED_SITE;
    const target = fixed ?? files[1];
    let site = fixed && target === fixed
      ? store.sites.find((s) => s.name === fixed)
      : store.sites.find((s) => s.name === target && (key.tenant === '*' || s.tenant === key.tenant));
    if (!site && fixed && target === fixed) {
      site = { name: fixed, tenant: 'shared', kind: 'static', repo: null, branch: 'main', port: null, db: false,
               url: `https://${fixed}.host.abslm.nl`, state: 'live', createdAt: now() };
      store.sites.push(site);
    }
    if (!site) return fail(res, 404, 'no_site', 'unknown site', 'create it first with POST /sites');
    if (expired(site)) return fail(res, 410, 'expired', 'this site has expired', 'publish it again to renew');
    if (site.kind !== 'static') return fail(res, 400, 'not_static', 'this site is not a static site');
    const body = await read(req);
    if (!Array.isArray(body.files) || !body.files.length) return fail(res, 400, 'bad_request', 'send {files:[{path,data}]}');
    const result = storeFiles(site.name, body.files);
    if (result.error) { audit(key.id, 'files.reject', site.name, 'rejected', { reason: result.error }); return fail(res, 400, 'rejected', result.error); }
    // push to the public origin when one is configured; say so honestly when it is not
    const origin = process.env.HOSTERD_STATIC_ORIGIN;
    const originToken = process.env.HOSTERD_STATIC_TOKEN;
    let publicServing = false;
    let publicError = null;
    await saveFilesDb(site.name, body.files);
    if (origin && originToken) {
      try {
        const r = await fetch(origin.replace(/\/$/, '') + '/_upload', {
          method: 'POST',
          headers: { 'content-type': 'application/json', 'x-static-token': originToken },
          body: JSON.stringify({ site: site.name, files: body.files }),
        });
        publicServing = r.ok;
        if (!r.ok) publicError = `origin said ${r.status}`;
      } catch (err) { publicError = String(err.message ?? err); }
      audit(key.id, 'files.publish', site.name, publicServing ? 'ok' : 'failed', { publicError });
    }
    let domain = { ok: false, reason: 'skipped' };
    if (publicServing && !process.env.HOSTERD_FIXED_SITE) {
      domain = await ensureDomain(site.name);
      audit(key.id, 'domain.ensure', site.name, domain.ok ? 'ok' : 'failed', domain);
    }
    site.publicServing = publicServing;
    site.domain = domain;
    site.bytes = result.total;
    site.publishedAt = now();
    site.state = 'live';
    persist();
    audit(key.id, 'files.store', site.name, 'ok', { files: result.written.length, bytes: result.total });
    return json(res, 200, { site, files: result.written.length, bytes: result.total, url: site.url, publicServing, publicError, domain, preview: `/s/${site.name}/` });
  }

  // Retry a server deploy without inventing a commit. A failed build used to be a dead end for the
  // customer: the only trigger left was a push. This also re-mints the clone token, so it repairs
  // the "token expired, clone refused" failure that has nothing to do with their code.
  const deployNow = path.match(/^\/sites\/([a-z0-9-]+)\/deploy$/);
  if (method === 'POST' && deployNow) {
    if (!can(key, 'sites:write')) return fail(res, 403, 'scope', 'this key cannot deploy', 'this key needs sites:write');
    const site = store.sites.find((s) => s.name === deployNow[1] && (can(key, 'keys:admin') || s.tenant === key.tenant));
    if (!site) return fail(res, 404, 'no_site', 'unknown site', 'host-now status');
    if (site.kind !== 'server') return fail(res, 400, 'not_a_server', 'a static site is republished, not deployed', 'host-now republish');
    if (!site.appId) return fail(res, 400, 'not_provisioned', 'this site has no container yet', 'host-now web <name> <owner/repo>');
    const r = await redeploy(site);
    if (!r.ok) return fail(res, 502, 'deploy_failed', r.reason ?? `the container platform answered ${r.status}`, 'check the build log, then retry');
    site.state = 'deploying';
    persist();
    audit(key.id, 'site.deploy', site.name, 'ok', { appId: site.appId });
    return json(res, 200, { site: site.name, ok: true, status: r.status, note: 'building; host-now status follows it' });
  }

  const stop = path.match(/^\/sites\/([a-z0-9-]+)\/stop$/);
  if (method === 'POST' && stop) {
    if (!can(key, 'sites:write')) return fail(res, 403, 'scope', 'this key cannot stop sites');
    const site = store.sites.find((s) => s.name === stop[1] && (can(key, 'keys:admin') || s.tenant === key.tenant));
    if (!site) return fail(res, 404, 'no_site', 'unknown site');
    site.state = 'stopped';
    persist();
    audit(key.id, 'site.stop', site.name, 'ok');
    return json(res, 200, redact(site, key));
  }

  // delete is a separate scope, deliberately not implied by write
  if (method === 'DELETE' && one) {
    const ownAnon2 = key.kind === 'anon'
      && store.sites.some((x) => x.name === one[1] && x.tenant === key.tenant);
    if (!can(key, 'sites:delete') && !can(key, 'keys:admin') && !ownAnon2) return fail(res, 403, 'scope', 'deleting a site needs sites:delete', 'host-now key create --allow delete');
    const i = store.sites.findIndex((s) => s.name === one[1] && (can(key, 'keys:admin') || s.tenant === key.tenant));
    if (i < 0) return fail(res, 404, 'no_site', 'unknown site');
    const [gone] = store.sites.splice(i, 1);
    // Deleting a server site must delete the container and database with it, or the
    // hostname stays claimed by an app nothing references and the next site with the
    // same name puts two backends behind one router.
    const torn = gone.kind === 'server' ? await teardownServer(gone) : null;
    persist();
    audit(key.id, 'site.delete', gone.name, 'ok');
    return json(res, 200, gone);
  }

  if (method === 'GET' && path === '/log') {
    if (!can(key, 'log:read') && !can(key, 'keys:admin')) return fail(res, 403, 'scope', 'this key cannot read the log');
    const limit = Math.min(Number(url.searchParams.get('limit') ?? 50), 500);
    const rows = key.tenant === '*'
      ? store.audit.slice(-limit)
      : store.audit.filter((r) => store.keys.find((k) => k.id === r.actor)?.tenant === key.tenant).slice(-limit);
    return json(res, 200, rows);
  }

  return fail(res, 404, 'no_route', `${method} ${path}`, 'see docs/host-now-cli-spec.md');
  } catch (err) {
    // Anything thrown below this line is a bug in a route, and a bug must not look like a slow
    // network. Answer once, with the reason.
    console.error('handler failed:', err?.stack ?? err);
    if (!res.headersSent) {
      res.writeHead(500, { 'content-type': 'application/json' });
      res.end(JSON.stringify({ code: 'handler_failed', message: String(err?.message ?? err) }));
    } else { try { res.end(); } catch { /* already closed */ } }
  }
});

server.on('request', (req, res) => { /* handler errors are caught below */ });
process.on('uncaughtException', (err) => { console.error('uncaught:', err.message); });
process.on('unhandledRejection', (err) => { console.error('unhandled:', err?.message ?? err); });

server.listen(PORT, '0.0.0.0', () => {
  console.log(`hosterd on http://127.0.0.1:${PORT}  live=${LIVE}  store=${DB}`);
  // Push to deploy. A missing poller would look exactly like a broken webhook.
  if (process.env.HOSTERD_POLL !== '0') {
    const timer = setInterval(pollOnce, POLL_MS);
    timer.unref?.();
    const n = store.sites.filter((s) => s.kind === 'server' && s.repo).length;
    console.log(`  watching ${n} repo(s) every ${POLL_MS / 1000}s`);
  }
  if (!ADMIN) console.log('  no HOSTERD_ADMIN_KEY set: key minting disabled');
});
