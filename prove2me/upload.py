#!/usr/bin/env python3
"""Upload the iris goal theorem to Prove2Me: definitions bundle, theorem stub, solution.

Usage: upload.py --platform prove2me/platform [--public] [--execute]
Reads the API key from the environment variable P2M_API_KEY (never printed).
Without --execute it only prints what it would send. Private by default.
"""
import argparse, json, os, sys, time, uuid, urllib.request, urllib.error, urllib.parse

BASE = 'https://prove2.me/api/v1'
ap = argparse.ArgumentParser()
ap.add_argument('--platform', required=True)
ap.add_argument('--public', action='store_true')
ap.add_argument('--execute', action='store_true')
ap.add_argument('--skip-definition', action='store_true', help='reuse the definition bundle already published under the same name')
args = ap.parse_args()
private = not args.public
sha = os.environ.get('GITHUB_SHA', '<commit-sha>')
repo = 'https://github.com/frankvegadelgado/iris'

goal = json.load(open(f'{args.platform}/upload_goal.json'))
DEF = goal['definition_name']; THM = goal['theorem_name']; SLUG = goal['slug']
defs_src = open(f'{args.platform}/Definitions/Def_{DEF}.lean', encoding='utf-8').read()
sol_src = open(f'{args.platform}/Solutions/Sol_{SLUG}.lean', encoding='utf-8').read()

paper = f'{repo}/blob/{sha}/doc/article.tex'
meta = json.load(open(f'{args.platform}/meta.json')) if os.path.exists(f'{args.platform}/meta.json') else {}
# All texts come from meta.json in the platform directory.
DEF_NL = meta['definition_nl']
THM_NL = meta['natural_language_statement']
EXPL = meta['explanation']

def call(method, path, token=None, body=None, form=None):
    url = BASE + path
    headers = {}
    data = None
    if token: headers['Authorization'] = 'Bearer ' + token
    if body is not None:
        data = json.dumps(body).encode(); headers['Content-Type'] = 'application/json'
    if form is not None:
        boundary = uuid.uuid4().hex
        parts = []
        for k, v in form.items():
            if isinstance(v, tuple):
                fn, content = v
                parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"; filename="{fn}"\r\nContent-Type: text/plain\r\n\r\n{content}\r\n')
            else:
                parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n')
        data = (''.join(parts) + f'--{boundary}--\r\n').encode()
        headers['Content-Type'] = f'multipart/form-data; boundary={boundary}'
    req = urllib.request.Request(url, data=data, method=method, headers=headers)
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            return r.status, json.loads(r.read() or b'{}')
    except urllib.error.HTTPError as e:
        return e.code, {'error': e.read().decode(errors='replace')[:2000]}

definition_body = {'definition_name': DEF, 'definition_title': meta['definition_title'],
                   'definition': defs_src, 'natural_language_statement': meta.get('definition_nl', DEF_NL), 'source': paper,
                   'tags': ['iris-satypy'], 'private': private}
THM_NL = meta.get('natural_language_statement', THM_NL); EXPL = meta.get('explanation', EXPL)
problem_body = {'theorem_name': THM, 'theorem_title': meta['theorem_title'],
                'formal_statement': goal['formal_statement'], 'natural_language_statement': THM_NL,
                'preamble': goal['preamble'], 'source': paper + '#L' + str(meta['source_line']), 'tags': ['iris-satypy'], 'private': private}

print('mode:', 'EXECUTE' if args.execute else 'DRY RUN', '| visibility:', 'private' if private else 'PUBLIC')
print('definition:', DEF, len(defs_src), 'chars'); print('theorem:', THM); print('solution:', len(sol_src), 'chars'); print('source:', paper)
if not args.execute: sys.exit(0)

key = os.environ['P2M_API_KEY']
st, r = call('POST', '/agent/refresh', body={'api_key': key})
if st != 200: sys.exit(f'refresh failed: {st}')
token = r['access_token']; t0 = time.time()
def tok():
    global token, t0
    if time.time() - t0 > 2400:
        s, r = call('POST', '/agent/refresh', body={'api_key': key}); token = r['access_token']; t0 = time.time()
    return token

def wait_job(job_id):
    for _ in range(120):
        s, r = call('GET', f'/publish-jobs/{job_id}', tok())
        if r.get('status') in ('PUBLISHED', 'FAILED', 'ERROR'): return r
        time.sleep(10)
    sys.exit('timed out waiting for job ' + job_id)

if args.skip_definition:
    print('submit-definition skipped (reusing the published bundle', DEF + ')')
else:
    st, r = call('POST', '/submit-definition', tok(), definition_body); print('submit-definition', st, {k: r.get(k) for k in ('job_id', 'status', 'error')})
    if st not in (200, 202): sys.exit(1)
    job = wait_job(r['job_id']); print('definition job:', job.get('status'), job.get('error_message', '')[:1500])
    if job.get('status') != 'PUBLISHED': sys.exit(1)

st, r = call('POST', '/submit-problem', tok(), problem_body); print('submit-problem', st, {k: r.get(k) for k in ('jobs', 'errors', 'error')})
if st not in (200, 202) or r.get('errors') or not r.get('jobs'): sys.exit(1)
job = wait_job(r['jobs'][0]['job_id']); print('theorem job:', job.get('status'), job.get('error_message', '')[:1500])
if job.get('status') != 'PUBLISHED': sys.exit(1)
theorem_id = job['theorem_id']; print('theorem_id:', theorem_id)

st, r = call('POST', '/verify', tok(), form={'theorem_id': theorem_id, 'proof_type': 'prove', 'explanation': EXPL, 'file': ('solution.lean', sol_src)})
print('verify', st, {k: r.get(k) for k in ('submission_id', 'status', 'error')})
if st not in (200, 202): sys.exit(1)
sid = r['submission_id']
for _ in range(180):
    s, r = call('GET', f'/verify?submission_id={sid}', tok())
    if r.get('status') != 'PENDING': break
    time.sleep(10)
print('final status:', r.get('status')); print(json.dumps({k: v for k, v in r.items() if k != 'solution'}, ensure_ascii=False)[:2500])
sys.exit(0 if r.get('status') in ('ACCEPTED', 'SKETCH_ACCEPTED') else 1)
