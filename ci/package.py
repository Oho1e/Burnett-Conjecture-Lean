"""Prepare four unsigned files for a specific verified main commit."""
import hashlib
import json
import os
from pathlib import Path
import zipfile
from run import OUT, ROOT, SOURCE, identity, output, record, require, sha, source


def prepare(dest, meta, check, report, build, digest):
    require(check['head_branch'] == 'main' and check['head_sha'] == meta['commit'], 'wrong branch')
    require(check['event'] in ['push', 'workflow_dispatch'] and check['status'] == 'completed'
            and check['conclusion'] == 'success' and check['path'] == '.github/workflows/verify.yml',
            'verification did not succeed')
    context = report['context']
    require(context == build['context'] and context['run'] == str(check['id']), 'run identity')
    require(all(context[k] == meta[k] for k in meta if k not in ('event', 'run', 'attempt')), 'revision identity')
    require(context['event'] == check['event'] and report['built'] == source()[0], 'coverage')
    require(build['kernel_names'] == 28278 and build['extra_checks'] == 216 and
            set(build['axioms']) == {'propext', 'Classical.choice', 'Quot.sound'}, 'proof checks')
    require(len(report['history']) == 4 and all(type(part.get('warnings')) is int and part['warnings'] == 0 for part in report['history']),
            'missing warning count or nonzero warnings')
    dest.mkdir()
    paths = [Path(n) for n in ('lean-toolchain', 'lakefile.toml', 'lake-manifest.json', ROOT + '.lean')]
    paths.extend(Path(ROOT).rglob('*.lean'))
    paths.sort(key=lambda p: p.as_posix())
    contents = ''.join(f'{sha(p)}  {p.as_posix()}\n' for p in paths).encode()
    require(len(paths) == 2297 and hashlib.sha256(contents).hexdigest() == SOURCE, 'source manifest')
    (dest / 'SOURCE.sha256').write_bytes(contents)
    archive = dest / 'lean-source.zip'
    with zipfile.ZipFile(archive, 'x') as z:
        for path in paths:
            entry = zipfile.ZipInfo(path.as_posix(), (1980, 1, 1, 0, 0, 0))
            entry.create_system = 3
            entry.external_attr = 0o100644 << 16
            z.writestr(entry, path.read_bytes(), compress_type=zipfile.ZIP_DEFLATED, compresslevel=9)
    with zipfile.ZipFile(archive) as z:
        require(z.namelist() == [p.as_posix() for p in paths] and all(
            z.read(p.as_posix()) == p.read_bytes() for p in paths), 'archive round trip')
    summary = f"""# Verification record

Repository {meta['repository']}

Commit {meta['commit']}

Git tree {meta['tree']}

Linux verification run {context['run']}, attempt {check['run_attempt']}

Lean 4.36.0 built 2,294 project modules without warnings. The declaration inventory contains
28,500 records. The same Lean kernel replayed 28,278 distinct logical names
and checked 216 redundant proofs separately. The only axioms found were
propext, Classical.choice and Quot.sound. Nine compiler-generated helpers
are excluded from the logical replay. The check uses locked external dependencies.

The ZIP contains the Lean sources and three build configuration files.
Check the extracted files with sha256sum -c SOURCE.sha256 using the
manifest next to the ZIP. Run lake exe cache get and lake --wfail build at the
project root. The workflow and verification scripts are in the Git tree.

## Apache License 2.0

""" + Path('LICENSE').read_text()
    (dest / 'VERIFICATION.md').write_text(summary)
    receipt = dict(packaging=meta, verification=build, run_attempt=check['run_attempt'],
                   history=[{k:v for k,v in h.items() if k != 'times'} for h in report['history']],
                   evidence=digest, dependencies=json.loads(Path('lake-manifest.json').read_text())['packages'],
                   files={p.name:sha(p) for p in sorted(dest.iterdir())})
    record(dest / 'receipt.json', receipt)
    for p in sorted(dest.iterdir()):
        print(sha(p), p.name)


def main():
    meta = identity()
    env = os.environ
    run_id = env['VERIFICATION']
    require(run_id.isdecimal() and env['GITHUB_REF'] == 'refs/heads/main', 'invalid run')
    api = 'repos/' + meta['repository']
    check = json.loads(output('gh', 'api', api + '/actions/runs/' + run_id))
    require(str(check['id']) == run_id and str(check['repository']['id']) == meta['repository_id'], 'repository')
    require(output('gh', 'api', api + '/branches/main', '--jq', '.commit.sha') == meta['commit'], 'main moved')
    evidence = OUT / 'evidence.zip'
    digest = sha(evidence)
    require(digest == env['EVIDENCE_SHA'], 'wrong evidence')
    with zipfile.ZipFile(evidence) as z:
        build = json.loads(z.read('verification.json'))
        require(build['attempt'] == env['PROOF_ATTEMPT'] and
                hashlib.sha256(z.read('report.json')).hexdigest() == build['report'], 'proof identity')
        report = json.loads(z.read('report.json'))
    meta['attempt'] = env['GITHUB_RUN_ATTEMPT']
    prepare(OUT / 'dist', meta, check, report, build, digest)


if __name__ == '__main__':
    main()
