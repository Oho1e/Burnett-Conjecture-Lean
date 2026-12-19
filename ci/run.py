"""Build an exact interval of the import order, with content-checked transfers."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time
import zipfile

SOURCE = '4f1bae7b97a5815e43d23d865928e3653a4b5d86464c8f249231387eed32a7cb'
ROOT = 'AnalysisFormalization'
OUT = Path('.ci-run')
BUILD = Path('.lake/build')
JOBS = {'probe1': (0, 22, ''), 'probe2': (22, 27, 'probe1'),
        'build1': (0, 732, ''), 'build2': (732, 1550, 'build1'),
        'build3': (1550, 2294, 'build2'), 'proofs': (2294, 2294, 'build3')}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def output(*args):
    return sp.check_output(args, text=True).strip()


def record(path, value):
    path.write_text(json.dumps(value, sort_keys=True, separators=(',', ':')) + '\n')


def source():
    files = [Path(x) for x in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json', ROOT + '.lean']]
    files += list(Path(ROOT).rglob('*.lean'))
    manifest = ''.join(sorted(f'{sha(p)}  {p.as_posix()}\n' for p in files))
    # The manifest is ordered by relative path.
    manifest = ''.join(sorted(manifest.splitlines(True), key=lambda l: l[66:]))
    require(len(files) == 2297 and hashlib.sha256(manifest.encode()).hexdigest() == SOURCE, 'source identity')
    names = re.findall(r'^public import (\S+)', Path(ROOT + '.lean').read_text(), re.M) + [ROOT]
    require(len(names) == len(set(names)) == 2294, 'unexpected import order')
    seen, roots = set(), []
    for name in names:
        text = Path(name.replace('.', '/') + '.lean').read_text()
        require(text.startswith('module\n'), 'missing module header: ' + name)
        deps = set(re.findall(r'^public import\s+(\S+)', text, re.M))
        require(all(n.startswith('Mathlib.') or n in seen for n in deps), 'invalid dependency')
        if len(seen) == 22:
            require({names[10], names[21]} <= deps, 'no test boundary')
        roots.append(deps - seen)
        seen.add(name)
    return names, roots


def identity():
    env = os.environ
    commit = output('git', 'rev-parse', 'HEAD')
    require(commit == env['GITHUB_SHA'] == env['EXPECTED_HEAD'], 'unexpected checkout')
    return dict(commit=commit, tree=output('git', 'rev-parse', 'HEAD^{tree}'),
                repository=env['GITHUB_REPOSITORY'], repository_id=env['GITHUB_REPOSITORY_ID'],
                event=env['GITHUB_EVENT_NAME'], run=env['GITHUB_RUN_ID'],
                workflow=env['GITHUB_WORKFLOW_SHA'], source=SOURCE,
                toolchain=sha('lean-toolchain'), dependencies=sha('lake-manifest.json'))


def expected_files(names):
    paths = set()
    for n in names:
        k = n.replace('.', '/')
        for suffix in ('.olean', '.olean.server', '.olean.private', '.ilean', '.ir', '.ir.sig'):
            obj = 'lib/lean/' + k + suffix
            paths.update((obj, obj + '.hash'))
        paths.add('lib/lean/' + k + '.trace')
        paths.update('ir/' + k + x for x in ('.c', '.c.hash'))
    return paths


def objects():
    return {x.relative_to(BUILD / 'lib/lean').as_posix()[:-6].replace('/', '.')
            for x in (BUILD / 'lib/lean').rglob('*.olean')}


def files(names):
    return {k: sha(BUILD / k) for k in sorted(expected_files(names))}


def restore(archive, digest, previous, names, context):
    require(sha(archive) == digest, 'archive digest mismatch')
    with zipfile.ZipFile(archive) as z:
        keys = expected_files(names)
        require(len(z.namelist()) == 1 + len(keys) and set(z.namelist()) == keys | {'report.json'}, 'archive inventory')
        report = json.loads(z.read('report.json'))
        require(report['context'] == context and report['job'] == previous, 'wrong origin')
        require(report['attempt'] == os.environ['UPSTREAM_ATTEMPT'] and
                0 < int(report['attempt']) <= int(os.environ['GITHUB_RUN_ATTEMPT']), 'wrong attempt')
        require(report['built'] == names and set(report['files']) == keys, 'coverage mismatch')
        for k in sorted(keys):
            dest = BUILD / k
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(k) as src, dest.open('xb') as dst:
                shutil.copyfileobj(src, dst)
            require(sha(dest) == report['files'][k], 'corrupt member')
        return report


def run(cmd, label):
    with (OUT / (label + '.log')).open('wb') as f:
        status = sp.call(cmd, stdout=f, stderr=sp.STDOUT)
    log = (OUT / (label + '.log')).read_text(errors='replace')
    if status:
        lines = [s for s in log.splitlines() if re.search(r'warning|error|failed|fatal|exception|mismatch|no space', s, re.I)]
        for line in (lines or log.splitlines())[-12:]:
            msg = re.sub(r'(\S+@|https?://|/home/|gh[pousr]_|github_pat_)\S+', '[redacted]', line[:320])
            print('diagnostic |', msg.replace('::', ': :'))
        raise ValueError(f'{label} exited {status}')
    return log


def deps(roots):
    require('4.36.0' in output('lean', '--version') and
            '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9' in output('lean', '--version'), 'compiler identity')
    packages = json.loads(Path('lake-manifest.json').read_text())['packages']
    require(len(packages) == 9, 'package count')
    for package in packages:
        dest = Path('.lake/packages') / package['name']
        if not dest.exists():
            sp.check_call(['git', 'init', '-q', str(dest)])
            run(['git', '-C', str(dest), 'remote', 'add', 'origin', package['url']], 'origin')
            for i in range(3):
                try:
                    run(['git', '-C', str(dest), 'fetch', '--quiet', '--depth=1', 'origin', package['rev']], 'fetch')
                    break
                except ValueError:
                    if i == 2:
                        raise
                    time.sleep(5)
            run(['git', '-C', str(dest), 'checkout', '-q', '--detach', package['rev']], 'checkout')
    print('Retrieving', len(roots), 'direct library imports', flush=True)
    run(['lake', '--no-cache', 'exe', 'cache', 'get', *sorted(roots)], 'dependencies')
    for p in packages:
        dest = str(Path('.lake/packages') / p['name'])
        require(output('git', '-C', dest, 'rev-parse', 'HEAD') == p['rev'], 'dependency revision')
        require(not output('git', '-C', dest, 'status', '--porcelain', '-uno'), 'modified dependency')
    require(sha('lake-manifest.json') == '2909786093799f52c606190102142a5768c63fd43620c6634bfac655a9000f35', 'manifest change')
    print('Checked all dependency revisions. Available disk MiB', shutil.disk_usage('.').free // 2**20, flush=True)


def build(step, names, start, end):
    done = set(names[:start])
    warnings, times = 0, {}
    for i in range(start, end, 100):
        group = names[i:min(i + 100, end)]
        cmd = ['lake', '--no-cache', '--no-ansi', '--wfail', '--fail-fast', '--rehash', 'build']
        if group[-1] != ROOT:
            cmd.extend('+' + n for n in group)
        log = run(cmd, 'compile-' + str(i))
        built = re.findall(r'\bBuilt (AnalysisFormalization(?:\.[\w]+)*)(?=\s|$)', log, re.M)
        require(len(built) == len(group) and set(built) == set(group), 'missing or repeated build at ' + str(i + 1))
        for line in log.splitlines():
            m = re.search(r'\bBuilt (AnalysisFormalization[\w.]*) \(([^)]+)\)', line)
            if m:
                times[m[1]] = m[2]
        warnings += sum(l.startswith('warning:') for l in log.splitlines())
        require(warnings == 0, 'compilation produced warnings')
        done.update(group)
        require(objects() == done, 'object inventory')
        for n in group:
            setup = BUILD / 'ir' / (n.replace('.', '/') + '.setup.json')
            if setup.is_file():
                setup.unlink()
        print(step, 'checked', len(done), 'modules; free MiB', shutil.disk_usage('.').free // 2**20, flush=True)
    return warnings, times


def execute(step):
    OUT.mkdir(exist_ok=True)
    before = time.monotonic()
    start, end, previous = JOBS[step]
    names, roots = source()
    context = identity()
    require(not BUILD.exists(), 'nonempty initial build directory')
    deps(set().union(*roots[:end]))
    require(not objects(), 'unexpected initial project modules')
    history = []
    if previous:
        prev = restore(OUT / 'incoming.zip', os.environ['UPSTREAM_SHA'], previous, names[:start], context)
        require(objects() == set(names[:start]), 'restore incomplete')
        history = prev['history']
    t = time.monotonic()
    warnings, times = build(step, names, start, end)
    if previous:
        require(files(names[:start]) == prev['files'], 'restored files changed')
    require(source()[0] == names and context == identity(), 'input mutation')
    require(not output('git', 'status', '--porcelain', '-uno'), 'modified checkout')
    attempt = os.environ['GITHUB_RUN_ATTEMPT']
    info = dict(job=step, attempt=attempt, start=start, end=end, warnings=warnings,
                build_seconds=round(time.monotonic()-t, 2), elapsed=round(time.monotonic()-before, 2),
                upstream=os.environ.get('UPSTREAM_SHA', ''), times=times)
    report = dict(context=context, job=step, attempt=attempt, built=names[:end],
                  files=files(names[:end]), history=history + [info])
    record(OUT / 'report.json', report)
    record(OUT / 'modules.json', names)
    print('Checked', step, 'warnings', warnings, 'elapsed', info['elapsed'], flush=True)
    # The proofs job produces a different archive, but its download also needs the attempt.
    with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
        print('attempt=' + attempt, file=f)
    if step == 'proofs':
        return
    bundle = OUT / 'bundle.zip'
    with zipfile.ZipFile(bundle, 'x', zipfile.ZIP_DEFLATED, compresslevel=2) as z:
        z.write(OUT / 'report.json', 'report.json')
        for k in report['files']:
            z.write(BUILD / k, k)
    with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
        print('sha=' + sha(bundle), file=f)
    print('Archive bytes', bundle.stat().st_size, 'SHA-256', sha(bundle))


if __name__ == '__main__':
    execute(sys.argv[1])
