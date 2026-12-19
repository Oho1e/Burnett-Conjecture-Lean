"""Compute axiom dependencies from all records, then replay in a fresh Lean kernel."""
from collections import defaultdict, deque
from hashlib import sha256
import json
import os
from pathlib import Path
import time
import zipfile
from run import OUT, require, record, sha, run, files, source

ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def closure(graph, axioms):
    parents = defaultdict(set)
    for n, edges in graph.items():
        for d in edges:
            require(d in graph, 'unknown dependency')
            parents[d].add(n)
    require(axioms == ALLOWED, 'unexpected axioms')
    result = defaultdict(set)
    for ax in axioms:
        queue = deque([ax])
        while queue:
            node = queue.popleft()
            if ax not in result[node]:
                result[node].add(ax)
                queue.extend(parents[node])
    return result


def index(raw, target, names):
    graph = defaultdict(set)
    axioms, base, local, pairs = set(), set(), set(), set()
    items = []
    reader = json.JSONDecoder()
    with raw.open(encoding='utf-8') as src:
        for line in src:
            first, pos = reader.raw_decode(line, 1)
            second, pos = reader.raw_decode(line, pos + 1)
            third, pos = reader.raw_decode(line, pos + 1)
            if isinstance(third, list):
                require(first not in base, 'repeated external name')
                base.add(first)
                if second == 'axiom':
                    axioms.add(first)
                graph[first].update(third)
                continue
            require(not base, 'project record after external records')
            m, n, kind = first, second, third
            require((m, n) not in pairs and kind not in {'axiom', 'opaque', 'quotient'}, 'invalid declaration')
            value, pos = reader.raw_decode(line, pos + 1)
            deps, pos = reader.raw_decode(line, pos + 1)
            require(kind != 'thm' or value is True, 'theorem has no proof')
            # Compact JSON pair of the universe parameter list and the full type DAG.
            typ = '[' + line[pos + 1:].rstrip('\r\n')
            digest = sha256(typ.encode('utf8')).hexdigest()
            graph[n].update(deps)
            pairs.add((m, n))
            local.add(n)
            items.append([m, n, kind, value, digest, deps])
    require(len(pairs) == 28500 and len(local) == 28287, 'declaration counts')
    # The inventory checks name collisions in the whole base environment.
    # Here only dependency-reachable base names are present.
    require(len(base) == 74654 and not (base & local), 'external dependency closure')
    require(set(m for m, _ in pairs) <= set(names), 'module identity')
    used = closure(graph, axioms)
    with target.open('w', encoding='utf8', newline='\n') as out:
        for m, n, k, present, digest, deps in items:
            # Each copy contributes its own references, with conservative union at name collisions.
            own = set().union(*(used[d] for d in deps))
            require(own <= ALLOWED, 'unexpected dependency')
            out.write(json.dumps([m, n, k, present, digest, sorted(own)], separators=(',', ':')) + '\n')
    return dict(records=len(pairs), names=len(local), external=len(base),
                axioms=sorted(axioms), index=sha(target))


def main():
    t = time.monotonic()
    names, _ = source()
    r = json.loads((OUT / 'report.json').read_text())
    require(r['built'] == names and r['files'] == files(names), 'project inputs')
    cmd = ['lake', '--no-cache', 'env', 'lean', '--threads=2', '--tstack=65536', '-DwarningAsError=true', '--run']
    raw, idx = OUT / 'records.jsonl', OUT / 'index.jsonl'
    args = [str(OUT / 'modules.json')]
    log = run(cmd + ['ci/Inventory.lean', *args, str(raw)], 'inventory')
    require('warning:' not in log, 'inventory produced warnings')
    require('PASS union of direct dependencies' in log and 'base collisions 3' in log and
            'direct external names 9300 external closure 74654' in log, 'incomplete traversal')
    stats = index(raw, idx, names)
    print('Checked declaration inventory', stats, flush=True)
    log = run(cmd + ['ci/Replay.lean', *args], 'replay')
    require('warning:' not in log, 'replay produced warnings')
    require('PASS kernel replay 28278 names, 216 separate proof checks' in log, 'incomplete replay')
    print('Checked kernel replay and individual duplicate proofs', flush=True)
    require(r['files'] == files(names) and source()[0] == names, 'modified project')
    stats.update(kernel_names=28278, extra_checks=216, helpers=9, elapsed=round(time.monotonic()-t, 2),
                 context=r['context'], attempt=r['attempt'], report=sha(OUT / 'report.json'))
    record(OUT / 'verification.json', stats)
    archive = OUT / 'evidence.zip'
    with zipfile.ZipFile(archive, 'x', zipfile.ZIP_DEFLATED) as z:
        for n in ['index.jsonl', 'report.json', 'verification.json', 'modules.json']:
            z.write(OUT / n, n)
    with open(os.environ['GITHUB_OUTPUT'], 'a') as f:
        print('sha=' + sha(archive), file=f)
    print('Evidence SHA-256', sha(archive))


if __name__ == '__main__':
    main()
