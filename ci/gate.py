"""Reject incomplete checks, mismatched transfers or an unverified commit."""
import json
import os
import zipfile
from hashlib import sha256
from run import OUT, require, sha, source, identity, JOBS, expected_files


def validate(needs, artifact, context, names):
    order = ['build1', 'build2', 'build3', 'proofs']
    require(set(needs) == set(order), 'missing prerequisite')
    for job in needs.values():
        require(job['result'] == 'success', 'unsuccessful prerequisite')
    require(sha(artifact) == needs['proofs']['outputs']['sha'], 'evidence digest')
    with zipfile.ZipFile(artifact) as z:
        require(sorted(z.namelist()) == ['index.jsonl', 'modules.json', 'report.json', 'verification.json'], 'evidence set')
        stats = json.loads(z.read('verification.json'))
        r = json.loads(z.read('report.json'))
        require(sha256(z.read('report.json')).hexdigest() == stats['report'], 'report digest')
        require(sha256(z.read('index.jsonl')).hexdigest() == stats['index'], 'index digest')
        require(r['built'] == names == json.loads(z.read('modules.json')), 'coverage')
        require(set(r['files']) == expected_files(names), 'file inventory')
        require(r['context'] == stats['context'] == context, 'wrong checkout')
        require(r['job'] == 'proofs' and len(r['history']) == 4, 'incomplete history')
        require(r['attempt'] == stats['attempt'] == needs['proofs']['outputs']['attempt'], 'proof attempt')
        upstream = ''
        for job, part in zip(order, r['history']):
            require(part['job'] == job and part['upstream'] == upstream, 'invalid transfer')
            require(part['attempt'] == needs[job]['outputs']['attempt'], 'attempt mismatch')
            require((part['start'], part['end']) == JOBS[job][:2], 'wrong interval')
            require(type(part.get('warnings')) is int and part['warnings'] == 0, 'missing warning count or nonzero warnings')
            upstream = needs[job]['outputs']['sha']
            require(len(upstream) == 64, 'missing digest')
        require([stats[k] for k in ('records','names','kernel_names','extra_checks','helpers')] ==
                [28500,28287,28278,216,9], 'invalid counts')
        require(set(stats['axioms']) == {'propext','Classical.choice','Quot.sound'}, 'axiom closure')
        return stats


if __name__ == '__main__':
    needs = json.loads(os.environ['JOB_RESULTS'])
    result = validate(needs, OUT / 'evidence.zip', identity(), source()[0])
    print('Verified checkout', result['context'])
    print('Archive SHA-256', sha(OUT / 'evidence.zip'))
