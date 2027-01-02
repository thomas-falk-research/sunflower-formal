"""Check the unconditional 73 proof, including its dependency and statement records."""
import argparse
import gzip
from pathlib import Path
import re

from review_threshold9 import HERE, RESULTS, inventory, run_log, stage

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[302:315]
    assert names == ('Six47 PairGoal47 PairOrbit73 OrbitData73 OrbitSound73 MaskTransfer73 '
                     'MapTickets73 LiftOrbit73 SharedNames73 Representation73 ApplyPlan73 '
                     'TwoGroups73 SeventyThree').split()
    declarations = audit[1231:1328]
    assert len(declarations) == 97
    body, libs = stage('g73', names, declarations, 15, build)
    assert libs == run_log('shapes47') | set(names)
    assert inventory('shapes47').items() <= inventory('g73').items()
    assert len(libs) == 494 and len(inventory('g73')) == 279
    with gzip.open(RESULTS/'disjoint-g73-joined.txt.gz', 'rt') as stream:
        joined = stream.read()
    queries = re.findall(r'^Check (\S+)\. Print Assumptions \1\.', (HERE/'AuditBound73.v').read_text(), re.M)
    assert len(queries) == joined.count('Closed under the global context') == 8
    assert 'Axioms:' not in joined and 'Error:' not in joined
    assert all('\n'+q.split('.')[-1]+'\n' in joined for q in queries)
    for phrase in ('length A = n /\\ NoDup A', 'In B F -> ~ SetEq A B',
                   'Uniform n F /\\ Distinct F /\\ ~ ContainsKSunflower 3 F',
                   'Uniform b F -> Distinct F -> ~ ContainsKSunflower 3 F -> (length F <= M)',
                   'Uniform n F -> Distinct F -> (length F >= m)%nat -> ContainsKSunflower k F',
                   'SetEq (inter A B) core', 'SubFamilySetEq S F /\\ KSunflower k S'):
        assert phrase in joined
    for statement in ('Regular 4 F -> length F = 74%nat -> False',
                      'GAtMost 4 73', 'UpperBound 4 3 74'):
        assert statement+'\nClosed under the global context' in body
        assert statement+'\nClosed under the global context' in joined
    assert '272823 raw overlaps, 3926 orbits, 117 shapes' in (RESULTS/'disjoint-g73-counts.txt').read_text()
    replay = (RESULTS/'disjoint-g73-replay.txt').read_text()
    assert '3926 plans 748839 traces' in replay and "('signatures', 198)" in replay
    print('Joint audit of the definitions and eight closed statements matched')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
