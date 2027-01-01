"""Check the score-47 shape proof against its assumption, object and kernel records."""
import argparse
from pathlib import Path
from review_threshold9 import HERE, RESULTS, inventory, run_log, stage

if not __debug__:
    raise RuntimeError('assertions required')


def verify(build):
    roots, audit = [line[7:-1].split() for line in (HERE/'check.sh').read_text().splitlines()
                    if line.startswith(('roots=', 'audit='))]
    names = roots[299:302]
    assert names == ['TopPair47', 'Link47', 'Shapes47']
    body, libs = stage('shapes47', names, audit[1217:1231], 4, build)
    assert libs == run_log('window69') | set(names)
    assert inventory('window69').items() <= inventory('shapes47').items()
    for phrase in ('shape_at47\n', 'forced_shapes74\n', 'In (root49 F R a b c d) shapes47',
                   'length F = 74', 'length (Meeting R F) = 47'):
        assert phrase in body
    assert 'remaining 1162 shapes 123' in (RESULTS/'disjoint-shapes47-counts.txt').read_text()
    assert 'signatures 5875' in (RESULTS/'disjoint-shapes47-exterior.txt').read_text()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rebuilt', type=Path)
    verify(parser.parse_args().rebuilt)
