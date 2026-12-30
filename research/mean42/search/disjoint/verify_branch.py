"""Check the 11113 decision tree independently of the price generator and Coq."""
from collections import Counter
from copy import deepcopy
import json
from verify_prices import BASE, add_pivot, original, generate, row, table, rejects

if not __debug__:
    raise RuntimeError('assertions required')


def visit(node, planted, prior, tally, labels, depth):
    n = len(set().union(*planted))
    labels[n] += 1
    depth[len(planted) - 5] += 1
    prefix = frozenset(range(n))
    local = prior.copy()
    for p, child in node['children']:
        t = row(p)
        visit(child, add_pivot(planted, t), local, tally, labels, depth)
        local.add((prefix, t))
    blocks = set(map(row, node['blocks']))
    assert all(any(q & mask == p for mask, p in local) for q in blocks)
    tally.update(table('11113', planted, node, blocks.__contains__))


def main():
    tree = json.loads((BASE / 'disjoint-branch11113.json').read_text())
    f, _ = generate('11113')
    prior = {(frozenset(range(13)), t) for t in original('11113')}
    tally, labels, depth = Counter(), Counter(), Counter()
    visit(tree, f, prior, tally, labels, depth)
    assert depth.total() == labels.total() == 87
    print('Price tests by number of visible labels', sorted(labels.items()))
    print('Price tests by number of planted extras', sorted(depth.items()))
    print('Projections', tally.total(), sorted(tally.items()))
    first, child = tree['children'][0]
    # An excluded trace on a longer prefix cannot be used before that point.
    leaf = deepcopy(child['children'][0][1])
    assert not leaf['children']
    start = add_pivot(add_pivot(f, row(first)), row(child['children'][0][0]))
    for bad in (dict(leaf, blocks=leaf['blocks'] + [[0]]), dict(leaf, fees=[])):
        rejects(lambda: visit(bad, start, prior, Counter(), Counter(), Counter()))
    rejects(lambda: visit(leaf, start, set(), Counter(), Counter(), Counter()))
    print('PASS branch replay, unjustified trace, lost fees and absent prior controls')


if __name__ == '__main__':
    main()
