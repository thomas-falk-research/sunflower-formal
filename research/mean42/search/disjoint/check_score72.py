"""Replay all pair plans, intersecting used four-point tickets."""
from collections import Counter
from check_exact46 import plans, catalogue, price, check_plan

if not __debug__:
    raise RuntimeError('assertions required')


def run():
    counts = Counter()
    raw = old = traces = 0
    for (i, j), group in plans().items():
        x, y = len(catalogue[i]), len(catalogue[j])
        short = 15 if x+y == 17 else 14
        cap = short+25
        for t, kind, masks in group:
            amount = price(i, j, t, masks)
            traces += check_plan(i, j, t, kind, masks)
            if kind == 'Rare73':
                assert amount+34 < cap
            if kind == 'All73' and amount >= cap:
                raw += 1
                small = [m for m in masks if m.bit_count() < 4]
                pairs = [m for m in small if m.bit_count() <= 2]
                full = set(masks)-set(small)
                # Old total test at 73 and the two follow-up tests.
                prev = 26+(16 if x == 7 else short)
                if amount < prev:
                    old += 1
                else:
                    assert price(i, j, t, small) < short or price(i, j, t, pairs) < int(x+y == 17)
                # Either all four-element tickets go unused or some one is used.
                options = [small]+[small+[v for v in full if v & u] for u in full]
                best = max(price(i, j, t, opt) for opt in options)
                if best < cap:
                    kind = 'Intersect'
                elif price(i, j, t, small) < short:
                    kind = 'Short73'
                    check_plan(i, j, t, kind, small)
                else:
                    kind = 'Tiny73'
                    check_plan(i, j, t, kind, pairs)
                print('Retest', i, j, t, 'price', amount, 'after intersection', best,
                      'need', cap, 'used', kind)
            counts[kind] += 1
    assert raw == 14 and old == 10
    assert sum(counts.values()) == 3926 and traces == 748839
    print('Original full plans over or at the cap', raw, 'after the order-73 changes', old)
    print('Replayed', sum(counts.values()), 'plans', traces, 'traces', sorted(counts.items()))


if __name__ == '__main__':
    run()
