# Charging the excess of the 11213 cycle

This is an exact finite calculation and a hand argument. The unrestricted Coq reduction still has eight choices. The improvement here applies to the extremal choice of cycle in [the earlier experiment](Experiments.md#extremal-cycle-selection-and-sixth-row-tests). It does not prohibit a second cycle of this type. No solver status is used.

Choose a cycle of minimum sum of intersection widths, breaking ties by the **largest** canonical string. Canonicalization takes the smallest rotation or reflection. The [previous prices](../../results/disjoint-hand50.jsonl) together with the now proved MeetingBound 4 50 leave eight extremal choices, as checked by mincheck.py. Suppose 11213 is the chosen string. Write its five rows in intersection order using the following labels.

    A = {0,5,6,7}       B = {0,1,8,9}       C = {1,2,3,10}
    D = {2,3,4,11}      E = {4,5,6,7}

## The two units

For each row count its meetings with A, B, C, D and add one for each of the following triples it contains.

    {0,8,9}   {2,3,4}   {2,4,10}   {3,4,10}

The total is at most 4·50 + 4·2 = 208, by Graph50.meeting50 and the triple codegree bound. On the five seeds the counts are 2, 4, 3, 3, 2 respectively.

Each of the 64 remaining rows has an exact trace of size two through four on the twelve labels. The trace cannot make a sunflower with two seeds. It cannot make a better cycle with any four seeds. These tests depend only on the trace, since no exterior point occurs in a seed. mincheck.generate tries every subset and tests all cyclic orders of any candidate cycle. Among the resulting 559 traces the counts are 3 on 300, 4 on 256, and 5 on three. Thus at least 14 + 3·64 = 206 is required.

Let the excess be the count minus three on each additional row. Assign excess zero to seed rows. The sum W of excesses is at most two. Every term is nonnegative.

## The singleton cells at B

For x in B, let s(x) count rows meeting B in just x and let w(x) be their summed excess. The test gives

    s(0) ≤ 9 + w(0)       s(1) ≤ 8 + w(1)
    s(8) ≤ 8 + w(8)       s(9) ≤ 8 + w(9).

To check this, delete x from the singleton cell. Its triples are regular and pairwise intersecting, since a disjoint pair with B would give a sunflower before deletion. The catalogue theorem gives size at most ten. Only zero-based catalogue indices 70 and 71, at sizes nine and ten, can violate the displayed bounds. Both have support six. Each of these six labels projects either to one of the eight visible labels outside B or to a fresh point. The visible part is injective and exterior labels remain distinct. At x = 0 the cell must include A, and at x = 1 it must include C.

[slack11213.py](slack11213.py) enumerates all 93,289 partial injections per catalogue entry by choosing the visible domain first. A second enumeration assigns individual points in degree order and immediately checks completed rows using ordinary sets. Both require each projection to be either an appropriate seed or among the 559 traces. They ignore further conflicts, so rejection is safe. Both agree on every injection count at costs zero through two. At x = 1 neither size is possible. At x = 0 size ten is impossible. At x = 8 or 9 size nine costs at least one and size ten at least two. These implications use W ≤ 2.

## A one-unit contradiction

The four cells are disjoint, so subtracting W from the meetings at B pays for all these excesses. Use the ordinary local profile at B from Ceiling and Ranking. For m marked points, the marked singleton counts after adjustment sum to at most 8m + 1 if m is positive and zero otherwise. For each unmarked point use Ranking.quota_bound, at most six if its meeting part in the link has size at least ten and seven otherwise. There is no need to identify where label 0 sits in the ordering by marks.

The profile replay adds the root, all exact pair cells and all triple cells to these bounds. The maximum is 47 for **each** of the five possible numbers of marks. Removing the six-row discount would allow 51 in the unmarked case. The [transcript](../../results/disjoint-slack11213.txt) gives every count.

Consequently the total price minus W is at most 3·50 + 47 + 4·2 = 205. It equals 206 by construction. This removes 11213 as an extremal choice. The remaining choices under this computational argument are

    11111   11112   11113   11122   11212   11222   12122

For a formal proof one still needs to connect the extremal selection, the trace test, partial injections and adjusted score calculation to actual families in Coq. The only unconditional cycle reduction claimed here as Coq-verified is the eight-type one.
