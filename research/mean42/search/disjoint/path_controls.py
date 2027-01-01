"""Positive and deliberately false Coq conversion tests for the 80-row argument."""
from price_controls import controls

prefix = """Require Import SeventyNine.
Import ListNotations. Local Open Scope nat_scope.
Definition allows a b c d e cap :=
  (a*(c+d)+b*(d+e)+c*(e+a)+d*(a+b)+e*(b+c) <=? cap).
Definition two_good_test (a b c d e:nat) :=
  ((23<=?a)&&(23<=?b)) || ((23<=?b)&&(23<=?c)) ||
  ((23<=?c)&&(23<=?d)) || ((23<=?d)&&(23<=?e)) || ((23<=?e)&&(23<=?a)).
Definition pair_test F S a b n := mult80 F S a b =? n.
Definition example80 : Family := [[0;1;4;5];[0;1;4;6];[2;3;4;7]].
Definition ap_test u v := hb example80 u v.
"""
controls(prefix, [
    ('tight upper bound on directed edges',
     'allows 20 14 16 18 12 2584', 'allows 20 14 16 18 12 2583'),
    ('diagonal threshold with only two nonconsecutive good indices',
     'two_good_test 40 24 40 22 22', 'two_good_test 40 22 40 22 22'),
    ('remove a visible label from a pair',
     'pair_test example80 [0;1;2;3] 0 1 2', 'pair_test example80 [0;2;3] 0 1 2'),
    ('allow a common disjoint neighbor',
     'ap_test [0;1;4;5] [0;1;4;6]', 'ap_test [0;1;5;6] [0;1;5;8]')])
