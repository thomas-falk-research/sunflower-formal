"""Mutation controls using the definitions in the proof."""
from price_controls import controls

prefix = """Require Import ElevenCut.
Import ListNotations. Local Open Scope nat_scope.
Definition sample11 : Family := [[0;1;4;5];[0;1;4;6];[2;3;4;7]].
Definition tail_count S n := length (tails22 sample11 S 0 1) =? n.
Definition lost11 n := Z.eqb (lack [[0;1];[1;2]] [[2;3];[5;6]]) n.
"""
controls(prefix, [
    ('remove a point of the shared pair', 'tail_count [0;1;2;3] 2', 'tail_count [0;2;3] 2'),
    ('miscount meetings', 'lost11 1%Z', 'lost11 2%Z')])
