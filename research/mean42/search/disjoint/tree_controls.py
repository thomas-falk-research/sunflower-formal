"""Reject use of a future ban and an altered prefix at the tree boundary."""
from price_controls import controls
prefix = """Require Import Side0. Import ListNotations. Local Open Scope nat_scope.
Definition prefix := initial_bans 13 cut11113.
Definition moved := initial_bans 14 cut11113.
Definition old := forallb (justified prefix).
Definition wrong := forallb (justified moved).
Definition good := [[0;3;7;11;13]].
Definition first_leaf :=
 match side0 with
 | TryTrace t y n=>y
 | c=>c end.
Definition branch := plan_ok earlier11113 16 (pivot_row 15 [2;3;13]::pivot_row 13 [2;3]::seeds11113).
"""
controls(prefix, [
    ('wrong prefix length', 'old good', 'wrong good'),
    ('unjustified parent cut', 'old good', 'old ([2;3]::good)'),
    ('lost parent table', 'branch prefix first_leaf', 'branch [] first_leaf')])
