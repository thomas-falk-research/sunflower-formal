"""Positive controls and corruptions for the 79-row exclusion."""
from price_controls import controls

prefix = """Require Import SeventyEight.
Import ListNotations. Local Open Scope Z_scope.
Definition listed79 a b c d e := possible79 a b c d e && cases79 a b c d e.
Definition first79 a b c d e := negb (possible79 a b c d e) || (a =? 12).
Definition demo79 : Family := [[0;1;2;3];[4;5;6;7]]%nat.
Definition ncheap r n := mass (cheap79 demo79 [r]) =? n.
"""
controls(prefix, [
    ('change the middle sizes', 'listed79 12 18 16 14 19', 'listed79 12 18 17 13 19'),
    ('suppress the reflected option', 'first79 12 18 15 15 19', 'first79 15 18 12 19 15'),
    ('one meeting versus two', 'ncheap [0;1;2;8]%nat 1', 'ncheap [0;1;4;8]%nat 1'),
    ('lose a second incidence', 'twice79 demo79 [0;4;8;9]%nat', 'twice79 demo79 [0;10;8;9]%nat')])
