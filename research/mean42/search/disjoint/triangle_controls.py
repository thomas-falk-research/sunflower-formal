"""Check that incomplete triangle databases and maps fail Coq conversion."""
from price_controls import controls

prefix = """Require Import TriLimit11212 TriLimit11112.
Import ListNotations. Local Open Scope nat_scope.
Definition db := result4 base11212 bids11212tri.
Definition coverage := check_tri base11212 2 db.
Definition control := nth 3 bids11112tri (Bid [] 0 [] [] 1 [] [] []).
Definition prices prior := batch4 base11112 prior [control].
"""
controls(prefix, [
    ('missing last support', 'coverage tri_maps11212 tri_steps11212',
     'coverage tri_maps11212 (removelast tri_steps11212)'),
    ('unavailable label maps', 'coverage tri_maps11212 tri_steps11212',
     'coverage [] tri_steps11212'),
    ('missing triangle pivot', 'prices early11112', 'prices []')])
