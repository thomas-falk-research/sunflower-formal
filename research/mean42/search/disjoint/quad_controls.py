"""Run paired positive and negative Coq controls on the four-row proof."""
from price_controls import controls

prefix = """Require Import Rounds11122 QuadMatch.
Import ListNotations. Local Open Scope nat_scope.
Definition empty_bid := Bid [] 0 [] [] 1 [] [] [].
Definition probe := hd empty_bid bids11122_0.
Definition first := planted base11122 ++ extras probe.
Definition corrupted := Bid (extras probe) (more probe) [] (refunds probe)
 (unit4 probe) (tests2 probe) (tests4 probe) (uses probe).
Definition cert := batch4 base11122.
Definition table := [first].
Definition identity := seq 0 17.
Definition term := complete4 base11122 table [identity] [extras probe].
"""
controls(prefix, [
    ('repeated point in relabeling', 'moves first first identity', 'moves first first (0::identity)'),
    ('empty weight table', 'cert [] [probe]', 'cert [] [corrupted]'),
    ('missing earlier round', 'cert db11122_0 [hd empty_bid bids11122r1]',
     'cert [] [hd empty_bid bids11122r1]'),
    ('missing coverage word', 'term [2%N]', 'term []'),
    ('wrong representative', 'term [2%N]', 'term [18%N]')])
