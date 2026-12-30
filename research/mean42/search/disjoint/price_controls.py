"""Coq conversion tests of the same checker with one change at a time."""
from pathlib import Path
from subprocess import run
import sys

if not __debug__:
    raise RuntimeError('assertions required')

prefix = """Require Import TraceCuts. Import ListNotations. Local Open Scope nat_scope.
Definition lose_fee t := OfferCut (pivot_trace t) (prior_cuts t) (paths_cut t)
 (tl (fees_cut t)) (extras_cut t) (rate_cut t).
Definition forget t := OfferCut (pivot_trace t) [] (paths_cut t)
 (fees_cut t) (extras_cut t) (rate_cut t).
Definition default_cut := OfferCut [] [] [] [] [] 1.
Definition test13 := check_cut earlier11113 13 seeds11113.
Definition test22 := check_cut earlier12122 12 seeds12122.
Definition final13 := last batch11113d default_cut.
Definition first22 := hd default_cut batch12122a.
"""
tests = [
    ('missing earlier cuts', 'test13 final13', 'test13 (forget final13)'),
    ('dropped fee', 'test22 first22', 'test22 (lose_fee first22)'),
    ('reversed dependencies', 'check_order [] book11113', 'check_order [] (rev book11113)')]


def controls(header, cases):
    for name, good, bad in cases:
        for i, value in enumerate((good, bad)):
            term = '(' + value + ')=true'
            Path('PriceControl.v').write_text(header + 'Example challenge : ' + term +
                '. Proof. exact (eq_refl true <: ' + term + '). Qed.\n')
            result = run(['coqc', *sys.argv[1:], 'PriceControl.v'], capture_output=True, text=True)
            if i:
                assert result.returncode and ('Unable to unify' in result.stderr or
                    'expected to have type' in result.stderr), result.stderr[:500]
            else:
                assert result.returncode == 0, result.stderr[:500]
        print('PASS original and REJECT mutation', name, flush=True)


if __name__ == '__main__':
    controls(prefix, tests)
