"""Use a support that is too short and identify two attaching points."""
from g78_controls import probes

if __name__=='__main__':
    probes('Lock49',[
        ('(seq 8 6)', '(seq 8 5)', 'Unable to unify'),
        ('(0::t) (1::u)) E)', '(0::t) (0::u)) E)', 'Unable to unify')])
