"""Check proof dependencies in the induction and final bound."""
from g78_controls import probes


if __name__=='__main__':
    probes('RootWalk49',[
        ('(m<=?3)', '(m<=?2)', 'Unable to unify'),
        ('(m<=?1)', '(m<=?0)', 'Unable to unify')])
    probes('Meeting49',[
        ('Theorem meeting49 : MeetingBound 4 49.', 'Theorem meeting49 : MeetingBound 4 48.',
         'Cannot find witness')])
