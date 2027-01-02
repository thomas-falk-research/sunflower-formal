"""Positive and negative proof controls for score-46 transport and counts."""
from g78_controls import probes

if __name__ == '__main__':
    fail = 'Cannot find witness'
    probes('Shapes46', [('length (Meeting R F)=46 -> Frame R a b c d -> 9',
                         'length (Meeting R F)=50 -> Frame R a b c d -> 9', fail)])
    probes('Remaining46', [('length remaining46=46', 'length remaining46=45', 'Unable to unify')])
    probes('TwentySix', [('length last26=26', 'length last26=25', 'Unable to unify'),
                         ('GAtMost 4 71.', 'GAtMost 4 70.', fail)])
    probes('Sixteen', [('length last16=16', 'length last16=15', 'Unable to unify')])
    probes('SevenLeft', [('length last7=7', 'length last7=6', 'Unable to unify')])
    probes('SeventyOne', [('length F=72 ->', 'length F=71 ->', 'has type'),
                          ('GAtMost 4 71.', 'GAtMost 4 70.', fail),
                          ('UpperBound 4 3 72.', 'UpperBound 4 3 71.', 'has type')])
