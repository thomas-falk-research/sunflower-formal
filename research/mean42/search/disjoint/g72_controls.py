"""Compile each genuine source before testing damaging changes in isolation."""
from g78_controls import probes

if __name__ == '__main__':
    fail = 'Cannot find witness'
    mismatch = 'has type'
    probes('NearFrame', [('3*k-mass F<=mass (corners', '3*k-mass F+1<=mass (corners', fail)])
    probes('FrameCells', [('a+b+c+d+x+y+z+t=3.', 'a+b+c+d+x+y+z+t=4.', fail)])
    probes('FrameWings', [('14<=mass Q ->', '13<=mass Q ->', fail)])
    probes('FrameLocks', [('a+b+c+d+e+f+g+h=3 ->', 'a+b+c+d+e+f+g+h=4 ->', fail),
                          ('19<=?size_atH', '20<=?size_atH', 'Unable to unify')])
    probes('FrameGroups', [('3*mass F-8*k<2*(3*k-mass F) ->',
                            '3*mass F-8*k<=2*(3*k-mass F) ->', fail)])
    probes('FrameCost', [('then negb (passes9', 'then (passes9', 'Unable to unify')])
    probes('SeventyTwo', [('length F=73 ->', 'length F=72 ->', fail),
                          ('GAtMost 4 72.', 'GAtMost 4 71.', fail),
                          ('UpperBound 4 3 73.', 'UpperBound 4 3 72.', mismatch)])
