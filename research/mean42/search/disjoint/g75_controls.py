"""Adversarial changes to the label transport, thresholds and conclusion."""
from g78_controls import probes

if __name__=='__main__':
    f='Cannot find witness'
    probes('LiftOrbit49',[
        ('nth 70 catalogue','nth 69 catalogue','Unable to unify'),
        ('prev49 p (side49 p x)=?x','prev49 p (side49 p x)=?0','Unable to unify')])
    probes('SharedNames49',[
        ('then g (side49 p x) else','then g (side49 p 0) else','incomplete proof'),
        ('x-6','x-5','Current bullet - is not finished')])
    probes('SeventyFive',[
        ('In R F -> 75<=length F','In R F -> 74<=length F','expected to have type'),
        ('length (Meeting R F)<=48','length (Meeting R F)<=47',f),
        ('GAtMost 4 75','GAtMost 4 74',f)])
