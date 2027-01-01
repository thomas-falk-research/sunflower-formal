"""Weaken the graph inputs, disturb the charge, and overstate the final bound."""
from g78_controls import probes

if __name__=='__main__':
    f='Cannot find witness'
    probes('FrameBound77',[
        ('meeting49 F v','meeting50 F v',f),
        ('average47 _ U D N','average48 _ U D N',f)])
    probes('Charge77',[('42+8*profit8','42+7*profit8','not a valid ring equation')])
    probes('Prices77',[('2310+2*(r+s+t+u+v)<=?', '2233+2*(r+s+t+u+v)<=?', 'Unable to unify')])
    probes('SeventySix',[('GAtMost 4 76','GAtMost 4 75',f)])
