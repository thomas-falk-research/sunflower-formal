"""Reject erroneous conclusions and frame and meeting bounds."""
from g78_controls import probes

if __name__=='__main__':
    f='Cannot find witness'
    probes('At75',[
        ('47.\nProof.', '46.\nProof.', f),
        ('75<=length F ->\n length (Meeting R F)=48',
         '74<=length F ->\n length (Meeting R F)=48',f)])
    probes('Exchange75',[
        ('t v) F<=1.', 't v) F<=0.',f),
        ('t) F<=10.', 't) F<=9.',f)])
    probes('Edges75',[
        ('a<>b -> f a+f b<=tally f L.', 'a<>b -> 1+f a+f b<=tally f L.',f)])
    probes('Cells75',[
        ('mass (miss y F)-75.', 'mass (miss y F)-74.',f)])
    probes('SeventyFour',[
        ('GAtMost 4 74','GAtMost 4 73',f),
        ('UpperBound 4 3 75','UpperBound 4 3 74','expected to have type')])
