"""Reject corrupted orbit and trace certificates in the Coq checker."""
from g78_controls import probes

if __name__=='__main__':
    first='Definition plans9_9 : list plan49_type := [\n ([0;1;2;3;4;5],Rare49,[50%N]);'
    probes('OrbitData49',[
        (first,first.split('\n')[0],'Unable to unify'),
        (first,first.replace('[50%N]','[]'),'Unable to unify'),
        ('Definition autos9 : list line49 := [\n [0;1;2;3;4;5];',
         'Definition autos9 : list line49 := [\n [0;1;2;3;4;4];','Unable to unify')])
