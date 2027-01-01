"""Test the root permutation and the local and global weighted inequalities."""
from g78_controls import probes


if __name__=='__main__':
    probes('Average47',[
        ('rev47 (ps F R a b c d)=ps F R d c b a',
         'rev47 (ps F R a b c d)=ps F R d b c a','Unable to unify'),
        ('<=47+gain (weights F) R','<=46+gain (weights F) R','Cannot find witness'),
        ('F<=47*mass F','F<=46*mass F','Cannot find witness')])
