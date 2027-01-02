"""Require an unmodified build before testing each change."""
from g78_controls import probes

if __name__ == '__main__':
    fail = 'Cannot find witness'
    probes('IntersectTickets', [
        ('number73 t=4 -> In W', 'number73 t=3 -> In W', fail),
        ('length (rest49 F a b)<n.', 'length (rest49 F a b)+1<n.', 'Unable to unify')])
    probes('Reprice72', [
        ('then 40 else 39', 'then 39 else 39', 'Unable to unify'),
        ('else star72 g h C n', 'else false', 'Unable to unify')])
    probes('Score72', [
        ('length F=72 -> In R F ->\n length (Meeting R F)=47 -> Frame',
         'length F=71 -> In R F ->\n length (Meeting R F)=47 -> Frame', fail),
        ('length (Meeting R F)<=46.', 'length (Meeting R F)<=45.', fail)])
