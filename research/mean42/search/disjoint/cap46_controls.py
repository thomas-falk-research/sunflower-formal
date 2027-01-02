"""Test the critical inequalities for the score-47 exclusion at order 69."""
from g78_controls import probes

if __name__ == '__main__':
    fail = 'Cannot find witness'
    probes('PriceAt69', [('33+amount72 g h C <? 22+z', '34+amount72 g h C <? 22+z', 'Unable to unify')])
    probes('SecondGroup', [('length (rest49 F a b)+1<=34+', 'length (rest49 F a b)+2<=34+', 'Unable to unify')])
    probes('DemandAt69', [('22+load69 i j<=length', '21+load69 i j<=length', fail),
                          ('two_groups_at69 F R a b c d : Regular 4 F -> 69<=length F',
                           'two_groups_at69 F R a b c d : Regular 4 F -> 68<=length F', 'has type')])
    probes('Cap46', [('32<=s F R a+s F R b+', '31<=s F R a+s F R b+', fail),
                     ('forall R,In R F -> length (Meeting R F)<=46.',
                      'forall R,In R F -> length (Meeting R F)<=45.', fail)])
