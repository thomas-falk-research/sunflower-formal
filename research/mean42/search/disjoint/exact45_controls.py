"""Check strict price bounds and the remaining hypothesis at order 71."""
from g78_controls import probes

if __name__ == '__main__':
    fail = 'Cannot find witness'
    probes('Reprice71', [('clash_price46 g h C <? 25+z', 'clash_price46 g h C <? 24+z', 'Unable to unify')])
    probes('Groups71', [('25+load46 i j<=length', '24+load46 i j<=length', fail)])
    probes('Shapes71', [('two_groups71 F R a b c d : Regular 4 F -> length F=71',
                         'two_groups71 F R a b c d : Regular 4 F -> length F=70', fail)])
    probes('Exact45', [('length (Meeting R F)<=45.', 'length (Meeting R F)<=44.', fail),
                       ('length (Meeting R F)=45.', 'length (Meeting R F)=44.', fail),
                       ('GAtMost 4 70.', 'GAtMost 4 69.', fail)])
