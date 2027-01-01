"""Probe degree budgets, cell size, the exact table and final meeting scores."""
from g78_controls import probes

if __name__ == '__main__':
    failure = 'Cannot find witness'
    probes('ZeroFrame', [
        ('70<=n<=72', '70<=n<=73', failure),
        ('n=69 /\\ k=26', 'n=69 /\\ k=25', failure)])
    probes('CellsNine', [('9<=mass (cell9 F b x y).', '10<=mass (cell9 F b x y).', failure)])
    probes('GroupsNine', [('take_rows F 69', 'take_rows F 70', failure)])
    probes('CostNine', [
        ('(9<=?a) &&', '(11<=?a) &&', 'Unable to unify'),
        ('[26;27;28;29;', '[27;28;29;', failure)])
    probes('ThresholdNine', [
        ('(44<=length (Meeting R F))', '(45<=length (Meeting R F))', failure),
        ('(length (miss R F)<=26)', '(length (miss R F)<=25)', failure)])
