"""Sensitivity of the degree and conclusion in the order-band argument."""
from g78_controls import probes

if __name__ == '__main__':
    probes('Band74', [
        ('(69<=length F<=74)%nat', '(69<=length F<=75)%nat', 'Cannot find witness'),
        ('28<=mass (miss v F)).', '27<=mass (miss v F)).', 'Unable to unify')])
    probes('Capacity74', [
        ('(length (miss R F)<=27)%nat.', '(length (miss R F)<=26)%nat.', 'expected to have type'),
        ('(length (Meeting R F)<=46)%nat', '(length (Meeting R F)<=47)%nat', 'Cannot find witness'),
        ('GAtMost 4 73', 'GAtMost 4 72', 'Cannot find witness')])
