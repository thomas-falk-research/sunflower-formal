"""Negative checks for the reverse test, the price proof and the final counts."""
from g78_controls import probes


if __name__=='__main__':
    probes('Reverse77',[
        ('limited78 k P B -> 11+k<=mass P','limited78 k P B -> 10+k<=mass P','Cannot find witness'),
        ('Z.max 11 (c (Z.of_nat t))','Z.max 10 (c (Z.of_nat t))','Cannot find witness')])
    probes('Five77',[('assert (X:27<=directed','assert (X:28<=directed','Not convertible')])
    probes('Count77',[('length codes77=133%nat','length codes77=132%nat','Unable to unify')])
