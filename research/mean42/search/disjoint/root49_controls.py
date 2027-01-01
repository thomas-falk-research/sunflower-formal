"""Weaken separate conditions, after checking the unmodified files."""
from g78_controls import probes


if __name__=='__main__':
    probes('RootSearch49',[
        ('cover49 4 F U','cover49 3 F U','Unable to unify'),
        ('8<=?nth t S 0','9<=?nth t S 0','Unable to unify'),
        ('if supports49 S F then true','if supports49 S F then false','Unable to unify')])
    probes('RootEnds49',[
        ('if snd t then 1+k else 2+k','if snd t then 1+k else 1+k','Cannot find witness')])
