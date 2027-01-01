"""Check the new thresholds against deliberately damaged proofs or tables."""
from g78_controls import probes


if __name__=='__main__':
    arithmetic='Cannot find witness'
    probes('Relay',[('7 <= length P -> universal78 P x','6 <= length P -> universal78 P x','expected to have type')])
    probes('PairLock',[('19<=length P+length X','18<=length P+length X',arithmetic),
                       ('9<=length P /\\ joined80','8<=length P /\\ joined80','expected to have type')])
    probes('WTable',[('19<=?a+c','21<=?a+c','Unable to unify'),
                     ('7<=?e','9<=?e','Unable to unify')])
