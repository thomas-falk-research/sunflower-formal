"""The discount needs different rows, and a proposed configuration must pass the trace test."""
from g78_controls import probes

if __name__ == '__main__':
    probes('MixedCover46', [
        ('s F R i<=6.\nProof.\n intros U I NP', 's F R i<=5.\nProof.\n intros U I NP', 'Cannot find witness'),
        ('In A F -> In D F -> A<>D ->', 'In A F -> In D F -> A=A ->', 'congruence failed')])
    probes('LocalBases46', [
        ('[0;1;7;8];[0;1;7;9];', '[0;1;7;9];', 'Unable to unify'),
        ('[0;3;4;5];[0;3;4;6]', '[0;3;4;5];[0;3;4;5]', 'Unable to unify')])
