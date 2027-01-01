"""Deliberately change one price, witness, threshold or conclusion at a time."""
from g78_controls import probes

if __name__ == '__main__':
    failure = 'Cannot find witness'
    probes('Reprice49', [
        ('if n<?34 then true else', 'if n<?40 then true else', 'Unable to apply lemma'),
        ('20-(nine_ten49 i', '19-(nine_ten49 i', 'Unable to unify')])
    probes('Extra69', [
        ('length (setminus W R)<=2.', 'length (setminus W R)<=1.', failure),
        ('length (rest49 F a b)+1<=34', 'length (rest49 F a b)+2<=34', 'Unable to unify')])
    probes('Pair69', [
        ('34+overhead49 i j <= length', '33+overhead49 i j <= length', failure)])
    probes('Cap69', [
        ('length (Meeting R F)<=47.', 'length (Meeting R F)<=46.', failure)])
    probes('Window69', [
        ('length (Meeting R F)=47.', 'length (Meeting R F)=48.', failure),
        ('GAtMost 4 68.', 'GAtMost 4 67.', failure)])
