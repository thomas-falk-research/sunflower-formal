"""Check failure on a missing count shape, underpriced cover and wrong orders."""
from g78_controls import probes

if __name__ == '__main__':
    probes('TopPair47', [
        ('([6;6;6;6],cnt 3 3 3 3 3 3)', '([6;6;6;6],cnt 3 3 3 3 3 2)', 'Unable to unify')])
    probes('Link47', [
        ('<? need47 (nine_ten49 i) (nine_ten49 j)',
         '<? need47 (nine_ten49 i) (nine_ten49 j)-1', 'Unable to unify')])
    probes('Shapes47', [
        ('paired47 F R a b c d : Regular 4 F -> In R F -> 72<=length F ->',
         'paired47 F R a b c d : Regular 4 F -> In R F -> 69<=length F ->', 'Cannot find witness'),
        ('length F=74 ->', 'length F=73 ->', 'expected to have type')])
