"""Recompile the proof modules and require specified corruptions to fail."""
from g78_controls import probes


def six():
    probes('Six47', [
        ('([5;6;6;10],cnt 3 3 2 3 2 2)', '([5;6;6;10],cnt 4 3 2 3 2 2)', 'Unable to unify')])


def data():
    probes('OrbitData73', [
        ('autos73_59 : list line73 := [[0;1;2;3;4;5;6]', 'autos73_59 : list line73 := [[0;1;2;3;4;5;5]', 'Unable to unify'),
        ('([7;7;7;7;7;7],All73,[3%N;17%N;13%N;22%N;26%N;28%N;896%N;',
         '([7;7;7;7;7;7],All73,[0%N;17%N;13%N;22%N;26%N;28%N;896%N;', 'Unable to unify')])


def goals():
    probes('PairGoal47', [('15<=?a+b+t', '16<=?a+b+t', 'Unable to unify')])
    probes('PairOrbit73', [])


def transport():
    arithmetic = 'Cannot find witness'
    probes('OrbitSound73', [('width73 i<=7.', 'width73 i<=6.', arithmetic)])
    probes('MaskTransfer73', [('number73 (project73 f L W)<=3.', 'number73 (project73 f L W)<=2.', arithmetic)])
    probes('MapTickets73', [('1<=length (rmap f (bits t))<=4', '1<=length (rmap f (bits t))<=3', arithmetic)])
    probes('LiftOrbit73', [('x<?13', 'x<?12', 'Unable to unify')])
    probes('SharedNames73', [('then n else 7.', 'then n else 6.', 'Attempt to save an incomplete proof')])
    probes('Representation73', [('seq 59 13', 'seq 59 12', 'Unable to unify')])
    probes('ApplyPlan73', [('number73 (project73 f L W)<=2', 'number73 (project73 f L W)<=1', arithmetic)])
    probes('TwoGroups73', [('length F=74 ->', 'length F=73 ->', arithmetic),
                           ('1<=pair F R c d', '0<=pair F R c d', arithmetic)])
    probes('SeventyThree', [('GAtMost 4 73', 'GAtMost 4 72', arithmetic),
                            ('UpperBound 4 3 74', 'UpperBound 4 3 73', 'expected to have type')])


if __name__ == '__main__':
    six()
    goals()
    data()
    transport()
