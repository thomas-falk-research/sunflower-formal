"""Check the small exterior cases, the revised prices and the logical boundary."""
from g78_controls import probes


def local():
    probes('LastTwo47', [('([6;6;7;10],cnt 3 2 2 2 2 2)', '([6;6;7;10],cnt 4 2 2 2 2 2)', 'Unable to unify')])


def other():
    probes('Reprice73', [('then 42 else 41 else 40.', 'then 41 else 41 else 40.', 'Unable to unify')])
    probes('Tight73', [('s F R a=7 -> 16<=', 's F R a=7 -> 15<=', 'Cannot find witness'),
                       ('length F=73 ->', 'length F=72 ->', 'Cannot find witness')])
    probes('Exact46', [('16<=?a+c+Profiles.j p', '17<=?a+c+Profiles.j p', 'Unable to unify'),
                       ('GAtMost 4 72.', 'GAtMost 4 71.', 'Cannot find witness')])


if __name__ == '__main__':
    local()
    other()
