"""Check both the number of charged traces and the independent-set cap."""
from g78_controls import probes

if __name__ == '__main__':
    probes('MissTickets', [
        ('length V+length D<=34+', 'length V+length D<=33+', 'Cannot find witness'),
        ('b))<=3 -> length', 'b))<=4 -> length', 'Cannot find witness')])
