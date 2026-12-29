"""Read the checked ordered graphs. Recover an independent unpointed name."""
from itertools import combinations, permutations
from functools import cache
from pathlib import Path
import csv, re

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TABLE = HERE.parent/'small/PairTypes.v'
CASES = ROOT/'results/short-remaining.csv'

def members(t):
    return tuple(i for i in range(t.bit_length()) if t >> i & 1)

def profiles():
    with CASES.open() as f:
        return [tuple(map(int,t)) for t in list(csv.reader(f))[1:] if sum(map(int,t[:4]))==11]

def read_table():
    result = [()]
    for entry in re.findall(r'\[([0-9;]+)\]%N', TABLE.read_text()):
        result.append(tuple(members(int(a)) for a in entry.split(';')))
    assert len(set(result)) == len(result) == 26
    return result

TYPES = read_table()

@cache
def shape(G):
    V = sorted(set().union(*G))
    def code(p):
        f = dict(zip(V,p))
        return tuple(sorted((1<<f[i])+(1<<f[j]) for i,j in G))
    return min(map(code,permutations(range(len(V)))))

NAMES = sorted(set(map(shape,TYPES)))
assert len(NAMES) == 14
ID = [NAMES.index(shape(g)) for g in TYPES]

def transform(t, labels):
    return {frozenset((labels[i],labels[j])) for i,j in TYPES[t]}

def spectra():
    # Complete unpointed graph-type histograms, including zero, for the
    # classified high-degree exceptions on 18 points.
    doc = (HERE.parent/'zero/RepData.v').read_text()
    out = {}
    for d,count in ((15,6),(16,3)):
        section = doc.split('Definition reps'+str(d)+' ')[1].split('].')[0]
        stars = re.findall(r'\[([0-9;]+)\]%N',section)
        assert len(stars) == count
        out[d] = []
        for line in stars:
            F = list(map(int,line.split(';')))
            assert len(F) == d
            names = [shape(tuple(members(t^(1<<x)) for t in F if t>>x&1)) for x in range(17)]
            hist = tuple(names.count(k) for k in NAMES)
            assert sum(hist) == 17
            out[d].append(hist)
    return out
