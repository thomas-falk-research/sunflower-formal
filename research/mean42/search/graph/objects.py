"""Compare a completed replay with the proof objects of the recorded toolchain."""
from pathlib import Path
import csv, hashlib
BASE=Path(__file__).resolve().parents[2]
ROOT=BASE.parents[1]

def load(name):
    with (BASE/'results'/(name+'-objects.csv')).open() as f:
        header,*rows=csv.reader(f)
    assert header==['module_path','sha256'] and len(dict(rows))==len(rows)
    return dict(rows)

def main():
    old=load('eleven')
    new=load('graph')
    assert len(old)==349 and len(new)==377 and old.items()<=new.items()
    generated=(BASE/'results/eleven-objects.log').read_text().splitlines()
    actual={'generated/'+key:digest for digest,key in (v.split() for v in generated)}
    assert len(actual)==len(generated)==171
    for p in new:
        if not p.startswith('generated/'):
            actual[p]=hashlib.sha256((ROOT/p).read_bytes()).hexdigest()
    errors=sorted(k for k in set(new)|set(actual) if new.get(k)!=actual.get(k))
    assert not errors,errors
    print('PASS 349 previous and 28 additional proof object digests')

if __name__=='__main__':main()
