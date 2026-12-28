"""Optional, unproved root restrictions. Kept separate from the certified book."""
from discover import solve
from shapes16 import canonical, FOUND


def two(z,p):
    return 15 if sum(map(bool,z))==2 else 16


def five(z,p):
    q,u = canonical(z,p)
    return 16 if (u,q) in FOUND else 15


if __name__=='__main__':
    for f,p in ((two,56),(five,0)):
        solve(f,'trial-'+f.__name__+'.json',1200,(320,320,320,p),8400)
