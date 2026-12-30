"""A positive control for pair pricing and a falsification of simultaneous liftability."""
from collections import Counter
from itertools import combinations
from joint_check import points, records, good, possible, generate, witness, rejects

if not __debug__:
    raise RuntimeError('assertions required')

def compulsory(G,Q):
    # Two width-three traces meet outside the seed union precisely when
    # the two single exterior labels are equal.
    adj = {i:set() for i,t in enumerate(Q) if len(t)==3}
    for i,j in combinations(adj,2):
        must = any(not good(r,Q[i],Q[j]) for r in G)
        assert possible('11111',Q[i],Q[j])==int(must)
        if must:
            adj[i].add(j)
            adj[j].add(i)
    return adj

def components(adj):
    todo=set(adj)
    while todo:
        current={todo.pop()}
        frontier=current
        while frontier:
            frontier=set.union(*(adj[i] for i in frontier))-current
            current |= frontier
        todo -= current
        yield current

def check():
    G,T=generate('11111')
    assert set(map(len,G))=={4}
    data=records('rotation7')
    assert len(data)==2 and {d['max_width'] for d in data}=={3,4}
    for d in data:
        Q=[points(t) for t in d['sample']]
        pool=sum(len(t)<=d['max_width'] for t in T)
        assert d['name']=='11111' and pool==d['pool']==5*d['orbits']
        assert max(map(len,Q))<=d['max_width']
        witness('11111',Q)
        rejects(lambda:witness('11111',Q[:-1]))
        rejects(lambda:witness('11111',[Q[0]]*64))
        adj=compulsory(G,Q)
        parts=list(components(adj))
        print('pool',pool,'trace widths',sorted(Counter(map(len,Q)).items()),
              'forced equalities',sum(map(len,adj.values()))//2,'components',sorted(map(len,parts)))
        assert any(len(c)>20 or len({Q[i] for i in c})<len(c) for c in parts)
        if d['max_width']==3:
            assert len(parts)==1 and len(parts[0])==64
            assert Q[2]==Q[3]=={0,1,10} and Q[4]=={0,1,11} and G[1]=={0,1,7,8}
            assert 4 in adj[2]&adj[3]
            # The three rows locally exhibit incompatible exterior assignments.
            assert not good(G[1],Q[2]|{20},Q[4]|{21})
            assert good(G[1],Q[2]|{20},Q[4]|{20})
            assert Q[2]|{20}==Q[3]|{20}
    print('PASS both relaxation witnesses, both negative controls and two lift obstructions')

if __name__=='__main__':
    check()
