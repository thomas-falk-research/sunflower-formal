"""Validate the high-star graph histograms using connected components."""
from collections import Counter
from graphs import ROOT, TYPES, ID, spectra

def fingerprint(edges):
    adj={}
    for a,b in edges:
        adj.setdefault(a,set()).add(b)
        adj.setdefault(b,set()).add(a)
    assert sum(map(len,adj.values()))==2*len(edges)
    seen=set()
    parts=[]
    for x in adj:
        if x not in seen:
            stack=[x]
            degrees=[]
            while stack:
                i=stack.pop()
                if i in seen:
                    continue
                seen.add(i)
                degrees.append(len(adj[i]))
                stack.extend(adj[i]-seen)
            assert set(degrees)<={1,2}
            parts.append((len(degrees),min(degrees)==2))
    return tuple(sorted(parts))

def histogram(rows):
    names={}
    for code,edges in enumerate(TYPES):
        assert names.setdefault(fingerprint(edges),ID[code])==ID[code]
    assert len(set(names.values()))==len(names)==14
    values=[]
    for x in range(17):
        edges=[sorted(row-{x}) for row in rows if x in row]
        values.append(names[fingerprint(edges)])
    return tuple(values.count(i) for i in range(14))

def main():
    allowed=spectra()
    for d,file,expected in [(15,'nine-numeric15.txt',562),(16,'eight-numeric16.txt',51)]:
        seen=Counter()
        for line in (ROOT/'results'/file).read_text().splitlines():
            if not line.startswith('L '):
                continue
            rows=[{i for i in range(17) if int(n)&(1<<i)} for n in line.split()[1:]]
            assert len(rows)==d and all(len(row)==3 for row in rows)
            a=histogram(rows)
            assert a in allowed[d] and sum(a)==17
            seen[a]+=1
            assert a[0] and (0,)+a[1:] not in allowed[d]
        assert set(seen)==set(allowed[d]) and sum(seen.values())==expected
        print('PASS degree',d,'original links',expected,'histograms',len(seen),'REJECT missing zeros')
    # The C4 and P5 have the same number of edges but only one is a
    # degree-16 exceptional neighbour graph.
    cycle=fingerprint([(0,1),(1,2),(2,3),(3,0)])
    path=fingerprint([(0,1),(1,2),(2,3),(3,4)])
    names={fingerprint(g):i for g,i in zip(TYPES,ID)}
    for h in allowed[16]:
        i,j=names[cycle],names[path]
        assert h[i]>0 and not h[j]
        test=list(h)
        test[i]-=1
        test[j]+=1
        assert tuple(test) not in allowed[16]
    print('REJECT C4 to P5 substitution at unchanged codegree')
if __name__=='__main__':main()
