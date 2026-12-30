"""Local mask and arithmetic tests of the improved seven-walk charge."""
from itertools import product
def allowed(M):
    return all(not (M[t] and M[(t+d)%7]) for t in range(7) for d in (1,3))
def run():
    masks=list(filter(allowed,product((0,1),repeat=7)))
    assert len(masks)==15
    for M in masks:
        assert sum(M)<=2
        free=[1-M[z]-M[(z+3)%7]-M[(z+4)%7] for z in range(7)]
        assert min(free)>=0
        if sum(M)==2:
            z,=[i for i in range(7) if M[(i-1)%7] and M[(i+1)%7]]
            assert free[z]==1 and sum(free)==1
    print('Neighbour masks',len(masks),'including seven replacement positions')
    values=[18*69+12*(12-e)+15*e for e in range(13)]
    assert max(values)==1422<1450
    print('Charge upper bounds',values)
    # Removing the five-walk prohibition admits a three-neighbour mask.
    M=(1,0,1,0,1,0,0)
    assert not allowed(M) and all(not (M[i] and M[(i+1)%7]) for i in range(7))
    print('PASS triangle-only relaxation admits three neighbours')
if __name__=='__main__':run()
