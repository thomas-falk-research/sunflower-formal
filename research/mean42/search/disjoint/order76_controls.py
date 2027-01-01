"""Reject overstatements at the root, degree, charge, and cover steps."""
from g78_controls import probes

if __name__=='__main__':
    failure='Cannot find witness'
    probes('TwoSizes49',[
        ('40<=length (rest49 F a b)','41<=length (rest49 F a b)',failure)])
    probes('Floor76',[
        ('(length (Meeting v F)<=48)%nat','(length (Meeting v F)<=49)%nat',failure)])
    probes('Charge76',[
        ('24+6*profit8','24+5*profit8','not a valid ring equation')])
    probes('Order76',[
        ('41<=length (rest49 F a b)','42<=length (rest49 F a b)',failure)])
    probes('Transversal23',[
        ('cost23 L<=?length K+23','cost23 L<=?length K+22','Unable to unify'),
        ('2=>6|3=>2','2=>6|3=>1','expected to have type')])
    probes('Residual49',[
        ('length (miss R F)<=25','length (miss R F)<=24',failure)])
    probes('PayPair49',[
        ('paid_pair49 F R a b V 39','paid_pair49 F R a b V 40',failure)])
