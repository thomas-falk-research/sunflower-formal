"""Positive and negative proof controls for score-46 transport and counts."""
from g78_controls import probes

if __name__ == '__main__':
    fail = 'Cannot find witness'
    probes('MatchedTickets', [('then max x y else x+y', 'then 0 else x+y', fail)])
    probes("TicketData46", [])
    probes('Reprice46', [('31-(length', '30-(length', 'Unable to unify')])
    probes('StrongPair46', [('31<=s F R a', '30<=s F R a', fail)])
    probes("ClashPrice", [])
    probes('ClashSound', [('number73 t=4 -> live72', 'number73 t=3 -> live72', 'has type')])
    probes("ClashData", [])
    probes('SevenNine', [('length F=72 ->', 'length F=71 ->', fail),
                         ('15<=s F R c+s F R d+pair F R c d -> 1<=pair',
                          '14<=s F R c+s F R d+pair F R c d -> 1<=pair', 'has type')])
