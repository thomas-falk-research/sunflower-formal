"""Check the endpoint and common-star thresholds by weakening each premise."""
from g78_controls import probes

if __name__ == '__main__':
    failure = 'Cannot find witness'
    probes('NineContact', [
        ('9<=length P -> small_trace77', '8<=length P -> small_trace77', 'Found no subterm'),
        ('12<=length B -> 9<=length Q', '12<=length B -> 8<=length Q', 'expected to have type')])
    probes('RingNine', [
        ('3<=length T ->', '2<=length T ->', failure),
        ('11<=length E+length H', '10<=length E+length H', failure)])
