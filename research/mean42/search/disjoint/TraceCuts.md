# Coq trace cuts at 69 rows

The statements [cuts11113 and cuts12122](TraceCuts.v) apply to a regular family F of 69 four-sets. The hypotheses give a numbering of the seed union by a prefix of length 13 or 12, with the following seed images present in F. Letters A,B,C in a point string denote 10,11,12.

| Consecutive widths | Seeds in intersection order | Required absent cycles | Before | Removed | After |
| --- | --- | --- | ---: | ---: | ---: |
| 11113 | 0456 0178 129A 23BC 3456 | 11111 11112 11122 11212 | 736 | 53 | 683 |
| 12122 | 0678 0129 123A 345B 4567 | 11111 11112 11113 11122 11212 | 562 | 3 | 559 |

The cycle exclusions are up to rotation and reflection. The tables count different possible preimages on the prefix, excluding the five planted rows. The counts describe necessary conditions. No extendibility of an individual surviving trace follows. The cuts apply with the displayed absence assumptions, which follow in particular for the selected cycles in [Joint](Joint.md).

## How the check works

[ProjectSix](ProjectSix.v) through [ApplySix](ApplySix.v) now take any list of excluded cycles. The original six-choice proof uses the specialization at sixrep and target12. The proof of the [price rule](Six.md) still uses the meeting bound of 50, point bound 20, triple bound 2, four-set bound 1, and exact singleton and pair bounds 10 and 3. It counts the entire family. Surpluses at planted rows increase the required total by the length of the bonus list.

To remove a trace, assume an actual member realizes it. [NewLabels](NewLabels.v) numbers its unseen points while fixing the entire existing prefix. At the resulting six planted members the integer charges force another trace from the list of earlier cuts. [CutPrice](CutPrice.v) transports this hit back to the original prefix. Its induction requires the referenced cuts to have been proved first. [TraceDomain](TraceDomain.v) then proves coverage by the seeds and the filtered pool. The finite calculations check the initial and remaining lengths and the removed entries.

The prices are in [JSON](../../results/disjoint-trace-prices.json). Run `python3 emit_cuts.py` to compare the Coq inputs and `python3 verify_prices.py` for a separate check with ordinary sets. The latter compares the deleted traces with the original 49 plus 4 and 3 from the two discovery experiments. It checks all 66,359 projections counted across tests with multiplicity, including the planted rows. The Coq proof uses the emitted charges directly. Neither the optimizer nor the original numerical experiment is a premise.

For full replay use `bash research/mean42/search/disjoint/fresh.sh` at the repository root. The disjoint-trace files in [results](../../results/) record the recursive kernel check, the assumptions review for the trace proof and the controls. Removing the prior exclusions from the last 11113 price, dropping a fee from the first 12122 price and reversing the 11113 order each cause the Coq check to fail.
