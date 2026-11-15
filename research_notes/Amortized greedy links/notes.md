# Additive greedy-link budgets: a first research experiment

2026-11-15. This is research toward the unchanged Erdős–Rado conjecture.
**No solution, general upper-bound improvement, exhaustive prior-art check,
or publication-readiness claim is made.** The result below is a hand proof
and an exact-arithmetic experiment, not a new Coq-checked theorem.

## Target and candidate

The target remains `Conjecture.sunflower_conjecture` in
`coq/Conjecture.v`, with constants independent of uniformity. We investigate
its three-petal special case first; this would not by itself prove the
all-petal statement.

For a nonempty distinct n-uniform 3-sunflower-free family F, repeatedly
choose a maximum-degree point, restrict to members containing it, and
delete it. Let N_i be the successive family sizes and rho_i=N_i/N_(i+1).
Resolve degree ties by the least point label. After n steps the family is
the singleton containing the empty set, so

    product_i rho_i = |F|.

Links preserve uniformity, distinctness and sunflower-freeness. The identity
is already the premise of `coq/StarDefect.v` and `rust/src/ratio.rs`.

An **unproved sufficient hypothesis** is a universal additive budget

    sum_i rho_i <= C n.

AM–GM would then give |F| <= C^n. Rounding C up to an integer gives the
constant required by `sunflower_conjecture_k_3`. This implication is an
elementary hand argument; it assumes the budget for every qualifying
family and every n. No such universal budget is proved here. It is stronger
than the logarithmic budget directly equivalent to the desired exponential
bound. Choosing C from a finite experiment would not prove it.

The question here is whether the known substitution tower already defeats
this candidate. Previous work proves that this tower defeats a constant
bound on a single rho. That is not a refutation of an additive budget.

## Exact result for the existing substitution tower

Let T_0 be a singleton one-set family. Let T_k be the substitution of
T_(k-1) into each point of the following existing ten-triple seed H:

    012, 013, 024, 134, 234, 125, 035, 235, 045, 145.

Use six consecutive, disjoint blocks in increasing label order at every
node. H is intersecting and 3-sunflower-free. Its closure under this
substitution is already proved in `coq/SubstitutionFree.v`. Consequently
T_k has uniformity 3^k, ground size 6^k and

    |T_k| = 10^((3^k-1)/2).

**Proposition (hand proof).** For the specified greedy tie rule, the loss
list R_k is the concatenation of three copies of R_(k-1), with only the
first entry in those copies multiplied respectively by 2, 5/2 and 2.
The starting list is R_0=[1]. In particular,

    first(R_k) = 2^k,
    max(R_k) = (5/2) 2^(k-1)                 (k >= 1),
    sum(R_k) = (9*3^k - 7*2^k)/2,
    average(R_k) = 9/2 - (7/2)(2/3)^k.

**Proof.** H has degree 5 at each point. Its least-label greedy choices
are 0,1,2: after requiring 0, its five triples give degree 2 to each of
the other five points; after requiring 0 and 1, the remaining two triples
are 012 and 013. The outer losses are therefore 2,5/2,2.

A uniformly chosen member of T_(k-1) contains any specified ground point
with probability 2^(-(k-1)), by induction. Before touching a child block,
the inclusion probability of a leaf is its outer inclusion probability
times that value. Once a leaf in a block is selected, that block is
required, and its internal conditional choices are independent of the
remaining outer choice. After requiring the first outer point, every other
block has outer probability 2/5. After requiring the second, the two
possible remaining blocks have probability 1/2. Thus while completing
an active child, untouched blocks have leaf probabilities at most
2^(-(k-1))/2.

For k>=2, the induction hypothesis bounds the internal maximum greedy
loss by (5/2)2^(k-2). Hence at every unfinished step the active child has
a leaf of probability at least (4/5)2^(-(k-1)), strictly larger than
any untouched block. The greedy process therefore finishes that child
before opening another. The case k=1 is the directly checked seed.
Only the first loss in a child pays the outer factor. This proves the
list recurrence and first/max formulas. For S_k=sum(R_k), it gives

    S_k = 3*S_(k-1) + (7/2)*2^(k-1),  S_0=1.

Solving the recurrence gives the claimed sum and average. As a separate
check, the product recurrence is P_k=10*P_(k-1)^3 with P_0=1, exactly
the known family size. QED.

This proves that a universal additive budget for this deterministic chain
would require C>=9/2. In particular C=4 fails already at k=5. This
statement concerns the specified tie rule; it does not exclude a better
chain chosen with a different rule. It does not exclude C>=9/2, prove any
universal budget, or improve an upper bound for arbitrary families.
The value 9/2 is a constraint on this stronger additive-budget strategy,
**not a new lower bound on the optimal constant in the sunflower conjecture**.
The same tower's geometric mean tends to sqrt(10), as already known.

## Reproducible computations

Run from the repository root:

```sh
python3 tools/chain_budget.py --depth 5 --self-test --graphs
```

The complete output of this command is retained in `results.jsonl` beside
this note, including all chain counts and selected point labels. With Coq
8.18, Python 3 and Cargo on PATH, `make chain-budget-test` checks the
research proof and replays both experiment programs against their stored
outputs. CI runs the proof and experiment targets in its Coq and Rust jobs.

The sum/product circuit conditions on selected leaves and calculates exact
integer counts. A node sums over allowed seed triples and multiplies
child counts. The seed alternatives are disjoint; child supports are
disjoint. A marginal replaces one child's count by its inclusion count.
No floating-point arithmetic determines a greedy choice. Decimal averages
are presentation only. Full family-size/degree/point chains are emitted
as JSON lines. This constructs and counts a compressed representation;
it does **not enumerate** all members at large depths.

| depth | uniformity | members | max loss | average loss |
|---|---:|---:|---:|---:|
| 1 | 3 | 10 | 5/2 | 13/6 |
| 2 | 9 | 10^4 | 5 | 53/18 |
| 3 | 27 | 10^13 | 10 | 187/54 |
| 4 | 81 | 10^40 | 20 | 617/162 |
| 5 | 243 | 10^121 | 40 | 1963/486 |

Checks performed:

* 711 independent conditioning comparisons: materialized tower families
  at depths 0–2, all singleton/pair conditions at depth 2, and all
  conditions of size at most 3 at depth 1. Includes incompatible conditions.
* Complete greedy-chain agreement with materialized families at depths 0–2.
* Exact circuit agreement with the proved loss-list recurrence and formulas
  through depth 5; each chain telescopes to the expected family size.
* Exhaustive check of all 32,767 nonempty simple graphs on six labelled
  vertices: 1,197 are 3-sunflower-free; the largest average loss is 5/2.
  A witness is two disjoint triangles. This is a ground-six result only.
* Positive/negative controls for the direct three-set sunflower detector.
* Existing Rust regression suite `cargo test --release --test star_defect`
  from `rust/`: **7 passed, 0 failed, 0 ignored**.

The finite circuit comparisons do not replace the hand proof or establish
correctness of an arbitrary compressed representation. The graph search
does not establish a claim about higher uniformity.

## Sources and prior-art status

* Anup Rao, *The Story of Sunflowers*, arXiv:2509.14790v1,
  https://arxiv.org/abs/2509.14790. **PDF pages 2–3 rendered at 150 dpi and
  viewed in this session**, from the repository's `story.pdf`. Page 2
  presents the maximum-degree link proof and original conjecture; page 3
  distinguishes the ordinary problem from the stronger robust-sunflower
  problem, whose logarithmic dependence is necessary. This is a 2025
  source, not evidence of the entire literature's status in November 2026.
* H. L. Abbott, D. Hanson and N. Sauer, *Intersection theorems for systems
  of sets*, J. Combin. Theory Ser. A 12(3) (1972), 381–389,
  https://doi.org/10.1016/0097-3165(72)90103-3. **Bibliographic information
  and the attribution of the construction are inherited from
  `docs/references.md` and `coq/SubstitutionFree.v`; the original paper
  was not available or independently viewed this session.**
* `coq/StarDefect.v`, `rust/src/ratio.rs`, `docs/roadmap.md` sections
  88–92, and `research_notes/Sunflower novelty prior art search/` were
  consulted as repository evidence, not as independent publications.

External access attempt: `https://arxiv.org/abs/1908.08483` failed with
`CONNECT tunnel failed, response 403` on 2026-11-15. Runtime policy is
restricted and does not allow arxiv.org. No external search engine tool
is available in this session. No alternate route was used to bypass that
denial. Consequently **the current-literature and novelty review is
incomplete**. No claim that the budget or tower-profile formula is novel
is justified. The local text search was a locator only, not evidence of
absence of these ideas in the literature.

## Next mathematical decision

Attempt to prove or refute a universal additive budget with an unspecified
absolute constant, using a potential that pays for the cost when taking
a maximum-degree link. The obstacle is controlling that potential for
arbitrary families, rather than recognizing the known substitution tower.
Any successful proof must apply to all uniformities with one constant;
testing additional examples alone cannot supply that step. A falsification
campaign should also allow all maximizing-point ties to determine whether
the chain rule matters.

Before claiming novelty or preparing a submission, obtain current primary
sources, compare this exact additive inequality and its equivalent
formulations against prior work, seek an independent mathematical review,
and formalize any claimed general theorem without changing the target or
adding an axiom that implies it. Journal acceptance is an external outcome.
