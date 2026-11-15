# Sunflower research notes

These are preliminary research notes, not a proof of the sunflower conjecture or a claim of novelty.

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
this note, including all chain counts and selected point labels.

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


---

# Attempt at a universal additive budget: tie choices and an induction obstruction

2026-11-15. Continuation of `notes.md`. The general additive budget and the
Erdős–Rado conjecture remain **unproved**. This work produces no improved
asymptotic upper or lower sunflower bound. No novelty claim is made.

## 1. Exact chain costs through uniformity three

Write B(F) for the sum of the maximum-degree link ratios along a greedy
chain, terminating at the singleton empty-set family. At first this might
depend on which maximizing point is chosen. The following is a hand-proved
statement about arbitrary ground sets, not an extrapolation from enumeration.

**Lemma.** Let G be a nonempty distinct two-uniform 3-sunflower-free family
with m members. Every greedy chain has the same sum, namely

    B(G) = 2                  if m=1,
           m/2 + 2           if m>=2.

**Proof.** The absence of a sunflower with one-point core gives maximum
degree at most two. The absence of an empty-core sunflower forbids three
disjoint edges. For m>=3 the maximum degree must therefore be exactly two:
otherwise every edge is disjoint from every other edge. A maximum-degree
link is then a one-uniform family with two distinct members; its next
ratio is two. The cost is m/2+2. For m=2, a maximum-degree point has degree
one or two, giving the two possible lists [2,1] and [1,2], both with sum
three. For m=1, the list is [1,1]. QED.

The underlying graph characterization is already kernel-proved in
`coq/TwoUniform.v`, and the six-member bound in `coq/F23.v`. The chain-cost
formula itself is a hand proof in this note; it is not yet formalized.

**Corollary.** Let F be a nonempty distinct three-uniform 3-sunflower-free
family, with N members and maximum point degree d. Every greedy chain has
the same sum:

    B(F) = N+2                if d=1,
           N/d + d/2 + 2      if d>=2.

Indeed each maximum-degree link is a distinct two-uniform sunflower-free
family with exactly d members, so the lemma applies, independently of
which point achieved d. In particular the all-tie agreement in the
exhaustive three-uniform experiment has a mathematical explanation.
This is a fixed-uniformity statement; it does not supply a bound uniform
in the uniformity and hence does not resolve the conjecture.

## 2. Tie independence fails at uniformity four, kernel-checked

Consider the seven-member four-uniform family, using bit masks,

    [27,29,30,39,45,46,51].

The corresponding sets are written explicitly in `TieWitness.v`. Two
valid maximum-degree chains have the following choices and family sizes:

| choices | successive family sizes | total loss |
|---|---|---|
| 0,1,4,3 | 7,5,3,2,1 | 197/30 |
| 3,2,5,1 | 7,5,4,2,1 | 133/20 |

Their totals differ by 1/12. The first choices have equal maximum degree
five; what differs is the structure of their links.

`TieWitness.v` proves, without added axioms:

* the family is uniform, distinct and contains no three-petal sunflower;
* both point sequences always choose a positive global maximum degree,
  including comparison with points outside the listed support;
* both reach the singleton empty-set family;
* their exact rational costs differ.

The certificate checker `greedyb_sound` is proved against the inductive
`GreedyChain` specification, rather than trusting an execution trace.
`Print Assumptions` for sunflower-freeness, both chain proofs and unequal
costs reported `Closed under the global context`.

Commands, from the repository root:

```sh
. /workspace/.sunflower-tools/activate.sh
coqc -Q coq Sunflower -Q 'research_notes/Amortized greedy links' ChainResearch \
  'research_notes/Amortized greedy links/TieWitness.v'
coqchk -Q coq Sunflower -Q 'research_notes/Amortized greedy links' ChainResearch \
  -o -silent -norec ChainResearch.TieWitness
```

Both commands passed. The second independently checks the **new module
only**; `-norec` admits its dependencies and is not a fresh whole-library
check. Its context includes standard-library `Under_rel` parameters from
those admitted dependencies. No type-in-type, unsafe fixpoint, or assumed
positivity was reported. The separate `Print Assumptions` checks above
are the evidence for the four new results being closed. Existing library
statements, `_CoqProject`, and the conjecture definitions are unchanged.
The new file is a standalone research module, outside the main audit list.

## 3. A loss-only potential cannot prove the additive budget

This addresses a concrete proof attempt, not the truth of the budget.
Suppose one tries to find a constant K and a function Phi of the current
ratio alone such that every nonterminal greedy step satisfies

    rho_i <= K + Phi(rho_i) - Phi(rho_(i+1)).

Such inequalities would telescope and are a natural proposed way to pay
for large ratios. **No such K and Phi can work for all the families here.**

**Proof (hand).** The tower recurrence proved in `notes.md` contains, for
every k>=2, the consecutive four ratios

    2, (5/2)*2^(k-1), 5/2, 2.

They occur starting at zero-based index 3^(k-1)-1: the end of the first
child, the beginning of the second child, and its next two entries.
Apply the proposed inequality to the three transitions and add. The
potential cancels exactly at the equal endpoints, giving

    2 + (5/2)*2^(k-1) + 5/2 <= 3 K.

The left side is unbounded with k, a contradiction. QED.

The same argument excludes a potential a*n+Phi(rho), since the linear
uniformity term just changes K by a constant. It does not exclude a
potential using the family, higher-degree data, or more complicated
uniformity dependence. It does not refute a global additive budget: the
tower has many cheap steps that may pay for these local spikes.

### All greedy ties on the tower

The seed in `notes.md` is a 2-(6,3,2) design: every point has degree five
and every pair has degree two. Consequently *every* seed greedy chain
has ratios [2,5/2,2], not just the least-label chain. The proof in
`notes.md` then extends inductively to every tower greedy chain: after
opening a child, untouched blocks have point probability at most
2^(-(k-1))/2, while the active child has a point of probability at least
(4/5)*2^(-(k-1)). Therefore the active child is completed first, regardless
of ties; the three outer factors remain 2,5/2,2. This strengthens the
previous tie-specific observation for this construction. The tower's
asymptotic average 9/2 and the cycle obstruction cannot be avoided just
by optimizing its tie choices.

For general families, the four-uniform witness shows that the distinction
between an all-chain budget and the existence of a cheap chain matters.
A universal least-label bound over *all labelled families* already implies
an all-chain bound: relabel selected points in their choice order to
force any particular greedy chain. An invariant rule choosing a cheap
chain is a different proposal.

## 4. Bounded falsification run

Run from `rust/`:

```sh
. /workspace/.sunflower-tools/activate.sh
cargo run --release --example chain_budget_search
```

Complete output is retained in `search_results.jsonl`.

| mode | uniformity | ground | families examined | sunflower-free | tie-dependent |
|---|---:|---:|---:|---:|---:|
| exhaustive, all nonempty families | 3 | 6 | 1,048,575 | 33,651 | 0 |
| exhaustive, all nonempty families | 4 | 6 | 32,767 | 5,788 | 180 |
| sampled maximal families | 3 | 8 | 500 | 500 | 0 |
| sampled maximal families | 4 | 10 | 500 | 500 | 41 |
| sampled maximal families | 5 | 12 | 500 | 500 | 173 |

The exhaustive runs visit every subset of the relevant uniform layer.
All maximum-degree ties are recursively explored using exact rational
arithmetic. For every accepted three-uniform family, both tie extrema
are checked against the hand-derived formula in section 1. The sampler
uses the repository's deterministic RNG with seed 20261115, shuffles
candidate order and greedily fills a maximal family. Sampling is biased
and is **not exhaustive** or an upper-bound certificate. The RNG stream
continues across parameter settings; reproduce the complete run.

The largest least-label average observed in the random runs was 7/3,
55/24 and 1257/575 respectively. These are **observations only** and do
not constrain higher uniformities or all families at those parameters.
In particular these samples are much less demanding than the known
large substitution towers. No general constant is inferred from them.

Every sampled family is directly checked for sunflower-freeness. Retained
maximal-cost witnesses also pass the repository's existing verifier.
The four-uniform tie example was independently recalculated in Python
and then kernel-checked in Coq. No test reported a failure in the final
run. The rational arithmetic uses u128 on the small bounded targets;
the program is not an unbounded-size arithmetic engine.

## 5. Where the attempted proof stands

The hoped-for theorem is still an absolute bound on cumulative loss for
arbitrary families (or a different uniform-in-n sunflower bound). There
is no proof of it here. The exact small-uniformity lemma is a hand proof;
the tie counterexample is kernel-checked; the potential obstruction is
a hand proof based on the tower recurrence; larger samples are empirical.
These statuses must not be conflated.

A next induction attempt must track structure of the remaining family,
rather than just its maximum degree, and distinguish a global budget
from a local constant-cost assertion. This note neither supplies that
missing structural inequality nor argues that finding one is impossible.

Prior-art status remains the one in `notes.md`: partial local reading,
no complete current-literature search, and no novelty claim for the
lemmas or the potential obstruction. Research-source access was saved
as an environment draft in the previous turn; publication or runtime
application has not been performed by this work.
