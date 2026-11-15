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
make coq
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
It is nevertheless checked on every applicable CI run: `make chain-budget-coq`
builds the main library, compiles a fresh copy of the research proof in a
temporary directory, requires all four assumption checks to be closed,
then independently checks the module and rejects project axioms and kernel
escape hatches. This keeps it covered when a library dependency changes
without incorporating the research module into the main theory's counts.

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
cargo run --release --example chain_budget_search
```

These commands require stock Coq 8.18, Python 3 and Cargo on PATH; no
cloud-specific activation script is needed. From the repository root,
`make chain-budget-test` checks the proof and compares both experiment
programs' outputs byte for byte with the stored JSONL files. CI runs
`make chain-budget-experiments` in its Rust job; a failed command or changed
output fails the check.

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
lemmas or the potential obstruction.

For completeness, the external environment change mentioned in the initial
version of this note was a proposed restricted-network allowlist addition
for `arxiv.org`, `export.arxiv.org`, `doi.org`, `api.crossref.org` and
`api.openalex.org`. It was saved as a cloud-environment configuration draft
to enable primary-paper retrieval and bibliographic searches. Saving it
neither applied runtime access nor published the environment; this work
did neither. It is not a repository dependency, a completed literature
search, or a prerequisite for reproducing these results. No configuration
or credentials from that environment are included here.
