# A three-petal sunflower among 76 distinct four-sets

[SeventyFive.v](SeventyFive.v) proves both statements below.

```coq
Theorem g4_75 : GAtMost 4 75.
Theorem upper_bound_4_3_76 : UpperBound 4 3 76.
```

The first bounds the size of a sunflower-free family. The second gives the
forcing threshold. The sets are distinct up to equality of their elements,
the support is arbitrary, and the common intersection may be empty. This
is an unconditional result for rank four and three petals. It leaves the
target of 68 and the separate intersecting bound of 27 open here.

## Proof

The two ingredients at the [preceding checkpoint](Pair49.md) now apply
to the same family. The essential extra step is to put both singleton
systems in **one coordinate system**, even if their two ground sets
partly coincide.

1. At order 76, [Order76.forced_root76](Order76.v) produces a member R
   meeting 49 rows including itself. Otherwise the minimum disjoint degree
   is 28 and the average is at least 29. The frame charge falls short, and
   the remaining five-group profiles all fail the path and capacity test.
2. For a family of size **at least 75** with such an R, order its points
   a, b, c, d as in [TwoSizes49.rest_load49](TwoSizes49.v). Let A and B be
   the triples left by deleting a or b from rows meeting R only there.
   Both have nine or ten triples. At least 40 rows avoid both a and b,
   of which at least 26 miss R. The [three cover tests](Pair49.md#counting-covers)
   each contradict one of the resulting lower bounds.
3. [LiftOrbit49.v](LiftOrbit49.v) identifies the two census entries
   (indices 70 and 71, counting from zero), and strengthens the orbit
   certificate with checks on inverse permutations and mask distinctness.
   Each ordered size pair uses all 13,327 partial identifications of two
   six-point supports. Across the three size pairs 488 representatives
   suffice. The proof rechecks coverage and each proposed cover.
4. [SharedNames49.v](SharedNames49.v) takes the original left and right
   labelings g and u, with inverse h for g. The coordinate of right label
   x on the left is min(6, h(u(x))), with 6 denoting an unmatched label.
   The orbit proof supplies a representative t and permutations p, q such
   that this coordinate equals p(t(q(x))), extending p to fix 6.
   Send a representative left label y to g(p(y)), and a fresh label
   6 + y to u(q⁻¹(y)). The lemma `shared_index49` proves that the
   identifications agree in both directions. The resulting map is
   injective on the union of the representative supports.
5. [Representation49.assembled49](Representation49.v) realizes the
   two displayed triple families on those labels and proves that their
   points lie outside R. [MaskTransfer49.v](MaskTransfer49.v) projects
   each actual row to a trace on this union. Points outside the union
   can be arbitrary. [MapTickets49.v](MapTickets49.v) proves that a
   rejected trace would give three distinct rows with the same pairwise
   intersection. It also justifies every subtraction from a ticket's
   global capacity by counting distinct actual rows already using it.
   [ApplyPlan49.execute49](ApplyPlan49.v) therefore gives a valid cover
   on actual rows. [Residual49](Residual49.v) supplies the obstruction
   including the case where the empty trace is allowed.
6. Thus `no_large_root49` excludes 49 meetings at every order at least
   75. Together with [meeting49](Meeting49.md) this gives `cap_at75`,
   a maximum of 48 in this range. At order 76 this contradicts step 1.
   Taking a subfamily of size 76 handles every larger order.

The [49-row example](Sharp49.md) explains why the size restriction in
step 6 matters. The argument does not assume the family fits a particular
support, degree band, cycle type or complete graph blow-up.

## Verification

Run `bash source75.sh` here to build from source in an empty directory,
run recursive `coqchk -bytecode-compiler yes`, compare the relevant
assumption reports and rerun the finite checks and negative controls.
For a pinned object comparison run `python3 review_g75.py --rebuilt DIR`
on the printed directory with Coq 8.18.0 and OCaml 4.14.1. Without the
option it checks archived receipts and sources only. External counts and
hashes are reproducibility checks. The theorem uses no external oracle.

| Evidence | Scope |
| --- | --- |
| [Recursive kernel log](../../results/disjoint-g75-kernel.log.gz) | 459 libraries, including 215 Coq libraries |
| [Source and object digests](../../results/disjoint-g75-objects.csv) | 244 project modules in the dependency closure |
| [Assumption reports](../../results/disjoint-g75-review.txt) | All 51 new lemmas and theorems closed |
| [Joint import](../../results/disjoint-g75-joined.txt.gz) | 272 graph modules, 1,044 declarations checked and 18 assumption queries |
| [Negative controls](../../results/disjoint-g75-tests.txt) | Seven changes rejected, including an incorrect inverse and an unsupported strengthening of the bound |

The [previous checks](Pair49.md#reproduction) include the independent
placement and cover enumerations. The joint import is wider than the
dependency closure of the theorem.
