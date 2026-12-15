# Lean formalization

[Main results](../README.md#main-results) · [Paper (PDF)](../paper/steiner-ratio-en.pdf) · [Verification](#verification) · [Proof map](#reading-the-proof-alongside-the-paper)

## Using the formalization

[Problem.lean](Problem.lean) imports only Mathlib. It defines the two lengths, the alternating sum, the equality configurations and the three propositions. [GP.lean](GP.lean) proves them.

| Paper | Proposition | Proof |
| --- | --- | --- |
| A · Steiner ratio | [`Check.GilbertPollak`](Problem.lean#L131) | [`Check.theoremA`](GP.lean#L20) |
| B · Alternating-sum bound | [`Check.Correction`](Problem.lean#L46) | [`Check.theoremB`](GP.lean#L24) |
| C · Equality cases | [`Check.EqualityCases`](Problem.lean#L137) | [`Check.theoremC`](GP.lean#L36) |

The project pins [Lean 4.36.0](lean-toolchain) and [Mathlib v4.36.0](lakefile.toml). With Lean and Lake available, run these commands from the `lean/` directory.

```sh
lake exe cache get
lake --wfail build
```

To use the results in another file in the project, import `GP`.

```lean
import GP

example : Check.GilbertPollak := Check.theoremA
example : Check.Correction := Check.theoremB
example : Check.EqualityCases := Check.theoremC
```

To inspect just the definitions and statements, use `import Problem`. For a self-contained source file in an existing project with the same Mathlib version, use [Standalone.lean](Standalone.lean). Its only imports are from Mathlib.

## Verification

The default build target [Check.lean](Check.lean) prints the public statements and their axiom dependencies. For a full local check, run the following after fetching the Mathlib cache.

```sh
sh verify.sh
```

[verify.sh](verify.sh) builds the modules, regenerates the single file with [standalone.py](standalone.py), compares it byte for byte with the checked-in copy, runs [Audit.lean](Audit.lean), and compiles the single file. The generator uses only the Python 3 standard library.

The [audit log](records/audit.log) covers [29 declarations](records/roots.txt). The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The audit checks 34 key steps in the direct proof of Theorem B and 54 in the proof of the refined equality criterion. In particular, the equality classification uses the variation from Appendix F without relying on the rigidity argument from the second maximum.

<details>
<summary>Replaying the exported proofs with six checkers</summary>

The optional command `sh verify.sh --replay` requires `leanexport` and the six checker executables on the search path. It exports the dependencies of the same 29 declarations to `tmp/replay/proof.export` and checks that file with each tool.

The repository includes the logs for [leanchecker](records/leanchecker.log), [leanchecker-paranoid](records/paranoid.log), [lean4lean](records/lean4lean.log), [Nanoda](records/nanoda.log) (`nanoda_bin`), [con-leche](records/con-leche.log) and [con-ron](records/con-ron.log). The checkers count generated declarations differently.

</details>

## Reading the proof alongside the paper

The central step is to pass from a planar point set to a triangulated disk with colored marks. Cutting the disk can create several copies of a mark. Giving all copies the same color preserves the connectivity requirement. A variation of the developed vertices then forces an equilateral triangulation, where barycentric coordinates and a lattice identity give the length bound.

| Paper | Argument | Lean sources |
| --- | --- | --- |
| §§1–2 | Colored networks, composition and reduction to full trees | [Network](GP/Network.lean), [Colors](GP/Colors.lean), [Trees](GP/Trees.lean) |
| §3, Appendices A–B | Shortest paths, vacant segments and cuts | [Rooms](GP/Rooms.lean), [Faces](GP/Faces.lean), [Slit](GP/Slit.lean), [Perimeter](GP/Perimeter.lean) |
| §4, Appendices C–D | Extrema, the coordinate bound and rigidity | [Extremum](GP/Extremum.lean), [Radius](GP/Radius.lean), [Retiling](GP/Retiling.lean), [Equilateral](GP/Equilateral.lean) |
| §5, Appendix E | Barycentric estimates, the lattice identity and passage to the plane | [Rounding](GP/Rounding.lean), [Induction](GP/Induction.lean), [Conclusion](GP/Conclusion.lean) |
| Appendix F | Positive coefficients and an equilateral subdisk | [Variation](GP/Equality/Variation.lean), [Rigidity](GP/Equality/Rigidity.lean), [Direct](GP/Equality/Direct.lean) |
| G.1–G.3 | Full components, lattice directions and branch lengths | [Reduction](GP/Equality/Reduction.lean), [Branches](GP/Equality/Branches.lean), [Lattice](GP/Equality/Lattice.lean), [Junction](GP/Equality/Junction.lean) |
| G.4 | Ordinary equality and the odd case | [Tripod](GP/Equality/Tripod.lean), [Paired](GP/Equality/Paired.lean), [Odd](GP/Equality/Odd.lean) |
| G.4–G.6 | Neighboring triangles, the two rows and the sharp construction | [Triangle](GP/Equality/Triangle.lean), [Rows](GP/Equality/Rows.lean), [Construction](GP/Equality/Construction.lean), [Even](GP/Equality/Even.lean) |

[Classification](GP/Equality/Classification.lean) combines the parity cases. The separate criteria are `Check.ordinary_equality_iff_paired` and `Check.quadratic_equality_iff_shape`. Additional results on edge lengths and matchings are available through [GP.Additional](GP/Additional.lean). The three main proofs do not import these modules.

## Details of the formal proof

The paper proves Theorem A first and derives the refinement in Appendix E. Lean proves the refined inequality for colored disks in `GP.Chroma.marked_quadratic`, passes to the plane and drops the nonnegative term $D(P)^2$ to obtain the ordinary bound.

### The two cuts in Section 3

For the slit from a boundary vertex $a$ to an interior mark $z$ in Lemma 3.6, Lean advances [from one crossing to the next](GP/Crossings.lean#L1037) and removes temporary flat vertices by retriangulation. The gluing map $\pi$ is onto, preserves the development and never increases distances. [`Placed.clear_cut`](GP/Slit.lean#L738) records that the new vertex set is $I'=\pi^{-1}(I\cup\{z\})$ and every point off the slit has a unique preimage.

The induction needs no count of the copies of the endpoints. Taking $V'=\pi^{-1}(V)$ turns $z$ into a vertex and reduces the number of extra marks by one. [`Barrier.copy_tree`](GP/Faces.lean#L408) lifts each tree edge at its original length. A junction has a unique lift, and the incident edge selects the copy of a leaf.

For an interior chord joining **two vertices** in Lemma 3.7, [`Placed.cut_chord`](GP/Perimeter.lean#L128) uses the alternative proof in Appendix D. The squared determinant height produces a triangulation containing the chord before the disk is cut.

### Bounding the marks and returning to the plane

In Lemma 3.9 the paper keeps the two banks separate at every leaf. [`Root.chain`](GP/Radius.lean#L260) separates them at just one leaf and allows passage at the others. The boundary opens into one chain. Cumulative length along that chain rules out a shortcut at an unused vertex.

Section 5.1 and Lemma G.2 use the convex hull. Lean encloses the given finite network in a large triangle. The three distant corners can all be mapped to one original mark without increasing any distance used by the mark network. This also handles collinear point sets.

### Two proofs of Theorem B

`Check.direct_quadratic` and `Check.positive_quadratic` both prove `Check.Correction`. They share the extremum construction, the induction on marked disks and the final lattice estimate. Only the first proof uses maximality of the secondary objective $Q$.

In Appendix F, let $x_f$ denote the change in the trial length of tree edge $f$. The formal [local comparison](GP/Equality/Variation.lean#L208) requires only

```math
F(\xi)\le F(0)+a\sum_f x_f
\quad\text{when}\quad \sum_f x_f\le 0,\qquad a>0.
```

At a maximum of the deficit, the trial tree gives this comparison with $a=1$. Thus [`at_deficit`](GP/Equality/Direct.lean#L134) can omit the dilation in Section F.4.

### Strict barycentric bounds in Lemma G.5

At a junction of a full tree with $n$ leaves, let $p_i$ count the leaves in branch $i$ and let $t_i$ be its fraction of the total length. The paper proves strict positivity by shortening a path in the hexagonal norm. Lean starts with

```math
0\le\beta_i=p_i-(n-1)t_i<1,\qquad \sum_i\beta_i=1.
```

For ordinary equality, projection of the virtual endpoints onto a lattice altitude gives $\beta_i=1/3$ for all three branches. For equality in Theorem B with even $n$, the weak lower bound already suffices for the parity rule (G.7). If $\beta_1=0$, the last two cyclic equations give $t_2=t_3=\beta_2$. Then $\beta_2-\beta_3=p_2-p_3$ is an integer strictly between $-1$ and $1$, so $\beta_2=\beta_3$. The first cyclic equation forces $t_1$ to be zero or one, contradicting $0<t_1<1$.

The strict bounds are proved in [`Ordinary.Sharp.strict_mass`](GP/Equality/Tripod.lean#L203) and [`Hex.Layout.strict_bounds`](GP/Equality/Triangle.lean#L411). The construction in Section G.6 is [`Strip.sharp`](GP/Equality/Construction.lean#L260) up to similarity.
