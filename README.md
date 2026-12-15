# An alternating-sum refinement of the Gilbert–Pollak inequality and its equality cases

Yisi Ke

[Paper (PDF)](paper/steiner-ratio-en.pdf) · [LaTeX sources](paper/) · [Lean statements](lean/Problem.lean) · [Proofs](lean/GP.lean) · [Single file](lean/Standalone.lean) · [Proof map](lean/README.md#reading-the-proof-alongside-the-paper)

This repository contains the English manuscript and its Lean 4 formalization. The paper was prepared with AI assistance and is a draft for independent mathematical review.

## Main results

Let $P$ be a set of $n\ge 2$ points in the Euclidean plane. Write $M(P)$ for the length of a minimum spanning tree on $P$. A Steiner tree may use additional points. We define its optimal length by

```math
S(P)=\inf\{M(Q) : P\subseteq Q\subset\mathbb{R}^2,\ Q\text{ finite}\}.
```

**Theorem A.** The Steiner ratio of the Euclidean plane is $\sqrt{3}/2$. Every such set satisfies $S(P)\ge (\sqrt{3}/2)M(P)$, and an equilateral triangle attains the bound.

**Theorem B.** Choose any minimum spanning tree on $P$. List its edge lengths in nonincreasing order $\ell_1\ge\cdots\ge\ell_{n-1}$ and put $D(P)=\sum_{j=1}^{n-1}(-1)^{j-1}\ell_j$. Then

```math
4S(P)^2 \ge 3M(P)^2 + D(P)^2.
```

When $n$ is even, pairing consecutive terms leaves the shortest edge unpaired. Thus $D(P)\ge\ell_{n-1}>0$, so equality in Theorem A requires an odd number of points.

**Theorem C.** Equality in Theorem A holds exactly when **some** minimum spanning tree admits an equilateral pairing. This means that its edges can be partitioned into pairs, each forming two sides of an equilateral triangle. Different pairs may have different side lengths.

![A tree on seven points with three equilateral pairs, and a unit zigzag through eight points in two staggered rows.](lean/docs/equality-cases.png)

For Theorem B the answer depends on parity.

- **Odd $n$.** The same pairing criterion applies. The tree witnessing the pairing may differ from the one used to compute $D(P)$.
- **Even $n=2k+2$.** Up to similarity, including reflection, the only configuration is the pair of staggered rows shown on the right, with $k+1$ points per row. The case $k=0$ includes every two-point set.

```math
Z_k=\left\{(j,0),\left(j+\tfrac12,\tfrac{\sqrt3}{2}\right) : j=0,\ldots,k\right\}.
```

## Build and verify

The [Lean project](lean/README.md) pins Lean and Mathlib to version 4.36.0. With the Lean toolchain, Lake and Python 3 available, start at the repository root and run

```sh
cd lean
lake exe cache get
sh verify.sh
```

The [verification guide](lean/README.md#verification) describes the checks and optional proof replay. The [proof map](lean/README.md#reading-the-proof-alongside-the-paper) links each part of the paper to the corresponding Lean modules.

To rebuild the [paper](paper/README.md) with TeX Live, run the following from the repository root.

```sh
sh paper/build.sh
```

The build writes [paper/steiner-ratio-en.pdf](paper/steiner-ratio-en.pdf). The paper and the Lean project can be built separately.

## License

Copyright 2026 Yisi Ke

The Lean formalization and supporting scripts in [`lean/`](lean/) are licensed under the [Apache License, Version 2.0](LICENSE). The manuscript, LaTeX sources and figures in [`paper/`](paper/) are outside the scope of this software license.
