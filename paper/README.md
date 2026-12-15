# An alternating-sum refinement of the Gilbert–Pollak inequality and its equality cases

Yisi Ke

[Read the PDF](steiner-ratio-en.pdf) · [Main source](steiner-ratio.tex) · [Lean proof map](../lean/README.md#reading-the-proof-alongside-the-paper)

This research manuscript accompanies a Lean formalization of the Gilbert–Pollak inequality, its alternating-sum refinement and the equality cases. The manuscript was prepared with AI assistance and is a draft for independent mathematical review.

## Build

From the `paper/` directory, run `sh build.sh` with a recent TeX Live distribution that provides pdfLaTeX, newpxtext, newpxmath, and the other packages listed in `steiner-ratio.tex`. The script writes logs under `build/` and produces `steiner-ratio-en.pdf`. Alternatively, compile `steiner-ratio.tex` three times with pdfLaTeX. All bibliography entries and 45 original vector illustrations are included.

## Reading order

The Introduction states the Gilbert–Pollak inequality (Theorem A), the alternating-sum refinement (Theorem B), and the equality classification for both bounds (Theorem C).

- Sections 1–2 introduce colored disks, state the two equivalent inequalities and reduce to one full tree.
- Section 3 treats the cut spaces, the elimination of extra marks and the bound on all mark positions.
- Section 4 takes two maxima and controls all tied minimum spanning trees under the same variations.
- Section 5 proves the sharp bound by summing increments of barycentric coordinates and passes to the plane.
- Appendices A–D give metric, cutting, degeneration and interpolation arguments.
- Appendix E proves the alternating-sum refinement and gives the lattice identity for each tree direction.
- Appendix F derives an equilateral subdisk from a local maximum of the ratio and gives a proof of both bounds without the second maximum.
- Appendix G.1–G.4 treats full components, lattice directions and the parity rule at a junction. It proves the equality criterion for the ordinary inequality and for the refinement on odd point sets.
- Appendices G.5 and G.6 identify the two-row configuration for every even cardinality and construct a network attaining the bound. The proof of Theorem C closes Appendix G.

The formalization note identifies the three main theorems in the [Lean project](../lean/). The [Lean README](../lean/README.md) gives the correspondence between sections and source files, explains the differences in the proofs and describes how to verify the code. No Lean installation is needed to build the paper.
