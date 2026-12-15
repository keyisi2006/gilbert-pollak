module

public import GP
public import GP.Additional

/-! Public statements, supporting results and their axiom dependencies. -/

@[expose] public section

#print Check.Point
#print Check.edgeLength
#print Check.length
#print Check.M
#print Check.S
#print Check.side
#print Check.alt
#print Check.planeSteinerRatio
#print Check.GilbertPollak
#print Check.Correction
#print Check.EvenCorrection
#print GP.edgePairs
#print GP.Paired
#print GP.HasPairedMST
#print GP.h
#print GP.Chroma.Enclose.point
#print GP.Chroma.Equality.Strip.sites
#print GP.Chroma.Equality.Zigzag
#print Check.EqualityCases

#check Check.theoremA
#check Check.theoremB
#check Check.theoremC
#check Check.direct_quadratic
#check Check.positive_quadratic
#check Check.gilbert_pollak
#check Check.even_gap
#check Check.ordinary_equality_iff_paired
#check Check.quadratic_equality_iff_shape
#check GP.Chroma.marked_quadratic
#check GP.Chroma.plane_quadratic
#check GP.Chroma.Equality.Ordinary.Sharp.strict_mass
#check GP.Chroma.Equality.Hex.Layout.strict_bounds

#print axioms Check.theoremA
#print axioms Check.theoremB
#print axioms Check.theoremC
#print axioms GP.mstLength_min
#print axioms GP.steinerLength_min
#print axioms GP.Chroma.marked_quadratic
#print axioms GP.Chroma.plane_quadratic
#print axioms Check.direct_quadratic
#print axioms Check.even_gap
#print axioms Check.ratio_bound
#print axioms Check.gilbert_pollak
#print axioms Check.positive_quadratic
#print axioms Check.positive_ratio_bound
#print axioms GP.Chroma.Equality.LocalMax.equilateral
#print axioms Check.odd_equality
#print axioms Check.ordinary_equality_iff_paired
#print axioms Check.odd_equality_iff_paired
#print axioms Check.positive_equality
#print axioms Check.even_equality
#print axioms Check.short_quantized_edges
#print axioms Check.even_frame
#print axioms GP.Chroma.Equality.Strip.sharp
#print axioms Check.two_zigzag
#print axioms Check.even_zigzag
#print axioms Check.zigzag_equality
#print axioms Check.even_equality_iff_zigzag
#print axioms Check.quadratic_equality_iff_shape
#print axioms GP.Chroma.Equality.Ordinary.Sharp.strict_mass
#print axioms GP.Chroma.Equality.Hex.Layout.strict_bounds
