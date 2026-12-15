import GP
import GP.Additional

/-!
# Independent checks on the compiled modules

No mathematical proof imports this file. Check the public statements and
inspect the constants used by each proof, including implementation details
that need not occur in the type of a theorem.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let claims := #[`Check.theoremA, `Check.theoremB, `Check.theoremC, `GP.mstLength_min, `GP.steinerLength_min,
    `GP.Chroma.marked_quadratic, `GP.Chroma.plane_quadratic, `Check.direct_quadratic,
    `Check.even_gap, `Check.ratio_bound, `Check.gilbert_pollak, `Check.positive_quadratic,
    `Check.positive_ratio_bound, `GP.Chroma.Equality.LocalMax.equilateral, `Check.odd_equality,
    `Check.ordinary_equality_iff_paired, `Check.odd_equality_iff_paired,
    `Check.positive_equality, `Check.even_equality, `Check.short_quantized_edges,
    `Check.even_frame, `GP.Chroma.Equality.Strip.sharp, `Check.two_zigzag, `Check.even_zigzag,
    `Check.zigzag_equality, `Check.even_equality_iff_zigzag, `Check.quadratic_equality_iff_shape,
    `GP.Chroma.Equality.Ordinary.Sharp.strict_mass, `GP.Chroma.Equality.Hex.Layout.strict_bounds]
  let permitted := #[`propext, `Classical.choice, `Quot.sound]
  for claim in claims do
    let some c := env.find? claim | throwError "Missing declaration {claim}"
    unless c.isTheorem do throwError "{claim} is not a theorem"
    let axioms ← collectAxioms claim
    for ax in axioms do
      unless permitted.contains ax do throwError "Unexpected axiom for {claim}: {ax}"
    logInfo m!"{claim}  {axioms}"
  logInfo m!"Checked the axiom whitelist for {claims.size} declarations."

  let dependencies (root : Name) : Lean.Elab.Command.CommandElabM NameSet := do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      let some mid := env.getModuleIdxFor? n | continue
      let md := env.header.moduleNames[mid.toNat]!
      if md.getRoot != `GP && md != `Problem then continue
      if md.toString.startsWith "GP.Additional" then
        throwError "Unexpected dependency on {md} in {n}"
      let some c := env.find? n | throwError "Missing dependency {n}"
      seen := seen.insert n
      for d in c.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push d
    return seen

  let seen ← dependencies `Check.direct_quadratic
  let steps := #[`GP.Chroma.steiner_id, `GP.Chroma.plane_quadratic, `GP.Chroma.replace_all,
    `GP.Chroma.marked_good, `GP.Chroma.to_palette, `GP.Chroma.Failure.clean,
    `GP.Chroma.replace_tree, `GP.Poly.Barrier.junction, `GP.Poly.Barrier.bridge,
    `GP.Poly.Placed.clear_cut, `GP.Chroma.Peak.only_sides, `GP.Poly.Barrier.Sides.around,
    `GP.Poly.Placed.retriangulate, `GP.Poly.Placed.cut_chord, `GP.Poly.Barrier.Root.side_run,
    `GP.Poly.Barrier.Root.chain, `GP.Poly.Rooms.shortcut, `GP.Chroma.Peak.farthest,
    `GP.Chroma.Peak.radius, `GP.Chroma.maximum, `GP.Chroma.regular, `GP.Chroma.Peak.in_mesh,
    `GP.Chroma.comparison, `GP.Chroma.immobile, `GP.Chroma.rigid, `GP.Chroma.height,
    `GP.Chroma.Maxwell.integral, `GP.Spectrum.rounded, `GP.Chroma.finish,
    `GP.Chroma.finish_regular, `GP.Chroma.vertex_bound, `GP.Chroma.extend_marks,
    `GP.Chroma.extend_plane, `Check.correction_of_plane]
  for n in steps do
    unless seen.contains n do throwError "Check.direct_quadratic does not use {n}"
  for n in #[`Check.positive_quadratic, `GP.Chroma.Equality.no_deficit, `GP.Chroma.Equality.Core.fill] do
    if seen.contains n then throwError "Unexpected dependency in Check.direct_quadratic: {n}"
  logInfo m!"Check.direct_quadratic uses all {steps.size} required steps."

  let seen ← dependencies `Check.quadratic_equality_iff_shape
  let steps := #[`Check.positive_quadratic, `GP.Chroma.Equality.positive_disk, `GP.Chroma.Equality.Core.fill,
    `GP.Chroma.Equality.at_deficit, `GP.Chroma.Equality.at_equality, `GP.Network.branch_equal,
    `GP.Network.necessity, `GP.Paired.family, `GP.Triples.paired, `GP.Triples.sufficient,
    `GP.Chroma.Equality.Ordinary.full_only_three, `GP.Chroma.Equality.Ordinary.saturated,
    `GP.Chroma.Equality.Ordinary.even_diff, `GP.Chroma.Equality.Ordinary.Sharp.compare,
    `GP.Chroma.Equality.Ordinary.Sharp.end_leaf, `GP.Chroma.Equality.Ordinary.Sharp.tripod,
    `Check.odd_equality_iff_paired, `Check.ordinary_equality_iff_paired,
    `GP.Chroma.Equality.equilateral_core, `GP.Chroma.Equality.three_masses,
    `GP.Chroma.Equality.Hex.mass_interval, `GP.Chroma.Equality.Hex.outside,
    `GP.Chroma.Equality.Core.invertible, `GP.Chroma.Equality.Core.coeff_nn,
    `GP.Chroma.Equality.Core.supported, `GP.Chroma.Equality.Core.subdisk,
    `GP.Chroma.Equality.Core.uniform, `GP.Chroma.Equality.Core.no_slack, `Check.even_exposed,
    `GP.Chroma.Equality.Hex.aligned, `GP.Chroma.Equality.Hex.bound,
    `GP.Chroma.Equality.Hex.Layout.fan, `GP.Chroma.Equality.Hex.integral_flag,
    `GP.Chroma.Equality.Hex.Side.leaf, `GP.Chroma.Equality.Hex.Side.cross,
    `GP.Chroma.Equality.Hex.Layout.distinct, `GP.Chroma.Equality.Hex.Layout.second,
    `GP.Chroma.Equality.Hex.Layout.step, `GP.Chroma.Equality.Hex.Layout.interval,
    `GP.Chroma.Equality.Hex.Layout.strip, `GP.Chroma.Equality.Hex.similarity,
    `GP.Chroma.Equality.Strip.sharp, `Check.odd_equality, `Check.two_zigzag, `Check.even_zigzag,
    `Check.zigzag_equality, `Check.even_equality_iff_zigzag, `GP.Chroma.finish_regular,
    `GP.Chroma.vertex_bound, `GP.Chroma.extend_marks, `GP.Chroma.extend_plane,
    `Check.correction_of_plane, `GP.Chroma.Equality.Hex.strict_mass,
    `GP.Chroma.Equality.Hex.equal_residues]
  for n in steps do
    unless seen.contains n do throwError "Check.quadratic_equality_iff_shape does not use {n}"
  for n in #[`GP.Chroma.immobile, `GP.Chroma.rigid, `GP.Chroma.finish, `GP.Chroma.colored_disk,
    `Check.direct_quadratic, `GP.Chroma.Top.spread, `GP.Chroma.Equality.mass_bounds,
    `GP.Chroma.Equality.edge_limit, `GP.Chroma.Equality.branch_integer,
    `GP.Chroma.Equality.fractional_tree, `GP.Chroma.Equality.stationary] do
    if seen.contains n then throwError "Unexpected dependency in Check.quadratic_equality_iff_shape: {n}"
  logInfo m!"Check.quadratic_equality_iff_shape uses all {steps.size} required steps."
