module

public import Problem
public import GP.Equality

/-!
# The Steiner ratio in the Euclidean plane

The three statements in Problem use only Mathlib. This module proves all
three. GP.Additional is independent of this entry point.
-/

@[expose] public section

namespace Check
open GP Finset
open scoped Classical

/-- The Gilbert–Pollak inequality and the exact infimum. -/
theorem theoremA : GilbertPollak :=
  ⟨fun _ n => (le_div_iff₀ (positive n).2).mp (ratio_bound n), gilbert_pollak⟩

/-- The quadratic correction for every nonincreasing ordering of an MST. -/
theorem theoremB : Correction := direct_quadratic

/-- Pairing all edges of a spanning tree forces an odd number of terminals. -/
lemma odd_of_paired {V : Type} [Fintype V] {p : V → Point} {G : SimpleGraph V}
    (tree : G.IsTree) (pairs : Paired p G) : Odd (Fintype.card V) := by
  obtain ⟨m, a, b, c, inj, ran, _⟩ := pairs
  have count := tree.card_edgeFinset
  rw [← equals_edgeFinset ran, card_image_of_injective _ inj, card_univ,
    Fintype.card_sum, Fintype.card_fin] at count
  exact ⟨m, by omega⟩

/-- Equality for the ordinary inequality and for the quadratic correction. -/
theorem theoremC : EqualityCases := by
  intro P hp
  have iffPairs := ordinary_equality_iff_paired hp
  refine ⟨iffPairs, ?_, fun _ tree cost _ _ order =>
    quadratic_equality_iff_shape hp tree cost order⟩
  intro e
  obtain ⟨G, tree, _, pairs⟩ := iffPairs.mp e
  simpa only [Fintype.card_coe] using odd_of_paired tree pairs

end Check
