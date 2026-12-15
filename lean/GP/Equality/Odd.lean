module

public import GP.Equality.Paired

/-!
# The ordinary and odd-cardinality criteria
-/

@[expose] public section

noncomputable section
namespace Check
open Finset GP GP.Chroma.Equality SimpleGraph
open scoped Classical

variable {P : Finset Point} {G : SimpleGraph P} {k : ℕ} {f : Fin k ≃ G.edgeFinset}

/-- Ordinary equality is equivalent to a partition of the edges of some MST
into pairs of adjacent sides of equilateral triangles. -/
theorem ordinary_equality_iff_paired (many : 2 ≤ P.card) :
    S P = Real.sqrt 3 / 2 * M P ↔ HasPairedMST P := by
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨o⟩ := hp.to_subtype
  have pos := (positive many).1
  unfold HasPairedMST
  rw [steinerLength_eq hp,mstLength_eq hp]
  rw [steinerLength_eq hp] at pos
  let p : P → Plane := Subtype.val
  have inj : Function.Injective p := Subtype.val_injective
  constructor
  · intro eq
    obtain ⟨U⟩ := Network.necessity inj o pos eq.symm
    exact U.paired inj o
  rintro ⟨G,tree,cost,pairs⟩
  obtain ⟨U⟩ := pairs.family tree.connected cost
  exact (U.sufficient inj o).symm

/-- The tree used for the alternating sum need not supply the pairing. -/
theorem odd_equality_iff_paired (many : 3 ≤ P.card) (odd : Odd P.card)
    (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    (order : Antitone (side G ∘ f)) :
    4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2 ↔ HasPairedMST P :=
  (odd_equality many odd tree minimizes order).trans
    (ordinary_equality_iff_paired (by omega))

end Check
end
