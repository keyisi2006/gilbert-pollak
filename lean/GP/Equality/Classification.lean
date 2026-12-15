module

public import GP.Equality.Odd
public import GP.Equality.Even

/-!
# The equality criterion in both parities
-/

@[expose] public section

noncomputable section
namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality GP.Chroma.Equality.Hex SimpleGraph
open scoped Classical

/-- One equality statement for both parities. -/
theorem quadratic_equality_iff {P : Finset Point} (many : 2 ≤ P.card)
    {G : SimpleGraph P} (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    {k : ℕ} {f : Fin k ≃ G.edgeFinset} (order : Antitone (side G ∘ f)) :
    4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2 ↔
      if Even P.card then Zigzag (Subtype.val : P → Point)
      else S P = Real.sqrt 3 / 2 * M P := by
  split
  · next e => exact even_equality_iff_zigzag many e tree minimizes order
  next h =>
    have odd := Nat.not_even_iff_odd.mp h
    have three : 3 ≤ P.card := by obtain ⟨i,q⟩ := odd;omega
    exact odd_equality three odd tree minimizes order

end Check
end

noncomputable section
namespace Check
open Finset GP GP.Chroma.Equality SimpleGraph
open scoped Classical

variable {P : Finset Point} {G : SimpleGraph P} {k : ℕ} {f : Fin k ≃ G.edgeFinset}

/-- A geometric characterization for every cardinality at least two. -/
theorem quadratic_equality_iff_shape (many : 2 ≤ P.card)
    (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    (order : Antitone (side G ∘ f)) :
    4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2 ↔
      if Even P.card then Zigzag (Subtype.val : P → Point)
      else HasPairedMST P := by
  split
  · next e => exact even_equality_iff_zigzag many e tree minimizes order
  next h =>
    have odd := Nat.not_even_iff_odd.mp h
    have three : 3 ≤ P.card := by obtain ⟨i,q⟩ := odd;omega
    exact odd_equality_iff_paired three odd tree minimizes order

end Check
end
