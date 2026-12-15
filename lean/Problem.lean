module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# The problem, stated independently of the solution

The definitions and statements below use only Mathlib.
-/

@[expose] public section

noncomputable section
namespace Check
open scoped Classical

abbrev Point := EuclideanSpace ℝ (Fin 2)

/-- Euclidean length of one unordered pair. -/
def edgeLength {V : Type} (p : V → Point) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j => dist (p i) (p j), fun _ _ => dist_comm _ _⟩

/-- Sum of Euclidean lengths, counting each unordered edge once. -/
def length {V : Type} [Fintype V] (p : V → Point) (G : SimpleGraph V) : ℝ :=
  ∑ e ∈ G.edgeFinset, edgeLength p e

/-- Tree vertices are exactly the prescribed points. -/
def M (P : Finset Point) : ℝ :=
  ⨅ T : {T : SimpleGraph P // T.IsTree}, length Subtype.val T.val

/-- Additional vertices may be placed anywhere in the plane. -/
def S (P : Finset Point) : ℝ :=
  ⨅ Q : {Q : Finset Point // P ⊆ Q}, M Q.val

/-- Length of a single unoriented Euclidean edge. -/
def side {P : Finset Point} (G : SimpleGraph P) (e : G.edgeFinset) :=
  edgeLength (Subtype.val : P → Point) e.val

/-- The alternating sum of a list, starting with a plus sign. -/
def alt {n : ℕ} (x : Fin n → ℝ) :=
  ∑ i : Fin n, (if i.val % 2 = 0 then (1:ℝ) else -1) * x i

/-- The claim holds for every minimizing tree and every decreasing
ordering of its edges, including all tie-breaking choices. -/
def Correction : Prop :=
  ∀ (P : Finset Point), 2 ≤ P.card →
    ∀ G : SimpleGraph P, G.IsTree → length Subtype.val G = M P →
    ∀ (n : ℕ) (f : Fin n ≃ G.edgeFinset), Antitone (side G ∘ f) →
      3 * (M P)^2 + (alt (side G ∘ f))^2 ≤ 4 * (S P)^2

/-- A direct consequence with no ordering in the statement. -/
def EvenCorrection : Prop :=
  ∀ (P : Finset Point), 2 ≤ P.card → Even P.card →
    ∀ d : ℝ, 0 ≤ d → (∀ x ∈ P, ∀ y ∈ P, x ≠ y → d ≤ dist x y) →
      3 * (M P)^2 + d^2 ≤ 4 * (S P)^2

/-- The Euclidean Steiner ratio, with the shorter length in the numerator. -/
def planeSteinerRatio : ℝ :=
  ⨅ P : {P : Finset Point // 2 ≤ P.card}, S P.val / M P.val

end Check
end

/-!
## Pairing MST edges into two sides of equilateral triangles
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

/-- Each index supplies the two edges ab and ac, with either orientation
representing the same undirected edge. -/
def edgePairs {V K : Type} (a b c : K → V) : K ⊕ K → Sym2 V :=
  Sum.elim (fun i => s(a i,b i)) (fun i => s(a i,c i))

/-- All edges are partitioned into pairs. Each pair forms two sides of
a nondegenerate equilateral triangle, with its own side length. -/
def Paired {V : Type} (p : V → EuclideanSpace ℝ (Fin 2)) (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (a b c : Fin n → V),
    Function.Injective (edgePairs a b c) ∧ Set.range (edgePairs a b c) = G.edgeSet ∧
    ∀ i, 0 < dist (p (a i)) (p (b i)) ∧
      dist (p (a i)) (p (b i)) = dist (p (a i)) (p (c i)) ∧
      dist (p (a i)) (p (b i)) = dist (p (b i)) (p (c i))

def HasPairedMST (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ G : SimpleGraph P, G.IsTree ∧ Check.length Subtype.val G = Check.M P ∧ Paired Subtype.val G

end GP
end

/-! ## Staggered rows and their similarities -/

noncomputable section
namespace GP

def h : ℝ := Real.sqrt 3 / 2

def Chroma.Enclose.point (x y : ℝ) : Check.Point :=
  WithLp.toLp 2 (fun i => if i = 0 then x else y)

namespace Chroma.Equality
namespace Strip

abbrev Col (k : ℕ) := Fin (k+1)
abbrev Site (k : ℕ) := Col k ⊕ Col k

/-- Two rows with k+1 points each. The case k = 0 consists of just two points. -/
def sites (k : ℕ) : Site k → Check.Point := Sum.elim
  (fun i => Enclose.point i.val 0)
  (fun i => Enclose.point (i.val + 1/2) h)

end Strip

/-- The image of two equally long staggered rows under a plane similarity.
Reflections, translations and arbitrary positive scales are allowed. -/
def Zigzag {J : Type} (P : J → Check.Point) :=
  ∃ (k : ℕ) (d : ℝ) (f : Check.Point → Check.Point), 0<d ∧
    (∀ x y, ‖f x-f y‖ = d*‖x-y‖) ∧ Set.range P = Set.range (f ∘ Strip.sites k)

end Chroma.Equality
end GP

namespace Check
open GP GP.Chroma.Equality
open scoped Classical

/-- Theorem A, including sharpness. Theorem B is Correction above. -/
def GilbertPollak : Prop :=
  (∀ P : Finset Point, 2 ≤ P.card → Real.sqrt 3 / 2 * M P ≤ S P) ∧
  planeSteinerRatio = Real.sqrt 3 / 2

/-- Theorem C. The minimizing tree used to compute the alternating sum
may differ from the tree witnessing an equilateral pairing. -/
def EqualityCases : Prop :=
  ∀ P : Finset Point, 2 ≤ P.card →
    (S P = Real.sqrt 3 / 2 * M P ↔ HasPairedMST P) ∧
    (S P = Real.sqrt 3 / 2 * M P → Odd P.card) ∧
    ∀ G : SimpleGraph P, G.IsTree → length Subtype.val G = M P →
    ∀ (n : ℕ) (f : Fin n ≃ G.edgeFinset), Antitone (side G ∘ f) →
      (4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2 ↔
        if Even P.card then Zigzag (Subtype.val : P → Point) else HasPairedMST P)

end Check
end
