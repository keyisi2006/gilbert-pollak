module

public import Problem
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Order.Compact

/-!
# 有限网络、树的运动与重心坐标

把连通性写成实值函数的条件。树上给定各边的向量增量，并固定一个根的位置，可以唯一恢复所有顶点。
末节使用同一套记号，沿有向边累加重心坐标的正增量。
-/

@[expose] public section

/-!
## Labelled networks and a necessary condition for minimum edges

The scalar-potential characterization of connectivity avoids choices of
paths, orders or orientations. The networks can have parallel edges.
Only spanning networks are compared here, with no auxiliary vertices.
-/

noncomputable section
namespace GP

/-- Edge labels, with an arbitrary choice of orientations. -/
structure Net (V E : Type*) where
  src : E → V
  dst : E → V

namespace Net
open Finset

variable {V E U B : Type*}

def Connected (N : Net V E) : Prop :=
  ∀ f : V → ℝ, (∀ e, f (N.src e) = f (N.dst e)) → ∀ v w, f v = f w

lemma Connected.const {N : Net V E} (conn : N.Connected)
    {X : Type*} (f : V → X) (he : ∀ e, f (N.src e) = f (N.dst e)) (v w : V) :
    f v = f w := by
  classical
  have h := conn (fun x => if f v = f x then (1:ℝ) else 0) (by
    intro e
    rw [he e]) v w
  by_contra ne
  simp [ne] at h

/-- The cut characterization is equivalent to the scalar one. -/
theorem connected_iff {N : Net V E} : N.Connected ↔
    ∀ A : Set V, (∀ e, N.src e ∈ A ↔ N.dst e ∈ A) → ∀ v ∈ A, ∀ w, w ∈ A := by
  constructor
  · intro conn A h v hv w
    exact (conn.const (fun x => x ∈ A) (fun e => propext (h e)) v w).mp hv
  · intro hc f h v w
    exact hc {x | f v = f x} (by intro e; simp only [Set.mem_ofPred_eq, h]) v rfl w

def wt (N : Net V E) (d : V → V → ℝ) (e : E) := d (N.src e) (N.dst e)

def cost [Fintype E] (N : Net V E) (d : V → V → ℝ) := ∑ e, N.wt d e

/-- Comparison with arbitrary finite connected edge families. We use
Type 0 for cost comparisons so networks on different subsets may be
combined directly. -/
structure Minimum {V E : Type} [Fintype E] (N : Net V E) (d : V → V → ℝ) : Prop where
  connected : N.Connected
  le (B : Type) [Fintype B] (W : Net V B) : W.Connected → N.cost d ≤ W.cost d

section
variable {V E U B : Type} [Fintype E] [Fintype B]
  {N : Net V E} {A : Net U B} {d : V → V → ℝ} {d' : U → U → ℝ}

/-- Two strictly shorter links cannot bypass an MST edge. -/
theorem Minimum.no_bypass (hn : Minimum N d) (e : E) (z : V)
    (a : d (N.src e) z < N.wt d e) (b : d z (N.dst e) < N.wt d e) :
    False := by
  classical
  let P : Net V E := ⟨N.src, fun j => if j = e then z else N.dst j⟩
  let Q : Net V E := ⟨fun j => if j = e then z else N.src j, N.dst⟩
  have bad (W : Net V E) (h : W.wt d e < N.wt d e)
      (other : ∀ j, j ≠ e → W.wt d j = N.wt d j) : ¬ W.Connected := by
    intro hw
    have he := hn.le _ _ hw
    have hlt : W.cost d < N.cost d := by
      unfold cost
      apply sum_lt_sum
      · intro j _
        by_cases hj : j = e
        · exact hj ▸ h.le
        · exact (other j hj).le
      · exact ⟨e, mem_univ e, h⟩
    exact he.not_gt hlt
  have hp : ¬ P.Connected := bad P (by simpa [wt, P] using a) (by
    intro j hj
    simp [wt, P, hj])
  have hq : ¬ Q.Connected := bad Q (by simpa [wt, Q] using b) (by
    intro j hj
    simp [wt, Q, hj])
  unfold Connected at hp hq
  push Not at hp hq
  obtain ⟨f, hf, x, y, hxy⟩ := hp
  obtain ⟨g, hg, u, w, huw⟩ := hq
  have hfz : f (N.src e) = f z := by simpa [P] using hf e
  have hgz : g z = g (N.dst e) := by simpa [Q] using hg e
  have fs (j : E) (hj : j ≠ e) : f (N.src j) = f (N.dst j) := by
    simpa [P, hj] using hf j
  have gs (j : E) (hj : j ≠ e) : g (N.src j) = g (N.dst j) := by
    simpa [Q, hj] using hg j
  have gf : g (N.src e) ≠ g z := by
    intro eq
    apply huw
    apply hn.connected g
    intro j
    by_cases hj : j = e
    · rw [hj, eq, hgz]
    · exact gs j hj
  have combined : ∀ j,
      (g (N.src e) - g z) * f (N.src j) + (f (N.dst e) - f z) * g (N.src j) =
      (g (N.src e) - g z) * f (N.dst j) + (f (N.dst e) - f z) * g (N.dst j) := by
    intro j
    by_cases hj : j = e
    · rw [hj, hfz, ← hgz]
      ring
    rw [fs j hj, gs j hj]
  have zero := hn.connected
    (fun v => (g (N.src e) - g z) * f v + (f (N.dst e) - f z) * g v)
    combined (N.dst e) z
  have fz : f (N.dst e) = f z := by
    rw [← hgz] at zero
    exact mul_left_cancel₀ (sub_ne_zero.mpr gf) (add_right_cancel zero)
  apply hxy
  apply hn.connected f
  intro j
  by_cases hj : j = e
  · rw [hj, hfz, fz]
  · exact fs j hj

end
end Net
end GP
end

/-!
## Incidence matrices of finite trees

We use the elementary definition of a tree as a connected edge family
with one fewer edge than vertices. Our incidence map remembers the value
at one vertex in addition to all differences. For a tree this is an
isomorphism. Surjectivity on every induced subnetwork proves the existence
of a vertex with at most one neighbor in any nonempty vertex subset.
-/

noncomputable section
namespace GP.Net
open Finset

variable {V E : Type*} {N : Net V E}

section
variable (N : Net V E) (F : Type*) [AddCommGroup F] [Module ℝ F]

def δ : (V → F) →ₗ[ℝ] (E → F) where
  toFun p e := p (N.dst e) - p (N.src e)
  map_add' p q := by ext e; simp; abel
  map_smul' t p := by ext e; simp [smul_sub]

lemma δ_apply (p : V → F) (e : E) : N.δ F p e = p (N.dst e) - p (N.src e) := rfl

def pinned (r : V) : (V → F) →ₗ[ℝ] (Option E → F) where
  toFun p
    | none => p r
    | some e => N.δ F p e
  map_add' p q := by ext e; cases e <;> simp
  map_smul' a p := by ext e; cases e <;> simp

@[simp] lemma pinned_none (r : V) (p : V → F) : N.pinned F r p none = p r := rfl

@[simp] lemma pinned_some (r : V) (p : V → F) (e : E) :
    N.pinned F r p (some e) = p (N.dst e) - p (N.src e) := rfl

variable {N F}

lemma Connected.pinned_injective (conn : N.Connected) (r : V) :
    Function.Injective (N.pinned F r) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  have h0 : p r = 0 := congrFun hp none
  have step (e : E) : p (N.src e) = p (N.dst e) :=
    (sub_eq_zero.mp (show p (N.dst e) - p (N.src e) = 0 from congrFun hp (some e))).symm
  ext v
  exact (conn.const p step v r).trans h0

end

variable [Fintype V] [Fintype E]

structure IsTree (N : Net V E) : Prop where
  conn : N.Connected
  count : Fintype.card V = Fintype.card E + 1

lemma IsTree.pinned_bijective (tree : N.IsTree)
    (F : Type*) [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (r : V) :
    Function.Bijective (N.pinned F r) := by
  have dim : Module.finrank ℝ (V → F) = Module.finrank ℝ (Option E → F) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    simp [tree.count]
  have hinj : Function.Injective (N.pinned F r) := tree.conn.pinned_injective r
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hinj⟩

/-- One can impose arbitrary differences on the edges of an induced
subgraph of a tree, also prescribing the value at one vertex. -/
def Inside (N : Net V E) (S : Set V) (e : E) : Prop :=
  N.src e ∈ S ∧ N.dst e ∈ S

def induce (N : Net V E) (S : Set V) : Net S {e // N.Inside S e} :=
  ⟨fun e => ⟨_, e.property.1⟩, fun e => ⟨_, e.property.2⟩⟩

theorem IsTree.induced_surjective (tree : N.IsTree) {S : Set V} (r : S) :
    Function.Surjective ((N.induce S).pinned ℝ r) := by
  intro d
  let embed := Option.map (Subtype.val : {e // N.Inside S e} → E)
  have inj : Function.Injective embed := Option.map_injective Subtype.val_injective
  obtain ⟨p, hp⟩ := (tree.pinned_bijective ℝ r.val).2 (Function.extend embed d 0)
  refine ⟨fun v => p v.val, ?_⟩
  ext e
  have he := (congrFun hp (embed e)).trans (inj.extend_apply d 0 e)
  cases e <;> exact he

theorem IsTree.induced_sparse (tree : N.IsTree) {S : Set V} (r : S)
    [Fintype S] [Fintype {e // N.Inside S e}] :
    Fintype.card {e // N.Inside S e} < Fintype.card S := by
  have h := LinearMap.finrank_le_finrank_of_surjective (tree.induced_surjective r)
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_option] at h
  exact h

def Touch (N : Net V E) (v : V) (e : E) : Prop := N.src e = v ∨ N.dst e = v

lemma sparse_vertex (small : Fintype.card E < Fintype.card V) (N : Net V E) :
    ∃ v : V, ∀ e f, N.Touch v e → N.Touch v f → e = f := by
  classical
  by_contra! h
  let w (v : V) (e : E) : ℕ := (if N.src e = v then 1 else 0) +
    (if N.dst e = v then 1 else 0)
  have pair (v : V) (e : E) (he : N.Touch v e) : 1 ≤ w v e := by
    rcases he with he|he <;> simp [w, he]
  have low (v : V) : 2 ≤ ∑ e, w v e := by
    obtain ⟨e, f, he, hf, hne⟩ := h v
    have hl : 2 ≤ ∑ j ∈ ({e, f} : Finset E), w v j := by
      rw [sum_pair hne]
      exact add_le_add (pair v e he) (pair v f hf)
    exact hl.trans (sum_le_sum_of_subset (subset_univ _))
  have count (e : E) : ∑ v, w v e = 2 := by
    simp [w, sum_add_distrib]
  have hsum := sum_le_sum (s := univ) (fun i _ => low i)
  rw [sum_comm] at hsum
  simp only [count, sum_const, card_univ, smul_eq_mul] at hsum
  omega

theorem IsTree.leaf_in (tree : N.IsTree) {S : Set V} (hne : S.Nonempty) :
    ∃ v ∈ S, ∀ e f, N.Touch v e → N.Touch v f →
      N.Inside S e → N.Inside S f → e = f := by
  classical
  obtain ⟨r, hr⟩ := hne
  have hs := tree.induced_sparse (S := S) ⟨r, hr⟩
  obtain ⟨v, hv⟩ := sparse_vertex hs (N.induce S)
  have touch (e : E) (he : N.Touch v.val e) (hi : N.Inside S e) :
      (N.induce S).Touch v ⟨e, hi⟩ := by
    rcases he with he|he
    · left; exact Subtype.ext he
    · right; exact Subtype.ext he
  refine ⟨v.val, v.property, ?_⟩
  intro e f he hf ie if'
  exact congrArg Subtype.val (hv _ _ (touch e he ie) (touch f hf if'))

/-- The total incidence count also allows loops (counted twice). -/
def incidence [DecidableEq V] (N : Net V E) (v : V) (e : E) : ℕ :=
    (if N.src e = v then 1 else 0) + (if N.dst e = v then 1 else 0)

def deg [DecidableEq V] (N : Net V E) (v : V) : ℕ := ∑ e, N.incidence v e

lemma handshaking [DecidableEq V] (N : Net V E) :
    ∑ v, N.deg v = 2 * Fintype.card E := by
  unfold deg
  rw [sum_comm]
  have h (e : E) : ∑ v, N.incidence v e = 2 := by simp [incidence, sum_add_distrib]
  simp only [h, sum_const, card_univ, smul_eq_mul, mul_comm]

/-- Edge count for a trivalent tree with labelled leaves. -/
theorem IsTree.full_count [DecidableEq V] (tree : N.IsTree) (marks : Finset V)
    (full : ∀ v, N.deg v = if v ∈ marks then 1 else 3) :
    Fintype.card E + 3 = 2 * marks.card := by
  have id (v : V) : N.deg v + 2 * (if v ∈ marks then 1 else 0) = 3 := by
    rw [full]
    split <;> norm_num
  have hs := sum_congr (s₁ := univ) rfl (fun v _ => id v)
  rw [sum_add_distrib, handshaking, ← mul_sum, sum_boole] at hs
  have eq : ({v | v ∈ marks} : Finset V) = marks := by ext; simp
  rw [eq, Nat.cast_id, sum_const, card_univ, tree.count, smul_eq_mul] at hs
  omega

end GP.Net
end

/-!
## Supporting functional of Euclidean length

At a nonzero vector the slope gives a supporting linear functional.
-/

noncomputable section
namespace GP
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def slope (u : F) : F →ₗ[ℝ] ℝ where
  toFun x := inner ℝ u x / ‖u‖
  map_add' x y := by rw [inner_add_right, add_div]
  map_smul' t x := by
    rw [real_inner_smul_right, mul_div_assoc]
    rfl

lemma slope_mul (u v : F) (hu : u ≠ 0) : slope u v * ‖u‖ = inner ℝ u v :=
  div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)

lemma slope_self (u : F) (hu : u ≠ 0) : slope u u = ‖u‖ := by
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hu)
  rw [slope_mul _ _ hu, real_inner_self_eq_norm_sq, sq]

lemma slope_le (u v : F) (hu : u ≠ 0) : slope u v ≤ ‖v‖ := by
  change inner ℝ u v / ‖u‖ ≤ ‖v‖
  rw [div_le_iff₀ (norm_pos_iff.mpr hu), mul_comm ‖v‖]
  exact real_inner_le_norm _ _

lemma support (u v : F) (hu : u ≠ 0) :
    ‖u‖ + slope u v ≤ ‖u + v‖ := by
  simpa only [map_add, slope_self u hu] using slope_le u (u+v) hu

/-- A global quadratic majorant. Together with the lower supporting
plane it gives a calculus-free first variation with an explicit error. -/
lemma length_upper (u v : F) (hu : u ≠ 0) (t : ℝ) :
    ‖u + t • v‖ ≤ ‖u‖ + t * slope u v + t^2 * (‖v‖^2 / (2*‖u‖)) := by
  have hn := norm_pos_iff.mpr hu
  have he : (2 * ‖u‖) * (‖v‖^2 / (2 * ‖u‖)) = ‖v‖^2 :=
    mul_div_cancel₀ _ (by positivity)
  have hs := norm_add_sq_real u (t • v)
  rw [real_inner_smul_right, ← slope_mul u v hu,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
  apply le_of_mul_le_mul_left _ (show 0 < 2 * ‖u‖ by positivity)
  linarith only [hs, congrArg (fun c : ℝ => t^2 * c) he, sq_nonneg (‖u+t • v‖ - ‖u‖)]

end GP
end

/-!
## Linear coordinates for the variations
-/

noncomputable section
namespace GP
open Finset Filter Topology

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma along_at {x : X} {p : X → Prop}
    (hp : ∀ᶠ y in 𝓝 x, p y) (v : X) :
    ∃ t : ℝ, 0 < t ∧ p (x + t • v) := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] (0:ℝ)) (𝓝 x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (hc.tendsto 0)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (pos.and (ht.eventually hp)).exists

lemma along_zero {p : X → Prop} (hp : ∀ᶠ y in 𝓝 0, p y) (v : X) :
    ∃ t : ℝ, 0 < t ∧ p (t • v) := by
  simpa only [zero_add] using along_at hp v

end GP
end

/-!
## Independent directions at a trivalent vertex
-/

noncomputable section
namespace GP

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Independent (u v : F) : Prop :=
  ∀ a b : ℝ, a • u + b • v = 0 → a = 0 ∧ b = 0

lemma Independent.scalar {u v : F} (h : Independent u v)
    {a b : ℝ} (he : a • u = b • v) : a = 0 ∧ b = 0 := by
  have ht := h a (-b) (by rw [he, neg_smul, add_neg_cancel])
  exact ⟨ht.1, neg_eq_zero.mp ht.2⟩

end GP
end

/-!
## Length motions of trees

Tree edge lengths can vary independently, keeping the directions fixed.
Every nonzero motion is visible on every connected graph on the leaves.
The proof of visibility uses a leaf of the induced subgraph of vertices
moving at a different velocity, so no pruning convention is involved.
-/

noncomputable section
namespace GP

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem independent_gram {u v : F} (nz : ‖u‖^2 * ‖v‖^2 ≠ (inner ℝ u v)^2) :
    Independent u v := by
  intro a b eq
  have hu := congrArg (inner ℝ u) eq
  have hv := congrArg (inner ℝ v) eq
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, inner_zero_right] at hu
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm u v, inner_zero_right] at hv
  have nonzero := sub_ne_zero.mpr nz
  constructor
  · apply mul_right_cancel₀ nonzero
    linear_combination ‖v‖^2 * hu - inner ℝ u v * hv
  · apply mul_right_cancel₀ nonzero
    linear_combination ‖u‖^2 * hv - inner ℝ u v * hu

theorem independent_oblique {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (angle : inner ℝ u v = 1/2 ∨ inner ℝ u v = -(1/2)) : Independent u v := by
  apply independent_gram
  rcases angle with h|h <;> norm_num [hu, hv, h]

namespace Net
variable {V I A : Type*} {T : Net V A} {dir : A → F} {mark : I → V}

/-- Directions of a trivalent junction are unoriented here.
They must be pairwise nonparallel. -/
def Trivalent (T : Net V A) (mark : I → V) (dir : A → F) : Prop :=
  ∀ x, x ∉ Set.range mark →
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      T.Touch x i ∧ T.Touch x j ∧ T.Touch x k ∧
      Independent (dir i) (dir j) ∧ Independent (dir i) (dir k) ∧
      Independent (dir j) (dir k)

def Follows (T : Net V A) (dir : A → F) (s : A → ℝ) (w : V → F) : Prop :=
  ∀ e, w (T.dst e) - w (T.src e) = s e • dir e

theorem Follows.at_boundary {s : A → ℝ} {w : V → F} (h : T.Follows dir s w)
    {x : V} {e : A} {c : F} (hx : w x ≠ c) (he : T.Touch x e)
    (crosses : ¬ T.Inside {v | w v ≠ c} e) :
    ∃ t : ℝ, w x - c = t • dir e := by
  change ¬ (w (T.src e) ≠ c ∧ w (T.dst e) ≠ c) at crosses
  have hed := h e
  rcases he with src|dst
  · rw [src] at crosses hed
    have fixed : w (T.dst e) = c := by by_contra bad; exact crosses ⟨hx, bad⟩
    rw [fixed] at hed
    exact ⟨-s e, by rw [neg_smul, ← hed, neg_sub]⟩
  · rw [dst] at crosses hed
    have fixed : w (T.src e) = c := by by_contra bad; exact crosses ⟨bad, hx⟩
    rw [fixed] at hed
    exact ⟨s e, hed⟩

variable [Fintype V] [Fintype A]

theorem IsTree.determined (tree : T.IsTree) (junctions : T.Trivalent mark dir)
    {s : A → ℝ} {w : V → F} (travel : T.Follows dir s w)
    {c : F} (fixed : ∀ i, w (mark i) = c) : ∀ v, w v = c := by
  by_contra! bad
  let S := {v | w v ≠ c}
  have ne : S.Nonempty := bad
  obtain ⟨x, hx, single⟩ := tree.leaf_in ne
  change w x ≠ c at hx
  have internal : x ∉ Set.range mark := by
    rintro ⟨i, rfl⟩
    exact hx (fixed i)
  obtain ⟨i,j,k,ij,ik,jk,hi,hj,hk,pij,pik,pjk⟩ := junctions x internal
  have two (a b : A) (ha : T.Touch x a) (hb : T.Touch x b)
      (ind : Independent (dir a) (dir b)) :
      T.Inside S a ∨ T.Inside S b := by
    by_contra! hn
    obtain ⟨r, hr⟩ := travel.at_boundary hx ha hn.1
    obtain ⟨t, ht⟩ := travel.at_boundary hx hb hn.2
    have h0 := (ind.scalar (hr.symm.trans ht)).1
    rw [h0, zero_smul] at hr
    exact hx (sub_eq_zero.mp hr)
  rcases two i j hi hj pij with ei|ej
  · rcases two j k hj hk pjk with ej|ek
    · exact ij (single i j hi hj ei ej)
    · exact ik (single i k hi hk ei ek)
  · rcases two i k hi hk pik with ei|ek
    · exact ij (single i j hi hj ei ej)
    · exact jk (single j k hj hk ej ek)

theorem IsTree.visible (tree : T.IsTree) (junctions : T.Trivalent mark dir)
    (directions : ∀ a, dir a ≠ 0) {s : A → ℝ} {w : V → F} (travel : T.Follows dir s w)
    (hs : s ≠ 0) [Nonempty I] :
    ∃ i j, w (mark i) ≠ w (mark j) := by
  by_contra! fixed
  obtain ⟨i⟩ := ‹Nonempty I›
  have eq := tree.determined junctions travel (fun j => fixed j i)
  apply hs
  ext a
  have h := travel a
  rw [eq (T.dst a), eq (T.src a), sub_self, eq_comm, smul_eq_zero] at h
  exact h.resolve_right (directions a)

omit [Fintype V] [Fintype A] in
def rates (dir : A → F) : (A → ℝ) →ₗ[ℝ] (Option A → F) :=
  LinearMap.pi (fun a => match a with
    | none => 0
    | some i => (LinearMap.proj i).smulRight (dir i))

variable [FiniteDimensional ℝ F]

/-- All length velocities are simultaneously realizable. -/
def IsTree.motion (tree : T.IsTree) (r : V) (dir : A → F) :
    (A → ℝ) →ₗ[ℝ] (V → F) :=
  (LinearEquiv.ofBijective (T.pinned F r) (tree.pinned_bijective F r)).symm.toLinearMap.comp
    (rates dir)

lemma IsTree.motion_pinned (tree : T.IsTree) (r : V) (dir : A → F) (s : A → ℝ) :
    T.pinned F r (tree.motion r dir s) = rates dir s :=
  (LinearEquiv.ofBijective _ (tree.pinned_bijective F r)).apply_symm_apply _

lemma IsTree.motion_follows (tree : T.IsTree) (r : V) (dir : A → F) (s : A → ℝ) :
    T.Follows dir s (tree.motion r dir s) :=
  fun a => congrFun (tree.motion_pinned r dir s) (some a)

end Net
end GP
end

/-!
## Summing the new lengths in a direction-preserving motion
-/

noncomputable section
namespace GP
open Finset Filter Topology
variable {V A I E W : Type*} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

namespace Net

def onEdges (N : Net V E) (B : Finset E) : Net V B :=
  ⟨fun e => N.src e, fun e => N.dst e⟩

def mapV (N : Net V E) (m : V → I) : Net I E :=
  ⟨m ∘ N.src, m ∘ N.dst⟩

def length (N : Net V E) (p : V → F) (B : Finset E) : ℝ :=
  ∑ e ∈ B, ‖N.δ F p e‖

def Joins (N : Net V E) (e : E) (x y : V) : Prop :=
  (N.src e = x ∧ N.dst e = y) ∨ (N.src e = y ∧ N.dst e = x)

variable {N : Net V E} {p : V → F} {e f : E} {x y : V}

variable {T : Net V A} {dir : A → F} {l : A → ℝ}

structure Directions (T : Net V A) (p : V → F) (dir : A → F) (l : A → ℝ) : Prop where
  pos : ∀ a, 0 < l a
  unit : ∀ a, ‖dir a‖ = 1
  vec : ∀ a, T.δ F p a = l a • dir a

lemma Directions.ne (u : T.Directions p dir l) (a : A) : dir a ≠ 0 := by
  intro h
  have he := u.unit a
  simp [h] at he

variable [Fintype V] [Fintype A] [FiniteDimensional ℝ F]

lemma Directions.local_length (u : T.Directions p dir l) (tree : T.IsTree) (r : V) :
    ∀ᶠ s in 𝓝 (0 : A → ℝ),
      T.length (p + tree.motion r dir s) univ = T.length p univ + ∑ a, s a := by
  have pos : ∀ᶠ s in 𝓝 (0 : A → ℝ), ∀ a, 0 < l a + s a := by
    apply Filter.eventually_all.mpr
    intro a
    have hc : Continuous (fun s : A → ℝ => l a + s a) := by fun_prop
    exact (hc.tendsto 0).eventually_const_lt (by simpa using u.pos a)
  filter_upwards [pos] with s hs
  unfold length
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have diff : T.δ F (tree.motion r dir s) a = s a • dir a :=
    tree.motion_follows r dir s a
  rw [map_add, Pi.add_apply, u.vec, diff, ← add_smul, norm_smul,
    Real.norm_of_nonneg (hs a).le, norm_smul, Real.norm_of_nonneg (u.pos a).le,
    u.unit, mul_one, mul_one]

end Net

end GP
end

/-!
## Directed accounting on a connected network

Repeated vertices and cycles are allowed. One rooted path to each
terminal suffices to pay for the increase of its barycentric coordinate.
-/

noncomputable section
namespace GP
open Finset

variable {V E I : Type*}

/-- Reachability by a finite directed walk, with edge labels in E. -/
inductive Reaches (src dst : E → V) (r : V) : V → Prop where
  | root : Reaches src dst r r
  | step (e : E) : Reaches src dst r (src e) → Reaches src dst r (dst e)

def gain (src dst : E → V) (f : V → ℝ) (e : E) : ℝ :=
  max (f (dst e) - f (src e)) 0

variable {src dst : E → V} {r v : V}

lemma gain_nonneg (src dst : E → V) (f : V → ℝ) (e : E) : 0 ≤ gain src dst f e :=
  le_max_right _ _

lemma gain_step (src dst : E → V) (f : V → ℝ) (e : E) :
    f (dst e) ≤ f (src e) + gain src dst f e := by
  have h : f (dst e) - f (src e) ≤ gain src dst f e := le_max_left _ _
  linarith

/-- The finite support of a walk suffices to pay the increase to its last vertex
and to any visited head. We may start at the final visit to the root. -/
theorem Reaches.support (h : Reaches src dst r v) (f : V → ℝ) :
    ∃ s : Finset E,
      f v ≤ f r + ∑ e ∈ s, gain src dst f e ∧
      (∀ e ∈ s, f (dst e) ≤ f r + ∑ j ∈ s, gain src dst f j) ∧
      (∀ e ∈ s, ∀ g ∈ s, src e = r → src g = r → e = g) := by
  classical
  induction h with
  | root => exact ⟨∅, by simp⟩
  | step e _ ih =>
    by_cases er : src e = r
    · have he := gain_step src dst f e
      rw [er] at he
      refine ⟨{e}, by simpa using he, ?_, ?_⟩
      · simpa using he
      · simp
    obtain ⟨s, hv, hs, hr⟩ := ih
    by_cases es : e ∈ s
    · exact ⟨s, hs e es, hs, hr⟩
    have he : f (dst e) ≤ f r + ∑ j ∈ insert e s, gain src dst f j := by
      rw [sum_insert es]
      linarith [gain_step src dst f e]
    refine ⟨insert e s, he, ?_, ?_⟩
    · intro g hg
      rcases mem_insert.mp hg with rfl | hgs
      · exact he
      · rw [sum_insert es]
        linarith [hs g hgs, gain_nonneg src dst f e]
    · intro i hi j hj ir jr
      rcases mem_insert.mp hi with rfl | his
      · exact (er ir).elim
      rcases mem_insert.mp hj with rfl | hjs
      · exact (er jr).elim
      exact hr i his j hjs ir jr

section
variable [Fintype E]

theorem Reaches.bound (h : Reaches src dst r v) (f : V → ℝ) :
    f v - f r ≤ ∑ e, gain src dst f e := by
  obtain ⟨s, hs, -⟩ := h.support f
  have hle : ∑ e ∈ s, gain src dst f e ≤ ∑ e, gain src dst f e :=
    sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun e _ _ => gain_nonneg src dst f e)
  linarith

variable [Fintype I]

def charge (src dst : E → V) (b : V → I → ℝ) (e : E) : ℝ :=
  ∑ i, gain src dst (fun v => b v i) e

/-- Only aggregate hypotheses on the potential at the root and the
specified terminal coordinates are needed. -/
structure Labels (src dst : E → V) (r : V) (b : V → I → ℝ) (terminal : I → V) : Prop where
  paths (i : I) : Reaches src dst r (terminal i)
  unit (i : I) : b (terminal i) i = 1
  mass : ∑ i, b r i = 1

variable {b : V → I → ℝ} {terminal : I → V}

theorem Labels.cost (h : Labels src dst r b terminal) :
    (Fintype.card I : ℝ) - 1 ≤ ∑ e, charge src dst b e := by
  unfold charge
  rw [sum_comm]
  have key (i : I) : 1 - b r i ≤ ∑ e, gain src dst (fun v => b v i) e := by
    simpa only [h.unit] using (h.paths i).bound (fun v => b v i)
  have hx := sum_le_sum (s := univ) (fun i _ => key i)
  simpa only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, h.mass] using hx

theorem Labels.lowerBound (h : Labels src dst r b terminal)
    {a : ℝ} (ha : 0 ≤ a) {len : E → ℝ}
    (localBound : ∀ e, a * charge src dst b e ≤ len e) :
    a * ((Fintype.card I : ℝ) - 1) ≤ ∑ e, len e := by
  calc
    _ ≤ a * ∑ e, charge src dst b e := mul_le_mul_of_nonneg_left h.cost ha
    _ = ∑ e, a * charge src dst b e := mul_sum _ _ _
    _ ≤ _ := sum_le_sum (fun e _ => localBound e)

end
end GP
end

/-!
## The local estimate in an equilateral cell

A step is certified by two barycentric expressions in the same Euclidean
triangle. A different triangle can be used for every edge of the directed
network. Images of different vertices may coincide. Only the labels, not
equality of the developed images, are used to count demands.
-/

noncomputable section
namespace GP
open Finset

lemma h_pos : 0 < h := by unfold h; positivity
lemma h_sq : h ^ 2 = 3 / 4 := by
  unfold h
  rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  norm_num

def rise3 (x y z : ℝ) : ℝ := max x 0 + (max y 0 + max z 0)

/-- For a triple of zero sum, total increase equals the absolute value
of one of the entries. -/
lemma rise3_sq {x y z : ℝ} (s : x + y + z = 0) :
    rise3 x y z ^ 2 = x ^ 2 ∨ rise3 x y z ^ 2 = y ^ 2 ∨ rise3 x y z ^ 2 = z ^ 2 := by
  unfold rise3
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy <;>
    rcases le_total 0 z with hz|hz <;>
    simp only [max_eq_left, max_eq_right, hx, hy, hz, zero_add, add_zero,
      or_true, true_or]
  all_goals first
    | exact Or.inl (by rw [show y + z = -x by linarith, neg_sq])
    | exact Or.inr (Or.inl (by rw [show x + z = -y by linarith, neg_sq]))
    | exact Or.inr (Or.inr (by rw [show x + y = -z by linarith, neg_sq]))
    | exact Or.inl (by rw [show x = 0 by linarith, show y = 0 by linarith,
        show z = 0 by linarith]; norm_num)
    | exact Or.inl (by rw [show x = 0 by linarith])

/-- The squared slack is exactly a squared difference of two coordinates. -/
lemma rise3_remainder {x y z : ℝ} (s : x + y + z = 0) :
    let R := 4 * (y^2 + y*z + z^2) - 3 * (rise3 x y z)^2
    R = (y - z)^2 ∨ R = (x - z)^2 ∨ R = (x - y)^2 := by
  dsimp only
  have ex : x = -(y+z) := by linarith
  rcases rise3_sq s with a|b|c
  · left; rw [a, ex]; ring
  · right; left; rw [b, ex]; ring
  · right; right; rw [c, ex]; ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {A B C : F} {d : ℝ}

structure Equilateral (A B C : F) (d : ℝ) : Prop where
  ab : ‖B - A‖ = d
  ac : ‖C - A‖ = d
  bc : ‖B - C‖ = d

lemma Equilateral.gram (u : Equilateral A B C d) :
    2 * inner ℝ (B - A) (C - A) = d^2 := by
  have e := norm_sub_sq_real (B-A) (C-A)
  rw [sub_sub_sub_cancel_right, u.bc, u.ab, u.ac] at e
  linarith

lemma Equilateral.sq (u : Equilateral A B C d) {x y z : ℝ} (s : x + y + z = 0) :
    ‖x • A + y • B + z • C‖^2 = d^2 * (y^2 + y*z + z^2) := by
  have step : x • A + y • B + z • C = y • (B-A) + z • (C-A) := by
    rw [show x = -(y+z) by linarith]
    module
  rw [step, norm_add_sq_real, norm_smul, norm_smul, u.ab, u.ac,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (y*z) * u.gram

lemma Equilateral.defect (u : Equilateral A B C d) {x y z : ℝ} (s : x + y + z = 0) :
    4 * (‖x • A + y • B + z • C‖^2 - (h * d * rise3 x y z)^2) =
      d^2 * (4 * (y^2 + y*z + z^2) - 3 * (rise3 x y z)^2) := by
  rw [u.sq s, mul_pow, mul_pow, h_sq]
  ring

lemma Equilateral.bound (u : Equilateral A B C d) (hd : 0 < d)
    {x y z : ℝ} (s : x + y + z = 0) :
    h * d * rise3 x y z ≤ ‖x • A + y • B + z • C‖ := by
  have hp : 0 ≤ rise3 x y z := by
    unfold rise3
    exact add_nonneg (le_max_right _ _)
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  apply (sq_le_sq₀ (mul_nonneg (mul_pos h_pos hd).le hp) (norm_nonneg _)).mp
  have hn : 0 ≤ 4 * (y^2 + y*z + z^2) - 3 * (rise3 x y z)^2 := by
    rcases rise3_remainder s with he|he|he <;> rw [he] <;> exact sq_nonneg _
  linarith only [u.defect s, mul_nonneg (sq_nonneg d) hn]

variable {I V E : Type*} {i j k : I}

/-- A point with the given (labelled) barycentric coordinates in one cell.
Nonnegativity is deliberately unnecessary for the estimate. -/
structure InCell (p : I → F) (i j k : I) (b : I → ℝ) (z : F) : Prop where
  mass : b i + b j + b k = 1
  repr : z = b i • p i + b j • p j + b k • p k
  support (l : I) : l ≠ i → l ≠ j → l ≠ k → b l = 0

/-- A segment with both ends in the same cell of side d. -/
structure Step (p : I → F) (q : V → F) (b : V → I → ℝ)
    (d : ℝ) (v w : V) (i j k : I) : Prop where
  tri : Equilateral (p i) (p j) (p k) d
  start : InCell p i j k (b v) (q v)
  finish : InCell p i j k (b w) (q w)

variable {p : I → F} {q : V → F} {b : V → I → ℝ} {v w : V}

lemma Step.mass (u : Step p q b d v w i j k) :
    (b w i - b v i) + (b w j - b v j) + (b w k - b v k) = 0 := by
  linarith [u.start.mass, u.finish.mass]

lemma Step.diff (u : Step p q b d v w i j k) :
    q w - q v = (b w i - b v i) • p i + (b w j - b v j) • p j +
      (b w k - b v k) • p k := by
  rw [u.start.repr, u.finish.repr]
  module

variable [Fintype I] {src dst : E → V} {e : E}

lemma Step.charge_eq (u : Step p q b d (src e) (dst e) i j k) (hd : 0 < d) :
    charge src dst b e = rise3 (b (dst e) i - b (src e) i)
      (b (dst e) j - b (src e) j) (b (dst e) k - b (src e) k) := by
  classical
  have hij : i ≠ j := by
    intro h
    have he := u.tri.ab
    rw [h, sub_self, norm_zero] at he
    exact hd.ne he
  have hik : i ≠ k := by
    intro h
    have he := u.tri.ac
    rw [h, sub_self, norm_zero] at he
    exact hd.ne he
  have hjk : j ≠ k := by
    intro h
    have he := u.tri.bc
    rw [h, sub_self, norm_zero] at he
    exact hd.ne he
  unfold charge
  rw [← sum_subset (subset_univ ({i,j,k} : Finset I)) ?_,
    sum_insert (show i ∉ ({j,k} : Finset I) by simp [hij, hik]), sum_pair hjk]
  · rfl
  · intro l _ hl
    simp at hl
    obtain ⟨li, lj, lk⟩ := hl
    simp only [gain, u.start.support l li lj lk, u.finish.support l li lj lk,
      sub_self, max_self]

lemma Step.bound (u : Step p q b d (src e) (dst e) i j k) (hd : 0 < d) :
    h * d * charge src dst b e ≤ ‖q (dst e) - q (src e)‖ := by
  rw [u.charge_eq hd, u.diff]
  exact u.tri.bound hd u.mass

end GP
end

/-!
## Rooted orientations of connected networks

An orientation with all edges at the root pointing out is selected
by maximizing the number of reachable vertices. Acyclicity is not needed.
-/

noncomputable section
namespace GP
open Finset

namespace Net
variable {V E : Type*}

def flip (N : Net V E) (s : E → Bool) : Net V E :=
  ⟨fun e => if s e then N.dst e else N.src e,
   fun e => if s e then N.src e else N.dst e⟩

def Directs (N M : Net V E) : Prop :=
  ∀ e, (M.src e = N.src e ∧ M.dst e = N.dst e) ∨
       (M.src e = N.dst e ∧ M.dst e = N.src e)

def AtRoot (N : Net V E) (r : V) (e : E) : Prop :=
  N.src e = r ∨ N.dst e = r

def Outward (N M : Net V E) (r : V) : Prop :=
  ∀ e, N.AtRoot r e → M.src e = r

variable {N M : Net V E} {r : V}

lemma flip_directs (N : Net V E) (s : E → Bool) : N.Directs (N.flip s) := by
  intro e
  cases h : s e <;> simp [flip, h]

lemma Directs.connected (hd : N.Directs M) (hc : N.Connected) : M.Connected := by
  intro f eq
  apply hc
  intro e
  rcases hd e with ⟨hs, ht⟩|⟨hs, ht⟩
  · rw [← hs, ← ht]; exact eq _
  · rw [← ht, ← hs]; exact (eq _).symm

lemma exists_outward (N : Net V E) (r : V) :
    ∃ s, N.Outward (N.flip s) r := by
  classical
  refine ⟨fun e => decide (N.dst e = r), ?_⟩
  intro e he
  by_cases hr : N.dst e = r
  · simp [flip, hr]
  · simp [flip, hr, he.resolve_right hr]

theorem Connected.orient [Fintype V] [Fintype E] (hc : N.Connected) (r : V) :
    ∃ M, N.Directs M ∧ N.Outward M r ∧ ∀ v, Reaches M.src M.dst r v := by
  classical
  let P (s : E → Bool) := N.Outward (N.flip s) r
  let R (s : E → Bool) := Reaches (N.flip s).src (N.flip s).dst r
  let W (s : E → Bool) : Finset V := univ.filter (R s)
  have hp : (univ.filter P).Nonempty := by
    obtain ⟨s, hs⟩ := N.exists_outward r
    exact ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩
  obtain ⟨s, hs, hmax⟩ := exists_max_image _ (fun s => (W s).card) hp
  have ok : N.Outward (N.flip s) r := (mem_filter.mp hs).2
  have conn := (N.flip_directs s).connected hc
  refine ⟨N.flip s, N.flip_directs s, ok, ?_⟩
  have hroot : R s r := Reaches.root
  refine (connected_iff.mp conn {v | R s v} ?_ r hroot)
  intro e
  change R s ((N.flip s).src e) ↔ R s ((N.flip s).dst e)
  refine ⟨fun he => Reaches.step e he, ?_⟩
  intro hdst
  by_contra hsrc
  let t := Function.update s e (!s e)
  have se : (N.flip t).src e = (N.flip s).dst e := by
    cases hu : s e <;> simp [flip, t, hu]
  have de : (N.flip t).dst e = (N.flip s).src e := by
    cases hu : s e <;> simp [flip, t, hu]
  have same (g : E) (ne : g ≠ e) :
      (N.flip t).src g = (N.flip s).src g ∧
      (N.flip t).dst g = (N.flip s).dst g := by
    simp [flip, t, ne]
  have ot : P t := by
    intro g hg
    have ne : g ≠ e := by
      rintro rfl
      exact hsrc (by rw [ok _ hg]; exact hroot)
    exact (same g ne).1.trans (ok g hg)
  have incl (x : V) (hx : R s x) : R t x := by
    induction hx with
    | root => exact Reaches.root
    | step g old ih =>
      have ne : g ≠ e := by rintro rfl; exact hsrc old
      rw [← (same g ne).2]
      exact Reaches.step g (by rw [(same g ne).1]; exact ih)
  have added : R t ((N.flip s).src e) := by
    rw [← de]
    exact Reaches.step e (by rw [se]; exact incl _ hdst)
  have hsub : W s ⊆ W t := fun v hv =>
    mem_filter.mpr ⟨mem_univ v, incl v (mem_filter.mp hv).2⟩
  have hlt : W s ⊂ W t :=
    (ssubset_iff_of_subset hsub).mpr
      ⟨_, mem_filter.mpr ⟨mem_univ _, added⟩, fun hz => hsrc (mem_filter.mp hz).2⟩
  exact (hmax t (mem_filter.mpr ⟨mem_univ _, ot⟩)).not_gt (card_lt_card hlt)

end Net

end GP
end
