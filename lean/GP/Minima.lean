module

public import GP.Network

/-!
# 生成树与付费网络的最短长度

先约去辅助叶子、二度点和可以收缩的零边。有限种树形把连续性和极小值存在性归结为紧空间上的有限次取最小值。
-/

@[expose] public section

/-!
## A finite family of marked points in a space with a distance function

We keep the index set distinct from the ambient space. Neither the
separation of points nor the existence of geodesics is assumed here.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

structure Marked where
  I : Type
  X : Type
  [finite : Fintype I]
  point : I → X
  d : X → X → ℝ

attribute [instance] Marked.finite

namespace Marked
variable (Z : Marked)

def n : ℕ := Fintype.card Z.I
def dist (i j : Z.I) : ℝ := Z.d (Z.point i) (Z.point j)

end Marked

abbrev Plane := Check.Point

def planar {I : Type} [Fintype I] (p : I → Plane) : Marked :=
  { I := I, X := Plane, point := p, d := fun a b => ‖b - a‖ }

end GP
end

/-!
## Spanning trees and minimum spanning lengths on arbitrary finite metrics

Connectivity is the scalar-potential definition from Network. For each
edge of a minimal connected edge set we construct a separating potential,
then prove the incidence-difference map is onto. This also proves the
edge count without a convention on simple graphs. We use labelled edges,
including for the minima over all connected multigraphs.
-/

noncomputable section
namespace GP.Net
open Finset
open scoped Classical

variable {V E U B : Type*} {N : Net V E}

instance [Fintype V] [Fintype E] : Fintype (Net V E) :=
  Fintype.ofEquiv ((E → V) × (E → V))
    (⟨fun x => ⟨x.1,x.2⟩, fun n => (n.src,n.dst), fun _ => rfl, fun _ => rfl⟩)

def rename (N : Net V E) (α : V ≃ U) (β : E ≃ B) : Net U B :=
  ⟨α ∘ N.src ∘ β.symm, α ∘ N.dst ∘ β.symm⟩

lemma Connected.rename (conn : N.Connected) (α : V ≃ U) (β : E ≃ B) :
    (N.rename α β).Connected := by
  intro f hf x y
  have step (e : E) : (f ∘ α) (N.src e) = (f ∘ α) (N.dst e) := by
    simpa only [Net.rename, Function.comp_apply, Equiv.symm_apply_apply] using hf (β e)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
    conn (f ∘ α) step (α.symm x) (α.symm y)

lemma Connected.mapV (conn : N.Connected) {m : V → U} (onto : Function.Surjective m) :
    (N.mapV m).Connected := by
  intro f hf x y
  obtain ⟨x,rfl⟩ := onto x
  obtain ⟨y,rfl⟩ := onto y
  exact conn (f ∘ m) hf x y

lemma onEdges_cost (N : Net V E) (L : Finset E) (d : V → V → ℝ) :
    (N.onEdges L).cost d = ∑ e ∈ L, N.wt d e :=
  sum_coe_sort L (N.wt d)

lemma rename_cost [Fintype B] [Fintype E] (N : Net V E) (α : V ≃ U) (β : E ≃ B)
    (d : U → U → ℝ) :
    (N.rename α β).cost d = N.cost (fun x y => d (α x) (α y)) :=
  Fintype.sum_equiv β.symm _ _ (fun _ => rfl)

lemma connected_univ [Fintype E] (conn : N.Connected) : (N.onEdges univ).Connected :=
  fun f hf => conn f (fun e => hf ⟨e, mem_univ e⟩)

def Pivot (N : Net V E) (a : E) : Prop :=
  ∃ f : V → ℝ, N.δ ℝ f a ≠ 0 ∧ ∀ j, j ≠ a → N.δ ℝ f j = 0

variable [Fintype V] [Fintype E]

theorem Connected.card (conn : N.Connected) (r : V) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (conn.pinned_injective (F := ℝ) r)
  rwa [Module.finrank_pi, Module.finrank_pi, Fintype.card_option] at h

theorem Connected.tree_of_pivots (conn : N.Connected) (r : V) (sep : ∀ e, N.Pivot e) :
    N.IsTree := by
  choose f ne vanish using sep
  have surj : Function.Surjective (N.pinned ℝ r) := by
    intro w
    let g := ∑ e, (w (some e) / N.δ ℝ (f e) e) • f e
    have rates (e : E) : N.δ ℝ g e = w (some e) := by
      rw [show g = _ from rfl, map_sum, Finset.sum_apply, sum_eq_single e]
      · rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (ne e)]
      · intro j _ h
        rw [map_smul, Pi.smul_apply, vanish _ _ h.symm, smul_zero]
      · simp
    refine ⟨fun x => w none + (g x - g r), ?_⟩
    ext j
    cases j with
    | none => simp
    | some j =>
      rw [pinned_some, ← rates j, δ_apply]
      ring
  have h := LinearMap.finrank_le_finrank_of_surjective surj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_option] at h
  exact ⟨conn, le_antisymm (conn.card r) h⟩

theorem Connected.tree_subset (conn : N.Connected) (r : V) :
    ∃ L, (N.onEdges L).IsTree := by
  let S := univ.filter (fun L : Finset E => (N.onEdges L).Connected)
  have ha : S.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, connected_univ conn⟩⟩
  obtain ⟨L,hL,minimal⟩ := exists_min_image S Finset.card ha
  have onL := (mem_filter.mp hL).2
  refine ⟨L,onL.tree_of_pivots r ?_⟩
  intro e
  have bad : ¬(N.onEdges (L.erase e.val)).Connected := fun c =>
    (card_erase_lt_of_mem e.property).not_ge (minimal _ (mem_filter.mpr ⟨mem_univ _, c⟩))
  unfold Connected at bad
  push Not at bad
  obtain ⟨f,hf,v,w,ne⟩ := bad
  have equal (j : L) (hj : j ≠ e) : f (N.src j) = f (N.dst j) :=
    hf ⟨j.val, mem_erase.mpr ⟨fun eq => hj (Subtype.ext eq), j.property⟩⟩
  refine ⟨f,?_,fun j hj => sub_eq_zero.mpr (equal j hj).symm⟩
  intro he
  apply ne
  apply onL f
  intro j
  by_cases eq : j = e
  · rw [eq]
    exact (sub_eq_zero.mp he).symm
  · exact equal j eq

theorem Connected.tree_cost (conn : N.Connected) (r : V)
    {d : V → V → ℝ} (nn : ∀ x y, 0 ≤ d x y) :
    ∃ L, (N.onEdges L).IsTree ∧ (N.onEdges L).cost d ≤ N.cost d := by
  obtain ⟨L,tr⟩ := conn.tree_subset r
  refine ⟨L,tr,?_⟩
  rw [onEdges_cost]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ L) (fun _ _ _ => nn _ _)

theorem IsTree.no_loop (tr : N.IsTree) (e : E) : N.src e ≠ N.dst e := by
  intro eq
  obtain ⟨f,hf⟩ := (tr.pinned_bijective ℝ (N.src e)).2 (fun _ => 1)
  have h := congrFun hf (some e)
  rw [pinned_some, eq, sub_self] at h
  exact zero_ne_one h

end GP.Net

namespace GP
open Finset
open scoped Classical

abbrev Span (V : Type) [Fintype V] :=
  {N : Net V (Fin (Fintype.card V - 1)) // N.Connected}

variable {V E : Type} [Fintype V] [Fintype E] {N : Net V E} {d : V → V → ℝ}

lemma Net.Connected.span (conn : N.Connected) (r : V) (nn : ∀ v w, 0 ≤ d v w) :
    ∃ W : Span V, W.val.cost d ≤ N.cost d := by
  obtain ⟨L,tr,le⟩ := conn.tree_cost r nn
  have count : Fintype.card L = Fintype.card V - 1 := by rw [tr.count]; omega
  let β := Fintype.equivFinOfCardEq count
  refine ⟨⟨_,tr.conn.rename (Equiv.refl V) β⟩,?_⟩
  change ((N.onEdges L).rename (Equiv.refl V) β).cost d ≤ N.cost d
  rw [Net.rename_cost]
  exact le

def Net.star (r : V) : Net V V := ⟨fun _ => r, id⟩
omit [Fintype V] in
lemma Net.star_connected (r : V) : (Net.star r).Connected :=
  fun _ h a b => (h a).symm.trans (h b)

lemma Span.nonempty (r : V) : Nonempty (Span V) := by
  obtain ⟨W, -⟩ := (Net.star_connected r).span (d := fun _ _ => 0) r
    (fun _ _ => le_rfl)
  exact ⟨W⟩

theorem Span.exists_min (r : V) (nn : ∀ v w, 0 ≤ d v w) :
    ∃ W : Span V, W.val.Minimum d := by
  let := Span.nonempty r
  obtain ⟨W, -, hw⟩ := exists_min_image univ (fun A : Span V => A.val.cost d) univ_nonempty
  refine ⟨W,W.property,?_⟩
  intro B _ U conn
  obtain ⟨A, ha⟩ := conn.span r nn
  exact (hw A (mem_univ A)).trans ha

omit [Fintype V] in
theorem Net.Minimum.eq (opt : N.Minimum d) {B : Type} [Fintype B] {U : Net V B}
    (opt' : U.Minimum d) : N.cost d = U.cost d :=
  le_antisymm (opt.le _ _ opt'.connected) (opt'.le _ _ opt.connected)

end GP
end

/-!
## Contraction of unnecessary vertices

We use only the pseudometric inequalities. Unmarked vertices of
degree at most two can be contracted, as can any zero length edge.
The proof charges at most d(x,y) for each remaining incidence.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

/-- Distance laws with no separation axiom. -/
structure Laws {X : Type*} (d : X → X → ℝ) : Prop where
  nn (x y) : 0 ≤ d x y
  refl (x) : d x x = 0
  symm (x y) : d x y = d y x
  tri (x y z) : d x z ≤ d x y + d y z

theorem Laws.pull {X V : Type*} {d : X → X → ℝ} (l : Laws d) (p : V → X) :
    Laws (fun x y => d (p x) (p y)) :=
  ⟨fun _ _ => l.nn _ _, fun _ => l.refl _, fun _ _ => l.symm _ _,
   fun _ _ _ => l.tri _ _ _⟩

namespace Net
variable {V E : Type} {N : Net V E} {x y : V} {j : E} {d : V → V → ℝ}

def move (h : y ≠ x) (v : V) : {v : V // v ≠ x} :=
  if e : v = x then ⟨y,h⟩ else ⟨v,e⟩

@[simp] lemma move_here (h : y ≠ x) : (move h x).val = y := by simp [move]
@[simp] lemma move_away (h : y ≠ x) (v : V) (hv : v ≠ x) : (move h v).val = v :=
  by simp [move, hv]

def contract (N : Net V E) (j : E) (hy : y ≠ x) :
    Net {v : V // v ≠ x} {e : E // e ≠ j} :=
  ⟨fun e => move hy (N.src e), fun e => move hy (N.dst e)⟩

lemma Connected.contract (conn : N.Connected) (edge : N.Joins j x y)
    (hy : y ≠ x) : (N.contract j hy).Connected := by
  intro f hf u v
  have eq (e : E) : f (move hy (N.src e)) = f (move hy (N.dst e)) := by
    by_cases he : e = j
    · rw [he]
      have same : move hy x = move hy y := Subtype.ext (by simp [hy])
      rcases edge with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,same]
    exact hf ⟨e,he⟩
  have back (t : {z : V // z ≠ x}) : move hy t.val = t := Subtype.ext (move_away hy _ t.property)
  have h := conn (fun z => f (move hy z)) eq u.val v.val
  rwa [back, back] at h

lemma charge_move (laws : Laws d) (hy : y ≠ x) (v : V) :
    d v (move hy v).val = (if v = x then (1:ℝ) else 0) * d x y := by
  by_cases h : v = x
  · simp [h]
  · simp [h,laws.refl]

lemma move_length (laws : Laws d) (hy : y ≠ x) (N : Net V E) (e : E) :
    d (move hy (N.src e)).val (move hy (N.dst e)).val ≤
      N.wt d e + (N.incidence x e : ℝ) * d x y := by
  have left := laws.tri (move hy (N.src e)).val (N.src e) (move hy (N.dst e)).val
  have right := laws.tri (N.src e) (N.dst e) (move hy (N.dst e)).val
  rw [laws.symm _ (N.src e), charge_move laws] at left
  rw [charge_move laws] at right
  simp only [wt, incidence, Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
  linarith

variable [Fintype E]

theorem contract_cost (laws : Laws d) (edge : N.Joins j x y)
    (hy : y ≠ x) (small : N.deg x ≤ 2 ∨ d x y = 0) :
    (N.contract j hy).cost (fun a b => d a.val b.val) ≤ N.cost d := by
  let L := (univ : Finset E).erase j
  have incl (e : E) : e ∈ L ↔ e ≠ j := by simp [L]
  have one : N.incidence x j = 1 := by
    rcases edge with ⟨f,g⟩|⟨f,g⟩ <;> simp [incidence,f,g,hy]
  have costj : N.wt d j = d x y := by
    rcases edge with ⟨f,g⟩|⟨f,g⟩
    · rw [wt,f,g]
    · rw [wt,f,g,laws.symm]
  have bound : (∑ e ∈ L, (N.incidence x e : ℝ)) * d x y ≤ d x y := by
    rcases small with low|eq
    · have tot : (∑ e ∈ L, N.incidence x e) + N.incidence x j = N.deg x :=
        sum_erase_add _ _ (mem_univ j)
      have h : ∑ e ∈ L, N.incidence x e ≤ 1 := by omega
      exact mul_le_of_le_one_left (laws.nn _ _) (by exact_mod_cast h)
    · rw [eq,mul_zero]
  have full : ∑ e ∈ L, N.wt d e + d x y = N.cost d := by
    rw [← costj]
    exact sum_erase_add _ _ (mem_univ j)
  let f (e : E) := d (move hy (N.src e)).val (move hy (N.dst e)).val
  change ∑ e : {e : E // e ≠ j}, f e.val ≤ N.cost d
  rw [← sum_subtype L incl f, ← full]
  apply (sum_le_sum (s := L) (fun e _ => move_length laws hy N e)).trans
  rw [sum_add_distrib, ← sum_mul]
  exact add_le_add le_rfl bound

omit [Fintype E] in
lemma Connected.incident (conn : N.Connected) (hne : y ≠ x) :
    ∃ e, N.Touch x e := by
  by_contra! none
  have eq (e : E) : (if N.src e = x then (1:ℝ) else 0) =
      (if N.dst e = x then (1:ℝ) else 0) := by
    obtain ⟨l,r⟩ := not_or.mp (none e)
    simp [l,r]
  have h := conn (fun v => if v = x then (1:ℝ) else 0) eq y x
  simp [hne] at h

lemma Connected.deg_pos (conn : N.Connected) (hne : y ≠ x) : 1 ≤ N.deg x := by
  obtain ⟨e,he⟩ := conn.incident hne
  have lo : 1 ≤ N.incidence x e := by rcases he with h|h <;> simp [incidence,h]
  exact lo.trans (single_le_sum (f := N.incidence x) (fun _ _ => Nat.zero_le _) (mem_univ e))

end Net
end GP
end

/-!
## Uniform vertex bound for finite networks through marked sites

For n ≥ 2 we can restrict the problem to trees on at most 2n−2
vertices. The labels can name distinct vertices even when the sites
coincide or have zero mutual distance. No compactness or embedding
hypothesis is needed.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

structure Network (Z : Marked) where
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  N : Net V E
  conn : N.Connected
  p : V → Z.X
  m : Z.I → V
  marks : p ∘ m = Z.point

attribute [instance] Network.fv Network.fe

namespace Network

variable {Z : Marked}

def dist (T : Network Z) (x y : T.V) := Z.d (T.p x) (T.p y)
def length (T : Network Z) := T.N.cost T.dist
def count (T : Network Z) := Fintype.card T.V

def attach (T : Network Z) : Network Z where
  V := T.V ⊕ Z.I
  E := T.E ⊕ Z.I
  N := ⟨Sum.elim (Sum.inl ∘ T.N.src) (Sum.inl ∘ T.m),
        Sum.elim (Sum.inl ∘ T.N.dst) Sum.inr⟩
  conn := by
    intro f hf x y
    have old (u v : T.V) : f (Sum.inl u) = f (Sum.inl v) :=
      T.conn (f ∘ Sum.inl) (fun e => hf (Sum.inl e)) u v
    have new (i : Z.I) : f (Sum.inl (T.m i)) = f (Sum.inr i) := hf (Sum.inr i)
    cases x with
    | inl u =>
      cases y with
      | inl v => exact old u v
      | inr j => exact (old u _).trans (new j)
    | inr i =>
      cases y with
      | inl v => exact (new i).symm.trans (old _ v)
      | inr j => exact (new i).symm.trans ((old _ _).trans (new j))
  p := Sum.elim T.p Z.point
  m := Sum.inr
  marks := rfl

lemma attach_length (T : Network Z) (laws : Laws Z.d) : T.attach.length = T.length := by
  change (∑ e : T.E ⊕ Z.I, T.attach.N.wt T.attach.dist e) = T.length
  exact Eq.trans (Fintype.sum_sum_type (fun e : T.E ⊕ Z.I => T.attach.N.wt T.attach.dist e)) (by
    change T.length + ∑ i, Z.d (T.p (T.m i)) (Z.point i) = T.length
    have he (i : Z.I) : T.p (T.m i) = Z.point i := congrFun T.marks i
    simp [he,laws.refl])

structure Reduced (T : Network Z) : Prop where
  inj : Function.Injective T.m
  tree : T.N.IsTree
  stable : ∀ (x : T.V), x ∉ Set.range T.m → 3 ≤ T.N.deg x
  separated : ∀ (x y : T.V) (j : T.E), x ∉ Set.range T.m → T.N.Joins j x y →
    0 < T.dist x y

variable {T : Network Z}

lemma Reduced.bound (red : T.Reduced) (size : 2 ≤ Z.n) :
    T.count + 2 ≤ 2 * Z.n := by
  let marks := univ.image T.m
  have nmarks : marks.card = Z.n := by
    unfold marks
    rw [card_image_of_injective _ red.inj, card_univ]
    rfl
  have many : 1 < Fintype.card T.V :=
    lt_of_lt_of_le size (Fintype.card_le_of_injective _ red.inj)
  have atV (x : T.V) : 3 ≤ T.N.deg x + 2 * (if x ∈ marks then 1 else 0) := by
    split
    · obtain ⟨y,ne⟩ := Fintype.exists_ne_of_one_lt_card many x
      have := T.conn.deg_pos ne
      omega
    · next hx =>
      have hm : x ∉ Set.range T.m := by simpa [marks] using hx
      simpa using red.stable x hm
  have total := sum_le_sum (s := univ) (fun x _ => atV x)
  rw [sum_add_distrib, Net.handshaking, ← mul_sum, sum_boole] at total
  have eq : ({v | v ∈ marks} : Finset T.V) = marks := by ext; simp
  rw [eq, nmarks, Nat.cast_id, sum_const, card_univ, smul_eq_mul] at total
  unfold count
  have := red.tree.count
  omega

/-- Minimal number of vertices among all realizations no more
expensive than a specified upper bound. -/
def Leanest (T : Network Z) :=
  Function.Injective T.m ∧
  ∀ U : Network Z, Function.Injective U.m → U.length ≤ T.length → T.count ≤ U.count

lemma leanest_tree (T : Network Z) (laws : Laws Z.d) (r : Z.I) :
    ∃ U : Network Z, U.Leanest ∧ U.N.IsTree ∧ U.length ≤ T.length := by
  let Q (n : ℕ) := ∃ U : Network Z, Function.Injective U.m ∧ U.length ≤ T.length ∧ U.count = n
  have possible : ∃ n, Q n :=
    ⟨_, T.attach, Sum.inr_injective, (T.attach_length laws).le, rfl⟩
  obtain ⟨U,inj,cost,eq⟩ := Nat.find_spec possible
  obtain ⟨L,tr,hle⟩ := U.conn.tree_cost (U.m r) (laws.pull U.p).nn
  let W : Network Z := ⟨U.V,L,U.N.onEdges L,tr.conn,U.p,U.m,U.marks⟩
  have cw : W.length ≤ T.length := le_trans hle cost
  refine ⟨W,⟨inj,?_⟩,tr,cw⟩
  intro A hi hc
  change U.count ≤ A.count
  rw [eq]
  exact Nat.find_min' possible ⟨A,hi,hc.trans cw,rfl⟩

lemma Leanest.no_shortcut (opt : T.Leanest) (laws : Laws Z.d)
    {x y : T.V} {j : T.E} (hx : x ∉ Set.range T.m)
    (edge : T.N.Joins j x y) (hy : y ≠ x) :
    ¬ (T.N.deg x ≤ 2 ∨ T.dist x y = 0) := by
  intro small
  let m (i : Z.I) : {v : T.V // v ≠ x} := ⟨T.m i, fun h => hx ⟨i,h⟩⟩
  let W : Network Z := ⟨{v : T.V // v ≠ x}, {e : T.E // e ≠ j},
    T.N.contract j hy, T.conn.contract edge hy, T.p ∘ Subtype.val, m, T.marks⟩
  have hi : Function.Injective W.m := fun _ _ eq => opt.1 (congrArg Subtype.val eq)
  have cheap : W.length ≤ T.length := Net.contract_cost (laws.pull T.p) edge hy small
  have fewer : W.count < T.count :=
    Fintype.card_subtype_lt (p := fun v => v ≠ x) (x := x) (by simp)
  exact fewer.not_ge (opt.2 W hi cheap)

lemma Leanest.reduced (opt : T.Leanest) (laws : Laws Z.d) (r : Z.I)
    (tree : T.N.IsTree) : T.Reduced := by
  refine ⟨opt.1,tree,?_,?_⟩
  · intro x hx
    obtain ⟨j,he⟩ := T.conn.incident (show T.m r ≠ x from fun h => hx ⟨r,h⟩)
    by_contra! low
    rcases he with l|l
    · have neq : T.N.dst j ≠ x := l ▸ (tree.no_loop j).symm
      exact opt.no_shortcut laws hx (Or.inl ⟨l,rfl⟩) neq (Or.inl (by omega))
    · have neq : T.N.src j ≠ x := l ▸ tree.no_loop j
      exact opt.no_shortcut laws hx (Or.inr ⟨rfl,l⟩) neq (Or.inl (by omega))
  · intro x y j hx e
    have hy : y ≠ x := by
      intro eq
      apply tree.no_loop j
      rcases e with ⟨l,r⟩|⟨l,r⟩ <;> rw [l,r,eq]
    exact lt_of_le_of_ne (laws.nn _ _) (fun h => opt.no_shortcut laws hx e hy (Or.inr h.symm))

theorem prune (T : Network Z) (laws : Laws Z.d) (r : Z.I) :
    ∃ U : Network Z, U.Reduced ∧ U.length ≤ T.length := by
  obtain ⟨U,opt,tree,le⟩ := T.leanest_tree laws r
  exact ⟨U,opt.reduced laws r tree,le⟩

end Network
end GP
end

/-!
## Intrinsic M and S

These infima and the metric inequalities are independent of how a disk
is developed in the plane. No attainment of the Steiner infimum is
assumed. We allow pseudometrics and repeated sites.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

namespace Net
variable {V E : Type*} [Fintype V] [Fintype E] {T : Net V E}

theorem Connected.total (conn : T.Connected) {d : V → V → ℝ} (l : Laws d) (a b : V) :
    d a b ≤ T.cost d := by
  obtain ⟨M, dir, -, reach⟩ := conn.orient a
  have low := (reach b).bound (d a)
  rw [l.refl, sub_zero] at low
  apply low.trans
  apply sum_le_sum
  intro e _
  apply max_le _ (l.nn _ _)
  have h := l.tri a (M.src e) (M.dst e)
  rcases dir e with ⟨s,t⟩ | ⟨s,t⟩
  · rw [s,t] at h
    rw [s,t]
    linarith
  · rw [s,t,l.symm (T.dst e) (T.src e)] at h
    rw [s,t]
    linarith

omit [Fintype V] in
theorem cost_nn (T : Net V E) {d : V → V → ℝ} (l : Laws d) :
    0 ≤ T.cost d := sum_nonneg (fun _ _ => l.nn _ _)

end Net

namespace Marked

variable (Z : Marked)

def M := ⨅ W : Span Z.I, W.val.cost Z.dist
def S := ⨅ T : Network Z, T.length

def star (r : Z.I) : Network Z :=
  ⟨Z.I,Z.I,Net.star r,Net.star_connected r,Z.point,id,rfl⟩

variable {Z}

lemma inhabited (n : 0 < Z.n) : Nonempty Z.I := Fintype.card_pos_iff.mp n

lemma M_exists (laws : Laws Z.d) (r : Z.I) :
    ∃ W : Span Z.I, W.val.Minimum Z.dist ∧ W.val.cost Z.dist = Z.M := by
  obtain ⟨W,m⟩ := Span.exists_min r (laws.pull Z.point).nn
  have hl : IsLeast (Set.range (fun A : Span Z.I => A.val.cost Z.dist)) (W.val.cost Z.dist) := by
    refine ⟨⟨W,rfl⟩,?_⟩
    rintro _ ⟨A,rfl⟩
    exact m.le _ _ A.property
  exact ⟨W,m,hl.csInf_eq.symm⟩

theorem M_le (laws : Laws Z.d) (r : Z.I)
    {E : Type} [Fintype E] {U : Net Z.I E} (conn : U.Connected) :
    Z.M ≤ U.cost Z.dist := by
  obtain ⟨_,m,eq⟩ := M_exists laws r
  exact eq.symm.le.trans (m.le _ _ conn)

theorem S_le (laws : Laws Z.d) (T : Network Z) : Z.S ≤ T.length := by
  apply ciInf_le
  refine ⟨0,?_⟩
  rintro _ ⟨U,rfl⟩
  exact U.N.cost_nn (laws.pull U.p)

lemma le_S (r : Z.I) {a : ℝ} (le : ∀ T : Network Z, a ≤ T.length) : a ≤ Z.S := by
  let _ : Nonempty (Network Z) := ⟨Z.star r⟩
  exact le_ciInf le

theorem S_nonneg (laws : Laws Z.d) (r : Z.I) : 0 ≤ Z.S :=
  le_S r (fun T => T.N.cost_nn (laws.pull T.p))

theorem dist_le_S (laws : Laws Z.d) (a b : Z.I) : Z.dist a b ≤ Z.S := by
  apply le_S a
  intro T
  have hw := T.conn.total (laws.pull T.p) (T.m a) (T.m b)
  change Z.d (T.p (T.m a)) (T.p (T.m b)) ≤ T.length at hw
  exact (congrArg₂ Z.d (congrFun T.marks a) (congrFun T.marks b)).symm.le.trans hw

lemma M_le_multiple (laws : Laws Z.d) (r : Z.I) :
    Z.M ≤ ((Z.n - 1 : ℕ) : ℝ) * Z.S := by
  obtain ⟨W, -, eq⟩ := M_exists laws r
  rw [← eq]
  have le : W.val.cost Z.dist ≤ ∑ _e : Fin (Fintype.card Z.I - 1), Z.S :=
    sum_le_sum (fun e _ => dist_le_S laws _ _)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, n] using le

lemma S_le_M (laws : Laws Z.d) (r : Z.I) : Z.S ≤ Z.M := by
  obtain ⟨W, -, eq⟩ := M_exists laws r
  exact (S_le laws ⟨Z.I, _, W.val, W.property, Z.point, id, rfl⟩).trans eq.le

end Marked
end GP
end

/-!
## A single finite catalogue for the Steiner problem

For given labels I, the only unbounded data of a realization are point
coordinates. We use a tuple of positions for all vertices of the trial
tree and overwrite its marked entries. This makes the parameter domains
independent of the metric, even when some distances vanish.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

abbrev Shape (I : Type) [Fintype I] :=
  Σ k : Fin (2 * Fintype.card I + 1), Span (Fin k.val) × (I ↪ Fin k.val)

namespace Shape
variable {I X : Type} [Fintype I]

abbrev V (c : Shape I) := Fin c.1.val
abbrev E (c : Shape I) := Fin (Fintype.card (V c) - 1)
abbrev net (c : Shape I) : Net (V c) (E c) := c.2.1.val
abbrev label (c : Shape I) : I ↪ V c := c.2.2

def pos (c : Shape I) (p : I → X) (x : V c → X) : V c → X :=
  Function.extend (label c) p x

lemma labelled (c : Shape I) (p : I → X) (x : V c → X) (i : I) :
    pos c p x (label c i) = p i := (label c).injective.extend_apply p x i

lemma free (c : Shape I) (p : I → X) (x : V c → X) (v : V c)
    (hv : v ∉ Set.range (label c)) : pos c p x v = x v := Function.extend_apply' p x v hv

def cost (c : Shape I) (d : X → X → ℝ) (p : I → X) (x : V c → X) :=
  (net c).cost (fun u v => d (pos c p x u) (pos c p x v))

def realize (Z : Marked) (c : Shape Z.I) (x : V c → Z.X) : Network Z :=
  ⟨V c,E c,net c,c.2.1.property,pos c Z.point x,label c,funext (labelled c Z.point x)⟩

/-- Place a reduced tree in the catalogue via two finite bijections. -/
theorem encode {Z : Marked} (size : 2 ≤ Z.n) {T : Network Z} (red : T.Reduced) :
    ∃ (c : Shape Z.I) (x : V c → Z.X), cost c Z.d Z.point x = T.length := by
  let k : Fin (2 * Fintype.card Z.I + 1) :=
    ⟨T.count,by have := red.bound size; unfold Marked.n at this; omega⟩
  let α : T.V ≃ Fin k.val := Fintype.equivFin T.V
  have cnt : Fintype.card T.E = Fintype.card (Fin k.val) - 1 := by
    rw [← Fintype.card_congr α, red.tree.count]
    omega
  let β := Fintype.equivFinOfCardEq cnt
  let c : Shape Z.I := ⟨k,⟨T.N.rename α β,T.conn.rename α β⟩,
    ⟨α ∘ T.m,α.injective.comp red.inj⟩⟩
  let x : V c → Z.X := T.p ∘ α.symm
  have placed (v : T.V) : pos c Z.point x (α v) = T.p v := by
    by_cases marked : α v ∈ Set.range (label c)
    · obtain ⟨i,hi⟩ := marked
      have e : T.m i = v := α.injective hi
      rw [← hi,labelled]
      exact (congrFun T.marks i).symm.trans (congrArg T.p e)
    · rw [free c _ _ _ marked]
      exact congrArg T.p (α.symm_apply_apply v)
  refine ⟨c,x,?_⟩
  change (T.N.rename α β).cost (fun u v => Z.d (pos c Z.point x u) (pos c Z.point x v))
    = T.length
  rw [Net.rename_cost]
  simp only [placed]
  rfl

theorem reduce {Z : Marked} (size : 2 ≤ Z.n) (laws : Laws Z.d) (T : Network Z) :
    ∃ (c : Shape Z.I) (x : V c → Z.X), cost c Z.d Z.point x ≤ T.length := by
  obtain ⟨r⟩ := Marked.inhabited (Z := Z) (by omega)
  obtain ⟨U,red,le⟩ := T.prune laws r
  obtain ⟨c,x,eq⟩ := encode size red
  exact ⟨c,x,eq.le.trans le⟩

theorem nonempty {I : Type} [Fintype I] (r : I) : Nonempty (Shape I) := by
  let α := Fintype.equivFin I
  obtain ⟨W⟩ := Span.nonempty (α r)
  exact ⟨⟨⟨Fintype.card I,by omega⟩,W,α.toEmbedding⟩⟩

end Shape

theorem Marked.catalogue {Z : Marked} (size : 2 ≤ Z.n) (laws : Laws Z.d) :
    Z.S = ⨅ c : Shape Z.I, ⨅ x, Shape.cost c Z.d Z.point x := by
  obtain ⟨r⟩ := Marked.inhabited (Z := Z) (by omega)
  let := Shape.nonempty r
  let _ : Nonempty Z.X := ⟨Z.point r⟩
  have minor (c : Shape Z.I) :
      Z.S ≤ ⨅ x, Shape.cost c Z.d Z.point x :=
    le_ciInf (fun x => S_le laws (Shape.realize Z c x))
  refine le_antisymm (le_ciInf minor) (le_S r ?_)
  intro T
  obtain ⟨c,x,hx⟩ := Shape.reduce size laws T
  have hl : BddBelow (Set.range (fun c : Shape Z.I => ⨅ x, Shape.cost c Z.d Z.point x)) := by
    refine ⟨Z.S,?_⟩
    rintro _ ⟨c,rfl⟩
    exact minor c
  have h2 : BddBelow (Set.range (Shape.cost c Z.d Z.point)) := by
    refine ⟨Z.S,?_⟩
    rintro _ ⟨x,rfl⟩
    exact S_le laws (Shape.realize Z c x)
  exact (ciInf_le hl c).trans ((ciInf_le h2 x).trans hx)

end GP
end

/-!
## Continuity and attainment with a common compact system of representatives

The topology on the coordinate space X need not arise from any of the
distances. In applications it is a disjoint union of closed barycentric
triangles. Multiple different representatives of the same physical point
cause no issue.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

section Infimum
variable {D X : Type*} [TopologicalSpace D]

theorem continuous_finite_min [Fintype X] [Nonempty X] {f : D → X → ℝ}
    (hf : ∀ x, Continuous (fun a => f a x)) :
    Continuous (fun a => ⨅ x, f a x) := by
  have eq : (fun a => ⨅ x, f a x) =
      univ.inf' univ_nonempty (fun x a => f a x) := by
    ext a
    rw [Finset.inf'_apply, Finset.inf'_eq_csInf_image, coe_univ, Set.image_univ]
    rfl
  rw [eq]
  exact Continuous.finset_inf' _ (fun x _ => hf x)

variable [TopologicalSpace X] [CompactSpace X]

theorem continuous_compact_min {f : D → X → ℝ}
    (hf : Continuous (fun p : D × X => f p.1 p.2)) :
    Continuous (fun a => ⨅ x, f a x) := by
  have hc := isCompact_univ.continuous_sInf (f := f) hf
  simpa only [iInf, Set.image_univ] using hc

theorem compact_attains [Nonempty X] {g : X → ℝ} (hg : Continuous g) :
    ∃ x, g x = ⨅ y, g y := by
  obtain ⟨x, -, h⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hg.continuousOn
  have low : IsLeast (Set.range g) (g x) := by
    refine ⟨⟨x,rfl⟩,?_⟩
    rintro _ ⟨y, rfl⟩
    exact h (Set.mem_univ _)
  exact ⟨x, low.csInf_eq.symm⟩

end Infimum

abbrev instanceOf {I X : Type} [Fintype I] (p : I → X) (d : X → X → ℝ) : Marked :=
  ⟨I,X,p,d⟩

section Family
variable {I D X : Type} [Fintype I] [TopologicalSpace D] [TopologicalSpace X]
  {d : D → X → X → ℝ} {p : D → I → X}

theorem Shape.continuous_cost (c : Shape I)
    (hd : Continuous (fun u : D × X × X => d u.1 u.2.1 u.2.2))
    (hp : ∀ i, Continuous (fun a => p a i)) :
    Continuous (fun u : D × (c.V → X) => c.cost (d u.1) (p u.1) u.2) := by
  have hv (v : c.V) : Continuous
      (fun u : D × (c.V → X) => c.pos (p u.1) u.2 v) := by
    by_cases h : v ∈ Set.range c.label
    · obtain ⟨i,rfl⟩ := h
      simp_rw [labelled]
      exact (hp i).comp continuous_fst
    · simp_rw [fun a x => c.free a x _ h]
      exact (continuous_apply v).comp continuous_snd
  unfold Shape.cost Net.cost Net.wt
  apply continuous_finsetSum
  intro e _
  exact hd.comp (continuous_fst.prodMk ((hv (c.net.src e)).prodMk (hv (c.net.dst e))))

variable [CompactSpace X]

/-- Full joint continuity of the Steiner minimum through pseudometric
degenerations. -/
theorem continuous_S (size : 2 ≤ Fintype.card I) (laws : ∀ a, Laws (d a))
    (hp : ∀ i, Continuous (fun a => p a i))
    (hd : Continuous (fun u : D × X × X => d u.1 u.2.1 u.2.2)) :
    Continuous (fun a => (instanceOf (p a) (d a)).S) := by
  obtain ⟨r⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let := Shape.nonempty r
  have eq (a : D) := Marked.catalogue (Z := instanceOf (p a) (d a)) size (laws a)
  simp_rw [eq]
  apply continuous_finite_min (X := Shape I)
  intro c
  exact continuous_compact_min (f := fun a => c.cost (d a) (p a)) (c.continuous_cost hd hp)

theorem compact_S (size : 2 ≤ Fintype.card I) {dist : X → X → ℝ}
    (laws : Laws dist) (cont : Continuous (fun xy : X × X => dist xy.1 xy.2))
    (sites : I → X) :
    ∃ T : Network (instanceOf sites dist), T.Reduced ∧ T.length = (instanceOf sites dist).S := by
  let Z := instanceOf sites dist
  obtain ⟨r⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let := Shape.nonempty r
  let _ : Nonempty X := ⟨sites r⟩
  have cc (c : Shape I) : Continuous (c.cost dist sites) := by
    have hc := c.continuous_cost (D := Unit) (d := fun _ => dist) (p := fun _ => sites)
      (cont.comp continuous_snd) (fun _ => continuous_const)
    exact hc.comp (continuous_const (y := () ) |>.prodMk continuous_id)
  let val (c : Shape I) := ⨅ x, c.cost dist sites x
  obtain ⟨c,_,hc⟩ := exists_min_image univ val univ_nonempty
  obtain ⟨x, hx⟩ := compact_attains (cc c)
  have best : IsLeast (Set.range val) (val c) :=
    ⟨⟨c,rfl⟩,by rintro _ ⟨a,rfl⟩; exact hc a (mem_univ _)⟩
  have hcost : (Shape.realize Z c x).length = Z.S := by
    rw [Z.catalogue size laws]
    exact hx.trans best.csInf_eq.symm
  obtain ⟨T,red,le⟩ := (Shape.realize Z c x).prune laws r
  exact ⟨T,red,le_antisymm (le.trans hcost.le) (Marked.S_le laws T)⟩

end Family
end GP
end

/-!
## Planar attainment

A connected network no more expensive than the terminal star lies
in a fixed closed ball. The previously established compact theorem
therefore gives a minimum network on the whole plane.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

def euclid (a b : Plane) := ‖b-a‖

theorem euclid_laws : Laws euclid := by
  refine ⟨fun _ _ => norm_nonneg _,fun x => by simp [euclid],fun _ _ => norm_sub_rev _ _,?_⟩
  intro x y z
  unfold euclid
  rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, add_comm]
  exact dist_triangle _ _ _

variable {I : Type} [Fintype I] {p : I → Plane}

lemma plane_laws (p : I → Plane) : Laws (planar p).d := euclid_laws

theorem planar_min (p : I → Plane) (size : 2 ≤ Fintype.card I) :
    ∃ T : Network (planar p), T.Reduced ∧ T.length = (planar p).S := by
  obtain ⟨r⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let Z := planar p
  have laws : Laws Z.d := plane_laws p
  let U := Z.star r
  let B := Metric.closedBall (p r) U.length
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let d (x y : B) := euclid x.val y.val
  have ld := euclid_laws.pull (Subtype.val : B → Plane)
  have cd : Continuous (fun u : B × B => d u.1 u.2) := by
    unfold d euclid
    fun_prop
  have bounded (T : Network Z) (good : T.length ≤ U.length) (x : T.V) : T.p x ∈ B := by
    have h := T.conn.total (laws.pull T.p) (T.m r) x
    change euclid (T.p (T.m r)) (T.p x) ≤ T.length at h
    rw [show T.p (T.m r) = p r from congrFun T.marks r] at h
    apply (Metric.mem_closedBall (x := p r)).mpr
    exact (dist_eq_norm (E := Plane) (T.p x) (p r)).le.trans (h.trans good)
  let site (i : I) : B := ⟨p i,bounded U le_rfl i⟩
  let Y := instanceOf site d
  have restrict (T : Network Z) (good : T.length ≤ U.length) : Y.S ≤ T.length := by
    let q (x : T.V) : B := ⟨T.p x, bounded T good x⟩
    have m : q ∘ T.m = site := by
      funext i
      exact Subtype.ext (congrFun T.marks i)
    exact Marked.S_le (Z := Y) ld ⟨T.V,T.E,T.N,T.conn,q,T.m,m⟩
  have le : Y.S ≤ Z.S := by
    apply Marked.le_S r
    intro T
    rcases le_total T.length U.length with good|larger
    · exact restrict T good
    · exact (restrict U le_rfl).trans larger
  obtain ⟨A, -,ha⟩ := compact_S size ld cd site
  let W : Network Z :=
    ⟨A.V,A.E,A.N,A.conn,(Subtype.val : B → Plane) ∘ A.p,A.m,
      funext (fun i => congrArg Subtype.val (congrFun A.marks i))⟩
  obtain ⟨T,red,cost⟩ := W.prune laws r
  exact ⟨T,red,le_antisymm (cost.trans (ha.le.trans le)) (Marked.S_le laws T)⟩

end GP
end

/-!
## Reductions of the marked problem

A block has labels drawn from the big problem and a map into the
small problem. For several blocks, it is the sum of their projection
distances that must be dominated by the distance upstairs.
All marked-point compatibility statements are up to distance zero.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

namespace Net
variable {V E B : Type}

def both (T : Net V E) (U : Net V B) : Net V (E ⊕ B) :=
  ⟨Sum.elim T.src U.src, Sum.elim T.dst U.dst⟩

end Net

/-- Projection data for one smaller marked space. -/
structure Block (Z L : Marked) where
  index : L.I → Z.I
  project : Z.X → L.X
  match_site : ∀ i, L.d (project (Z.point (index i))) (L.point i) = 0
  compare : ∀ i j, Z.dist (index i) (index j) ≤ L.dist i j

namespace Block
variable {Z L R : Marked}

def Covers (a : Block Z L) (x : Z.I) := ∃ i, Z.dist x (a.index i) = 0

def metric (a : Block Z L) (x y : Z.X) := L.d (a.project x) (a.project y)

end Block
end GP

namespace GP
variable {Z L R : Marked}

structure Reduction (Z L : Marked) extends Block Z L where
  cover : ∀ x, toBlock.Covers x
  short : ∀ x y, toBlock.metric x y ≤ Z.d x y

structure Wedge (Z L R : Marked) where
  a : Block Z L
  b : Block Z R
  short : ∀ x y, a.metric x y + b.metric x y ≤ Z.d x y

end GP
end
