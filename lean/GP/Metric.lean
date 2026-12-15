module

public import GP.Minima

/-!
# 内在距离和展开坐标

在同一小片内走直线。缩短重复经过同一小片的路线，得到有限步数上界，再用紧性取到最短路。
-/

@[expose] public section

/-!
## Intrinsic distances on finite unions of cells

X is a set covered by pieces indexed by F. A development sends every
point to a common Euclidean plane. One can travel between two points
of the same piece at the Euclidean distance of their images.

The cell metric is defined using all finite routes, with no assumptions
on how different pieces overlap in the development. A repeated piece
can always be bypassed. This permits a uniform hop bound and therefore
uniform estimates even in the presence of completely collapsed faces.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

structure Sheet (F X : Type) where
  cell : F → Set X
  cover : ∀ x : X, ∃ i, x ∈ cell i

namespace Sheet
variable {F X : Type} (K : Sheet F X) (p : X → Plane)

def shares (x y : X) := ∃ i, x ∈ K.cell i ∧ y ∈ K.cell i

lemma shares_self (x : X) : K.shares x x := by
  obtain ⟨i,h⟩ := K.cover x
  exact ⟨i,h,h⟩

lemma shares_symm {x y : X} (s : K.shares x y) : K.shares y x := by
  obtain ⟨i,h,h'⟩ := s
  exact ⟨i,h',h⟩

/-- A walk with its exact cost and number of steps. -/
inductive Route (x : X) : X → ℕ → ℝ → Prop where
  | nil : Route x x 0 0
  | step {y z : X} {n : ℕ} {c : ℝ} :
      Route x y n c → K.shares y z → Route x z (n+1) (c + euclid (p y) (p z))

/-- A walk whose steps use distinct pieces. -/
inductive Distinct (x : X) : X → Finset F → ℝ → Prop where
  | nil : Distinct x x ∅ 0
  | step {y z : X} {L : Finset F} {c : ℝ} {e : F} :
      Distinct x y L c → y ∈ K.cell e → z ∈ K.cell e → e ∉ L →
        Distinct x z (insert e L) (c + euclid (p y) (p z))

/-- Connectivity uses no coordinates. -/
def Connected := ∀ f : X → ℝ, (∀ x y, K.shares x y → f x = f y) → ∀ x y, f x = f y

variable {K p} {x y z : X} {n m : ℕ} {c b : ℝ} {L : Finset F} {e : F}

lemma Route.single (p : X → Plane) (s : K.shares x y) :
    K.Route p x y 1 (euclid (p x) (p y)) := by
  simpa only [zero_add] using Route.step (p := p) Route.nil s

lemma Route.add (a : K.Route p x y n c) (d : K.Route p y z m b) :
    K.Route p x z (n+m) (c+b) := by
  induction d with
  | nil => simpa using a
  | step _ e ih =>
    simpa only [← add_assoc] using ih.step e

lemma Route.rev (a : K.Route p x y n c) : K.Route p y x n c := by
  induction a with
  | nil => exact Route.nil
  | step _ e ih =>
    have h := (Route.single p (K.shares_symm e)).add ih
    rw [Nat.add_comm 1,euclid_laws.symm,add_comm (euclid _ _)] at h
    exact h

lemma Route.lower (a : K.Route p x y n c) : euclid (p x) (p y) ≤ c := by
  induction a with
  | nil => exact (euclid_laws.refl _).le
  | step _ _ ih => exact (euclid_laws.tri _ _ _).trans (add_le_add ih le_rfl)

lemma Route.nn (a : K.Route p x y n c) : 0 ≤ c := (euclid_laws.nn _ _).trans a.lower

theorem Connected.exists (conn : K.Connected) (p : X → Plane) (x y : X) :
    ∃ n c, K.Route p x y n c := by
  let R (y : X) := ∃ n c, K.Route p x y n c
  have inc (a b : X) (s : K.shares a b) (h : R a) : R b := by
    obtain ⟨n,c,r⟩ := h
    exact ⟨_,_,r.step s⟩
  have hsame (a b : X) (s : K.shares a b) : R a = R b :=
    propext ⟨inc a b s,inc b a (K.shares_symm s)⟩
  have h := conn (fun t => if R t then 1 else 0) (by
    intro a b s
    rw [hsame a b s]) x y
  have atX : R x := ⟨_,_,Route.nil⟩
  by_contra hn
  simp [atX,show ¬R y from hn] at h

lemma Distinct.route (a : K.Distinct p x y L c) : K.Route p x y L.card c := by
  induction a with
  | nil => rw [card_empty]; exact Route.nil
  | step _ l r ne ih => rw [card_insert_of_notMem ne]; exact ih.step ⟨_,l,r⟩

/-- A first previous visit to the target cell suffices. -/
lemma Distinct.first (a : K.Distinct p x y L c) (h : e ∈ L) :
    ∃ w I d, K.Distinct p x w I d ∧ w ∈ K.cell e ∧ e ∉ I ∧
      d + euclid (p w) (p y) ≤ c := by
  induction a with
  | nil => simp at h
  | @step v z J cost f old l r free ih =>
    rcases mem_insert.mp h with rfl|mem
    · exact ⟨_,_,_,old,l,free,le_rfl⟩
    obtain ⟨w,I,d,path,inw,out,bound⟩ := ih mem
    refine ⟨w,I,d,path,inw,out,?_⟩
    linarith [euclid_laws.tri (p w) (p v) (p z)]

lemma Distinct.follow (a : K.Distinct p x y L c) (s : K.shares y z) :
    ∃ I d, K.Distinct p x z I d ∧ d ≤ c + euclid (p y) (p z) := by
  obtain ⟨i,hy,hz⟩ := s
  by_cases h : i ∈ L
  · obtain ⟨w,I,d,path,inw,out,bound⟩ := a.first h
    exact ⟨_,_,path.step inw hz out,by linarith [euclid_laws.tri (p w) (p y) (p z)]⟩
  · exact ⟨_,_,a.step hy hz h,le_rfl⟩

theorem Route.shorten (a : K.Route p x y n c) :
    ∃ I d, K.Distinct p x y I d ∧ d ≤ c := by
  induction a with
  | nil => exact ⟨_,_,Distinct.nil,le_rfl⟩
  | step _ s ih =>
    obtain ⟨_,_,u,le⟩ := ih
    obtain ⟨_,_,w,lt⟩ := u.follow s
    exact ⟨_,_,w,lt.trans (add_le_add le le_rfl)⟩

theorem Route.bounded [Fintype F] (a : K.Route p x y n c) :
    ∃ k d, K.Route p x y k d ∧ k ≤ Fintype.card F ∧ d ≤ c := by
  obtain ⟨s,d,path,le⟩ := a.shorten
  exact ⟨_,_,path.route,card_le_univ _,le⟩

end Sheet
end GP
end

/-!
## The maximal pseudometric for a finite development

Every cell is isometric to its image, and any pointwise map that
does not stretch distances within cells is nonexpanding globally.
Distances change by at most 2·(number of pieces)·ε when the entire
development moves by at most ε.
-/

noncomputable section
namespace GP.Sheet
open Finset
open scoped Classical

variable {F X : Type} (K : Sheet F X) (p : X → Plane)

def costs (x y : X) : Set ℝ := {c | ∃ n, K.Route p x y n c}
def d (x y : X) := sInf (K.costs p x y)

variable {K p} {x y z : X} {n : ℕ} {c : ℝ}

lemma below (K : Sheet F X) (p : X → Plane) (x y : X) : BddBelow (K.costs p x y) := by
  refine ⟨0,?_⟩
  rintro _ ⟨_,h⟩
  exact h.nn

theorem Route.le (a : K.Route p x y n c) : K.d p x y ≤ c :=
  csInf_le (K.below _ _ _) ⟨n,a⟩

lemma Connected.costs (conn : K.Connected) (p : X → Plane) (x y : X) :
    (K.costs p x y).Nonempty := by
  obtain ⟨n,c,a⟩ := conn.exists p x y
  exact ⟨c,n,a⟩

lemma Connected.lower (conn : K.Connected)
    (h : ∀ n b, K.Route p x y n b → c ≤ b) : c ≤ K.d p x y := by
  apply le_csInf (conn.costs p x y)
  rintro _ ⟨n,r⟩
  exact h _ _ r

theorem Connected.develop (conn : K.Connected) (p : X → Plane) (x y : X) :
    euclid (p x) (p y) ≤ K.d p x y := conn.lower (fun _ _ r => r.lower)

theorem Connected.same_cell (conn : K.Connected) (p : X → Plane) (s : K.shares x y) :
    K.d p x y = euclid (p x) (p y) :=
  le_antisymm (Route.single p s).le (conn.develop p x y)

theorem Connected.laws (conn : K.Connected) (p : X → Plane) : Laws (K.d p) := by
  have le (x y : X) : K.d p x y ≤ K.d p y x := conn.lower (fun _ _ r => r.rev.le)
  refine ⟨fun _ _ => conn.lower (fun _ _ r => r.nn),?_,fun x y => le_antisymm (le x y) (le y x),?_⟩
  · intro x
    rw [conn.same_cell p (K.shares_self x), euclid_laws.refl]
  · intro a b c
    rw [← sub_le_iff_le_add]
    apply conn.lower
    intro n d r
    rw [sub_le_comm]
    apply conn.lower
    intro m e s
    exact sub_le_iff_le_add'.mpr (r.add s).le

theorem Route.compare {q : X → Plane} {ε : ℝ}
    (shift : ∀ x, euclid (p x) (q x) ≤ ε)
    (path : K.Route p x y n c) :
    ∃ b, K.Route q x y n b ∧ b ≤ c + n * (2*ε) := by
  induction path with
  | nil => exact ⟨_,Route.nil,by simp⟩
  | @step u v k w old s ih =>
    obtain ⟨b,r,h⟩ := ih
    refine ⟨_,r.step s,?_⟩
    rw [Nat.cast_succ]
    linarith only [h,shift u,shift v, euclid_laws.symm (q u) (p u),
      euclid_laws.tri (q u) (p u) (q v),euclid_laws.tri (p u) (p v) (q v)]

variable [Fintype F]

lemma Connected.difference (conn : K.Connected) {q : X → Plane} {ε : ℝ}
    (shift : ∀ x, euclid (p x) (q x) ≤ ε) (x y : X) :
    K.d q x y - (Fintype.card F : ℝ) * (2*ε) ≤ K.d p x y := by
  apply conn.lower
  intro n c r
  obtain ⟨k,b,a,small,cheap⟩ := r.bounded
  obtain ⟨w,s,h⟩ := a.compare shift
  have nn : 0 ≤ ε := (euclid_laws.nn _ _).trans (shift x)
  have sm : (k : ℝ) ≤ Fintype.card F := by exact_mod_cast small
  linarith only [s.le,h,cheap,mul_le_mul_of_nonneg_right sm (by linarith : 0 ≤ 2*ε)]

theorem Connected.stability (conn : K.Connected) {q : X → Plane} {ε : ℝ}
    (shift : ∀ x, euclid (p x) (q x) ≤ ε) (x y : X) :
    |K.d p x y - K.d q x y| ≤ (Fintype.card F : ℝ) * (2*ε) := by
  have rev (x : X) : euclid (q x) (p x) ≤ ε := by rw [euclid_laws.symm]; exact shift x
  exact abs_le.mpr ⟨by linarith only [conn.difference shift x y],
    by linarith only [conn.difference rev x y]⟩

end GP.Sheet
end

/-!
## Intrinsic shortest routes through a finite closed cover

Admissible triples of initial point, final point, and cost of an exact
k-step route form a compact set. No convexity of the development or
triviality of its fibers is needed.
-/

noncomputable section
namespace GP.Sheet
open Finset Filter Topology

variable {F X : Type} {K : Sheet F X} {p : X → Plane}
  {x y : X} {n m : ℕ} {c : ℝ}

theorem Route.pad (path : K.Route p x y n c) (le : n ≤ m) : K.Route p x y m c := by
  induction le with
  | refl => exact path
  | step _ ih =>
    have h := ih.step (K.shares_self y)
    rwa [euclid_laws.refl,add_zero] at h

variable (K p) in
def triples (n : ℕ) : Set (X × X × ℝ) := {u | K.Route p u.1 u.2.1 n u.2.2}

lemma triples_zero (K : Sheet F X) (p : X → Plane) :
    K.triples p 0 = (fun x => (x,x,(0:ℝ))) '' Set.univ := by
  ext t
  obtain ⟨x,y,c⟩ := t
  constructor
  · intro h
    change K.Route p x y 0 c at h
    cases h
    exact ⟨x,Set.mem_univ _,rfl⟩
  · rintro ⟨z,_,eq⟩
    obtain ⟨rfl,ee⟩ := Prod.mk.inj eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ee
    exact Route.nil

def nextCost (p : X → Plane) (v : (X × X × ℝ) × X) : X × X × ℝ :=
  (v.1.1, v.2, v.1.2.2 + euclid (p v.1.2.1) (p v.2))

lemma triples_succ (K : Sheet F X) (p : X → Plane) (n : ℕ) :
    K.triples p (n+1) = nextCost p '' ((K.triples p n ×ˢ Set.univ) ∩
      {v : (X × X × ℝ) × X | K.shares v.1.2.1 v.2}) := by
  ext t
  obtain ⟨x,y,c⟩ := t
  constructor
  · intro h
    change K.Route p x y (n+1) c at h
    cases h with
    | @step w _ _ b r s =>
      exact ⟨((x,w,b),y),⟨⟨r,Set.mem_univ _⟩,s⟩,rfl⟩
  · rintro ⟨⟨⟨u,v,b⟩,w⟩,⟨⟨old,_⟩,s⟩,eq⟩
    rw [← eq]
    exact Route.step (show K.Route p u v n b from old) s

variable [Fintype F] [TopologicalSpace X]

def Closed (K : Sheet F X) := ∀ i, IsClosed (K.cell i)

lemma Closed.pairs (cl : K.Closed) : IsClosed {v : X × X | K.shares v.1 v.2} := by
  have k : {v : X × X | K.shares v.1 v.2} = ⋃ i, K.cell i ×ˢ K.cell i := by
    ext a
    simp [shares]
  rw [k]
  exact isClosed_iUnion_of_finite (fun i => (cl i).prod (cl i))

lemma Closed.shares_nearby (cl : K.Closed) (x : X) :
    ∀ᶠ y in 𝓝 x, K.shares x y := by
  have h : ∀ᶠ y in 𝓝 x, ∀ i, x ∉ K.cell i → y ∉ K.cell i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : x ∈ K.cell i
    · exact Filter.Eventually.of_forall (fun _ hx => (hx h).elim)
    · exact Filter.Eventually.mono ((cl i).compl_mem_nhds h) (fun _ hh _ => hh)
  filter_upwards [h] with y hy
  obtain ⟨i,z⟩ := K.cover y
  exact ⟨i,by by_contra hn; exact hy i hn z,z⟩

variable [CompactSpace X]

lemma Closed.compact_triples (cl : K.Closed) (cont : Continuous p) (n : ℕ) :
    IsCompact (K.triples p n) := by
  induction n with
  | zero =>
    rw [triples_zero]
    exact isCompact_univ.image (continuous_id.prodMk (continuous_id.prodMk continuous_const))
  | succ n ih =>
    rw [triples_succ]
    have h : IsClosed {v : (X × X × ℝ) × X | K.shares v.1.2.1 v.2} :=
      cl.pairs.preimage (continuous_fst.snd.fst.prodMk continuous_snd)
    apply ((ih.prod isCompact_univ).inter_right h).image
    unfold nextCost euclid
    fun_prop

theorem Closed.shortest [T2Space X] (cl : K.Closed) (cont : Continuous p)
    (conn : K.Connected) (x y : X) : K.Route p x y (Fintype.card F) (K.d p x y) := by
  let R : Set (X × X × ℝ) := K.triples p (Fintype.card F) ∩
    {v | v.1 = x ∧ v.2.1 = y}
  have cp : IsCompact R := (cl.compact_triples cont _).inter_right
    ((isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd.fst continuous_const))
  have tiny (c : ℝ) (h : c ∈ K.costs p x y) : ∃ b, (x,y,b) ∈ R ∧ b ≤ c := by
    obtain ⟨_,path⟩ := h
    obtain ⟨_,b,r,small,cheap⟩ := path.bounded
    exact ⟨b,⟨r.pad small,rfl,rfl⟩,cheap⟩
  have ne : R.Nonempty := by
    obtain ⟨c,h⟩ := conn.costs p x y
    obtain ⟨b,hb,_⟩ := tiny c h
    exact ⟨_,hb⟩
  obtain ⟨⟨u,v,b⟩,⟨best,hu,hv⟩,cheap⟩ :=
    cp.exists_isMinOn ne continuous_snd.snd.continuousOn
  change u = x at hu
  change v = y at hv
  subst u v
  change K.Route p x y (Fintype.card F) b at best
  have eq : K.d p x y = b := by
    refine le_antisymm best.le (le_csInf (conn.costs p x y) ?_)
    intro c hc
    obtain ⟨w,hw,le⟩ := tiny c hc
    exact le_trans (show b ≤ w from cheap hw) le
  rw [eq]
  exact best

end GP.Sheet
end

/-!
## Joint continuity in developed coordinates and endpoints
-/

noncomputable section
namespace GP.Sheet
open Filter Topology

variable {F X D : Type} {K : Sheet F X} [Fintype F]
  [TopologicalSpace X] [CompactSpace X] [TopologicalSpace D] {p : D → X → Plane}

lemma uniform_shift (cont : Continuous (fun u : D × X => p u.1 u.2))
    (d : D) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ t in 𝓝 d, ∀ x, euclid (p t x) (p d x) ≤ δ := by
  let U := {u : D × X | euclid (p u.1 u.2) (p d u.2) < δ}
  have c : Continuous (fun u : D × X => p d u.2) :=
    cont.comp (continuous_const.prodMk continuous_snd)
  have op : IsOpen U := isOpen_lt (c.sub cont).norm continuous_const
  have s : ({d} : Set D) ×ˢ (Set.univ : Set X) ⊆ U := by
    rintro ⟨a,x⟩ ⟨ha,_⟩
    change a = d at ha
    subst a
    exact show euclid (p d x) (p d x) < δ from (euclid_laws.refl _).trans_lt pos
  obtain ⟨u,v,ou,_,hu,hv,sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ op s
  filter_upwards [ou.mem_nhds (hu (Set.mem_singleton d))] with t ht
  intro x
  exact (show euclid (p t x) (p d x) < δ from sub (a := (t,x)) ⟨ht,hv (Set.mem_univ x)⟩).le

omit [CompactSpace X] in
lemma near_end (cl : K.Closed) (conn : K.Connected)
    {q : X → Plane} (cont : Continuous q) (x : X) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ y in 𝓝 x, K.d q x y < δ := by
  filter_upwards [cl.shares_nearby x, Metric.continuous_iff'.mp cont x δ pos] with y sh hy
  rw [conn.same_cell q sh]
  rwa [dist_eq_norm] at hy

theorem continuous_d (cl : K.Closed) (conn : K.Connected)
    (cont : Continuous (fun u : D × X => p u.1 u.2)) :
    Continuous (fun u : D × X × X => K.d (p u.1) u.2.1 u.2.2) := by
  apply Metric.continuous_iff'.mpr
  rintro ⟨d,x,y⟩ ε he
  let δ := ε / ((Fintype.card F : ℝ) * 2 + 3)
  have pos : 0 < δ := by unfold δ; positivity
  have small : δ * ((Fintype.card F : ℝ) * 2 + 3) = ε := div_mul_cancel₀ _ (by positivity)
  have c : Continuous (p d) := cont.comp (continuous_const.prodMk continuous_id)
  have hd := (continuous_fst.tendsto (d,x,y)).eventually (uniform_shift cont d pos)
  have hx := (continuous_snd.fst.tendsto (d,x,y)).eventually (near_end cl conn c x pos)
  have hy := (continuous_snd.snd.tendsto (d,x,y)).eventually (near_end cl conn c y pos)
  filter_upwards [hd,hx,hy] with ⟨t,a,b⟩ ht ha hb
  change dist (K.d (p t) a b) (K.d (p d) x y) < ε
  change K.d (p d) x a < δ at ha
  change K.d (p d) y b < δ at hb
  obtain ⟨lower,upper⟩ := abs_le.mp (conn.stability ht a b)
  have l := conn.laws (p d)
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith only [ha,hb,small,pos,lower,l.tri x a y,l.tri a b y,l.symm y b]
  · linarith only [ha,hb,small,pos,upper,l.tri a x b,l.tri x y b,l.symm x a]

end GP.Sheet
end

/-!
## The compact simplex of barycentric coordinates
-/

noncomputable section
namespace GP.Mesh
open Finset

variable {I : Type} [Fintype I]

def onFace (F : Finset I) (x : I → ℝ) := ∀ i, i ∉ F → x i = 0

def simplex (F : Finset I) : Set (I → ℝ) :=
  {x | (0 : I → ℝ) ≤ x ∧ ∑ i, x i = 1 ∧ onFace F x}

omit [Fintype I] in
lemma closed_onFace (F : Finset I) : IsClosed {x : I → ℝ | onFace F x} := by
  simp only [onFace,Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun _ =>
    isClosed_eq (continuous_apply i) continuous_const))

lemma compact_simplex (F : Finset I) : IsCompact (simplex F) := by
  refine (isCompact_Icc (a := (0:I → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · exact isClosed_Ici.inter ((isClosed_eq (continuous_finsetSum _ (fun i _ =>
      continuous_apply i)) continuous_const).inter (closed_onFace F))
  rintro x ⟨nn,total,_⟩
  exact ⟨nn,fun i => (single_le_sum (f := x) (fun j _ => nn j) (mem_univ i)).trans total.le⟩

end GP.Mesh
end

/-!
## Comparing routes when all local distances have the same scale factor
-/

noncomputable section
namespace GP
open Finset

namespace Sheet
variable {F X : Type} {K : Sheet F X} {p q : X → Plane}
    {r c : ℝ} {x y : X} {n : ℕ}

theorem Route.reprice (path : K.Route q x y n c)
    (eq : ∀ x y, euclid (q x) (q y) = r * euclid (p x) (p y)) :
    ∃ d, K.Route p x y n d ∧ c = r * d := by
  induction path with
  | nil => exact ⟨_,Route.nil,by simp⟩
  | step _ s ih =>
    obtain ⟨_,a,h⟩ := ih
    exact ⟨_,a.step s,by rw [h,eq,mul_add]⟩

theorem Route.price (path : K.Route p x y n c)
    (eq : ∀ x y, euclid (q x) (q y) = r * euclid (p x) (p y)) :
    K.Route q x y n (r * c) := by
  induction path with
  | nil => rw [mul_zero]; exact Route.nil
  | step _ s ih => rw [mul_add,← eq]; exact ih.step s

theorem scale_d [Fintype F] [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (cl : K.Closed) (conn : K.Connected) (cp : Continuous p) (cq : Continuous q)
    (hr : 0 ≤ r) (eq : ∀ x y, euclid (q x) (q y) = r * euclid (p x) (p y))
    (x y : X) : K.d q x y = r * K.d p x y := by
  obtain ⟨_,a,h⟩ := (cl.shortest cq conn x y).reprice eq
  exact le_antisymm ((cl.shortest cp conn x y).price eq).le
    ((mul_le_mul_of_nonneg_left a.le hr).trans h.ge)

end Sheet

end GP
end

/-!
## Interval and square parameters
-/

noncomputable section
namespace GP.Family

abbrev Interval := Set.Icc (0:ℝ) 1
abbrev Square := Interval × Interval

end GP.Family
end

/-!
## Affine interpolation in the plane
-/

noncomputable section
namespace GP

def mix (a b : Plane) (t : ℝ) := a + t • (b - a)

end GP
end

/-!
## Cutting a Euclidean triangle through a point of one side

All calculations are affine. No noncollinearity or orientation
hypothesis occurs, so the argument also applies when the new diagonal
has length zero.
-/

noncomputable section
namespace GP
open Family

lemma mix_eq (a b : Plane) (t : ℝ) : mix a b t = (1-t) • a + t • b := by
  unfold mix
  module

lemma mix_rev (a b : Plane) (t : ℝ) : mix a b t = mix b a (1-t) := by
  unfold mix
  module

lemma mix_diff (a b : Plane) (s t : ℝ) : mix a b s - mix a b t = (s-t) • (b-a) := by
  unfold mix
  module

lemma mix_distance (a b : Plane) (s t : ℝ) :
    ‖mix a b s - mix a b t‖ = |s-t| * ‖b-a‖ := by
  rw [mix_diff,norm_smul,Real.norm_eq_abs]

lemma mix_split (a b : Plane) {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    ‖mix a b t - a‖ + ‖b - mix a b t‖ = ‖b-a‖ := by
  have e : b - mix a b t = (1-t) • (b-a) := by unfold mix; module
  rw [e, mix, add_sub_cancel_left, norm_smul, norm_smul,
      Real.norm_of_nonneg lo,Real.norm_of_nonneg (sub_nonneg.mpr hi)]
  ring

/-- Closed triangle, with arbitrary repetitions among the corners. -/
def Tri (a b c p : Plane) : Prop :=
  ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z=1 ∧ p = x • a + y • b + z • c

namespace Tri

variable {a b c d p q : Plane} {t : ℝ}

lemma swap (v : Tri a b c p) : Tri b a c p := by
  obtain ⟨x,y,z,hx,hy,hz,e,hp⟩ := v
  exact ⟨y,x,z,hy,hx,hz,by linarith,by rw [hp,add_comm (x • a)]⟩

lemma side (a b c : Plane) (i : Interval) : Tri a b c (mix a b i.val) := by
  refine ⟨1-i.val,i.val,0,sub_nonneg.mpr i.property.2,i.property.1,le_rfl,by ring,?_⟩
  rw [mix_eq, zero_smul,add_zero]

lemma left (hb : b = mix a c t) (lo : 0 ≤ t) (hi : t ≤ 1)
    (v : Tri a b d p) : Tri a c d p := by
  obtain ⟨x,y,z,hx,hy,hz,tot,ep⟩ := v
  refine ⟨x + y*(1-t),y*t,z,add_nonneg hx (mul_nonneg hy (sub_nonneg.mpr hi)),
    mul_nonneg hy lo,hz,by linarith,?_⟩
  rw [ep,hb,mix_eq]
  module

lemma right (hb : b = mix a c t) (lo : 0 ≤ t) (hi : t ≤ 1)
    (v : Tri b c d p) : Tri a c d p :=
  (left (hb.trans (mix_rev a c t)) (sub_nonneg.mpr hi) (by linarith) v.swap).swap

lemma flat (hb : b = mix a c t) (lo : 0 ≤ t) (hi : t ≤ 1)
    (v : Tri a b c p) : ∃ i : Interval, p = mix a c i.val := by
  obtain ⟨x,y,z,hx,hy,hz,tot,ep⟩ := left hb lo hi v
  refine ⟨⟨y+z,add_nonneg hy hz,by linarith⟩,?_⟩
  change p = mix a c (y+z)
  rw [ep,mix_eq,show 1-(y+z)=x by linarith,add_smul]
  abel

theorem cover (hb : b = mix a c t) (lo : 0 < t) (hi : t < 1)
    (v : Tri a c d p) : Tri a b d p ∨ Tri b c d p := by
  obtain ⟨x,y,z,hx,hy,hz,tot,ep⟩ := v
  rcases le_total (y * (1-t)) (x*t) with h|h
  · left
    let r := y / t
    have hr : r*t=y := div_mul_cancel₀ _ lo.ne'
    have hle : r*(1-t) ≤ x := by
      apply le_of_mul_le_mul_right _ lo
      rw [mul_right_comm,hr]
      exact h
    refine ⟨x-r*(1-t),r,z,sub_nonneg.mpr hle,div_nonneg hy lo.le,hz,by linarith,?_⟩
    rw [ep,hb,mix_eq,smul_add,smul_smul,smul_smul,hr]
    module
  · right
    let r := x / (1-t)
    have hp := sub_pos.mpr hi
    have hr : r*(1-t)=x := div_mul_cancel₀ _ hp.ne'
    have hle : r*t ≤ y := by
      apply le_of_mul_le_mul_right _ hp
      rw [mul_right_comm,hr]
      exact h
    refine ⟨r,y-r*t,z,div_nonneg hx hp.le,sub_nonneg.mpr hle,hz,by linarith,?_⟩
    rw [ep,hb,mix_eq,smul_add,smul_smul,smul_smul,hr]
    module

lemma balance {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ s : Interval, (1-s.val)*x = s.val*y := by
  by_cases e : x+y = 0
  · exact ⟨⟨0,by norm_num,by norm_num⟩,by simp [show x = 0 by linarith]⟩
  have pos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm e)
  refine ⟨⟨x/(x+y),div_nonneg hx pos.le,(div_le_one pos).mpr (by linarith)⟩,?_⟩
  change (1-x/(x+y))*x = x/(x+y)*y
  field_simp
  ring

theorem intersect (hb : b = mix a c t) (lo : 0 ≤ t) (hi : t ≤ 1)
    (v : Tri a b d p) (w : Tri b c d q) :
    ∃ s u : Interval, mix p q s.val = mix b d u.val := by
  obtain ⟨x,y,z,hx,hy,hz,tot,ep⟩ := v
  obtain ⟨u,v,w,hu,hv,hw,tot',eq⟩ := w
  obtain ⟨s,hs⟩ := balance (mul_nonneg hx lo) (mul_nonneg hv (sub_nonneg.mpr hi))
  have sm := sub_nonneg.mpr s.property.2
  let r := (1-s.val)*z + s.val*w
  have rn : 0 ≤ r := add_nonneg (mul_nonneg sm hz) (mul_nonneg s.property.1 hw)
  have rt : 1-r = (1-s.val)*(x+y) + s.val*(u+v) := by
    unfold r
    linear_combination -(1-s.val)*tot - s.val*tot'
  have rh : r ≤ 1 := sub_nonneg.mp (rt.ge.trans' (add_nonneg
    (mul_nonneg sm (add_nonneg hx hy)) (mul_nonneg s.property.1 (add_nonneg hu hv))))
  have line : ((1-s.val)*x) • a + (s.val*v) • c =
      ((1-s.val)*x + s.val*v) • b := by
    rw [hb,mix_eq,smul_add,smul_smul,smul_smul,
      show ((1-s.val)*x+s.val*v)*(1-t)=(1-s.val)*x by linarith,
      show ((1-s.val)*x+s.val*v)*t=s.val*v by linarith]
  refine ⟨s,⟨r,rn,rh⟩,?_⟩
  change mix p q s.val = mix b d r
  rw [ep,eq,mix_eq,mix_eq,rt]
  calc
    _ = (((1-s.val)*x) • a + (s.val*v) • c) +
        (((1-s.val)*y + s.val*u) • b + r • d) := by unfold r; module
    _ = _ := by rw [line]; module

end Tri
end GP
end

/-!
## Parameterized closed triangles
-/

noncomputable section
namespace GP.Family

def pointOf (a b c : Plane) (x : Square) := mix (mix a b x.1.val) c x.2.val

theorem covers_triangle {a b c p : Plane} (hp : Tri a b c p) :
    ∃ w : Square, pointOf a b c w = p := by
  obtain ⟨x,y,z,hx,hy,hz,tot,eq⟩ := hp
  have top : z ≤ 1 := by linarith
  have sum : 1-z = x+y := by linarith
  obtain ⟨s,hs⟩ := Tri.balance hy hx
  have h1 : (1-z)*(1-s.val) = x := by rw [sum]; linarith
  have h2 : (1-z)*s.val = y := by rw [sum]; linarith
  refine ⟨(s,⟨z,hz,top⟩),?_⟩
  change mix (mix a b s.val) c z = p
  rw [mix_eq,mix_eq,smul_add,smul_smul,smul_smul,h1,h2,eq]

end GP.Family
end

/-!
## Local progress at a flat triangle

Area zero and the two longest-side comparisons put the intermediate
vertex strictly inside the chosen segment. Both types of flip are
handled: positive area is divided into two positive parts, or the
new shared segment is strictly shorter (possibly of length zero).
-/

noncomputable section
namespace GP

def det (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0
def area2 (a b c : Plane) := det (b-a) (c-a)

lemma det_zero_span {u v : Plane} (nu : u ≠ 0) (zero : det u v = 0) :
    ∃ t : ℝ, v = t • u := by
  unfold det at zero
  by_cases h : u 0 = 0
  · have hn : u 1 ≠ 0 := by
      intro h1
      apply nu
      ext i
      fin_cases i
      · exact h
      · exact h1
    have hv : v 0 = 0 := (mul_eq_zero.mp
      (by rw [h] at zero; linarith : u 1 * v 0 = 0)).resolve_left hn
    refine ⟨v 1 / u 1,?_⟩
    ext i
    simp only [PiLp.smul_apply,smul_eq_mul]
    fin_cases i
    · change v 0 = v 1 / u 1 * u 0
      rw [hv,h,mul_zero]
    · exact (div_mul_cancel₀ _ hn).symm
  · refine ⟨v 0 / u 0,?_⟩
    ext i
    simp only [PiLp.smul_apply,smul_eq_mul]
    fin_cases i
    · exact (div_mul_cancel₀ _ h).symm
    · change v 1 = v 0 / u 0 * u 1
      field_simp
      linarith

lemma area_swap (a b c : Plane) : area2 a b c = -area2 a c b := by
  unfold area2 det
  ring

lemma area_cycle (a b c : Plane) : area2 a b c = area2 b c a := by
  simp only [area2,det,PiLp.sub_apply]
  ring

lemma flat_inside {a b c : Plane} (z : area2 a b c = 0) (ac : a ≠ c)
    (ab : a ≠ b) (bc : b ≠ c)
    (left : ‖b-a‖ ≤ ‖c-a‖) (right : ‖b-c‖ ≤ ‖c-a‖) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ b = mix a c s := by
  have u := sub_ne_zero.mpr ac.symm
  have pos := norm_pos_iff.mpr u
  rw [area_swap, neg_eq_zero] at z
  obtain ⟨s,h⟩ := det_zero_span u z
  have eq : b = mix a c s := by rw [mix,← h]; abel
  have e : b-c = (s-1) • (c-a) := by rw [sub_smul,one_smul,← h]; abel
  rw [h, norm_smul, Real.norm_eq_abs] at left
  rw [e, norm_smul, Real.norm_eq_abs] at right
  have l : |s| ≤ 1 := le_of_mul_le_mul_right (by simpa using left) pos
  have r : |s-1| ≤ 1 := le_of_mul_le_mul_right (by simpa using right) pos
  have nz : s ≠ 0 := by
    intro es
    rw [es, zero_smul, sub_eq_zero] at h
    exact ab h.symm
  have no : s ≠ 1 := by
    intro es
    rw [es,sub_self,zero_smul,sub_eq_zero] at e
    exact bc e
  exact ⟨s,lt_of_le_of_ne (by linarith [(abs_le.mp r).1]) nz.symm,
    lt_of_le_of_ne (abs_le.mp l).2 no,eq⟩

variable {a b c d : Plane} {s : ℝ}

lemma split_areas (mid : b = mix a c s) :
    area2 a b d = s * area2 a c d ∧ area2 b c d = (1-s)*area2 a c d := by
  rw [mid]
  simp only [area2,det,mix,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  constructor <;> ring

lemma split_positive (mid : b = mix a c s) (lo : 0 < s) (hi : s < 1)
    (pos : 0 < area2 a c d) :
    0 < area2 a b d ∧ 0 < area2 b c d := by
  rw [(split_areas (d := d) mid).1,(split_areas (d := d) mid).2]
  exact ⟨mul_pos lo pos, mul_pos (sub_pos.mpr hi) pos⟩

lemma shorter (mid : b = mix a c s) (lo : 0 < s) (hi : s < 1)
    (ac : a ≠ c) (z : area2 a c d = 0) (ad : a ≠ d) (dc : d ≠ c)
    (left : ‖d-a‖ ≤ ‖c-a‖) (right : ‖d-c‖ ≤ ‖c-a‖) :
    ‖d-b‖ < ‖c-a‖ := by
  rw [area_swap,neg_eq_zero] at z
  obtain ⟨r,hr,hr',eq⟩ := flat_inside z ac ad dc left right
  rw [mid,eq,mix_distance]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr ac.symm))
    (abs_lt.mpr ⟨by linarith,by linarith⟩)

end GP
end

/-!
## Signed area calculus and crossing tests
-/

noncomputable section
namespace GP
open Finset

lemma det_add_left (u v w : Plane) : det (u+v) w = det u w + det v w := by
  simp only [det,PiLp.add_apply]
  ring
lemma det_add_right (u v w : Plane) : det u (v+w) = det u v + det u w := by
  simp only [det,PiLp.add_apply]
  ring
lemma det_sub_right (u v w : Plane) : det u (v-w) = det u v - det u w := by
  simp only [det,PiLp.sub_apply]
  ring
lemma det_smul_left (a : ℝ) (u v : Plane) : det (a • u) v = a * det u v := by
  simp only [det,PiLp.smul_apply,smul_eq_mul]
  ring
lemma det_smul_right (a : ℝ) (u v : Plane) : det u (a • v) = a * det u v := by
  simp only [det,PiLp.smul_apply,smul_eq_mul]
  ring
@[simp] lemma det_self (u : Plane) : det u u = 0 := by unfold det;ring
@[simp] lemma det_zero_left (u : Plane) : det 0 u = 0 := by simp [det]
@[simp] lemma det_zero_right (u : Plane) : det u 0 = 0 := by simp [det]
lemma det_swap (u v : Plane) : det u v = -det v u := by unfold det;ring
lemma det_neg_left (u v : Plane) : det (-u) v = -det u v := by simp [det];ring

variable {u v w : Plane}

lemma independent_det (h : det u v ≠ 0) : Independent u v := by
  intro a b eq
  have l := congrArg (det u) eq
  have r := congrArg (fun z => det z v) eq
  simp only [det_add_left,det_add_right,det_smul_left,det_smul_right,det_self,
    det_zero_left,det_zero_right,mul_zero,zero_add,add_zero] at l r
  exact ⟨(mul_eq_zero.mp r).resolve_right h, (mul_eq_zero.mp l).resolve_right h⟩

lemma Independent.nonzero_det (h : Independent u v) : det u v ≠ 0 := by
  intro z
  have ne : u ≠ 0 := by
    rintro rfl
    exact one_ne_zero (h 1 0 (by simp)).1
  obtain ⟨t,m⟩ := det_zero_span ne z
  exact one_ne_zero (h (-t) 1 (by rw [m,one_smul,neg_smul,neg_add_cancel])).2

lemma det_combine (u v w : Plane) :
    det u v • w = det w v • u + det u w • v := by
  ext i
  fin_cases i <;> simp [det] <;> ring

lemma det_zero_both (h : Independent u v) (x : det w u = 0) (y : det w v = 0) : w = 0 := by
  have e := det_combine u v w
  rw [det_swap u w,x,y,neg_zero,zero_smul,zero_smul,add_zero] at e
  exact (smul_eq_zero.mp e).resolve_left h.nonzero_det

lemma area_diff (a b c d : Plane) : area2 a b c - area2 a b d = det (b-a) (c-d) := by
  rw [area2,area2,← det_sub_right,sub_sub_sub_cancel_right]

end GP
end
