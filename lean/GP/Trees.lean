module

public import GP.Geodesics

/-!
# 最短付费树的几何结构

局部缩短排除多余交点，证明辅助点处的三条边两两成 120° 角。
遇到非叶标记时，将标记两侧的分支分别收缩，分成两个规模更小的问题。
-/

@[expose] public section

/-!
## No unintended intersections in a minimizing tree

If an optimal network has only positive edge lengths, all its edges are
essential. Identifying any coincident vertices would preserve the cost
but give too many edges, contradicting the tree count. The assertion
applies after inserting arbitrary interior points of edges as well.
-/

noncomputable section
namespace GP.Network
open Finset
open scoped Classical

variable {Z : Marked} {T : Network Z}

def Positive (T : Network Z) := ∀ e, 0 < T.N.wt T.dist e
def Optimal (T : Network Z) := ∀ U : Network Z, T.length ≤ U.length

lemma optimal_of_value (l : Laws Z.d) (value : T.length = Z.S) : T.Optimal :=
  fun U => value.le.trans (Marked.S_le l U)

lemma Reduced.positive (red : T.Reduced) (apart : ∀ i j, i ≠ j → 0 < Z.dist i j)
    (l : Laws Z.d) : T.Positive := by
  intro e
  by_cases hs : T.N.src e ∈ Set.range T.m
  · by_cases hd : T.N.dst e ∈ Set.range T.m
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨j,hj⟩ := hd
      have ij : i ≠ j := by
        rintro rfl
        exact red.tree.no_loop e (hi.symm.trans hj)
      change 0 < Z.d (T.p (T.N.src e)) (T.p (T.N.dst e))
      rw [← hi,← hj,show T.p (T.m i) = Z.point i from congrFun T.marks i,
        show T.p (T.m j) = Z.point j from congrFun T.marks j]
      exact apart i j ij
    · change 0 < Z.d (T.p (T.N.src e)) (T.p (T.N.dst e))
      rw [l.symm]
      exact red.separated _ _ e hd (Or.inr ⟨rfl,rfl⟩)
  · exact red.separated _ _ e hs (Or.inl ⟨rfl,rfl⟩)

lemma Optimal.tree (opt : T.Optimal) (pos : T.Positive) (r : T.V) : T.N.IsTree := by
  obtain ⟨L,hL⟩ := T.conn.tree_subset r
  let U : Network Z := ⟨T.V,L,T.N.onEdges L,hL.conn,T.p,T.m,T.marks⟩
  have full : L = univ := by
    by_contra ne
    obtain ⟨j, -, out⟩ := (ssubset_iff_of_subset (subset_univ L)).mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,ne⟩)
    have h1 : T.length ≤ ∑ e ∈ L, T.N.wt T.dist e :=
      (opt U).trans (T.N.onEdges_cost L T.dist).le
    have h2 : ∑ e ∈ insert j L, T.N.wt T.dist e ≤ T.length :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (pos i).le)
    rw [sum_insert out] at h2
    linarith [pos j]
  have count := hL.count
  rw [Fintype.card_coe,full,card_univ] at count
  exact ⟨T.conn,count⟩

lemma Optimal.injective (opt : T.Optimal) (pos : T.Positive) (r : T.V) :
    Function.Injective T.p := by
  let f := Set.rangeFactorization T.p
  let U : Network Z :=
    ⟨Set.range T.p,T.E,T.N.mapV f,T.conn.mapV Set.rangeFactorization_surjective,
      Subtype.val,f ∘ T.m,T.marks⟩
  have optU : U.Optimal := opt
  have posU : U.Positive := pos
  have count : Fintype.card T.V = Fintype.card (Set.range T.p) :=
    (opt.tree pos r).count.trans (optU.tree posU (f r)).count.symm
  exact Set.rangeFactorization_injective.mp
    ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨Set.rangeFactorization_surjective,count⟩).1

/-- Inserting one point into an edge. The new point and the new edge
are both labelled none. -/
abbrev insertPoint (T : Network Z) (j : T.E) (x : Z.X) : Network Z where
  V := Option T.V
  E := Option T.E
  N := ⟨fun e => e.elim none (some ∘ T.N.src),
        fun e => e.elim (some (T.N.dst j)) (fun k => if k = j then none else some (T.N.dst k))⟩
  conn := by
    intro f h y z
    have hn : f none = f (some (T.N.dst j)) := h none
    have steps (e : T.E) : f (some (T.N.src e)) = f (some (T.N.dst e)) := by
      have he : f (some (T.N.src e)) = f (if e = j then none else some (T.N.dst e)) :=
        h (some e)
      split at he
      · next eq => rw [eq] at he ⊢; exact he.trans hn
      · exact he
    have fixed (a : Option T.V) : f a = f none := by
      cases a with
      | none => rfl
      | some v => exact (T.conn (f ∘ some) steps v (T.N.dst j)).trans hn.symm
    exact (fixed y).trans (fixed z).symm
  p := fun v => v.elim x T.p
  m := some ∘ T.m
  marks := T.marks

lemma part_src (T : Network Z) (j : T.E) (x : Z.X) (e : T.E) :
    (T.insertPoint j x).N.src (some e) = some (T.N.src e) := rfl

lemma part_dst (T : Network Z) (j : T.E) (x : Z.X) (e : T.E) :
    (T.insertPoint j x).N.dst (some e) = if e = j then none else some (T.N.dst e) := rfl

lemma piece (T : Network Z) (j : T.E) (x : Z.X) (e : T.E) :
    (T.insertPoint j x).N.wt (T.insertPoint j x).dist (some e) =
    if e = j then Z.d (T.p (T.N.src e)) x else T.N.wt T.dist e := by
  rw [Net.wt,part_src,part_dst]
  split <;> rfl

lemma insert_length (T : Network Z) (j : T.E) (x : Z.X)
    (split : Z.d (T.p (T.N.src j)) x + Z.d x (T.p (T.N.dst j)) = T.N.wt T.dist j) :
    (T.insertPoint j x).length = T.length := by
  let g (e : Option T.E) := (T.insertPoint j x).N.wt (T.insertPoint j x).dist e
  change ∑ e, g e = ∑ e, T.N.wt T.dist e
  rw [Fintype.sum_option,← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ (T.N.wt T.dist)
    (mem_univ j)]
  have off : ∑ e ∈ univ.erase j, g (some e) =
      ∑ e ∈ univ.erase j, T.N.wt T.dist e := by
    apply sum_congr rfl
    intro e he
    exact (T.piece j x e).trans (ite_eq_right (mem_erase.mp he).1)
  have atJ := (T.piece j x j).trans (ite_eq_left (rfl : j = j))
  have first : g none = Z.d x (T.p (T.N.dst j)) := rfl
  change g (some j) = _ at atJ
  rw [off,first,atJ,← split]
  ring

end GP.Network

namespace GP.Network
open scoped Classical
variable {Z : Marked} {T : Network Z} {j e : T.E} {x : Z.X}

structure StrictlyBetween (T : Network Z) (j : T.E) (x : Z.X) : Prop where
  left : 0 < Z.d (T.p (T.N.src j)) x
  right : 0 < Z.d x (T.p (T.N.dst j))
  total : Z.d (T.p (T.N.src j)) x + Z.d x (T.p (T.N.dst j)) = T.N.wt T.dist j

lemma StrictlyBetween.subdivide (s : T.StrictlyBetween j x) (opt : T.Optimal)
    (pos : T.Positive) :
    (T.insertPoint j x).Optimal ∧ (T.insertPoint j x).Positive := by
  constructor
  · intro U
    rw [T.insert_length j x s.total]
    exact opt U
  · intro i
    cases i with
    | none => exact s.right
    | some a =>
      rw [piece]
      split
      · next eq => rw [eq]; exact s.left
      · exact pos a

theorem StrictlyBetween.no_vertex (s : T.StrictlyBetween j x) (opt : T.Optimal)
    (pos : T.Positive) (y : T.V) : T.p y ≠ x := by
  obtain ⟨best,allpos⟩ := s.subdivide opt pos
  intro eq
  have absurd : some y = (none : Option T.V) := best.injective allpos none eq
  contradiction

theorem StrictlyBetween.no_cross (s : T.StrictlyBetween j x) (opt : T.Optimal)
    (pos : T.Positive) (ne : e ≠ j) (t : T.StrictlyBetween e x) : False := by
  obtain ⟨best,allpos⟩ := s.subdivide opt pos
  have dd : (T.insertPoint j x).N.dst (some e) = some (T.N.dst e) :=
    (T.part_dst j x e).trans (ite_eq_right ne)
  have t' : (T.insertPoint j x).StrictlyBetween (some e) x := by
    refine ⟨t.left,?_,?_⟩
    · rw [dd]; exact t.right
    · rw [piece,ite_eq_right ne,dd]; exact t.total
  exact t'.no_vertex best allpos none rfl

end GP.Network
end

/-!
## Local replacement of two incident edges

For an arbitrary network in an arbitrary marked pseudometric space,
detach any prescribed incident edges and reattach them at a new point
linked to the old vertex. This gives the geometric optimality condition
used to prove the 120-degree law.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

namespace Net
variable {V E : Type} (N : Net V E)

def other (v : V) (e : E) := if N.src e = v then N.dst e else N.src e

lemma other_edge {N : Net V E} {v : V} {e : E} (touch : N.Touch v e) :
    N.Joins e v (N.other v e) := by
  unfold other
  split
  · next h => exact Or.inl ⟨h,rfl⟩
  · next h => exact Or.inr ⟨rfl,touch.resolve_left h⟩

lemma Joins.wt {N : Net V E} {v w : V} {e : E} {d : V → V → ℝ}
    (touch : N.Joins e v w) (l : Laws d) : N.wt d e = d v w := by
  rcases touch with ⟨a,b⟩|⟨a,b⟩
  · rw [Net.wt,a,b]
  · rw [Net.wt,a,b,l.symm]

end Net

namespace Network
variable {Z : Marked} (T : Network Z)

def redirect (v : T.V) (B : Finset T.E) (e : T.E) (x : T.V) : Option T.V :=
  if e ∈ B ∧ x = v then none else some x

abbrev detach (v : T.V) (B : Finset T.E) (z : Z.X) : Network Z where
  V := Option T.V
  E := Option T.E
  N := ⟨fun o => o.elim (some v) (fun e => T.redirect v B e (T.N.src e)),
        fun o => o.elim none (fun e => T.redirect v B e (T.N.dst e))⟩
  conn := by
    intro f h x y
    have link : f (some v) = f none := h none
    have eq (e : T.E) (a : T.V) : f (T.redirect v B e a) = f (some a) := by
      unfold redirect
      split
      · next u => rw [u.2,link]
      · rfl
    have step (e : T.E) : f (some (T.N.src e)) = f (some (T.N.dst e)) :=
      (eq e _).symm.trans ((h (some e)).trans (eq e _))
    have same (w : Option T.V) : f w = f none := by
      cases w with
      | none => rfl
      | some i => exact (T.conn (f ∘ some) step _ v).trans link
    exact (same x).trans (same y).symm
  p := fun w => w.elim z T.p
  m := some ∘ T.m
  marks := T.marks

variable {T} {v : T.V} {B : Finset T.E} {e j : T.E}

lemma untouched (z : Z.X) (v : T.V) (he : e ∉ B) :
    (T.detach v B z).N.wt (T.detach v B z).dist (some e) = T.N.wt T.dist e := by
  change Z.d ((T.redirect v B e (T.N.src e)).elim z T.p)
    ((T.redirect v B e (T.N.dst e)).elim z T.p) = _
  simp [redirect,he,Net.wt,dist]

lemma redirected (l : Laws Z.d) (z : Z.X) (ne : T.N.src e ≠ T.N.dst e)
    (he : e ∈ B) (t : T.N.Touch v e) :
    (T.detach v B z).N.wt (T.detach v B z).dist (some e) =
      Z.d z (T.p (T.N.other v e)) := by
  change Z.d ((T.redirect v B e (T.N.src e)).elim z T.p)
    ((T.redirect v B e (T.N.dst e)).elim z T.p) = _
  rcases t with eq | eq
  · have nd : T.N.dst e ≠ v := ne.symm.trans_eq eq
    simp [redirect,Net.other,he,eq,nd]
  · have ns : T.N.src e ≠ v := ne.trans_eq eq
    simpa [redirect,Net.other,he,eq,ns] using l.symm (T.p (T.N.src e)) z

theorem Optimal.fork (opt : T.Optimal) (l : Laws Z.d) (pos : T.Positive) (z : Z.X)
    (he : T.N.Touch v e) (hj : T.N.Touch v j) (ne : e ≠ j) :
    Z.d (T.p v) (T.p (T.N.other v e)) + Z.d (T.p v) (T.p (T.N.other v j)) ≤
    Z.d (T.p v) z + Z.d z (T.p (T.N.other v e)) + Z.d z (T.p (T.N.other v j)) := by
  let B : Finset T.E := {e,j}
  let g (i : T.E) :=
    (T.detach v B z).N.wt (T.detach v B z).dist (some i)
  have h := opt (T.detach v B z)
  have ds : T.length ≤ Z.d (T.p v) z + ∑ i, g i :=
    h.trans (Fintype.sum_option _).le
  have rest : ∑ a ∈ Bᶜ, g a = ∑ a ∈ Bᶜ, T.N.wt T.dist a :=
    sum_congr rfl (fun _ ha => untouched z v (mem_compl.mp ha))
  have ea : g e = Z.d z (T.p (T.N.other v e)) :=
    redirected l z ((opt.tree pos v).no_loop _) (show e ∈ B by simp [B]) he
  have ja : g j = Z.d z (T.p (T.N.other v j)) :=
    redirected l z ((opt.tree pos v).no_loop _) (show j ∈ B by simp [B]) hj
  rw [length,Net.cost,← sum_add_sum_compl B (T.N.wt T.dist),
    ← sum_add_sum_compl B g,rest] at ds
  unfold B at ds
  have fw (i : T.E) (hi : T.N.Touch v i) :
      T.N.wt T.dist i = Z.d (T.p v) (T.p (T.N.other v i)) :=
    (Net.other_edge hi).wt (l.pull T.p)
  rw [sum_pair ne,sum_pair ne,ea,ja,fw e he,fw j hj] at ds
  linarith only [ds]

end Network
end GP
end

/-!
## Angular inequalities from minimality

Instead of differentiating at a zero-length added edge, we bound the
two moving lengths by explicit quadratic polynomials. Even the local
replacement inequality in a small Euclidean chart is sufficient.
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

def heading (x : Plane) := ‖x‖⁻¹ • x

lemma heading_norm {x : Plane} (nx : x ≠ 0) : ‖heading x‖ = 1 := by
  rw [heading, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr nx)]

lemma heading_slope (x v : Plane) : inner ℝ (heading x) v = slope x v := by
  rw [heading,real_inner_smul_left,slope]
  exact (div_eq_inv_mul _ _).symm

end GP
end

/-!
## Every unmarked vertex of a reduced planar minimum is a 120° junction

This step uses only the Gram matrix of the outgoing directions.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

variable {x y z w : Plane}

/-- Three separated unit vectors necessarily make all three angles
exactly 120 degrees, and their sum vanishes. -/
theorem three_directions (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nz : ‖z‖ = 1)
    (xy : inner ℝ x y ≤ -(1/2)) (xz : inner ℝ x z ≤ -(1/2))
    (yz : inner ℝ y z ≤ -(1/2)) :
    x + y + z = 0 ∧ inner ℝ x y = -(1/2) ∧ inner ℝ x z = -(1/2) ∧
      inner ℝ y z = -(1/2) := by
  have eq : ‖x + y + z‖ ^ 2 =
      3 + 2 * (inner ℝ x y + inner ℝ x z + inner ℝ y z) := by
    rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,nx,ny,nz]
    ring
  have nn := sq_nonneg ‖x + y + z‖
  have ze : ‖x + y + z‖ ^ 2 = 0 := by linarith
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp ze),by linarith,by linarith,by linarith⟩

theorem no_four_directions (nx : ‖x‖ = 1) (ny : ‖y‖ = 1) (nz : ‖z‖ = 1)
    (xy : inner ℝ x y ≤ -(1/2)) (xz : inner ℝ x z ≤ -(1/2))
    (yz : inner ℝ y z ≤ -(1/2)) (xw : inner ℝ x w ≤ -(1/2))
    (yw : inner ℝ y w ≤ -(1/2)) (zw : inner ℝ z w ≤ -(1/2)) : False := by
  have h := congrArg (fun a => inner ℝ a w) (three_directions nx ny nz xy xz yz).1
  simp only [inner_add_left, inner_zero_left] at h
  linarith

namespace Net
variable {V E : Type} [Fintype E] {N : Net V E} {v : V} {e : E}

def around (N : Net V E) (v : V) := univ.filter (N.Touch v)

@[simp] lemma mem_around : e ∈ N.around v ↔ N.Touch v e := by simp [around]

lemma around_count (nl : ∀ e, N.src e ≠ N.dst e) (v : V) :
    (N.around v).card = N.deg v := by
  have eq (e : E) : N.incidence v e = if N.Touch v e then 1 else 0 := by
    by_cases s : N.src e = v
    · have d : N.dst e ≠ v := (nl e).symm.trans_eq s
      simp [incidence, Touch, s, d]
    · by_cases d : N.dst e = v <;> simp [incidence,Touch,s,d]
  rw [deg]
  simp only [eq,sum_boole,Nat.cast_id,around]

end Net

end GP
end

/-!
## Stability of straight edges under arbitrary nearby endpoint motions
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Filter Topology
variable [Fintype I] {p : I → Plane} {x y z : D.X}
variable {α : Type} {l : Filter α} {q : α → I → Plane} {f g : α → D.X}

lemma Conn.tends (h : D.Conn) (pq : Tendsto q l (𝓝 p))
    (xf : Tendsto f l (𝓝 x)) (yg : Tendsto g l (𝓝 y)) :
    Tendsto (fun i => D.intrinsic (q i) (f i) (g i)) l (𝓝 (D.intrinsic p x y)) :=
  by
    have v := (h.cont.tendsto (p,x,y)).comp (pq.prodMk_nhds (xf.prodMk_nhds yg))
    exact v

def FixedEnds (x : D.X) (f : α → D.X) := ∀ i, x = D.mark i → ∀ a, f a = x

lemma Clear.strict (e : D.Clear p x y) (s : D.Placed p)
    (i : D.V) (a : x ≠ D.mark i) (b : y ≠ D.mark i) :
    D.intrinsic p x y < D.intrinsic p x (D.mark i) + D.intrinsic p (D.mark i) y := by
  have h := s.disk.conn.laws p
  apply lt_of_le_of_ne (h.tri _ _ _)
  intro eq
  exact e _ ⟨eq.symm,lt_of_le_of_ne (h.nn _ _) (fun z => a (s.separated z.symm)),
    lt_of_le_of_ne (h.nn _ _) (fun z => b (s.separated z.symm).symm)⟩ ⟨i.val,rfl⟩

theorem Clear.stable (e : D.Clear p x y) (s : D.Placed p)
    (pq : Tendsto q l (𝓝 p)) (xf : Tendsto f l (𝓝 x)) (yg : Tendsto g l (𝓝 y))
    (fx : FixedEnds x f) (fy : FixedEnds y g) :
    ∀ᶠ a in l, D.Clear (q a) (f a) (g a) := by
  have h : D.Conn := s.disk.conn
  have marks : ∀ᶠ a in l, ∀ i, ¬ D.OpenSeg (q a) (f a) (g a) (D.mark i) := by
    rw [eventually_all]
    intro i
    by_cases b : x = D.mark i
    · exact Eventually.of_forall fun a r => r.2.1.ne' (by rw [fx i b a,b,(h.laws _).refl])
    by_cases c : y = D.mark i
    · exact Eventually.of_forall fun a r => r.2.2.ne' (by rw [fy i c a,c,(h.laws _).refl])
    have u := tendsto_const_nhds (x := D.mark i) (f := l)
    filter_upwards [(h.tends pq xf yg).eventually_lt
      ((h.tends pq xf u).add (h.tends pq u yg)) (e.strict s i b c)] with a ha
    exact fun r => ha.ne' r.1
  filter_upwards [marks] with a ha w hw hco
  obtain ⟨i,rfl⟩ := At.corner s.disk hco
  exact ha i hw

theorem Clear.small (e : D.Clear p x y) (s : D.Placed p) (no : ¬Corner x.val) :
    ∃ δ > 0, ∀ u, D.intrinsic p x u < δ → D.Direct p u y := by
  apply s.ball
  filter_upwards [e.stable s (q := fun _ => p) tendsto_const_nhds
    (f := id) (l := 𝓝 x) tendsto_id (g := fun _ => y) tendsto_const_nhds
    (fun i eq => False.elim (no ⟨i.val,by rw [eq]⟩)) (fun _ _ _ => rfl)]
    with a ha using ha.direct s

lemma aligned {a b c : Plane} (h : euclid a b + euclid b c = euclid a c) :
    euclid a c • (b - a) = euclid a b • (c - a) := by
  have e : ‖(c-b)+(b-a)‖ = ‖c-b‖ + ‖b-a‖ := by
    rw [sub_add_sub_cancel,add_comm]
    exact h.symm
  rw [norm_add_eq_iff_real] at e
  rw [← h,add_smul,show c-a = (c-b)+(b-a) from by abel,smul_add]
  exact (add_comm _ _).trans (congrArg (· + _) e.symm)

lemma Direct.project (m : D.Direct p x y) (h : D.Conn) (u : z ∈ D.interval p x y) :
    D.intrinsic p x y • (D.proj p z - D.proj p x) =
    D.intrinsic p x z • (D.proj p y - D.proj p x) := by
  obtain ⟨a,_,b⟩ := m.parts h u
  rw [show D.intrinsic p x y = _ from m,show D.intrinsic p x z = _ from a]
  exact aligned b

lemma Direct.station (m : D.Direct p x y) (h : D.Conn) (u : z ∈ D.interval p x y)
    (pos : 0 < D.intrinsic p x y) :
    D.proj p z - D.proj p x =
    D.intrinsic p x z • heading (D.proj p y - D.proj p x) := by
  apply (smul_right_inj pos.ne').mp
  rw [m.project h u,smul_comm (D.intrinsic p x y),heading,← mul_smul (D.intrinsic p x y),
    show D.intrinsic p x y = ‖_‖ from m,mul_inv_cancel₀ (show ‖D.proj p y - D.proj p x‖ ≠ 0 from (pos.trans_eq m).ne'),one_smul]

end GP.Poly
end

/-!
## Intrinsic two-ray test at an unmarked point, including boundary points
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Filter Topology

lemma along_slope {a b : Plane} (na : a ≠ 0) (nb : b ≠ 0)
    (v : Plane) {r : ℝ} (pr : 0 < r)
    (test : ∀ t : ℝ, 0 < t → t < r →
      ‖a‖ + ‖b‖ ≤ ‖t • v‖ + ‖a-t • v‖ + ‖b-t • v‖) :
    inner ℝ (heading a + heading b) v ≤ ‖v‖ := by
  rw [inner_add_left,heading_slope,heading_slope]
  by_contra! strict
  let K := ‖v‖^2 / (2*‖a‖) + ‖v‖^2 / (2*‖b‖)
  have hc : Continuous (fun t : ℝ => ‖v‖ + t * K) := by fun_prop
  have small : ∀ᶠ t : ℝ in 𝓝 0, ‖v‖ + t * K < slope a v + slope b v :=
    (hc.tendsto 0).eventually_lt_const (by simpa using strict)
  have lt : ∀ᶠ t : ℝ in 𝓝 0, t < r := gt_mem_nhds pr
  obtain ⟨t,ht,h,sm⟩ := along_zero (lt.and small) (1:ℝ)
  rw [smul_eq_mul,mul_one] at sm h
  have u := test t ht h
  rw [norm_smul,Real.norm_of_nonneg ht.le] at u
  have ub (x : Plane) (ne : x ≠ 0) :
      ‖x - t • v‖ ≤ ‖x‖ - t * slope x v + t^2 * (‖v‖^2/(2*‖x‖)) := by
    simpa only [smul_neg,← sub_eq_add_neg,map_neg,mul_neg,norm_neg]
      using length_upper x (-v) ne t
  have diff := mul_lt_mul_of_pos_left sm ht
  unfold K at diff
  linarith only [diff,u,ub a na,ub b nb]

variable [Fintype I] {p : I → Plane} {x y z : D.X}

lemma Placed.mid_rays (s : D.Placed p) (no : ¬ Corner x.val)
    (py : 0 < D.intrinsic p x y) (pz : 0 < D.intrinsic p x z)
    (cy : D.Clear p x y) (cz : D.Clear p x z) :
    ∃ r > 0, ∀ t : ℝ, 0 < t → t < r → ∃ w : D.X,
      D.Direct p x w ∧ D.Direct p w y ∧ D.Direct p w z ∧
      D.proj p w - D.proj p x = t •
        (heading (D.proj p y - D.proj p x) + heading (D.proj p z - D.proj p x)) := by
  obtain ⟨a,pa,ua⟩ := cy.small s no
  obtain ⟨b,pb,ub⟩ := cz.small s no
  obtain ⟨c,pc,iso⟩ := s.local_dist x no
  let r := min (min a b) (min c (min (D.intrinsic p x y) (D.intrinsic p x z)))
  have pr : 0 < r := lt_min (lt_min pa pb) (lt_min pc (lt_min py pz))
  refine ⟨r/4,by positivity,?_⟩
  intro t pt lt
  have small : 4*t < r := by linarith
  unfold r at small
  simp only [lt_min_iff] at small
  rcases small with ⟨⟨lt1,lt2⟩,lt3,lt4,lt5⟩
  have h : D.Conn := s.disk.conn
  have l := h.laws p
  obtain ⟨u,xu,uy⟩ := h.slice (p := p) (u := x) (v := y) (t := 2*t) (by positivity) (by linarith)
  obtain ⟨v,xv,vz⟩ := h.slice (p := p) (u := x) (v := z) (t := 2*t) (by positivity) (by linarith)
  have u1 := (cy.direct s).station h (z := u) (by
    change _ + _ = D.intrinsic p x y
    rw [xu,uy,add_sub_cancel]) py
  have v1 := (cz.direct s).station h (z := v) (by
    change _ + _ = D.intrinsic p x z
    rw [xv,vz,add_sub_cancel]) pz
  rw [xu] at u1
  rw [xv] at v1
  have nn := l.nn u v
  obtain ⟨w,uw,wv⟩ := h.slice (div_nonneg nn (show (0:ℝ) ≤ 2 from by norm_num)) (half_le_self nn)
  have xw : D.intrinsic p x w ≤ 4*t := by
    linarith only [xu,xv,uw,l.tri x u w,l.tri u x v,l.symm u x]
  have su : D.intrinsic p x u < c := by linarith
  have sv : D.intrinsic p x v < c := by linarith
  have sw := xw.trans_lt lt3
  refine ⟨w,iso _ _ ((l.refl _).trans_lt pc) sw, ua w (xw.trans_lt lt1), ub w (xw.trans_lt lt2),?_⟩
  have mid : D.proj p u + D.proj p v = D.proj p w + D.proj p w := by
    rcases nn.eq_or_lt with zero|pos
    · rw [← s.separated (uw.trans (by rw [← zero,zero_div])),← s.separated zero.symm]
    · exact equal_halves (half_pos pos) ((iso _ _ su sw).symm.trans uw)
        ((iso _ _ sw sv).symm.trans (wv.trans (by ring)))
        ((iso _ _ su sv).symm.trans (by ring))
  apply (smul_right_inj (show (2:ℝ) ≠ 0 by norm_num)).mp
  rw [smul_sub,two_smul,← mid,two_smul,← mul_smul,smul_add,← u1,← v1]
  abel

theorem Placed.two_rays (s : D.Placed p) (no : ¬ Corner x.val)
    (py : 0 < D.intrinsic p x y) (pz : 0 < D.intrinsic p x z)
    (cy : D.Clear p x y) (cz : D.Clear p x z)
    (cost : ∀ w, D.intrinsic p x y + D.intrinsic p x z ≤
       D.intrinsic p x w + D.intrinsic p w y + D.intrinsic p w z) :
    inner ℝ (heading (D.proj p y - D.proj p x)) (heading (D.proj p z - D.proj p x)) ≤ -(1/2) := by
  let a := D.proj p y - D.proj p x
  let b := D.proj p z - D.proj p x
  have na : a ≠ 0 := norm_pos_iff.mp (py.trans_eq (cy.direct s))
  have nb : b ≠ 0 := norm_pos_iff.mp (pz.trans_eq (cz.direct s))
  obtain ⟨r,pr,h⟩ := s.mid_rays no py pz cy cz
  suffices inner ℝ (heading a + heading b) (heading a + heading b) ≤ ‖heading a + heading b‖ by
    rw [real_inner_self_eq_norm_sq] at this
    have l : ‖heading a + heading b‖^2 ≤ 1 := by nlinarith
    rw [norm_add_sq_real, heading_norm na,heading_norm nb] at l
    change inner ℝ (heading a) (heading b) ≤ _
    linarith
  apply along_slope na nb _ pr
  intro t pt lt
  obtain ⟨w,dw,dy,dz,m⟩ := h t pt lt
  unfold a b
  rw [← m,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
  have f := cost w
  have u := cy.direct s
  have v := cz.direct s
  unfold Direct at u v dw dy dz
  rw [u,v,dw,dy,dz] at f
  exact f

end GP.Poly
end

/-!
## Support lines and free displacement of an unmarked junction
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Filter Topology
variable [Fintype I] {p q : I → Plane} {x : D.X} {A : Network (D.obj p)} {v : A.V}

def Interior (D : Poly I) (p : I → Plane) (x : D.X) :=
  ∀ d : Plane, (∀ y : D.X, D.Hop x.val y.val →
    0 ≤ det d (D.proj p y - D.proj p x)) → d = 0

lemma Placed.positive_side (s : D.Placed p) (f : (a,b,c) ∈ D.T)
    (m : x.val ∈ simplex {a,b,c}) (pa : 0 < x.val a) (pc : 0 < x.val c)
    {z : Plane} (safe : Safe p x.val q z) :
    0 < area2 (q a) (q b) z ∧ 0 < area2 (q b) (q c) z := by
  obtain ⟨ab,bc,ca⟩ := s.disk.distinct f
  obtain ⟨h,_,k⟩ := weights p ab bc ca m
  exact ⟨safe _ _ (k.symm ▸ mul_pos pc (s.pos f)), safe _ _ (h.symm ▸ mul_pos pa (s.pos f))⟩

lemma Placed.side_in (s : D.Placed p) (ac : a ≠ c)
    (ua : 0 < x.val a) (uc : 0 < x.val c)
    (ins : D.Interior p x) (z : Plane) (safe : Safe p x.val q z)
    (arg : 0 ≤ area2 (q c) (q a) z) :
    ∃ b, (a,b,c) ∈ D.T ∧ x.val ∈ simplex {a,b,c} := by
  have pick (y : D.X) (hop : D.Hop x.val y.val)
      (cond : 0 < area2 (p c) (p a) (D.proj p y)) :
      ∃ b, (a,b,c) ∈ D.T ∧ x.val ∈ simplex {a,b,c} := by
    obtain ⟨b,h|h,m,n⟩ := s.incident hop ac ua uc
    · exact ⟨_,h,m⟩
    · rw [swap_set] at n
      have opp := ((tri_iff (s.pos h)).mp (s.triangle h n)).2.2
      rw [area_reverse] at opp
      exact (cond.not_ge (neg_nonneg.mp opp)).elim
  have self := (Extends.refl x.val).hop x.property x.property
  rcases lt_trichotomy 0 (area2 (p c) (p a) (D.proj p x)) with good|eq|bad
  · exact pick x self good
  · obtain ⟨b,f,_,_⟩ := s.incident self ac ua uc
    have ne : p c ≠ p a := by
      intro ee
      rcases f with f|f
      · have e := s.pos f
        rw [ee,area2,sub_self,det_zero_right] at e
        exact e.false
      · have e := s.pos f
        rw [ee,area2,sub_self,det_zero_right] at e
        exact e.false
    have miss : ¬∀ y : D.X, D.Hop x.val y.val →
        0 ≤ det (p c - p a) (D.proj p y - D.proj p x) := fun h => ne (sub_eq_zero.mp (ins _ h))
    push Not at miss
    obtain ⟨y,hy,neg⟩ := miss
    apply pick _ hy
    rw [← area_diff,area_reverse (p c),area_reverse (p c),← eq] at neg
    linarith
  · have opp := safe a c (by rw [area_reverse];exact neg_pos.mpr bad)
    rw [area_reverse] at opp
    exact (arg.not_gt (neg_pos.mp opp)).elim

theorem Placed.free_move (s : D.Placed p) (ins : D.Interior p x) (no : ¬Corner x.val)
    (hq : D.Positive q) (z : Plane) (safe : Safe p x.val q z) :
    ∃ y : D.X, D.Hop x.val y.val ∧ D.proj q y = z := by
  obtain ⟨a,c,ac,ua,uc⟩ := two_weights (s.disk.support x.property) no
  have good {i j} (ij : i ≠ j) (ui : 0 < x.val i) (uj : 0 < x.val j)
      (sig : 0 ≤ area2 (q j) (q i) z) :
      ∃ y : D.X, D.Hop x.val y.val ∧ D.proj q y = z := by
    obtain ⟨b,f,m⟩ := s.side_in ij ui uj ins z safe sig
    obtain ⟨l,r⟩ := s.positive_side f m ui uj safe
    obtain ⟨v,hv,w⟩ := lift_tri ((tri_iff (hq f)).mpr ⟨l.le,r.le,sig⟩)
    exact ⟨⟨_,at_simplex (cellT f) hv⟩,⟨_,cellT f,m,hv⟩,w⟩
  rcases le_total 0 (area2 (q c) (q a) z) with l|r
  · exact good ac ua uc l
  · exact good ac.symm uc ua (by rw [area_reverse];exact neg_nonneg.mpr r)

lemma pos_near (h : D.Positive p) : ∀ᶠ q in 𝓝 p, D.Positive q := by
  suffices ∀ᶠ q in 𝓝 p, ∀ f : D.T, 0 < area2 (q f.val.1) (q f.val.2.1) (q f.val.2.2) from
    this.mono (fun q m _ _ _ l => m ⟨_,l⟩)
  apply Filter.eventually_all.mpr
  intro f
  have cc : Continuous (fun q : I → Plane => area2 (q f.val.1) (q f.val.2.1) (q f.val.2.2)) := by
    simp only [area2,det,PiLp.sub_apply]
    fun_prop
  exact (cc.tendsto p).eventually_const_lt (h f.property)

theorem Placed.move (s : D.Placed p) (ins : D.Interior p x) (no : ¬Corner x.val)
    {α : Type} {l : Filter α} {q : α → I → Plane} {z : α → Plane}
    (pq : Tendsto q l (𝓝 p)) (xz : Tendsto z l (𝓝 (D.proj p x))) :
    ∃ f : α → D.X, Tendsto f l (𝓝 x) ∧ ∀ᶠ i in l, D.proj (q i) (f i) = z i := by
  let W := fun (i : α) (y : D.X) => D.Hop x.val y.val ∧ D.proj (q i) y = z i
  let f : α → D.X := fun i => if ex : ∃ y, W i y then ex.choose else x
  have valid : ∀ᶠ i in l, W i (f i) := by
    filter_upwards [pq.eventually (pos_near s.pos),
      (pq.prodMk_nhds xz).eventually (safe_near p x.val)] with i a b
    have h : ∃ y, W i y := s.free_move ins no a (z i) b
    rw [show f i = h.choose from dite_eq_left h]
    exact h.choose_spec
  refine ⟨f,?_,valid.mono fun _ k => k.2⟩
  apply tendsto_def.mpr
  intro U m
  obtain ⟨δ,pos,small⟩ := s.ball x (P := fun v => v ∈ U) m
  have near : ∀ᶠ i in l, euclid (D.proj p x) (z i) < δ/2 :=
    ((xz.sub_const (D.proj p x)).norm).eventually_lt_const (by simpa using half_pos pos)
  filter_upwards [valid,near,pq.eventually (Sheet.uniform_shift D.cont_proj p (half_pos pos))]
    with i hi a b
  apply small
  have e : D.Direct p x (f i) := s.disk.conn.connected.same_cell _ (shared.mpr hi.1)
  unfold Direct at e
  have shift := b (f i)
  rw [hi.2] at shift
  exact e.trans_lt ((euclid_laws.tri _ (z i) _).trans_lt (by linarith only [a,shift]))

end GP.Poly
end

/-!
## The edge graph and its propagation through ordinary triangles
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

namespace Disk
variable (g : D.Disk)
include g

variable [Fintype I] {p : I → Plane}

lemma length_eq (p : I → Plane) {i j : D.V} (a : s(i.val,j.val) ∈ D.E) :
    (D.obj p).dist i j = ‖p j - p i‖ := by
  have h : D.Hop (D.mark i).val (D.mark j).val :=
    ⟨_,cellE a,by simp,by simp⟩
  have e : D.Direct p (D.mark i) (D.mark j) := g.conn.connected.same_cell _ (shared.mpr h)
  unfold Direct at e
  rw [proj_mark,proj_mark] at e
  exact e

end Disk

end GP.Poly
end
/-!
## The equilateral estimate on the disk, without subdivision choices
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh
variable [Fintype I] {p : I → Plane} {d r : ℝ} {u v w : Wt I}
  {A : Network (D.obj p)}

lemma Hinge.both (h : Hinge L R a b) (l : L.At u) (r : R.At u) :
    u ∈ simplex {a,b} :=
  simplex_inter (h.l.disk.support l) (h.r.disk.support r) _ fun i x y => by simpa using h.meet i x y

def Regular (D : Poly I) (p : I → Plane) (d : ℝ) :=
  ∀ ⦃a b⦄, s(a,b) ∈ D.E → ‖p b - p a‖ = d

lemma in_cell (g : D.Disk) (f : (a,b,c) ∈ D.T) (m : u ∈ simplex {a,b,c}) :
    InCell p a b c u (dev p u) := by
  obtain ⟨i,j,k⟩ := g.distinct f
  exact ⟨weight_sum i j k m,dev_three p i j k m,fun t l n o => m.2.2 t (by simp [l,n,o])⟩

def toll (d : ℝ) (u v : Wt I) := h * d * ∑ i, max (v i - u i) 0

lemma Regular.step (m : D.Regular p d) (s : D.Placed p) (hd : 0 < d) (e : D.Hop u v) :
    toll d u v ≤ euclid (dev p u) (dev p v) := by
  obtain ⟨a,b,c,f,l,r⟩ := s.face e
  obtain ⟨ab,bc,ca,_⟩ := s.disk.edges f
  have tri : Equilateral (p a) (p b) (p c) d :=
    ⟨m ab,(norm_sub_rev _ _).trans (m ca),(norm_sub_rev _ _).trans (m bc)⟩
  have w : Step p (dev p) id d u v a b c := ⟨tri,in_cell s.disk f l,in_cell s.disk f r⟩
  exact w.bound (src := fun _ : Unit => u) (dst := fun _ => v) (e := ()) hd

theorem Regular.intrinsic (m : D.Regular p d) (s : D.Placed p) (hd : 0 < d)
    (x y : D.X) : toll d x.val y.val ≤ D.intrinsic p x y := by
  rw [← cost_proj]
  apply s.disk.conn.maximal _ _ (fun _ _ e => m.step s hd e) x.property y.property
  · intro u _
    simp [toll]
  · intro u v w _ _ _
    unfold toll
    rw [← mul_add,← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (mul_pos h_pos hd).le
    apply sum_le_sum
    intro i _
    exact max_le (by linarith only [le_max_left (v i - u i) 0, le_max_left (w i-v i) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))

end GP.Poly
end

/-!
## Nonleaf marks reduce to smaller problems

At a terminal with at least two incident edges, a tree admits two
vertex maps that collapse opposite sides onto that terminal. Instead
of reasoning about connectivity of induced graphs we keep the original
network, giving one side zero-length edges. The two costs add exactly.
If the tree was a positive-length minimum, both new terminal sets are
strictly smaller.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

namespace Net

structure Branch {V E : Type} (N : Net V E) (v : V) where
  l : V → V
  r : V → V
  left : l v = v
  right : r v = v
  cover : ∀ x, l x = x ∨ r x = x
  both : ∀ e, (l (N.src e) = N.src e ∧ l (N.dst e) = N.dst e ∧
                r (N.src e) = r (N.dst e)) ∨
               (r (N.src e) = N.src e ∧ r (N.dst e) = N.dst e ∧
                l (N.src e) = l (N.dst e))
  keepL : ∃ e, l (N.src e) = N.src e ∧ l (N.dst e) = N.dst e
  keepR : ∃ e, r (N.src e) = N.src e ∧ r (N.dst e) = N.dst e

variable {V E : Type} {N : Net V E} {v : V}

lemma IsTree.branch [Fintype V] [Fintype E] (tree : N.IsTree) (large : 2 ≤ N.deg v) :
    Nonempty (N.Branch v) := by
  rw [← around_count tree.no_loop] at large
  obtain ⟨e,he,j,hj,ne⟩ := one_lt_card.mp large
  rw [mem_around] at he hj
  let u : Option E → ℝ := fun a => if a = some e then 1 else 0
  obtain ⟨g,hg⟩ := (tree.pinned_bijective ℝ v).2 u
  have gv : g v = 0 := congrFun hg none
  have ge : g (N.dst e) - g (N.src e) = 1 := by simpa [u] using congrFun hg (some e)
  have other (k : E) (n : k ≠ e) : g (N.dst k) = g (N.src k) :=
    sub_eq_zero.mp (by simpa [u,n] using congrFun hg (some k))
  let l (x : V) := if g x = 0 then v else x
  let r (x : V) := if g x = 0 then x else v
  have l0 : l v = v := by simp [l]
  have r0 : r v = v := by simp [r]
  have separate : l (N.src e) = N.src e ∧ l (N.dst e) = N.dst e ∧
      r (N.src e) = r (N.dst e) := by
    rcases he with s|s
    · rw [s,gv] at ge
      have out : g (N.dst e) ≠ 0 := by linarith
      simp [s,l,r,out]
    · rw [s,gv] at ge
      have out : g (N.src e) ≠ 0 := by linarith
      simp [s,l,r,out]
  refine ⟨⟨l,r,l0,r0,?_,?_,⟨e,separate.1,separate.2.1⟩,?_⟩⟩
  · intro x
    by_cases h : g x = 0 <;> simp [l,r,h]
  · intro k
    by_cases eq : k = e
    · rw [eq]; exact Or.inl separate
    have same := other k eq
    by_cases h : g (N.src k) = 0
    · right; simp [l,r,same,h]
    · left; simp [l,r,same,h]
  · have same := other j ne.symm
    have base : g (N.src j) = 0 := by
      rcases hj with hs|hd
      · rw [hs,gv]
      · rw [← same,hd,gv]
    exact ⟨j,by simp [r,base],by simp [r,same,base]⟩

def movedCost [Fintype E] (N : Net V E) (d : V → V → ℝ) (m : V → V) :=
  N.cost (fun x y => d (m x) (m y))

variable [Fintype E]

theorem Branch.sum (b : N.Branch v) {d : V → V → ℝ} (law : Laws d) :
    N.movedCost d b.l + N.movedCost d b.r = N.cost d := by
  unfold movedCost cost
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  unfold wt
  rcases b.both e with ⟨x,y,z⟩|⟨x,y,z⟩ <;> simp only [x,y,z,law.refl,zero_add,add_zero]

lemma movedCost_pos {d : V → V → ℝ} (law : Laws d) (pos : ∀ e, 0 < N.wt d e)
    {m : V → V} (some : ∃ e, m (N.src e) = N.src e ∧ m (N.dst e) = N.dst e) :
    0 < N.movedCost d m := by
  obtain ⟨e,x,y⟩ := some
  exact lt_of_lt_of_le (show 0 < d (m (N.src e)) (m (N.dst e)) by
    rw [x,y]; exact pos e) (single_le_sum
      (f := N.wt (fun x y => d (m x) (m y))) (fun _ _ => law.nn _ _) (mem_univ e))

end Net

namespace Network

variable {Z : Marked} {T : Network Z} (A : Network Z)

abbrev tags (f : A.V → A.V) := {i : Z.I // f (A.m i) = A.m i}

abbrev group (f : A.V → A.V) : Marked :=
  instanceOf (fun i : A.tags f => Z.point i.val) Z.d

abbrev moved (f : A.V → A.V) : Network (A.group f) :=
  ⟨A.V,A.E,A.N,A.conn,A.p ∘ f,(fun i => A.m i.val),
   funext (fun i => (congrArg A.p i.property).trans (congrFun A.marks _))⟩

lemma Optimal.fewer (opt : T.Optimal) {f : T.V → T.V}
    (short : T.N.movedCost T.dist f < T.length) : (T.group f).n < Z.n := by
  have ne : ∃ i, f (T.m i) ≠ T.m i := by
    by_contra! none
    let U : Network Z := ⟨T.V,T.E,T.N,T.conn,T.p ∘ f,T.m,by
      funext i
      exact (congrArg T.p (none i)).trans (congrFun T.marks _)⟩
    exact short.not_ge (opt U)
  obtain ⟨i,hi⟩ := ne
  exact Fintype.card_subtype_lt (p := fun j => f (T.m j) = T.m j) hi

theorem Optimal.sides (opt : T.Optimal) (l : Laws Z.d) (pos : T.Positive)
    {r : Z.I} (b : T.N.Branch (T.m r)) :
    (T.group b.l).n < Z.n ∧ (T.group b.r).n < Z.n := by
  have cost := b.sum (l.pull T.p)
  have left := Net.movedCost_pos (l.pull T.p) pos b.keepL
  have right := Net.movedCost_pos (l.pull T.p) pos b.keepR
  constructor <;> apply opt.fewer
  · exact lt_of_lt_of_eq (lt_add_of_pos_right _ right) cost
  · exact lt_of_lt_of_eq (lt_add_of_pos_left _ left) cost

end Network
end GP

end
