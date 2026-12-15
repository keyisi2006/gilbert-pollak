module

public import GP.Equality.Rigidity
public import GP.Conclusion

/-!
# The first maximum suffices for both inequalities
-/

@[expose] public section

/-! A positive deficit leaves no room for an omitted ear. No use of the second moment. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Filter Topology
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {A : Network (space D p k)}
    {g : Best A}

namespace Core
variable (H : Core g o c)
include H

set_option maxHeartbeats 850000 in
/-- On the unfinished side a vertex with no positive edge cannot
already have neighbours outside that side, except on the root edge. -/
lemma fill_side (corners : ∀ (i : D.V) (w : Plane), D.Exposed p i w → i ∈ Set.range k)
    {L : Poly I} {a b : I} (G : L.Grows a b) (sub : L ≤ D) (root : s(a,b) ∈ H.positive)
    (closed : ∀ x ∈ L.V, (∀ y, s(x,y) ∈ L.E → s(x,y) ∉ H.positive) →
      ∀ y, s(x,y) ∈ D.E → s(x,y) ∈ L.E) : L.E ⊆ H.positive := by
  induction G with
  | edge => exact singleton_subset_iff.mpr root
  | @ear L a b i j z G f n fresh ih =>
    have old : L ≤ D := le_sup_left.trans sub
    obtain ⟨mi,mj,_⟩ := G.disk.verts f.1
    have jz : s(j,z) ∈ D.E := sub.2.1 (mem_union_right _ (by simp))
    have iz : s(i,z) ∈ D.E := sub.2.1 (mem_union_right _ (by simp))
    have equiv : s(j,z) ∈ H.positive ↔ s(i,z) ∈ H.positive :=
      ⟨fun e => H.close_ear old G root mj mi fresh e iz,
       fun e => H.close_ear old G root mi mj fresh e jz⟩
    have yes : s(j,z) ∈ H.positive := by
      by_contra no
      have ni := mt equiv.mpr no
      have zi : z ≠ i := fun eq => fresh (eq.symm ▸ mi)
      have zj : z ≠ j := fun eq => fresh (eq.symm ▸ mj)
      have only (y) (e : s(z,y) ∈ (L ⊔ tri i j z).E) : y = i ∨ y = j := by
        rw [ear_E f.1,mem_insert,mem_insert] at e
        rcases e with h|h|h
        · rcases Sym2.eq_iff.mp h with r|r
          · exact (zj r.1).elim
          exact Or.inr r.2
        · rcases Sym2.eq_iff.mp h with r|r
          · exact Or.inl r.2
          exact (zi r.1).elim
        exact (fresh (G.disk.verts h).1).elim
      have zm : z ∈ (L ⊔ tri i j z).V := mem_union_right _ (by simp)
      have none (y) (e : s(z,y) ∈ (L ⊔ tri i j z).E) : s(z,y) ∉ H.positive := by
        rw [Sym2.eq_swap]
        rcases only y e with rfl|rfl
        · exact ni
        exact no
      have all := closed z zm none
      have ex : D.Exposed p ⟨z,sub.1 zm⟩ (p i - p j) := by
        have area : 0 < area2 (p z) (p i) (p j) := g.pos (sub.2.2 (mem_union_right _ (by simp)))
        intro y e
        rcases only _ (all _ e) with rfl|rfl <;>
          simp only [area2,det,PiLp.sub_apply] at area ⊢ <;> linarith only [area]
      obtain ⟨l,hl⟩ := corners _ _ ex
      obtain ⟨U,_,d,u⟩ := H.subdisk
      have zl : (k l).val = z := congrArg Subtype.val hl
      have mem : z ∈ U.V := zl ▸ H.leaves d u l
      obtain ⟨y,e⟩ := d.incident mem
      have m := (show s(z,y) ∈ H.positive from u ▸ e)
      exact none y (all _ (H.mesh m)) m
    have both := equiv.mp yes
    have ij := H.detects (old.2.1 f.1) fun hx =>
      (H.fixed (old.2.1 f.1) hx both).trans (H.fixed (old.2.1 f.1) hx yes).symm
    have prev : L.E ⊆ H.positive := by
      apply ih old root
      intro x mx none y h
      have avoid : x ≠ z := fun eq => fresh (eq ▸ mx)
      have avoidi : x ≠ i := by rintro rfl;exact none j f.1 ij
      have avoidj : x ≠ j := by
        rintro rfl
        exact none i (by rw [Sym2.eq_swap];exact f.1) (by rw [Sym2.eq_swap];exact ij)
      have take (u) (m : s(x,u) ∈ (L ⊔ tri i j z).E) : s(x,u) ∈ L.E := by
        rw [ear_E f.1,mem_insert,mem_insert,Sym2.eq_iff,Sym2.eq_iff] at m
        grind
      exact take y (closed _ (mem_union_left _ mx) (fun u m => none u (take u m)) _ h)
    rw [ear_E f.1]
    exact insert_subset yes (insert_subset (by rw [Sym2.eq_swap];exact both) prev)

theorem fill (corners : ∀ (i : D.V) (w : Plane), D.Exposed p i w → i ∈ Set.range k) :
    D.E ⊆ H.positive := by
  obtain ⟨a,b,ab⟩ := H.anchor
  obtain ⟨L,R,h,total⟩ := g.disk.cut (H.mesh ab)
  have side {U V : Poly I} {a b : I} (h : Hinge U V a b) (all : D = U ⊔ V)
      (m : s(a,b) ∈ H.positive) : U.E ⊆ H.positive := by
    apply H.fill_side corners h.l (all ▸ le_sup_left) m
    intro x mx no y e
    rw [congrArg Poly.E all,sup_E] at e
    rcases mem_union.mp e with p|p
    · exact p
    rcases h.meet _ mx (h.r.disk.verts p).1 with rfl|rfl
    · exact (no _ h.l.free.1 m).elim
    exact (no a (by rw [Sym2.eq_swap];exact h.l.free.1) (by rw [Sym2.eq_swap];exact m)).elim
  have l := side h total ab
  have r := side h.symm (total.trans (sup_comm _ _)) (by rw [Sym2.eq_swap];exact ab)
  rw [congrArg Poly.E total,sup_E]
  exact union_subset l r

end Core
end GP.Chroma.Equality
end

/-! The positive-edge proof of the colored inequality. Only the deficit component of a maximum is used. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Filter Topology
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {A : Network (space D p k)}
    {g : Best A}

variable {B R : ℝ}

/-- No trial of positive budget is needed. In particular we never
normalize or rescale the perturbed disk. -/
lemma at_deficit (t : Peak D p c k o B R) (sm : Smaller I D.V.card)
    (g : Best A) (h : D.Delaunay p) : LocalMax g o c true 1 := by
  refine ⟨t.sec,h,zero_lt_one,?_⟩
  have nn (q : I → Plane) (i j : D.V) : 0 ≤ (D.obj q).dist i j := (g.disk.conn.laws q).nn _ _
  have tv : Tendsto (vel g o) (𝓝 0) (𝓝 0) := by
    simpa using (vel g o).continuous_of_finiteDimensional.tendsto 0
  have tp : Tendsto (fun x => p + vel g o x) (𝓝 0) (𝓝 p) := by
    simpa using tv.const_add p
  have tw : Tendsto (fun x => draw A + travel g o x) (𝓝 0) (𝓝 (draw A)) := by
    have u : Continuous fun x => draw A + travel g o x :=
      continuous_const.add (travel g o).continuous_of_finiteDimensional
    simpa using u.tendsto 0
  have tr := g.trial tp tw (fun x i => by simp only [Pi.add_apply,drawn_mark,vel_mark t])
  have box : ∀ᶠ x in 𝓝 (0 : Params A), ∀ i ∈ D.V,
      ‖(p + vel g o x) i - (p + vel g o x) (k o)‖ ≤ R := by
    apply eventually_all.mpr
    intro i
    by_cases b : i ∈ D.V
    · have u := ((continuous_apply i).sub (continuous_apply (k o).val)).tendsto p
      exact ((u.comp tp).norm.eventually_lt_const (t.room sm g i b)).mono (fun _ m _ => m.le)
    exact Eventually.of_forall (fun _ m => (b m).elim)

  have lengths := (continuous_fst.tendsto (0 : Params A)).eventually
    (g.dirs.local_length g.red.tree (A.m o))
  filter_upwards [tp.eventually (stable t.sec o (nn p) (ct_dist g.disk)),
    tp.eventually (pos_near g.pos),tr,box,lengths] with x old w b m e
  intro W nonpos hw
  have upper : cost D (p + vel g o x) k ≤ cost D p k + budget A x :=
    b.trans_eq (e.trans (by rw [g.length];rfl))
  have up := upper.trans (add_le_of_nonpos_right nonpos)
  have a : Chroma.score D (p + vel g o x) c k ≤ Chroma.score D p c k :=
    (t.compare w.weak m up).best
  simp only [score,ite_true,one_mul,← hw.eval t.sec o (nn _),← (old W hw).eval t.sec o (nn _)]
  unfold Chroma.score at a
  linarith only [a,upper]

/-- At a counterexample the positive edges cover even the ear tips.
In the equality argument we only use the subdisk conclusion. -/
theorem fill_deficit (t : Peak D p c k o B R) (sm : Smaller I D.V.card)
    (g : Best A) (h : D.Delaunay p) :
    candidates D p c = D.E ∧ ∃ d > 0, D.Regular p d := by
  have H := (at_deficit t sm g h).core
  have all := H.fill (fun _ _ ex => t.exposed sm g ex)
  obtain ⟨d,hd,u⟩ := H.uniform
  exact ⟨Subset.antisymm (t.in_mesh g.toPlaced h) (all.trans H.candidates),
    d,hd,fun _ _ m => u _ (all m)⟩

theorem no_deficit (t : Peak D p c k o B R) (sm : Smaller I D.V.card)
    (few : Fewer (D.obj p) (Fintype.card J)) (pos : D.Positive p) (w : D.Delaunay p) : False := by
  obtain ⟨A,g⟩ := t.best few pos
  obtain ⟨all,d,hd,m⟩ := fill_deficit t sm g w
  exact finish_regular t g all hd m

theorem positive_disk (g : D.Disk) (w : D.Weak p) : Good (D.obj p) :=
  vertex_bound (@no_deficit) g w

end GP.Chroma.Equality
end

/-! Apply the proved colored bound to a full equality case. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Filter Topology
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {A : Network (space D p k)}
    {g : Best A}

/-- Both charges and any positive local comparison slope give
exactly the same conclusion. The supported MST can be chosen once. -/
theorem LocalMax.equilateral {refined : Bool} {a : ℝ} (h : LocalMax g o c refined a) :
    ∃ L ≤ D, L.Disk ∧ (∀ i, (k i).val ∈ L.V) ∧
      ∃ d > 0, L.Regular p d ∧ L.E ⊆ candidates D p c ∧
        ∃ W : TreeList c, IsMST c (D.obj p).dist W ∧
          ∀ e, pair W e ∈ L.E ∧ W.val.wt (D.obj p).dist e = d := by
  have H := h.core
  obtain ⟨W,w,m⟩ := H.supported
  obtain ⟨L,sub,disk,le⟩ := H.subdisk
  obtain ⟨d,pd,r⟩ := H.uniform
  have mst := (exact_iff o (fun j => ⟨k j,H.sec j⟩)
    (fun _ _ => (g.disk.conn.laws p).nn _ _) W).mp w
  refine ⟨L,sub,disk,H.leaves disk le,d,pd,fun i j a => r s(i,j) (le ▸ a),
    fun _ m => H.candidates (le ▸ m),W,mst,?_⟩
  intro e
  exact ⟨le.symm ▸ m e,(g.disk.length_eq p (H.mesh (m e))).trans (r _ (m e))⟩

lemma trial_bound (s : Function.LeftInverse c k) (g : Best A) (o : J) :
    ∀ᶠ x in 𝓝 (0 : Params A),
      price c (D.obj (p + vel g o x)).dist ≤ cost D p k + budget A x := by
  have tv : Tendsto (vel g o) (𝓝 0) (𝓝 0) := by
    simpa using (vel g o).continuous_of_finiteDimensional.tendsto 0
  have tp : Tendsto (fun x => p + vel g o x) (𝓝 0) (𝓝 p) := by
    simpa using tv.const_add p
  have tw : Tendsto (fun x => draw A + travel g o x) (𝓝 0) (𝓝 (draw A)) := by
    have u : Continuous fun x => draw A + travel g o x :=
      continuous_const.add (travel g o).continuous_of_finiteDimensional
    simpa using u.tendsto 0
  have tr := g.trial tp tw (fun x i => by simp only [Pi.add_apply,drawn_mark,at_leaf s])
  have len := (continuous_fst.tendsto (0 : Params A)).eventually
    (g.dirs.local_length g.red.tree (A.m o))
  filter_upwards [tp.eventually (pos_near g.pos),tr,len] with x pos b e
  have w := positive_disk g.disk pos.weak J k ⟨o⟩
  exact (w.price_le (Z := D.obj _) (g.disk.conn.laws _) s o).trans
    (b.trans_eq (e.trans (by rw [g.length];rfl)))

lemma at_equality (s : Function.LeftInverse c k) (g : Best A) (h : D.Delaunay p)
    (eq : price c (D.obj p).dist = cost D p k) (o : J) :
    LocalMax g o c true 1 := by
  have nn (q : I → Plane) (i j : D.V) : 0 ≤ (D.obj q).dist i j := (g.disk.conn.laws q).nn _ _
  have tp : Tendsto (fun x => p + vel g o x) (𝓝 0) (𝓝 p) := by
    have tv : Tendsto (vel g o) (𝓝 0) (𝓝 0) := by
      simpa using (vel g o).continuous_of_finiteDimensional.tendsto 0
    simpa using tv.const_add p
  refine ⟨s,h,zero_lt_one,?_⟩
  filter_upwards [tp.eventually (stable s o (nn p) (ct_dist g.disk)),trial_bound s g o]
    with x old bound
  intro W _ w
  simp only [score,ite_true,one_mul,← w.eval s o (nn _),← (old W w).eval s o (nn _),eq]
  exact bound

/-- A full equality case admits an equilateral subdisk containing every
selected mark. The subdisk uses only actual pairs of minimizing trees.
Other vertices of the ambient disk are allowed. -/
theorem equilateral_core (s : Function.LeftInverse c k) (g : Best A) (h : D.Delaunay p)
    (eq : price c (D.obj p).dist = cost D p k) (o : J) :
    ∃ L ≤ D, L.Disk ∧ (∀ i, (k i).val ∈ L.V) ∧
      ∃ d > 0, L.Regular p d ∧ L.E ⊆ candidates D p c ∧
        ∃ W : TreeList c, IsMST c (D.obj p).dist W ∧
          ∀ e, pair W e ∈ L.E ∧ W.val.wt (D.obj p).dist e = d := by
  exact (at_equality s g h eq o).equilateral

end GP.Chroma.Equality
end

/-! Apply the common marked-disk and plane transfers to the
positive-edge variation. None of these proofs requires the second maximum. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum
open scoped Classical

theorem positive_marked {I V : Type} [Fintype I] [Fintype V]
    {D : Poly I} {p : I → Plane} {f : V → D.X}
    (g : D.Placed p) (inj : Function.Injective f)
    (cover : ∀ i, ∃ a, f a = D.mark i) : Good (marked D p f) :=
  extend_marks (@positive_disk) g inj cover

theorem positive_plane {I : Type} [Fintype I] {p : I → Plane}
    (inj : Function.Injective p) : Good (planar p) :=
  extend_plane (@positive_marked) inj

theorem positive_quadratic {I C : Type} [Fintype I] [Fintype C] {p : I → Plane}
    (inj : Function.Injective p) {c : I → C} (o : C) (sur : Function.Surjective c)
    (W : TreeList c) (w : IsMST c (planar p).dist W) {n : ℕ} (e : Fin n ≃ indices C)
    (sort : Antitone (W.val.wt (planar p).dist ∘ e)) :
    3 * (∑ i, W.val.wt (planar p).dist i)^2 + (Check.alt (W.val.wt (planar p).dist ∘ e))^2 ≤
      4 * (steiner (planar p) c)^2 :=
  quadratic (positive_plane inj) (plane_laws p) o sur W w e sort

end GP.Chroma.Equality
end

namespace Check
open scoped Classical
open Finset GP GP.Spectrum SimpleGraph

theorem positive_quadratic : Correction :=
  correction_of_plane (@Chroma.Equality.positive_quadratic)

theorem positive_ratio_bound {P : Finset Point} (n : 2 ≤ P.card) :
    Real.sqrt 3 / 2 ≤ S P / M P :=
  ratio_of_correction positive_quadratic n

end Check
