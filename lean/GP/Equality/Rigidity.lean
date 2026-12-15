module

public import GP.Equality.Variation

/-!
# Positive sides and rigidity of the subdisk
-/

@[expose] public section

/-! Positive coefficients of the budget in the coordinates of the full mesh. -/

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

/-- The motion whose only nonzero length derivative is 1 on e. -/
def unitMotion (H : Core g o c) (e : Sym2 I) : Params A :=
  (H.prescribe (fun a => if e = a then 1 else 0)).choose

lemma unitRate (e a : Sym2 I) (ha : a ∈ D.E) :
    rate p a (vel g o (H.unitMotion e)) = if e = a then 1 else 0 :=
  (H.prescribe (fun a => if e = a then 1 else 0)).choose_spec a ha

def coeff (H : Core g o c) (e : Sym2 I) : ℝ := budget A (H.unitMotion e)

theorem coeff_nn (e : Sym2 I) : 0 ≤ H.coeff e := by
  apply H.nn_budget
  intro a ha
  rw [H.unitRate e a ha]
  split <;> norm_num

def positive (H : Core g o c) := D.E.filter fun e => 0 < H.coeff e

lemma mesh : H.positive ⊆ D.E := filter_subset _ _

lemma missing {e : Sym2 I} (m : e ∈ D.E) (no : e ∉ H.positive) :
    budget A (H.unitMotion e) = 0 :=
  le_antisymm (le_of_not_gt fun pos => no (mem_filter.mpr ⟨m,pos⟩)) (H.coeff_nn e)

theorem expand (x : Params A) :
    x = ∑ e ∈ D.E, rate p e (vel g o x) • H.unitMotion e := by
  apply H.invertible.1
  funext a
  change rate p a.val (vel g o x) = rate p a.val (vel g o _)
  rw [map_sum,map_sum]
  simp only [map_smul,smul_eq_mul,H.unitRate _ _ a.property,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq',ite_eq_left a.property]

lemma budget_zero {x : Params A} (h : ∀ e ∈ H.positive, rate p e (vel g o x) = 0) :
    budget A x = 0 := by
  rw [H.expand x,map_sum]
  apply sum_eq_zero
  intro e he
  by_cases m : e ∈ H.positive
  · rw [h _ m,zero_smul,map_zero]
  · rw [map_smul,H.missing he m,smul_zero]

/-- Lift all the zero-coefficient edges at once. An unchanged old
minimum tree survives and can only use the remaining edges. -/
theorem supported : ∃ W : TreeList c, Exact c (D.obj p).dist W ∧
    ∀ e, pair W e ∈ H.positive := by
  obtain ⟨x,hx⟩ := H.prescribe (fun e => if e ∈ H.positive then 0 else 1)
  have nn (a) (ha : a ∈ D.E) : 0 ≤ rate p a (vel g o x) := by
    rw [hx a ha]
    split <;> norm_num
  have z := H.budget_zero (x := x) fun e he => (hx _ (H.mesh he)).trans (ite_eq_left he)
  obtain ⟨W,w,still⟩ := H.unchanged nn z
  refine ⟨W,w,?_⟩
  intro i
  by_contra no
  have v : slope (p (W.val.dst i) - p (W.val.src i))
      (vel g o x (W.val.dst i) - vel g o x (W.val.src i)) = 1 :=
    (hx _ (still i).1).trans (ite_eq_right no)
  rw [(still i).2,sub_self,map_zero] at v
  exact zero_ne_one v

lemma anchor : ∃ i j, s(i,j) ∈ H.positive := by
  obtain ⟨W,_,m⟩ := H.supported
  have n : 0 < Fintype.card J - 1 := by have := g.atLeastThree;omega
  exact ⟨_,_,m ⟨0,n⟩⟩

/-- Each positive edge occurs in some original minimum tree. -/
lemma candidates : H.positive ⊆ Chroma.candidates D p c := by
  intro e he
  obtain ⟨d,_,near⟩ := H.near
  obtain ⟨t,pt,W,w⟩ := along_zero near (-H.unitMotion e)
  have hm := (exact_iff o (fun j => ⟨k j,H.sec j⟩)
    (fun _ _ => (g.disk.conn.laws p).nn _ _) W).mp w.old
  by_contra no
  have bad : 0 ≤ budget A (t • -H.unitMotion e) := by
    apply w.test 0
    intro i
    have ne : e ≠ pair W i := fun eq => no (mem_filter.mpr ⟨mem_univ _,W,hm,i,eq.symm⟩)
    refine le_trans ?_ (supports g o (w.mesh i) _)
    rw [map_smul,map_neg,map_smul,map_neg,H.unitRate _ _ (w.mesh i),ite_eq_right ne,
      neg_zero,smul_zero,zero_mul]
  rw [map_smul,map_neg,smul_eq_mul,mul_neg] at bad
  exact (mul_pos pt (mem_filter.mp he).2).not_ge (neg_nonneg.mp bad)

end Core
end GP.Chroma.Equality
end

/-! If one positive edge has slack, decreasing its coordinate saves budget. -/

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

omit H in
lemma edge_ct (g : Best A) (o : J) (a : Sym2 I) :
    Continuous (fun x => edgeCost (p + vel g o x) a) := by
  have ct (i : I) : Continuous (fun x => p i + vel g o x i) :=
    continuous_const.add ((continuous_apply i).comp (vel g o).continuous_of_finiteDimensional)
  induction a using Sym2.inductionOn with
  | _ i j => exact ((ct j).sub (ct i)).norm

omit H in
lemma test {d t : ℝ} {x : Params A}
    (w : ∃ W : TreeList c, Witness g o d x W)
    (r : ∀ e ∈ D.E, t * (edgeCost p e - d) ≤ rate p e (vel g o x)) :
    0 ≤ budget A x := by
  obtain ⟨_,u⟩ := w
  apply u.test t
  exact fun i => le_trans (add_le_add_right (r _ (u.mesh i)) _) (supports g o (u.mesh i) _)

lemma no_slack {d t : ℝ} {x : Params A}
    (near : ∀ᶠ v in 𝓝 x, ∃ W : TreeList c, Witness g o d v W)
    (r : ∀ e ∈ D.E, t * (edgeCost p e - d) ≤ rate p e (vel g o x))
    (z : budget A x = 0) {a} (ha : a ∈ H.positive) :
    edgeCost (p + vel g o x) a = edgeCost p a + t * (edgeCost p a - d) := by
  refine le_antisymm (le_of_not_gt ?_)
    (le_trans (add_le_add_right (r _ (H.mesh ha)) _) (supports g o (H.mesh ha) _))
  intro strict
  have ct := edge_ct g o a
  obtain ⟨s,ps,⟨W,good⟩,keep⟩ := along_at
    (near.and (ct.continuousAt.eventually (lt_mem_nhds strict))) (-H.unitMotion a)
  have le : 0 ≤ budget A (x + s • -H.unitMotion a) := by
    apply good.test t
    intro i
    by_cases e : a = pair W i
    · subst a;exact le_of_lt keep
    refine le_trans ?_ (supports g o (good.mesh i) _)
    rw [map_add,map_smul,map_neg,map_add,map_smul,map_neg,
      H.unitRate _ _ (good.mesh i),ite_eq_right e,neg_zero,smul_zero,add_zero]
    exact add_le_add_right (r _ (good.mesh i)) _
  rw [map_add,z,map_smul,map_neg,smul_eq_mul,zero_add,mul_neg] at le
  exact (mul_pos ps (mem_filter.mp ha).2).not_ge (neg_nonneg.mp le)

/-- Moving a single zero-coefficient edge freezes the vectors,
not just the lengths, of all the positive edges. -/
theorem fixed {e : Sym2 I} (m : e ∈ D.E) (no : e ∉ H.positive)
    {i j : I} (h : s(i,j) ∈ H.positive) :
    vel g o (H.unitMotion e) i = vel g o (H.unitMotion e) j := by
  let y := H.unitMotion e
  obtain ⟨d,_,near⟩ := H.near
  obtain ⟨t,pt,nb⟩ := along_zero (eventually_eventually_nhds.mpr near) y
  have r (a) (ha : a ∈ D.E) : 0 * (edgeCost p a - d) ≤ rate p a (vel g o (t • y)) := by
    rw [zero_mul,map_smul,map_smul,smul_eq_mul,H.unitRate _ _ ha]
    split <;> simp [pt.le]
  have u := H.no_slack nb r (by rw [map_smul,H.missing m no,smul_zero]) h
  have n : 0 ≤ ⟪p j - p i,vel g o y j - vel g o y i⟫ := by
    rw [← slope_mul _ _ (sub_ne_zero.mpr (g.toPlaced.basis_ne (H.mesh h)).symm)]
    have v : 0 ≤ rate p s(i,j) (vel g o y) := by
      rw [H.unitRate _ _ (H.mesh h),ite_eq_right (show e ≠ s(i,j) from fun a => no (a ▸ h))]
    exact mul_nonneg v (norm_nonneg _)
  rw [zero_mul,add_zero,map_smul,edgeCost_pair,edgeCost_pair,Pi.add_apply,Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply,
    show p j + t • vel g o y j - (p i + t • vel g o y i) =
      (p j - p i) + t • (vel g o y j - vel g o y i) by rw [smul_sub];abel] at u
  by_contra ne
  exact ((norm_grows n pt).2 (sub_ne_zero.mpr (Ne.symm ne))).ne u.symm

theorem tight : ∃ (d : ℝ) (v : Params A), 0 < d ∧
    (∀ a ∈ H.positive, rate p a (vel g o v) = edgeCost p a - d) ∧
    ∃ t > 0, ∀ a ∈ H.positive, edgeCost (p + vel g o (t • v)) a =
      edgeCost p a + t * (edgeCost p a - d) := by
  obtain ⟨d,pd,gd⟩ := H.near
  obtain ⟨v,rv⟩ := H.prescribe (fun a => edgeCost p a - d)
  have bound (t : ℝ) (a) (ha : a ∈ D.E) :
      t * (edgeCost p a - d) ≤ rate p a (vel g o (t • v)) := by
    rw [map_smul,map_smul,smul_eq_mul,rv _ ha]
  obtain ⟨t,pt,near,neg⟩ := along_zero
    ((eventually_eventually_nhds.mpr gd).and
      ((continuous_neg.tendsto (0 : Params A)).eventually (by simpa only [neg_zero] using gd))) v
  have m := test (t := -t) neg (by simpa only [neg_smul] using bound (-t))
  rw [map_neg] at m
  have z := le_antisymm (neg_nonneg.mp m) (test near.self_of_nhds (bound t))
  exact ⟨d,v,pd,fun a ha => rv _ (H.mesh ha),t,pt,fun _ ha => H.no_slack near (bound t) z ha⟩

end Core
end GP.Chroma.Equality
end

/-! Growing from a positive edge keeps whole triangles, with no gaps. -/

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

lemma detects {i j : I} (m : s(i,j) ∈ D.E)
    (h : s(i,j) ∉ H.positive →
      vel g o (H.unitMotion s(i,j)) i = vel g o (H.unitMotion s(i,j)) j) :
    s(i,j) ∈ H.positive := by
  by_contra no
  have e : slope (p j-p i) (vel g o (H.unitMotion s(i,j)) j-vel g o (H.unitMotion s(i,j)) i) = 1 :=
    (H.unitRate _ _ m).trans (ite_eq_left rfl)
  rw [h no,sub_self,map_zero] at e
  exact zero_ne_one e

lemma close_ear {L : Poly I} {a b i j z : I} (sub : L ≤ D) (G : L.Grows a b)
    (root : s(a,b) ∈ H.positive) (mi : i ∈ L.V) (mj : j ∈ L.V) (fresh : z ∉ L.V)
    (e : s(i,z) ∈ H.positive) (edge : s(j,z) ∈ D.E) : s(j,z) ∈ H.positive := by
  by_contra no
  let x := H.unitMotion s(j,z)
  have outside : s(j,z) ∉ L.E := by
    intro l
    exact fresh (G.disk.verts l).2.1
  have zero (u v) (m : s(u,v) ∈ L.E) :
      ⟪p v - p u,vel g o x v - vel g o x u⟫ = 0 := by
    have m' := sub.2.1 m
    have neq : s(u,v) ≠ s(j,z) := fun a => outside (a ▸ m)
    have eq : slope (p v-p u) (vel g o x v - vel g o x u) = 0 :=
      (H.unitRate _ _ m').trans (ite_eq_right (Ne.symm neq))
    rw [← slope_mul _ _ (sub_ne_zero.mpr (g.toPlaced.basis_ne m').symm),eq,zero_mul]
  have lock := propagate G (g.pos.sub sub) zero rfl (H.fixed edge no root).symm
  have jz := (lock _ mj).trans ((lock _ mi).symm.trans (H.fixed edge no e))
  have eq : slope (p z-p j) (vel g o x z - vel g o x j) = 1 := (H.unitRate _ _ edge).trans (ite_eq_left rfl)
  rw [jz,sub_self,map_zero] at eq
  exact zero_ne_one eq

lemma restrict_root {L : Poly I} {a b : I} (G : L.Grows a b)
    (sub : L ≤ D) (root : s(a,b) ∈ H.positive) :
    ∃ R ≤ L, R.Grows a b ∧ R.E = L.E ∩ H.positive := by
  induction G with
  | @edge a b ne =>
    exact ⟨_,le_rfl,Grows.edge ne,(inter_eq_left.mpr (singleton_subset_iff.mpr root)).symm⟩
  | @ear L a b i j z G f n fresh ih =>
    have old : L ≤ D := le_sup_left.trans sub
    obtain ⟨R,rl,gr,r⟩ := ih old root
    obtain ⟨mi,mj,_⟩ := G.disk.verts f.1
    have jz : s(j,z) ∈ D.E := sub.2.1 (mem_union_right _ (by simp))
    have iz : s(i,z) ∈ D.E := sub.2.1 (mem_union_right _ (by simp))
    have equiv : s(j,z) ∈ H.positive ↔ s(i,z) ∈ H.positive :=
      ⟨fun e => H.close_ear old G root mj mi fresh e iz,
       fun e => H.close_ear old G root mi mj fresh e jz⟩
    by_cases h : s(j,z) ∈ H.positive
    · have k := equiv.mp h
      have ij := H.detects (old.2.1 f.1) fun hx =>
        (H.fixed (old.2.1 f.1) hx k).trans (H.fixed (old.2.1 f.1) hx h).symm
      have side : R.Free i j := ⟨by rw [r];exact mem_inter.mpr ⟨f.1,ij⟩,
        fun u m => f.2 _ (rl.2.2 m)⟩
      refine ⟨_,sup_le_sup_right rl _,gr.ear side n (fun m => fresh (rl.1 m)),?_⟩
      rw [ear_E side.1,ear_E f.1,r,Sym2.eq_swap (a := z) (b := i)]
      ext u
      simp only [mem_insert,mem_inter]
      grind
    · have k := mt equiv.mpr h
      refine ⟨R,rl.trans le_sup_left,gr,?_⟩
      rw [ear_E f.1,r,Sym2.eq_swap (a := z) (b := i)]
      ext u
      simp only [mem_insert,mem_inter]
      grind

theorem subdisk : ∃ L ≤ D, L.Disk ∧ L.E = H.positive := by
  obtain ⟨a,b,ab⟩ := H.anchor
  obtain ⟨L,R,h,total⟩ := g.disk.cut (H.mesh ab)
  have l : L ≤ D := total ▸ le_sup_left
  have r : R ≤ D := total ▸ le_sup_right
  obtain ⟨U,u,gu,eu⟩ := H.restrict_root h.l l ab
  obtain ⟨V,v,gv,ev⟩ := H.restrict_root h.r r (by rw [Sym2.eq_swap];exact ab)
  have hinge : Hinge U V a b := ⟨gu,gv,fun i m n => h.meet _ (u.1 m) (v.1 n)⟩
  refine ⟨_,sup_le (u.trans l) (v.trans r),hinge.total,?_⟩
  have all : H.positive ⊆ L.E ∪ R.E := by
    have t := H.mesh
    rw [congrArg Poly.E total,sup_E] at t
    exact t
  rw [sup_E,eu,ev,← union_inter_distrib_right,inter_eq_right.mpr all]

end Core
end GP.Chroma.Equality
end

/-! Rigidity without maximizing a second moment. Rotate the parallel
motion a quarter turn after subtracting a dilation chosen on one
edge. The resulting motion has zero rates on the positive subdisk. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Filter Topology
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {A : Network (space D p k)}
    {g : Best A}

def turn (x : Plane) : Plane := WithLp.toLp 2 ![-x 1, x 0]

lemma turn_sub (x y : Plane) : turn (x-y) = turn x - turn y := by
  ext i
  fin_cases i
  · change -(x 1 - y 1) = -x 1 - -y 1
    ring
  · rfl

lemma turn_zero (x : Plane) (h : turn x = 0) : x = 0 := by
  ext i
  fin_cases i
  · exact congrArg (fun z : Plane => z 1) h
  · exact neg_eq_zero.mp (congrArg (fun z : Plane => z 0) h)

lemma transverse (x : Plane) (a : ℝ) : slope x (turn (a • x)) = 0 := by
  change ⟪x,turn (a • x)⟫ / ‖x‖ = 0
  rw [dot]
  change (x 0 * -(a * x 1) + x 1 * (a * x 0)) / ‖x‖ = 0
  rw [show x 0 * -(a * x 1) + x 1 * (a * x 0) = 0 by ring,zero_div]

lemma parallel {z w : Plane} {t : ℝ} (nz : z ≠ 0) (pt : 0 < t)
    (eq : ‖z + t • w‖ = ‖z‖ + t * slope z w) :
    w = (slope z w / ‖z‖) • z := by
  have hz := (norm_pos_iff.mpr nz).ne'
  have s := norm_add_sq_real z (t • w)
  rw [eq,real_inner_smul_right,← slope_mul _ _ nz,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] at s
  have a : ‖w‖ ^ 2 = (slope z w)^2 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 pt.ne')
    linarith only [s]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,
    ← slope_mul z w nz,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,a]
  field_simp
  ring

lemma pendant (g : Best A) (l : J) (o : J) :
    ∃ (s : A.E → ℝ) (b : Plane), (∑ i, s i) < 0 ∧
      ∀ i : J, i ≠ l → g.red.tree.motion (A.m o) (dir A) s (A.m i) = b := by
  obtain ⟨e,he⟩ := card_eq_one.mp
    ((Net.around_count g.red.tree.no_loop (A.m l)).trans (g.leaves l))
  let s := fun i => if i = e then (-1:ℝ) else 0
  let u := g.red.tree.motion (A.m o) (dir A) s
  let b := if A.N.src e = A.m l then u (A.N.dst e) else u (A.N.src e)
  let w := fun v => if v = A.m l then b else u v
  have t (i) : A.N.Touch (A.m l) i ↔ i = e := by
    rw [← Net.mem_around,he,mem_singleton]
  have flat (i) : w (A.N.src i) = w (A.N.dst i) := by
    by_cases eq : i = e
    · subst i
      rcases (t e).mpr rfl with a|a
      · have h : A.N.dst e ≠ A.m l := (g.red.tree.no_loop e).symm.trans_eq a
        simp only [w,b,ite_eq_left a,ite_eq_right h]
      have h : A.N.src e ≠ A.m l := (g.red.tree.no_loop e).trans_eq a
      simp only [w,b,ite_eq_left a,ite_eq_right h]
    have f : A.N.src i ≠ A.m l := fun h => eq ((t i).mp (Or.inl h))
    have d : A.N.dst i ≠ A.m l := fun h => eq ((t i).mp (Or.inr h))
    have r : u (A.N.dst i) - u (A.N.src i) = s i • dir A i :=
      g.red.tree.motion_follows (A.m o) (dir A) s i
    rw [show s i = 0 from ite_eq_right eq,zero_smul,sub_eq_zero] at r
    exact (ite_eq_right f).trans (r.symm.trans (ite_eq_right d).symm)
  refine ⟨s,b,by simp [s],?_⟩
  intro i ne
  have a := A.conn.const w flat (A.m i) (A.m l)
  simpa only [w,ite_eq_right (g.red.inj.ne ne),ite_eq_left (rfl : A.m l = A.m l)] using a

namespace Core
variable (H : Core g o c)
include H

lemma leaves {L : Poly I} (d : L.Disk) (e : L.E = H.positive) (l : J) : (k l).val ∈ L.V := by
  by_contra miss
  obtain ⟨s,b,neg,h⟩ := pendant g l o
  let x : Params A := (s,fun _ => b)
  have all (i : I) (hi : i ∈ L.V) : vel g o x i = b := by
    by_cases rep : ∃ j, (k j).val = i
    · obtain ⟨j,rfl⟩ := rep
      rw [at_leaf H.sec]
      exact h j (fun eq => miss (eq ▸ hi))
    obtain ⟨j,m⟩ := d.incident hi
    have v := (g.disk.verts (H.mesh (e ▸ m))).1
    have u : i ∈ idle k := mem_sdiff.mpr ⟨v,fun a => by
      obtain ⟨j,_,r⟩ := mem_image.mp a
      exact rep ⟨j,r⟩⟩
    exact vel_idle g x ⟨i,u⟩
  have z (a) (ha : a ∈ L.E) : rate p a (vel g o x) = 0 := by
    induction a using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨u,v,_⟩ := d.verts ha
      change slope (p j-p i) (vel g o x j - vel g o x i) = 0
      rw [all i u,all j v,sub_self,map_zero]
  have zero := H.budget_zero (x := x) (fun a m => z a (e.symm ▸ m))
  exact neg.ne zero

lemma many {L : Poly I} (d : L.Disk) (e : L.E = H.positive) : 3 ≤ L.V.card := by
  have j : Function.Injective (fun i => (k i).val) := Subtype.val_injective.comp H.sec.injective
  have b : univ.image (fun i => (k i).val) ⊆ L.V :=
    image_subset_iff.mpr (fun i _ => H.leaves d e i)
  have a := card_le_card b
  rw [card_image_of_injective _ j,card_univ] at a
  exact g.atLeastThree.trans a

lemma proportional {v : I → Plane} {a b : I}
    (par : ∀ i j, s(i,j) ∈ H.positive → ∃ u : ℝ, v j - v i = u • (p j - p i))
    (ab : s(a,b) ∈ H.positive) (r : ℝ) (start : v b - v a = r • (p b - p a))
    {i j : I} (ij : s(i,j) ∈ H.positive) :
    v j - v i = r • (p j - p i) := by
  let w := fun i => turn (v i - r • p i)
  have diff (l k) : w k - w l = turn ((v k - v l) - r • (p k - p l)) := by
    unfold w
    rw [← turn_sub,smul_sub]
    congr 1
    abel
  have z (e) (me : e ∈ H.positive) : rate p e w = 0 := by
    induction e using Sym2.inductionOn with
    | _ l k =>
      obtain ⟨s,u⟩ := par l k me
      change slope (p k - p l) (w k - w l) = 0
      rw [diff l k,u,← sub_smul,transverse]
  have atab : w a = w b := by
    apply Eq.symm
    apply sub_eq_zero.mp
    rw [diff,start,sub_self]
    ext l
    fin_cases l
    · exact neg_zero
    · rfl
  obtain ⟨L,sub,disk,le⟩ := H.subdisk
  have tr := translation (D := L) (p := p) ⟨disk,g.pos.sub sub,H.many disk le⟩ (le.symm ▸ ab)
    atab (fun e m => z e (le ▸ m))
  obtain ⟨mi,mj,_⟩ := disk.verts (le.symm ▸ ij)
  have e := sub_eq_zero.mpr ((tr _ mj).trans (tr _ mi).symm)
  rw [diff] at e
  exact sub_eq_zero.mp (turn_zero _ e)

theorem uniform : ∃ d > 0, ∀ a ∈ H.positive, edgeCost p a = d := by
  obtain ⟨d,v,pd,rateEq,t,pt,eq⟩ := H.tight
  have par (i j) (m : s(i,j) ∈ H.positive) :
      ∃ u : ℝ, vel g o v j - vel g o v i = u • (p j - p i) := by
    have e := eq _ m
    rw [← rateEq _ m,map_smul,edgeCost_pair,edgeCost_pair,Pi.add_apply,Pi.add_apply,
      Pi.smul_apply,Pi.smul_apply,
      show p j + t • vel g o v j - (p i + t • vel g o v i) =
        (p j - p i) + t • (vel g o v j - vel g o v i) by rw [smul_sub];abel] at e
    exact ⟨_,parallel (sub_ne_zero.mpr (g.toPlaced.basis_ne (H.mesh m)).symm) pt e⟩
  obtain ⟨a,b,ab⟩ := H.anchor
  obtain ⟨r,start⟩ := par a b ab
  have rel (e) (m : e ∈ H.positive) : (1-r) * edgeCost p e = d := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      have s : slope (p j - p i) (vel g o v j - vel g o v i) = ‖p j - p i‖ - d :=
        rateEq _ m
      rw [H.proportional par ab r start m,map_smul,smul_eq_mul,
        slope_self _ (sub_ne_zero.mpr (g.toPlaced.basis_ne (H.mesh m)).symm)] at s
      rw [edgeCost_pair]
      linarith only [s]
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr (g.toPlaced.basis_ne (H.mesh ab)).symm)
  have nz : 1-r ≠ 0 := left_ne_zero_of_mul (show (1-r)*edgeCost p s(a,b) ≠ 0 by
    rw [rel _ ab];exact pd.ne')
  exact ⟨_,pos,fun e m => mul_left_cancel₀ nz ((rel e m).trans (rel _ ab).symm)⟩

end Core

end GP.Chroma.Equality
end
