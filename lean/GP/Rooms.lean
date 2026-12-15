module

public import GP.Segments

/-!
# 补集面的有限表示和最短路

用付费边的支撑直线细分网格。点与所在闭凸小片一起记录，切换小片只允许经过自由部分的闭包或指定标记。
在每个可达分支中单独取最短路，保留树的两岸。
-/

@[expose] public section

/-! Shortest paths in a finite closed cover, with no connectedness assumption.
The cost parameter in Pass is an upper bound. Different components need never
be assigned a finite distance from each other. -/

noncomputable section
namespace GP.Sheet
open Finset Filter Topology
open scoped Classical
variable {F Y : Type} {K : Sheet F Y} {p : Y → Plane}
    {x y z u v : Y} {a b c r t : ℝ}

def Pass (K : Sheet F Y) (p : Y → Plane) (x y : Y) (c : ℝ) :=
  ∃ n b, K.Route p x y n b ∧ b ≤ c

lemma Route.pass {n : ℕ} (h : K.Route p x y n c) : K.Pass p x y c :=
  ⟨_,_,h,le_rfl⟩

lemma Pass.id (K : Sheet F Y) (p : Y → Plane) (x : Y) : K.Pass p x x 0 :=
  Route.nil.pass

lemma Pass.mono (h : K.Pass p x y a) (e : a ≤ b) : K.Pass p x y b := by
  obtain ⟨_,_,q,m⟩ := h
  exact ⟨_,_,q,m.trans e⟩

lemma Pass.rev (h : K.Pass p x y a) : K.Pass p y x a := by
  obtain ⟨_,_,q,m⟩ := h
  exact ⟨_,_,q.rev,m⟩

lemma Pass.add (h : K.Pass p x y a) (k : K.Pass p y z b) : K.Pass p x z (a+b) := by
  obtain ⟨_,_,q,m⟩ := h
  obtain ⟨_,_,r,n⟩ := k
  exact ⟨_,_,q.add r,add_le_add m n⟩

lemma Pass.lower (h : K.Pass p x y a) : euclid (p x) (p y) ≤ a := by
  obtain ⟨_,_,q,m⟩ := h
  exact q.lower.trans m

lemma Pass.nn (h : K.Pass p x y a) : 0 ≤ a := (euclid_laws.nn _ _).trans h.lower

lemma Pass.zero (h : K.Pass p x y 0) (k : K.Pass p y z b) : K.Pass p x z b :=
  zero_add b ▸ h.add k

lemma Pass.endZero (h : K.Pass p x y a) (k : K.Pass p y z 0) : K.Pass p x z a :=
  add_zero a ▸ h.add k

/-- In a convex piece a step can be subdivided at any prescribed distance. -/
def Slice (K : Sheet F Y) (p : Y → Plane) :=
  ∀ ⦃x y⦄, K.shares x y → ∀ t, 0 ≤ t → t ≤ euclid (p x) (p y) →
    ∃ z, K.Pass p x z t ∧ K.Pass p z y (euclid (p x) (p y) - t)

lemma Route.split {n : ℕ} (h : K.Route p x y n a) (s : K.Slice p)
    (lo : 0 ≤ t) (hi : t ≤ a) : ∃ z, K.Pass p x z t ∧ K.Pass p z y (a-t) := by
  induction h with
  | nil =>
    exact ⟨_,(Pass.id _ _ _).mono lo,(Pass.id _ _ _).mono (sub_nonneg.mpr hi)⟩
  | @step u v _ b r k ih =>
    rcases le_total t b with l|l
    · obtain ⟨w,e,f⟩ := ih l
      exact ⟨_,e,(f.add (Route.single p k).pass).mono (by linarith)⟩
    · obtain ⟨w,e,f⟩ := s k (t-b) (by linarith) (by linarith)
      exact ⟨_,(r.pass.add e).mono (by linarith),f.mono (by linarith)⟩

lemma Pass.split (h : K.Pass p x y a) (s : K.Slice p)
    (lo : 0 ≤ t) (hi : t ≤ a) : ∃ z, K.Pass p x z t ∧ K.Pass p z y (a-t) := by
  obtain ⟨_,b,r,m⟩ := h
  rcases le_total t b with l|l
  · obtain ⟨w,e,f⟩ := r.split s lo l
    exact ⟨_,e,f.mono (by linarith)⟩
  exact ⟨_,r.pass.mono l,(Pass.id _ _ _).mono (by linarith)⟩

structure Taut (K : Sheet F Y) (p : Y → Plane) (x y : Y) (a : ℝ) : Prop where
  pass : K.Pass p x y a
  least : ∀ ⦃b⦄, K.Pass p x y b → a ≤ b

lemma Taut.rev (h : K.Taut p x y a) : K.Taut p y x a :=
  ⟨h.pass.rev,fun _ j => h.least j.rev⟩

lemma Taut.left (h : K.Taut p x y c) (e : K.Pass p x z a)
    (f : K.Pass p z y b) (l : a+b ≤ c) : K.Taut p x z a :=
  ⟨e,fun _ j => le_of_add_le_add_right (l.trans (h.least (j.add f)))⟩

lemma Taut.right (h : K.Taut p x y c) (e : K.Pass p x z a)
    (f : K.Pass p z y b) (l : a+b ≤ c) : K.Taut p z y b :=
  ⟨f,fun _ j => le_of_add_le_add_left (l.trans (h.least (e.add j)))⟩

variable [Fintype F] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

lemma Closed.pass (cl : K.Closed) (cp : Continuous p) :
    IsClosed {q : Y × Y × ℝ | K.Pass p q.1 q.2.1 q.2.2} := by
  let S := K.triples p (Fintype.card F)
  have : CompactSpace S := isCompact_iff_compactSpace.mp (cl.compact_triples cp _)
  let W := {v : S × (Y × Y × ℝ) |
    v.1.val.1 = v.2.1 ∧ v.1.val.2.1 = v.2.2.1 ∧ v.1.val.2.2 ≤ v.2.2.2}
  have ec : {q : Y × Y × ℝ | K.Pass p q.1 q.2.1 q.2.2} = Prod.snd '' W := by
    ext ⟨x,y,c⟩
    constructor
    · rintro ⟨_,b,r,m⟩
      obtain ⟨_,d,r',l,k⟩ := r.bounded
      exact ⟨(⟨(x,y,d),r'.pad l⟩,(x,y,c)),⟨rfl,rfl,k.trans m⟩,rfl⟩
    rintro ⟨⟨⟨⟨w,z,b⟩,r⟩,q⟩,⟨h,k,l⟩,eq⟩
    replace eq : q = (x,y,c) := eq
    subst q
    change w = x at h
    change z = y at k
    subst w z
    exact ⟨_,_,show K.Route p x y (Fintype.card F) b from r,l⟩
  rw [ec]
  have c : Continuous (fun v : S × (Y × Y × ℝ) => v.1.val) :=
    continuous_subtype_val.comp continuous_fst
  exact isClosedMap_snd_of_compactSpace _ ((isClosed_eq c.fst continuous_snd.fst).inter
    ((isClosed_eq c.snd.fst continuous_snd.snd.fst).inter
      (isClosed_le c.snd.snd continuous_snd.snd.snd)))

lemma Closed.taut (cl : K.Closed) (cp : Continuous p) (h : K.Pass p x y c) :
    ∃ b ≤ c, K.Taut p x y b := by
  have cs : IsClosed {r | K.Pass p x y r} :=
    (cl.pass cp).preimage (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  obtain ⟨b,⟨⟨_,l⟩,r⟩,m⟩ :=
    (isCompact_Icc.inter_right cs).exists_isMinOn
      (show (Set.Icc 0 c ∩ {r | K.Pass p x y r}).Nonempty from ⟨c,⟨h.nn,le_rfl⟩,h⟩)
      continuous_id.continuousOn
  refine ⟨b,l,r,fun a q => ?_⟩
  rcases le_total a c with e|e
  · exact m ⟨⟨q.nn,e⟩,q⟩
  exact l.trans e

end GP.Sheet
end

/-!
Each convex room is cut out of a triangle. A flag records both a point
and a room containing it. To pass from one room to another at a point,
the point must be a limit of common points where switching is allowed.
Two flags over a point of a wall therefore need not be interchangeable.
-/

noncomputable section
namespace GP.Poly
open Finset Filter Topology
open scoped Classical
variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane}

structure Rooms (D : Poly I) (p : I → Plane) where
  place : D.Placed p
  F : Type
  [fin : Fintype F]
  room : F → Set D.X
  closed : ∀ i, IsClosed (room i)
  cover : ∀ x, ∃ i, x ∈ room i
  direct : ∀ ⦃i x y⦄, x ∈ room i → y ∈ room i → D.Direct p x y
  convex : ∀ ⦃i x y z⦄, x ∈ room i → y ∈ room i → z ∈ D.interval p x y → z ∈ room i
  free : Set D.X

namespace Rooms
attribute [instance] fin
variable (R : Rooms D p)
abbrev Flag := Σ i, R.room i

instance roomCp (i : R.F) : CompactSpace (R.room i) :=
  isCompact_iff_compactSpace.mp (R.closed i).isCompact

instance flagCp : CompactSpace R.Flag := by unfold Flag; infer_instance

abbrev base (x : R.Flag) : D.X := x.2.val
abbrev point (x : R.Flag) := D.proj p (R.base x)

lemma tag (x : R.Flag) : R.base x ∈ R.room x.1 := x.2.property

theorem base_cont : Continuous R.base :=
  continuous_sigma_iff.mpr (fun _ => continuous_subtype_val)

theorem point_cont : Continuous R.point := (D.proj_cont p).comp R.base_cont

theorem onto : Function.Surjective R.base := by
  intro x
  obtain ⟨i,h⟩ := R.cover x
  exact ⟨⟨i,x,h⟩,rfl⟩

lemma finite_mark (M : Set D.X) (m : M.Finite) : (R.base ⁻¹' M).Finite := by
  let f : R.Flag → R.F × D.X := fun x => (x.1,R.base x)
  have inj : Function.Injective f := by
    rintro ⟨i,⟨x,h⟩⟩ ⟨j,⟨y,k⟩⟩ eq
    obtain ⟨e,g⟩ := Prod.mk.inj eq
    change i = j at e
    change x = y at g
    subst i x
    rfl
  exact (((Set.finite_univ (α := R.F)).prod m).preimage inj.injOn).subset
    (fun _ h => ⟨Set.mem_univ _,h⟩)

def Gate (i j : R.F) (x : D.X) :=
  i = j ∨ x ∈ closure (R.room i ∩ R.room j ∩ R.free)

def sheet : Sheet R.F R.Flag where
  cell i := {x | R.Gate i x.1 (R.base x)}
  cover x := ⟨x.1,.inl rfl⟩

lemma native (x : R.Flag) : x ∈ R.sheet.cell x.1 := .inl rfl

lemma sheet_closed : R.sheet.Closed := by
  intro i
  apply isClosed_sigma_iff.mpr
  intro j
  change IsClosed {v : R.room j | i = j ∨ v.val ∈ closure (R.room i ∩ R.room j ∩ R.free)}
  exact isClosed_const.union (isClosed_closure.preimage continuous_subtype_val)

variable {R} {x y z : R.Flag} {i j : R.F} {c : ℝ}

lemma inside (h : x ∈ R.sheet.cell i) : R.base x ∈ R.room i := by
  rcases h with rfl|h
  · exact R.tag x
  apply closure_minimal _ (R.closed i) h
  exact fun _ m => m.1.1

lemma step (h : R.sheet.shares x y) : D.Direct p (R.base x) (R.base y) := by
  obtain ⟨_,a,b⟩ := h
  exact R.direct (inside a) (inside b)

lemma slice (R : Rooms D p) : R.sheet.Slice R.point := by
  rintro x y ⟨i,u,v⟩ t lo hi
  have a := inside u
  have b := inside v
  have d := R.direct a b
  change t ≤ euclid (D.proj p (R.base x)) (D.proj p (R.base y)) at hi
  have g := R.place.disk.conn
  obtain ⟨w,e,h⟩ := g.slice lo (hi.trans_eq (show _ = _ from d.symm))
  have mem : w ∈ D.interval p (R.base x) (R.base y) := by
    change D.intrinsic p (R.base x) w + _ = _
    rw [e,h,add_sub_cancel]
  let z : R.Flag := ⟨i,w,R.convex a b mem⟩
  have j : z ∈ R.sheet.cell i := R.native z
  obtain ⟨l,r,_⟩ := d.parts g mem
  refine ⟨z,(Sheet.Route.single R.point ⟨_,u,j⟩).pass.mono ?_,
    (Sheet.Route.single R.point ⟨_,j,v⟩).pass.mono ?_⟩
  · exact l.ge.trans_eq e
  exact r.ge.trans_eq (h.trans (congrArg (· - t) d))

abbrev Go (R : Rooms D p) := R.sheet.Pass R.point

lemma same_place (h : R.base x = R.base y) (free : R.base x ∈ R.free) : R.Go x y 0 := by
  have w : y ∈ R.sheet.cell x.1 := Or.inr (subset_closure
    ⟨⟨h ▸ R.tag x,R.tag y⟩,h ▸ free⟩)
  have e := (Sheet.Route.single R.point ⟨_,R.native x,w⟩).pass
  have eq : R.point x = R.point y := congrArg (D.proj p) h
  rwa [eq,euclid_laws.refl] at e

lemma lower (h : R.Go x y c) : D.intrinsic p (R.base x) (R.base y) ≤ c := by
  obtain ⟨_,_,r,m⟩ := h
  apply le_trans _ m
  clear m
  have l := R.place.disk.conn.laws p
  induction r with
  | nil => exact (l.refl _).le
  | step _ s ih =>
    exact (l.tri _ _ _).trans (add_le_add ih (step s).le)

lemma equal_base (h : R.Go x y 0) : R.base x = R.base y :=
  R.place.separated (le_antisymm (lower h) ((R.place.disk.conn.laws _).nn _ _))

theorem closed_go (R : Rooms D p) :
    IsClosed {v : R.Flag × R.Flag × ℝ | R.Go v.1 v.2.1 v.2.2} :=
  R.sheet_closed.pass R.point_cont

theorem closed_move (R : Rooms D p) (x : R.Flag) :
    IsClosed {v : R.Flag | R.Go x v (D.intrinsic p (R.base x) (R.base v))} :=
  R.closed_go.preimage (continuous_const.prodMk (continuous_id.prodMk
    ((R.place.disk.conn.continuous_left p _).comp R.base_cont)))

theorem closed_direct (R : Rooms D p) :
    IsClosed {v : R.Flag × R.Flag | R.Go v.1 v.2 (euclid (R.point v.1) (R.point v.2))} :=
  R.closed_go.preimage (continuous_fst.prodMk (continuous_snd.prodMk
    (((R.point_cont.comp continuous_snd).sub (R.point_cont.comp continuous_fst)).norm)))

end Rooms
end GP.Poly
end

/-! Straightening shortest paths between successive marked occurrences. -/

noncomputable section
namespace GP.Sheet
open Finset Filter Topology
open scoped Classical
variable {F Y : Type} {K : Sheet F Y} {p : Y → Plane}
    {x y z u v : Y} {a b c r t : ℝ} {M : Set Y}

def ClearRun (K : Sheet F Y) (p : Y → Plane) (M : Set Y) (x y : Y) (c : ℝ) :=
  ∀ ⦃z a b⦄, K.Pass p x z a → K.Pass p z y b → a+b ≤ c → 0 < a → 0 < b → z ∉ M

def FlatAt (K : Sheet F Y) (p : Y → Plane) (x : Y) :=
  ∃ r > 0, ∀ ⦃u v t⦄, K.Pass p x u t → K.Pass p x v t → t ≤ r →
    K.Pass p u v (euclid (p u) (p v))

lemma Taut.halves (h : K.Taut p x y c) (l : K.Pass p x z a)
    (m : K.Pass p z y b) (eq : a+b ≤ c) (flat : K.FlatAt p z)
    (s : K.Slice p) (pa : 0 < a) (pb : 0 < b) :
    ∃ t u v, 0 < t ∧ K.Pass p x u (a-t) ∧ K.Pass p u z t ∧ K.Pass p z v t ∧
      K.Pass p v y (b-t) ∧ euclid (p u) (p v) = 2*t ∧
      euclid (p u) (p z) = t ∧ euclid (p z) (p v) = t := by
  obtain ⟨r,pr,ok⟩ := flat
  let t := min r (min a b)
  have pt : 0 < t := lt_min pr (lt_min pa pb)
  have ta : t ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have tb : t ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u,zu,ux⟩ := l.rev.split s pt.le ta
  obtain ⟨v,zv,vy⟩ := m.split s pt.le tb
  have le := h.least ((ux.rev.add (ok zu zv (min_le_left _ _))).add vy)
  have k := euclid_laws.tri (p u) (p z) (p v)
  refine ⟨t,u,v,pt,ux.rev,zu.rev,zv,vy,?_⟩
  refine ⟨?_,?_,?_⟩ <;> linarith only [le,k,eq,zu.rev.lower,zv.lower]

lemma continue_line {x u z v y : Plane}
    (a0 : euclid x z = a) (b0 : euclid z y = b)
    (ht : 0 < t) (xu : euclid x u ≤ a-t) (vy : euclid v y ≤ b-t)
    (uv : euclid u v = 2*t) (uz : euclid u z = t) (zv : euclid z v = t) :
    euclid x y = a+b := by
  have lo : euclid z u + euclid u x = euclid z x := by
    rw [euclid_laws.symm z u,euclid_laws.symm u x,euclid_laws.symm z x]
    linarith [euclid_laws.tri x u z]
  have hi : euclid z v + euclid v y = euclid z y := by
    linarith [euclid_laws.tri z v y]
  have l := Poly.aligned lo
  have m := Poly.aligned hi
  rw [euclid_laws.symm z x,a0,euclid_laws.symm z u,uz] at l
  rw [b0,zv] at m
  have e := Poly.equal_halves ht uz zv uv
  have d : t • (y-x) = (a+b) • (v-z) := by
    rw [show y-x = (y-z)-(x-z) by abel,smul_sub,← l,← m,
        show u-z = -(v-z) by rw [show u = z+z-v from eq_sub_of_add_eq e];abel,
        smul_neg,sub_neg_eq_add,add_smul,add_comm]
  have hh := congrArg norm d
  have nn : 0 ≤ a+b := add_nonneg ((euclid_laws.nn _ _).trans a0.le)
    ((euclid_laws.nn _ _).trans b0.le)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.le,Real.norm_of_nonneg nn,
    show ‖v-z‖ = t from zv,mul_comm (a+b)] at hh
  exact mul_left_cancel₀ ht.ne' hh

lemma Route.direct {n : ℕ} (h : K.Route p x y n c)
    (s : K.Slice p) (loc : ∀ z, z ∉ M → K.FlatAt p z)
    (min : K.Taut p x y c) (clear : K.ClearRun p M x y c) :
    euclid (p x) (p y) = c := by
  induction h with
  | nil => exact euclid_laws.refl _
  | @step z y _ a r j ih =>
    have l := r.pass
    have m := (Route.single p j).pass
    have left := min.left l m le_rfl
    have g := ih left (fun w d e q k le pd pe =>
      clear q (k.add m) (by linarith) pd (add_pos_of_pos_of_nonneg pe m.nn))
    rcases l.nn.eq_or_lt with e|pa
    · rw [← e] at g ⊢
      have h0 : p z = p x := sub_eq_zero.mp (norm_eq_zero.mp g)
      rw [h0,zero_add]
    rcases m.nn.eq_or_lt with e|pb
    · have h0 : p y = p z := sub_eq_zero.mp (norm_eq_zero.mp e.symm)
      rw [h0,euclid_laws.refl,add_zero,g]
    obtain ⟨_,_,_,pt,xu,_,_,vy,uv,uz,zv⟩ :=
      min.halves l m le_rfl (loc z (clear l m le_rfl pa pb)) s pa pb
    exact continue_line g rfl pt xu.lower vy.lower uv uz zv

theorem Taut.direct (h : K.Taut p x y c) (s : K.Slice p)
    (loc : ∀ z, z ∉ M → K.FlatAt p z) (clear : K.ClearRun p M x y c) :
    euclid (p x) (p y) = c := by
  obtain ⟨_,_,q,m⟩ := h.pass
  have e := le_antisymm m (h.least q.pass)
  subst c
  exact q.direct s loc h clear

lemma Taut.value (h : K.Taut p x y c) : K.d p x y = c := by
  obtain ⟨_,_,q,m⟩ := h.pass
  exact le_antisymm (q.le.trans m) (le_csInf ⟨_,_,q⟩ (by
    rintro _ ⟨_,r⟩
    exact h.least r.pass))

variable [Fintype F] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- If a boundary condition fails on a face, it already fails on a
shortest route without any marked occurrence in its open part. -/
theorem Closed.stops (cl : K.Closed) (cp : Continuous p) (fin : M.Finite)
    (f : Y → ℝ) (test : ∀ ⦃u v a⦄, u ∈ M → v ∈ M → K.Taut p u v a →
      K.ClearRun p M u v a → f v ≤ f u + a)
    (mx : x ∈ M) (my : y ∈ M) (h : K.Pass p x y c) : f y ≤ f x + c := by
  by_contra! gap
  let R := {q : Y × Y | q.1 ∈ M ∧ q.2 ∈ M ∧ ∃ t, K.Taut p q.1 q.2 t ∧ f q.1+t < f q.2}
  have fr : R.Finite := (fin.prod fin).subset (fun _ m => ⟨m.1,m.2.1⟩)
  obtain ⟨b,l,q⟩ := cl.taut cp h
  have nr : R.Nonempty := ⟨(x,y),mx,my,b,q,by dsimp; linarith⟩
  obtain ⟨⟨u,v⟩,hit,best⟩ :=
    exists_min_image fr.toFinset (fun j => K.d p j.1 j.2) (by simpa using nr)
  obtain ⟨mu,mv,a,t,g⟩ := fr.mem_toFinset.mp hit
  change K.Taut p u v a at t
  change f u + a < f v at g
  have ok : K.ClearRun p M u v a := by
    intro z j k e m le pj pk mz
    have small (r s : Y) (hr : r ∈ M) (hs : s ∈ M) (b : ℝ)
        (p0 : K.Taut p r s b) (lt : b < a) : f s ≤ f r+b := by
      by_contra! bad
      have less : K.d p r s < K.d p u v := by rwa [p0.value,t.value]
      exact less.not_ge (best (r,s) (fr.mem_toFinset.mpr ⟨hr,hs,b,p0,bad⟩))
    linarith only [g,le,small u z mu mz j (t.left e m le) (by linarith),
      small z v mz mv k (t.right e m le) (by linarith)]
  exact g.not_ge (test mu mv t ok)

end GP.Sheet
end

/-! A short segment avoiding the barriers lifts inside the face. The
closure of any local convex sector remains intrinsically convex. -/

noncomputable section
namespace GP.Poly
open Filter Topology
open scoped Classical
variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane}

theorem Placed.next_point (g : D.Placed p) {u v : D.X} (ne : u ≠ v)
    {P : D.X → Prop} (h : ∀ᶠ y in 𝓝 u, P y) : ∃ y, D.OpenSeg p u v y ∧ P y := by
  obtain ⟨r,pr,ok⟩ := g.ball u h
  let t := min (r/2) (D.intrinsic p u v/2)
  have pt : 0 < t := lt_min (by linarith) (half_pos (g.positive_dist ne))
  have lt : t < D.intrinsic p u v :=
    (min_le_right _ _).trans_lt (half_lt_self (g.positive_dist ne))
  obtain ⟨w,e,f⟩ := g.disk.conn.slice pt.le lt.le
  refine ⟨w,⟨?_,pt.trans_eq e.symm,by rw [f]; linarith⟩,
    ok _ (e.trans_lt ((min_le_left _ _).trans_lt (by linarith)))⟩
  change D.intrinsic p u w + _ = _
  rw [e,f,add_sub_cancel]

namespace Rooms
variable {R : Rooms D p} {x y z : R.Flag} {W : Set D.X}

lemma near_room (R : Rooms D p) (u : D.X) :
    ∀ᶠ v in 𝓝 u, ∀ i, v ∈ R.room i → u ∈ R.room i := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases h : u ∈ R.room i
  · exact .of_forall (fun _ _ => h)
  filter_upwards [(R.closed i).compl_mem_nhds h] with v hv m
  exact (hv m).elim

theorem free_pass (h : D.interval p (R.base x) (R.base y) ⊆ R.free) :
    R.Go x y (D.intrinsic p (R.base x) (R.base y)) := by
  have g := R.place.disk.conn
  let T := {v : R.Flag | R.base v ∈ D.interval p (R.base x) (R.base y) ∧
    R.Go x v (D.intrinsic p (R.base x) (R.base v))}
  have cp : IsCompact T := (((g.compact_interval _ _ _).isClosed.preimage R.base_cont).inter
    (R.closed_move x)).isCompact
  have m : x ∈ T := ⟨g.start _ _ _,by rw [(g.laws _).refl]; exact Sheet.Pass.id _ _ _⟩
  obtain ⟨z,⟨k,j⟩,hi⟩ := cp.exists_isMaxOn ⟨x,m⟩
    (((g.continuous_left p (R.base x)).comp R.base_cont).continuousOn)
  by_cases e : R.base z = R.base y
  · apply (j.endZero (same_place e (h k))).mono
    rw [e]
  obtain ⟨w,⟨s,l,_⟩,r⟩ := R.place.next_point e (R.near_room _)
  obtain ⟨i,a⟩ := R.cover w
  let f : R.Flag := ⟨i,w,a⟩
  have t : z ∈ R.sheet.cell i := Or.inr (subset_closure ⟨⟨r _ a,R.tag z⟩,h k⟩)
  have path := (Sheet.Route.single R.point ⟨_,t,R.native f⟩).pass
  obtain ⟨q,b⟩ := g.last k s
  change D.intrinsic p (R.base x) (R.base z) + D.intrinsic p (R.base z) w =
    D.intrinsic p (R.base x) w at b
  have hit : f ∈ T := ⟨q,(j.add path).mono ((add_le_add le_rfl (R.direct (r _ a) a).ge).trans_eq b)⟩
  have le : D.intrinsic p (R.base x) w ≤ D.intrinsic p (R.base x) (R.base z) := hi hit
  linarith only [l,b,le]

def OpenPatch (R : Rooms D p) (W : Set D.X) :=
  ∀ ⦃u v⦄, u ∈ W → v ∈ W → D.Direct p u v ∧ D.interval p u v ⊆ R.free

abbrev bank (R : Rooms D p) (W : Set D.X) := closure (R.base ⁻¹' W)

lemma OpenPatch.short (h : R.OpenPatch W) (a : x ∈ R.bank W) (b : y ∈ R.bank W) :
    R.Go x y (euclid (R.point x) (R.point y)) := by
  have m : (x,y) ∈ closure ((R.base ⁻¹' W) ×ˢ (R.base ⁻¹' W)) := by
    rw [closure_prod_eq]
    exact ⟨a,b⟩
  apply closure_minimal _ R.closed_direct m
  rintro ⟨u,v⟩ ⟨l,r⟩
  obtain ⟨e,g⟩ := h l r
  exact (free_pass g).mono e.le

theorem small (R : Rooms D p) (x : R.Flag) {A : Set R.Flag}
    (h : ∀ y, R.Go x y 0 → y ∈ interior A) :
    ∃ r > 0, ∀ ⦃y t⦄, R.Go x y t → t ≤ r → y ∈ A := by
  let U := {q : R.Flag × ℝ | q.1 ∉ interior A ∧ R.Go x q.1 q.2}
  have cl : IsClosed U := isOpen_interior.isClosed_compl.preimage continuous_fst |>.inter
    (R.closed_go.preimage (continuous_const.prodMk continuous_id))
  have v := isClosedMap_snd_of_compactSpace _ cl
  have ex : (0:ℝ) ∉ Prod.snd '' U := by
    rintro ⟨⟨y,t⟩,⟨w,z⟩,e⟩
    change t = 0 at e
    subst t
    exact w (h y z)
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (v.compl_mem_nhds ex)
  refine ⟨r/2,half_pos pos,fun y t go le => ?_⟩
  have l : t ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg go.nn]
    linarith
  apply interior_subset
  by_contra bad
  exact sub l ⟨(y,t),⟨bad,go⟩,rfl⟩

lemma flat (h : R.OpenPatch W) (member : ∀ y, R.Go x y 0 → y ∈ interior (R.bank W)) :
    R.sheet.FlatAt R.point x := by
  obtain ⟨r,pr,k⟩ := R.small x member
  exact ⟨_,pr,fun _ _ _ e f l => h.short (k e l) (k f l)⟩

lemma tag_near (R : Rooms D p) (x : R.Flag) : ∀ᶠ y in 𝓝 x, y.1 = x.1 := by
  apply IsOpen.mem_nhds (s := {y : R.Flag | y.1 = x.1}) _ rfl
  apply isOpen_sigma_iff.mpr
  intro i
  change IsOpen {_v : R.room i | i = x.1 }
  exact isOpen_const

lemma portal (h : R.sheet.shares x y) (e : R.base x = R.base y)
    {P : R.Flag → Prop}
    (step : ∀ u v, R.base u = R.base x → R.base v = R.base x →
      R.base x ∈ closure (R.room u.1 ∩ R.room v.1 ∩ R.free) → P u → P v)
    (a : P x) : P y := by
  obtain ⟨i,l,r⟩ := h
  let w : R.Flag := ⟨i,R.base x,inside l⟩
  have swap {u v : R.Flag} (hu : R.base u = R.base x) (hv : R.base v = R.base x)
      (h : R.Gate u.1 v.1 (R.base x)) : P u → P v := by
    rcases h with f|f
    · have uv : u = v := by
        rcases u with ⟨_,⟨_,_⟩⟩
        rcases v with ⟨_,⟨_,_⟩⟩
        cases f
        exact congrArg (Sigma.mk _) (Subtype.ext (hu.trans hv.symm))
      rw [uv]
      exact id
    exact step _ _ hu hv f
  apply swap (u := w) rfl e.symm (by rw [e]; exact r)
  refine swap (v := w) rfl rfl ?_ a
  rcases l with m|m
  · exact .inl m.symm
  exact .inr (by rw [Set.inter_comm (R.room x.1)]; exact m)

lemma zero_induction (e : R.Go x y 0) {P : R.Flag → Prop}
    (step : ∀ u v, R.base u = R.base x → R.base v = R.base x →
      R.base x ∈ closure (R.room u.1 ∩ R.room v.1 ∩ R.free) → P u → P v)
    (a : P x) : P y := by
  obtain ⟨_,_,h,m⟩ := e
  induction h with
  | nil => exact a
  | @step u v _ b old s ih =>
    have w := old.nn
    have n := euclid_laws.nn (R.point u) (R.point v)
    have j := equal_base (R := R) (old.pass.mono (by linarith))
    have k := equal_base (R := R) ((old.step s).pass.mono m)
    apply portal s (j.symm.trans k) (P := P) _ (ih (by linarith))
    rw [← j]
    exact step

end Rooms
end GP.Poly
end

/-! Cut the original triangles by the finitely many supporting lines of
the paid edges. Keep only pieces that are approached from points off all
these lines. Extra cuts create no obstruction to changing rooms. -/

noncomputable section
namespace GP.Poly
open Finset Filter Topology Mesh
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E] {D : Poly I} {p : I → Plane}
    {x y z : D.X} {a b : Plane}

lemma Direct.affine (g : D.Direct p x y) (s : D.Placed p) (m : z ∈ D.interval p x y)
    (a b : Plane) :
    D.intrinsic p x y * area2 a b (D.proj p z) =
      D.intrinsic p z y * area2 a b (D.proj p x) +
      D.intrinsic p x z * area2 a b (D.proj p y) := by
  have e := congrArg (det (b-a)) (g.project s.disk.conn m)
  rw [det_smul_right,det_smul_right,← area_diff,← area_diff] at e
  rw [s.disk.conn.distance m]
  linarith only [e]

lemma Direct.strict_side (g : D.Direct p x y) (s : D.Placed p)
    (m : D.OpenSeg p x y z) (l : 0 ≤ area2 a b (D.proj p x))
    (r : 0 < area2 a b (D.proj p y)) : 0 < area2 a b (D.proj p z) := by
  have k := (m.2.1.trans_le (s.disk.conn.order m.1))
  apply pos_of_mul_pos_right _ k.le
  rw [g.affine s m.1]
  exact add_pos_of_nonneg_of_pos (mul_nonneg m.2.2.le l) (mul_pos m.2.1 r)

lemma Direct.weak_side (g : D.Direct p x y) (s : D.Placed p)
    (m : z ∈ D.interval p x y) (l : 0 ≤ area2 a b (D.proj p x))
    (r : 0 ≤ area2 a b (D.proj p y)) : 0 ≤ area2 a b (D.proj p z) := by
  rcases s.cases m with h|h|h
  · exact h.symm ▸ l
  · exact h.symm ▸ r
  have k := (h.2.1.trans_le (s.disk.conn.order m))
  apply nonneg_of_mul_nonneg_right _ k
  rw [g.affine s m]
  exact add_nonneg (mul_nonneg h.2.2.le l) (mul_nonneg h.2.1.le r)

lemma continuous_area (a b : Plane) : Continuous (area2 a b) := by
  unfold area2 det
  simp only [PiLp.sub_apply]
  fun_prop

lemma Placed.off_line (s : D.Placed p) {i j k : I} (h : (i,j,k) ∈ D.T)
    (a b : Plane) (ne : a ≠ b) :
    ∃ x : D.X, x.val ∈ simplex {i,j,k} ∧ area2 a b (D.proj p x) ≠ 0 := by
  by_contra! no
  have u (v : I) (m : v ∈ ({i,j,k} : Finset I)) : area2 a b (p v) = 0 := by
    have g := s.disk.cell (cellT h) m
    rw [← D.proj_mark p (⟨v,g⟩ : D.V)]
    exact no _ (by simp [m])
  have ii := u i (by simp)
  have jj := u j (by simp)
  have kk := u k (by simp)
  exact ne (sub_eq_zero.mp (det_zero_both (independent_det (s.pos h).ne')
    (show det (b-a) (p j-p i) = 0 by rw [← area_diff,jj,ii,sub_self])
    (by rw [← area_diff,kk,ii,sub_self]))).symm

structure Cuts (D : Poly I) (p : I → Plane) (E : Type) where
  place : D.Placed p
  start : E → Plane
  last : E → Plane
  diff : ∀ e, start e ≠ last e
  free : Set D.X
  safe : ∀ x, (∀ e, area2 (start e) (last e) (D.proj p x) ≠ 0) → x ∈ free

namespace Cuts
variable (C : Cuts D p E)

abbrev ht (e : E) (x : D.X) := area2 (C.start e) (C.last e) (D.proj p x)
def inFront (σ : E → Bool) (e : E) := if σ e then C.start e else C.last e
def behind (σ : E → Bool) (e : E) := if σ e then C.last e else C.start e
abbrev val (σ : E → Bool) (e : E) (x : D.X) :=
  area2 (C.inFront σ e) (C.behind σ e) (D.proj p x)

omit [Fintype E] in
lemma ht_cont (e : E) : Continuous (C.ht e) :=
  (continuous_area _ _).comp (D.proj_cont p)

omit [Fintype E] in
lemma val_cont (σ : E → Bool) (e : E) : Continuous (C.val σ e) :=
  (continuous_area _ _).comp (D.proj_cont p)

omit [Fintype E] in
lemma val_eq (σ : E → Bool) (e : E) (x : D.X) :
    C.val σ e x = if σ e then C.ht e x else -C.ht e x := by
  unfold val inFront behind ht
  split
  · rfl
  exact area_reverse _ _ _

lemma generic {i j k : I} (h : (i,j,k) ∈ D.T) (U : Set D.X)
    (op : IsOpen U) (ex : ∃ x ∈ U, x.val ∈ simplex {i,j,k}) (F : Finset E) :
    ∃ x ∈ U, x.val ∈ simplex {i,j,k} ∧ ∀ e ∈ F, C.ht e x ≠ 0 := by
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨x,l,m⟩ := ex
    exact ⟨x,l,m,by simp⟩
  | @insert e F _ ih =>
    obtain ⟨x,u,m,k⟩ := ih
    by_cases t : C.ht e x = 0
    · obtain ⟨y,g,l⟩ := C.place.off_line h _ _ (C.diff e)
      have ne : x ≠ y := fun a => l (a ▸ t)
      have good : ∀ᶠ w in 𝓝 x, w ∈ U ∧ ∀ j ∈ F, C.ht j w ≠ 0 := by
        refine (show ∀ᶠ w in 𝓝 x, w ∈ U from op.mem_nhds u).and (Filter.eventually_all.mpr (fun j => ?_))
        by_cases f : j ∈ F
        · exact ((C.ht_cont j).continuousAt.eventually_ne (k j f)).mono (fun _ a _ => a)
        exact .of_forall (fun _ g => (f g).elim)
      obtain ⟨w,a,b,r⟩ := C.place.next_point ne good
      refine ⟨w,b,C.place.in_cell (cellT h) m g a.1,fun f d => ?_⟩
      rcases mem_insert.mp d with rfl|n
      · have dir : D.Direct p x y := Hop.direct C.place.disk.conn ⟨_,cellT h,m,g⟩ p
        have q := dir.affine C.place a.1 (C.start f) (C.last f)
        intro j
        unfold ht at j t
        rw [j,t,mul_zero,mul_zero,zero_add] at q
        exact (mul_ne_zero a.2.1.ne' l) q.symm
      exact r _ n
    exact ⟨x,u,m,fun j n => (mem_insert.mp n).elim (fun f => f.symm ▸ t) (k j)⟩

abbrev Idx (_C : Cuts D p E) := D.cells × (E → Bool)
def region (i : C.Idx) := {x : D.X | x.val ∈ simplex i.1.val ∧ ∀ e, 0 ≤ C.val i.2 e x}
def core (i : C.Idx) := {x : D.X | x.val ∈ simplex i.1.val ∧ ∀ e, 0 < C.val i.2 e x}
def room (i : C.Idx) := {x | x ∈ C.region i ∧ (C.core i).Nonempty}
lemma cover (x : D.X) : ∃ i, x ∈ C.room i := by
  obtain ⟨i,j,k,h,m,_⟩ := C.place.face x.property
  let U := {w : D.X | ∀ e, C.ht e x ≠ 0 → 0 < C.ht e x * C.ht e w}
  have op : IsOpen U := by
    simp only [U,Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun e => isOpen_iInter_of_finite (fun _ =>
      isOpen_lt continuous_const (continuous_const.mul (C.ht_cont e))))
  obtain ⟨y,l,n,g⟩ := C.generic h U op ⟨x,fun _ t => mul_self_pos.mpr t,m⟩ univ
  let σ := fun e => decide (0 < C.ht e y)
  refine ⟨(⟨_,cellT h⟩,σ),⟨m,fun e => ?_⟩,y,n,fun e => ?_⟩
  · change 0 ≤ C.val σ e x
    rw [C.val_eq]
    simp only [σ,decide_eq_true_eq]
    split
    · by_contra! bad
      exact (l e bad.ne).not_ge (mul_nonpos_of_nonpos_of_nonneg bad.le (by positivity))
    · rw [neg_nonneg]
      by_contra! bad
      exact (l e bad.ne').not_ge (mul_nonpos_of_nonneg_of_nonpos bad.le (by exact le_of_not_gt (by assumption)))
  · change 0 < C.val σ e y
    rw [C.val_eq]
    simp only [σ,decide_eq_true_eq]
    split
    · assumption
    exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt (by assumption)) (g e (mem_univ _)))

omit [Fintype E] in
lemma closed (i : C.Idx) : IsClosed (C.room i) := by
  have a : IsClosed (C.region i) := by
    change IsClosed ((Subtype.val ⁻¹' simplex i.1.val) ∩ {x : D.X | ∀ e, 0 ≤ C.val i.2 e x})
    apply IsClosed.inter ((compact_simplex i.1.val).isClosed.preimage continuous_subtype_val)
    simp only [Set.ofPred_forall]
    exact isClosed_iInter (fun e => isClosed_le continuous_const (C.val_cont i.2 e))
  exact a.inter (isClosed_const (p := (C.core i).Nonempty))

omit [Fintype E] in
lemma direct {i : C.Idx} (u : x ∈ C.room i) (v : y ∈ C.room i) : D.Direct p x y :=
  Hop.direct C.place.disk.conn ⟨_,i.1.property,u.1.1,v.1.1⟩ p

omit [Fintype E] in
lemma convex {i : C.Idx} (u : x ∈ C.room i) (v : y ∈ C.room i) (m : z ∈ D.interval p x y) :
    z ∈ C.room i :=
  ⟨⟨C.place.in_cell i.1.property u.1.1 v.1.1 m,
    fun e => (C.direct u v).weak_side C.place m (u.1.2 e) (v.1.2 e)⟩,u.2⟩

def atlas : Rooms D p where
  place := C.place
  F := C.Idx
  room := C.room
  closed := C.closed
  cover := C.cover
  direct := fun _ _ _ => C.direct
  convex := fun _ _ _ _ => C.convex
  free := C.free

omit [Fintype E] in
lemma core_main {i : C.Idx} (u : x ∈ C.core i) :
    x ∈ C.room i ∧ x ∈ C.free ∧ ∀ e, C.ht e x ≠ 0 := by
  have g : ∀ e, C.ht e x ≠ 0 := by
    intro e t
    have a := u.2 e
    rw [C.val_eq,t,neg_zero,ite_self] at a
    exact lt_irrefl _ a
  exact ⟨⟨⟨u.1,fun e => (u.2 e).le⟩,x,u⟩,C.safe x g,g⟩

omit [Fintype E] in
lemma near_core {i : C.Idx} (u : x ∈ C.room i) {P : D.X → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) : ∃ y ∈ C.core i, P y := by
  obtain ⟨w,m⟩ := u.2
  by_cases e : x = w
  · subst w
    exact ⟨_,m,h.self_of_nhds⟩
  obtain ⟨y,k,l⟩ := C.place.next_point e h
  have g := C.direct u (C.core_main m).1
  exact ⟨y,⟨C.place.in_cell i.1.property u.1.1 m.1 k.1,
    fun e => g.strict_side C.place k (u.1.2 e) (m.2 e)⟩,l⟩

end Cuts
end GP.Poly
end

/-! A local sector bounded by two lines of the subdivision. The two
lines may coincide, in which case the sector is a half plane. -/

noncomputable section
namespace GP.Poly
open Filter Topology
open scoped Classical
variable {I E : Type} [Fintype I] [Fintype E] {D : Poly I} {p : I → Plane}
  {x y z : D.X} {u v : Plane}

abbrev crossAt (D : Poly I) (p : I → Plane) (x : D.X) (u : Plane) (y : D.X) :=
  det u (D.proj p y - D.proj p x)

lemma cross_area (x : D.X) (p : I → Plane) (u : Plane) :
    D.crossAt p x u = area2 (D.proj p x) (D.proj p x+u) ∘ D.proj p := by
  ext y
  simp [crossAt,area2]

lemma cross_value (x : D.X) (p : I → Plane) (u : Plane) (y : D.X) :
    D.crossAt p x u y = area2 (D.proj p x) (D.proj p x+u) (D.proj p y) :=
  congrFun (cross_area _ _ _) y

def wedge (D : Poly I) (p : I → Plane) (x : D.X) (u v : Plane) : Set D.X :=
  {y | 0 < D.crossAt p x u y ∧ 0 < D.crossAt p x v y}

def solid (D : Poly I) (p : I → Plane) (x : D.X) (u v : Plane) : Set D.X :=
  {y | 0 ≤ D.crossAt p x u y ∧ 0 ≤ D.crossAt p x v y}

lemma Direct.in_wedge {q : D.X} (h : D.Direct p x y) (g : D.Placed p)
    (m : x ∈ D.wedge p q u v) (n : y ∈ D.wedge p q u v)
    (k : z ∈ D.interval p x y) : z ∈ D.wedge p q u v := by
  rcases g.cases k with rfl|rfl|l
  · exact m
  · exact n
  unfold wedge at *
  simp only [Set.mem_ofPred_eq,cross_value] at m n ⊢
  exact ⟨h.strict_side g l m.1.le n.1,h.strict_side g l m.2.le n.2⟩

lemma Rooms.patch {R : Rooms D p} (smooth : ¬ Corner x.val)
    {W : Set D.X}
    (conv : ∀ ⦃u v⦄, u ∈ W → v ∈ W → D.Direct p u v → D.interval p u v ⊆ W)
    (free : ∀ᶠ y in 𝓝 x, y ∈ W → y ∈ R.free) :
    ∃ U ∈ 𝓝 x, R.OpenPatch (U ∩ W) := by
  obtain ⟨r,pr,h⟩ := R.place.local_dist x smooth
  obtain ⟨s,ps,m⟩ := R.place.ball x free
  let t := min r (s/3)
  have pt : 0 < t := lt_min pr (by linarith)
  have l := R.place.disk.conn.laws p
  refine ⟨{y | D.intrinsic p x y < t},
    (isOpen_lt (R.place.disk.conn.continuous_left p x) continuous_const).mem_nhds
      (show D.intrinsic p x x < t from (l.refl x).trans_lt pt),?_⟩
  rintro a b ⟨ha,u⟩ ⟨hb,v⟩
  change D.intrinsic p x a < t at ha
  change D.intrinsic p x b < t at hb
  have f : D.Direct p a b := h _ _ (ha.trans_le (min_le_left _ _)) (hb.trans_le (min_le_left _ _))
  refine ⟨f,fun z e => m _ ?_ (conv u v f e)⟩
  linarith only [l.tri x a z,l.tri a x b,l.symm a x,R.place.disk.conn.order e,
    ha,hb,show t ≤ s/3 from min_le_right _ _]

lemma Rooms.unobstructed {R : Rooms D p} {q : R.Flag}
    (smooth : ¬ Corner (R.base q).val) (free : R.free ∈ 𝓝 (R.base q)) :
    R.sheet.FlatAt R.point q := by
  obtain ⟨U,h,g⟩ := patch (R := R) (W := Set.univ) smooth (fun _ _ _ _ _ => Set.subset_univ _)
    ((show ∀ᶠ y in 𝓝 (R.base q), y ∈ R.free from free).mono (fun _ l _ => l))
  apply flat g
  intro y e
  apply mem_interior_iff_mem_nhds.mpr
  have l : U ∩ Set.univ ∈ 𝓝 (R.base y) := by rw [← equal_base e,Set.inter_univ];exact h
  exact Filter.mem_of_superset (R.base_cont.continuousAt l) subset_closure

namespace Cuts
variable {C : Cuts D p E}
def Line (C : Cuts D p E) (x : D.X) (u : Plane) :=
  ∃ e t, t ≠ (0:ℝ) ∧ ∀ y, D.crossAt p x u y = t * C.ht e y

structure Sector (C : Cuts D p E) (x : D.X) (u v : Plane) : Prop where
  first : C.Line x u
  second : C.Line x v
  free : ∀ᶠ y in 𝓝 x, y ∈ D.wedge p x u v → y ∈ C.free
  bound : ∀ᶠ y in 𝓝 x, y ∈ D.solid p x u v → y ∈ C.free → y ∈ D.wedge p x u v

omit [Fintype E] in
lemma Line.neg (l : C.Line x u) : C.Line x (-u) := by
  obtain ⟨e,t,n,h⟩ := l
  exact ⟨e,-t,neg_ne_zero.mpr n,fun y => by
    rw [crossAt,det_neg_left,neg_mul,← h]⟩

omit [Fintype E] in
lemma Line.scale (l : C.Line x u) {t : ℝ} (n : t ≠ 0) : C.Line x (t • u) := by
  obtain ⟨e,b,z,h⟩ := l
  exact ⟨e,t*b,mul_ne_zero n z,fun y => by
    rw [crossAt,det_smul_left,mul_assoc,← h]⟩

omit [Fintype E] in
lemma Line.test (l : C.Line x u) {i : C.Idx} (a : y ∈ C.room i) (b : z ∈ C.room i)
    (m : 0 < D.crossAt p x u y) : 0 ≤ D.crossAt p x u z := by
  obtain ⟨e,t,n,h⟩ := l
  have g := a.1.2 e
  have f := b.1.2 e
  rw [C.val_eq] at g f
  rw [h] at m ⊢
  by_cases q : i.2 e = true
  · rw [ite_eq_left q] at g f
    exact mul_nonneg (pos_of_mul_pos_left m g).le f
  · rw [ite_eq_right q,neg_nonneg] at g f
    exact mul_nonneg_of_nonpos_of_nonpos (by
      by_contra! bad
      exact m.not_ge (mul_nonpos_of_nonneg_of_nonpos bad.le g)) f

omit [Fintype E] in
lemma Line.core (l : C.Line x u) {i : C.Idx} (a : y ∈ C.core i) : D.crossAt p x u y ≠ 0 := by
  obtain ⟨e,t,n,h⟩ := l
  rw [h]
  exact mul_ne_zero n ((C.core_main a).2.2 _)

def Faces (C : Cuts D p E) (x : D.X) (u v : Plane) (i : C.Idx) :=
  ∃ y ∈ C.room i, y ∈ D.wedge p x u v

namespace Sector
variable (h : C.Sector x u v)
include h

omit [Fintype E] in
lemma weak {i : C.Idx} (f : C.Faces x u v i) : C.room i ⊆ D.solid p x u v := by
  obtain ⟨_,a,b⟩ := f
  exact fun _ k => ⟨h.first.test a k b.1,h.second.test a k b.2⟩

omit [Fintype E] in
lemma strong {i : C.Idx} (f : C.Faces x u v i) : C.core i ⊆ D.wedge p x u v := by
  intro y a
  have m := h.weak f (C.core_main a).1
  exact ⟨lt_of_le_of_ne m.1 (h.first.core a).symm,lt_of_le_of_ne m.2 (h.second.core a).symm⟩

omit [Fintype E] in
lemma carry {i j : C.Idx} (f : C.Faces x u v i)
    (eq : x ∈ closure (C.room i ∩ C.room j ∩ C.free)) : C.Faces x u v j := by
  obtain ⟨y,⟨⟨a,b⟩,d⟩,w⟩ := (mem_closure_iff_frequently.mp eq).and_eventually h.bound |>.exists
  exact ⟨_,b,w (h.weak f a) d⟩

lemma inside {U : Set D.X} (op : IsOpen U) {q : C.atlas.Flag} (m : C.atlas.base q ∈ U)
    (f : C.Faces x u v q.1) : q ∈ interior (C.atlas.bank (U ∩ D.wedge p x u v)) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [C.atlas.tag_near q,(op.preimage C.atlas.base_cont).mem_nhds m] with r e l
  have k : C.Faces x u v r.1 := e.symm ▸ f
  obtain ⟨i,⟨y,a⟩⟩ := r
  apply mem_closure_iff_frequently.mpr
  intro bad
  have g := continuous_sigmaMk (σ := fun j => ↥(C.atlas.room j)) (i := i)
  have b := (g.tendsto (⟨y,a⟩ : C.atlas.room i)).eventually bad
  obtain ⟨S,hS,hc⟩ := (mem_nhds_subtype _ _ _).mp b
  obtain ⟨z,j,hz,t⟩ := C.near_core a ((show ∀ᶠ w in 𝓝 y, w ∈ U from op.mem_nhds (show y ∈ U from l)).and
    (show ∀ᶠ w in 𝓝 y, w ∈ S from hS))
  exact hc (a := (⟨z,(C.core_main j).1⟩ : C.atlas.room i)) t ⟨hz,h.strong k j⟩

lemma near {q : C.atlas.Flag} (e : C.atlas.base q = x) (f : C.Faces x u v q.1)
    {r : C.atlas.Flag} (m : C.atlas.Go q r 0) : C.Faces x u v r.1 := by
  subst x
  exact Rooms.zero_induction m (P := fun z => C.Faces (C.atlas.base q) u v z.1)
    (fun _ _ _ _ k a => h.carry a k) f

lemma flat {q : C.atlas.Flag} (e : C.atlas.base q = x) (f : C.Faces x u v q.1)
    (smooth : ¬ Corner x.val) : C.atlas.sheet.FlatAt C.atlas.point q := by
  obtain ⟨U,o,g⟩ := Rooms.patch (R := C.atlas) smooth
    (fun _ _ m n a _ k => a.in_wedge C.place m n k) h.free
  apply Rooms.flat g
  intro y m
  apply interior_mono (closure_mono (Set.preimage_mono (Set.inter_subset_inter_left _
    (show interior U ⊆ U from interior_subset))))
  apply h.inside isOpen_interior _ (h.near e f m)
  rw [← Rooms.equal_base m,e]
  exact mem_interior_iff_mem_nhds.mpr o

end Sector
end Cuts
end GP.Poly
end
