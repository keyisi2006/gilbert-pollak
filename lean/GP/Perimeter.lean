module

public import GP.Extremum

/-!
# 空弦与边界最短路

把一条指定弦放进剖分后，若开弦避开付费树，整棵树就能放在一侧。
选定一个叶子，沿树从一岸绕到另一岸。边界弧长给出路径下界，单边权重保证每条边都能走到。
-/

@[expose] public section

/-! Prescribing a chord by a rank-one quadratic lifting.
The interpolated height must vanish along the chord. In particular no
triangle can meet its open part on the edge opposite the initial vertex. -/

noncomputable section
namespace GP

def cylinder (x y z : Plane) := (area2 x y z)^2

lemma cross_affine (x y a b c d : Plane) :
    area2 b c d * area2 x y a + area2 d a b * area2 x y c =
      area2 c d a * area2 x y b + area2 a b c * area2 x y d := by
  have h := congrArg (det (y-x)) (cross_vec a b c d)
  simp only [det_add_right,det_smul_right] at h
  have k (z) : area2 x y z = det (y-x) z - det (y-x) x := det_sub_right _ _ _
  rw [k a,k b,k c,k d]
  linear_combination h - det (y-x) x * cross_sum a b c d

lemma weighted_sq (a b u v : ℝ) :
    (u+v) * (u*a^2 + v*b^2) = (u*a + v*b)^2 + u*v*(a-b)^2 := by ring

lemma cylinder_product (x y a b c d : Plane) :
    (area2 b c d + area2 d a b) * gap (cylinder x y) a b c d =
    area2 b c d * area2 d a b * (area2 x y a - area2 x y c)^2 -
    area2 c d a * area2 a b c * (area2 x y b - area2 x y d)^2 := by
  unfold gap cylinder
  rw [mul_sub,weighted_sq,cross_sum,weighted_sq,cross_affine]
  ring

lemma cylinder_flips (x y : Plane) : Flippable (cylinder x y) := by
  intro a b c d l r h
  have total : 0 < area2 b c d + area2 d a b := by rw [cross_sum];exact add_pos r l
  have k := mul_pos total h
  rw [cylinder_product] at k
  have pos := (mul_nonneg (mul_pos r l).le (sq_nonneg _)).trans_lt (sub_pos.mp k)
  have pair := pos_of_mul_pos_left pos (sq_nonneg _)
  rcases (mul_pos_iff.mp pair) with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨l,u,r,v⟩
  linarith

namespace Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane} {a b : D.V}

lemma Legal.zero_line (g : D.Placed p) (f : D.Clear p (D.mark a) (D.mark b))
    (h : D.Legal p (cylinder (p a) (p b))) {w : D.X} (m : w ∈ D.interval p (D.mark a) (D.mark b))
    {i : I} (e : 0 < w.val i) : area2 (p a) (p b) (p i) = 0 := by
  let φ := cylinder (p a) (p b)
  have bound := g.maximum f (height_cont D p φ) (h.convex g) (t := 0)
    (by simp [interp_mark,φ,cylinder]) m
  have low : w.val i * φ (p i) ≤ height p φ w.val :=
    single_le_sum (f := fun j => w.val j * φ (p j))
      (fun j _ => mul_nonneg ((g.disk.support w.property).1 j) (sq_nonneg _)) (mem_univ i)
  have h0 : φ (p i) ≤ 0 := nonpos_of_mul_nonpos_right
    (low.trans (by simpa [interp_mark,φ,cylinder] using bound)) e
  exact sq_eq_zero_iff.mp (le_antisymm h0 (sq_nonneg _))

theorem Legal.chord (g : D.Placed p) (ne : a ≠ b)
    (f : D.Clear p (D.mark a) (D.mark b)) (h : D.Legal p (cylinder (p a) (p b))) :
    s(a.val,b.val) ∈ D.E := by
  apply g.edge_of_hop _ (Subtype.val_injective.ne ne)
  by_contra far
  obtain ⟨w,m,hit,_,i,j,k,q⟩ := g.exit_star f far
  obtain ⟨_,ia,ja,_⟩ := mem_crossings.mp k
  obtain ⟨u,v,t,d⟩ := g.star_face hit
  have zero : w.val a.val = 0 := q.2.2 _ (by simp [ia.symm,ja.symm])
  have side : w.val ∈ simplex {u,v} := by
    refine ⟨d.1,d.2.1,fun x l => ?_⟩
    by_cases e : x = a.val
    · exact e.symm ▸ zero
    exact d.2.2 _ (by simp at l ⊢;tauto)
  obtain ⟨pos,pt⟩ := pair_positive side (f w m)
  have nz : p b - p a ≠ 0 := by
    have dir := f.direct g
    rw [Direct,proj_mark,proj_mark] at dir
    exact norm_pos_iff.mp ((g.apart _ _ ne).trans_eq dir)
  obtain ⟨r,e⟩ := det_zero_span nz (h.zero_line g f m.1 pos)
  have l := h.zero_line g f m.1 pt
  have z := g.pos t
  change 0 < det (p u - p a) (p v - p a) at z
  rw [e,det_smul_left,show det (p b - p a) (p v - p a) = 0 from l,mul_zero] at z
  exact z.false

theorem Placed.prescribe (g : D.Placed p) (ne : a ≠ b)
    (f : D.Clear p (D.mark a) (D.mark b)) :
    ∃ H, SameBoundary D H p ∧ s(a.val,b.val) ∈ H.E := by
  obtain ⟨H,m,h⟩ := g.adapt (cylinder_flips (p a) (p b))
  obtain ⟨s⟩ := m.same
  let i : H.V := ⟨a.val,m.labels ▸ a.property⟩
  let j : H.V := ⟨b.val,m.labels ▸ b.property⟩
  have k := s.lift_clear f
  rw [s.up_mark (i := a) (j := i) rfl,s.up_mark (i := b) (j := j) rfl] at k
  have ij : i ≠ j := fun e => ne (Subtype.ext (show i.val = j.val from congrArg Subtype.val e))
  exact ⟨H,m,Legal.chord s.map.new ij k h⟩

/-- 一次切割的一侧。把这侧的两点放回原盘，内在距离保持不变。
L 也允许退化成一条边，以便处理从三角形剪去最后一片的情形。 -/
structure Retile.CutSide {D H : Poly I} (s : Retile D H p) (L : Poly I) : Prop where
  disk : L.Disk
  sub : L ≤ H
  fewer : L.V.card < D.V.card
  dist : ∀ ⦃x y : D.X⦄, L.At (s.up x).val → L.At (s.up y).val →
    L.cost p (s.up x).val (s.up y).val = D.intrinsic p x y

lemma Hinge.cut_side {H L R : Poly I} {i j : I} (h : Hinge L R i j)
    (s : Retile D H p) (eq : H = L ⊔ R) (lt : L.V.card < D.V.card) :
    s.CutSide L :=
  ⟨h.l.disk,(h.left_holds s.map.new eq).sub,lt,
    fun _ _ l r => (h.dist s.map.new eq l r).trans (s.dist _ _)⟩

/-- 内弦切割引理。先等距地重新剖分，使弦成为整条边。
沿边拆开得到两个盘，分别保留两侧的原顶点和内在距离。
构造指定边使用附录中的凸高度引理，与后面构造 Delaunay 剖分共用翻边证明。 -/
theorem Placed.cut_chord (g : D.Placed p) (ne : a ≠ b)
    (f : D.Clear p (D.mark a) (D.mark b))
    (left : ¬D.Free a.val b.val) (right : ¬D.Free b.val a.val) :
    ∃ (H L R : Poly I) (s : Retile D H p),
      D.V = H.V ∧ Hinge L R a.val b.val ∧ H = L ⊔ R ∧ s.CutSide L ∧ s.CutSide R := by
  obtain ⟨H,u,e⟩ := g.prescribe ne f
  obtain ⟨s⟩ := u.same
  obtain ⟨L,R,h,eq⟩ := s.map.new.disk.cut e
  have l : ¬H.Free a.val b.val := fun m => left (u.free m)
  have r : ¬H.Free b.val a.val := fun m => right (u.free m)
  have lt := h.sizes (eq ▸ l) (eq ▸ r)
  exact ⟨H,L,R,s,u.labels,h,eq,h.cut_side s eq (by rw [u.labels,eq];exact lt.1),
    h.symm.cut_side s (eq.trans (sup_comm _ _)) (by rw [u.labels,eq];exact lt.2)⟩

end Poly
end GP
end

/-! An empty chord separates the region. A connected paid tree cannot
use both sides: any vertex on the chord is a leaf. -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Mesh
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    {D H L R : Poly I} {p : I → Plane} {A : Barrier D p V E} {a b : D.V}

theorem together (A : Barrier D p V E) (P Q : V → Prop)
    (both : ∀ v, P v → Q v → A.atV v ∈ A.marks)
    (each : ∀ e, P (A.N.src e) ∧ P (A.N.dst e) ∨ Q (A.N.src e) ∧ Q (A.N.dst e)) :
    (∀ v, P v) ∨ ∀ v, Q v := by
  let left (e) := P (A.N.src e) ∧ P (A.N.dst e)
  have agree {v i j} (l : A.N.Touch v i) (r : A.N.Touch v j)
      (h : left i) : left j := by
    by_contra no
    have t := (each j).resolve_left no
    have p : P v := l.elim (fun m => m ▸ h.1) (fun m => m ▸ h.2)
    have q : Q v := r.elim (fun m => m ▸ t.1) (fun m => m ▸ t.2)
    exact no (A.single (both _ p q) l r ▸ h)
  choose e t using A.incidence
  have fix {v i} (m : A.N.Touch v i) : left (e v) = left i :=
    propext ⟨agree (t v) m,agree m (t v)⟩
  have all := A.tree.conn.const (fun v => left (e v))
    (fun i => (fix (.inl (rfl : A.N.src i = _))).trans (fix (.inr rfl)).symm)
  by_cases l : ∀ v, left (e v)
  · exact .inl fun v => (t v).elim (fun m => m ▸ (l v).1) (fun m => m ▸ (l v).2)
  push Not at l
  obtain ⟨v,h⟩ := l
  refine .inr fun w => ?_
  have q := (each (e w)).resolve_left (show ¬left (e w) from all v w ▸ h)
  exact (t w).elim (fun m => m ▸ q.1) (fun m => m ▸ q.2)

lemma Vacant.meeting (h : A.Vacant (D.mark a) (D.mark b))
    (s : Retile D H p) (lab : D.V = H.V) (edge : s(a.val,b.val) ∈ H.E)
    (x : H.X) (m : x.val ∈ simplex {a.val,b.val}) (w : s.map.down x ∈ A.wall) :
    s.map.down x ∈ A.marks := by
  let i : H.V := ⟨a.val,lab ▸ a.property⟩
  let j : H.V := ⟨b.val,lab ▸ b.property⟩
  have e : x ∈ H.interval p (s.up (D.mark a)) (s.up (D.mark b)) := by
    rw [s.up_mark (i := a) (j := i) rfl,s.up_mark (i := b) (j := j) rfl]
    exact s.map.new.on_pair edge m p
  rcases A.place.cases (s.on_interval e) with l|l|l
  · exact l.symm ▸ A.cover _ ⟨a.val,rfl⟩
  · exact l.symm ▸ A.cover _ ⟨b.val,rfl⟩
  exact ((h.2 _ l).2 w).elim

theorem Vacant.one_side (h : A.Vacant (D.mark a) (D.mark b))
    (s : Retile D H p) (lab : D.V = H.V) (u : Hinge L R a.val b.val) (eq : H = L ⊔ R) :
    (∀ v, L.At (s.up (A.atV v)).val) ∨ (∀ v, R.At (s.up (A.atV v)).val) := by
  have g := s.map.new
  have edge : s(a.val,b.val) ∈ H.E := by rw [eq];exact mem_union_left _ u.l.free.1
  let P (v : V) := L.At (s.up (A.atV v)).val
  let Q (v : V) := R.At (s.up (A.atV v)).val
  have cover (v : V) : P v ∨ Q v := by
    have t := (s.up (A.atV v)).property
    exact at_sup.mp (show (L ⊔ R).At (s.up (A.atV v)).val from eq ▸ t)
  have hit (e : E) (x : H.X) (m : x ∈ H.interval p (s.up (A.src e)) (s.up (A.dst e)))
      (k : x.val ∈ simplex {a.val,b.val}) :
      (P (A.N.src e) ∧ Q (A.N.src e)) ∨ (P (A.N.dst e) ∧ Q (A.N.dst e)) := by
    have paid := s.on_interval m
    have mark := h.meeting s lab edge x k (Set.mem_iUnion.mpr ⟨e,paid⟩)
    rcases A.place.cases paid with l|l|l
    · have j := (congrArg s.up l).symm.trans (s.up_down x)
      left
      change L.At (s.up (A.src e)).val ∧ R.At (s.up (A.src e)).val
      rw [j];exact ⟨u.left k,u.right k⟩
    · have j := (congrArg s.up l).symm.trans (s.up_down x)
      right
      change L.At (s.up (A.dst e)).val ∧ R.At (s.up (A.dst e)).val
      rw [j];exact ⟨u.left k,u.right k⟩
    exact ((A.open_edge _ _ l).1 mark).elim
  apply A.together P Q
  · intro v l r
    have k := h.meeting s lab edge _ (u.both l r) (by rw [s.down_up];exact A.vertex v)
    rwa [s.down_up] at k
  intro e
  rcases cover (A.N.src e) with l|l <;> rcases cover (A.N.dst e) with r|r
  · exact .inl ⟨l,r⟩
  · obtain ⟨x,m,k⟩ := g.seam (x := s.up (A.src e)) (y := s.up (A.dst e)) u eq l r
    exact (hit e x m k).symm.imp (fun q => ⟨l,q.1⟩) (fun q => ⟨q.2,r⟩)
  · obtain ⟨x,m,k⟩ := g.seam (x := s.up (A.dst e)) (y := s.up (A.src e)) u eq r l
    exact (hit e x (g.disk.conn.reverse_interval m) k).imp (fun q => ⟨q.1,r⟩) (fun q => ⟨l,q.2⟩)
  exact .inr ⟨l,r⟩

end GP.Poly.Barrier
end

/-! At minimal size an empty chord cannot cut off a region. The paid
tree would fit isometrically in the smaller region on the other side. -/

noncomputable section
namespace GP
open Finset Poly
open scoped Classical

def Poly.Barrier.OnlySides {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    {D : Poly I} {p : I → Plane} (A : Barrier D p V E) :=
  ∀ i j : D.V, i ≠ j → A.Vacant (D.mark i) (D.mark j) → D.Free i.val j.val ∨ D.Free j.val i.val

namespace Chroma
variable {I J : Type} [Fintype I] [Fintype J] {D H L U : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ} {T : Network (space D p k)} {a b : I}

lemma Peak.prune (t : Peak D p c k o B R) (sm : Smaller I D.V.card) (g : Best T)
    (s : Retile D H p) (labels : D.V = H.V) (side : s.CutSide L)
    (fits : ∀ v, L.At (s.up (loc T v)).val) : False := by
  have conn := side.disk.conn
  have sub := side.sub
  have small := sm side.disk (s.map.new.pos.weak.sub sub) side.fewer
  let r : L.V → D.V := fun i => ⟨i.val,s.old ⟨_,sub.1 i.property⟩⟩
  have back (i : L.V) :
      s.up (D.mark (r i)) = H.mark ⟨i.val,sub.1 i.property⟩ := s.up_mark rfl
  have short (i j : L.V) : (D.obj p).dist (r i) (r j) ≤ (L.obj p).dist i j := by
    change D.intrinsic p (D.mark _) (D.mark _) ≤ L.intrinsic p (L.mark i) (L.mark j)
    have h (i : L.V) : (s.up (D.mark (r i))).val = basis i.val :=
      congrArg Subtype.val (back i)
    rw [← side.dist (x := D.mark (r i)) (y := D.mark (r j))
      (by rw [h];exact at_basis i.property) (by rw [h];exact at_basis j.property),h,h]
    exact (cost_proj L p (L.mark i) (L.mark j)).le
  have pos (i : J) : (s.up (loc T (T.m i))).val = basis (k i).val := by
    rw [at_mark,s.up_mark (i := k i) (j := ⟨_,labels ▸ (k i).property⟩) rfl]
  have mem (i : J) : (k i).val ∈ L.V := by
    have m := side.disk.support (fits (T.m i))
    rw [pos,basis_mem] at m
    exact m
  let l : J → L.V := fun i => ⟨_,mem i⟩
  let y : T.V → L.X := fun v => ⟨_,fits v⟩
  let A : Network (space L p l) := ⟨T.V,T.E,T.N,T.conn,y,T.m,funext fun i => Subtype.ext (pos i)⟩
  have m : A.length = T.length := by
    refine sum_congr rfl fun e _ => ?_
    change L.intrinsic p (y (T.N.src e)) (y (T.N.dst e)) = _
    rw [← cost_proj]
    exact side.dist (fits _) (fits _)
  have w := (small J l ⟨o⟩).mono
    ((Marked.S_le (Z := space L p l) (conn.laws p) A).trans_eq (m.trans g.value))
  exact t.fail (w.map (d := (D.obj p).dist) r (fun _ _ => (t.disk.conn.laws p).nn _ _) short)

theorem Peak.only_sides (t : Peak D p c k o B R) (sm : Smaller I D.V.card) (g : Best T)
    (doors : Set D.X) (m : doors ⊆ Set.range D.mark) :
    (g.fence doors m).OnlySides := by
  intro i j ne vac
  by_contra! n
  obtain ⟨H,L,R,s,labels,h,eq,left,right⟩ := g.toPlaced.cut_chord ne vac.clear n.1 n.2
  rcases vac.one_side s labels h eq with l|r
  · exact t.prune sm g s labels left l
  exact t.prune sm g s labels right r

end Chroma
end GP
end

/-! The last triangle has an exposed tip. A full tree which needs
this triangle uses its tip as a leaf, by the maximum principle for
the linear height above the opposite edge. -/

noncomputable section
namespace GP.Poly
open Finset Mesh Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
  {D L : Poly I} {p : I → Plane} {a b c : I} {x : D.X}

structure Tip (D L : Poly I) (a b c : I) : Prop where
  part : L.Disk
  side : L.Free a b
  fresh : c ∉ L.V
  eq : D = L ⊔ tri a b c

omit [Fintype I] in
lemma Placed.tip (g : D.Placed p) : ∃ L a b c, Tip D L a b c := by
  obtain ⟨_,_,t⟩ := g.disk
  cases t with
  | edge =>
    have m := g.many
    rw [rod_V] at m
    exact ((not_lt_of_ge (m.trans card_le_two)) (by decide)).elim
  | ear u f _ n => exact ⟨_,_,_,_,u.disk,f,n,rfl⟩

namespace Tip
variable (t : Tip D L a b c)
include t

omit [Fintype I] in
lemma hinge : Hinge L (tri a b c) a b := t.part.ear_meet t.side t.fresh

omit [Fintype I] in
lemma triangle : (a,b,c) ∈ D.T := by rw [t.eq];simp

omit [Fintype I] in
lemma mem : c ∈ D.V := by rw [t.eq];simp

omit [Fintype I] in
lemma fewer : L.V.card < D.V.card := by
  rw [t.eq,ear_V t.part t.side.1,card_insert_of_notMem t.fresh]
  omega

lemma face (g : D.Placed p) (out : ¬L.At x.val) : x.val ∈ simplex {a,b,c} := by
  obtain ⟨l,r,u⟩ := g.disk.distinct t.triangle
  exact (at_tri l r u).mp ((at_sup.mp (show (L ⊔ tri a b c).At x.val from t.eq ▸ x.property)).resolve_left out)

lemma height (g : D.Placed p) (out : ¬L.At x.val) :
    0 < area2 (p a) (p b) (D.proj p x) := by
  obtain ⟨l,r,u⟩ := g.disk.distinct t.triangle
  have m := t.face g out
  have z : 0 < x.val c := by
    apply lt_of_le_of_ne (show 0 ≤ x.val c from m.1 c)
    intro e
    apply out
    apply t.hinge.left
    refine ⟨m.1,m.2.1,fun j n => ?_⟩
    by_cases q : j = c
    · exact q.symm ▸ e.symm
    exact m.2.2 _ (by simp at n ⊢;tauto)
  exact (mul_pos z (g.pos t.triangle)).trans_eq (weights p l r u m).2.2.symm

lemma bottom (g : D.Placed p) (m : x.val ∈ simplex {a,b}) :
    area2 (p a) (p b) (D.proj p x) = 0 := by
  obtain ⟨l,r,u⟩ := g.disk.distinct t.triangle
  have n : x.val ∈ simplex {a,b,c} := simplex_sub (by intro i; simp;tauto) m
  have h := (weights p l r u n).2.2
  rw [m.2.2 c (by simp [u,r.symm]),zero_mul] at h
  exact h

end Tip

namespace Barrier
variable {A : Barrier D p V E} {v : V}

lemma uphill (j : A.atV v ∉ A.marks) (w : Plane) (n : w ≠ 0) :
    ∃ e, A.N.Touch v e ∧ 0 < det w (A.ray v e) := by
  obtain ⟨i,j,k,h⟩ := A.turn j
  by_contra! z
  have g := congrArg (det w) h.balance
  rw [det_add_right,det_add_right,det_zero_right] at g
  have a := z i h.one
  have b := z j h.cycle.one
  have c := z k h.cycle.cycle.one
  exact n (det_zero_both (independent_det h.det_pos.ne') (by linarith) (by linarith))

theorem at_tip (t : Tip D L a b c) (all : A.marks = Set.range D.mark)
    (out : ¬∀ v, L.At (A.atV v).val) : ∃ v, A.atV v = D.mark ⟨c,t.mem⟩ := by
  let S := univ.filter (fun v => ¬ L.At (A.atV v).val)
  push Not at out
  obtain ⟨v,z⟩ := out
  obtain ⟨v,m,best⟩ := exists_max_image S (fun v => area2 (p a) (p b) (A.draw v))
    ⟨v,mem_filter.mpr ⟨mem_univ _,z⟩⟩
  have hv := (mem_filter.mp m).2
  by_cases leaf : A.atV v ∈ A.marks
  · rw [all] at leaf
    obtain ⟨i,hi⟩ := leaf
    have e : i.val ∈ insert c L.V := by
      rw [← ear_V t.part t.side.1,← t.eq]
      exact i.property
    rw [mem_insert] at e
    rcases e with e|e
    · exact ⟨v,hi.symm.trans (congrArg D.mark (Subtype.ext e))⟩
    rw [← hi] at hv
    exact (hv (at_basis e)).elim
  have pos := t.height A.place hv
  have ne : p b - p a ≠ 0 := by
    intro eq
    rw [area2,eq,det_zero_left] at pos
    exact pos.false
  obtain ⟨i,touch,u⟩ := uphill leaf _ ne
  let w := A.N.other v i
  have gt : area2 (p a) (p b) (A.draw v) < area2 (p a) (p b) (A.draw w) := by
    apply sub_pos.mp
    rw [area_diff]
    rw [ray,heading,det_smul_right] at u
    exact pos_of_mul_pos_right u (inv_nonneg.mpr (norm_nonneg _))
  apply (gt.not_ge (best w (mem_filter.mpr ⟨mem_univ w,?_⟩))).elim
  intro old
  have k : (tri a b c).At (A.atV v).val :=
    (at_sup.mp (show (L ⊔ tri a b c).At (A.atV v).val from t.eq ▸ (A.atV v).property)).resolve_left hv
  obtain ⟨x,m,j⟩ := A.place.seam (x := A.atV w) (y := A.atV v) t.hinge t.eq old k
  have z := (A.status touch).1.rev A.place.disk.conn
  rcases A.place.cases m with l|l|l
  · rw [l] at j
    exact (pos.trans gt).ne' (t.bottom A.place j)
  · rw [l] at j
    exact pos.ne' (t.bottom A.place j)
  exact (z.strict_side A.place l (pos.trans gt).le pos).ne' (t.bottom A.place j)

end Barrier
end GP.Poly
end

/-! At the exposed tip the paid ray is strictly between the two
boundary rays. Its two banks are distinguished by a single line. -/

noncomputable section
namespace GP.Poly
open Finset Mesh Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
  {D L : Poly I} {p : I → Plane} {a b c : I} {x y : D.X}

namespace Tip
variable (t : Tip D L a b c)
abbrev root : D.V := ⟨c,t.mem⟩
include t

omit [Fintype I] in
lemma sides : D.Free a c ∧ D.Free c b := by
  rw [t.eq]
  exact Free.fresh_pair t.part t.side t.fresh

lemma cone (g : D.Placed p) (m : D.Hop (basis c) x.val) : x.val ∈ simplex {a,b,c} := by
  obtain ⟨i,j,k,n⟩ := g.star_face m
  obtain ⟨ab,bc,ca⟩ := g.disk.distinct t.triangle
  rw [t.eq] at k
  rcases mem_union.mp k with w|w
  · exact (t.fresh (t.part.verts (t.part.edges w).1).1).elim
  simp [ca,bc.symm] at w
  obtain ⟨rfl,rfl⟩ := w
  exact simplex_sub (by simp [insert_subset_iff]) n

lemma half (g : D.Placed p) (m : D.Hop (basis c) x.val) :
    0 ≤ det (p a - p c) (D.proj p x - p c) ∧ det (p b - p c) (D.proj p x - p c) ≤ 0 := by
  obtain ⟨l,r,u⟩ := g.disk.distinct t.triangle
  have n := t.cone g m
  obtain ⟨j,k,_⟩ := weights p l r u n
  have left : 0 ≤ area2 (p c) (p a) (dev p x.val) := by
    rw [k];exact mul_nonneg (n.1 b) (g.pos t.triangle).le
  have right : 0 ≤ area2 (p b) (p c) (dev p x.val) := by
    rw [j];exact mul_nonneg (n.1 a) (g.pos t.triangle).le
  rw [area_cycle,area2,det_swap] at right
  exact ⟨left,neg_nonneg.mp right⟩

lemma linear (g : D.Placed p) (m : D.Hop (basis c) x.val) (u : Plane) :
    det u (D.proj p x - p c) = x.val a * det u (p a - p c) + x.val b * det u (p b - p c) := by
  obtain ⟨l,r,z⟩ := g.disk.distinct t.triangle
  have n := t.cone g m
  have h : D.proj p x - p c = x.val a • (p a - p c) + x.val b • (p b - p c) := by
    have e : x.val c = 1 - x.val a - x.val b := by linarith only [weight_sum l r z n]
    rw [proj,dev_three p l r z n,e]
    module
  rw [h,det_add_right,det_smul_right,det_smul_right]

end Tip

namespace Barrier

structure Root (A : Barrier D p V E) (t : Tip D L a b c) (v : V) (e : E) : Prop where
  at_root : A.atV v = D.mark t.root
  contact : A.N.Touch v e
  shut : A.atV v ∉ A.doors

namespace Root
variable {A : Barrier D p V E} {t : Tip D L a b c} {v : V} {e : E}
    (h : A.Root t v e)
include h

lemma pos : A.draw v = p c := by rw [draw,h.at_root,proj_mark]

lemma leaf : A.atV v ∈ A.marks := A.cover _ ⟨c,congrArg Subtype.val h.at_root⟩

lemma weak :
    det (A.ray v e) (p a-p c) ≤ 0 ∧ 0 ≤ det (A.ray v e) (p b-p c) := by
  obtain ⟨d,n,_⟩ := A.status h.contact
  obtain ⟨w,m,r,k⟩ := A.place.disk.conn.near_first A.place n
  have s := d.station A.place.disk.conn m n
  change D.proj p w - A.draw v = _ • A.ray v e at s
  rw [h.pos] at s
  rw [h.at_root] at k
  obtain ⟨l,q⟩ := t.half A.place (x := w) k
  rw [s,det_smul_right,det_swap] at l q
  exact ⟨neg_nonneg.mp (nonneg_of_mul_nonneg_right l r),
    neg_nonpos.mp (nonpos_of_mul_nonpos_right q r)⟩

lemma in_room {f : A.Flag} (z : A.rooms.base f = A.atV v) (m : x ∈ A.cuts.room f.1) :
    D.Hop (basis c) x.val := by
  have l := (A.rooms.tag f).1.1
  rw [z,h.at_root] at l
  exact ⟨_,f.1.1.property,l,m.1.1⟩

lemma strict :
    det (A.ray v e) (p a-p c) < 0 ∧ 0 < det (A.ray v e) (p b-p c) := by
  obtain ⟨s⟩ := A.sides_exist
  obtain ⟨l,⟨x,m,w⟩,_⟩ := s.L h.contact
  obtain ⟨r,⟨y,n,q⟩,_⟩ := s.R h.contact
  have k := h.in_room l m
  have j := h.in_room r n
  change 0 < det (A.ray v e) (D.proj p x - A.draw v) at w
  change 0 < det (-A.ray v e) (D.proj p y - A.draw v) at q
  rw [h.pos,t.linear A.place k] at w
  rw [h.pos,det_neg_left,neg_pos,t.linear A.place j] at q
  constructor
  · by_contra! bad
    exact q.not_ge (add_nonneg (mul_nonneg ((t.cone A.place j).1 a) bad)
      (mul_nonneg ((t.cone A.place j).1 b) h.weak.2))
  by_contra! bad
  exact w.not_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ((t.cone A.place k).1 a) h.weak.1)
    (mul_nonpos_of_nonneg_of_nonpos ((t.cone A.place k).1 b) bad))

end Root
end Barrier
end GP.Poly
end

/-! A geodesic leaving the root towards one of the boundary neighbours
starts on the corresponding bank. The closedness of bounded passages
takes care of arbitrarily many changes of room at zero cost. -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Mesh Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
  {D L : Poly I} {p : I → Plane} {a b c : I} {x y : D.X}
  {A : Barrier D p V E} {t : Tip D L a b c} {v : V} {e : E}
  {f g : A.Flag} {d : ℝ} {u : Plane}

namespace Root
variable (h : A.Root t v e)
include h

lemma on_ray : ∀ᶠ y in 𝓝 (A.atV v), D.crossAt p (A.atV v) (A.ray v e) y = 0 →
    y ∈ A.edge e := by
  obtain ⟨l,n,eq⟩ := A.status h.contact
  have k := A.place.disk.conn
  obtain ⟨r,r0,near⟩ := A.place.ball (A.atV v) (local_fix p (A.atV v))
  have sm := ((k.continuous_left p (A.atV v)).tendsto (A.atV v)).eventually_lt_const
    (((k.laws p).refl _).trans_lt (lt_min r0 n))
  filter_upwards [sm] with y m z
  obtain ⟨lt,lt'⟩ := lt_min_iff.mp m
  have hy := (near y lt).1.hop (A.atV v).property y.property
  have dy := Hop.direct k (x := A.atV v) (y := y) hy p
  obtain ⟨s,sy⟩ := det_zero_span (norm_ne_zero_iff.mp ((A.unit h.contact).trans_ne one_ne_zero)) z
  have sc : 0 ≤ s := by
    have r := (t.half A.place (x := y) (by rw [h.at_root] at hy;exact hy)).1
    change D.proj p y - A.draw v = s • _ at sy
    rw [h.pos] at sy
    rw [sy,det_smul_right,det_swap] at r
    exact nonneg_of_mul_nonneg_left r (neg_pos.mpr h.strict.1)
  have len : D.intrinsic p (A.atV v) y = s := by
    change _ = ‖D.proj p y - D.proj p (A.atV v)‖ at dy
    rw [dy,sy,norm_smul,A.unit h.contact,mul_one,Real.norm_of_nonneg sc]
  obtain ⟨w,mw,_,nw⟩ := k.on_slice (k.finish p (A.atV v) (A.atV (A.N.other v e)))
    ((k.laws _).nn (A.atV v) y) lt'.le
  have hw := (near w (nw.trans_lt lt)).1.hop (A.atV v).property w.property
  have wv := l.station k mw n
  rw [nw,len] at wv
  have hp : D.proj p w = D.proj p y := sub_left_inj.mp (wv.trans sy.symm)
  rw [h.at_root] at hw hy
  have we : w = y := Subtype.ext (A.place.injective
    ⟨_,cellT t.triangle,t.cone A.place (x := w) hw,t.cone A.place (x := y) hy⟩ hp)
  rw [eq,← we]
  exact mw

lemma sector : A.cuts.Sector (A.atV v) (A.ray v e) (A.ray v e) := by
  refine ⟨A.ray_line h.contact,A.ray_line h.contact,?_,?_⟩
  · filter_upwards [A.near_incident (A.atV v)] with y j m
    apply Or.inl
    intro k
    obtain ⟨i,n⟩ := Set.mem_iUnion.mp k
    have ii := A.single h.leaf (A.touch (j i n)) h.contact
    subst i
    obtain ⟨l,g,u⟩ := A.status h.contact
    rw [u] at n
    have a := m.1
    rw [crossAt,l.station A.place.disk.conn n g,det_smul_right] at a
    change 0 < _ * det (A.ray v e) (A.ray v e) at a
    simp at a
  filter_upwards [h.on_ray,(A.finite.subset A.marked).isClosed.compl_mem_nhds h.shut] with y f j n m
  have u := lt_of_le_of_ne n.1 (fun e => m.elim
    (fun z => z (Set.mem_iUnion.mpr ⟨_,f e.symm⟩)) (fun z => j z))
  exact ⟨u,u⟩

end Root

def Front (A : Barrier D p V E) (v : V) (u : Plane) (q : A.Flag) :=
  A.cuts.Faces (A.atV v) u u q.1

lemma Front.disjoint (l : A.cuts.Line (A.atV v) u) (a : A.Front v u f)
    (b : A.Front v (-u) f) : False := by
  obtain ⟨x,m,h⟩ := a
  obtain ⟨y,n,k⟩ := b
  have i := k.1
  rw [crossAt,det_neg_left,neg_pos] at i
  exact i.not_ge (l.test m n h.1)

theorem Run.depart (j : A.Run f g d) (base : A.rooms.base f = A.atV v)
    (side : 0 < D.crossAt p (A.atV v) u (A.rooms.base g)) :
    ∃ q, A.Front v u q ∧ A.rooms.Go f q 0 := by
  let U := {q : A.Flag | A.Front v u q}
  have c : IsClosed U := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro q n
    filter_upwards [A.rooms.tag_near q] with w e
    change ¬ A.cuts.Faces (A.atV v) u u w.1
    rw [e]
    exact n
  let S := U ∩ {q : A.Flag | A.rooms.Go f q (D.intrinsic p (A.rooms.base f) (A.rooms.base q))}
  have cl : IsClosed (A.rooms.base '' S) :=
    ((c.inter (A.rooms.closed_move f)).isCompact.image A.rooms.base_cont).isClosed
  have ne : A.rooms.base f ≠ A.rooms.base g := by
    intro eq
    rw [← eq,base,crossAt,sub_self,det_zero_right] at side
    exact side.false
  have m : A.rooms.base f ∈ A.rooms.base '' S := by
    by_contra bad
    obtain ⟨y,h,o⟩ := A.place.next_point ne (show ∀ᶠ y in 𝓝 (A.rooms.base f),
      y ∉ A.rooms.base '' S from cl.compl_mem_nhds bad)
    obtain ⟨q,rfl,l,_⟩ := j.pick h.1
    have z : 0 < D.crossAt p (A.atV v) u (A.rooms.base q) := by
      rw [cross_value] at side ⊢
      apply j.direct.strict_side A.place h _ side
      rw [base,area13]
    exact o ⟨q,⟨⟨_,A.rooms.tag q,z,z⟩,l⟩,rfl⟩
  obtain ⟨q,⟨f',k⟩,m⟩ := m
  change A.rooms.Go f q (D.intrinsic p (A.rooms.base f) (A.rooms.base q)) at k
  rw [m,(A.place.disk.conn.laws p).refl] at k
  exact ⟨q,f',k⟩

end GP.Poly.Barrier
end

/-! 在一条边的起点剪开边界。给从 i 出发的边赋权 w i，
展开后的累加函数 f 在每一条边上都增加相应的权重。 -/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical
variable {I : Type} {D L R : Poly I} {a b c x y z : I} {w : I → ℝ}

structure Arc (D : Poly I) (w : I → ℝ) (a b : I) (f : I → ℝ) : Prop where
  start : f b = 0
  step : ∀ ⦃i j⦄, D.Free i j → (i,j) ≠ (a,b) → f j = f i + w i

lemma Fork.arc (u : Fork L R x y z) {l r : I → ℝ}
    (left : L.Arc w x y l) (right : R.Arc w y z r) :
    ∃ h, (glue L R x y z).Arc w x z h := by
  obtain ⟨mx,my,ny,nz,_⟩ := u.info
  let h := fun i => if i ∈ L.V then l i + r y else r i
  have a {i} (m : i ∈ L.V) : h i = l i + r y := ite_eq_left m
  have b {i} (n : i ∈ R.V) : h i = r i := by
    by_cases m : i ∈ L.V
    · rw [a m,u.meet _ m n,left.start,zero_add]
    exact ite_eq_right m
  refine ⟨h,(b nz).trans right.start,?_⟩
  · intro i j s ne
    rcases u.first s ne with ⟨e,nw⟩|⟨e,nw⟩
    · obtain ⟨m,n,_⟩ := u.l.disk.verts e.1
      rw [a m,a n,left.step e nw,add_right_comm]
    obtain ⟨m,n,_⟩ := u.r.disk.verts e.1
    rw [b m,b n,right.step e nw]

theorem Grows.arc (u : D.Grows x z) (w : I → ℝ) :
    ∃ h, D.Arc w x z h := by
  induction n : D.V.card using Nat.strong_induction_on generalizing D x z with
  | ind _ ih =>
    rcases u.fork with rfl|⟨L,R,y,s,rfl⟩
    · have ne := u.ends.2.2
      let h := fun i => if i = z then (0:ℝ) else w z
      refine ⟨h,ite_eq_left rfl,?_⟩
      · intro i j e m
        have t := e.1
        rw [rod_E,mem_singleton,Sym2.eq_iff] at t
        rcases t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (m rfl).elim
        simp [h,ne]
    obtain ⟨l,cl⟩ := ih _ (s.lt.1.trans_eq n) s.l rfl
    obtain ⟨r,cr⟩ := ih _ (s.lt.2.trans_eq n) s.r rfl
    exact s.arc cl cr

namespace Disk

variable (s : D.Disk)
def successor (i : D.V) : D.V :=
  ⟨(s.next i.property).exists.choose,(s.verts (s.next i.property).exists.choose_spec.1).2.1⟩

lemma follows (i : D.V) : D.Free i.val (s.successor i).val :=
  (s.next i.property).exists.choose_spec

lemma permutes : Function.Bijective s.successor := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  have m := s.follows i
  rw [h] at m
  exact Subtype.ext (s.same_end m (s.follows j))

include s in
lemma arc_total {f : I → ℝ} {u : D.V} (side : D.Free u.val b) (h : D.Arc w u.val b f) :
    (∑ i : D.V, w i) = f u + w u := by
  have one (i : D.V) : w i =
      f (s.successor i) - f i + if i = u then f u + w u else 0 := by
    by_cases e : i = u
    · subst i
      rw [s.same_start (s.follows u) side,h.start,ite_eq_left rfl]
      ring
    rw [ite_eq_right e,h.step (s.follows i) (fun q => e (Subtype.ext (Prod.mk.inj q).1))]
    ring
  rw [sum_congr rfl (fun i _ => one i)]
  have eq : (∑ i : D.V, f (s.successor i)) = ∑ i : D.V, f i.val :=
    Equiv.sum_comp (Equiv.ofBijective s.successor s.permutes) (fun i => f i.val)
  rw [sum_add_distrib,sum_sub_distrib,eq,sub_self,zero_add]
  simp

end Disk
end GP.Poly
end

/-! 每个相邻标记之间的最短路段只能沿边界走。
首先取边长为权，得到弧长下界。然后单独给一条边赋权，
证明这条边必然有一段最短路经过。 -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Mesh
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
  {D L : Poly I} {p : I → Plane} {a b c : I}
  {A : Barrier D p V E} {t : Tip D L a b c} {v : V} {e : E}
  {q r : A.Flag} {d : ℝ} {f w : I → ℝ} {b₀ : ℝ} {i j : D.V}

namespace Root
variable (h : A.Root t v e)

def score (_h : A.Root t v e) (b₀ : ℝ) (f : I → ℝ) (q : A.Flag) : ℝ :=
  if A.rooms.base q = A.atV v ∧ A.Front v (A.ray v e) q then -b₀
  else
    let _ : Nonempty D.V := ⟨t.root⟩
    f (Function.invFun D.mark (A.rooms.base q)).val

include h
lemma value (m : A.rooms.base q = D.mark i) :
    h.score b₀ f q = if i.val = c ∧ A.Front v (A.ray v e) q then -b₀ else f i.val := by
  let _ : Nonempty D.V := ⟨t.root⟩
  have n : D.mark i = A.atV v ↔ i.val = c := by
    rw [h.at_root,D.mark_inj.eq_iff,Subtype.ext_iff]
  unfold score
  simp only [m,n,Function.leftInverse_invFun D.mark_inj i]

lemma front (l : A.rooms.base q = D.mark t.root) (u : A.rooms.base r = D.mark j)
    (s : D.Free c j.val) (g : A.Run q r d) : A.Front v (A.ray v e) q := by
  have e0 := A.place.disk.same_start s t.sides.2
  have k : 0 < D.crossAt p (A.atV v) (A.ray v e) (A.rooms.base r) := by
    rw [u,h.at_root,crossAt,proj_mark,proj_mark,e0]
    exact h.strict.2
  obtain ⟨w,m,z⟩ := g.depart (l.trans h.at_root.symm) k
  exact h.sector.near ((Rooms.equal_base z).symm.trans (l.trans h.at_root.symm)) m z.rev

lemma rear (l : A.rooms.base q = D.mark t.root) (u : A.rooms.base r = D.mark j)
    (s : D.Free j.val c) (g : A.Run q r d) : ¬ A.Front v (A.ray v e) q := by
  have e0 := A.place.disk.same_end s t.sides.1
  have k : 0 < D.crossAt p (A.atV v) (-A.ray v e) (A.rooms.base r) := by
    rw [u,h.at_root,crossAt,proj_mark,proj_mark,e0,det_neg_left,neg_pos]
    exact h.strict.1
  obtain ⟨w,m,z⟩ := g.depart (l.trans h.at_root.symm) k
  intro a
  exact Front.disjoint (A.ray_line h.contact)
    (h.sector.near (l.trans h.at_root.symm) a z) m

lemma zero (l : A.rooms.base q = D.mark i) (u : A.rooms.base r = D.mark i)
    (g : A.rooms.Go q r 0) : h.score b₀ f q = h.score b₀ f r := by
  rw [h.value l,h.value u]
  by_cases b : i.val = c
  · have n : D.mark i = A.atV v := (congrArg D.mark (Subtype.ext b)).trans h.at_root.symm
    have w : A.Front v (A.ray v e) q ↔ A.Front v (A.ray v e) r :=
      ⟨fun x => h.sector.near (l.trans n) x g,fun x => h.sector.near (u.trans n) x g.rev⟩
    rw [w]
  simp [b]

lemma step (arc : D.Arc w c b f) (l : A.rooms.base q = D.mark i) (u : A.rooms.base r = D.mark j)
    (s : D.Free i.val j.val) (g : A.Run q r d) : h.score (w c) f r = h.score (w c) f q + w i := by
  have dest : h.score (w c) f r = f j := by
    rw [h.value u]
    apply ite_eq_right
    rintro ⟨eq,pf⟩
    have j0 : j = t.root := Subtype.ext eq
    exact h.rear (u.trans (congrArg D.mark j0)) l (by rw [← eq];exact s) g.rev pf
  rw [dest,h.value l]
  by_cases eq : i.val = c
  · rw [eq] at s
    have k := h.front (l.trans (congrArg D.mark (Subtype.ext eq))) u s g
    rw [ite_eq_left ⟨eq,k⟩,eq,A.place.disk.same_start s t.sides.2,arc.start,neg_add_cancel]
  rw [ite_eq_right (fun m => eq m.1)]
  exact arc.step s (fun a => eq (Prod.mk.inj a).1)

/-- 一段最短路若有正长度，就沿某条边界边正向或反向走。 -/
lemma test (marks : A.marks = Set.range D.mark) (s : A.OnlySides)
    (arc : D.Arc w c b f)
    (bound : ∀ ⦃i j : D.V⦄ ⦃q r d⦄, A.rooms.base q = D.mark i → A.rooms.base r = D.mark j →
      D.Free i.val j.val → A.Run q r d → 0 ≤ w i ∧ w i ≤ d)
    (g : A.Run q r d) : h.score (w c) f r ≤ h.score (w c) f q + d := by
  have l : A.rooms.base q ∈ Set.range D.mark := marks ▸ (show A.rooms.base q ∈ A.marks from g.start)
  have u : A.rooms.base r ∈ Set.range D.mark := marks ▸ (show A.rooms.base r ∈ A.marks from g.finish)
  obtain ⟨i,li⟩ := l
  obtain ⟨j,uj⟩ := u
  rcases eq_or_ne i j with rfl|ne
  · have b : 0 = d := by rw [← g.length,← li,← uj,(A.place.disk.conn.laws p).refl]
    subst d
    rw [h.zero li.symm uj.symm g.taut.pass,add_zero]
  have vac := g.vacant
  rw [← li,← uj] at vac
  rcases s i j ne vac with l|l
  · rw [h.step arc li.symm uj.symm l g]
    exact add_le_add le_rfl (bound li.symm uj.symm l g).2
  rw [h.step arc uj.symm li.symm l g.rev]
  exact le_trans (le_add_of_nonneg_right (bound uj.symm li.symm l g.rev).1)
    (le_add_of_nonneg_right g.taut.pass.nn)

/-- 在根叶子的两岸之间绕树一周。若没有任何最短路段经过指定边，
只给指定边赋一个大于绕行长度的权。每段的增量都是零，而整圈的增量过大。 -/
theorem side_run (marks : A.marks = Set.range D.mark) (s : A.OnlySides)
    (doors : ∀ w, A.atV w ∈ A.marks → w ≠ v → A.atV w ∈ A.doors)
    (edge : D.Free i.val j.val) :
    ∃ q r d, A.rooms.base q = D.mark i ∧ A.rooms.base r = D.mark j ∧ A.Run q r d := by
  obtain ⟨z⟩ := A.sides_exist
  obtain ⟨d,walk⟩ := z.around doors h.contact
  let w (x : I) := if x = i.val then d + 1 else 0
  obtain ⟨f,arc⟩ := (A.place.disk.reroot t.sides.2).arc w
  by_contra bad
  have test : ∀ ⦃q r d⦄, A.Run q r d → h.score (w c) f r ≤ h.score (w c) f q + d := by
    intro q r d g
    refine h.test marks s arc ?_ g
    intro x y q r d l u m g
    have ne : x.val ≠ i.val := by
      intro eq
      have a : x = i := Subtype.ext eq
      subst x
      have b : y = j := Subtype.ext (A.place.disk.same_start m edge)
      subst y
      exact bad ⟨q,r,d,l,u,g⟩
    simp only [w,ite_eq_right ne]
    exact ⟨le_rfl,g.taut.pass.nn⟩
  obtain ⟨l,⟨x,m,a⟩,_⟩ := z.L h.contact
  obtain ⟨r,⟨y,n,b1⟩,_⟩ := z.R h.contact
  have left : A.Front v (A.ray v e) (z.left v e) := ⟨_,m,a,a⟩
  have right : ¬ A.Front v (A.ray v e) (z.right v e) :=
    fun h' => Front.disjoint (A.ray_line h.contact) h' ⟨_,n,b1,b1⟩
  have u := A.estimate _ test (show A.rooms.base (z.left v e) ∈ A.marks from l.symm ▸ h.leaf)
    (show A.rooms.base (z.right v e) ∈ A.marks from r.symm ▸ h.leaf) walk
  rw [h.value (r.trans h.at_root),h.value (l.trans h.at_root),
    ite_eq_right (fun j => right j.2),ite_eq_left ⟨rfl,left⟩] at u
  have sum := A.place.disk.arc_total (u := t.root) t.sides.2 arc
  have tot : (∑ j : D.V, w j) = d+1 := by
    simp only [w,← Subtype.ext_iff]
    simp
  rw [tot] at sum
  change d + 1 = f c + w c at sum
  change f c ≤ -(w c) + d at u
  linarith only [sum,u]

end Root
end GP.Poly.Barrier
end
