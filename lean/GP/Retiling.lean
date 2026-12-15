module

public import GP.Region

/-!
# 替换三角形和四边形

沿公共边粘合时保留外部连接。局部替换给出双向的距离比较，也适用于平坦三角形的极限。
-/

@[expose] public section

/-!
## An extremal side of a flat face
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

variable {p : I → Plane} {e : Sym2 I}

def edgeCost (p : I → Plane) : Sym2 I → ℝ :=
  Sym2.lift ⟨fun x y => ‖p y - p x‖,fun x y => norm_sub_rev (p y) (p x)⟩

@[simp] lemma edgeCost_pair (p : I → Plane) (x y : I) :
    edgeCost p s(x,y) = ‖p y - p x‖ := rfl

lemma edgeCost_nn (p : I → Plane) (e : Sym2 I) : 0 ≤ edgeCost p e :=
  Sym2.inductionOn e (fun x y => norm_nonneg (p y - p x))

def flats (D : Poly I) (p : I → Plane) :=
  (D.T.filter (fun f => area2 (p f.1) (p f.2.1) (p f.2.2) = 0)).image
    (fun f => s(f.1,f.2.2))

theorem mem_flats : e ∈ D.flats p ↔
    ∃ x y z, (x,y,z) ∈ D.T ∧ area2 (p x) (p y) (p z) = 0 ∧ s(x,z) = e := by
  simp [flats,Prod.exists,and_assoc]

theorem flats_sup (D L : Poly I) (p : I → Plane) :
    (D ⊔ L).flats p = D.flats p ∪ L.flats p := by
  simp only [flats,sup_T,filter_union,image_union]

theorem flats_tri (x y z : I) (p : I → Plane) :
    (tri x y z).flats p =
      if area2 (p x) (p y) (p z) = 0 then (tri x y z).E else ∅ := by
  ext e
  by_cases h : area2 (p x) (p y) (p z) = 0
  · simp only [h,↓reduceIte,mem_flats,tri_E,mem_insert,mem_singleton]
    constructor
    · rintro ⟨a,b,c,m,_,rfl⟩
      simp at m
      rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp
    · rintro (rfl|rfl|rfl)
      · exact ⟨y,z,x,by simp, (area_cycle _ _ _).symm.trans h, Sym2.eq_swap⟩
      · exact ⟨z,x,y,by simp, (area_cycle _ _ _).trans h, Sym2.eq_swap⟩
      · exact ⟨x,y,z,by simp,h,Sym2.eq_swap⟩
  · simp only [h,↓reduceIte,mem_flats]
    exact iff_of_false (by
      rintro ⟨_,_,_,m,u,_⟩
      exact h ((tri_values p m).symm.trans u)) (notMem_empty _)

lemma Disk.flat_edges (w : D.Disk) : D.flats p ⊆ D.E := by
  intro e h
  obtain ⟨i,j,k,m,_,rfl⟩ := mem_flats.mp h
  rw [Sym2.eq_swap]
  exact (w.edges m).2.2.1

/-- Length of the union of flat sides, each abstract edge counted once. -/
def fuel (D : Poly I) (p : I → Plane) := ∑ e ∈ D.flats p, edgeCost p e

structure Long (D : Poly I) (p : I → Plane) (a b c : I) : Prop where
  face : (a,b,c) ∈ D.T
  flat : area2 (p a) (p b) (p c) = 0
  max : ∀ e ∈ D.flats p, edgeCost p e ≤ ‖p c - p a‖

theorem Weak.alternative (h : D.Weak p) : D.Positive p ∨ ∃ a b c, D.Long p a b c := by
  by_cases pos : D.Positive p
  · exact Or.inl pos
  unfold Positive at pos
  push Not at pos
  obtain ⟨x,y,z,m,l⟩ := pos
  have ne : (D.flats p).Nonempty :=
    ⟨_,mem_flats.mpr ⟨x,y,z,m,le_antisymm l (h m),rfl⟩⟩
  obtain ⟨e,he,large⟩ := exists_max_image _ (edgeCost p) ne
  obtain ⟨a,b,c,u,v,rfl⟩ := mem_flats.mp he
  exact Or.inr ⟨a,b,c,u,v,large⟩

lemma Long.mem (m : D.Long p a b c) : s(a,c) ∈ D.flats p :=
  mem_flats.mpr ⟨a,b,c,m.face,m.flat,rfl⟩

lemma Long.bounds (m : D.Long p a b c) (dsk : D.Disk) (t : (i,j,k) ∈ D.T)
    (z : area2 (p i) (p j) (p k) = 0) :
    ‖p j - p i‖ ≤ ‖p c - p a‖ ∧ ‖p j - p k‖ ≤ ‖p c - p a‖ := by
  have r := (dsk.edges t).2.2.2
  constructor
  · apply m.max s(i,j)
    exact mem_flats.mpr ⟨j,k,i,r,(area_cycle _ _ _).symm.trans z,Sym2.eq_swap⟩
  · apply m.max s(k,j)
    exact mem_flats.mpr ⟨k,i,j,(dsk.edges r).2.2.2,(area_cycle _ _ _).trans z,rfl⟩

lemma Long.between (m : D.Long p a b c) (dsk : D.Disk) (s : D.Separate p) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ p b = mix (p a) (p c) t := by
  obtain ⟨i,j,k,_⟩ := dsk.edges m.face
  obtain ⟨l,r⟩ := m.bounds dsk m.face m.flat
  exact flat_inside m.flat (s k).symm (s i) (s j) l r

end GP.Poly
end

/-!
## Strict decrease of a single scalar under either flat-face flip
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

variable {A B C F : Poly I} {d : I} {p : I → Plane}

lemma Quad.ac_off (q : Quad A B C F a b c d) :
    s(a,c) ∉ (square B C F A b c d a).E := by
  rw [q.rotate.edges,mem_insert]
  have l := q.l.info
  have r := q.r.info
  have off := q.diagonal
  rw [Sym2.eq_iff]
  simp only [mem_union] at off ⊢
  grind

lemma flats_patch (A B C F : Poly I) (a b c d : I) (p : I → Plane) :
    (square A B C F a b c d).flats p =
      (A.flats p ∪ B.flats p ∪ C.flats p ∪ F.flats p) ∪
      ((tri a b c).flats p ∪ (tri c d a).flats p) := by
  simp only [square,glue,flats_sup]
  ac_rfl

lemma Quad.erase (q : Quad A B C F a b c d) (m : area2 (p a) (p b) (p c) = 0)
    (adj : area2 (p a) (p c) (p d) = 0) :
    ((square B C F A b c d a).flats p).erase s(b,d) ⊆
    ((square A B C F a b c d).flats p).erase s(a,c) := by
  intro e h
  obtain ⟨ne,hm⟩ := mem_erase.mp h
  have miss : e ≠ s(a,c) := fun eq => q.ac_off (eq ▸ q.rotate.disk.flat_edges hm)
  apply mem_erase.mpr
  refine ⟨miss,?_⟩
  have inner : area2 (p c) (p d) (p a) = 0 := (area_cycle _ _ _).symm.trans adj
  rw [flats_patch,flats_tri,flats_tri,m,inner]
  simp only [↓reduceIte,tri_E,mem_union,mem_insert,mem_singleton]
  rw [flats_patch] at hm
  rcases mem_union.mp hm with outer | center
  · simp only [mem_union] at outer
    tauto
  rcases mem_union.mp center with l|r
  · obtain ⟨_,_,_,_,xy,yz,zx,_,_⟩ := q.rotate.l.info
    have v := (triangle xy yz zx).disk.flat_edges l
    simp only [tri_E,mem_insert,mem_singleton, Sym2.eq_swap (a := d) (b := b)] at v
    tauto
  · obtain ⟨_,_,_,_,xy,yz,zx,_,_⟩ := q.rotate.r.info
    have v := (triangle xy yz zx).disk.flat_edges r
    simp only [tri_E,mem_insert,mem_singleton] at v
    tauto

lemma Quad.erase_positive (q : Quad A B C F a b c d)
    (l : 0 < area2 (p a) (p b) (p d)) (r : 0 < area2 (p b) (p c) (p d)) :
    (square B C F A b c d a).flats p ⊆ ((square A B C F a b c d).flats p).erase s(a,c) := by
  intro e hm
  have miss : e ≠ s(a,c) := fun eq => q.ac_off (eq ▸ q.rotate.disk.flat_edges hm)
  refine mem_erase.mpr ⟨miss,?_⟩
  rw [flats_patch,flats_tri,flats_tri,area_cycle (p d)] at hm
  simp only [l.ne',r.ne',↓reduceIte,union_empty,mem_union] at hm
  rw [flats_patch]
  apply mem_union_left
  simp only [mem_union]
  tauto

theorem Quad.decrease (q : Quad A B C F a b c d)
    (m : (square A B C F a b c d).Long p a b c)
    (w : (square A B C F a b c d).Weak p)
    (s : (square A B C F a b c d).Separate p) :
    (square B C F A b c d a).Weak p ∧
    (square B C F A b c d a).fuel p < (square A B C F a b c d).fuel p := by
  obtain ⟨t,lo,hi,hb⟩ := m.between q.disk s
  have adj := (weak_square.mp w).2.2
  rw [← area_cycle (p a) (p c) (p d)] at adj
  have ac : p a ≠ p c := (s (q.disk.edges m.face).2.2.1).symm
  unfold fuel
  rw [← add_sum_erase _ _ m.mem,edgeCost_pair]
  rcases adj.eq_or_lt with eq|pos
  · have flat := eq.symm
    obtain ⟨l,r⟩ := split_areas (d := p d) hb
    rw [flat,mul_zero] at l r
    refine ⟨turn_weak w l.ge r.ge,?_⟩
    have f : (c,d,a) ∈ (square A B C F a b c d).T := by simp [square,glue]
    have ll := m.bounds q.disk f ((area_cycle _ _ _).symm.trans flat)
    have e := q.disk.edges f
    have lt := shorter hb lo hi ac flat (s e.2.1).symm (s e.1).symm ll.2 ll.1
    have new : s(b,d) ∈ (square B C F A b c d a).flats p :=
      mem_flats.mpr ⟨b,c,d,by simp [square,glue],r,rfl⟩
    rw [← add_sum_erase _ _ new,edgeCost_pair]
    exact add_lt_add_of_lt_of_le lt
      (sum_le_sum_of_subset_of_nonneg (q.erase m.flat flat) (fun e _ _ => edgeCost_nn p e))
  · obtain ⟨l,r⟩ := split_positive hb lo hi pos
    refine ⟨turn_weak w l.le r.le,?_⟩
    have le := sum_le_sum_of_subset_of_nonneg (q.erase_positive l r)
      (fun e _ _ => edgeCost_nn p e)
    exact le.trans_lt (lt_add_of_pos_left _ (norm_pos_iff.mpr (sub_ne_zero.mpr ac.symm)))

end GP.Poly
end

/-!
## Transport between patches with fixed attachment sites
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

variable [Fintype I] {p : I → Plane} {A B U : Poly I} {C : Plane → Prop}
  {u v w : Wt I} {f : Wt I → Wt I}

lemma Conn.transport (d : D.Conn) (l : L.Conn) (lands : ∀ u, D.At u → L.At (f u))
    (cheap : ∀ u v, D.Hop u v → L.cost p (f u) (f v) ≤ euclid (dev p u) (dev p v))
    (a : D.At u) (b : D.At v) : L.cost p (f u) (f v) ≤ D.cost p u v :=
  d.maximal (d := fun u v => L.cost p (f u) (f v))
    (fun _ t => (l.refl p (lands _ t)).le)
    (fun _ _ _ r s t => l.tri _ (lands _ r) (lands _ s) (lands _ t))
    cheap a b

/-- A patch is developed onto C. Even when coordinates coincide,
joining any two representatives in a containing sheet costs at most
their Euclidean displacement. -/
structure Panel (D : Poly I) (p : I → Plane) (C : Plane → Prop) : Prop where
  inside : ∀ u, D.At u → C (dev p u)
  covers : ∀ z, C z → ∃ u, D.At u ∧ dev p u = z
  cheap : ∀ ⦃L : Poly I⦄, L.Conn → D ≤ L → ∀ ⦃u v⦄, D.At u → D.At v →
    L.cost p u v ≤ euclid (dev p u) (dev p v)

lemma Panel.direct (g : D.Disk) (full : D.V ∈ D.cells)
    (inside : ∀ u, D.At u → C (dev p u))
    (covers : ∀ z, C z → ∃ u, D.At u ∧ dev p u = z) : D.Panel p C :=
  ⟨inside,covers,fun _ l h _ _ a b => (l.hop p ((hop_full g full a b).sub h)).le⟩

/-- Replace A by B with the same Euclidean image, leaving the
background U fixed. For this direction each attachment point of A
must still belong to B. -/
theorem Panel.forward (a : A.Panel p C) (b : B.Panel p C)
    (old : (U ⊔ A).Conn) (new : (U ⊔ B).Conn)
    (ov : ∀ x, U.At x → A.At x → B.At x) :
    ∃ f : Wt I → Wt I, (∀ x, U.At x → f x = x) ∧
      (∀ x, (U ⊔ A).At x → (U ⊔ B).At (f x)) ∧
      (∀ x y, (U ⊔ A).At x → (U ⊔ A).At y →
        (U ⊔ B).cost p (f x) (f y) ≤ (U ⊔ A).cost p x y) := by
  have choice (x : Wt I) :
      ∃ y, (U.At x → y = x) ∧ (A.At x → B.At y ∧ dev p y = dev p x) := by
    by_cases h : U.At x
    · exact ⟨x,fun _ => rfl,fun t => ⟨ov x h t,rfl⟩⟩
    by_cases t : A.At x
    · obtain ⟨y,hy,eq⟩ := b.covers _ (a.inside x t)
      exact ⟨y,fun l => (h l).elim,fun _ => ⟨hy,eq⟩⟩
    exact ⟨x,fun _ => rfl,fun l => (t l).elim⟩
  choose f hf using choice
  have lands (x : Wt I) (h : (U ⊔ A).At x) : (U ⊔ B).At (f x) := by
    rcases at_sup.mp h with l|r
    · rw [(hf x).1 l]
      exact l.sub le_sup_left
    · exact ((hf x).2 r).1.sub le_sup_right
  refine ⟨f,fun x => (hf x).1,lands,?_⟩
  intro x y u v
  apply old.transport new lands _ u v
  intro i j h
  rcases hop_sup.mp h with l|r
  · rw [(hf i).1 l.left,(hf j).1 l.right]
    exact (new.hop p (l.sub le_sup_left)).le
  · obtain ⟨si,ei⟩ := (hf i).2 r.left
    obtain ⟨sj,ej⟩ := (hf j).2 r.right
    rw [← ei,← ej]
    exact b.cheap new le_sup_right si sj

theorem Panel.reduce (a : A.Panel p C) (b : B.Panel p C)
    (old : (U ⊔ A).Conn) (new : (U ⊔ B).Conn)
    (common : ∀ x, U.At x → (A.At x ↔ B.At x))
    (oldV : (U ⊔ A).V = U.V) (newV : (U ⊔ B).V = U.V) :
    Nonempty (Reduction ((U ⊔ A).obj p) ((U ⊔ B).obj p)) := by
  obtain ⟨f,hf,lands,le⟩ := a.forward b old new (fun x t => (common x t).mp)
  obtain ⟨g,hg,_,rev⟩ := b.forward a new old (fun x t => (common x t).mpr)
  have eq := oldV.trans newV.symm
  let i : (U ⊔ B).V → (U ⊔ A).V := fun j => ⟨j.val,by rw [eq]; exact j.property⟩
  let F : (U ⊔ A).X → (U ⊔ B).X := fun x => ⟨f x.val,lands _ x.property⟩
  have fix (j : (U ⊔ B).V) : U.At (basis j.val) :=
    at_basis (by rw [← newV]; exact j.property)
  have hit (j : (U ⊔ B).V) : F ((U ⊔ A).mark (i j)) = (U ⊔ B).mark j :=
    Subtype.ext ((hf _ (fix j)))
  refine ⟨⟨⟨i,F,?_,?_⟩,?_,?_⟩⟩
  · intro j
    exact (congrArg (fun x => (U ⊔ B).intrinsic p x ((U ⊔ B).mark j)) (hit j)).trans
      ((new.laws p).refl _)
  · intro j k
    have h := rev _ _ ((U ⊔ B).mark j).property ((U ⊔ B).mark k).property
    change (U ⊔ A).cost p (g (basis j.val)) (g (basis k.val)) ≤
      (U ⊔ B).cost p (basis j.val) (basis k.val) at h
    rw [hg _ (fix j),hg _ (fix k)] at h
    rw [cost_at ((U ⊔ A).mark (i j)).property ((U ⊔ A).mark (i k)).property,
      cost_at ((U ⊔ B).mark j).property ((U ⊔ B).mark k).property] at h
    exact h
  · intro j
    refine ⟨⟨j.val,by rw [← eq]; exact j.property⟩,?_⟩
    exact (old.laws p).refl _
  · intro x y
    have h := le _ _ x.property y.property
    rw [cost_at (lands _ x.property) (lands _ y.property),cost_at x.property y.property] at h
    exact h

end GP.Poly
end

/-!
## Straight interpolation within abstract cells
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Family Mesh

def blend (u v : Wt I) (t : ℝ) : Wt I := (1-t) • u + t • v
def along (a b : I) (t : ℝ) : Wt I := blend (basis a) (basis b) t

theorem blend_val (u v : Wt I) (t : ℝ) (i : I) :
    blend u v t i = (1-t) * u i + t * v i := rfl

variable [Fintype I] {p : I → Plane} {F : Finset I} {u v w : Wt I}

theorem blend_mem (a : u ∈ simplex F) (b : v ∈ simplex F) (t : Interval) :
    blend u v t.val ∈ simplex F := by
  refine ⟨?_,?_,?_⟩
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (a.1 i))
      (mul_nonneg t.property.1 (b.1 i))
  · simp only [blend_val,sum_add_distrib,← mul_sum,a.2.1,b.2.1,mul_one]
    ring
  · intro i h
    rw [blend_val,a.2.2 i h,b.2.2 i h,mul_zero,mul_zero,add_zero]

@[simp] lemma dev_blend (p : I → Plane) (u v : Wt I) (t : ℝ) :
    dev p (blend u v t) = mix (dev p u) (dev p v) t := by
  simp only [dev,mix_eq,blend_val,add_smul,← smul_smul,sum_add_distrib,smul_sum]

@[simp] lemma dev_along (p : I → Plane) (a b : I) (t : ℝ) :
    dev p (along a b t) = mix (p a) (p b) t := by simp [along]

lemma along_mem (a b : I) (t : Interval) : along a b t.val ∈ simplex {a,b} :=
  blend_mem (by simp) (by simp) t

lemma along_at (e : s(a,b) ∈ D.E) (t : Interval) : D.At (along a b t.val) :=
  at_simplex (cellE e) (along_mem a b t)

lemma total_sub (a : u ∈ simplex F) : ∑ i ∈ F, u i = 1 :=
  (sum_subset (subset_univ F) (fun _ _ h => a.2.2 _ h)).trans a.2.1

lemma dev_sub (p : I → Plane) (a : u ∈ simplex F) :
    dev p u = ∑ i ∈ F, u i • p i := by
  symm
  exact sum_subset (subset_univ F) (fun i _ h => by rw [a.2.2 i h, zero_smul])

lemma on_edge (n : a ≠ b) (h : u ∈ simplex {a,b}) :
    ∃ t : Interval, u = along a b t.val := by
  have hsum := total_sub h
  rw [sum_pair n] at hsum
  have ha : 0 ≤ u a := h.1 a
  have hb : 0 ≤ u b := h.1 b
  refine ⟨⟨u b,hb,by linarith⟩,?_⟩
  change u = blend (basis a) (basis b) (u b)
  ext i
  rw [blend_val]
  by_cases e : i = a
  · rw [e]
    simp [basis,n]
    linarith
  by_cases f : i = b
  · rw [f]
    simp [basis,n.symm]
  simp [basis,e,f,h.2.2 i (by simp [e,f])]

lemma in_tri (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (h : u ∈ simplex {x,y,z}) (p : I → Plane) :
    Tri (p x) (p y) (p z) (dev p u) := by
  have outside : x ∉ ({y,z} : Finset I) := by simp [xy,zx.symm]
  have tot := total_sub h
  rw [sum_insert outside,sum_pair yz] at tot
  refine ⟨u x,u y,u z,h.1 x,h.1 y,h.1 z,by linarith,?_⟩
  rw [dev_sub p h,sum_insert outside,sum_pair yz,add_assoc]

lemma lift_tri {t : Plane} (g : Tri (p x) (p y) (p z) t) :
    ∃ u, u ∈ simplex {x,y,z} ∧ dev p u = t := by
  obtain ⟨⟨s,r⟩,eq⟩ := covers_triangle g
  refine ⟨blend (along x y s.val) (basis z) r.val,?_,?_⟩
  · exact blend_mem (blend_mem (by simp) (by simp) s) (by simp) r
  · rw [dev_blend,dev_along,dev_basis]
    exact eq

lemma panel_tri (p : I → Plane) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    (tri x y z).Panel p (Tri (p x) (p y) (p z)) := by
  apply Panel.direct (triangle xy yz zx).disk (cellT (by simp))
  · exact fun u h => in_tri xy yz zx ((at_tri xy yz zx).mp h) p
  · intro t ht
    obtain ⟨u,h,e⟩ := lift_tri ht
    exact ⟨u,(at_tri xy yz zx).mpr h,e⟩

def Line (a b : Plane) (z : Plane) := ∃ t : Interval, z = mix a b t.val

lemma panel_rod (p : I → Plane) (xy : x ≠ y) :
    (rod x y).Panel p (Line (p x) (p y)) := by
  apply Panel.direct (Grows.edge xy).disk (cellE (by simp))
  · intro u h
    obtain ⟨t,rfl⟩ := on_edge xy (at_rod.mp h)
    exact ⟨t,dev_along _ _ _ _⟩
  · rintro z ⟨t,rfl⟩
    exact ⟨_,along_at (by simp) t,dev_along _ _ _ _⟩

end GP.Poly
end

/-!
## Three families of Euclidean patches, including collinear and collapsed pieces
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Family

section Line
variable {U V W t z : Plane} {r : ℝ}

theorem mix_left (a c : Plane) (t s : ℝ) :
    mix a (mix a c t) s = mix a c (s*t) := by unfold mix; module

theorem mix_right (a c : Plane) (t s : ℝ) :
    mix (mix a c t) c s = mix a c (t+s*(1-t)) := by unfold mix; module

theorem Line.split (mid : V = mix U W r) (lo : 0 < r) (hi : r < 1) :
    Line U W t ↔ Line U V t ∨ Line V W t := by
  subst V
  constructor
  · rintro ⟨s,rfl⟩
    rcases le_total s.val r with h|h
    · left
      refine ⟨⟨s.val/r,div_nonneg s.property.1 lo.le,(div_le_one lo).mpr h⟩,?_⟩
      rw [mix_left,div_mul_cancel₀ _ lo.ne']
    · right
      have pos := sub_pos.mpr hi
      refine ⟨⟨(s.val-r)/(1-r),div_nonneg (sub_nonneg.mpr h) pos.le,
        (div_le_one pos).mpr (by linarith [s.property.2])⟩,?_⟩
      rw [mix_right,div_mul_cancel₀ _ pos.ne',add_sub_cancel]
  · rintro (⟨s,rfl⟩|⟨s,rfl⟩)
    · exact ⟨⟨s.val*r,mul_nonneg s.property.1 lo.le,(mul_le_of_le_one_left lo.le s.property.2).trans hi.le⟩,
        mix_left _ _ _ _⟩
    · refine ⟨⟨r+s.val*(1-r),add_nonneg lo.le (mul_nonneg s.property.1 (sub_nonneg.mpr hi.le)),
        ?_⟩,mix_right _ _ _ _⟩
      linarith [mul_le_mul_of_nonneg_right s.property.2 (sub_nonneg.mpr hi.le)]

theorem Line.through (mid : V = mix U W r) (lo : 0 < r) (hi : r < 1)
    (a : Line U V t) (b : Line V W z) :
    euclid t V + euclid V z = euclid t z := by
  obtain ⟨s,rfl⟩ := a
  obtain ⟨q,rfl⟩ := b
  subst V
  have l : 0 ≤ r - s.val*r := by linarith [mul_le_mul_of_nonneg_right s.property.2 lo.le]
  have rr := mul_nonneg q.property.1 (sub_nonneg.mpr hi.le)
  rw [mix_left,mix_right]
  simp only [euclid,mix_distance,abs_of_nonneg l,abs_of_nonneg (by linarith :
    0 ≤ r + q.val * (1-r) - r),abs_of_nonneg (by linarith :
    0 ≤ r + q.val * (1-r) - s.val*r)]
  ring

end Line

variable [Fintype I] {p : I → Plane} {A B : Poly I} {C E G : Plane → Prop}
  {d : I} {r : ℝ}

lemma Panel.fuse (a : A.Panel p C) (b : B.Panel p E) (covers : ∀ t, G t ↔ C t ∨ E t)
    (mid : ∀ t z, C t → E z → ∃ u, A.At u ∧ B.At u ∧
      euclid t (dev p u) + euclid (dev p u) z = euclid t z) : (A ⊔ B).Panel p G := by
  constructor
  · intro u h
    apply (covers _).mpr
    exact (at_sup.mp h).imp (a.inside u) (b.inside u)
  · intro z h
    rcases (covers z).mp h with l|t
    · obtain ⟨u,hu,e⟩ := a.covers z l
      exact ⟨u,hu.sub le_sup_left,e⟩
    · obtain ⟨u,hu,e⟩ := b.covers z t
      exact ⟨u,hu.sub le_sup_right,e⟩
  · intro H l sub u v i j
    obtain ⟨la,lb⟩ := sup_le_iff.mp sub
    have cross (x y) (t : A.At x) (z : B.At y) :
        H.cost p x y ≤ euclid (dev p x) (dev p y) := by
      obtain ⟨w,sa,sb,eq⟩ := mid _ _ (a.inside _ t) (b.inside _ z)
      exact (l.tri p (t.sub la) (sa.sub la) (z.sub lb)).trans
        ((add_le_add (a.cheap l la t sa) (b.cheap l lb sb z)).trans eq.le)
    rcases at_sup.mp i with s|s <;> rcases at_sup.mp j with t|t
    · exact a.cheap l la s t
    · exact cross _ _ s t
    · rw [l.symm _ (s.sub lb) (t.sub la),euclid_laws.symm]
      exact cross _ _ t s
    · exact b.cheap l lb s t

lemma panel_chain (ab : a ≠ b) (bc : b ≠ c)
    (mid : p b = mix (p a) (p c) r) (lo : 0 < r) (hi : r < 1) :
    (rod a b ⊔ rod b c).Panel p (Line (p a) (p c)) := by
  apply (panel_rod p ab).fuse (panel_rod p bc) (fun _ => Line.split mid lo hi)
  intro t z l h
  refine ⟨basis b,at_basis (by simp),at_basis (by simp),?_⟩
  rw [dev_basis]
  exact Line.through mid lo hi l h

lemma panel_flat (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (mid : p b = mix (p a) (p c) r) (lo : 0 ≤ r) (hi : r ≤ 1) :
    (tri a b c).Panel p (Line (p a) (p c)) := by
  have s := panel_tri p ab bc ca
  refine ⟨fun _ h => Tri.flat mid lo hi (s.inside _ h),?_,s.cheap⟩
  rintro _ ⟨u,rfl⟩
  exact ⟨_,along_at (by simp) u,dev_along _ _ _ _⟩

lemma panel_old (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (cd : c ≠ d) (da : d ≠ a)
    (mid : p b = mix (p a) (p c) r) (lo : 0 ≤ r) (hi : r ≤ 1) :
    (tri a b c ⊔ tri c d a).Panel p (Tri (p a) (p c) (p d)) := by
  rw [tri_cycle c,tri_cycle d]
  apply (panel_flat ab bc ca mid lo hi).fuse (panel_tri p ca.symm cd da)
  · intro t
    refine ⟨Or.inr,?_⟩
    rintro (⟨i,rfl⟩|h)
    · exact Tri.side _ _ _ i
    · exact h
  · rintro _ z ⟨i,rfl⟩ _
    refine ⟨along a c i.val,along_at (by simp) _,along_at (by simp) _,?_⟩
    rw [dev_along,euclid_laws.refl,zero_add]

lemma panel_new (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (da : d ≠ a) (bd : b ≠ d)
    (mid : p b = mix (p a) (p c) r) (lo : 0 < r) (hi : r < 1) :
    (tri b c d ⊔ tri d a b).Panel p (Tri (p a) (p c) (p d)) := by
  rw [sup_comm,tri_cycle d]
  apply (panel_tri p ab bd da).fuse (panel_tri p bc cd bd.symm)
  · intro t
    exact ⟨Tri.cover mid lo hi,Or.rec (Tri.left mid lo.le hi.le) (Tri.right mid lo.le hi.le)⟩
  · intro t z l h
    obtain ⟨s,u,e⟩ := Tri.intersect mid lo.le hi.le l h
    refine ⟨along b d u.val,along_at (by simp) _,along_at (by simp) _,?_⟩
    rw [dev_along,← e]
    exact mix_split _ _ s.property.1 s.property.2

end GP.Poly
end

/-!
## Flipping a weak triangle preserves the entire marked comparison
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh
variable {A B C F : Poly I} {d : I}

def border (A B C F : Poly I) := A ⊔ B ⊔ C ⊔ F

def patch (a b c d : I) := tri a b c ⊔ tri c d a

theorem square_eq : square A B C F a b c d = border A B C F ⊔ patch a b c d := by
  unfold square glue border patch
  ac_rfl

theorem turned_eq : square B C F A b c d a = border A B C F ⊔ patch b c d a := by
  unfold square glue border patch
  ac_rfl

lemma Quad.border_V (q : Quad A B C F a b c d) :
    (border A B C F ⊔ patch a b c d).V = (border A B C F).V := by
  rw [← square_eq,square,sup_V,q.l.verts,q.r.verts]
  simp only [border,sup_V]
  ac_rfl

lemma Quad.off (q : Quad A B C F a b c d) :
    (c ∉ A.V ∧ d ∉ A.V) ∧ (d ∉ B.V ∧ a ∉ B.V) ∧
    (a ∉ C.V ∧ b ∉ C.V) ∧ (b ∉ F.V ∧ c ∉ F.V) := by
  have u := q.l.info
  have v := q.r.info
  have h := q.rotate.l.info
  have k := q.rotate.r.info
  grind

variable [Fintype I] {u : Wt I} {p : I → Plane}

lemma Quad.patch_support (q : Quad A B C F a b c d) (m : (patch a b c d).At u) :
    u ∈ simplex {a,b,c,d} := by
  obtain ⟨_,_,_,_,ab,bc,ca,_⟩ := q.l.info
  obtain ⟨_,_,_,_,cd,da,ac,_⟩ := q.r.info
  rcases at_sup.mp m with l|r
  · exact simplex_sub (by simp [insert_subset_iff]) ((at_tri ab bc ca).mp l)
  · exact simplex_sub (by simp [insert_subset_iff]) ((at_tri cd da ac).mp r)

lemma Quad.transfer (q : Quad A B C F a b c d) (hu : (border A B C F).At u)
    (su : u ∈ simplex {a,b,c,d}) (m : s(a,b) ∈ D.E) (n : s(b,c) ∈ D.E)
    (r : s(c,d) ∈ D.E) (t : s(d,a) ∈ D.E) : D.At u := by
  have off := q.off
  simp only [border,at_sup] at hu
  rcases hu with ((l|l)|l)|l
  · apply at_simplex (cellE m)
    apply simplex_inter (q.l.l.disk.support l) su
    intro i h e
    simp at e ⊢
    grind
  · apply at_simplex (cellE n)
    apply simplex_inter (q.l.r.disk.support l) su
    intro i h e
    simp at e ⊢
    grind
  · apply at_simplex (cellE r)
    apply simplex_inter (q.r.l.disk.support l) su
    intro i h e
    simp at e ⊢
    grind
  · apply at_simplex (cellE t)
    apply simplex_inter (q.r.r.disk.support l) su
    intro i h e
    simp at e ⊢
    grind

lemma Quad.attachment (q : Quad A B C F a b c d) (hu : (border A B C F).At u) :
    (patch a b c d).At u ↔ (patch b c d a).At u := by
  constructor
  · intro m
    exact q.transfer hu (q.patch_support m) (by simp [patch]) (by simp [patch])
      (by simp [patch]) (by simp [patch])
  · intro m
    have hu' : (border B C F A).At u := by
      rwa [show border B C F A = border A B C F by unfold border; ac_rfl]
    exact q.rotate.transfer hu' (q.rotate.patch_support m) (by simp [patch]) (by simp [patch])
      (by simp [patch]) (by simp [patch])

end GP.Poly
end

/-!
## Retiling a strictly convex quadrilateral, also in the presence of attachments
-/

noncomputable section
namespace GP
open Family

structure Turns (a b c d : Plane) : Prop where
  abc : 0 < area2 a b c
  bcd : 0 < area2 b c d
  cda : 0 < area2 c d a
  dab : 0 < area2 d a b

structure InFour (a b c d x : Plane) : Prop where
  ab : 0 ≤ area2 a b x
  bc : 0 ≤ area2 b c x
  cd : 0 ≤ area2 c d x
  da : 0 ≤ area2 d a x

namespace Turns
variable {a b c d x y : Plane}

lemma rot (q : Turns a b c d) : Turns b c d a :=
  ⟨q.bcd,q.cda,q.dab,q.abc⟩

lemma inside (q : Turns a b c d) (h : Tri a b c x) : InFour a b c d x := by
  obtain ⟨p,r,_⟩ := (tri_iff q.abc).mp h
  refine ⟨p,r,h.side_test _ _ q.cda.le ?_ (by simp),
    h.side_test _ _ (by simp) q.dab.le ?_⟩
  · rw [← area_cycle b c d]
    exact q.bcd.le
  · rw [← area_cycle c d a]
    exact q.cda.le

lemma halves (q : Turns a b c d) (x : Plane) :
    InFour a b c d x ↔ Tri a b c x ∨ Tri c d a x := by
  constructor
  · intro h
    rcases le_total 0 (area2 c a x) with l|l
    · exact .inl ((tri_iff q.abc).mpr ⟨h.ab,h.bc,l⟩)
    · exact .inr ((tri_iff q.cda).mpr
        ⟨h.cd,h.da,by rw [area_reverse c a x]; linarith⟩)
  · rintro (l|r)
    · exact q.inside l
    · have h := q.rot.rot.inside r
      exact ⟨h.cd,h.da,h.ab,h.bc⟩

lemma meet (q : Turns a b c d) (l : Tri a b c x) (r : Tri c d a y) :
    ∃ t u : Interval, mix x y t.val = mix a c u.val := by
  obtain ⟨t,e⟩ := between_sides ((tri_iff q.abc).mp l).2.2 ((tri_iff q.cda).mp r).2.2
  have sx := q.inside l
  have sy := q.rot.rot.inside r
  have inside (i j : Plane) (m : 0 ≤ area2 i j x) (n : 0 ≤ area2 i j y) :
      0 ≤ area2 i j (mix x y t.val) := by
    rw [area_mix]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) m) (mul_nonneg t.property.1 n)
  have h : Tri a c d (mix x y t.val) := by
    apply (tri_iff (by rw [area_cycle a c d]; exact q.cda)).mpr
    exact ⟨by rw [area_reverse c a,e];simp,inside _ _ sx.cd sy.ab,inside _ _ sx.da sy.bc⟩
  exact ⟨t,h.on_side (by rw [area_cycle]; exact q.cda) (by rw [area_reverse c a,e];simp)⟩

end Turns

namespace Poly
open Finset
open scoped Classical
variable {I : Type} {A B C F : Poly I} {p : I → Plane} {a b c d : I}

lemma positive_square : (square A B C F a b c d).Positive p ↔
    ((A.Positive p ∧ B.Positive p) ∧ 0 < area2 (p a) (p b) (p c)) ∧
    ((C.Positive p ∧ F.Positive p) ∧ 0 < area2 (p c) (p d) (p a)) := by
  simp only [square,glue,positive_sup,positive_tri]

lemma turn_positive (g : (square A B C F a b c d).Positive p)
    (s : GP.Turns (p a) (p b) (p c) (p d)) :
    (square B C F A b c d a).Positive p := by
  obtain ⟨⟨⟨u,v⟩,_⟩,⟨⟨w,x⟩,_⟩⟩ := positive_square.mp g
  exact positive_square.mpr ⟨⟨⟨v,w⟩,s.bcd⟩,⟨⟨x,u⟩,s.dab⟩⟩

variable [Fintype I]

lemma Quad.panel (q : Quad A B C F a b c d)
    (s : GP.Turns (p a) (p b) (p c) (p d)) :
    (patch a b c d).Panel p (InFour (p a) (p b) (p c) (p d)) := by
  obtain ⟨_,_,_,_,ab,bc,ca,_⟩ := q.l.info
  obtain ⟨_,_,_,_,cd,da,ac,_⟩ := q.r.info
  apply (panel_tri p ab bc ca).fuse (panel_tri p cd da ac) s.halves
  intro x y l r
  obtain ⟨t,u,h⟩ := s.meet l r
  refine ⟨along a c u.val,along_at (by simp) _,along_at (by simp) _,?_⟩
  rw [dev_along,← h]
  exact mix_split _ _ t.property.1 t.property.2

end Poly
end GP
end

/-!
## A purely local diagonal test

The difference of the parabolic lifting functionals is invariant under
translations. A strict improvement always gives a convex quadrilateral.
-/

noncomputable section
namespace GP

lemma cross_sum (a b c d : Plane) :
    area2 b c d + area2 d a b = area2 c d a + area2 a b c := by
  have h := area_parts a b c d
  rw [area_swap c a d, ← area_cycle d a b] at h
  linarith

lemma cross_vec (a b c d : Plane) :
    area2 b c d • a + area2 d a b • c = area2 c d a • b + area2 a b c • d := by
  have h := area_resolve a b c d
  rw [area_swap c a d,← area_cycle d a b,neg_smul] at h
  rw [← h]
  abel

def gap (φ : Plane → ℝ) (a b c d : Plane) :=
  area2 b c d * φ a + area2 d a b * φ c -
    (area2 c d a * φ b + area2 a b c * φ d)

def radial (z x : Plane) := ‖x-z‖^2

abbrev liftGap (z : Plane) := gap (radial z)

lemma liftGap.center (z a b c d : Plane) : liftGap z a b c d = liftGap 0 a b c d := by
  have v := congrArg (fun u => inner ℝ u z) (cross_vec a b c d)
  simp only [inner_add_left,real_inner_smul_left] at v
  simp only [liftGap,gap,radial,sub_zero,norm_sub_sq_real]
  linear_combination -2 * v + ‖z‖^2 * cross_sum a b c d

lemma weighted_norm (a b : Plane) (u v : ℝ) :
    (u+v) * (u*‖a‖^2 + v*‖b‖^2) =
      ‖u • a + v • b‖^2 + u*v*‖a-b‖^2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow, sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
  ring

lemma liftGap.product (a b c d : Plane) :
    (area2 b c d + area2 d a b) * liftGap 0 a b c d =
    area2 b c d * area2 d a b * ‖a-c‖^2 - area2 c d a * area2 a b c * ‖b-d‖^2 := by
  simp only [liftGap,gap,radial,sub_zero]
  rw [mul_sub,weighted_norm,cross_sum,weighted_norm,cross_vec]
  ring

theorem liftGap.convex {a b c d : Plane} (l : 0 < area2 a b c)
    (r : 0 < area2 c d a) (h : 0 < liftGap 0 a b c d) : Turns a b c d := by
  have total : 0 < area2 b c d + area2 d a b := by rw [cross_sum]; exact add_pos r l
  have k := mul_pos total h
  rw [liftGap.product] at k
  have pos := (mul_nonneg (mul_pos r l).le (sq_nonneg ‖b-d‖)).trans_lt (sub_pos.mp k)
  have pair := pos_of_mul_pos_left pos (sq_nonneg ‖a-c‖)
  rcases (mul_pos_iff.mp pair) with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨l,u,r,v⟩
  · linarith

def liftedMass (φ : Plane → ℝ) (a b c : Plane) := area2 a b c * (φ a + φ b + φ c)

lemma mass_cycle (φ : Plane → ℝ) (a b c : Plane) : liftedMass φ a b c = liftedMass φ b c a := by
  unfold liftedMass
  rw [area_cycle]
  ring

lemma mass_gap (φ : Plane → ℝ) (a b c d : Plane) :
    liftedMass φ a b c + liftedMass φ c d a - (liftedMass φ b c d + liftedMass φ d a b) =
      gap φ a b c d := by
  unfold liftedMass gap
  linear_combination -(φ a+φ b+φ c+φ d)*cross_sum a b c d

end GP
end
