module

public import GP.Crossings

/-!
# 删去临时平角点，完成切缝

处理切缝与旧网格边的交点，在局部扇形中选取可翻的对角线。
最终 clear_cut 只保留原来的网格顶点及切缝终点的原像作为新顶点。
-/

@[expose] public section

/-! An isometry fixing all surviving vertices. Both the convex diagonal
change and erasure of a flat vertex are instances of this lemma. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H U A B : Poly I} {p : I → Plane}
    {C : Plane → Prop} {i j v : I}

structure Retile (D H : Poly I) (p : I → Plane) where
  map : SeamMap D p H p
  inj : Function.Injective map.down
  fixed : ∀ i : H.V, (map.down (H.mark i)).val = basis i.val

lemma panel_inverse (a : A.Panel p C) (old : (U ⊔ A).Placed p)
    {f g : Wt I → Wt I} (hf : ∀ x, U.At x → f x = x) (hg : ∀ x, U.At x → g x = x)
    (localf : ∀ x, A.At x → B.At (f x) ∧ dev p (f x) = dev p x)
    (localg : ∀ x, B.At x → A.At (g x) ∧ dev p (g x) = dev p x)
    (x : Wt I) (m : (U ⊔ A).At x) : g (f x) = x := by
  rcases at_sup.mp m with h|h
  · rw [hf _ h,hg _ h]
  obtain ⟨n,e⟩ := localf _ h
  obtain ⟨k,r⟩ := localg _ n
  have sub : (U ⊔ A).At (g (f x)) := k.sub le_sup_right
  have le := a.cheap old.disk.conn le_sup_right k h
  rw [r,e,euclid_laws.refl,cost_at sub m] at le
  exact congrArg Subtype.val (old.separated
    (le_antisymm le ((old.disk.conn.laws _).nn _ _)))

theorem panel_retile (a : A.Panel p C) (b : B.Panel p C)
    (old : (U ⊔ A).Placed p) (new : (U ⊔ B).Placed p)
    (common : ∀ x, U.At x → (A.At x ↔ B.At x))
    (labels : (U ⊔ B).V = U.V) : Nonempty (Retile (U ⊔ A) (U ⊔ B) p) := by
  obtain ⟨f,hf,lands,_,localf⟩ := Chroma.panelMap a b old.disk.conn new.disk.conn
    (fun x t => (common x t).mp)
  obtain ⟨g,hg,returns,rev,localg⟩ := Chroma.panelMap b a new.disk.conn old.disk.conn
    (fun x t => (common x t).mpr)
  let G : (U ⊔ B).X → (U ⊔ A).X := fun x => ⟨_,returns _ x.property⟩
  let s : SeamMap (U ⊔ A) p (U ⊔ B) p := {
    old := old
    new := new
    down := G
    onto := fun x => ⟨⟨_,lands _ x.property⟩,Subtype.ext (panel_inverse a old hf hg localf localg _ x.property)⟩
    point := by
      intro x
      change dev p (g x.val) = dev p x.val
      rcases at_sup.mp x.property with h|h
      · rw [hg _ h]
      exact (localg _ h).2
    short := by
      intro x y
      have h := rev _ _ x.property y.property
      rw [cost_at (returns _ x.property) (returns _ y.property),cost_at x.property y.property] at h
      exact h }
  refine ⟨s,?_,fun i => hg _ (at_basis (by rw [← labels];exact i.property))⟩
  intro x y eq
  have ex := panel_inverse b new hg hf localg localf _ x.property
  have ey := panel_inverse b new hg hf localg localf _ y.property
  exact Subtype.ext (ex.symm.trans ((congrArg f (congrArg Subtype.val eq)).trans ey))

namespace Retile
variable (s : Retile D H p)

def refl (g : D.Placed p) : Retile D D p where
  map := ⟨g,g,id,Function.surjective_id,fun _ => rfl,fun _ _ => le_rfl⟩
  inj := Function.injective_id
  fixed _ := rfl

def comp (s : Retile D H p) (t : Retile H U p) : Retile D U p where
  map := s.map.comp t.map
  inj := s.inj.comp t.inj
  fixed j := by
    obtain ⟨i,k⟩ := At.corner s.map.new.disk (x := t.map.down (U.mark j)) ⟨_,t.fixed j⟩
    change (s.map.down (t.map.down (U.mark j))).val = _
    rw [k,s.fixed]
    exact (congrArg Subtype.val k.symm).trans (t.fixed j)

include s in
lemma old (i : H.V) : i.val ∈ D.V :=
  (basis_mem _ _).mp (s.fixed i ▸ s.map.old.disk.support (s.map.down (H.mark i)).property)

lemma mark (i : H.V) : s.map.down (H.mark i) = D.mark ⟨i.val,s.old i⟩ :=
  Subtype.ext (s.fixed i)

end Retile
end GP.Poly
end

/-! Removing a spoke by a convex diagonal change preserves the boundary,
the intrinsic metric, and the supporting lines of all flat vertices. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} {D H A B C F : Poly I} {p : I → Plane} {v a b c i j k : I}

lemma Free.missing (e : D.Free i j) (t : (a,b,c) ∈ D.T) : (i,j) ≠ (a,b) := by
  intro eq
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact e.2 _ t

lemma Quad.old_free (q : Quad A B C F v a b c) (e : (square B C F A a b c v).Free i j) :
    (square A B C F v a b c).Free i j := by
  have u := e.missing (show (a,b,c) ∈ (square B C F A a b c v).T by simp [square,glue])
  have w := e.missing (show (b,c,a) ∈ (square B C F A a b c v).T by simp [square,glue])
  have m := e.missing (show (c,v,a) ∈ (square B C F A a b c v).T by simp [square,glue])
  have n := e.missing (show (v,a,c) ∈ (square B C F A a b c v).T by simp [square,glue])
  have l := e.missing (show (c,a,b) ∈ (square B C F A a b c v).T by simp [square,glue])
  have r := e.missing (show (a,c,v) ∈ (square B C F A a b c v).T by simp [square,glue])
  have ij := e.1
  rw [q.rotate.edges,mem_insert] at ij
  have side : s(i,j) ∈ A.E ∪ B.E ∪ C.E ∪ F.E := by
    rcases ij with h|h
    · rw [Sym2.eq_iff] at h
      grind
    simpa only [union_assoc,union_left_comm,union_comm] using h
  have diag : s(i,j) ≠ s(v,b) := fun h => q.diagonal (h ▸ side)
  refine ⟨by rw [q.edges];exact mem_insert_of_mem side,fun k f => ?_⟩
  rw [square_eq,patch,sup_T,sup_T] at f
  rw [turned_eq] at e
  rcases mem_union.mp f with f|f
  · exact e.2 _ (mem_union_left _ f)
  simp only [tri_T,mem_union,mem_insert,mem_singleton] at f
  rw [Ne,Sym2.eq_iff] at diag
  grind

lemma Quad.less (q : Quad A B C F v a b c) :
    ((square B C F A a b c v).valence v).card < ((square A B C F v a b c).valence v).card := by
  have va := q.l.l.ends.2.2
  have vc := q.r.r.ends.2.2.symm
  have side (i) (m : i ∈ (square B C F A a b c v).valence v) :
      s(v,i) ∈ A.E ∪ B.E ∪ C.E ∪ F.E := by
    rw [q.rotate.disk.mem_valence,q.rotate.edges,mem_insert,Sym2.eq_iff] at m
    rcases m with m|m
    · exact (m.elim (fun h => va h.1) (fun h => vc h.1)).elim
    simpa only [union_assoc,union_left_comm,union_comm] using m
  apply card_lt_card
  refine ⟨fun i m => ?_,fun s => q.diagonal (side b (s ?_))⟩
  · rw [q.disk.mem_valence,q.edges]
    exact mem_insert_of_mem (side i m)
  rw [q.disk.mem_valence,q.edges]
  exact mem_insert_self _ _

variable [Fintype I]

theorem Quad.flip_map (q : Quad A B C F v a b c)
    (g : (square A B C F v a b c).Placed p) (s : Turns (p v) (p a) (p b) (p c)) :
    Nonempty (Retile (square A B C F v a b c) (square B C F A a b c v) p) := by
  have h : (square B C F A a b c v).Placed p :=
    ⟨q.rotate.disk,turn_positive g.pos s,by rw [← q.same_vertices];exact g.many⟩
  have labels := q.same_vertices
  rw [square_eq] at g
  rw [turned_eq] at h
  rw [square_eq,turned_eq] at labels ⊢
  have next := q.rotate.panel s.rot
  have eq : InFour (p a) (p b) (p c) (p v) = InFour (p v) (p a) (p b) (p c) := by
    ext x
    exact ⟨fun h => ⟨h.da,h.ab,h.bc,h.cd⟩,fun h => ⟨h.bc,h.cd,h.da,h.ab⟩⟩
  rw [eq] at next
  exact panel_retile (q.panel s) next g h (fun _ m => q.attachment m) (labels.symm.trans q.border_V)

def KeepsFlat (D H : Poly I) (p : I → Plane) :=
  ∀ i : H.V, D.FlatPoint p i.val → H.FlatPoint p i.val

lemma Retile.unchanged (s : Retile D H p) (edges : ∀ ⦃i j⦄, H.Free i j → D.Free i j) :
    D.KeepsFlat H p := by
  rintro i ⟨b,n,h,k⟩
  exact ⟨b,n,h.pull s.map (s.mark i),fun _ e => k (e.imp (fun h => edges h) (fun h => edges h))⟩

end GP.Poly
end

/-! If the fan has become two triangles with straight boundary at v,
replace them by a single triangle. No other boundary interval changes. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} {D H A B C F : Poly I} {p : I → Plane} {v a b c i j k : I}

lemma Disk.three (g : D.Disk) (t : (a,b,c) ∈ D.T) : 3 ≤ D.V.card := by
  obtain ⟨ab,bc,ca⟩ := g.distinct t
  have le : (tri a b c).V.card ≤ D.V.card := card_le_card (g.tri_le t).1
  rwa [tri_V,card_insert_of_notMem (by simp [ab,ca.symm]),card_pair bc] at le

namespace Quad
variable (q : Quad A B C F v a b c)
    (l : (square A B C F v a b c).Free a v)
    (r : (square A B C F v a b c).Free v c)
include q

include l r in
lemma peel : square A B C F v a b c = (B ⊔ C) ⊔ patch v a b c := by
  have x := q.l.l.both ⟨by rw [Sym2.eq_swap];exact q.l.l.free.1,
    fun i m => l.2 i (by simp [square,glue,m])⟩
  have y := q.r.r.both ⟨by rw [Sym2.eq_swap];exact q.r.r.free.1,
    fun i m => r.2 i (by simp [square,glue,m])⟩
  have le : A ≤ patch v a b c := x.symm ▸
    (((triangle q.l.l.ends.2.2 q.l.r.ends.2.2 q.center.r.ends.2.2).disk.rod_le
      (by simp : s(v,a) ∈ (tri v a b).E)).trans le_sup_left)
  have ri : F ≤ patch v a b c := y.symm ▸
    (((triangle q.r.l.ends.2.2 q.r.r.ends.2.2 q.center.l.ends.2.2).disk.rod_le
      (by simp : s(c,v) ∈ (tri b c v).E)).trans le_sup_right)
  rw [square_eq,show border A B C F ⊔ patch v a b c =
    (B ⊔ C) ⊔ (A ⊔ (F ⊔ patch v a b c)) by unfold border;ac_rfl,
    sup_eq_right.mpr ri,sup_eq_right.mpr le]

lemma clean_labels (l : (square A B C F v a b c).Free a v)
    (r : (square A B C F v a b c).Free v c) :
    (glue B C a b c).V = (square A B C F v a b c).V.erase v := by
  have m := q.rotate.l.info
  have off := q.off
  rw [q.rotate.l.verts,q.peel l r]
  ext i
  simp [patch]
  grind

include l r in
lemma shortened {i j} (f : (glue B C a b c).Free i j) :
    (square A B C F v a b c).Free i j ∨ (i = a ∧ j = c) := by
  by_cases e : i = a ∧ j = c
  · exact .inr e
  have m := f.missing (show (a,b,c) ∈ (glue B C a b c).T by simp [glue])
  have n := f.missing (show (b,c,a) ∈ (glue B C a b c).T by simp [glue])
  have h := f.missing (show (c,a,b) ∈ (glue B C a b c).T by simp [glue])
  have edge := f.1
  rw [q.rotate.l.edges,mem_insert,Sym2.eq_iff] at edge
  have side : s(i,j) ∈ B.E ∪ C.E := by grind
  have vi : i ≠ v := (mem_erase.mp ((q.clean_labels l r) ▸
    (q.rotate.l.build.disk.verts f.1).1)).1
  have vj : j ≠ v := (mem_erase.mp ((q.clean_labels l r) ▸
    (q.rotate.l.build.disk.verts f.1).2.1)).1
  left
  rw [q.peel l r]
  refine ⟨mem_union_left _ side,fun k t => ?_⟩
  rcases mem_union.mp t with t|t
  · exact f.2 _ (mem_union_left _ t)
  simp only [patch,sup_T,tri_T,mem_union,mem_insert,mem_singleton] at t
  grind

variable [Fintype I]

lemma shrink_common (u : Wt I) (h : (B ⊔ C).At u) :
    (patch v a b c).At u ↔ (tri a b c).At u := by
  have hv : u v = 0 := by
    rcases at_sup.mp h with k|k
    · exact (q.l.r.disk.support k).2.2 _ q.off.2.1.2
    exact (q.r.l.disk.support k).2.2 _ q.off.2.2.1.1
  constructor
  · intro t
    have d := q.patch_support t
    refine at_simplex (cellT (by simp : (a,b,c) ∈ (tri a b c).T)) ⟨d.1,d.2.1,fun i n => ?_⟩
    by_cases k : i = v
    · exact k.symm ▸ hv
    exact d.2.2 _ (by simp at n ⊢; tauto)
  have old : (border A B C F).At u := by
    simp only [border,at_sup] at h ⊢
    tauto
  exact fun k => (q.attachment old).mpr (k.sub le_sup_left)

include l r in
theorem erase_map (g : (square A B C F v a b c).Placed p)
    (mid : Middle (p a) (p v) (p c)) (pos : 0 < area2 (p a) (p b) (p c)) :
    Nonempty (Retile (square A B C F v a b c) (glue B C a b c) p) := by
  have d := q.rotate.l.build.disk
  obtain ⟨⟨⟨_,u⟩,_⟩,⟨⟨w,_⟩,_⟩⟩ := positive_square.mp g.pos
  have h : (glue B C a b c).Placed p :=
    ⟨d,positive_sup.mpr ⟨positive_sup.mpr ⟨u,w⟩,positive_tri.mpr pos⟩,
      d.three (by simp [glue] : (a,b,c) ∈ (glue B C a b c).T)⟩
  obtain ⟨t,m,n,e⟩ := mid.rev
  have ca := q.rotate.l.info.2.2.2.2.2.2.1
  have old : (patch v a b c).Panel p (Tri (p c) (p a) (p b)) :=
    panel_new q.r.r.ends.2.2 q.l.l.ends.2.2 q.l.r.ends.2.2 q.r.l.ends.2.2 q.center.l.ends.2.2 e m n
  have new : (tri a b c).Panel p (Tri (p c) (p a) (p b)) := by
    rw [← tri_cycle c a b]
    exact panel_tri p ca q.l.r.ends.2.2 q.r.l.ends.2.2
  rw [q.peel l r] at g ⊢
  exact panel_retile old new g h q.shrink_common q.rotate.l.verts

end Quad
end GP.Poly
end

/-! Pick an extreme neighbour in a fan on one side of a straight line.
The following determinant identity controls both turns of the quadrilateral. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical

lemma height_identity (v q x y z : Plane) :
    area2 v q y * area2 v x z =
      area2 v q x * area2 v y z + area2 v q z * area2 v x y := by
  simp only [area2,det,PiLp.sub_apply]
  ring

lemma area_sum (v a b c : Plane) : area2 a b c =
    area2 v a b + area2 v b c - area2 v a c := by
  simp only [area2,det,PiLp.sub_apply]
  ring

lemma middle_of_area {v a b c : Plane} (l : 0 < area2 v a b) (r : 0 < area2 v b c)
    (m : area2 v a c = 0) (pos : 0 < area2 a b c) : Middle a v c := by
  have ac : a ≠ c := fun e => pos.ne' (by rw [e,area13])
  have eq : area2 a c v = 0 := (area_cycle _ _ _).symm.trans m
  obtain ⟨t,h⟩ := det_zero_span (sub_ne_zero.mpr ac.symm) eq
  have mix' : v = mix a c t := by rw [mix,← h];abel
  obtain ⟨u,w⟩ := split_areas (d := b) mix'
  rw [area_reverse v a b,area_swap a c b] at u
  rw [area_swap v c b,area_swap a c b] at w
  refine ⟨t,?_,?_,mix'⟩
  · exact pos_of_mul_pos_left (b := area2 a b c) (by linarith only [l,u]) pos.le
  apply sub_pos.mp
  exact pos_of_mul_pos_left (b := area2 a b c) (by linarith only [r,w]) pos.le

variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane} {v a b c j : I} {q : Plane}

lemma Supported.positive (s : D.Supported p v q) (g : D.Placed p)
    (mem : v ∈ D.V) (n : p v ≠ q) :
    ∃ i ∈ D.valence v, 0 < area2 (p v) q (p i) := by
  obtain ⟨i,j,t,_⟩ := g.star_face (at_basis mem)
  have le := (g.disk.edges t).1
  have re : s(v,j) ∈ D.E := by rw [Sym2.eq_swap];exact (g.disk.edges t).2.2.1
  rcases (s le).eq_or_lt with h|h
  · rcases (s re).eq_or_lt with k|k
    · obtain ⟨x,e⟩ := det_zero_span (sub_ne_zero.mpr n.symm) h.symm
      have z := g.pos t
      change 0 < det _ _ at z
      rw [e,det_smul_left,show det (q - p v) (p j - p v) = 0 from k.symm,mul_zero] at z
      exact z.false.elim
    exact ⟨_,g.disk.mem_valence.mpr re,k⟩
  exact ⟨_,g.disk.mem_valence.mpr le,h⟩

omit [Fintype I] in
lemma highest_neighbor (pos : ∃ i ∈ D.valence v, 0 < area2 (p v) q (p i)) :
    ∃ b ∈ D.valence v, 0 < area2 (p v) q (p b) ∧
      (∀ j ∈ D.valence v, area2 (p v) q (p j) ≤ area2 (p v) q (p b)) ∧
      (∀ j ∈ D.valence v, 0 < area2 (p v) (p j) (p b) →
        area2 (p v) q (p j) < area2 (p v) q (p b)) := by
  let h (i : I) := area2 (p v) q (p i)
  obtain ⟨i,mi,hi⟩ := pos
  obtain ⟨x,mx,high⟩ := exists_max_image (D.valence v) h ⟨i,mi⟩
  have p0 := hi.trans_le (high i mi)
  let S := (D.valence v).filter (fun i => h i = h x)
  obtain ⟨b,mb,low⟩ := exists_min_image S (fun i => area2 (p v) (p x) (p i))
    ⟨x,mem_filter.mpr ⟨mx,rfl⟩⟩
  obtain ⟨mem,eq⟩ := mem_filter.mp mb
  refine ⟨b,mem,p0.trans_eq eq.symm,fun j u => (high j u).trans_eq eq.symm,?_⟩
  intro j u z
  apply lt_of_le_of_ne ((high j u).trans_eq eq.symm)
  intro e
  have jx : h j = h x := e.trans eq
  have m := low j (mem_filter.mpr ⟨u,jx⟩)
  have k := height_identity (p v) q (p x) (p j) (p b)
  change h j * _ = h x * _ + h b * _ at k
  rw [jx,eq] at k
  have l := mul_le_mul_of_nonneg_left m p0.le
  have r := mul_pos p0 z
  exact r.not_ge (by change h x * _ ≤ 0;linarith only [k,l])

end GP.Poly
end

/-! A flat vertex can either be erased at once, or a convex diagonal
change strictly reduces the number of its neighbours. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical

lemma top_turn {v q a b c : Plane}
    (l : 0 < area2 v a b) (r : 0 < area2 v b c)
    (hi : 0 < area2 v q b) (ha : 0 ≤ area2 v q a) (hc : 0 ≤ area2 v q c)
    (lo : area2 v q a < area2 v q b) (le : area2 v q c ≤ area2 v q b) :
    0 < area2 a b c ∧ (0 < area2 v a c ∨
      area2 v q a = 0 ∧ area2 v q c = 0 ∧ Middle a v c) := by
  have t := height_identity v q a b c
  have pos : 0 < area2 a b c := by
    rw [area_sum v]
    apply pos_of_mul_pos_right _ hi.le
    linarith only [t,mul_lt_mul_of_pos_right lo r,mul_le_mul_of_nonneg_right le l.le]
  refine ⟨pos,?_⟩
  by_cases x : 0 < area2 v a c
  · exact .inl x
  have zero := le_antisymm (le_of_not_gt x) (nonneg_of_mul_nonneg_right
    (t.symm ▸ add_nonneg (mul_nonneg ha r.le) (mul_nonneg hc l.le)) hi)
  rw [zero,mul_zero] at t
  have a0 := le_antisymm (nonpos_of_mul_nonpos_left
    (show area2 v q a * area2 v b c ≤ 0 by linarith only [t,mul_nonneg hc l.le]) r) ha
  have c0 := le_antisymm (nonpos_of_mul_nonpos_left
    (show area2 v q c * area2 v a b ≤ 0 by linarith only [t,mul_nonneg ha r.le]) l) hc
  exact .inr ⟨a0,c0,middle_of_area l r zero pos⟩

variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane} {v a b c : I} {q : Plane}

omit [Fintype I] in
lemma Supported.free_left (sup : D.Supported p v q) (g : D.Placed p)
    (l : (v,a,b) ∈ D.T) (hi : 0 < area2 (p v) q (p b)) (z : area2 (p v) q (p a) = 0) :
    D.Free a v := by
  refine ⟨by rw [Sym2.eq_swap];exact (g.disk.edges l).1,?_⟩
  intro x e
  have m := g.disk.cycle e
  have t := height_identity (p v) q (p x) (p a) (p b)
  rw [z,zero_mul] at t
  exact (add_pos_of_nonneg_of_pos
    (mul_nonneg (sup (g.disk.edges m).1) (g.pos l).le) (mul_pos hi (g.pos m))).ne t

omit [Fintype I] in
lemma Supported.free_right (sup : D.Supported p v q) (g : D.Placed p)
    (r : (v,b,c) ∈ D.T) (hi : 0 < area2 (p v) q (p b)) (z : area2 (p v) q (p c) = 0) :
    D.Free v c := by
  refine ⟨by rw [Sym2.eq_swap];exact (g.disk.edges r).2.2.1,?_⟩
  intro x e
  have t := height_identity (p v) q (p b) (p c) (p x)
  have m : s(v,x) ∈ D.E := by rw [Sym2.eq_swap];exact (g.disk.edges e).2.2.1
  rw [z,zero_mul] at t
  exact (add_pos_of_pos_of_nonneg
    (mul_pos hi (g.pos e)) (mul_nonneg (sup m) (g.pos r).le)).ne t

theorem FlatPoint.patch (h : D.FlatPoint p v) (g : D.Placed p) (mem : v ∈ D.V) :
    ∃ a b c, (v,a,b) ∈ D.T ∧ (b,c,v) ∈ D.T ∧
      (Turns (p v) (p a) (p b) (p c) ∨
        D.Free a v ∧ D.Free v c ∧ Middle (p a) (p v) (p c) ∧ 0 < area2 (p a) (p b) (p c)) := by
  obtain ⟨q,n,sup,edge⟩ := h
  obtain ⟨b,mb,hi,high,first⟩ := highest_neighbor (sup.positive g mem n)
  have e := g.disk.mem_valence.mp mb
  have L : ∃ a, (b,v,a) ∈ D.T := by
    by_contra! no
    exact hi.ne' (edge (.inr ⟨by rw [Sym2.eq_swap];exact e,no⟩))
  have R : ∃ c, (v,b,c) ∈ D.T := by
    by_contra! no
    exact hi.ne' (edge (.inl ⟨e,no⟩))
  obtain ⟨a,u⟩ := L
  obtain ⟨c,r⟩ := R
  have l := g.disk.cycle u
  have ea := (g.disk.edges l).1
  have ec : s(v,c) ∈ D.E := by rw [Sym2.eq_swap];exact (g.disk.edges r).2.2.1
  obtain ⟨pos,k|⟨z,t,m⟩⟩ := top_turn (g.pos l) (g.pos r) hi (sup ea) (sup ec)
    (first _ (g.disk.mem_valence.mpr ea) (g.pos l)) (high _ (g.disk.mem_valence.mpr ec))
  · exact ⟨a,b,c,l,g.disk.cycle r,.inl ⟨g.pos l,pos,g.pos (g.disk.cycle r),
      (area_cycle _ _ _).symm ▸ k⟩⟩
  exact ⟨a,b,c,l,g.disk.cycle r,
    .inr ⟨sup.free_left g l hi z,sup.free_right g r hi t,m,pos⟩⟩

end GP.Poly
end

/-! Remove the artificial vertices in two finite inductions, first on
valence, then on the number of remaining vertices. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H K : Poly I} {p : I → Plane} {v a b c : I}
    {M : Set D.X}

lemma Middle.line {a b c q : Plane} (h : Middle a b c)
    (e : area2 a q b = 0) : area2 a q c = 0 := by
  obtain ⟨t,pt,_,f⟩ := h
  rw [f,area_mix,area13,mul_zero,zero_add] at e
  exact (mul_eq_zero.mp e).resolve_left pt.ne'

lemma Retile.shorter (s : Retile D H p) (l : D.Free a v) (r : D.Free v c)
    (m : Middle (p a) (p v) (p c))
    (edges : ∀ ⦃i j⦄, H.Free i j → D.Free i j ∨ (i = a ∧ j = c)) :
    D.KeepsFlat H p := by
  rintro ⟨i,hi⟩ ⟨q,n,h,k⟩
  refine ⟨q,n,h.pull s.map (s.mark ⟨i,hi⟩),?_⟩
  rintro j (e|e)
  · rcases edges e with f|⟨rfl,rfl⟩
    · exact k (.inl f)
    exact m.line (k (.inl l))
  rcases edges e with f|⟨rfl,rfl⟩
  · exact k (.inr f)
  exact m.rev.line (k (.inr r))

theorem FlatPoint.erase {D : Poly I} (g : D.Placed p) (mem : v ∈ D.V)
    (h : D.FlatPoint p v) :
    ∃ H, Nonempty (Retile D H p) ∧ H.V = D.V.erase v ∧ D.KeepsFlat H p := by
  obtain ⟨a,b,c,e,f,turn⟩ := h.patch g mem
  obtain ⟨A,B,C,F,q,rfl⟩ := g.disk.patch e f
  rcases turn with convex|⟨l,r,m,pos⟩
  · obtain ⟨s⟩ := q.flip_map g convex
    have flat := s.unchanged (fun _ _ => q.old_free)
    have k := q.same_vertices
    have mv := k ▸ mem
    obtain ⟨H,⟨t⟩,labels,keep⟩ :=
      FlatPoint.erase s.map.new mv (flat ⟨v,mv⟩ h)
    exact ⟨_,⟨s.comp t⟩,by rwa [k],fun i f => keep i (flat ⟨_,t.old i⟩ f)⟩
  obtain ⟨s⟩ := q.erase_map l r g m pos
  exact ⟨_,⟨s⟩,q.clean_labels l r,s.shorter l r m (fun _ _ => q.shortened l r)⟩
termination_by (D.valence v).card
decreasing_by subst D;exact q.less

/-- 重新剖分引理。任意指定保留的顶点集 K，只要要删去的顶点全是平角点，
就能在同一个平坦盘上恰好以 K 为顶点重新剖分。Retile 给出保持展开位置的等距对应。 -/
theorem Placed.retriangulate {D : Poly I} (g : D.Placed p) (K : Finset I)
    (sub : K ⊆ D.V) (flat : ∀ i ∈ D.V, i ∉ K → D.FlatPoint p i) :
    ∃ H, Nonempty (Retile D H p) ∧ H.V = K := by
  by_cases h : D.V ⊆ K
  · exact ⟨D,⟨Retile.refl g⟩,Subset.antisymm h sub⟩
  obtain ⟨i,hi,drop⟩ := not_subset.mp h
  obtain ⟨H,⟨s⟩,labels,keep⟩ := (flat i hi drop).erase g hi
  have k : K ⊆ H.V := by
    rw [labels]
    exact fun j hj => mem_erase.mpr ⟨fun e => drop (e ▸ hj),sub hj⟩
  obtain ⟨L,⟨t⟩,eq⟩ := Placed.retriangulate s.map.new K k
    (fun j m n => keep ⟨j,m⟩ (flat j (s.old ⟨j,m⟩) n))
  exact ⟨L,⟨s.comp t⟩,eq⟩
termination_by D.V.card
decreasing_by rw [labels];exact card_erase_lt_of_mem hi

/-- 切缝完成后，只保留原标记与切口终点的原像。 -/
theorem Padded.tidy (m : D.Padded p M) (g : D.Placed p) :
    ∃ (H : Poly I) (s : Retile D H p), ∀ x, s.map.down x ∈ M ↔ Corner x.val := by
  let K := D.V.filter (fun i => ∃ x ∈ M, x.val = basis i)
  have flat (i) (mem : i ∈ D.V) (n : i ∉ K) : D.FlatPoint p i :=
    m.side ⟨i,mem⟩ (fun h => n (mem_filter.mpr ⟨mem,D.mark ⟨i,mem⟩,h,rfl⟩))
  obtain ⟨H,⟨s⟩,labels⟩ := g.retriangulate K (filter_subset _ _) flat
  refine ⟨H,s,fun x => ⟨fun hx => ?_,fun cx => ?_⟩⟩
  · obtain ⟨i,e⟩ := At.corner g.disk (m.mark _ hx)
    have hi : i.val ∈ H.V := labels.symm ▸
      mem_filter.mpr ⟨i.property,_,hx,congrArg Subtype.val e⟩
    have eq : x = H.mark ⟨i.val,hi⟩ := s.inj (e.trans (s.mark ⟨i.val,hi⟩).symm)
    exact ⟨_,congrArg Subtype.val eq⟩
  obtain ⟨i,rfl⟩ := At.corner s.map.new.disk cx
  obtain ⟨y,hy,e⟩ := (mem_filter.mp (show i.val ∈ K from labels ▸ i.property)).2
  rwa [show s.map.down (H.mark i) = y from Subtype.ext ((s.fixed i).trans e.symm)]

end GP.Poly
end

/-! Add unused vertex names. Zero extension of barycentric coordinates
gives the inverse of restriction. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical

local instance (priority := 2000) {X Y : Type} : DecidableEq (X ⊕ Y) :=
  fun x y => Classical.propDecidable (x = y)
variable {I K : Type} {D H : Poly I} {a b c : I} {p : I → Plane}

def reserve (D : Poly I) (K : Type) : Poly (I ⊕ K) where
  V := D.V.image Sum.inl
  E := D.E.image (Sym2.map Sum.inl)
  T := D.T.image (fun u => (.inl u.1,.inl u.2.1,.inl u.2.2))

lemma reserve_sup (K : Type) : (D ⊔ H).reserve K = D.reserve K ⊔ H.reserve K := by
  ext1 <;> simp [reserve,image_union]

lemma reserve_rod (K : Type) :
    (rod a b).reserve K = rod (.inl a) (.inl b) := by ext1 <;> simp [reserve]

lemma reserve_tri (K : Type) :
    (tri a b c).reserve K = tri (.inl a) (.inl b) (.inl c) := by ext1 <;> simp [reserve]

lemma Free.reserve (e : D.Free a b) (K : Type) : (D.reserve K).Free (.inl a) (.inl b) := by
  refine ⟨mem_image.mpr ⟨_,e.1,Sym2.map_mk _ _ _⟩,?_⟩
  intro k m
  obtain ⟨⟨x,y,z⟩,t,eq⟩ := mem_image.mp m
  simp at eq
  obtain ⟨rfl,rfl,_⟩ := eq
  exact e.2 _ t

lemma Grows.reserve (h : D.Grows a b) (K : Type) : (D.reserve K).Grows (.inl a) (.inl b) := by
  induction h with
  | edge n =>
    rw [reserve_rod]
    exact .edge (by simpa)
  | ear _ f l n ih =>
    rw [reserve_sup,reserve_tri]
    exact ih.ear (f.reserve K) (by simpa using l) (by simpa [Poly.reserve] using n)

lemma card_reserve (D : Poly I) (K : Type) : (D.reserve K).V.card = D.V.card :=
  card_image_of_injective _ Sum.inl_injective

def extendPos (p : I → Plane) (K : Type) : I ⊕ K → Plane := Sum.elim p (fun _ => 0)

lemma Placed.reserve (g : D.Placed p) (K : Type) : (D.reserve K).Placed (extendPos p K) := by
  obtain ⟨a,b,h⟩ := g.disk
  refine ⟨(h.reserve K).disk,?_,by rw [card_reserve];exact g.many⟩
  intro i j k t
  obtain ⟨⟨x,y,z⟩,f,e⟩ := mem_image.mp t
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact g.pos f

variable [Fintype I] [Fintype K] {u v : Wt (I ⊕ K)} {w : Wt I}

def restrictWt (u : Wt (I ⊕ K)) : Wt I := u ∘ Sum.inl
def extendWt (w : Wt I) (K : Type) : Wt (I ⊕ K) := Sum.elim w (fun _ => 0)

lemma restrict_tri (h : u ∈ simplex {.inl a,.inl b,.inl c}) :
    restrictWt u ∈ simplex {a,b,c} := by
  have z (k : K) : u (.inr k) = 0 := h.2.2 _ (by simp)
  refine ⟨fun _ => h.1 _,?_,fun i n => h.2.2 _ (by simpa using n)⟩
  have s := h.2.1
  rw [Fintype.sum_sum_type] at s
  simpa [z,restrictWt] using s

lemma extend_tri (h : w ∈ simplex {a,b,c}) (K : Type) [Fintype K] :
    extendWt w K ∈ simplex {.inl a,.inl b,.inl c} := by
  refine ⟨?_,?_,?_⟩
  · rintro (i|i)
    · exact h.1 i
    exact le_rfl
  · rw [Fintype.sum_sum_type]
    simpa [extendWt] using h.2.1
  rintro (i|i) e
  · exact h.2.2 _ (by simpa using e)
  rfl

lemma restrict_hop (g : D.Placed p) (h : (D.reserve K).Hop u v) :
    D.Hop (restrictWt u) (restrictWt v) := by
  obtain ⟨i,j,k,f,m,n⟩ := (g.reserve K).face h
  obtain ⟨⟨a,b,c⟩,t,e⟩ := mem_image.mp f
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,rfl⟩ := e
  exact ⟨_,cellT t,restrict_tri m,restrict_tri n⟩

lemma extend_at (g : D.Placed p) (h : D.At w) (K : Type) [Fintype K] : (D.reserve K).At (extendWt w K) := by
  obtain ⟨i,j,k,f,m,_⟩ := g.face h
  exact at_simplex (cellT (show (.inl i,.inl j,.inl k) ∈ (D.reserve K).T from
    mem_image.mpr ⟨_,f,rfl⟩)) (extend_tri m K)

lemma restrict_dev (p : I → Plane) (u : Wt (I ⊕ K)) :
    dev p (restrictWt u) = dev (extendPos p K) u := by
  simp [dev,Fintype.sum_sum_type,restrictWt,extendPos]

def Placed.forget (g : D.Placed p) (K : Type) [Fintype K] :
    SeamMap D p (D.reserve K) (extendPos p K) where
  old := g
  new := g.reserve K
  down x := ⟨_,restrict_hop g x.property⟩
  onto x := ⟨⟨_,extend_at g x.property K⟩,rfl⟩
  point x := restrict_dev p x.val
  short x y := by
    rw [← cost_at (restrict_hop g x.property) (restrict_hop g y.property),← cost_proj]
    have lands (u) (h : (D.reserve K).At u) : D.At (restrictWt u) := restrict_hop g h
    apply (g.reserve K).disk.conn.maximal (d := fun u v => D.cost p (restrictWt u) (restrictWt v))
      (fun _ t => (g.disk.conn.refl p (lands _ t)).le)
      (fun _ _ _ a b c => g.disk.conn.tri p (lands _ a) (lands _ b) (lands _ c)) _ x.property y.property
    intro u v m
    rw [g.disk.conn.hop p (restrict_hop g m),restrict_dev,restrict_dev]

lemma Placed.forget_inj (g : D.Placed p) (K : Type) [Fintype K] :
    Function.Injective (g.forget K).down := by
  intro x y h
  apply Subtype.ext
  funext i
  cases i with
  | inl j => exact congrFun (congrArg Subtype.val h) j
  | inr k =>
    have n : Sum.inr k ∉ (D.reserve K).V := by simp [Poly.reserve]
    rw [((g.reserve K).disk.support x.property).2.2 _ n,
      ((g.reserve K).disk.support y.property).2.2 _ n]

def reserved (a : D.V) (K : Type) : (D.reserve K).V :=
  ⟨.inl a.val,mem_image_of_mem _ a.property⟩

lemma Placed.forget_mark (g : D.Placed p) (K : Type) [Fintype K] (a : D.V) :
    (g.forget K).down ((D.reserve K).mark (reserved a K)) = D.mark a := by
  apply Subtype.ext
  change restrictWt (basis (reserved a K).val) = basis a.val
  ext i
  simp [restrictWt,basis,reserved]

lemma Placed.forget_corner (g : D.Placed p) (K : Type) [Fintype K] (x : (D.reserve K).X) :
    Corner ((g.forget K).down x).val ↔ Corner x.val := by
  constructor
  · intro m
    obtain ⟨i,h⟩ := At.corner g.disk m
    have e := g.forget_inj K (h.trans (g.forget_mark K i).symm)
    rw [e]
    exact ⟨_,rfl⟩
  intro m
  obtain ⟨⟨j,hj⟩,rfl⟩ := At.corner (g.reserve K).disk m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  rw [show (g.forget K).down ((D.reserve K).mark ⟨.inl i,_⟩) = D.mark ⟨i,hi⟩ from
    g.forget_mark K ⟨i,hi⟩]
  exact ⟨_,rfl⟩

end GP.Poly
end

/-! The complete geometric operation. A clear segment ending at an
extra marked point makes that point a boundary vertex. The only new
vertices are copies of existing vertices and the specified endpoint. -/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical
variable {I K : Type} [Fintype I] [Fintype K]
    {D : Poly I} {p : I → Plane} {a : D.V} {z : D.X}
    {H : Poly K} {q : K → Plane}

structure ClearCut (D : Poly I) (p : I → Plane) (a : D.V) (z : D.X)
    (H : Poly K) (q : K → Plane) extends SeamMap D p H q where
  outside : ∀ x, x ∉ D.interval p (D.mark a) z → toSeamMap.Single x
  labels : ∀ x, Corner x.val ↔ down x = z ∨ Corner (down x).val

lemma Placed.cut_spare (g : D.Placed p) (size : D.Spare) (f : D.Clear p (D.mark a) z)
    (n : ¬Corner z.val) : ∃ (H : Poly I) (q : I → Plane), Nonempty (ClearCut D p a z H q) := by
  obtain ⟨U,q,s,out,pad⟩ := g.run size f n
  obtain ⟨H,t,all⟩ := pad.tidy s.new
  refine ⟨_,_,⟨s.comp t.map,fun x h => SeamMap.single_comp (out x h) ?_,?_⟩⟩
  · exact fun _ _ _ _ l r => t.inj (l.trans r.symm)
  exact fun x => (all x).symm.trans Set.mem_insert_iff

lemma SeamMap.iso (s : SeamMap D p H q) (inj : Function.Injective s.down)
    (u v : H.X) : H.intrinsic q u v = D.intrinsic p (s.down u) (s.down v) := by
  obtain ⟨a,b,l,r,e⟩ := s.copy (s.down u) (s.down v) (fun _ _ _ _ h k => inj (h.trans k.symm))
  rw [inj l,inj r] at e
  exact e

theorem Placed.clear_cut (g : D.Placed p) (f : D.Clear p (D.mark a) z) (n : ¬Corner z.val) :
    ∃ (K : Type) (_ : Fintype K) (H : Poly K) (q : K → Plane), Nonempty (ClearCut D p a z H q) := by
  let A := Fin (2 * (D.V.card * D.V.card + 1))
  have size : (D.reserve A).Spare := by
    rw [Spare,card_reserve,Fintype.card_sum]
    exact Nat.add_le_add (card_le_univ _) (by simp [A])
  let r := g.forget A
  have inj := g.forget_inj A
  have start : r.down ((D.reserve A).mark (reserved a A)) = D.mark a := g.forget_mark _ _
  obtain ⟨v,hv⟩ := r.onto z
  have n' : ¬Corner v.val := fun e => n (hv ▸ (g.forget_corner A v).mpr e)
  have e := r.iso inj ((D.reserve A).mark (reserved a A)) v
  rw [start,hv] at e
  have cl : (D.reserve A).Clear (extendPos p A) ((D.reserve A).mark (reserved a A)) v := by
    intro x op co
    exact f _ (r.strictly start hv e op) ((g.forget_corner A x).mpr co)
  obtain ⟨H,q,⟨s⟩⟩ := r.new.cut_spare size cl n'
  refine ⟨_,_,_,_,⟨r.comp s.toSeamMap,?_,?_⟩⟩
  · intro x hx
    refine SeamMap.single_comp (fun _ _ j k => inj (j.trans k.symm)) ?_
    intro y h
    apply s.outside
    intro m
    exact hx (h ▸ r.segment start hv e m)
  intro x
  change Corner x.val ↔ r.down (s.down x) = z ∨ Corner (r.down (s.down x)).val
  rw [s.labels,← hv]
  exact or_congr inj.eq_iff.symm (g.forget_corner A _).symm

end GP.Poly
end
