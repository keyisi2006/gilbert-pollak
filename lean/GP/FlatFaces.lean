module

public import GP.Retiling

/-!
# 零边、零面积面和翻边能量

把压成一点的公共边两侧分别投影。处理退化面的同时记录标记和路径，以便在极值处使用归纳假设。
-/

@[expose] public section

/-!
## Relabelling preserves oriented disks, barycentric supports and developed coordinates
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh

def relabel (D : Poly I) (e : I ≃ I) : Poly I where
  V := D.V.image e
  E := D.E.image (Sym2.map e)
  T := D.T.image (fun t => (e t.1,e t.2.1,e t.2.2))

lemma relabel_sup (e : I ≃ I) :
    (D ⊔ L).relabel e = D.relabel e ⊔ L.relabel e := by
  ext1 <;> simp [relabel,image_union]

lemma relabel_rod (e : I ≃ I) :
    (rod a b).relabel e = rod (e a) (e b) := by
  ext1 <;> simp [relabel]

lemma relabel_tri (e : I ≃ I) :
    (tri a b c).relabel e = tri (e a) (e b) (e c) := by
  ext1 <;> simp [relabel]

lemma relabel_twice (D : Poly I) (e : I ≃ I) :
    (D.relabel e).relabel e.symm = D := by
  have r : Sym2.map e.symm ∘ Sym2.map e = id := by
    ext1 v
    induction v using Sym2.inductionOn with
    | _ a b => simp
  have t : (fun u : I × I × I => (e.symm u.1,e.symm u.2.1,e.symm u.2.2)) ∘
    (fun u => (e u.1,e u.2.1,e u.2.2)) = id := by
    funext a
    simp
  ext1 <;> simp [relabel,image_image,r,t]

lemma Free.relabel (h : D.Free x y) (e : I ≃ I) : (D.relabel e).Free (e x) (e y) := by
  refine ⟨?_,?_⟩
  · change s(e x,e y) ∈ D.E.image (Sym2.map e)
    exact mem_image.mpr ⟨_,h.1,Sym2.map_mk _ _ _⟩
  intro z m
  obtain ⟨⟨a,b,c⟩,t,eq⟩ := mem_image.mp m
  change (e a,e b,e c) = (e x,e y,z) at eq
  simp at eq
  obtain ⟨rfl,rfl,_⟩ := eq
  exact h.2 _ t

lemma Grows.relabel (g : D.Grows a b) (e : I ≃ I) : (D.relabel e).Grows (e a) (e b) := by
  induction g with
  | edge ne =>
    rw [relabel_rod]
    exact Grows.edge (e.injective.ne ne)
  | ear _ f n fresh ih =>
    rw [relabel_sup,relabel_tri]
    exact ih.ear (f.relabel e) (by simpa using n) (by simpa [Poly.relabel] using fresh)

lemma Weak.relabel {p : I → Plane} (h : D.Weak p) {e : I ≃ I} (eq : ∀ i, p (e i) = p i) :
    (D.relabel e).Weak p := by
  intro i j k m
  obtain ⟨⟨x,y,z⟩,t,r⟩ := mem_image.mp m
  change (e x,e y,e z) = (i,j,k) at r
  obtain ⟨rfl,rfl,rfl⟩ : e x = i ∧ e y = j ∧ e z = k := by simpa using r
  rw [eq,eq,eq]
  exact h t

lemma relabel_cell (e : I ≃ I) {F : Finset I} (h : F ∈ D.cells) :
    F.image e ∈ (D.relabel e).cells := by
  rcases mem_union.mp h with old|t
  · rcases mem_union.mp old with v|s
    · obtain ⟨i,m,rfl⟩ := mem_image.mp v
      rw [image_singleton]
      exact cellV (mem_image_of_mem _ m)
    obtain ⟨i,m,rfl⟩ := mem_image.mp s
    induction i using Sym2.inductionOn with
    | _ x y =>
      simp only [Sym2.toFinset_mk_eq,image_insert,image_singleton]
      apply cellE
      exact mem_image.mpr ⟨_,m,Sym2.map_mk _ _ _⟩
  obtain ⟨⟨i,j,k⟩,m,rfl⟩ := mem_image.mp t
  simp only [image_insert,image_singleton]
  exact cellT (mem_image.mpr ⟨_,m,rfl⟩)

def perm (e : I ≃ I) (u : Wt I) := u ∘ e.symm

lemma perm_basis (e : I ≃ I) (i : I) : perm e (basis i) = basis (e i) := by
  ext j
  simp [perm,basis,Equiv.symm_apply_eq]

variable [Fintype I] {p : I → Plane} {u v : Wt I} {F : Finset I}

lemma perm_mem (e : I ≃ I) (h : u ∈ simplex F) : perm e u ∈ simplex (F.image e) := by
  refine ⟨fun i => h.1 (e.symm i),(e.symm.sum_comp u).trans h.2.1,?_⟩
  intro i ni
  exact h.2.2 _ (fun m => ni (mem_image.mpr ⟨_,m,e.apply_symm_apply i⟩))

lemma Hop.perm (e : I ≃ I) (h : D.Hop u v) :
    (D.relabel e).Hop (Poly.perm e u) (Poly.perm e v) := by
  obtain ⟨_,m,t,w⟩ := h
  exact ⟨_,relabel_cell e m,perm_mem e t,perm_mem e w⟩

lemma At.perm (e : I ≃ I) (h : D.At u) : (D.relabel e).At (Poly.perm e u) :=
  Hop.perm e h

lemma dev_perm {e : I ≃ I} (eq : ∀ i, p (e i) = p i) (u : Wt I) :
    dev p (perm e u) = dev p u := by
  unfold dev
  rw [← e.sum_comp (fun i => perm e u i • p i)]
  simp [perm,eq]

end GP.Poly
end

/-!
## Metric splitting across a collapsed common simplex
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh
variable [Fintype I] {p : I → Plane} {u v w : Wt I} {F : Finset I}

def retract (L : Poly I) (a : I) (u : Wt I) := if L.At u then u else basis a

lemma retract_eq (a : I) (h : L.At u) : L.retract a u = u := by simp [retract,h]

lemma retract_at (m : a ∈ L.V) (u : Wt I) : L.At (L.retract a u) := by
  unfold retract
  split
  · assumption
  · exact at_basis m

def Conn.projectBlock (d : D.Conn) (l : L.Conn) (s : L ≤ D)
    (m : a ∈ L.V) (p : I → Plane) : Block (D.obj p) (L.obj p) where
  index j := ⟨j.val,s.1 j.property⟩
  project x := ⟨L.retract a x.val,retract_at m _⟩
  match_site j := by
    let i : D.V := ⟨j.val,s.1 j.property⟩
    have he : (⟨L.retract a (D.mark i).val,retract_at m _⟩ : L.X) = L.mark j :=
      Subtype.ext (retract_eq a (at_basis j.property))
    exact (congrArg (fun u => L.intrinsic p u (L.mark j)) he).trans ((l.laws p).refl _)
  compare j k := by
    have h := l.include_cost d s p (L.mark j).property (L.mark k).property
    rw [cost_at (At.sub (L.mark j).property s) (At.sub (L.mark k).property s),
      cost_proj] at h
    exact h

structure Pin (L R : Poly I) (p : I → Plane) (a : I) (F : Finset I) : Prop where
  l : L.Disk
  r : R.Disk
  left : F ∈ L.cells
  right : F ∈ R.cells
  root : a ∈ F
  meet : ∀ i, i ∈ L.V → i ∈ R.V → i ∈ F
  flat : ∀ x ∈ simplex F, dev p x = p a

namespace Pin

lemma symm (s : Pin L R p a F) : Pin R L p a F :=
  ⟨s.r,s.l,s.right,s.left,s.root,fun i u v => s.meet i v u,s.flat⟩

lemma vertex (s : Pin L R p a F) : a ∈ L.V := s.l.cell s.left s.root

lemma conn (s : Pin L R p a F) : (L ⊔ R).Conn :=
  s.l.conn.sup s.r.conn (at_basis s.vertex) (at_basis s.symm.vertex)

lemma inside (s : Pin L R p a F) (h : R.At u) : L.retract a u ∈ simplex F := by
  unfold retract
  split
  · next hu => exact simplex_inter (s.l.support hu) (s.r.support h) _ s.meet
  · exact (basis_mem _ _).mpr s.root

lemma vanish (s : Pin L R p a F) (h : R.At u) (k : R.At v) :
    L.cost p (L.retract a u) (L.retract a v) = 0 := by
  rw [s.l.conn.hop _ ⟨F,s.left,s.inside h,s.inside k⟩,s.flat _ (s.inside h),s.flat _ (s.inside k),
    euclid_laws.refl]

theorem short (s : Pin L R p a F) (x : (L ⊔ R).At u) (y : (L ⊔ R).At v) :
    L.cost p (L.retract a u) (L.retract a v) +
      R.cost p (R.retract a u) (R.retract a v) ≤ (L ⊔ R).cost p u v := by
  apply s.conn.maximal (d := fun i j =>
    L.cost p (L.retract a i) (L.retract a j) + R.cost p (R.retract a i) (R.retract a j)) _ _ _ x y
  · intro i _
    rw [s.l.conn.refl p (retract_at s.vertex _),s.r.conn.refl p (retract_at s.symm.vertex _)]
    exact (zero_add _).le
  · intro i j k _ _ _
    rw [add_add_add_comm]
    exact add_le_add (s.l.conn.tri p (retract_at s.vertex _) (retract_at s.vertex _)
      (retract_at s.vertex _)) (s.r.conn.tri p (retract_at s.symm.vertex _)
        (retract_at s.symm.vertex _) (retract_at s.symm.vertex _))
  · intro i j h
    rcases hop_sup.mp h with l|r
    · rw [s.symm.vanish l.left l.right,add_zero,retract_eq _ l.left,retract_eq _ l.right,
        s.l.conn.hop p l]
    · rw [s.vanish r.left r.right,zero_add,retract_eq _ r.left,retract_eq _ r.right,
        s.r.conn.hop p r]

def wedge (s : Pin L R p a F) : Wedge ((L ⊔ R).obj p) (L.obj p) (R.obj p) where
  a := s.conn.projectBlock s.l.conn le_sup_left s.vertex p
  b := s.conn.projectBlock s.r.conn le_sup_right s.symm.vertex p

  short x y := by
    have h := s.short x.property y.property
    rw [cost_at (retract_at s.vertex _) (retract_at s.vertex _),
      cost_at (retract_at s.symm.vertex _) (retract_at s.symm.vertex _),cost_proj] at h
    exact h

end Pin

lemma Fork.pin (f : Fork L R a b c) (p : I → Plane) : Pin L R p b {b} := by
  refine ⟨f.l.disk,f.r.disk,cellV f.l.ends.2.1,cellV f.r.ends.1,by simp,?_,?_⟩
  · exact fun _ u v => mem_singleton.mpr (f.meet _ u v)
  intro x hx
  have eq := total_sub hx
  rw [sum_singleton] at eq
  rw [dev_sub p hx,sum_singleton,eq,one_smul]

lemma Hinge.pin (s : Hinge L R a b) (eq : p a = p b) : Pin L R p a {a,b} := by
  refine ⟨s.l.disk,s.r.disk,cellE s.l.free.1,cellE (Sym2.eq_swap ▸ s.r.free.1),
    by simp,?_,?_⟩
  · intro i m n
    simpa using s.meet i m n
  intro x h
  obtain ⟨t,rfl⟩ := on_edge s.l.ends.2.2 h
  simp [eq,mix]

end GP.Poly
end

/-!
## Boundary flat faces and collapsed interior edges cannot be minimal counterexamples
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

lemma Grows.third (d : D.Grows a b) (m : ¬ D.Free b a) :
    ∃ c ∈ D.V, c ≠ a ∧ c ≠ b := by
  rcases d.fork with rfl|⟨L,R,c,s,rfl⟩
  · rw [rod_comm] at m
    exact (m (fi_rod _ _)).elim
  have i := s.info
  exact ⟨c,by simp [glue],s.l.ends.2.2.symm,s.r.ends.2.2⟩

lemma Hinge.lt (s : Hinge L R a b) (h : ¬ (L ⊔ R).Free a b) :
    L.V.card < (L ⊔ R).V.card := by
  have m : ¬ R.Free a b := by
    intro f
    apply h
    refine ⟨mem_union_left _ s.l.free.1,?_⟩
    intro i hi
    exact (mem_union.mp hi).elim (s.l.free.2 i) (f.2 i)
  obtain ⟨c,mc,cb,ca⟩ := s.r.third m
  refine card_lt_card ⟨subset_union_left,fun u => ?_⟩
  exact (s.meet _ (u (mem_union_right _ mc)) mc).elim ca cb

lemma Hinge.sizes (s : Hinge L R a b) (h : ¬ (L ⊔ R).Free a b)
    (i : ¬ (L ⊔ R).Free b a) :
    L.V.card < (L ⊔ R).V.card ∧ R.V.card < (L ⊔ R).V.card := by
  refine ⟨s.lt h,?_⟩
  rw [sup_comm]
  exact s.symm.lt (by rwa [sup_comm])

variable [Fintype I] {p : I → Plane} {u : Wt I} {r : ℝ}

lemma Fork.common (s : Fork L R a b c) (hu : (L ⊔ R).At u) :
    (tri a b c).At u ↔ (rod a b ⊔ rod b c).At u := by
  obtain ⟨_,_,_,_,ab,bc,ca,ar,cl⟩ := s.info
  constructor
  · intro h
    have v := (at_tri ab bc ca).mp h
    rw [at_sup,at_rod,at_rod]
    rcases at_sup.mp hu with l|r
    · left
      apply simplex_inter (s.l.disk.support l) v
      intro i m n
      simp at n ⊢
      grind
    · right
      apply simplex_inter (s.r.disk.support r) v
      intro i m n
      simp at n ⊢
      grind
  · have d := (triangle ab bc ca).disk
    exact fun h => h.sub (sup_le (d.rod_le (by simp)) (d.rod_le (by simp)))

theorem Fork.strip (s : Fork L R a b c)
    (mid : p b = mix (p a) (p c) r) (lo : 0 < r) (hi : r < 1) :
    Nonempty (Reduction ((glue L R a b c).obj p) ((L ⊔ R).obj p)) := by
  obtain ⟨_,_,_,_,ab,bc,ca,_⟩ := s.info
  have keep : (L ⊔ R) ⊔ (rod a b ⊔ rod b c) = L ⊔ R :=
    sup_eq_left.mpr (sup_le_sup (s.l.disk.rod_le s.l.free.1) (s.r.disk.rod_le s.r.free.1))
  have h := (panel_flat ab bc ca mid lo.le hi.le).reduce
    (U := L ⊔ R) (panel_chain ab bc mid lo hi) s.build.disk.conn
    (by rw [keep]; exact (s.pin p).conn) (fun _ m => s.common m)
    s.verts (by rw [keep])
  rw [keep] at h
  exact h

end GP.Poly
end

/-!
## Deleting a boundary edge of length zero by identifying its labels
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Equiv
abbrev foldAt (L R : Poly I) (a c : I) := L ⊔ R.relabel (swap a c)

lemma move_vertex (i : I) : i ∈ (R.relabel (swap a c)).V ↔ swap a c i ∈ R.V := by
  constructor
  · intro m
    obtain ⟨j,h,e⟩ := mem_image.mp m
    rw [← e,swap_apply_self]
    exact h
  · exact fun m => mem_image.mpr ⟨_,m,swap_apply_self _ _ _⟩

lemma Fork.fold (f : Fork L R a b c) : Hinge L (R.relabel (swap a c)) a b := by
  obtain ⟨ma,mb,_,mc,ab,bc,ca,ar,cl⟩ := f.info
  have g := f.r.relabel (swap a c)
  rw [swap_apply_of_ne_of_ne ab.symm bc, swap_apply_right] at g
  refine ⟨f.l,g,?_⟩
  intro i l r
  by_cases n : i = a
  · exact .inl n
  have h : i ≠ c := fun e => cl (e ▸ l)
  rw [move_vertex,swap_apply_of_ne_of_ne n h] at r
  exact .inr (f.meet _ l r)

theorem Fork.erase (f : Fork L R a b c) :
    (foldAt L R a c).V = (glue L R a b c).V.erase c := by
  rw [f.verts]
  ext i
  simp only [foldAt,sup_V,mem_union,move_vertex,mem_erase]
  obtain ⟨ma,_,_,mc,_,_,ca,ar,cl⟩ := f.info
  by_cases u : i = a
  · subst i; simp [ma,ca.symm]
  by_cases v : i = c
  · subst i; simp [ar,cl]
  rw [swap_apply_of_ne_of_ne u v]
  simp [v]

lemma swap_same {p : I → Plane} (eq : p a = p c) (i : I) : p (swap a c i) = p i := by
  by_cases n : i = a
  · subst i; simp [eq]
  by_cases m : i = c
  · subst i; simp [eq]
  rw [swap_apply_of_ne_of_ne n m]

theorem Fork.weak_fold {p : I → Plane} (_f : Fork L R a b c) (eq : p a = p c)
    (h : (glue L R a b c).Weak p) : (foldAt L R a c).Weak p := by
  obtain ⟨m,n⟩ := weak_sup.mp (weak_sup.mp h).1
  exact weak_sup.mpr ⟨m,n.relabel (swap_same eq)⟩

variable [Fintype I] {p : I → Plane} {u v : Wt I}

lemma swap_simplex (l : b ≠ a) (t : u ∈ simplex {b,c}) :
    perm (swap a c) u ∈ simplex {a,b} := by
  apply simplex_sub _ (perm_mem (swap a c) t)
  simp only [image_insert,image_singleton,swap_apply_right]
  by_cases r : b = c
  · subst b; simp
  rw [swap_apply_of_ne_of_ne l r]
  exact (pair_comm _ _).le

lemma swap_back (h : (R.relabel (swap a c)).Hop u v) :
    R.Hop (perm (swap a c) u) (perm (swap a c) v) := by
  have t := h.perm (swap a c).symm
  rw [relabel_twice] at t
  exact t

lemma Fold.zero {p : I → Plane} (f : Fork L R a b c) (eq : p a = p c)
    (l : L.At u) (r : (R.relabel (swap a c)).At u) :
    (glue L R a b c).cost p u (perm (swap a c) u) = 0 := by
  have support : u ∈ simplex {a,b} := by
    apply simplex_inter (f.l.disk.support l) (f.fold.r.disk.support r)
    intro i x y
    simpa using f.fold.meet i x y
  have comm : perm (swap a c) u ∈ simplex {a,b,c} := by
    apply simplex_sub _ (perm_mem (swap a c) support)
    have ab := f.info.2.2.2.2.1
    have bc := f.r.ends.2.2
    simp [insert_subset_iff,swap_apply_of_ne_of_ne ab.symm bc]
  have h : (glue L R a b c).Hop u (perm (swap a c) u) :=
    ⟨_,cellT (show (a,b,c) ∈ (glue L R a b c).T by simp [glue]),
      simplex_sub (by simp [insert_subset_iff]) support,comm⟩
  rw [f.build.disk.conn.hop _ h,dev_perm (swap_same eq),euclid_laws.refl]

lemma Fork.agree (f : Fork L R a b c) (l : L.At u) (r : R.At u) :
    perm (swap a c) u = u := by
  have h : u ∈ simplex {b} :=
    simplex_inter (f.l.disk.support l) (f.r.disk.support r) _
      (fun _ m n => mem_singleton.mpr (f.meet _ m n))
  have ab := f.l.ends.2.2
  have bc := f.r.ends.2.2
  ext i
  simp only [perm,Function.comp_apply,Equiv.symm_swap]
  by_cases m : i = a
  · subst i
    rw [swap_apply_left,h.2.2 c (by simp [bc.symm]),h.2.2 a (by simp [ab])]
  by_cases n : i = c
  · subst i
    rw [swap_apply_right,h.2.2 a (by simp [ab]),h.2.2 c (by simp [bc.symm])]
  rw [swap_apply_of_ne_of_ne m n]

lemma Fork.forward (f : Fork L R a b c) (eq : p a = p c) :
    ∃ g : Wt I → Wt I, (∀ u, L.At u → g u = u) ∧
      (∀ u, R.At u → g u = perm (swap a c) u) ∧
      (∀ u, (tri a b c).At u → g u ∈ simplex {a,b} ∧ dev p (g u) = dev p u) := by
  obtain ⟨_,_,_,_,ab,bc,ca,ar,cl⟩ := f.info
  have choice (u : Wt I) : ∃ v, (L.At u → v = u) ∧
      (R.At u → v = perm (swap a c) u) ∧
      ((tri a b c).At u → v ∈ simplex {a,b} ∧ dev p v = dev p u) := by
    by_cases l : L.At u
    · refine ⟨u,fun _ => rfl,fun r => (f.agree l r).symm,fun t => ⟨?_,rfl⟩⟩
      apply simplex_inter (f.l.disk.support l) ((at_tri ab bc ca).mp t)
      intro i h m
      simp at m ⊢
      grind
    by_cases r : R.At u
    · refine ⟨perm (swap a c) u,fun v => (l v).elim,fun _ => rfl,
        fun t => ⟨?_,dev_perm (swap_same eq) _⟩⟩
      apply swap_simplex ab.symm
      apply simplex_inter (f.r.disk.support r) ((at_tri ab bc ca).mp t)
      intro i h m
      simp at m ⊢
      grind
    by_cases t : (tri a b c).At u
    · rw [← tri_cycle c] at t
      have mid : p a = mix (p c) (p b) 0 := by simp [mix,eq]
      have line := (panel_flat ca ab bc mid le_rfl zero_le_one).inside _ t
      rw [← eq] at line
      obtain ⟨v,m,h⟩ := (panel_rod p ab).covers _ line
      exact ⟨v,fun m => (l m).elim,fun m => (r m).elim,fun _ => ⟨at_rod.mp m,h⟩⟩
    exact ⟨u,fun _ => rfl,fun h => (r h).elim,fun h => (t h).elim⟩
  choose g h using choice
  exact ⟨g,fun u => (h u).1,fun u => (h u).2.1,fun u => (h u).2.2⟩

theorem Fork.maps (f : Fork L R a b c) (eq : p a = p c) :
    ∃ g : Wt I → Wt I, (∀ u, (glue L R a b c).At u → (foldAt L R a c).At (g u)) ∧
      (∀ i ∈ (foldAt L R a c).V, g (basis i) = basis i) ∧
      (∀ u v, (glue L R a b c).At u → (glue L R a b c).At v →
        (foldAt L R a c).cost p (g u) (g v) ≤ (glue L R a b c).cost p u v) := by
  obtain ⟨g,l,r,t⟩ := f.forward eq
  have new := f.fold.total.conn
  have old := f.build.disk.conn
  have e := cellE f.l.free.1
  have cover (u : Wt I) (h : (glue L R a b c).At u) : (foldAt L R a c).At (g u) := by
    rw [glue,at_sup,at_sup] at h
    rcases h with (s|s)|s
    · rw [l _ s]; exact s.sub le_sup_left
    · rw [r _ s]; exact (s.perm _).sub le_sup_right
    · exact (at_simplex e (t _ s).1).sub le_sup_left
  refine ⟨g,cover,?_,?_⟩
  · intro i hi
    rw [f.erase,mem_erase,f.verts,mem_union] at hi
    rcases hi with ⟨ni,m|m⟩
    · exact l _ (at_basis m)
    · have n : i ≠ a := fun h => f.info.2.2.2.2.2.2.2.1 (h ▸ m)
      rw [r _ (at_basis m),perm_basis,swap_apply_of_ne_of_ne n ni]
  intro u v hu hv
  apply old.transport new cover _ hu hv
  intro i j m
  rw [glue,hop_sup,hop_sup] at m
  rcases m with (s|s)|s
  · rw [l _ s.left,l _ s.right]
    exact (new.hop p (s.sub le_sup_left)).le
  · rw [r _ s.left,r _ s.right,new.hop p ((s.perm (swap a c)).sub le_sup_right),
      dev_perm (swap_same eq),dev_perm (swap_same eq)]
  · obtain ⟨a,hi⟩ := t _ s.left
    obtain ⟨b,hj⟩ := t _ s.right
    have step : L.Hop (g i) (g j) := ⟨_,e,a,b⟩
    rw [new.hop p (step.sub le_sup_left),hi,hj]

end GP.Poly
end

/-!
## Comparison in both directions after a boundary identification
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Equiv
variable [Fintype I] {p : I → Plane} {u v : Wt I}

def backward (L : Poly I) (a c : I) (u : Wt I) :=
  if L.At u then u else perm (swap a c) u

lemma back_eq (a c : I) (h : L.At u) : L.backward a c u = u := by simp [backward,h]

lemma back_basis (f : Fork L R a b c) (m : i ∈ (foldAt L R a c).V) :
    L.backward a c (basis i) = basis i := by
  rw [f.erase,mem_erase] at m
  by_cases h : i = a
  · subst i; exact back_eq _ _ (at_basis f.l.ends.1)
  · simp [backward,perm_basis,swap_apply_of_ne_of_ne h m.1]

theorem Fork.reverse_dist (f : Fork L R a b c) (eq : p a = p c)
    (hu : (foldAt L R a c).At u) (hv : (foldAt L R a c).At v) :
    (glue L R a b c).cost p (L.backward a c u) (L.backward a c v) ≤
      (foldAt L R a c).cost p u v := by
  have old := f.build.disk.conn
  have new := f.fold.total.conn
  have ls : L ≤ glue L R a b c := le_sup_left.trans le_sup_left
  have rs : R ≤ glue L R a b c := le_sup_right.trans le_sup_left
  have lands (x : Wt I) (h : (foldAt L R a c).At x) : (glue L R a b c).At (L.backward a c x) := by
    unfold backward
    split
    · next l => exact l.sub ls
    · next n => exact At.sub (swap_back ((at_sup.mp h).resolve_left n)) rs
  have zero (x : Wt I) (h : (R.relabel (swap a c)).At x) :
      (glue L R a b c).cost p (L.backward a c x) (perm (swap a c) x) = 0 := by
    unfold backward
    split
    · next l => exact Fold.zero f eq l h
    · exact old.refl p (At.sub (swap_back h) rs)
  apply new.transport old lands _ hu hv
  intro x y step
  rcases hop_sup.mp step with l|r
  · rw [back_eq _ _ l.left,back_eq _ _ l.right]
    exact (old.hop p (l.sub ls)).le
  have xx := lands _ (r.left.sub le_sup_right)
  have yy := lands _ (r.right.sub le_sup_right)
  have xp := At.sub (swap_back r.left) rs
  have yp := At.sub (swap_back r.right) rs
  have right := old.tri p xp yp yy
  rw [old.symm p yp yy,zero _ r.right, add_zero,old.hop p ((swap_back r).sub rs),
      dev_perm (swap_same eq),dev_perm (swap_same eq)] at right
  have left := old.tri p xx xp yy
  rw [zero _ r.left,zero_add] at left
  exact left.trans right

theorem Fork.fold_reduces (f : Fork L R a b c) (eq : p a = p c) :
    Nonempty (Reduction ((glue L R a b c).obj p) ((foldAt L R a c).obj p)) := by
  have new := f.fold.total.conn
  have old := f.build.disk.conn
  have sub : (foldAt L R a c).V ⊆ (glue L R a b c).V := by rw [f.erase]; exact erase_subset _ _
  obtain ⟨g,land,fix,short⟩ := f.maps eq
  let index : (foldAt L R a c).V → (glue L R a b c).V := fun i => ⟨i.val,sub i.property⟩
  let F : (glue L R a b c).X → (foldAt L R a c).X := fun x => ⟨g x.val,land _ x.property⟩
  let o : (foldAt L R a c).V := ⟨a,mem_union_left _ f.l.ends.1⟩
  have hit (j : (foldAt L R a c).V) :
      F ((glue L R a b c).mark (index j)) = (foldAt L R a c).mark j :=
    Subtype.ext (fix _ j.property)
  refine ⟨⟨⟨index,F,?_,?_⟩,?_,?_⟩⟩
  · intro j
    exact (congrArg (fun x => (foldAt L R a c).intrinsic p x ((foldAt L R a c).mark j)) (hit j)).trans
      ((new.laws p).refl _)
  · intro i j
    have h := f.reverse_dist eq ((foldAt L R a c).mark i).property ((foldAt L R a c).mark j).property
    change (glue L R a b c).cost p (L.backward a c (basis i.val)) (L.backward a c (basis j.val)) ≤
      (foldAt L R a c).cost p (basis i.val) (basis j.val) at h
    rw [back_basis f i.property,back_basis f j.property] at h
    rw [cost_at ((glue L R a b c).mark (index i)).property
        ((glue L R a b c).mark (index j)).property,
        cost_at ((foldAt L R a c).mark i).property ((foldAt L R a c).mark j).property] at h
    exact h
  · intro i
    by_cases h : i.val = c
    · refine ⟨o,?_⟩
      have t := f.build.free.1
      have e : s(i.val,(index o).val) ∈ (glue L R a b c).E := by
        change s(i.val,a) ∈ _
        rw [h,Sym2.eq_swap]; exact t
      exact (old.side p e).trans (by
        change euclid (p i.val) (p a) = 0
        rw [h,eq,euclid_laws.refl])
    · have m : i.val ∈ (foldAt L R a c).V := by rw [f.erase]; exact mem_erase.mpr ⟨h,i.property⟩
      exact ⟨⟨i.val,m⟩,(old.laws p).refl _⟩
  · intro x y
    have h := short _ _ x.property y.property
    rw [cost_at (land _ x.property) (land _ y.property),cost_at x.property y.property] at h
    exact h

end GP.Poly
end

/-!
## A parabolic energy minimizer is locally Delaunay
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

variable {A B C F : Poly I} {d : I} {p : I → Plane}

def energy (D : Poly I) (p : I → Plane) (φ : Plane → ℝ) := ∑ t ∈ D.T, liftedMass φ (p t.1) (p t.2.1) (p t.2.2)

lemma energy_add (p : I → Plane) (φ : Plane → ℝ) (dis : Disjoint D.T L.T) :
    (D ⊔ L).energy p φ = D.energy p φ + L.energy p φ := sum_union dis

lemma energy_tri (p : I → Plane) (φ : Plane → ℝ) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    (tri a b c).energy p φ = 3 * liftedMass φ (p a) (p b) (p c) := by
  have h : (a,b,c) ∉ ({(b,c,a),(c,a,b)} : Finset _) := by simp [ab,ca.symm]
  have n : (b,c,a) ≠ (c,a,b) := by simp [bc]
  rw [energy,tri_T,sum_insert h,sum_pair n]
  change liftedMass φ (p a) (p b) (p c) + (liftedMass φ (p b) (p c) (p a) +
    liftedMass φ (p c) (p a) (p b)) = _
  rw [mass_cycle φ (p c),← mass_cycle φ (p a)]
  ring

def Cyclic (D : Poly I) :=
  ∀ ⦃a b c⦄, (a,b,c) ∈ D.T → (b,c,a) ∈ D.T ∧ s(c,a) ∈ D.E

lemma Disk.cyclic (d : D.Disk) : D.Cyclic := by
  intro a b c m
  have h := d.edges m
  exact ⟨h.2.2.2,h.2.2.1⟩

lemma Cyclic.sup (u : D.Cyclic) (v : L.Cyclic) : (D ⊔ L).Cyclic := by
  intro a b c m
  rcases mem_union.mp m with l|r
  · exact ⟨mem_union_left _ (u l).1,mem_union_left _ (u l).2⟩
  · exact ⟨mem_union_right _ (v r).1,mem_union_right _ (v r).2⟩

lemma Cyclic.disjoint (s : D.Cyclic) (off : s(a,c) ∉ D.E) : Disjoint D.T (tri a b c).T := by
  rw [disjoint_left]
  rintro ⟨i,j,k⟩ m t
  simp at t
  have h : (a,b,c) ∈ D.T := by
    rcases t with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact m
    · exact (s (s m).1).1
    · exact (s m).1
  exact off (Sym2.eq_swap ▸ (s h).2)

lemma Quad.energy (q : Quad A B C F a b c d) (p : I → Plane) (φ : Plane → ℝ) :
    (square A B C F a b c d).energy p φ = (border A B C F).energy p φ +
      3 * (liftedMass φ (p a) (p b) (p c) + liftedMass φ (p c) (p d) (p a)) := by
  obtain ⟨_,_,_,_,ab,bc,ca,_⟩ := q.l.info
  obtain ⟨_,_,_,_,cd,da,ac,_⟩ := q.r.info
  have bd := q.rotate.l.info.2.2.2.2.2.2.1.symm
  have sep : Disjoint (tri a b c).T (tri c d a).T := by
    rw [disjoint_left]
    rintro ⟨i,j,k⟩ u v
    simp at u v
    grind
  have cyc : (border A B C F).Cyclic :=
    ((q.l.l.disk.cyclic.sup q.l.r.disk.cyclic).sup q.r.l.disk.cyclic).sup q.r.r.disk.cyclic
  have both : Disjoint (border A B C F).T (patch a b c d).T := by
    rw [patch,sup_T,disjoint_union_right]
    have h : s(a,c) ∉ (border A B C F).E := q.diagonal
    exact ⟨cyc.disjoint h,cyc.disjoint (by rw [Sym2.eq_swap]; exact h)⟩
  rw [square_eq,energy_add _ _ both,patch,energy_add _ _ sep,energy_tri p φ ab bc ca,
    energy_tri p φ cd da ac,mul_add]

lemma Quad.gap (q : Quad A B C F a b c d) (p : I → Plane) (φ : Plane → ℝ) :
    (square A B C F a b c d).energy p φ - (square B C F A b c d a).energy p φ =
      3 * GP.gap φ (p a) (p b) (p c) (p d) := by
  rw [q.energy,q.rotate.energy,
    show border B C F A = border A B C F by unfold border; ac_rfl,
    ← mass_gap]
  ring

/-- Tested only on actual pairs of adjacent faces on opposite sides of
a common abstract edge. The developed surface can overlap itself. -/
def Legal (D : Poly I) (p : I → Plane) (φ : Plane → ℝ) := ∀ ⦃a b c d⦄,
  (a,b,c) ∈ D.T → (c,d,a) ∈ D.T → gap φ (p a) (p b) (p c) (p d) ≤ 0

def Delaunay (D : Poly I) (p : I → Plane) := D.Legal p (radial 0)

end GP.Poly
end

/-! Mapping one Euclidean patch to another, fixing the attachment sites. -/

noncomputable section
namespace GP.Chroma
open Poly Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {p : I → Plane}
    {A B U : Poly I} {C : Plane → Prop}

theorem panelMap (a : A.Panel p C) (b : B.Panel p C)
    (old : (U ⊔ A).Conn) (new : (U ⊔ B).Conn)
    (ov : ∀ x, U.At x → A.At x → B.At x) :
    ∃ f : Wt I → Wt I, (∀ x, U.At x → f x = x) ∧
      (∀ x, (U ⊔ A).At x → (U ⊔ B).At (f x)) ∧
      (∀ x y, (U ⊔ A).At x → (U ⊔ A).At y →
        (U ⊔ B).cost p (f x) (f y) ≤ (U ⊔ A).cost p x y) ∧
      ∀ x, A.At x → B.At (f x) ∧ dev p (f x) = dev p x := by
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
  refine ⟨f,fun x => (hf x).1,lands,?_,fun x => (hf x).2⟩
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

end GP.Chroma
end
