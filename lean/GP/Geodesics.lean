module

public import GP.FlatFaces

/-!
# 局部直线和最小生成树的候选边

证明最短路只能在顶点转弯。对任意一张局部 Delaunay 剖分，证明没有更短两段绕路的标记对一定是剖分边。
-/

@[expose] public section

/-!
## Corners, edges, and the incident triangles
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh

structure Placed (D : Poly I) (p : I → Plane) : Prop where
  disk : D.Disk
  pos : D.Positive p
  many : 3 ≤ D.V.card

/-- 带颜色的平坦区域。每个网格顶点都被标记，还允许任意多的内部标记和边界上的额外标记。
单射条件只约束区域中的点。不同标记的展开坐标允许重合。 -/
structure ColoredRegion {V C : Type} [Fintype I] (D : Poly I) (p : I → Plane)
    (f : V → D.X) (c : V → C) : Prop extends D.Placed p where
  distinct : Function.Injective f
  cover : ∀ i : D.V, ∃ v, f v = D.mark i
  onto : Function.Surjective c

variable {p : I → Plane} {F : Finset I}

lemma Disk.cycle (s : D.Disk) (f : (a,b,c) ∈ D.T) : (b,c,a) ∈ D.T :=
  (s.cyclic f).1

lemma Disk.distinct (s : D.Disk) (f : (a,b,c) ∈ D.T) : a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  obtain ⟨l,m,n,_⟩ := s.edges f
  exact ⟨(s.verts l).2.2,(s.verts m).2.2,(s.verts n).2.2⟩

lemma Disk.incident (s : D.Disk) (m : i ∈ D.V) : ∃ j, s(i,j) ∈ D.E := by
  obtain ⟨_,_,g⟩ := s
  induction g with
  | edge =>
    simp at m
    rcases m with rfl|rfl <;> simp
  | @ear H _ _ x y z g e n fresh ih =>
    rw [ear_V g.disk e.1,mem_insert] at m
    rcases m with rfl|m
    · exact ⟨x,by simp⟩
    · obtain ⟨j,t⟩ := ih m
      exact ⟨j,mem_union_left _ t⟩

lemma Placed.edge_face (s : D.Placed p) (e : s(i,j) ∈ D.E) :
    ∃ k, (i,j,k) ∈ D.T ∨ (j,i,k) ∈ D.T := by
  by_contra! no
  have a : D.Free i j := ⟨e,fun k => (no k).1⟩
  have b : D.Free j i := ⟨by rw [Sym2.eq_swap]; exact e,fun k => (no k).2⟩
  have g := s.disk.reroot a
  have l := s.many
  rw [g.both b,rod_V,card_pair g.ends.2.2] at l
  omega

lemma Placed.cover (s : D.Placed p) (m : F ∈ D.cells) :
    ∃ i j k, (i,j,k) ∈ D.T ∧ F ⊆ {i,j,k} := by
  rcases mem_union.mp m with l|t
  · obtain ⟨i,j,e,h⟩ : ∃ i j, s(i,j) ∈ D.E ∧ F ⊆ {i,j} := by
      rcases mem_union.mp l with a|a
      · obtain ⟨i,r,rfl⟩ := mem_image.mp a
        obtain ⟨j,e⟩ := s.disk.incident r
        exact ⟨i,j,e,by simp⟩
      obtain ⟨u,r,rfl⟩ := mem_image.mp a
      induction u using Sym2.inductionOn with
      | _ i j => exact ⟨i,j,r,by rw [Sym2.toFinset_mk_eq]⟩
    obtain ⟨k,t|t⟩ := s.edge_face e
    · exact ⟨_,_,_,t,Subset.trans h (by simp [insert_subset_iff])⟩
    · exact ⟨_,_,_,t,Subset.trans h (by simp [insert_subset_iff])⟩
  obtain ⟨⟨i,j,k⟩,r,rfl⟩ := mem_image.mp t
  exact ⟨i,j,k,r,Subset.rfl⟩

lemma Disk.reorder (s : D.Disk) (t : (i,j,k) ∈ D.T) (ac : a ≠ c)
    (m : a ∈ ({i,j,k} : Finset I)) (n : c ∈ ({i,j,k} : Finset I)) :
    ∃ b, ((a,c,b) ∈ D.T ∨ (c,a,b) ∈ D.T) ∧ ({i,j,k} : Finset I) = {a,b,c} := by
  have r := s.cycle t
  have w := s.cycle r
  simp at m n
  rcases m with rfl|rfl|rfl <;> rcases n with e|e|e <;> first
    | exact (ac e.symm).elim
    | subst c
      first
      | exact ⟨_,Or.inl t,by ext u; simp; tauto⟩
      | exact ⟨_,Or.inr t,by ext u; simp; tauto⟩
      | exact ⟨_,Or.inl r,by ext u; simp; tauto⟩
      | exact ⟨_,Or.inr r,by ext u; simp; tauto⟩
      | exact ⟨_,Or.inl w,by ext u; simp; tauto⟩
      | exact ⟨_,Or.inr w,by ext u; simp⟩

variable [Fintype I] {u v w : Wt I}

lemma Placed.face (s : D.Placed p) (h : D.Hop u v) :
    ∃ i j k, (i,j,k) ∈ D.T ∧ u ∈ simplex {i,j,k} ∧ v ∈ simplex {i,j,k} := by
  obtain ⟨_,m,l,r⟩ := h
  obtain ⟨i,j,k,t,g⟩ := s.cover m
  exact ⟨i,j,k,t,simplex_sub g l,simplex_sub g r⟩

lemma support_pos (m : u ∈ simplex F) (h : 0 < u i) : i ∈ F := by
  by_contra no
  rw [m.2.2 _ no] at h
  exact h.false

def Corner (u : Wt I) := ∃ i, u = basis i

lemma corner_single (h : u ∈ simplex {i}) : u = basis i := by
  have eq := total_sub h
  rw [sum_singleton] at eq
  ext j
  by_cases m : j = i
  · simp [m,basis,eq]
  · simp [basis,m,h.2.2 j (by simp [m])]

lemma two_weights (h : u ∈ simplex F) (no : ¬ Corner u) :
    ∃ a c, a ≠ c ∧ 0 < u a ∧ 0 < u c := by
  obtain ⟨a,m⟩ : ∃ a, 0 < u a := by
    by_contra! hn
    have le : ∑ i, u i ≤ 0 := sum_nonpos (fun i _ => hn i)
    linarith [h.2.1]
  by_contra! l
  apply no
  refine ⟨a,corner_single ⟨h.1,h.2.1,?_⟩⟩
  intro i n
  have e : i ≠ a := by simpa using n
  exact le_antisymm (l _ _ e.symm m) (h.1 i)

lemma Placed.incident (s : D.Placed p) (h : D.Hop u v)
    (ac : a ≠ c) (ua : 0 < u a) (uc : 0 < u c) :
    ∃ b, ((a,b,c) ∈ D.T ∨ (c,b,a) ∈ D.T) ∧
      u ∈ simplex {a,b,c} ∧ v ∈ simplex {a,b,c} := by
  obtain ⟨i,j,k,t,m,n⟩ := s.face h
  obtain ⟨b,q,e⟩ := s.disk.reorder t ac (support_pos m ua) (support_pos m uc)
  rw [e] at m n
  exact ⟨b,q.symm.imp (fun l => s.disk.cycle l) (fun r => s.disk.cycle r),m,n⟩

end GP.Poly
end

/-!
## Barycentric identities, separation of points and compactness in the intrinsic metric
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Filter Topology
variable [Fintype I] {u v w : Wt I} {p : I → Plane}

lemma weight_sum (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (m : u ∈ simplex {a,b,c}) :
    u a + u b + u c = 1 := by
  have h := total_sub m
  rwa [sum_insert (by simp [ab,ca.symm]),sum_pair bc,← add_assoc] at h

lemma dev_three (p : I → Plane) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (m : u ∈ simplex {a,b,c}) :
    dev p u = u a • p a + u b • p b + u c • p c := by
  rw [dev_sub p m,sum_insert (by simp [ab,ca.symm]),sum_pair bc,add_assoc]

lemma weights (p : I → Plane) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (m : u ∈ simplex {a,b,c}) :
    area2 (p b) (p c) (dev p u) = u a * area2 (p a) (p b) (p c) ∧
    area2 (p c) (p a) (dev p u) = u b * area2 (p a) (p b) (p c) ∧
    area2 (p a) (p b) (dev p u) = u c * area2 (p a) (p b) (p c) :=
  bary (weight_sum ab bc ca m) (dev_three p ab bc ca m)

lemma Placed.injective (s : D.Placed p) (m : D.Hop u v) (eq : dev p u = dev p v) : u = v := by
  obtain ⟨a,b,c,t,l,r⟩ := s.face m
  obtain ⟨ab,bc,ca⟩ := s.disk.distinct t
  obtain ⟨x,y,z⟩ := weights p ab bc ca l
  obtain ⟨i,j,k⟩ := weights p ab bc ca r
  rw [eq,i] at x
  rw [eq,j] at y
  rw [eq,k] at z
  have nz := (s.pos t).ne'
  ext e
  by_cases h : e ∈ ({a,b,c} : Finset I)
  · simp at h
    rcases h with rfl|rfl|rfl
    · exact mul_right_cancel₀ nz x.symm
    · exact mul_right_cancel₀ nz y.symm
    · exact mul_right_cancel₀ nz z.symm
  · rw [l.2.2 _ h,r.2.2 _ h]

lemma Placed.route_zero (s : D.Placed p) {x y : D.X} {n : ℕ} {c : ℝ}
    (path : D.tiles.Route (D.proj p) x y n c) (h : c = 0) : x = y := by
  induction path with
  | nil => rfl
  | @step a b _ c old edge ih =>
    have le := old.nn
    have nn := euclid_laws.nn (D.proj p a) (D.proj p b)
    have eq : euclid (D.proj p a) (D.proj p b) = 0 := by linarith
    apply (ih (by linarith)).trans
    apply Subtype.ext
    apply s.injective (shared.mp edge)
    exact (sub_eq_zero.mp (norm_eq_zero.mp eq)).symm

theorem Placed.separated (s : D.Placed p) {x y : D.X}
    (eq : D.intrinsic p x y = 0) : x = y :=
  s.route_zero (D.tiles_closed.shortest (D.proj_cont p) s.disk.conn.connected x y) eq

theorem Placed.apart (s : D.Placed p) (i j : D.V) (ne : i ≠ j) :
    0 < (D.obj p).dist i j := by
  refine lt_of_le_of_ne ((s.disk.conn.laws p).nn _ _) ?_
  intro he
  have e : basis i.val = basis j.val := congrArg Subtype.val
    (s.separated (x := D.mark i) (y := D.mark j) he.symm)
  have no := Subtype.val_injective.ne ne
  simpa [basis,no] using congrFun e i.val

lemma continuous_fix {A B C : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f : A × B → C} (h : Continuous f) (a : A) :
    Continuous (fun b => f (a,b)) :=
  h.comp ((continuous_const (y := a)).prodMk continuous_id)

lemma Conn.continuous_dist (s : D.Conn) (p : I → Plane) :
    Continuous (fun x : D.X × D.X => D.intrinsic p x.1 x.2) :=
  continuous_fix s.cont p

lemma Conn.continuous_left (s : D.Conn) (p : I → Plane) (x : D.X) :
    Continuous (D.intrinsic p x) :=
  continuous_fix (s.continuous_dist p) x

theorem Placed.ball (s : D.Placed p) (x : D.X) {P : D.X → Prop}
    (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : D.X, D.intrinsic p x y < ε → P y := by
  obtain ⟨U,sub,op,mem⟩ := mem_nhds_iff.mp h
  by_cases empty : (Uᶜ : Set D.X).Nonempty
  · obtain ⟨z,zc,lo⟩ := op.isClosed_compl.isCompact.exists_isMinOn empty
      (s.disk.conn.continuous_left p x).continuousOn
    have pos : 0 < D.intrinsic p x z := lt_of_le_of_ne
      ((s.disk.conn.laws p).nn _ _) (fun e => zc (s.separated e.symm ▸ mem))
    refine ⟨_,pos,fun y m => sub ?_⟩
    by_contra no
    exact m.not_ge (lo no)
  exact ⟨1,one_pos,fun y _ => sub (by by_contra no;exact empty ⟨y,no⟩)⟩

end GP.Poly
end

/-!
## Metric in a neighborhood of a noncorner, uniformly for nearby placements
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Filter Topology
variable [Fintype I] {p q : I → Plane} {u v w : Wt I} {F : Finset I}

def Extends (u v : Wt I) := ∀ i, 0 < u i → 0 < v i

omit [Fintype I] in
lemma Extends.refl (u : Wt I) : Extends u u := fun _ => id

lemma Extends.sub (h : Extends u v) (a : D.At u) (m : v ∈ simplex F) :
    u ∈ simplex F := by
  obtain ⟨_,_,⟨n,s,_⟩,_⟩ := a
  refine ⟨n,s,?_⟩
  intro i e
  exact le_antisymm (le_of_not_gt (fun ht => e (support_pos m (h _ ht)))) (n i)

lemma Extends.hop (h : Extends u v) (a : D.At u) (b : D.At v) : D.Hop u v := by
  obtain ⟨F,m,g,_⟩ := b
  exact ⟨F,m,h.sub a g,g⟩

lemma extends_near (u : Wt I) : ∀ᶠ v in 𝓝 u, Extends u v := by
  apply Filter.eventually_all.mpr
  intro i
  by_cases h : 0 < u i
  · exact (((continuous_apply i).tendsto u).eventually_const_lt h).mono (fun _ t _ => t)
  exact Filter.Eventually.of_forall (fun _ m => (h m).elim)

/-- Retain every strict inequality in the side tests at the base point. -/
def Safe (p : I → Plane) (u : Wt I) (q : I → Plane) (x : Plane) :=
  ∀ i j, 0 < area2 (p i) (p j) (dev p u) → 0 < area2 (q i) (q j) x

lemma Safe.base (p : I → Plane) (u : Wt I) : Safe p u p (dev p u) := fun _ _ => id

theorem safe_near (p : I → Plane) (u : Wt I) :
    ∀ᶠ t : (I → Plane) × Plane in 𝓝 (p,dev p u), Safe p u t.1 t.2 := by
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : 0 < area2 (p i) (p j) (dev p u)
  · have cc : Continuous (fun t : (I → Plane) × Plane => area2 (t.1 i) (t.1 j) t.2) := by
      simp only [area2,det,PiLp.sub_apply]
      fun_prop
    exact ((cc.tendsto (p,dev p u)).eventually_const_lt h).mono (fun _ v _ => v)
  exact Filter.Eventually.of_forall (fun _ m => (h m).elim)

lemma dev_cont : Continuous (fun v : (I → Plane) × Wt I => dev v.1 v.2) := by
  unfold dev
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst)

def Local (p : I → Plane) (u : Wt I) (q : I → Plane) (v : Wt I) :=
  Extends u v ∧ Safe p u q (dev q v)

lemma local_base (p : I → Plane) (u : Wt I) : Local p u p u :=
  ⟨Extends.refl u,Safe.base _ _⟩

lemma local_near (p : I → Plane) (u : Wt I) :
    ∀ᶠ t : (I → Plane) × Wt I in 𝓝 (p,u), Local p u t.1 t.2 := by
  exact ((continuous_snd.tendsto (p,u)).eventually (extends_near u)).and
    (((continuous_fst.prodMk dev_cont).tendsto (p,u)).eventually (safe_near p u))

lemma local_fix (p : I → Plane) (x : D.X) : ∀ᶠ y : D.X in 𝓝 x, Local p x.val p y.val :=
  ((continuous_const.prodMk continuous_subtype_val).tendsto x).eventually (local_near p x.val)

omit [Fintype I] in
lemma swap_set (a b c : I) : ({a,b,c} : Finset I) = {c,b,a} := by
  ext i
  simp
  tauto

lemma Placed.triangle (s : D.Placed p) (h : (a,b,c) ∈ D.T) (l : u ∈ simplex {a,b,c}) :
    Tri (p a) (p b) (p c) (dev p u) := by
  obtain ⟨ab,bc,ca⟩ := s.disk.distinct h
  exact in_tri ab bc ca l p

lemma Placed.cross (s : D.Placed p) (h : D.Positive q)
    (vx : Local p u q v) (wx : Local p u q w) (a0 : 0 < u a) (c0 : 0 < u c)
    (l : (a,b,c) ∈ D.T) {d : I} (r : (c,d,a) ∈ D.T)
    (mu : u ∈ simplex {a,b,c}) (mv : v ∈ simplex {a,b,c}) (mw : w ∈ simplex {c,d,a}) :
    D.cost q v w = euclid (dev q v) (dev q w) := by
  have sq : D.Placed q := ⟨s.disk,h,s.many⟩
  have tv := sq.triangle l mv
  have tw := sq.triangle r mw
  obtain ⟨t,eq⟩ := between_sides ((tri_iff (h l)).mp tv).2.2 ((tri_iff (h r)).mp tw).2.2
  let y := mix (dev q v) (dev q w) t.val
  have side (i j) (m : 0 < area2 (p i) (p j) (dev p u)) : 0 ≤ area2 (q i) (q j) y := by
    unfold y
    rw [area_mix]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (vx.2 _ _ m).le)
      (mul_nonneg t.property.1 (wx.2 _ _ m).le)
  obtain ⟨ab,bc,ca⟩ := s.disk.distinct l
  obtain ⟨m,_,n⟩ := weights p ab bc ca mu
  have ht : Tri (q c) (q a) (q b) y := by
    rw [tri_iff (h (s.disk.cycle (s.disk.cycle l)))]
    exact ⟨eq.ge,side a b (n.symm ▸ mul_pos c0 (s.pos l)),side b c (m.symm ▸ mul_pos a0 (s.pos l))⟩
  obtain ⟨i,he⟩ := ht.on_side (h (s.disk.cycle (s.disk.cycle l))) eq
  have left : D.Hop v (along c a i.val) := ⟨_,cellT l,mv,
    simplex_sub (by simp [insert_subset_iff]) (along_mem _ _ _)⟩
  have right : D.Hop (along c a i.val) w := ⟨_,cellT r,
    simplex_sub (by simp [insert_subset_iff]) (along_mem _ _ _),mw⟩
  refine le_antisymm ((s.disk.conn.tri q left.left left.right right.right).trans ?_)
    (s.disk.conn.lower q left.left right.right)
  rw [s.disk.conn.hop q left,s.disk.conn.hop q right,dev_along,← he]
  exact (mix_split (dev q v) (dev q w) t.property.1 t.property.2).le

def Adj (D : Poly I) (u v w : Wt I) :=
  ∃ a b c d, (a,b,c) ∈ D.T ∧ (c,d,a) ∈ D.T ∧ 0 < u a ∧ 0 < u c ∧
    u ∈ simplex {a,b,c} ∧ v ∈ simplex {a,b,c} ∧ w ∈ simplex {c,d,a}

lemma Placed.tiles_of (s : D.Placed p) (m : D.At u) (no : ¬ Corner u)
    (v1 : D.At v) (w1 : D.At w) (vv : Extends u v) (ww : Extends u w) :
    D.Hop v w ∨ D.Adj u v w ∨ D.Adj u w v := by
  obtain ⟨a,c,ac,ua,uc⟩ := two_weights (s.disk.support m) no
  obtain ⟨b,l,mu,mv⟩ := s.incident (vv.hop m v1) ac ua uc
  obtain ⟨d,r,nu,nw⟩ := s.incident (ww.hop m w1) ac ua uc
  rcases l with l|l <;> rcases r with r|r
  · have e := s.disk.unique (s.disk.cycle (s.disk.cycle l)) (s.disk.cycle (s.disk.cycle r))
    subst d
    exact .inl ⟨_,cellT l,mv,nw⟩
  · exact .inr (.inl ⟨_,_,_,_,l,r,ua,uc,mu,mv,by rwa [swap_set]⟩)
  · exact .inr (.inr ⟨_,_,_,_,r,l,ua,uc,nu,nw,by rwa [swap_set]⟩)
  · have e := s.disk.unique (s.disk.cycle (s.disk.cycle l)) (s.disk.cycle (s.disk.cycle r))
    subst d
    exact .inl ⟨_,cellT l,by rwa [swap_set],by rwa [swap_set]⟩

theorem Placed.isometry (s : D.Placed p) (h : D.Positive q)
    (hu : D.At u) (no : ¬ Corner u) (hv : D.At v) (hw : D.At w)
    (vx : Local p u q v) (wx : Local p u q w) :
    D.cost q v w = euclid (dev q v) (dev q w) := by
  rcases s.tiles_of hu no hv hw vx.1 wx.1 with one|⟨_,_,_,_,l,r,a,c,m,y,z⟩|⟨_,_,_,_,l,r,a,c,m,y,z⟩
  · exact s.disk.conn.hop q one
  · exact s.cross h vx wx a c l r m y z
  · rw [s.disk.conn.symm _ hv hw,euclid_laws.symm]
    exact s.cross h wx vx a c l r m y z

theorem Placed.local_dist (s : D.Placed p) (x : D.X) (no : ¬ Corner x.val) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y z : D.X, D.intrinsic p x y < δ → D.intrinsic p x z < δ →
      D.intrinsic p y z = euclid (D.proj p y) (D.proj p z) := by
  obtain ⟨δ,pos,good⟩ := s.ball x (local_fix p x)
  refine ⟨δ,pos,fun y z hy hz => ?_⟩
  rw [← cost_proj]
  exact s.isometry s.pos x.property no y.property z.property (good y hy) (good z hz)

end GP.Poly
end

/-!
## Arbitrary subdivisions of shortest routes
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Family Mesh Filter Topology
variable [Fintype I] {p : I → Plane} {u v w : D.X} {t : ℝ}

lemma interp_left (a b : Plane) (lo : 0 ≤ t) : euclid a (mix a b t) = t * euclid a b := by
  rw [euclid,mix,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg lo]
  rfl

lemma interp_right (a b : Plane) (hi : t ≤ 1) : euclid (mix a b t) b = (1-t) * euclid a b := by
  rw [euclid_laws.symm, mix_rev,interp_left _ _ (sub_nonneg.mpr hi),euclid_laws.symm]

theorem Conn.slice_step (h : D.Conn) (edge : D.Hop u.val v.val)
    (lo : 0 ≤ t) (hi : t ≤ euclid (D.proj p u) (D.proj p v)) :
    ∃ w : D.X, D.intrinsic p u w = t ∧
      D.intrinsic p w v = euclid (D.proj p u) (D.proj p v) - t := by
  let l := euclid (D.proj p u) (D.proj p v)
  rcases lo.eq_or_lt with rfl|pos
  · refine ⟨u,(h.laws p).refl _,?_⟩
    rw [sub_zero]
    exact h.connected.same_cell _ (shared.mpr edge)
  have hl : 0 < l := pos.trans_le hi
  let a : Interval := ⟨t/l,div_nonneg lo hl.le,(div_le_one hl).mpr hi⟩
  obtain ⟨F,m,x,y⟩ := edge
  have mid := blend_mem x y a
  let b : D.X := ⟨_,at_simplex m mid⟩
  have u1 : D.Hop u.val b.val := ⟨_,m,x,mid⟩
  have v1 : D.Hop b.val v.val := ⟨_,m,mid,y⟩
  have eq : D.proj p b = mix (D.proj p u) (D.proj p v) a.val := dev_blend _ _ _ _
  have rate : a.val * euclid (D.proj p u) (D.proj p v) = t := div_mul_cancel₀ _ hl.ne'
  refine ⟨b,?_,?_⟩
  · rw [intrinsic,h.connected.same_cell (D.proj p) (shared.mpr u1),eq,interp_left _ _ a.property.1,rate]
  · rw [intrinsic,h.connected.same_cell (D.proj p) (shared.mpr v1),eq,interp_right _ _ a.property.2,sub_mul,rate,one_mul]

lemma Conn.slice_route (h : D.Conn) {n : ℕ} {c : ℝ}
    (path : D.tiles.Route (D.proj p) u v n c)
    (minim : D.intrinsic p u v = c) (lo : 0 ≤ t) (hi : t ≤ c) :
    ∃ w : D.X, D.intrinsic p u w = t ∧ D.intrinsic p w v = c - t := by
  induction path with
  | nil =>
    have eq := le_antisymm hi lo
    rw [eq,sub_zero]
    exact ⟨_,minim,minim⟩
  | @step a b _ k prefixPath sh ih =>
    let d := D.intrinsic p
    let l := euclid (D.proj p a) (D.proj p b)
    have g := h.laws p
    have ab : d a b = l := h.connected.same_cell _ sh
    have ua : d u a = k := by
      apply le_antisymm prefixPath.le
      change d u b = k + l at minim
      exact le_of_add_le_add_right (minim.ge.trans ((g.tri u a b).trans (add_le_add le_rfl ab.le)))
    change d u b = k + l at minim
    rcases le_total t k with left|right
    · obtain ⟨w,x,y⟩ := ih ua left
      refine ⟨_,x,?_⟩
      change d w b = k+l-t
      change d u w = t at x
      change d w a = k-t at y
      linarith only [minim,ab,x,y,show d u b ≤ d u w + d w b from g.tri u w b,
        show d w b ≤ d w a + d a b from g.tri w a b]
    · change t ≤ k + l at hi
      obtain ⟨w,x,y⟩ := h.slice_step (p := p) (shared.mp sh) (sub_nonneg.mpr right)
        (by change t-k ≤ l; linarith)
      change d a w = t-k at x
      change d w b = l-(t-k) at y
      refine ⟨w,?_,?_⟩
      · change d u w = t
        linarith only [minim,ua,x,y,show d u b ≤ d u w + d w b from g.tri u w b,
          show d u w ≤ d u a + d a w from g.tri u a w]
      · change d w b = k+l-t
        linarith

theorem Conn.slice (h : D.Conn) (lo : 0 ≤ t) (hi : t ≤ D.intrinsic p u v) :
    ∃ w : D.X, D.intrinsic p u w = t ∧ D.intrinsic p w v = D.intrinsic p u v - t :=
  h.slice_route (D.tiles_closed.shortest (D.proj_cont p) h.connected u v) rfl lo hi

def interval (D : Poly I) (p : I → Plane) (u v : D.X) :=
  {w : D.X | D.intrinsic p u w + D.intrinsic p w v = D.intrinsic p u v}

def OpenSeg (D : Poly I) (p : I → Plane) (u v w : D.X) :=
  w ∈ D.interval p u v ∧ 0 < D.intrinsic p u w ∧ 0 < D.intrinsic p w v

def Clear (D : Poly I) (p : I → Plane) (u v : D.X) :=
  ∀ w, D.OpenSeg p u v w → ¬ Corner w.val

theorem Conn.compact_interval (h : D.Conn) (p : I → Plane) (u v : D.X) :
    IsCompact (D.interval p u v) :=
  (isClosed_eq ((h.continuous_left p u).add
    ((h.continuous_dist p).comp (continuous_id.prodMk continuous_const))) continuous_const).isCompact

end GP.Poly
end

/-!
## A maximum principle on the entire metric interval
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Filter Topology

lemma equal_halves {x y z : Plane} {r : ℝ} (pos : 0 < r)
    (a : euclid x y = r) (b : euclid y z = r) (c : euclid x z = 2*r) :
    x + z = y + y := by
  unfold euclid at a b c
  have h : ‖(z-y)+(y-x)‖ = ‖z-y‖+‖y-x‖ := by rw [sub_add_sub_cancel,b,a,c,two_mul]
  rw [norm_add_eq_iff_real,a,b,smul_right_inj pos.ne'] at h
  rw [show z = y-x+y by rw [← h];abel]
  abel

variable [Fintype I] {p : I → Plane} {x y z : D.X}

/-- Midpoint convexity required only locally on the unmarked part.
The tested points can lie on opposite sides of an interior edge. -/
def ConvexTest (D : Poly I) (p : I → Plane) (f : D.X → ℝ) :=
  ∀ z, ¬ Corner z.val →
    ∀ u v, Local p z.val p u.val → Local p z.val p v.val →
    D.proj p u + D.proj p v = D.proj p z + D.proj p z → 2 * f z ≤ f u + f v

lemma Placed.neighbors (s : D.Placed p) (w : D.OpenSeg p x y z) (nz : ¬Corner z.val) :
    ∃ u v, u ∈ D.interval p x y ∧ v ∈ D.interval p x y ∧
      D.intrinsic p x u < D.intrinsic p x z ∧
      D.intrinsic p x u + D.intrinsic p x v = 2 * D.intrinsic p x z ∧
      Local p z.val p u.val ∧ Local p z.val p v.val ∧
      D.proj p u + D.proj p v = D.proj p z + D.proj p z := by
  obtain ⟨tot,l,r⟩ := w
  change D.intrinsic p x z + D.intrinsic p z y = D.intrinsic p x y at tot
  obtain ⟨δ,pos,good⟩ := s.ball z (local_fix p z)
  let d := D.intrinsic p
  have m := s.disk.conn.laws p
  let t := min (δ/2) (min (d x z) (d z y))
  have pt : 0 < t := lt_min (by linarith) (lt_min l r)
  have td : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have tl : t ≤ d x z := (min_le_right _ _).trans (min_le_left _ _)
  have tr : t ≤ d z y := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u,zu,ux⟩ := s.disk.conn.slice pt.le (tl.trans_eq (m.symm x z))
  obtain ⟨v,zv,vy⟩ := s.disk.conn.slice pt.le tr
  have nu := good u (zu.trans_lt td)
  have nv := good v (zv.trans_lt td)
  have xu : d x u = d x z - t := (m.symm x u).trans (ux.trans
    (congrArg (· - t) (m.symm z x)))
  have uz := (m.symm u z).trans zu
  have uy : u ∈ D.interval p x y := by
    change d x u + d u y = d x y
    unfold d at *
    linarith only [m.tri x u y,m.tri u z y,uz,xu,tot]
  have xv : d x v = d x z + t := by
    unfold d at *
    linarith only [m.tri x z v,m.tri x v y,zv,vy,tot]
  have uv : d u v = 2*t := by
    unfold d at *
    linarith only [m.tri u z v,m.tri x u v,uz,zv,xu,xv]
  refine ⟨u,v,uy,?_,?_,?_,nu,nv,?_⟩
  · change d x v + d v y = d x y
    unfold d at *
    linarith only [xv,vy,tot]
  · exact xu.trans_lt (sub_lt_self _ pt)
  · change d x u + d x v = 2 * d x z
    rw [xu,xv];ring
  · have iso (a b : D.X) (na : Local p z.val p a.val) (nb : Local p z.val p b.val) :
        euclid (D.proj p a) (D.proj p b) = d a b :=
      (s.isometry s.pos z.property nz a.property b.property na nb).symm.trans (cost_proj _ _ _ _)
    exact equal_halves pt ((iso u z nu (local_base _ _)).trans uz)
      ((iso z v (local_base _ _) nv).trans zv) ((iso u v nu nv).trans uv)

theorem Placed.maximum (s : D.Placed p) (free : D.Clear p x y)
    {f : D.X → ℝ} (cont : Continuous f) (conv : D.ConvexTest p f)
    {t : ℝ} (endle : f y ≤ f x + t * D.intrinsic p x y)
    (g : z ∈ D.interval p x y) : f z ≤ f x + t * D.intrinsic p x z := by
  let d := D.intrinsic p
  let k := fun w => f w - t * d x w
  have laws := s.disk.conn.laws p
  have dc := s.disk.conn.continuous_left p x
  have cc : Continuous k := cont.sub (continuous_const.mul dc)
  have cp := s.disk.conn.compact_interval p x y
  obtain ⟨w,hw,mx⟩ := cp.exists_isMaxOn ⟨_,g⟩ cc.continuousOn
  have high (u) (m : u ∈ D.interval p x y) : k u ≤ k w := mx m
  by_contra! fail
  have pos : f x < k w := lt_of_lt_of_le (by unfold k d; linarith) (high z g)
  have cp' := cp.inter_right (isClosed_eq cc (continuous_const (y := k w)))
  obtain ⟨a,⟨ha,eq⟩,small⟩ := cp'.exists_isMinOn ⟨w,hw,rfl⟩ dc.continuousOn
  change k a = k w at eq
  have ax : 0 < D.intrinsic p x a := by
    apply lt_of_le_of_ne (laws.nn _ _)
    intro e
    have e' := s.separated e.symm
    subst a
    simp only [k,d,laws.refl,mul_zero,sub_zero] at eq
    exact pos.ne eq
  have ay : 0 < D.intrinsic p a y := by
    apply lt_of_le_of_ne (laws.nn _ _)
    intro e
    have e' := s.separated e.symm
    subst a
    unfold k d at eq pos
    linarith
  have op : D.OpenSeg p x y a := ⟨ha,ax,ay⟩
  obtain ⟨u,v,hu,hv,lt,bal,nu,nv,mid⟩ := s.neighbors op (free _ op)
  have ck : 2 * k a ≤ k u + k v := by
    unfold k d
    linarith only [conv a (free _ op) u v nu nv mid,congrArg (t * ·) bal]
  have equal : k u = k w := by linarith only [ck,eq,high u hu,high v hv]
  exact lt.not_ge (small ⟨hu,equal⟩)

def Direct (D : Poly I) (p : I → Plane) (x y : D.X) :=
  D.intrinsic p x y = euclid (D.proj p x) (D.proj p y)

lemma Direct.rev (m : D.Direct p x y) (h : D.Conn) : D.Direct p y x :=
  ((h.laws p).symm y x).trans (m.trans (euclid_laws.symm _ _))

lemma Direct.parts (m : D.Direct p x y) (h : D.Conn) (u : z ∈ D.interval p x y) :
    D.Direct p x z ∧ D.Direct p z y ∧
    euclid (D.proj p x) (D.proj p z) + euclid (D.proj p z) (D.proj p y) =
      euclid (D.proj p x) (D.proj p y) := by
  change D.intrinsic p x z + D.intrinsic p z y = D.intrinsic p x y at u
  have le (u v : D.X) : euclid (D.proj p u) (D.proj p v) ≤ D.intrinsic p u v :=
    h.connected.develop _ _ _
  unfold Direct at *
  have t := euclid_laws.tri (D.proj p x) (D.proj p z) (D.proj p y)
  constructor
  · linarith only [u,m,t,le x z,le z y]
  · constructor <;> linarith only [u,m,t,le x z,le z y]

lemma Conn.near_first (h : D.Conn) (s : D.Placed p) (pos : 0 < D.intrinsic p x y) :
    ∃ w ∈ D.interval p x y, 0 < D.intrinsic p x w ∧ D.Hop x.val w.val := by
  obtain ⟨δ,hp,l⟩ := s.ball x (local_fix p x)
  let t := min (δ/2) (D.intrinsic p x y)
  have pt : 0 < t := lt_min (by linarith) pos
  have td : t < δ := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨w,xw,wy⟩ := h.slice pt.le (show t ≤ D.intrinsic p x y from min_le_right _ _)
  refine ⟨w,?_,pt.trans_eq xw.symm,(l w (xw.trans_lt td)).1.hop x.property w.property⟩
  change D.intrinsic p x w + D.intrinsic p w y = D.intrinsic p x y
  rw [xw,wy,add_sub_cancel]

/-- No mark in the open metric interval implies straightness, proved
by testing the Euclidean distance from the first point. -/
theorem Clear.direct (free : D.Clear p x y) (s : D.Placed p) : D.Direct p x y := by
  have l := s.disk.conn.laws p
  rcases (l.nn x y).eq_or_lt with h|pos
  · have e := s.separated h.symm
    subst y
    exact (l.refl _).trans (euclid_laws.refl _).symm
  let f := fun z => euclid (D.proj p x) (D.proj p z)
  have cont : Continuous f := ((D.proj_cont p).sub continuous_const).norm
  have cf : D.ConvexTest p f := by
    intro z _ u v _ _ eq
    change 2 * ‖D.proj p z - D.proj p x‖ ≤ ‖D.proj p u - D.proj p x‖ + ‖D.proj p v - D.proj p x‖
    have e : (2:ℝ) • (D.proj p z - D.proj p x) =
        D.proj p u - D.proj p x + (D.proj p v - D.proj p x) := by
      rw [two_smul,show ∀ a b : Plane, a-b+(a-b)=a+a-(b+b) from fun a b => by abel,
        ← eq];abel
    have n := congrArg norm e
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at n
    exact n.le.trans (norm_add_le _ _)
  let t := f y / D.intrinsic p x y
  have fx : f x = 0 := euclid_laws.refl _
  have rate : t * D.intrinsic p x y = f y := div_mul_cancel₀ _ pos.ne'
  obtain ⟨w,h,sm,hop⟩ := s.disk.conn.near_first s pos
  have direct : D.intrinsic p x w = f w := s.disk.conn.connected.same_cell _ (shared.mpr hop)
  have ub := s.maximum free cont cf (t := t) (by rw [fx,zero_add,rate]) h
  have ge : 1 ≤ t := le_of_mul_le_mul_right (by rw [one_mul]; linarith only [ub,direct,fx]) sm
  exact le_antisymm ((le_mul_of_one_le_left pos.le ge).trans rate.le)
    (s.disk.conn.connected.develop _ _ _)

end GP.Poly
end

/-!
## Lifting to a paraboloid on the abstract polygon
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh
variable {A B C Z U V W : Plane}

/-- The affine interpolating plane times the double area of its base. -/
def level (φ : Plane → ℝ) (A B C x : Plane) :=
  area2 B C x * φ A + area2 C A x * φ B + area2 A B x * φ C

lemma side_middle (A B : Plane) (e : U + V = W + W) :
    2 * area2 A B W = area2 A B U + area2 A B V := by
  have h := congrArg (fun x : Plane => x 0) e
  have g := congrArg (fun x : Plane => x 1) e
  simp only [PiLp.add_apply] at h g
  simp only [area2,det,PiLp.sub_apply]
  linear_combination (B 1-A 1) * h - (B 0-A 0) * g

lemma level_middle (φ : Plane → ℝ) (A B C : Plane) (e : U + V = W + W) :
    2 * level φ A B C W = level φ A B C U + level φ A B C V := by
  unfold level
  linear_combination φ A * side_middle B C e + φ B * side_middle C A e +
    φ C * side_middle A B e

lemma level_sum (φ : Plane → ℝ) (A B C x y z : Plane) {r s t : ℝ} (m : r+s+t=1) :
    level φ A B C (r • x + s • y + t • z) =
    r*level φ A B C x + s*level φ A B C y + t*level φ A B C z := by
  unfold level
  simp only [area_affine _ _ _ _ _ m]
  ring

lemma level_first (φ : Plane → ℝ) (A B C : Plane) :
    level φ A B C A = area2 A B C * φ A := by
  simp [level,← area_cycle A B C]

lemma level_last (φ : Plane → ℝ) (A B C : Plane) :
    level φ A B C C = area2 A B C * φ C := by simp [level]

lemma level_fourth (φ : Plane → ℝ) (A B C W : Plane) :
    level φ A B C W - area2 A B C * φ W = gap φ A B C W := by
  unfold level gap
  rw [area_swap C A W, ← area_cycle W A B]
  ring

variable [Fintype I] {p : I → Plane} {u v w : Wt I} {d : I}

def height (p : I → Plane) (φ : Plane → ℝ) (u : Wt I) := ∑ i, u i * φ (p i)

lemma height_face (p : I → Plane) (φ : Plane → ℝ) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (m : u ∈ simplex {a,b,c}) :
    height p φ u = u a * φ (p a) + u b * φ (p b) + u c * φ (p c) := by
  unfold height
  have e : (∑ i, u i * φ (p i)) = ∑ i ∈ ({a,b,c} : Finset I), u i * φ (p i) :=
    (sum_subset (subset_univ _) (fun i _ h => by rw [m.2.2 i h,zero_mul])).symm
  rw [e,sum_insert (by simp [ab,ca.symm]),sum_pair bc,add_assoc]

lemma Disk.level_eq (s : D.Disk) (p : I → Plane) (φ : Plane → ℝ)
    (t : (a,b,c) ∈ D.T) (m : u ∈ simplex {a,b,c}) :
    level φ (p a) (p b) (p c) (dev p u) = area2 (p a) (p b) (p c) * height p φ u := by
  obtain ⟨ab,bc,ca⟩ := s.distinct t
  obtain ⟨x,y,z⟩ := weights p ab bc ca m
  rw [height_face p φ ab bc ca m,level,x,y,z]
  ring

lemma Legal.above {φ : Plane → ℝ} (h : D.Legal p φ) (s : D.Disk)
    (l : (a,b,c) ∈ D.T) (r : (c,d,a) ∈ D.T) (m : u ∈ simplex {c,d,a}) :
    level φ (p a) (p b) (p c) (dev p u) ≤ area2 (p a) (p b) (p c) * height p φ u := by
  obtain ⟨cd,da,ac⟩ := s.distinct r
  have gap := (level_fourth φ (p a) (p b) (p c) (p d)).le.trans
    (h l r)
  rw [height_face p φ cd da ac m,dev_three p cd da ac m,level_sum _ _ _ _ _ _ _
    (weight_sum cd da ac m),level_first,level_last]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ u d from m.1 d) gap]

lemma height_cont (D : Poly I) (p : I → Plane) (φ : Plane → ℝ) :
    Continuous (fun x : D.X => height p φ x.val) :=
  continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)

lemma Legal.adjacent {φ : Plane → ℝ} (h : D.Legal p φ) (s : D.Placed p)
    (adj : D.Adj u v w) (eq : dev p v + dev p w = dev p u + dev p u) :
    2 * height p φ u ≤ height p φ v + height p φ w := by
  obtain ⟨a,b,c,d,l,r,_,_,mu,mv,mw⟩ := adj
  have he := level_middle φ (p a) (p b) (p c) eq
  rw [s.disk.level_eq p φ l mu,s.disk.level_eq p φ l mv] at he
  apply le_of_mul_le_mul_left _ (s.pos l)
  linarith only [he,h.above s.disk l r mw]

theorem Legal.convex {φ : Plane → ℝ} (h : D.Legal p φ) (s : D.Placed p) :
    D.ConvexTest p (fun x => height p φ x.val) := by
  intro u no v w nv nw eq
  unfold proj at eq
  rcases s.tiles_of u.property no v.property w.property nv.1 nw.1 with t|left|right
  · obtain ⟨a,b,c,f,mv,mw⟩ := s.face t
    have mu := nv.1.sub u.property mv
    have he := level_middle φ (p a) (p b) (p c) eq
    rw [s.disk.level_eq p φ f mu,s.disk.level_eq p φ f mv,s.disk.level_eq p φ f mw] at he
    apply le_of_mul_le_mul_left _ (s.pos f)
    linarith only [he]
  · exact h.adjacent s left eq
  · rw [add_comm] at eq
    rw [add_comm]
    exact h.adjacent s right eq

lemma interp_mark (p : I → Plane) (φ : Plane → ℝ) (i : I) :
    height p φ (basis i) = φ (p i) := by simp [height,basis]

omit [Fintype I] in
lemma Delaunay.translated (h : D.Delaunay p) (z : Plane) : D.Legal p (radial z) :=
  fun _ _ _ _ l r => (liftGap.center _ _ _ _ _).le.trans (h l r)

end GP.Poly
end

/-!
## Unique continuation through an unmarked point
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

variable [Fintype I] {p : I → Plane} {x y z m : D.X}

lemma Conn.reverse_interval (s : D.Conn) (h : m ∈ D.interval p x y) :
    m ∈ D.interval p y x := by
  have l := s.laws p
  change D.intrinsic p y m + D.intrinsic p m x = D.intrinsic p y x
  rw [l.symm y m,l.symm m x,l.symm y x,add_comm]
  exact h

lemma Clear.reverse (f : D.Clear p x y) (s : D.Conn) : D.Clear p y x := by
  rintro w ⟨h,a,b⟩
  have l := s.laws p
  exact f w ⟨s.reverse_interval h,b.trans_eq (l.symm w x),a.trans_eq (l.symm y w)⟩

/-- Two minimizing segments with a common initial piece cannot
subsequently part before encountering a marked vertex. -/
theorem Placed.no_split (s : D.Placed p) (f : D.Clear p x y)
    (same : D.intrinsic p x y = D.intrinsic p x z)
    (mx : 0 < D.intrinsic p x m) (a : m ∈ D.interval p x y) (b : m ∈ D.interval p x z) :
    y = z := by
  have l := s.disk.conn.laws p
  have cp := (s.disk.conn.compact_interval p x y).inter (s.disk.conn.compact_interval p x z)
  obtain ⟨w,⟨hy,hz⟩,far⟩ := cp.exists_isMaxOn ⟨m,a,b⟩
    (s.disk.conn.continuous_left p x).continuousOn
  have pos := mx.trans_le (far (a := m) ⟨a,b⟩)
  change D.intrinsic p x w + D.intrinsic p w y = D.intrinsic p x y at hy
  change D.intrinsic p x w + D.intrinsic p w z = D.intrinsic p x z at hz
  have eq : D.intrinsic p w y = D.intrinsic p w z := by linarith only [hy,hz,same]
  rcases (l.nn w y).eq_or_lt with zero|gt
  · exact (s.separated zero.symm).symm.trans (s.separated (eq.symm.trans zero.symm))
  have no := f w ⟨hy,pos,gt⟩
  obtain ⟨δ,hδ,iso⟩ := s.local_dist w no
  let r := min (δ/2) (min (D.intrinsic p x w) (D.intrinsic p w y))
  have pr : 0 < r := lt_min (by linarith) (lt_min pos gt)
  have rd : r < δ := (min_le_left _ _).trans_lt (by linarith)
  have l1 : r ≤ D.intrinsic p w x :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_eq (l.symm x w)
  have l2 : r ≤ D.intrinsic p w y := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u,wu,ux⟩ := s.disk.conn.slice pr.le l1
  have uw := (l.symm u w).trans wu
  have sm := wu.trans_lt rd
  have next (v : D.X) (wv : D.intrinsic p x w + D.intrinsic p w v = D.intrinsic p x v)
      (le : r ≤ D.intrinsic p w v) :
      ∃ k ∈ D.interval p x v, D.intrinsic p w k = r ∧ D.intrinsic p x k = D.intrinsic p x w + r ∧
        D.proj p u + D.proj p k = D.proj p w + D.proj p w := by
    obtain ⟨k,wk,kv⟩ := s.disk.conn.slice pr.le le
    have xk : D.intrinsic p x k = D.intrinsic p x w + r := by
      linarith only [l.tri x w k,l.tri x k v,wv,wk,kv]
    have uk : D.intrinsic p u k = 2*r := by
      linarith only [xk,ux,l.symm w x,l.symm u x,uw,wk,l.tri x u k,l.tri u w k]
    have near := wk.trans_lt rd
    have self := (l.refl w).trans_lt hδ
    refine ⟨k,?_,wk,xk,equal_halves pr ((iso u w sm self).symm.trans uw)
      ((iso w k self near).symm.trans wk) ((iso u k sm near).symm.trans uk)⟩
    change D.intrinsic p x k + D.intrinsic p k v = _
    linarith only [xk,wv,kv]
  obtain ⟨v,vy,wv,xv,iv⟩ := next _ hy l2
  obtain ⟨t,tz,wt,_,it⟩ := next _ hz (l2.trans_eq eq)
  have vt := add_left_cancel (iv.trans it.symm)
  have e : v = t := s.separated (by
    rw [iso _ _ (wv.trans_lt rd) (wt.trans_lt rd),vt,euclid_laws.refl])
  subst t
  have bound : D.intrinsic p x v ≤ D.intrinsic p x w := far ⟨vy,tz⟩
  linarith only [bound,xv,pr]

end GP.Poly
end

/-!
## Every admissible MST edge occurs in a local Delaunay triangulation
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh
variable [Fintype I] {p : I → Plane} {i j k : D.V} {m : D.X} {r : ℝ}

def NoBypass (D : Poly I) (p : I → Plane) (i j : D.V) :=
  ∀ k : D.V, (D.obj p).dist i k < (D.obj p).dist i j →
    (D.obj p).dist k j < (D.obj p).dist i j → False

lemma At.corner {x : D.X} (g : D.Disk) (h : Corner x.val) : ∃ i, x = D.mark i := by
  obtain ⟨i,e⟩ := h
  have m := g.support x.property
  rw [e,basis_mem] at m
  exact ⟨⟨i,m⟩,Subtype.ext e⟩

lemma NoBypass.clear (h : D.NoBypass p i j) (g : D.Disk) : D.Clear p (D.mark i) (D.mark j) := by
  rintro z ⟨t,a,b⟩ m
  obtain ⟨k,rfl⟩ := At.corner g m
  change D.intrinsic p (D.mark i) (D.mark k) + D.intrinsic p (D.mark k) (D.mark j) =
    D.intrinsic p (D.mark i) (D.mark j) at t
  exact h k ((lt_add_of_pos_right _ b).trans_eq t) ((lt_add_of_pos_left _ a).trans_eq t)

lemma mark_inj (D : Poly I) : Function.Injective D.mark := by
  intro i j he
  have v : basis i.val = basis j.val := congrArg Subtype.val he
  by_contra no
  simpa [basis,Subtype.val_injective.ne no] using congrFun v i.val

/-- The open ball at a midpoint contains no labels. The only labels
on its boundary are the two endpoints. -/
theorem NoBypass.ball (h : D.NoBypass p i j) (s : D.Placed p)
    (hm : m ∈ D.interval p (D.mark i) (D.mark j))
    (pr : 0 < r) (l : D.intrinsic p (D.mark i) m = r) (u : D.intrinsic p m (D.mark j) = r)
    (k : D.V) (near : D.intrinsic p m (D.mark k) ≤ r) : i = k ∨ j = k := by
  have g := s.disk.conn.laws p
  have f := h.clear s.disk
  let x := D.mark i
  let y := D.mark j
  let z := D.mark k
  change D.intrinsic p x m + D.intrinsic p m y = D.intrinsic p x y at hm
  change D.intrinsic p x m = r at l
  change D.intrinsic p m y = r at u
  change D.intrinsic p m z ≤ r at near
  rcases lt_or_ge (D.intrinsic p x z) (D.intrinsic p x y) with small|big
  · have ge : D.intrinsic p x y ≤ D.intrinsic p z y := le_of_not_gt (h k small)
    have q : D.intrinsic p y x = D.intrinsic p y z := by
      linarith only [ge,g.symm y x,g.symm z y,g.symm y m,hm,l,u,near,g.tri y m z]
    have mz : m ∈ D.interval p y z := by
      change D.intrinsic p y m + D.intrinsic p m z = D.intrinsic p y z
      linarith only [q,g.symm y x,g.symm y m,hm,l,u,near,g.tri y m z]
    exact .inl (mark_inj D (s.no_split (f.reverse s.disk.conn) q
      (pr.trans_eq (u.symm.trans (g.symm m y))) (s.disk.conn.reverse_interval hm) mz))
  · have q : D.intrinsic p x y = D.intrinsic p x z := by
      linarith only [big,hm,l,u,near,g.tri x m z]
    have mz : m ∈ D.interval p x z := by
      change D.intrinsic p x m + D.intrinsic p m z = D.intrinsic p x z
      linarith only [q,hm,l,u,near,g.tri x m z]
    exact .inr (mark_inj D (s.no_split f q (pr.trans_eq l.symm) hm mz))

lemma height_mark (p : I → Plane) (Z : Plane) (i : I) :
    height p (radial Z) (basis i) = ‖p i - Z‖^2 := interp_mark _ _ _

lemma NoBypass.height_le (h : D.NoBypass p i j) (s : D.Placed p) (d : D.Delaunay p)
    (hm : m ∈ D.interval p (D.mark i) (D.mark j))
    (l : D.intrinsic p (D.mark i) m = r) (u : D.intrinsic p m (D.mark j) = r) :
    height p (radial (D.proj p m)) m.val ≤ r^2 := by
  have f := h.clear s.disk
  obtain ⟨a,b,_⟩ := (f.direct s).parts s.disk.conn hm
  have eq1 : ‖p i - D.proj p m‖ = r := by
    have e := (a.rev s.disk.conn).symm
    rw [proj_mark,(s.disk.conn.laws p).symm] at e
    exact e.trans l
  have eq2 : ‖p j - D.proj p m‖ = r := by
    rw [← D.proj_mark p j]
    exact b.symm.trans u
  have v := s.maximum f (height_cont D p (radial (D.proj p m))) ((d.translated (D.proj p m)).convex s) (t := 0)
    (by simp only [height_mark,eq1,eq2,zero_mul,add_zero,le_refl]) hm
  simpa only [height_mark,eq1,zero_mul,add_zero] using v

lemma NoBypass.support (h : D.NoBypass p i j) (s : D.Placed p) (d : D.Delaunay p)
    (hm : m ∈ D.interval p (D.mark i) (D.mark j)) (pr : 0 < r)
    (l : D.intrinsic p (D.mark i) m = r) (u : D.intrinsic p m (D.mark j) = r) :
    m.val ∈ simplex {i.val,j.val} := by
  let z := D.proj p m
  have g := s.disk.support m.property
  have near (k : I) (pk : 0 < m.val k) (le : ‖p k - z‖ ≤ r) :
      i.val = k ∨ j.val = k := by
    let o : D.V := ⟨k,support_pos g pk⟩
    have edge : D.Hop m.val (D.mark o).val := by
      obtain ⟨F,t,hx,_⟩ := m.property
      exact ⟨F,t,hx,(basis_mem _ _).mpr (support_pos hx pk)⟩
    have short : D.intrinsic p m (D.mark o) ≤ r := by
      rw [intrinsic,s.disk.conn.connected.same_cell _ (shared.mpr edge),proj_mark]
      exact le
    exact (h.ball s hm pr l u o short).imp (congrArg Subtype.val) (congrArg Subtype.val)
  have low (k : I) (_ : k ∈ (univ : Finset I)) :
      m.val k * r^2 ≤ m.val k * ‖p k - z‖^2 := by
    rcases (show 0 ≤ m.val k from g.1 k).eq_or_lt with e|pk
    · rw [← e,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ pk.le
    have rad : r ≤ ‖p k-z‖ := by
      by_contra! small
      have hk : D.intrinsic p m (D.mark ⟨k,support_pos g pk⟩) < r := by
        obtain ⟨F,t,hx,_⟩ := m.property
        have e : D.Hop m.val (basis k) := ⟨_,t,hx,(basis_mem _ _).mpr (support_pos hx pk)⟩
        rw [← cost_proj,s.disk.conn.hop _ e,dev_basis]
        exact small
      rcases near k pk small.le with hi|hj
      · have same : (⟨k,support_pos g pk⟩ : D.V) = i := Subtype.ext hi.symm
        rw [same,(s.disk.conn.laws p).symm,l] at hk
        exact hk.false
      · have same : (⟨k,support_pos g pk⟩ : D.V) = j := Subtype.ext hj.symm
        rw [same,u] at hk
        exact hk.false
    exact pow_le_pow_left₀ pr.le rad _
  have eq := (sum_eq_sum_iff_of_le low).mp (le_antisymm (sum_le_sum low) (by
    rw [← sum_mul,g.2.1,one_mul]
    exact h.height_le s d hm l u))
  refine ⟨g.1,g.2.1,?_⟩
  intro k out
  apply le_antisymm _ (g.1 k)
  by_contra! pk
  have equal := mul_left_cancel₀ pk.ne' (eq k (mem_univ k))
  have le : ‖p k - z‖ ≤ r := by nlinarith [norm_nonneg (p k - z)]
  exact out (by simpa [eq_comm] using near k pk le)

lemma Placed.side_of_weights (s : D.Placed p) (m : D.X)
    (ac : a ≠ c) (ua : 0 < m.val a) (uc : 0 < m.val c) : s(a,c) ∈ D.E := by
  obtain ⟨b,l|r,_⟩ := s.incident m.property ac ua uc
  · rw [Sym2.eq_swap]
    exact (s.disk.cyclic l).2
  · exact (s.disk.cyclic r).2

/-- The relative neighborhood graph is contained in every local
Delaunay triangulation of the same disk. -/
theorem NoBypass.edge (h : D.NoBypass p i j) (s : D.Placed p) (d : D.Delaunay p)
    (ne : i ≠ j) : s(i.val,j.val) ∈ D.E := by
  let x := D.mark i
  let y := D.mark j
  have len : 0 < D.intrinsic p x y := s.apart i j ne
  let t := D.intrinsic p x y / 2
  have pt : 0 < t := half_pos len
  obtain ⟨m,a,b⟩ := s.disk.conn.slice pt.le (show t ≤ D.intrinsic p x y from half_le_self len.le)
  have e : D.intrinsic p m y = t := b.trans (sub_half _)
  have g : m ∈ D.interval p x y := by
    change D.intrinsic p x m + D.intrinsic p m y = D.intrinsic p x y
    rw [a,b,add_sub_cancel]
  have nm := h.clear s.disk m ⟨g,pt.trans_eq a.symm,pt.trans_eq e.symm⟩
  have sup := h.support s d g pt a e
  obtain ⟨u,v,diff,l,r⟩ := two_weights sup nm
  have ok := s.side_of_weights m diff l r
  have one := support_pos sup l
  have two := support_pos sup r
  simp at one two
  have same : s(u,v) = s(i.val,j.val) := by rw [Sym2.eq_iff]; grind
  exact same ▸ ok

end GP.Poly
end
