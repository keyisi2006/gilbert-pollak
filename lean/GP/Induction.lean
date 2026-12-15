module

public import GP.Rounding

/-!
# 从带颜色的区域到整个平面

先完成顶点标记的二重归纳，再按额外标记数归纳。任意给定的平面竞争网络可放入一个足够大的三角形。
把三个远顶点送回一个原标记，标记间的距离不会增加。
-/

@[expose] public section

/-! Double induction on the number of marked vertices and the number of required labels. -/

noncomputable section
namespace GP.Chroma
open Finset Poly Spectrum
open scoped Classical

variable {Z : Marked} {J K : Type} [Fintype J] [Fintype K] {k : J → Z.I}

lemma at_most_two (o : J) (law : Laws Z.d) (few : Fintype.card J ≤ 2) :
    Works Z.dist k (part Z k).S := by
  obtain ⟨W,m,s⟩ := Marked.M_exists (Z := part Z k) law o
  have lim : (part Z k).n - 1 ≤ 1 := by change Fintype.card J - 1 ≤ 1;omega
  have bound := (Marked.M_le_multiple (Z := part Z k) law o).trans
    (mul_le_of_le_one_left (Marked.S_nonneg (Z := part Z k) law o) (by exact_mod_cast lim))
  intro R t
  refine ⟨_,inferInstance,W.val.mapV k,fun f r a => t f r (m.connected (f ∘ k) a),?_⟩
  exact (Fee.le_sum (x := W.val.wt (part Z k).dist) (fun _ => law.nn _ _)).trans (s.le.trans bound)

lemma fewer_marks (law : Laws Z.d) (o : J) (l : K → J) :
    (part Z (k ∘ l)).S ≤ (part Z k).S := by
  apply Marked.le_S (Z := part Z k) o
  intro T
  let U : Network (part Z (k ∘ l)) :=
    ⟨T.V,T.E,T.N,T.conn,T.p,T.m ∘ l,funext fun i => congrFun T.marks (l i)⟩
  exact Marked.S_le (Z := part Z (k ∘ l)) law U

lemma to_palette (o : J) (law : Laws Z.d) (few : Fewer Z (Fintype.card J))
    (step : 3 ≤ Fintype.card J → ∀ c : Z.I → J, Function.LeftInverse c k →
      price c Z.dist ≤ (part Z k).S) :
    Works Z.dist k (part Z k).S := by
  by_cases small : Fintype.card J ≤ 2
  · exact at_most_two o law small

  intro R t
  choose c h using represented t o
  by_cases s : Function.LeftInverse c k
  · exact offer_of_price s o (fun _ _ => law.nn _ _) (step (by omega) c s) h
  unfold Function.LeftInverse at s
  push Not at s
  obtain ⟨i,ne⟩ := s
  let U := univ.erase i
  let j : U := ⟨c (k i),mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  have lt : Fintype.card U < Fintype.card J := by
    rw [Fintype.card_coe,← card_univ]
    exact card_erase_lt_of_mem (mem_univ _)
  have red := few U (k ∘ Subtype.val) ⟨j⟩ lt
  apply (red.mono (fewer_marks (k := k) law o Subtype.val)) R
  intro f a b
  apply t f a
  have eq (x : J) : f (k x) = f (k j) := by
    by_cases z : x = i
    · subst x;exact h (k i) f a
    exact b ⟨x,mem_erase.mpr ⟨z,mem_univ _⟩⟩ j
  exact fun x y => (eq x).trans (eq y).symm

variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane}

/-- The only variational input to the induction. Both routes rule out
a positive deficit on the regularized disk. -/
def ExcludesPeak : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ},
    Peak D p c k o B R → Smaller I D.V.card → Fewer (D.obj p) (Fintype.card J) →
    D.Positive p → D.Delaunay p → False

def VertexBound : Prop :=
  ∀ {I : Type} [Fintype I] {D : Poly I} {p : I → Plane},
    D.Disk → D.Weak p → Good (D.obj p)

def MarkedBound : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] {D : Poly I} {p : I → Plane} {f : V → D.X},
    D.Placed p → Function.Injective f → (∀ i, ∃ a, f a = D.mark i) → Good (marked D p f)

theorem fixed_size (exclude : ExcludesPeak) (m : ℕ) (sm : Smaller I m) (n : ℕ) :
    ∀ {D : Poly I} {p : I → Plane}, D.Disk → D.Weak p → D.V.card = m →
    ∀ (J : Type) [Fintype J] (k : J → D.V), Nonempty J → Fintype.card J = n →
      Works (D.obj p).dist k (cost D p k) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro D p g w eq J inst k non size
    obtain ⟨o⟩ := non
    have few {H : Poly I} {q} (a : H.Disk) (b : H.Weak q) (e : H.V.card = m) :
        Fewer (H.obj q) (Fintype.card J) := by
      intro K _ l ex lt
      exact ih _ (lt.trans_eq size) a b e K l ex rfl
    apply to_palette (Z := D.obj p) (k := k) o (g.conn.laws p) (few g w eq)
    intro many c s
    by_contra! bad
    obtain ⟨H,q,u,v,B,R,e,t⟩ := maximum g w s o many bad
    obtain ⟨L,f,⟨a,b,z⟩,pos,del⟩ := regular t (by rw [e,eq];exact sm)
    exact exclude z (by rw [f,e,eq];exact sm) (few z.disk z.weak (f.trans (e.trans eq))) pos del

theorem vertex_bound (exclude : ExcludesPeak) : VertexBound := by
  intro I _ D p g w
  suffices all : ∀ n, Smaller I n from all _ g w (Nat.lt_succ_self _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H q a b lt J inst k non
    exact fixed_size exclude _ (ih _ lt) _ a b rfl J k non rfl

theorem colored_disk (g : D.Disk) (w : D.Weak p) : Good (D.obj p) :=
  vertex_bound (@finish) g w

end GP.Chroma
end

/-! Induction on marks not yet in the vertex set. On a fixed marked
surface one uses the smaller-colour induction first, so the cut need
only copy a single embedded tree. -/

noncomputable section
namespace GP.Chroma
open Finset Spectrum Poly
open scoped Classical
variable {I V J : Type} [Fintype I] [Fintype V] [Fintype J]
    {D : Poly I} {p : I → Plane} {f : V → D.X} {k : J → V}

lemma vertex_case (bound : VertexBound) (g : D.Placed p) (inj : Function.Injective f)
    (cover : ∀ i, ∃ a, f a = D.mark i) (done : ¬(D.extras f).Nonempty) :
    Good (marked D p f) := by
  intro J _ k ex
  choose r hr using cover
  have hit (i : V) : ∃ j : D.V, f i = D.mark j := by
    apply At.corner g.disk
    by_contra n
    exact done ⟨_,mem_extras.mpr ⟨⟨i,rfl⟩,n⟩⟩
  choose l hl using hit
  have m := bound g.disk g.pos.weak J (l ∘ k) ex
  have eq : r ∘ (l ∘ k) = k := by
    funext i
    exact inj ((hr _).trans (hl (k i)).symm)
  have site : D.mark ∘ (l ∘ k) = f ∘ k := funext fun i => (hl (k i)).symm
  have e := m.map (d := (marked D p f).dist) r
    (fun _ _ => (g.disk.conn.laws p).nn _ _) (fun x y => by
      change D.intrinsic p (f (r x)) (f (r y)) ≤ D.intrinsic p (D.mark x) (D.mark y)
      rw [hr,hr])
  change Works _ _ (instanceOf (D.mark ∘ (l ∘ k)) (D.intrinsic p)).S at e
  rw [eq,site] at e
  exact e

def Below (n : ℕ) := ∀ {K : Type} [Fintype K] {H : Poly K} {q : K → Plane}
  {W : Type} [Fintype W] (u : W → H.X), H.Placed q → Function.Injective u →
    (∀ i, ∃ a, u a = H.mark i) → (H.extras u).card < n → Good (marked H q u)

lemma replace_tree (g : D.Placed p) (inj : Function.Injective f)
    (cover : ∀ i, ∃ a, f a = D.mark i) (more : (D.extras f).Nonempty)
    (ih : Below (D.extras f).card)
    (many : 3 ≤ Fintype.card J) {T : Network (part (marked D p f) k)}
    (h : CleanTree (marked D p f) k T) :
    Works (marked D p f).dist k T.length := by
  let A := paidTree g cover many h (Set.range f) (Set.Subset.refl _)
  have mark : A.marks = Set.range f := rfl
  obtain ⟨a,z,mz,vac⟩ := A.find_cut (Set.Subset.refl _) mark more
  obtain ⟨K,fi,H,q,⟨s⟩⟩ := g.clear_cut vac.clear (mem_extras.mp mz).2
  obtain ⟨B,all,mem,lt⟩ := s.sites vac mark mz
  let u := (Subtype.val : B → H.X)
  have good := ih u s.new Subtype.val_injective (fun i => ⟨⟨_,all i⟩,rfl⟩) lt
  have mx := A.cover (D.mark a) ⟨a.val,rfl⟩
  have my : z ∈ A.marks := (mem_extras.mp mz).1
  obtain ⟨y,hy,len⟩ := A.copy_tree s.toSeamMap (vac.protect mx my s.toSeamMap s.outside)
  have endpoint (j : J) : s.down (y (T.m j)) = f (k j) :=
    (hy _).trans (congrFun T.marks j)
  let m : J → B := fun j => ⟨y (T.m j),(mem _).mpr ⟨k j,(endpoint j).symm⟩⟩
  let Z := marked H q u
  let U : Network (part Z m) := ⟨T.V,T.E,T.N,T.conn,y,T.m,rfl⟩
  have same : U.length = T.length :=
    Finset.sum_congr rfl (fun e _ => len e)
  have ex : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have w := (good J m ex).mono
    ((Marked.S_le (Z := part Z m) (s.new.disk.conn.laws q) U).trans_eq same)
  choose r hr using fun i : B => (mem _).mp i.property
  have eq : r ∘ m = k := by
    funext j
    exact inj ((hr (m j)).trans (endpoint j))
  have le (i j : B) : (marked D p f).dist (r i) (r j) ≤ Z.dist i j := by
    change D.intrinsic p (f (r i)) (f (r j)) ≤ H.intrinsic q i.val j.val
    rw [hr,hr]
    exact s.short _ _
  have result := w.map (d := (marked D p f).dist) r (fun _ _ => (g.disk.conn.laws p).nn _ _) le
  rwa [eq] at result

lemma extra_case (g : D.Placed p) (inj : Function.Injective f)
    (cover : ∀ i, ∃ a, f a = D.mark i) (more : (D.extras f).Nonempty)
    (ih : Below (D.extras f).card) : Good (marked D p f) := by
  let Z := marked D p f
  have law := g.disk.conn.laws p
  have sep (i j : V) (ne : i ≠ j) : 0 < Z.dist i j := g.positive_dist (inj.ne ne)
  suffices u : ∀ n, Fewer Z n from fun J _ k ex => u _ J k ex (Nat.lt_succ_self _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n prev =>
    intro J inst k ex lt
    obtain ⟨o⟩ := ex
    have few := prev _ lt
    apply to_palette (Z := Z) (k := k) o law few
    intro many c sec
    let S := univ.filter (fun j : J → Z.I => Function.LeftInverse c j)
    have m : k ∈ S := mem_filter.mpr ⟨mem_univ _,sec⟩
    obtain ⟨l,a,h⟩ := exists_min_image S (fun j => (part Z j).S) ⟨k,m⟩
    have s := (mem_filter.mp a).2
    refine le_trans ?_ (h _ m)
    by_contra! bad
    have t : Failure Z c l := ⟨law,s,many,few,
      fun j b => h _ (mem_filter.mpr ⟨mem_univ _,b⟩),bad⟩
    obtain ⟨A,w⟩ := t.clean (compact_S (le_trans (by decide) many) law
      (g.disk.conn.continuous_dist p) (f ∘ l)) sep
    exact bad.not_ge (((replace_tree g inj cover more ih many w).price_le
      (Z := Z) law s o).trans_eq w.min_length)

/-- Replacement with arbitrary connections outside the paid piece. -/
theorem extend_marks (bound : VertexBound) : MarkedBound := by
  intro I V _ _ D p f g inj cover
  suffices all : ∀ n, Below n from all _ f g inj cover (Nat.lt_succ_self _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n prev =>
    intro K _ H q W _ u place one all lt
    by_cases m : (H.extras u).Nonempty
    · exact extra_case place one all m (prev _ lt)
    exact vertex_case bound place one all m

theorem marked_good (g : D.Placed p) (inj : Function.Injective f)
    (cover : ∀ i, ∃ a, f a = D.mark i) : Good (marked D p f) :=
  extend_marks (@colored_disk) g inj cover

end GP.Chroma
end

/-! A tree on the colors uses actual pairs of marked points as its
edges. The only optimality required here is ordinary total length. -/

noncomputable section
namespace GP.Chroma
open Finset Poly Spectrum
open scoped Classical
variable {I V C : Type} [Fintype I] [Fintype V] [Fintype C]
  {D : Poly I} {p : I → Plane} {f : V → D.X} {c : V → C}

/-- Arbitrary distinct marks, including interior points, with every
vertex of the boundary marked. The development need not be injective. -/
theorem marked_quadratic (g : D.ColoredRegion p f c) (W : TreeList c)
    (w : IsMST c (marked D p f).dist W) {n : ℕ} (e : Fin n ≃ indices C)
    (sort : Antitone (W.val.wt (marked D p f).dist ∘ e)) :
    3 * (∑ i, W.val.wt (marked D p f).dist i)^2 +
        (Check.alt (W.val.wt (marked D p f).dist ∘ e))^2 ≤
      4 * (steiner (marked D p f) c)^2 := by
  obtain ⟨i,hi⟩ := card_pos.mp ((by decide : 0 < 3).trans_le g.many)
  obtain ⟨a,_⟩ := g.cover ⟨i,hi⟩
  exact quadratic (marked_good g.toPlaced g.distinct g.cover) (g.disk.conn.laws p)
    (c a) g.onto W w e sort

end GP.Chroma
end

/-! One large triangle suffices. The three new vertices can all be
sent to the same original mark without increasing any marked distance.
No assumption on the original convex hull or on collinearities. -/

noncomputable section
namespace GP.Chroma.Enclose
open Poly Finset Mesh
open scoped Classical

def box : Poly (Fin 3) := tri 0 1 2

def corners (R : ℝ) (i : Fin 3) : Plane :=
  if i = 0 then point (-4*R) (-4*R) else
    if i = 1 then point (8*R) (-4*R) else point (-4*R) (8*R)

variable {R : ℝ}

lemma positive (h : 0 < R) :
    0 < area2 (corners R 0) (corners R 1) (corners R 2) := by
  norm_num [area2,det,corners,point,PiLp.sub_apply]
  nlinarith [sq_pos_of_pos h]

lemma placed (h : 0 < R) : box.Placed (corners R) :=
  ⟨(triangle (by decide) (by decide) (by decide)).disk,
   positive_tri.mpr (positive h),by simp [box]⟩

lemma coord (x : Plane) : |x 0| ≤ ‖x‖ ∧ |x 1| ≤ ‖x‖ := by
  have z := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs] at z
  constructor
  · nlinarith [sq_nonneg (x 1),sq_abs (x 0),norm_nonneg x]
  nlinarith [sq_nonneg (x 0),sq_abs (x 1),norm_nonneg x]

lemma far (R : ℝ) (i : Fin 3) : 4*R ≤ ‖corners R i‖ := by
  have a := (abs_le.mp (coord (corners R i)).1).1
  have b := (abs_le.mp (coord (corners R i)).2).1
  fin_cases i
  · change -‖corners R 0‖ ≤ -4*R at a
    change 4*R ≤ ‖corners R 0‖;linarith
  · change -‖corners R 1‖ ≤ -4*R at b
    change 4*R ≤ ‖corners R 1‖;linarith
  change -‖corners R 2‖ ≤ -4*R at a
  change 4*R ≤ ‖corners R 2‖;linarith

lemma inside (h : 0 < R) (x : Plane) (m : ‖x‖ ≤ R) :
    Tri (corners R 0) (corners R 1) (corners R 2) x := by
  obtain ⟨l,r⟩ := abs_le.mp ((coord x).1.trans m)
  obtain ⟨s,t⟩ := abs_le.mp ((coord x).2.trans m)
  rw [tri_iff (positive h)]
  norm_num [area2,det,corners,point,PiLp.sub_apply]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left s h.le,sq_nonneg R]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left r h.le,mul_le_mul_of_nonneg_left t h.le,sq_nonneg R]
  nlinarith only [mul_le_mul_of_nonneg_left l h.le,sq_nonneg R]

lemma realize (h : 0 < R) : ∃ F : Plane → box.X,
    ∀ x, ‖x‖ ≤ R → box.proj (corners R) (F x) = x := by
  have one (x : Plane) : ∃ u : box.X, ‖x‖ ≤ R → box.proj (corners R) u = x := by
    by_cases m : ‖x‖ ≤ R
    · obtain ⟨w,k,e⟩ := lift_tri (inside h x m)
      exact ⟨⟨_,at_simplex (cellT (by simp [box] : (0,1,2) ∈ box.T)) k⟩,fun _ => e⟩
    exact ⟨box.mark ⟨0,by simp [box]⟩,fun p => (m p).elim⟩
  choose F hF using one
  exact ⟨F,hF⟩

lemma metric (h : 0 < R) (x y : box.X) :
    box.intrinsic (corners R) x y = euclid (box.proj (corners R) x) (box.proj (corners R) y) := by
  have f : box.V ∈ box.cells := cellT (by simp [box] : (0,1,2) ∈ box.T)
  exact Hop.direct (placed h).disk.conn (hop_full (placed h).disk f x.property y.property) _

end GP.Chroma.Enclose
end

/-! Apply the marked-region theorem to a triangle containing a given
finite competitor, including all its auxiliary vertices. -/

noncomputable section
namespace GP.Chroma
open Finset Poly Enclose Spectrum
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {p : I → Plane} {k : J → I}

theorem plane_piece (marks : MarkedBound) (inj : Function.Injective p) (o : J) (T : Network (planar (p ∘ k))) :
    Works (planar p).dist k T.length := by
  let t : T.V → Plane := T.p
  let R := ‖p‖ + ‖t‖ + 1
  have pos : 0 < R := by unfold R;positivity
  have small (i : I) : ‖p i‖ ≤ R :=
    (norm_le_pi_norm p i).trans (by unfold R;linarith [norm_nonneg t])
  have bound (v : T.V) : ‖t v‖ ≤ R :=
    (norm_le_pi_norm t v).trans (by unfold R;linarith [norm_nonneg p])
  obtain ⟨F,fix⟩ := Enclose.realize pos
  let u : I ⊕ box.V → box.X := Sum.elim (F ∘ p) box.mark
  let r : I ⊕ box.V → I := Sum.elim id (fun _ => k o)
  have one (i : I) (v : box.V) : F (p i) ≠ box.mark v := by
    intro eq
    have x := fix _ (small i)
    rw [eq,proj_mark] at x
    exact (show R < 4*R by linarith).not_ge
      ((far R v.val).trans ((congrArg norm x).le.trans (small i)))
  have unique : Function.Injective u := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (inj ((fix _ (small i)).symm.trans
        ((congrArg (box.proj (corners R)) h).trans (fix _ (small j)))))
    · exact (one _ _ h).elim
    · exact (one _ _ h.symm).elim
    exact congrArg Sum.inr (box.mark_inj h)
  let Z := marked box (corners R) u
  have good := marks (placed pos) unique (fun i => ⟨.inr i,rfl⟩)
  have cross (i : I) (v : box.V) :
      euclid (p i) (p (k o)) ≤ box.intrinsic (corners R) (F (p i)) (box.mark v) := by
    rw [metric pos,fix _ (small i),proj_mark]
    unfold euclid
    have l := norm_sub_le (p (k o)) (p i)
    have h := norm_sub_norm_le (corners R v) (p i)
    linarith only [l,h,far R v.val,small i,small (k o),pos]
  have short (i j : I ⊕ box.V) : (planar p).dist (r i) (r j) ≤ Z.dist i j := by
    rcases i with i|i <;> rcases j with j|j
    · change euclid (p i) (p j) ≤ box.intrinsic _ (F (p i)) (F (p j))
      rw [metric pos,fix _ (small i),fix _ (small j)]
    · exact cross i j
    · exact (euclid_laws.symm _ _).le.trans
        ((cross j i).trans_eq (((placed pos).disk.conn.laws _).symm _ _))
    exact (euclid_laws.refl _).le.trans (((placed pos).disk.conn.laws _).nn _ _)
  let l : J → I ⊕ box.V := Sum.inl ∘ k
  let U : Network (part Z l) :=
    ⟨T.V,T.E,T.N,T.conn,F ∘ t,T.m,funext fun i => congrArg F (congrFun T.marks i)⟩
  have same : U.length = T.length := by
    apply sum_congr rfl
    intro e _
    change box.intrinsic _ (F (t (T.N.src e))) (F (t (T.N.dst e))) = euclid _ _
    rw [metric pos,fix _ (bound _),fix _ (bound _)]
  have m := (good J l ⟨o⟩).mono
    ((Marked.S_le (Z := part Z l) ((placed pos).disk.conn.laws _) U).trans_eq same)
  exact m.map r (fun _ _ => (plane_laws p).nn _ _) short

theorem extend_plane (marks : MarkedBound) (inj : Function.Injective p) : Good (planar p) := by
  intro J _ k ex
  obtain ⟨o⟩ := ex
  by_cases many : 2 ≤ Fintype.card J
  · obtain ⟨T,_,e⟩ := planar_min (p ∘ k) many
    exact (plane_piece marks inj o (k := k) T).mono e.le
  have : Subsingleton J := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  exact (Works.flat _ (fun i j => by rw [Subsingleton.elim i j];exact (plane_laws p).refl _)).mono
    (Marked.S_nonneg (Z := part (planar p) k) (plane_laws p) o)

theorem plane_good (inj : Function.Injective p) : Good (planar p) :=
  extend_plane (@marked_good) inj

theorem plane_quadratic {I C : Type} [Fintype I] [Fintype C] {p : I → Plane}
    (inj : Function.Injective p) {c : I → C} (o : C) (sur : Function.Surjective c)
    (W : TreeList c) (w : IsMST c (planar p).dist W) {n : ℕ} (e : Fin n ≃ indices C)
    (sort : Antitone (W.val.wt (planar p).dist ∘ e)) :
    3 * (∑ i, W.val.wt (planar p).dist i)^2 + (Check.alt (W.val.wt (planar p).dist ∘ e))^2 ≤
      4 * (steiner (planar p) c)^2 :=
  quadratic (plane_good inj) (plane_laws p) o sur W w e sort

end GP.Chroma
end
