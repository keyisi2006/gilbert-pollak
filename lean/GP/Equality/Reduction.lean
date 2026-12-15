module

public import GP.Equality.Direct

/-!
# From equality in the plane to a single full tree
-/

@[expose] public section

/-! Transport of equality under slitting and retriangulation. The length
of each tree edge and the actual developed position of each selected
leaf are retained. Prices on the new disk are compared with the
original Euclidean price, independently of the number of copies. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Network
open scoped Classical

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {P : J → Plane}
    {D : Poly I} {p : I → Plane} {f : V → D.X} {c : V → J} {k : J → V}
    {T : Network (part (marked D p f) k)}

def optimum (P : J → Plane) := Fee.value (planar P).dist

structure Model (P : J → Plane) (p : I → Plane) (f : V → D.X) (c : V → J)
    (k : J → V) (T : Network (part (marked D p f) k)) : Prop where
  placed : D.Placed p
  one : Function.Injective f
  cover : ∀ i, ∃ a, f a = D.mark i
  sectioned : Function.LeftInverse c k
  many : 3 ≤ Fintype.card J
  coords : ∀ j, D.proj p (f (k j)) = P j
  short : ∀ i j, (planar P).dist (c i) (c j) ≤ (marked D p f).dist i j
  clean : CleanTree (marked D p f) k T
  value : T.length = optimum P

lemma squeeze (g : D.Placed p) (inj : Function.Injective f)
    (cov : ∀ i, ∃ a, f a = D.mark i) (s : Function.LeftInverse c k) (o : J)
    (short : ∀ i j, (planar P).dist (c i) (c j) ≤ (marked D p f).dist i j)
    (value : T.length = optimum P) :
    price c (marked D p f).dist = T.length ∧ T.length = (part (marked D p f) k).S := by
  let Z := marked D p f
  have law : Laws Z.d := g.disk.conn.laws p
  have nn (a b : V) : 0 ≤ Z.dist a b := law.nn _ _
  have low : optimum P ≤ price c Z.dist := by
    obtain ⟨W,w⟩ := GP.Chroma.realize s o nn
    rw [w.eval s o nn]
    have r := Fee.value_le o (d := (planar P).dist)
      (fun _ _ => (plane_laws P).nn _ _) W.property
    exact r.trans (Fee.mono (fun _ => (plane_laws P).nn _ _) (fun _ => short _ _))
  have mid := (positive_marked g inj cov J k ⟨o⟩).price_le (Z := Z) law s o
  have up := Marked.S_le (Z := part Z k) law T
  exact ⟨le_antisymm (mid.trans up) (value.le.trans low),le_antisymm
    ((value.le.trans low).trans mid) up⟩

namespace Model
variable {K B : Type} [Fintype K] [Fintype B] {H : Poly K} {q : K → Plane}
    {u : B → H.X} {m : J → B}

theorem transport (h : Model P p f c k T)
    (s : SeamMap D p H q) (one : Function.Injective u)
    (cover : ∀ i, ∃ a, u a = H.mark i) (r : B → V)
    (pull : ∀ i, f (r i) = s.down (u i)) (sec : r ∘ m = k)
    (y : T.V → H.X) (down : ∀ v, s.down (y v) = T.p v)
    (marks : ∀ j, y (T.m j) = u (m j))
    (len : ∀ e, H.intrinsic q (y (T.N.src e)) (y (T.N.dst e)) = T.N.wt T.dist e) :
    ∃ U : Network (part (marked H q u) m), Model P q u (c ∘ r) m U := by
  let Z := marked H q u
  let U : Network (part Z m) := ⟨T.V,T.E,T.N,T.conn,y,T.m,funext marks⟩
  have same : U.length = T.length := sum_congr rfl (fun e _ => len e)
  have v := same.trans h.value
  have a : Function.LeftInverse (c ∘ r) m := fun i => by
    change c ((r ∘ m) i) = i
    rw [sec,h.sectioned i]
  have low (i j : B) : (planar P).dist ((c ∘ r) i) ((c ∘ r) j) ≤ Z.dist i j := by
    refine (h.short _ _).trans ?_
    change D.intrinsic p (f (r i)) (f (r j)) ≤ H.intrinsic q (u i) (u j)
    rw [pull,pull]
    exact s.short _ _
  have pos : U.Positive := fun e => (h.clean.positive e).trans_eq (len e).symm
  have red : U.Reduced := by
    refine ⟨h.clean.red.inj,h.clean.red.tree,h.clean.red.stable,?_⟩
    intro x z e hx j
    exact (h.clean.red.separated x z e hx j).trans_le (by
      have t := s.short (y x) (y z)
      rw [down,down] at t
      exact t)
  have coords (j : J) : H.proj q (u (m j)) = P j := by
    rw [← s.point,← pull,show r (m j) = k j from congrFun sec j,h.coords]
  obtain ⟨o⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) h.many)
  have val := (squeeze s.new one cover a o low v).2
  refine ⟨U,s.new,one,cover,a,h.many,coords,low,
    ⟨red,val,pos,h.clean.leaves,?_,?_⟩,v⟩
  · intro w un i eq
    apply h.clean.unused w un (r i)
    change y w = u i at eq
    change T.p w = f (r i)
    rw [pull,← eq,down]
  intro e i bet
  have op : H.OpenSeg q (y (T.N.src e)) (y (T.N.dst e)) (u i) :=
    ⟨bet.total,bet.left,bet.right⟩
  have old := s.strictly (down _) (down _) (len e) op
  rw [← pull] at old
  exact h.clean.avoids e (r i) ⟨old.2.1,old.2.2,old.1⟩

end Model
end GP.Chroma.Equality
end

/-! Opening the interior marks, followed by a common Delaunay triangulation. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Network
open scoped Classical

variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V] {P : J → Plane}
    {D : Poly I} {p : I → Plane} {f : V → D.X} {c : V → J} {k : J → V}
    {T : Network (part (marked D p f) k)}

/-- A normalized planar instance. -/
def Exposed (P : J → Plane) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (D : Poly I) (p : I → Plane),
    D.Delaunay p ∧ ∃ (c : D.V → J) (k : J → D.V) (T : Network (space D p k)),
      Model P p D.mark c k T

lemma Model.last (h : Model P p f c k T) (done : ¬(D.extras f).Nonempty) : Exposed P := by
  obtain ⟨H,b,d⟩ := h.placed.adapt radial_flips
  obtain ⟨s⟩ := b.same
  choose v hv using h.cover
  have hit (i : V) : ∃ j : D.V, f i = D.mark j := by
    apply At.corner h.placed.disk
    by_contra n
    exact done ⟨_,mem_extras.mpr ⟨⟨i,rfl⟩,n⟩⟩
  choose l hl using hit
  let r : H.V → V := fun i => v ⟨i.val,b.labels.symm ▸ i.property⟩
  let m : J → H.V := fun j => ⟨(l (k j)).val,b.labels ▸ (l (k j)).property⟩
  have down (i) : f (r i) = s.map.down (H.mark i) := by
    unfold r
    rw [hv]
    exact (s.down_up _).symm.trans (congrArg _ (s.up_mark rfl))
  have marks (j) : s.up (T.p (T.m j)) = H.mark (m j) := by
    rw [show T.p (T.m j) = f (k j) from congrFun T.marks j,hl]
    exact s.up_mark rfl
  have sec : r ∘ m = k := by
    funext i
    exact h.one ((down (m i)).trans (by
      rw [← marks,s.down_up];exact congrFun T.marks i))
  obtain ⟨U,u⟩ := h.transport s.map H.mark_inj (fun i => ⟨i,rfl⟩) r down sec
    (s.up ∘ T.p) (fun _ => s.down_up _) marks (fun _ => s.dist _ _)
  exact ⟨_,inferInstance,_,_,d,_,_,_,u⟩

def OpenBelow (P : J → Plane) (n : ℕ) :=
  ∀ {K : Type} [Fintype K] {H : Poly K} {q : K → Plane}
    {B : Type} [Fintype B] {u : B → H.X} {a : B → J} {m : J → B}
    {U : Network (part (marked H q u) m)},
    Model P q u a m U → (H.extras u).card < n → Exposed P

lemma Model.step (h : Model P p f c k T) (more : (D.extras f).Nonempty)
    (ih : OpenBelow P (D.extras f).card) : Exposed P := by
  let A := paidTree h.placed h.cover h.many h.clean (Set.range f) (Set.Subset.refl _)
  have mark : A.marks = Set.range f := rfl
  obtain ⟨a,z,mz,vac⟩ := A.find_cut (Set.Subset.refl _) mark more
  obtain ⟨K,fi,H,q,⟨s⟩⟩ := h.placed.clear_cut vac.clear (mem_extras.mp mz).2
  obtain ⟨B,all,mem,lt⟩ := s.sites vac mark mz
  let u := (Subtype.val : B → H.X)
  have mx := A.cover (D.mark a) ⟨a.val,rfl⟩
  have my : z ∈ A.marks := (mem_extras.mp mz).1
  obtain ⟨y,hy,len⟩ := A.copy_tree s.toSeamMap (vac.protect mx my s.toSeamMap s.outside)
  have endpoint (j : J) : s.down (y (T.m j)) = f (k j) :=
    (hy _).trans (congrFun T.marks j)
  let m : J → B := fun j => ⟨y (T.m j),(mem _).mpr ⟨k j,(endpoint j).symm⟩⟩
  choose r hr using fun i : B => (mem _).mp i.property
  have eq : r ∘ m = k := by
    funext j
    exact h.one ((hr (m j)).trans (endpoint j))
  obtain ⟨U,w⟩ := h.transport (u := u) s.toSeamMap Subtype.val_injective
    (fun i => ⟨⟨_,all i⟩,rfl⟩) r hr eq y hy (fun _ => rfl) len
  exact ih w lt

theorem Model.expose (h : Model P p f c k T) : Exposed P := by
  suffices all : ∀ n, OpenBelow P n from all _ h (Nat.lt_succ_self _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n prev =>
    intro K _ H q B _ u a m U hu lt
    by_cases more : (H.extras u).Nonempty
    · exact hu.step more (prev _ lt)
    exact hu.last more

end GP.Chroma.Equality
end

/-! A planar full tree at equality yields an exposed colored disk. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Network Enclose
open scoped Classical

variable {I : Type} [Fintype I] {p : I → Plane}

set_option maxHeartbeats 600000 in
theorem enclose (inj : Function.Injective p) (many : 3 ≤ Fintype.card I)
    {T : Network (planar p)} (red : T.Reduced)
    (leaves : ∀ i : I, T.N.deg (T.m i) = 1) (value : T.length = optimum p) :
    Exposed p := by
  obtain ⟨o⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let t : T.V → Plane := T.p
  let R := ‖p‖ + ‖t‖ + 1
  have pos : 0 < R := by unfold R;positivity
  have small (i : I) : ‖p i‖ ≤ R :=
    (norm_le_pi_norm p i).trans (by unfold R;linarith [norm_nonneg t])
  have bound (v : T.V) : ‖t v‖ ≤ R :=
    (norm_le_pi_norm t v).trans (by unfold R;linarith [norm_nonneg p])
  obtain ⟨F,fix⟩ := Enclose.realize pos
  let u : I ⊕ box.V → box.X := Sum.elim (F ∘ p) box.mark
  let r : I ⊕ box.V → I := Sum.elim id (fun _ => o)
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
  have cross (i : I) (v : box.V) :
      euclid (p i) (p (o)) ≤ box.intrinsic (corners R) (F (p i)) (box.mark v) := by
    rw [metric pos,fix _ (small i),proj_mark]
    unfold euclid
    have l := norm_sub_le (p (o)) (p i)
    have h := norm_sub_norm_le (corners R v) (p i)
    linarith only [l,h,far R v.val,small i,small (o),pos]
  have short (i j : I ⊕ box.V) : (planar p).dist (r i) (r j) ≤ Z.dist i j := by
    rcases i with i|i <;> rcases j with j|j
    · change euclid (p i) (p j) ≤ box.intrinsic _ (F (p i)) (F (p j))
      rw [metric pos,fix _ (small i),fix _ (small j)]
    · exact cross i j
    · exact (euclid_laws.symm _ _).le.trans
        ((cross j i).trans_eq (((placed pos).disk.conn.laws _).symm _ _))
    exact (euclid_laws.refl _).le.trans (((placed pos).disk.conn.laws _).nn _ _)
  let l : I → I ⊕ box.V := Sum.inl
  let U : Network (part Z l) :=
    ⟨T.V,T.E,T.N,T.conn,F ∘ t,T.m,funext fun i => congrArg F (congrFun T.marks i)⟩
  have same : U.length = T.length := by
    apply sum_congr rfl
    intro e _
    change box.intrinsic _ (F (t (T.N.src e))) (F (t (T.N.dst e))) = euclid _ _
    rw [metric pos,fix _ (bound _),fix _ (bound _)]

  have cover (i : box.V) : ∃ a, u a = box.mark i := ⟨.inr i,rfl⟩
  have sec : Function.LeftInverse r l := fun _ => rfl
  have val := same.trans value
  have best := (squeeze (placed pos) unique cover sec o short val).2
  have law : Laws (part Z l).d := (placed pos).disk.conn.laws _
  have op := optimal_of_value (T := U) law best
  have rd : U.Reduced := by
    refine ⟨red.inj,red.tree,red.stable,?_⟩
    intro x y e h m
    change 0 < box.intrinsic _ (F (t x)) (F (t y))
    rw [metric pos,fix _ (bound _),fix _ (bound _)]
    exact red.separated x y e h m
  have hp : U.Positive := rd.positive (fun i j ne => by
    change 0 < box.intrinsic _ (F (p i)) (F (p j))
    rw [metric pos,fix _ (small _),fix _ (small _)]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne.symm))) law
  have gap (v : T.V) (b : box.V) : 2*R < box.intrinsic (corners R) (F (t v)) (box.mark b) := by
    rw [metric pos,fix _ (bound _),proj_mark]
    unfold euclid
    linarith only [norm_sub_norm_le (corners R b) (t v),far R b.val,bound v,pos]
  have clean : CleanTree Z l U := by
    refine ⟨rd,best,hp,leaves,?_,?_⟩
    · intro v m i e
      cases i with
      | inl j =>
        exact m ⟨j,op.injective hp (U.m o) ((congrFun U.marks j).trans e.symm)⟩
      | inr b =>
        have g := gap v b
        change F (t v) = box.mark b at e
        rw [e,((placed pos).disk.conn.laws _).refl] at g
        linarith
    intro e i x
    cases i with
    | inl j => exact x.no_vertex op hp (U.m j) (congrFun U.marks j)
    | inr b =>
      have left := gap (T.N.src e) b
      have right := x.right
      have total := x.total
      have upper : U.N.wt U.dist e ≤ 2*R := by
        change box.intrinsic _ (F (t (T.N.src e))) (F (t (T.N.dst e))) ≤ 2*R
        rw [metric pos,fix _ (bound _),fix _ (bound _)]
        exact (norm_sub_le _ _).trans (by linarith only [bound (T.N.src e),bound (T.N.dst e)])
      have a : 2*R < (part Z l).d (U.p (U.N.src e)) (Z.point (.inr b)) := left
      linarith only [a,right,total,upper]
  have m : Model p (corners R) u r l U :=
    ⟨placed pos,unique,cover,sec,many,fun i => fix _ (small i),short,clean,val⟩
  exact m.expose

end GP.Chroma.Equality
end

/-! Euclidean consequences of the colored equality argument. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical
variable {J : Type} [Fintype J] {P : J → Plane} {d : ℝ}

/-- The original regular points form a connected set of sites of one
triangular lattice. Connectivity is by steps of precisely one lattice unit. -/
structure Grid (P : J → Plane) (d : ℝ) : Prop where
  pos : 0 < d
  coords : ∃ w b : ℂ, normSq w = d^2 ∧ ∀ j, Lattice ((xy (P j) - b) / w)
  connected : ∃ W : Span J, ∀ e, W.val.wt (planar P).dist e ≤ d

lemma Exposed.grid (h : Exposed P) : ∃ d, Grid P d := by
  obtain ⟨I,fi,D,p,del,c,k,T,m⟩ := h
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) m.many)
  have g : Best T := ⟨m.placed,m.clean,m.many⟩
  have eq := (squeeze m.placed m.one m.cover m.sectioned o m.short m.value).1
  obtain ⟨L,_,disk,leaf,d,hd,reg,_,W,_,wt⟩ := equilateral_core m.sectioned g del
    (eq.trans m.clean.min_length) o
  obtain ⟨w,b,n,lp⟩ := Lattice.positions disk reg hd
  refine ⟨d,hd,⟨w,b,n,?_⟩,⟨W.val.mapV c,W.property⟩,?_⟩
  · intro j
    have a := m.coords j
    rw [proj_mark] at a
    rw [← a]
    exact lp ⟨_,leaf j⟩
  intro e
  exact (m.short (W.val.src e) (W.val.dst e)).trans_eq (wt e).2

lemma Grid.apart (g : Grid P d) (inj : Function.Injective P)
    {i j : J} (ne : i ≠ j) : d ≤ (planar P).dist i j := by
  obtain ⟨w,b,n,lp⟩ := g.coords
  obtain ⟨m,s⟩ := ((lp j).sub (lp i)).norm_int
  rw [← sub_div,sub_sub_sub_cancel_right,← map_sub,normSq_div,xy_sq,n] at s
  have a := norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne.symm))
  have b := g.pos
  have pm : (0:ℝ) < m := (div_pos (pow_pos a 2) (pow_pos b 2)).trans_eq s
  have u : (1:ℝ) ≤ m := by
    have e : 0 < m := by exact_mod_cast pm
    exact_mod_cast (show (1:ℤ) ≤ m by omega)
  have v := (le_div_iff₀ (pow_pos b 2)).mp (u.trans_eq s.symm)
  change d ≤ ‖P j - P i‖
  nlinarith only [v,a,b]

lemma Grid.mst (g : Grid P d) (inj : Function.Injective P) (o : J)
    {E : Type} [Fintype E] {N : Net J E} (m : N.Minimum (planar P).dist)
    (t : N.IsTree) (i : E) : N.wt (planar P).dist i = d := by
  obtain ⟨W,hw⟩ := g.connected
  have z := fewest_over m t W.property o d
  have no : over (W.val.wt (planar P).dist) d = 0 :=
    sum_eq_zero (fun i _ => ite_eq_right (not_lt_of_ge (hw i)))
  rw [no] at z
  refine le_antisymm (le_of_not_gt ?_) (g.apart inj (t.no_loop i))
  intro bad
  have h : 1 ≤ over (N.wt (planar P).dist) d := by
    have r := single_le_sum (f := fun i => if d < N.wt (planar P).dist i then (1:ℕ) else 0)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    rwa [ite_eq_left bad] at r
  omega

lemma Grid.formula (g : Grid P d) (inj : Function.Injective P) (o : J) :
    optimum P = Fee.cost (↑(Fintype.card J-1)*d) (↑((Fintype.card J-1)%2)*d) := by
  have nn : ∀ i j, 0 ≤ (planar P).dist i j := fun _ _ => (plane_laws P).nn _ _
  obtain ⟨W,w,r⟩ := Fee.span_min o nn
  have t : W.val.IsTree := ⟨W.property,by
    rw [Fintype.card_fin];have := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨o⟩);omega⟩
  have a := g.mst inj o w t
  refine r.symm.trans ?_
  rw [Fee.charge,Layers.alt_eq,Layers.charge]
  simp only [a,sum_const,card_univ,nsmul_eq_mul,← sum_mul,Layers.weight_total,
    Fintype.card_fin,Layers.price]

theorem full_grid (inj : Function.Injective P) (many : 3 ≤ Fintype.card J)
    {T : Network (planar P)} (red : T.Reduced)
    (leaves : ∀ i : J, T.N.deg (T.m i) = 1) (value : T.length = optimum P) :
    ∃ d, Grid P d := (enclose inj many red leaves value).grid

end GP.Chroma.Equality
end

/-! Equality is inherited by both parts of a split at a terminal. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Spectrum Network
open scoped Classical

variable {J E B : Type} [Fintype J] [Fintype E] [Fintype B] {P : J → Plane}

lemma lower (inj : Function.Injective P) (o : J) : optimum P ≤ (planar P).S := by
  have w := positive_plane inj J id ⟨o⟩ (fun _ _ => False) (fun _ _ a => a)
  obtain ⟨E,_,N,conn,v⟩ := w
  have k : N.Connected := fun f h => conn f (fun _ _ a => a.elim) h
  exact (Fee.value_le o (d := (planar P).dist) (fun _ _ => (plane_laws P).nn _ _) k).trans v

lemma spanTree (o : J) (W : Span J) : W.val.IsTree := by
  have n := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨o⟩)
  exact ⟨W.property,by rw [Fintype.card_fin];omega⟩

lemma weights_pos (inj : Function.Injective P) {N : Net J E} (t : N.IsTree) (e : E) :
    0 < N.wt (planar P).dist e :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne (t.no_loop e).symm))

/-- A minimum-length list cannot have the same corrected cost but a
smaller total length. Thus the correction is also preserved. -/
theorem same_statistics {x : E → ℝ} {y : B → ℝ}
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (tails : ∀ t : ℝ, 0 ≤ t → over x t ≤ over y t)
    (eq : Fee.charge x = Fee.charge y) :
    (∑ i, x i) = ∑ i, y i ∧ sortedAlt x = sortedAlt y := by
  have m := Layers.total_le nx ny tails
  have w := mul_nonneg (sub_nonneg.mpr (Layers.plus_le nx ny tails))
    (add_nonneg (alt_nn ny) (alt_nn nx))
  have b := mul_nonneg (sub_nonneg.mpr m)
    (add_nonneg (sub_nonneg.mpr (alt_bound ny)) (sub_nonneg.mpr (alt_bound nx)))
  have s := Fee.sq_cost (∑ i, x i) (sortedAlt x)
  unfold Fee.charge at eq
  rw [eq] at s
  have t := Fee.sq_cost (∑ i, y i) (sortedAlt y)
  have r : (∑ i, x i) = ∑ i, y i := by
    apply m.eq_or_lt.resolve_right
    intro lt
    have ns : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => nx i)
    have u := mul_pos (sub_pos.mpr lt) (add_pos_of_pos_of_nonneg (ns.trans_lt lt) ns)
    linarith only [w,b,u,s,t]
  rw [r] at s
  exact ⟨r,(sq_eq_sq₀ (alt_nn nx) (alt_nn ny)).mp (by linarith only [s,t])⟩

abbrev partP (T : Network (planar P)) (f : T.V → T.V) := fun i : T.tags f => P i.val

variable {T : Network (planar P)} {r : J}

lemma combined (b : T.N.Branch (T.m r))
    (L : Span (T.tags b.l)) (R : Span (T.tags b.r)) :
    ∃ N : Net J (indices (T.tags b.l) ⊕ indices (T.tags b.r)), N.Connected ∧
      N.wt (planar P).dist = Sum.elim (L.val.wt (planar (partP T b.l)).dist)
        (R.val.wt (planar (partP T b.r)).dist) := by
  let M := (L.val.mapV (Subtype.val : T.tags b.l → J)).both
    (R.val.mapV (Subtype.val : T.tags b.r → J))
  refine ⟨M,?_,by funext i;cases i <;> rfl⟩
  intro f h
  have u (x : J) : f x = f r := by
    rcases b.cover (T.m x) with l|l
    · exact L.property (fun i => f i.val) (fun e => h (.inl e)) ⟨x,l⟩ ⟨r,b.left⟩
    exact R.property (fun i => f i.val) (fun e => h (.inr e)) ⟨x,l⟩ ⟨r,b.right⟩
  exact fun x y => (u x).trans (u y).symm

def Parity (P : J → Plane) : Prop :=
  ∀ W : Span J, W.val.Minimum (planar P).dist →
    0 < sortedAlt (W.val.wt (planar P).dist) → Fintype.card (indices J) % 2 = 1

def Before (n : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] (p : I → Plane), Function.Injective p → Nonempty I →
    Fintype.card I < n → (planar p).S = optimum p → Parity p

set_option maxHeartbeats 700000 in
theorem branch_zero (inj : Function.Injective P) (val : T.length = optimum P)
    (red : T.Reduced) (b : T.N.Branch (T.m r)) (ih : Before (Fintype.card J))
    {W : Net J E} (tree : W.IsTree) (mst : W.Minimum (planar P).dist) :
    sortedAlt (W.wt (planar P).dist) = 0 := by
  have laws := plane_laws P
  have pos : T.Positive := red.positive (fun _ _ ne =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne.symm))) laws
  have opt : T.Optimal := optimal_of_value laws
    (le_antisymm (val.le.trans (lower inj r)) (Marked.S_le laws T))
  obtain ⟨lt,rt⟩ := opt.sides laws pos b
  let p := partP T b.l
  let q := partP T b.r
  let i : T.tags b.l := ⟨r,b.left⟩
  let j : T.tags b.r := ⟨r,b.right⟩
  have pi : Function.Injective p := inj.comp Subtype.val_injective
  have qi : Function.Injective q := inj.comp Subtype.val_injective
  have nn (a b : T.tags b.l) : 0 ≤ (planar p).dist a b := laws.nn _ _
  have mm (a b : T.tags b.r) : 0 ≤ (planar q).dist a b := laws.nn _ _
  obtain ⟨L,l,le⟩ := Fee.span_min i nn
  obtain ⟨R,z,re⟩ := Fee.span_min j mm
  let x := L.val.wt (planar p).dist
  let y := R.val.wt (planar q).dist
  have xp : ∀ e, 0 < x e := weights_pos pi (spanTree i L)
  have yp : ∀ e, 0 < y e := weights_pos qi (spanTree j R)
  have x0 (e) := (xp e).le
  have y0 (e) := (yp e).le
  have ex : Fee.charge x = optimum p := le
  have ey : Fee.charge y = optimum q := re
  obtain ⟨N,cn,we⟩ := combined b L R
  have all : optimum P ≤ Fee.charge (Sum.elim x y) :=
    (Fee.value_le r (d := (planar P).dist) (fun _ _ => laws.nn _ _) cn).trans_eq
      (congrArg Fee.charge we)
  have total : (T.moved b.l).length + (T.moved b.r).length = T.length := b.sum (laws.pull T.p)
  have ll : (planar p).S ≤ (T.moved b.l).length := Marked.S_le (Z := T.group b.l) laws _
  have rr : (planar q).S ≤ (T.moved b.r).length := Marked.S_le (Z := T.group b.r) laws _
  have c := Fee.subadd x y x0 y0
  have xl := lower pi i
  have yl := lower qi j
  have sum := (total.trans val)
  have ax := (ex.le.trans xl).trans ll
  have ay := (ey.le.trans yl).trans rr
  have back := (add_le_add ax ay).trans_eq sum
  have same := le_antisymm c (back.trans all)
  have fee := le_antisymm all (c.trans back)
  have xx : Fee.charge x = (T.moved b.l).length := by
    linarith only [same,fee,sum,ax,ay]
  have yy : Fee.charge y = (T.moved b.r).length := by
    linarith only [same,fee,sum,ax,ay]
  have ihx := ih p pi ⟨i⟩ lt (le_antisymm (ll.trans_eq (xx.symm.trans ex)) xl)
  have ihy := ih q qi ⟨j⟩ rt (le_antisymm (rr.trans_eq (yy.symm.trans ey)) yl)
  have px : 0 < (T.moved b.l).length := Net.movedCost_pos (laws.pull T.p) pos b.keepL
  have py : 0 < (T.moved b.r).length := Net.movedCost_pos (laws.pull T.p) pos b.keepR
  have sx := (px.trans_eq xx.symm).trans_le (Fee.le_sum x0)
  have sy := (py.trans_eq yy.symm).trans_le (Fee.le_sum y0)
  have a := (split_zero xp yp sx sy (ihx L l) (ihy R z) same).2.2
  have low : Fee.charge (W.wt (planar P).dist) = optimum P :=
    (Fee.value_eq r (fun _ _ => laws.nn _ _) mst tree).symm
  have tail (u) (_ : 0 ≤ u) : over (W.wt (planar P).dist) u ≤ over (Sum.elim x y) u :=
    (fewest_over mst tree cn r u).trans_eq (congrArg (fun f => over f u) we)
  exact (same_statistics (fun _ => laws.nn _ _) (by rintro (e|e);exact x0 e;exact y0 e)
    tail (low.trans fee)).2.trans a

end GP.Chroma.Equality
end

/-! If the alternating correction is positive, equality forces an even
number of terminals, full minima and a single connected triangular grid. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Spectrum Network
open scoped Classical

variable {J E : Type} [Fintype J] [Fintype E] {P : J → Plane}

lemma full_at (inj : Function.Injective P) (size : 2 ≤ Fintype.card J)
    {T : Network (planar P)} (red : T.Reduced) (val : T.length = optimum P)
    (ih : Before (Fintype.card J)) {W : Net J E}
    (tree : W.IsTree) (mst : W.Minimum (planar P).dist)
    (positive : 0 < sortedAlt (W.wt (planar P).dist)) :
    ∀ i : J, T.N.deg (T.m i) = 1 := by
  intro i
  obtain ⟨j,ne⟩ := Fintype.exists_ne_of_one_lt_card size i
  have one := T.conn.deg_pos (red.inj.ne ne)
  by_contra h
  obtain ⟨b⟩ := red.tree.branch (show 2 ≤ T.N.deg (T.m i) by omega)
  exact positive.ne' (branch_zero inj val red b ih tree mst)

lemma constant_alt {x : E → ℝ} {d : ℝ} (h : ∀ i, x i = d) :
    sortedAlt x = (Fintype.card E % 2 : ℕ) * d := by
  rw [Layers.alt_eq,Layers.charge]
  simp only [h,← sum_mul,Layers.weight_total,Layers.price]

theorem parity_before (n : ℕ) : Before n := by
  induction n using Nat.strongRecOn with
  | ind n recIH =>
    intro I fi p inj ex smaller eq W mst pos
    obtain ⟨o⟩ := ex
    have many : 3 ≤ Fintype.card I ∨ Fintype.card I = 2 ∨ Fintype.card I ≤ 1 := by omega
    rcases many with m|m|m
    · obtain ⟨T,red,best⟩ := planar_min p (by omega)
      have t := spanTree o W
      have leaves := full_at inj (by omega) red (best.trans eq) (recIH _ smaller) t mst pos
      obtain ⟨d,g⟩ := full_grid inj m red leaves (best.trans eq)
      rw [constant_alt (g.mst inj o mst t)] at pos
      by_contra no
      have z : Fintype.card (indices I) % 2 = 0 := by omega
      change 0 < ((Fintype.card (indices I) % 2 : ℕ) : ℝ) * d at pos
      rw [z,Nat.cast_zero,zero_mul] at pos
      exact pos.false
    · simp [indices,m]
    have empty : IsEmpty (indices I) := by
      rw [indices,Nat.sub_eq_zero_of_le m]
      infer_instance
    have z : ∀ e, W.val.wt (planar p).dist e = (0:ℝ) :=
      fun e => isEmptyElim (e : indices I)
    rw [constant_alt z,mul_zero] at pos
    exact pos.false.elim

theorem positive_case (inj : Function.Injective P) (many : 3 ≤ Fintype.card J)
    (eq : (planar P).S = optimum P) {W : Net J E}
    (tree : W.IsTree) (mst : W.Minimum (planar P).dist)
    (positive : 0 < sortedAlt (W.wt (planar P).dist)) :
    Even (Fintype.card J) ∧ (∃ d, Grid P d ∧ sortedAlt (W.wt (planar P).dist) = d) ∧
      ∀ T : Network (planar P), T.Reduced → T.length = (planar P).S →
        ∀ i : J, T.N.deg (T.m i) = 1 := by
  have full (T : Network (planar P)) (red : T.Reduced) (best : T.length = (planar P).S) :=
    full_at inj (by omega) red (best.trans eq) (parity_before _) tree mst positive
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨T,red,best⟩ := planar_min P (by omega)
  obtain ⟨d,g⟩ := full_grid inj many red (full T red best) (best.trans eq)
  have a := constant_alt (g.mst inj o mst tree)
  have odd : Fintype.card E % 2 = 1 := by
    by_contra bad
    have z : Fintype.card E % 2 = 0 := by omega
    rw [a,z,Nat.cast_zero,zero_mul] at positive
    exact positive.false
  have cnt := tree.count
  rw [odd,Nat.cast_one,one_mul] at a
  exact ⟨⟨Fintype.card J / 2,by omega⟩,⟨d,g,a⟩,full⟩

end GP.Chroma.Equality
end

/-! Statements in terms of the finite subsets and simple graphs of Problem.lean. -/

noncomputable section
namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality SimpleGraph
open scoped Classical

variable {P : Finset Point} {G : SimpleGraph P} {k : ℕ} {f : Fin k ≃ G.edgeFinset}

/-- The consequences of equality if the alternating sum is positive. -/
theorem positive_equality (many : 3 ≤ P.card)
    (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    (order : Antitone (side G ∘ f))
    (eq : 4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2)
    (nonzero : 0 < alt (side G ∘ f)) :
    Even P.card ∧ Grid (Subtype.val : P → Point) (alt (side G ∘ f)) ∧
      (∀ i, side G i = alt (side G ∘ f)) ∧
      ∀ T : Network (sites P), T.Reduced → T.length = S P →
        ∀ i : P, T.N.deg (T.m i) = 1 := by
  let p := (Subtype.val : P → Point)
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨r⟩ := hp.to_subtype
  obtain ⟨T,c,t⟩ := graph_edges tree.connected p
  have w : T.wt (sites P).dist = side G := funext t
  have b : T.cost (sites P).dist = (sites P).M := by
    rw [← mstLength_eq hp,← minimizes,Check.length,← sum_coe_sort G.edgeFinset _]
    exact sum_congr rfl (fun i _ => t i)
  have tr : T.IsTree := ⟨c,by
    rw [Fintype.card_coe G.edgeFinset];have u := tree.card_edgeFinset;omega⟩
  have mn : T.Minimum (sites P).dist := ⟨c,fun _ _ _ conn =>
    b.le.trans (Marked.M_le (Z := sites P) (plane_laws p) r conn)⟩
  have nn (i j : P) : 0 ≤ (sites P).dist i j := (plane_laws p).nn _ _
  have a : sortedAlt (T.wt (sites P).dist) = alt (side G ∘ f) := by
    rw [w]
    exact alt_sorted (side G) f (fun i => (nn (T.src i) (T.dst i)).trans_eq (congrFun w i)) order
  have opt : (sites P).S = optimum p := by
    have r0 : optimum p = Fee.charge (T.wt (sites P).dist) := Fee.value_eq r nn mn tr
    have e : (∑ i, T.wt (sites P).dist i) = M P := b.trans (mstLength_eq hp).symm
    rw [← steinerLength_eq hp,r0,Fee.charge,e,a]
    have h := Fee.sq_cost (M P) (alt (side G ∘ f))
    exact (sq_eq_sq₀ (positive (P := P) (by omega)).1.le (Fee.pos _ _)).mp (by
      linarith only [h,eq])
  have n : 3 ≤ Fintype.card P := by simpa only [Fintype.card_coe] using many
  obtain ⟨even,⟨d,grid,ad⟩,full⟩ := positive_case (P := p) Subtype.val_injective n opt
    tr mn (nonzero.trans_eq a.symm)
  have e : alt (side G ∘ f) = d := a.symm.trans ad
  refine ⟨by simpa only [Fintype.card_coe] using even,e.symm ▸ grid,?_,?_⟩
  · intro i
    exact (congrFun w i).symm.trans ((grid.mst Subtype.val_injective r mn tr i).trans e.symm)
  exact fun U h v => full U h (v.trans (steinerLength_eq hp))

/-- For odd cardinality the refined equality reduces exactly to the
ordinary equality, with the alternating sum forced to vanish. -/
theorem odd_equality (many : 3 ≤ P.card) (odd : Odd P.card)
    (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    (order : Antitone (side G ∘ f)) :
    4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2 ↔
      S P = Real.sqrt 3 / 2 * M P := by
  have le := positive_quadratic P (by omega) G tree minimizes k f order
  have b := h_sq
  have p := positive (P := P) (by omega)
  change _ ↔ S P = GP.h * M P
  constructor
  · intro eq
    have a : 0 ≤ alt (side G ∘ f) := by
      have x (i : Fin k) : 0 ≤ (side G ∘ f) i := by
        change 0 ≤ edgeLength _ (f i).val
        generalize (f i).val = u
        induction u using Sym2.ind with
        | _ x y => exact dist_nonneg (x := x.val) (y := y.val)
      simpa using alt_lower order x
    have z : alt (side G ∘ f) = 0 := by
      by_contra bad
      have u := (positive_equality many tree minimizes order eq (a.lt_of_ne (Ne.symm bad))).1
      exact (Nat.not_even_iff_odd.mpr odd) u
    apply (sq_eq_sq₀ p.1.le (mul_nonneg h_pos.le p.2.le)).mp
    rw [z] at eq
    rw [mul_pow,b]
    linarith only [eq]
  intro q
  rw [q,mul_pow,b] at le ⊢
  nlinarith only [le,sq_nonneg (alt (side G ∘ f))]

end Check
end

noncomputable section
namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality SimpleGraph
open scoped Classical

/-- The geometric input for classification, without any quantization of branches. -/
theorem even_exposed {P : Finset Point} (many : 4 ≤ P.card) (even : Even P.card)
    {G : SimpleGraph P} (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    {k : ℕ} {f : Fin k ≃ G.edgeFinset} (order : Antitone (side G ∘ f))
    (eq : 4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2) :
    let d := alt (side G ∘ f)
    0 < d ∧ Grid (Subtype.val : P → Point) d ∧ (∀ i, side G i = d) ∧
    Exposed (Subtype.val : P → Point) ∧ S P = optimum (Subtype.val : P → Point) ∧
    ∀ T : Network (sites P), T.Reduced → T.length = S P →
      ∀ i : P, T.N.deg (T.m i) = 1 := by
  let p := (Subtype.val : P → Point)
  have n : 3 ≤ Fintype.card P := by rw [Fintype.card_coe];omega
  have odd : (Fintype.card P - 1)%2 = 1 := by
    obtain ⟨m,h⟩ := even
    rw [Fintype.card_coe];omega
  have count : k = Fintype.card P - 1 := by
    have a := Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_coe] at a
    have h := tree.card_edgeFinset
    omega
  have pos (i : G.edgeFinset) : 0 < side G i := by
    obtain ⟨i,m⟩ := i
    induction i using Sym2.ind with
    | _ x y =>
      have ne := ((G.mem_edgeSet).mp (mem_edgeFinset.mp m)).ne
      exact dist_pos.mpr (Subtype.val_injective.ne ne)
  have nz : 0 < alt (side G ∘ f) := by
    obtain ⟨i,_,a⟩ := exists_min_image univ (side G ∘ f)
      (show (univ : Finset (Fin k)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
    have le := alt_lower order (fun j => a j (mem_univ _))
    rw [show k%2 = 1 by omega,Nat.cast_one,one_mul] at le
    exact (pos (f i)).trans_le le
  obtain ⟨_,grid,constant,full⟩ := positive_equality (by omega) tree minimizes order eq nz
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨T,red,val⟩ := planar_min p (by omega)
  have same : T.length = S P := val.trans (steinerLength_eq hp).symm
  have all := full T red same
  obtain ⟨o⟩ := hp.to_subtype
  let d := alt (side G ∘ f)
  have fm : M P = ((Fintype.card P - 1 : ℕ) : ℝ) * d := by
    rw [← minimizes,length,← sum_coe_sort G.edgeFinset _]
    change (∑ i : G.edgeFinset, side G i) = _
    have c : Fintype.card G.edgeFinset = Fintype.card P - 1 := by
      rw [← Fintype.card_congr f,Fintype.card_fin,count]
    simp only [constant,sum_const,card_univ,nsmul_eq_mul,c]
    rfl
  have fee : S P = optimum p := by
    rw [grid.formula (P := p) Subtype.val_injective o,odd,Nat.cast_one,one_mul]
    change S P = Fee.cost (_ * d) d
    rw [← fm]
    apply (sq_eq_sq₀ (positive (P := P) (by omega)).1.le (Fee.pos _ _)).mp
    linarith only [Fee.sq_cost (M P) (alt (side G ∘ f)),eq]
  exact ⟨nz,grid,constant,enclose Subtype.val_injective n red all (same.trans fee),fee,full⟩

end Check
end
