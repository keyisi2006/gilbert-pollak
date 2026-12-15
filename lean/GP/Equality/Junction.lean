module

public import GP.Equality.Lattice

/-!
# Coordinates at a junction and bounds on branch masses
-/

@[expose] public section

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

abbrev Axis := ℂ →ₗ[ℝ] ℝ

def ay : Axis where
  toFun := Y
  map_add' x y := by rw [Y,add_im,add_div];rfl
  map_smul' r x := by simp only [Y,real_smul,mul_im,ofReal_re,ofReal_im,RingHom.id_apply,smul_eq_mul]; ring

def ax : Axis where
  toFun := X
  map_add' x y := by
    have e : Y (x+y)=Y x+Y y := map_add ay _ _
    unfold X;rw [e,add_re];ring
  map_smul' r x := by
    have e : Y (r • x)=r*Y x := map_smul ay _ _
    unfold X;rw [e];simp only [real_smul,mul_re,ofReal_re,ofReal_im,RingHom.id_apply,
      smul_eq_mul];ring

def az : Axis := -ax-ay

inductive Chart : Axis → Axis → Axis → Prop
  | base : Chart ax ay az
  | turn {f g h} : Chart f g h → Chart g h f
  | flip {f g h} : Chart f g h → Chart f h g
  | rev {f g h} : Chart f g h → Chart (-f) (-g) (-h)

variable {f g r : Axis} {x u v z : ℂ} {n : ℕ}

lemma Chart.total (h : Chart f g r) (x : ℂ) : f x + g x + r x = 0 := by
  induction h with
  | base => exact coord x
  | turn _ ih => linarith
  | flip _ ih => linarith
  | rev _ ih => simp only [LinearMap.neg_apply];linarith

lemma Chart.sq (h : Chart f g r) (x : ℂ) :
    4*normSq x = 3*(f x)^2 + (g x-r x)^2 := by
  induction h with
  | base => exact (forms x).1
  | @turn a b c k ih =>
    rw [ih]
    linear_combination 2 * (a x-b x) * k.total x
  | flip _ ih => rw [ih];ring
  | rev _ ih => simp only [LinearMap.neg_apply];rw [ih];ring

lemma Chart.ext (h : Chart f g r) (a : f u=f v) (d : g u=g v) (e : r u=r v) : u=v := by
  have k := h.sq (u-v)
  rw [map_sub f,map_sub g,map_sub r,a,d,e] at k
  exact sub_eq_zero.mp (normSq_eq_zero.mp (by simp only [sub_self] at k;linarith))

def IntVal (x : ℝ) := ∃ m : ℤ, x=m
lemma IntVal.neg {y : ℝ} (p : IntVal y) : IntVal (-y) := by
  obtain ⟨m,h⟩ := p
  exact ⟨-m,by rw [h,Int.cast_neg]⟩
lemma Chart.whole (h : Chart f g r) (l : Lattice x) :
    IntVal (f x) ∧ IntVal (g x) ∧ IntVal (r x) := by
  induction h with
  | base =>
    obtain ⟨a,b,s,t,m⟩ := int_coord l
    exact ⟨⟨a,s⟩,⟨b,t⟩,-a-b,by push_cast;exact m⟩
  | turn _ ih => exact ⟨ih.2.1,ih.2.2,ih.1⟩
  | flip _ ih => exact ⟨ih.1,ih.2.2,ih.2.1⟩
  | rev _ ih => exact ⟨ih.1.neg,ih.2.1.neg,ih.2.2.neg⟩

lemma Chart.onto (h : Chart f g r) {a b c : ℝ} (s : a+b+c=0) :
    ∃ x : ℂ, f x=a ∧ g x=b ∧ r x=c := by
  induction h generalizing a b c with
  | base =>
    let t : ℂ := ⟨a+b/2,b*GP.h⟩
    have k : Y t=b := mul_div_cancel_right₀ _ h_pos.ne'
    have m : X t=a := by rw [X,k];change a+b/2-b/2=a;ring
    exact ⟨t,m,k,show Z t=c by unfold Z;linarith⟩
  | turn _ ih =>
    obtain ⟨x,p,q,t⟩ := ih (a:=c) (b:=a) (c:=b) (by linarith)
    exact ⟨x,q,t,p⟩
  | flip _ ih =>
    obtain ⟨x,p,q,t⟩ := ih (a:=a) (b:=c) (c:=b) (by linarith)
    exact ⟨x,p,t,q⟩
  | rev _ ih =>
    obtain ⟨x,p,q,t⟩ := ih (a:= -a) (b:= -b) (c:= -c) (by linarith)
    exact ⟨x,by simp [p,q,t]⟩

def Along (n : ℕ) (u : ℂ) (f g r : Axis) :=
  Chart f g r ∧ f u=n ∧ 2*g u=1-(n:ℝ) ∧ 2*r u= -1-(n:ℝ)

lemma build (h : Chart f g r) (a : f u=n) (k : |g u-r u|=1) :
    ∃ f g r, Along n u f g r := by
  have := h.total u
  rcases le_total (r u) (g u) with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at k
    exact ⟨f,g,r,h,a,by linarith,by linarith⟩
  rw [abs_of_nonpos (sub_nonpos.mpr l)] at k
  exact ⟨f,r,g,h.flip,a,by linarith,by linarith⟩

lemma build' (h : Chart f g r) (a : |f u|=n) (k : |g u-r u|=1) :
    ∃ f g r, Along n u f g r := by
  rcases le_total 0 (f u) with l|l
  · exact build h ((abs_of_nonneg l).symm.trans a) k
  apply build (u:=u) h.rev ((abs_of_nonpos l).symm.trans a)
  simp only [LinearMap.neg_apply]
  rw [show -g u- -r u= -(g u-r u) by ring,abs_neg,k]

lemma chart_exists (a : Aligned u n) : ∃ f g r, Along n u f g r := by
  rcases a with ⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · exact build' (u:=u) Chart.base p q
  · exact build' (u:=u) Chart.base.turn p q
  exact build' (u:=u) Chart.base.turn.turn p q

end GP.Chroma.Equality.Hex
end

/-! Apply the same hexagonal length estimate to the complement of a branch.
Both parities need only the half-open interval [0,1). -/

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Complex Poly
open scoped Classical ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {b w : ℂ}

variable {v : A.V} {i : A.E} {S : Finset A.E}

lemma far {x : A.V} (t : A.N.Touch v i) (m : A.N.Touch x i) (ne : v≠x) : A.N.other v i=x := by
  unfold Net.other
  unfold Net.Touch at t m
  split <;> grind

lemma xy_inj : Function.Injective xy := by
  intro x y e
  have h := xy_sq (x-y)
  rw [map_sub,e,sub_self,map_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))

lemma other_end (a : Best A) (t : A.N.Touch v i) :
    ∃ x, v≠x ∧ A.N.Touch x i := by
  have m := a.red.tree.no_loop i
  rcases t with p|p
  · exact ⟨_,p ▸ m,Or.inr rfl⟩
  exact ⟨_,p ▸ m.symm,Or.inl rfl⟩

set_option maxHeartbeats 650000 in
/-- Collapse the chosen branch at v. The remaining terminal labels
still require one unit of increase per terminal other than the root. -/
lemma outside (g : Best A)
    (inj : Function.Injective (fun i => (xy (p (k i))-b)/w))
    (sites : ∀ j, Lattice ((xy (p (k j)) - b)/w))
    (cap : ∀ e, radius (axis A w e) ≤ ((Fintype.card J - 1 : ℕ):ℝ))
    (s : BranchAt A v i S) : 0 ≤ mass A S := by
  let n := ((Fintype.card J - 1 : ℕ):ℝ)
  let B := univ.filter (fun j : J => ¬beyond A S (A.m j))
  let P (j : B) := (xy (p (k j.val))-b)/w
  let y := fun x => if beyond A S x then point A b w v else point A b w x
  let f (x : A.V) (j : B) := label (y x) (P j)
  let l (e : A.E) := len A e / A.length * n
  have nonneg (e) : 0 ≤ l e :=
    mul_nonneg (div_pos (g.positive e) (length_pos g)).le (Nat.cast_nonneg _)
  have inj' : Function.Injective P := inj.comp Subtype.val_injective
  have sites' (j : B) : Lattice (P j) := sites _
  have same (a j : B) : f (A.m a.val) j = if a=j then 1 else 0 := by
    have t := label_eq (sites' a) (sites' j)
    simp only [inj'.eq_iff] at t
    unfold f y
    rw [ite_eq_right (mem_filter.mp a.property).2,point,drawn_mark]
    exact t
  have pos (x e) (h : A.N.Touch x e) :
      y x = if e ∈ S then point A b w v else point A b w x := by
    by_cases a : x = v
    · simp [a,y]
    have m : beyond A S x ↔ e ∈ S := by
      constructor
      · rintro ⟨j,mem,t⟩
        exact (s.2.2.2 x a j e t h).mp mem
      exact fun u => ⟨e,u,h⟩
    simp only [y,m]
  have cost : (B.card : ℝ) - 1 ≤ ∑ e ∈ univ \ S, l e := by
    by_cases ne : B.Nonempty
    · obtain ⟨a,ha⟩ := ne
      let o : B := ⟨a,ha⟩
      obtain ⟨M,dr,_,path⟩ := A.conn.orient (A.m a)
      have lab : Labels M.src M.dst (A.m o.val) f (fun j : B => A.m j.val) := by
        refine ⟨fun _ => path _,fun j => by simp only [same,ite_true],?_⟩
        simp [same]
      rw [← Fintype.card_coe,show univ \ S = univ.filter (fun e : A.E => e ∉ S) by ext;simp,
        sum_filter]
      refine lab.cost.trans (sum_le_sum ?_)
      intro e _
      have ts : A.N.Touch (M.src e) e := (dr e).elim (fun h => Or.inl h.1.symm) (fun h => Or.inr h.1.symm)
      have td : A.N.Touch (M.dst e) e := (dr e).elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.2.symm)
      refine (bound inj' sites' (y (M.dst e)) (y (M.src e))).trans ?_
      rw [pos _ e ts,pos _ e td]
      by_cases he : e ∈ S
      · simp [he,radius,norm,X,Y,Z]
      rw [ite_eq_right he,ite_eq_right he,ite_eq_left he,distance g dr]
      exact mul_le_mul_of_nonneg_left (cap _) (div_pos (g.positive e) (length_pos g)).le
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,Nat.cast_zero]
    exact le_trans (by norm_num : (0:ℝ)-1 ≤ 0) (sum_nonneg fun e _ => nonneg e)
  have total : ∑ e, l e = n := by
    unfold l
    rw [← sum_mul,← sum_div]
    exact (congrArg (· * n) (div_self (length_pos g).ne')).trans (one_mul _)
  have part : ∑ e ∈ S, l e = n * share A S := by
    unfold l share
    rw [← sum_mul,← sum_div,mul_comm]
  have split := sum_sdiff (f := l) (subset_univ S)
  rw [part,total] at split
  have ct := card_filter_add_card_filter_not (s := (univ : Finset J)) (fun j => beyond A S (A.m j))
  rw [card_univ] at ct
  have cast : (population A S:ℝ) + B.card = (Fintype.card J:ℝ) := by exact_mod_cast ct
  have count : n = (Fintype.card J:ℝ)-1 := by
    unfold n
    rw [Nat.cast_sub (by have := g.atLeastThree;omega),Nat.cast_one]
  change 0 ≤ (population A S:ℝ) - n * share A S
  linarith only [cost,cast,split,count]

lemma mass_interval (g : Best A)
    (inj : Function.Injective (fun i => (xy (p (k i))-b)/w))
    (sites : ∀ j, Lattice ((xy (p (k j)) - b)/w))
    (cap : ∀ e, radius (axis A w e) ≤ ((Fintype.card J - 1 : ℕ):ℝ))
    (nv : v ∉ Set.range A.m) (s : BranchAt A v i S) :
    0 ≤ mass A S ∧ mass A S < 1 := by
  have pn : 0 < ((Fintype.card J-1 : ℕ):ℝ) :=
    Nat.cast_pos.mpr (by have := g.atLeastThree;omega)
  refine ⟨outside g inj sites cap s,?_⟩
  obtain ⟨y,ne,a⟩ := other_end g s.2.1
  by_cases ny : y ∈ Set.range A.m
  · obtain ⟨o,rfl⟩ := ny
    obtain ⟨u,one,_⟩ := leaf_branch g nv s.2.1 o a
    have e : population A S=1 := by rw [branch_unique s u,one]
    rw [mass,e,Nat.cast_one]
    exact sub_lt_self _ (mul_pos pn (proper_share g nv s).1)
  obtain ⟨U,t⟩ := exists_branch g a
  have r := (opposite g ne nv ny s t).2.2
  have l := outside g inj sites cap t
  have p := mul_pos pn (div_pos (g.positive i) (length_pos g))
  linarith only [r,l,p]

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
variable {t : ℝ}

lemma small_integer (a : IntVal t) (low : -1<t) (hi : t<1) : t=0 := by
  obtain ⟨k,rfl⟩ := a
  have l : -1<k := by exact_mod_cast low
  have h : k<1 := by exact_mod_cast hi
  exact_mod_cast (show k=0 by omega)

/-- Two masses in the half-open unit interval are equal if they differ by
an integer. This is used in both parity cases. -/
lemma equal_residues {x y : ℝ} (a : 0 ≤ x ∧ x < 1) (b : 0 ≤ y ∧ y < 1)
    (i : IntVal (x-y)) : x = y :=
  sub_eq_zero.mp (small_integer i (by linarith) (by linarith))

end GP.Chroma.Equality.Hex
end
