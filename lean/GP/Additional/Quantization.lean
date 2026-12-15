module

public import GP.Equality.Branches

/-!
# Further consequences of branch integrality
-/

@[expose] public section

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

lemma imag_unit {a b : ℂ} (na : normSq a = 1) (nb : normSq b = 1)
    (ab : normSq (a + b) = 1) :
    (a * conj b).im = h ∨ (a * conj b).im = -h := by
  rw [normSq_add,na,nb] at ab
  have dot : (a * conj b).re = -(1/2) := by linarith only [ab]
  have norm : normSq (a * conj b) = 1 := by rw [normSq_mul,normSq_conj,na,nb,one_mul]
  rw [normSq_apply,dot] at norm
  have e : ((a * conj b).im-h) * ((a * conj b).im+h) = 0 := by nlinarith only [norm,h_sq]
  rcases mul_eq_zero.mp e with u|u
  · exact Or.inl (sub_eq_zero.mp u)
  exact Or.inr (eq_neg_of_add_eq_zero_left u)

lemma virtual_int {a b z W : ℂ} {t s : ℝ} (na : normSq a = 1) (nb : normSq b = 1)
    (ab : normSq (a + b) = 1) (la : Lattice a) (lb : Lattice b) (lw : Lattice W)
    (pa : Lattice (t * W + z * conj a)) (pb : Lattice (s * W + z * conj b)) :
    ∃ m : ℤ, t * normSq W = m := by
  have ra : conj a * a = 1 := by rw [mul_comm,mul_conj,na,ofReal_one]
  have rb : conj b * b = 1 := by rw [mul_comm,mul_conj,nb,ofReal_one]
  have w := ((pa.mul la).sub (pb.mul lb)).mul (lw.mul lb).bar
  have eq : ((t * W + z * conj a) * a - (s * W + z * conj b) * b) * conj (W*b) =
      ((t : ℂ) * (a * conj b) - s) * (normSq W : ℂ) := by
    rw [map_mul,add_mul,add_mul,mul_assoc z,ra,mul_assoc z,rb,← mul_conj W]
    linear_combination -(s:ℂ)*W*conj W * rb
  rw [eq] at w
  obtain ⟨_,m,_,y⟩ := w
  rw [mul_im,ofReal_im,mul_zero,zero_add,ofReal_re,sub_im,ofReal_im,sub_zero,
    mul_im,ofReal_im,zero_mul,add_zero,ofReal_re] at y
  rcases imag_unit na nb ab with u|u <;> rw [u] at y
  · refine ⟨m,mul_right_cancel₀ h_pos.ne' ?_⟩
    linarith only [y]
  refine ⟨-m,mul_right_cancel₀ h_pos.ne' ?_⟩
  rw [Int.cast_neg]
  linarith only [y]

/-- If 4N = 3n²+1, integrality of N t and n t would imply
integrality of t itself. This rules out both endpoints of the
interval for the barycentric mass of a proper branch. -/
theorem fractional {N t : ℝ} {n : ℕ} (unit : 0 < t ∧ t < 1)
    (eq : 4*N = 3*(n:ℝ)^2 + 1) (it : ∃ m : ℤ, t*N = m) :
    ∀ j : ℤ, (n:ℝ) * t ≠ j := by
  obtain ⟨m,im⟩ := it
  intro j ij
  let r : ℤ := 4*m - 3*n*j
  have z : t = r := by
    unfold r
    push_cast
    rw [← im,← ij]
    linear_combination -t*eq
  have x : (0:ℤ) < r := by exact_mod_cast unit.1.trans_eq z
  have y : r < (1:ℤ) := by exact_mod_cast z.symm.trans_lt unit.2
  omega

end GP.Chroma.Equality
end

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

lemma other_arm (g : Best A) (nv : v ∉ Set.range A.m) (t : A.N.Touch v e) :
    ∃ j, A.N.Touch v j ∧ ‖rays A v e + rays A v j‖ = 1 := by
  obtain ⟨i,j,l,_,_,_,ar,bal,_⟩ := g.triple nv
  have a : A.N.Touch v i := Net.mem_around.mp (by simp [ar])
  have d : A.N.Touch v j := Net.mem_around.mp (by simp [ar])
  have f : A.N.Touch v l := Net.mem_around.mp (by simp [ar])
  have m := Net.mem_around.mpr t
  rw [ar,mem_insert,mem_insert,mem_singleton] at m
  rcases m with rfl|rfl|rfl
  · exact ⟨_,d,by rw [eq_neg_of_add_eq_zero_left bal,norm_neg,g.unit_ray f]⟩
  · exact ⟨_,a,by rw [add_comm,eq_neg_of_add_eq_zero_left bal,norm_neg,g.unit_ray f]⟩
  rw [add_assoc] at bal
  exact ⟨_,d,by rw [add_comm,eq_neg_of_add_eq_zero_right bal,norm_neg,g.unit_ray a]⟩

theorem branch_integer (g : Best A) (nv : v ∉ Set.range A.m)
    {S : Finset A.E} (s : BranchAt A v e S) {d : ℝ}
    (nw : normSq w = d^2) (lp : ∀ i, Lattice ((xy (p (k i)) - b)/w)) :
    ∃ m : ℤ, share A S * (A.length / d)^2 = m := by
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp
    (lt_of_lt_of_le (by decide) g.atLeastThree)
  obtain ⟨u,nu,ld⟩ := Lattice.directions g o
  obtain ⟨j,mj,pair⟩ := other_arm g nv s.2.1
  obtain ⟨U,r⟩ := exists_branch g mj
  have nn (i) (m : A.N.Touch v i) : normSq (xy (rays A v i)/u) = 1 := by
    rw [normSq_div,xy_sq,g.unit_ray m,nu,one_pow,div_one]
  have a : normSq (xy (rays A v e)/u + xy (rays A v j)/u) = 1 := by
    rw [← add_div,← map_add,normSq_div,xy_sq,pair,nu,one_pow,div_one]
  obtain ⟨l,t⟩ := branch_size g nv s
  have h := virtual_int (nn e s.2.1) (nn j mj) a
    ((Lattice.out s.2.1).mp (ld _)) ((Lattice.out mj).mp (ld _))
    (global_maxwell g ld lp) (local_maxwell g (l.trans t) ld lp s)
    (local_maxwell g (l.trans t) ld lp r)
  rw [normSq_div,normSq_ofReal,normSq_mul,normSq_conj,nu,nw,mul_one,← sq,← div_pow] at h
  exact h

theorem no_integer_branch (g : Best A) (nv : v ∉ Set.range A.m)
    {S : Finset A.E} (s : BranchAt A v e S) {d : ℝ} {n : ℕ}
    (nw : normSq w = d^2) (lp : ∀ i, Lattice ((xy (p (k i)) - b)/w))
    (eq : 4*(A.length/d)^2 = 3*(n:ℝ)^2+1) :
    ∀ j : ℤ, n * share A S ≠ (j:ℝ) :=
  fractional (proper_share g nv s) eq (branch_integer g nv s nw lp)

end GP.Chroma.Equality
end

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

lemma separated_lower {P : J → Plane} {d : ℝ} (hd : 0 < d)
    (sep : ∀ i j, i ≠ j → d ≤ ‖P j-P i‖) (T : Network (planar P)) :
    h*d*((Fintype.card J:ℝ)-1) ≤ T.length := by
  have law := plane_laws P
  have inj : Function.Injective P := by
    intro i j a
    by_contra ne
    have bad := hd.trans_le (sep i j ne)
    rw [a,sub_self,norm_zero] at bad
    exact bad.false
  rcases isEmpty_or_nonempty J with z|ex
  · have a : 0 ≤ T.length := T.N.cost_nn (law.pull T.p)
    rw [Fintype.card_eq_zero_iff.mpr z,Nat.cast_zero,zero_sub,mul_neg_one]
    exact (neg_nonpos.mpr (mul_pos h_pos hd).le).trans a
  obtain ⟨o⟩ := ex
  obtain ⟨W,_,price⟩ := Fee.span_min o (d := (planar P).dist) (fun _ _ => law.nn _ _)
  let x := W.val.wt (planar P).dist
  have up : Fee.charge x ≤ T.length :=
    price.le.trans ((lower inj o).trans (Marked.S_le law T))
  have a : ∑ _i : Fin (Fintype.card J - 1), d ≤ ∑ i, x i :=
    sum_le_sum (fun i _ => sep _ _ ((spanTree o W).no_loop i))
  have n := Fintype.card_pos_iff.mpr (show Nonempty J from ⟨o⟩)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub n,Nat.cast_one] at a
  refine le_trans ?_ up
  apply le_trans (b := h * ∑ i, x i)
  · rw [mul_assoc,mul_comm d]
    exact mul_le_mul_of_nonneg_left a h_pos.le
  have m : 0 ≤ ∑ i, x i := sum_nonneg fun _ _ => law.nn _ _
  have c := Fee.sq_cost (∑ i, x i) (sortedAlt x)
  unfold Fee.charge
  apply (sq_le_sq₀ (mul_nonneg h_pos.le m) (Fee.pos _ _)).mp
  rw [mul_pow,h_sq]
  linarith only [c,sq_nonneg (sortedAlt x)]

/-- Collapse all excluded branches to the root. The positions of
selected terminals and all retained edge lengths survive. -/
lemma cut_bound (g : Best A) {d : ℝ} (hd : 0 < d)
    (sep : ∀ i j, i ≠ j → d ≤ ‖p (k j) - p (k i)‖)
    (X : A.V → Prop) (S : Finset A.E)
    (side : ∀ i j, i ≠ v → A.N.Touch i j → (X i ↔ j ∈ S)) :
    h*d*(((univ.filter fun i : J => X (A.m i)).card : ℝ)-1) ≤ ∑ e ∈ S, len A e := by
  let B := univ.filter fun i : J => X (A.m i)
  let Q (i : B) := p (k i.val)
  let y := fun i => if X i then draw A i else draw A v
  let T : Network (planar Q) := ⟨A.V,A.E,A.N,A.conn,y,fun i => A.m i.val,
    funext fun i => by
      change y (A.m i.val) = p (k i.val)
      rw [show y (A.m i.val) = draw A (A.m i.val) from
        ite_eq_left (mem_filter.mp i.property).2,drawn_mark]⟩
  have eq (i j) (m : A.N.Touch i j) : y i = if j ∈ S then draw A i else draw A v := by
    by_cases n : i = v
    · simp [y,n]
    simp only [y,side i j n m]
  have same : T.length = ∑ e ∈ S, len A e := by
    rw [show S = univ.filter (· ∈ S) by ext;simp,sum_filter]
    apply sum_congr rfl
    intro i _
    change ‖y (A.N.dst i) - y (A.N.src i)‖ = _
    rw [eq _ i (.inr rfl),eq _ i (.inl rfl)]
    by_cases a : i ∈ S
    · simp only [ite_eq_left a]
      exact (g.straight i).symm
    simp [a]
  have bound := separated_lower (P := Q) hd
    (fun i j ne => sep _ _ (Subtype.val_injective.ne ne)) T
  rw [Fintype.card_coe,same] at bound
  exact bound

lemma both_bounds (g : Best A) {S : Finset A.E} (s : BranchAt A v e S)
    {d : ℝ} (hd : 0 < d) (sep : ∀ i j, i ≠ j → d ≤ ‖p (k j) - p (k i)‖) :
    h*d*((population A S:ℝ)-1) ≤ ∑ i ∈ S, len A i ∧
    h*d*((Fintype.card J:ℝ) - population A S - 1) ≤ A.length - ∑ i ∈ S, len A i := by
  have good (i j) (ne : i ≠ v) (m : A.N.Touch i j) : beyond A S i ↔ j ∈ S := by
    constructor
    · rintro ⟨l,hl,a⟩
      exact (s.2.2.2 i ne l j a m).mp hl
    exact fun hj => ⟨_,hj,m⟩
  refine ⟨cut_bound g hd sep (beyond A S) S good,?_⟩
  have rev := cut_bound (v := v) g hd sep (fun i => ¬beyond A S i) (univ \ S)
    (fun i j ne m => by simp only [good i j ne m,mem_sdiff,mem_univ,true_and])
  have sum : (∑ i ∈ univ \ S, len A i) + (∑ i ∈ S, len A i) = A.length :=
    sum_sdiff (subset_univ S)
  have ct := card_filter_add_card_filter_not (s := (univ : Finset J)) (fun i => beyond A S (A.m i))
  rw [card_univ] at ct
  have cast : (population A S:ℝ) + (univ.filter fun i : J => ¬beyond A S (A.m i)).card =
      (Fintype.card J:ℝ) := by exact_mod_cast ct
  rw [← cast,add_sub_cancel_left,← sum,add_sub_cancel_right]
  convert rev using 1
  congr 4
  ext i
  simp

end GP.Chroma.Equality
end

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

lemma round_share {x t : ℝ} {n : ℕ} {r : ℤ}
    (px : 0 < x) (pn : 0 < n) (unit : 0 < t ∧ t < 1)
    (eq : 4*x^2 = 3*(n:ℝ)^2 + 1)
    (integ : ∃ m : ℤ, t*x^2 = m) (bound : h*r ≤ x*t) : (r:ℝ) < n*t := by
  obtain ⟨m,a⟩ := integ
  have N : (0:ℝ) < n := Nat.cast_pos.mpr pn
  by_cases rp : (r:ℝ) ≤ 0
  · exact rp.trans_lt (mul_pos N unit.1)
  have lt : 3*(n:ℝ) < 4*h*x := by
    have e : (3*(n:ℝ))^2 < (4*h*x)^2 := by
      rw [mul_pow,mul_pow,mul_pow,h_sq]
      linarith only [eq]
    exact (sq_lt_sq₀ (by positivity) (by have := h_pos;positivity)).mp e
  have strict : 3 * (n:ℝ) * r < 4 * (m:ℝ) := by
    have b := mul_lt_mul_of_pos_right lt (lt_of_not_ge rp)
    have c := mul_le_mul_of_nonneg_left bound px.le
    linarith only [a,b,c]
  have z : 3*(n:ℤ)*r < 4*m := by exact_mod_cast strict
  have s : 3*(n:ℝ)*r+1 ≤ 4*(m:ℝ) := by exact_mod_cast (show 3*(n:ℤ)*r+1 ≤ 4*m by omega)
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3*(n:ℝ))
  linarith only [s,unit.2,a,congrArg (t * ·) eq]

theorem mass_bounds (g : Best A) (nv : v ∉ Set.range A.m)
    {S : Finset A.E} (s : BranchAt A v e S) {d : ℝ}
    (hd : 0 < d) (sep : ∀ i j, i ≠ j → d ≤ ‖p (k j) - p (k i)‖)
    (nw : normSq w = d^2) (lp : ∀ i, Lattice ((xy (p (k i)) - b)/w))
    (eq : 4*(A.length/d)^2 = 3*((Fintype.card J - 1 : ℕ):ℝ)^2+1) :
    0 < mass A S ∧ mass A S < 1 := by
  let n := Fintype.card J - 1
  let x := A.length/d
  let t := share A S
  have pn : 0 < n := by have := g.atLeastThree;unfold n;omega
  have nval : (n:ℝ) = (Fintype.card J:ℝ) - 1 := by
    rw [show n = Fintype.card J - 1 from rfl, Nat.cast_sub (by omega),Nat.cast_one]
  have ts := proper_share g nv s
  obtain ⟨lo,hi⟩ := branch_size g nv s
  have pos := lo.trans hi
  have px := div_pos pos hd
  obtain ⟨a,dn⟩ := both_bounds g s hd sep
  have int := branch_integer g nv s nw lp
  have it : ∃ y : ℤ, (1-t)*x^2 = y := by
    obtain ⟨y,my⟩ := int
    obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u,nu,ld⟩ := Lattice.directions g o
    obtain ⟨j,hj⟩ := (global_maxwell g ld lp).norm_int
    rw [normSq_div,normSq_ofReal,normSq_mul,normSq_conj,nu,nw,mul_one,← sq,← div_pow] at hj
    refine ⟨j-y,?_⟩
    rw [Int.cast_sub,← hj,← my,sub_mul,one_mul]
  have st : x*t*d = ∑ i ∈ S, len A i := by
    unfold t x share
    field_simp
  have left : h * (((population A S:ℤ)-1:ℤ):ℝ) ≤ x*t := by
    push_cast
    apply le_of_mul_le_mul_right _ hd
    rw [st]
    linarith only [a]
  have right : h * (((n:ℤ)-(population A S:ℤ):ℤ):ℝ) ≤ x*(1-t) := by
    push_cast
    apply le_of_mul_le_mul_right _ hd
    have xt : x*d = A.length := div_mul_cancel₀ _ hd.ne'
    rw [nval,mul_sub x,mul_one,sub_mul x,xt,st]
    linarith only [dn]
  have a1 := round_share px pn ts eq int left
  have b1 := round_share px pn (show 0 < 1-t ∧ 1-t < 1 from
    ⟨sub_pos.mpr ts.2,sub_lt_self _ ts.1⟩) eq it right
  push_cast at a1 b1
  change (population A S:ℝ) - 1 < n*t at a1
  change 0 < (population A S:ℝ) - n*t ∧ (population A S:ℝ) - n*t < 1
  constructor
  · linarith only [b1]
  exact sub_lt_iff_lt_add.mpr (by linarith only [a1])

end GP.Chroma.Equality
end

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

def FractionalTree (P : J → Plane) (d L : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (D : Poly I) (p : I → Plane)
    (k : J → D.V) (A : Network (space D p k)), Best A ∧ A.length = L ∧
    (∀ j, p (k j) = P j) ∧
    (∃ w b : ℂ, normSq w = d^2 ∧ ∀ j, Lattice ((xy (p (k j)) - b)/w)) ∧
    ∀ v : A.V, v ∉ Set.range A.m → ∀ (e : A.E) (S : Finset A.E), BranchAt A v e S →
        0 < share A S ∧ share A S < 1 ∧ 0 < mass A S ∧ mass A S < 1 ∧
        (∃ m : ℤ, share A S * (L/d)^2 = m) ∧
        ∀ j : ℤ, ((Fintype.card J - 1 : ℕ) : ℝ) * share A S ≠ (j:ℝ)

lemma fractional_tree {P : J → Plane} {d : ℝ} (inj : Function.Injective P)
    (odd : (Fintype.card J - 1)%2 = 1) (grid : Grid P d) (h : Exposed P) :
    FractionalTree P d (optimum P) := by
  obtain ⟨I,fi,D,p,_,c,k,T,m⟩ := h
  have g : Best T := ⟨m.placed,m.clean,m.many⟩
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) m.many)
  have coords (j) : p (k j) = P j := by
    have a := m.coords j
    rw [proj_mark] at a
    exact a
  obtain ⟨w,b,n,lp⟩ := grid.coords
  have sites (j) : Lattice ((xy (p (k j)) - b)/w) := by rw [coords];exact lp j
  have sq : 4*(T.length / d)^2 = 3*((Fintype.card J - 1 : ℕ):ℝ)^2+1 := by
    have hd := grid.pos
    rw [m.value,grid.formula inj o,odd,Nat.cast_one,one_mul,div_pow,← mul_div_assoc,
      Fee.sq_cost,div_eq_iff (pow_pos hd 2).ne']
    ring
  refine ⟨_,fi,D,p,k,T,g,m.value,coords,⟨w,b,n,sites⟩,?_⟩
  intro v nv e S s
  obtain ⟨lo,hi⟩ := proper_share g nv s
  have ints := branch_integer g nv s n sites
  rw [m.value] at ints
  have sep (i j) (ne : i ≠ j) : d ≤ ‖p (k j) - p (k i)‖ := by
    rw [coords,coords]
    exact grid.apart inj ne
  obtain ⟨a,z⟩ := mass_bounds g nv s grid.pos sep n sites sq
  exact ⟨lo,hi,a,z,ints,no_integer_branch g nv s n sites sq⟩

end GP.Chroma.Equality

namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality SimpleGraph
open scoped Classical

/-- For even cardinality the correction is positive. In particular the
normalizing distance d below is the length of every edge of G. -/
theorem even_equality {P : Finset Point} (many : 4 ≤ P.card) (even : Even P.card)
    {G : SimpleGraph P} (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    {k : ℕ} {f : Fin k ≃ G.edgeFinset} (order : Antitone (side G ∘ f))
    (eq : 4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2) :
    let d := alt (side G ∘ f)
    0 < d ∧ Grid (Subtype.val : P → Point) d ∧ (∀ i, side G i = d) ∧
    FractionalTree (Subtype.val : P → Point) d (S P) ∧
    ∀ T : Network (sites P), T.Reduced → T.length = S P →
      ∀ i : P, T.N.deg (T.m i) = 1 := by
  obtain ⟨nz,grid,constant,exp,z,full⟩ := even_exposed many even tree minimizes order eq
  refine ⟨nz,grid,constant,?_,full⟩
  have odd : (Fintype.card P - 1)%2 = 1 := by
    obtain ⟨m,h⟩ := even
    rw [Fintype.card_coe];omega
  rw [z]
  exact fractional_tree Subtype.val_injective odd grid exp

end Check
end

/-! Edge-by-edge length constraints on an actual Euclidean optimum. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

def Limits (A : Network (space D p k)) (d : ℝ) :=
  ∀ (v : A.V), v ∉ Set.range A.m → ∀ (e : A.E) (S : Finset A.E), BranchAt A v e S →
    0 < mass A S ∧ ∃ j : ℤ, share A S * (A.length/d)^2 = j

theorem edge_limit (g : Best A) {d : ℝ} (lim : Limits A d)
    (int : ∃ m : ℤ, (A.length/d)^2 = m) (e : A.E) :
    ((Fintype.card J - 1 : ℕ):ℝ) * len A e < A.length ∧
      ∃ j : ℤ, (len A e / A.length) * (A.length/d)^2 = j := by
  let n := ((Fintype.card J - 1 : ℕ):ℝ)
  have step {x y : A.V} (hx : x ∉ Set.range A.m) (ne : x ≠ y)
      (a : A.N.Touch x e) (b : A.N.Touch y e) :
      n * (len A e / A.length) < 1 ∧
        ∃ j : ℤ, (len A e / A.length) * (A.length/d)^2 = j := by
    by_cases h : y ∈ Set.range A.m
    · obtain ⟨i,rfl⟩ := h
      obtain ⟨s,num,f⟩ := leaf_branch g hx a i b
      obtain ⟨u,m⟩ := lim x hx e _ s
      rw [mass,f,num,Nat.cast_one] at u
      rw [f] at m
      exact ⟨sub_pos.mp u,m⟩
    obtain ⟨S,s⟩ := exists_branch g a
    obtain ⟨U,r⟩ := exists_branch g b
    obtain ⟨l,i,t⟩ := lim x hx e S s
    obtain ⟨z,j,f⟩ := lim y h e U r
    obtain ⟨_,lenEq,m⟩ := opposite g ne hx h s r
    have c := (add_pos l z).trans_eq m
    obtain ⟨q,k⟩ := int
    refine ⟨sub_pos.mp c,i+j-q,?_⟩
    rw [Int.cast_sub,Int.cast_add,← t,← f,← k,← add_mul,lenEq]
    ring
  have main : n * (len A e / A.length) < 1 ∧
      ∃ j : ℤ, (len A e / A.length) * (A.length/d)^2 = j := by
    by_cases a : A.N.src e ∈ Set.range A.m
    · have b : A.N.dst e ∉ Set.range A.m := by
        rintro ⟨j,q⟩
        obtain ⟨i,t⟩ := a
        apply g.barrier.no_pair e
        change loc A (A.N.src e) ∈ Set.range D.mark ∧ loc A (A.N.dst e) ∈ Set.range D.mark
        rw [← t,← q,at_mark,at_mark]
        exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
      exact step b (g.red.tree.no_loop e).symm (.inr rfl) (.inl rfl)
    exact step a (g.red.tree.no_loop e) (.inl rfl) (.inr rfl)
  rw [← mul_div_assoc,div_lt_one (length_pos g)] at main
  exact main

lemma FractionalTree.network {P : J → Plane} {d L : ℝ} (f : FractionalTree P d L) :
    ∃ T : Network (planar P), T.length = L ∧ T.Reduced ∧
      (∀ i : J, T.N.deg (T.m i) = 1) ∧
      ∀ e, ((Fintype.card J - 1 : ℕ):ℝ) * T.N.wt T.dist e < L ∧
        ∃ j : ℤ, (T.N.wt T.dist e / L) * (L/d)^2 = j := by
  obtain ⟨I,fi,D,p,k,A,g,rfl,coords,⟨w,b,n,lp⟩,cuts⟩ := f
  let T : Network (planar P) := ⟨A.V,A.E,A.N,A.conn,draw A,A.m,
    funext fun j => (drawn_mark A j).trans (coords j)⟩
  have t (e : A.E) : T.N.wt T.dist e = len A e := (g.straight e).symm
  have r : T.Reduced := by
    refine ⟨g.red.inj,g.red.tree,g.red.stable,?_⟩
    intro x y j _ m
    have z : 0 < T.N.wt T.dist j := (g.positive j).trans_eq (t j).symm
    exact z.trans_eq (m.wt ((plane_laws P).pull T.p))
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) g.atLeastThree)
  obtain ⟨u,nu,ld⟩ := Lattice.directions g o
  obtain ⟨j,hj⟩ := (global_maxwell g ld lp).norm_int
  rw [normSq_div,normSq_ofReal,normSq_mul,normSq_conj,nu,n,mul_one,← sq,← div_pow] at hj
  have lim : Limits A d := by
    intro v nv e S s
    obtain ⟨_,_,a,_,i,_⟩ := cuts v nv e S s
    exact ⟨a,i⟩
  refine ⟨T,sum_congr rfl (fun i _ => t i),r,g.leaves,?_⟩
  intro e
  rw [t]
  exact edge_limit g lim ⟨j,hj⟩ e

end GP.Chroma.Equality

namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality SimpleGraph
open scoped Classical

theorem short_quantized_edges {P : Finset Point} (many : 4 ≤ P.card) (even : Even P.card)
    {G : SimpleGraph P} (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    {k : ℕ} {f : Fin k ≃ G.edgeFinset} (order : Antitone (side G ∘ f))
    (eq : 4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2) :
    ∃ T : Network (sites P), T.length = S P ∧ T.Reduced ∧
      (∀ i : P, T.N.deg (T.m i) = 1) ∧
      ∀ e, ((P.card - 1 : ℕ):ℝ) * T.N.wt T.dist e < S P ∧
        ∃ j : ℤ, T.N.wt T.dist e * S P = j * alt (side G ∘ f) ^ 2 := by
  obtain ⟨hd,_,_,a,_⟩ := even_equality many even tree minimizes order eq
  obtain ⟨T,w,r,l,h⟩ := a.network
  refine ⟨T,w,r,l,?_⟩
  intro e
  obtain ⟨lt,j,i⟩ := h e
  rw [Fintype.card_coe P] at lt
  have ps := (positive (P := P) (by omega)).1
  refine ⟨lt,j,?_⟩
  field_simp at i
  exact i.trans (mul_comm _ _)

end Check
end
