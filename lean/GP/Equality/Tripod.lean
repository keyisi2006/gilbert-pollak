module

public import GP.Equality.Junction

/-!
# Ordinary equality forces a tripod
-/

@[expose] public section

/-! At equality in the ordinary bound the directions are exactly the altitudes. -/

noncomputable section
namespace GP.Chroma.Equality.Ordinary
open Finset Poly Complex Hex Spectrum
open scoped Classical ComplexConjugate

variable {n : ℕ} {u v z : ℂ}

lemma extreme (eq : 4*normSq u=3*(n:ℝ)^2) :
    radius u ≤ n := by
  have aux (a b : ℝ) (s : 4*normSq u = 3*a^2+b^2) : |a| ≤ n := by
    apply (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).mp
    rw [sq_abs]
    linarith only [eq,s,sq_nonneg b]
  obtain ⟨x,y,t⟩ := forms u
  exact norm_le.mpr ⟨aux _ _ x,aux _ _ y,aux _ _ t⟩

/-- Projecting the other two virtual endpoints on the altitude gives
an even integer difference of the normalized branch lengths. -/
lemma project {s t : ℝ} {f g r : Axis} (h : Chart f g r) (a : |f u|=n)
    (pn : 0 < n) (eq : 4*normSq u=3*(n:ℝ)^2)
    (uv : normSq u=normSq v) (uz : normSq u=normSq z) (sum : u+v+z=0)
    (tips : Lattice (↑s*v-↑t*z)) : ∃ j : ℤ, (n:ℝ)*(s-t)=2*j := by
  have l (m : Axis) : m u + m v + m z = 0 := by rw [← map_add,← map_add,sum,map_zero]
  have p := l f
  have q : g u-r u+(g v-r v)+(g z-r z)=0 := by linarith only [l g,l r]
  have b : (f u)^2=(n:ℝ)^2 := by rw [← sq_abs,a]
  have c : g u-r u=0 := sq_eq_zero_iff.mp (by linarith only [h.sq u,b,eq])
  have e := (h.sq u).symm.trans ((congrArg (4*·) uv).trans (h.sq v))
  have m := (h.sq u).symm.trans ((congrArg (4*·) uz).trans (h.sq z))
  have dot : 3*f u*(f v-f z)+(g u-r u)*((g v-r v)-(g z-r z))=0 := by
    linear_combination e-m+3*(f v-f z)*p+((g v-r v)-(g z-r z))*q
  rw [c,zero_mul,add_zero] at dot
  have ne : f u≠0 := abs_pos.mp (a.symm ▸ (Nat.cast_pos.mpr pn : (0:ℝ)<n))
  have same := sub_eq_zero.mp ((mul_eq_zero.mp dot).resolve_left (mul_ne_zero (by norm_num) ne))
  obtain ⟨i,hi⟩ := (h.whole tips).1
  rw [← real_smul,← real_smul,map_sub f,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hi
  have val : f u*(s-t)= -2*(i:ℝ) := by
    rw [← same] at p hi
    linear_combination (s-t)*p-2*hi
  rcases le_total 0 (f u) with w|w
  · rw [abs_of_nonneg w] at a
    exact ⟨-i,by rw [← a,val,Int.cast_neg];ring⟩
  rw [abs_of_nonpos w] at a
  exact ⟨i,by rw [← a,neg_mul,val];ring⟩

lemma even_diff {s t : ℝ} (a : radius u=n) (pn : 0 < n)
    (eq : 4*normSq u=3*(n:ℝ)^2)
    (uv : normSq u=normSq v) (uz : normSq u=normSq z) (sum : u+v+z=0)
    (tips : Lattice (↑s*v-↑t*z)) : ∃ j : ℤ, (n:ℝ)*(s-t)=2*j := by
  have upper := norm_le.mp (extreme eq)
  have e := a.ge
  simp only [radius,Hex.norm,le_max_iff] at e
  rcases e with h|h|h
  · exact project Chart.base (upper.1.antisymm h) pn eq uv uz sum tips
  · exact project Chart.base.turn (upper.2.1.antisymm h) pn eq uv uz sum tips
  exact project Chart.base.turn.turn (upper.2.2.antisymm h) pn eq uv uz sum tips

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

lemma saturated (g : Best A) {d : ℝ} (o : J)
    (inj : Function.Injective (fun i => (xy (p (k i))-b)/w))
    (sites : ∀ j, Lattice ((xy (p (k j)) - b)/w)) (nw : normSq w=d^2)
    (eq : 4*(A.length/d)^2 = 3*((Fintype.card J-1 : ℕ):ℝ)^2) (e : A.E) :
    radius (axis A w e) = ((Fintype.card J-1 : ℕ):ℝ) := by
  let n := Fintype.card J-1
  let t (i : A.E) := len A i / A.length
  have pos (i : A.E) : 0 < t i := div_pos (g.positive i) (length_pos g)
  have a (i : A.E) : radius (axis A w i) ≤ n :=
    extreme (by rw [(axial g o sites nw i).2];exact eq)
  have normed : (∑ i, t i * n) = n := by
    rw [← sum_mul]
    have sum : ∑ i, t i = 1 := by
      unfold t
      rw [← sum_div]
      exact div_self (length_pos g).ne'
    rw [sum,one_mul]
  have le (i : A.E) (_ : i ∈ univ) : t i * radius (axis A w i) ≤ t i * n :=
    mul_le_mul_of_nonneg_left (a i) (pos i).le
  have same := (sum_eq_sum_iff_of_le le).mp ((sum_le_sum le).antisymm
    (normed.le.trans (Hex.total g o inj sites))) e (mem_univ _)
  exact mul_left_cancel₀ (pos e).ne' same

end GP.Chroma.Equality.Ordinary
end

/-! Ordinary equality forces each branch mass into [0,1). Opposite branches give the strict upper bound. -/

noncomputable section
namespace GP.Chroma.Equality.Ordinary
open Finset Poly Complex Hex Spectrum
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

variable {d : ℝ}

lemma integral_pair {x y α β : ℝ} {p q n : ℕ}
    (a : x=p-(n:ℝ)*α) (b : y=q-(n:ℝ)*β) (r : 0 ≤ x ∧ x<1) (t : 0 ≤ y ∧ y<1)
    (i : ∃ j : ℤ, (n:ℝ)*(α-β)=2*j) : x=y ∧ p%2=q%2 := by
  obtain ⟨j,hj⟩ := i
  let m : ℤ := (p:ℤ)-q-2*j
  have k : x-y=m := by unfold m;push_cast;linarith
  have z : x-y=0 := sub_eq_zero.mpr (equal_residues r t ⟨m,k⟩)
  have zero : m=0 := by exact_mod_cast (k.symm.trans z)
  unfold m at zero
  exact ⟨sub_eq_zero.mp z,by omega⟩

structure Sharp (A : Network (space D p k)) (w b : ℂ) (d : ℝ) : Prop where
  best : Best A
  odd : Odd (Fintype.card J)
  pos : 0<d
  inj : Function.Injective (fun i => (xy (p (k i))-b)/w)
  sites : ∀ i, Lattice ((xy (p (k i))-b)/w)
  norm : normSq w=d^2
  eq : A.length=h*d*((Fintype.card J-1 : ℕ):ℝ)
  sat : ∀ i, radius (axis A w i) = ((Fintype.card J-1 : ℕ):ℝ)

namespace Sharp

variable (H : Sharp A w b d)
include H

lemma compare (nv : v ∉ Set.range A.m) (m : A.N.Touch v i)
    (a : BranchAt A v j U) (c : BranchAt A v l R)
    (bal : rays A v i+rays A v j+rays A v l=0) :
    mass A U = mass A R ∧ population A U%2=population A R%2 := by
  have n (e : A.E) (t : A.N.Touch v e) : normSq (port A w v e) = (A.length/d)^2 := by
    rw [port,normSq_div,normSq_mul,normSq_ofReal,xy_sq,H.best.unit_ray t,one_pow,mul_one,
      H.norm,← sq,div_pow]
  have vec : port A w v i + port A w v j + port A w v l = 0 := by
    unfold port
    rw [← add_div,← add_div,← mul_add,← mul_add,← map_add,← map_add,bal,map_zero,
      mul_zero,zero_div]
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) H.best.atLeastThree)
  have tips := (tip H.best o H.sites a).sub (tip H.best o H.sites c)
  rw [add_sub_add_right_eq_sub] at tips
  have rad : radius (port A w v i) = ((Fintype.card J-1 : ℕ):ℝ) := by
    rcases port_sign m w with e|e
    · rw [e];exact H.sat _
    rw [e,symmetric];exact H.sat _
  have e : 4*normSq (port A w v i)=3*((Fintype.card J-1 : ℕ):ℝ)^2 := by
    rw [n i m,H.eq,mul_right_comm h d, mul_div_cancel_right₀ _ H.pos.ne',mul_pow,h_sq];ring
  have nn : 0 < Fintype.card J-1 := by have := H.best.atLeastThree;omega
  have div := even_diff rad nn e ((n i m).trans (n j a.2.1).symm)
    ((n i m).trans (n l c.2.1).symm) vec tips
  exact integral_pair rfl rfl (mass_interval H.best H.inj H.sites (fun e => (H.sat e).le) nv a)
    (mass_interval H.best H.inj H.sites (fun e => (H.sat e).le) nv c) div

end Sharp

end GP.Chroma.Equality.Ordinary
end

/-! In the ordinary equality case all three branches at a junction have odd population. -/

noncomputable section
namespace GP.Chroma.Equality.Ordinary
open Finset Poly Complex Hex Spectrum
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

variable {d : ℝ}
namespace Sharp
variable (H : Sharp A w b d)
include H

lemma branch (nv : v ∉ Set.range A.m) (s : BranchAt A v i S) :
    mass A S=1/3 ∧ population A S%2=1 := by
  obtain ⟨a,c,e,ac,ae,ce,ar,bal,_⟩ := H.best.triple nv
  obtain ⟨B,h⟩ := exists_branch (v:=v) (e:=a) H.best (Net.mem_around.mp (by simp [ar]))
  obtain ⟨C,f⟩ := exists_branch (v:=v) (e:=c) H.best (Net.mem_around.mp (by simp [ar]))
  obtain ⟨D,z⟩ := exists_branch (v:=v) (e:=e) H.best (Net.mem_around.mp (by simp [ar]))
  obtain ⟨pop,_,ms⟩ := three_masses H.best nv ac ae ce ar h f z
  obtain ⟨m1,p1⟩ := H.compare nv h.2.1 f z bal
  obtain ⟨m2,p2⟩ := H.compare nv f.2.1 z h (by rw [add_comm,← add_assoc]; exact bal)
  obtain ⟨n,hn⟩ := H.odd
  have t := Net.mem_around.mpr s.2.1
  rw [ar,mem_insert,mem_insert,mem_singleton] at t
  rcases t with rfl|rfl|rfl
  · rw [branch_unique s h]; exact ⟨by linarith only [m1,m2,ms],by omega⟩
  · rw [branch_unique s f]; exact ⟨by linarith only [m1,m2,ms],by omega⟩
  · rw [branch_unique s z]; exact ⟨by linarith only [m1,m2,ms],by omega⟩

lemma strict_mass (nv : v ∉ Set.range A.m) (s : BranchAt A v i S) :
    0 < mass A S ∧ mass A S < 1 := by
  rw [(H.branch nv s).1]
  norm_num

/-- The populations on opposite sides of an internal edge would both be odd. -/
lemma end_leaf (nv : v ∉ Set.range A.m) (t : A.N.Touch v i) :
    ∃ o : J, A.N.Touch (A.m o) i ∧ len A i=2*h*d/3 := by
  obtain ⟨x,ne,tx⟩ := other_end H.best t
  have terminal : x ∈ Set.range A.m := by
    by_contra nx
    obtain ⟨S,s⟩ := exists_branch H.best t
    obtain ⟨U,u⟩ := exists_branch H.best tx
    have p := (H.branch nv s).2
    have q := (H.branch nx u).2
    have sum := (opposite H.best ne nv nx s u).1
    obtain ⟨m,r⟩ := H.odd
    omega
  obtain ⟨o,rfl⟩ := terminal
  obtain ⟨s,p,sh⟩ := leaf_branch H.best nv t o tx
  have b := (H.branch nv s).1
  rw [mass,p,Nat.cast_one,sh] at b
  have pos := length_pos H.best
  field_simp at b
  have pn : 0 < ((Fintype.card J-1 : ℕ):ℝ) := Nat.cast_pos.mpr (by have := H.best.atLeastThree;omega)
  refine ⟨o,tx, mul_left_cancel₀ pn.ne' ?_⟩
  linarith only [b,H.eq]

lemma arm (nv : v ∉ Set.range A.m) (t : A.N.Touch v i)
    (o : J) (m : A.N.Touch (A.m o) i) (l : len A i=2*h*d/3) :
    p (k o)-draw A v = (2*h*d/3) • rays A v i := by
  have e := Hex.far t m (fun e => nv ⟨o,e.symm⟩)
  have ll : len A i = ‖p (k o)-draw A v‖ := by
    have a : A.N.Joins i v (A.m o) := by
      unfold Net.Joins
      unfold Net.Touch at t m
      grind
    rw [H.best.straight,Net.δ_apply]
    rcases a with ⟨x,y⟩|⟨x,y⟩ <;> rw [x,y,drawn_mark]
    exact norm_sub_rev _ _
  rw [rays,e,drawn_mark,heading,← l,← ll,← mul_smul,mul_inv_cancel₀ (H.best.positive i).ne',one_smul]

lemma side (nv : v ∉ Set.range A.m) (t : A.N.Touch v i) (u : A.N.Touch v j)
    (o r : J) (m : A.N.Touch (A.m o) i) (l : len A i=2*h*d/3)
    (n : A.N.Touch (A.m r) j) (q : len A j=2*h*d/3)
    (ang : inner ℝ (rays A v i) (rays A v j) = -(1/2)) :
    ‖p (k r)-p (k o)‖ = d := by
  have sq : ‖p (k r)-p (k o)‖^2=d^2 := by
    rw [norm_sub_rev (p (k r)), ← sub_sub_sub_cancel_right (p (k o)) (p (k r)) (draw A v),
        H.arm nv t o m l,H.arm nv u r n q,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,
        sq_abs,norm_sub_sq_real,H.best.unit_ray t,H.best.unit_ray u,ang]
    linear_combination (4*d^2/3) * h_sq
  nlinarith only [sq,H.pos,norm_nonneg (p (k r)-p (k o))]

/-- The entire terminal set is the set of three neighbors of one junction. -/
lemma tripod : ∃ a b c : J, Equilateral (p (k a)) (p (k b)) (p (k c)) d ∧
    ∀ o : J, o=a ∨ o=b ∨ o=c := by
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) H.best.atLeastThree)
  obtain ⟨i,m⟩ := H.best.barrier.incidence (A.m o)
  obtain ⟨x,ne,t⟩ := other_end H.best m
  have nv : x ∉ Set.range A.m := by
    rintro ⟨j,rfl⟩
    apply H.best.barrier.no_pair i
    change loc A (A.N.src i) ∈ Set.range D.mark ∧ loc A (A.N.dst i) ∈ Set.range D.mark
    have e : A.N.Joins i (A.m o) (A.m j) := by
      unfold Net.Joins
      change A.N.Touch (A.m o) i at m
      unfold Net.Touch at m t
      grind
    rcases e with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c,at_mark,at_mark] <;> exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  obtain ⟨i,j,l,ij,il,jl,ar,_,ab,ac,bc⟩ := H.best.triple nv
  have ti : A.N.Touch x i := Net.mem_around.mp (by simp [ar])
  have tj : A.N.Touch x j := Net.mem_around.mp (by simp [ar])
  have tl : A.N.Touch x l := Net.mem_around.mp (by simp [ar])
  obtain ⟨a,ma,la⟩ := H.end_leaf nv ti
  obtain ⟨b,mb,lb⟩ := H.end_leaf nv tj
  obtain ⟨c,mc,lc⟩ := H.end_leaf nv tl
  have tri : Equilateral (p (k a)) (p (k b)) (p (k c)) d :=
    ⟨H.side nv ti tj a b ma la mb lb ab, H.side nv ti tl a c ma la mc lc ac,
      (norm_sub_rev _ _).trans (H.side nv tj tl b c mb lb mc lc bc)⟩
  refine ⟨a,b,c,tri,?_⟩
  obtain ⟨s,ps,_⟩ := leaf_branch H.best nv ti a ma
  obtain ⟨u,pu,_⟩ := leaf_branch H.best nv tj b mb
  obtain ⟨r,pr,_⟩ := leaf_branch H.best nv tl c mc
  have pop := (three_masses H.best nv ij il jl ar s u r).1
  rw [ps,pu,pr] at pop
  have ne (i j : J) (z : ‖p (k i)-p (k j)‖=d) : j≠i := by
    rintro rfl
    rw [sub_self,norm_zero] at z
    exact H.pos.ne z
  have eq : ({a,b,c} : Finset J) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_univ,card_insert_of_notMem (by simp [ne _ _ tri.ab,ne _ _ tri.ac]),
      card_pair (ne _ _ tri.bc).symm]
    omega
  intro y
  have m : y ∈ ({a,b,c} : Finset J) := eq.symm ▸ mem_univ y
  simpa only [mem_insert,mem_singleton] using m

end Sharp

end GP.Chroma.Equality.Ordinary
end

/-! The full case of equality in the ordinary planar bound. -/

noncomputable section
namespace GP.Chroma.Equality.Ordinary
open Finset Poly Complex Hex Spectrum
open scoped Classical ComplexConjugate

variable {J : Type} [Fintype J] {P : J → Plane}

lemma ordinary_lower (P : J → Plane) (o : J) : h * (planar P).M ≤ optimum P := by
  have law := plane_laws P
  obtain ⟨W,m,c⟩ := Marked.M_exists (Z := planar P) law o
  rw [optimum, Fee.value_eq (d := (planar P).dist) o (fun _ _ => law.nn _ _) m (spanTree o W), ← c]
  let x := W.val.wt (planar P).dist
  change h * ∑ i, x i ≤ Fee.charge x
  have pos : 0 ≤ ∑ i, x i := sum_nonneg fun _ _ => law.nn _ _
  have q := Fee.sq_cost (∑ i, x i) (sortedAlt x)
  unfold Fee.charge
  apply (sq_le_sq₀ (mul_nonneg h_pos.le pos) (Fee.pos _ _)).mp
  rw [mul_pow,h_sq]
  linarith only [q,sq_nonneg (sortedAlt x)]

lemma grid_cost {d : ℝ} (inj : Function.Injective P) (o : J) (grid : Grid P d) :
    (planar P).M = ((Fintype.card J-1 : ℕ):ℝ) * d := by
  obtain ⟨W,m,c⟩ := Marked.M_exists (Z := planar P) (plane_laws P) o
  have a := grid.mst inj o m (spanTree o W)
  rw [← c]
  calc
    _ = ∑ _ : Fin (Fintype.card J-1), d := sum_congr rfl (fun i _ => a i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma grid_odd {d : ℝ} (inj : Function.Injective P) (many : 3 ≤ Fintype.card J)
    (o : J) (grid : Grid P d) (eq : optimum P = h*d*((Fintype.card J-1 : ℕ):ℝ)) :
    Odd (Fintype.card J) := by
  have z : (Fintype.card J-1)%2 = 0 := by
    by_contra ne
    have y : (Fintype.card J-1)%2 = 1 := by omega
    have a := grid.formula inj o
    rw [y,Nat.cast_one,one_mul] at a
    have c := Fee.sq_cost (((Fintype.card J-1 : ℕ):ℝ) * d) d
    rw [← a,eq,mul_pow,mul_pow,h_sq] at c
    linarith only [c,pow_pos grid.pos 2]
  exact ⟨(Fintype.card J-1)/2,by omega⟩

set_option maxHeartbeats 600000 in
theorem full_only_three (inj : Function.Injective P) (many : 3 ≤ Fintype.card J)
    {T : Network (planar P)} (red : T.Reduced)
    (leaves : ∀ j : J, T.N.deg (T.m j) = 1) (eq : h*(planar P).M=T.length) :
    ∃ (d : ℝ) (a b c : J), 0 < d ∧ Equilateral (P a) (P b) (P c) d ∧
      ∀ o : J, o=a ∨ o=b ∨ o=c := by
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  have cost : T.length = optimum P :=
    (eq.symm.le.trans (ordinary_lower P o)).antisymm
      ((lower inj o).trans (Marked.S_le (plane_laws P) T))
  have exp := enclose inj many red leaves cost
  obtain ⟨d,grid⟩ := exp.grid
  have val : optimum P = h*d*((Fintype.card J-1 : ℕ):ℝ) := by
    rw [← cost,← eq,grid_cost inj o grid]
    ring
  obtain ⟨I,fi,D,p,_,_,k,A,m⟩ := exp
  have g : Best A := ⟨m.placed,m.clean,m.many⟩
  have coords (j) : p (k j) = P j := by
    have a := m.coords j
    rw [proj_mark] at a
    exact a
  obtain ⟨w,b,n,lp⟩ := grid.coords
  have sites (j) : Lattice ((xy (p (k j)) - b)/w) := by rw [coords];exact lp j
  have win : w ≠ 0 := by
    intro e
    have h := (pow_pos grid.pos 2).trans_eq n.symm
    simp [e] at h
  have inj' : Function.Injective (fun i => (xy (p (k i))-b)/w) := by
    intro i l c
    have a := sub_left_inj.mp ((div_left_inj₀ win).mp c)
    exact inj (by rw [← coords,← coords];exact xy_inj a)
  have sq : 4*(A.length/d)^2 = 3*((Fintype.card J-1 : ℕ):ℝ)^2 := by
    rw [m.value,val,mul_right_comm h d,mul_div_cancel_right₀ _ grid.pos.ne',mul_pow,h_sq]
    ring
  have H : Sharp A w b d := ⟨g,grid_odd inj many o grid val,grid.pos,inj',sites,n,
    m.value.trans val,saturated g o inj' sites n sq⟩
  obtain ⟨a,b,c,t,all⟩ := H.tripod
  refine ⟨d,a,b,c,grid.pos,?_,all⟩
  simpa only [coords] using t

end GP.Chroma.Equality.Ordinary
end
