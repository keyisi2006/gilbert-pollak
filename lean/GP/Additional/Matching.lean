module

public import GP.Additional.Quantization
public import GP.Equality.Junction

/-!
# A matching at the junctions and a frame for the terminals
-/

@[expose] public section

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Complex Poly
open scoped Classical ComplexConjugate

lemma projected (u v : ℂ) (s t : ℝ) :
    X (↑s*u-↑t*v) = s*X u-t*X v ∧ Y (↑s*u-↑t*v) = s*Y u-t*Y v ∧
    Z (↑s*u-↑t*v) = s*Z u-t*Z v := by
  have y : Y (↑s*u-↑t*v) = s*Y u-t*Y v := by
    simp only [Y,sub_im,mul_im,ofReal_re,ofReal_im]; ring
  have x : X (↑s*u-↑t*v) = s*X u-t*X v := by
    unfold X
    rw [y]
    simp only [sub_re,mul_re,ofReal_re,ofReal_im];ring
  exact ⟨x,y,by unfold Z;rw [x,y];ring⟩

lemma balanced {u v w : ℂ} (h : u+v+w=0) :
    X u+X v+X w=0 ∧ Y u+Y v+Y w=0 ∧ Z u+Z v+Z w=0 := by
  have e := congrArg Complex.im h
  have f := congrArg Complex.re h
  simp only [add_im,add_re,zero_re,zero_im] at e f
  have y : Y u+Y v+Y w=0 := by rw [Y,Y,Y,← add_div,← add_div,e,zero_div]
  exact ⟨by unfold X;linarith,y,by unfold Z X;linarith⟩

lemma focus {u v w : ℂ} {n : ℕ} {s t : ℝ} (a : Aligned u n)
    (uv : normSq u = normSq v) (uw : normSq u = normSq w) (bal : u+v+w=0)
    (i : Lattice (↑s*v-↑t*w)) :
    ∃ b c : ℝ, |b+c|=n ∧ |b-c|=1 ∧ ∃ j : ℤ, s*b-t*c=j := by
  obtain ⟨x,y,z⟩ := balanced bal
  obtain ⟨a1,a2,a3⟩ := forms u
  obtain ⟨b1,b2,b3⟩ := forms v
  obtain ⟨c1,c2,c3⟩ := forms w
  obtain ⟨j,k,l,m,r⟩ := int_coord i
  obtain ⟨p,q,f⟩ := projected v w s t
  rcases a with ⟨h,d⟩|⟨h,d⟩|⟨h,d⟩
  · refine ⟨X v,X w,by rw [show X v+X w= -X u by linarith,abs_neg,h],
      contrast (y := Y v-Z v) (z := Y w-Z w) d x (by linarith only [y,z]) (a1.symm.trans ?_) (a1.symm.trans ?_),
      j,p.symm.trans l⟩
    · rw [uv,b1]
    rw [uw,c1]
  · refine ⟨Y v,Y w,by rw [show Y v+Y w= -Y u by linarith,abs_neg,h],
      contrast (y := Z v-X v) (z := Z w-X w) d y (by linarith only [x,z]) (a2.symm.trans ?_) (a2.symm.trans ?_),
      k,q.symm.trans m⟩
    · rw [uv,b2]
    rw [uw,c2]
  refine ⟨Z v,Z w,by rw [show Z v+Z w= -Z u by linarith,abs_neg,h],
    contrast (y := X v-Y v) (z := X w-Y w) d z (by linarith only [x,y]) (a3.symm.trans ?_) (a3.symm.trans ?_),
    -j-k,by push_cast;exact f.symm.trans r⟩
  · rw [uv,b3]
  rw [uw,c3]

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

lemma round_pair {x y : ℝ} {p q n : ℕ} {s t b c : ℝ}
    (small : |x| < 1) (ys : 0 < y) (yl : y < 1)
    (sum : y = s+t) (diff : x = (p:ℝ)-q-n*(s-t))
    (plus : |b+c|=n) (minus : |b-c|=1) {j : ℤ} (val : s*b-t*c=j) :
    |x| = if (p+q)%2 = 0 then y else 1-y := by
  have e : ∃ r : ℤ, r%2=((p+q:ℕ):ℤ)%2 ∧ |x-r|=y := by
    have f : (s-t)*(b+c)+y*(b-c)=2*(j:ℝ) := by rw [sum,← val];ring
    have h : |y*(b-c)|=y := by rw [abs_mul,abs_of_pos ys,minus,mul_one]
    rcases le_total 0 (b+c) with l|l
    · rw [abs_of_nonneg l] at plus
      rw [plus] at f
      refine ⟨(p:ℤ)-q-2*j,by omega,?_⟩
      push_cast
      rwa [show x-((p:ℝ)-q-2*j)=y*(b-c) by linarith]
    rw [abs_of_nonpos l] at plus
    rw [show b+c= -(n:ℝ) by linarith] at f
    refine ⟨(p:ℤ)-q+2*j,by omega,?_⟩
    push_cast
    rwa [show x-((p:ℝ)-q+2*j)= -(y*(b-c)) by linarith,abs_neg]
  obtain ⟨r,m,h⟩ := e
  have u := abs_lt.mp small
  have v := abs_lt.mp (h.trans_lt yl)
  have a : -2 < r := by exact_mod_cast (show (-2:ℝ) < r by linarith)
  have d : r < 2 := by exact_mod_cast (show (r:ℝ) < 2 by linarith)
  split
  · rw [show r=0 by omega,Int.cast_zero,sub_zero] at h
    exact h
  rcases (show r= -1 ∨ r=1 by omega) with rfl|rfl
  · rw [Int.cast_neg,Int.cast_one,abs_of_pos (by linarith : 0 < x - -1)] at h
    rw [abs_of_neg (by linarith : x < 0)]
    linarith
  rw [Int.cast_one,abs_of_neg (by linarith : x-1 < 0)] at h
  rw [abs_of_pos (by linarith : 0 < x)]
  linarith

lemma triples {x y z a b c : ℝ} (pa : 0 < a) (pb : 0 < b) (pc : 0 < c)
    (u : |x-y|=a+b) (v : |y-z|=b+c) (w : |z-x|=c+a) : False := by
  have t {a b : ℝ} (h : |a|=b) : a=b ∨ a= -b := by
    rcases le_total 0 a with e|e
    · exact Or.inl ((abs_of_nonneg e).symm.trans h)
    exact Or.inr (by rw [abs_of_nonpos e] at h;linarith)
  have r := t u
  have s := t v
  have d := t w
  grind

end GP.Chroma.Equality.Hex
end

/-! Every trivalent vertex has exactly one branch containing an even number
of terminals. As the complementary branch has the same parity, these
branches select a matching of the interior vertices. -/

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

def Difference (A : Network (space D p k)) (S U : Finset A.E) : Prop :=
  |mass A S-mass A U| = if (population A S+population A U)%2=0
    then share A S + share A U else 1-(share A S + share A U)

lemma difference (g : Best A) (nv : v ∉ Set.range A.m) (o : J)
    (site : ∀ i, Lattice ((xy (p (k i))-b)/w))
    (align : ∀ i, Aligned (axis A w i) (Fintype.card J-1))
    (bounds : ∀ i S, BranchAt A v i S → 0 < mass A S ∧ mass A S < 1)
    (a : BranchAt A v i S) (c : BranchAt A v j U) (d : BranchAt A v l R)
    (sum : share A S + share A U + share A R = 1)
    (bal : rays A v i + rays A v j + rays A v l=0) : Difference A U R := by
  have n (i : A.E) (m : A.N.Touch v i) :
      normSq (port A w v i) = A.length^2 / normSq w := by
    rw [port,normSq_div,normSq_mul,normSq_ofReal,xy_sq,g.unit_ray m,one_pow,mul_one,sq]
  have vec : port A w v i + port A w v j + port A w v l = 0 := by
    unfold port
    rw [← add_div,← add_div,← mul_add,← mul_add,← map_add,← map_add,bal,map_zero,
      mul_zero,zero_div]
  have f := (tip g o site c).sub (tip g o site d)
  rw [add_sub_add_right_eq_sub] at f
  have al : Aligned (port A w v i) (Fintype.card J-1) := by
    rcases port_sign a.2.1 w with e|e
    · rw [e];exact align _
    rw [e];exact sign_align (align _)
  obtain ⟨r,t,plus,minus,m,k⟩ := focus al ((n _ a.2.1).trans (n _ c.2.1).symm)
    ((n _ a.2.1).trans (n _ d.2.1).symm) vec f
  have y := bounds _ _ c
  have z := bounds _ _ d
  have x := (proper_share g nv a).1
  unfold Difference
  refine round_pair (abs_lt.mpr ⟨by linarith,by linarith⟩)
    (add_pos (proper_share g nv c).1 (proper_share g nv d).1)
    (by linarith only [x,sum]) rfl ?_ plus minus k
  unfold mass
  ring

def Paired (A : Network (space D p k)) : Prop :=
  ∀ v, v ∉ Set.range A.m →
    ∃ i j l : A.E, ∃ S U R : Finset A.E,
      i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ A.N.around v = {i,j,l} ∧
      BranchAt A v i S ∧ BranchAt A v j U ∧ BranchAt A v l R ∧
      Difference A S U ∧ Difference A U R ∧ Difference A R S ∧
      population A S % 2 + population A U % 2 + population A R % 2 = 2

theorem paired (g : Best A) (o : J) (even : Even (Fintype.card J))
    (site : ∀ i, Lattice ((xy (p (k i))-b)/w))
    (align : ∀ i, Aligned (axis A w i) (Fintype.card J-1))
    (bounds : ∀ v, v ∉ Set.range A.m → ∀ i S, BranchAt A v i S → 0 < mass A S ∧ mass A S < 1) :
    Paired A := by
  intro v nv
  obtain ⟨i,j,l,ij,il,jl,ar,bal,_⟩ := g.triple nv
  obtain ⟨S,s⟩ := exists_branch (v := v) (e := i) g (Net.mem_around.mp (by simp [ar]))
  obtain ⟨U,u⟩ := exists_branch (v := v) (e := j) g (Net.mem_around.mp (by simp [ar]))
  obtain ⟨R,r⟩ := exists_branch (v := v) (e := l) g (Net.mem_around.mp (by simp [ar]))
  obtain ⟨pop,sum,_⟩ := three_masses g nv ij il jl ar s u r
  have x := difference g nv o site align (bounds v nv) r s u
    (by linarith only [sum]) (by rw [add_assoc,add_comm];exact bal)
  have y := difference g nv o site align (bounds v nv) s u r sum bal
  have z := difference g nv o site align (bounds v nv) u r s
    (by linarith only [sum]) (by rw [add_comm,← add_assoc];exact bal)
  refine ⟨i,j,l,S,U,R,ij,il,jl,ar,s,u,r,x,y,z,?_⟩
  obtain ⟨m,hm⟩ := even
  by_contra ne
  unfold Difference at x y z
  rw [ite_eq_left (show (population A S + population A U)%2 = 0 by omega)] at x
  rw [ite_eq_left (show (population A U + population A R)%2 = 0 by omega)] at y
  rw [ite_eq_left (show (population A R + population A S)%2 = 0 by omega)] at z
  exact triples (proper_share g nv s).1 (proper_share g nv u).1 (proper_share g nv r).1 x y z

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly
open scoped Classical

/-- A set of tree edges meets every Steiner vertex exactly once
and is disjoint from all terminals. -/
def Matched {Z : Marked} (T : Network Z) : Prop :=
  ∃ C : Finset T.E, (∀ i e, T.N.Touch (T.m i) e → e ∉ C) ∧
    ∀ v, v ∉ Set.range T.m → ∃! e, T.N.Touch v e ∧ e ∈ C

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {S U : Finset A.E}

theorem Hex.Paired.matched (p : Hex.Paired A) (g : Best A)
    (even : Even (Fintype.card J)) : Matched A := by
  let C := univ.filter fun j : A.E => ∃ x, x ∉ Set.range A.m ∧
    ∃ S : Finset A.E, BranchAt A x j S ∧ population A S % 2 = 0
  have test {x : A.V} {j : A.E} {R : Finset A.E} (nx : x ∉ Set.range A.m)
      (r : BranchAt A x j R) : j ∈ C ↔ population A R % 2 = 0 := by
    constructor
    · intro m
      obtain ⟨_,y,ny,S,s,h⟩ := mem_filter.mp m
      by_cases eq : x=y
      · subst y
        rw [branch_unique r s];exact h
      have eqn := (opposite g eq nx ny r s).1
      obtain ⟨n,k⟩ := even
      omega
    exact fun h => mem_filter.mpr ⟨mem_univ _,x,nx,R,r,h⟩
  refine ⟨C,?_,?_⟩
  · intro i j a m
    obtain ⟨_,x,nx,S,s,h⟩ := mem_filter.mp m
    obtain ⟨r,one,_⟩ := leaf_branch g nx s.2.1 i a
    rw [branch_unique s r,one] at h
    omega
  intro x nx
  obtain ⟨i,j,l,S,U,R,ij,il,jl,ar,s,u,r,_,_,_,count⟩ := p x nx
  have hit (a : A.E) (h : A.N.Touch x a) : a=i ∨ a=j ∨ a=l := by
    simpa only [ar,mem_insert,mem_singleton] using Net.mem_around.mpr h
  have ti := test nx s
  have tj := test nx u
  have tl := test nx r
  rcases (show (i ∈ C ∧ j ∉ C ∧ l ∉ C) ∨ (j ∈ C ∧ i ∉ C ∧ l ∉ C) ∨
      (l ∈ C ∧ i ∉ C ∧ j ∉ C) by rw [ti,tj,tl];omega) with h|h|h
  · exact ⟨i,⟨s.2.1,h.1⟩,fun a m => (hit a m.1).resolve_right (by grind)⟩
  · refine ⟨j,⟨u.2.1,h.1⟩,fun a m => ?_⟩
    have := hit a m.1
    grind
  refine ⟨l,⟨r.2.1,h.1⟩,fun a m => ?_⟩
  have := hit a m.1
  grind

end GP.Chroma.Equality
end

/-! Projection of the sharp tree to the actual Euclidean plane. There is one
common lattice and one minimum tree for both the angle and the length tests. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Complex Poly Spectrum
open scoped Classical ComplexConjugate
variable {J : Type} [Fintype J] {P : J → Plane} {L d : ℝ}

/-- All quantities in this statement are measured in the original plane. -/
def Frame (P : J → Plane) (d L : ℝ) : Prop :=
  ∃ (w b : ℂ) (T : Network (planar P)), normSq w = d^2 ∧
    (∀ j, Lattice ((xy (P j)-b)/w)) ∧
    T.length = L ∧ T.Reduced ∧ (∀ i : J, T.N.deg (T.m i) = 1) ∧
    (∀ v, v ∉ Set.range T.m → T.N.deg v = 3) ∧ Matched T ∧
    ∀ e, let u := (L:ℂ) * xy (heading (T.N.δ Plane T.p e)) / w
         let a := T.N.wt T.dist e
         0 < a ∧ ((Fintype.card J-1 : ℕ):ℝ) * a < L ∧
           (∃ j : ℤ, a * L = j * d^2) ∧ Lattice u ∧ Hex.Aligned u (Fintype.card J-1)

theorem FractionalTree.frame (f : FractionalTree P d L) (inj : Function.Injective P)
    (even : Even (Fintype.card J)) (hd : 0 < d) (eq : 4*(L/d)^2 = 3*((Fintype.card J-1 : ℕ):ℝ)^2+1) :
    Frame P d L := by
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
  have win : w ≠ 0 := by
    intro e
    have h := (pow_pos hd 2).trans_eq n.symm
    simp [e] at h
  have inj' : Function.Injective (fun i => (xy (p (k i))-b)/w) := by
    intro i l c
    have a := sub_left_inj.mp ((div_left_inj₀ win).mp c)
    have z : xy (p (k i)-p (k l)) = 0 := by rw [map_sub,a,sub_self]
    have s := xy_sq (p (k i)-p (k l))
    rw [z,map_zero,coords,coords] at s
    exact inj (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp s.symm)))
  have align := Hex.aligned g o inj' lp n eq
  have pair : Hex.Paired A := by
    refine Hex.paired g o even lp align ?_
    intro v nv e S s
    obtain ⟨_,_,a,z,_⟩ := cuts v nv e S s
    exact ⟨a,z⟩
  refine ⟨w,b,T,n,fun i => by rw [← coords];exact lp i,
    sum_congr rfl (fun i _ => t i),r,g.leaves,fun _ m => g.degree m,pair.matched g even,?_⟩
  intro e
  obtain ⟨le,j,q⟩ := edge_limit g lim ⟨j,hj⟩ e
  have pos := length_pos g
  field_simp at q
  exact ⟨(g.positive e).trans_eq (t e).symm,by rw [t];exact le,
    ⟨j,by rw [t];exact q.trans (mul_comm _ _)⟩,
    (Hex.axial g o lp n e).1,align e⟩

end GP.Chroma.Equality

namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality SimpleGraph
open scoped Classical

theorem even_frame {P : Finset Point} (many : 4 ≤ P.card) (even : Even P.card)
    {G : SimpleGraph P} (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    {k : ℕ} {f : Fin k ≃ G.edgeFinset} (order : Antitone (side G ∘ f))
    (eq : 4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2) :
    Frame (Subtype.val : P → Point) (alt (side G ∘ f)) (S P) := by
  obtain ⟨hd,_,c,a,_⟩ := even_equality many even tree minimizes order eq
  apply a.frame Subtype.val_injective (by simpa only [Fintype.card_coe] using even) hd
  have fm : M P = ((Fintype.card P - 1 : ℕ) : ℝ) * alt (side G ∘ f) := by
    rw [← minimizes,length,← sum_coe_sort G.edgeFinset _]
    change (∑ i : G.edgeFinset, side G i) = _
    have n : Fintype.card G.edgeFinset = Fintype.card P - 1 := by
      rw [Fintype.card_coe G.edgeFinset,Fintype.card_coe P]
      have h := tree.card_edgeFinset
      rw [Fintype.card_coe] at h
      omega
    simp only [c,sum_const,card_univ,nsmul_eq_mul,n]
  rw [fm] at eq
  rw [div_pow,← mul_div_assoc,div_eq_iff (pow_pos hd 2).ne']
  rw [eq]
  ring

end Check
end
