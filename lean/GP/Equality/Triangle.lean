module

public import GP.Equality.Junction

/-!
# Parity, the virtual triangle and contacts between neighboring tiles
-/

@[expose] public section

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {f g r F G R : Axis} {u v z x : ℂ} {n : ℕ}

def six (f g r : Axis) := ({f,g,r,-f,-g,-r} : Finset Axis)

lemma Chart.axes (a : Chart f g r) : six f g r = six ax ay az := by
  induction a with
  | base => rfl
  | turn _ ih | flip _ ih | rev _ ih =>
    rw [← ih]
    ext p
    simp only [six,mem_insert,mem_singleton,neg_neg]
    tauto

lemma Along.unique (h : 1 < (n:ℝ)) (a : Along n u f g r) (b : Along n u F G R) :
    F=f ∧ G=g ∧ R=r := by
  have e := a.1.axes.trans b.1.axes.symm
  have m : F ∈ six f g r ∧ G ∈ six f g r ∧ R ∈ six f g r := by rw [e];simp [six]
  simp only [six,mem_insert,mem_singleton] at m
  obtain ⟨_,a1,a2,a3⟩ := a
  obtain ⟨_,b1,b2,b3⟩ := b
  obtain ⟨p,q,t⟩ := m
  constructor
  · clear q t
    rcases p with a|a|a|a|a|a <;> rw [a] at b1 <;> (try simp only [LinearMap.neg_apply] at b1) <;> first | exact a | linarith
  constructor
  · rcases q with a|a|a|a|a|a <;> rw [a] at b2 <;> (try simp only [LinearMap.neg_apply] at b2) <;> first | exact a | linarith
  rcases t with a|a|a|a|a|a <;> rw [a] at b3 <;> (try simp only [LinearMap.neg_apply] at b3) <;> first | exact a | linarith

lemma Along.reverse (a : Along n u f g r) : Along n (-u) (-f) (-g) (-r) :=
  ⟨a.1.rev,by simpa using a.2⟩

lemma Along.turns (a : Along n u f g r) (s : u+v+z=0)
    (q : normSq u=normSq v) (p : normSq u=normSq z) :
    (Along n v g r f ∧ Along n z r f g) ∨ (Along n z g r f ∧ Along n v r f g) := by
  obtain ⟨d,i,j,k⟩ := a
  have t (m : Axis) : m u+m v+m z=0 := by rw [← map_add,← map_add,s,map_zero]
  have A := t f
  have B := t g
  have C := t r
  have e := (d.sq u).symm.trans ((congrArg (4*·) q).trans (d.sq v))
  have m := (d.sq u).symm.trans ((congrArg (4*·) p).trans (d.sq z))
  have one : g u-r u=1 := by linarith
  have c := contrast (x:=g u-r u) (y:=g v-r v) (z:=g z-r z)
    (by rw [one,abs_one]) A (by linarith) e m
  have b : 3*f u*(f v-f z)+((g v-r v)-(g z-r z))=0 := by
    rw [← show (g u-r u)*((g v-r v)-(g z-r z)) = (g v-r v)-(g z-r z) by rw [one,one_mul]]
    linear_combination e-m + 3*(f v-f z)*A + (g v-r v-(g z-r z))*(B-C)
  have l := d.total v
  rcases le_total (f v) (f z) with ch|ch
  · rw [abs_of_nonpos (sub_nonpos.mpr ch)] at c
    rw [show f v-f z= -1 by linarith] at b
    left
    exact ⟨⟨d.turn,by linarith,by linarith,by linarith⟩,⟨d.turn.turn,by linarith,by linarith,by linarith⟩⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ch)] at c
  rw [c] at b
  right
  exact ⟨⟨d.turn,by linarith,by linarith,by linarith⟩,⟨d.turn.turn,by linarith,by linarith,by linarith⟩⟩

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {f g r F G R : Axis} {u v z x : ℂ} {n : ℕ}

structure Tile where
  a : ℂ
  b : ℂ
  c : ℂ
  deriving DecidableEq

namespace Tile
variable {T W : Tile} {a b c d e l : ℝ}

def rot (T : Tile) : Tile := ⟨T.b,T.c,T.a⟩
def pts (T : Tile) := ({T.a,T.b,T.c} : Finset ℂ)
def left (T : Tile) : Tile := ⟨T.b,T.a,T.a+T.b-T.c⟩
def right (T : Tile) : Tile := ⟨T.c,T.a+T.c-T.b,T.a⟩
def Unit (T : Tile) : Prop :=
  normSq (T.a-T.c)=1 ∧ normSq (T.b-T.c)=1 ∧ normSq (T.a-T.b)=1

def At (T : Tile) (f g r : Axis) (a b c : ℝ) :=
  f T.a=a+1 ∧ g T.a=b ∧ r T.a=c ∧
  f T.b=a ∧ g T.b=b+1 ∧ r T.b=c ∧
  f T.c=a ∧ g T.c=b ∧ r T.c=c+1

lemma At.rot (h : T.At f g r a b c) : T.rot.At g r f b c a := by
  simp only [At,Tile.rot] at *
  tauto

lemma At.exists_tile (h : Chart f g r) (s : a+b+c= -1) : ∃ T : Tile, T.At f g r a b c := by
  obtain ⟨x,px⟩ := h.onto (a:=a+1) (b:=b) (c:=c) (by linarith)
  obtain ⟨y,py⟩ := h.onto (a:=a) (b:=b+1) (c:=c) (by linarith)
  obtain ⟨z,pz⟩ := h.onto (a:=a) (b:=b) (c:=c+1) (by linarith)
  exact ⟨⟨x,y,z⟩,px.1,px.2.1,px.2.2,py.1,py.2.1,py.2.2,pz⟩

lemma At.eq (h : Chart f g r) (p : T.At f g r a b c) (q : W.At f g r a b c) : T=W := by
  obtain ⟨x,y,z,j,k,l,s,t,u⟩ := p
  obtain ⟨X,Y,Z,J,K,L,S,U,V⟩ := q
  have e := h.ext (x.trans X.symm) (y.trans Y.symm) (z.trans Z.symm)
  have m := h.ext (j.trans J.symm) (k.trans K.symm) (l.trans L.symm)
  have n := h.ext (s.trans S.symm) (t.trans U.symm) (u.trans V.symm)
  cases T;cases W;congr

lemma At.unit (p : T.At f g r a b c) (h : Chart f g r) : T.Unit := by
  obtain ⟨x,y,z,j,k,l,s,t,u⟩ := p
  have q (d e : ℂ) : 4*normSq (d-e) =
      3*(f d-f e)^2+(g d-g e-(r d-r e))^2 := by
    rw [h.sq,map_sub f,map_sub g,map_sub r]
  have i := q T.a T.c
  have m := q T.b T.c
  have n := q T.a T.b
  rw [x,s,y,t,z,u] at i
  rw [j,s,k,t,l,u] at m
  rw [x,j,y,k,z,l] at n
  exact ⟨by linarith only [i],by linarith only [m],by linarith only [n]⟩

lemma At.left (p : T.At f g r a b c) :
    T.left.At (-f) (-g) (-r) (-a-1) (-b-1) (-c) := by
  obtain ⟨x,y,z,j,k,l,s,t,u⟩ := p
  simp only [At,Tile.left,LinearMap.neg_apply,map_add,map_sub,x,y,z,j,k,l,s,t,u]
  (repeat' apply And.intro) <;> first | trivial | ring

lemma At.right (p : T.At f g r a b c) :
    T.right.At (-f) (-g) (-r) (-a-1) (-b) (-c-1) := by
  obtain ⟨x,y,z,j,k,l,s,t,u⟩ := p
  simp only [At,Tile.right,LinearMap.neg_apply,map_add,map_sub,x,y,z,j,k,l,s,t,u]
  (repeat' apply And.intro) <;> first | trivial | ring

end Tile

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {f g r F G R : Axis} {u v z x : ℂ} {n : ℕ}
variable {T W : Tile} {a b c d e l m t s : ℝ}

def flag (p : ℕ) : ℝ := if p%2=0 then 1 else 0

lemma bits (p : ℕ) : flag p=0 ∨ flag p=1 := by unfold flag; split <;> simp

/-- If the first mass vanished, the other two shares would coincide.
The other two masses would then differ by an integer, hence coincide too.
The first share would have to be zero or one. -/
lemma strict_mass {p q r n : ℕ} {m b c t u v : ℝ}
    (hm : 0≤m ∧ m<1) (hb : 0≤b ∧ b<1) (hc : 0≤c ∧ c<1)
    (ht : 0<t ∧ t<1) (hu : 0<u ∧ u<1) (hv : 0<v ∧ v<1)
    (mb : b=q-(n:ℝ)*u) (mc : c=r-(n:ℝ)*v) (sum : m+b+c=1)
    (f : b-c+t=flag p) (g : c-m+u=flag q) (h : m-b+v=flag r) :
    0<m ∧ m<1 := by
  refine ⟨lt_of_le_of_ne hm.1 ?_, hm.2⟩
  intro zero
  have gu : flag q = 1 := (bits q).resolve_left (by linarith)
  have hv' : flag r = 0 := (bits r).resolve_right (by linarith)
  have uv : u = v := by linarith
  have bc := equal_residues hb hc ⟨(q:ℤ)-r, by rw [mb,mc,uv]; push_cast; ring⟩
  rcases bits p with e|e <;> linarith

lemma axis_tips (h : Along n u f g r) (L : Lattice (↑t*u+x)) :
    IntVal (f x+n*t) ∧ IntVal (g x+((1-(n:ℝ))*t)/2) ∧
    IntVal (r x+((-1-(n:ℝ))*t)/2) := by
  obtain ⟨k,y,z,w⟩ := h
  have p := k.whole L
  rw [← Complex.real_smul, map_add f,map_add g,map_add r,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,y] at p
  rw [← z,← w,show 2*g u*t/2=t*g u by ring,show 2*r u*t/2=t*r u by ring,
    add_comm, mul_comm (n:ℝ) t,add_comm (g x),add_comm (r x)]
  exact p

lemma integral_base {p : ℕ} (h : Along n u f g r) (L : Lattice (↑t*u+x))
    (mass : m=p-(n:ℝ)*t) : IntVal (f x-m) := by
  obtain ⟨i,v⟩ := (axis_tips h L).1
  exact ⟨i-p,by push_cast;linarith⟩

lemma integral_flag {p : ℕ} (h : Along n u f g r) (L : Lattice (↑t*u+x))
    (ib : IntVal (g x-b)) (ic : IntVal (r x-c)) (mass : m=p-(n:ℝ)*t)
    (sum : m+b+c=1) (hb : 0≤b ∧ b<1) (hc : 0≤c ∧ c<1) (ht : 0<t ∧ t<1) :
    b-c+t=flag p := by
  obtain ⟨_,⟨i,q⟩,j,w⟩ := axis_tips h L
  obtain ⟨i',q'⟩ := ib
  obtain ⟨j',w'⟩ := ic
  let k := i-i'-(j-j')
  have sk : b-c+t=k := by unfold k;push_cast;linarith
  have pk : i-i'+(j-j')=1-(p:ℤ) := by
    apply Int.cast_injective (α:=ℝ)
    push_cast
    linarith
  have low : -1<k := by exact_mod_cast (show (-1:ℝ)<k by linarith)
  have hi : k<2 := by exact_mod_cast (show (k:ℝ)<2 by linarith)
  rw [sk,flag]
  unfold k at *
  split
  · exact_mod_cast (show i-i'-(j-j')=1 by omega)
  exact_mod_cast (show i-i'-(j-j')=0 by omega)

/-- The first corner belongs to the specified branch. The following
two are ordered by the projections of its direction. -/
def Side (T : Tile) (n : ℕ) (x u : ℂ) (m t d : ℝ) : Prop :=
  ∃ (f g r : Axis) (b c : ℝ), Along n u f g r ∧
    T.At f g r (f x-m) (g x-b) (r x-c) ∧
    m+b+c=1 ∧ (0<m ∧ m<1) ∧ b-c+t=d

lemma Side.unit (p : Side T n x u m t d) : T.Unit := by
  obtain ⟨_,_,_,_,_,h,a,_⟩ := p
  exact a.unit h.1

lemma advance (p : Along n u f g r) (h : v-x=↑s*u) :
    f v = f x+n*s ∧ g v = g x+(1-(n:ℝ))*s/2 ∧ r v = r x+(-1-(n:ℝ))*s/2 := by
  obtain ⟨_,a,b,c⟩ := p
  rw [← Complex.real_smul] at h
  rw [show v=s • u+x from sub_eq_iff_eq_add.mp h,map_add f,map_add g,map_add r,
    map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul,a,← b,← c]
  exact ⟨by ring,by ring,by ring⟩

/-- At a leaf the population is one and the parity flag is zero.
The other two coordinates are determined by their sum and difference. -/
lemma Side.leaf (p : Side T n x u m t 0) (h : v-x=↑t*u)
    (one : m=1-n*t) : v=T.a := by
  obtain ⟨f,g,r,b,c,hf,a,sum,_,code⟩ := p
  obtain ⟨u1,u2,u3⟩ := advance hf h
  obtain ⟨z1,z2,z3,_⟩ := a
  apply hf.1.ext <;> linarith

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {f g r F G R : Axis} {u v z x : ℂ} {n : ℕ}
variable {T W : Tile} {a b c d e l m t s : ℝ}

lemma Side.cross {m' t' : ℝ} (p : Side T n x u m t d)
    (q : Side W n v (-u) m' t' d) (big : 1 < (n:ℝ))
    (h : v-x=↑s*u) (len : t+t'=1+s) (mass : m+m'=1-n*s) :
    (d=1 → W=T.left) ∧ (d=0 → W=T.right) := by
  obtain ⟨f,g,r,b,c,hf,a,sum,_,code⟩ := p
  obtain ⟨F,G,R,B,C,hF,w,sum',_,code'⟩ := q
  obtain ⟨rfl,rfl,rfl⟩ := Along.unique big hf.reverse hF
  obtain ⟨u1,u2,u3⟩ := advance hf h
  simp only [LinearMap.neg_apply] at w
  have e : -f v-m'= -(f x-m)-1 := by linarith
  rw [e] at w
  constructor
  · intro D
    rw [show -g v-B= -(g x-b)-1 by linarith,show -r v-C= -(r x-c) by linarith] at w
    exact w.eq hf.1.rev a.left
  intro D
  rw [show -g v-B= -(g x-b) by linarith,show -r v-C= -(r x-c)-1 by linarith] at w
  exact w.eq hf.1.rev a.right

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {T W : Tile} {a d : ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

structure Layout (A : Network (space D p k)) (w b : ℂ) : Prop where
  best : Best A
  even : Even (Fintype.card J)
  sites : ∀ i, Lattice ((xy (p (k i))-b)/w)
  align : ∀ i, Aligned (axis A w i) (Fintype.card J-1)
  bounds : ∀ v, v ∉ Set.range A.m → ∀ i S, BranchAt A v i S → 0≤mass A S ∧ mass A S<1

def View (A : Network (space D p k)) (w b : ℂ) (v : A.V) (i : A.E) (T : Tile) (d : ℝ) :=
  ∃ S, BranchAt A v i S ∧ flag (population A S)=d ∧
    Side T (Fintype.card J-1) (point A b w v) (port A w v i) (mass A S) (share A S) d

def Fan (A : Network (space D p k)) (w b : ℂ) (v : A.V) (T : Tile) :=
  ∃ i j l : A.E, i≠j ∧ i≠l ∧ j≠l ∧ A.N.around v = {i,j,l} ∧
    View A w b v i T 1 ∧ View A w b v j T.rot 0 ∧ View A w b v l T.rot.rot 0

lemma View.touch (h : View A w b v i T d) : A.N.Touch v i := by
  obtain ⟨_,s,_⟩ := h
  exact s.2.1

lemma View.bounds (h : View A w b v i T d) (s : BranchAt A v i S) :
    0 < mass A S ∧ mass A S < 1 := by
  obtain ⟨U,u,_,_,_,_,_,_,_,_,_,bounds,_⟩ := h
  rw [branch_unique s u]
  exact bounds

lemma Fan.unit (h : Fan A w b v T) : T.Unit := by
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,s⟩,_⟩ := h
  exact s.unit

lemma reorder {P Q R : ℕ}
    (ij : i≠j) (il : i≠l) (jl : j≠l) (ar : A.N.around v = {i,j,l})
    (s : View A w b v i T (flag P)) (t : View A w b v j T.rot (flag Q))
    (u : View A w b v l T.rot.rot (flag R)) (count : flag P+flag Q+flag R=1) :
    ∃ T, Fan A w b v T := by
  rcases bits P with h|h
  · rcases bits Q with y|y
    · rw [h] at s
      rw [y] at t
      rw [show flag R=1 by linarith] at u
      exact ⟨T.rot.rot,l,i,j,il.symm,jl.symm,ij,by rw [ar];ext; simp only [mem_insert,mem_singleton];tauto,u,s,t⟩
    rw [h] at s
    rw [y] at t
    rw [show flag R=0 by linarith] at u
    exact ⟨T.rot,j,l,i,jl,ij.symm,il.symm,by rw [ar];ext; simp only [mem_insert,mem_singleton];tauto,t,u,s⟩
  rw [h] at s
  rw [show flag Q=0 by rcases bits Q with e|e <;> rcases bits R with m|m <;> linarith] at t
  rw [show flag R=0 by rcases bits Q with e|e <;> rcases bits R with m|m <;> linarith] at u
  exact ⟨T,i,j,l,ij,il,jl,ar,s,t,u⟩

namespace Layout

variable (H : Layout A w b)

include H

lemma cardinal : 1 < ((Fintype.card J-1 : ℕ):ℝ) := by
  have h := H.best.atLeastThree
  exact_mod_cast (show 1 < Fintype.card J-1 by omega)

lemma ordered {f g r : Axis} (nv : v ∉ Set.range A.m)
    (ij : i≠j) (il : i≠l) (jl : j≠l) (ar : A.N.around v = {i,j,l})
    (hf : Along (Fintype.card J-1) (port A w v i) f g r)
    (hg : Along (Fintype.card J-1) (port A w v j) g r f)
    (hr : Along (Fintype.card J-1) (port A w v l) r f g) :
    ∃ T, Fan A w b v T := by
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) H.best.atLeastThree)
  obtain ⟨S,s⟩ := exists_branch (v:=v) (e:=i) H.best (Net.mem_around.mp (by simp [ar]))
  obtain ⟨U,u⟩ := exists_branch (v:=v) (e:=j) H.best (Net.mem_around.mp (by simp [ar]))
  obtain ⟨R,t⟩ := exists_branch (v:=v) (e:=l) H.best (Net.mem_around.mp (by simp [ar]))
  obtain ⟨_,shares,sum⟩ := three_masses H.best nv ij il jl ar s u t
  have sa := tip H.best o H.sites s
  have ua := tip H.best o H.sites u
  have ta := tip H.best o H.sites t
  have ia := integral_base (p:=population A S) (m:=mass A S) hf sa rfl
  have ib := integral_base (p:=population A U) (m:=mass A U) hg ua rfl
  have ic := integral_base (p:=population A R) (m:=mass A R) hr ta rfl
  have a := H.bounds _ nv _ _ s
  have y := H.bounds _ nv _ _ u
  have c := H.bounds _ nv _ _ t
  have su : mass A U+mass A R+mass A S=1 := by linarith only [sum]
  have st : mass A R+mass A S+mass A U=1 := by linarith only [sum]
  have ta' := proper_share H.best nv s
  have tb' := proper_share H.best nv u
  have tc' := proper_share H.best nv t
  have p1 := integral_flag (p:=population A S) hf sa ib ic rfl sum y c ta'
  have p2 := integral_flag (p:=population A U) hg ua ic ia rfl su c a tb'
  have p3 := integral_flag (p:=population A R) hr ta ia ib rfl st a y tc'
  have pos := strict_mass (n:=Fintype.card J-1) a y c ta' tb' tc' rfl rfl sum p1 p2 p3
  have pos' := strict_mass (n:=Fintype.card J-1) y c a tb' tc' ta' rfl rfl su p2 p3 p1
  have pos'' := strict_mass (n:=Fintype.card J-1) c a y tc' ta' tb' rfl rfl st p3 p1 p2
  let X := point A b w v
  obtain ⟨T,h⟩ := Tile.At.exists_tile hf.1 (a:=f X-mass A S) (b:=g X-mass A U)
    (c:=r X-mass A R) (by linarith only [hf.1.total X,sum])
  apply reorder (T:=T) (P:=population A S) (Q:=population A U) (R:=population A R) ij il jl ar
  · exact ⟨S,s,rfl,f,g,r,_,_,hf,h,sum,pos,p1⟩
  · exact ⟨U,u,rfl,g,r,f,_,_,hg,h.rot,su,pos',p2⟩
  · exact ⟨R,t,rfl,r,f,g,_,_,hr,h.rot.rot,st,pos'',p3⟩
  linarith only [p1,p2,p3,shares]

lemma fan (nv : v ∉ Set.range A.m) : ∃ T, Fan A w b v T := by
  obtain ⟨i,j,l,ij,il,jl,ar,bal,_⟩ := H.best.triple nv
  have n (e : A.E) (m : A.N.Touch v e) :
      normSq (port A w v e) = A.length^2 / normSq w := by
    rw [port,normSq_div,normSq_mul,normSq_ofReal,xy_sq,H.best.unit_ray m,one_pow,mul_one,sq]
  have vec : port A w v i + port A w v j + port A w v l = 0 := by
    unfold port
    rw [← add_div,← add_div,← mul_add,← mul_add,← map_add,← map_add,bal,map_zero,
      mul_zero,zero_div]
  have ti : A.N.Touch v i := Net.mem_around.mp (by simp [ar])
  have al : Aligned (port A w v i) (Fintype.card J-1) := by
    rcases port_sign ti w with e|e
    · rw [e];exact H.align _
    rw [e];exact sign_align (H.align _)
  obtain ⟨f,g,r,t⟩ := chart_exists al
  have u := Along.turns t vec ((n i ti).trans (n j (Net.mem_around.mp (by simp [ar]))).symm)
    ((n i ti).trans (n l (Net.mem_around.mp (by simp [ar]))).symm)
  rcases u with ⟨a,c⟩|⟨a,c⟩
  · exact H.ordered nv ij il jl ar t a c
  exact H.ordered nv il ij jl.symm (by rw [ar];ext;simp only [mem_insert,mem_singleton];tauto) t a c

/-- All three barycentric coordinates are strictly between zero and one. -/
theorem strict_bounds (nv : v ∉ Set.range A.m) (s : BranchAt A v i S) :
    0 < mass A S ∧ mass A S < 1 := by
  obtain ⟨T,a,b,c,_,_,_,ar,x,y,z⟩ := H.fan nv
  have touch := Net.mem_around.mpr s.2.1
  rw [ar,mem_insert,mem_insert,mem_singleton] at touch
  rcases touch with rfl|rfl|rfl
  · exact x.bounds s
  · exact y.bounds s
  · exact z.bounds s

end Layout

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {T W : Tile} {a d : ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

lemma port_opposite (t : A.N.Touch v i) (m : A.N.Touch x i) (ne : v≠x) :
    port A w x i= -port A w v i := by
  rw [port,port,rays,rays,far t m ne,far m t ne.symm,← neg_sub (draw A x),
    heading,heading,norm_neg,smul_neg,map_neg,mul_neg,neg_div]

lemma shift (a : Best A) (t : A.N.Touch v i) (m : A.N.Touch x i) (ne : v≠x) :
    point A b w x-point A b w v=↑(len A i/A.length)*port A w v i := by
  have u : A.N.Joins i v x := by
    unfold Net.Joins
    unfold Net.Touch at t m
    grind
  have d := delta a b w i
  rcases u with ⟨p,q⟩|⟨p,q⟩
  · rw [p,q] at d
    rw [port,rays,far t m ne]
    rw [axis,dir,Net.δ_apply,p,q] at d
    exact d
  rw [p,q,axis,dir,Net.δ_apply,p,q] at d
  rw [port,rays,far t m ne,← neg_sub (draw A v),heading,
    norm_neg,smul_neg,map_neg,mul_neg,neg_div,mul_neg]
  unfold heading at d
  rw [← d,neg_sub]

namespace Layout
variable (H : Layout A w b)
include H

lemma leaf (nv : v ∉ Set.range A.m) (t : View A w b v i T d)
    (o : J) (m : A.N.Touch (A.m o) i) : d=0 ∧ point A b w (A.m o)=T.a := by
  obtain ⟨S,s,q,c⟩ := t
  obtain ⟨u,h,r⟩ := leaf_branch H.best nv s.2.1 o m
  have ne : v≠A.m o := fun e => nv ⟨o,e.symm⟩
  have t := shift (b:=b) (w:=w) H.best s.2.1 m ne
  obtain rfl := branch_unique u s
  rw [h] at q
  have z : d = 0 := q.symm.trans (by norm_num [flag])
  rw [z] at c
  exact ⟨z,c.leaf (by rw [r];exact t) (by rw [mass,h,Nat.cast_one])⟩

lemma cross (nv : v ∉ Set.range A.m) (nx : x ∉ Set.range A.m) (ne : v≠x)
    (t : View A w b v i T d) (m : View A w b x i W a) :
    d=a ∧ (d=1 → W=T.left) ∧ (d=0 → W=T.right) := by
  obtain ⟨S,s,q,c⟩ := t
  obtain ⟨U,u,h,y⟩ := m
  obtain ⟨pop,len,ms⟩ := opposite H.best ne nv nx s u
  obtain ⟨j,z⟩ := H.even
  have e : d=a := by rw [← q,← h,flag,flag,show population A S%2=population A U%2 by omega]
  rw [← e] at y
  rw [port_opposite s.2.1 u.2.1 ne] at y
  exact ⟨e,c.cross y H.cardinal (shift H.best s.2.1 u.2.1 ne) len ms⟩

lemma three (nv : v ∉ Set.range A.m) (nx : x ∉ Set.range A.m) (ne : v≠x)
    (t : View A w b v i T d) (m : A.N.Touch x i) (u : Fan A w b x W) :
    (d=1 ∧ W=T.left) ∨ (d=0 ∧ W.rot=T.right) ∨ (d=0 ∧ W.rot.rot=T.right) := by
  obtain ⟨e,j,l,_,_,_,ar,h1,h2,h3⟩ := u
  have mm := Net.mem_around.mpr m
  rw [ar,mem_insert,mem_insert,mem_singleton] at mm
  rcases mm with rfl|rfl|rfl
  · obtain ⟨q,l,_⟩ := H.cross nv nx ne t h1
    exact .inl ⟨q,l q⟩
  · obtain ⟨q,_,l⟩ := H.cross nv nx ne t h2
    exact .inr (.inl ⟨q,l q⟩)
  obtain ⟨q,_,l⟩ := H.cross nv nx ne t h3
  exact .inr (.inr ⟨q,l q⟩)

end Layout

end GP.Chroma.Equality.Hex
end
