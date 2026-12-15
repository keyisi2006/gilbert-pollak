module

public import GP.Equality.Rows
public import GP.Equality.Construction

/-!
# Two rows are necessary and sufficient
-/

@[expose] public section

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Complex
open scoped Classical ComplexConjugate

namespace Hex
variable {T : Tile} {d : ℝ} {w b : ℂ}

def asPlane (z : ℂ) := Enclose.point z.re z.im

lemma back (z : ℂ) : xy (asPlane z)=z := rfl

lemma quad (D E : ℂ) (a b : ℝ) :
    normSq (↑a*D+↑b*E) =
    a*(a+b)*normSq D + b*(a+b)*normSq E - a*b*normSq (D-E) := by
  simp only [normSq_apply,add_re,add_im,mul_re,mul_im,sub_re,sub_im,ofReal_re,ofReal_im]
  ring

def basis (T : Tile) (z : ℂ) := (X z:ℂ)*(T.a-T.c)+(Y z:ℂ)*(T.b-T.c)

lemma basis_norm (unit : T.Unit) (z : ℂ) : normSq (basis T z)=normSq z := by
  rw [basis,quad,sub_sub_sub_cancel_right,unit.1,unit.2.1,unit.2.2]
  have e := norm_eq z
  rw [Z] at e
  linarith

lemma basis_sub (T : Tile) (x y : ℂ) : basis T (x-y)=basis T x-basis T y := by
  have m : X (x-y)=X x-X y := map_sub ax _ _
  have n : Y (x-y)=Y x-Y y := map_sub ay _ _
  rw [basis,basis,basis,m,n,ofReal_sub,ofReal_sub]
  ring

def fromStrip (T : Tile) (w b : ℂ) (lo : ℤ) (x : Plane) :=
  asPlane (w*(T.c+(lo:ℂ)*(T.a-T.c)+basis T (xy x))+b)

lemma similarity (unit : T.Unit) (nw : normSq w=d^2) (hd : 0<d)
    (b : ℂ) (lo : ℤ) (x y : Plane) :
    ‖fromStrip T w b lo x-fromStrip T w b lo y‖ = d*‖x-y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hd.le (norm_nonneg _))).mp
  rw [← xy_sq,map_sub,fromStrip,fromStrip,back,back,add_sub_add_right_eq_sub,← mul_sub,
    add_sub_add_left_eq_sub,← basis_sub,normSq_mul,nw,basis_norm unit,← map_sub,xy_sq,mul_pow]

lemma locations (T : Tile) (w b : ℂ) (lo : ℤ) {k : ℕ} (i : Strip.Col k) :
    xy (fromStrip T w b lo (Strip.sites k (.inl i))) =
      w*(T.c+((lo+(i.val:ℤ):ℤ):ℂ)*(T.a-T.c))+b ∧
    xy (fromStrip T w b lo (Strip.sites k (.inr i))) =
      w*(T.b+((lo+(i.val:ℤ):ℤ):ℂ)*(T.a-T.c))+b := by
  have y0 : Y (xy (Strip.sites k (.inl i))) = 0 := zero_div _
  have y1 : Y (xy (Strip.sites k (.inr i))) = 1 := div_self h_pos.ne'
  have x0 : X (xy (Strip.sites k (.inl i))) = i.val := by rw [X,y0,zero_div,sub_zero];rfl
  have x1 : X (xy (Strip.sites k (.inr i))) = i.val := by
    rw [X,y1];change (i.val:ℝ)+1/2-1/2=i.val;ring
  simp only [fromStrip,back,basis,y0,y1,x0,x1,ofReal_natCast,ofReal_zero,ofReal_one,
    Int.cast_add,Int.cast_natCast]
  constructor <;> ring

lemma range_rows (T : Tile) (w b : ℂ) (lo : ℤ) (k : ℕ) (x : Plane) :
    x ∈ Set.range (fromStrip T w b lo ∘ Strip.sites k) ↔
    ∃ z, xy x=w*z+b ∧ ∃ j : ℤ, lo ≤ j ∧ j ≤ lo+k ∧ T.onRow j z := by
  constructor
  · rintro ⟨i,rfl⟩
    rcases i with i|i
    · exact ⟨_,(locations T w b lo i).1,lo+i.val,by omega,by have := i.isLt;omega,.inl rfl⟩
    exact ⟨_,(locations T w b lo i).2,lo+i.val,by omega,by have := i.isLt;omega,.inr rfl⟩
  rintro ⟨z,e,j,l,h,s⟩
  let i : Strip.Col k := ⟨(j-lo).toNat,by omega⟩
  have p : lo+(i.val:ℤ)=j := by unfold i;dsimp;omega
  obtain ⟨u,v⟩ := locations T w b lo i
  rw [p] at u v
  rcases s with rfl|rfl
  · exact ⟨.inl i,xy_inj (u.trans e.symm)⟩
  exact ⟨.inr i,xy_inj (v.trans e.symm)⟩

end Hex

end GP.Chroma.Equality
end

/-! Classification of even planar equality cases, necessary direction. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Complex Poly Spectrum Hex
open scoped Classical ComplexConjugate
variable {J : Type} [Fintype J] {P : J → Plane} {d : ℝ}

theorem Exposed.zigzag (f : Exposed P) (grid : Grid P d) (inj : Function.Injective P)
    (even : Even (Fintype.card J)) : Zigzag P := by
  obtain ⟨I,fi,D,p,_,c,k,A,m⟩ := f
  have hd := grid.pos
  have g : Best A := ⟨m.placed,m.clean,m.many⟩
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) g.atLeastThree)
  have coords (j) : p (k j) = P j := by
    have a := m.coords j
    rw [proj_mark] at a
    exact a
  obtain ⟨w,b,n,sites⟩ := grid.coords
  have lp (j) : Lattice ((xy (p (k j)) - b)/w) := by rw [coords];exact sites j
  have odd : (Fintype.card J - 1)%2 = 1 := by
    obtain ⟨a,h⟩ := even
    have := g.atLeastThree
    omega
  have eq : 4*(A.length / d)^2 = 3*((Fintype.card J - 1 : ℕ):ℝ)^2+1 := by
    rw [m.value,grid.formula inj o,odd,Nat.cast_one,one_mul,div_pow,← mul_div_assoc,
      Fee.sq_cost,div_eq_iff (pow_pos hd 2).ne']
    ring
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
  have cap (i) : radius (axis A w i) ≤ ((Fintype.card J-1 : ℕ):ℝ) := by
    obtain ⟨l,s⟩ := axial g o lp n i
    exact (radius_bound l (by rw [s];exact eq)).1
  have H : Hex.Layout A w b := ⟨g,even,lp,align,fun _ nv _ _ s =>
    mass_interval g inj' lp cap nv s⟩
  have atSite (i : J) : point A b w (A.m i) = (xy (P i)-b)/w := by
    rw [point,drawn_mark,coords]
  have sep : Function.Injective (fun o => point A b w (A.m o)) := by
    intro i j h
    apply inj'
    simpa only [point,drawn_mark] using h
  obtain ⟨T,unit,lo,hi,le,rows⟩ := H.strip sep
  let m := (hi+1-lo).toNat
  have endpoint : lo+(m:ℤ)=hi+1 := by unfold m;omega
  refine ⟨m,d,fromStrip T w b lo,hd,similarity unit n hd b lo,?_⟩
  ext x
  rw [range_rows,endpoint]
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨point A b w (A.m i),?_,(rows _).mp (mem_image.mpr ⟨i,mem_univ _,rfl⟩)⟩
    rw [atSite,mul_div_cancel₀ _ win,sub_add_cancel]
  rintro ⟨z,e,h⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp ((rows z).mpr h)
  refine ⟨i,xy_inj ?_⟩
  rw [e,atSite,mul_div_cancel₀ _ win,sub_add_cancel]

end GP.Chroma.Equality

namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality SimpleGraph
open scoped Classical

theorem even_zigzag {P : Finset Point} (many : 4 ≤ P.card) (even : Even P.card)
    {G : SimpleGraph P} (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    {k : ℕ} {f : Fin k ≃ G.edgeFinset} (order : Antitone (side G ∘ f))
    (eq : 4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2) :
    Zigzag (Subtype.val : P → Point) := by
  obtain ⟨_,grid,_,exp,_⟩ := even_exposed many even tree minimizes order eq
  exact exp.zigzag grid Subtype.val_injective (by simpa only [Fintype.card_coe] using even)

end Check
end

/-! Scaling and relabelling the canonical strip. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Spectrum
open scoped Classical

lemma Zigzag.metrics {J : Type} [Fintype J] {P : J → Plane} (h : Zigzag P)
    (inj : Function.Injective P) :
    ∃ d : ℝ, 0 < d ∧ (∀ i j, i ≠ j → d ≤ ‖P i-P j‖) ∧
      4*(planar P).S^2 ≤ 3*(((Fintype.card J-1 : ℕ):ℝ)*d)^2+d^2 := by
  obtain ⟨k,d,f,hd,scale,range⟩ := h
  have fi : Function.Injective f := by
    intro x y q
    have z := scale x y
    rw [q,sub_self,norm_zero] at z
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_left hd.ne'))
  have a (i : J) : ∃ j, f (Strip.sites k j) = P i :=
    (show P i ∈ Set.range (f ∘ Strip.sites k) from range ▸ Set.mem_range_self i)
  choose key m using a
  have u : Function.Bijective key := by
    constructor
    · intro i j e
      apply inj
      rw [← m,← m j,e]
    intro j
    obtain ⟨i,s⟩ : ∃ i, P i = f (Strip.sites k j) := by
      change f (Strip.sites k j) ∈ Set.range P
      rw [range]
      exact ⟨j,rfl⟩
    exact ⟨i,Strip.distinct k (fi ((m i).trans s))⟩
  have cnt := Fintype.card_congr (Equiv.ofBijective key u)
  refine ⟨d,hd,?_,?_⟩
  · intro i j ne
    rw [← m,← m j,scale]
    have l := (Strip.grid k).apart (Strip.distinct k) (u.1.ne ne.symm)
    exact le_mul_of_one_le_right hd.le l
  obtain ⟨_,sz,_,_,_,_,eq⟩ := Strip.sharp k
  obtain ⟨T,_,opt⟩ := planar_min (Strip.sites k) (by omega)
  let N : Network (planar P) := ⟨T.V,T.E,T.N,T.conn,f ∘ T.p,T.m ∘ key,by
    funext i
    change f (T.p (T.m (key i))) = P i
    rw [show T.p (T.m (key i)) = Strip.sites k (key i) from congrFun T.marks (key i)]
    exact m i⟩
  have len : N.length = d*(planar (Strip.sites k)).S := by
    rw [← opt,Network.length,Network.length,Net.cost,Net.cost,mul_sum]
    exact sum_congr rfl (fun _ _ => scale _ _)
  have bound := (Marked.S_le (plane_laws P) N).trans_eq len
  obtain ⟨o,_⟩ := u.2 (.inl 0)
  have pos := Marked.S_nonneg (plane_laws P) o
  have s := pow_le_pow_left₀ pos bound 2
  rw [cnt,Strip.count]
  push_cast
  calc
    _ ≤ 4*(d*(planar (Strip.sites k)).S)^2 := by linarith only [s]
    _ = _ := by linear_combination d^2 * eq

end GP.Chroma.Equality

namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality SimpleGraph
open scoped Classical

theorem zigzag_equality {P : Finset Point} (many : 2 ≤ P.card) (even : Even P.card)
    {G : SimpleGraph P} (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    {k : ℕ} {f : Fin k ≃ G.edgeFinset} (order : Antitone (side G ∘ f))
    (h : Zigzag (Subtype.val : P → Point)) :
    4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2 := by
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨d,hd,sep,bound⟩ := h.metrics Subtype.val_injective
  have cnt : k=Fintype.card P - 1 := by
    have u := Fintype.card_congr f
    rw [Fintype.card_fin,Fintype.card_coe] at u
    have q := tree.card_edgeFinset
    omega
  have each (e : G.edgeFinset) : d ≤ side G e := by
    obtain ⟨e,m⟩ := e
    induction e using Sym2.ind with
    | _ x y =>
      have ne := ((G.mem_edgeSet).mp (mem_edgeFinset.mp m)).ne
      change d ≤ dist x.val y.val
      rw [dist_eq_norm]
      exact sep _ _ ne
  have low : ((Fintype.card P-1 : ℕ):ℝ)*d ≤ M P := by
    rw [← minimizes,length,← sum_coe_sort G.edgeFinset _]
    have s := sum_le_sum (s:=univ) (fun i (_ : i ∈ univ) => each i)
    have n : Fintype.card G.edgeFinset = Fintype.card P-1 := by
      rw [← Fintype.card_congr f,Fintype.card_fin,cnt]
    simp only [sum_const,card_univ,nsmul_eq_mul,n] at s
    exact s
  have correction := alt_lower order (fun i => each (f i))
  have odd : k%2=1 := by
    obtain ⟨r,p⟩ := even
    rw [Fintype.card_coe] at cnt
    omega
  rw [odd,Nat.cast_one,one_mul] at correction
  rw [← steinerLength_eq hp] at bound
  refine (bound.trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) low 2) (by norm_num))
    (pow_le_pow_left₀ hd.le correction 2))).antisymm ?_
  exact positive_quadratic P many G tree minimizes k f order

end Check
end

noncomputable section
namespace Check
open Finset GP GP.Spectrum GP.Chroma GP.Chroma.Equality GP.Chroma.Equality.Hex SimpleGraph
open scoped Classical

theorem two_zigzag {P : Finset Point} (two : P.card = 2) :
    Zigzag (Subtype.val : P → Point) := by
  obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp two
  let a := Strip.sites 0 (.inl 0)
  let b := Strip.sites 0 (.inr 0)
  have unit : ‖b-a‖=1 := Strip.unit (k:=0) (.inl 0)
  have sq : Complex.normSq (xy (b-a))=1 := by rw [xy_sq,unit,one_pow]
  have n : xy (b-a) ≠ 0 := by intro e;rw [e,map_zero] at sq;exact zero_ne_one sq
  let w := xy (y-x)/xy (b-a)
  let f (z : Plane) := asPlane (w*xy (z-a)+xy x)
  have pos := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  have val : Complex.normSq w=‖y-x‖^2 := by
    unfold w
    rw [Complex.normSq_div,sq,div_one,xy_sq]
  have u : f a = x := by
    apply xy_inj
    unfold f
    rw [back,sub_self,map_zero,mul_zero,zero_add]
  have v : f b = y := by
    apply xy_inj
    unfold f w
    rw [back,div_mul_cancel₀ _ n, map_sub,sub_add_cancel]
  refine ⟨0,‖y-x‖,f,pos,?_,?_⟩
  · intro z t
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg pos.le (norm_nonneg _))).mp
    unfold f
    rw [← xy_sq,map_sub,back,back,add_sub_add_right_eq_sub,← mul_sub,← map_sub,
      sub_sub_sub_cancel_right,Complex.normSq_mul,val,xy_sq,mul_pow]
  ext z
  constructor
  · rintro ⟨⟨t,h⟩,rfl⟩
    rcases mem_insert.mp h with e|e
    · exact ⟨.inl 0,u.trans e.symm⟩
    exact ⟨.inr 0,v.trans (mem_singleton.mp e).symm⟩
  rintro ⟨i,rfl⟩
  rcases i with i|i
  · have t : i=0 := Fin.ext (by have m : i.val < 1 := i.isLt;change i.val = 0;omega)
    subst i
    exact ⟨⟨x,by simp⟩,u.symm⟩
  have t : i=0 := Fin.ext (by have m : i.val < 1 := i.isLt;change i.val = 0;omega)
  subst i
  exact ⟨⟨y,by simp⟩,v.symm⟩

/-- The complete equality criterion for even cardinality, for an arbitrary
minimum spanning tree and any decreasing ordering of its edges. -/
theorem even_equality_iff_zigzag {P : Finset Point} (many : 2 ≤ P.card) (even : Even P.card)
    {G : SimpleGraph P} (tree : G.IsTree) (minimizes : length Subtype.val G = M P)
    {k : ℕ} {f : Fin k ≃ G.edgeFinset} (order : Antitone (side G ∘ f)) :
    4 * S P ^ 2 = 3 * M P ^ 2 + alt (side G ∘ f) ^ 2 ↔
      Zigzag (Subtype.val : P → Point) := by
  refine ⟨fun h => ?_,zigzag_equality many even tree minimizes order⟩
  by_cases two : P.card=2
  · exact two_zigzag two
  have four : 4 ≤ P.card := by obtain ⟨i,q⟩ := even;omega
  exact even_zigzag four even tree minimizes order h

end Check
end
