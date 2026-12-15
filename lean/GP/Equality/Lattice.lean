module

public import GP.Equality.Branches

/-!
# Hexagonal coordinates and saturation of the length bound
-/

@[expose] public section

/-! The triangular lattice in three coordinates whose sum is zero.
We use the maximum of the absolute coordinate differences as distance.
No subdivision of the segment between the two points is necessary. -/

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset
open scoped Classical

def norm (x y z : ℝ) : ℝ := max |x| (max |y| |z|)
def tent (x y z : ℝ) : ℝ := max (1 - norm x y z) 0
def step (x y z a b c : ℝ) : ℝ := max (tent x y z - tent a b c) 0

lemma norm_le {x y z r : ℝ} :
    norm x y z ≤ r ↔ |x| ≤ r ∧ |y| ≤ r ∧ |z| ≤ r := by simp [norm]
lemma norm_cycle (x y z : ℝ) : norm x y z = norm y z x := by
  simp only [norm, max_comm, max_left_comm]
lemma step_cycle (x y z a b c : ℝ) : step x y z a b c = step y z x b c a := by
  unfold step tent
  rw [norm_cycle x,norm_cycle a]

lemma corner {x y z a b c r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (one : x+y+z=1) (dx : |a-x| ≤ r) (dy : |b-y| ≤ r) (dz : |c-z| ≤ r) :
    step (x-1) y z (a-1) b c ≤ x ∧
    (step (x-1) y z (a-1) b c ≤ max (x-a) 0 ∨
      step (x-1) y z (a-1) b c ≤ b-y-z ∨
      step (x-1) y z (a-1) b c ≤ c-z-y ∨
      step (x-1) y z (a-1) b c ≤ r-y-z) := by
  have xx : tent (x-1) y z ≤ x := by
    apply max_le _ hx
    have t : -(x-1) ≤ norm (x-1) y z :=
      (neg_le_abs _).trans (le_max_left _ _)
    linarith
  have low : 0 ≤ tent (a-1) b c := le_max_right _ _
  have d : norm (a-1) b c ≤ max (1-a) (max b (max c r)) := by
    obtain ⟨l,u⟩ := abs_le.mp dx
    obtain ⟨j,k⟩ := abs_le.mp dy
    obtain ⟨i,h⟩ := abs_le.mp dz
    have m : 1-a ≤ max (1-a) (max b (max c r)) := le_max_left _ _
    have n : r ≤ max (1-a) (max b (max c r)) := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have ob : b ≤ max (1-a) (max b (max c r)) := (le_max_left _ _).trans (le_max_right _ _)
    have oc : c ≤ max (1-a) (max b (max c r)) := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    apply norm_le.mpr
    refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith
  have bound : 1 - norm (a-1) b c ≤ tent (a-1) b c := le_max_left _ _
  unfold step
  refine ⟨max_le (by linarith) hx,?_⟩
  rcases le_max_iff.mp d with h|h
  · exact Or.inl (max_le (by linarith [le_max_left (x-a) 0]) (le_max_right _ _))
  by_cases q : tent (x-1) y z - tent (a-1) b c ≤ 0
  · exact Or.inl (max_le (q.trans (le_max_right _ _)) (le_max_right _ _))
  right
  rw [max_eq_left (le_of_not_ge q)]
  simp only [le_max_iff] at h
  rcases h with m|m|m
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  exact Or.inr (Or.inr (by linarith))

lemma sum_step {x y z a b c r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (one : x+y+z=1) (two : a+b+c=1)
    (dx : |a-x| ≤ r) (dy : |b-y| ≤ r) (dz : |c-z| ≤ r) :
    step (x-1) y z (a-1) b c + step x (y-1) z a (b-1) c +
      step x y (z-1) a b (c-1) ≤ r := by
  rw [step_cycle x (y-1),step_cycle x y,step_cycle y (z-1)]
  obtain ⟨ex,tx⟩ := corner hx hy hz one dx dy dz
  obtain ⟨ey,ty⟩ := corner hy hz hx (by linarith) dy dz dx
  obtain ⟨ez,tz⟩ := corner hz hx hy (by linarith) dz dx dy
  have u := abs_le.mp dx
  have v := abs_le.mp dy
  have w := abs_le.mp dz
  simp only [le_max_iff] at tx ty tz
  grind

end GP.Chroma.Equality.Hex
end

/-! A unit triangle for the destination point of an arbitrary step.
Only the three vertices of that triangle can receive new charge. -/

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset
open scoped Classical

lemma cell {x y z : ℝ} (h : x+y+z=0) :
    ∃ (s : ℝ) (i j k : ℤ), (s=1 ∨ s= -1) ∧ i+j+k= -1 ∧
      0 ≤ s*x-i ∧ 0 ≤ s*y-j ∧ 0 ≤ s*z-k := by
  let a := ⌊x⌋
  let b := ⌊y⌋
  let c := ⌊z⌋
  have u : (a:ℝ) ≤ x := Int.floor_le _
  have v : (b:ℝ) ≤ y := Int.floor_le _
  have w : (c:ℝ) ≤ z := Int.floor_le _
  have lu : x < (a:ℝ)+1 := Int.lt_floor_add_one _
  have lv : y < (b:ℝ)+1 := Int.lt_floor_add_one _
  have lw : z < (c:ℝ)+1 := Int.lt_floor_add_one _
  have low : (-3:ℤ) < a+b+c := by exact_mod_cast (show (-3:ℝ) < (a:ℝ)+b+c by linarith)
  have hi : a+b+c ≤ 0 := by exact_mod_cast (show (a:ℝ)+b+c ≤ 0 by linarith)
  by_cases t : a+b+c = -2
  · refine ⟨-1,-a-1,-b-1,-c-1,.inr rfl,by omega,?_⟩
    push_cast
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨1,a,b,-1-a-b,.inl rfl,by omega,?_,?_,?_⟩
  · linarith
  · linarith
  have : ((-1-a-b:ℤ):ℝ) ≤ c := by exact_mod_cast (show -1-a-b ≤ c by omega)
  linarith

variable {J : Type} [Fintype J]

lemma active {x y z : ℝ} {i j k : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (one : i+j+k=1) (h : 0 < tent (x-i) (y-j) (z-k)) :
    (i,j,k) ∈ ({(1,0,0),(0,1,0),(0,0,1)} : Finset (ℤ × ℤ × ℤ)) := by
  have n : norm (x-i) (y-j) (z-k) < 1 :=
    sub_pos.mp ((lt_max_iff.mp h).resolve_right (lt_irrefl _))
  simp only [norm,max_lt_iff,abs_lt] at n
  have u : -1 < i := by exact_mod_cast (show (-1:ℝ) < i by linarith)
  have v : -1 < j := by exact_mod_cast (show (-1:ℝ) < j by linarith)
  have w : -1 < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
  simp only [mem_insert,mem_singleton,Prod.mk.injEq]
  omega

lemma local_cost {x y z a b c r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (one : x+y+z=1) (two : a+b+c=1)
    (dx : |a-x| ≤ r) (dy : |b-y| ≤ r) (dz : |c-z| ≤ r)
    {P : J → ℤ × ℤ × ℤ} (inj : Function.Injective P)
    (plane : ∀ j, (P j).1+(P j).2.1+(P j).2.2=1) :
    ∑ i, step (x-(P i).1) (y-(P i).2.1) (z-(P i).2.2)
      (a-(P i).1) (b-(P i).2.1) (c-(P i).2.2) ≤ r := by
  let F (p : ℤ × ℤ × ℤ) := step (x-p.1) (y-p.2.1) (z-p.2.2) (a-p.1) (b-p.2.1) (c-p.2.2)
  let T := ({(1,0,0),(0,1,0),(0,0,1)} : Finset (ℤ × ℤ × ℤ))
  let S := univ.image P
  have e : (∑ p ∈ S ∩ T, F p) = ∑ p ∈ S, F p := by
    apply sum_subset inter_subset_left
    intro p m nm
    obtain ⟨i,_,rfl⟩ := mem_image.mp m
    have z0 : tent (x-(P i).1) (y-(P i).2.1) (z-(P i).2.2) ≤ 0 := by
      by_contra! l
      exact nm (mem_inter.mpr ⟨m,active hx hy hz (plane i) l⟩)
    exact max_eq_right (sub_nonpos.mpr (z0.trans (le_max_right _ _)))
  change (∑ i, F (P i)) ≤ r
  rw [← sum_image inj.injOn,← e]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => le_max_right _ _)).trans ?_
  simpa [T,F,step,add_assoc] using sum_step hx hy hz one two dx dy dz

end GP.Chroma.Equality.Hex
end

/-! Hexagonal distance and charge in the normalized complex plane. -/

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Complex
open scoped Classical

def Y (z : ℂ) : ℝ := z.im/h
def X (z : ℂ) : ℝ := z.re - Y z/2
def Z (z : ℂ) : ℝ := -X z - Y z
def radius (z : ℂ) : ℝ := norm (X z) (Y z) (Z z)
def label (x p : ℂ) := tent (X x-X p) (Y x-Y p) (Z x-Z p)

lemma coord (z : ℂ) : X z + Y z + Z z = 0 := by unfold Z;ring
lemma unique {x y : ℂ} (a : X x = X y) (b : Y x = Y y) : x = y := by
  unfold X at a
  exact Complex.ext (by linarith) ((div_left_inj₀ h_pos.ne').mp b)

lemma int_coord {z : ℂ} (l : Lattice z) :
    ∃ i j : ℤ, X z = i ∧ Y z = j ∧ Z z = - (i:ℝ) - j := by
  obtain ⟨i,j,x,y⟩ := l
  have v : Y z = j := by rw [Y,y,mul_div_cancel_right₀ _ h_pos.ne']
  exact ⟨i,j,by unfold X;linarith,v,by unfold Z X;linarith⟩

lemma label_eq {x p : ℂ} (a : Lattice x) (b : Lattice p) :
    label x p = if x = p then 1 else 0 := by
  split
  · subst x
    simp [label,tent,norm]
  rename_i ne
  apply max_eq_right
  apply sub_nonpos.mpr
  by_contra! t
  obtain ⟨i,j,ix,jx,_⟩ := int_coord a
  obtain ⟨l,k,ip,jp,_⟩ := int_coord b
  simp only [norm,max_lt_iff,abs_lt,ix,jx,ip,jp] at t
  have close (s t : ℤ) (r : -(1:ℝ) < (s:ℝ)-t ∧ (s:ℝ)-t < 1) : s=t := by
    have p : -1 < s-t ∧ s-t < 1 := by exact_mod_cast r
    omega
  exact ne (unique (by rw [ix,ip,close _ _ t.1]) (by rw [jx,jp,close _ _ t.2.1]))

lemma change_sign (x y z s : ℝ) (q : s=1 ∨ s= -1) :
    tent (s*x) (s*y) (s*z) = tent x y z := by
  rcases q with rfl|rfl <;> simp [tent,norm]

lemma dist_sub (x y : ℂ) :
    radius (x-y) = norm (X x-X y) (Y x-Y y) (Z x-Z y) := by
  unfold radius
  have ey : Y (x-y) = Y x-Y y := by rw [Y,sub_im,sub_div];rfl
  have ex : X (x-y) = X x-X y := by unfold X;rw [sub_re,ey];ring
  unfold Z
  rw [ey,ex]
  congr 1
  ring

variable {J : Type} [Fintype J]

theorem bound {P : J → ℂ} (inj : Function.Injective P) (sites : ∀ i, Lattice (P i))
    (x y : ℂ) :
    ∑ i, max (label x (P i) - label y (P i)) 0 ≤ radius (y-x) := by
  choose u v U V W using fun i => int_coord (sites i)
  obtain ⟨s,a,b,c,q,plane,hx,hy,hz⟩ := cell (coord x)
  obtain ⟨l,hl⟩ : ∃ l : ℤ, (l:ℝ) = s := by
    rcases q with rfl|rfl
    · exact ⟨1,by simp⟩
    exact ⟨-1,by simp⟩
  let R (i : J) := (l*u i-a, l*v i-b, l*(-u i-v i)-c)
  have ri : Function.Injective R := by
    intro i j h
    have n : l ≠ 0 := by
      intro e
      rw [e,Int.cast_zero] at hl
      rcases q with m|m <;> linarith
    simp only [R,Prod.mk.injEq,sub_left_inj,mul_right_inj' n] at h
    apply inj
    exact unique (by rw [U,U,h.1]) (by rw [V,V,h.2.1])
  have rp (i : J) : (R i).1+(R i).2.1+(R i).2.2=1 := by
    unfold R
    dsimp
    linear_combination -plane
  have one (z : ℂ) : s*X z-a + (s*Y z-b) + (s*Z z-c) = 1 := by
    have p : (a:ℝ)+b+c= -1 := by exact_mod_cast plane
    linear_combination s * coord z - p
  have diff (m n : ℝ) (p : ℤ) : |s*m-p-(s*n-p)| = |m-n| := by
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul]
    rcases q with rfl|rfl <;> simp
  rw [dist_sub]
  let r := norm (X y-X x) (Y y-Y x) (Z y-Z x)
  obtain ⟨d,e,f⟩ := norm_le.mp (le_refl r)
  have t := local_cost hx hy hz (one x) (one y)
    ((diff _ _ a).trans_le d) ((diff _ _ b).trans_le e) ((diff _ _ c).trans_le f) ri rp
  refine le_trans (le_of_eq (sum_congr rfl ?_)) t
  intro i _
  have eq (z : ℂ) : tent (s*X z-a-(R i).1) (s*Y z-b-(R i).2.1) (s*Z z-c-(R i).2.2) =
      label z (P i) := by
    simp only [R,Int.cast_sub,Int.cast_mul,Int.cast_neg,hl,sub_sub_sub_cancel_right,
      ← mul_sub,change_sign _ _ _ _ q,label,U,V,W]
  rw [step,eq,eq]

end GP.Chroma.Equality.Hex
end

/-! In the even equality case the maximum lattice coordinate of each
normalized direction is exactly the number of spanning tree edges. -/

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Complex Poly
open scoped Classical ComplexConjugate

lemma radial {z : ℂ} (t : ℝ) (pt : 0 ≤ t) :
    radius (t*z) = t * radius z := by
  have v : Y (t*z) = t*Y z := by
    rw [Y,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,mul_div_assoc,Y]
  have u : X (t*z) = t*X z := by
    rw [X,mul_re,ofReal_im,ofReal_re,zero_mul,sub_zero,v,X];ring
  have r : Z (t*z) = t*Z z := by rw [Z,u,v,Z];ring
  simp only [radius,norm,u,v,r,abs_mul,abs_of_nonneg pt,mul_max_of_nonneg _ _ pt]

lemma symmetric (z : ℂ) : radius (-z) = radius z := by
  have v : Y (-z) = -(Y z) := by rw [Y,neg_im,neg_div,Y]
  have u : X (-z) = -(X z) := by rw [X,neg_re,v,X];ring
  have a : Z (-z) = -(Z z) := by rw [Z,u,v,Z];ring
  simp only [radius,norm,u,v,a,abs_neg]

lemma norm_eq (z : ℂ) : 4 * normSq z = 3*(Y z)^2 + (X z-Z z)^2 := by
  have p : z.im = Y z * h := (div_mul_cancel₀ z.im h_pos.ne').symm
  rw [normSq_apply,p,Z,X]
  linear_combination 4*(Y z)^2 * h_sq

lemma forms (z : ℂ) :
    4*normSq z = 3*(X z)^2+(Y z-Z z)^2 ∧
    4*normSq z = 3*(Y z)^2+(Z z-X z)^2 ∧
    4*normSq z = 3*(Z z)^2+(X z-Y z)^2 := by
  rw [norm_eq,Z]
  exact ⟨by ring,by ring,by ring⟩

lemma strip {n : ℕ} {a b : ℝ} (i : ∃ m : ℤ, a=m)
    (sq : 3*(n:ℝ)^2+1=3*a^2+b^2) :
    |a| ≤ n ∧ (|a|=n → |b|=1) := by
  refine ⟨?_,?_⟩
  · obtain ⟨m,rfl⟩ := i
    by_contra! g
    have s : (n:ℤ) < |m| := by exact_mod_cast g
    have t : (n:ℝ)+1 ≤ |(m:ℝ)| := by exact_mod_cast (show (n:ℤ)+1 ≤ |m| by omega)
    have h := pow_le_pow_left₀ (show 0 ≤ (n:ℝ)+1 by positivity) t 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg b]
  intro e
  rw [← e,sq_abs] at sq
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];linarith)

def Aligned (z : ℂ) (n : ℕ) : Prop :=
  (|X z|=n ∧ |Y z-Z z|=1) ∨ (|Y z|=n ∧ |Z z-X z|=1) ∨ (|Z z|=n ∧ |X z-Y z|=1)

lemma radius_bound {z : ℂ} {n : ℕ} (l : Lattice z)
    (eq : 4*normSq z = 3*(n:ℝ)^2+1) :
    radius z ≤ n ∧ (radius z = n → Aligned z n) := by
  obtain ⟨i,j,a,b,c⟩ := int_coord l
  obtain ⟨x,y,t⟩ := forms z
  obtain ⟨p,p'⟩ := strip ⟨i,a⟩ (eq.symm.trans x)
  obtain ⟨q,q'⟩ := strip ⟨j,b⟩ (eq.symm.trans y)
  obtain ⟨r,r'⟩ := strip ⟨-i-j,by push_cast;exact c⟩ (eq.symm.trans t)
  refine ⟨norm_le.mpr ⟨p,q,r⟩,fun h => ?_⟩
  have e := h.ge
  simp only [radius,norm,le_max_iff] at e
  rcases e with k|k|k
  · exact .inl ⟨p.antisymm k,p' (p.antisymm k)⟩
  · exact .inr (.inl ⟨q.antisymm k,q' (q.antisymm k)⟩)
  exact .inr (.inr ⟨r.antisymm k,r' (r.antisymm k)⟩)

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {b w : ℂ}

def axis (A : Network (space D p k)) (w : ℂ) (e : A.E) :=
  (A.length:ℂ) * xy (dir A e) / w

lemma axial (g : Best A) {d : ℝ} (o : J)
    (l : ∀ j, Lattice ((xy (p (k j)) - b)/w)) (nw : normSq w=d^2) (e : A.E) :
    Lattice (axis A w e) ∧ normSq (axis A w e) = (A.length / d)^2 := by
  obtain ⟨u,nu,ld⟩ := Lattice.directions g o
  have t := (global_maxwell g ld l).mul (ld e)
  unfold Lattice.arrowIn at ld
  have r : conj u * u = 1 := by rw [mul_comm,mul_conj,nu,ofReal_one]
  rw [div_mul_div_comm,mul_assoc w,r,mul_one] at t
  refine ⟨t,?_⟩
  rw [axis,normSq_div,normSq_mul,normSq_ofReal,xy_sq,g.dirs.unit,nw,one_pow,mul_one,
    ← sq,div_pow]

end GP.Chroma.Equality.Hex
end

/-! The network bound forces equality on every single oriented edge. -/

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Complex Poly
open scoped Classical ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {b w : ℂ}

def point (A : Network (space D p k)) (b w : ℂ) (v : A.V) :=
  (xy (draw A v)-b)/w

lemma delta (g : Best A) (b w : ℂ) (e : A.E) :
    point A b w (A.N.dst e) - point A b w (A.N.src e) =
      (↑(len A e / A.length) : ℂ) * axis A w e := by
  have ne := ofReal_ne_zero.mpr (length_pos g).ne'
  rw [point,point,← sub_div,sub_sub_sub_cancel_right,← map_sub,← Net.δ_apply,
    g.dirs.vec,map_smul,Complex.real_smul,axis,ofReal_div,← mul_div_assoc,← mul_assoc,
    div_mul_cancel₀ _ ne]

lemma distance (g : Best A) {M : Net A.V A.E} (dir : A.N.Directs M) (e : A.E) :
    radius (point A b w (M.src e) - point A b w (M.dst e)) =
      len A e / A.length * radius (axis A w e) := by
  have base := congrArg radius (delta g b w e)
  rw [radial _ (div_pos (g.positive e) (length_pos g)).le] at base
  rcases dir e with ⟨a,c⟩|⟨a,c⟩
  · rw [a,c,← neg_sub,symmetric]; exact base
  rw [a,c];exact base

lemma total (g : Best A) {b w : ℂ} (o : J)
    (inj : Function.Injective (fun i => (xy (p (k i))-b)/w))
    (sites : ∀ j, Lattice ((xy (p (k j)) - b)/w)) :
    ((Fintype.card J - 1 : ℕ):ℝ) ≤
      ∑ e, len A e / A.length * radius (axis A w e) := by
  let P (i : J) := (xy (p (k i))-b)/w
  let f (v : A.V) (i : J) := label (point A b w v) (P i)
  obtain ⟨M,dr,_,path⟩ := A.conn.orient (A.m o)
  have same (i j : J) : f (A.m i) j = if i=j then 1 else 0 := by
    have t := label_eq (sites i) (sites j)
    simp only [inj.eq_iff] at t
    unfold f point P
    rw [drawn_mark]
    exact t
  have lab : Labels M.src M.dst (A.m o) f A.m := by
    refine ⟨fun _ => path _,fun i => by simp only [same,ite_true],?_⟩
    simp [same]
  rw [Nat.cast_sub (by have := g.atLeastThree;omega),Nat.cast_one]
  refine lab.cost.trans (sum_le_sum ?_)
  intro e _
  rw [← distance (b := b) g dr e]
  exact bound inj sites _ _

theorem aligned (g : Best A) {d : ℝ} (o : J)
    (inj : Function.Injective (fun i => (xy (p (k i))-b)/w))
    (sites : ∀ j, Lattice ((xy (p (k j)) - b)/w)) (nw : normSq w=d^2)
    (eq : 4*(A.length/d)^2 = 3*((Fintype.card J-1 : ℕ):ℝ)^2+1) (e : A.E) :
    Aligned (axis A w e) (Fintype.card J-1) := by
  let n := Fintype.card J-1
  let t (i : A.E) := len A i / A.length
  have pos (i : A.E) : 0 < t i := div_pos (g.positive i) (length_pos g)
  have a (i : A.E) : radius (axis A w i) ≤ n ∧
      (radius (axis A w i)=n → Aligned (axis A w i) n) := by
    obtain ⟨l,k⟩ := axial g o sites nw i
    exact radius_bound l (by rw [k];exact eq)
  have normed : (∑ i, t i * n) = n := by
    rw [← sum_mul]
    have sum : ∑ i, t i = 1 := by
      unfold t
      rw [← sum_div]
      exact div_self (length_pos g).ne'
    rw [sum,one_mul]
  have le (i : A.E) (_ : i ∈ univ) : t i * radius (axis A w i) ≤ t i * n :=
    mul_le_mul_of_nonneg_left (a i).1 (pos i).le
  have same := (sum_eq_sum_iff_of_le le).mp ((sum_le_sum le).antisymm
    (normed.le.trans (total g o inj sites))) e (mem_univ _)
  exact (a e).2 (mul_left_cancel₀ (pos e).ne' same)

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Complex Poly
open scoped Classical ComplexConjugate

lemma contrast {a b c x y z : ℝ} (q : |x|=1) (h : a+b+c=0) (k : x+y+z=0)
    (u : 3*a^2+x^2=3*b^2+y^2) (v : 3*a^2+x^2=3*c^2+z^2) :
    |b-c|=1 := by
  have s : x^2=1 := by rw [← sq_abs,q,one_pow]
  have d : 3*(b-c)^2+(y-z)^2=3*(3*a^2+x^2) := by
    linear_combination -2*u - 2*v + 3*(a-b-c)*h + (x-y-z)*k
  have f : 3*a*(b-c)+x*(y-z)=0 := by
    linear_combination u-v + 3*(b-c)*h + (y-z)*k
  have w : (9*a^2+3)*((b-c)^2-1)=0 := by
    linear_combination d + (3*a*(b-c)-x*(y-z))*f + ((y-z)^2+3)*s
  have g : 0 < 9*a^2+3 := by positivity
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    (by rw [sq_abs,one_pow];exact sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_left g.ne'))

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

def port (A : Network (space D p k)) (w : ℂ) (v : A.V) (e : A.E) :=
  (A.length:ℂ) * xy (rays A v e) / w

lemma port_sign (t : A.N.Touch v i) (w : ℂ) :
    port A w v i = axis A w i ∨ port A w v i = -axis A w i := by
  rcases Best.outgoing t with a|a
  · left; rw [port,axis,a]
  right;rw [port,axis,a,map_neg,mul_neg,neg_div]

lemma sign_align {z : ℂ} {n : ℕ} (h : Aligned z n) : Aligned (-z) n := by
  have v : Y (-z) = -(Y z) := by rw [Y,neg_im,neg_div,Y]
  have u : X (-z) = -(X z) := by rw [X,neg_re,v,X];ring
  have a : Z (-z) = -(Z z) := by rw [Z,u,v,Z];ring
  have t (x y : ℝ) : |-x - -y| = |x-y| := by rw [show -x - -y = -(x-y) by ring,abs_neg]
  simpa only [Aligned,v,u,a,t,abs_neg] using h

lemma tip (g : Best A) (o : J) (site : ∀ i, Lattice ((xy (p (k i))-b)/w))
    (s : BranchAt A v i S) :
    Lattice (↑(share A S)*port A w v i + point A b w v) := by
  obtain ⟨u,nu,ld⟩ := Lattice.directions g o
  have n : normSq (xy (rays A v i)/u) = 1 := by
    rw [normSq_div,xy_sq,g.unit_ray s.2.1,nu,one_pow,div_one]
  have r : conj (xy (rays A v i)/u) * (xy (rays A v i)/u) = 1 := by
    rw [mul_comm,mul_conj,n,ofReal_one]
  have a := (local_maxwell g (length_pos g) ld site s).mul
    ((Lattice.out s.2.1).mp (ld i))
  have e : conj u*u = 1 := by rw [mul_comm,mul_conj,nu,ofReal_one]
  rw [add_mul,mul_assoc _ (conj _),r,mul_one,mul_assoc,div_mul_div_comm,
    mul_assoc w,e,mul_one] at a
  exact a

end GP.Chroma.Equality.Hex
end
