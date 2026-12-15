module

public import GP.Equilateral

/-!
# 重心坐标、三角格与交错项

先用重心坐标得到高度乘以颜色数减一。再由三角格与三叉点平衡证明归一化树长的平方是整数。
当生成树边数为奇数时，取整恰好补回交错和所需的一项。
-/

@[expose] public section

/-!
## Unit directions and the triangular lattice
-/

noncomputable section
namespace GP.Chroma
open Finset
open scoped Classical

open scoped ComplexConjugate
open Complex

/-- Complex notation for the Euclidean plane. -/
def xy : Plane →ₗ[ℝ] ℂ where
  toFun x := ⟨x 0,x 1⟩
  map_add' a b := rfl
  map_smul' t a := by
    apply Complex.ext <;> simp [Complex.real_smul]

lemma xy_sq (x : Plane) : normSq (xy x) = ‖x‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,normSq_apply]
  simp only [Real.norm_eq_abs,sq_abs]
  rw [sq,sq]
  rfl

/-- The ring of Eisenstein integers, with basis 1, exp(iπ/3). -/
def Lattice (z : ℂ) := ∃ a b : ℤ, z.re = a + b/2 ∧ z.im = b*h

namespace Lattice
variable {x y z : ℂ}

lemma zero : Lattice 0 := ⟨0,0,by simp,by simp⟩
lemma one : Lattice 1 := ⟨1,0,by simp,by simp⟩

lemma add (l : Lattice x) (r : Lattice y) : Lattice (x+y) := by
  obtain ⟨a,b,i,j⟩ := l
  obtain ⟨c,d,u,v⟩ := r
  exact ⟨a+c,b+d,by rw [add_re,i,u];push_cast;ring,by rw [add_im,j,v];push_cast;ring⟩

lemma neg (l : Lattice x) : Lattice (-x) := by
  obtain ⟨a,b,i,j⟩ := l
  exact ⟨-a,-b,by rw [neg_re,i];push_cast;ring,by rw [neg_im,j];push_cast;ring⟩

lemma bar (l : Lattice x) : Lattice (conj x) := by
  obtain ⟨a,b,i,j⟩ := l
  exact ⟨a+b,-b,by rw [conj_re,i];push_cast;ring,by rw [conj_im,j];push_cast;ring⟩

lemma mul (l : Lattice x) (r : Lattice y) : Lattice (x*y) := by
  obtain ⟨a,b,i,j⟩ := l
  obtain ⟨c,d,u,v⟩ := r
  refine ⟨a*c-b*d,a*d+b*c+b*d,?_,?_⟩
  · rw [mul_re,i,j,u,v]
    push_cast
    linear_combination - (b:ℝ) * (d:ℝ) * h_sq
  rw [mul_im,i,j,u,v];push_cast;ring

lemma norm_int (l : Lattice x) : ∃ n : ℤ, normSq x = n := by
  obtain ⟨a,b,i,j⟩ := l
  refine ⟨a^2 + a*b + b^2,?_⟩
  rw [normSq_apply,i,j]
  push_cast
  linear_combination (b:ℝ)^2 * h_sq

lemma sum {E : Type} (S : Finset E) (f : E → ℂ) (k : ∀ e ∈ S, Lattice (f e)) :
    Lattice (∑ e ∈ S, f e) := by
  induction S using Finset.induction_on with
  | empty => simpa using zero
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (k i (by simp)).add (ih (fun j m => k j (mem_insert_of_mem m)))

lemma units (n : normSq x = 1) (r : x.re = -(1/2)) : Lattice x := by
  rw [normSq_apply,r] at n
  have e : (x.im-h) * (x.im+h) = 0 := by nlinarith only [n,h_sq]
  rcases mul_eq_zero.mp e with p|p
  · exact ⟨-1,1,by rw [r];norm_num,by rw [sub_eq_zero.mp p];simp⟩
  exact ⟨0,-1,by rw [r];norm_num,by rw [eq_neg_of_add_eq_zero_left p];simp⟩

/-- Two unit vectors whose sum also has unit length differ by a
rotation through 120 degrees. -/
lemma step (nx : normSq x = 1) (ny : normSq y = 1)
    (nxy : normSq (x+y) = 1) (l : Lattice x) : Lattice y := by
  rw [normSq_add,nx,ny] at nxy
  have u := units (x := x * (starRingEnd ℂ) y) (by rw [normSq_mul,normSq_conj,nx,ny,one_mul])
    (by linarith only [nxy])
  have r := (u.bar).mul l
  rw [map_mul,starRingEnd_self_apply,mul_comm (starRingEnd ℂ x) y,mul_assoc,
    mul_comm _ x,mul_conj,nx,ofReal_one,mul_one] at r
  exact r

end Lattice

end GP.Chroma
end

/-!
## Propagation through equilateral faces and through Steiner junctions
-/

noncomputable section
namespace GP.Chroma
open Finset
open scoped Classical

open GP.Poly
variable {I : Type} {D L R H : Poly I} {a b c d u v x y z i j k : I}
variable [Fintype I] {p q : I → Plane} {r ε : ℝ}

open Complex
open scoped ComplexConjugate
variable {d : ℝ} {J : Type} [Fintype J] {key : J → D.V} {A : Network (space D p key)}

namespace Lattice

lemma sub {x y : ℂ} (a : Lattice x) (b : Lattice y) : Lattice (x-y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

omit [Fintype I] in
lemma disk (g : D.Grows a b) {z : I → ℂ}
    (m : ∀ ⦃i j : I⦄, s(i,j) ∈ D.E → normSq (z j - z i) = 1)
    (ha : Lattice (z a)) (hb : Lattice (z b)) (i : I) (hi : i ∈ D.V) :
    Lattice (z i) := by
  induction g generalizing i with
  | edge =>
    simp only [rod_V,mem_insert,mem_singleton] at hi
    rcases hi with h|h
    · exact h ▸ ha
    · exact h ▸ hb
  | @ear H a b x y w g e _ _ ih =>
    have good := ih (fun _ _ v => m (mem_union_left _ v)) ha hb
    have l := good x (g.disk.verts e.1).1
    have r := good y (g.disk.verts e.1).2.1
    rw [ear_V g.disk e.1,mem_insert] at hi
    rcases hi with rfl|inH
    · have s : normSq (z i - z y) = 1 := m (by simp)
      have t : normSq (z i - z x) = 1 := m (by rw [Sym2.eq_swap];simp)
      have k := step (m (mem_union_left _ e.1)) s (by rwa [add_comm,sub_add_sub_cancel]) (r.sub l)
      simpa only [sub_add_cancel] using k.add r
    exact good i inH

omit [Fintype I] in
lemma positions (g : D.Disk) (t : D.Regular p d) (hd : 0 < d) :
    ∃ w b : ℂ, normSq w = d^2 ∧ ∀ i : D.V, Lattice ((xy (p i) - b) / w) := by
  obtain ⟨a,c,s⟩ := g
  let w := xy (p c) - xy (p a)
  have n : normSq w = d^2 := by rw [show w = _ from (map_sub xy _ _).symm,xy_sq,t s.free.1]
  have ne : w ≠ 0 := by
    intro h
    have l := (pow_pos hd 2).trans_eq n.symm
    simp [h] at l
  let z (i : I) := (xy (p i) - xy (p a)) / w
  have ha : Lattice (z a) := by simpa [z] using zero
  have hc : Lattice (z c) := by change Lattice (w / w); rw [div_self ne]; exact one
  have m ⦃i j⦄ (e : s(i,j) ∈ D.E) : normSq (z j - z i) = 1 := by
    unfold z
    rw [← sub_div,sub_sub_sub_cancel_right,← map_sub,normSq_div,xy_sq,n,t e,
      div_self (pow_pos hd 2).ne']
  exact ⟨w,xy (p a),n,fun i => disk s m ha hc _ i.property⟩

lemma turn_three {x y z : ℂ} (hx : normSq x = 1) (hy : normSq y = 1)
    (hz : normSq z = 1) (h : x + y + z = 0) :
    (Lattice x ↔ Lattice y) ∧ (Lattice y ↔ Lattice z) := by
  have a : normSq (x+y) = 1 := by rw [eq_neg_of_add_eq_zero_left h,normSq_neg,hz]
  have b : normSq (y+z) = 1 := by
    rw [add_assoc] at h
    rw [eq_neg_of_add_eq_zero_right h,normSq_neg,hx]
  exact ⟨⟨step hx hy a,step hy hx (by rwa [add_comm])⟩,⟨step hy hz b,step hz hy (by rwa [add_comm])⟩⟩

def arrowIn (u : ℂ) (A : Network (space D p key)) (e : A.E) :=
  Lattice (xy (dir A e) / u)

lemma out {u : ℂ} {v : A.V} {e : A.E} (m : A.N.Touch v e) :
    arrowIn u A e ↔ Lattice (xy (rays A v e) / u) := by
  unfold arrowIn
  rcases Best.outgoing m with a|a
  · rw [a]
  rw [a,map_neg,neg_div]
  exact ⟨neg,fun l => by simpa using l.neg⟩

lemma around (t : Best A) {u : ℂ} (n : normSq u = 1)
    {v : A.V} {e j : A.E} (m : A.N.Touch v e) (r : A.N.Touch v j) :
    arrowIn u A e ↔ arrowIn u A j := by
  by_cases h : v ∈ Set.range A.m
  · obtain ⟨i,rfl⟩ := h
    have c := (Net.around_count t.red.tree.no_loop (A.m i)).trans (t.leaves i)
    rw [card_le_one.mp c.le e (Net.mem_around.mpr m) j (Net.mem_around.mpr r)]
  obtain ⟨a,b,c,_,_,_,s,f,_⟩ := t.triple h
  have unit (k : A.E) (h : A.N.Touch v k) : normSq (xy (rays A v k)/u) = 1 := by
    rw [normSq_div,xy_sq,t.unit_ray h,n,one_pow,div_one]
  have z := turn_three
    (unit a (Net.mem_around.mp (by simp [s])))
    (unit b (Net.mem_around.mp (by simp [s])))
    (unit c (Net.mem_around.mp (by simp [s])))
    (by rw [← add_div,← add_div,← map_add,← map_add,f,map_zero,zero_div])
  have at_a (k : A.E) (d : A.N.Touch v k) :
      arrowIn u A k ↔ Lattice (xy (rays A v a)/u) := by
    rw [out d]
    have g := Net.mem_around.mpr d
    rw [s,mem_insert,mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl
    · rfl
    · exact z.1.symm
    · exact (z.1.trans z.2).symm
  exact (at_a e m).trans (at_a j r).symm

lemma directions (t : Best A) (i : J) :
    ∃ u : ℂ, normSq u = 1 ∧ ∀ e : A.E, arrowIn u A e := by
  let x := A.m i
  have n : (A.N.around x).card = 1 := (Net.around_count t.red.tree.no_loop _).trans (t.leaves _)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (A.N.around x).card by omega)
  let u := xy (dir A j)
  have un : normSq u = 1 := by unfold u;rw [xy_sq,t.dirs.unit,one_pow]
  have ne : u ≠ 0 := by intro e;simp [e] at un
  let G (v : A.V) := ∀ e, A.N.Touch v e → arrowIn u A e
  have common (a : A.E) (v : A.V) (m : A.N.Touch v a) : G v ↔ arrowIn u A a :=
    ⟨fun h => h a m,fun h _ k => (around t un m k).mp h⟩
  have eq := A.conn.const G (fun a => propext
    ((common a _ (.inl rfl)).trans (common a _ (.inr rfl)).symm))
  have base : G x := (common j _ (Net.mem_around.mp hj)).mpr (by
    change Lattice (u / u); rw [div_self ne]; exact one)
  exact ⟨u,un,fun e => (show G (A.N.src e) from (eq x _).mp base) e (.inl rfl)⟩

end Lattice

end GP.Chroma
end

/-!
## An integral squared length, by cancellation at the junctions
-/

noncomputable section
namespace GP.Chroma
open Finset
open scoped Classical

open GP.Poly
variable {I : Type} {D L R H : Poly I} {a b c d u v x y z i j k : I}
variable [Fintype I] {p q : I → Plane} {r ε : ℝ}

open Complex
open scoped ComplexConjugate
variable {d : ℝ} {J : Type} [Fintype J] {key : J → D.V} {A : Network (space D p key)}

namespace Maxwell

def term (A : Network (space D p key)) (u b w : ℂ) (v : A.V) (e : A.E) :=
  -((xy (draw A v)-b)/w) * conj (xy (rays A v e) / u)

lemma interior (t : Best A) (u b w : ℂ) {v : A.V} (h : v ∉ Set.range A.m) :
    ∑ e ∈ A.N.around v, term A u b w v e = 0 := by
  obtain ⟨i,j,k,ij,ik,jk,s,z,_⟩ := t.triple h
  rw [s,sum_insert (by simp [ij,ik]),sum_pair jk]
  simp only [term,← mul_add,← map_add,← add_div]
  rw [← add_assoc,z,map_zero,zero_div,map_zero,mul_zero]

lemma term_sum (t : Best A) (u b w : ℂ)
    (ld : ∀ e : A.E, Lattice.arrowIn u A e)
    (lp : ∀ i : D.V, Lattice ((xy (p i) - b)/w)) :
    Lattice (∑ v, ∑ e ∈ A.N.around v, term A u b w v e) := by
  apply Lattice.sum
  intro v _
  by_cases m : v ∈ Set.range A.m
  · obtain ⟨i,rfl⟩ := m
    apply Lattice.sum
    intro e h
    rw [term,drawn_mark]
    exact (lp (key i)).neg.mul ((Lattice.out (Net.mem_around.mp h)).mp (ld e)).bar
  rw [interior t _ _ _ m]
  exact Lattice.zero

lemma endpoint_sum (t : Best A) (e : A.E) (f : A.V → ℂ) :
    (∑ v, if A.N.Touch v e then f v else 0) = f (A.N.src e) + f (A.N.dst e) := by
  have term (v : A.V) : (if A.N.Touch v e then f v else 0) =
      (if A.N.src e = v then f v else 0) + (if A.N.dst e = v then f v else 0) := by
    by_cases a : A.N.src e = v
    · have b : A.N.dst e ≠ v := (t.red.tree.no_loop e).symm.trans_eq a
      simp [Net.Touch,a,b]
    simp [Net.Touch,a]
  simp only [term,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

lemma edge (t : Best A) (u b w : ℂ) (e : A.E) :
    term A u b w (A.N.src e) e + term A u b w (A.N.dst e) e =
    (len A e : ℂ) / (w * conj u) := by
  have l : rays A (A.N.src e) e = dir A e := by simp [rays,dir,Net.other,Net.δ_apply]
  have r : rays A (A.N.dst e) e = -dir A e := by
    rw [rays,Net.other,ite_eq_right (t.red.tree.no_loop _),dir,Net.δ_apply,show ∀ x y : Plane, heading (x-y) = -heading (y-x) from fun x y => by rw [heading,heading,← neg_sub y x,norm_neg,smul_neg]]
  have n : xy (dir A e) * conj (xy (dir A e)) = 1 := by
    rw [mul_conj,xy_sq,t.dirs.unit,one_pow,ofReal_one]
  have z := congrArg xy (t.dirs.vec e)
  rw [Net.δ_apply,map_sub,map_smul,Complex.real_smul] at z
  rw [term,term,l,r,map_neg,neg_div,map_neg,neg_mul_neg,neg_mul,neg_add_eq_sub]
  rw [← sub_mul,← sub_div,sub_sub_sub_cancel_right,z,map_div₀,← mul_div_mul_comm,
    mul_assoc,n,mul_one]

lemma identity (t : Best A) (u b w : ℂ) :
    (∑ v, ∑ e ∈ A.N.around v, term A u b w v e) = (A.length : ℂ) / (w * conj u) := by
  simp only [Net.around,sum_filter]
  rw [sum_comm,show A.length = ∑ e, len A e from rfl,Complex.ofReal_sum,sum_div]
  exact sum_congr rfl (fun e _ =>
    (endpoint_sum t e (fun v => term A u b w v e)).trans (edge t u b w e))

/-- In units of the common side, the squared length of a full optimum
is an integer. -/
theorem integral (t : Best A) (i : J) (g : D.Regular p d) (hd : 0 < d) :
    ∃ n : ℤ, (A.length / d)^2 = n := by
  obtain ⟨w,b,nw,lp⟩ := Lattice.positions t.disk g hd
  obtain ⟨u,nu,ld⟩ := Lattice.directions t i
  have h := term_sum t u b w ld lp
  rw [identity t] at h
  obtain ⟨n,r⟩ := h.norm_int
  rw [normSq_div,normSq_ofReal,normSq_mul,normSq_conj,nu,nw,mul_one,← sq,← div_pow] at r
  exact ⟨n,r⟩
end Maxwell

end GP.Chroma
end

/-!
## Rounding the barycentric estimate on regular disks
-/

noncomputable section
namespace GP.Spectrum
open Finset
open scoped Classical

open GP.Poly
variable {I : Type} {D L R H : Poly I} {a b c d u v x y z i j k : I}
variable [Fintype I] {p q : I → Plane} {r ε : ℝ}

open Filter Topology
variable {A : Network (D.obj p)} {d : ℝ}

lemma round_nat {m : ℕ} {n : ℤ} (w : 3 * (m:ℤ)^2 ≤ 4*n) :
    3 * (m:ℤ)^2 + ((m%2:ℕ) : ℤ)^2 ≤ 4*n := by
  rcases Nat.mod_two_eq_zero_or_one m with e|e
  · simpa [e]
  obtain ⟨k,h⟩ := Nat.odd_iff.mpr e
  rw [e]
  have f : 3 * (m:ℤ)^2 = 4*(3*(k:ℤ)^2+3*k)+3 := by rw [h];push_cast;ring
  rw [f] at w ⊢
  norm_num
  omega

lemma rounded {m : ℕ} {x : ℝ} {n : ℤ} (w : h * m ≤ x) (e : x^2 = n) :
    3 * (m:ℝ)^2 + ((m%2:ℕ) : ℝ)^2 ≤ 4*x^2 := by
  have b := pow_le_pow_left₀ (mul_nonneg h_pos.le (Nat.cast_nonneg _)) w 2
  rw [mul_pow,h_sq,e] at b
  have v : 3 * (m:ℝ)^2 ≤ 4 * n := by linarith
  have k : 3 * (m:ℤ)^2 ≤ 4 * n := by exact_mod_cast v
  rw [e]
  have r := (Int.cast_le (R := ℝ)).mpr (round_nat k)
  push_cast at r
  exact r

end GP.Spectrum
end

noncomputable section
namespace GP.Chroma
open Finset Poly Spectrum Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ} {A : Network (space D p k)}

variable {d : ℝ}

theorem height (t : Peak D p c k o B R) (s : Best A) (m : D.Regular p d) (hd : 0 < d) :
    h * d * ((Fintype.card J : ℝ)-1) ≤ A.length := by
  let root := A.m o
  obtain ⟨M,dir,_,path⟩ := A.conn.orient root
  let f : J → I := fun i => (k i).val
  have inj : Function.Injective f := Subtype.val_injective.comp t.sec.injective
  let b : A.V → J → ℝ := fun x j => (loc A x).val (f j)
  have lab : Labels M.src M.dst root b A.m := by
    refine ⟨fun _ => path _,?_,?_⟩
    · intro j
      unfold b
      rw [at_mark]
      simp [basis,f]
    · unfold b root
      rw [at_mark]
      change (∑ i, if f i = f o then (1:ℝ) else 0) = 1
      simp [inj.eq_iff]
  apply lab.lowerBound (mul_pos h_pos hd).le
  intro e
  let x := loc A (M.src e)
  let y := loc A (M.dst e)
  have less : charge M.src M.dst b e ≤ ∑ i, max (y.val i - x.val i) 0 := by
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image f))
      (fun i _ _ => le_max_right (y.val i - x.val i) 0))
    rw [sum_image inj.injOn]
    exact le_rfl
  have h0 := (mul_le_mul_of_nonneg_left less (mul_pos h_pos hd).le).trans (m.intrinsic s.toPlaced hd x y)
  apply h0.trans
  change D.intrinsic p (loc A (M.src e)) (loc A (M.dst e)) ≤
    D.intrinsic p (loc A (A.N.src e)) (loc A (A.N.dst e))
  rcases dir e with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b]
  · rw [a,b,(s.disk.conn.laws p).symm]

theorem uniform (t : Peak D p c k o B R) (all : candidates D p c = D.E)
    (g : D.Regular p d) : price c (D.obj p).dist =
    Fee.cost (↑(Fintype.card J-1)*d) (↑((Fintype.card J-1)%2)*d) := by
  have nn : ∀ i j, 0 ≤ (D.obj p).dist i j := fun _ _ => (t.disk.conn.laws p).nn _ _
  obtain ⟨W,b⟩ := realize t.sec o nn
  have same (e : indices J) : W.val.wt (D.obj p).dist e = d := by
    have m := t.candidate b e
    rw [all] at m
    exact (t.disk.length_eq p (i := W.val.src e) (j := W.val.dst e) m).trans (g m)
  rw [b.eval t.sec o nn,Fee.charge,Layers.alt_eq,Layers.charge]
  simp only [same,sum_const,card_univ,nsmul_eq_mul,← sum_mul,Layers.weight_total,
    Fintype.card_fin,Layers.price]

/-- Once every edge is a candidate of length d, both rigidity arguments
end with exactly the same height estimate and lattice rounding. -/
theorem finish_regular (t : Peak D p c k o B R) (g : Best A)
    (all : candidates D p c = D.E) (hd : 0 < d) (m : D.Regular p d) : False := by
  have b := height t g m hd
  obtain ⟨n,e⟩ := Maxwell.integral g o m hd
  let r := Fintype.card J - 1
  have low : h * r ≤ A.length / d := by
    rw [le_div_iff₀ hd,show (r:ℝ) = Fintype.card J - 1 by
      unfold r
      rw [Nat.cast_sub (show 1 ≤ Fintype.card J from le_trans (by decide) t.many),Nat.cast_one]]
    linarith only [b]
  have j := rounded low e
  rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < d^2)] at j
  have nn : 0 ≤ A.length := by
    rw [g.value]
    exact Marked.S_nonneg (Z := space D p k) (t.disk.conn.laws p) o
  apply t.bad.not_ge
  rw [uniform t all m,← g.value]
  change Fee.cost (r*d) (↑(r%2)*d) ≤ A.length
  nlinarith only [nn,j,Fee.sq_cost (r*d) (↑(r%2)*d)]

theorem finish (t : Peak D p c k o B R) (sm : Smaller I D.V.card)
    (few : Fewer (D.obj p) (Fintype.card J)) (pos : D.Positive p) (w : D.Delaunay p) : False := by
  obtain ⟨A,g⟩ := t.best few pos
  obtain ⟨all,d,hd,m⟩ := rigid t sm g w
  exact finish_regular t g all hd m

end GP.Chroma
end
