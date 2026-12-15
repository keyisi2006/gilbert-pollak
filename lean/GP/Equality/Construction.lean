module

public import GP.Equality.Reduction

/-!
# A sharp network on two rows
-/

@[expose] public section

/-! Zigzag strips with 2(k+1) regular points. Consecutive pairs are labelled
by the same column, with the upper terminal half a step to the right. -/

noncomputable section
namespace GP.Chroma.Equality.Strip
open Finset Spectrum Complex
open scoped Classical

abbrev Step (k : ℕ) := Col k ⊕ Fin k

variable {k : ℕ}

def chain (k : ℕ) : Net (Site k) (Step k) :=
  ⟨Sum.elim Sum.inl (fun i => Sum.inr i.castSucc),
    Sum.elim Sum.inr (fun i => Sum.inl i.succ)⟩

lemma connected (k : ℕ) : (chain k).Connected := by
  intro f g
  have col (i : Col k) : f (.inl i) = f (.inr i) := g (.inl i)
  have bot (i : Col k) : f (.inl 0) = f (.inl i) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans ((col _).trans (g (.inr i)))
  have each (u : Site k) : f (.inl 0) = f u := by
    cases u with
    | inl i => exact bot i
    | inr i => exact (bot i).trans (col i)
  exact fun u v => (each u).symm.trans (each v)

lemma distinct (k : ℕ) : Function.Injective (sites k) := by
  have l (i : Col k) : sites k (.inl i) 1 = 0 := rfl
  have r (i : Col k) : sites k (.inr i) 1 = h := rfl
  have a (i : Col k) : sites k (.inl i) 0 = i.val := rfl
  have b (i : Col k) : sites k (.inr i) 0 = i.val + 1/2 := rfl
  rintro (i|i) (j|j) e
  · have eq := congrArg (fun x : Plane => x 0) e
    simp only [a] at eq
    exact congrArg Sum.inl (Fin.ext (by exact_mod_cast eq))
  · have eq := congrArg (fun x : Plane => x 1) e
    exact (h_pos.ne ((l i).symm.trans (eq.trans (r j)))).elim
  · have eq := congrArg (fun x : Plane => x 1) e
    exact (h_pos.ne ((l j).symm.trans (eq.symm.trans (r i)))).elim
  have eq := congrArg (fun x : Plane => x 0) e
  simp only [b,add_left_inj] at eq
  exact congrArg Sum.inr (Fin.ext (by exact_mod_cast eq))

lemma norm_sq (x : Plane) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs]

lemma unit (e : Step k) : (chain k).wt (planar (sites k)).dist e = 1 := by
  change ‖sites k ((chain k).dst e) - sites k ((chain k).src e)‖ = 1
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq]
  cases e <;> norm_num [sites,chain,Enclose.point,PiLp.sub_apply,h_sq]

lemma count (k : ℕ) : Fintype.card (Site k) - 1 = 2*k+1 := by
  simp only [Site,Col,Fintype.card_sum,Fintype.card_fin]
  omega

lemma tree (k : ℕ) : (chain k).IsTree := by
  refine ⟨connected k,?_⟩
  simp only [Step,Site,Col,Fintype.card_sum,Fintype.card_fin]
  omega

lemma grid (k : ℕ) : Grid (sites k) 1 := by
  have n : Fintype.card (Step k) = Fintype.card (Site k) - 1 := by
    have q := (tree k).count
    omega
  let j : Step k ≃ indices (Site k) := Fintype.equivFinOfCardEq n
  refine ⟨one_pos,⟨1,0,by simp,?_⟩,
    ⟨(chain k).rename (Equiv.refl _) j,(connected k).rename (Equiv.refl _) j⟩,?_⟩
  · intro i
    rw [sub_zero,div_one]
    cases i with
    | inl i =>
      change Lattice (⟨i.val,0⟩ : ℂ)
      refine ⟨i.val,0,?_,?_⟩ <;> simp
    | inr i =>
      change Lattice (⟨i.val + 1/2,h⟩ : ℂ)
      refine ⟨i.val,1,?_,?_⟩ <;> simp
  intro i
  exact (unit (j.symm i)).le

lemma mst (k : ℕ) : (chain k).Minimum (planar (sites k)).dist := by
  let o : Site k := .inl 0
  obtain ⟨W,m⟩ := Span.exists_min o (d := (planar (sites k)).dist)
    (fun _ _ => (plane_laws _).nn _ _)
  have g := (grid k).mst (distinct k) o m (spanTree o W)
  refine ⟨connected k,fun _ _ _ c => le_trans ?_ (m.le _ _ c)⟩
  have n : Fintype.card (Step k) = Fintype.card (Site k) - 1 := by
    have q := (tree k).count;omega
  change (∑ e, (chain k).wt (planar (sites k)).dist e) ≤ ∑ e, W.val.wt (planar (sites k)).dist e
  rw [show W.val.wt (planar (sites k)).dist = fun _ => (1:ℝ) from funext g]
  simp only [unit,sum_const,card_univ,nsmul_eq_mul,n,Fintype.card_fin]
  exact le_rfl

end GP.Chroma.Equality.Strip
end

/-! The auxiliary nodes can be specified in the original coordinates.
Write r = 2k+1 and Q = 3r²+1. The displacement at site j is
(j - r*(j mod 2)) times (-1,2hr)/Q. -/

noncomputable section
namespace GP.Chroma.Equality.Strip
open Finset Spectrum
open scoped Classical RealInnerProductSpace

variable {k : ℕ}

def width (k : ℕ) : ℝ := 2*k + 1
def scale (r : ℝ) : ℝ := Real.sqrt (3*r^2+1)
def axis (r : ℝ) : Plane := Enclose.point (-1) (2*h*r)
def unitStep (r : ℝ) := (3*r^2+1)⁻¹ • axis r

lemma scale_sq (r) : scale r ^ 2 = 3*r^2+1 := Real.sq_sqrt (by positivity)
lemma scale_pos (r) : 0 < scale r := by unfold scale;positivity

lemma axis_sq (r) : ‖axis r‖^2 = 3*r^2+1 := by
  rw [norm_sq]
  change (-1:ℝ)^2 + (2*h*r)^2 = _
  linear_combination 4*r^2 * h_sq

lemma arm (r a : ℝ) : scale r * ‖a • unitStep r‖ = |a| := by
  have pos := scale_pos r
  have n : ‖axis r‖ = scale r := (sq_eq_sq₀ (norm_nonneg _) pos.le).mp
    ((axis_sq r).trans (scale_sq r).symm)
  rw [norm_smul,Real.norm_eq_abs,unitStep,norm_smul,Real.norm_eq_abs,n,
    ← scale_sq,abs_of_pos (by positivity : 0 < (scale r ^ 2)⁻¹)]
  field_simp

lemma link {r u : ℝ} {z : Plane} (a : 0 ≤ r + u)
    (b : u = 1 ∨ u = -1) (x : z 0 = 1/2) (y : z 1 = u*h) :
    scale r * ‖z + (1-u*r) • unitStep r‖ = r+u := by
  have nz : ‖z‖^2 = 1 := by
    rw [norm_sq,x,y]
    rcases b with rfl|rfl <;> nlinarith only [h_sq]
  have hdot : ⟪z,axis r⟫ = (3*u*r-1)/2 := by
    rw [dot,x,y]
    change 1/2 * (-1:ℝ) + u*h*(2*h*r) = _
    linear_combination 2*u*r * h_sq
  apply (sq_eq_sq₀ (mul_nonneg (scale_pos r).le (norm_nonneg _)) a).mp
  have pos : 0 < 3*r^2+1 := by positivity
  rw [mul_pow,scale_sq,unitStep,← mul_smul,norm_add_sq_real,nz,real_inner_smul_right,
    hdot,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,axis_sq]
  rcases b with rfl|rfl <;> field_simp <;> ring

def offsetAt (k : ℕ) : Site k → ℝ := Sum.elim
  (fun i => 2*i.val) (fun i => 2*((i.val : ℝ)-k))

def spine (k : ℕ) (i : Site k) := sites k i + offsetAt k i • unitStep (width k)

lemma diff (i j : Site k) :
    spine k j - spine k i = (sites k j - sites k i) +
      (offsetAt k j - offsetAt k i) • unitStep (width k) := by
  rw [spine,spine,sub_smul]
  abel

lemma on_col (i : Col k) :
    scale (width k) * ‖spine k (.inr i) - spine k (.inl i)‖ = width k + 1 := by
  rw [diff,show offsetAt k (.inr i) - offsetAt k (.inl i) = 1 - 1 * width k by
    simp only [offsetAt,Sum.elim_inr,Sum.elim_inl,width];ring]
  apply link (by unfold width;positivity) (Or.inl rfl)
  · change (i.val:ℝ) + 1/2 - i.val = _
    ring
  change h - 0 = _
  ring

lemma across (i : Fin k) :
    scale (width k) * ‖spine k (.inl i.succ) - spine k (.inr i.castSucc)‖ = width k + (-1) := by
  rw [diff,show offsetAt k (.inl i.succ) - offsetAt k (.inr i.castSucc) =
      1 - -1 * width k by
    simp only [offsetAt,Sum.elim_inr,Sum.elim_inl,Fin.val_succ,Fin.val_castSucc,width]
    push_cast
    ring]
  apply link (by unfold width;linarith [Nat.cast_nonneg (α := ℝ) k]) (Or.inr rfl)
  · change ((i.val+1:ℕ) : ℝ) - (i.val + 1/2) = _
    push_cast
    ring
  change 0 - h = _
  ring

end GP.Chroma.Equality.Strip
end

/-! A matching upper bound, for every even number of regular points. -/

noncomputable section
namespace GP.Chroma.Equality.Strip
open Finset Spectrum
open scoped Classical RealInnerProductSpace

variable {k : ℕ}

def links (k : ℕ) : Net (Site k ⊕ Site k) (Step k ⊕ Site k) :=
  ⟨Sum.elim (Sum.inl ∘ (chain k).src) Sum.inr,
   Sum.elim (Sum.inl ∘ (chain k).dst) Sum.inl⟩

lemma links_connected (k : ℕ) : (links k).Connected := by
  intro f h
  have m := connected k (f ∘ Sum.inl) (fun i => h (.inl i))
  have v (i : Site k ⊕ Site k) : f i = f (.inl (.inl 0)) := by
    cases i with
    | inl j => exact m j _
    | inr j => exact (h (.inr j)).trans (m j _)
  exact fun i j => (v i).trans (v j).symm

def trial (k : ℕ) : Network (planar (sites k)) :=
  ⟨_,_,links k,links_connected k, Sum.elim (spine k) (sites k),Sum.inr,rfl⟩

def bill (k : ℕ) (e : Step k ⊕ Site k) :=
  scale (width k) * (trial k).N.wt (trial k).dist e

lemma posts (i : Site k) : bill k (.inr i) = |offsetAt k i| := by
  change scale _ * ‖spine k i - sites k i‖ = _
  rw [spine,add_sub_cancel_left,arm]

lemma pair (i : Col k) : bill k (.inr (.inl i)) + bill k (.inr (.inr i)) = 2*k := by
  rw [posts,posts]
  have a : (i.val:ℝ) ≤ k := by exact_mod_cast (show i.val ≤ k from Nat.le_of_lt_succ i.isLt)
  change |2 * (i.val:ℝ)| + |2*((i.val:ℝ)-k)| = _
  rw [abs_of_nonneg (by positivity),abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr a))]
  ring

lemma total (k : ℕ) : scale (width k) * (trial k).length = (3 * width k ^ 2 + 1)/2 := by
  rw [Network.length,Net.cost,mul_sum]
  change (∑ e, bill k e) = _
  have a (i : Col k) : bill k (.inl (.inl i)) = width k + 1 := on_col i
  have b (i : Fin k) : bill k (.inl (.inr i)) = width k + -1 := across i
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,← sum_add_distrib]
  simp only [a,b,pair,sum_const,card_univ,nsmul_eq_mul,Col,Fintype.card_fin,width]
  push_cast
  ring

theorem exact_length (k : ℕ) :
    (planar (sites k)).S = Real.sqrt (3 * (2*(k:ℝ)+1)^2 + 1)/2 := by
  have b := lower (distinct k) (Sum.inl 0)
  rw [(grid k).formula (distinct k) (.inl 0),count,
    show (2*k+1)%2 = 1 by omega,Fee.cost] at b
  push_cast at b
  refine le_antisymm ?_ (by simpa using b)
  apply (Marked.S_le (Z := planar (sites k)) (plane_laws _) (trial k)).trans
  change (trial k).length ≤ scale (width k) / 2
  apply le_of_mul_le_mul_left _ (scale_pos (width k))
  rw [total,← scale_sq]
  exact le_of_eq (by ring)

theorem sharp (k : ℕ) :
    Function.Injective (sites k) ∧ Fintype.card (Site k) = 2*(k+1) ∧
    (chain k).IsTree ∧ (chain k).Minimum (planar (sites k)).dist ∧
    (chain k).cost (planar (sites k)).dist = 2*k+1 ∧
    sortedAlt ((chain k).wt (planar (sites k)).dist) = 1 ∧
    4 * (planar (sites k)).S ^ 2 = 3 * (2*(k:ℝ)+1)^2 + 1 := by
  have cnt : Fintype.card (Step k) = 2*k+1 := by
    have m := (tree k).count
    have s := count k
    omega
  refine ⟨distinct k,by simp [Site,Col];omega,tree k,mst k,?_,?_,?_⟩
  · simp only [Net.cost,unit,sum_const,card_univ,nsmul_eq_mul,cnt]
    push_cast
    ring
  · rw [constant_alt (fun e : Step k => unit e),cnt,show (2*k+1)%2 = 1 by omega]
    norm_num
  rw [exact_length,div_pow,Real.sq_sqrt (by positivity)]
  ring

end GP.Chroma.Equality.Strip
end
