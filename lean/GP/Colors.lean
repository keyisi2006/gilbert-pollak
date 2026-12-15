module

public import GP.Minima
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# 带颜色的加强式与逐块替换

颜色决定免费的连通关系。付费边保留两个实际代表，长度按原空间的距离计算。
核心命题 Good 允许保留任意外部连接。replace_all 把 Good 用于任意多块付费网络，quadratic 写出交错和。
-/

@[expose] public section

/-!
## A finite layer-cake formula for weighted spectra
-/

noncomputable section
namespace GP.Spectrum
open Finset
open scoped Classical

variable {E B : Type} [Fintype E] [Fintype B]

omit [Fintype E] in
/-- A comparison of step functions. This uses only finite sums. -/
lemma layer_nonneg (s : Finset E) (w x : E → ℝ)
    (nn : ∀ e ∈ s, 0 ≤ x e)
    (h : ∀ t : ℝ, 0 ≤ t → 0 ≤ ∑ e ∈ s, if t < x e then w e else 0) :
    0 ≤ ∑ e ∈ s, w e * x e := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with z|ne
  · rw [z,sum_empty]
  obtain ⟨i,m,small⟩ := exists_min_image s x ne
  have n := nn _ m
  have rec0 : 0 ≤ ∑ e ∈ s.erase i, w e * (x e - x i) := by
    refine ih _ (erase_ssubset m) (fun e => x e - x i) (fun e he =>
      sub_nonneg.mpr (small e (mem_of_mem_erase he))) ?_
    intro t ht
    have k := h (t+x i) (by linarith)
    rw [← add_sum_erase _ _ m, ite_eq_right (by linarith : ¬t+x i < x i),zero_add] at k
    simpa only [lt_sub_iff_add_lt] using k
  have rec1 : 0 ≤ ∑ e ∈ s, w e * (x e - x i) := by
    rw [← add_sum_erase _ _ m,sub_self,mul_zero,zero_add]
    exact rec0
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at rec1
  have aux : 0 ≤ (∑ e ∈ s, w e) * x i := by
    rcases n.eq_or_lt with h0|p
    · rw [← h0,mul_zero]
    apply mul_nonneg _ n
    apply le_trans (h 0 le_rfl)
    exact le_of_eq (sum_congr rfl (fun e he => ite_eq_left (p.trans_le (small e he))))
  exact le_trans aux (sub_nonneg.mp rec1)

def over (x : E → ℝ) (t : ℝ) : ℕ :=
  ∑ e, if t < x e then 1 else 0

def tail (w x : E → ℝ) (t : ℝ) : ℝ :=
  ∑ e, if t < x e then w e else 0

theorem of_tails {w x : E → ℝ} {u y : B → ℝ} (nx : ∀ e, 0 ≤ x e) (ny : ∀ e, 0 ≤ y e)
    (h : ∀ t, 0 ≤ t → tail w x t ≤ tail u y t) :
    ∑ e, w e * x e ≤ ∑ e, u e * y e := by
  have neg0 (c : Prop) [Decidable c] (z : ℝ) :
      (if c then -z else 0) = -(if c then z else 0) := by split <;> simp
  have a := layer_nonneg univ (Sum.elim (fun i => -w i) u) (Sum.elim x y)
    (by rintro (i|i) _; exact nx i;exact ny i) (by
      intro t ht
      rw [Fintype.sum_sum_type]
      change 0 ≤ (∑ i, if t < x i then -w i else 0) + tail u y t
      simp only [neg0, sum_neg_distrib]
      rw [neg_add_eq_sub]
      exact sub_nonneg.mpr (h t ht))
  rw [Fintype.sum_sum_type] at a
  simp only [Sum.elim_inl,Sum.elim_inr,neg_mul,sum_neg_distrib] at a
  rw [neg_add_eq_sub] at a
  exact sub_nonneg.mp a

def order (x : E → ℝ) : Fin (Fintype.card E) ≃ E :=
  let j := (Fintype.equivFin E).symm
  (Tuple.sortDesc (x ∘ j)).trans j

lemma decreasing (x : E → ℝ) : Antitone (x ∘ order x) :=
  Tuple.antitone_sortDesc (x ∘ (Fintype.equivFin E).symm)

/-- Alternating sum after sorting the weights in nonincreasing order. -/
def sortedAlt (x : E → ℝ) := Check.alt (x ∘ order x)

namespace Layers
def price (n : ℕ) : ℝ := (n % 2 : ℕ)
def weight (j : ℕ) := price (j+1) - price j

lemma weight_eq (j : ℕ) : weight j = if j%2 = 0 then 1 else -1 := by
  unfold weight price
  split
  · next h => rw [h,show (j+1)%2 = 1 by omega]; norm_num
  · next h => rw [show j%2 = 1 by omega,show (j+1)%2 = 0 by omega]; norm_num

lemma weight_total (n : ℕ) :
    (∑ i : Fin n, weight i) = price n := by
  rw [Fin.sum_univ_eq_sum_range]
  have z : price 0 = 0 := by simp [price]
  simpa only [weight,z,sub_zero] using (sum_range_sub price n)

lemma sorted_tail {n : ℕ} (x : Fin n → ℝ) (anti : Antitone x) (t : ℝ) :
    tail (fun i : Fin n => weight i) x t = price (over x t) := by
  induction n with
  | zero => simp [tail,over,price]
  | succ n ih =>
    by_cases h : t < x (Fin.last n)
    · have a (i : Fin (n+1)) : t < x i := h.trans_le (anti (Fin.le_last i))
      simp [tail,over,a,weight_total]
    · unfold tail over
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc (f := fun i : Fin (n+1) =>
        if t < x i then (1:ℕ) else 0),ite_eq_right h,ite_eq_right h,add_zero,add_zero]
      exact ih (fun i => x i.castSucc) (fun _ _ h => anti (Fin.castSucc_le_castSucc_iff.mpr h))

def charge (x : E → ℝ) := ∑ i : Fin (Fintype.card E), weight i * x (order x i)
def coeff (x : E → ℝ) (e : E) := weight ((order x).symm e).val

lemma charge_sum (x : E → ℝ) : charge x = ∑ e, coeff x e * x e := by
  rw [← (order x).sum_comp]
  simp only [charge,coeff,Equiv.symm_apply_apply]

lemma coeff_tail (x : E → ℝ) (t : ℝ) :
    tail (coeff x) x t = price (over x t) := by
  unfold tail over
  rw [← (order x).sum_comp,← (order x).sum_comp (g := fun e => if t < x e then (1:ℕ) else 0)]
  simp only [coeff,Equiv.symm_apply_apply]
  exact sorted_tail _ (decreasing x) t

lemma charge_formula {n : ℕ} (x : E → ℝ) (e : Fin n ≃ E)
    (nx : ∀ i, 0 ≤ x i) (anti : Antitone (x ∘ e)) :
    charge x = ∑ i : Fin n, weight i * x (e i) := by
  rw [charge_sum]
  have same (t : ℝ) : tail (coeff x) x t = tail (fun i : Fin n => weight i) (x ∘ e) t := by
    rw [coeff_tail,sorted_tail _ anti,over,← e.sum_comp]
    rfl
  exact le_antisymm (of_tails nx (fun i => nx (e i)) (fun t _ => (same t).le))
    (of_tails (fun i => nx (e i)) nx (fun t _ => (same t).ge))

open Filter Topology

lemma locally_sorted (x : E → ℝ) : ∀ᶠ y in 𝓝 x, Antitone (x ∘ order y) := by
  have hold : ∀ᶠ y in 𝓝 x, ∀ i j, x i < x j → y i < y j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : x i < x j
    · exact ((continuous_apply i).tendsto x |>.eventually_lt
        ((continuous_apply j).tendsto x) h).mono (fun _ h _ => h)
    · exact Eventually.of_forall (fun _ a => (h a).elim)
  filter_upwards [hold] with y l
  intro i j h
  exact le_of_not_gt fun neg => (not_lt_of_ge (decreasing y h)) (l _ _ neg)

lemma ordered (x : E → ℝ) (e : Fin (Fintype.card E) ≃ E) (a : Antitone (x ∘ e)) :
    x ∘ e = x ∘ order x := by
  let τ := e.trans (order x).symm
  have eq : x ∘ order x ∘ τ = x ∘ e := by ext i;simp [τ]
  have d : Antitone ((x ∘ order x) ∘ τ) := eq.symm ▸ a
  exact eq.symm.trans (Tuple.unique_antitone d
    (σ := τ) (τ := Equiv.refl _) (decreasing x))

lemma continuous : Continuous (charge (E := E)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  refine tendsto_iff_forall_eventually_mem.mpr ?_
  intro U hU
  have hold : ∀ᶠ y in 𝓝 x, ∀ e : Fin (Fintype.card E) ≃ E, Antitone (x ∘ e) →
      (∑ i : Fin (Fintype.card E), weight i * y (e i)) ∈ U := by
    refine eventually_all.mpr fun e => ?_
    by_cases h : Antitone (x ∘ e)
    · have val : (∑ i : Fin (Fintype.card E), weight i * x (e i)) = charge x :=
        sum_congr rfl fun i _ => congrArg (weight i * ·) (congrFun (ordered _ _ h) i)
      have ct : Continuous fun y : E → ℝ => ∑ i : Fin (Fintype.card E), weight i * y (e i) := by fun_prop
      have z := (ct.tendsto x)
      rw [val] at z
      exact (z.eventually hU).mono fun _ hu _ => hu
    · exact Eventually.of_forall fun _ a => (h a).elim
  filter_upwards [hold,locally_sorted x] with y h a using h (order y) a

lemma alt_eq (x : E → ℝ) : sortedAlt x = charge x := by
  simp only [sortedAlt,Check.alt,Function.comp_apply,charge,weight_eq]

lemma all_ones (x : E → ℝ) (t : ℝ) : tail (fun _ => 1) x t = ↑(over x t) := by
  simp [tail,over]

lemma plus_tail (x : E → ℝ) (t : ℝ) :
    tail (fun i => 1 + coeff x i) x t = ↑(over x t) + price (over x t) := by
  rw [← coeff_tail,← all_ones,tail,tail,tail,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by split <;> simp)

lemma plus (x : E → ℝ) : (∑ i, x i) + sortedAlt x = ∑ i, (1 + coeff x i) * x i := by
  rw [alt_eq,charge_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

lemma total_le {x : E → ℝ} {y : B → ℝ} (nx : ∀ e, 0 ≤ x e) (ny : ∀ e, 0 ≤ y e)
    (h : ∀ t, 0 ≤ t → over x t ≤ over y t) :
    (∑ i, x i) ≤ ∑ i, y i := by
  simpa only [one_mul] using of_tails (w := fun _ => 1) (u := fun _ => 1) nx ny
    (fun t ht => by rw [all_ones,all_ones]; exact_mod_cast h t ht)

lemma plus_le {x : E → ℝ} {y : B → ℝ} (nx : ∀ e, 0 ≤ x e) (ny : ∀ e, 0 ≤ y e)
    (h : ∀ t, 0 ≤ t → over x t ≤ over y t) :
    (∑ i, x i) + sortedAlt x ≤ (∑ i, y i) + sortedAlt y := by
  rw [plus,plus]
  apply of_tails nx ny
  intro t ht
  rw [plus_tail,plus_tail,price,price]
  have h' := h t ht
  exact_mod_cast (show over x t + over x t % 2 ≤ over y t + over y t % 2 by omega)

lemma alt_join (x : E → ℝ) (y : B → ℝ) (nx : ∀ e, 0 ≤ x e) (ny : ∀ e, 0 ≤ y e) :
    sortedAlt (Sum.elim x y) ≤ sortedAlt x + sortedAlt y := by
  simp only [alt_eq]
  let u := Sum.elim (coeff x) (coeff y)
  have e : charge x + charge y = ∑ i, u i * (Sum.elim x y i) := by
    rw [Fintype.sum_sum_type,charge_sum,charge_sum];rfl
  have nn : ∀ i, 0 ≤ Sum.elim x y i := by rintro (i|i);exact nx i;exact ny i
  rw [e,charge_sum]
  apply of_tails nn nn
  intro t _
  rw [coeff_tail,over,tail,Fintype.sum_sum_type,Fintype.sum_sum_type]
  change price (over x t + over y t) ≤ tail (coeff x) x t + tail (coeff y) y t
  rw [coeff_tail,coeff_tail,price,price,price]
  exact_mod_cast (show (over x t + over y t)%2 ≤ over x t % 2 + over y t % 2 by omega)

end Layers

lemma alt_lower {d : ℝ} {n : ℕ} {x : Fin n → ℝ} (a : Antitone x) (l : ∀ i, d ≤ x i) :
    ((n%2 : ℕ) : ℝ) * d ≤ Check.alt x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Check.alt]
  | one => simpa [Check.alt] using l 0
  | more n ih _ =>
    have s (i : Fin n) : (i.val+1+1) % 2 = i.val % 2 := by omega
    have b := ih (x := fun i => x i.succ.succ)
      (fun _ _ h => a (Fin.succ_le_succ_iff.mpr (Fin.succ_le_succ_iff.mpr h))) (fun _ => l _)
    rw [show (n+2)%2 = n%2 by omega,Check.alt,Fin.sum_univ_succ,Fin.sum_univ_succ]
    simp only [s,Fin.val_zero,Fin.val_succ,Nat.zero_add,Nat.zero_mod,Nat.mod_eq_of_lt
      (by decide : 1 < 2),one_ne_zero,ite_true,ite_false,one_mul,neg_one_mul]
    unfold Check.alt at b
    linarith only [b,a (Fin.zero_le (0 : Fin (n+1)).succ)]

lemma alt_upper {n : ℕ} {x : Fin n → ℝ} (l : ∀ i, 0 ≤ x i) :
    Check.alt x ≤ ∑ i, x i := by
  apply sum_le_sum
  intro i _
  split <;> linarith [l i]

lemma alt_sorted {n : ℕ} (x : E → ℝ) (e : Fin n ≃ E)
    (nx : ∀ i, 0 ≤ x i) (anti : Antitone (x ∘ e)) :
    sortedAlt x = Check.alt (x ∘ e) := by
  rw [Layers.alt_eq, Layers.charge_formula _ e nx anti]
  simp only [Check.alt,Function.comp_apply, Layers.weight_eq]

lemma alt_nn {x : E → ℝ} (nx : ∀ i, 0 ≤ x i) : 0 ≤ sortedAlt x := by
  simpa [sortedAlt] using alt_lower (decreasing x) (d := 0) (fun _ => nx _)

lemma alt_bound {x : E → ℝ} (nx : ∀ i, 0 ≤ x i) : sortedAlt x ≤ ∑ i, x i :=
  (alt_upper (x := x ∘ order x) (fun _ => nx _)).trans_eq ((order x).sum_comp x)

lemma alt_ct : Continuous (sortedAlt (E := E)) := by
  simp_rw [show sortedAlt (E := E) = Layers.charge from funext Layers.alt_eq]
  exact Layers.continuous

namespace Fee

/-- The corrected cost of a list of edge lengths. -/
def cost (M D : ℝ) := Real.sqrt (3*M^2 + D^2) / 2
def charge (x : E → ℝ) := cost (∑ i, x i) (sortedAlt x)

lemma pos (m d : ℝ) : 0 ≤ cost m d := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
lemma sq_cost (m d : ℝ) : 4 * (cost m d)^2 = 3*m^2 + d^2 := by
  unfold cost
  rw [div_pow, Real.sq_sqrt (by positivity)]
  ring

lemma compare {x : E → ℝ} {y : B → ℝ} (nx : ∀ e, 0 ≤ x e) (ny : ∀ e, 0 ≤ y e)
    (h : ∀ t, 0 ≤ t → over x t ≤ over y t) :
    charge x ≤ charge y := by
  have hm := Layers.total_le nx ny h
  have ha := Layers.plus_le nx ny h
  have l := alt_bound nx
  have r := alt_bound ny
  have p := alt_nn nx
  have q := alt_nn ny
  have g : 0 ≤ (∑ i, y i) + ∑ i, x i := by linarith
  have j := mul_nonneg (sub_nonneg.mpr hm) g
  have w := mul_nonneg (sub_nonneg.mpr ha) (add_nonneg q p)
  have b := mul_nonneg (sub_nonneg.mpr hm) (add_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr l))
  have k : 0 ≤ (∑ i, y i)^2 - (∑ i, x i)^2 + (sortedAlt y)^2 - (sortedAlt x)^2 := by
    linarith only [w,b]
  unfold charge cost
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.sqrt_le_sqrt
  linarith only [j,k]

lemma mono {x y : E → ℝ} (nx : ∀ e, 0 ≤ x e) (le : ∀ e, x e ≤ y e) :
    charge x ≤ charge y := by
  apply compare nx (fun e => (nx e).trans (le e))
  intro t _
  apply sum_le_sum
  intro i _
  split
  · next h => rw [ite_eq_left (h.trans_le (le i))]
  · exact Nat.zero_le _

lemma triangle (m d n e : ℝ) : cost (m+n) (d+e) ≤ cost m d + cost n e := by
  have h : 3*m*n+d*e ≤ 4*cost m d*cost n e := by
    have u : (3*m*n+d*e)^2 ≤ (4*cost m d*cost n e)^2 := by
      calc
        _ ≤ (3*m^2 + d^2)*(3*n^2 + e^2) := by
          linarith only [sq_nonneg (m*e-n*d)]
        _ = _ := by rw [← sq_cost,← sq_cost n e]; ring
    nlinarith only [u, mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) (pos m d)) (pos n e)]
  have w := sq_cost (m+n) (d+e)
  have v := add_nonneg (pos m d) (pos n e)
  nlinarith only [v,w,h,sq_cost m d,sq_cost n e]

lemma subadd (x : E → ℝ) (y : B → ℝ) (nx : ∀ e, 0 ≤ x e) (ny : ∀ e, 0 ≤ y e) :
    charge (Sum.elim x y) ≤ charge x + charge y := by
  have j := Layers.alt_join x y nx ny
  have n := alt_nn (x := Sum.elim x y) (by rintro (i|i);exact nx i;exact ny i)
  unfold charge
  rw [Fintype.sum_sum_type]
  apply le_trans _ (triangle _ _ _ _)
  unfold cost
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (add_le_add le_rfl
    (pow_le_pow_left₀ n j 2))) (by norm_num)

lemma zero {x : E → ℝ} (h : ∀ e, x e = 0) : charge x = 0 := by
  simp [charge,cost,sortedAlt,Check.alt,h]

lemma le_sum {x : E → ℝ} (nn : ∀ e, 0 ≤ x e) : charge x ≤ ∑ e, x e := by
  have a := pow_le_pow_left₀ (alt_nn nn) (alt_bound nn) 2
  unfold charge
  nlinarith only [a,sq_cost (∑ i, x i) (sortedAlt x),sum_nonneg (s := univ) (fun i _ => nn i)]

lemma continuous : Continuous (charge (E := E)) := by
  unfold charge cost
  have a := alt_ct (E := E)
  fun_prop

end Fee

end GP.Spectrum
end

/-!
## Kruskal counts and the minimum spectral charge
-/

noncomputable section
namespace GP.Spectrum
open Finset
open scoped Classical

variable {V E B : Type} [Fintype E] [Fintype B]
  {N : Net V E} {A : Net V B} {d : V → V → ℝ}

/-- Deleting an edge of a minimum tree leaves no strictly cheapest
replacement across its cut. The potential formulation avoids picking paths. -/
theorem expensive (m : N.Minimum d) {x y : V} {e : E}
    (lt : d x y < N.wt d e) :
    ∃ g : V → ℝ, g x = g y ∧ g (N.dst e) - g (N.src e) = 1 ∧
      ∀ j, j ≠ e → g (N.dst j) = g (N.src j) := by
  let Q : Net V E := ⟨fun j => if j = e then x else N.src j,
    fun j => if j = e then y else N.dst j⟩
  have bad : ¬ Q.Connected := by
    intro c
    apply (m.le _ _ c).not_gt
    have strict : Q.wt d e < N.wt d e := by simpa [Net.wt,Q] using lt
    apply sum_lt_sum _ ⟨e,mem_univ e,strict⟩
    intro j _
    by_cases a : j = e
    · exact a.symm ▸ strict.le
    · simp [Net.wt,Q,a]
  unfold Net.Connected at bad
  push Not at bad
  obtain ⟨f,b,u,v,ne⟩ := bad
  have h : f x = f y := by simpa [Q] using b e
  have k (j : E) (a : j ≠ e) : f (N.src j) = f (N.dst j) := by simpa [Q,a] using b j
  have z : f (N.dst e) - f (N.src e) ≠ 0 := by
    intro eq
    apply ne
    apply m.connected f
    intro j
    by_cases a : j = e
    · rw [a,(sub_eq_zero.mp eq)]
    · exact k j a
  refine ⟨fun i => f i / (f (N.dst e) - f (N.src e)),?_,?_,?_⟩
  · dsimp only;rw [h]
  · rw [← sub_div, div_self z]
  · intro j a;dsimp only;rw [k _ a]

/-- Edges of cost at most t in a minimum tree already connect the endpoints
of every pair of cost at most t. -/
theorem cheap (m : N.Minimum d) {f : V → ℝ} {t : ℝ}
    (h : ∀ e, N.wt d e ≤ t → f (N.src e) = f (N.dst e)) {x y : V} (le : d x y ≤ t) :
    f x = f y := by
  let L := univ.filter fun e => t < N.wt d e
  choose g a b c using fun e : L => expensive m (le.trans_lt (mem_filter.mp e.property).2)
  let u := ∑ e : L, N.δ ℝ f e • g e
  have eq (i : E) : N.δ ℝ u i = N.δ ℝ f i := by
    unfold u
    rw [map_sum, Finset.sum_apply]
    by_cases z : i ∈ L
    · let e : L := ⟨i,z⟩
      rw [sum_eq_single e]
      · rw [map_smul,Pi.smul_apply,smul_eq_mul,Net.δ_apply N ℝ (g e), b e,mul_one]
      · intro j _ ne
        rw [map_smul,Pi.smul_apply,Net.δ_apply N ℝ (g j),
          c j i (by intro k;exact ne (Subtype.ext k.symm)),sub_self,smul_zero]
      · simp
    · rw [sum_eq_zero]
      · have p : N.wt d i ≤ t := le_of_not_gt fun e => z (mem_filter.mpr ⟨mem_univ _,e⟩)
        rw [Net.δ_apply,h i p,sub_self]
      · intro j _
        rw [map_smul,Pi.smul_apply,Net.δ_apply N ℝ (g j),
          c j i (by intro k;exact z (k.symm ▸ j.property)),sub_self,smul_zero]
  have c1 := m.connected (fun v => f v - u v) (by
    intro i
    have s := eq i
    rw [Net.δ_apply,Net.δ_apply] at s
    linarith only [s]) x y
  have c2 : u x = u y := by
    unfold u
    rw [Finset.sum_apply,Finset.sum_apply]
    exact sum_congr rfl fun i _ => by rw [Pi.smul_apply,Pi.smul_apply,a]
  linarith only [c1,c2]

variable [Fintype V]

lemma low_high (t : ℝ) (x : E → ℝ) :
    (univ.filter (fun e => x e ≤ t)).card + over x t = Fintype.card E := by
  rw [over,← card_filter]
  simpa [not_le] using (card_filter_add_card_filter_not (s := univ) (fun e => x e ≤ t))

theorem fewest_over (m : N.Minimum d) (k : N.IsTree) (c : A.Connected) (v : V)
    (t : ℝ) : over (N.wt d) t ≤ over (A.wt d) t := by
  let L := univ.filter (fun e => N.wt d e ≤ t)
  let R := univ.filter (fun e => t < A.wt d e)
  have conn : ((N.onEdges L).both (A.onEdges R)).Connected := by
    intro f h
    have lo (j : E) (a : N.wt d j ≤ t) : f (N.src j) = f (N.dst j) :=
      h (Sum.inl ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩⟩)
    apply c f
    intro j
    rcases le_or_gt (A.wt d j) t with a|a
    · exact cheap m lo a
    · exact h (Sum.inr ⟨j,mem_filter.mpr ⟨mem_univ _,a⟩⟩)
  have p := conn.card v
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,k.count] at p
  have e : L.card + over (N.wt d) t = Fintype.card E := low_high _ _
  have q : R.card = over (A.wt d) t := card_filter _ _
  omega

namespace Fee

def value (d : V → V → ℝ) :=
  ⨅ W : Span V, charge (W.val.wt d)

lemma span_min (v : V) (nn : ∀ x y, 0 ≤ d x y) :
    ∃ W : Span V, W.val.Minimum d ∧ charge (W.val.wt d) = value d := by
  obtain ⟨W,m⟩ := Span.exists_min v nn
  have tree : W.val.IsTree := by
    have a : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    exact ⟨W.property,by rw [Fintype.card_fin];omega⟩
  have l : IsLeast (Set.range (fun T : Span V => charge (T.val.wt d)))
      (charge (W.val.wt d)) := by
    refine ⟨⟨W,rfl⟩,?_⟩
    rintro _ ⟨T,rfl⟩
    exact compare (fun _ => nn _ _) (fun _ => nn _ _)
      (fun t _ => fewest_over m tree T.property v t)
  exact ⟨W,m,l.csInf_eq.symm⟩

lemma value_le (v : V) (nn : ∀ x y, 0 ≤ d x y) (conn : A.Connected) :
    value d ≤ charge (A.wt d) := by
  obtain ⟨W,m,e⟩ := span_min v nn
  have a : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have tree : W.val.IsTree := ⟨W.property,by rw [Fintype.card_fin];omega⟩
  rw [← e]
  exact compare (fun _ => nn _ _) (fun _ => nn _ _)
    (fun t _ => fewest_over m tree conn v t)

lemma value_eq (v : V) (nn : ∀ x y, 0 ≤ d x y)
    (m : N.Minimum d) (k : N.IsTree) : value d = charge (N.wt d) := by
  refine le_antisymm (value_le v nn m.connected) ?_
  obtain ⟨W,_,e⟩ := span_min v nn
  rw [← e]
  exact compare (fun _ => nn _ _) (fun _ => nn _ _) (fun t _ => fewest_over m k W.property v t)

lemma cont_value {X : Type*} [TopologicalSpace X] (v : V) {D : X → V → V → ℝ}
    (h : ∀ i j, Continuous fun z => D z i j) :
    Continuous fun z => value (D z) := by
  let := Span.nonempty v
  apply continuous_finite_min (X := Span V)
  intro W
  exact continuous.comp (continuous_pi (f := fun z => W.val.wt (D z)) fun _ => h _ _)

end Fee

end GP.Spectrum
end

/-!
## Direct first variation of the quadratic cost
The order used below may be the order at the perturbed configuration.
The old configuration need only be weakly decreasing in that order.
-/

noncomputable section
namespace GP.Spectrum
open Finset Filter Topology
open scoped Classical

def offset (m d : ℝ) (k : ℕ) :=
  (3*m^2+d^2)/(3*m*k+d*↑(k%2))

lemma offset_normal {m d : ℝ} {k : ℕ} (p : 0 < m) (n : 0 ≤ d) (h : 0 < k) :
    3*m*(m - k*offset m d k) + d*(d - ↑(k%2)*offset m d k) = 0 := by
  have hp : 0 < 3*m*k+d*↑(k%2) := by positivity
  have hd : (3*m*k+d*↑(k%2))*offset m d k = 3*m^2+d^2 := mul_div_cancel₀ _ hp.ne'
  linarith only [hd]

/-- The sorted entries dominate the tangent prediction. Projecting on the
old vector and then completing two squares avoids any strict-order assumption. -/
theorem tangent {n : ℕ} (x y : Fin n → ℝ) (t d : ℝ)
    (nx : ∀ i, 0 ≤ x i) (ha : Antitone x)
    (hd : 3*(∑ i, x i)*((∑ i, x i)-n*d) +
      Check.alt x*(Check.alt x-↑(n%2)*d) = 0)
    (h : ∀ i, x i + t*(x i-d) ≤ y i) :
    Fee.cost (∑ i, x i) (Check.alt x) ≤ Fee.cost (∑ i, y i) (Check.alt y) := by
  let m := ∑ i, x i
  let a := Check.alt x
  let b := Check.alt y
  let l := ∑ i, y i
  let w (i : Fin n) := if i.val % 2 = 0 then (1:ℝ) else -1
  have sw : ∑ i, w i = (↑(n%2) : ℝ) := by
    simp only [w,← Layers.weight_eq,Layers.weight_total,Layers.price]
  have hn : 0 ≤ a := by simpa [a] using alt_lower ha (d := 0) nx
  have hu : a ≤ m := alt_upper nx
  have pm : 0 ≤ m := sum_nonneg (fun i _ => nx i)
  have diff : 0 ≤ (∑ i, (3*m+a*w i)*(y i - (x i+t*(x i-d)))) := by
    refine sum_nonneg fun i _ => mul_nonneg ?_ (sub_nonneg.mpr (h i))
    unfold w
    split <;> linarith
  have step : 0 ≤ 3*m*(l-m)+a*(b-a) := by
    have eq (i : Fin n) :
        (3*m+a*w i)*(y i-(x i+t*(x i-d))) =
        3*m*y i - 3*m*x i - t*(3*m*x i - 3*m*d) +
        (a*(w i*y i) - a*(w i*x i) - t*(a*(w i*x i) - a*d*w i)) := by ring
    simp only [eq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sw] at diff
    change 0 ≤ 3*m*l - 3*m*m - t*(3*m*m - 3*m*(↑n*d)) +
      (a*b - a*a - t*(a*a - a*d*↑(n%2))) at diff
    change 3*m*(m-n*d)+a*(a-↑(n%2)*d) = 0 at hd
    linarith only [diff, congrArg (t * ·) hd]
  change Fee.cost m a ≤ Fee.cost l b
  nlinarith only [Fee.sq_cost m a,Fee.sq_cost l b,step,
    sq_nonneg (l-m),sq_nonneg (b-a),Fee.pos l b]

lemma compare_step {E : Type} [Fintype E] {x y : E → ℝ} {t : ℝ}
    (nx : ∀ i, 0 ≤ x i) (sort : Antitone (x ∘ order y))
    (p : 0 < ∑ i, x i) (h : 0 < Fintype.card E)
    (step : ∀ i, x i + t * (x i - offset (∑ i, x i) (sortedAlt x) (Fintype.card E)) ≤ y i) :
    Fee.charge x ≤ Fee.charge y := by
  let e := order y
  let d := offset (∑ i, x i) (sortedAlt x) (Fintype.card E)
  have v : 3*(∑ i, (x ∘ e) i)*((∑ i, (x ∘ e) i)-↑(Fintype.card E)*d) +
      Check.alt (x ∘ e)*(Check.alt (x ∘ e)-↑(Fintype.card E%2)*d) = 0 := by
    rw [← alt_sorted x e nx sort,show (∑ i, (x ∘ e) i) = ∑ i, x i from e.sum_comp x]
    exact offset_normal p (alt_nn nx) h
  have b := tangent (x ∘ e) (y ∘ e) t d (fun i => nx _) sort v (fun i => step (e i))
  rw [← alt_sorted x e nx sort,show (∑ i, (x ∘ e) i) = ∑ i, x i from e.sum_comp x,
    show (∑ i, (y ∘ e) i) = ∑ i, y i from e.sum_comp y] at b
  exact b



end GP.Spectrum
end

/-! Replacing one connected paid piece in the presence of arbitrary exterior links. -/

noncomputable section
namespace GP.Chroma
open Finset Spectrum
open scoped Classical

variable {V J K B U E : Type} {d : V → V → ℝ} {g : U → U → ℝ}
  {k : J → V} {l : K → V} {r : B → V} {R : V → V → Prop} {a b : ℝ}

def Same (k : J → V) (f : V → ℝ) := ∀ i j, f (k i) = f (k j)
def Respects (R : V → V → Prop) (f : V → ℝ) := ∀ x y, R x y → f x = f y
def Total (R : V → V → Prop) (k : J → V) :=
  ∀ f, Respects R f → Same k f → ∀ x y, f x = f y
def Along (N : Net V E) (f : V → ℝ) := ∀ i, f (N.src i) = f (N.dst i)

def Offer (d : V → V → ℝ) (R : V → V → Prop) (a : ℝ) :=
  ∃ (E : Type) (_ : Fintype E) (N : Net V E),
    (∀ f, Respects R f → Along N f → ∀ x y, f x = f y) ∧ Fee.charge (N.wt d) ≤ a

def Works (d : V → V → ℝ) (k : J → V) (a : ℝ) :=
  ∀ R, Total R k → Offer d R a

lemma Works.mono (h : Works d k a) (le : a ≤ b) : Works d k b := by
  intro R u
  obtain ⟨E,fi,N,c,t⟩ := h R u
  exact ⟨E,fi,N,c,t.trans le⟩

def identifies (R : V → V → Prop) (i j : V) := ∀ f, Respects R f → f i = f j

lemma represented (t : Total R k) (o : J) (x : V) : ∃ j, identifies R x (k j) := by
  by_contra! h
  let f (a : V) := if identifies R x a then (1:ℝ) else 0
  have p : Respects R f := by
    intro a b r
    have e : identifies R x a ↔ identifies R x b :=
      ⟨fun m u v => (m u v).trans (v a b r),fun m u v => (m u v).trans (v a b r).symm⟩
    simp only [f,e]
  have s : Same k f := by intro i j; simp [f,h]
  have q := t f p s x (k o)
  have w : identifies R x x := fun _ _ => rfl
  simp [f,h,w] at q

lemma Works.map {m : K → U} (h : Works g m a) (i : U → V)
    (nn : ∀ x y, 0 ≤ d x y) (le : ∀ x y, d (i x) (i y) ≤ g x y) :
    Works d (i ∘ m) a := by
  intro R u
  let L := fun x y => identifies R (i x) (i y)
  have tt : Total L m := by
    intro f p s
    let hit (x : V) := ∃ y, identifies R (i y) x
    let F (x : V) := if w : hit x then f w.choose else 0
    have ev (x : U) (z : V) (e : identifies R (i x) z) : F z = f x := by
      have w : hit z := ⟨x,e⟩
      rw [show F z = f w.choose from dite_eq_left w]
      exact p _ _ fun j l => (w.choose_spec j l).trans (e j l).symm
    have idn (x : U) := ev x _ (fun _ _ => rfl)
    have keeps : Respects R F := by
      intro x y r
      by_cases g : hit x
      · obtain ⟨v,l⟩ := g
        exact (ev v x l).trans (ev v y (fun j a => (l j a).trans (a _ _ r))).symm
      have k : ¬hit y := fun ⟨v,l⟩ => g ⟨v,fun j a => (l j a).trans (a _ _ r).symm⟩
      simp [F,g,k]
    have eq : Same (i ∘ m) F := fun x y => (idn _).trans ((s x y).trans (idn _).symm)
    exact fun x y => (idn _).symm.trans ((u F keeps eq (i x) (i y)).trans (idn _))
  obtain ⟨E,fi,N,t,c⟩ := h L tt
  refine ⟨E,fi,N.mapV i,?_,(Fee.mono (fun _ => nn _ _) (y := N.wt g)
    (fun _ => le _ _)).trans c⟩
  intro f p s
  exact u f p (fun x y => t (f ∘ i) (fun _ _ r => r f p) s _ _)

lemma Works.join (h : Works d l a) (w : Works d r b) (nn : ∀ x y, 0 ≤ d x y)
    (cover : ∀ f, Same l f → Same r f → Same k f) : Works d k (a+b) := by
  intro R u
  let L (x y : V) := R x y ∨ ∃ i j, r i = x ∧ r j = y
  have left : Total L l := fun f t s => u f (fun _ _ z => t _ _ (.inl z))
    (cover f s (fun i j => t _ _ (.inr ⟨i,j,rfl,rfl⟩)))
  obtain ⟨E,fi,N,c,t⟩ := h L left
  let P (x y : V) := R x y ∨ ∃ e, N.src e = x ∧ N.dst e = y
  have right : Total P r := by
    intro f q s
    apply c f _ (fun e => q _ _ (.inr ⟨e,rfl,rfl⟩))
    rintro x y (a|⟨i,j,rfl,rfl⟩)
    · exact q x y (.inl a)
    · exact s i j
  obtain ⟨A,fa,M,o,v⟩ := w P right
  have eq : (N.both M).wt d = Sum.elim (N.wt d) (M.wt d) := by funext e; cases e <;> rfl
  refine ⟨_,inferInstance,N.both M,?_,?_⟩
  · intro f y z
    apply o f _ (fun e => z (Sum.inr e))
    rintro x y' (a|⟨i,rfl,rfl⟩)
    · exact y _ _ a
    · exact z (Sum.inl i)
  · rw [eq]
    exact (Fee.subadd _ _ (fun _ => nn _ _) (fun _ => nn _ _)).trans (add_le_add t v)

lemma Works.flat (k : J → V) (zero : ∀ i j, d (k i) (k j) = 0) [Fintype J] :
    Works d k 0 := by
  intro R t
  let N : Net V (J × J) := ⟨k ∘ Prod.fst,k ∘ Prod.snd⟩
  exact ⟨_,inferInstance,N,fun f h a => t f h (fun i j => a (i,j)),
    (Fee.zero (x := N.wt d) (fun i => zero i.1 i.2)).le⟩

lemma Works.zero_move [Fintype J] {u : J → V} (h : Works d k a)
    (nn : ∀ x y, 0 ≤ d x y) (z : ∀ j, d (k j) (u j) = 0) : Works d u a := by
  intro R t
  let P (x y : V) := R x y ∨ ∃ j, k j = x ∧ u j = y
  have v : Total P k := by
    intro f e s
    have eq (i : J) : f (k i) = f (u i) := e _ _ (.inr ⟨i,rfl,rfl⟩)
    exact t f (fun _ _ r => e _ _ (.inl r)) fun i j => (eq i).symm.trans ((s i j).trans (eq j))
  obtain ⟨E,fi,N,c,w⟩ := h P v
  let M : Net V J := ⟨k,u⟩
  have eq : (N.both M).wt d = Sum.elim (N.wt d) (M.wt d) := by funext e; cases e <;> rfl
  refine ⟨_,inferInstance,N.both M,?_,?_⟩
  · intro f y q
    apply c f _ (fun e => q (Sum.inl e))
    rintro x y' (u|⟨j,rfl,rfl⟩)
    · exact y _ _ u
    · exact q (Sum.inr j)
  · rw [eq]
    have yz : Fee.charge (M.wt d) = 0 := Fee.zero z
    exact (Fee.subadd _ _ (fun _ => nn _ _) (fun _ => nn _ _)).trans
      ((add_le_add w yz.le).trans_eq (add_zero _))

end GP.Chroma
end

/-! The induction property and its behavior under contractions and point gluings. -/

noncomputable section
namespace GP.Chroma
open Finset Spectrum
open scoped Classical

abbrev part (Z : Marked) {J : Type} [Fintype J] (k : J → Z.I) :=
  instanceOf (Z.point ∘ k) Z.d

def Good (Z : Marked) := ∀ (J : Type) [Fintype J] (k : J → Z.I), Nonempty J →
  Works Z.dist k (part Z k).S

variable {Z L Y : Marked} {J K : Type} [Fintype J] [Fintype K] {k : J → Z.I}

lemma project_cost (u : Block Z L) (l : Laws L.d)
    (a : J → L.I) (fix : ∀ i, L.d (u.project (Z.point (k i))) (L.point (a i)) = 0)
    (T : Network (part Z k)) :
    (part L a).S ≤ T.N.cost (fun v w => u.metric (T.p v) (T.p w)) := by
  -- Reuse the same attachment edges after projection. Each has length zero.
  let U : Network (part L a) :=
    ⟨T.V ⊕ J,T.E ⊕ J,T.attach.N,T.attach.conn,
      Sum.elim (u.project ∘ T.p) (L.point ∘ a),Sum.inr,rfl⟩
  apply (Marked.S_le (Z := part L a) l U).trans
  let edge (e : T.E ⊕ J) := U.N.wt U.dist e
  apply (Fintype.sum_sum_type edge).le.trans
  have zero (j : J) : edge (Sum.inr j) = 0 := by
    change L.d (u.project (T.p (T.m j))) (L.point (a j)) = 0
    rw [show T.p (T.m j) = Z.point (k j) from congrFun T.marks _,fix]
  rw [sum_eq_zero (s := univ) (fun j _ => zero j),add_zero]
  exact le_rfl

lemma reduction (u : Reduction Z L) (z : Laws Z.d) (l : Laws L.d) (h : Good L) : Good Z := by
  intro J fi k o
  choose a ha using fun j => u.cover (k j)
  have nz (j) : Z.dist (u.index (a j)) (k j) = 0 :=
    (z.symm _ _).trans (ha j)
  have fix (j) : L.d (u.project (Z.point (k j))) (L.point (a j)) = 0 := by
    have zero : u.metric (Z.point (k j)) (Z.point (u.index (a j))) = 0 :=
      le_antisymm ((u.short _ _).trans_eq (ha j)) (l.nn _ _)
    exact le_antisymm ((l.tri _ _ _).trans_eq (by rw [show L.d _ _ = 0 from zero,u.match_site,add_zero])) (l.nn _ _)
  have le : (part L a).S ≤ (part Z k).S := by
    obtain ⟨i⟩ := o
    apply Marked.le_S i
    intro T
    exact (project_cost u.toBlock l a fix T).trans (sum_le_sum fun _ _ => u.short _ _)
  exact (((h J a o).map u.index (z.pull Z.point).nn u.compare).mono le).zero_move
    (z.pull Z.point).nn nz

end GP.Chroma
end

/-! From an arbitrary exterior to a finite palette of actual colors. -/

noncomputable section
namespace GP.Chroma
open Finset Spectrum Filter Topology
open scoped Classical
variable {V J : Type} [Fintype V] [Fintype J] {c : V → J} {k : J → V}
    {d : V → V → ℝ} {R : V → V → Prop} {b : ℝ}

def colorDist (c : V → J) (d : V → V → ℝ) (i j : J) :=
  ⨅ x : {p : V × V // c p.1 = i ∧ c p.2 = j}, d x.val.1 x.val.2

omit [Fintype J] in
lemma liftPair (sec : Function.LeftInverse c k) (d : V → V → ℝ) (i j : J) :
    ∃ x y, c x = i ∧ c y = j ∧ d x y = colorDist c d i j ∧
      ∀ u v, c u = i → c v = j → d x y ≤ d u v := by
  let A := {p : V × V // c p.1 = i ∧ c p.2 = j}
  let f (x : A) := d x.val.1 x.val.2
  let _ : Nonempty A := ⟨⟨(k i,k j),sec i,sec j⟩⟩
  obtain ⟨a,_,h⟩ := exists_min_image univ f univ_nonempty
  have eq : IsLeast (Set.range f) (f a) :=
    ⟨⟨a,rfl⟩,by rintro _ ⟨x,rfl⟩;exact h x (mem_univ _)⟩
  exact ⟨_,_,a.property.1,a.property.2,eq.csInf_eq.symm,
    fun u v p q => h ⟨(u,v),p,q⟩ (mem_univ _)⟩

omit [Fintype J] in
lemma color_le (s : Function.LeftInverse c k) (d : V → V → ℝ) (x y : V) :
    colorDist c d (c x) (c y) ≤ d x y := by
  obtain ⟨_,_,_,_,eq,h⟩ := liftPair s d (c x) (c y)
  exact eq.ge.trans (h x y rfl rfl)

omit [Fintype J] in
lemma color_nn (s : Function.LeftInverse c k) (nn : ∀ i j, 0 ≤ d i j) (x y : J) :
    0 ≤ colorDist c d x y := by
  obtain ⟨_,_,_,_,eq,_⟩ := liftPair s d x y
  exact (nn _ _).trans_eq eq

omit [Fintype J] in
lemma color_cont {X : Type} [TopologicalSpace X] {g : X → V → V → ℝ}
    (s : Function.LeftInverse c k) (h : ∀ x y, Continuous fun z => g z x y) (i j : J) :
    Continuous fun z => colorDist c (g z) i j := by
  let _ : Nonempty {p : V × V // c p.1 = i ∧ c p.2 = j} :=
    ⟨⟨(k i,k j),s i,s j⟩⟩
  exact continuous_finite_min (fun _ => h _ _)

abbrev indices (J : Type) [Fintype J] := Fin (Fintype.card J - 1)

/-- A connected family of exactly one fewer representative pairs than colors. -/
abbrev TreeList (c : V → J) :=
  {U : Net V (indices J) // (U.mapV c).Connected}
def Exact (c : V → J) (d : V → V → ℝ) (W : TreeList c) :=
  (W.val.mapV c).Minimum (colorDist c d) ∧
    W.val.wt d = (W.val.mapV c).wt (colorDist c d)

lemma realize (s : Function.LeftInverse c k) (o : J) (nn : ∀ i j, 0 ≤ d i j) :
    ∃ W : TreeList c, Exact c d W := by
  obtain ⟨T,m⟩ := Span.exists_min o (color_nn s nn)
  choose x y a b e _ using fun j => liftPair s d (T.val.src j) (T.val.dst j)
  let U : Net V (Fin (Fintype.card J - 1)) := ⟨x,y⟩
  have eq : U.mapV c = T.val := by
    change Net.mk (c ∘ x) (c ∘ y) = _
    rw [show c ∘ x = T.val.src from funext a,show c ∘ y = T.val.dst from funext b]
  refine ⟨⟨U,eq.symm ▸ m.connected⟩,?_⟩
  change (U.mapV c).Minimum _ ∧ U.wt _ = (U.mapV c).wt _
  rw [eq]
  exact ⟨m,funext e⟩

def price (c : V → J) (d : V → V → ℝ) := Fee.value (colorDist c d)

lemma Exact.eval {W : TreeList c} (h : Exact c d W)
    (s : Function.LeftInverse c k) (o : J) (nn : ∀ i j, 0 ≤ d i j) :
    price c d = Fee.charge (W.val.wt d) := by
  have p : 0 < Fintype.card J := Fintype.card_pos_iff.mpr ⟨o⟩
  have t : (W.val.mapV c).IsTree := ⟨W.property,by rw [Fintype.card_fin];omega⟩
  rw [price,h.2]
  exact Fee.value_eq o (color_nn s nn) h.1 t

lemma price_of_offer (s : Function.LeftInverse c k) (o : J) (nn : ∀ i j, 0 ≤ d i j)
    (h : Offer d (fun i j => c i = c j) b) : price c d ≤ b := by
  obtain ⟨E,fi,T,conn,t⟩ := h
  have u : (T.mapV c).Connected := by
    intro f g x y
    simpa only [Function.comp_apply,s x,s y] using
      conn (f ∘ c) (fun _ _ e => congrArg f e) g (k x) (k y)
  refine (Fee.value_le o (color_nn s nn) u).trans ?_
  exact (Fee.mono (fun _ => color_nn s nn _ _) (y := T.wt d)
    (fun _ => color_le s d _ _)).trans t

lemma Works.price_le {Z : Marked} {k : J → Z.I} {b : ℝ} {c : Z.I → J}
    (w : Works Z.dist k b) (law : Laws Z.d) (sec : Function.LeftInverse c k) (o : J) :
    price c Z.dist ≤ b := by
  apply price_of_offer sec o (fun _ _ => law.nn _ _)
  apply w
  intro f m u x y
  exact (m _ _ (sec (c x)).symm).trans ((u _ _).trans (m _ _ (sec (c y))))

lemma offer_of_price (s : Function.LeftInverse c k) (o : J) (nn : ∀ i j, 0 ≤ d i j)
    (h : price c d ≤ b) (rel : ∀ i, identifies R i (k (c i))) : Offer d R b := by
  obtain ⟨W,w⟩ := realize s o nn
  refine ⟨_,inferInstance,W.val,?_,(w.eval s o nn).ge.trans h⟩
  intro f a u x y
  have l (i) := rel i f a
  have g : Along (W.val.mapV c) (f ∘ k) :=
    fun e => (l _).symm.trans ((u e).trans (l _))
  exact (l x).trans ((W.property (f ∘ k) g (c x) (c y)).trans (l y).symm)

def IsMST (c : V → J) (d : V → V → ℝ) (T : TreeList c) : Prop :=
  ∀ U : TreeList c, T.val.cost d ≤ U.val.cost d

lemma exact_iff (o : J) (sur : Function.Surjective c) (nn : ∀ i j, 0 ≤ d i j)
    (T : TreeList c) : Exact c d T ↔ IsMST c d T := by
  obtain ⟨k,s⟩ := sur.hasRightInverse
  have le (W : TreeList c) (e) :
      (W.val.mapV c).wt (colorDist c d) e ≤ W.val.wt d e := color_le s d _ _
  have low (W : TreeList c) (m : Exact c d W) (U : TreeList c) :
      W.val.cost d ≤ (U.val.mapV c).cost (colorDist c d) := by
    rw [Net.cost,m.2]
    exact m.1.le _ _ U.property
  constructor
  · intro a U
    exact (low T a U).trans (sum_le_sum fun e _ => le U e)
  intro b
  obtain ⟨W,m⟩ := realize s o nn
  have high := (b W).trans (low W m T)
  have same : (T.val.mapV c).cost (colorDist c d) = T.val.cost d :=
    le_antisymm (sum_le_sum fun e _ => le T e) high
  refine ⟨⟨T.property,?_⟩,funext fun e => ?_⟩
  · intro E inst U conn
    have u := m.1.le _ U conn
    rw [Net.cost,← m.2] at u
    exact same.le.trans ((b W).trans u)
  exact ((sum_eq_sum_iff_of_le (fun i (_ : i ∈ univ) => le T i)).mp same e (mem_univ _)).symm

lemma stable {X : Type} [TopologicalSpace X] {z : X} {g : X → V → V → ℝ}
    (s : Function.LeftInverse c k) (o : J) (nn : ∀ i j, 0 ≤ g z i j)
    (h : ∀ x y, Continuous fun t => g t x y) :
    ∀ᶠ t in 𝓝 z, ∀ W : TreeList c, Exact c (g t) W → Exact c (g z) W := by
  have hc := color_cont s h
  have cont {E : Type} [Fintype E] (U : Net J E) :
      Continuous fun t => U.cost (colorDist c (g t)) :=
    continuous_finsetSum _ fun _ _ => hc _ _
  obtain ⟨A,a⟩ := Span.exists_min o (color_nn s nn)
  apply eventually_all.mpr
  intro W
  have m : ∀ᶠ t in 𝓝 z, Exact c (g t) W → (W.val.mapV c).Minimum (colorDist c (g z)) := by
    by_cases p : (W.val.mapV c).Minimum (colorDist c (g z))
    · exact Eventually.of_forall fun _ _ => p
    have lt := lt_of_le_of_ne (a.le _ _ W.property) (fun e =>
      p ⟨W.property,fun _ _ _ conn => e.ge.trans (a.le _ _ conn)⟩)
    filter_upwards [((cont A.val).tendsto z).eventually_lt ((cont (W.val.mapV c)).tendsto z) lt]
      with t e using fun w => (e.not_ge (w.1.le _ _ A.property)).elim
  have n : ∀ᶠ t in 𝓝 z, ∀ e, Exact c (g t) W →
      W.val.wt (g z) e = (W.val.mapV c).wt (colorDist c (g z)) e := by
    apply eventually_all.mpr
    intro e
    rcases (color_le s (g z) (W.val.src e) (W.val.dst e)).eq_or_lt with eq|lt
    · exact Eventually.of_forall fun _ _ => eq.symm
    filter_upwards [((hc _ _).tendsto z).eventually_lt ((h _ _).tendsto z) lt]
      with t f using fun v => (f.ne (congrFun v.2.symm e)).elim
  filter_upwards [m,n] with t u v using fun a => ⟨u a,funext fun e => v e a⟩

end GP.Chroma
end

/-! Arbitrary paid components, with free jumps only between marks of the same color. -/

noncomputable section
namespace GP.Chroma
open Finset Spectrum
open scoped Classical

/-- One connected piece has arbitrary auxiliary vertices and touches the listed marks. -/
structure Piece (Z : Marked) where
  J : Type
  [finite : Fintype J]
  used : Nonempty J
  k : J → Z.I
  T : Network (part Z k)

variable {Z : Marked} {C : Type} [Fintype C] {c : Z.I → C}

def paid (L : List (Piece Z)) := (L.map (fun x => x.T.length)).sum

def joins (L : List (Piece Z)) (R : Z.I → Z.I → Prop) :=
  ∀ f, Respects R f → (∀ a ∈ L, Same a.k f) → ∀ x y, f x = f y

/-- Each successive substitution uses the edges already selected on earlier pieces. -/
theorem replace_all (g : Good Z) (law : Laws Z.d) (L : List (Piece Z))
    (R : Z.I → Z.I → Prop) (h : joins L R) : Offer Z.dist R (paid L) := by
  induction L generalizing R with
  | nil =>
    let N : Net Z.I Empty := ⟨Empty.elim,Empty.elim⟩
    refine ⟨_,inferInstance,N,fun f r _ => h f r (by simp),?_⟩
    rw [Fee.zero (x := N.wt Z.dist) (fun e => nomatch e)]
    simp [paid]
  | cons a L ih =>
    let S (x y : Z.I) := R x y ∨ ∃ z ∈ L, ∃ i j, z.k i = x ∧ z.k j = y
    have u : Total S a.k := by
      intro f r e
      apply h f (fun _ _ m => r _ _ (.inl m))
      intro z l
      rcases List.mem_cons.mp l with rfl|m
      · exact e
      · exact fun i j => r _ _ (.inr ⟨z,m,i,j,rfl,rfl⟩)
    let _ := a.finite
    obtain ⟨E,fi,N,n,b⟩ := (g a.J a.k a.used).mono (Marked.S_le (Z := part Z a.k) law a.T) S u
    let P (x y : Z.I) := R x y ∨ ∃ i, N.src i = x ∧ N.dst i = y
    have still : joins L P := by
      intro f r e
      apply n f _ (fun i => r _ _ (.inr ⟨i,rfl,rfl⟩))
      rintro x y (m|⟨z,w,i,j,rfl,rfl⟩)
      · exact r x y (.inl m)
      · exact e z w i j
    obtain ⟨F,fj,M,m,v⟩ := ih P still
    have eq : (N.both M).wt Z.dist = Sum.elim (N.wt Z.dist) (M.wt Z.dist) := by
      funext e; cases e <;> rfl
    refine ⟨_,inferInstance,N.both M,?_,?_⟩
    · intro f r l
      apply m f _ (fun i => l (Sum.inr i))
      rintro x y (u|⟨i,rfl,rfl⟩)
      · exact r _ _ u
      · exact l (Sum.inl i)
    · rw [eq,show paid (a :: L) = a.T.length + paid L by simp [paid]]
      exact (Fee.subadd _ _ (fun _ => law.nn _ _) (fun _ => law.nn _ _)).trans (add_le_add b v)

def free {V : Type} (c : V → C) (x y : V) := c x = c y
def costs (Z : Marked) (c : Z.I → C) :=
  {r : ℝ | ∃ L : List (Piece Z), joins L (free c) ∧ paid L = r}

def steiner (Z : Marked) (c : Z.I → C) := sInf (costs Z c)

omit [Fintype C] in
lemma one_piece (r : Z.I) (T : Network Z) : T.length ∈ costs Z c := by
  let a : Piece Z := ⟨Z.I,⟨r⟩,id,T⟩
  exact ⟨[a],fun _ _ m => m a (List.mem_singleton_self _),add_zero _⟩

/-- With distinct colors the family definition exactly recovers the ordinary infimum. -/
theorem steiner_id (law : Laws Z.d) (r : Z.I) : steiner Z id = Z.S := by
  have low : Z.S ∈ lowerBounds (costs Z id) := by
    rintro _ ⟨L,h,rfl⟩
    let K := Fin L.length
    let T (i : K) := (L.get i).T
    let V := Z.I ⊕ (Σ i : K, (T i).V)
    let E := Σ i : K, (T i).attach.E
    let put (i : K) : (T i).attach.V → V :=
      Sum.elim (fun v => Sum.inr ⟨i,v⟩) (Sum.inl ∘ (L.get i).k)
    let p : V → Z.X := Sum.elim Z.point (fun v => (T v.1).p v.2)
    have fix (i : K) (v : (T i).attach.V) : p (put i v) = (T i).attach.p v := by
      cases v <;> rfl
    let N : Net V E :=
      ⟨fun e => put e.1 ((T e.1).attach.N.src e.2),fun e => put e.1 ((T e.1).attach.N.dst e.2)⟩
    have conn : N.Connected := by
      intro f a x y
      have one (i : K) (u v : (T i).attach.V) : f (put i u) = f (put i v) :=
        (T i).attach.conn (f ∘ put i) (fun e => a ⟨i,e⟩) _ _
      have marks : ∀ i j : Z.I, f (.inl i) = f (.inl j) := by
        apply h (f ∘ Sum.inl) (fun _ _ m => congrArg (f ∘ Sum.inl) m)
        intro b w
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp w
        exact fun x y => one i (.inr x) (.inr y)
      have eq (v : V) : f v = f (.inl r) := by
        rcases v with i|⟨i,v⟩
        · exact marks i r
        obtain ⟨j⟩ := (L.get i).used
        exact (one i (.inl v) (.inr j)).trans (marks _ _)
      exact (eq x).trans (eq y).symm
    let U : Network Z := ⟨V,E,N,conn,p,Sum.inl,rfl⟩
    apply (Marked.S_le law U).trans_eq
    have sum : paid L = ∑ i : Fin L.length, (T i).length := by
      rw [← Fin.sum_ofFn]
      exact congrArg List.sum (List.ofFn_getElem_eq_map L (fun v => v.T.length)).symm
    rw [sum]
    apply (Fintype.sum_sigma (fun e : E => N.wt (fun x y => Z.d (p x) (p y)) e)).trans
    refine sum_congr rfl fun i _ => Eq.trans ?_ ((T i).attach_length law)
    apply sum_congr rfl
    intro e _
    change Z.d (p (put i _)) (p (put i _)) = _
    rw [fix,fix]
    rfl
  exact le_antisymm (Marked.le_S r fun T => csInf_le ⟨_,low⟩ (one_piece r T))
    (le_csInf ⟨_,one_piece r (Z.star r)⟩ low)

theorem colored_cost (g : Good Z) (law : Laws Z.d) (o : C) (sur : Function.Surjective c) :
    price c Z.dist ≤ steiner Z c := by
  obtain ⟨k,s⟩ := sur.hasRightInverse
  apply le_csInf ⟨_,one_piece (k o) (Z.star (k o))⟩

  rintro _ ⟨L,h,rfl⟩
  exact price_of_offer (k := k) s o (fun _ _ => law.nn _ _) (replace_all g law L _ h)

/-- The explicit correction for any minimizing tree of actual representative pairs. -/
theorem quadratic (g : Good Z) (law : Laws Z.d) (o : C) (sur : Function.Surjective c)
    (W : TreeList c) (w : IsMST c Z.dist W) {n : ℕ} (e : Fin n ≃ indices C)
    (sort : Antitone (W.val.wt Z.dist ∘ e)) :
    3 * (∑ i, W.val.wt Z.dist i)^2 + (Check.alt (W.val.wt Z.dist ∘ e))^2 ≤
      4 * (steiner Z c)^2 := by
  obtain ⟨k,s⟩ := sur.hasRightInverse
  have m := (exact_iff (d := Z.dist) o sur (fun i j => law.nn (Z.point i) (Z.point j)) W).mpr w
  have low := colored_cost g law o sur
  rw [m.eval (k := k) s o (fun _ _ => law.nn _ _),Fee.charge,
    alt_sorted (W.val.wt Z.dist) e (fun _ => law.nn _ _) sort] at low
  rw [← Fee.sq_cost]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Fee.pos _ _) low 2) (by norm_num)

end GP.Chroma
end
