module

public import GP.Induction

/-!
# Linear motions and the active color trees
-/

@[expose] public section

/-! Strict growth of a transverse edge under a linear motion. -/

noncomputable section
namespace GP.Chroma.Equality
open Filter Topology Finset
open scoped RealInnerProductSpace
/-- If a squared length has nonnegative first derivative, a moving
relative endpoint makes the length strictly larger at every positive time. -/
theorem norm_grows {z w : Plane} (nn : 0 ≤ ⟪z,w⟫) {t : ℝ} (ht : 0 < t) :
    ‖z‖ ≤ ‖z + t • w‖ ∧ (w ≠ 0 → ‖z‖ < ‖z + t • w‖) := by
  have s := norm_add_sq_real z (t • w)
  rw [real_inner_smul_right] at s
  have a := mul_nonneg ht.le nn
  constructor
  · nlinarith only [s,a,norm_nonneg (z+t • w),sq_nonneg ‖t • w‖]
  intro ne
  have b := sq_pos_of_pos (norm_pos_iff.mpr (smul_ne_zero ht.ne' ne))
  nlinarith only [s,a,b,norm_nonneg (z+t • w)]

end GP.Chroma.Equality
end

/-! Two equality tests for the alternating-sum correction. All arguments
are on unordered, labelled lists. No order is fixed at ties. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Spectrum
open scoped Classical

variable {E B : Type} [Fintype E] [Fintype B]

theorem strict_charge {x y : E → ℝ} (nn : ∀ e, 0 ≤ x e)
    (le : ∀ e, x e ≤ y e) (lt : ∃ e, x e < y e) : Fee.charge x < Fee.charge y := by
  have ny (i) := (nn i).trans (le i)
  have tail : ∀ t, 0 ≤ t → over x t ≤ over y t := by
    intro t _
    apply sum_le_sum
    intro i _
    split
    · next h => rw [ite_eq_left (h.trans_le (le i))]
    · exact Nat.zero_le _
  have sl : (∑ i, x i) < ∑ i, y i := by
    obtain ⟨i,h⟩ := lt
    exact sum_lt_sum (fun j _ => le j) ⟨i,mem_univ _,h⟩
  have ns : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => nn i)
  have g := mul_pos (sub_pos.mpr sl) (add_pos_of_pos_of_nonneg (ns.trans_lt sl) ns)
  have w := mul_nonneg (sub_nonneg.mpr (Layers.plus_le nn ny tail))
    (add_nonneg (alt_nn ny) (alt_nn nn))
  have b := mul_nonneg (sub_nonneg.mpr sl.le)
    (add_nonneg (sub_nonneg.mpr (alt_bound ny)) (sub_nonneg.mpr (alt_bound nn)))
  unfold Fee.charge Fee.cost
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by positivity)
    (by linarith only [g,w,b])) (by norm_num)

/-- Removing the bottom strip of thickness d subtracts exactly d from
the alternating sum for odd cardinality and zero for even cardinality. -/
theorem trim {x : E → ℝ} {d : ℝ} (low : ∀ e, d ≤ x e) :
    sortedAlt x = sortedAlt (fun e => x e - d) + ↑(Fintype.card E % 2) * d := by
  have ord : Antitone ((fun e => x e - d) ∘ order x) :=
    fun _ _ a => sub_le_sub (decreasing x a) le_rfl
  rw [alt_sorted _ (order x) (fun i => sub_nonneg.mpr (low i)) ord]
  change Check.alt (x ∘ order x) = _
  simp only [Check.alt,Function.comp_apply,mul_sub,sum_sub_distrib,← sum_mul,
    ← Layers.weight_eq,Layers.weight_total,Layers.price,sub_add_cancel]

theorem odd_join_lt {x : E → ℝ} {y : B → ℝ}
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (a : Fintype.card E % 2 = 1) (b : Fintype.card B % 2 = 1) :
    sortedAlt (Sum.elim x y) < sortedAlt x + sortedAlt y := by
  have ne : (univ : Finset (E ⊕ B)).Nonempty := by
    rw [← card_pos,card_univ,Fintype.card_sum]
    omega
  obtain ⟨i,_,mi⟩ := exists_min_image univ (Sum.elim x y) ne
  let d := Sum.elim x y i
  have pd : 0 < d := by
    unfold d
    cases i with
    | inl j => exact px j
    | inr j => exact py j
  have lo (j) : d ≤ Sum.elim x y j := mi j (mem_univ _)
  have lx (j) : d ≤ x j := lo (.inl j)
  have ly (j) : d ≤ y j := lo (.inr j)
  have even : Fintype.card (E ⊕ B) % 2 = 0 := by rw [Fintype.card_sum]; omega
  have split : (fun j => Sum.elim x y j - d) =
      Sum.elim (fun j => x j - d) (fun j => y j - d) := by funext j; cases j <;> rfl
  rw [trim lo,trim lx,trim ly,split,even,a,b]
  have h := Layers.alt_join (fun j => x j - d) (fun j => y j - d)
    (fun j => sub_nonneg.mpr (lx j)) (fun j => sub_nonneg.mpr (ly j))
  push_cast
  linarith only [pd,h]

theorem fee_equality {x : E → ℝ} {y : B → ℝ}
    (nx : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (eq : Fee.charge (Sum.elim x y) = Fee.charge x + Fee.charge y) :
    sortedAlt (Sum.elim x y) = sortedAlt x + sortedAlt y ∧
    (∑ i, x i) * sortedAlt y = (∑ i, y i) * sortedAlt x := by
  let m := ∑ i, x i
  let n := ∑ i, y i
  let d := sortedAlt x
  let e := sortedAlt y
  let f := sortedAlt (Sum.elim x y)
  have a : 0 ≤ f := alt_nn (by rintro (i|i); exact nx i; exact ny i)
  have b : f ≤ d+e := Layers.alt_join _ _ nx ny
  unfold Fee.charge at eq
  rw [Fintype.sum_sum_type] at eq
  change Fee.cost (m+n) f = Fee.cost m d + Fee.cost n e at eq
  have c := (Fee.triangle m d n e).trans_eq eq.symm
  have l := pow_le_pow_left₀ (Fee.pos (m+n) (d+e)) c 2
  have hf : f = d+e := by
    nlinarith only [Fee.sq_cost (m+n) (d+e),Fee.sq_cost (m+n) f,l,a,b]
  refine ⟨hf,?_⟩
  rw [hf] at eq
  have r := Fee.sq_cost (m+n) (d+e)
  rw [eq] at r
  have s : 4 * Fee.cost m d * Fee.cost n e = 3*m*n+d*e := by
    linarith only [r,Fee.sq_cost m d,Fee.sq_cost n e]
  have k : (3*m*n+d*e)^2 = (3*m^2+d^2)*(3*n^2+e^2) := by
    rw [← s,← Fee.sq_cost m d,← Fee.sq_cost n e]
    ring
  change m*e = n*d
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [k]))

/-- Induction step at a marked branch. If each smaller equality case
has odd edge count whenever its correction is positive, then this
split has zero correction on both parts and on their union. -/
theorem split_zero {x : E → ℝ} {y : B → ℝ}
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i)
    (mx : 0 < ∑ i, x i) (my : 0 < ∑ i, y i)
    (ix : 0 < sortedAlt x → Fintype.card E % 2 = 1)
    (iy : 0 < sortedAlt y → Fintype.card B % 2 = 1)
    (eq : Fee.charge (Sum.elim x y) = Fee.charge x + Fee.charge y) :
    sortedAlt x = 0 ∧ sortedAlt y = 0 ∧ sortedAlt (Sum.elim x y) = 0 := by
  have nx i := (px i).le
  have ny i := (py i).le
  obtain ⟨sum,ratio⟩ := fee_equality nx ny eq
  have z : sortedAlt x = 0 := by
    by_contra bad
    have a := (alt_nn nx).lt_of_ne (Ne.symm bad)
    have b : 0 < sortedAlt y := pos_of_mul_pos_right
      ((mul_pos my a).trans_eq ratio.symm) mx.le
    exact (odd_join_lt px py (ix a) (iy b)).ne sum
  rw [z,mul_zero] at ratio
  have w := (mul_eq_zero.mp ratio).resolve_left mx.ne'
  exact ⟨z,w,by rw [sum,z,w,add_zero]⟩

end GP.Chroma.Equality
end

/-! The same local comparison for a ratio maximum and an equality case.
In the ordinary case we divide both sides by sqrt(3)/2. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Filter Topology
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {A : Network (space D p k)}

def pair (W : TreeList c) (i : indices J) : Sym2 I :=
  s((W.val.src i).val,(W.val.dst i).val)

/-- The budget varies linearly in the prescribed tree lengths. -/
def budget (A : Network (space D p k)) : Params A →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x.1 i
  map_add' _ _ := by simp [sum_add_distrib]
  map_smul' _ _ := by simp [mul_sum]

lemma at_leaf (s : Function.LeftInverse c k) (g : Best A) (o : J) (x : Params A) (i : J) :
    vel g o x (k i) = travel g o x (A.m i) := by
  have e : ∃ j, (k j).val = (k i).val := ⟨i,rfl⟩
  simp only [vel,LinearMap.pi_apply,dite_eq_left e,s.injective (Subtype.ext e.choose_spec)]
  rfl

lemma in_mesh (s : Function.LeftInverse c k) (g : Best A) (h : D.Delaunay p)
    {W : TreeList c} (w : Exact c (D.obj p).dist W) (e : indices J) :
    pair W e ∈ D.E := by
  let i := W.val.src e
  let j := W.val.dst e
  have tr : (W.val.mapV c).IsTree := ⟨W.property,by
    rw [Fintype.card_fin];have := g.atLeastThree;omega⟩
  have ne : i ≠ j := fun a => tr.no_loop e (congrArg c a)
  have eq : (D.obj p).dist i j = colorDist c (D.obj p).dist (c i) (c j) := congrFun w.2 e
  have nb : D.NoBypass p i j := by
    intro x a b
    exact w.1.no_bypass e (c x) ((color_le s _ i x).trans_lt (a.trans_eq eq))
      ((color_le s _ x j).trans_lt (b.trans_eq eq))
  exact nb.edge g.toPlaced h ne

/-- The ordinary score is measured in units of h = sqrt(3)/2. -/
def score {E : Type} [Fintype E] (refined : Bool) (x : E → ℝ) : ℝ :=
  if refined then Fee.charge x else ∑ i, x i

/-- The chosen tree can depend on the displacement.  At a ratio
maximum the slope a is the original score divided by the tree length.
Only non-increasing trial lengths are needed. -/
structure LocalMax (g : Best A) (o : J) (c : D.V → J) (refined : Bool) (a : ℝ) : Prop where
  sec : Function.LeftInverse c k
  del : D.Delaunay p
  pos : 0 < a
  compare : ∀ᶠ x in 𝓝 (0 : Params A), ∀ W : TreeList c,
    budget A x ≤ 0 → Exact c (D.obj (p + vel g o x)).dist W →
    score refined (W.val.wt (D.obj (p + vel g o x)).dist) ≤
      score refined (W.val.wt (D.obj p).dist) + a * budget A x

/-- W is a genuine old MST. Test the affine lower bounds on its
edges. At zero budget no single edge of W can strictly increase
if all the other lengths are nondecreasing. -/
structure Witness (g : Best A) (o : J) (d : ℝ) (x : Params A) (W : TreeList c) : Prop where
  old : Exact c (D.obj p).dist W
  mesh : ∀ e, pair W e ∈ D.E
  test : ∀ t : ℝ, (∀ e, edgeCost p (pair W e) + t * (edgeCost p (pair W e) - d) ≤
    edgeCost (p + vel g o x) (pair W e)) → 0 ≤ budget A x
  strict : budget A x = 0 →
    (∀ e, edgeCost p (pair W e) ≤ edgeCost (p + vel g o x) (pair W e)) →
    ∀ e, edgeCost (p + vel g o x) (pair W e) = edgeCost p (pair W e)

structure Core (g : Best A) (o : J) (c : D.V → J) : Prop where
  sec : Function.LeftInverse c k
  near : ∃ d > 0, ∀ᶠ x in 𝓝 (0 : Params A), ∃ W : TreeList c, Witness g o d x W

end GP.Chroma.Equality
end

/-! The supporting inequalities for both objectives, including ties. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Filter Topology
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {A : Network (space D p k)}
    {g : Best A}

def center (refined : Bool) (m a : ℝ) (r : ℕ) : ℝ :=
  if refined then offset m a r else m / r

lemma step_score {E : Type} [Fintype E] (refined : Bool) {x y : E → ℝ}
    (nn : ∀ e, 0 ≤ x e) (sorted : Antitone (x ∘ order y))
    (pos : 0 < ∑ i, x i) (n : 0 < Fintype.card E) {t : ℝ}
    (low : ∀ i, x i + t * (x i - center refined (∑ j, x j) (sortedAlt x)
      (Fintype.card E)) ≤ y i) :
    score refined x ≤ score refined y := by
  cases refined
  · simp only [score,center,Bool.false_eq_true,ite_false] at low ⊢
    have l := sum_le_sum (s := univ) (fun i _ => low i)
    have nz : (Fintype.card E : ℝ) ≠ 0 := by positivity
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
      mul_div_cancel₀ _ nz,sub_self,mul_zero,add_zero] at l
    exact l
  · exact compare_step nn sorted pos n low

lemma score_strict {E : Type} [Fintype E] (refined : Bool) {x y : E → ℝ}
    (nn : ∀ e, 0 ≤ x e) (le : ∀ e, x e ≤ y e) (lt : ∃ e, x e < y e) :
    score refined x < score refined y := by
  cases refined
  · obtain ⟨e,m⟩ := lt
    exact sum_lt_sum (s := univ) (f := x) (g := y) (fun i _ => le i) ⟨e,mem_univ _,m⟩
  · exact strict_charge nn le lt

set_option maxHeartbeats 650000 in
theorem LocalMax.core {refined : Bool} {a : ℝ} (H : LocalMax g o c refined a) :
    Core g o c := by
  have law (q : I → Plane) (i j : D.V) : 0 ≤ (D.obj q).dist i j := (g.disk.conn.laws q).nn _ _
  have nn := law p
  obtain ⟨T,hT⟩ := realize H.sec o nn
  let x := T.val.wt (D.obj p).dist
  have pos : 0 < ∑ i, x i := by
    have n : 0 < Fintype.card J - 1 := by have := g.atLeastThree;omega
    let e : indices J := ⟨0,n⟩
    have pe : 0 < x e := g.apart _ _ (fun eq =>
      (g.disk.verts (in_mesh H.sec g H.del hT e)).2.2 (congrArg Subtype.val eq))
    exact pe.trans_le (single_le_sum (f := x) (fun _ _ => nn _ _) (mem_univ e))
  have an : 0 ≤ sortedAlt x := alt_nn (fun _ => nn _ _)
  have n : 0 < Fintype.card (indices J) := by
    unfold indices;rw [Fintype.card_fin];have := g.atLeastThree;omega
  let d := center refined (∑ i, x i) (sortedAlt x) (Fintype.card (indices J))
  refine ⟨H.sec,d,by unfold d center; unfold offset; split <;> positivity,?_⟩
  have st : ∀ᶠ q in 𝓝 p, ∀ W : TreeList c,
      Antitone (W.val.wt (D.obj p).dist ∘ order (W.val.wt (D.obj q).dist)) := by
    apply eventually_all.mpr
    intro W
    have cc : Continuous fun q => W.val.wt (D.obj q).dist :=
      continuous_pi fun e => ct_dist g.disk _ _
    exact (cc.tendsto p).eventually (Layers.locally_sorted _)
  have tp : Tendsto (fun v => p + vel g o v) (𝓝 0) (𝓝 p) := by
    have tv : Tendsto (vel g o) (𝓝 0) (𝓝 0) := by
      simpa using (vel g o).continuous_of_finiteDimensional.tendsto 0
    simpa using tv.const_add p
  filter_upwards [tp.eventually st,H.compare,tp.eventually (stable H.sec o nn (ct_dist g.disk))]
    with v sort bound old
  obtain ⟨W,w⟩ := realize H.sec o (law (p + vel g o v))
  have hw := old W w
  have mesh := in_mesh H.sec g H.del hw
  let y := W.val.wt (D.obj p).dist
  let z := W.val.wt (D.obj (p + vel g o v)).dist
  have sum : ∑ i, y i = ∑ i, x i := total_eq hw hT
  have altEq : sortedAlt y = sortedAlt x := by
    have r : Fee.charge y = Fee.charge x := (hw.eval H.sec o nn).symm.trans
      (hT.eval H.sec o nn)
    rw [Fee.charge,Fee.charge,sum] at r
    have eq := Fee.sq_cost (∑ i, x i) (sortedAlt y)
    rw [r] at eq
    exact (sq_eq_sq₀ (alt_nn (x := y) fun _ => nn _ _) an).mp (by
      linarith only [eq,Fee.sq_cost (∑ i, x i) (sortedAlt x)])
  have ye (e) : y e = edgeCost p (pair W e) := g.disk.length_eq _ (mesh e)
  have ze (e) : z e = edgeCost (p + vel g o v) (pair W e) := g.disk.length_eq _ (mesh e)
  refine ⟨W,hw,mesh,?_,?_⟩
  · intro t low
    have step : score refined y ≤ score refined z := by
      refine step_score refined (fun _ => nn _ _) (sort W) (pos.trans_eq sum.symm) n (t := t) ?_
      intro i
      rw [sum,altEq,ye,ze]
      exact low i
    by_cases q : budget A v ≤ 0
    · have r := bound W q w
      exact nonneg_of_mul_nonneg_right (by
        have l : score refined y ≤ score refined y + a * budget A v := step.trans r
        linarith only [l] : 0 ≤ a * budget A v) H.pos
    exact le_of_not_ge q
  · intro zero le e
    have r := bound W zero.le w
    rw [zero,mul_zero,add_zero] at r
    have rise (i) : y i ≤ z i := by rw [ye,ze];exact le i
    rw [← ye,← ze]
    exact le_antisymm (le_of_not_gt fun lt =>
      (score_strict refined (fun _ => nn _ _) rise ⟨e,lt⟩).not_ge r) (rise e)

end GP.Chroma.Equality
end

/-! The full mesh provides independent coordinates even if some of its
vertices never occur in a winning tree. A zero-rate motion of
the mesh that fixes the vector of a single edge is a translation. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Filter Topology
open scoped Classical RealInnerProductSpace

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {A : Network (space D p k)}
    {g : Best A}

lemma dot (u v : Plane) : ⟪u,v⟫ = u 0 * v 0 + u 1 * v 1 := by
  have sq (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp only [Real.norm_eq_abs,sq_abs]
  have e := norm_add_sq_real u v
  simp only [sq,PiLp.add_apply] at e
  linarith only [e]

lemma two_normals {a b x : Plane} (pos : 0 < det a b)
    (u : ⟪a,x⟫ = 0) (v : ⟪b,x⟫ = 0) : x = 0 := by
  rw [dot] at u v
  ext i
  fin_cases i
  · change x 0 = 0
    apply mul_left_cancel₀ pos.ne'
    unfold det
    linear_combination b 1 * u - a 1 * v
  · change x 1 = 0
    apply mul_left_cancel₀ pos.ne'
    unfold det
    linear_combination a 0 * v - b 0 * u

omit [Fintype I] in
lemma propagate {a b : I} {v : I → Plane} {r : Plane}
    (G : D.Grows a b) (pos : D.Positive p)
    (zero : ∀ i j, s(i,j) ∈ D.E → ⟪p j - p i,v j - v i⟫ = 0)
    (ha : v a = r) (hb : v b = r) : ∀ i ∈ D.V, v i = r := by
  induction G with
  | edge =>
    intro i hi
    rcases (show i = _ ∨ i = _ from by simpa only [rod_V,mem_insert,mem_singleton] using hi)
      with rfl|rfl
    · exact ha
    · exact hb
  | @ear L _ _ u w z G f _ _ ih =>
    have old := ih (pos.sub le_sup_left) (fun i j e => zero i j (mem_union_left _ e)) ha hb
    obtain ⟨mu,mw,_⟩ := G.disk.verts f.1
    have arm (j) (hj : j ∈ L.V) (m : s(z,j) ∈ (tri u w z).E) :
        ⟪p j - p z,r - v z⟫ = 0 := by
      rw [← old j hj]
      exact zero _ _ (mem_union_right _ m)
    have h : 0 < area2 (p z) (p u) (p w) := pos (mem_union_right _ (by simp))
    have z0 := two_normals h (arm u mu (by simp)) (arm w mw (by simp))
    intro i hi
    rcases mem_union.mp hi with m|m
    · exact old i m
    simp only [tri_V,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl
    · exact old _ mu
    · exact old _ mw
    · exact (sub_eq_zero.mp z0).symm

lemma translation (P : D.Placed p) {i j : I} {v : I → Plane}
    (mem : s(i,j) ∈ D.E) (fix : v i = v j) (zr : ∀ e ∈ D.E, rate p e v = 0) :
    ∀ a ∈ D.V, v a = v i := by
  have zero (a b : I) (e : s(a,b) ∈ D.E) : ⟪p b - p a,v b - v a⟫ = 0 := by
    rw [← slope_mul _ _ (sub_ne_zero.mpr (P.basis_ne e).symm)]
    have t : slope (p b - p a) (v b - v a) = 0 := zr _ e
    rw [t,zero_mul]
  obtain ⟨L,R,h,rfl⟩ := P.disk.cut mem
  intro a ha
  rcases mem_union.mp ha with m|m
  · exact propagate h.l (P.pos.sub le_sup_left)
      (fun _ _ e => zero _ _ (mem_union_left _ e)) rfl fix.symm a m
  · exact propagate h.r (P.pos.sub le_sup_right)
      (fun _ _ e => zero _ _ (mem_union_right _ e)) fix.symm rfl a m

def matrix (g : Best A) (o : J) : Params A →ₗ[ℝ] (D.E → ℝ) :=
  LinearMap.pi fun a => (rate p a.val).comp (vel g o)

lemma supports (g : Best A) (o : J) {a : Sym2 I} (ha : a ∈ D.E) (x : Params A) :
    edgeCost p a + rate p a (vel g o x) ≤ edgeCost (p + vel g o x) a := by
  induction a using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨mi,mj,_⟩ := g.disk.verts ha
    have r := support_edge g.toPlaced ⟨i,mi⟩ ⟨j,mj⟩ ha (vel g o x)
    rw [g.disk.length_eq _ ha,g.disk.length_eq _ ha] at r
    exact r

namespace Core
variable (H : Core g o c)
include H

theorem nn_budget {x : Params A} (nn : ∀ a ∈ D.E, 0 ≤ rate p a (vel g o x)) :
    0 ≤ budget A x := by
  obtain ⟨d,_,near⟩ := H.near
  obtain ⟨t,pt,W,w⟩ := along_zero near x
  have le : 0 ≤ budget A (t • x) := by
    apply w.test 0
    intro i
    refine le_trans ?_ (supports g o (w.mesh i) _)
    rw [zero_mul,map_smul,map_smul,smul_eq_mul]
    exact add_le_add_right (mul_nonneg pt.le (nn _ (w.mesh i))) _
  rw [map_smul,smul_eq_mul] at le
  exact nonneg_of_mul_nonneg_right le pt

/-- A single old MST, possibly depending on the motion, stays at its
original lengths. Strict first-order increases cannot occur on it. -/
lemma unchanged {x : Params A} (nn : ∀ a ∈ D.E, 0 ≤ rate p a (vel g o x))
    (zero : budget A x = 0) :
    ∃ W : TreeList c, Exact c (D.obj p).dist W ∧ ∀ e, pair W e ∈ D.E ∧
      vel g o x (W.val.src e) = vel g o x (W.val.dst e) := by
  obtain ⟨d,_,near⟩ := H.near
  obtain ⟨t,pt,W,w⟩ := along_zero near x
  have eq := w.strict (by rw [map_smul,zero,smul_zero]) (fun i => by
    refine le_trans ?_ (supports g o (w.mesh i) _)
    rw [map_smul,map_smul,smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg pt.le (nn _ (w.mesh i))))
  refine ⟨W,w.old,fun e => ⟨w.mesh e,?_⟩⟩
  let i := (W.val.src e).val
  let j := (W.val.dst e).val
  have n : 0 ≤ ⟪p j - p i,vel g o x j - vel g o x i⟫ := by
    rw [← slope_mul _ _ (sub_ne_zero.mpr (g.toPlaced.basis_ne (w.mesh e)).symm)]
    exact mul_nonneg (nn _ (w.mesh e)) (norm_nonneg _)
  have u : edgeCost (p + vel g o (t • x)) s(i,j) = edgeCost p s(i,j) := eq e
  rw [map_smul,edgeCost_pair,edgeCost_pair,Pi.add_apply,Pi.add_apply,
    Pi.smul_apply,Pi.smul_apply,
    show p j + t • vel g o x j - (p i + t • vel g o x i) =
      (p j - p i) + t • (vel g o x j - vel g o x i) by rw [smul_sub];abel] at u
  by_contra ne
  exact ((norm_grows n pt).2 (sub_ne_zero.mpr (Ne.symm ne))).ne u.symm

lemma observe (x : Params A) (z : ∀ i ∈ D.V, vel g o x i = 0) : x = 0 := by
  apply Prod.ext
  · by_contra nz
    let _ : Nonempty (space D p k).I := ⟨o⟩
    obtain ⟨i,j,ne⟩ := g.red.tree.visible g.trivalent g.dirs.ne
      (g.red.tree.motion_follows (A.m o) (dir A) x.1) nz
    apply ne
    change travel g o x (A.m i) = travel g o x (A.m j)
    rw [← at_leaf H.sec g,← at_leaf H.sec g,z _ (k i).property,z _ (k j).property]
  · funext i
    rw [← vel_idle (o := o) g,z _ (mem_sdiff.mp i.property).1]
    rfl

lemma count :
    Module.finrank ℝ (Params A) + 3 = 2*D.V.card := by
  have deg : ∀ v, A.N.deg v = if v ∈ univ.image A.m then 1 else 3 := by
    intro v
    split
    · next h =>
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact g.leaves j
    · next h =>
      exact g.degree (fun ⟨j,e⟩ => h (mem_image.mpr ⟨j,mem_univ _,e⟩))
  have edges := g.red.tree.full_count (univ.image A.m) deg
  rw [card_image_of_injective _ g.red.inj,card_univ] at edges
  change Fintype.card A.E + 3 = 2 * Fintype.card J at edges
  have sub : univ.image (fun i => (k i).val) ⊆ D.V := image_subset_iff.mpr fun i _ => (k i).property
  have h := card_le_card sub
  have j : Function.Injective (fun i => (k i).val) := Subtype.val_injective.comp H.sec.injective
  rw [card_image_of_injective _ j,card_univ] at h
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype]
  have f : Fintype.card (idle k) = D.V.card - Fintype.card J := by
    rw [Fintype.card_coe,idle,card_sdiff_of_subset sub,card_image_of_injective _ j,card_univ]
  simp [Plane]
  rw [Fintype.card_coe] at f
  omega

/-- A null vector fixes one edge of an unchanged tree. Rigidity
propagates from this edge through all triangles. -/
theorem invertible : Function.Bijective (matrix g o) := by
  have inj : Function.Injective (matrix g o) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x z
    have zero (e) (he : e ∈ D.E) : rate p e (vel g o x) = 0 := congrFun z ⟨_,he⟩
    have nn := H.nn_budget (x := x) (fun e he => (zero e he).ge)
    have np := H.nn_budget (x := -x) (fun e he => by rw [map_neg,map_neg,zero _ he,neg_zero])
    rw [map_neg] at np
    obtain ⟨W,_,w⟩ := H.unchanged (x := x) (fun e he => (zero e he).ge)
      (le_antisymm (neg_nonneg.mp np) nn)
    have n : 0 < Fintype.card J - 1 := by have := g.atLeastThree;omega
    let e : indices J := ⟨0,n⟩
    have tr := translation g.toPlaced (w e).1 (w e).2 zero
    have pin : vel g o x (k o) = 0 := by
      rw [at_leaf H.sec]
      exact congrFun (g.red.tree.motion_pinned (A.m o) (dir A) x.1) none
    exact H.observe x fun b m => (tr b m).trans ((tr _ (k o).property).symm.trans pin)
  have dim : Module.finrank ℝ (Params A) = Module.finrank ℝ (D.E → ℝ) := by
    rw [Module.finrank_pi,Fintype.card_coe]
    exact Nat.add_right_cancel (H.count.trans g.disk.count.symm)
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj⟩

theorem prescribe (f : Sym2 I → ℝ) :
    ∃ x : Params A, ∀ a ∈ D.E, rate p a (vel g o x) = f a := by
  obtain ⟨x,hx⟩ := H.invertible.2 (fun a => f a.val)
  exact ⟨x,fun a ha => congrFun hx ⟨a,ha⟩⟩

end Core
end GP.Chroma.Equality
end
