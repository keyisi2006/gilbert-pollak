module

public import GP.Equality.Reduction

/-!
# Maxwell identities and the three branches of a junction
-/

@[expose] public section

/-! Maxwell cancellation on a branch. S is the set of edges reached
through port e of a vertex v. All incidences on the far side
participate, and the only incidence on the near side is (v,e). -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

open Maxwell

def BranchAt (A : Network (space D p k)) (v : A.V) (e : A.E) (S : Finset A.E) :=
  e ∈ S ∧ A.N.Touch v e ∧
  (∀ j, A.N.Touch v j → (j ∈ S ↔ j = e)) ∧
  ∀ a, a ≠ v → ∀ i j, A.N.Touch a i → A.N.Touch a j → (i ∈ S ↔ j ∈ S)

theorem exists_branch (g : Best A) (m : A.N.Touch v e) : ∃ S, BranchAt A v e S := by
  let x : Option A.E → ℝ := fun i => if i = some e then 1 else 0
  obtain ⟨f,eq⟩ := (g.red.tree.pinned_bijective ℝ v).2 x
  have fv : f v = 0 := congrFun eq none
  have fe : f (A.N.dst e) - f (A.N.src e) = 1 := by
    simpa [x] using congrFun eq (some e)
  have flat (i) (ne : i ≠ e) : f (A.N.dst i) = f (A.N.src i) :=
    sub_eq_zero.mp (by simpa [x,ne] using congrFun eq (some i))
  let S := univ.filter fun i => i = e ∨ f (A.N.src i) ≠ 0
  have near (j) (hj : A.N.Touch v j) : j ∈ S ↔ j = e := by
    by_cases ne : j = e
    · simp [S,ne]
    have z : f (A.N.src j) = 0 := by
      rcases hj with a|a
      · rw [a,fv]
      rw [← flat j ne,a,fv]
    simp [S,z]
  refine ⟨S,(near e m).mpr rfl,m,near,?_⟩
  intro a av i j mi mj
  have at_a (l) (h : A.N.Touch a l) : l ∈ S ↔ f a ≠ 0 := by
    by_cases h0 : l = e
    · subst l
      have nz : f a ≠ 0 := by
        intro b
        rcases m with r|r <;> rcases h with s|s
        · exact av (s.symm.trans r)
        · rw [s,r,b,fv] at fe;norm_num at fe
        · rw [s,r,b,fv] at fe;norm_num at fe
        exact av (s.symm.trans r)
      simp [S,nz]
    have same : f (A.N.src l) = f a := by
      rcases h with r|r
      · rw [r]
      rw [← flat l h0,r]
    simp [S,h0,same]
  exact (at_a i mi).trans (at_a j mj).symm

lemma branch_size (g : Best A) (nv : v ∉ Set.range A.m) {S : Finset A.E}
    (s : BranchAt A v e S) :
    0 < ∑ j ∈ S, len A j ∧ (∑ j ∈ S, len A j) < A.length := by
  have small : S ⊂ univ := by
    refine ⟨subset_univ _,?_⟩
    intro all
    obtain ⟨i,j,_,ne,_,_,hi,hj,_⟩ := g.trivalent v nv
    exact ne (((s.2.2.1 i hi).mp (all (mem_univ _))).trans
      ((s.2.2.1 j hj).mp (all (mem_univ _))).symm)
  obtain ⟨j,_,out⟩ := (ssubset_iff_of_subset (subset_univ S)).mp small
  have h : ∑ i ∈ insert j S, len A i ≤ A.length :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (g.positive i).le)
  rw [sum_insert out] at h
  exact ⟨sum_pos (fun i _ => g.positive i) ⟨_,s.1⟩,
    lt_of_lt_of_le (lt_add_of_pos_left _ (g.positive j)) h⟩

lemma sum_on (g : Best A) (S : Finset A.E) (u b w : ℂ) :
    (∑ a, ∑ i ∈ A.N.around a, if i ∈ S then term A u b w a i else 0) =
      ((∑ i ∈ S, len A i : ℝ) : ℂ)/(w * conj u) := by
  simp only [Net.around,sum_filter]
  rw [sum_comm,Complex.ofReal_sum,sum_div]
  calc
    _ = ∑ i, if i ∈ S then (len A i : ℂ)/(w*conj u) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases q : i ∈ S
      · simp only [ite_eq_left q]
        exact (endpoint_sum g i (fun a => term A u b w a i)).trans (edge g u b w i)
      simp [q]
    _ = _ := by rw [← sum_filter];simp

theorem branch_maxwell (g : Best A) {S : Finset A.E} (s : BranchAt A v e S)
    (ld : ∀ e, Lattice.arrowIn u A e)
    (lp : ∀ i, Lattice ((xy (p (k i)) - b)/w)) :
    Lattice (((∑ i ∈ S, len A i : ℝ) : ℂ)/(w*conj u) +
      ((xy (draw A v) - b)/w) * conj (xy (rays A v e) / u)) := by
  let B (a) := ∑ i ∈ A.N.around a, if i ∈ S then term A u b w a i else 0
  have at_v : B v = term A u b w v e := by
    unfold B
    rw [sum_eq_single_of_mem e (Net.mem_around.mpr s.2.1),ite_eq_left s.1]
    intro i m ne
    exact ite_eq_right (mt (s.2.2.1 i (Net.mem_around.mp m)).mp ne)
  have rest : Lattice (∑ a ∈ univ.erase v, B a) := by
    apply Lattice.sum
    intro a ha
    have ne := (mem_erase.mp ha).1
    by_cases leaf : a ∈ Set.range A.m
    · obtain ⟨j,rfl⟩ := leaf
      unfold B
      apply Lattice.sum
      intro i hi
      split
      · rw [term,drawn_mark]
        exact (lp j).neg.mul ((Lattice.out (Net.mem_around.mp hi)).mp (ld i)).bar
      exact Lattice.zero
    by_cases some : ∃ j ∈ A.N.around a, j ∈ S
    · obtain ⟨j,hj,mj⟩ := some
      have z : B a = 0 := by
        refine Eq.trans (sum_congr rfl ?_) (Maxwell.interior g u b w leaf)
        intro i hi
        exact ite_eq_left ((s.2.2.2 a ne j i (Net.mem_around.mp hj) (Net.mem_around.mp hi)).mp mj)
      rw [z]
      exact Lattice.zero
    have z : B a = 0 := sum_eq_zero fun i hi => ite_eq_right (fun m => some ⟨i,hi,m⟩)
    rw [z]
    exact Lattice.zero
  have r : (∑ a, B a) = _ := sum_on g S u b w
  rw [← add_sum_erase _ _ (mem_univ v),at_v,term,neg_mul] at r
  rw [← r,neg_add_eq_sub,sub_add_cancel]
  exact rest

end GP.Chroma.Equality
end

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

lemma global_maxwell (g : Best A) (ld : ∀ e, Lattice.arrowIn u A e)
    (lp : ∀ i, Lattice ((xy (p (k i)) - b)/w)) :
    Lattice ((A.length : ℂ)/(w*conj u)) := by
  rw [← Maxwell.identity g]
  apply Lattice.sum
  intro a _
  by_cases m : a ∈ Set.range A.m
  · obtain ⟨i,rfl⟩ := m
    apply Lattice.sum
    intro e h
    rw [Maxwell.term,drawn_mark]
    exact (lp i).neg.mul ((Lattice.out (Net.mem_around.mp h)).mp (ld e)).bar
  rw [Maxwell.interior g _ _ _ m]
  exact Lattice.zero

def share (A : Network (space D p k)) (S : Finset A.E) := (∑ i ∈ S, len A i) / A.length

lemma proper_share (g : Best A) (nv : v ∉ Set.range A.m)
    {S : Finset A.E} (s : BranchAt A v e S) : 0 < share A S ∧ share A S < 1 := by
  obtain ⟨a,d⟩ := branch_size g nv s
  exact ⟨div_pos a (a.trans d),(div_lt_one (a.trans d)).mpr d⟩

lemma local_maxwell (g : Best A) (pos : 0 < A.length)
    (ld : ∀ e, Lattice.arrowIn u A e)
    (lp : ∀ i, Lattice ((xy (p (k i)) - b)/w))
    {S : Finset A.E} (s : BranchAt A v e S) :
    Lattice (share A S * ((A.length : ℂ)/(w*conj u)) +
      ((xy (draw A v) - b)/w) * conj (xy (rays A v e)/u)) := by
  have ne : (A.length : ℂ) ≠ 0 := ofReal_ne_zero.mpr pos.ne'
  rw [share,ofReal_div,← mul_div_assoc,div_mul_cancel₀ _ ne]
  exact branch_maxwell g s ld lp

def beyond (A : Network (space D p k)) (S : Finset A.E) (i : A.V) :=
  ∃ j ∈ S, A.N.Touch i j

def population (A : Network (space D p k)) (S : Finset A.E) :=
  (univ.filter fun i : J => beyond A S (A.m i)).card

def mass (A : Network (space D p k)) (S : Finset A.E) :=
  (population A S : ℝ) - ((Fintype.card J - 1 : ℕ) : ℝ) * share A S

end GP.Chroma.Equality
end

/-! Additivity at a trivalent junction and across opposite branches. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

def shareAt (A : Network (space D p k)) (S : Finset A.E) (v x : A.V) : ℝ :=
  if x = v then 0 else if beyond A S x then 1 else 0

variable {S U R : Finset A.E} {i j l : A.E}

lemma side_at (s : BranchAt A v e S) {x : A.V} (m : A.N.Touch x i) (ne : x ≠ v) :
    shareAt A S v x = if i ∈ S then 1 else 0 := by
  have t : beyond A S x ↔ i ∈ S := by
    constructor
    · rintro ⟨u,h,a⟩
      exact (s.2.2.2 x ne u i a m).mp h
    exact fun h => ⟨i,h,m⟩
  simp only [shareAt,ite_eq_right ne,t]

lemma population_sum (nv : v ∉ Set.range A.m) (S : Finset A.E) :
    (population A S:ℝ) = ∑ a : J, shareAt A S v (A.m a) := by
  have ne (a : J) : A.m a ≠ v := fun h => nv ⟨a,h⟩
  simp only [shareAt,ite_eq_right (ne _),population,sum_boole]

lemma share_sum (A : Network (space D p k)) (S : Finset A.E) :
    share A S = (∑ j, (if j ∈ S then (1:ℝ) else 0)*len A j) / A.length := by
  simp [share,ite_mul]

lemma length_pos (g : Best A) : 0 < A.length := by
  obtain ⟨o⟩ : Nonempty J := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide) g.atLeastThree)
  obtain ⟨j,_⟩ := g.barrier.incidence (A.m o)
  exact sum_pos (s := univ) (f := len A) (fun i _ => g.positive i) ⟨j,mem_univ _⟩

lemma propagate_charge (v : A.V) (f : A.V → ℝ) (r : A.E → ℝ)
    (base : f v = 1) (agree : ∀ x j, A.N.Touch x j → f x = r j) :
    (∀ x, f x = 1) ∧ (∀ i, r i = 1) := by
  have h (x : A.V) : f x = 1 := (A.conn f
    (fun j => (agree _ j (.inl rfl)).trans (agree _ j (.inr rfl)).symm) x v).trans base
  exact ⟨h,fun i => (agree _ i (.inl rfl)).symm.trans (h _)⟩

theorem three_masses (g : Best A) (nv : v ∉ Set.range A.m)
    (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (ar : A.N.around v = {i,j,l})
    (a : BranchAt A v i S) (b : BranchAt A v j U) (c : BranchAt A v l R) :
    population A S + population A U + population A R = Fintype.card J ∧
    share A S + share A U + share A R = 1 ∧ mass A S + mass A U + mass A R = 1 := by
  let F (x : A.V) := if x = v then (1:ℝ) else
    shareAt A S v x + shareAt A U v x + shareAt A R v x
  let G (e : A.E) := (if e ∈ S then (1:ℝ) else 0) + (if e ∈ U then 1 else 0) +
    (if e ∈ R then 1 else 0)
  have agree (x e) (t : A.N.Touch x e) : F x = G e := by
    by_cases h : x = v
    · subst x
      simp only [F,G,ite_true,a.2.2.1 e t,b.2.2.1 e t,c.2.2.1 e t]
      have he := Net.mem_around.mpr t
      rw [ar,mem_insert,mem_insert,mem_singleton] at he
      rcases he with rfl|rfl|rfl
      · simp [ij,il]
      · simp [ij.symm,jl]
      · simp [il.symm,jl.symm]
    simp only [F,G,ite_eq_right h,side_at a t h,side_at b t h,side_at c t h]
  obtain ⟨full,edge⟩ := propagate_charge v F G (ite_eq_left rfl) agree
  have pop : (population A S:ℝ) + population A U + population A R = Fintype.card J := by
    rw [population_sum nv,population_sum nv,population_sum nv,← sum_add_distrib,
      ← sum_add_distrib]
    calc
      _ = ∑ _i : J, (1:ℝ) := by
        apply sum_congr rfl
        intro r _
        have h : A.m r ≠ v := fun e => nv ⟨r,e⟩
        exact (ite_eq_right h).symm.trans (full _)
      _ = _ := by simp
  have length : share A S + share A U + share A R = 1 := by
    rw [share_sum,share_sum,share_sum,← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
    apply (div_eq_one_iff_eq (length_pos g).ne').mpr
    apply sum_congr rfl
    intro e _
    rw [← add_mul,← add_mul]
    change G e * len A e = len A e
    rw [edge,one_mul]
  have n : ((Fintype.card J - 1 : ℕ):ℝ) = Fintype.card J - (1:ℝ) := by
    rw [Nat.cast_sub (by have := g.atLeastThree;omega),Nat.cast_one]
  refine ⟨by exact_mod_cast pop,length,?_⟩
  unfold mass
  rw [n]
  linarith only [pop,congrArg (fun x => ((Fintype.card J:ℝ)-1)*x) length]

end GP.Chroma.Equality
end

/-! The two branches facing each other share just their common edge. -/

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly Spectrum Complex
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {u b w : ℂ}

theorem opposite (g : Best A) {a : A.V} (ne : v ≠ a) (nv : v ∉ Set.range A.m)
    (na : a ∉ Set.range A.m) {S U : Finset A.E} (s : BranchAt A v e S)
    (u : BranchAt A a e U) :
    population A S + population A U = Fintype.card J ∧
    share A S + share A U = 1 + len A e / A.length ∧
    mass A S + mass A U = 1 - ((Fintype.card J - 1 : ℕ):ℝ) * (len A e / A.length) := by
  let F (x) := shareAt A S v x + shareAt A U a x
  let G (j) := (if j ∈ S then (1:ℝ) else 0) + (if j ∈ U then 1 else 0) -
    (if j = e then 1 else 0)
  have base : F v = 1 := by
    unfold F
    rw [side_at u s.2.1 ne,ite_eq_left u.1]
    simp [shareAt]
  have agree (x j) (t : A.N.Touch x j) : F x = G j := by
    by_cases h : x = v
    · subst x
      unfold F G
      rw [side_at u t ne,show shareAt A S v v = 0 by simp [shareAt]]
      simp only [s.2.2.1 j t]
      ring
    by_cases y : x = a
    · subst x
      unfold F G
      rw [side_at s t h,show shareAt A U a a = 0 by simp [shareAt]]
      simp only [u.2.2.1 j t]
      ring
    have z : j ≠ e := by
      rintro rfl
      have l := s.2.1
      have r := u.2.1
      unfold Net.Touch at l r t
      grind
    simp only [F,G,side_at s t h,side_at u t y,ite_eq_right z,sub_zero]
  obtain ⟨f,edge⟩ := propagate_charge v F G base agree
  have pop : (population A S:ℝ) + population A U = Fintype.card J := by
    rw [population_sum nv,population_sum na,← sum_add_distrib]
    exact (sum_congr rfl (fun i _ => f (A.m i))).trans (by simp)
  have lenEq : share A S + share A U = 1 + len A e / A.length := by
    rw [share_sum,share_sum,← add_div,← sum_add_distrib]
    have count : ∑ j, ((if j ∈ S then (1:ℝ) else 0) * len A j +
        (if j ∈ U then 1 else 0) * len A j) = A.length + len A e := by
      calc
        _ = ∑ j, (len A j + if j = e then len A j else 0) := by
          apply sum_congr rfl
          intro j _
          have r := edge j
          unfold G at r
          rw [← add_mul,sub_eq_iff_eq_add.mp r,add_mul,one_mul,ite_mul,one_mul,zero_mul]
        _ = _ := by rw [sum_add_distrib,sum_ite_eq'];simp [show ∑ j, len A j = A.length from rfl]
    rw [count,add_div,div_self (length_pos g).ne']
  have n : ((Fintype.card J - 1 : ℕ):ℝ) = Fintype.card J - (1:ℝ) := by
    rw [Nat.cast_sub (by have := g.atLeastThree;omega),Nat.cast_one]
  refine ⟨by exact_mod_cast pop,lenEq,?_⟩
  unfold mass
  rw [n]
  linarith only [pop,congrArg (fun x => ((Fintype.card J:ℝ)-1)*x) lenEq]

lemma leaf_branch (g : Best A) (nv : v ∉ Set.range A.m) (m : A.N.Touch v e)
    (i : J) (leaf : A.N.Touch (A.m i) e) :
    BranchAt A v e {e} ∧ population A {e} = 1 ∧ share A {e} = len A e / A.length := by
  have split (x) (a : A.N.Touch x e) : x = v ∨ x = A.m i := by
    have ne : A.m i ≠ v := fun h => nv ⟨i,h⟩
    unfold Net.Touch at a m leaf
    grind
  have only (j) (a : A.N.Touch (A.m i) j) : j = e :=
    card_le_one.mp ((Net.around_count g.red.tree.no_loop _).trans (g.leaves i)).le
      _ (Net.mem_around.mpr a) _ (Net.mem_around.mpr leaf)
  refine ⟨⟨mem_singleton_self _,m,fun _ _ => mem_singleton,?_⟩,?_,by simp [share]⟩
  · intro x ne j l tj tl
    have pair (j l) (aj : A.N.Touch x j) (al : A.N.Touch x l) (eq : j = e) : l = e := by
      subst j
      obtain rfl := (split _ aj).resolve_left ne
      exact only l al
    rw [mem_singleton,mem_singleton]
    exact ⟨pair j l tj tl,pair l j tl tj⟩
  · unfold population
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,beyond,mem_singleton,exists_eq_left]
    constructor
    · intro a
      exact g.red.inj ((split _ a).resolve_left (fun h => nv ⟨j,h⟩))
    rintro rfl
    exact leaf

end GP.Chroma.Equality
end

noncomputable section
namespace GP.Chroma.Equality
open Finset Poly
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v : A.V} {e : A.E}
    {S U : Finset A.E}

lemma branch_unique (s : BranchAt A v e S) (u : BranchAt A v e U) : S = U := by
  let F (x) := 1+shareAt A S v x-shareAt A U v x
  let G (j) := 1+(if j ∈ S then (1:ℝ) else 0)-(if j ∈ U then 1 else 0)
  have same (x j) (t : A.N.Touch x j) : F x = G j := by
    by_cases ne : x = v
    · subst x
      simp [F,G,shareAt,s.2.2.1 j t,u.2.2.1 j t]
    simp only [F,G,side_at s t ne,side_at u t ne]
  have a := (propagate_charge v F G (by simp [F,shareAt]) same).2
  ext j
  specialize a j
  by_cases h : j ∈ S <;> by_cases l : j ∈ U <;> norm_num [G,h,l] at a
  all_goals simp [h,l]

end GP.Chroma.Equality
end
