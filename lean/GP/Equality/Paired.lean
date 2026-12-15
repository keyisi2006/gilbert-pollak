module

public import GP.Equality.Tripod

/-!
# Decomposing an ordinary equality case into equilateral pairs
-/

@[expose] public section

/-! Equilateral triples and decomposition at a shared terminal. -/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

variable {a b c : Plane} {d : ℝ} {P : Finset Plane}

def centroid (a b c : Plane) := (1/3 : ℝ) • (a + b + c)

namespace Equilateral

lemma rotate (e : Equilateral a b c d) : Equilateral b c a d :=
  ⟨(norm_sub_rev _ _).trans e.bc,(norm_sub_rev _ _).trans e.ab,e.ac⟩

lemma radius (e : Equilateral a b c d) : ‖a - centroid a b c‖ = 2*h*d/3 := by
  have hd : 0 ≤ d := (norm_nonneg _).trans_eq e.ab
  apply (sq_eq_sq₀ (norm_nonneg _) (by have := h_pos; positivity)).mp
  rw [show a - centroid a b c = (2/3:ℝ) • a + (-1/3:ℝ) • b + (-1/3:ℝ) • c
    from by unfold centroid;module,e.sq (by norm_num),div_pow (2*h*d),mul_pow (2*h),mul_pow 2 h,h_sq]
  ring

lemma radial (e : Equilateral a b c d) (x : Plane) (m : x ∈ ({a,b,c} : Finset Plane)) :
    ‖x - centroid a b c‖ = 2*h*d/3 := by
  simp only [mem_insert,mem_singleton] at m
  rcases m with l|l|l <;> subst x
  · exact e.radius
  · rw [show centroid a b c = centroid b c a by unfold centroid;rw [add_comm (b+c),← add_assoc]]
    exact e.rotate.radius
  rw [show centroid a b c = centroid c a b by unfold centroid;rw [add_comm (a+b),← add_assoc]]
  exact e.rotate.rotate.radius

lemma sides (e : Equilateral a b c d) {x y : Plane}
    (l : x ∈ ({a,b,c} : Finset Plane)) (r : y ∈ ({a,b,c} : Finset Plane)) (n : x ≠ y) :
    euclid x y = d := by
  simp only [mem_insert,mem_singleton] at l r
  rcases l with rfl|rfl|rfl <;> rcases r with rfl|rfl|rfl <;> first
    | exact (n rfl).elim
    | exact e.ab
    | exact e.ac
    | exact e.bc
    | exact (euclid_laws.symm _ _).trans e.ab
    | exact (euclid_laws.symm _ _).trans e.ac
    | exact (euclid_laws.symm _ _).trans e.bc

lemma triple (e : Equilateral a b c d) (pos : 0 < d) : ({a,b,c} : Finset Plane).card = 3 := by
  have ab : a ≠ b := (sub_ne_zero.mp (norm_pos_iff.mp (pos.trans_eq e.ab.symm))).symm
  have ac : a ≠ c := (sub_ne_zero.mp (norm_pos_iff.mp (pos.trans_eq e.ac.symm))).symm
  have bc : b ≠ c := sub_ne_zero.mp (norm_pos_iff.mp (pos.trans_eq e.bc.symm))
  rw [card_insert_of_notMem (by simp [ab,ac]),card_pair bc]

end Equilateral

end GP
end

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {p : I → Plane} {q : J → Plane} {u : K → Plane}

/-- A family of equilateral triples connecting the labels. The two edges
towards the first vertex in each triple have total length equal to M.
It follows that the chosen edges are distinct and form a spanning tree. -/
structure Triples {I : Type} [Fintype I] (p : I → Plane) where
  labels : Type
  [finite : Fintype labels]
  a : labels → I
  b : labels → I
  c : labels → I
  d : labels → ℝ
  pos : ∀ j, 0 < d j
  reg : ∀ j, Equilateral (p (a j)) (p (b j)) (p (c j)) (d j)
  conn : ∀ f : I → ℝ, (∀ j, f (a j) = f (b j)) → (∀ j, f (a j) = f (c j)) → ∀ i k, f i = f k
  length : 2 * ∑ j, d j = (planar p).M

attribute [instance] Triples.finite

namespace Triples

lemma unit_cost (inj : Function.Injective p) {i j k : I} {d : ℝ} (hd : 0 < d)
    (e : Equilateral (p i) (p j) (p k) d) (all : ∀ x, x = i ∨ x = j ∨ x = k) :
    (planar p).M = 2*d := by
  have cover : (univ : Finset I).image p = {p i,p j,p k} := by
    ext x
    simp only [mem_image,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨v,rfl⟩
      rcases all v with h|h|h <;> simp [h]
    rintro (h|h|h)
    · exact ⟨i,h.symm⟩
    · exact ⟨j,h.symm⟩
    exact ⟨k,h.symm⟩
  have size : Fintype.card I = 3 := by
    have s := (congrArg Finset.card cover).trans (e.triple hd)
    rwa [card_image_of_injective _ inj,card_univ] at s
  obtain ⟨W,_,h⟩ := Marked.M_exists (plane_laws p) i
  have t : W.val.IsTree := ⟨W.property,by rw [Fintype.card_fin]; change Fintype.card I = Fintype.card I - 1 + 1;omega⟩
  have mark (x : I) : p x ∈ ({p i,p j,p k} : Finset Plane) :=
    cover ▸ mem_image_of_mem p (mem_univ x)
  have cost (j) : W.val.wt (planar p).dist j = d :=
    e.sides (mark _) (mark _) (inj.ne (t.no_loop j))
  rw [← h,Net.cost,sum_congr rfl (fun i _ => cost i),sum_const,card_univ,Fintype.card_fin]
  change (Fintype.card I - 1) • d = _
  rw [size,nsmul_eq_mul]
  norm_num

def single (inj : Function.Injective p) {i j k : I} {d : ℝ} (hd : 0 < d)
    (e : Equilateral (p i) (p j) (p k) d) (all : ∀ x, x = i ∨ x = j ∨ x = k) : Triples p where
  labels := Unit
  a := fun _ => i
  b := fun _ => j
  c := fun _ => k
  d := fun _ => d
  pos := fun _ => hd
  reg := fun _ => e
  conn := by
    intro f a b x y
    have h (v : I) : f i = f v := by
      rcases all v with l|l|l
      · rw [l]
      · rw [l];exact a ()
      rw [l];exact b ()
    exact (h x).symm.trans (h y)
  length := by simp [unit_cost inj hd e all]

end Triples

end GP
end

/-!
## Joining two equality families across a shared marked vertex
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {p : I → Plane}

def Triples.glue (l : J → I) (r : K → I)
    (L : Triples (p ∘ l)) (R : Triples (p ∘ r))
    {j : J} {k : K} (eq : l j = r k) (cover : ∀ x, x ∈ Set.range l ∨ x ∈ Set.range r)
    (cost : (planar (p ∘ l)).M + (planar (p ∘ r)).M = (planar p).M) : Triples p where
  labels := L.labels ⊕ R.labels
  a := Sum.elim (l ∘ L.a) (r ∘ R.a)
  b := Sum.elim (l ∘ L.b) (r ∘ R.b)
  c := Sum.elim (l ∘ L.c) (r ∘ R.c)
  d := Sum.elim L.d R.d
  pos := by
    rintro (x|x)
    · exact L.pos x
    exact R.pos x
  reg := by
    rintro (x|x)
    · exact L.reg x
    exact R.reg x
  conn := by
    intro f a b x y
    have left (u : J) : f (l u) = f (l j) :=
      L.conn (f ∘ l) (fun i => a (.inl i)) (fun i => b (.inl i)) u j
    have right (v : K) : f (r v) = f (r k) :=
      R.conn (f ∘ r) (fun i => a (.inr i)) (fun i => b (.inr i)) v k
    have val (w : I) : f w = f (l j) := by
      rcases cover w with ⟨v,rfl⟩|⟨v,rfl⟩
      · exact left v
      exact (right v).trans (congrArg f eq.symm)
    exact (val x).trans (val y).symm
  length := by
    rw [Fintype.sum_sum_type,mul_add]
    exact (congrArg₂ (· + ·) L.length R.length).trans cost

lemma universal (inj : Function.Injective p) (r : I) : h * (planar p).M ≤ (planar p).S := by
  exact (Chroma.Equality.Ordinary.ordinary_lower p r).trans (Chroma.Equality.lower inj r)

namespace Network

variable {A : Network (planar p)} {r : I}

abbrev part (A : Network (planar p)) (f : A.V → A.V) := fun i : A.tags f => p i.val

lemma group_lower (inj : Function.Injective p) {f : A.V → A.V} (fix : f (A.m r) = A.m r) :
    h * (A.group f).M ≤ (A.group f).S :=
  universal (p := A.part f) (inj.comp Subtype.val_injective) ⟨r,fix⟩

lemma branch_union (b : A.N.Branch (A.m r)) :
    (planar p).M ≤ (A.group b.l).M + (A.group b.r).M := by
  have l := plane_laws p
  let i : A.tags b.l := ⟨r,b.left⟩
  let j : A.tags b.r := ⟨r,b.right⟩
  obtain ⟨L,_,el⟩ := Marked.M_exists (Z := A.group b.l) l i
  obtain ⟨R,_,er⟩ := Marked.M_exists (Z := A.group b.r) l j
  obtain ⟨N,c,w⟩ := Chroma.Equality.combined b L R
  refine (Marked.M_le (Z := planar p) l r c).trans_eq ?_
  change (∑ e, N.wt (planar p).dist e) = _
  rw [w,Fintype.sum_sum_type]
  exact congrArg₂ (·+·) el er

end Network

end GP
end

/-!
## Equality passes to both pieces at any nonleaf terminal
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

namespace Network
variable {I : Type} [Fintype I] {p : I → Plane} {A : Network (planar p)}
  {v w x y u : A.V} {i j e : A.E}

variable {r : I}

lemma branch_equal (b : A.N.Branch (A.m r)) (inj : Function.Injective p)
    (pos : A.Positive) (eq : h * (planar p).M = A.length) :
    (A.group b.l).M + (A.group b.r).M = (planar p).M ∧
    0 < (A.group b.l).S ∧ 0 < (A.group b.r).S ∧
    h * (A.group b.l).M = (A.group b.l).S ∧ h * (A.group b.r).M = (A.group b.r).S := by
  have law := plane_laws p
  have total : (A.moved b.l).length + (A.moved b.r).length = A.length := b.sum (law.pull A.p)
  have lp : 0 < (A.moved b.l).length := Net.movedCost_pos (law.pull A.p) pos b.keepL
  have rp : 0 < (A.moved b.r).length := Net.movedCost_pos (law.pull A.p) pos b.keepR
  have lc := group_lower (A := A) inj b.left
  have rc := group_lower (A := A) inj b.right
  have lu := Marked.S_le (Z := A.group b.l) law (A.moved b.l)
  have ru := Marked.S_le (Z := A.group b.r) law (A.moved b.r)
  have sub := mul_le_mul_of_nonneg_left (branch_union b) h_pos.le
  rw [mul_add] at sub
  refine ⟨mul_left_cancel₀ h_pos.ne' ?_,?_,?_,?_,?_⟩
  · rw [mul_add]
    linarith only [eq,sub,total,lc,rc,lu,ru]
  · linarith only [eq,sub,total,lc,rc,lp,ru]
  · linarith only [eq,sub,total,lc,rc,rp,lu]
  · linarith only [eq,sub,total,lc,rc,lu,ru]
  linarith only [eq,sub,total,lc,rc,lu,ru]

def join_families (b : A.N.Branch (A.m r))
    (L : Triples (A.part b.l)) (R : Triples (A.part b.r))
    (cost : (A.group b.l).M + (A.group b.r).M = (planar p).M) : Triples p :=
  Triples.glue (Subtype.val : A.tags b.l → I) (Subtype.val : A.tags b.r → I) L R
    (j := ⟨r,b.left⟩) (k := ⟨r,b.right⟩) rfl (by
      intro x
      rcases b.cover (A.m x) with l|r
      · exact .inl ⟨⟨x,l⟩,rfl⟩
      exact .inr ⟨⟨x,r⟩,rfl⟩) cost

lemma many_at_equality (r : I) (pos : 0 < (planar p).S)
    (eq : h * (planar p).M = (planar p).S) : 3 ≤ Fintype.card I := by
  have h_lt_one : h<1 := by nlinarith [h_sq]
  by_contra! small
  have size : (((planar p).n - 1 : ℕ) : ℝ) ≤ 1 := by
    change ((Fintype.card I - 1 : ℕ) : ℝ) ≤ 1
    exact_mod_cast (by omega : Fintype.card I - 1 ≤ 1)
  have le := (Marked.M_le_multiple (plane_laws p) r).trans (mul_le_of_le_one_left pos.le size)
  exact ((mul_le_mul_of_nonneg_left le h_pos.le).trans_lt
    (mul_lt_of_lt_one_left pos h_lt_one)).ne eq

theorem necessity (inj : Function.Injective p) (a : I)
    (pos : 0 < (planar p).S) (eq : h * (planar p).M = (planar p).S) :
    Nonempty (Triples p) := by
  induction hn : Fintype.card I using Nat.strongRecOn generalizing I with
  | ind n ih =>
    have size := many_at_equality a pos eq
    obtain ⟨A,red,best⟩ := planar_min p (by omega)
    have tight := eq.trans best.symm
    by_cases full : ∀ i : I, A.N.deg (A.m i)=1
    · obtain ⟨d,u,v,w,l,g,c⟩ := Chroma.Equality.Ordinary.full_only_three inj size red full tight
      exact ⟨Triples.single inj l g c⟩
    obtain ⟨i,fail⟩ := not_forall.mp full
    obtain ⟨j,ne⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card I by omega) i
    have one := A.conn.deg_pos (red.inj.ne ne)
    obtain ⟨b⟩ := red.tree.branch (show 2 ≤ A.N.deg (A.m i) by omega)
    have posA : A.Positive := red.positive (fun _ _ ne =>
      norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ne.symm))) (plane_laws p)
    have opt := optimal_of_value (plane_laws p) best
    obtain ⟨lt,rt⟩ := opt.sides (plane_laws p) posA b
    obtain ⟨cost,lp,rp,le,re⟩ := branch_equal b inj posA tight
    obtain ⟨L⟩ := ih _ (lt.trans_eq hn) (p := A.part b.l)
      (inj.comp Subtype.val_injective) ⟨i,b.left⟩ lp le rfl
    obtain ⟨R⟩ := ih _ (rt.trans_eq hn) (p := A.part b.r)
      (inj.comp Subtype.val_injective) ⟨i,b.right⟩ rp re rfl
    exact ⟨join_families b L R cost⟩

end Network

end GP
end

/-! Pairing the edges of a minimum spanning tree. -/

/-!
## Replace both selected sides by the three radii of each triangle
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

lemma Net.both_cost {V E B : Type} [Fintype E] [Fintype B]
    (T : Net V E) (U : Net V B) (d : V → V → ℝ) :
    (T.both U).cost d = T.cost d + U.cost d :=
  Fintype.sum_sum_type ((T.both U).wt d)

namespace Triples
variable {I : Type} [Fintype I] {p : I → Plane} (T : Triples p)

def arm (u : T.labels → I) : Net (I ⊕ T.labels) T.labels :=
  ⟨Sum.inr, Sum.inl ∘ u⟩

abbrev network : Network (planar p) where
  V := I ⊕ T.labels
  E := T.labels ⊕ T.labels ⊕ T.labels
  N := (T.arm T.a).both ((T.arm T.b).both (T.arm T.c))
  p := Sum.elim p (fun j => centroid (p (T.a j)) (p (T.b j)) (p (T.c j)))
  m := Sum.inl
  marks := rfl
  conn := by
    intro f h
    have a (j) : f (.inr j) = f (.inl (T.a j)) := h (.inl j)
    have e (x y) : f (.inl x) = f (.inl y) :=
      T.conn (f ∘ Sum.inl) (fun j => (a j).symm.trans (h (.inr (.inl j))))
        (fun j => (a j).symm.trans (h (.inr (.inr j)))) x y
    rintro (i|i) (j|j)
    · exact e i j
    · exact (e i _).trans (a j).symm
    · exact (a i).trans (e _ j)
    exact (a i).trans ((e _ _).trans (a j).symm)

lemma arm_cost (u : T.labels → I)
    (inside : ∀ j, p (u j) ∈ ({p (T.a j),p (T.b j),p (T.c j)} : Finset Plane)) :
    (T.arm u).cost T.network.dist = ∑ j, 2*h*T.d j/3 := by
  apply sum_congr rfl
  intro i _
  exact (T.reg i).radial _ (inside i)

lemma network_cost : T.network.length = h * (planar p).M := by
  change ((T.arm T.a).both ((T.arm T.b).both (T.arm T.c))).cost T.network.dist = _
  rw [Net.both_cost,Net.both_cost,T.arm_cost T.a (by simp),T.arm_cost T.b (by simp),
    T.arm_cost T.c (by simp),← T.length,← sum_div,← mul_sum]
  ring

lemma sufficient (inj : Function.Injective p) (r : I) (U : Triples p) :
    h * (planar p).M = (planar p).S :=
  le_antisymm (universal inj r) ((Marked.S_le (plane_laws p) U.network).trans_eq U.network_cost)

end Triples

end GP
end

/-!
## An optimal tripod network determines the exact number of triangles
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

namespace Triples
variable {I : Type} [Fintype I] {p : I → Plane} (T : Triples p)

open Network
lemma positive : T.network.Positive := by
  have bound (i : T.labels) (u : T.labels → I)
      (m : p (u i) ∈ ({p (T.a i),p (T.b i),p (T.c i)} : Finset Plane)) :
      0 < (T.arm u).wt T.network.dist i := by
    have g := (T.reg i).radial _ m
    exact (div_pos (mul_pos (mul_pos (by norm_num) h_pos) (T.pos i)) (by norm_num)).trans_eq g.symm
  rintro (j|j|j)
  · exact bound j T.a (by simp)
  · exact bound j T.b (by simp)
  exact bound j T.c (by simp)

lemma optimal (inj : Function.Injective p) (r : I) : T.network.Optimal :=
  optimal_of_value (plane_laws p) (T.network_cost.trans (T.sufficient inj r))

lemma count (inj : Function.Injective p) (r : I) :
    Fintype.card I = 2 * Fintype.card T.labels + 1 := by
  have c := ((T.optimal inj r).tree T.positive (Sum.inl r)).count
  change Fintype.card (I ⊕ T.labels) =
    Fintype.card (T.labels ⊕ T.labels ⊕ T.labels) + 1 at c
  simp only [Fintype.card_sum] at c
  omega

def reindex {J : Type} [Fintype J] (f : J ≃ T.labels) : Triples p where
  labels := J
  a := T.a ∘ f
  b := T.b ∘ f
  c := T.c ∘ f
  d := T.d ∘ f
  pos := fun i => T.pos (f i)
  reg := fun i => T.reg (f i)
  conn := by
    intro g a b
    refine T.conn g ?_ ?_
    · intro i
      obtain ⟨j,rfl⟩ := f.surjective i
      exact a j
    intro i
    obtain ⟨j,rfl⟩ := f.surjective i
    exact b j
  length := by
    rw [← T.length]
    exact congrArg (2 * ·) (f.sum_comp T.d)

end Triples

end GP
end

/-!
## Tree edge labels and the Mathlib edge set
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

open SimpleGraph
variable {I E K : Type} [Fintype I] [Fintype E] [Fintype K]
  {T : Net I E} {G : SimpleGraph I} {p : I → Plane} {a b c : K → I}

def Net.forget (T : Net I E) := fun e => s(T.src e,T.dst e)

lemma equals_edgeFinset {f : E → Sym2 I} (eq : Set.range f = G.edgeSet) :
    univ.image f = G.edgeFinset := by
  ext i
  rw [mem_edgeFinset,← eq]
  simp [Set.mem_range]

lemma Net.IsTree.graph (m : T.IsTree) (r : I) :
    ∃ G : SimpleGraph I, G.IsTree ∧ Function.Injective T.forget ∧ Set.range T.forget = G.edgeSet := by
  obtain ⟨H,l,g⟩ := (m.conn.asGraph r).exists_isTree_le
  have sub : H.edgeFinset ⊆ univ.image T.forget := by
    intro i h
    have q := edgeSet_mono l (mem_edgeFinset.mp h)
    rw [Net.asGraph,edgeSet_fromEdgeSet] at q
    obtain ⟨e,eq⟩ := q.1
    exact mem_image.mpr ⟨e,mem_univ _,eq⟩
  have count : H.edgeFinset.card = (univ : Finset E).card := by
    have c := g.card_edgeFinset
    rw [m.count] at c
    rw [card_univ]
    omega
  have e := eq_of_subset_of_card_le sub (card_image_le.trans_eq count.symm)
  have inj := injOn_of_card_image_eq ((congrArg Finset.card e.symm).trans count)
  refine ⟨H,g,fun _ _ t => inj (mem_univ _) (mem_univ _) t,?_⟩
  ext i
  rw [← mem_edgeFinset,e]
  simp [Set.mem_range]

lemma cost_of_range (p : I → Plane)
    (inj : Function.Injective T.forget) (e : Set.range T.forget = G.edgeSet) :
    Check.length p G = T.cost (planar p).dist := by
  rw [Check.length,← equals_edgeFinset e,sum_image inj.injOn]
  exact sum_congr rfl fun _ _ => edgeLength_pair _ _ _

def twoSides (a b c : K → I) : Net I (K ⊕ K) :=
  (Net.mk a b).both (Net.mk a c)

omit [Fintype I] [Fintype K] in
lemma twoSides_forget (a b c : K → I) : (twoSides a b c).forget = edgePairs a b c := by
  ext x : 1
  cases x <;> rfl

lemma twoSides_cost {d : K → ℝ} (e : ∀ j, Equilateral (p (a j)) (p (b j)) (p (c j)) (d j)) :
    (twoSides a b c).cost (planar p).dist = 2 * ∑ j, d j := by
  change (twoSides a b c).cost (fun i j => euclid (p i) (p j)) = _
  rw [twoSides,Net.both_cost,two_mul]
  exact congrArg₂ (· + ·) (sum_congr rfl fun j _ => (e j).ab)
    (sum_congr rfl fun j _ => (e j).ac)

end GP
end

/-!
## Characterization by partitions of the edges of a minimum spanning tree
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

open SimpleGraph
variable {I E : Type} [Fintype I] {T : Net I E} {G : SimpleGraph I} {p : I → Plane}

omit [Fintype I] in
lemma connected_of_range (g : G.Connected) (e : Set.range T.forget = G.edgeSet) : T.Connected := by
  intro f h v w
  have step (x y : I) (l : G.Adj x y) : f x = f y := by
    have a := (G.mem_edgeSet).mpr l
    rw [← e] at a
    obtain ⟨u,t⟩ := a
    rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h u
    exact (h u).symm
  have r := (reachable_iff_reflTransGen _ _).mp (g.preconnected v w)
  induction r with
  | refl => rfl
  | tail _ l ih => exact ih.trans (step _ _ l)

lemma Triples.tree (Q : Triples p) (inj : Function.Injective p) (r : I) :
    (twoSides Q.a Q.b Q.c).IsTree := by
  constructor
  · intro f h
    exact Q.conn f (fun i => h (.inl i)) (fun i => h (.inr i))
  rw [Fintype.card_sum,Q.count inj r,two_mul]

lemma pair_dist {x y z : Plane} {d : ℝ} (pos : 0 < d) (e : Equilateral x y z d) :
    0 < dist x y ∧ dist x y = dist x z ∧ dist x y = dist y z := by
  rw [dist_eq_norm_sub',dist_eq_norm_sub',dist_eq_norm_sub,e.ab,e.ac,e.bc]
  exact ⟨pos,rfl,rfl⟩

theorem Triples.paired (Q : Triples p) (inj : Function.Injective p) (r : I) :
    ∃ G : SimpleGraph I, G.IsTree ∧ Check.length p G = (planar p).M ∧ Paired p G := by
  let n := Fintype.card Q.labels
  let U := Q.reindex (Fintype.equivFin Q.labels).symm
  obtain ⟨G,g,i,e⟩ := (U.tree inj r).graph r
  have cost := cost_of_range p i e
  rw [twoSides_cost U.reg,U.length] at cost
  rw [twoSides_forget] at i e
  exact ⟨G,g,cost,n,U.a,U.b,U.c,i,e,fun j => pair_dist (U.pos j) (U.reg j)⟩

theorem Paired.family (u : Paired p G) (c : G.Connected) (cost : Check.length p G = (planar p).M) :
    Nonempty (Triples p) := by
  obtain ⟨n,a,b,k,i,e,r⟩ := u
  rw [← twoSides_forget] at i e
  have h := connected_of_range c e
  let d (j : Fin n) := dist (p (a j)) (p (b j))
  have eq (j : Fin n) : Equilateral (p (a j)) (p (b j)) (p (k j)) (d j) := by
    obtain ⟨_,l,g⟩ := r j
    refine ⟨(dist_eq_norm_sub' _ _).symm,?_,?_⟩
    · exact (dist_eq_norm_sub' _ _).symm.trans l.symm
    exact (dist_eq_norm_sub _ _).symm.trans g.symm
  refine ⟨Fin n,a,b,k,d,fun j => (r j).1,eq,?_,?_⟩
  · intro f l g
    apply h
    rintro (j|j)
    · exact l j
    exact g j
  exact (twoSides_cost eq).symm.trans ((cost_of_range p i e).symm.trans cost)

end GP
end
