module

public import GP.Induction

/-!
# 标准图论表述、加强式与常数的最优性

把实际点集上的简单图与辅助网络互相转换。对每一点使用不同颜色可得 direct_quadratic。
最后用等边三角形的三条半径证明常数达到。
-/

@[expose] public section

/-!
## Simple graphs and auxiliary finite networks
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

open SimpleGraph
variable {V E : Type} {p : V → Plane} {G : SimpleGraph V} {T : Net V E}

@[simp] lemma edgeLength_pair (p : V → Plane) (i j : V) :
    Check.edgeLength p s(i,j) = euclid (p i) (p j) := dist_eq_norm_sub' (p i) (p j)

namespace Net

def asGraph (T : Net V E) : SimpleGraph V :=
  fromEdgeSet (Set.range fun e => s(T.src e,T.dst e))

lemma Connected.asGraph (c : T.Connected) (r : V) : T.asGraph.Connected := by
  refine (connected_iff_exists_forall_reachable _).mpr ⟨r,fun v => ?_⟩
  have k (e : E) : T.asGraph.Reachable (T.src e) (T.dst e) := by
    by_cases n : T.src e = T.dst e
    · rw [n]
    exact Adj.reachable ((fromEdgeSet_adj _).mpr ⟨⟨e,rfl⟩,n⟩)
  have l := c.const (T.asGraph.Reachable r)
    (fun e => propext ⟨fun h => h.trans (k e),fun h => h.trans (k e).symm⟩) r v
  exact l ▸ Reachable.refl r

variable [Fintype V] [Fintype E]

lemma asGraph_le (sub : G ≤ T.asGraph) (p : V → Plane) :
    Check.length p G ≤ T.cost (planar p).dist := by
  have grab (a : G.edgeFinset) : ∃ e, s(T.src e,T.dst e) = a.val := by
    have h := edgeSet_mono sub (mem_edgeFinset.mp a.property)
    rw [asGraph,edgeSet_fromEdgeSet] at h
    exact h.1
  choose j hj using grab
  have inj : Function.Injective j := by
    intro a b h
    exact Subtype.ext (by rw [← hj a,← hj b,h])
  have le := sum_le_sum_of_subset_of_nonneg (f := T.wt (planar p).dist)
    (subset_univ (univ.image j)) (fun i _ _ => euclid_laws.nn _ _)
  rw [sum_image inj.injOn] at le
  rw [Check.length,← sum_coe_sort G.edgeFinset _]
  apply le_trans _ le
  apply sum_le_sum
  intro a _
  rw [← hj,edgeLength_pair]
  exact le_rfl

lemma Connected.spanning_tree (c : T.Connected) (r : V) (p : V → Plane) :
    ∃ G : SimpleGraph V, G.IsTree ∧ Check.length p G ≤ T.cost (planar p).dist := by
  obtain ⟨G,sub,tree⟩ := (c.asGraph r).exists_isTree_le
  exact ⟨_,tree,asGraph_le sub p⟩

end Net

variable [Fintype V]

lemma graph_edges (g : G.Connected) (p : V → Plane) :
    ∃ U : Net V G.edgeFinset, U.Connected ∧ ∀ e : G.edgeFinset, U.wt (planar p).dist e = Check.edgeLength p e.val := by
  have represent (a : Sym2 V) : ∃ x y, a = s(x,y) := by
    induction a using Sym2.ind with
    | _ x y => exact ⟨x,y,rfl⟩
  choose src dst rep using represent
  let U : Net V G.edgeFinset := ⟨fun a => src a.val,fun a => dst a.val⟩
  refine ⟨U,?_,?_⟩
  · intro f h v w
    have step (x y : V) (l : G.Adj x y) : f x = f y := by
      let a : G.edgeFinset := ⟨s(x,y),mem_edgeFinset.mpr ((G.mem_edgeSet).mpr l)⟩
      have he : s(x,y) = s(U.src a,U.dst a) := rep _
      have m := h a
      simp only [Sym2.eq_iff] at he
      rcases he with ⟨r,s⟩|⟨r,s⟩
      · rw [r,s,m]
      rw [r,s,m]
    have r := (reachable_iff_reflTransGen _ _).mp (g.preconnected v w)
    induction r with
    | refl => rfl
    | tail _ l ih => exact ih.trans (step _ _ l)
  · intro a
    rw [show a.val = s(U.src a,U.dst a) from rep _, edgeLength_pair]
    rfl

lemma mst_graph (r : V) (p : V → Plane) :
    IsLeast {l | ∃ G : SimpleGraph V, G.IsTree ∧ Check.length p G = l} (planar p).M := by
  have low (G : SimpleGraph V) (g : G.IsTree) : (planar p).M ≤ Check.length p G := by
    obtain ⟨U,c,eq⟩ := graph_edges g.connected p
    rw [Check.length,← sum_coe_sort G.edgeFinset _]
    exact (Marked.M_le (plane_laws p) r c).trans_eq (sum_congr rfl (fun i _ => eq i))
  obtain ⟨T,_,eq⟩ := Marked.M_exists (plane_laws p) r
  obtain ⟨G,g,l⟩ := T.property.spanning_tree r p
  refine ⟨⟨G,g,le_antisymm (l.trans_eq eq) (low G g)⟩,?_⟩
  rintro _ ⟨H,h,rfl⟩
  exact low H h

end GP
end

/-!
## Eliminating the auxiliary networks from both variational problems
-/

noncomputable section
namespace GP
open Finset Filter Topology
open scoped Classical

variable {P Q : Finset Plane}

abbrev sites (P : Finset Plane) := planar (Subtype.val : P → Plane)

theorem mstLength_eq (hp : P.Nonempty) : Check.M P = (sites P).M := by
  obtain ⟨r⟩ := hp.to_subtype
  have m := mst_graph r (Subtype.val : P → Plane)
  have least : IsLeast (Set.range fun G : {G : SimpleGraph P // G.IsTree} =>
      Check.length (Subtype.val : P → Plane) G.val) (sites P).M := by
    obtain ⟨G,hg,eq⟩ := m.1
    refine ⟨⟨⟨G,hg⟩,eq⟩,?_⟩
    rintro _ ⟨U,rfl⟩
    exact m.2 ⟨U.val,U.property,rfl⟩
  exact least.csInf_eq

theorem mstLength_min (hp : P.Nonempty) :
    IsLeast {l | ∃ G : SimpleGraph P, G.IsTree ∧ Check.length Subtype.val G = l} (Check.M P) := by
  obtain ⟨r⟩ := hp.to_subtype
  rw [mstLength_eq hp]
  exact mst_graph r _

theorem steiner_le_superset (hp : P.Nonempty) (s : P ⊆ Q) : (sites P).S ≤ Check.M Q := by
  obtain ⟨r⟩ := hp.to_subtype
  let m : P → Q := fun i => ⟨i.val,s i.property⟩
  rw [mstLength_eq (hp.mono s)]
  obtain ⟨U,_,l⟩ := Marked.M_exists (plane_laws (Subtype.val : Q → Plane)) (m r)
  let A : Network (sites P) := ⟨Q,_,U.val,U.property,Subtype.val,m,rfl⟩
  exact (Marked.S_le (plane_laws _) A).trans_eq l

/-- Merge coincident vertices of any network by mapping the vertex set
onto its image. Nonempty finite supersets suffice. -/
theorem network_superset (T : Network (sites P)) (hp : P.Nonempty) :
    ∃ Q : Finset Plane, P ⊆ Q ∧ Check.M Q ≤ T.length := by
  let g : T.V → Plane := T.p
  let Q : Finset Plane := univ.image g
  let f : T.V → Q := fun v => ⟨T.p v,mem_image.mpr ⟨v,mem_univ _,rfl⟩⟩
  have sub : P ⊆ Q := by
    intro x h
    exact mem_image.mpr ⟨T.m ⟨x,h⟩,mem_univ _,congrFun T.marks ⟨x,h⟩⟩
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨v,_,eq⟩ := mem_image.mp x.property
    exact ⟨v,Subtype.ext eq⟩
  have hq := hp.mono sub
  obtain ⟨r⟩ := hq.to_subtype
  refine ⟨Q,sub,?_⟩
  rw [mstLength_eq hq]
  have k := Marked.M_le (Z := sites Q) (plane_laws _) r (T.conn.mapV onto)
  exact k

theorem supersets_min (hp : P.Nonempty) :
    IsLeast (Set.range fun Q : {Q : Finset Plane // P ⊆ Q} => Check.M Q.val) (sites P).S := by
  have low {Q : Finset Plane} (s : P ⊆ Q) := steiner_le_superset hp s
  refine ⟨?_,?_⟩
  · by_cases m : 2 ≤ P.card
    · obtain ⟨T,_,eq⟩ := planar_min (Subtype.val : P → Plane) (by rwa [Fintype.card_coe])
      obtain ⟨Q,s,g⟩ := network_superset T hp
      exact ⟨⟨Q,s⟩,le_antisymm (g.trans_eq eq) (low s)⟩
    obtain ⟨r⟩ := hp.to_subtype
    have a := Marked.M_le_multiple (Z := sites P) (plane_laws _) r
    have z : (sites P).n - 1 = 0 := by change Fintype.card P - 1 = 0;rw [Fintype.card_coe];omega
    rw [z,Nat.cast_zero,zero_mul] at a
    exact ⟨⟨P,Subset.rfl⟩,le_antisymm
      ((mstLength_eq hp).trans_le (a.trans (Marked.S_nonneg (plane_laws _) r))) (low Subset.rfl)⟩
  rintro _ ⟨Q,rfl⟩
  exact low Q.property

theorem steinerLength_eq (hp : P.Nonempty) : Check.S P = (sites P).S :=
  (supersets_min hp).csInf_eq

theorem steinerLength_min (hp : P.Nonempty) :
    ∃ Q : Finset Plane, P ⊆ Q ∧ ∃ G : SimpleGraph Q, G.IsTree ∧
      Check.length Subtype.val G = Check.S P := by
  obtain ⟨⟨Q,s⟩,h⟩ := (supersets_min hp).1
  obtain ⟨G,k,l⟩ := (mstLength_min (hp.mono s)).1
  exact ⟨Q,s,G,k,l.trans (h.trans (steinerLength_eq hp).symm)⟩

end GP
end

/-!
## The alternating-sum improvement to the planar Gilbert--Pollak inequality
-/

noncomputable section
namespace Check
open scoped Classical
open Finset GP GP.Spectrum SimpleGraph

/-- Convert a colored planar bound to the statement on simple graphs.
The argument works with either proof of the bound. -/
theorem correction_of_plane (bound :
    ∀ {I C : Type} [Fintype I] [Fintype C] {p : I → Plane},
    Function.Injective p → ∀ {c : I → C} (_o : C), Function.Surjective c →
    ∀ (W : Chroma.TreeList c), Chroma.IsMST c (planar p).dist W →
    ∀ {n : ℕ} (e : Fin n ≃ Chroma.indices C), Antitone (W.val.wt (planar p).dist ∘ e) →
    3 * (∑ i, W.val.wt (planar p).dist i)^2 + (alt (W.val.wt (planar p).dist ∘ e))^2 ≤
      4 * (Chroma.steiner (planar p) c)^2) : Correction := by
  intro P n G g e k f a
  let p := (Subtype.val : P → Point)
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨r⟩ := hp.to_subtype
  obtain ⟨T,c,t⟩ := graph_edges g.connected p
  have w : T.wt (sites P).dist = side G := funext t
  have b : T.cost (sites P).dist = (sites P).M := by
    rw [← mstLength_eq hp,← e,Check.length,← sum_coe_sort G.edgeFinset _]
    exact sum_congr rfl (fun i _ => t i)
  have sz : Fintype.card G.edgeFinset = Fintype.card P - 1 := by
    rw [Fintype.card_coe G.edgeFinset]
    have h := g.card_edgeFinset
    omega
  let j : G.edgeFinset ≃ Chroma.indices P := Fintype.equivFinOfCardEq sz
  let W : Chroma.TreeList (id : P → P) :=
    ⟨T.rename (Equiv.refl P) j, c.rename (Equiv.refl P) j⟩
  have total : (∑ i, W.val.wt (sites P).dist i) = M P :=
    (T.rename_cost (Equiv.refl P) j (sites P).dist).trans (b.trans (mstLength_eq hp).symm)
  have low : Chroma.IsMST (id : P → P) (sites P).dist W := by
    intro U
    exact (total.trans (mstLength_eq hp)).le.trans
      (Marked.M_le (Z := sites P) (plane_laws p) r (U := U.val) U.property)
  have same : W.val.wt (sites P).dist ∘ (f.trans j) = side G ∘ f := by
    funext i
    change T.wt (sites P).dist (j.symm (j (f i))) = side G (f i)
    rw [j.symm_apply_apply,w]
  have ord : Antitone (W.val.wt (sites P).dist ∘ (f.trans j)) := same.symm ▸ a
  have main := bound (p := p) Subtype.val_injective r
    Function.surjective_id W low (f.trans j) ord
  have h : Chroma.steiner (planar p) id = S P :=
    (Chroma.steiner_id (Z := sites P) (plane_laws p) r).trans (steinerLength_eq hp).symm
  erw [same,total,h] at main
  exact main

theorem direct_quadratic : Correction :=
  correction_of_plane (@Chroma.plane_quadratic)

theorem even_gap : EvenCorrection := by
  intro P n even d nd low
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨G,g,e⟩ := (mstLength_min hp).1
  have l (u : G.edgeFinset) : d ≤ side G u := by
    obtain ⟨u,m⟩ := u
    induction u using Sym2.ind with
    | _ x y =>
      have ne := ((G.mem_edgeSet).mp (mem_edgeFinset.mp m)).ne
      exact low x x.property y y.property (Subtype.val_injective.ne ne)
  let f := order (side G)
  have a := decreasing (side G)
  have r := direct_quadratic P n G g e _ f a
  have t : Fintype.card G.edgeFinset % 2 = 1 := by
    rw [Fintype.card_coe]
    have u := g.card_edgeFinset
    rw [Fintype.card_coe] at u
    obtain ⟨k,w⟩ := even
    omega
  have q := alt_lower a (fun i => l (f i))
  rw [t,Nat.cast_one,one_mul] at q
  exact (add_le_add le_rfl (pow_le_pow_left₀ nd q 2)).trans r

end Check
end

/-! The ratio, including sharpness. The three unit vectors at angles
of 120 degrees give the upper bound via their star about the origin. -/

noncomputable section
namespace Check
open GP GP.Spectrum Finset
open scoped Classical
variable {P : Finset Point}

theorem positive (n : 2 ≤ P.card) : 0 < S P ∧ 0 < M P := by
  obtain ⟨x,a,y,b,ne⟩ := one_lt_card.mp n
  have hp : P.Nonempty := ⟨x,a⟩
  let i : P := ⟨x,a⟩
  let j : P := ⟨y,b⟩
  have l := plane_laws (Subtype.val : P → Point)
  have u : 0 < (sites P).S := (norm_sub_pos_iff.mpr ne.symm).trans_le
    (Marked.dist_le_S (Z := sites P) l i j)
  rw [steinerLength_eq hp,mstLength_eq hp]
  exact ⟨u,u.trans_le (Marked.S_le_M (Z := sites P) l i)⟩

theorem ratio_of_correction (bound : Correction) (n : 2 ≤ P.card) : Real.sqrt 3 / 2 ≤ S P / M P := by
  have hp : P.Nonempty := card_pos.mp (by omega)
  obtain ⟨G,g,e⟩ := (mstLength_min hp).1
  have q := bound P n G g e _ (order (side G)) (decreasing (side G))
  have b : 3 * (M P)^2 ≤ 4 * (S P)^2 := (le_add_of_nonneg_right (sq_nonneg _)).trans q
  obtain ⟨s,m⟩ := positive n
  apply (le_div_iff₀ m).mpr
  apply le_of_sq_le_sq _ s.le
  change (h * M P)^2 ≤ (S P)^2
  rw [mul_pow,h_sq]
  linarith only [b]

theorem ratio_bound (n : 2 ≤ P.card) : Real.sqrt 3 / 2 ≤ S P / M P :=
  ratio_of_correction direct_quadratic n

namespace Triangle
open GP.Chroma.Enclose

def u (i : Fin 3) : Point :=
  if i = 0 then point 1 0 else if i = 1 then point (-1/2) h else point (-1/2) (-h)

lemma unit (i : Fin 3) : ‖u i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  fin_cases i <;> norm_num [u,point,Real.norm_eq_abs,sq_abs] <;> nlinarith only [h_sq]

lemma edge (i j : Fin 3) (n : i ≠ j) : dist (u i) (u j) = 2 * h := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) h_pos.le)).mp
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp only [Real.norm_eq_abs,sq_abs,PiLp.sub_apply]
  fin_cases i <;> fin_cases j <;> first
    | exact (n rfl).elim
    | norm_num [u,point]; nlinarith only [h_sq]

def points := univ.image u

lemma card : points.card = 3 := by
  have one : Function.Injective u := by
    intro x y e
    by_contra ne
    have w := edge _ _ ne
    rw [e,dist_self] at w
    exact (mul_pos (by norm_num) h_pos).ne w
  rw [points,card_image_of_injective _ one,card_univ,Fintype.card_fin]

lemma price : 4*h ≤ M points := by
  obtain ⟨G,g,e⟩ := (mstLength_min (P := points) (card_pos.mp (by rw [card];decide))).1
  have a (t : G.edgeFinset) : 2*h ≤ side G t := by
    obtain ⟨t,b⟩ := t
    induction t using Sym2.ind with
    | _ x y =>
      have ne := ((G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp b)).ne
      obtain ⟨i,_,l⟩ := mem_image.mp x.property
      obtain ⟨j,_,r⟩ := mem_image.mp y.property
      change 2*h ≤ dist (x : Point) (y : Point)
      rw [← l,← r]
      exact (edge i j (fun m => ne (Subtype.ext (l.symm.trans ((congrArg u m).trans r))))).ge
  have size : Fintype.card G.edgeFinset = 2 := by
    have sz := g.card_edgeFinset
    rw [Fintype.card_coe,card] at sz
    rw [Fintype.card_coe]
    omega
  have le := sum_le_sum (s := univ) (fun t _ => a t)
  rw [sum_const,card_univ,size,nsmul_eq_mul] at le
  rw [← e,Check.length,← sum_coe_sort G.edgeFinset _]
  exact le_trans (by norm_num;linarith) le

lemma star : S points ≤ 3 := by
  let N : Net (Option points) points := ⟨fun _ => none,some⟩
  have c : N.Connected := by
    intro f a i j
    have t : ∀ i, f none = f i := by rintro (_|x);exact rfl;exact a x
    exact (t i).symm.trans (t j)
  let w : Option points → Point := fun i => i.elim 0 Subtype.val
  let T : Network (sites points) := ⟨_,_,N,c,w,some,rfl⟩
  have z : T.length = ∑ _ : points, (1:ℝ) := by
    change (∑ i : points, ‖(i : Point) - 0‖) = _
    apply sum_congr rfl
    intro i _
    obtain ⟨j,_,e⟩ := mem_image.mp i.property
    rw [sub_zero,← e,unit]
  rw [steinerLength_eq (card_pos.mp (by rw [card];decide))]
  apply (Marked.S_le (plane_laws _) T).trans
  simp [z,card]

end Triangle

theorem gilbert_pollak : planeSteinerRatio = Real.sqrt 3 / 2 := by
  have p : 2 ≤ Triangle.points.card := by rw [Triangle.card];decide
  let i : {P : Finset Point // 2 ≤ P.card} := ⟨_,p⟩
  let _ : Nonempty {P : Finset Point // 2 ≤ P.card} := ⟨i⟩
  have low (s : {P : Finset Point // 2 ≤ P.card}) : h ≤ S s.val / M s.val := ratio_bound s.property
  apply le_antisymm
  · have b : BddBelow (Set.range (fun s : {P : Finset Point // 2 ≤ P.card} => S s.val / M s.val)) :=
      ⟨h,by rintro _ ⟨a,rfl⟩;exact low a⟩
    apply (ciInf_le b i).trans
    change S Triangle.points / M Triangle.points ≤ h
    apply (div_le_iff₀ (positive p).2).mpr
    exact Triangle.star.trans (le_trans (by nlinarith only [h_sq])
      (mul_le_mul_of_nonneg_left Triangle.price h_pos.le))
  exact le_ciInf low

end Check
end
