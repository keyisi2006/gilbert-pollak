module

public import GP.Vacant
public import GP.Slit

/-!
# 面的连通性和标记归纳

每条付费边有左右两岸。在三叉点按扇区转弯，沿两支绕行，在叶子处换岸。
bridge 找到跨越任意非平凡标记划分的空直段。切开后可以复制原树，并减少尚未成为网格顶点的标记数。
-/

@[expose] public section

/-! A port is an occurrence of an endpoint on a specified side of
an outgoing edge. At a trivalent vertex the ports match in pairs. -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    {D : Poly I} {p : I → Plane} {A : Barrier D p V E} {v : V}
    {x y : D.X} {e i j k : E} {u r : Plane} {a b : A.Flag}

def Port (A : Barrier D p V E) (v : V) (e : E) (r : Plane) (a : A.Flag) :=
  A.rooms.base a = A.atV v ∧ (∃ x ∈ A.cuts.room a.1, 0 < D.crossAt p (A.atV v) r x) ∧
  ∃ y, A.middle e y ∧ y ∈ A.cuts.room a.1

abbrev Left (A : Barrier D p V E) (v : V) (e : E) := A.Port v e (A.ray v e)
abbrev Right (A : Barrier D p V E) (v : V) (e : E) := A.Port v e (-A.ray v e)

lemma ray_src (A : Barrier D p V E) (e : E) : A.ray (A.N.src e) e = heading (A.axis e) := by
  simp [ray,Net.other,axis]

lemma ray_dst (A : Barrier D p V E) (e : E) : A.ray (A.N.dst e) e = -heading (A.axis e) := by
  unfold ray
  rw [Net.other,ite_eq_right (A.tree.no_loop e),← neg_sub (A.draw (A.N.dst e)),heading_neg]

lemma Bank.port (h : A.Bank e u) (m : A.N.Touch v e)
    (l : A.rooms.base a = A.atV v) (s : A.Shore e u a) (eq : r = heading u) :
    A.Port v e r a := by
  obtain ⟨⟨x,n,k⟩,j⟩ := s
  rw [h.translate (A.wall_at m)] at k
  have nz : u ≠ 0 := by
    rcases h with rfl|rfl
    · exact A.nonzero _
    exact neg_ne_zero.mpr (A.nonzero _)
  refine ⟨l,⟨x,n,?_⟩,j⟩
  rw [eq,crossAt,heading,det_smul_left]
  exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr nz)) k

lemma lr (A : Barrier D p V E) (e : E) :
    ∃ a b, A.Left (A.N.src e) e a ∧ A.Right (A.N.dst e) e b ∧ A.rooms.Go a b (A.length e) := by
  have h : A.Bank e (A.axis e) := .inl rfl
  obtain ⟨a,b,l,t,m,s,g⟩ := h.ends
  exact ⟨_,_,h.port (.inl rfl) l t (A.ray_src _),
    h.port (.inr rfl) m s (by rw [A.ray_dst,neg_neg]),g⟩

lemma rl (A : Barrier D p V E) (e : E) :
    ∃ a b, A.Right (A.N.src e) e a ∧ A.Left (A.N.dst e) e b ∧ A.rooms.Go a b (A.length e) := by
  have h : A.Bank e (-A.axis e) := .inr rfl
  obtain ⟨a,b,l,t,m,s,g⟩ := h.ends
  exact ⟨_,_,h.port (.inl rfl) l t (by rw [A.ray_src,heading_neg]),
    h.port (.inr rfl) m s (by rw [A.ray_dst,heading_neg]),g⟩

structure Sides (A : Barrier D p V E) where
  left : V → E → A.Flag
  right : V → E → A.Flag
  L : ∀ ⦃v e⦄, A.N.Touch v e → A.Left v e (left v e)
  R : ∀ ⦃v e⦄, A.N.Touch v e → A.Right v e (right v e)
  along : ∀ e, A.rooms.Go (left (A.N.src e) e) (right (A.N.dst e) e) (A.length e)
  back : ∀ e, A.rooms.Go (right (A.N.src e) e) (left (A.N.dst e) e) (A.length e)

theorem sides_exist (A : Barrier D p V E) : Nonempty A.Sides := by
  choose l r hl hr g using A.lr
  choose b d hb hd f using A.rl
  let L := fun v e => if A.N.src e = v then l e else d e
  let R := fun v e => if A.N.src e = v then b e else r e
  refine ⟨⟨L,R,?_,?_,?_,?_⟩⟩
  · rintro v e (rfl|rfl)
    · simpa only [L,ite_true] using hl e
    simpa only [L,ite_eq_right (A.tree.no_loop e)] using hd e
  · rintro v e (rfl|rfl)
    · simpa only [R,ite_true] using hb e
    simpa only [R,ite_eq_right (A.tree.no_loop e)] using hr e
  · intro e
    simpa only [L,R,ite_true,ite_eq_right (A.tree.no_loop e)] using g e
  intro e
  simpa only [L,R,ite_true,ite_eq_right (A.tree.no_loop e)] using f e

lemma use_core {u w : Plane} (a : A.cuts.Line x u) (d : A.cuts.Line x w)
    {l : A.cuts.Idx} (m : ∃ y ∈ A.cuts.room l, 0 < D.crossAt p x u y)
    (n : ∃ y ∈ A.cuts.room l, 0 < D.crossAt p x w y) : A.cuts.Faces x u w l := by
  obtain ⟨_,e,f⟩ := m
  obtain ⟨_,g,h⟩ := n
  obtain ⟨y,r⟩ := e.2
  have s := (A.cuts.core_main r).1
  exact ⟨_,s,lt_of_le_of_ne (a.test e s f) (a.core r).symm,
    lt_of_le_of_ne (d.test g s h) (d.core r).symm⟩

lemma after_ray (m : A.N.Touch v e) (g : A.middle e x) :
    D.proj p x - A.draw v = D.intrinsic p (A.atV v) x • A.ray v e ∧
    0 < D.intrinsic p (A.atV v) x := by
  obtain ⟨d,n,b⟩ := A.status m
  exact ⟨d.station A.place.disk.conn (b ▸ g.1) n,
    A.place.positive_dist (fun z => (A.open_edge _ _ g).2 ⟨_,z⟩)⟩

namespace Turn
variable (t : A.Turn v i j k)
include t

lemma face_left (a0 : A.Left v i a) :
    A.cuts.Faces (A.atV v) (A.ray v i) (-A.ray v j) a.1 := by
  obtain ⟨_,l,x,g,m⟩ := a0
  obtain ⟨d,n⟩ := after_ray t.one g
  refine use_core (A.ray_line t.one) (A.ray_line t.cycle.one).neg l ⟨x,m,?_⟩
  rw [crossAt,det_neg_left,d,det_smul_right,det_swap,mul_neg,neg_neg]
  exact mul_pos n t.det_pos

lemma face_right (a0 : A.Right v j a) :
    A.cuts.Faces (A.atV v) (A.ray v i) (-A.ray v j) a.1 := by
  obtain ⟨_,l,x,g,m⟩ := a0
  obtain ⟨d,n⟩ := after_ray t.cycle.one g
  refine use_core (A.ray_line t.one) (A.ray_line t.cycle.one).neg ⟨x,m,?_⟩ l
  rw [crossAt,d,det_smul_right]
  exact mul_pos n t.det_pos

lemma link (n : A.atV v ∉ A.marks) (l : A.Left v i a) (r : A.Right v j b) :
    A.rooms.Go a b 0 :=
  (t.sector n).join (fun c => n (A.cover _ c)) l.1 r.1 (t.face_left l) (t.face_right r)

end Turn
end GP.Poly.Barrier
end

noncomputable section
namespace GP

open Finset
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]

/-- 若树的一个非空诱导子图没有孤立点，则可找到一个不同于指定根的叶子。
否则根的度至少为一，其余点的度至少为二，与握手公式矛盾。 -/
lemma Net.IsTree.leaf_away {N : Net V E} (tree : N.IsTree)
    {U : Set V} (root : U) (active : ∀ v ∈ U, ∃ e, N.Touch v e ∧ N.Inside U e) :
    ∃ v ∈ U, v ≠ root.val ∧ ∀ e f, N.Touch v e → N.Touch v f →
      N.Inside U e → N.Inside U f → e = f := by
  let H := N.induce U
  have touch (v : U) (e : E) (he : N.Touch v.val e) (hi : N.Inside U e) :
      H.Touch v ⟨e,hi⟩ := he.imp (fun m => Subtype.ext m) (fun m => Subtype.ext m)
  have nl (e) : H.src e ≠ H.dst e := fun h => tree.no_loop e.val (congrArg Subtype.val h)
  by_contra! bad
  have low (v : U) : 2 ≤ H.deg v + if v = root then 1 else 0 := by
    have d : (H.around v).card = H.deg v := by
      have eq (e) : H.incidence v e = if H.Touch v e then 1 else 0 := by
        by_cases m : H.src e = v
        · have n : H.dst e ≠ v := (nl e).symm.trans_eq m
          simp [incidence,Touch,m,n]
        by_cases n : H.dst e = v <;> simp [incidence,Touch,m,n]
      simp only [deg,eq,sum_boole,Nat.cast_id,around]
    rw [← d]
    by_cases eq : v = root
    · obtain ⟨e,m,n⟩ := active _ v.property
      have h : 0 < (H.around v).card := card_pos.mpr ⟨_,Net.mem_around.mpr (touch v e m n)⟩
      rw [ite_eq_left eq]
      omega
    obtain ⟨e,f,l,r,i,j,ne⟩ := bad _ v.property (fun h => eq (Subtype.ext h))
    rw [ite_eq_right eq,add_zero]
    exact one_lt_card.mpr ⟨_,Net.mem_around.mpr (touch v e l i),_,
      Net.mem_around.mpr (touch v f r j),fun h => ne (congrArg Subtype.val h)⟩
  have sum := sum_le_sum (s := univ) (fun i _ => low i)
  rw [sum_add_distrib,H.handshaking] at sum
  simp only [sum_const,card_univ,smul_eq_mul,sum_ite_eq',mem_univ,ite_true] at sum
  have small := tree.induced_sparse root
  omega

namespace Poly.Barrier
variable {D : Poly I} {p : I → Plane} {A : Barrier D p V E}
  {v : V} {e i j k : E} {a b : A.Flag} {c : ℝ} {f : A.Flag → ℝ}

def Agrees (A : Barrier D p V E) (f : A.Flag → ℝ) :=
  ∀ ⦃a b⦄, A.rooms.Go a b 0 → f a = f b

def ConstantOnFaces (A : Barrier D p V E) (f : A.Flag → ℝ) :=
  ∀ ⦃a b c⦄, A.rooms.Go a b c → f a = f b

lemma ConstantOnFaces.agrees (h : A.ConstantOnFaces f) : A.Agrees f :=
  fun _ _ e => h e

lemma Agrees.door (h : A.Agrees f) (m : A.atV v ∈ A.doors)
    (l : A.rooms.base a = A.atV v) (r : A.rooms.base b = A.atV v) : f a = f b :=
  h (Rooms.same_place (l.trans r.symm) (Or.inr (show A.rooms.base a ∈ A.doors from l.symm ▸ m)))

namespace Sides
variable (s : A.Sides)

/-- 沿树绕行。在三叉点，从入边的一岸转向下一支，绕完这支，
再绕过最后一支，就能回到入边的另一岸。 -/
def Around (v : V) (e : E) := ∃ d, A.rooms.Go (s.left v e) (s.right v e) d

lemma around_turn (n : A.atV v ∉ A.marks) (t : A.Turn v i j k)
    (b : s.Around v j) (c : s.Around v k) : s.Around v i := by
  obtain ⟨_,g⟩ := b
  obtain ⟨_,h⟩ := c
  have turn (i j k) (r : A.Turn v i j k) :=
    r.link n (s.L r.one) (s.R r.cycle.one)
  exact ⟨_,((((turn _ _ _ t).add g.rev).add (turn _ _ _ t.cycle)).add h.rev).add
    (turn _ _ _ t.cycle.cycle)⟩

/-- 树的每条边都能从一岸出发，绕到另一岸。若有失败的边，
在失败边形成的森林中取一个叶子。这个点上其余分支都能绕过。 -/
theorem around (doors : ∀ w, A.atV w ∈ A.marks → w ≠ v → A.atV w ∈ A.doors)
    (m : A.N.Touch v e) : s.Around v e := by
  let U := {w | ∃ i, A.N.Touch w i ∧ ¬s.Around w i}
  have hit (w : V) (i : E) (h : A.N.Touch w i) (n : ¬s.Around w i) : A.N.Inside U i := by
    rcases h with rfl|rfl
    · refine ⟨⟨i,.inl rfl,n⟩,i,.inr rfl,?_⟩
      rintro ⟨_,g⟩
      exact n ⟨_,((s.along i).add g.rev).add (s.back i).rev⟩
    refine ⟨⟨i,.inl rfl,?_⟩,i,.inr rfl,n⟩
    rintro ⟨_,g⟩
    exact n ⟨_,((s.back i).rev.add g.rev).add (s.along i)⟩
  by_contra bad
  have active : ∀ w ∈ U, ∃ i, A.N.Touch w i ∧ A.N.Inside U i := by
    rintro w ⟨i,h,n⟩
    exact ⟨i,h,hit w i h n⟩
  obtain ⟨w,⟨i,h,n⟩,ne,u⟩ := A.tree.leaf_away (U := U) ⟨v,e,m,bad⟩ active
  apply n
  by_cases door : A.atV w ∈ A.marks
  · have l := (s.L h).1
    exact ⟨0,Rooms.same_place (l.trans (s.R h).1.symm)
      (Or.inr (show A.rooms.base (s.left w i) ∈ A.doors from l.symm ▸ doors w door ne))⟩
  have branch (j) (t : A.N.Touch w j) (ne : i ≠ j) : s.Around w j := by
    by_contra fail
    exact ne (u _ _ h t (hit _ _ h n) (hit _ _ t fail))
  obtain ⟨a,b,c,t⟩ := A.turn door
  have poss := Net.mem_around.mpr h
  rw [t.edges,mem_insert,mem_insert,mem_singleton] at poss
  rcases poss with rfl|rfl|rfl
  · exact s.around_turn door t (branch _ t.cycle.one t.ij) (branch _ t.cycle.cycle.one t.ik)
  · exact s.around_turn door t.cycle (branch _ t.cycle.cycle.one t.jk) (branch _ t.one t.ij.symm)
  exact s.around_turn door t.cycle.cycle (branch _ t.one t.ik.symm) (branch _ t.cycle.one t.jk.symm)

lemma no_jump (h : A.ConstantOnFaces f) (all : A.marks ⊆ A.doors)
    (m : A.N.Touch v e) : f (s.left v e) = f (s.right v e) := by
  obtain ⟨_,walk⟩ := s.around (fun _ a _ => all a) m
  exact h walk

end Sides
end Poly.Barrier
end GP
end

/-! With all marked sectors joined, the paid tree cannot disconnect the
space of flags. The contour walk suffices, without a classification of
the complementary components. -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
  {D : Poly I} {p : I → Plane} {A : Barrier D p V E}
  {a b : A.Flag} {f : A.Flag → ℝ} {v : V} {e i j k : E}

lemma side_choice (_m : A.middle e (A.rooms.base a)) :
    ∃ u, A.Bank e u ∧ A.sides e u a.1 := by
  have h : A.rooms.base a ∈ A.cuts.room a.1 := A.rooms.tag a
  obtain ⟨x,g⟩ := h.2
  have z := (A.support (A.place.disk.conn.start p (A.src e) (A.dst e))).core g
  rcases z.lt_or_gt with l|l
  · exact ⟨_,.inr rfl,_,(A.cuts.core_main g).1,by
      rw [crossAt,det_neg_left];exact neg_pos.mpr l⟩
  exact ⟨_,.inl rfl,_,(A.cuts.core_main g).1,l⟩

namespace ConstantOnFaces
variable (h : A.ConstantOnFaces f) (all : A.marks ⊆ A.doors)
include h all

lemma node (l : A.rooms.base a = A.atV v) (r : A.rooms.base b = A.atV v) :
    f a = f b := by
  by_cases m : A.atV v ∈ A.marks
  · exact h.agrees.door (all m) l r
  obtain ⟨s⟩ := A.sides_exist
  obtain ⟨i,j,k,t⟩ := A.turn m
  have xy (i j k) (n : A.Turn v i j k) : f (s.left v i) = f (s.left v j) :=
    (h (n.link m (s.L n.one) (s.R n.cycle.one))).trans (s.no_jump h all n.cycle.one).symm
  have same (q : A.Flag) (e : A.rooms.base q = A.atV v) : f q = f (s.left v i) := by
    have g : A.rooms.base q ∈ A.cuts.room q.1 := A.rooms.tag q
    obtain ⟨y,u⟩ := g.2
    have jmp (i j k) (n : A.Turn v i j k)
        (w : y ∈ D.wedge p (A.atV v) (A.ray v i) (-A.ray v j)) :
        f q = f (s.left v i) :=
      h ((n.sector m).join (fun c => m (A.cover _ c)) e (s.L n.one).1
        ⟨_,(A.cuts.core_main u).1,w⟩ (n.face_left (s.L n.one)))
    rcases t.three u with x|x|x
    · exact jmp _ _ _ t x
    · exact (jmp _ _ _ t.cycle x).trans (xy _ _ _ t).symm
    exact (jmp _ _ _ t.cycle.cycle x).trans (xy _ _ _ t.cycle.cycle)
  exact (same _ l).trans (same _ r).symm

omit all in
lemma to_node (m : A.middle e (A.rooms.base a)) :
    ∃ q, A.rooms.base q = A.src e ∧ f a = f q := by
  obtain ⟨_,u,g⟩ := side_choice m
  obtain ⟨q,l,_,w⟩ := u.follow m g (A.place.disk.conn.start _ _ _)
  exact ⟨_,l,h w⟩

lemma fibre (eq : A.rooms.base a = A.rooms.base b) : f a = f b := by
  by_cases m : A.rooms.base a ∈ A.wall
  · obtain ⟨e,w⟩ := Set.mem_iUnion.mp m
    rcases A.place.cases w with k|k|k
    · exact h.node all k (eq.symm.trans k)
    · exact h.node all k (eq.symm.trans k)
    obtain ⟨q,l,g⟩ := h.to_node k
    obtain ⟨r,n,u⟩ := h.to_node (a := b) (e := e) (by rw [← eq];exact k)
    exact g.trans ((h.node all l n).trans u.symm)
  exact h (Rooms.same_place eq (.inl m))

omit all in
lemma closed_image (P : ℝ → Prop) :
    IsClosed (A.rooms.base '' {q | P (f q)}) := by
  have g : IsClosed {q | P (f q)} := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro q m
    filter_upwards [A.rooms.sheet_closed.shares_nearby q] with r e
    have z := h (Sheet.Route.single A.rooms.point e).pass
    exact fun a => m (show P (f q) from z.symm ▸ (show P (f r) from a))
  exact (g.isCompact.image A.rooms.base_cont).isClosed

theorem equal (a b : A.Flag) : f a = f b := by
  by_contra bad
  let S := {q | f q = f a}
  let T := {q | f q ≠ f a}
  have cov : D.interval p (A.rooms.base a) (A.rooms.base b) ⊆
      A.rooms.base '' S ∪ A.rooms.base '' T := by
    intro x _
    obtain ⟨q,rfl⟩ := A.rooms.onto x
    by_cases e : f q = f a
    · exact .inl ⟨_,e,rfl⟩
    exact .inr ⟨_,e,rfl⟩
  obtain ⟨_,_,⟨x,m,t⟩,⟨y,n,l⟩⟩ := A.place.meet_closed (h.closed_image (· = f a))
    (h.closed_image (· ≠ f a)) cov ⟨_,rfl,rfl⟩
    ⟨_,A.place.disk.conn.finish _ _ _,b,Ne.symm bad,rfl⟩
  exact n ((h.fibre all (l.trans t.symm)).trans m)

end ConstantOnFaces

theorem reachable (all : A.marks ⊆ A.doors) (a b : A.Flag) : ∃ c, A.rooms.Go a b c := by
  let P := fun b => ∃ c, A.rooms.Go a b c
  let f := fun b => if P b then (1:ℝ) else 0
  have h : A.ConstantOnFaces f := by
    intro x y c k
    have t : P x ↔ P y := ⟨fun ⟨_,q⟩ => ⟨_,q.add k⟩,fun ⟨_,q⟩ => ⟨_,q.add k.rev⟩⟩
    simp only [f,t]
  have e := h.equal all a b
  by_contra bad
  have p : P a := ⟨_,Sheet.Pass.id _ _ _⟩
  simp [f,p,show ¬P b from bad] at e

/-- A visible, entirely unpaid segment crosses every nontrivial partition
of the marks, provided all sectors over the marks are doors. -/
theorem bridge (all : A.marks ⊆ A.doors) (U : Set D.X)
    (m : (A.marks ∩ U).Nonempty) (n : (A.marks \ U).Nonempty) :
    ∃ x ∈ A.marks ∩ U, ∃ y ∈ A.marks \ U, A.Vacant x y := by
  obtain ⟨x,l,g⟩ := m
  obtain ⟨y,r,u⟩ := n
  obtain ⟨a,rfl⟩ := A.rooms.onto x
  obtain ⟨b,rfl⟩ := A.rooms.onto y
  obtain ⟨c,k⟩ := reachable all a b
  let f := fun q : A.Flag => if A.rooms.base q ∈ U then (0:ℝ) else c+1
  by_contra bad
  have t : f b ≤ f a+c := by
    apply A.estimate f _ l r k
    intro x y t j
    have pos := j.taut.pass.nn
    have pc := k.nn
    unfold f
    split
    · split <;> linarith
    next out =>
      split
      next inside => exact (bad ⟨_,⟨j.start,inside⟩,_,⟨j.finish,out⟩,j.vacant⟩).elim
      linarith
  simp only [f,ite_eq_left g,ite_eq_right u] at t
  linarith

end GP.Poly.Barrier
end

/-! Copy each paid edge isometrically. At every junction the copy is
forced, and at a leaf the unique incident edge selects the copy. -/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical
variable {I K V E : Type} [Fintype I] [Fintype K] [Fintype V] [Fintype E]
    {D : Poly I} {p : I → Plane} {H : Poly K} {q : K → Plane}
    {a : D.V} {z : D.X} {A : Barrier D p V E}

namespace Barrier
variable (A)

theorem copy_tree (s : SeamMap D p H q) (free : ∀ x ∈ A.wall, x ∉ A.marks → s.Single x) :
    ∃ y : V → H.X, (∀ v, s.down (y v) = A.atV v) ∧
      ∀ e, H.intrinsic q (y (A.N.src e)) (y (A.N.dst e)) = A.length e := by
  choose l r u w len using fun e => s.copy (A.src e) (A.dst e)
    (fun x h => free x (Set.mem_iUnion.mpr ⟨e,h.1⟩) (A.open_edge e _ h).1)
  choose edge touch using A.incidence
  let y (v : V) := if A.N.src (edge v) = v then l (edge v) else r (edge v)
  have m (v) : s.down (y v) = A.atV v := by
    unfold y
    split
    · next h => exact (u _).trans (congrArg A.atV h)
    next h => exact (w _).trans (congrArg A.atV ((touch _).resolve_left h))
  refine ⟨y,m,fun e => ?_⟩
  have left : y (A.N.src e) = l e := by
    by_cases t : A.src e ∈ A.marks
    · have same := A.single t (touch _) (.inl (rfl : A.N.src e = _))
      simp [y,same]
    exact free _ (A.vertex _) t _ _ (m _) (u _)
  have right : y (A.N.dst e) = r e := by
    by_cases t : A.dst e ∈ A.marks
    · have same := A.single t (touch _) (.inr (rfl : A.N.dst e = _))
      simp [y,same,A.tree.no_loop e]
    exact free _ (A.vertex _) t _ _ (m _) (w _)
  rw [left,right]
  exact len e

variable {A}

lemma Vacant.clear {x y : D.X} (h : A.Vacant x y) : D.Clear p x y :=
  fun _ m co => (h.2 _ m).1 (A.cover _ co)

lemma Vacant.protect {x y : D.X} (h : A.Vacant x y) (mx : x ∈ A.marks) (my : y ∈ A.marks)
    (s : SeamMap D p H q) (out : ∀ w, w ∉ D.interval p x y → s.Single w) :
    ∀ u ∈ A.wall, u ∉ A.marks → s.Single u := by
  intro u k t
  apply out
  intro m
  rcases A.place.cases m with rfl|rfl|o
  · exact t mx
  · exact t my
  exact (h.2 u o).2 k

lemma Vacant.untouched {x y : D.X} (h : A.Vacant x y) (s : SeamMap D p H q)
    (out : ∀ w, w ∉ D.interval p x y → s.Single w)
    (u : D.X) (mu : u ∈ A.marks) (nx : u ≠ x) (ny : u ≠ y) : s.Single u :=
  out u (fun m => (h.2 u (A.place.strict m nx ny)).1 mu)

end Barrier
end GP.Poly
end

/-! All copies of the marks form a finite set. Passing to the new
region strictly reduces the number of marks outside the vertex set. -/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical
variable {I K V W E : Type} [Fintype I] [Fintype K] [Fintype V] [Fintype W] [Fintype E]
    {D : Poly I} {p : I → Plane} {H : Poly K} {q : K → Plane}
    {a : D.V} {z : D.X} {A : Barrier D p W E} {f : V → D.X}

def extras (D : Poly I) (f : V → D.X) := (univ.image f).filter (fun x => ¬Corner x.val)

lemma mem_extras {x : D.X} : x ∈ D.extras f ↔ x ∈ Set.range f ∧ ¬Corner x.val := by
  simp [extras,Set.mem_range]

lemma Barrier.find_cut (A : Barrier D p W E) (all : A.marks ⊆ A.doors)
    (mark : A.marks = Set.range f) (more : (D.extras f).Nonempty) :
    ∃ (a : D.V) (z : D.X), z ∈ D.extras f ∧ A.Vacant (D.mark a) z := by
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < D.V.card from lt_of_lt_of_le (by decide) A.place.many)
  have u : (A.marks ∩ D.vertices).Nonempty := ⟨D.mark ⟨i,h⟩,A.cover _ ⟨_,rfl⟩,i,rfl⟩
  obtain ⟨z,hz⟩ := more
  obtain ⟨m,k⟩ := mem_extras.mp hz
  obtain ⟨x,⟨_,cx⟩,y,⟨my,ny⟩,e⟩ := A.bridge all D.vertices u ⟨z,mark.symm ▸ m,k⟩
  obtain ⟨a,rfl⟩ := At.corner A.place.disk cx
  exact ⟨_,_,mem_extras.mpr ⟨mark ▸ my,ny⟩,e⟩

namespace ClearCut
variable (s : ClearCut D p a z H q) (h : A.Vacant (D.mark a) z)
    (mark : A.marks = Set.range f) (mz : z ∈ D.extras f)
include s h mark

omit [Fintype V] in
lemma unique_extra {x : H.X} (u : s.down x ∈ Set.range f) (n : ¬Corner x.val) :
    s.toSeamMap.Single (s.down x) := by
  have k := (s.labels x).not.mp n
  apply h.untouched s.toSeamMap s.outside _ (mark.symm ▸ u)
  · intro e
    exact k (.inr ⟨a.val,congrArg Subtype.val e⟩)
  exact fun e => k (.inl e)

include mz

lemma sites : ∃ B : Finset H.X, (∀ i : H.V, H.mark i ∈ B) ∧
    (∀ x, x ∈ B ↔ s.down x ∈ Set.range f) ∧
    (H.extras (Subtype.val : B → H.X)).card < (D.extras f).card := by
  choose u mu using fun i => s.onto (f i)
  let B := (univ.image H.mark) ∪ (univ.image u)
  have corner (x : H.X) (e : Corner x.val) : x ∈ B := by
    obtain ⟨i,rfl⟩ := At.corner s.new.disk e
    exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have cover (x : H.X) : x ∈ B ↔ s.down x ∈ Set.range f := by
    constructor
    · intro k
      rcases mem_union.mp k with l|r
      · obtain ⟨i,_,rfl⟩ := mem_image.mp l
        rcases (s.labels (H.mark i)).mp ⟨i.val,rfl⟩ with e|e
        · rw [e];exact (mem_extras.mp mz).1
        exact mark ▸ A.cover _ e
      obtain ⟨i,_,rfl⟩ := mem_image.mp r
      exact ⟨_,(mu i).symm⟩
    intro e
    by_cases n : Corner x.val
    · exact corner _ n
    have one := s.unique_extra h mark e n
    obtain ⟨i,r⟩ := e
    have same : x = u i := one _ _ rfl ((mu i).trans r)
    exact mem_union_right _ (mem_image.mpr ⟨_,mem_univ i,same.symm⟩)
  refine ⟨B,fun _ => corner _ ⟨_,rfl⟩,cover,?_⟩
  let T := H.extras (Subtype.val : B → H.X)
  have extra {x} (l : x ∈ T) : s.down x ∈ Set.range f ∧ ¬Corner x.val := by
    obtain ⟨⟨⟨i,t⟩,rfl⟩,n⟩ := mem_extras.mp l
    exact ⟨(cover _).mp t,n⟩
  have inj : Set.InjOn s.down T := by
    intro x l y _ eq
    obtain ⟨e,n⟩ := extra l
    exact s.unique_extra h mark e n _ _ rfl eq.symm
  rw [← card_image_of_injOn inj]
  apply card_lt_card
  constructor
  · intro x hx
    obtain ⟨y,my,rfl⟩ := mem_image.mp hx
    obtain ⟨e,n⟩ := extra my
    exact mem_extras.mpr ⟨e,fun k => n ((s.labels _).mpr (.inr k))⟩
  intro sub
  obtain ⟨y,my,r⟩ := mem_image.mp (sub mz)
  exact (extra my).2 ((s.labels _).mpr (.inl r))

end ClearCut
end GP.Poly
end
