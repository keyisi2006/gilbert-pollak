module

public import GP.Rooms

/-!
# 避开付费树的直段

在没有中间标记的最短路上，三叉点处的 120° 扇形排除转折。
若路线在开段接触付费边，最后一个接触位置会迫使路线继续沿付费边走。
-/

@[expose] public section

/-! A straight, embedded paid tree and its local faces. -/

noncomputable section
namespace GP.Poly
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    {D : Poly I} {p : I → Plane}

structure Barrier (D : Poly I) (p : I → Plane) (V E : Type) [Fintype V] [Fintype E] where
  place : D.Placed p
  marks : Set D.X
  finite : marks.Finite
  cover : ∀ x : D.X, Corner x.val → x ∈ marks
  doors : Set D.X
  marked : doors ⊆ marks
  N : Net V E
  tree : N.IsTree
  size : 3 ≤ Fintype.card V
  atV : V → D.X
  inj : Function.Injective atV
  line : ∀ e, D.Direct p (atV (N.src e)) (atV (N.dst e))
  open_edge : ∀ e x, D.OpenSeg p (atV (N.src e)) (atV (N.dst e)) x →
    x ∉ marks ∧ x ∉ Set.range atV
  uncrossed : ∀ e i x, D.OpenSeg p (atV (N.src e)) (atV (N.dst e)) x →
    D.OpenSeg p (atV (N.src i)) (atV (N.dst i)) x → e = i
  leaf : ∀ v, atV v ∈ marks → N.deg v = 1
  branch : ∀ v, atV v ∉ marks → 3 ≤ N.deg v
  angle : ∀ v, atV v ∉ marks → ∀ e j, N.Touch v e → N.Touch v j → e ≠ j →
    inner ℝ (heading (D.proj p (atV (N.other v e))-D.proj p (atV v)))
      (heading (D.proj p (atV (N.other v j))-D.proj p (atV v))) ≤ -(1/2)

namespace Barrier

variable (A : Barrier D p V E) {x y z : D.X} {v w : V} {e j : E}
abbrev src (e : E) := A.atV (A.N.src e)
abbrev dst (e : E) := A.atV (A.N.dst e)
abbrev draw (v : V) := D.proj p (A.atV v)
abbrev axis (e : E) := A.draw (A.N.dst e) - A.draw (A.N.src e)
abbrev ray (v : V) (e : E) := heading (A.draw (A.N.other v e) - A.draw v)
abbrev edge (e : E) := D.interval p (A.src e) (A.dst e)
abbrev middle (e : E) := D.OpenSeg p (A.src e) (A.dst e)
abbrev wall := ⋃ e, A.edge e
abbrev away : Set D.X := A.wallᶜ ∪ A.doors
abbrev length (e : E) := D.intrinsic p (A.src e) (A.dst e)
abbrev cost := ∑ e, A.length e

lemma pos (e : E) : 0 < A.length e :=
  A.place.positive_dist (A.inj.ne (A.tree.no_loop e))

lemma nonzero (e : E) : A.axis e ≠ 0 :=
  norm_pos_iff.mp ((A.pos e).trans_eq (show A.length e = ‖A.axis e‖ from A.line e))

lemma wall_closed : IsClosed A.wall :=
  isClosed_iUnion_of_finite (fun e => (A.place.disk.conn.compact_interval p (A.src e) (A.dst e)).isClosed)

lemma wall_at (m : A.N.Touch v e) : A.atV v ∈ A.edge e := by
  rcases m with rfl|rfl
  · exact A.place.disk.conn.start _ _ _
  exact A.place.disk.conn.finish _ _ _

lemma touch (m : A.atV v ∈ A.edge e) : A.N.Touch v e := by
  rcases A.place.cases m with a|a|a
  · exact Or.inl (A.inj a.symm)
  · exact Or.inr (A.inj a.symm)
  exact ((A.open_edge _ _ a).2 ⟨v,rfl⟩).elim

lemma incidence (v : V) : ∃ e, A.N.Touch v e := by
  have a : 0 < A.N.deg v := by
    by_cases m : A.atV v ∈ A.marks
    · rw [A.leaf v m];decide
    exact lt_of_lt_of_le (by decide) (A.branch v m)
  rw [← Net.around_count A.tree.no_loop] at a
  obtain ⟨e,m⟩ := card_pos.mp a
  exact ⟨_,Net.mem_around.mp m⟩

lemma vertex (v : V) : A.atV v ∈ A.wall := by
  obtain ⟨_,m⟩ := A.incidence v
  exact Set.mem_iUnion.mpr ⟨_,A.wall_at m⟩

lemma single (m : A.atV v ∈ A.marks) (l : A.N.Touch v e) (r : A.N.Touch v j) :
    e = j := by
  have h := (Net.around_count A.tree.no_loop v).trans (A.leaf _ m)
  obtain ⟨a,g⟩ := card_eq_one.mp h
  have t := Net.mem_around.mpr l
  have b := Net.mem_around.mpr r
  rw [g,mem_singleton] at t b
  exact t.trans b.symm

lemma no_pair (e : E) : ¬(A.src e ∈ A.marks ∧ A.dst e ∈ A.marks) := by
  rintro ⟨l,r⟩
  let S : Set V := {A.N.src e,A.N.dst e}
  have h (i : E) : A.N.src i ∈ S ↔ A.N.dst i ∈ S := by
    by_cases eq : i = e
    · subst i; simp [S]
    constructor
    · rintro (m|m)
      · exact (eq (A.single l (.inl m) (.inl rfl))).elim
      exact (eq (A.single r (.inl m) (.inr rfl))).elim
    rintro (m|m)
    · exact (eq (A.single l (.inr m) (.inl rfl))).elim
    exact (eq (A.single r (.inr m) (.inr rfl))).elim
  have all := Net.connected_iff.mp A.tree.conn S h (A.N.src e) (Or.inl rfl)
  have sm : (univ : Finset V) ⊆ {A.N.src e,A.N.dst e} := by
    intro v _
    simpa only [S,Set.mem_insert_iff,Set.mem_singleton_iff,mem_insert,mem_singleton] using all v
  have h2 := (card_le_card sm).trans card_le_two
  rw [card_univ] at h2
  exact (not_lt_of_ge h2) A.size

lemma status (m : A.N.Touch v e) :
    D.Direct p (A.atV v) (A.atV (A.N.other v e)) ∧
      0 < D.intrinsic p (A.atV v) (A.atV (A.N.other v e)) ∧
      A.edge e = D.interval p (A.atV v) (A.atV (A.N.other v e)) := by
  rcases Net.other_edge m with ⟨l,r⟩|⟨l,r⟩
  · rw [← r,← l]
    exact ⟨A.line _,A.pos _,rfl⟩
  rw [← l,← r]
  have g := A.place.disk.conn
  exact ⟨(A.line _).rev g,(A.pos _).trans_eq ((g.laws _).symm _ _),
    Set.ext (fun _ => ⟨fun h => g.reverse_interval h,fun h => g.reverse_interval h⟩)⟩

lemma unit (m : A.N.Touch v e) : ‖A.ray v e‖ = 1 := by
  obtain ⟨h,t,_⟩ := A.status m
  exact heading_norm (norm_pos_iff.mp (t.trans_eq h))

lemma junction (n : A.atV v ∉ A.marks) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A.N.around v = {i,j,k} ∧
    A.ray v i + A.ray v j + A.ray v k = 0 ∧ inner ℝ (A.ray v i) (A.ray v j) = -(1/2) ∧
    inner ℝ (A.ray v i) (A.ray v k) = -(1/2) ∧
    inner ℝ (A.ray v j) (A.ray v k) = -(1/2) := by
  have count := Net.around_count A.tree.no_loop v
  have eq : (A.N.around v).card = 3 := by
    apply le_antisymm _ (count.symm ▸ A.branch v n)
    by_contra! many
    obtain ⟨i,hi,j,hj,k,hk,m,hm,ij,ik,im,jk,jm,km⟩ := three_lt_card.mp many
    rw [Net.mem_around] at hi hj hk hm
    exact no_four_directions (A.unit hi) (A.unit hj) (A.unit hk)
      (A.angle v n _ _ hi hj ij) (A.angle v n _ _ hi hk ik) (A.angle v n _ _ hj hk jk)
      (A.angle v n _ _ hi hm im) (A.angle v n _ _ hj hm jm) (A.angle v n _ _ hk hm km)
  obtain ⟨i,j,k,ij,ik,jk,set⟩ := card_eq_three.mp eq
  have hi : A.N.Touch v i := Net.mem_around.mp (by simp [set])
  have hj : A.N.Touch v j := Net.mem_around.mp (by simp [set])
  have hk : A.N.Touch v k := Net.mem_around.mp (by simp [set])
  exact ⟨i,j,k,ij,ik,jk,set,three_directions (A.unit hi) (A.unit hj) (A.unit hk)
    (A.angle v n _ _ hi hj ij) (A.angle v n _ _ hi hk ik) (A.angle v n _ _ hj hk jk)⟩

/-- Put the three outgoing rays in positive cyclic order. -/
lemma triple (n : A.atV v ∉ A.marks) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A.N.around v = {i,j,k} ∧
    A.ray v i + A.ray v j + A.ray v k = 0 ∧ 0 < det (A.ray v i) (A.ray v j) := by
  obtain ⟨i,j,k,ij,ik,jk,set,s,u,_⟩ := A.junction n
  have hi : A.N.Touch v i := Net.mem_around.mp (by simp [set])
  have hj : A.N.Touch v j := Net.mem_around.mp (by simp [set])
  have d := (independent_oblique (A.unit hi) (A.unit hj) (.inr u)).nonzero_det
  rcases d.lt_or_gt with a|a
  · exact ⟨j,i,k,ij.symm,jk,ik,by rw [set,insert_comm],by rw [add_comm (A.ray v j)];exact s,
      by rw [det_swap];exact neg_pos.mpr a⟩
  exact ⟨i,j,k,ij,ik,jk,set,s,a⟩

lemma collinear (h : x ∈ A.edge e) :
    area2 (D.proj p (A.src e)) (D.proj p (A.dst e)) (D.proj p x) = 0 := by
  rw [area2,(A.line e).station A.place.disk.conn h (A.pos e),
    heading,det_smul_right,det_smul_right,det_self,mul_zero,mul_zero]

def cuts : Cuts D p E where
  place := A.place
  start e := D.proj p (A.src e)
  last e := D.proj p (A.dst e)
  diff e := fun h => A.nonzero e (sub_eq_zero.mpr h.symm)
  free := A.away
  safe x h := .inl (by
    intro m
    obtain ⟨e,j⟩ := Set.mem_iUnion.mp m
    exact h e (A.collinear j))

abbrev rooms := A.cuts.atlas
abbrev Flag := A.rooms.Flag
abbrev stops := A.rooms.base ⁻¹' A.marks

lemma support (h : x ∈ A.edge e) : A.cuts.Line x (A.axis e) := by
  refine ⟨e,1,one_ne_zero,fun y => ?_⟩
  change det _ _ = 1 * area2 (D.proj p (A.src e)) (D.proj p (A.dst e)) (D.proj p y)
  rw [one_mul,← sub_zero (area2 _ _ _),← A.collinear h,area_diff]

lemma ray_line (m : A.N.Touch v e) : A.cuts.Line (A.atV v) (A.ray v e) := by
  have a := A.support (A.wall_at m)
  rcases Net.other_edge m with ⟨l,r⟩|⟨l,r⟩
  · unfold ray
    rw [← r,← l]
    rw [← l] at a
    exact a.scale (inv_ne_zero (norm_ne_zero_iff.mpr (A.nonzero e)))
  unfold ray
  rw [← l,← r,← neg_sub (A.draw (A.N.dst e))]
  rw [← r] at a
  exact a.neg.scale (inv_ne_zero (norm_ne_zero_iff.mpr (neg_ne_zero.mpr (A.nonzero e))))

lemma near_incident (x : D.X) : ∀ᶠ y in 𝓝 x, ∀ e, y ∈ A.edge e → x ∈ A.edge e := by
  apply Filter.eventually_all.mpr
  intro e
  by_cases k : x ∈ A.edge e
  · exact .of_forall (fun _ _ => k)
  filter_upwards [(A.place.disk.conn.compact_interval p _ _).isClosed.compl_mem_nhds k] with w m h
  exact (m h).elim

end Barrier
end GP.Poly
end

/-! The two half planes at an edge and the three sectors at a junction. -/

noncomputable section
namespace GP.Poly
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    {D : Poly I} {p : I → Plane} {x y z : D.X}

lemma Direct.ray_near (h : D.Direct p x y) (s : D.Placed p)
    (g : ¬ Corner x.val) (pos : 0 < D.intrinsic p x y) :
    ∀ᶠ w in 𝓝 x, ∀ r : ℝ, 0 ≤ r →
      D.proj p w - D.proj p x = r • heading (D.proj p y - D.proj p x) →
      w ∈ D.interval p x y := by
  have k := s.disk.conn
  have l := k.laws p
  have sm : ∀ᶠ w in 𝓝 x, D.intrinsic p x w < D.intrinsic p x y :=
    ((k.continuous_left p x).tendsto x).eventually_lt_const ((l.refl _).trans_lt pos)
  filter_upwards [sm,local_fix p x] with w ew ht t nn eq
  rcases eq_or_ne x w with e|n
  · rw [← e]; exact k.start _ _ _
  have d := s.positive_dist n
  have f := Hop.clear s (ht.1.hop x.property w.property)
  have pt : 0 < t := by
    rcases nn.eq_or_lt with e|e
    · rw [← e,zero_smul] at eq
      have a := f.direct s
      exact (d.ne (a.trans (norm_eq_zero.mpr eq)).symm).elim
    exact e
  apply s.along f h g d ew.le
  have ny : D.proj p y - D.proj p x ≠ 0 := norm_pos_iff.mp (pos.trans_eq h)
  rw [eq,heading_smul pt]
  conv_lhs => rw [heading,heading_norm ny,inv_one,one_smul]

lemma Direct.reverse_aim (h : D.Direct p x y) (s : D.Placed p)
    (m : D.OpenSeg p x y z) :
    heading (D.proj p x - D.proj p z) = -heading (D.proj p y - D.proj p x) := by
  rw [← neg_sub (D.proj p z),heading_neg,h.aim s m.1 m.2.1]

lemma Direct.forward_aim (h : D.Direct p x y) (s : D.Placed p)
    (m : D.OpenSeg p x y z) :
    heading (D.proj p y - D.proj p z) = heading (D.proj p y - D.proj p x) := by
  rw [(h.rev s.disk.conn).reverse_aim s (m.reverse s.disk.conn),← neg_sub (D.proj p y),
    heading_neg,neg_neg]

namespace Barrier
variable (A : Barrier D p V E) {v : V} {e i j k : E}

lemma only_edge (h : A.middle e x) (m : x ∈ A.edge i) : e = i := by
  rcases A.place.cases m with eq|eq|w
  · exact ((A.open_edge _ _ h).2 ⟨_,eq.symm⟩).elim
  · exact ((A.open_edge _ _ h).2 ⟨_,eq.symm⟩).elim
  exact A.uncrossed _ _ _ h w

lemma locally_only (h : A.middle e x) : ∀ᶠ y in 𝓝 x, y ∈ A.wall → y ∈ A.edge e := by
  filter_upwards [A.near_incident x] with y f m
  obtain ⟨j,k⟩ := Set.mem_iUnion.mp m
  exact (A.only_edge h (f j k)).symm ▸ k

lemma along_edge (m : x ∈ A.edge e) (n : y ∈ A.edge e) : D.crossAt p x (A.axis e) y = 0 := by
  have f := area_diff (D.proj p (A.src e)) (D.proj p (A.dst e)) (D.proj p y) (D.proj p x)
  rw [A.collinear m,A.collinear n,sub_self] at f
  exact f.symm

lemma near_edge (h : A.middle e x) :
    ∀ᶠ y in 𝓝 x, D.crossAt p x (A.axis e) y = 0 → y ∈ A.edge e := by
  have g := A.place.disk.conn
  have n : ¬ Corner x.val := fun a => (A.open_edge e _ h).1 (A.cover _ a)
  have l := (A.line e).parts g h.1
  have r := (l.1.rev g).ray_near A.place n (h.2.1.trans_eq ((g.laws p).symm _ _))
  have s := l.2.1.ray_near A.place n h.2.2
  rw [(A.line e).reverse_aim A.place h] at r
  rw [(A.line e).forward_aim A.place h] at s
  filter_upwards [r,s] with y a b q
  obtain ⟨t,eq⟩ := det_zero_span (A.nonzero _) q
  have p0 := norm_pos_iff.mpr (A.nonzero e)
  have mul : ∀ z : ℝ, (z * ‖A.axis e‖) • heading (A.axis e) = z • A.axis e := by
    intro z
    rw [heading,← mul_smul,mul_assoc,mul_inv_cancel₀ p0.ne',mul_one]
  rcases le_total 0 t with ht|ht
  · exact (g.last h.1 (b _ (mul_nonneg ht p0.le) (eq.trans (mul t).symm))).1
  apply (A.line e).subset A.place h.1 (g.start _ _ _)
  apply a (-(t * ‖A.axis e‖)) (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg ht p0.le))
  rw [neg_smul,smul_neg,neg_neg]
  exact eq.trans (mul t).symm

lemma half (h : A.middle e x) {u : Plane} (m : u = A.axis e ∨ u = -A.axis e) :
    A.cuts.Sector x u u := by
  have a := A.support h.1
  have k : A.cuts.Line x u := m.elim (fun w => w.symm ▸ a) (fun w => w.symm ▸ a.neg)
  have eq (y) : D.crossAt p x u y = 0 ↔ D.crossAt p x (A.axis e) y = 0 := by
    rcases m with rfl|rfl
    · rfl
    simp only [crossAt,det_neg_left,neg_eq_zero]
  refine ⟨k,k,?_,?_⟩
  · filter_upwards [A.locally_only h] with y step j
    exact .inl (fun w => j.1.ne' ((eq _).mpr (A.along_edge h.1 (step w))))
  filter_upwards [A.near_edge h,A.finite.isClosed.compl_mem_nhds (A.open_edge _ _ h).1]
    with y g t f r
  have nz : D.crossAt p x u y ≠ 0 := fun n =>
    r.elim (fun e => e (Set.mem_iUnion.mpr ⟨_,g ((eq _).mp n)⟩)) (fun b => t (A.marked b))
  exact ⟨lt_of_le_of_ne f.1 nz.symm,lt_of_le_of_ne f.2 nz.symm⟩

structure Turn (v : V) (i j k : E) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  edges : A.N.around v = {i,j,k}
  balance : A.ray v i + A.ray v j + A.ray v k = 0
  det_pos : 0 < det (A.ray v i) (A.ray v j)

lemma turn (h : A.atV v ∉ A.marks) : ∃ i j k, A.Turn v i j k := by
  obtain ⟨i,j,k,a,b,c,d,e,f⟩ := A.triple h
  exact ⟨_,_,_,a,b,c,d,e,f⟩

namespace Turn
variable {A} (t : A.Turn v i j k)
include t

lemma one : A.N.Touch v i := Net.mem_around.mp (by simp [t.edges])

lemma cycle : A.Turn v j k i := by
  have e := congrArg (det (A.ray v j)) t.balance
  rw [det_add_right,det_add_right,det_self,det_zero_right,det_swap (A.ray v j) (A.ray v i)] at e
  exact ⟨t.jk,t.ij.symm,t.ik.symm,by rw [t.edges];ext; simp; tauto,
    by rw [add_comm,← add_assoc]; exact t.balance,by linarith only [e,t.det_pos]⟩

lemma wall_ray (m : y ∈ A.edge i) : D.proj p y - A.draw v =
    D.intrinsic p (A.atV v) y • A.ray v i := by
  obtain ⟨g,r,e⟩ := A.status t.one
  rw [e] at m
  exact g.station A.place.disk.conn m r

lemma local_ray (nv : A.atV v ∉ A.marks) : ∀ᶠ y in 𝓝 (A.atV v), ∀ a : ℝ, 0 ≤ a →
    D.proj p y - A.draw v = a • A.ray v i → y ∈ A.edge i := by
  obtain ⟨g,r,e⟩ := A.status t.one
  rw [e]
  exact g.ray_near A.place (fun h => nv (A.cover _ h)) r

lemma sector (nv : A.atV v ∉ A.marks) :
    A.cuts.Sector (A.atV v) (A.ray v i) (-A.ray v j) := by
  have h := t.det_pos
  have l := t.cycle.cycle.det_pos
  refine ⟨A.ray_line t.one,(A.ray_line t.cycle.one).neg,?_,?_⟩
  · filter_upwards [A.near_incident (A.atV v)] with y hy w
    apply Or.inl
    intro hit
    obtain ⟨e,m⟩ := Set.mem_iUnion.mp hit
    have a := Net.mem_around.mpr (A.touch (hy _ m))
    rw [t.edges,mem_insert,mem_insert,mem_singleton] at a
    obtain ⟨b,d⟩ := w
    unfold crossAt at b d
    rcases a with rfl|rfl|rfl
    · rw [t.wall_ray m,det_smul_right,det_self,mul_zero] at b
      exact lt_irrefl _ b
    · rw [det_neg_left,t.cycle.wall_ray m,det_smul_right,det_self,mul_zero,neg_zero] at d
      exact lt_irrefl _ d
    rw [t.cycle.cycle.wall_ray m,det_smul_right,det_swap] at b
    exact b.not_ge (mul_nonpos_of_nonneg_of_nonpos ((A.place.disk.conn.laws _).nn _ _)
      (neg_nonpos.mpr l.le))
  filter_upwards [t.local_ray nv,t.cycle.local_ray nv,A.finite.isClosed.compl_mem_nhds nv]
    with y l r n w f
  have a : y ∉ A.wall := f.elim id (fun e => (n (A.marked e)).elim)
  obtain ⟨b,d⟩ := w
  unfold crossAt at b d
  rw [det_neg_left] at d
  constructor
  · apply lt_of_le_of_ne b
    intro z
    obtain ⟨s,g⟩ := det_zero_span (norm_ne_zero_iff.mp (show ‖A.ray v i‖ ≠ 0 from
      (A.unit t.one).trans_ne one_ne_zero)) z.symm
    rw [g,det_smul_right,det_swap,mul_neg,neg_neg] at d
    exact a (Set.mem_iUnion.mpr ⟨i,l s (nonneg_of_mul_nonneg_left d h) g⟩)
  rw [crossAt,det_neg_left]
  apply lt_of_le_of_ne d
  intro z
  obtain ⟨s,g⟩ := det_zero_span (norm_ne_zero_iff.mp (show ‖A.ray v j‖ ≠ 0 from
    (A.unit t.cycle.one).trans_ne one_ne_zero)) (neg_eq_zero.mp z.symm)
  rw [g,det_smul_right] at b
  exact a (Set.mem_iUnion.mpr ⟨j,r s (nonneg_of_mul_nonneg_left b h) g⟩)

end Turn
end Barrier
end GP.Poly
end

/-! A straight face geodesic cannot pass through a branch point.
At a contact with an open edge it can only continue along that edge. -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
  {D : Poly I} {p : I → Plane} {A : Barrier D p V E} {v : V} {e i j k : E} {x y z : D.X}

lemma Turn.three (t : A.Turn v i j k) {f : A.cuts.Idx} (g : y ∈ A.cuts.core f) :
    y ∈ D.wedge p (A.atV v) (A.ray v i) (-A.ray v j) ∨
    y ∈ D.wedge p (A.atV v) (A.ray v j) (-A.ray v k) ∨
    y ∈ D.wedge p (A.atV v) (A.ray v k) (-A.ray v i) := by
  have m := (A.ray_line t.one).core g
  have n := (A.ray_line t.cycle.one).core g
  have o := (A.ray_line t.cycle.cycle.one).core g
  have b := congrArg (fun r => det r (D.proj p y - D.proj p (A.atV v))) t.balance
  simp only [det_add_left,det_zero_left] at b
  simp only [wedge,Set.mem_ofPred_eq,crossAt,det_neg_left,neg_pos] at *
  rcases m.lt_or_gt with m|m
  · rcases o.lt_or_gt with o|o
    · exact .inr (.inl ⟨by linarith,o⟩)
    exact .inr (.inr ⟨o,m⟩)
  rcases n.lt_or_gt with n|n
  · exact .inl ⟨m,n⟩
  exact .inr (.inl ⟨n,by linarith⟩)

lemma Turn.choose (t : A.Turn v i j k) (nv : A.atV v ∉ A.marks)
    {f : A.cuts.Idx} (g : y ∈ A.cuts.core f) :
    ∃ u w, A.cuts.Sector (A.atV v) u w ∧ A.cuts.Faces (A.atV v) u w f ∧ det u w ≠ 0 := by
  have s (i j k) (a : A.Turn v i j k)
      (q : y ∈ D.wedge p (A.atV v) (A.ray v i) (-A.ray v j)) :
      ∃ u w, A.cuts.Sector (A.atV v) u w ∧ A.cuts.Faces (A.atV v) u w f ∧ det u w ≠ 0 :=
    ⟨_,_,a.sector nv,⟨_,(A.cuts.core_main g).1,q⟩,
      by rw [det_swap,det_neg_left,neg_neg,det_swap]; exact neg_ne_zero.mpr a.det_pos.ne'⟩
  rcases t.three g with u|u|u
  · exact s _ _ _ t u
  · exact s _ _ _ t.cycle u
  exact s _ _ _ t.cycle.cycle u

lemma sector {q : A.Flag} (n : A.rooms.base q ∉ A.marks)
    (m : A.rooms.base q ∈ A.edge e) :
    ∃ u w, A.cuts.Sector (A.rooms.base q) u w ∧ A.cuts.Faces (A.rooms.base q) u w q.1 ∧
      (det u w ≠ 0 ∨ A.middle e (A.rooms.base q)) := by
  have h : A.rooms.base q ∈ A.cuts.room q.1 := A.rooms.tag q
  obtain ⟨y,g⟩ := h.2
  rcases A.place.cases m with t|t|t
  · rw [t] at n ⊢
    obtain ⟨_,_,_,w⟩ := A.turn n
    obtain ⟨_,_,a,b,c⟩ := w.choose n g
    exact ⟨_,_,a,b,.inl c⟩
  · rw [t] at n ⊢
    obtain ⟨_,_,_,w⟩ := A.turn n
    obtain ⟨_,_,a,b,c⟩ := w.choose n g
    exact ⟨_,_,a,b,.inl c⟩
  have nz := (A.support m).core g
  rcases nz.lt_or_gt with a|a
  · have b : 0 < D.crossAt p (A.rooms.base q) (-A.axis e) y := by
      rw [crossAt,det_neg_left]; exact neg_pos.mpr a
    exact ⟨_,_,A.half t (.inr rfl),⟨_,(A.cuts.core_main g).1,b,b⟩,.inr t⟩
  exact ⟨_,_,A.half t (.inl rfl),⟨_,(A.cuts.core_main g).1,a,a⟩,.inr t⟩

lemma flat (A : Barrier D p V E) (q : A.Flag) (n : q ∉ A.stops) :
    A.rooms.sheet.FlatAt A.rooms.point q := by
  have c : ¬ Corner (A.rooms.base q).val := fun h => n (A.cover _ h)
  by_cases m : A.rooms.base q ∈ A.wall
  · obtain ⟨_,t⟩ := Set.mem_iUnion.mp m
    obtain ⟨_,_,a,b,_⟩ := sector (A := A) (q := q) n t
    exact a.flat rfl b c
  exact Rooms.unobstructed c (Filter.mem_of_superset
    (A.wall_closed.compl_mem_nhds m) (fun _ h => Or.inl h))

lemma guard {q : A.Flag} (n : A.rooms.base q ∉ A.marks)
    (m : A.rooms.base q ∈ A.edge e) :
    ∃ r > 0, ∀ ⦃a b : A.Flag⦄ ⦃t⦄, A.rooms.Go q a t → A.rooms.Go q b t → t ≤ r →
      A.rooms.point a + A.rooms.point b = A.rooms.point q + A.rooms.point q →
      A.rooms.base b ∈ A.edge e := by
  obtain ⟨u,w,h,f,k⟩ := sector (A := A) (q := q) n m
  let U := D.solid p (A.rooms.base q) u w
  have ok (r) (g : A.rooms.Go q r 0) : r ∈ interior (A.rooms.base ⁻¹' U) := by
    apply mem_interior_iff_mem_nhds.mpr
    have a := h.near rfl f g
    filter_upwards [A.rooms.tag_near r] with y eq
    exact h.weak (show A.cuts.Faces (A.rooms.base q) u w y.1 from eq.symm ▸ a) (A.rooms.tag y)
  obtain ⟨r,pr,small⟩ := A.rooms.small q ok
  have nh : ∀ᶠ y in 𝓝 (A.rooms.base q), y ∈ A.wall → y ∈ A.edge e ∨ det u w ≠ 0 := by
    rcases k with a|a
    · exact .of_forall (fun _ _ => .inr a)
    exact (A.locally_only a).mono (fun _ s l => .inl (s l))
  obtain ⟨d,pd,loc⟩ := A.place.ball _ (nh.and (h.bound.and
    ((local_fix p _).mono (fun _ h => h.1))))
  refine ⟨min r (d/2),lt_min pr (half_pos pd),fun a b t l g lt eq => ?_⟩
  have le := lt.trans (min_le_left _ _)
  obtain ⟨a1,a2⟩ := small l le
  obtain ⟨b1,b2⟩ := small g le
  have z (v : Plane) (a0 : 0 ≤ D.crossAt p (A.rooms.base q) v (A.rooms.base a))
      (b0 : 0 ≤ D.crossAt p (A.rooms.base q) v (A.rooms.base b)) :
      D.crossAt p (A.rooms.base q) v (A.rooms.base b) = 0 := by
    have y : (A.rooms.point a - A.rooms.point q) + (A.rooms.point b - A.rooms.point q) = 0 := by
      rw [show ∀ x y z : Plane, (x-z)+(y-z)=x+y-(z+z) from fun _ _ _ => by abel,eq,sub_self]
    have y' := congrArg (det v) y
    rw [det_add_right,det_zero_right] at y'
    change 0 ≤ det v (A.rooms.point a - A.rooms.point q) at a0
    change 0 ≤ det v (A.rooms.point b - A.rooms.point q) at b0
    change det v (A.rooms.point b - A.rooms.point q) = 0
    linarith only [y',a0,b0]
  have y := z _ a1 b1
  have near := loc (A.rooms.base b)
    ((Rooms.lower g).trans_lt ((lt.trans (min_le_right _ _)).trans_lt (half_lt_self pd)))
  have wall : A.rooms.base b ∈ A.wall := by
    by_contra bad
    exact (near.2.1 ⟨b1,b2⟩ (.inl bad)).1.ne' y
  rcases near.1 wall with ok|nz
  · exact ok
  have zero := det_zero_both (independent_det nz)
    (show det (A.rooms.point b - A.rooms.point q) u = 0 by rw [det_swap]; exact neg_eq_zero.mpr y)
    (by rw [det_swap];exact neg_eq_zero.mpr (z _ a2 b2))
  have hop := near.2.2.hop (A.rooms.base q).property (A.rooms.base b).property
  have eq' := A.place.injective hop (sub_eq_zero.mp zero).symm
  exact (show A.rooms.base b = A.rooms.base q from Subtype.ext eq'.symm) ▸ m

end GP.Poly.Barrier
end

/-! Between consecutive stops of a face geodesic, the open segment misses
the entire paid tree. Take a last contact with a fixed paid edge. -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
  {D : Poly I} {p : I → Plane} {A : Barrier D p V E} {e : E}
  {x y z : D.X} {a b q : A.Flag} {c t : ℝ}

def Vacant (A : Barrier D p V E) (x y : D.X) :=
  D.Direct p x y ∧ ∀ z, D.OpenSeg p x y z → z ∉ A.marks ∧ z ∉ A.wall

structure Run (A : Barrier D p V E) (a b : A.Flag) (c : ℝ) : Prop where
  start : a ∈ A.stops
  finish : b ∈ A.stops
  taut : A.rooms.sheet.Taut A.rooms.point a b c
  clear : A.rooms.sheet.ClearRun A.rooms.point A.stops a b c

namespace Run
variable (h : A.Run a b c)
include h

lemma rev : A.Run b a c :=
  ⟨h.finish,h.start,h.taut.rev,
    fun _ _ _ l r t x y => h.clear r.rev l.rev (by linarith only [t]) y x⟩

lemma developed : euclid (A.rooms.point a) (A.rooms.point b) = c :=
  h.taut.direct A.rooms.slice A.flat h.clear

lemma length : D.intrinsic p (A.rooms.base a) (A.rooms.base b) = c :=
  le_antisymm (Rooms.lower h.taut.pass)
    (h.developed.ge.trans (A.place.disk.conn.connected.develop _ _ _))

lemma direct : D.Direct p (A.rooms.base a) (A.rooms.base b) := h.length.trans h.developed.symm

lemma middle_point (m : A.rooms.Go a q t) (n : A.rooms.Go q b (c-t)) :
    A.rooms.base q ∈ D.interval p (A.rooms.base a) (A.rooms.base b) ∧
      D.intrinsic p (A.rooms.base a) (A.rooms.base q) = t := by
  have u := Rooms.lower m
  have v := Rooms.lower n
  have l := (A.place.disk.conn.laws p).tri (A.rooms.base a) (A.rooms.base q) (A.rooms.base b)
  change D.intrinsic p (A.rooms.base a) (A.rooms.base q) + _ = _ ∧ _
  constructor <;> linarith only [u,v,h.length,l]

lemma pick (w : z ∈ D.interval p (A.rooms.base a) (A.rooms.base b)) :
    ∃ q : A.Flag, A.rooms.base q = z ∧
      A.rooms.Go a q (D.intrinsic p (A.rooms.base a) z) ∧
      A.rooms.Go q b (D.intrinsic p z (A.rooms.base b)) := by
  obtain ⟨q,l,r⟩ := h.taut.pass.split A.rooms.slice
    ((A.place.disk.conn.laws p).nn (A.rooms.base a) z)
    ((A.place.disk.conn.order w).trans_eq h.length)
  obtain ⟨m,e⟩ := h.middle_point l r
  exact ⟨q,h.direct.unique A.place m w e,l,by rw [A.place.disk.conn.distance w,h.length];exact r⟩

lemma unmarked (m : D.OpenSeg p (A.rooms.base a) (A.rooms.base b) z) : z ∉ A.marks := by
  obtain ⟨q,rfl,l,r⟩ := h.pick m.1
  exact h.clear l r (le_of_eq (Eq.trans m.1 h.length)) m.2.1 m.2.2

lemma continue_edge (m : D.OpenSeg p (A.rooms.base a) (A.rooms.base b) z) (k : z ∈ A.edge e) :
    ∃ w ∈ D.interval p (A.rooms.base a) (A.rooms.base b), w ∈ A.edge e ∧
      D.intrinsic p (A.rooms.base a) z < D.intrinsic p (A.rooms.base a) w := by
  obtain ⟨q,rfl,l,r⟩ := h.pick m.1
  obtain ⟨d,pd,g⟩ := guard (A := A) (q := q) (h.unmarked m) k
  let L := D.intrinsic p (A.rooms.base a) (A.rooms.base q)
  let R := D.intrinsic p (A.rooms.base q) (A.rooms.base b)
  have eq : L + R = c := Eq.trans m.1 h.length
  let t := min d (min L R)
  have pos : 0 < t := lt_min pd (lt_min m.2.1 m.2.2)
  have lt : t ≤ L := (min_le_right _ _).trans (min_le_left _ _)
  have rt : t ≤ R := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u,lu,ua⟩ := l.rev.split A.rooms.slice pos.le lt
  obtain ⟨v,rv,vb⟩ := r.split A.rooms.slice pos.le rt
  have ev : A.rooms.Go v b (c-(L+t)) := vb.mono (show R-t ≤ c-(L+t) by linarith)
  obtain ⟨mem,len⟩ := h.middle_point (l.add rv) ev
  have le := (euclid_laws.tri (A.rooms.point a) (A.rooms.point u) (A.rooms.point b)).trans
    (add_le_add ua.rev.lower ((euclid_laws.tri _ (A.rooms.point v) _).trans (add_le_add le_rfl vb.lower)))
  change euclid _ _ ≤ L-t + (euclid _ _ + (R-t)) at le
  have atMost := euclid_laws.tri (A.rooms.point u) (A.rooms.point q) (A.rooms.point v)
  have u' : euclid (A.rooms.point u) (A.rooms.point q) = t := by
    linarith only [le,atMost,lu.rev.lower,rv.lower,h.developed,eq]
  have v' : euclid (A.rooms.point q) (A.rooms.point v) = t := by
    linarith only [le,atMost,lu.rev.lower,rv.lower,h.developed,eq]
  have full : euclid (A.rooms.point u) (A.rooms.point v) = 2*t := by
    linarith only [le,atMost,u',v',h.developed,eq]
  exact ⟨_,mem,g lu rv (min_le_left _ _) (equal_halves pos u' v' full),
    (lt_add_of_pos_right L pos).trans_eq len.symm⟩

lemma must_end (m : D.OpenSeg p (A.rooms.base a) (A.rooms.base b) z)
    (k : z ∈ A.edge e) : A.rooms.base b ∈ A.edge e := by
  have g := A.place.disk.conn
  have cp := (g.compact_interval p (A.rooms.base a) (A.rooms.base b)).inter
    (g.compact_interval p (A.src e) (A.dst e))
  obtain ⟨w,⟨j,n⟩,big⟩ := cp.exists_isMaxOn ⟨z,m.1,k⟩ (g.continuous_left p _).continuousOn
  have pw := m.2.1.trans_le (big ⟨m.1,k⟩)
  rcases A.place.cases j with eq|eq|s
  · rw [eq,(g.laws _).refl] at pw
    exact (lt_irrefl _ pw).elim
  · exact eq ▸ n
  obtain ⟨u,v,x,lt⟩ := h.continue_edge s n
  exact (lt.not_ge (big ⟨v,x⟩)).elim

lemma end_mark (m : A.rooms.base b ∈ A.edge e) :
    A.rooms.base b = A.src e ∨ A.rooms.base b = A.dst e := by
  rcases A.place.cases m with eq|eq|s
  · exact .inl eq
  · exact .inr eq
  exact ((A.open_edge _ _ s).1 h.finish).elim

theorem vacant : A.Vacant (A.rooms.base a) (A.rooms.base b) := by
  refine ⟨h.direct,fun z m => ⟨h.unmarked m,?_⟩⟩
  intro w
  obtain ⟨e,k⟩ := Set.mem_iUnion.mp w
  have l := h.rev.end_mark (h.rev.must_end (m.reverse A.place.disk.conn) k)
  have r := h.end_mark (h.must_end m k)
  have ne : A.rooms.base a ≠ A.rooms.base b := by
    intro eq
    have u := m.2.1.trans_le (A.place.disk.conn.order m.1)
    rw [eq,(A.place.disk.conn.laws p).refl] at u
    exact lt_irrefl _ u
  have na : A.rooms.base a ∈ A.marks := h.start
  have nb : A.rooms.base b ∈ A.marks := h.finish
  rcases l with l|l <;> rcases r with r|r
  · exact ne (l.trans r.symm)
  · exact A.no_pair e ⟨l ▸ na,r ▸ nb⟩
  · exact A.no_pair e ⟨r ▸ nb,l ▸ na⟩
  exact ne (l.trans r.symm)

end Run

theorem estimate (A : Barrier D p V E) {a b : A.Flag} (f : A.Flag → ℝ)
    (test : ∀ ⦃x y c⦄, A.Run x y c → f y ≤ f x + c)
    (ma : a ∈ A.stops) (mb : b ∈ A.stops) (g : A.rooms.Go a b c) : f b ≤ f a + c :=
  A.rooms.sheet_closed.stops A.rooms.point_cont (A.rooms.finite_mark _ A.finite) f
    (fun _ _ _ l r h k => test ⟨l,r,h,k⟩) ma mb g

end GP.Poly.Barrier
end

/-! Each side of a paid edge can be followed all the way to either end.
Side availability propagates from the trivalent end of the edge. -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    {D : Poly I} {p : I → Plane} {A : Barrier D p V E} {v : V}
    {x y z : D.X} {e i j k : E} {u : Plane}

def Bank (A : Barrier D p V E) (e : E) (u : Plane) := u = A.axis e ∨ u = - A.axis e

def sides (A : Barrier D p V E) (e : E) (u : Plane) (l : A.cuts.Idx) :=
  ∃ y ∈ A.cuts.room l, 0 < D.crossAt p (A.src e) u y

def Beside (A : Barrier D p V E) (e : E) (u : Plane) (x : D.X) :=
  ∃ l, x ∈ A.cuts.room l ∧ A.sides e u l

lemma closed_beside (A : Barrier D p V E) (e : E) (u : Plane) :
    IsClosed {x | A.Beside e u x} := by
  have eq : {x | A.Beside e u x} =
      ⋃ l, A.cuts.room l ∩ { _x : D.X | A.sides e u l} := by
    ext x
    simp only [Set.mem_iUnion,Set.mem_inter_iff,Set.mem_ofPred_eq,Beside]
  rw [eq]
  exact isClosed_iUnion_of_finite (fun l => (A.cuts.closed l).inter isClosed_const)

namespace Bank
variable (h : A.Bank e u)
include h

lemma translate (m : x ∈ A.edge e) (y : D.X) :
    D.crossAt p (A.src e) u y = D.crossAt p x u y := by
  have a := A.along_edge (A.place.disk.conn.start p (A.src e) (A.dst e)) m
  have z : D.crossAt p (A.src e) u x = 0 := by
    rcases h with rfl|rfl
    · exact a
    rw [crossAt,det_neg_left]; exact neg_eq_zero.mpr a
  unfold crossAt
  rw [show D.proj p y-D.proj p x = (D.proj p y-D.proj p (A.src e)) -
        (D.proj p x-D.proj p (A.src e)) by abel,det_sub_right u (_-_) (_-_)]
  unfold crossAt at z
  rw [z,sub_zero]

lemma face {l : A.cuts.Idx} (m : x ∈ A.edge e) (b : A.sides e u l) :
    A.cuts.Faces x u u l := by
  obtain ⟨y,n,r⟩ := b
  rw [h.translate m] at r
  exact ⟨y,n,r,r⟩

lemma from_point (m : x ∈ A.edge e) (a : D.Direct p x y) (pos : 0 < D.crossAt p x u y) :
    A.Beside e u x := by
  have self : D.crossAt p x u x = 0 := by simp [crossAt]
  have n : x ≠ y := fun t => by subst y;exact pos.ne' self
  obtain ⟨w,g,r⟩ := A.place.next_point n (A.rooms.near_room x)
  obtain ⟨l,j⟩ := A.cuts.cover w
  refine ⟨l,r _ j,_,j,?_⟩
  rw [h.translate m,cross_value]
  rw [cross_value] at self pos
  exact a.strict_side A.place g self.ge pos

lemma propagate (m : x ∈ A.edge e) (b : A.Beside e u x) (smooth : ¬ Corner x.val) :
    ∀ᶠ y in 𝓝 x, y ∈ A.edge e → A.Beside e u y := by
  obtain ⟨l,a,z,c,g⟩ := b
  have d := A.cuts.direct a c
  rw [h.translate m] at g
  have self : D.crossAt p x u x = 0 := by simp [crossAt]
  have ne : x ≠ z := fun eq => g.ne' (eq ▸ self)
  obtain ⟨r,pr,loc⟩ := A.place.local_dist x smooth
  have near : ∀ᶠ y in 𝓝 x, D.intrinsic p x y < r :=
    ((A.place.disk.conn.continuous_left p x).tendsto x).eventually_lt_const
      (((A.place.disk.conn.laws p).refl x).trans_lt pr)
  obtain ⟨w,op,f⟩ := A.place.next_point ne near
  rw [cross_value] at self g
  have p0 := d.strict_side A.place op self.ge g
  filter_upwards [near] with y t n
  apply h.from_point n (show D.Direct p y w from loc _ _ t f)
  rw [← h.translate n,h.translate m,cross_value]
  exact p0

lemma all_from {v : V} (m : A.N.Touch v e) (a : A.atV v ∉ A.marks)
    (b : A.Beside e u (A.atV v)) (k : x ∈ A.edge e) : A.Beside e u x := by
  have g := A.place.disk.conn
  have sub : D.interval p (A.atV v) x ⊆ A.edge e :=
    (A.line e).subset A.place (A.wall_at m) k
  have cp := (g.compact_interval p (A.atV v) x).inter_right (A.closed_beside e u)
  obtain ⟨y,⟨j,w⟩,big⟩ := cp.exists_isMaxOn ⟨A.atV v,g.start _ _ _,b⟩
    (g.continuous_left p (A.atV v)).continuousOn
  by_cases eq : y = x
  · subst y;exact w
  have smooth : ¬ Corner y.val := by
    intro co
    by_cases t : y = A.atV v
    · exact a (t ▸ A.cover _ co)
    have r := A.place.strict j t eq
    have z : A.middle e y := by
      obtain ⟨_,_,d⟩ := A.status m
      have xm := k
      rw [d] at xm
      have yu := (g.first xm j).2
      have pp := r.2.2.trans_le (g.order yu)
      rcases Net.other_edge m with ⟨s,t⟩|⟨s,t⟩
      · exact ⟨sub j,r.2.1.trans_eq (by rw [src,s]),pp.trans_eq (by rw [dst,t])⟩
      exact ⟨sub j,pp.trans_eq (by rw [src,s,(g.laws _).symm]),
        r.2.1.trans_eq (by rw [dst,t,(g.laws _).symm])⟩
    exact (A.open_edge _ _ z).1 (A.cover _ co)
  obtain ⟨z,o,r⟩ := A.place.next_point eq (h.propagate (sub j) w smooth)
  obtain ⟨l,f⟩ := g.last j o.1
  have le := big ⟨l,r (sub l)⟩
  exact (o.2.1.not_ge (by
    change D.intrinsic p _ z ≤ D.intrinsic p _ y at le
    change D.intrinsic p _ y + D.intrinsic p y z = D.intrinsic p _ z at f
    linarith only [le,f])).elim

lemma dir (m : A.N.Touch v e) :
    ∃ r : ℝ, r ≠ 0 ∧ u = r • A.ray v e := by
  have d : A.ray v e = heading u ∨ A.ray v e = -heading u := by
    unfold ray
    rcases Net.other_edge m with ⟨l,r⟩|⟨l,r⟩
    · rw [← r,← l]
      rcases h with rfl|rfl <;> simp only [axis,heading_neg,neg_neg] <;> tauto
    rw [← l,← r,← neg_sub (A.draw (A.N.dst e))]
    rcases h with rfl|rfl <;> simp only [axis,heading_neg,neg_neg] <;> tauto
  have ne : u ≠ 0 := by
    rcases h with rfl|rfl
    · exact A.nonzero _
    exact neg_ne_zero.mpr (A.nonzero _)
  have p0 := norm_ne_zero_iff.mpr ne
  have eq : ‖u‖ • heading u = u := by rw [heading,← mul_smul,mul_inv_cancel₀ p0,one_smul]
  rcases d with a|a
  · exact ⟨_,p0,by rw [a,eq]⟩
  exact ⟨_,neg_ne_zero.mpr p0,by rw [a,neg_smul,smul_neg,neg_neg,eq]⟩

lemma branch (t : A.Turn v e i j) : A.Beside e u (A.atV v) := by
  have find (w : E) (r : A.N.Touch v w) (pos : 0 < det u (A.ray v w)) :
      A.Beside e u (A.atV v) := by
    obtain ⟨g,p0,_⟩ := A.status r
    apply h.from_point (A.wall_at t.one) g
    rw [crossAt,g.station A.place.disk.conn (A.place.disk.conn.finish _ _ _) p0,det_smul_right]
    exact mul_pos p0 pos
  obtain ⟨r,n,k⟩ := h.dir t.one
  rcases n.lt_or_gt with l|l
  · exact find _ t.cycle.cycle.one (by rw [k,det_smul_left,det_swap]
                                       exact mul_pos_of_neg_of_neg l (neg_lt_zero.mpr t.cycle.cycle.det_pos))
  exact find _ t.cycle.one (by rw [k,det_smul_left]; exact mul_pos l t.det_pos)

lemma beside (m : x ∈ A.edge e) : A.Beside e u x := by
  have use_v (v : V) (t : A.N.Touch v e) (n : A.atV v ∉ A.marks) : A.Beside e u x := by
    obtain ⟨i,j,k,g⟩ := A.turn n
    apply h.all_from t n _ m
    have l := Net.mem_around.mpr t
    rw [g.edges,mem_insert,mem_insert,mem_singleton] at l
    rcases l with rfl|rfl|rfl
    · exact h.branch g
    · exact h.branch g.cycle
    exact h.branch g.cycle.cycle
  by_cases g : A.src e ∈ A.marks
  · exact use_v _ (.inr rfl) (fun a => A.no_pair _ ⟨g,a⟩)
  exact use_v _ (.inl rfl) g

end Bank
end GP.Poly.Barrier
end

/-! Moving from a point on a paid edge to the ends on one specified side. -/

noncomputable section
namespace GP.Poly
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
    {D : Poly I} {p : I → Plane} {x y z u w : D.X}

lemma Direct.shorter (f : D.Direct p x y) (s : D.Placed p)
    (a : u ∈ D.interval p x y) (b : w ∈ D.interval p x y) (m : D.OpenSeg p u w z) :
    D.OpenSeg p x y z := by
  have g := s.disk.conn
  have step {u w} (b : w ∈ D.interval p x y)
      (e : u ∈ D.interval p x w) (m : D.OpenSeg p u w z) : D.OpenSeg p x y z := by
    obtain ⟨h,l⟩ := g.last e m.1
    obtain ⟨k,r⟩ := g.first b h
    refine ⟨k,?_,?_⟩
    · rw [← show D.intrinsic p x u + D.intrinsic p u z = _ from l]
      exact add_pos_of_nonneg_of_pos ((g.laws p).nn _ _) m.2.1
    rw [← show D.intrinsic p z w + D.intrinsic p w y = _ from r]
    exact add_pos_of_pos_of_nonneg m.2.2 ((g.laws p).nn _ _)
  rcases f.ordered s a b with e|e
  · exact step b e m
  exact step a e (m.reverse g)

lemma Cuts.Sector.join {C : Cuts D p E} {r t : Plane} (h : C.Sector x r t)
    (n : ¬Corner x.val) {a b : C.atlas.Flag}
    (l : C.atlas.base a = x) (m : C.atlas.base b = x)
    (f : C.Faces x r t a.1) (g : C.Faces x r t b.1) : C.atlas.Go a b 0 := by
  obtain ⟨U,k,j⟩ := Rooms.patch (R := C.atlas) n
    (fun _ _ m n a _ e => a.in_wedge C.place m n e) h.free
  have go : C.atlas.OpenPatch (interior U ∩ D.wedge p x r t) := by
    intro u v l m
    exact j ⟨interior_subset l.1,l.2⟩ ⟨interior_subset m.1,m.2⟩
  have p0 : x ∈ interior U := mem_interior_iff_mem_nhds.mpr k
  have e := go.short (interior_subset (h.inside isOpen_interior (l.symm ▸ p0) f))
    (interior_subset (h.inside isOpen_interior (m.symm ▸ p0) g))
  have eq : C.atlas.point a = C.atlas.point b := congrArg (D.proj p) (l.trans m.symm)
  rwa [eq,euclid_laws.refl] at e

namespace Barrier
variable {A : Barrier D p V E} {e : E} {v : Plane} {a b : A.Flag}

def Shore (A : Barrier D p V E) (e : E) (v : Plane) (a : A.Flag) :=
  A.sides e v a.1 ∧ ∃ x, A.middle e x ∧ x ∈ A.cuts.room a.1

lemma closed_shore (A : Barrier D p V E) (e : E) (v : Plane) :
    IsClosed {a : A.Flag | A.Shore e v a} := by
  apply isClosed_sigma_iff.mpr
  intro i
  change IsClosed {_x : A.rooms.room i | A.sides e v i ∧ ∃ x, A.middle e x ∧ x ∈ A.cuts.room i}
  exact isClosed_const

namespace Bank
variable (h : A.Bank e v)
include h

lemma connect (m : A.middle e (A.rooms.base a)) (n : A.rooms.base a = A.rooms.base b)
    (l : A.sides e v a.1) (r : A.sides e v b.1) : A.rooms.Go a b 0 :=
  (A.half m h).join (fun t => (A.open_edge _ _ m).1 (A.cover _ t)) rfl n.symm
    (h.face m.1 l) (h.face m.1 r)

lemma follow (m : A.middle e (A.rooms.base a)) (f : A.sides e v a.1)
    (k : y ∈ A.edge e) :
    ∃ b : A.Flag, A.rooms.base b = y ∧ A.Shore e v b ∧
      A.rooms.Go a b (D.intrinsic p (A.rooms.base a) y) := by
  let S := {b : A.Flag | A.rooms.base b ∈ D.interval p (A.rooms.base a) y ∧
    A.Shore e v b ∧ A.rooms.Go a b (D.intrinsic p (A.rooms.base a) (A.rooms.base b))}
  have g := A.place.disk.conn
  have cp : IsCompact S := (((g.compact_interval _ _ _).isClosed.preimage A.rooms.base_cont).inter
    ((A.closed_shore e v).inter (A.rooms.closed_move a))).isCompact
  have start : a ∈ S := ⟨g.start _ _ _,⟨f,_,m,A.rooms.tag a⟩,by
    rw [(g.laws _).refl];exact Sheet.Pass.id _ _ _⟩
  obtain ⟨b,⟨l,j,r⟩,high⟩ := cp.exists_isMaxOn ⟨a,start⟩
    (((g.continuous_left p (A.rooms.base a)).comp A.rooms.base_cont).continuousOn)
  by_cases eq : A.rooms.base b = y
  · exact ⟨_,eq,j,by rw [← eq];exact r⟩
  have mb : A.middle e (A.rooms.base b) := by
    rcases A.place.cases l with l|l|l
    · rwa [l]
    · exact (eq l).elim
    exact (A.line _).shorter A.place m.1 k l
  obtain ⟨z,q,near⟩ := A.place.next_point eq (A.rooms.near_room _)
  have mz := (A.line _).shorter A.place mb.1 k q
  obtain ⟨i,iz,d⟩ := h.beside mz.1
  let w : A.Flag := ⟨i,z,iz⟩
  have ib : A.rooms.base b ∈ A.cuts.room i := near _ iz
  let t : A.Flag := ⟨i,A.rooms.base b,ib⟩
  have zero := h.connect (b := t) mb rfl j.1 d
  have s : A.rooms.Go t w (D.intrinsic p (A.rooms.base b) z) :=
    (Sheet.Route.single A.rooms.point ⟨i,A.rooms.native t,A.rooms.native w⟩).pass.mono
      (A.cuts.direct ib iz).ge
  obtain ⟨sz,o⟩ := g.last l q.1
  change D.intrinsic p (A.rooms.base a) (A.rooms.base b) + D.intrinsic p (A.rooms.base b) z =
    D.intrinsic p (A.rooms.base a) z at o
  have hit : w ∈ S := ⟨sz,⟨d,z,mz,iz⟩,(r.add (zero.zero s)).mono o.le⟩
  have le : D.intrinsic p (A.rooms.base a) z ≤ D.intrinsic p (A.rooms.base a) (A.rooms.base b) :=
    high hit
  exact (q.2.1.not_ge (by linarith only [le,o])).elim

lemma ends :
    ∃ a b : A.Flag, A.rooms.base a = A.src e ∧ A.Shore e v a ∧
      A.rooms.base b = A.dst e ∧ A.Shore e v b ∧ A.rooms.Go a b (A.length e) := by
  have ne := A.inj.ne (A.tree.no_loop e)
  obtain ⟨x,m,_⟩ := A.place.next_point ne (Filter.Eventually.of_forall (fun _ => trivial))
  obtain ⟨l,a,b⟩ := h.beside m.1
  let t : A.Flag := ⟨l,x,a⟩
  have g := A.place.disk.conn
  obtain ⟨q,u,f,j⟩ := h.follow (a := t) m b (g.start _ _ _)
  obtain ⟨r,w,d,k⟩ := h.follow (a := t) m b (g.finish _ _ _)
  refine ⟨_,_,u,f,w,d,(j.rev.add k).mono ?_⟩
  rw [(g.laws _).symm (A.rooms.base t) (A.src e)]
  exact le_of_eq m.1

end Bank
end Barrier
end GP.Poly
end
