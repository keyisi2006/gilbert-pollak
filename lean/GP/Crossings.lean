module

public import GP.CutStep
public import GP.Rooms

/-!
# 沿直段逐次跨过网格边

记录已切开的前段、余下的直段和新产生的平角点。每次向前到达下一条边，剩余需穿过的旧边数下降。
-/

@[expose] public section

/-! The last point of a clear segment in the closed star of its initial
vertex. A continuation must cross the opposite edge, in its interior. -/

noncomputable section
namespace GP.Poly
open Mesh Finset Filter Topology
open scoped Classical
variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane} {a : D.V}
    {x y z w : D.X} {i j : I} {u v r : Wt I}

lemma Hop.back (m : D.Hop u v) : D.Hop v u := by
  obtain ⟨F,h,l,k⟩ := m
  exact ⟨_,h,k,l⟩

lemma Placed.rim_hop (g : D.Placed p) (m : D.OnRim u) (n : ¬Corner u)
    (h : D.Hop u v) (k : D.Hop u r) : D.Hop v r := by
  obtain ⟨i,j,e,t⟩ := m
  obtain ⟨l,o⟩ := pair_positive t n
  have inc {v} (f : D.Hop u v) : ∃ b, (i,b,j) ∈ D.T ∧ v ∈ simplex {i,b,j} := by
    obtain ⟨b,bj|jb,_,d⟩ := g.incident f (g.disk.verts e.1).2.2 l o
    · exact ⟨_,bj,d⟩
    exact (e.2 b (g.disk.cycle (g.disk.cycle jb))).elim
  obtain ⟨b,hb,q⟩ := inc h
  obtain ⟨c,hc,t⟩ := inc k
  obtain rfl := g.disk.unique (g.disk.cycle (g.disk.cycle hb)) (g.disk.cycle (g.disk.cycle hc))
  exact ⟨_,cellT hb,q,t⟩

def crossings (D : Poly I) (p : I → Plane) (a : D.V) (z : D.X) : Finset (I × I) :=
  univ.filter fun e => s(e.1,e.2) ∈ D.E ∧ e.1 ≠ a.val ∧ e.2 ≠ a.val ∧
    ∃ x, D.OpenSeg p (D.mark a) z x ∧ x.val ∈ simplex {e.1,e.2}

lemma mem_crossings : (i,j) ∈ D.crossings p a z ↔
    s(i,j) ∈ D.E ∧ i ≠ a.val ∧ j ≠ a.val ∧
    ∃ x, D.OpenSeg p (D.mark a) z x ∧ x.val ∈ simplex {i,j} := by simp [crossings]

theorem Placed.exit_star (g : D.Placed p) (f : D.Clear p (D.mark a) z)
    (far : ¬ D.Hop (basis a.val) z.val) :
    ∃ w, D.OpenSeg p (D.mark a) z w ∧ D.Hop (basis a.val) w.val ∧ ¬ D.OnRim w.val ∧
      ∃ i j, (i,j) ∈ D.crossings p a z ∧ w.val ∈ simplex {i,j} := by
  have l := g.disk.conn
  let S := D.interval p (D.mark a) z ∩ {x | D.tiles.shares (D.mark a) x}
  have cp : IsCompact S := (l.compact_interval _ _ _).inter_right
    (D.tiles_closed.pairs.preimage (continuous_const.prodMk continuous_id))
  have ini : D.mark a ∈ S := ⟨l.start _ _ _,shared.mpr (D.mark a).property⟩
  obtain ⟨w,⟨mw,sh⟩,hi⟩ := cp.exists_isMaxOn ⟨_,ini⟩ (l.continuous_left p (D.mark a)).continuousOn
  have h : D.Hop (basis a.val) w.val := shared.mp sh
  have wz : w ≠ z := fun e => far (e ▸ h)
  obtain ⟨r,op,loc⟩ := g.next_point wz (local_fix p w)
  obtain ⟨m,t⟩ := l.last mw op.1
  have no : ¬ D.Hop (basis a.val) r.val := by
    intro e
    have le : D.intrinsic p (D.mark a) r ≤ D.intrinsic p (D.mark a) w := hi ⟨m,shared.mpr e⟩
    change D.intrinsic p (D.mark a) w + _ = _ at t
    exact op.2.1.not_ge (by linarith only [le,t])
  have hop := loc.1.hop w.property r.property
  have aw : w ≠ D.mark a := fun e => no (by rw [e] at hop;exact hop)
  have sm := g.strict mw aw wz
  have fr : ¬ D.OnRim w.val := fun e => no (g.rim_hop e (f _ sm) h.back hop)
  obtain ⟨i,j,b,k⟩ := g.star_face h
  have low : w.val a.val = 0 := by
    refine le_antisymm (le_of_not_gt fun pos => ?_) (k.1 _)
    obtain ⟨F,hF,kF,_⟩ := r.property
    exact no ⟨_,hF,(basis_mem _ _).mpr (support_pos kF (loc.1 _ pos)),kF⟩
  have q : w.val ∈ simplex {i,j} := by
    refine ⟨k.1,k.2.1,fun x n => ?_⟩
    by_cases e : x = a.val
    · exact e.symm ▸ low
    exact k.2.2 _ (by simp at n ⊢;tauto)
  obtain ⟨ai,_,ja⟩ := g.disk.distinct b
  exact ⟨_,sm,h,fr,i,j,mem_crossings.mpr ⟨(g.disk.edges b).2.1,ai.symm,ja,_,sm,q⟩,q⟩

lemma Placed.on_pair (g : D.Placed p) {a b : D.V} (e : s(a.val,b.val) ∈ D.E)
    (m : w.val ∈ simplex {a.val,b.val}) (p : I → Plane) :
    w ∈ D.interval p (D.mark a) (D.mark b) := by
  obtain ⟨t,l⟩ := on_edge (g.disk.verts e).2.2 m
  obtain ⟨z,k,u,_⟩ := in_segment (x := D.mark a) (y := D.mark b) g.disk.conn (cellE e)
    (by simp) (by simp) t p
  exact (show z = w from Subtype.ext (u.trans l.symm)) ▸ k

lemma Placed.misses_spoke (g : D.Placed p) (f : D.Clear p (D.mark a) z)
    (far : ¬ D.Hop (basis a.val) z.val) (e : s(a.val,j) ∈ D.E)
    (o : D.OpenSeg p (D.mark a) z x) (m : x.val ∈ simplex {a.val,j}) : False := by
  let b : D.V := ⟨j,(g.disk.verts e).2.1⟩
  have h := g.on_pair (a := a) (b := b) e m p
  rcases le_or_gt (D.intrinsic p (D.mark a) z) (D.intrinsic p (D.mark a) (D.mark b)) with l|r
  · have k := g.shared_start f o.1 h o.2.1 l
    exact far ⟨_,cellE e,by simp,g.in_cell (cellE e) (by simp) (by simp [b]) k⟩
  have k := g.shared_start (g.edge_clear (i := a) (j := b) e) h o.1 o.2.1 r.le
  have pos := o.2.1.trans_le (g.disk.conn.order h)
  have last : 0 < D.intrinsic p (D.mark b) z := by
    change D.intrinsic p (D.mark a) (D.mark b) + _ = _ at k
    linarith only [k,r]
  exact f _ ⟨k,pos,last⟩ ⟨j,rfl⟩

end GP.Poly
end

/-! The two new banks together with the old free sides give the
entire new boundary. -/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical
variable {I : Type} {D H : Poly I} {i j k a b t d : I}

theorem Disk.next (g : D.Disk) (m : i ∈ D.V) : ∃! j, D.Free i j := by
  obtain ⟨a,b,g⟩ := g
  induction g generalizing i with
  | @edge a b ne =>
    simp only [rod_V,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl
    · refine ⟨b,fi_rod _ _,fun j e => ?_⟩
      have h := e.1
      simp only [rod_E,mem_singleton,Sym2.eq_iff] at h
      tauto
    · refine ⟨a,by rw [rod_comm];exact fi_rod _ _,fun j e => ?_⟩
      have h := e.1
      simp only [rod_E,mem_singleton,Sym2.eq_iff] at h
      grind
  | @ear D _ _ x y z g f _ n ih =>
    obtain ⟨u,v⟩ := Free.fresh_pair g.disk f n
    have xz : x ≠ z := fun e => n (e ▸ (g.disk.verts f.1).1)
    rw [ear_V g.disk f.1,mem_insert] at m
    rcases m with rfl|m
    · refine ⟨y,v,fun j h => ?_⟩
      rcases h.after_ear f with ⟨h,_⟩|⟨eq,_⟩|⟨_,r⟩
      · exact (n (g.disk.verts h.1).1).elim
      · exact (xz eq.symm).elim
      exact r
    have iz : i ≠ z := fun e => n (e ▸ m)
    by_cases e : i = x
    · subst i
      refine ⟨z,u,fun j h => ?_⟩
      rcases h.after_ear f with ⟨h,ne⟩|⟨_,r⟩|⟨eq,_⟩
      · exact (ne (congrArg (Prod.mk x) ((ih m).unique f h))).elim
      · exact r
      exact (xz eq).elim
    obtain ⟨j,h,r⟩ := ih m
    refine ⟨j,Free.new_keep g.disk h n (fun q => e (Prod.mk.inj q).1.symm),fun k l => ?_⟩
    rcases l.after_ear f with ⟨l,_⟩|⟨eq,_⟩|⟨eq,_⟩
    · exact r _ l
    · exact (e eq).elim
    exact (iz eq).elim

lemma Disk.same_start (g : D.Disk) (e : D.Free i j) (f : D.Free i k) : j = k :=
  (g.next (g.verts e.1).1).unique e f

variable [Fintype I] {p : I → Plane} {w : Wt I}

namespace Change
variable (s : Change D H p a d t d w)
include s

lemma saved (e : D.Free i j) : H.Free (send a d d i) j :=
  s.keep e (fun q => s.xd (s.disk.verts e.1).2.1 (Prod.mk.inj q).2)

lemma retained (e : D.Free i j) (n : i ≠ a) : H.Free i j := by
  simpa [send,n] using s.saved e

lemma duplicate (e : D.Free a j) : H.Free d j := by
  simpa [send] using s.saved e

lemma free_cases (e : H.Free i j) :
    (i = a ∧ j = t) ∨ (i = t ∧ j = d) ∨
    ∃ k, D.Free k j ∧ i = send a d d k := by
  have hi := (s.cut.verts e.1).1
  rw [s.labels,mem_insert,mem_insert] at hi
  rcases hi with rfl|rfl|hi
  · exact .inr (.inl ⟨rfl,s.cut.same_start e s.last⟩)
  · obtain ⟨k,h,_⟩ := s.disk.next s.root
    obtain rfl := s.cut.same_start e (s.duplicate h)
    exact .inr (.inr ⟨a,h,by simp [send]⟩)
  by_cases n : i = a
  · subst i
    exact .inl ⟨rfl,s.cut.same_start e s.first⟩
  obtain ⟨k,h,_⟩ := s.disk.next hi
  obtain rfl := s.cut.same_start e (s.retained h n)
  exact .inr (.inr ⟨i,h,by simp [send,n]⟩)

end Change
end GP.Poly
end

/-! Only points of the half-open slit can split. All lifts of an old
vertex are vertices, and the tip is the unique lift of the new mark. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H : Poly I} {p : I → Plane} {a : D.V}
    {b t d i j : I} {w z : D.X} {u v : H.X}

namespace Change
variable (s : Change D H p a.val b t d w.val)
include s

lemma placed (g : D.Placed p) : H.Placed (cutPos p a.val t d w.val) :=
  ⟨s.cut,s.faces g.pos,g.many.trans (card_le_card (fun _ h => s.old h))⟩

def seam (g : D.Placed p) : SeamMap D p H (cutPos p a.val t d w.val) :=
  s.image.toCovers.seam g (s.placed g) (fun u _ => close_dev p w.val u (s.xt s.root) d)

def vertex : H.V := ⟨t,(s.cut.verts s.first.1).2.1⟩

variable (g : D.Placed p)
include g

lemma down_old (i : D.V) :
    (s.seam g).down (H.mark ⟨i.val,s.old i.property⟩) = D.mark i :=
  Subtype.ext (close_old _ _ (s.xt i.property) (s.xd i.property))

lemma down_tip : (s.seam g).down (H.mark s.vertex) = w := Subtype.ext (close_tip _ _ s.td)

lemma down_dup (h : d ∈ H.V) :
    (s.seam g).down (H.mark ⟨d,h⟩) = D.mark a := Subtype.ext (close_new _ _ (s.xt a.property))

lemma collision (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val)
    (eq : (s.seam g).down u = (s.seam g).down v) (ne : u ≠ v) :
    u.val d ≠ v.val d ∧ (s.seam g).down u ∈ D.interval p (D.mark a) w ∧
      D.intrinsic p (D.mark a) ((s.seam g).down u) < D.intrinsic p (D.mark a) w := by
  obtain ⟨h,r,t,q⟩ := s.image.split u.property v.property (congrArg Subtype.val eq)
    (fun k => ne (Subtype.ext k))
  obtain ⟨F,hF,l,m⟩ := f
  obtain ⟨x,b,c,e⟩ := in_segment (x := D.mark a) (y := w) g.disk.conn hF l m r p
  have ex : (s.seam g).down u = x := Subtype.ext (q.trans c.symm)
  have pos := g.positive_dist (show D.mark a ≠ w from fun k => n ⟨_,congrArg Subtype.val k.symm⟩)
  rw [ex,e]
  exact ⟨h,b,mul_lt_of_lt_one_left pos t⟩

lemma unique_tip (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val) :
    (s.seam g).Single w := by
  intro u v e h
  by_contra ne
  have m := (s.collision g f n (e.trans h.symm) ne).2.2
  rw [e] at m
  exact m.false

lemma outside (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val)
    (h : z ∉ D.interval p (D.mark a) w) : (s.seam g).Single z := by
  intro u v e k
  by_contra ne
  exact h (e ▸ (s.collision g f n (e.trans k.symm) ne).2.1)

lemma everywhere (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val) (bd : b ≠ d) (z : D.X) :
    (s.seam g).Single z := by
  intro u v e k
  by_contra ne
  have miss : d ∉ H.V := by rw [s.labels];simp [bd.symm,s.td.symm,s.fresh]
  exact (s.collision g f n (e.trans k.symm) ne).1
    (((s.cut.support u.property).2.2 d miss).trans ((s.cut.support v.property).2.2 d miss).symm)

lemma old_fibre (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val)
    {i : D.V} (e : (s.seam g).down u = D.mark i) :
    u.val = basis i.val ∨ i = a ∧ u.val = basis d := by
  let v := H.mark ⟨i.val,s.old i.property⟩
  by_cases h : u = v
  · exact .inl (congrArg Subtype.val h)
  obtain ⟨diff,r,lt⟩ := s.collision g f n (e.trans (s.down_old g i).symm) h
  rw [e] at r lt
  have k : D.mark i = D.mark a := by
    rcases g.cases r with m|m|m
    · exact m
    · rw [m] at lt;exact lt.false.elim
    exact (Hop.clear (x := D.mark a) (y := w) g f _ m ⟨_,rfl⟩).elim
  obtain rfl := D.mark_inj k
  have nz : u.val d ≠ 0 := by simpa [mark,basis,(s.xd i.property).symm] using diff
  obtain ⟨F,hF,l,_⟩ := u.property
  have md : d ∈ F := Classical.byContradiction fun q => nz (l.2.2 _ q)
  refine .inr ⟨rfl,(s.placed g).injective ⟨_,hF,l,by simpa using md⟩ ?_⟩
  change H.proj _ u = _
  rw [← (s.seam g).point,e,proj_mark,dev_basis,cutPos.dup]

lemma corners (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val) (u : H.X) :
    Corner u.val ↔ Corner ((s.seam g).down u).val ∨ (s.seam g).down u = w := by
  constructor
  · intro h
    obtain ⟨⟨i,hi⟩,rfl⟩ := At.corner s.cut h
    rw [s.labels,mem_insert,mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · exact .inr (s.down_tip g)
    · rcases s.mode with rfl|f
      · exact .inl ⟨_,close_new _ _ (s.xt a.property)⟩
      have m := (s.disk.verts f.1).2.1
      exact .inl ⟨_,close_old _ _ (s.xt m) (s.xd m)⟩
    exact .inl ⟨_,close_old _ _ (s.xt hi) (s.xd hi)⟩
  rintro (k|k)
  · obtain ⟨i,e⟩ := At.corner s.disk k
    rcases s.old_fibre g f n e with h|⟨_,h⟩ <;> exact ⟨_,h⟩
  exact ⟨t,congrArg Subtype.val (s.unique_tip g f n _ _ k (s.down_tip g))⟩

end Change
end GP.Poly
end

/-! An edge not incident with the tip projects to an old edge. It can
never cover the cut point, since that point has just one lift. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H : Poly I} {p : I → Plane} {a : D.V}
    {t d i j : I} {w z : D.X} {u v : H.X}

lemma Placed.edge_of_hop (g : D.Placed p) (h : D.Hop (basis i) (basis j))
    (n : i ≠ j) : s(i,j) ∈ D.E := by
  obtain ⟨_,_,_,b,m,k⟩ := g.face h
  obtain ⟨_,l|l,_⟩ := g.disk.reorder b n ((basis_mem _ _).mp m) ((basis_mem _ _).mp k)
  · exact (g.disk.edges l).1
  rw [Sym2.eq_swap]
  exact (g.disk.edges l).1

lemma Placed.basis_ne (g : D.Placed p) (e : s(i,j) ∈ D.E) : p i ≠ p j := by
  intro h
  have k := g.injective (u := basis i) (v := basis j) ⟨_,cellE e,by simp,by simp⟩
    (by rwa [dev_basis,dev_basis])
  have l := congrFun k i
  simp [basis,(g.disk.verts e).2.2] at l

def restore (a d i : I) : I := if i = d then a else i

namespace Change
variable (s : Change D H p a.val d t d w.val)
include s

lemma back_label (n : i ≠ t) :
    closeCut a.val t d w.val (basis i) = basis (restore a.val d i) := by
  unfold restore
  split
  · next h => subst i;exact close_new _ _ (s.xt a.property)
  exact close_old _ _ n (by assumption)

lemma back_point (n : i ≠ t) : cutPos p a.val t d w.val i = p (restore a.val d i) := by
  have h := close_dev p w.val (basis i) (s.xt a.property) d
  rw [s.back_label n,dev_basis,dev_basis] at h
  exact h.symm

lemma back_along (l : i ≠ t) (r : j ≠ t) (x : ℝ) :
    closeCut a.val t d w.val (along i j x) = along (restore a.val d i) (restore a.val d j) x := by
  rw [closeCut,Function.comp_apply,plant_along,plant_blend]
  exact congrArg₂ (fun i j => blend i j x) (s.back_label l) (s.back_label r)

lemma back_pair (e : s(i,j) ∈ H.E) (l : i ≠ t) (r : j ≠ t) (m : u.val ∈ simplex {i,j})
    (g : D.Placed p) : ((s.seam g).down u).val ∈ simplex {restore a.val d i,restore a.val d j} := by
  obtain ⟨x,h⟩ := on_edge (s.cut.verts e).2.2 m
  change closeCut _ _ _ _ u.val ∈ _
  rw [h,s.back_along l r]
  exact along_mem _ _ x

lemma back_edge (g : D.Placed p) (e : s(i,j) ∈ H.E) (l : i ≠ t) (r : j ≠ t) :
    s(restore a.val d i,restore a.val d j) ∈ D.E := by
  have k := s.image.hop (show H.Hop (basis i) (basis j) from ⟨_,cellE e,by simp,by simp⟩)
  rw [s.back_label l,s.back_label r] at k
  apply g.edge_of_hop k
  intro eq
  exact (s.placed g).basis_ne e (by rw [s.back_point l,s.back_point r,eq])

lemma off_tip (g : D.Placed p) (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val)
    (e : s(i,j) ∈ H.E) (l : i ≠ t) (r : j ≠ t) :
    w.val ∉ simplex {restore a.val d i,restore a.val d j} := by
  intro h
  obtain ⟨x,k⟩ := on_edge (s.disk.verts (s.back_edge g e l r)).2.2 h
  let u : H.X := ⟨_,along_at e x⟩
  have eq : (s.seam g).down u = w := Subtype.ext ((s.back_along l r x.val).trans k.symm)
  have m := s.unique_tip g f n _ _ eq (s.down_tip g)
  have a : u.val ∈ simplex {i,j} := along_mem _ _ x
  rw [m] at a
  simp [vertex,l.symm,r.symm] at a

end Change
end GP.Poly
end

/-! At a split vertex the two fans partition the old neighbours except
for the new tip, which occurs once on each side. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H : Poly I} {p : I → Plane} {a : D.V}
    {t d i j : I} {w : D.X}

namespace Change
variable (s : Change D H p a.val d t d w.val)
include s

lemma distinct_fans (g : D.Placed p) (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val)
    (l : s(a.val,i) ∈ H.E) (r : s(d,i) ∈ H.E) (nt : i ≠ t) : False := by
  have ia := (s.cut.verts l).2.2.symm
  have id' := (s.cut.verts r).2.2.symm
  have ad := s.xd a.property
  have at' := s.xt a.property
  have off := s.off_tip g f n l at' nt
  simp only [restore,ad,id',ite_false] at off
  let m : Family.Interval := ⟨1/2,by norm_num,by norm_num⟩
  have eq : closeCut a.val t d w.val (along a.val i m.val) =
      closeCut a.val t d w.val (along d i m.val) := by
    rw [s.back_along at' nt,s.back_along s.td.symm nt]
    simp [restore,ad]
  have ne : along a.val i m.val ≠ along d i m.val := by
    intro e
    have z := congrFun e a.val
    norm_num [along,blend_val,basis,m,ad,ia.symm] at z
  obtain ⟨_,u,_,k⟩ := s.image.split (along_at l m) (along_at r m) eq ne
  rw [s.back_along at' nt] at k
  simp only [restore,ad,id',ite_false] at k
  have nz : u.val ≠ 0 := by
    intro z
    have h := congrFun k i
    norm_num [along,blend_val,basis,m,z,ia] at h
  apply off
  have b := g.disk.support w.property
  refine ⟨b.1,b.2.1,fun j q => ?_⟩
  have z := (along_mem a.val i m).2.2 j q
  rw [k,blend_val] at z
  have ja : j ≠ a.val := fun e => q (by simp [e])
  simpa [basis,ja,nz] using z

lemma sum_valence (g : D.Placed p) (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val) :
    (H.valence a.val).card + (H.valence d).card ≤ (D.valence a.val).card + 2 := by
  have at' := s.xt a.property
  have ad := s.xd a.property
  have left : (H.valence a.val).erase t ⊆ D.valence a.val := by
    intro i e
    obtain ⟨nt,hi⟩ := mem_erase.mp e
    have m := s.back_edge g (s.cut.mem_valence.mp hi) at' nt
    have k : i ≠ d := by
      intro e
      apply (s.disk.verts m).2.2
      simp [restore,e,ad]
    exact s.disk.mem_valence.mpr (by simpa [restore,ad,k] using m)
  have right : (H.valence d).erase t ⊆ D.valence a.val := by
    intro i e
    obtain ⟨nt,hi⟩ := mem_erase.mp e
    have u := s.cut.mem_valence.mp hi
    have m := s.back_edge g u s.td.symm nt
    exact s.disk.mem_valence.mpr (by simpa [restore,(s.cut.verts u).2.2.symm] using m)
  have sep : Disjoint ((H.valence a.val).erase t) ((H.valence d).erase t) := by
    refine disjoint_left.mpr fun i l r => ?_
    obtain ⟨nt,le⟩ := mem_erase.mp l
    exact s.distinct_fans g f n (s.cut.mem_valence.mp le)
      (s.cut.mem_valence.mp (mem_erase.mp r).2) nt
  have sum := card_le_card (union_subset left right)
  rw [card_union_of_disjoint sep,card_erase_of_mem (s.cut.mem_valence.mpr s.first.1),
    card_erase_of_mem (s.cut.mem_valence.mpr (show s(d,t) ∈ H.E by
      rw [Sym2.eq_swap];exact s.last.1))] at sum
  omega

end Change
end GP.Poly
end

/-! A cut ending strictly before the endpoint of a clear segment leaves
a clear remaining segment of exactly the remaining length. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I K : Type} [Fintype I] [Fintype K] {D : Poly I} {p : I → Plane}
    {w z x : D.X} {L : Poly K} {q : K → Plane} {r u v : L.X}

namespace SeamMap

lemma through (s : SeamMap D p L q)
    (e : L.intrinsic q r v = D.intrinsic p (s.down r) (s.down v))
    (m : u ∈ L.interval q r v) :
    s.down u ∈ D.interval p (s.down r) (s.down v) ∧
    L.intrinsic q r u = D.intrinsic p (s.down r) (s.down u) ∧
    L.intrinsic q u v = D.intrinsic p (s.down u) (s.down v) := by
  change L.intrinsic q r u + _ = _ at m
  have k := (s.old.disk.conn.laws p).tri (s.down r) (s.down u) (s.down v)
  have a := s.short r u
  have b := s.short u v
  refine ⟨?_,?_,?_⟩
  · change D.intrinsic p (s.down r) (s.down u) + _ = _
    linarith only [k,a,b,e,m]
  · linarith only [k,a,b,e,m]
  linarith only [k,a,b,e,m]

lemma segment (s : SeamMap D p L q) (a : s.down r = w) (b : s.down v = z)
    (e : L.intrinsic q r v = D.intrinsic p w z)
    (m : u ∈ L.interval q r v) : s.down u ∈ D.interval p w z := by
  subst w z
  exact (s.through e m).1

lemma strictly (s : SeamMap D p L q) (a : s.down r = w) (b : s.down v = z)
    (e : L.intrinsic q r v = D.intrinsic p w z)
    (m : L.OpenSeg q r v u) : D.OpenSeg p w z (s.down u) := by
  subst w z
  obtain ⟨h,l,k⟩ := s.through e m.1
  exact ⟨h,m.2.1.trans_eq l,m.2.2.trans_eq k⟩

end SeamMap

variable {H : Poly I} {a : D.V} {t d i j : I} {v u : H.X}

namespace Change
variable (s : Change D H p a.val d t d w.val) (g : D.Placed p)
include s g

lemma rim (m : H.OnRim v.val) :
    D.OnRim ((s.seam g).down v).val ∨ (s.seam g).down v ∈ D.interval p (D.mark a) w := by
  obtain ⟨i,j,e,h⟩ := m
  obtain ⟨l,r,_⟩ := s.cut.verts e.1
  let x := H.mark ⟨i,l⟩
  let y := H.mark ⟨j,r⟩
  have eq : D.intrinsic p ((s.seam g).down x) ((s.seam g).down y) =
      H.intrinsic _ x y := (s.seam g).isometry ⟨_,cellE e.1,by simp [x],by simp [y]⟩
  have k := ((s.seam g).through eq.symm
    ((s.placed g).on_pair (a := ⟨i,l⟩) (b := ⟨j,r⟩) e.1 h _)).1
  dsimp only [x,y] at k
  rcases s.free_cases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨b,f,rfl⟩
  · rw [s.down_old g a,show (s.seam g).down (H.mark ⟨j,r⟩) = w from s.down_tip g] at k
    exact .inr k
  · rw [show (s.seam g).down (H.mark ⟨i,l⟩) = w from s.down_tip g,s.down_dup g r] at k
    exact .inr (g.disk.conn.reverse_interval k)
  have l' := (s.disk.verts f.1).1
  have r' := (s.disk.verts f.1).2.1
  have eq : (s.seam g).down (H.mark ⟨send a.val d d b,l⟩) = D.mark ⟨b,l'⟩ := by
    by_cases n : b = a.val
    · subst b
      simpa [send] using s.down_dup g (show d ∈ H.V from (s.cut.verts s.last.1).2.1)
    simpa [send,n] using s.down_old g ⟨b,l'⟩
  rw [eq,s.down_old g ⟨j,r'⟩] at k
  exact .inl ⟨_,_,f,g.in_cell (cellE f.1) (by simp) (by simp) k⟩
theorem suffix (f : D.Clear p (D.mark a) z) (m : D.OpenSeg p (D.mark a) z w)
    (h : D.Hop (basis a.val) w.val) :
    ∃ v, (s.seam g).down v = z ∧
      H.intrinsic (cutPos p a.val t d w.val) (H.mark s.vertex) v = D.intrinsic p w z ∧
      H.Clear (cutPos p a.val t d w.val) (H.mark s.vertex) v ∧
      (¬Corner z.val → ¬Corner v.val) ∧ (¬D.OnRim z.val → ¬H.OnRim v.val) := by
  have l := g.disk.conn
  have n := f _ m
  have ow : 0 < D.intrinsic p w z := m.2.2
  obtain ⟨r,v,hr,hv,e⟩ := (s.seam g).copy w z (by
    intro x mx u y j k
    by_contra ne
    have lt := (s.collision g h n (j.trans k.symm) ne).2.2
    rw [j] at lt
    exact lt.not_ge (l.order (l.last m.1 mx.1).2))
  have er := s.unique_tip g h n r _ hr (s.down_tip g)
  subst r
  refine ⟨_,hv,e,?_,?_,?_⟩
  · intro x hx c
    have k := (s.seam g).strictly hr hv e hx
    rcases (s.corners g h n x).mp c with y|y
    · exact f.sub g m.1 (l.finish _ _ _) _ k y
    exact (k.ne g).1 y.symm
  · intro co cv
    have hit := (s.corners g h n v).mp cv
    rw [hv] at hit
    exact hit.elim co (fun q => (m.ne g).2 q.symm)
  intro rim rv
  have hit := s.rim g rv
  rw [hv] at hit
  rcases hit with q|q
  · exact rim q
  have le := l.order q
  have ma : D.intrinsic p (D.mark a) w + D.intrinsic p w z = _ := m.1
  linarith only [le,ma,ow]

end Change
end GP.Poly
end

/-! Strict descent for a sequence of elementary cuts. Every crossing
of the remaining segment is already an old crossing with the very same
two vertex names. The edge just crossed is absent. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H : Poly I} {p : I → Plane} {a : D.V}
    {t d i j : I} {w z : D.X} {v : H.X}

omit [Fintype I] in
lemma restore_away (h : restore a.val d i ≠ a.val) : restore a.val d i = i := by
  unfold restore at *
  split <;> simp_all

theorem Change.progress (s : Change D H p a.val d t d w.val) (g : D.Placed p)
    (f : D.Clear p (D.mark a) z) (m : D.OpenSeg p (D.mark a) z w)
    (h : D.Hop (basis a.val) w.val) (far : ¬ D.Hop (basis a.val) z.val)
    (at_edge : ∃ i j, (i,j) ∈ D.crossings p a z ∧ w.val ∈ simplex {i,j})
    (hv : (s.seam g).down v = z)
    (eq : H.intrinsic (cutPos p a.val t d w.val) (H.mark s.vertex) v = D.intrinsic p w z) :
    (H.crossings (cutPos p a.val t d w.val) s.vertex v).card < (D.crossings p a z).card := by
  have keep {i j : I} (k : (i,j) ∈ H.crossings (cutPos p a.val t d w.val) s.vertex v) :
      (i,j) ∈ D.crossings p a z ∧ w.val ∉ simplex {i,j} := by
    obtain ⟨e,l,r,u,op,pos⟩ := mem_crossings.mp k
    have oe := s.back_edge g e l r
    have om := s.back_pair e l r pos g
    have a' := (s.seam g).strictly (s.down_tip g) hv eq op
    obtain ⟨hl,hr⟩ := g.disk.conn.last m.1 a'.1
    have h' : D.OpenSeg p (D.mark a) z ((s.seam g).down u) :=
      ⟨hl,m.2.1.trans_le (g.disk.conn.order hr),a'.2.2⟩
    have il : restore a.val d i ≠ a.val := by
      intro q
      rw [q] at oe om
      exact g.misses_spoke f far oe h' om
    have jr : restore a.val d j ≠ a.val := by
      intro q
      rw [q,Sym2.eq_swap] at oe
      rw [q,pair_comm] at om
      exact g.misses_spoke f far oe h' om
    have lost := s.off_tip g h (f _ m) e l r
    rw [restore_away il,restore_away jr] at oe om lost
    rw [restore_away il] at il
    rw [restore_away jr] at jr
    exact ⟨mem_crossings.mpr ⟨oe,il,jr,_,h',om⟩,lost⟩
  apply card_lt_card
  refine ⟨fun ⟨i,j⟩ k => (keep k).1,?_⟩
  obtain ⟨i,j,e,r⟩ := at_edge
  exact fun sub => (keep (sub e)).2 r

end GP.Poly
end

/-! A removable boundary point has a supporting line through both
adjacent boundary edges. The supporting inequality can be tested on its
neighbours, and so is invariant under a change of triangulation. -/

noncomputable section
namespace GP.Poly
open Finset Mesh Filter Topology
open scoped Classical
variable {I : Type} {D H : Poly I} {p q : I → Plane} {i j k l r : I}
    {x y z b : Plane}

lemma Disk.same_end (g : D.Disk) (e : D.Free i k) (f : D.Free j k) : i = j := by
  obtain ⟨a,b,g⟩ := g
  induction g generalizing i j k with
  | @edge a b ne =>
    have n := e.1
    have m := f.1
    simp only [rod_E,mem_singleton,Sym2.eq_iff] at m n
    grind
  | @ear D _ _ x y z g h _ fresh ih =>
    have nz : z ≠ y := fun q => fresh (q.symm ▸ (g.disk.verts h.1).2.1)
    have old {i k : I} (a : D.Free i k) (b : (x,y) ≠ (i,k)) : k ≠ z ∧ k ≠ y :=
      ⟨fun h' => fresh (h' ▸ (g.disk.verts a.1).2.1),fun q => by
        subst k; exact b (congrArg (fun i => (i,y)) (ih h a))⟩
    rcases e.after_ear h with ⟨u,m⟩|⟨a,b⟩|⟨a,b⟩ <;>
      rcases f.after_ear h with ⟨v,n⟩|⟨c,d⟩|⟨c,d⟩
    · exact ih u v
    · exact ((old u m).1 d).elim
    · exact ((old u m).2 d).elim
    · exact ((old v n).1 b).elim
    · exact a.trans c.symm
    · exact (nz (b.symm.trans d)).elim
    · exact ((old v n).2 b).elim
    · exact (nz (d.symm.trans b)).elim
    exact a.trans c.symm

def Middle (x y z : Plane) := ∃ t : ℝ, 0 < t ∧ t < 1 ∧ y = mix x z t

lemma Middle.rev (h : Middle x y z) : Middle z y x := by
  obtain ⟨t,m,n,e⟩ := h
  exact ⟨1-t,sub_pos.mpr n,sub_lt_self _ m,e.trans (mix_rev _ _ _)⟩

lemma Middle.zero (h : Middle x y z) : area2 y x z = 0 := by
  obtain ⟨t,m,n,e⟩ := h
  rw [area_cycle,e,area_mix,area13,area23];ring

lemma Middle.same (h : Middle x y z) (k : x = z) : y = x := by
  obtain ⟨_,_,_,e⟩ := h
  simpa [k,mix] using e

lemma Middle.sign (h : Middle x y z) (m : 0 < area2 z y b) : 0 < area2 y x b := by
  obtain ⟨t,l,r,e⟩ := h.rev
  rw [(split_areas (d := b) e).1] at m
  exact (split_positive e l r (pos_of_mul_pos_right m l.le)).2

def Supported (D : Poly I) (p : I → Plane) (i : I) (b : Plane) :=
  ∀ ⦃j⦄, s(i,j) ∈ D.E → 0 ≤ area2 (p i) b (p j)

def FlatPoint (D : Poly I) (p : I → Plane) (i : I) :=
  ∃ b : Plane, p i ≠ b ∧ D.Supported p i b ∧
    ∀ ⦃j⦄, D.Free i j ∨ D.Free j i → area2 (p i) b (p j) = 0

variable [Fintype I] {u v w : D.X}

lemma Direct.middle (h : D.Direct p u v) (g : D.Placed p) (m : D.OpenSeg p u v w) :
    Middle (D.proj p u) (D.proj p w) (D.proj p v) := by
  have d : D.intrinsic p u w + D.intrinsic p w v = _ := m.1
  have lt : D.intrinsic p u w < D.intrinsic p u v := by linarith only [m.2.2,d]
  have pos := m.2.1.trans lt
  refine ⟨_,div_pos m.2.1 pos,(div_lt_one pos).mpr lt,?_⟩
  rw [mix,h.line g m.1,heading,div_eq_mul_inv,mul_smul,h]
  rfl
  
lemma Supported.near (h : D.Supported p i b) (g : D.Placed p)
    (k : D.Hop (basis i) v.val) : 0 ≤ area2 (p i) b (D.proj p v) := by
  obtain ⟨j,k,f,m⟩ := g.star_face k
  exact (g.triangle f m).side_test _ _ (area13 _ _).ge (h (g.disk.edges f).1)
    (h (by rw [Sym2.eq_swap];exact (g.disk.edges f).2.2.1))

lemma Supported.direct (h : D.Supported p i b) (g : D.Placed p) {e : i ∈ D.V}
    (k : D.Direct p (D.mark ⟨i,e⟩) v) : 0 ≤ area2 (p i) b (D.proj p v) := by
  by_cases n : D.mark ⟨i,e⟩ = v
  · rw [← n,proj_mark];exact (area13 _ _).ge
  obtain ⟨w,m,loc⟩ := g.next_point n (local_fix p _)
  have q := h.near g (loc.1.hop (D.mark ⟨i,e⟩).property w.property)
  obtain ⟨t,pt,_,eq⟩ := k.middle g m
  rw [eq,proj_mark,area_mix,area13,mul_zero,zero_add] at q
  exact nonneg_of_mul_nonneg_right q pt

lemma SeamMap.preserve_direct (s : SeamMap D p H q) {a c : H.X} (m : H.Direct q a c) :
    D.Direct p (s.down a) (s.down c) := by
  refine le_antisymm ((s.short _ _).trans_eq ?_) (s.old.disk.conn.connected.develop _ _ _)
  rw [s.point,s.point];exact m

lemma Supported.pull (h : D.Supported p i b) (s : SeamMap D p H q) {e : i ∈ D.V} {e' : i ∈ H.V}
    (m : s.down (H.mark ⟨i,e'⟩) = D.mark ⟨i,e⟩) : H.Supported q i b := by
  intro j edge
  have l := (s.new.disk.verts edge).2.1
  have f := s.preserve_direct ((s.new.edge_clear (i := ⟨i,e'⟩) (j := ⟨j,l⟩) edge).direct s.new)
  have eq := s.point (H.mark ⟨i,e'⟩)
  rw [m,proj_mark,proj_mark] at eq
  rw [m] at f
  have k := h.direct s.old f
  rw [eq,s.point,proj_mark] at k
  exact k

end GP.Poly
end

/-! If the two boundary rays are opposite, there are at least three
neighbours. With at most four, the first and last triangles already
account for every direction in the fan. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane} {i j k l r v : I}

def StraightAt (D : Poly I) (p : I → Plane) (i : I) :=
  ∃ l r, D.Free l i ∧ D.Free i r ∧ Middle (p l) (p i) (p r)

omit [Fintype I] in
lemma Placed.inside_free (g : D.Placed p) (e : D.Free l i) : ∃ j, (i,l,j) ∈ D.T := by
  obtain ⟨j,a|a⟩ := g.edge_face e.1
  · exact (e.2 _ a).elim
  exact ⟨j,a⟩

omit [Fintype I] in
lemma Disk.first_three (g : D.Disk) (f : (i,l,j) ∈ D.T) (e : D.Free i r) :
    ({l,r,j} : Finset I) ⊆ D.valence i := by
  have x : s(i,j) ∈ D.E := by rw [Sym2.eq_swap]; exact (g.edges f).2.2.1
  simp only [insert_subset_iff,singleton_subset_iff,g.mem_valence]
  exact ⟨(g.edges f).1,e.1,x⟩

lemma StraightAt.count (h : D.StraightAt p i) (g : D.Placed p) :
    3 ≤ (D.valence i).card ∧ ((D.valence i).card ≤ 4 → D.FlatPoint p i) := by
  obtain ⟨l,r,L,R,M⟩ := h
  obtain ⟨j,f⟩ := g.inside_free L
  obtain ⟨k,t⟩ := g.inside_free R
  have li := g.basis_ne L.1
  have lr : l ≠ r := fun e => li (M.same (by rw [e])).symm
  have front : 0 < area2 (p i) (p l) (p j) := g.pos f
  have back : 0 < area2 (p i) (p l) (p k) := M.sign (g.pos t)
  have jr : j ≠ r := fun e => front.ne' (e.symm ▸ M.zero)
  have lj := (g.disk.distinct f).2.1
  have sub := g.disk.first_three f R
  have num : ({l,r,j} : Finset I).card = 3 := by
    rw [card_insert_of_notMem (by simp [lr,lj]),card_pair jr.symm]
  refine ⟨num ▸ card_le_card sub,fun size => ⟨p l,li.symm,?_,?_⟩⟩
  · intro v edge
    by_contra! bad
    have vl : v ≠ l := fun e => bad.ne (e.symm ▸ area23 _ _)
    have vr : v ≠ r := fun e => bad.ne (e.symm ▸ M.zero)
    have vj : v ≠ j := fun e => bad.not_ge (e.symm ▸ front.le)
    have four : insert v ({l,r,j} : Finset I) = D.valence i := by
      refine eq_of_subset_of_card_le
        (insert_subset (g.disk.mem_valence.mpr edge) sub) ?_
      rw [card_insert_of_notMem (by simp [vl,vr,vj]),num]
      exact size
    have all {b} (e : s(i,b) ∈ D.E) : b = v ∨ b = l ∨ b = r ∨ b = j := by
      have h := g.disk.mem_valence.mpr e
      rw [← four] at h
      simpa using h
    have eq : k = j := by
      rcases all (g.disk.edges (g.disk.cycle t)).1 with rfl|rfl|rfl|e
      · exact (bad.not_ge back.le).elim
      · simp at back
      · exact (back.ne' M.zero).elim
      exact e
    subst k
    obtain ⟨b,h|h⟩ := g.edge_face edge
    · have eb : s(i,b) ∈ D.E := by rw [Sym2.eq_swap]; exact (g.disk.edges h).2.2.1
      rcases all eb with rfl|rfl|rfl|rfl
      · exact (g.disk.distinct h).2.1 rfl
      · exact L.2 _ (g.disk.cycle (g.disk.cycle h))
      · exact vj (g.disk.unique (g.disk.cycle (g.disk.cycle h)) t)
      exact vl (g.disk.unique (g.disk.cycle (g.disk.cycle h))
        (g.disk.cycle (g.disk.cycle f)))
    rcases all (g.disk.edges h).2.1 with rfl|rfl|rfl|rfl
    · exact (g.disk.distinct h).2.2 rfl
    · exact vj (g.disk.unique (g.disk.cycle h) f)
    · exact R.2 _ (g.disk.cycle h)
    exact vr (g.disk.unique (g.disk.cycle h) (g.disk.cycle t))
  rintro v (m|m)
  · rw [g.disk.same_start m R];exact M.zero
  rw [g.disk.same_end m L];exact area23 _ _

end GP.Poly
end

/-! The tip of an unfinished cut has two coincident backward rays.
Continuing the cut turns each copy into a removable flat point. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H : Poly I} {p : I → Plane} {a : D.V}
    {t d i j : I} {w z : D.X} {v : H.X}

def Cusp (D : Poly I) (p : I → Plane) (a : D.V) (z : D.X) :=
  (D.valence a.val).card ≤ 5 ∧
  ∃ i j, D.Free i a.val ∧ D.Free a.val j ∧ p i = p j ∧
    ∀ w ∈ D.interval p (D.mark a) z, 0 < D.intrinsic p (D.mark a) w →
      Middle (p i) (p a.val) (D.proj p w)

namespace Change
variable (s : Change D H p a.val d t d w.val) (g : D.Placed p)
include s g

lemma cusp (f : D.Clear p (D.mark a) z) (m : D.OpenSeg p (D.mark a) z w)
    (hv : (s.seam g).down v = z)
    (eq : H.intrinsic (cutPos p a.val t d w.val) (H.mark s.vertex) v = D.intrinsic p w z) :
    H.Cusp (cutPos p a.val t d w.val) s.vertex v := by
  have k := cutPos.old p a.val w.val (s.xt a.property) (s.xd a.property)
  refine ⟨s.small,a.val,d,s.first,s.last,k.trans (cutPos.dup _ _ _ _ _).symm,?_⟩
  intro u h pos
  have e : H.intrinsic (cutPos p a.val t d w.val) (H.mark s.vertex) v =
      D.intrinsic p ((s.seam g).down (H.mark s.vertex)) ((s.seam g).down v) := by
    rw [s.down_tip g,hv,eq]
  obtain ⟨b,l,_⟩ := (s.seam g).through e h
  rw [s.down_tip g,hv] at b
  rw [s.down_tip g] at l
  obtain ⟨r,q⟩ := g.disk.conn.last m.1 b
  have mid := ((f.direct g).parts g.disk.conn r).1.middle g ⟨q,m.2.1,pos.trans_eq l⟩
  rw [proj_mark,(s.seam g).point] at mid
  rw [k]
  change Middle _ (cutPos p a.val t d w.val t) _
  rw [cutPos.tip _ _ _ s.td]
  exact mid

lemma open_cusp (h : D.Cusp p a z) (m : w ∈ D.interval p (D.mark a) z)
    (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val) :
    H.FlatPoint (cutPos p a.val t d w.val) a.val ∧ H.FlatPoint (cutPos p a.val t d w.val) d := by
  obtain ⟨k,i,j,L,R,hij,mid⟩ := h
  have li := (g.disk.verts L.1).1
  have rj := (g.disk.verts R.1).2.1
  have pos := g.positive_dist (show D.mark a ≠ w from fun e => n ⟨_,congrArg Subtype.val e.symm⟩)
  have u := mid _ m pos
  have left : H.StraightAt (cutPos p a.val t d w.val) a.val := by
    refine ⟨i,t,s.retained L (g.disk.verts L.1).2.2,s.first,?_⟩
    rw [cutPos.old _ _ _ (s.xt li) (s.xd li),cutPos.old _ _ _ (s.xt a.property) (s.xd a.property),
      cutPos.tip _ _ _ s.td]
    exact u
  have right : H.StraightAt (cutPos p a.val t d w.val) d := by
    refine ⟨t,j,s.last,s.duplicate R,?_⟩
    rw [cutPos.tip _ _ _ s.td,cutPos.dup,cutPos.old _ _ _ (s.xt rj) (s.xd rj),← hij]
    exact u.rev
  have s' := s.placed g
  obtain ⟨a1,a2⟩ := left.count s'
  obtain ⟨d1,d2⟩ := right.count s'
  have sum := s.sum_valence g f n
  exact ⟨a2 (by omega),d2 (by omega)⟩

lemma old_flat {i : D.V} (n : i.val ≠ a.val) (h : D.FlatPoint p i.val) :
    H.FlatPoint (cutPos p a.val t d w.val) i.val := by
  obtain ⟨b,k,sup,r⟩ := h
  have hi := cutPos.old p a.val w.val (s.xt i.property) (s.xd i.property)
  have id' := s.xd i.property
  have it := s.xt i.property
  refine ⟨b,by rwa [hi],sup.pull (s.seam g) (s.down_old g i),?_⟩
  rintro j (e|e)
  · rcases s.free_cases e with ⟨l,_⟩|⟨l,_⟩|⟨u,m,l⟩
    · exact (n l).elim
    · exact (it l).elim
    have hj := (s.disk.verts m.1).2.1
    have eq : i.val = u := by unfold send at l;split at l <;> grind
    subst u
    rw [hi,cutPos.old _ _ _ (s.xt hj) (s.xd hj)]
    exact r (.inl m)
  rcases s.free_cases e with ⟨_,l⟩|⟨_,l⟩|⟨u,m,rfl⟩
  · exact (it l).elim
  · exact (id' l).elim
  rw [hi,s.renamed (s.disk.verts m.1).1]
  exact r (.inr m)

end Change
end GP.Poly
end

/-! We remember which vertices are genuine marks. All other vertices
are removable, apart from a possible tip at the beginning of the
remaining cut. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H : Poly I} {p : I → Plane} {a : D.V}
    {t d i j : I} {w z : D.X} {v : H.X} {M : Set D.X}

structure Ready (D : Poly I) (p : I → Plane) (a : D.V) (z : D.X) (M : Set D.X) : Prop where
  mark : ∀ x ∈ M, Corner x.val
  side : ∀ i : D.V, i ≠ a → D.mark i ∉ M → D.FlatPoint p i.val
  tip : D.mark a ∉ M → D.Cusp p a z

structure Padded (D : Poly I) (p : I → Plane) (M : Set D.X) : Prop where
  mark : ∀ x ∈ M, Corner x.val
  side : ∀ i : D.V, D.mark i ∉ M → D.FlatPoint p i.val

namespace Change
variable (s : Change D H p a.val d t d w.val) (g : D.Placed p)
    (h : Ready D p a z M)
include s g h

lemma keep_flat (f : D.Hop (basis a.val) w.val) (n : ¬Corner w.val)
    (m : w ∈ D.interval p (D.mark a) z) (b : H.V)
    (ne : b ≠ s.vertex) (miss : (s.seam g).down (H.mark b) ∉ M) :
    H.FlatPoint (cutPos p a.val t d w.val) b.val := by
  obtain ⟨i,r⟩ := b
  have label := r
  rw [s.labels,mem_insert,mem_insert] at label
  rcases label with rfl|rfl|u
  · exact (ne rfl).elim
  · rw [s.down_dup g r] at miss
    exact (s.open_cusp g (h.tip miss) m f n).2
  rw [s.down_old g ⟨i,u⟩] at miss
  by_cases eq : i = a.val
  · subst i
    exact (s.open_cusp g (h.tip miss) m f n).1
  exact s.old_flat g (i := ⟨i,u⟩) eq
    (h.side _ (fun e => eq (congrArg Subtype.val e)) miss)

lemma advance (f : D.Clear p (D.mark a) z) (m : D.OpenSeg p (D.mark a) z w)
    (k : D.Hop (basis a.val) w.val)
    (hv : (s.seam g).down v = z)
    (eq : H.intrinsic (cutPos p a.val t d w.val) (H.mark s.vertex) v = D.intrinsic p w z) :
    Ready H (cutPos p a.val t d w.val) s.vertex v ((s.seam g).down ⁻¹' M) :=
  ⟨fun x r => (s.corners g k (f _ m) x).mpr (.inl (h.mark _ r)),
    s.keep_flat g h k (f _ m) m.1, fun _ => s.cusp g f m hv eq⟩

lemma stop (k : D.Hop (basis a.val) w.val) (n : ¬Corner w.val)
    (m : w = z) :
    Padded H (cutPos p a.val t d w.val) ((s.seam g).down ⁻¹' insert z M) := by
  subst z
  refine ⟨fun x hx => (s.corners g k n x).mpr ?_,?_⟩
  · exact (Set.mem_insert_iff.mp hx).symm.imp (h.mark _) id
  intro b miss
  rw [Set.mem_preimage,Set.mem_insert_iff,not_or] at miss
  exact s.keep_flat g h k n (g.disk.conn.finish _ _ _) b
    (fun e => miss.1 (e.symm ▸ s.down_tip g)) miss.2

end Change

def CutResult (D : Poly I) (p : I → Plane) (a : D.V) (z : D.X) (M : Set D.X) :=
  ∃ (H : Poly I) (q : I → Plane) (s : SeamMap D p H q),
    (∀ x, x ∉ D.interval p (D.mark a) z → s.Single x) ∧
    H.Padded q (s.down ⁻¹' insert z M)

lemma Change.resume (s : Change D H p a.val d t d w.val) (g : D.Placed p)
    (f : D.Clear p (D.mark a) z) (m : D.OpenSeg p (D.mark a) z w)
    (h : D.Hop (basis a.val) w.val) (hv : (s.seam g).down v = z)
    (eq : H.intrinsic (cutPos p a.val t d w.val) (H.mark s.vertex) v = D.intrinsic p w z)
    (tail : H.CutResult (cutPos p a.val t d w.val) s.vertex v ((s.seam g).down ⁻¹' M)) :
    D.CutResult p a z M := by
  obtain ⟨P,q,l,out,pad⟩ := tail
  have k : ∀ x, x ∉ D.interval p (D.mark a) w → (s.seam g).Single x :=
    fun _ hx => s.outside g h (f _ m) hx
  have un : (s.seam g).Single z := by
    apply k
    intro e
    have left := g.disk.conn.order e
    have d : D.intrinsic p (D.mark a) w + D.intrinsic p w z = _ := m.1
    linarith only [left,m.2.2,d]
  refine ⟨P,q,(s.seam g).comp l,?_,?_⟩
  · intro x nx
    refine SeamMap.single_comp (k _ (fun e => nx (g.disk.conn.first m.1 e).1)) ?_
    intro y e
    apply out
    intro r
    apply nx
    rw [← e]
    exact (g.disk.conn.last m.1 ((s.seam g).segment (s.down_tip g) hv eq r)).1
  have e : ((s.seam g).comp l).down ⁻¹' insert z M =
      l.down ⁻¹' insert v ((s.seam g).down ⁻¹' M) := by
    ext x
    simp only [SeamMap.comp,Function.comp_apply,Set.mem_preimage,Set.mem_insert_iff]
    exact or_congr ⟨fun h => un _ _ h hv,fun h => h.symm ▸ hv⟩ Iff.rfl
  rwa [e]

end GP.Poly
end

/-! Following the whole clear segment. The finite supply of fresh names
is chosen once, before the first crossing. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane} {a : D.V}
    {z : D.X} {M : Set D.X}

lemma two_new (h : D.V.card + 2 ≤ Fintype.card I) :
    ∃ t d, t ≠ d ∧ t ∉ D.V ∧ d ∉ D.V := by
  have c : 1 < D.Vᶜ.card := by rw [card_compl];omega
  obtain ⟨t,m,d,n,td⟩ := one_lt_card.mp c
  exact ⟨_,_,td,mem_compl.mp m,mem_compl.mp n⟩

theorem Ready.run {D : Poly I} {p : I → Plane} {a : D.V}
    {z : D.X} {M : Set D.X} (h : Ready D p a z M) (g : D.Placed p) (f : D.Clear p (D.mark a) z)
    (n : ¬Corner z.val) (r : ¬D.OnRim z.val)
    (size : D.V.card + 2 * ((D.crossings p a z).card + 1) ≤ Fintype.card I) :
    D.CutResult p a z M := by
  obtain ⟨t,d,td,nt,nd⟩ := two_new (D := D) (by omega)
  by_cases k : D.Hop (basis a.val) z.val
  · obtain ⟨H,s⟩ := g.incise k n r td nt nd
    exact ⟨_,_,s.seam g,fun _ => s.outside g k n,s.stop g h k n rfl⟩
  obtain ⟨w,m,b,fr,e⟩ := g.exit_star f k
  obtain ⟨H,s⟩ := g.incise b (f _ m) fr td nt nd
  obtain ⟨v,hv,eq,cl,co,rim⟩ := s.suffix g f m b
  have lt := s.progress g f m b k e hv eq
  have count : H.V.card = D.V.card + 2 := by
    rw [s.labels,card_insert_of_notMem (by simp [td,nt]),card_insert_of_notMem nd]
  apply s.resume g f m b hv eq
  exact Ready.run (s.advance g h f m b hv eq) (s.placed g) cl (co n) (rim r) (by omega)
termination_by (D.crossings p a z).card
decreasing_by exact lt

def Spare (D : Poly I) := D.V.card + 2 * (D.V.card * D.V.card + 1) ≤ Fintype.card I

lemma Spare.capacity (size : D.Spare) (g : D.Disk) (a : D.V) (p : I → Plane) (z : D.X) :
    D.V.card + 2 * ((D.crossings p a z).card + 1) ≤ Fintype.card I := by
  have sub : D.crossings p a z ⊆ D.V ×ˢ D.V := by
    rintro ⟨i,j⟩ e
    obtain ⟨l,r,_⟩ := g.verts (mem_crossings.mp e).1
    exact mem_product.mpr ⟨l,r⟩
  have le := card_le_card sub
  rw [card_product] at le
  unfold Spare at size
  omega

def vertices (D : Poly I) : Set D.X := {x | Corner x.val}

theorem Placed.run (g : D.Placed p) (size : D.Spare) (f : D.Clear p (D.mark a) z)
    (n : ¬Corner z.val) : D.CutResult p a z D.vertices := by
  have cap := size.capacity g.disk a p z
  by_cases e : D.OnRim z.val
  · obtain ⟨x,y,free,pos⟩ := e
    obtain ⟨t,d,td,nt,nd⟩ := two_new (D := D) (by omega)
    obtain ⟨H,s⟩ := g.insert_on_side free pos n td nt nd
    let i : D.V := ⟨x,(g.disk.verts free.1).1⟩
    have k : D.Hop (basis i.val) z.val := ⟨_,cellE free.1,by simp [i],pos⟩
    have s' : Change D H p i.val y t d z.val := s
    refine ⟨_,_,s'.seam g,fun u _ => s'.everywhere g k n (s'.xd (g.disk.verts free.1).2.1) u,?_,?_⟩
    · intro u m
      exact (s'.corners g k n _).mpr (Set.mem_insert_iff.mp m).symm
    intro j miss
    exact (miss (Set.mem_insert_iff.mpr ((s'.corners g k n _).mp ⟨j.val,rfl⟩).symm)).elim
  have h : Ready D p a z D.vertices :=
    ⟨fun _ m => m,fun i _ q => (q ⟨i.val,rfl⟩).elim,fun q => (q ⟨a.val,rfl⟩).elim⟩
  exact h.run g f n e cap

end GP.Poly
end
