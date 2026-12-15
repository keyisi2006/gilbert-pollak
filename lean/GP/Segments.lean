module

public import GP.Trees

/-!
# 直段、子区域和切缝映射

内在距离等于展开端点的欧氏距离时，每个中间距离都唯一确定一个点。
切缝映射保留展开坐标，粘回两岸不会增加距离。
-/

@[expose] public section

/-!
## An edge separating two points, adjacent to at least one of them
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh
variable [Fintype I] {u v w : Wt I}

lemma Hinge.left (h : Hinge L R a b) (m : u ∈ simplex {a,b}) : L.At u :=
  at_simplex (cellE h.l.free.1) m

lemma Hinge.right (h : Hinge L R a b) (m : u ∈ simplex {a,b}) : R.At u :=
  at_simplex (cellE (by rw [Sym2.eq_swap];exact h.r.free.1)) m

omit [Fintype I] in
lemma Disk.ear_meet (g : D.Disk) (f : D.Free a b) (z : c ∉ D.V) :
    Hinge D (tri a b c) a b := by
  obtain ⟨x,y,ne⟩ := g.verts f.1
  have bc : b ≠ c := fun t => z (t ▸ y)
  have ca : c ≠ a := fun t => z (t.symm ▸ x)
  refine ⟨g.reroot f,?_,?_⟩
  · rw [tri_cycle]
    exact triangle bc ca ne
  · intro i l r
    simp at r
    grind

lemma old_ear (g : D.Disk) (e : s(a,b) ∈ D.E) (nz : c ∉ D.V) (h : D.At u)
    (l : (tri a b c).At u) : u ∈ simplex {a,b} := by
  obtain ⟨x,y,ne⟩ := g.verts e
  have bc : b ≠ c := fun t => nz (t ▸ y)
  have ca : c ≠ a := fun t => nz (t.symm ▸ x)
  apply simplex_inter (g.support h) ((at_tri ne bc ca).mp l)
  intro i k m
  simp at m ⊢
  grind

def NearSide (D : Poly I) (a b : I) (u : Wt I) :=
  ∀ w, w ∈ simplex {a,b} → D.Hop u w

def Divider (D : Poly I) (u v : Wt I) :=
  ∃ L R a b, Hinge L R a b ∧ D = L ⊔ R ∧ L.At u ∧ ¬ R.At u ∧ R.At v ∧ ¬ L.At v ∧
    (D.NearSide a b u ∨ D.NearSide a b v)

lemma NearSide.sub (m : D.NearSide a b u) (h : D ≤ L) : L.NearSide a b u :=
  fun w j => (m w j).sub h

lemma Divider.symm (h : D.Divider u v) : D.Divider v u := by
  obtain ⟨L,R,a,b,m,rfl,l,y,r,x,g⟩ := h
  exact ⟨_,_,_,_,m.symm,sup_comm _ _,r,x,l,y,
    g.symm.imp (fun e w h => e _ (by rwa [pair_comm])) (fun e w h => e _ (by rwa [pair_comm]))⟩

lemma old_new (g : D.Disk) (f : D.Free a b) (nz : c ∉ D.V)
    (l : D.At u) (r : (tri a b c).At v) (z : ¬D.At v)
    (bad : ¬ (D ⊔ tri a b c).Hop u v) : (D ⊔ tri a b c).Divider u v := by
  have h := g.ear_meet f nz
  have nears (w) (hw : (tri a b c).At w) : (D ⊔ tri a b c).Hop v w :=
    (hop_full h.r.disk (cellT (by simp)) r hw).sub le_sup_right
  refine ⟨_,_,_,_,h,rfl,l,?_,r,z,Or.inr (fun _ m => nears _ (h.right m))⟩
  intro t
  exact bad ((hop_full h.r.disk (cellT (by simp)) t r).sub le_sup_right)

lemma Hinge.extend (h : Hinge L R a b) (f : L.Free x y) (ne : (x,y) ≠ (a,b))
    (nz : z ∉ (L ⊔ R).V) (l : L.At u) (y' : ¬ R.At u) (r : R.At v) (x' : ¬ L.At v)
    (near : (L ⊔ R).NearSide a b u ∨ (L ⊔ R).NearSide a b v) :
    ((L ⊔ R) ⊔ tri x y z).Divider u v := by
  refine ⟨_,_,_,_,h.adjoin f ne nz,by ac_rfl,l.sub le_sup_left,y',r,?_,
    near.imp (fun e => e.sub le_sup_left) (fun e => e.sub le_sup_left)⟩
  intro inL
  rcases at_sup.mp inL with old|new
  · exact x' old
  have j := old_ear h.total (mem_union_left _ f.1) nz (r.sub le_sup_right) new
  exact x' (at_simplex (cellE f.1) j)

theorem Disk.divider (g : D.Disk) (l : D.At u) (r : D.At v) (bad : ¬D.Hop u v) :
    D.Divider u v := by
  obtain ⟨_,_,t⟩ := g
  induction t with
  | edge ne => exact (bad (hop_full (Grows.edge ne).disk (cellE (by simp)) l r)).elim
  | @ear H _ _ x y z t e _ fresh ih =>
    by_cases a : H.At u
    · by_cases b : H.At v
      · obtain ⟨L,R,i,j,h,rfl,l,y',r,x',near⟩ := ih a b (fun t => bad (t.sub le_sup_left))
        rcases h.side e with ⟨g,ne⟩|⟨g,ne⟩
        · exact h.extend g ne fresh l y' r x' near
        · rw [sup_comm L R] at fresh ⊢
          apply Divider.symm
          exact h.symm.extend g ne fresh r x' l y' (by
            rw [sup_comm]
            exact near.symm.imp (fun e w h => e _ (by rwa [pair_comm]))
              (fun e w h => e _ (by rwa [pair_comm])))
      exact old_new t.disk e fresh a ((at_sup.mp r).resolve_left b) b bad
    have m := (at_sup.mp l).resolve_left a
    by_cases b : H.At v
    · apply Divider.symm
      apply old_new t.disk e fresh b m a
      rintro ⟨F,h,q,k⟩
      exact bad ⟨_,h,k,q⟩
    exact (bad ((hop_full (t.disk.ear_meet e fresh).r.disk (cellT (by simp)) m
      ((at_sup.mp r).resolve_left b)).sub le_sup_right)).elim

end GP.Poly
end

/-!
## Subintervals, connectedness and crossing a seam
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Filter Topology
variable [Fintype I] {p : I → Plane} {x y z w : D.X}

theorem closed_at (H : Poly I) : IsClosed {x : D.X | H.At x.val} := by
  have eq : {x : D.X | H.At x.val} =
      ⋃ F ∈ H.cells, {x : D.X | x.val ∈ simplex F} := by
    ext x
    simp [At,Hop]
  rw [eq]
  exact isClosed_biUnion_finset fun i _ =>
    (compact_simplex i).isClosed.preimage continuous_subtype_val

namespace Conn
variable (g : D.Conn)
include g

lemma start (p : I → Plane) (x y : D.X) : x ∈ D.interval p x y := by
  change D.intrinsic p x x + _ = _
  rw [(g.laws p).refl,zero_add]

lemma finish (p : I → Plane) (x y : D.X) : y ∈ D.interval p x y :=
  g.reverse_interval (g.start p y x)

lemma first (h : z ∈ D.interval p x y) (a : w ∈ D.interval p x z) :
    w ∈ D.interval p x y ∧ z ∈ D.interval p w y := by
  have l := g.laws p
  unfold interval at h a ⊢
  simp only [Set.mem_ofPred_eq] at h a ⊢
  constructor <;> linarith only [a,h,l.tri w z y,l.tri x w y]

lemma last (h : z ∈ D.interval p x y) (a : w ∈ D.interval p z y) :
    w ∈ D.interval p x y ∧ z ∈ D.interval p x w := by
  obtain ⟨i,j⟩ := g.first (g.reverse_interval h) (g.reverse_interval a)
  exact ⟨g.reverse_interval i,g.reverse_interval j⟩

lemma order (h : z ∈ D.interval p x y) :
    D.intrinsic p x z ≤ D.intrinsic p x y := by
  change D.intrinsic p x z + D.intrinsic p z y = _ at h
  exact le_add_of_nonneg_right ((g.laws p).nn z y) |>.trans_eq h

lemma distance (h : z ∈ D.interval p x y) :
    D.intrinsic p z y = D.intrinsic p x y - D.intrinsic p x z := by
  change D.intrinsic p x z + D.intrinsic p z y = _ at h
  rw [(g.laws p).symm z y]
  exact (g.laws p).symm y z |>.trans (eq_sub_of_add_eq' h)

lemma on_slice (h : z ∈ D.interval p x y) {t : ℝ} (t0 : 0 ≤ t)
    (le : t ≤ D.intrinsic p x z) :
    ∃ w ∈ D.interval p x y, w ∈ D.interval p x z ∧ D.intrinsic p x w = t := by
  obtain ⟨w,a,b⟩ := g.slice t0 le
  have m : w ∈ D.interval p x z := by
    change D.intrinsic p x w + _ = _
    rw [a,b,add_sub_cancel]
  exact ⟨_,(g.first h m).1,m,a⟩

end Conn

namespace Placed
variable (s : D.Placed p)
include s

lemma positive_dist (ne : x ≠ y) : 0 < D.intrinsic p x y :=
  lt_of_le_of_ne ((s.disk.conn.laws p).nn _ _) (fun h => ne (s.separated h.symm))

lemma meet_closed {U V : Set D.X} (u : IsClosed U) (v : IsClosed V)
    (cov : D.interval p x y ⊆ U ∪ V) (atX : x ∈ U) (hv : (D.interval p x y ∩ V).Nonempty) :
    (D.interval p x y ∩ (U ∩ V)).Nonempty := by
  have g : D.Conn := s.disk.conn
  obtain ⟨z,⟨m,n⟩,least⟩ := ((g.compact_interval p x y).inter_right v).exists_isMinOn hv
    (g.continuous_left p x).continuousOn
  refine ⟨z,m,?_,n⟩
  by_contra out
  have ne : x ≠ z := fun h => out (h ▸ atX)
  have pos := s.positive_dist ne
  obtain ⟨ε,pe,near⟩ := s.ball z (P := fun j => j ∈ Uᶜ) (u.isOpen_compl.mem_nhds out)
  let t := min (ε/2) (D.intrinsic p x z)
  have pt : 0 < t := lt_min (by linarith) pos
  have td : t < ε := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨w,a,b,c⟩ := g.on_slice m (sub_nonneg.mpr (min_le_right _ _ : t ≤ _))
    (sub_le_self _ pt.le)
  have h : D.intrinsic p z w = t := by
    rw [(g.laws p).symm,g.distance b,c]
    ring
  have vw : w ∈ V := (cov a).resolve_left (near w (h.trans_lt td))
  exact (c.trans_lt (sub_lt_self _ pt)).not_ge (least ⟨a,vw⟩)

theorem connected (x y : D.X) : IsPreconnected (D.interval p x y) := by
  apply isPreconnected_closed_iff.mpr
  intro U V hu hv cov a b
  rcases cov (s.disk.conn.start p x y) with u|v
  · exact s.meet_closed hu hv cov u b
  · rw [Set.inter_comm U V]
    rw [Set.union_comm] at cov
    exact s.meet_closed hv hu cov v a

lemma seam (h : Hinge L R a b) (e : D = L ⊔ R) (l : L.At x.val) (r : R.At y.val) :
    ∃ z ∈ D.interval p x y, z.val ∈ simplex {a,b} := by
  have g : D.Conn := s.disk.conn
  obtain ⟨w,z,i,j⟩ := isPreconnected_closed_iff.mp (s.connected x y) _ _
    (closed_at L) (closed_at R) (fun u _ => at_sup.mp (show (L ⊔ R).At u.val from e ▸ u.property))
    ⟨_,g.start p x y,l⟩ ⟨_,g.finish p x y,r⟩
  exact ⟨w,z,h.both i j⟩

end Placed

end GP.Poly
end

/-!
## Straight intervals have exactly one point at each radius
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Family
variable [Fintype I] {p : I → Plane} {x y z w u v : D.X}

lemma Direct.line (f : D.Direct p x y) (s : D.Placed p)
    (m : z ∈ D.interval p x y) :
    D.proj p z = D.proj p x + D.intrinsic p x z • heading (D.proj p y - D.proj p x) := by
  by_cases ne : x = y
  · subst y
    have e := (s.disk.conn.order m).trans_eq ((s.disk.conn.laws p).refl _)
    have h := le_antisymm e ((s.disk.conn.laws p).nn _ _)
    rw [h,zero_smul,add_zero,s.separated h]
  exact (sub_eq_iff_eq_add'.mp (f.station s.disk.conn m (s.positive_dist ne)))

lemma Direct.between (f : D.Direct p x y) (s : D.Placed p)
    (a : u ∈ D.interval p x y) (b : z ∈ D.interval p x y) (c : v ∈ D.interval p x y)
    (lo : D.intrinsic p x u ≤ D.intrinsic p x z)
    (hi : D.intrinsic p x z ≤ D.intrinsic p x v) :
    ∃ t : Interval, D.proj p z = mix (D.proj p u) (D.proj p v) t.val := by
  rw [f.line s a,f.line s b,f.line s c]
  have ex : ∃ t : Interval, D.intrinsic p x z - D.intrinsic p x u =
      t.val * (D.intrinsic p x v - D.intrinsic p x u) := by
    rcases (lo.trans hi).eq_or_lt with eq|lt
    · exact ⟨⟨0,le_rfl,zero_le_one⟩,by simp [le_antisymm lo (hi.trans eq.ge)]⟩
    let t := (D.intrinsic p x z - D.intrinsic p x u) / (D.intrinsic p x v - D.intrinsic p x u)
    have p1 := sub_pos.mpr lt
    exact ⟨⟨t,div_nonneg (sub_nonneg.mpr lo) p1.le,(div_le_one p1).mpr (sub_le_sub_right hi _)⟩,
      (div_mul_cancel₀ _ p1.ne').symm⟩
  obtain ⟨t,h⟩ := ex
  refine ⟨t,?_⟩
  rw [mix,add_sub_add_left_eq_sub,← sub_smul,smul_smul,← h,sub_smul]
  abel

lemma Placed.first_gate (s : D.Placed p) (h : Hinge L R a b) (e : D = L ⊔ R)
    (z0 : z ∈ D.interval p x y) (w0 : w ∈ D.interval p x y)
    (l : L.At z.val) (r : R.At w.val) (eq : D.intrinsic p x z = D.intrinsic p x w) :
    ∃ u ∈ D.interval p x y, u.val ∈ simplex {a,b} ∧ D.intrinsic p x u ≤ D.intrinsic p x z := by
  have hx : (L ⊔ R).At x.val := e ▸ x.property
  rcases at_sup.mp hx with left|right
  · obtain ⟨u,hu,t⟩ := s.seam h e left r
    exact ⟨_,(s.disk.conn.first w0 hu).1,t,(s.disk.conn.order hu).trans_eq eq.symm⟩
  · obtain ⟨u,hu,t⟩ := s.seam h e l right
    have m := s.disk.conn.reverse_interval hu
    exact ⟨_,(s.disk.conn.first z0 m).1,t,s.disk.conn.order m⟩

lemma Placed.no_gap (s : D.Placed p) (f : D.Direct p x y) (h : Hinge L R a b) (e : D = L ⊔ R)
    (z0 : z ∈ D.interval p x y) (w0 : w ∈ D.interval p x y)
    (l : L.At z.val) (r : R.At w.val) (eq : D.intrinsic p x z = D.intrinsic p x w)
    (near : D.NearSide a b z.val) : R.At z.val := by
  have g : D.Conn := s.disk.conn
  have l0 := g.reverse_interval z0
  have r0 := g.reverse_interval w0
  have eq' : D.intrinsic p y z = D.intrinsic p y w := by
    rw [(g.laws p).symm y z,(g.laws p).symm y w,g.distance z0,g.distance w0,eq]
  obtain ⟨u,hu,mu,lo⟩ := s.first_gate h e z0 w0 l r eq
  obtain ⟨v,hv,mv,up⟩ := s.first_gate h e l0 r0 l r eq'
  have hi : D.intrinsic p x z ≤ D.intrinsic p x v := by
    rw [(g.laws p).symm x z,(g.laws p).symm x v,g.distance l0,g.distance hv]
    exact sub_le_sub_left up _
  obtain ⟨t,proj⟩ := f.between s hu z0 (g.reverse_interval hv) lo hi
  have p0 := blend_mem mu mv t
  have same := s.injective (near _ p0) (p := p) (by rw [dev_blend]; exact proj)
  exact h.right (same ▸ p0)

/-- This works even if the developed straight segment runs through
marked vertices or traverses a region covered more than once by the disk. -/
theorem Direct.unique (f : D.Direct p x y) (s : D.Placed p)
    (z0 : z ∈ D.interval p x y) (w0 : w ∈ D.interval p x y)
    (eq : D.intrinsic p x z = D.intrinsic p x w) : z = w := by
  by_cases h : D.Hop z.val w.val
  · have e : D.proj p z = D.proj p w := by rw [f.line s z0, f.line s w0,eq]
    exact Subtype.ext (s.injective h e)
  obtain ⟨L,R,a,b,k,ee,l,i,r,j,m|m⟩ := s.disk.divider z.property w.property h
  · exact (i (s.no_gap f k ee z0 w0 l r eq m)).elim
  · exact (j (s.no_gap f k.symm (ee.trans (sup_comm _ _)) w0 z0 r l eq.symm
      (fun w h => m _ (by rwa [pair_comm])))).elim

end GP.Poly
end

/-!
## Restriction and interpolation of a straight interval
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Family Filter Topology
variable [Fintype I] {p : I → Plane} {x y z w u v : D.X}

lemma Direct.earlier (f : D.Direct p x y) (s : D.Placed p)
    (a : u ∈ D.interval p x y) (b : v ∈ D.interval p x y)
    (le : D.intrinsic p x u ≤ D.intrinsic p x v) :
    u ∈ D.interval p x v ∧ v ∈ D.interval p u y := by
  have g : D.Conn := s.disk.conn
  obtain ⟨k,hk,m,e⟩ := g.on_slice b ((g.laws p).nn x u) le
  have eq := f.unique s hk a e
  subst k
  exact ⟨m,(g.first b m).2⟩

lemma Direct.ordered (f : D.Direct p x y) (s : D.Placed p)
    (a : u ∈ D.interval p x y) (b : v ∈ D.interval p x y) :
    u ∈ D.interval p x v ∨ v ∈ D.interval p x u :=
  (le_total _ _).imp (fun e => (f.earlier s a b e).1) (fun e => (f.earlier s b a e).1)

lemma Direct.subset (f : D.Direct p x y) (s : D.Placed p)
    (a : u ∈ D.interval p x y) (b : v ∈ D.interval p x y) :
    D.interval p u v ⊆ D.interval p x y := by
  intro z h
  have g : D.Conn := s.disk.conn
  rcases f.ordered s a b with e|e
  · exact (g.first b (g.last e h).1).1
  · exact (g.first a (g.last e (g.reverse_interval h)).1).1

lemma Clear.sub (h : D.Clear p x y) (s : D.Placed p)
    (a : u ∈ D.interval p x y) (b : v ∈ D.interval p x y) : D.Clear p u v := by
  have f := h.direct s
  have g : D.Conn := s.disk.conn
  have step {u v} (a : u ∈ D.interval p x y) (b : v ∈ D.interval p x y)
      (e : u ∈ D.interval p x v) : D.Clear p u v := by
    rintro z ⟨m,l,r⟩
    have n := g.last e m
    have k := g.first b n.1
    apply h z
    refine ⟨k.1,?_,?_⟩
    · rw [← show D.intrinsic p x u + D.intrinsic p u z = _ from n.2]
      exact add_pos_of_nonneg_of_pos ((g.laws p).nn _ _) l
    · rw [← show D.intrinsic p z v + D.intrinsic p v y = _ from k.2]
      exact add_pos_of_pos_of_nonneg r ((g.laws p).nn _ _)
  rcases f.ordered s a b with e|e
  · exact step a b e
  · exact (step b a e).reverse g

lemma Hop.direct (g : D.Conn) (h : D.Hop x.val y.val) (p : I → Plane) :
    D.Direct p x y := g.connected.same_cell _ (shared.mpr h)

lemma in_segment (g : D.Conn) {F : Finset I} (cell : F ∈ D.cells)
    (a : x.val ∈ simplex F) (b : y.val ∈ simplex F) (t : Interval) (p : I → Plane) :
    ∃ z ∈ D.interval p x y, z.val = blend x.val y.val t.val ∧
      D.intrinsic p x z = t.val * D.intrinsic p x y := by
  have m := blend_mem a b t
  let w : D.X := ⟨_,at_simplex cell m⟩
  have l : D.intrinsic p x w = euclid (D.proj p x) (D.proj p w) :=
    Hop.direct g ⟨F,cell,a,m⟩ p
  have r : D.intrinsic p w y = euclid (D.proj p w) (D.proj p y) :=
    Hop.direct g ⟨F,cell,m,b⟩ p
  have h : D.intrinsic p x y = euclid (D.proj p x) (D.proj p y) :=
    Hop.direct g ⟨F,cell,a,b⟩ p
  have eq : D.proj p w = mix (D.proj p x) (D.proj p y) t.val := dev_blend _ _ _ _
  refine ⟨w,?_,rfl,?_⟩
  · change D.intrinsic p x w + _ = _
    rw [l,r,h,eq]
    exact mix_split _ _ t.property.1 t.property.2
  · rw [l,h,eq,interp_left _ _ t.property.1]

theorem Placed.in_cell (s : D.Placed p) {F : Finset I}
    (cell : F ∈ D.cells) (a : x.val ∈ simplex F) (b : y.val ∈ simplex F)
    (h : z ∈ D.interval p x y) : z.val ∈ simplex F := by
  have f : D.Direct p x y := Hop.direct s.disk.conn ⟨F,cell,a,b⟩ p
  by_cases eq : x = y
  · subst y
    have le := (s.disk.conn.order h).trans_eq ((s.disk.conn.laws p).refl _)
    exact (s.separated (le_antisymm le ((s.disk.conn.laws p).nn _ _))) ▸ a
  have pos := s.positive_dist eq
  let t : Interval := ⟨D.intrinsic p x z / D.intrinsic p x y,
    div_nonneg ((s.disk.conn.laws p).nn _ _) pos.le,(div_le_one pos).mpr (s.disk.conn.order h)⟩
  obtain ⟨w,m,n,e⟩ := in_segment s.disk.conn cell a b t p
  have same := f.unique s m h (e.trans (div_mul_cancel₀ _ pos.ne'))
  subst w
  rw [n]
  exact blend_mem a b t

end GP.Poly
end

/-!
## Metric convexity of either side of a hinge
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Family
variable [Fintype I] {p : I → Plane} {x y z : D.X}

/-- An embedded subcomplex containing the complete interval between
each pair of its points. -/
structure Holds (D : Poly I) (p : I → Plane) (H : Poly I) : Prop where
  sub : H ≤ D
  keep : ∀ ⦃x y : D.X⦄, H.At x.val → H.At y.val →
    ∀ ⦃z⦄, z ∈ D.interval p x y → H.At z.val

lemma Holds.self (D : Poly I) (p : I → Plane) : Holds D p D :=
  ⟨le_rfl,fun _ _ _ _ z _ => z.property⟩

lemma Holds.seam (s : D.Placed p) (h : Hinge L R a b) (mem : Holds D p (L ⊔ R))
    (l : L.At x.val) (r : R.At y.val) :
    ∃ z ∈ D.interval p x y, z.val ∈ simplex {a,b} := by
  have g : D.Conn := s.disk.conn
  obtain ⟨w,z,i,j⟩ := isPreconnected_closed_iff.mp (s.connected x y) _ _
    (closed_at L) (closed_at R) (fun u e =>
      at_sup.mp (mem.keep (l.sub le_sup_left) (r.sub le_sup_right) e))
    ⟨_,g.start p x y,l⟩ ⟨_,g.finish p x y,r⟩
  exact ⟨w,z,h.both i j⟩

lemma Holds.left (s : D.Placed p) (h : Hinge L R a b) (mem : Holds D p (L ⊔ R)) :
    Holds D p L := by
  have sub : L ≤ D := le_trans le_sup_left mem.sub
  refine ⟨sub,?_⟩
  intro x y l r z m
  by_contra no
  have g : D.Conn := s.disk.conn
  have q := (at_sup.mp (mem.keep (l.sub le_sup_left) (r.sub le_sup_left) m)).resolve_left no
  obtain ⟨u,n,mu⟩ := mem.seam s h l q
  obtain ⟨v,o,mv⟩ := mem.seam s h r q
  have mid := (g.last (g.first m n).2 (g.reverse_interval o)).2
  exact no (h.left (s.in_cell (cells_sub sub (cellE h.l.free.1)) mu mv mid))

lemma Hinge.left_holds (s : D.Placed p) (h : Hinge L R a b) (e : D = L ⊔ R) :
    Holds D p L := Holds.left s h (by rw [← e];exact Holds.self _ _)

lemma Hinge.hop (h : Hinge L R a b) (e : D = L ⊔ R)
    {u v : Wt I} (m : D.Hop u v) (l : L.At u) (r : L.At v) : L.Hop u v := by
  rw [e] at m
  rcases hop_sup.mp m with f|f
  · exact f
  · exact ⟨_,cellE h.l.free.1,h.both l f.left,h.both r f.right⟩

lemma Hinge.in_route (s : D.Placed p) (h : Hinge L R a b) (e : D = L ⊔ R)
    {n : ℕ} {c : ℝ} (path : D.tiles.Route (D.proj p) x y n c)
    (exactCost : D.intrinsic p x y = c) (l : L.At x.val) (r : L.At y.val) :
    L.cost p x.val y.val ≤ c := by
  have g : D.Conn := s.disk.conn
  have k : L.Conn := h.l.disk.conn
  induction path with
  | nil => exact (k.refl p l).le
  | @step z w _ k0 old sh ih =>
    have m : D.intrinsic p z w = euclid (D.proj p z) (D.proj p w) :=
      g.connected.same_cell _ sh
    have zx : D.intrinsic p x z ≤ k0 := old.le
    have v : z ∈ D.interval p x w := by
      change D.intrinsic p x z + D.intrinsic p z w = D.intrinsic p x w
      exact le_antisymm ((add_le_add zx m.le).trans_eq exactCost.symm) ((g.laws p).tri _ _ _)
    have z0 := (h.left_holds s e).keep l r v
    have e0 : D.intrinsic p x z = k0 := by
      apply add_right_cancel (b := D.intrinsic p z w)
      rw [show D.intrinsic p x z + D.intrinsic p z w = _ from v,exactCost,m]
    exact (k.tri p l z0 r).trans (add_le_add (ih e0 z0)
      (k.hop p (h.hop e (shared.mp sh) z0 r)).le)

theorem Hinge.dist (s : D.Placed p) (h : Hinge L R a b) (e : D = L ⊔ R)
    (l : L.At x.val) (r : L.At y.val) : L.cost p x.val y.val = D.intrinsic p x y := by
  refine le_antisymm (h.in_route s e
    (D.tiles_closed.shortest (D.proj_cont p) s.disk.conn.connected x y) rfl l r) ?_
  rw [← cost_proj]
  exact h.l.disk.conn.include_cost s.disk.conn (h.left_holds s e).sub p l r

end GP.Poly
end

/-!
## Continuation on the same ray and extreme points of a cell
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh Family
variable [Fintype I] {p : I → Plane} {x y z w : D.X} {a : D.V}

lemma OpenSeg.ne (s : D.Placed p) (m : D.OpenSeg p x y z) : x ≠ z ∧ z ≠ y :=
  ⟨fun e => m.2.1.ne' (by rw [e,(s.disk.conn.laws p).refl]),
   fun e => m.2.2.ne' (by rw [e,(s.disk.conn.laws p).refl])⟩

lemma OpenSeg.reverse (m : D.OpenSeg p x y z) (g : D.Conn) : D.OpenSeg p y x z :=
  ⟨g.reverse_interval m.1,m.2.2.trans_eq ((g.laws p).symm _ _),
    m.2.1.trans_eq ((g.laws p).symm _ _)⟩

lemma Placed.cases (s : D.Placed p) (m : z ∈ D.interval p x y) :
    z = x ∨ z = y ∨ D.OpenSeg p x y z := by
  by_cases a : z = x
  · exact .inl a
  by_cases b : z = y
  · exact .inr (.inl b)
  exact .inr (.inr ⟨m,s.positive_dist (Ne.symm a),s.positive_dist b⟩)

lemma Placed.strict (s : D.Placed p) (m : z ∈ D.interval p x y)
    (a : z ≠ x) (b : z ≠ y) : D.OpenSeg p x y z :=
  ⟨m,s.positive_dist (Ne.symm a),s.positive_dist b⟩

lemma Hop.clear (s : D.Placed p) (h : D.Hop x.val y.val) : D.Clear p x y := by
  have g : D.Conn := s.disk.conn
  have f : D.Direct p x y := Hop.direct g h p
  rintro z ⟨m,xz,zy⟩ ⟨i,b⟩
  have xy : D.intrinsic p x z < D.intrinsic p x y :=
    (lt_add_of_pos_right _ zy).trans_eq m
  let t : Interval := ⟨D.intrinsic p x z / D.intrinsic p x y,
    (div_pos xz (xz.trans xy)).le,(div_lt_one (xz.trans xy)).mpr xy |>.le⟩
  have ht : t.val < 1 := (div_lt_one (xz.trans xy)).mpr xy
  obtain ⟨F,tile,a,c⟩ := h
  obtain ⟨w,hw,j,l⟩ := in_segment g tile a c t p
  have wz := f.unique s hw m (l.trans (div_mul_cancel₀ _ (xz.trans xy).ne'))
  subst w
  have eq : x.val = basis i := by
    apply corner_single
    refine ⟨a.1,a.2.1,?_⟩
    intro k out
    have low := mul_nonneg t.property.1 (c.1 k)
    have e := congrFun (j.symm.trans b) k
    rw [blend_val,basis,ite_eq_right (show k ≠ i by simpa using out)] at e
    exact le_antisymm (nonpos_of_mul_nonpos_right (by linarith only [e,low]) (sub_pos.mpr ht))
      (a.1 k)
  exact xz.ne' (by rw [show x = z from Subtype.ext (eq.trans b.symm),(g.laws p).refl])

lemma Placed.edge_clear (s : D.Placed p) {i j : D.V} (e : s(i.val,j.val) ∈ D.E) :
    D.Clear p (D.mark i) (D.mark j) :=
  Hop.clear s ⟨_,cellE e,by simp,by simp⟩

lemma Placed.shared_start (s : D.Placed p) (f : D.Clear p x y)
    (a : w ∈ D.interval p x y) (b : w ∈ D.interval p x z) (pos : 0 < D.intrinsic p x w)
    (le : D.intrinsic p x y ≤ D.intrinsic p x z) : y ∈ D.interval p x z := by
  have g : D.Conn := s.disk.conn
  have lo := g.order a
  obtain ⟨t,h1,h2⟩ := g.slice (sub_nonneg.mpr lo)
    ((sub_le_sub_right le _).trans_eq (g.distance b).symm)
  have xt : D.intrinsic p x t = D.intrinsic p x y := by
    rw [g.distance b] at h2
    linarith only [g.order a,h1,h2,(g.laws p).tri x t z,(g.laws p).tri x w t]
  have wt : w ∈ D.interval p x t := by
    change D.intrinsic p x w + _ = _
    rw [h1,xt,add_sub_cancel]
  rw [s.no_split f xt.symm pos a wt]
  exact (g.last b (show t ∈ D.interval p w z from by
    change D.intrinsic p w t + _ = _
    rw [h1,h2,add_sub_cancel])).1

lemma Placed.along (s : D.Placed p) (f : D.Clear p x y) (g : D.Direct p x z)
    (n : ¬Corner x.val) (a : 0 < D.intrinsic p x y)
    (le : D.intrinsic p x y ≤ D.intrinsic p x z)
    (eq : heading (D.proj p y - D.proj p x) = heading (D.proj p z - D.proj p x)) :
    y ∈ D.interval p x z := by
  obtain ⟨δ,pd,iso⟩ := s.local_dist x n
  let t := min (δ / 2) (D.intrinsic p x y)
  have pt : 0 < t := lt_min (by linarith) a
  have l : t ≤ D.intrinsic p x y := min_le_right _ _
  have r := l.trans le
  have small : t < δ := (min_le_left _ _).trans_lt (by linarith)
  have k : D.Conn := s.disk.conn
  obtain ⟨u,hu,_,xu⟩ := k.on_slice (k.finish p x y) pt.le l
  obtain ⟨v,hv,_,xv⟩ := k.on_slice (k.finish p x z) pt.le r
  have e : D.proj p u = D.proj p v := by
    rw [(f.direct s).line s hu,g.line s hv,xu,xv,eq]
  have uv := s.separated (show D.intrinsic p u v = 0 from by
    rw [iso _ _ (xu.trans_lt small) (xv.trans_lt small),e,euclid_laws.refl])
  subst v
  exact s.shared_start f hu hv (pt.trans_eq xu.symm) le

omit [Fintype I] in
lemma heading_smul {t : ℝ} (pos : 0 < t) (v : Plane) : heading (t • v) = heading v := by
  rw [heading,heading,norm_smul,Real.norm_of_nonneg pos.le,← mul_smul,mul_inv_rev,
    mul_assoc,inv_mul_cancel₀ pos.ne',mul_one]

omit [Fintype I] in
lemma heading_neg (v : Plane) : heading (-v) = -heading v := by
  rw [heading,heading,norm_neg,smul_neg]

lemma Direct.aim (f : D.Direct p x y) (s : D.Placed p)
    (m : z ∈ D.interval p x y) (a : 0 < D.intrinsic p x z) :
    heading (D.proj p z - D.proj p x) = heading (D.proj p y - D.proj p x) := by
  rw [f.station s.disk.conn m (a.trans_le (s.disk.conn.order m)),heading_smul a]
  have ny : D.proj p y - D.proj p x ≠ 0 := norm_pos_iff.mp
    ((a.trans_le (s.disk.conn.order m)).trans_eq f)
  conv_lhs => rw [heading,heading_norm ny,inv_one,one_smul]

end GP.Poly
end

/-!
Metric facts about closing a cut. The map from the cut region onto the
uncut region preserves the development and never increases distances.
A segment whose open part has singleton fibres can be copied to the cut
region at exactly its old length, even when both endpoints have split.
-/

noncomputable section
namespace GP.Poly
open Filter Topology
open scoped Classical
variable {I K L : Type} [Fintype I] [Fintype K] [Fintype L]
    {D : Poly I} {p : I → Plane} {H : Poly K} {q : K → Plane} {U : Poly L} {r : L → Plane}
    {x y z : D.X} {a b : H.X}

structure SeamMap (D : Poly I) (p : I → Plane) (H : Poly K) (q : K → Plane) where
  old : D.Placed p
  new : H.Placed q
  down : H.X → D.X
  onto : Function.Surjective down
  point : ∀ a, D.proj p (down a) = H.proj q a
  short : ∀ a b, D.intrinsic p (down a) (down b) ≤ H.intrinsic q a b

namespace SeamMap
variable (s : SeamMap D p H q)

def Single (x : D.X) := ∀ a b, s.down a = x → s.down b = x → a = b

def comp (g : SeamMap H q U r) : SeamMap D p U r where
  old := s.old
  new := g.new
  down := s.down ∘ g.down
  onto := s.onto.comp g.onto
  point a := (s.point _).trans (g.point a)
  short a b := (s.short _ _).trans (g.short a b)

lemma single_comp {s : SeamMap D p H q} {g : SeamMap H q U r} (h : s.Single x)
    (k : ∀ a, s.down a = x → g.Single a) : (s.comp g).Single x :=
  fun u v a b => k _ a u v rfl (h _ _ b a)

lemma cont : Continuous s.down := by
  apply continuous_iff_continuousAt.mpr
  intro v S m
  obtain ⟨δ,p0,g⟩ := s.old.ball (s.down v)
    (P := fun x => x ∈ S) m
  have k := ((s.new.disk.conn.continuous_left q v).tendsto v).eventually_lt_const
    (((s.new.disk.conn.laws _).refl _).trans_lt p0)
  change ∀ᶠ y in 𝓝 v, s.down y ∈ S
  filter_upwards [k] with y e
  exact g _ ((s.short v y).trans_lt e)

lemma isometry (h : H.Hop a.val b.val) :
    D.intrinsic p (s.down a) (s.down b) = H.intrinsic q a b := by
  apply le_antisymm (s.short _ _)
  rw [show H.intrinsic q a b = euclid _ _ from Hop.direct s.new.disk.conn h q,
    ← s.point,← s.point]
  exact s.old.disk.conn.connected.develop _ _ _

lemma near (a : H.X) (m : s.Single (s.down a)) :
    ∀ᶠ y in 𝓝 (s.down a), ∀ b, s.down b = y → H.Hop a.val b.val := by
  have k : ∀ᶠ b : H.X in 𝓝 a, H.Hop a.val b.val :=
    (H.tiles_closed.shares_nearby a).mono (fun _ e => shared.mp e)
  obtain ⟨S,h,op,t⟩ := mem_nhds_iff.mp k
  have g := (op.isClosed_compl.isCompact.image s.cont).isClosed
  have n : s.down a ∉ s.down '' Sᶜ := by
    rintro ⟨b,z,f⟩
    exact z ((m _ _ rfl f) ▸ t)
  filter_upwards [g.compl_mem_nhds n] with y e b f
  apply h
  by_contra bad
  exact e ⟨b,bad,f⟩

lemma copy_to (a : H.X) (y : D.X)
    (free : ∀ x ∈ D.interval p (s.down a) y, x ≠ y → s.Single x) :
    ∃ b, s.down b = y ∧ H.intrinsic q a b = D.intrinsic p (s.down a) y := by
  have l := s.old.disk.conn
  have k := s.new.disk.conn
  let S := {b | s.down b ∈ D.interval p (s.down a) y ∧
    H.intrinsic q a b = D.intrinsic p (s.down a) (s.down b)}
  have cp : IsCompact S := (((l.compact_interval _ _ _).isClosed.preimage s.cont).inter
    (isClosed_eq (k.continuous_left q a) ((l.continuous_left p (s.down a)).comp s.cont))).isCompact
  have m : a ∈ S := ⟨l.start _ _ _,by rw [(k.laws _).refl,(l.laws _).refl]⟩
  obtain ⟨b,⟨r,e⟩,maxi⟩ := cp.exists_isMaxOn ⟨_,m⟩ (k.continuous_left q a).continuousOn
  by_cases eq : s.down b = y
  · exact ⟨_,eq,by rw [← eq];exact e⟩
  obtain ⟨d,pd,g⟩ := s.old.ball _ (s.near b (free _ r eq))
  have py := s.old.positive_dist eq
  let t := min (d/2) (D.intrinsic p (s.down b) y)
  have pt : 0 < t := lt_min (half_pos pd) py
  obtain ⟨z,h,_,qz⟩ := l.on_slice (l.finish p (s.down b) y) pt.le
    (show t ≤ D.intrinsic p (s.down b) y from min_le_right _ _)
  obtain ⟨c,rfl⟩ := s.onto z
  have bc := s.isometry (a := b) (b := c)
    (g _ (qz.trans_lt ((min_le_left _ _).trans_lt (half_lt_self pd))) c rfl)
  obtain ⟨u,v⟩ := l.last r h
  change D.intrinsic p (s.down a) (s.down b) + D.intrinsic p (s.down b) (s.down c) =
    D.intrinsic p (s.down a) (s.down c) at v
  have hit : c ∈ S := ⟨u,le_antisymm (((k.laws _).tri a b c).trans_eq
    ((congrArg₂ (· + ·) e bc.symm).trans v)) (s.short a c)⟩
  have le : H.intrinsic q a c ≤ H.intrinsic q a b := maxi hit
  exact (pt.not_ge (by linarith only [le,e,v,qz,s.short a c])).elim

theorem copy (x y : D.X) (free : ∀ z, D.OpenSeg p x y z → s.Single z) :
    ∃ a b, s.down a = x ∧ s.down b = y ∧ H.intrinsic q a b = D.intrinsic p x y := by
  have l := s.old.disk.conn
  have k := s.new.disk.conn
  by_cases eq : x = y
  · obtain ⟨a,rfl⟩ := s.onto x
    exact ⟨a,a,rfl,eq,by rw [← eq,(l.laws _).refl,(k.laws _).refl]⟩
  have pos := half_pos (s.old.positive_dist eq)
  obtain ⟨z,r,u⟩ := l.slice pos.le (half_le_self (s.old.positive_dist eq).le)
  have m : z ∈ D.interval p x y := by
    change D.intrinsic p x z + _ = _
    rw [r,u,add_sub_cancel]
  have lz : 0 < D.intrinsic p x z := pos.trans_eq r.symm
  have rz : 0 < D.intrinsic p z y := by linarith only [u,pos]
  obtain ⟨a,rfl⟩ := s.onto z
  have left (w) (h : w ∈ D.interval p (s.down a) x) (n : w ≠ x) : s.Single w := by
    obtain ⟨g,t⟩ := l.first m (l.reverse_interval h)
    refine free _ ⟨g,s.old.positive_dist n.symm,?_⟩
    exact rz.trans_le (((l.laws _).symm _ _).le.trans
      ((l.order (l.reverse_interval t)).trans_eq ((l.laws _).symm _ _)))
  have right (w) (h : w ∈ D.interval p (s.down a) y) (n : w ≠ y) : s.Single w := by
    obtain ⟨g,t⟩ := l.last m h
    exact free _ ⟨g,lz.trans_le (l.order t),s.old.positive_dist n⟩
  obtain ⟨b,hb,lb⟩ := s.copy_to a x left
  obtain ⟨c,hc,lc⟩ := s.copy_to a y right
  refine ⟨b,c,hb,hc,le_antisymm (((k.laws _).tri b a c).trans_eq ?_) ?_⟩
  · rw [(k.laws _).symm b a,lb,lc,(l.laws _).symm (s.down a) x]
    exact m
  exact hb ▸ hc ▸ s.short b c

end SeamMap
end GP.Poly
end

/-! Rebuild any triangulated polygon starting at a prescribed triangle
or a pair of adjacent triangles. -/

namespace GP.Poly
open Finset
open scoped Classical
variable {I : Type} {D H P L R : Poly I} {a b c d x y z i j k : I}

inductive Ears (P : Poly I) : Poly I → Prop where
  | start : P.Disk → Ears P P
  | add {D : Poly I} {x y z : I} : Ears P D → D.Free x y → z ∉ D.V → Ears P (D ⊔ tri x y z)

namespace Ears
lemma disk (h : Ears P D) : D.Disk := by
  induction h with
  | start t => exact t
  | add _ f n ih => exact (ih.ear_meet f n).total

lemma sub (h : Ears P D) : P ≤ D := by
  induction h with
  | start => exact le_rfl
  | add _ _ _ ih => exact ih.trans le_sup_left

lemma join (h : Ears P H) (s : Ears H D) : Ears P D := by
  induction s with
  | start => exact h
  | add _ f n ih => exact ih.add f n

lemma attach (u : D.Disk) (f : D.Free b a) (g : L.Grows a b) (h : D.Meet L a b) :
    Ears D (D ⊔ L) := by
  induction g with
  | @edge a b _ =>
    rw [rod_comm,sup_eq_left.mpr (u.rod_le f.1)]
    exact start u
  | @ear L a b x y z g e ne fresh ih =>
    have meet : D.Meet L a b := fun i a b => h i a (mem_union_left _ b)
    have ok : (D ⊔ L).Free x y := by
      refine ⟨mem_union_right _ e.1,fun j m => ?_⟩
      rcases mem_union.mp m with old|old
      · obtain ⟨rfl,rfl⟩ := meet.shared u g.disk (u.edges old).1 e.1 ne
        exact f.2 j old
      exact e.2 j old
    have new : z ∉ D.V := by
      intro hz
      rcases h z hz (by simp) with rfl|rfl
      · exact fresh g.ends.1
      exact fresh g.ends.2.1
    rw [← sup_assoc]
    exact (ih f meet).add ok (by simp [fresh,new])

lemma hinge (h : Hinge D L a b) : Ears D (D ⊔ L) :=
  attach h.l.disk h.l.free h.r (fun _ x y => (h.meet _ x y).symm)

lemma fork (s : Fork L R x y z) : Ears (tri x y z) (glue L R x y z) := by
  obtain ⟨_,_,_,_,xy,yz,zx,xr,zl⟩ := s.info
  have t := triangle xy yz zx
  have fl : (tri x y z).Free y x := by
    rw [tri_cycle x]
    exact (triangle yz zx xy).free
  have fr : (tri x y z).Free z y := by
    rw [tri_cycle x,tri_cycle y]
    exact (triangle zx xy yz).free
  have pl : (tri x y z).Meet L x y := by
    intro i m n
    simp at m
    grind
  have gl := attach t.disk fl s.l pl
  have e : (tri x y z ⊔ L).Free z y := by
    refine ⟨mem_union_left _ fr.1,?_⟩
    intro i m
    rcases mem_union.mp m with h|h
    · exact fr.2 _ h
    exact zl (s.l.disk.verts (s.l.disk.edges h).1).1
  have pr : (tri x y z ⊔ L).Meet R y z := by
    intro i m n
    simp at m
    have q := s.meet i
    grind
  rw [show glue L R x y z = tri x y z ⊔ L ⊔ R by unfold glue; ac_rfl]
  exact gl.join (attach gl.disk e s.r pr)

lemma parallel (e : Ears P D) (m : Hinge P R a b) (h : Hinge D R a b) :
    Ears (P ⊔ R) (D ⊔ R) := by
  induction e with
  | start => exact start m.total
  | @add D x y z f t n ih =>
    have meet : D.Meet R a b := fun i u v => h.meet i (mem_union_left _ u) v
    have old : Hinge D R a b :=
      ⟨f.disk.reroot ⟨f.sub.2.1 m.l.free.1,fun i j => h.l.free.2 i (mem_union_left _ j)⟩,m.r,meet⟩
    have out : z ∉ R.V := by
      intro l
      rcases h.meet z (by simp) l with rfl|rfl
      · exact n old.l.ends.1
      exact n old.l.ends.2.1
    have g : (D ⊔ R).Free x y := by
      refine ⟨mem_union_left _ t.1,fun i j => ?_⟩
      rcases mem_union.mp j with l|l
      · exact t.2 i l
      by_cases q : (x,y) = (a,b)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj q
        exact h.l.free.2 z (by simp)
      obtain ⟨rfl,rfl⟩ := meet.shared f.disk m.r.disk t.1 (m.r.disk.edges l).1 q
      exact m.r.free.2 i l
    rw [sup_right_comm]
    exact (ih old).add g (by simp [n,out])

end Ears

lemma Disk.from_triangle (g : D.Disk) (m : (a,b,c) ∈ D.T) : Ears (tri a b c) D := by
  obtain ⟨L,R,H,l,r,rfl⟩ := g.expose m
  exact (Ears.fork l).join (Ears.hinge r)

lemma Disk.from_patch (g : D.Disk) (m : (a,b,c) ∈ D.T) (n : (c,d,a) ∈ D.T) :
    Ears (Poly.patch a b c d) D := by
  obtain ⟨A,B,C,F,q,rfl⟩ := g.patch m n
  have l := Ears.fork q.l
  have r := Ears.fork q.r
  obtain ⟨_,_,_,_,ab,bc,ca,_⟩ := q.l.info
  obtain ⟨_,_,_,_,cd,da,ac,_⟩ := q.r.info
  have t := triangle ab bc ca
  have s := triangle cd da ac
  have h : Hinge (tri a b c) (glue C F c d a) a c :=
    ⟨t,q.r.build,fun i u v => q.center.meet i (l.sub.1 u) v⟩
  have j : Hinge (tri a b c) (tri c d a) a c :=
    ⟨t,s,fun i u v => h.meet i u (r.sub.1 v)⟩
  have e := r.parallel j.symm h.symm
  rw [sup_comm _ (tri a b c),sup_comm _ (tri a b c)] at e
  exact e.join (l.parallel h q.center)

end GP.Poly
