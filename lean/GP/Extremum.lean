module

public import GP.Colors
public import GP.Faces

/-!
# 最小反例与二次极值

在紧集上先最大化费用减去最短树长，再最大化相对固定代表的平方距离之和。
利用颜色归纳和顶点数归纳，排除退化与非满树，得到可以用于补集面论证的付费树。
-/

@[expose] public section

/-! A compact extremum. No assumption on the perimeter of the unused portion. -/

noncomputable section
namespace GP.Chroma
open Finset Spectrum Poly
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D L : Poly I} {p q : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ}

def cost (D : Poly I) (p : I → Plane) (k : J → D.V) := (part (D.obj p) k).S
def score (D : Poly I) (p : I → Plane) (c : D.V → J) (k : J → D.V) :=
  price c (D.obj p).dist - cost D p k
/-- Secondary objective. Unused labels of the ambient finite type have no effect. -/
def moment (S : Finset I) (p : I → Plane) (a : I) := ∑ i ∈ S, ‖p i - p a‖^2

def stats (D : Poly I) (p : I → Plane) (c : D.V → J) (k : J → D.V) (o : J) :=
  (score D p c k, moment D.V p (k o))

structure Top (s v : ℝ × ℝ) : Prop where
  best : v.1 ≤ s.1
  spread : s.1 = v.1 → v.2 ≤ s.2

lemma select2 {A : Set (ℝ × ℝ)} (ca : IsCompact A) (n : A.Nonempty) :
    ∃ s ∈ A, ∀ v ∈ A, Top s v := by
  obtain ⟨i,a,m⟩ := ca.exists_isMaxOn n continuous_fst.continuousOn
  have c := ca.inter_right (isClosed_eq continuous_fst (continuous_const (y := i.1)))
  obtain ⟨j,⟨b,u⟩,l⟩ := c.exists_isMaxOn ⟨i,a,rfl⟩ continuous_snd.continuousOn
  change j.1 = i.1 at u
  exact ⟨j,b,fun v w => ⟨(m w).trans_eq u.symm,fun e => l ⟨w,e.symm.trans u⟩⟩⟩

lemma ct_dist (g : D.Disk) (x y : D.V) : Continuous fun p => (D.obj p).dist x y :=
  g.conn.cont.comp' (f := fun p => (p,D.mark x,D.mark y))
    (continuous_id.prodMk (continuous_const.prodMk continuous_const))

lemma ct_cost (g : D.Disk) (m : 2 ≤ Fintype.card J) (k : J → D.V) :
    Continuous fun p => cost D p k :=
  continuous_S m (fun p => g.conn.laws p) (fun _ => continuous_const) g.conn.cont

lemma ct_stats (g : D.Disk) (m : 2 ≤ Fintype.card J)
    (s : Function.LeftInverse c k) (o : J) : Continuous fun p => stats D p c k o := by
  have a := Fee.cont_value o (color_cont s (ct_dist g))
  have b : Continuous fun p : I → Plane => moment D.V p (k o) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub (continuous_apply (k o).val)).norm.pow 2
  exact (a.sub (ct_cost g m k)).prodMk b

structure Peak (D : Poly I) (p : I → Plane) (c : D.V → J) (k : J → D.V)
    (o : J) (B R : ℝ) : Prop where
  disk : D.Disk
  weak : D.Weak p
  sec : Function.LeftInverse c k
  many : 3 ≤ Fintype.card J
  big : B < R
  box : ‖p‖ ≤ R
  bound : cost D p k ≤ B
  bad : cost D p k < price c (D.obj p).dist
  top : ∀ {H : Poly I} (j : H.V → J) (l : J → H.V) (q : I → Plane), H.Disk →
    Function.LeftInverse j l → H.V.card = D.V.card → H.Weak q → ‖q‖ ≤ R → cost H q l ≤ B →
    Top (stats D p c k o) (stats H q j l o)

abbrev Board (I J : Type) (m : ℕ) :=
  Σ H : {H : Poly I // H.Disk ∧ H.V.card = m},
    {f : (H.val.V → J) × (J → H.val.V) // Function.LeftInverse f.1 f.2}

def chartSet (o : J) (B R : ℝ) {m : ℕ} (s : Board I J m) :=
  (fun p => stats s.1.val p s.2.val.1 s.2.val.2 o) ''
    (Metric.closedBall 0 R ∩ {p | s.1.val.Weak p} ∩ {p | cost s.1.val p s.2.val.2 ≤ B})

theorem maximum (g : D.Disk) (w : D.Weak p) (s : Function.LeftInverse c k) (o : J)
    (m : 3 ≤ Fintype.card J) (bad : cost D p k < price c (D.obj p).dist) :
    ∃ H : Poly I, ∃ q : I → Plane, ∃ j : H.V → J, ∃ l B R,
       H.V.card = D.V.card ∧ Peak H q j l o B R := by
  let B := cost D p k
  let R := max (‖p‖) (B+1)
  let A := ⋃ t : Board I J D.V.card, chartSet o B R t
  have member {H : Poly I} (a : H.Disk) {j : H.V → J} {l : J → H.V} {u : I → Plane}
      (e : Function.LeftInverse j l) (h : H.V.card = D.V.card) (b : H.Weak u)
      (r : ‖u‖ ≤ R) (v : cost H u l ≤ B) : stats H u j l o ∈ A := by
    exact Set.mem_iUnion.mpr ⟨⟨⟨H,a,h⟩,⟨(j,l),e⟩⟩,u,
      ⟨⟨Metric.mem_closedBall.mpr (by rwa [dist_zero_right]),b⟩,v⟩,rfl⟩
  have u : 2 ≤ Fintype.card J := by omega
  have ca : IsCompact A := by
    apply isCompact_iUnion
    intro t
    exact (((isCompact_closedBall _ _).inter_right (weak_closed t.1.val)).inter_right
      (isClosed_le (ct_cost t.1.property.1 u _) continuous_const)).image
        (ct_stats t.1.property.1 u t.2.property o)
  have good := member g s rfl w (le_max_left _ _) (le_refl B)
  obtain ⟨_,hm,top⟩ := select2 ca ⟨_,good⟩
  obtain ⟨⟨⟨H,h,a⟩,⟨⟨j,l⟩,e⟩⟩,q,⟨⟨r,y⟩,b⟩,rfl⟩ := Set.mem_iUnion.mp hm
  have z : score D p c k ≤ score H q j l := (top _ good).best
  have hi := lt_of_lt_of_le (sub_pos.mpr bad) z
  refine ⟨H,q,j,l,B,R,a,h,y,e,m,?_,?_,b,sub_pos.mp hi,?_⟩
  · exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  · simpa only [Metric.mem_closedBall,dist_zero_right] using r
  intro U d f v hd hf he hv hw hy
  exact top _ (member hd hf (he.trans a) hv hw hy)

end GP.Chroma
end

noncomputable section
namespace GP.Chroma
open Spectrum Poly Finset
open scoped Classical

variable {Z : Marked} {J : Type} [Fintype J] {k : J → Z.I}
lemma branch {T : Network (part Z k)} (z : Laws Z.d)
    {i : J} (b : T.N.Branch (T.m i)) (opt : T.Optimal) (pos : T.Positive)
    (ih : ∀ (K : Type) [Fintype K] (m : K → Z.I), Nonempty K →
      Fintype.card K < Fintype.card J → Works Z.dist m (part Z m).S) :
    Works Z.dist k T.length := by
  obtain ⟨a,c⟩ := opt.sides z pos b
  let x : T.tags b.l := ⟨i,b.left⟩
  let y : T.tags b.r := ⟨i,b.right⟩
  have l := (ih (T.tags b.l) (k ∘ Subtype.val) ⟨x⟩ a).mono
    (Marked.S_le (Z := T.group b.l) z (T.moved b.l))
  have r := (ih (T.tags b.r) (k ∘ Subtype.val) ⟨y⟩ c).mono
    (Marked.S_le (Z := T.group b.r) z (T.moved b.r))
  apply (l.join r (k := k) (z.pull Z.point).nn ?_).mono
  · exact (b.sum (z.pull T.p)).le
  intro f p q
  have one (j : J) : f (k j) = f (k i) := by
    rcases b.cover (T.m j) with m|m
    · exact p ⟨j,m⟩ x
    · exact q ⟨j,m⟩ y
  exact fun a b => (one a).trans (one b).symm

variable {I : Type} [Fintype I] {L R : Poly I} {p : I → Plane}
  {a : I} {F : Finset I}
open Mesh

def side (s : Pin L R p a F) (x : (L ⊔ R).V) : L.V :=
  if h : x.val ∈ L.V then ⟨x.val,h⟩ else ⟨a,s.vertex⟩

lemma projected (s : Pin L R p a F) (x : (L ⊔ R).V) :
    s.wedge.a.project ((L ⊔ R).mark x) = L.mark (side s x) := by
  apply Subtype.ext
  change L.retract a (basis x.val) = basis (side s x).val
  by_cases h : x.val ∈ L.V
  · rw [retract_eq _ (at_basis h),side,dite_eq_left h]
  have n : ¬ L.At (basis x.val) := fun u => h (basis_mem _ _ |>.mp (s.l.support u))
  simp [retract,n,side,h]

lemma pinned (s : Pin L R p a F) (l : Good (L.obj p)) (r : Good (R.obj p)) :
    Good ((L ⊔ R).obj p) := by
  intro J fi k o
  let Z := (L ⊔ R).obj p
  let v := s.wedge
  let u : J → L.V := side s ∘ k
  let w : J → R.V := fun j => if e : (k j).val ∈ R.V then ⟨(k j).val,e⟩ else ⟨a,s.symm.vertex⟩
  have ez := s.conn.laws p
  have el := s.l.conn.laws p
  have er := s.r.conn.laws p
  have pl (i : J) : (L.obj p).d (v.a.project (Z.point (k i))) ((L.obj p).point (u i)) = 0 := by
    change L.intrinsic p (s.wedge.a.project ((L ⊔ R).mark (k i))) (L.mark (side s (k i))) = 0
    rw [projected,el.refl]
  have pr (i : J) : (R.obj p).d (v.b.project (Z.point (k i))) ((R.obj p).point (w i)) = 0 := by
    suffices v.b.project (Z.point (k i)) = R.mark (w i) from this ▸ er.refl _
    apply Subtype.ext
    change R.retract a (basis (k i).val) = basis (w i).val
    by_cases h : (k i).val ∈ R.V
    · rw [retract_eq _ (at_basis h),show w i = ⟨_,h⟩ from dite_eq_left h]
    have n : ¬ R.At (basis (k i).val) := fun u => h ((basis_mem _ _).mp (s.r.support u))
    simp [retract,n,w,h]
  have bound : (part (L.obj p) u).S + (part (R.obj p) w).S ≤ (part Z k).S := by
    obtain ⟨j⟩ := o
    apply Marked.le_S j
    intro T
    apply (add_le_add (project_cost v.a el u pl T) (project_cost v.b er w pr T)).trans
    rw [Net.cost,Net.cost,← sum_add_distrib]
    exact sum_le_sum fun _ _ => v.short _ _
  have l' := (l J u o).map v.a.index (ez.pull Z.point).nn v.a.compare
  have r' := (r J w o).map v.b.index (ez.pull Z.point).nn v.b.compare
  apply (l'.join r' (k := k) (ez.pull Z.point).nn ?_).mono bound
  intro f h g
  let root : Z.I := ⟨a,mem_union_left _ s.vertex⟩
  have left (i : J) : f (v.a.index (u i)) =
      if (k i).val ∈ L.V then f (k i) else f root := by
    by_cases m : (k i).val ∈ L.V
    · simp only [u,Function.comp_apply,side,dite_eq_left m,ite_eq_left m];rfl
    · simp only [u,Function.comp_apply,side,dite_eq_right m,ite_eq_right m];rfl
  have right (i : J) : f (v.b.index (w i)) =
      if (k i).val ∈ R.V then f (k i) else f root := by
    by_cases m : (k i).val ∈ R.V
    · simp only [w,dite_eq_left m,ite_eq_left m];rfl
    · simp only [w,dite_eq_right m,ite_eq_right m];rfl
  intro i j
  have hx := h i j
  have hy := g i j
  simp only [Function.comp_apply,left,right] at hx hy
  have hi := mem_union.mp (k i).property
  have hj := mem_union.mp (k j).property
  split_ifs at hx hy <;> grind

end GP.Chroma
end

noncomputable section
namespace GP.Chroma
open Spectrum
open Finset
open scoped Classical

open GP.Poly
variable {I : Type} {D L R H : Poly I} {a b c d u v x y z i j k : I}
variable [Fintype I] {p q : I → Plane} {r ε : ℝ}

open Mesh
variable {A B U : Poly I} {C : Plane → Prop}

/-- Distance comparisons for changing triangulations at the extremum. -/
structure Exchange (D H : Poly I) (p : I → Plane) where
  labels : D.V = H.V
  go : D.X → H.X
  back : H.X → D.X
  marks : ∀ (i : D.V) (j : H.V), i.val = j.val → go (D.mark i) = H.mark j
  marks' : ∀ (i : D.V) (j : H.V), i.val = j.val → back (H.mark j) = D.mark i
  forward : ∀ u v, H.intrinsic p (go u) (go v) ≤ D.intrinsic p u v
  backward : ∀ u v, D.intrinsic p (back u) (back v) ≤ H.intrinsic p u v

theorem exchange (a : A.Panel p C) (b : B.Panel p C)
    (old : (U ⊔ A).Conn) (new : (U ⊔ B).Conn)
    (common : ∀ x, U.At x → (A.At x ↔ B.At x))
    (oldV : (U ⊔ A).V = U.V) (newV : (U ⊔ B).V = U.V) :
    Nonempty (Exchange (U ⊔ A) (U ⊔ B) p) := by
  obtain ⟨f,hf,lands,le,_⟩ := panelMap a b old new (fun x t => (common x t).mp)
  obtain ⟨g,hg,returns,rev,_⟩ := panelMap b a new old (fun x t => (common x t).mpr)
  let F : (U ⊔ A).X → (U ⊔ B).X := fun x => ⟨f x.val,lands _ x.property⟩
  let G : (U ⊔ B).X → (U ⊔ A).X := fun x => ⟨g x.val,returns _ x.property⟩
  refine ⟨⟨oldV.trans newV.symm,F,G,?_,?_,?_,?_⟩⟩
  · intro i j e
    apply Subtype.ext
    change f (basis i.val) = basis j.val
    rw [hf _ (at_basis (by rw [← oldV]; exact i.property)),e]
  · intro i j e
    apply Subtype.ext
    change g (basis j.val) = basis i.val
    rw [hg _ (at_basis (by rw [← newV]; exact j.property)),e]
  · intro x y
    have h := le _ _ x.property y.property
    rw [cost_at (lands _ x.property) (lands _ y.property),cost_at x.property y.property] at h
    exact h
  · intro x y
    have h := rev _ _ x.property y.property
    rw [cost_at (returns _ x.property) (returns _ y.property),cost_at x.property y.property] at h
    exact h

section
variable {C F : Poly I}
theorem exchange_flat (q : Quad A B C F a b c d) {r : ℝ}
    (mid : p b = mix (p a) (p c) r) (lo : 0 < r) (hi : r < 1) :
    Nonempty (Exchange (square A B C F a b c d) (square B C F A b c d a) p) := by
  have v := q.same_vertices
  have h := q.disk.conn
  have h' := q.rotate.disk.conn
  rw [square_eq] at h
  rw [turned_eq] at h'
  rw [square_eq,turned_eq] at v ⊢
  obtain ⟨_,_,_,_,ab,bc,ca,_⟩ := q.l.info
  obtain ⟨_,_,_,_,cd,da,_,_⟩ := q.r.info
  have bd := q.rotate.l.info.2.2.2.2.2.2.1.symm
  have old : (patch a b c d).Panel p (Tri (p a) (p c) (p d)) :=
    panel_old ab bc ca cd da mid lo.le hi.le
  have new : (patch b c d a).Panel p (Tri (p a) (p c) (p d)) :=
    panel_new ab bc cd da bd mid lo hi
  exact exchange old new h h' (fun _ m => q.attachment m)
    q.border_V (v.symm.trans q.border_V)

end
end GP.Chroma
end

/-! A common diagonal selection for two lifting functions. A paraboloid
will capture all minimum spanning trees. A parabolic cylinder will force
a prescribed clear chord to appear. -/

noncomputable section
namespace GP

def Flippable (φ : Plane → ℝ) :=
  ∀ ⦃a b c d⦄, 0 < area2 a b c → 0 < area2 c d a → 0 < gap φ a b c d → Turns a b c d

lemma radial_flips : Flippable (radial 0) := fun _ _ _ _ => liftGap.convex

namespace Poly
open Finset
open scoped Classical
variable {I : Type} [Fintype I] {D H L : Poly I} {p : I → Plane} {φ : Plane → ℝ}

structure SameBoundary (D H : Poly I) (p : I → Plane) : Prop where
  labels : D.V = H.V
  free : ∀ ⦃i j⦄, H.Free i j → D.Free i j
  same : Nonempty (Retile D H p)

theorem Placed.adapt (g : D.Placed p) (f : Flippable φ) :
    ∃ H, SameBoundary D H p ∧ H.Legal p φ := by
  let _ := Fintype.ofFinite (Poly I)
  let S := univ.filter (fun H => SameBoundary D H p)
  have m : D ∈ S := mem_filter.mpr ⟨mem_univ _,rfl,fun _ _ => id,⟨Retile.refl g⟩⟩
  obtain ⟨H,h,best⟩ := exists_min_image S (fun H => H.energy p φ) ⟨_,m⟩
  obtain ⟨_,w⟩ := mem_filter.mp h
  refine ⟨H,w,?_⟩
  intro a b c d l r
  by_contra! bad
  obtain ⟨s⟩ := w.same
  have v := s.map.new
  have convex := f (v.pos l) (v.pos r) bad
  obtain ⟨A,B,C,F,q,rfl⟩ := v.disk.patch l r
  obtain ⟨t⟩ := q.flip_map v convex
  have e : SameBoundary D (square B C F A b c d a) p :=
    ⟨w.labels.trans q.same_vertices,fun _ _ k => w.free (q.old_free k),⟨s.comp t⟩⟩
  have low := best _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  linarith only [q.gap p φ,low,bad]

namespace Retile
variable (s : Retile D H p)

def up : D.X → H.X := Function.surjInv s.map.onto

lemma down_up (x : D.X) : s.map.down (s.up x) = x := Function.surjInv_eq s.map.onto x

lemma up_down (x : H.X) : s.up (s.map.down x) = x := s.inj (s.down_up _)

lemma dist (x y : D.X) :
    H.intrinsic p (s.up x) (s.up y) = D.intrinsic p x y := by
  rw [s.map.iso s.inj,s.down_up,s.down_up]

lemma up_mark {i : D.V} {j : H.V} (e : i.val = j.val) :
    s.up (D.mark i) = H.mark j :=
  s.inj (by rw [s.down_up];exact Subtype.ext (by rw [s.fixed,← e]))

lemma lift_clear {x y : D.X} (h : D.Clear p x y) :
    H.Clear p (s.up x) (s.up y) := by
  intro z op co
  obtain ⟨i,rfl⟩ := At.corner s.map.new.disk co
  exact h _ (s.map.strictly (s.down_up x) (s.down_up y) (s.dist x y) op) ⟨_,s.fixed i⟩

lemma on_interval {x y : D.X} {z : H.X} (m : z ∈ H.interval p (s.up x) (s.up y)) :
    s.map.down z ∈ D.interval p x y :=
  s.map.segment (s.down_up _) (s.down_up _) (s.dist _ _) m

end Retile
end Poly
end GP
end

noncomputable section
namespace GP.Chroma
open Finset Spectrum Poly
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D H L U : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ} {a b x : I}

def Smaller (I : Type) [Fintype I] (m : ℕ) := ∀ {D : Poly I} {p : I → Plane},
  D.Disk → D.Weak p → D.V.card < m → Good (D.obj p)

lemma Peak.fail (t : Peak D p c k o B R) : ¬ Works (D.obj p).dist k (cost D p k) := by
  exact fun h => t.bad.not_ge (h.price_le (Z := D.obj p) (t.disk.conn.laws p) t.sec o)

lemma Peak.not_good (t : Peak D p c k o B R) : ¬ Good (D.obj p) :=
  fun g => t.fail (g J k ⟨o⟩)

lemma Peak.size (t : Peak D p c k o B R) : 3 ≤ D.V.card :=
  t.many.trans ((Fintype.card_le_of_injective _ t.sec.injective).trans_eq (Fintype.card_coe _))

lemma Peak.boundary (t : Peak D p c k o B R) (h : Smaller I D.V.card)
    (v : D.Free a b) : p a ≠ p b := by
  intro e
  have root := t.disk.reroot v
  rcases root.fork with rfl|⟨L,U,x,f,rfl⟩
  · have n := t.size
    rw [rod_V,card_pair root.ends.2.2] at n
    omega
  have sm : (foldAt L U a b).V.card < (glue L U a x b).V.card := by
    rw [f.erase]
    exact card_erase_lt_of_mem f.build.ends.2.1
  obtain ⟨u⟩ := f.fold_reduces e
  exact t.not_good (reduction u (t.disk.conn.laws p) (f.fold.total.conn.laws p)
    (h f.fold.total (f.weak_fold e t.weak) sm))

lemma Peak.separate (t : Peak D p c k o B R) (h : Smaller I D.V.card) : D.Separate p := by
  intro i j e eq
  by_cases a : D.Free i j
  · exact t.boundary h a eq
  by_cases b : D.Free j i
  · exact t.boundary h b eq.symm
  obtain ⟨L,U,g,rfl⟩ := t.disk.cut e
  obtain ⟨l,r⟩ := g.sizes a b
  exact t.not_good (pinned (g.pin eq) (h g.l.disk (weak_sup.mp t.weak).1 l)
    (h g.r.disk (weak_sup.mp t.weak).2 r))

lemma Peak.exchange (t : Peak D p c k o B R) (g : H.Disk) (w : H.Weak p)
    (e : Nonempty (Exchange D H p)) :
    ∃ j l, Peak H p j l o B R := by
  obtain ⟨u⟩ := e
  let i : D.V ≃ H.V := Equiv.subtypeEquiv (Equiv.refl I)
    (fun x => by simp [u.labels])
  let j : H.V → J := c ∘ i.symm
  let l := i ∘ k
  have sec : Function.LeftInverse j l := by intro x; simp [j,l,t.sec x]
  have eq : Fintype.card D.V = Fintype.card H.V := Fintype.card_congr i
  have v := congrArg Finset.card u.labels.symm
  have sw : ∀ y : D.V, u.go (D.mark y) = H.mark (i y) := fun y => u.marks y _ rfl
  have ds (x y : D.V) : (H.obj p).dist (i x) (i y) = (D.obj p).dist x y := by
    apply le_antisymm
    · change H.intrinsic p (H.mark (i x)) (H.mark (i y)) ≤ _
      rw [← sw,← sw]
      exact u.forward _ _
    · have a := u.backward (H.mark (i x)) (H.mark (i y))
      rw [u.marks' x _ rfl,u.marks' y _ rfl] at a
      exact a
  have cd : colorDist j (H.obj p).dist = colorDist c (D.obj p).dist := by
    funext a b
    apply le_antisymm
    · obtain ⟨x,y,ex,ey,hx,_⟩ := liftPair t.sec (D.obj p).dist a b
      have z := color_le sec (H.obj p).dist (i x) (i y)
      simpa only [j,Function.comp_apply,i.symm_apply_apply,ex,ey,ds,hx] using z
    · obtain ⟨x,y,ex,ey,hx,_⟩ := liftPair sec (H.obj p).dist a b
      have z := color_le t.sec (D.obj p).dist (i.symm x) (i.symm y)
      change c (i.symm x) = _ at ex
      change c (i.symm y) = _ at ey
      rw [ex,ey,← ds,i.apply_symm_apply,i.apply_symm_apply,hx] at z
      exact z
  have pc : price j (H.obj p).dist = price c (D.obj p).dist := congrArg Fee.value cd
  have le : cost H p l ≤ cost D p k := by
    apply Marked.le_S (Z := part (D.obj p) k) o
    intro T
    let Y : Network (part (H.obj p) l) :=
      ⟨T.V,T.E,T.N,T.conn,u.go ∘ T.p,T.m,by
        funext a
        exact (congrArg u.go (congrFun T.marks a)).trans (sw (k a))⟩
    exact (Marked.S_le (Z := part (H.obj p) l) (g.conn.laws p) Y).trans
      (sum_le_sum fun _ _ => u.forward _ _)
  have high := (t.top j l p g sec v w t.box (le.trans t.bound)).best
  have sc : score H p j l = score D p c k :=
    le_antisymm high (by unfold score; rw [pc];exact sub_le_sub_left le _)
  have st : stats H p j l o = stats D p c k o := by
    rw [stats,stats,sc]
    exact congrArg (fun S => (score D p c k,moment S p (k o))) u.labels.symm
  refine ⟨j,l,g,w,sec,t.many,t.big,t.box,le.trans t.bound,
    le.trans_lt (t.bad.trans_eq pc.symm),?_⟩
  intro M m n q y r f a b z
  rw [st]
  exact t.top m n q y r (f.trans v) a b z

def Poss (D : Poly I) (p : I → Plane) (o : J) (B R : ℝ) :=
  ∃ c k, Peak D p c k o B R

lemma positive (t : Peak D p c k o B R) (h : Smaller I D.V.card) :
    ∃ H : Poly I, H.V.card = D.V.card ∧ Poss H p o B R ∧ H.Positive p := by
  let _ := Fintype.ofFinite (Poly I)
  let S := univ.filter (fun U : Poly I => U.V.card = D.V.card ∧ Poss U p o B R)
  have ne : S.Nonempty := ⟨D,mem_filter.mpr ⟨mem_univ _,rfl,c,k,t⟩⟩
  obtain ⟨M,u,minim⟩ := exists_min_image S (fun U => U.fuel p) ne
  obtain ⟨_,eq,d,l,w⟩ := mem_filter.mp u
  have m : Smaller I M.V.card := eq.symm ▸ h
  have sep := w.separate m
  rcases w.weak.alternative with ok|⟨a,b,y,long⟩
  · exact ⟨M,eq,⟨d,l,w⟩,ok⟩
  obtain ⟨r,lo,hi,mid⟩ := long.between w.disk sep
  have free : M.Free a y := by
    refine ⟨by rw [Sym2.eq_swap];exact (w.disk.edges long.face).2.2.1,?_⟩
    intro z adj
    obtain ⟨A,C,E,F,q,rfl⟩ := w.disk.patch long.face (w.disk.edges adj).2.2.2
    obtain ⟨v,lt⟩ := q.decrease long w.weak sep
    have small := w.exchange q.rotate.disk v (exchange_flat q mid lo hi)
    exact lt.not_ge (minim _ (mem_filter.mpr ⟨mem_univ _,
      (congrArg card q.same_vertices.symm).trans eq,small⟩))
  obtain ⟨L,U,f,rfl⟩ := (w.disk.reroot free).root long.face
  obtain ⟨red⟩ := f.strip mid lo hi
  have v := f.pin p
  have weak := weak_sup.mp (weak_sup.mp w.weak).1
  exact (w.not_good (reduction red (w.disk.conn.laws p) (v.conn.laws p)
    (pinned v (m v.l weak.1 f.lt.1) (m v.r weak.2 f.lt.2)))).elim

theorem regular (t : Peak D p c k o B R) (h : Smaller I D.V.card) :
    ∃ H : Poly I, H.V.card = D.V.card ∧ Poss H p o B R ∧ H.Positive p ∧ H.Delaunay p := by
  obtain ⟨M,e,⟨j,l,m⟩,v⟩ := positive t h
  have g : M.Placed p := ⟨m.disk,v,m.size⟩
  obtain ⟨H,f,d⟩ := g.adapt radial_flips
  obtain ⟨s⟩ := f.same
  have r : Exchange M H p :=
    ⟨f.labels,s.up,s.map.down,fun _ _ eq => s.up_mark eq,
      fun i y eq => Subtype.ext (by rw [s.fixed,← eq]),fun _ _ => (s.dist _ _).le,s.map.short⟩
  have z := s.map.new
  exact ⟨H,(congrArg card f.labels.symm).trans e,
    m.exchange z.disk z.pos.weak ⟨r⟩,z.pos,d⟩

end GP.Chroma
end

/-! At a peak a single representative of each color is used. All these
representatives are leaves. Even unused corners cannot lie on the tree. -/

noncomputable section
namespace GP.Chroma
open Finset Poly Network
open scoped Classical

def Fewer (Z : Marked) (n : ℕ) :=
  ∀ (K : Type) [Fintype K] (m : K → Z.I), Nonempty K →
    Fintype.card K < n → Works Z.dist m (part Z m).S

section
variable {Z : Marked} {J : Type} [Fintype J] {c : Z.I → J} {k : J → Z.I}

/-- The part of a minimal counterexample that only involves marked distances. -/
structure Failure (Z : Marked) (c : Z.I → J) (k : J → Z.I) : Prop where
  law : Laws Z.d
  sec : Function.LeftInverse c k
  many : 3 ≤ Fintype.card J
  few : Fewer Z (Fintype.card J)
  best : ∀ l : J → Z.I, Function.LeftInverse c l → (part Z k).S ≤ (part Z l).S
  bad : (part Z k).S < price c Z.dist

lemma Failure.ex (t : Failure Z c k) : Nonempty J :=
  Fintype.card_pos_iff.mp ((by decide : 0 < 3).trans_le t.many)

lemma Failure.leaves (t : Failure Z c k)
    {l : J → Z.I} (sec : Function.LeftInverse c l)
    (A : Network (part Z l)) (pos : A.Positive) (le : A.length ≤ (part Z k).S)
    (i : J) : A.N.deg (A.m i) < 2 := by
  have r := Marked.S_le (Z := part Z l) t.law A
  have opt : A.Optimal := optimal_of_value t.law
    (le_antisymm (le.trans (t.best l sec)) r)
  by_contra! big
  obtain ⟨b⟩ := (opt.tree pos (A.m i)).branch big
  have u := branch (Z := Z) (k := l) t.law b opt pos t.few
  exact t.bad.not_ge ((u.price_le (Z := Z) t.law sec (Classical.choice t.ex)).trans le)

lemma Failure.no_corner (t : Failure Z c k)
    (A : Network (part Z k)) (pos : A.Positive) (le : A.length ≤ (part Z k).S)
    (x : A.V) (many : 2 ≤ A.N.deg x) (i : Z.I) (hit : A.p x = Z.point i) : False := by
  let l := Function.update k (c i) i
  let m : J → A.V := Function.update A.m (c i) x
  have sec : Function.LeftInverse c l := by
    intro j
    by_cases e : j = c i
    · subst j; simp [l]
    simp [l,e,t.sec _]
  have e : A.p ∘ m = Z.point ∘ l := by
    funext j
    by_cases a : j = c i
    · subst j; simp [l,m,hit]
    simp only [Function.comp_apply,m,l,Function.update_of_ne a]
    exact congrFun A.marks j
  let U : Network (part Z l) := ⟨A.V,A.E,A.N,A.conn,A.p,m,e⟩
  have q := t.leaves sec U pos le (c i)
  change A.N.deg (m (c i)) < 2 at q
  rw [show m (c i) = x from Function.update_self _ _ _] at q
  exact q.not_ge many

lemma deg_two {V E : Type} [Fintype V] [Fintype E] {N : Net V E}
    (t : N.IsTree) (v : V) (i j : E) (d : i ≠ j) (a : N.Touch v i) (b : N.Touch v j) :
    2 ≤ N.deg v := by
  rw [← Net.around_count t.no_loop]
  exact one_lt_card.mpr ⟨i,Net.mem_around.mpr a,j,Net.mem_around.mpr b,d⟩

/-- All marked sites are forbidden in the interior of the network.
This statement includes any extra marked sites in the interior of a surface. -/
structure CleanTree (Z : Marked) (k : J → Z.I) (A : Network (part Z k)) : Prop where
  red : A.Reduced
  min_length : A.length = (part Z k).S
  positive : A.Positive
  leaves : ∀ i, A.N.deg (A.m i) = 1
  unused : ∀ v, v ∉ Set.range A.m → ∀ i, A.p v ≠ Z.point i
  avoids : ∀ e i, ¬ A.StrictlyBetween e (Z.point i)

theorem Failure.clean (t : Failure Z c k)
    (attain : ∃ A : Network (part Z k), A.Reduced ∧ A.length = (part Z k).S)
    (sep : ∀ i j, i ≠ j → 0 < Z.dist i j) :
    ∃ A : Network (part Z k), CleanTree Z k A := by
  have law := t.law
  have many : 2 ≤ Fintype.card J := le_trans (by decide) t.many
  obtain ⟨A,r,v⟩ := attain
  have a : A.Positive := r.positive (fun i j n => sep _ _ (t.sec.injective.ne n)) law
  refine ⟨A,r,v,a,?_,?_,?_⟩
  · intro i
    obtain ⟨j,ne⟩ := Fintype.exists_ne_of_one_lt_card many i
    exact le_antisymm (Nat.le_of_lt_succ (t.leaves t.sec A a v.le i)) (A.conn.deg_pos (r.inj.ne ne))
  · intro x nx i hit
    exact t.no_corner A a v.le x (le_trans (by decide) (r.stable x nx)) i hit
  · intro e i u
    let U := A.insertPoint e (Z.point i)
    obtain ⟨opt,hp⟩ := u.subdivide (optimal_of_value law v) a
    refine t.no_corner U hp ((A.insert_length _ _ u.total).trans v).le none ?_ i rfl
    exact deg_two (opt.tree hp none) none none (some e) (by simp) (.inl rfl)
      (.inr ((A.part_dst e (Z.point i) e).trans (ite_eq_left rfl)))

end

end GP.Chroma
end

/-! The optimal connected paid piece in a minimal counterexample has
the embedded-tree properties required in the complement argument. -/

noncomputable section
namespace GP.Chroma
open Finset Poly Network
open scoped Classical
variable {I V J : Type} [Fintype I] [Fintype V] [Fintype J]
    {D : Poly I} {p : I → Plane}

/-- All boundary vertices together with any extra marked points. -/
abbrev marked (D : Poly I) (p : I → Plane) (f : V → D.X) :=
  instanceOf f (D.intrinsic p)

variable {f : V → D.X} {k : J → V} {A : Network (part (marked D p f) k)}

def paidTree (g : D.Placed p) (cover : ∀ i, ∃ a, f a = D.mark i)
    (many : 3 ≤ Fintype.card J) (u : CleanTree (marked D p f) k A)
    (doors : Set D.X) (markedDoor : doors ⊆ Set.range f) : Barrier D p A.V A.E := by
  have law := g.disk.conn.laws p
  have opt : A.Optimal := optimal_of_value law u.min_length
  have corner {x : D.X} (h : Corner x.val) : ∃ a, f a = x := by
    obtain ⟨i,rfl⟩ := At.corner g.disk h
    exact cover i
  have clear (e : A.E) : D.Clear p (A.p (A.N.src e)) (A.p (A.N.dst e)) := by
    rintro x ⟨eq,l,r⟩ m
    obtain ⟨a,rfl⟩ := corner m
    exact u.avoids e a ⟨l,r,eq⟩
  have nr (v : A.V) (h : A.p v ∉ Set.range f) : v ∉ Set.range A.m := by
    rintro ⟨i,rfl⟩
    exact h ⟨k i,(congrFun A.marks i).symm⟩
  have o : Nonempty J := Fintype.card_pos_iff.mp (by omega)
  refine ⟨g,Set.range f,Set.finite_range f,fun _ h => corner h,doors,markedDoor,A.N,u.red.tree,
    many.trans (Fintype.card_le_of_injective _ u.red.inj),A.p,
    opt.injective u.positive (A.m (Classical.choice o)),fun e => (clear e).direct g,
    ?_,?_,?_,fun v h => u.red.stable v (nr v h),?_⟩
  · rintro e x ⟨eq,l,r⟩
    constructor
    · rintro ⟨i,rfl⟩
      exact u.avoids e i ⟨l,r,eq⟩
    rintro ⟨v,rfl⟩
    exact StrictlyBetween.no_vertex (T := A) ⟨l,r,eq⟩ opt u.positive v rfl
  · rintro e j x ⟨m,l,r⟩ ⟨n,y,z⟩
    by_contra ne
    have a : A.StrictlyBetween e x := ⟨l,r,m⟩
    exact a.no_cross opt u.positive (Ne.symm ne) ⟨y,z,n⟩
  · rintro v ⟨i,h⟩
    by_cases hv : v ∈ Set.range A.m
    · obtain ⟨j,rfl⟩ := hv
      exact u.leaves j
    exact (u.unused _ hv i h.symm).elim
  intro v nv i j a b d
  have no : ¬ Corner (A.p v).val := fun h => nv (corner h)
  have status (e : A.E) (h : A.N.Touch v e) :
      D.Clear p (A.p v) (A.p (A.N.other v e)) ∧
      0 < D.intrinsic p (A.p v) (A.p (A.N.other v e)) := by
    have t := Net.other_edge h
    refine ⟨?_,(u.positive e).trans_eq (t.wt (law.pull A.p))⟩
    rcases t with ⟨l,r⟩|⟨l,r⟩
    · rw [← r,← l];exact clear e
    · rw [← l,← r];exact (clear e).reverse g.disk.conn
  exact g.two_rays no (status i a).2 (status j b).2 (status i a).1 (status j b).1
    (fun w => opt.fork law u.positive w a b d)

end GP.Chroma
end

noncomputable section
namespace GP.Chroma
open Poly Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ}

abbrev space (D : Poly I) (p : I → Plane) (k : J → D.V) := part (D.obj p) k

variable {A : Network (space D p k)}
abbrev loc (A : Network (space D p k)) (v : A.V) : D.X := A.p v
abbrev draw (A : Network (space D p k)) (v : A.V) : Plane := D.proj p (loc A v)
abbrev len (A : Network (space D p k)) (e : A.E) := A.N.wt A.dist e
abbrev dir (A : Network (space D p k)) (e : A.E) := heading (A.N.δ Plane (draw A) e)
abbrev rays (A : Network (space D p k)) (v : A.V) (e : A.E) :=
  heading (draw A (A.N.other v e) - draw A v)

lemma at_mark (A : Network (space D p k)) (i : J) : loc A (A.m i) = D.mark (k i) :=
  congrFun A.marks i
lemma drawn_mark (A : Network (space D p k)) (i : J) : draw A (A.m i) = p (k i) :=
  (congrArg (D.proj p) (at_mark A i)).trans (D.proj_mark _ _)

/-- The same clean tree, now on a region whose markings are precisely the mesh vertices. -/
structure Best (A : Network (space D p k)) : Prop
    extends D.Placed p, CleanTree (D.obj p) k A where
  atLeastThree : 3 ≤ Fintype.card J

lemma Peak.failure (t : Peak D p c k o B R) (h : Fewer (D.obj p) (Fintype.card J)) :
    Failure (D.obj p) c k := by
  refine ⟨t.disk.conn.laws p,t.sec,t.many,h,?_,t.bad⟩
  intro l sec
  change cost D p k ≤ cost D p l
  by_contra! bad
  have e := (t.top c l p t.disk sec rfl t.weak t.box (bad.le.trans t.bound)).best
  change price c (D.obj p).dist - cost D p l ≤ price c (D.obj p).dist - cost D p k at e
  linarith only [e,bad]

lemma Peak.best (t : Peak D p c k o B R) (h : Fewer (D.obj p) (Fintype.card J))
    (pos : D.Positive p) : ∃ A : Network (space D p k), Best A := by
  have g : D.Placed p := ⟨t.disk,pos,t.size⟩
  have many : 2 ≤ Fintype.card J := le_trans (by decide) t.many
  obtain ⟨A,u⟩ := (t.failure h).clean (compact_S many (t.disk.conn.laws p)
    (t.disk.conn.continuous_dist p) (D.mark ∘ k)) g.apart
  exact ⟨A,g,u,t.many⟩

namespace Best
variable (t : Best A) {v u : A.V} {e j : A.E}
include t

def fence (doors : Set D.X) (m : doors ⊆ Set.range D.mark) : Barrier D p A.V A.E :=
  paidTree t.toPlaced (fun i => ⟨i,rfl⟩) t.atLeastThree t.toCleanTree doors m

abbrev barrier := t.fence (Set.range D.mark) (Set.Subset.refl _)

lemma value : A.length = cost D p k := t.min_length

lemma unmarked (nv : v ∉ Set.range A.m) : ¬Corner (loc A v).val := by
  intro h
  obtain ⟨i,hit⟩ := At.corner t.disk h
  exact t.unused v nv i hit

lemma clear (e : A.E) : D.Clear p (loc A (A.N.src e)) (loc A (A.N.dst e)) := by
  rintro w ⟨eq,b,d⟩ co
  obtain ⟨i,rfl⟩ := At.corner t.disk co
  exact t.avoids e i ⟨b,d,eq⟩

lemma straight (e : A.E) : len A e = ‖A.N.δ Plane (draw A) e‖ :=
  t.barrier.line e

lemma dirs : A.N.Directions (draw A) (dir A) (len A) := by
  refine ⟨t.positive,fun e => heading_norm (norm_pos_iff.mp ((t.positive e).trans_eq (t.straight e))),?_⟩
  intro e
  have ne : ‖A.N.δ Plane (draw A) e‖ ≠ 0 := ((t.positive e).trans_eq (t.straight e)).ne'
  rw [t.straight,dir,heading,← mul_smul,mul_inv_cancel₀ ne,one_smul]

omit t in
lemma outgoing (he : A.N.Touch v e) :
    rays A v e = dir A e ∨ rays A v e = - dir A e := by
  rcases Net.other_edge he with ⟨a,b⟩|⟨a,b⟩
  · left; rw [dir,Net.δ_apply,a,b]
  · right
    rw [dir,Net.δ_apply,a,b,rays,← neg_sub (draw A v),heading,heading,
      norm_neg,smul_neg]

lemma unit_ray (he : A.N.Touch v e) : ‖rays A v e‖ = 1 :=
  t.barrier.unit he

lemma triple (nv : v ∉ Set.range A.m) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ A.N.around v = {i,j,k} ∧
    rays A v i + rays A v j + rays A v k = 0 ∧
    inner ℝ (rays A v i) (rays A v j) = -(1/2) ∧
    inner ℝ (rays A v i) (rays A v k) = -(1/2) ∧
    inner ℝ (rays A v j) (rays A v k) = -(1/2) :=
  t.barrier.junction (v := v) fun ⟨i,h⟩ => t.unused v nv i h.symm

lemma degree (nv : v ∉ Set.range A.m) : A.N.deg v = 3 := by
  obtain ⟨i,j,k,ij,ik,jk,set,_⟩ := t.triple nv
  rw [← Net.around_count t.red.tree.no_loop v]
  exact card_eq_three.mpr ⟨i,j,k,ij,ik,jk,set⟩

lemma trivalent : A.N.Trivalent A.m (dir A) := by
  intro v nv
  obtain ⟨i,j,k,ij,ik,jk,set,_,x,y,z⟩ := t.triple nv
  have hi : A.N.Touch v i := Net.mem_around.mp (by simp [set])
  have hj : A.N.Touch v j := Net.mem_around.mp (by simp [set])
  have hk : A.N.Touch v k := Net.mem_around.mp (by simp [set])
  have aux {a b} (ha : A.N.Touch v a) (hb : A.N.Touch v b)
      (h : inner ℝ (rays A v a) (rays A v b) = -(1/2)) :
      Independent (dir A a) (dir A b) := by
    apply independent_oblique (t.dirs.unit _) (t.dirs.unit _)
    rcases outgoing ha with u|u <;> rcases outgoing hb with w|w <;>
      rw [u,w] at h <;> (try simp only [inner_neg_left,inner_neg_right,neg_neg] at h) <;>
      first | exact Or.inr h | exact Or.inl (neg_inj.mp h)
  exact ⟨i,j,k,ij,ik,jk,hi,hj,hk,aux hi hj x,aux hi hk y,aux hj hk z⟩

end Best
variable {v : A.V}
lemma Best.interior (t : Best A) (nv : v ∉ Set.range A.m) :
    D.Interior p (loc A v) := by
  intro d h
  have nn (e : A.E) (he : A.N.Touch v e) : 0 ≤ det d (rays A v e) := by
    have c : D.Direct p (loc A v) (loc A (A.N.other v e)) := (t.barrier.status he).1
    have s : 0 < D.intrinsic p (loc A v) (loc A (A.N.other v e)) := (t.barrier.status he).2.1
    obtain ⟨z,g,m,hop⟩ := t.disk.conn.near_first t.toPlaced s
    have non := h _ hop
    rw [c.station t.disk.conn g s,det_smul_right] at non
    exact nonneg_of_mul_nonneg_right non m
  obtain ⟨i,j,k,_,_,_,set,eq,pair,_⟩ := t.triple nv
  have hi : A.N.Touch v i := Net.mem_around.mp (by simp [set])
  have hj : A.N.Touch v j := Net.mem_around.mp (by simp [set])
  have hk : A.N.Touch v k := Net.mem_around.mp (by simp [set])
  have l := congrArg (det d) eq
  rw [det_add_right,det_add_right,det_zero_right] at l
  apply det_zero_both (independent_oblique (t.unit_ray hi) (t.unit_ray hj) (.inr pair))
    <;> linarith only [nn _ hi,nn _ hj,nn _ hk,l]

end GP.Chroma
end
