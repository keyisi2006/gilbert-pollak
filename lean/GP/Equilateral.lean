module

public import GP.Radius

/-!
# 二次极值迫使剖分等边

将所有最小生成树的代表边合在一起，得到候选图。只对候选边施加一阶约束。
树边的长度增量和闲置标记的平面速度共有 2m−3 个参数。双向变分证明候选边的变化率决定全部参数，
所以候选图填满剖分。再指定一次变化率，得到所有边等长。
-/

@[expose] public section

/-! The compact box is a choice of coordinates. Translate by the
chosen representative, with coordinates outside the mesh set to zero. -/

noncomputable section
namespace GP.Chroma
open Finset Poly Mesh
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p q : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ}

def centered (D : Poly I) (p : I → Plane) (a : I) (i : I) :=
  if i ∈ D.V then p i - p a else 0

lemma centered_dist (g : D.Disk) (p : I → Plane) (a : I) :
    D.intrinsic (centered D p a) = D.intrinsic p := by
  have m (x : D.X) : D.proj (centered D p a) x = D.proj p x - p a := by
    have u := g.support x.property
    rw [proj,proj,dev_sub _ u,dev_sub _ u]
    calc
      _ = ∑ i ∈ D.V, (x.val i • p i - x.val i • p a) := by
        apply sum_congr rfl
        intro i hi
        rw [centered,ite_eq_left hi,smul_sub]
      _ = _ := by rw [sum_sub_distrib,← sum_smul,total_sub u,one_smul]
  funext x y
  have r := Sheet.scale_d D.tiles_closed g.conn.connected (D.proj_cont p)
    (D.proj_cont (centered D p a)) zero_le_one (fun x y => by
      rw [m,m,one_mul,euclid,euclid,sub_sub_sub_cancel_right]) x y
  exact r.trans (one_mul _)

lemma Peak.compare (t : Peak D p c k o B R) (w : D.Weak q)
    (small : ∀ i ∈ D.V, ‖q i - q (k o)‖ ≤ R) (up : cost D q k ≤ cost D p k) :
    Top (stats D p c k o) (stats D q c k o) := by
  let y := centered D q (k o)
  have fix {i} (m : i ∈ D.V) : y i = q i - q (k o) := ite_eq_left m
  have r : 0 ≤ R := (norm_nonneg _).trans t.box
  have box : ‖y‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg r).mpr
    intro i
    by_cases e : i ∈ D.V
    · rw [fix e];exact small i e
    simpa [y,centered,e] using r
  have weak : D.Weak y := by
    intro i j h u
    obtain ⟨a,b,_⟩ := t.disk.verts (t.disk.edges u).1
    have d := (t.disk.verts (t.disk.edges u).2.1).2.1
    rw [fix a,fix b,fix d,area2,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right]
    exact w u
  have m : D.intrinsic y = D.intrinsic q := centered_dist t.disk _ _
  have e : cost D y k = cost D q k := congrArg
    (fun d => (instanceOf (D.mark ∘ k) d).S) m
  have d : (D.obj y).dist = (D.obj q).dist := by
    funext i j
    exact congrFun (congrFun m (D.mark i)) (D.mark j)
  have a : moment D.V y (k o) = moment D.V q (k o) := by
    apply sum_congr rfl
    intro i m
    rw [fix m,fix (k o).property,sub_sub_sub_cancel_right]
  have eq : stats D y c k o = stats D q c k o := by
    rw [stats,stats,score,score,e,d,a]
  rw [← eq]
  exact t.top c k y t.disk t.sec rfl weak box (e.le.trans (up.trans t.bound))

lemma Peak.guard (t : Peak D p c k o B R) {z : ℝ}
    (w : D.Weak q) (small : ∀ i ∈ D.V, ‖q i - q (k o)‖ ≤ R)
    (lo : price c (D.obj p).dist ≤ price c (D.obj q).dist)
    (up : cost D q k ≤ cost D p k + z) :
    0 ≤ z ∧ (z = 0 → moment D.V q (k o) ≤ moment D.V p (k o)) := by
  have cond (v : z ≤ 0) : 0 ≤ z ∧ moment D.V q (k o) ≤ moment D.V p (k o) := by
    have e : cost D q k ≤ cost D p k := by linarith only [up,v]
    have h := t.compare w small e
    have a : score D q c k ≤ score D p c k := h.best
    refine ⟨?_,h.spread (le_antisymm (sub_le_sub lo e) a)⟩
    unfold score at a
    linarith only [a,up,lo]
  exact ⟨le_of_not_gt fun n => n.not_ge (cond n.le).1,fun e => (cond e.le).2⟩

end GP.Chroma
end

/-! Tree trials and simultaneous comparison of colored spanning trees. -/

noncomputable section
namespace GP.Chroma
open Finset Poly Spectrum Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ} {A : Network (space D p k)}

lemma Best.trial (t : Best A) {X : Type} {l : Filter X} {q : X → I → Plane}
    {w : X → A.V → Plane} (mq : Tendsto q l (𝓝 p)) (mw : Tendsto w l (𝓝 (draw A)))
    (agree : ∀ x i, w x (A.m i) = q x (k i)) :
    ∀ᶠ x in l, cost D (q x) k ≤ A.N.length (w x) univ := by
  have mv (v : A.V) : ∃ f : X → D.X, Tendsto f l (𝓝 (loc A v)) ∧
      FixedEnds (loc A v) f ∧ ∀ᶠ x in l, D.proj (q x) (f x) = w x v := by
    by_cases u : v ∈ Set.range A.m
    · rcases u with ⟨i,rfl⟩
      refine ⟨fun _ => loc A (A.m i),tendsto_const_nhds,fun _ _ _ => rfl,Eventually.of_forall ?_⟩
      intro x
      rw [at_mark,proj_mark,agree]
    have no := t.unmarked u
    obtain ⟨f,tf,h⟩ := t.toPlaced.move (t.interior u) no mq
      (((continuous_apply v).tendsto (draw A)).comp mw)
    exact ⟨f,tf,fun i e => False.elim (no ⟨i.val,by rw [e]⟩),h⟩
  choose f conv stay pos using mv
  have here : ∀ᶠ x in l, ∀ v, D.proj (q x) (f v x) = w x v := eventually_all.mpr pos
  have free : ∀ᶠ x in l, ∀ e, D.Clear (q x) (f (A.N.src e) x) (f (A.N.dst e) x) :=
    eventually_all.mpr (fun e => (t.clear e).stable t.toPlaced mq
      (conv _) (conv _) (stay _) (stay _))
  filter_upwards [here,free,mq.eventually (pos_near t.pos)] with x pq hv good
  have s : D.Placed (q x) := ⟨t.disk,good,t.many⟩
  let Y : Network (space D (q x) k) :=
    ⟨A.V,A.E,A.N,A.conn,fun v => f v x,A.m,
      funext fun i => (stay _ _ (at_mark A i) x).trans (at_mark A i)⟩
  apply le_trans (Marked.S_le (Z := space D (q x) k) (t.disk.conn.laws _) Y)
  apply sum_le_sum
  intro e _
  have e0 := (hv e).direct s
  unfold Direct at e0
  rw [pq,pq] at e0
  exact e0.le

lemma Best.length (t : Best A) : A.N.length (draw A) univ = cost D p k :=
  (sum_congr rfl (fun e _ => (t.straight e).symm)).trans t.value

/-- The union of the edges of all ordinary minimum trees on the colors.
Endpoints are the actual representatives. No restriction to the chosen mesh occurs here. -/
def candidates (D : Poly I) (p : I → Plane) (c : D.V → J) :=
  univ.filter fun a : Sym2 I => ∃ W : TreeList c, IsMST c (D.obj p).dist W ∧
    ∃ e : indices J, s((W.val.src e).val,(W.val.dst e).val) = a

lemma Peak.candidate (t : Peak D p c k o B R) {W : TreeList c}
    (w : Exact c (D.obj p).dist W) (e : indices J) :
    s((W.val.src e).val,(W.val.dst e).val) ∈ candidates D p c := by
  have nn : ∀ i j, 0 ≤ (D.obj p).dist i j := fun _ _ => (t.disk.conn.laws p).nn _ _
  exact mem_filter.mpr ⟨mem_univ _,W,(exact_iff o (fun j => ⟨k j,t.sec j⟩) nn W).mp w,e,rfl⟩

lemma Peak.in_mesh (t : Peak D p c k o B R) (g : D.Placed p) (h : D.Delaunay p) :
    candidates D p c ⊆ D.E := by
  intro a ha
  obtain ⟨W,m,e,rfl⟩ := (mem_filter.mp ha).2
  have nn : ∀ i j, 0 ≤ (D.obj p).dist i j := fun _ _ => (t.disk.conn.laws p).nn _ _
  have w := (exact_iff o (fun j => ⟨k j,t.sec j⟩) nn W).mpr m

  let i := W.val.src e
  let j := W.val.dst e
  have tr : (W.val.mapV c).IsTree := ⟨W.property,by
    rw [Fintype.card_fin];have := t.many;omega⟩
  have ne : i ≠ j := fun a => tr.no_loop e (congrArg c a)
  have eq : (D.obj p).dist i j = colorDist c (D.obj p).dist (c i) (c j) := congrFun w.2 e
  have nb : D.NoBypass p i j := by
    intro x a b
    exact w.1.no_bypass e (c x) ((color_le t.sec _ i x).trans_lt (a.trans_eq eq))
      ((color_le t.sec _ x j).trans_lt (b.trans_eq eq))
  exact nb.edge g h ne



def pick (i : I) : (I → Plane) →ₗ[ℝ] Plane := LinearMap.proj i
def rate (p : I → Plane) (e : Sym2 I) : (I → Plane) →ₗ[ℝ] ℝ :=
  Sym2.lift (β := (I → Plane) →ₗ[ℝ] ℝ)
    ⟨fun i j : I => (slope (p j - p i)).comp (pick j - pick i),
      fun i j => by
        refine LinearMap.ext ?_
        intro v
        change slope (p j - p i) (v j-v i) = slope (p i - p j) (v i-v j)
        rw [← neg_sub (p j),← neg_sub (v j)]
        simp only [slope, LinearMap.coe_mk, AddHom.coe_mk, inner_neg_left, inner_neg_right, neg_neg, norm_neg]⟩ e

lemma support_edge (g : D.Placed p) (i j : D.V) (m : s(i.val,j.val) ∈ D.E)
    (v : I → Plane) :
    (D.obj p).dist i j + rate p s(i.val,j.val) v ≤ (D.obj (p+v)).dist i j := by
  rw [g.disk.length_eq p m,g.disk.length_eq (p+v) m,Pi.add_apply,Pi.add_apply,
    show p j + v j - (p i + v i) = (p j-p i)+(v j-v i) by abel]
  have ne : i ≠ j := fun h => (g.disk.verts m).2.2 (congrArg Subtype.val h)
  have z := (g.apart i j ne).trans_eq (g.disk.length_eq p m)
  exact support (p j-p i) (v j-v i) (norm_pos_iff.mp z)

end GP.Chroma
end

noncomputable section
namespace GP.Chroma
open Finset Poly Spectrum Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ}

def Balanced (D : Poly I) (p : I → Plane) (c : D.V → J) (d : ℝ) (v : I → Plane) (u : ℝ) :=
  ∀ e ∈ candidates D p c, rate p e v = u * (edgeCost p e - d)

lemma total_eq {T W : TreeList c} (u : Exact c (D.obj p).dist T)
    (v : Exact c (D.obj p).dist W) :
    ∑ e, T.val.wt (D.obj p).dist e = ∑ e, W.val.wt (D.obj p).dist e := by
  rw [u.2,v.2]
  exact u.1.eq v.1

theorem comparison (t : Peak D p c k o B R) (g : D.Placed p) (h : D.Delaunay p) :
    ∃ d > 0, ∀ᶠ v in 𝓝 (0 : I → Plane), ∀ u,
      Balanced D p c d v u → price c (D.obj p).dist ≤ price c (D.obj (p+v)).dist := by
  have nn (q : I → Plane) (x y : D.V) : 0 ≤ (D.obj q).dist x y := (g.disk.conn.laws _).nn _ _
  obtain ⟨T,a⟩ := realize t.sec o (nn p)
  let x := T.val.wt (D.obj p).dist
  have pos : 0 < ∑ i, x i := by
    have n : 0 < Fintype.card J - 1 := by have := t.many;omega
    let e : indices J := ⟨0,n⟩
    have tree : (T.val.mapV c).IsTree := ⟨T.property,by rw [Fintype.card_fin];omega⟩
    exact lt_of_lt_of_le (g.apart _ _ (show T.val.src e ≠ T.val.dst e from
      fun a => tree.no_loop _ (congrArg c a))) (single_le_sum (f := x) (fun _ _ => nn p _ _) (mem_univ e))
  have an : 0 ≤ sortedAlt x := alt_nn (fun _ => nn p _ _)
  have n : 0 < Fintype.card (indices J) := by
    unfold indices;rw [Fintype.card_fin];have := t.many;omega
  let d := offset (∑ i, x i) (sortedAlt x) (Fintype.card (indices J))
  refine ⟨d,by unfold d offset;positivity,?_⟩
  have ss := stable t.sec o (nn p) (ct_dist g.disk)
  have st : ∀ᶠ q in 𝓝 p, ∀ W : TreeList c,
      Antitone (W.val.wt (D.obj p).dist ∘ order (W.val.wt (D.obj q).dist)) := by
    apply eventually_all.mpr
    intro W
    have cc : Continuous fun q => W.val.wt (D.obj q).dist :=
      continuous_pi fun e => ct_dist g.disk _ _
    exact (cc.tendsto p).eventually (Layers.locally_sorted _)
  have tend : Tendsto (fun v : I → Plane => p+v) (𝓝 0) (𝓝 p) := by
    have a : Continuous (fun v => p+v) := continuous_const.add continuous_id
    simpa using a.tendsto 0
  filter_upwards [tend.eventually ss,tend.eventually st] with v old sort
  intro u b
  obtain ⟨W,w⟩ := realize t.sec o (nn (p+v))
  have pre := old W w
  have ev := pre.eval t.sec o (nn p)
  let y := W.val.wt (D.obj p).dist
  have sum : ∑ i, y i = ∑ i, x i := total_eq pre a
  have altEq : sortedAlt y = sortedAlt x := by
    have r : Fee.charge y = Fee.charge x := ev.symm.trans (a.eval t.sec o (nn p))
    rw [Fee.charge,Fee.charge,sum] at r
    have eq := Fee.sq_cost (∑ i, x i) (sortedAlt y)
    rw [r] at eq
    exact (sq_eq_sq₀ (alt_nn (x := y) fun _ => nn p _ _) an).mp (by
      linarith only [eq,Fee.sq_cost (∑ i, x i) (sortedAlt x)])
  rw [ev,w.eval t.sec o (nn _)]
  refine compare_step (fun _ => nn p _ _) (sort W) (pos.trans_eq sum.symm) n (t := u) ?_
  intro e
  let i := W.val.src e
  let j := W.val.dst e
  have edge := t.candidate pre e
  have mem := t.in_mesh g h edge
  have eq : edgeCost p s(i.val,j.val) = (D.obj p).dist i j := (g.disk.length_eq p mem).symm
  have s := support_edge g i j mem v
  rw [b _ edge,eq] at s
  change y e + u*(y e-offset (∑ i, y i) (sortedAlt y) _) ≤ _
  rw [sum,altEq]
  exact s

end GP.Chroma
end

noncomputable section
namespace GP.Chroma
open Finset Poly Spectrum Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ} {A : Network (space D p k)}

def idle {V : Finset I} (k : J → V) :=
  V \ univ.image (fun i => (k i).val)

abbrev Params (A : Network (space D p k)) :=
  (A.E → ℝ) × (idle k → Plane)

def travel (g : Best A) (o : J) :
    Params A →ₗ[ℝ] (A.V → Plane) :=
  (g.red.tree.motion (A.m o) (dir A)).comp (LinearMap.fst ..)

def vel (g : Best A) (o : J) : Params A →ₗ[ℝ] (I → Plane) :=
  LinearMap.pi fun i =>
    if e : ∃ j, (k j).val = i then (LinearMap.proj (A.m e.choose)).comp (travel g o)
    else if b : i ∈ idle k then (LinearMap.proj (⟨i,b⟩ : idle k)).comp (LinearMap.snd ..)
    else 0

lemma vel_mark (t : Peak D p c k o B R) (g : Best A) (x : Params A) (i : J) :
    vel g o x (k i) = travel g o x (A.m i) := by
  have e : ∃ j, (k j).val = (k i).val := ⟨i,rfl⟩
  simp only [vel,LinearMap.pi_apply,dite_eq_left e,t.sec.injective (Subtype.ext e.choose_spec)]
  rfl

lemma vel_idle (g : Best A) (x : Params A) (i : idle k) :
    vel g o x i = x.2 i := by
  have e : ¬ ∃ j, (k j).val = i.val := by
    rintro ⟨j,m⟩
    exact (mem_sdiff.mp i.property).2 (mem_image.mpr ⟨j,mem_univ _,m⟩)
  simp only [vel,LinearMap.pi_apply,dite_eq_right e,dite_eq_left i.property]
  rfl

lemma visible (t : Peak D p c k o B R) (g : Best A) (x : Params A)
    (z : ∀ i ∈ D.V, vel g o x i = 0) : x = 0 := by
  apply Prod.ext
  · by_contra nz
    let _ : Nonempty (space D p k).I := ⟨o⟩
    obtain ⟨i,j,ne⟩ := g.red.tree.visible g.trivalent g.dirs.ne
      (g.red.tree.motion_follows (A.m o) (dir A) x.1) nz
    apply ne
    change travel g o x (A.m i) = travel g o x (A.m j)
    rw [← vel_mark t g,← vel_mark t g,z _ (k i).property,z _ (k j).property]
  · funext i
    rw [← vel_idle (o := o) g,z _ (mem_sdiff.mp i.property).1]
    rfl

lemma dimension (t : Peak D p c k o B R) (g : Best A) :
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
  have j : Function.Injective (fun i => (k i).val) := Subtype.val_injective.comp t.sec.injective
  rw [card_image_of_injective _ j,card_univ] at h
  rw [Module.finrank_prod,Module.finrank_pi,Module.finrank_pi_fintype]
  have f : Fintype.card (idle k) = D.V.card - Fintype.card J := by
    rw [Fintype.card_coe,idle,card_sdiff_of_subset sub,card_image_of_injective _ j,card_univ]
  simp [Plane]
  rw [Fintype.card_coe] at f
  omega

end GP.Chroma
end

noncomputable section
namespace GP.Chroma
open Finset Poly Spectrum Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ} {A : Network (space D p k)}

lemma near_zero (t : Peak D p c k o B R) (g : Best A) (h : D.Delaunay p)
    (sm : Smaller I D.V.card) :
    ∃ d > 0, ∀ᶠ x in 𝓝 (0 : Params A), ∀ u, Balanced D p c d (vel g o x) u →
    0 ≤ ∑ i, x.1 i ∧ ((∑ i, x.1 i) = 0 → moment D.V (p + vel g o x) (k o) ≤ moment D.V p (k o)) := by
  obtain ⟨d,pd,a⟩ := comparison t g.toPlaced h
  refine ⟨d,pd,?_⟩
  have tv : Tendsto (vel g o) (𝓝 0) (𝓝 0) := by
    simpa using (vel g o).continuous_of_finiteDimensional.tendsto 0
  have tp : Tendsto (fun x => p + vel g o x) (𝓝 0) (𝓝 p) := by
    simpa using tv.const_add p
  have tw : Tendsto (fun x => draw A + travel g o x) (𝓝 0) (𝓝 (draw A)) := by
    have u : Continuous fun x => draw A + travel g o x :=
      continuous_const.add (travel g o).continuous_of_finiteDimensional
    simpa using u.tendsto 0
  have tr := g.trial tp tw (fun x i => by simp only [Pi.add_apply,drawn_mark,vel_mark t])
  have box : ∀ᶠ x in 𝓝 (0 : Params A), ∀ i ∈ D.V,
      ‖(p + vel g o x) i - (p + vel g o x) (k o)‖ ≤ R := by
    apply eventually_all.mpr
    intro i
    by_cases b : i ∈ D.V
    · have u := ((continuous_apply i).sub (continuous_apply (k o).val)).tendsto p
      exact ((u.comp tp).norm.eventually_lt_const (t.room sm g i b)).mono (fun _ m _ => m.le)
    exact Eventually.of_forall (fun _ m => (b m).elim)

  have lengths := (continuous_fst.tendsto (0 : Params A)).eventually
    (g.dirs.local_length g.red.tree (A.m o))
  filter_upwards [tv.eventually a,tp.eventually (pos_near g.pos),tr,box,lengths] with x ok w b m e
  intro u eq
  have upper : cost D (p + vel g o x) k ≤ cost D p k + ∑ i, x.1 i :=
    b.trans_eq (e.trans (by rw [g.length]))
  exact t.guard w.weak m (ok u eq) upper

omit [Fintype I] in
lemma no_motion {v : I → Plane} {S : Finset I} {a : I} (pin : v a = 0)
    (hp : moment S (p + v) a ≤ moment S p a) (hm : moment S (p + -v) a ≤ moment S p a) :
    ∀ i ∈ S, v i = 0 := by
  have eq : moment S (p+v) a + moment S (p+ -v) a =
      2 * moment S p a + 2 * ∑ i ∈ S, ‖v i‖^2 := by
    unfold moment
    rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.neg_apply,pin,neg_zero,add_zero]
    rw [show p i + v i - p a = (p i - p a) + v i by abel,
      show p i + -v i - p a = (p i - p a) - v i by abel,
      norm_add_sq_real,norm_sub_sq_real (p i-p a) (v i)]
    ring
  have nn (i : I) (_ : i ∈ S) : 0 ≤ ‖v i‖^2 := sq_nonneg _
  have zero : (∑ i ∈ S, ‖v i‖^2) = 0 :=
    le_antisymm (by linarith only [hp,hm,eq]) (sum_nonneg nn)
  exact fun i m => norm_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg nn).mp zero i m))

theorem immobile (t : Peak D p c k o B R) (g : Best A) (h : D.Delaunay p)
    (sm : Smaller I D.V.card) :
    ∃ d > 0, ∀ (x : Params A) u, Balanced D p c d (vel g o x) u → x = 0 := by
  obtain ⟨d,pd,b⟩ := near_zero t g h sm
  refine ⟨d,pd,?_⟩
  intro x u eq
  have both := b.and ((continuous_neg.tendsto (0 : Params A)).eventually (by simpa only [neg_zero] using b))
  obtain ⟨r,hr,hp,hn⟩ := along_zero both x
  have plus := hp (r*u) (fun e m => by
    rw [map_smul,map_smul,smul_eq_mul,eq e m,mul_assoc])
  have minus := hn (-(r*u)) (fun e m => by
    rw [map_neg,map_neg,map_smul,map_smul,smul_eq_mul,eq e m,neg_mul,mul_assoc])
  have zero : (∑ i, (r • x).1 i) = 0 := by
    have a := minus.1
    simp only [Prod.fst_neg,Pi.neg_apply,sum_neg_distrib] at a
    exact le_antisymm (neg_nonneg.mp a) plus.1
  have lo := minus.2 (by simp only [Prod.fst_neg,Pi.neg_apply,sum_neg_distrib,zero,neg_zero])
  rw [map_neg] at lo
  have pin : vel g o (r • x) (k o) = 0 := by
    rw [vel_mark t]
    exact congrFun (g.red.tree.motion_pinned (A.m o) (dir A) (r • x).1) none
  exact (smul_eq_zero.mp (visible t g _ (no_motion pin (plus.2 zero) lo))).resolve_left hr.ne'

end GP.Chroma
end

noncomputable section
namespace GP.Chroma
open Finset Poly Spectrum Filter Topology
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ} {A : Network (space D p k)}
/-- The length rates are observed on the candidate edges only. -/
def slopes (g : Best A) (o : J) (c : D.V → J) :
    Params A →ₗ[ℝ] (candidates D p c → ℝ) :=
  LinearMap.pi fun e => (rate p e.val).comp (vel g o)

/-- Zero rates imply injectivity. The edge count then forces a bijection
and identifies the entire candidate graph. Prescribing the rates ℓ(e) − d
a second time forces all the lengths to equal d. -/
theorem rigid (t : Peak D p c k o B R) (sm : Smaller I D.V.card)
    (g : Best A) (h : D.Delaunay p) :
    candidates D p c = D.E ∧ ∃ d > 0, D.Regular p d := by
  obtain ⟨d,pos,b⟩ := immobile t g h sm
  let E := candidates D p c
  let L := slopes g o c
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply b x 0
    intro e m
    rw [zero_mul]
    exact congrFun hx ⟨e,m⟩
  have count : Module.finrank ℝ (Params A) = D.E.card :=
    Nat.add_right_cancel ((dimension t g).trans t.disk.count.symm)
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [count,Module.finrank_pi,Fintype.card_coe] at le
  have all : E = D.E := eq_of_subset_of_card_le (t.in_mesh g.toPlaced h) le
  have dim : Module.finrank ℝ (Params A) = Module.finrank ℝ (E → ℝ) := by
    rw [count,Module.finrank_pi,Fintype.card_coe,all]
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp inj
    (fun e => edgeCost p e.val - d)
  have zero : x = 0 := by
    apply b x 1
    intro e m
    rw [one_mul]
    exact congrFun hx ⟨e,m⟩
  rw [zero,map_zero] at hx
  refine ⟨all,d,pos,?_⟩
  intro i j m
  have mem : s(i,j) ∈ E := by rw [all]; exact m
  exact sub_eq_zero.mp (congrFun hx.symm ⟨_,mem⟩)

end GP.Chroma
end
