module

public import GP.Perimeter

/-!
# 最远标记必为树叶

在最远的标记处作圆的切线。平行于切线的短截线穿过相邻的每一片三角形。
若这个标记没有被树使用，短截线给出严格短于两条边界边的路径。
-/

@[expose] public section

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

namespace SectionLine
variable {x y u : Plane} {h : ℝ}

/-- 沿着与 u 相反的方向量取有向长度。 -/
def coord (u x : Plane) := -(u 0 * x 0 + u 1 * x 1) / ‖u‖

lemma nz (m : 0 < det u x) : u ≠ 0 := by
  rintro rfl
  simp [det] at m

lemma squares (x : Plane) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

lemma strict (m : 0 < det u x) : |coord u x| < ‖x‖ := by
  have pos := norm_pos_iff.mpr (nz m)
  rw [coord,abs_div,abs_neg,abs_of_pos pos,div_lt_iff₀ pos]
  apply lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (norm_nonneg _) pos.le)
  rw [sq_abs,mul_pow,squares,squares]
  have sq := sq_pos_of_pos m
  unfold det at sq
  linarith only [show (u 0 * x 0 + u 1 * x 1)^2 + (u 0 * x 1 - u 1 * x 0)^2 =
    (x 0 ^ 2 + x 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) by ring,sq]

lemma advance (m : 0 < det u x) (n : det u x = det u y) (p : 0 < det x y) :
    coord u x + ‖y-x‖ = coord u y := by
  have nu := nz m
  obtain ⟨t,e⟩ := det_zero_span nu (v := y-x) (by rw [det_sub_right,n,sub_self])
  have neg : t < 0 := by
    have l : 0 < det x (y-x) := by rw [det_sub_right,show det x x = 0 by unfold det; ring,sub_zero];exact p
    rw [e,det_smul_right,det_swap x u] at l
    exact neg_of_mul_pos_left l (neg_nonpos.mpr m.le)
  have eq := sub_eq_iff_eq_add.mp e
  rw [coord,coord,e,norm_smul,Real.norm_of_nonpos neg.le,eq]
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr nu]
  linear_combination -t * squares u

/-- 以 z 为圆心，a 为圆周上的点。所有与 a 不重合的盘内点
都在经过 a 的切线的严格内侧。 -/
lemma tangent (z a : Plane) : ∃ u, ∀ b, ‖b-z‖ ≤ ‖a-z‖ → b ≠ a → 0 < det u (b-a) := by
  let u : Plane := WithLp.toLp 2 (fun i => if i = 0 then z 1 - a 1 else a 0 - z 0)
  refine ⟨u,fun b le ne => ?_⟩
  have low := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
  have hi := pow_le_pow_left₀ (norm_nonneg _) le 2
  simp only [squares,PiLp.sub_apply] at low hi
  norm_num [det,u,PiLp.sub_apply]
  linarith only [low,hi]

end SectionLine
end GP.Poly
end
noncomputable section
namespace GP.Poly
open Finset Mesh Family SectionLine Filter Topology
open scoped Classical

variable {I : Type} [Fintype I] {D : Poly I} {p : I → Plane} {i j k : D.V}
  {u : Plane} {r : ℝ} {R : Rooms D p}

def Exposed (D : Poly I) (p : I → Plane) (i : D.V) (u : Plane) : Prop :=
  ∀ ⦃a⦄, s(i.val,a) ∈ D.E → 0 < det u (p a - p i)

/-- 同时截取所有邻边，让每个截点到 i 的距离小于 r。 -/
lemma Exposed.section_points (h : D.Exposed p i u) (g : D.Placed p) (pos : 0 < r) :
    ∃ ε > 0, ∃ x : D.V → D.X, ∀ (a : D.V), s(i.val,a.val) ∈ D.E →
      x a ∈ D.interval p (D.mark i) (D.mark a) ∧
      D.intrinsic p (D.mark i) (x a) < r ∧
      det u (D.proj p (x a) - p i) = ε ∧
      ∃ t : ℝ, 0 < t ∧ D.proj p (x a) - p i = t • (p a - p i) := by
  let height (a : D.V) := det u (p a - p i)
  have small : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ a : D.V, s(i.val,a.val) ∈ D.E →
      ε / height a < 1 ∧ ε / height a * D.intrinsic p (D.mark i) (D.mark a) < r := by
    refine eventually_all.mpr fun a => ?_
    have c : Continuous (fun t : ℝ => t / height a) := continuous_id.div_const _
    have m := (c.tendsto 0).eventually_lt_const (by simp : (0 : ℝ) / height a < 1)
    have n := ((c.mul continuous_const).tendsto 0).eventually_lt_const
      (by simpa using pos : (0 : ℝ) / height a * D.intrinsic p (D.mark i) (D.mark a) < r)
    filter_upwards [m.filter_mono nhdsWithin_le_nhds,n.filter_mono nhdsWithin_le_nhds] with t l k _
    exact ⟨l,k⟩
  have above : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,hε,sm⟩ := (above.and small).exists
  refine ⟨ε,hε,?_⟩
  let x (a : D.V) : D.X :=
    if n : s(i.val,a.val) ∈ D.E then
      let t : Interval := ⟨ε / height a,(div_pos hε (h n)).le,(sm a n).1.le⟩
      (in_segment g.disk.conn (x := D.mark i) (y := D.mark a) (cellE n)
        (by simp) (by simp) t p).choose
    else D.mark i
  refine ⟨x,fun a n => ?_⟩
  let t : Interval := ⟨ε / height a,(div_pos hε (h n)).le,(sm a n).1.le⟩
  have seg := in_segment g.disk.conn (x := D.mark i) (y := D.mark a) (cellE n)
    (by simp) (by simp) t p
  have eq : x a = seg.choose := by simp only [x,dite_eq_left n]
  rw [eq]
  obtain ⟨inc,b,d⟩ := seg.choose_spec
  have dev : D.proj p seg.choose - p i = t.val • (p a - p i) := by
    rw [proj,b,dev_blend,show dev p (D.mark a).val = p a from proj_mark _ _ _,
      show dev p (D.mark i).val = p i from proj_mark _ _ _,mix,add_sub_cancel_left]
  refine ⟨inc,d.trans_lt (sm a n).2,?_,t.val,div_pos hε (h n),dev⟩
  rw [dev,det_smul_right]
  exact div_mul_cancel₀ _ (h n).ne'

/-- 两个截点之间的整段都落在顶点的无障碍邻域内。 -/
lemma Rooms.near_pass (ok : ∀ z, D.intrinsic p (D.mark i) z < 3*r → z ∈ R.free)
    {x y : D.X} (l : D.intrinsic p (D.mark i) x < r)
    (m : D.intrinsic p (D.mark i) y < r) {a b : R.Flag} (ha : R.base a = x)
    (hb : R.base b = y) : R.Go a b (D.intrinsic p x y) := by
  subst x y
  apply Rooms.free_pass
  intro z t
  have g := R.place.disk.conn
  have law := g.laws p
  apply ok
  apply lt_of_le_of_lt (law.tri _ (R.base a) _)
  apply lt_of_le_of_lt (add_le_add le_rfl
    ((g.order t).trans (law.tri _ (D.mark i) _)))
  rw [law.symm (R.base a) (D.mark i)]
  linarith only [l,m]

/-- 从入边的截点走到出边的截点。经过一个三角形，有向坐标就严格增大，
增量恰好是走过的长度。若走不到出边，就在可达截点中取坐标最大的一个，
相邻三角形将给出更远的可达截点。 -/
theorem Rooms.shortcut (ex : D.Exposed p i u)
    (op : ∀ᶠ z in 𝓝 (D.mark i), z ∈ R.free) (l : D.Free j.val i.val) (m : D.Free i.val k.val) :
    ∃ x ∈ D.interval p (D.mark i) (D.mark j), ∃ y ∈ D.interval p (D.mark i) (D.mark k),
    ∀ a b : R.Flag, R.base a = x → R.base b = y →
      ∃ d < D.intrinsic p (D.mark i) x + D.intrinsic p (D.mark i) y, R.Go a b d := by
  obtain ⟨δ,hd,ok⟩ := R.place.ball _ op
  let ρ := δ / 3
  have near : ∀ z, D.intrinsic p (D.mark i) z < 3*ρ → z ∈ R.free := by
    intro z h
    exact ok z (by unfold ρ at h;linarith only [h])
  obtain ⟨ε,pe,x,h⟩ := ex.section_points R.place (show 0 < ρ by unfold ρ;positivity)
  let ray (v : D.V) := D.proj p (x v) - p i
  let f (v : D.V) := coord u (ray v)
  let adj (v : D.V) := s(i.val,v.val) ∈ D.E
  have g := R.place.disk
  have first : adj j := by unfold adj;rw [Sym2.eq_swap];exact l.1
  have last : adj k := m.1
  have fit (v : D.V) (e : adj v) : (x v).val ∈ simplex {i.val,v.val} :=
    R.place.in_cell (cellE e) (x := D.mark i) (y := D.mark v)
      (by simp) (by simp) (h v e).1
  have bound (v : D.V) (e : adj v) : |f v| < D.intrinsic p (D.mark i) (x v) := by
    have d : D.Direct p (D.mark i) (x v) :=
      Hop.direct g.conn ⟨_,cellE e,by simp,fit v e⟩ p
    rw [d,proj_mark]
    exact strict (pe.trans_eq (h v e).2.2.1.symm)
  refine ⟨_,(h j first).1,_,(h k last).1,fun a b ha hb => ?_⟩
  let P (v : D.V) := ∀ q : R.Flag, R.base q = x v → R.Go a q (f v - f j)
  have start : P j := by
    intro q eq
    rw [sub_self]
    exact Rooms.same_place (ha.trans eq.symm) (by
      rw [ha];exact ok _ ((h j first).2.1.trans (by unfold ρ;linarith)))
  let S := univ.filter (fun v => adj v ∧ P v)
  obtain ⟨v,mv,top⟩ := exists_max_image S f ⟨j,mem_filter.mpr ⟨mem_univ _,first,start⟩⟩
  obtain ⟨_,ev,pv⟩ := mem_filter.mp mv
  by_cases stop : D.Free i.val v.val
  · have e : v = k := Subtype.ext (g.same_start stop m)
    subst v
    refine ⟨_,?_,pv b hb⟩
    linarith only [(abs_lt.mp (bound j first)).1,(abs_lt.mp (bound k last)).2]
  obtain ⟨w,t⟩ : ∃ w, (i.val,v.val,w) ∈ D.T := by
    by_contra! no
    exact stop ⟨ev,no⟩
  let z : D.V := ⟨w,(g.verts (g.edges t).2.2.1).1⟩
  have ez : adj z := by unfold adj;rw [Sym2.eq_swap];exact (g.edges t).2.2.1
  have step : 0 < det (ray v) (ray z) := by
    obtain ⟨a,pa,ea⟩ := (h v ev).2.2.2
    obtain ⟨b,pb,eb⟩ := (h z ez).2.2.2
    unfold ray
    rw [ea,eb,det_smul_left,det_smul_right]
    exact mul_pos pa (mul_pos pb (R.place.pos t))
  have len : D.intrinsic p (x v) (x z) = ‖ray z - ray v‖ := by
    have d : D.Direct p (x v) (x z) := Hop.direct g.conn
      ⟨_,cellT t,simplex_sub (by simp [insert_subset_iff]) (fit v ev),
        simplex_sub (by simp [insert_subset_iff,z]) (fit z ez)⟩ p
    unfold ray
    rw [d,sub_sub_sub_cancel_right];rfl
  have inc : f v + D.intrinsic p (x v) (x z) = f z := by
    rw [len]
    exact advance (pe.trans_eq (h v ev).2.2.1.symm)
      ((h v ev).2.2.1.trans (h z ez).2.2.1.symm) step
  have pz : P z := by
    intro q eq
    obtain ⟨y,ey⟩ := R.onto (x v)
    rw [← inc,add_sub_right_comm]
    exact (pv _ ey).add (Rooms.near_pass near (h v ev).2.1 (h z ez).2.1 ey eq)
  have good : f z ≤ f v := top z (mem_filter.mpr ⟨mem_univ _,ez,pz⟩)
  have zero := R.place.separated (le_antisymm (by linarith only [good,inc])
    ((g.conn.laws p).nn (x v) (x z)))
  have same : ray v = ray z := by unfold ray;rw [zero]
  rw [same,show det (ray z) (ray z) = 0 by unfold det;ring] at step
  exact step.false.elim

end GP.Poly
end

/-! 把短截线两端接回原来的边界边，得到严格缩短。 -/

noncomputable section
namespace GP.Poly.Barrier
open Finset Filter Topology
open scoped Classical
variable {I V E : Type} [Fintype I] [Fintype V] [Fintype E]
  {D L : Poly I} {p : I → Plane} {a b c : I}
  {A : Barrier D p V E} {t : Tip D L a b c} {v : V} {e : E}
  {i j k : D.V} {q r s z : A.Flag} {d l : ℝ}

lemma Run.shortcut (g : A.Run q r d) (f : A.Run s z l)
    (jq : A.rooms.base q = D.mark j) (ir : A.rooms.base r = D.mark i)
    (is' : A.rooms.base s = D.mark i) (kz : A.rooms.base z = D.mark k)
    (inward : D.Free j.val i.val) (outward : D.Free i.val k.val)
    {u : Plane} (ex : D.Exposed p i u) (away : D.mark i ∉ A.wall) :
    ∃ d' < d + l, A.rooms.Go q z d' := by
  have op : ∀ᶠ y in 𝓝 (D.mark i), y ∈ A.rooms.free := by
    filter_upwards [A.wall_closed.compl_mem_nhds away] with y h
    exact Or.inl h
  obtain ⟨x,m,y,n,cut⟩ := Rooms.shortcut ex op inward outward
  rw [← ir,← jq] at m
  rw [← is',← kz] at n
  obtain ⟨x',a,_,left⟩ := g.rev.pick m
  obtain ⟨y',b,_,right⟩ := f.pick n
  obtain ⟨w,short,go⟩ := cut x' y' a b
  refine ⟨_,?_,(left.rev.add go).add right⟩
  have conn := A.place.disk.conn
  have h : D.intrinsic p (A.rooms.base q) x + D.intrinsic p x (A.rooms.base r) = d :=
    Eq.trans (conn.reverse_interval m) g.length
  have j : D.intrinsic p (A.rooms.base s) y + D.intrinsic p y (A.rooms.base z) = l :=
    Eq.trans n f.length
  rw [(conn.laws _).symm x,ir] at h
  rw [is'] at j
  rw [(conn.laws _).symm x]
  linarith only [short,h,j]

namespace Root
variable (h : A.Root t v e)
include h

/-- 只在一个叶子处把两岸分开。弧长沿每条最短路段的增量不超过段长。
因此只要经过 i 时能留在同一个面内，连续两条边界边就是最短路。 -/
theorem chain (marks : A.marks = Set.range D.mark) (sides : A.OnlySides)
    (g : A.Run q r d) (p' : A.Run s z l)
    (jq : A.rooms.base q = D.mark j) (ir : A.rooms.base r = D.mark i)
    (is' : A.rooms.base s = D.mark i) (kz : A.rooms.base z = D.mark k)
    (inward : D.Free j.val i.val) (outward : D.Free i.val k.val)
    (away : D.mark i ∉ A.wall)
    {w} (go : A.rooms.Go q z w) : d + l ≤ w := by
  let disk := A.place.disk
  let len (x : I) := if m : x ∈ D.V then euclid (p x) (p (disk.successor ⟨x,m⟩)) else 0
  have value {i j : D.V} {q r d} (l : A.rooms.base q = D.mark i)
      (r' : A.rooms.base r = D.mark j) (m : D.Free i.val j.val) (w : A.Run q r d) :
      len i = d := by
    have eq := w.developed
    unfold Rooms.point at eq
    rw [l,r',proj_mark,proj_mark] at eq
    simp only [len,dite_eq_left i.property,disk.same_start (disk.follows i) m,eq]
  obtain ⟨f,arc⟩ := (disk.reroot t.sides.2).arc len
  have bound : ∀ ⦃q r d⦄, A.Run q r d → h.score (len c) f r ≤ h.score (len c) f q + d := by
    intro a b c run
    refine h.test marks sides arc ?_ run
    intro x y l r d e k m n
    rw [value e k m n]
    exact ⟨n.taut.pass.nn,le_rfl⟩
  have low := A.estimate _ bound g.start p'.finish go
  have same : A.rooms.Go r s 0 := Rooms.same_place (ir.trans is'.symm) (Or.inl (ir.symm ▸ away))
  rw [h.step arc is' kz outward p',← h.zero ir is' same,h.step arc jq ir inward g,
    value jq ir inward g,value is' kz outward p'] at low
  linarith only [low]

/-- 有严格支撑线的标记一定在树上。否则短截线会缩短一段最短路。 -/
theorem exposed (marks : A.marks = Set.range D.mark) (sides : A.OnlySides)
    (doors : ∀ w, A.atV w ∈ A.marks → w ≠ v → A.atV w ∈ A.doors)
    {u : Plane} (ex : D.Exposed p i u) : D.mark i ∈ A.wall := by
  by_contra away
  obtain ⟨j,hj⟩ := A.place.disk.permutes.2 i
  have l := A.place.disk.follows j
  rw [hj] at l
  have n := A.place.disk.follows i
  obtain ⟨q,r,_,jq,ir,g⟩ := h.side_run marks sides doors (i := j) (j := i) l
  obtain ⟨s,z,_,is',kz,f⟩ := h.side_run marks sides doors (i := i)
    (j := A.place.disk.successor i) n
  obtain ⟨_,less,go⟩ := g.shortcut f jq ir is' kz l n ex away
  exact less.not_ge (h.chain marks sides g f jq ir is' kz l n away go)

end Root
end GP.Poly.Barrier
end
/-! 现在把凸角引理用于以代表 k(o) 为圆心的最小包围圆。 -/

noncomputable section
namespace GP.Chroma
open Poly Finset
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {c : D.V → J} {k : J → D.V} {o : J} {B R : ℝ} {T : Network (space D p k)}

/-- 取一个只属于一片三角形的顶点作为展开边界的起点。
这个起点与用来量距离的圆心 k(o) 可以不同。 -/
theorem Peak.exposed (t : Peak D p c k o B R) (sm : Smaller I D.V.card) (g : Best T)
    {i : D.V} {w : Plane} (ex : D.Exposed p i w) : i ∈ Set.range k := by
  obtain ⟨L,a,b,z,u⟩ := g.toPlaced.tip
  let doors := Set.range D.mark \ {D.mark u.root}
  have sub : doors ⊆ Set.range D.mark := Set.sdiff_subset
  let A := g.fence doors sub
  have out : ¬∀ v, L.At (A.atV v).val := by
    intro all
    let s := Retile.refl g.toPlaced
    apply t.prune sm g s rfl (u.hinge.cut_side s u.eq u.fewer)
    intro v
    have m : s.up (loc T v) = loc T v := s.down_up _
    rw [m]
    exact all v
  obtain ⟨v,l⟩ := Barrier.at_tip (A := A) u rfl out
  obtain ⟨e,m⟩ := A.incidence v
  have h : A.Root u v e := ⟨l,m,fun f => f.2 l⟩
  have d (w) (a : A.atV w ∈ A.marks) (n : w ≠ v) : A.atV w ∈ A.doors :=
    ⟨a,fun b => n (A.inj (Eq.trans b l.symm))⟩
  obtain ⟨j,mem⟩ := Set.mem_iUnion.mp (h.exposed rfl (t.only_sides sm g doors sub) d ex)
  have used (v : T.V) (hit : D.mark i = loc T v) : i ∈ Set.range k := by
    have yes : v ∈ Set.range T.m := by
      by_contra no
      exact g.unused v no i hit.symm
    obtain ⟨a,rfl⟩ := yes
    exact ⟨a,D.mark_inj ((at_mark T a).symm.trans hit.symm)⟩
  rcases g.toPlaced.cases mem with x|x|x
  · exact used (T.N.src j) x
  · exact used (T.N.dst j) x
  exact ((A.open_edge j _ x).1 ⟨i,rfl⟩).elim

/-- 对任意圆心，每个最远标记都是树叶。 -/
theorem Peak.farthest (t : Peak D p c k o B R) (sm : Smaller I D.V.card) (g : Best T)
    (z : Plane) {i : D.V} (far : ∀ a : D.V, ‖p a - z‖ ≤ ‖p i - z‖) : i ∈ Set.range k := by
  obtain ⟨u,hu⟩ := SectionLine.tangent z (p i)
  apply t.exposed sm g (w := u)
  intro a e
  exact hu (p a) (far ⟨a,(t.disk.verts e).2.1⟩) ((t.separate sm) e).symm

/-- 所有标记到根的展开距离都不超过连接代表的最短树长。 -/
theorem Peak.radius (t : Peak D p c k o B R) (sm : Smaller I D.V.card) (g : Best T)
    (i : D.V) : ‖p i - p (k o)‖ ≤ cost D p k := by
  obtain ⟨j,_,high⟩ := exists_max_image univ (fun j : D.V => ‖p j - p (k o)‖)
    ⟨i,mem_univ _⟩
  obtain ⟨a,rfl⟩ := t.farthest sm g (p (k o)) (i := j) (fun b => high b (mem_univ _))
  refine (high i (mem_univ _)).trans ?_
  have le := t.disk.conn.connected.develop (D.proj p) (D.mark (k o)) (D.mark (k a))
  rw [proj_mark,proj_mark] at le
  exact le.trans (Marked.dist_le_S (Z := space D p k) (t.disk.conn.laws p) o a)

theorem Peak.room (t : Peak D p c k o B R) (sm : Smaller I D.V.card) (g : Best T)
    (i : I) (m : i ∈ D.V) : ‖p i - p (k o)‖ < R :=
  (t.radius sm g ⟨i,m⟩).trans_lt (t.bound.trans_lt t.big)

end GP.Chroma
end
