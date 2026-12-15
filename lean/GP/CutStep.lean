module

public import GP.Segments

/-!
# 切开一个三角形并恢复两岸

从已有边界顶点出发，先处理直段留在一个三角形内的情形。
沿被切顶点的扇形依次接回其余三角形，只有切缝上的点需要区分两份。
-/

@[expose] public section

/-! A star subdivision replaces one triangle, or both triangles on the
sides of a diagonal. The coefficient of the star point is the largest
multiple of its old barycentric coordinates that can be subtracted.
This determines the inverse on overlaps as well as inside each piece. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H B K : Poly I} {a b c d t i : I}
    {F G : Finset I} {w u v : Wt I} {p q : I → Plane}

section
omit [Fintype I]

def plant (t : I) (w : Wt I) (x : Wt I) := x + x t • (w - basis t)

lemma plant_val (t : I) (w x : Wt I) (i : I) :
    plant t w x i = x i + x t * (w i - basis t i) := rfl

@[simp] lemma plant_at (t : I) (w : Wt I) : plant t w (basis t) = w := by
  rw [plant,show basis t t = 1 from by simp [basis],one_smul]
  abel

lemma plant_fixed (h : u t = 0) (w : Wt I) : plant t w u = u := by
  rw [plant,h,zero_smul,add_zero]

lemma plant_other (h : i ≠ t) (w : Wt I) : plant t w (basis i) = basis i :=
  plant_fixed (by simp [basis,h.symm]) _

lemma plant_blend (t : I) (w x y : Wt I) (r : ℝ) :
    plant t w (blend x y r) = blend (plant t w x) (plant t w y) r := by
  funext i
  simp only [plant_val,blend_val]
  ring

lemma plant_along (t : I) (w : Wt I) (i j : I) (r : ℝ) :
    plant t w (along i j r) = blend (plant t w (basis i)) (plant t w (basis j)) r :=
  plant_blend _ _ _ _ _

end

lemma plant_dev (p : I → Plane) (t : I) (w u : Wt I) :
    dev p (plant t w u) = dev (Function.update p t (dev p w)) u := by
  let z := dev p w - p t
  have e (i : I) : Function.update p t (dev p w) i = p i + basis t i • z := by
    by_cases n : i = t
    · subst i; simp [basis,z]
    simp [basis,n]
  have k (r : ℝ) :
      ∑ i, (r * (w i - basis t i)) • p i = r • z := by
    simp only [← smul_smul,sub_smul,sum_sub_distrib,← smul_sum]
    change r • (dev p w - dev p (basis t)) = _
    rw [dev_basis]
  change (∑ i, plant t w u i • p i) = ∑ i, u i • (Function.update p t (dev p w) i)
  simp only [plant_val,add_smul,sum_add_distrib,e,smul_add,k]
  simp [basis,ite_smul]

lemma plant_into (n : t ∉ F) (h : w ∈ simplex F) (m : u ∈ simplex G)
    (sub : ∀ i ∈ G, i ≠ t → i ∈ F) : plant t w u ∈ simplex F := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [plant_val]
    by_cases e : i = t
    · subst i; simp [basis,h.2.2 _ n]
    rw [show basis t i = 0 from by simp [basis,e],sub_zero]
    exact add_nonneg (m.1 _) (mul_nonneg (m.1 _) (h.1 _))
  · simp only [plant_val,sum_add_distrib,← mul_sum,sum_sub_distrib,m.2.1,h.2.1]
    simp [basis]
  intro i a
  rw [plant_val,h.2.2 _ a]
  by_cases e : i = t
  · subst i; simp [basis]
  simp [basis,e,m.2.2 i (fun j => a (sub _ j e))]

lemma stellar_cover (n : t ∉ F) (h : w ∈ simplex F) (m : u ∈ simplex F) :
    ∃ i, i ∈ F ∧ 0 < w i ∧ ∃ v ∈ simplex (insert t (F.erase i)), plant t w v = u := by
  let S := F.filter (fun i => 0 < w i)
  have ex : S.Nonempty := by
    by_contra bad
    have f : ∀ i ∈ F, w i = 0 := fun i l =>
      le_antisymm (le_of_not_gt (fun g => bad ⟨i,mem_filter.mpr ⟨l,g⟩⟩)) (h.1 _)
    exact zero_ne_one ((sum_eq_zero f).symm.trans (total_sub h))
  obtain ⟨i,e,k⟩ := exists_min_image S (fun i => u i / w i) ex
  obtain ⟨g,l⟩ := mem_filter.mp e
  have ne : i ≠ t := fun z => n (z ▸ g)
  let r := u i / w i
  have rn := div_nonneg (m.1 i) l.le
  have eq : r * w i = u i := div_mul_cancel₀ _ l.ne'
  let v := u + r • (basis t - w)
  have val (j) : v j = u j + r * (basis t j - w j) := rfl
  have v0 : v t = r := by rw [val];simp [h.2.2 _ n,m.2.2 _ n,basis]
  refine ⟨_,g,l,v,⟨?_,?_,?_⟩,?_⟩
  · intro j
    have le : r * w j ≤ u j := by
      rcases (show 0 ≤ w j from h.1 j).eq_or_lt with a|a
      · rw [← a,mul_zero]; exact m.1 _
      exact (le_div_iff₀ a).mp (k _ (mem_filter.mpr ⟨support_pos h a,a⟩))
    have bn : 0 ≤ basis t j := by unfold basis; split <;> norm_num
    change 0 ≤ v j
    rw [val,mul_sub]
    linarith only [le,mul_nonneg (show 0 ≤ r from rn) bn]
  · simp only [val,sum_add_distrib,← mul_sum,sum_sub_distrib,m.2.1,h.2.1]
    simp [basis]
  · intro j a
    simp only [mem_insert,mem_erase,not_or,not_and] at a
    rw [val,show basis t j = 0 from by simp [basis,a.1]]
    by_cases q : j = i
    · subst j; linarith only [eq]
    simp only [h.2.2 _ (a.2 q),m.2.2 _ (a.2 q),sub_self,mul_zero,add_zero]
  rw [plant,v0]
  change u + r • (basis t - w) + r • (w-basis t) = u
  rw [← neg_sub (basis t) w,smul_neg]
  abel

structure Covers (D H : Poly I) (f : Wt I → Wt I) : Prop where
  hop : ∀ ⦃u v⦄, H.Hop u v → D.Hop (f u) (f v)
  full : ∀ ⦃u⦄, D.At u → ∃ v, H.At v ∧ f v = u

namespace Covers
variable {f g : Wt I → Wt I}

lemma union (s : Covers D H f) (r : Covers B K f) : Covers (D ⊔ B) (H ⊔ K) f := by
  refine ⟨fun _ _ m => hop_sup.mpr ((hop_sup.mp m).imp (fun h => s.hop h) (fun h => r.hop h)),?_⟩
  intro u a
  rcases at_sup.mp a with k|k
  · obtain ⟨v,m,e⟩ := s.full k
    exact ⟨v,m.sub le_sup_left,e⟩
  obtain ⟨v,m,e⟩ := r.full k
  exact ⟨v,m.sub le_sup_right,e⟩

lemma comp (s : Covers D H f) (r : Covers H K g) : Covers D K (f ∘ g) := by
  refine ⟨fun _ _ m => s.hop (r.hop m),?_⟩
  intro u a
  obtain ⟨v,m,rfl⟩ := s.full a
  obtain ⟨z,n,rfl⟩ := r.full m
  exact ⟨_,n,rfl⟩

lemma fixed (h : ∀ u, D.At u → f u = u) : Covers D D f := by
  refine ⟨fun u v m => ?_,fun u m => ⟨_,m,h _ m⟩⟩
  rwa [h u m.left,h v m.right]

def seam (s : Covers D H f) (d : D.Placed p) (l : H.Placed q)
    (eq : ∀ u, H.At u → dev p (f u) = dev q u) : SeamMap D p H q where
  old := d
  new := l
  down u := ⟨_,s.hop u.property⟩
  onto := by
    intro x
    obtain ⟨u,m,r⟩ := s.full x.property
    exact ⟨⟨u,m⟩,Subtype.ext r⟩
  point u := eq _ u.property
  short x y := by
    rw [← cost_at (s.hop x.property) (s.hop y.property),← cost_proj]
    have lands (u) (h : H.At u) : D.At (f u) := s.hop h
    apply l.disk.conn.maximal (d := fun u v => D.cost p (f u) (f v))
      (fun _ t => (d.disk.conn.refl p (lands _ t)).le)
      (fun _ _ _ a b c => d.disk.conn.tri p (lands _ a) (lands _ b) (lands _ c)) _ x.property y.property
    intro u v m
    rw [d.disk.conn.hop p (s.hop m),eq u m.left,eq v m.right]

end Covers

structure Star (D H : Poly I) (t : I) (w : Wt I) : Prop extends Covers D H (plant t w) where
  tight : ∀ ⦃u⦄, H.At u → ∃ i, i ≠ t ∧ 0 < w i ∧ u i = 0

lemma Star.union (s : Star D H t w) (r : Star B K t w) :
    Star (D ⊔ B) (H ⊔ K) t w :=
  ⟨s.toCovers.union r.toCovers,fun _ m => (at_sup.mp m).elim (fun h => s.tight h) (fun h => r.tight h)⟩

lemma Star.inj (s : Star D H t w) (a : H.At u) (b : H.At v)
    (e : plant t w u = plant t w v) : u = v := by
  have le {u v} (m : H.At u) (n : H.At v) (f : plant t w u = plant t w v) : v t ≤ u t := by
    obtain ⟨i,k,l,g⟩ := s.tight m
    obtain ⟨_,_,r,_⟩ := n
    have h := congrFun f i
    rw [plant_val,plant_val,g,show basis t i = 0 from by simp [basis,k],sub_zero] at h
    exact le_of_mul_le_mul_right (by linarith only [h,show 0 ≤ v i from r.1 i]) l
  have same := le_antisymm (le b a e.symm) (le a b e)
  rw [plant,plant,same] at e
  exact add_right_cancel e

end GP.Poly
end

/-! Explicit replacements for a triangle and for two triangles sharing
a split edge. The fan is closed at this stage. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H B K : Poly I} {a b c d t i : I}
    {F G : Finset I} {w u v : Wt I} {p : I → Plane}

def belt (a b c t : I) := tri a b t ⊔ tri b c t
def ring3 (a b c t : I) := belt a b c t ⊔ tri c a t
def ring4 (a b c d t : I) := belt a b c t ⊔ belt c d a t

lemma face_simplex (a b c : I) (h : (tri a b c).At u) : u ∈ simplex {a,b,c} := by
  obtain ⟨F,m,l,_⟩ := h
  refine simplex_sub ?_ l
  simp only [cells,tri_V,tri_E,tri_T,image_insert,image_singleton,Sym2.toFinset_mk_eq,
    mem_union,mem_insert,mem_singleton] at m
  intro i f
  grind

lemma face_at (h : u ∈ simplex {a,b,c}) : (tri a b c).At u :=
  at_simplex (cellT (by simp)) h

structure StarCell (F : Finset I) (t : I) (w : Wt I) (B : Poly I) : Prop where
  sub : B.V ⊆ insert t F
  inside : ∀ ⦃u⦄, B.At u → u ∈ simplex B.V
  miss : ∃ i, i ≠ t ∧ 0 < w i ∧ i ∉ B.V

lemma StarCell.of_tri (ha : a ∈ F) (hb : b ∈ F) (n : t ∉ F) (i0 : i ∈ F)
    (ia : i ≠ a) (ib : i ≠ b) (m : 0 < w i) : StarCell F t w (tri a b t) := by
  have ne : i ≠ t := fun e => n (e ▸ i0)
  exact ⟨by simp [insert_subset_iff,ha,hb],fun _ h => face_simplex _ _ _ h,
    i,ne,m,by simp [ia,ib,ne]⟩

def FitsStar (F : Finset I) (t : I) (w : Wt I) (H : Poly I) :=
  ∀ ⦃u v⦄, H.Hop u v → ∃ B, StarCell F t w B ∧ B.Hop u v

lemma StarCell.fits (g : StarCell F t w B) : FitsStar F t w B := fun _ _ m => ⟨_,g,m⟩

lemma FitsStar.union (g : FitsStar F t w D) (k : FitsStar F t w H) : FitsStar F t w (D ⊔ H) :=
  fun _ _ m => (hop_sup.mp m).elim (fun a => g a) (fun a => k a)

lemma Star.build (n : t ∉ ({a,b,c} : Finset I)) (m : w ∈ simplex {a,b,c})
    (f : FitsStar {a,b,c} t w H)
    (fill : ∀ i ∈ ({a,b,c} : Finset I), 0 < w i →
       ∀ v ∈ simplex (insert t (({a,b,c} : Finset I).erase i)), H.At v) :
    Star (tri a b c) H t w := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u v g
    obtain ⟨B,h,r⟩ := f g
    have j : ∀ i ∈ B.V, i ≠ t → i ∈ ({a,b,c} : Finset I) :=
      fun _ m k => (mem_insert.mp (h.sub m)).resolve_left k
    exact ⟨_,cellT (by simp),plant_into n m (h.inside r.left) j,
      plant_into n m (h.inside r.right) j⟩
  · intro u h
    obtain ⟨i,l,r,v,a,e⟩ := stellar_cover n m (face_simplex _ _ _ h)
    exact ⟨v,fill i l r v a,e⟩
  intro u h
  obtain ⟨B,k,l⟩ := f h
  obtain ⟨i,a,b,c⟩ := k.miss
  exact ⟨i,a,b,(k.inside l.left).2.2 i c⟩
lemma belt_star_fit (n : t ∉ ({a,b,c} : Finset I)) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (l : 0 < w a) (r : 0 < w c) : FitsStar {a,b,c} t w (belt a b c t) := by
  exact FitsStar.union
    (StarCell.of_tri (by simp) (by simp) n (by simp) ca bc.symm r).fits
    (StarCell.of_tri (by simp) (by simp) n (by simp) ab ca.symm l).fits

lemma star_belt (n : t ∉ ({a,b,c} : Finset I)) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (m : w ∈ simplex {a,c}) (l : 0 < w a) (r : 0 < w c) :
    Star (tri a b c) (belt a b c t) t w := by
  apply Star.build n (simplex_sub (by simp [insert_subset_iff]) m) (belt_star_fit n ab bc ca l r)
  intro i h k v g
  have q := support_pos m k
  simp only [mem_insert,mem_singleton] at q
  apply at_sup.mpr
  rcases q with rfl|rfl
  · right
    exact face_at (simplex_sub (by intro x; simp; grind) g)
  left
  exact face_at (simplex_sub (by intro x; simp; grind) g)

lemma star_ring3 (n : t ∉ ({a,b,c} : Finset I)) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (m : w ∈ simplex {a,b,c}) (l : 0 < w a) (j : 0 < w b) (r : 0 < w c) :
    Star (tri a b c) (ring3 a b c t) t w := by
  apply Star.build n m ((belt_star_fit n ab bc ca l r).union
    (StarCell.of_tri (by simp) (by simp) n (by simp) bc ab.symm j).fits)
  intro i h _ v g
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact at_sup.mpr (.inl (at_sup.mpr (.inr
      (face_at (simplex_sub (by intro x; simp; grind) g)))))
  · exact at_sup.mpr (.inr (face_at (simplex_sub (by intro x; simp; grind) g)))
  exact at_sup.mpr (.inl (at_sup.mpr (.inl
    (face_at (simplex_sub (by intro x; simp; grind) g)))))

lemma star_ring4 (n : t ∉ ({a,b,c,d} : Finset I)) (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d)
    (da : d ≠ a) (ac : a ≠ c) (m : w ∈ simplex {a,c}) (l : 0 < w a) (r : 0 < w c) :
    Star (patch a b c d) (ring4 a b c d t) t w := by
  simp only [mem_insert,mem_singleton,not_or] at n
  exact (star_belt (by simp [n]) ab bc ac.symm m l r).union
    (star_belt (by simp [n]) cd da ac (by rwa [pair_comm]) r l)

lemma star_ring4' (n : t ∉ ({a,b,c,d} : Finset I)) (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d)
    (da : d ≠ a) (bd : b ≠ d) (m : w ∈ simplex {b,d}) (l : 0 < w b) (r : 0 < w d) :
    Star (patch b c d a) (ring4 a b c d t) t w := by
  have eq : ring4 a b c d t = ring4 b c d a t := by unfold ring4 belt; ac_rfl
  rw [eq]
  apply star_ring4 _ bc cd da ab bd m l r
  simp only [mem_insert,mem_singleton] at *
  tauto

end GP.Poly
end

/-! Open a radial edge of a closed fan, duplicating the boundary
endpoint only. The two preimages can disagree only on that edge. -/

noncomputable section
namespace GP.Poly
open Finset Mesh Equiv Family
open scoped Classical
variable {I : Type} [Fintype I] {D H B K : Poly I} {a b c d t i j : I}
    {F G : Finset I} {w u v : Wt I} {p : I → Plane}

omit [Fintype I] in
lemma plant_swap (n : a ≠ d) (m : u a = 0) :
    plant d (basis a) u = perm (swap a d) u := by
  funext i
  rw [plant_val,perm,Function.comp_apply,show (swap a d).symm = swap a d from rfl]
  by_cases h : i = a
  · subst i; simp [basis,m,n]
  by_cases k : i = d
  · subst i; simp [basis,m,n.symm]
  simp [basis,h,k,swap_apply_of_ne_of_ne h k]

omit [Fintype I] in
lemma perm_twice (a d : I) (u : Wt I) :
    perm (swap a d) (perm (swap a d) u) = u := by
  funext i
  simp [perm]

lemma plant_face (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) (ba : b ≠ a) (ca : c ≠ a) :
    Covers (tri a b c) (tri d b c) (plant d (basis a)) ∧
      ∀ u, (tri d b c).At u → plant d (basis a) u = perm (swap a d) u := by
  have e : (tri d b c).relabel (swap a d) = tri a b c := by
    rw [relabel_tri,swap_apply_right,swap_apply_of_ne_of_ne ba bd,swap_apply_of_ne_of_ne ca cd]
  have e' : (tri a b c).relabel (swap a d) = tri d b c := by
    rw [relabel_tri,swap_apply_left,swap_apply_of_ne_of_ne ba bd,swap_apply_of_ne_of_ne ca cd]
  have step (u) (m : (tri d b c).At u) : plant d (basis a) u = perm (swap a d) u :=
    plant_swap ad ((face_simplex _ _ _ m).2.2 _ (by simp [ad,ba.symm,ca.symm]))
  refine ⟨⟨?_,?_⟩,step⟩
  · intro u v h
    rw [step u h.left,step v h.right]
    exact e ▸ h.perm (swap a d)
  intro u h
  have j : (tri d b c).At (perm (swap a d) u) := e' ▸ At.perm (swap a d) h
  exact ⟨_,j,(step _ j).trans (perm_twice _ _ _)⟩

lemma at_face_avoid (m : (tri a b c).At u) (n : i ∉ ({a,b,c} : Finset I)) : u i = 0 :=
  (face_simplex _ _ _ m).2.2 i n

structure Unzip (P H : Poly I) (a t d : I) : Prop extends Covers P H (plant d (basis a)) where
  cut : ∀ ⦃u v⦄, H.At u → H.At v → plant d (basis a) u = plant d (basis a) v →
    u ≠ v → ∃ r : Interval, r.val < 1 ∧ plant d (basis a) u = along a t r.val

lemma Unzip.last (ad : a ≠ d) (cd : c ≠ d) (td : t ≠ d) (ca : c ≠ a) (ta : t ≠ a)
    (out : ∀ ⦃u⦄, D.At u → u d = 0)
    (ends : ∀ ⦃u⦄, D.At u → u a = 0 ∨ u c = 0) :
    Unzip (D ⊔ tri c a t) (D ⊔ tri c d t) a t d := by
  rw [tri_cycle c a t,tri_cycle c d t]
  obtain ⟨p,e⟩ := plant_face ad td cd ta ca
  have l (u) (m : D.At u) : plant d (basis a) u = u := plant_fixed (out m) _
  have piece {u v} (m : D.At u) (n : (tri d t c).At v)
      (eq : plant d (basis a) u = plant d (basis a) v) (ne : u ≠ v) :
      ∃ r : Interval, r.val < 1 ∧ plant d (basis a) u = along a t r.val := by
    rw [l _ m,e _ n] at eq
    have same : v = perm (swap a d) u := by rw [eq,perm_twice]
    have nz : u a ≠ 0 := by
      intro z
      rw [← plant_swap ad z,l _ m] at same
      exact ne same.symm
    have h : u ∈ simplex {a,t,c} := by
      exact face_simplex _ _ _ (show (tri a t c).At u from
        by rw [eq,← e _ n]; exact p.hop n)
    have sub : u ∈ simplex {a,t} := by
      refine ⟨h.1,h.2.1,fun i hi => ?_⟩
      by_cases a : i = c
      · subst i; exact (ends m).resolve_left nz
      exact h.2.2 i (by simp at hi ⊢;tauto)
    obtain ⟨r,h⟩ := on_edge ta.symm sub
    refine ⟨r,lt_of_le_of_ne r.property.2 ?_,(l _ m).trans h⟩
    intro f
    apply nz
    rw [h,f]
    simp [along,blend,basis,ta.symm]
  refine ⟨(Covers.fixed l).union p,?_⟩
  intro u v j k eq ne
  rcases at_sup.mp j with j|j <;> rcases at_sup.mp k with k|k
  · exact (ne ((l u j).symm.trans (eq.trans (l v k)))).elim
  · exact piece j k eq ne
  · rw [eq]
    exact piece k j eq.symm ne.symm
  rw [e _ j,e _ k] at eq
  apply (ne _).elim
  rw [← perm_twice a d u,eq,perm_twice]

def book3 (a b c t d : I) := belt a b c t ⊔ tri c d t
def book4 (a b c j t d : I) := (belt a b c t ⊔ tri c j t) ⊔ tri j d t

lemma unzip3 (nd : d ∉ ({a,b,c,t} : Finset I)) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (ta : t ≠ a) (tc : t ≠ c) : Unzip (ring3 a b c t) (book3 a b c t d) a t d := by
  simp only [mem_insert,mem_singleton,not_or] at nd
  apply Unzip.last (D := belt a b c t) (Ne.symm nd.1) (Ne.symm nd.2.2.1) (Ne.symm nd.2.2.2) ca ta
  · intro u h
    rcases at_sup.mp h with m|m <;> exact at_face_avoid m (by simp [nd])
  intro u h
  rcases at_sup.mp h with m|m
  · exact .inr (at_face_avoid m (by simp [ca,bc.symm,tc.symm]))
  exact .inl (at_face_avoid m (by simp [ab,ca.symm,ta.symm]))

lemma unzip4 (nd : d ∉ ({a,b,c,j,t} : Finset I)) (ab : a ≠ b) (ac : a ≠ c) (ja : j ≠ a)
    (jb : j ≠ b) (ta : t ≠ a) (tj : t ≠ j) :
    Unzip (ring4 a b c j t) (book4 a b c j t d) a t d := by
  simp only [mem_insert,mem_singleton,not_or] at nd
  unfold ring4 book4 belt
  rw [← sup_assoc]
  apply Unzip.last (Ne.symm nd.1) (Ne.symm nd.2.2.2.1) (Ne.symm nd.2.2.2.2) ja ta
  · intro u h
    rcases at_sup.mp h with m|m
    · rcases at_sup.mp m with m|m <;> exact at_face_avoid m (by simp [nd])
    exact at_face_avoid m (by simp [nd])
  intro u h
  rcases at_sup.mp h with m|m
  · rcases at_sup.mp m with k|k
    · exact .inr (at_face_avoid k (by simp [ja,jb,tj.symm]))
    exact .inl (at_face_avoid k (by simp [ab,ac,ta.symm]))
  exact .inl (at_face_avoid m (by simp [ac,ja.symm,ta.symm]))

end GP.Poly
end

/-! The metric certificate of an elementary cut is local. It is unchanged
by attaching an ear, even on the side whose endpoint has been renamed. -/

noncomputable section
namespace GP.Poly
open Finset Mesh Equiv Family
open scoped Classical
variable {I : Type} [Fintype I] {D H B P : Poly I} {a b c d t i j x y z X : I}
    {w u v : Wt I} {p : I → Plane}

def closeCut (a t d : I) (w : Wt I) := plant t w ∘ plant d (basis a)

def cutPos (p : I → Plane) (a t d : I) (w : Wt I) :=
  Function.update (Function.update p t (dev p w)) d (p a)

lemma cutPos.old (p : I → Plane) (a : I) (w : Wt I) (l : i ≠ t) (r : i ≠ d) :
    cutPos p a t d w i = p i := by simp [cutPos,l,r]

@[simp] lemma cutPos.dup (p : I → Plane) (a t d : I) (w : Wt I) :
    cutPos p a t d w d = p a := by simp [cutPos]

lemma cutPos.tip (p : I → Plane) (a : I) (w : Wt I) (n : t ≠ d) :
    cutPos p a t d w t = dev p w := by simp [cutPos,n]

lemma close_dev (p : I → Plane) (w u : Wt I) (l : a ≠ t) (d : I) :
    dev p (closeCut a t d w u) = dev (cutPos p a t d w) u := by
  rw [closeCut,Function.comp_apply,plant_dev,plant_dev,dev_basis,Function.update_of_ne l]
  rfl

omit [Fintype I] in
lemma close_old (a : I) (w : Wt I) (l : i ≠ t) (r : i ≠ d) :
    closeCut a t d w (basis i) = basis i := by
  rw [closeCut,Function.comp_apply,plant_other r,plant_other l]

omit [Fintype I] in
lemma close_new (d : I) (w : Wt I) (n : a ≠ t) : closeCut a t d w (basis d) = basis a := by
  rw [closeCut,Function.comp_apply,plant_at,plant_other n]

omit [Fintype I] in
lemma close_tip (a : I) (w : Wt I) (n : t ≠ d) : closeCut a t d w (basis t) = w := by
  rw [closeCut,Function.comp_apply,plant_other n,plant_at]

structure Incision (D H : Poly I) (a t d : I) (w : Wt I) : Prop extends
    Covers D H (closeCut a t d w) where
  split : ∀ ⦃u v⦄, H.At u → H.At v → closeCut a t d w u = closeCut a t d w v →
    u ≠ v → u d ≠ v d ∧ ∃ r : Interval, r.val < 1 ∧ closeCut a t d w u = blend (basis a) w r.val

lemma Star.opened (h : Star D P t w) (m : Unzip P H a t d) (n : a ≠ t) : Incision D H a t d w := by
  refine ⟨h.toCovers.comp m.toCovers,?_⟩
  intro u v j k eq ne
  have same := h.inj (m.hop j) (m.hop k) eq
  refine ⟨fun dd => ne ?_,?_⟩
  · unfold plant at same
    rw [dd] at same
    exact add_right_cancel same
  obtain ⟨r,l,e⟩ := m.cut j k same ne
  exact ⟨r,l,by rw [closeCut,Function.comp_apply,e,plant_along,plant_other n,plant_at]⟩

lemma Star.uncut (h : Star D H t w) (a : I) (miss : ∀ ⦃u⦄, H.At u → u d = 0) :
    Incision D H a t d w := by
  have e : ∀ u, H.At u → plant d (basis a) u = u := fun _ m => plant_fixed (miss m) _
  refine ⟨h.toCovers.comp (Covers.fixed e),?_⟩
  intro u v j k eq n
  simp only [closeCut,Function.comp_apply,e u j,e v k] at eq
  exact (n (h.inj j k eq)).elim

structure EarImage (x y z X : I) (f : Wt I → Wt I) : Prop extends
    Covers (tri x y z) (tri X y z) f where
  last : ∀ ⦃u⦄, (tri X y z).At u → f u z = u z
  inj : ∀ ⦃u v⦄, (tri X y z).At u → (tri X y z).At v → f u = f v → u = v

lemma ear_image (ad : a ≠ d) (xt : x ≠ t) (yt : y ≠ t) (zt : z ≠ t)
    (xd : x ≠ d) (yd : y ≠ d) (zd : z ≠ d) (xy : x ≠ y) (xz : x ≠ z)
    (pick : X = x ∨ x = a ∧ X = d) (w : Wt I) :
    EarImage x y z X (closeCut a t d w) := by
  have light (u) (m : (tri x y z).At u) : plant t w u = u :=
    plant_fixed (at_face_avoid m (by simp [xt.symm,yt.symm,zt.symm])) _
  rcases pick with rfl|⟨rfl,rfl⟩
  · have eq (u) (m : (tri X y z).At u) : closeCut a t d w u = u := by
      rw [closeCut,Function.comp_apply,plant_fixed (at_face_avoid m (i := d)
        (by simp [xd.symm,yd.symm,zd.symm])),light _ m]
    exact ⟨Covers.fixed eq,fun u m => congrFun (eq u m) z,
      fun u v m n h => (eq _ m).symm.trans (h.trans (eq _ n))⟩
  let d := X
  obtain ⟨l,e⟩ := plant_face ad yd zd xy.symm xz.symm
  have eq (u) (m : (tri d y z).At u) :
      closeCut x t d w u = perm (swap x d) u :=
    (light _ (l.hop m)).trans (e _ m)
  refine ⟨(Covers.fixed light).comp l,?_,?_⟩
  · intro u m
    rw [eq _ m,perm,Function.comp_apply,show (swap x d).symm = swap x d from rfl,
      swap_apply_of_ne_of_ne xz.symm zd]
  intro u v m n h
  rw [eq _ m,eq _ n] at h
  rw [← perm_twice x d u,h,perm_twice]

lemma Incision.ear (s : Incision D H a t d w)
    (u : D.Disk) (e : D.Free x y) (m : z ∉ D.V) (g : H.Free X y)
    (img : EarImage x y z X (closeCut a t d w)) :
    Incision (D ⊔ tri x y z) (H ⊔ tri X y z) a t d w := by
  have overlap {r} (r0 : (tri X y z).At r) (j : D.At (closeCut a t d w r)) : H.At r := by
    have a := old_ear u e.1 m j (img.hop r0)
    have n : z ≠ x := fun h => m (h.symm ▸ (u.verts e.1).1)
    have l : z ≠ y := fun h => m (h.symm ▸ (u.verts e.1).2.1)
    have r1 := face_simplex _ _ _ r0
    have f := a.2.2 z (by simp [n,l])
    rw [img.last r0] at f
    apply at_simplex (cellE g.1)
    refine ⟨r1.1,r1.2.1,fun i no => ?_⟩
    by_cases h : i = z
    · exact h.symm ▸ f
    exact r1.2.2 i (by simp at no ⊢;tauto)
  refine ⟨s.toCovers.union img.toCovers,?_⟩
  intro l r j k eq ne
  rcases at_sup.mp j with j|j <;> rcases at_sup.mp k with k|k
  · exact s.split j k eq ne
  · exact s.split j (overlap k (eq ▸ s.hop j)) eq ne
  · exact s.split (overlap j (eq.symm ▸ s.hop k)) k eq ne
  exact (ne (img.inj j k eq)).elim

end GP.Poly
end

/-! An elementary change inserts the boundary path a,t,b. When b is a
fresh copy d of a, this is a slit. Otherwise it subdivides the side a,b.
The remaining free edges, the incidence bound at t and the metric
certificate are preserved when the surrounding triangles are restored. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} {D H P : Poly I} {a b c d t i j x y z : I}

lemma Free.fresh_pair (s : D.Disk) (h : D.Free x y) (n : z ∉ D.V) :
    (D ⊔ tri x y z).Free x z ∧ (D ⊔ tri x y z).Free z y := by
  obtain ⟨l,r,xy⟩ := s.verts h.1
  have xz : x ≠ z := fun e => n (e ▸ l)
  have yz : y ≠ z := fun e => n (e ▸ r)
  have u := triangle xy yz xz.symm
  have v : (tri x y z).Free z y := by
    rw [tri_cycle,tri_cycle y];exact (triangle xz.symm xy yz).free
  exact ⟨⟨mem_union_right _ u.free.1,fun k e => (mem_union.mp e).elim
    (fun w => n (s.verts (s.edges w).1).2.1) (u.free.2 k)⟩,
    ⟨mem_union_right _ v.1,fun k e => (mem_union.mp e).elim
    (fun w => n (s.verts (s.edges w).1).1) (v.2 k)⟩⟩

lemma Free.new_keep (s : D.Disk) (f : D.Free i j) (n : z ∉ D.V)
    (ne : (x,y) ≠ (i,j)) : (D ⊔ tri x y z).Free i j :=
  f.keep ne (fun e => n (e ▸ (s.verts f.1).1)) (fun e => n (e ▸ (s.verts f.1).2.1))

def send (a b d x : I) := if b = d ∧ x = a then d else x

def valence (H : Poly I) (t : I) := H.V.filter (fun i => s(t,i) ∈ H.E)

lemma Disk.mem_valence (g : H.Disk) : i ∈ H.valence t ↔ s(t,i) ∈ H.E :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(g.verts h).2.1,h⟩⟩

lemma Disk.new_valence (g : H.Disk) (f : H.Free x y) (n : z ∉ H.V)
    (l : t ≠ x) (m : t ≠ y) (r : t ≠ z) :
    (H ⊔ tri x y z).valence t = H.valence t := by
  ext i
  rw [(g.ear_meet f n).total.mem_valence,g.mem_valence,ear_E f.1]
  simp only [mem_insert,Sym2.eq_iff]
  grind

variable [Fintype I] {p : I → Plane} {w : Wt I}

structure Change (D H : Poly I) (p : I → Plane) (a b t d : I) (w : Wt I) : Prop where
  disk : D.Disk
  cut : H.Disk
  root : a ∈ D.V
  fresh : d ∉ D.V
  tip : t ∉ D.V
  td : t ≠ d
  mode : b = d ∨ D.Free a b
  labels : H.V = insert t (insert b D.V)
  faces : D.Positive p → H.Positive (cutPos p a t d w)
  image : Incision D H a t d w
  first : H.Free a t
  last : H.Free t b
  keep : ∀ ⦃x y⦄, D.Free x y → (x,y) ≠ (a,b) → H.Free (send a b d x) y
  small : (H.valence t).card ≤ 5

namespace Change
variable (s : Change D H p a b t d w)
include s

lemma old {i} (h : i ∈ D.V) : i ∈ H.V := by rw [s.labels];simp [h]
lemma xt (h : x ∈ D.V) : x ≠ t := fun e => s.tip (e ▸ h)
lemma xd (h : x ∈ D.V) : x ≠ d := fun e => s.fresh (e ▸ h)
lemma renamed (h : x ∈ D.V) : cutPos p a t d w (send a b d x) = p x := by
  unfold send
  split
  · next n => rw [cutPos.dup,n.2]
  exact cutPos.old _ _ _ (s.xt h) (s.xd h)

lemma inject (h : x ∈ D.V) (k : i ∈ D.V) (e : send a b d x = send a b d i) : x = i := by
  have m := s.xd h
  have n := s.xd k
  unfold send at e
  split at e <;> split at e <;> grind

lemma no_tip (h : x ∈ D.V) : send a b d x ≠ t := by
  unfold send
  split
  · exact s.td.symm
  exact s.xt h

lemma ear (f : D.Free x y) (n : z ∉ D.V) (zt : z ≠ t) (zd : z ≠ d) (ne : (x,y) ≠ (a,b)) :
    Change (D ⊔ tri x y z) (H ⊔ tri (send a b d x) y z) p a b t d w := by
  have m := s.keep f ne
  have out : z ∉ H.V := by
    have g : z ≠ b := by
      rcases s.mode with k|k
      · exact zd.trans_eq k.symm
      exact fun e => n (e.symm ▸ (s.disk.verts k.1).2.1)
    rw [s.labels];simp [zt,g,n]
  obtain ⟨l,r,xy⟩ := s.disk.verts f.1
  have tx := s.no_tip l
  have yt := s.xt r
  have ja := s.xd s.root
  have xz : x ≠ z := fun h => n (h ▸ l)
  have dk := (s.disk.ear_meet f n).total
  have hk := (s.cut.ear_meet m out).total
  refine ⟨dk,hk,mem_union_left _ s.root,?_,?_,s.td,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ear_V s.disk f.1];simp [zd.symm,s.fresh]
  · rw [ear_V s.disk f.1];simp [zt.symm,s.tip]
  · exact s.mode.imp_right (fun q => q.new_keep s.disk n ne)
  · rw [ear_V s.disk f.1,ear_V s.cut m.1,s.labels]
    ext i; simp;tauto
  · rw [positive_sup,positive_sup,positive_tri,positive_tri,s.renamed l,
      cutPos.old p a w yt (s.xd r),cutPos.old p a w zt zd]
    exact fun g => ⟨s.faces g.1,g.2⟩
  · refine s.image.ear s.disk f n m (ear_image ja (s.xt l) yt zt (s.xd l) (s.xd r) zd xy xz ?_ w)
    unfold send
    split <;> grind
  · exact s.first.new_keep s.cut out (fun e => yt (Prod.mk.inj e).2)
  · exact s.last.new_keep s.cut out (fun e => tx (Prod.mk.inj e).1)
  · intro i j k skip
    rcases k.after_ear f with ⟨u,v⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply (s.keep u skip).new_keep s.cut out
      intro e
      exact v (Prod.ext (s.inject l (s.disk.verts u.1).1 (Prod.mk.inj e).1) (Prod.mk.inj e).2)
    · exact (Free.fresh_pair s.cut m out).1
    · have g : i ≠ a := fun e => n (e.symm ▸ s.root)
      rw [show send a b d i = i by simp [send,g]]
      exact (Free.fresh_pair s.cut m out).2
  rw [s.cut.new_valence m out tx.symm yt.symm zt.symm]
  exact s.small

lemma grow (g : Ears D P) (mt : t ∉ P.V) (md : d ∉ P.V) (mode : b = d ∨ P.Free a b) :
    ∃ K, Change P K p a b t d w := by
  induction g with
  | start => exact ⟨_,s⟩
  | @add L x y z e f n ih =>
    have key : b = d ∨ L.Free a b :=
      mode.imp_right (fun k => ⟨by
        have aL := e.sub.1 s.root
        have bL : b ∈ L.V := by
          rcases s.mode with eq|j
          · exact (md (eq ▸ ((e.disk.ear_meet f n).total.verts k.1).2.1)).elim
          exact e.sub.1 (s.disk.verts j.1).2.1
        have l := k.1
        rw [ear_E f.1,mem_insert,mem_insert] at l
        have az : a ≠ z := fun u => n (u ▸ aL)
        have bz : b ≠ z := fun u => n (u ▸ bL)
        simp only [Sym2.eq_iff] at l
        grind,
        fun i m => k.2 i (mem_union_left _ m)⟩)
    rw [ear_V e.disk f.1,mem_insert,not_or] at mt md
    obtain ⟨K,r⟩ := ih mt.2 md.2 key
    refine ⟨_,r.ear f n (Ne.symm mt.1) (Ne.symm md.1) ?_⟩
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rcases mode with h|h
    · exact md.2 (h ▸ (e.disk.verts f.1).2.1)
    exact h.2 z (by simp)

end Change
end GP.Poly
end

/-! Small fans and the free sides of the replaced patches. -/

namespace GP.Poly
open Finset
open scoped Classical
variable {I : Type} {D H : Poly I} {a b c d t i j x y z : I}

lemma Free.on_triangle (h : (tri a b c).Free x y) :
    (x,y) = (b,a) ∨ (x,y) = (c,b) ∨ (x,y) = (a,c) := by
  have g := h.1
  simp only [tri_E,mem_insert,mem_singleton,Sym2.eq_iff] at g
  rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact (h.2 c (by simp)).elim
  · exact .inl rfl
  · exact (h.2 a (by simp)).elim
  · exact .inr (.inl rfl)
  · exact (h.2 b (by simp)).elim
  exact .inr (.inr rfl)

lemma Free.on_patch (h : (patch a b c d).Free x y) :
    (x,y) = (b,a) ∨ (x,y) = (c,b) ∨ (x,y) = (d,c) ∨ (x,y) = (a,d) := by
  rcases h.both with m|m
  · rcases m.on_triangle with f|f|f
    · exact .inl f
    · exact .inr (.inl f)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    exact (h.2 d (by simp [patch])).elim
  rcases m.on_triangle with f|f|f
  · exact .inr (.inr (.inl f))
  · exact .inr (.inr (.inr f))
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
  exact (h.2 b (by simp [patch])).elim

lemma Disk.few (h : D.Disk) (m : t ∈ D.V) (s : D.V.card ≤ 6) : (D.valence t).card ≤ 5 := by
  have sub : D.valence t ⊆ D.V.erase t := by
    intro i a
    have b := h.verts (h.mem_valence.mp a)
    exact mem_erase.mpr ⟨b.2.2.symm,b.2.1⟩
  have k := card_le_card sub
  rw [card_erase_of_mem m] at k
  omega

lemma build_belt (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (nt : t ∉ ({a,b,c} : Finset I)) :
    (belt a b c t).Disk ∧ (belt a b c t).Free a t ∧ (belt a b c t).Free t c ∧
    (belt a b c t).Free b a ∧ (belt a b c t).Free c b := by
  simp only [mem_insert,mem_singleton,not_or] at nt
  have bt := Ne.symm nt.2.1
  have ta := Ne.intro nt.1
  have tb := Ne.intro nt.2.1
  have tc := Ne.intro nt.2.2
  have g := triangle ab bt ta
  have e : (tri a b t).Free t b := by
    rw [tri_cycle,tri_cycle b];exact (triangle ta ab bt).free
  have u : (tri a b t).Free b a := by rw [tri_cycle]; exact (triangle bt ta ab).free
  have f : c ∉ (tri a b t).V := by simp [ca,bc.symm,tc.symm]
  have p := e.fresh_pair g.disk f
  unfold belt
  rw [← tri_cycle t b c]
  exact ⟨(g.disk.ear_meet e f).total,g.free.new_keep g.disk f (by simp [ta]),
    p.1,u.new_keep g.disk f (by simp [tb]),p.2⟩

lemma build_book3 (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (nt : t ∉ ({a,b,c} : Finset I)) (nd : d ∉ ({a,b,c,t} : Finset I)) :
    (book3 a b c t d).Disk ∧ (book3 a b c t d).Free a t ∧ (book3 a b c t d).Free t d ∧
    (book3 a b c t d).Free b a ∧ (book3 a b c t d).Free c b ∧ (book3 a b c t d).Free d c := by
  obtain ⟨g,q,r,l,k⟩ := build_belt ab bc ca nt
  have f : d ∉ (belt a b c t).V := by simp [belt] at *;tauto
  have p := r.fresh_pair g f
  simp only [mem_insert,mem_singleton,not_or] at nt
  unfold book3
  rw [← tri_cycle t c d]
  exact ⟨(g.ear_meet r f).total,q.new_keep g f (by simp [nt]),p.1,
    l.new_keep g f (by simp [nt]),k.new_keep g f (by simp [nt]),p.2⟩

lemma build_book4 (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (ja : j ≠ a) (jb : j ≠ b) (jc : j ≠ c) (nt : t ∉ ({a,b,c,j} : Finset I))
    (nd : d ∉ ({a,b,c,j,t} : Finset I)) :
    (book4 a b c j t d).Disk ∧ (book4 a b c j t d).Free a t ∧ (book4 a b c j t d).Free t d ∧
    (book4 a b c j t d).Free b a ∧ (book4 a b c j t d).Free c b ∧
    (book4 a b c j t d).Free j c ∧ (book4 a b c j t d).Free d j := by
  simp only [mem_insert,mem_singleton,not_or] at nt nd
  have n : j ≠ t := Ne.symm nt.2.2.2
  obtain ⟨g,q,r,l,k,s⟩ := build_book3 ab bc ca (t := t) (d := j)
    (by simp [nt]) (by simp [ja,jb,jc,n])
  have f : d ∉ (book3 a b c t j).V := by simp [book3,belt,nd]
  have p := r.fresh_pair g f
  change (book3 a b c t j ⊔ tri j d t).Disk ∧ _
  unfold book4
  rw [← tri_cycle t j d]
  exact ⟨(g.ear_meet r f).total,q.new_keep g f (by simp [nt]),p.1,
    l.new_keep g f (by simp [nt]),k.new_keep g f (by simp [nt]),s.new_keep g f (by simp [nt]),p.2⟩

lemma book3_card (a b c t d : I) : (book3 a b c t d).V.card ≤ 6 := by
  have eq : (book3 a b c t d).V = {a,b,c,t,d} := by ext i; simp [book3,belt];tauto
  rw [eq]
  exact (card_insert_le _ _).trans (by
    have h := card_insert_le b ({c,t,d} : Finset I)
    have g := card_insert_le c ({t,d} : Finset I)
    have k := @card_le_two I _ t d
    omega)

lemma book4_card (a b c j t d : I) : (book4 a b c j t d).V.card ≤ 6 := by
  have eq : (book4 a b c j t d).V = {a,b,c,j,t,d} := by ext i; simp [book4,belt];tauto
  rw [eq]
  have h := card_insert_le a ({b,c,j,t,d} : Finset I)
  have g := card_insert_le b ({c,j,t,d} : Finset I)
  have k := card_insert_le c ({j,t,d} : Finset I)
  have l := card_insert_le j ({t,d} : Finset I)
  have z := @card_le_two I _ t d
  omega

end GP.Poly

/-! A stop inside a triangle produces three triangles. A stop on either
diagonal of a two-triangle patch produces the same four-triangle fan. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H : Poly I} {a b c d t i j x y : I}
    {p : I → Plane} {w : Wt I}

omit [Fintype I] in
lemma belt_small (a b c t : I) : (belt a b c t).V.card ≤ 6 :=
  (card_le_card (show (belt a b c t).V ⊆ (book3 a b c t a).V from subset_union_left)).trans
    (book3_card _ _ _ _ _)

lemma divide_side (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (nt : t ∉ ({a,b,c} : Finset I)) (nd : d ∉ ({a,b,c,t} : Finset I))
    (m : w ∈ simplex {a,c}) (l : 0 < w a) (r : 0 < w c) (p : I → Plane) :
    Change (tri a b c) (belt a b c t) p a c t d w := by
  have g := triangle ab bc ca
  obtain ⟨k,first,last,u,v⟩ := build_belt ab bc ca nt
  have star := star_belt nt ab bc ca m l r
  simp only [mem_insert,mem_singleton,not_or] at nt nd
  refine ⟨g.disk,k,by simp,by simp [nd],by simp [nt],Ne.symm nd.2.2.2,.inr g.free,
    by ext i; simp [belt]; tauto,?_,star.uncut a ?_,first,last,?_,
    k.few (k.verts first.1).2.1 (belt_small _ _ _ _)⟩
  · rw [positive_tri,belt,positive_sup,positive_tri,positive_tri,
      cutPos.old p a w (Ne.symm nt.1) (Ne.symm nd.1),
      cutPos.old p a w (Ne.symm nt.2.1) (Ne.symm nd.2.1),
      cutPos.old p a w (Ne.symm nt.2.2) (Ne.symm nd.2.2.1),
      cutPos.tip p a w (Ne.symm nd.2.2.2)]
    intro z
    obtain ⟨x,_,y⟩ := weights p ab bc ca
      (simplex_sub (by simp [insert_subset_iff]) m)
    rw [x,y]
    exact ⟨mul_pos r z,mul_pos l z⟩
  · intro u m
    exact (k.support m).2.2 _ (by simp [belt,nd])
  intro x y f n
  rw [show send a c d x = x by simp [send,Ne.symm nd.2.2.1]]
  rcases f.on_triangle with e|e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact u
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; exact v
  exact (n e).elim

lemma divide_face (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (nt : t ∉ ({a,b,c} : Finset I)) (nd : d ∉ ({a,b,c,t} : Finset I))
    (m : w ∈ simplex {a,b,c}) (l : 0 < w a) (o : 0 < w b) (r : 0 < w c) (p : I → Plane) :
    Change (tri a b c) (book3 a b c t d) p a d t d w := by
  have g := triangle ab bc ca
  obtain ⟨k,first,last,u,v,h⟩ := build_book3 ab bc ca nt nd
  have star := star_ring3 nt ab bc ca m l o r
  have unzip := unzip3 nd ab bc ca (by simp at nt;tauto) (by simp at nt;tauto)
  simp only [mem_insert,mem_singleton,not_or] at nt nd
  refine ⟨g.disk,k,by simp,by simp [nd],by simp [nt],Ne.symm nd.2.2.2,.inl rfl,
    by ext i; simp [book3,belt]; tauto,?_,star.opened unzip (Ne.symm nt.1),first,last,?_,
    k.few (k.verts first.1).2.1 (book3_card _ _ _ _ _)⟩
  · rw [positive_tri,book3,belt,positive_sup,positive_sup,positive_tri,positive_tri,positive_tri,
      cutPos.old p a w (Ne.symm nt.1) (Ne.symm nd.1),
      cutPos.old p a w (Ne.symm nt.2.1) (Ne.symm nd.2.1),
      cutPos.old p a w (Ne.symm nt.2.2) (Ne.symm nd.2.2.1),
      cutPos.tip p a w (Ne.symm nd.2.2.2),cutPos.dup]
    intro z
    obtain ⟨x,y,f⟩ := weights p ab bc ca m
    rw [x,y,f]
    exact ⟨⟨mul_pos r z,mul_pos l z⟩,mul_pos o z⟩
  intro x y f _
  rcases f.on_triangle with e|e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; simpa [send,ab.symm] using u
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; simpa [send,ca] using v
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  simpa [send] using h

lemma divide_quad (sd : D.Disk) (p : I → Plane)
    (label : D.V = {a,b,c,j}) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (ja : j ≠ a) (jb : j ≠ b) (jc : j ≠ c)
    (nt : t ∉ ({a,b,c,j} : Finset I)) (nd : d ∉ ({a,b,c,j,t} : Finset I))
    (star : Star D (ring4 a b c j t) t w)
    (outer : ∀ x y, D.Free x y → (x,y) = (b,a) ∨ (x,y) = (c,b) ∨ (x,y) = (j,c) ∨ (x,y) = (a,j))
    (areas : D.Positive p →
      0 < area2 (p a) (p b) (dev p w) ∧ 0 < area2 (p b) (p c) (dev p w) ∧
      0 < area2 (p c) (p j) (dev p w) ∧ 0 < area2 (p j) (p a) (dev p w)) :
    Change D (book4 a b c j t d) p a d t d w := by
  obtain ⟨k,first,last,u,v,h,q⟩ := build_book4 ab bc ca ja jb jc nt nd
  have unzip := unzip4 nd ab ca.symm ja jb (by simp at nt;tauto) (by simp at nt;tauto)
  simp only [mem_insert,mem_singleton,not_or] at nt nd
  refine ⟨sd,k,by simp [label],by simp [label,nd],by simp [label,nt],Ne.symm nd.2.2.2.2,.inl rfl,
    by ext i; simp [book4,belt,label]; tauto,?_,star.opened unzip (Ne.symm nt.1),first,last,?_,
    k.few (k.verts first.1).2.1 (book4_card _ _ _ _ _ _)⟩
  · intro z
    simp only [book4,belt,positive_sup,positive_tri,
      cutPos.old p a w (Ne.symm nt.1) (Ne.symm nd.1),
      cutPos.old p a w (Ne.symm nt.2.1) (Ne.symm nd.2.1),
      cutPos.old p a w (Ne.symm nt.2.2.1) (Ne.symm nd.2.2.1),
      cutPos.old p a w (Ne.symm nt.2.2.2) (Ne.symm nd.2.2.2.1),
      cutPos.tip p a w (Ne.symm nd.2.2.2.2),cutPos.dup]
    obtain ⟨a,b,c,d⟩ := areas z
    exact ⟨⟨⟨a,b⟩,c⟩,d⟩
  intro x y f _
  rcases outer _ _ f with e|e|e|e
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; simpa [send,ab.symm] using u
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; simpa [send,ca] using v
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; simpa [send,ja] using h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e; simpa [send] using q

end GP.Poly
end

/-! Construct an elementary change at any point of a triangle incident
with the initial vertex. -/

noncomputable section
namespace GP.Poly
open Finset Mesh
open scoped Classical
variable {I : Type} [Fintype I] {D H : Poly I} {a b c d t i j x y : I}
    {p : I → Plane} {w : Wt I} {z : D.X}

def OnRim (D : Poly I) (u : Wt I) := ∃ x y, D.Free x y ∧ u ∈ simplex {x,y}

lemma pair_positive (m : w ∈ simplex {a,b}) (n : ¬ Corner w) : 0 < w a ∧ 0 < w b := by
  obtain ⟨i,j,ij,l,r⟩ := two_weights m n
  have u := support_pos m l
  have v := support_pos m r
  simp at u v
  grind

lemma Placed.star_face (s : D.Placed p) (m : D.Hop (basis a) w) :
    ∃ b c, (a,b,c) ∈ D.T ∧ w ∈ simplex {a,b,c} := by
  obtain ⟨i,j,k,h,g,n⟩ := s.face m
  simp only [basis_mem,mem_insert,mem_singleton] at g
  rcases g with rfl|rfl|rfl
  · exact ⟨_,_,h,n⟩
  · exact ⟨_,_,s.disk.cycle h,simplex_sub (by simp [insert_subset_iff]) n⟩
  exact ⟨_,_,s.disk.cycle (s.disk.cycle h),simplex_sub (by simp [insert_subset_iff]) n⟩

lemma Placed.insert_on_side (s : D.Placed p) (e : D.Free a c) (m : w ∈ simplex {a,c})
    (n : ¬ Corner w) (td : t ≠ d) (nt : t ∉ D.V) (nd : d ∉ D.V) :
    ∃ H, Change D H p a c t d w := by
  obtain ⟨b,l|l⟩ := s.edge_face e.1
  · exact (e.2 b l).elim
  have h := s.disk.cycle l
  obtain ⟨ab,bc,ca⟩ := s.disk.distinct h
  have u := s.disk.from_triangle h
  have tn : t ∉ (tri a b c).V := fun j => nt (u.sub.1 j)
  have dn : d ∉ (tri a b c).V := fun j => nd (u.sub.1 j)
  have dd : d ∉ ({a,b,c,t} : Finset I) := by simp at dn ⊢;exact ⟨dn.1,dn.2.1,dn.2.2,td.symm⟩
  obtain ⟨q,r⟩ := pair_positive m n
  exact (divide_side ab bc ca tn dd m q r p).grow u nt nd (.inr e)

lemma Placed.insert_in_face (s : D.Placed p) (h : (a,b,c) ∈ D.T)
    (m : w ∈ simplex {a,b,c}) (l : 0 < w a) (o : 0 < w b) (r : 0 < w c)
    (td : t ≠ d) (nt : t ∉ D.V) (nd : d ∉ D.V) : ∃ H, Change D H p a d t d w := by
  obtain ⟨ab,bc,ca⟩ := s.disk.distinct h
  have u := s.disk.from_triangle h
  have tn : t ∉ (tri a b c).V := fun j => nt (u.sub.1 j)
  have dn : d ∉ (tri a b c).V := fun j => nd (u.sub.1 j)
  have dd : d ∉ ({a,b,c,t} : Finset I) := by simp at dn ⊢;exact ⟨dn.1,dn.2.1,dn.2.2,td.symm⟩
  exact (divide_face ab bc ca tn dd m l o r p).grow u nt nd (.inl rfl)

omit [Fintype I] in
lemma Disk.patch_info (s : D.Disk) (h : (a,b,c) ∈ D.T) (g : (c,j,a) ∈ D.T) :
    (Poly.patch a b c j).Disk ∧ j ≠ b := by
  have u := s.from_patch h g
  have kk : (Poly.patch a b c j).Disk := by
    have init {P G : Poly I} (e : Ears P G) : P.Disk := by
      induction e with
      | start k => exact k
      | add _ _ _ ih => exact ih
    exact init u
  have jb : j ≠ b := by
    obtain ⟨_,_,_,_,q,rfl⟩ := s.patch h g
    exact q.rotate.l.info.2.2.2.2.2.2.1
  exact ⟨kk,jb⟩

lemma patch_pos (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (cj : c ≠ j) (ja : j ≠ a)
    (m : w ∈ simplex {a,c}) (l : 0 < w a) (r : 0 < w c) (g : (patch a b c j).Positive p) :
    0 < area2 (p a) (p b) (dev p w) ∧ 0 < area2 (p b) (p c) (dev p w) ∧
    0 < area2 (p c) (p j) (dev p w) ∧ 0 < area2 (p j) (p a) (dev p w) := by
  obtain ⟨s,_,t⟩ := weights p ab bc ca (simplex_sub (by simp [insert_subset_iff]) m)
  obtain ⟨u,_,v⟩ := weights p cj ja ca.symm (simplex_sub (by simp [insert_subset_iff]) m)
  rw [s,t,u,v]
  rw [patch,positive_sup,positive_tri,positive_tri] at g
  exact ⟨mul_pos r g.1,mul_pos l g.1,mul_pos l g.2,mul_pos r g.2⟩

lemma Placed.along_diagonal (s : D.Placed p) (h : (a,b,c) ∈ D.T) (g : (c,j,a) ∈ D.T)
    (m : w ∈ simplex {a,c}) (n : ¬ Corner w)
    (td : t ≠ d) (nt : t ∉ D.V) (nd : d ∉ D.V) : ∃ H, Change D H p a d t d w := by
  obtain ⟨ab,bc,ca⟩ := s.disk.distinct h
  obtain ⟨cj,ja,_⟩ := s.disk.distinct g
  obtain ⟨sd,jb⟩ := s.disk.patch_info h g
  have f := s.disk.from_patch h g
  have label : (patch a b c j).V = {a,b,c,j} := by ext i; simp [patch];tauto
  have tn : t ∉ ({a,b,c,j} : Finset I) := fun e => nt (f.sub.1 (by rw [← label] at e;exact e))
  have dn : d ∉ ({a,b,c,j} : Finset I) := fun e => nd (f.sub.1 (by rw [← label] at e;exact e))
  have dd : d ∉ ({a,b,c,j,t} : Finset I) := by
    simp only [mem_insert,mem_singleton,not_or] at dn ⊢; exact ⟨dn.1,dn.2.1,dn.2.2.1,dn.2.2.2,td.symm⟩
  obtain ⟨l,r⟩ := pair_positive m n
  exact (divide_quad sd p label ab bc ca ja jb cj.symm tn dd
    (star_ring4 tn ab bc cj ja ca.symm m l r)
    (fun _ _ h => h.on_patch) (patch_pos ab bc ca cj ja m l r)).grow f nt nd (.inl rfl)

lemma Placed.across_diagonal (s : D.Placed p) (h : (b,c,j) ∈ D.T) (g : (j,a,b) ∈ D.T)
    (m : w ∈ simplex {b,j}) (n : ¬ Corner w)
    (td : t ≠ d) (nt : t ∉ D.V) (nd : d ∉ D.V) : ∃ H, Change D H p a d t d w := by
  obtain ⟨bc,cj,jb⟩ := s.disk.distinct h
  obtain ⟨ja,ab,_⟩ := s.disk.distinct g
  obtain ⟨sd,ac⟩ := s.disk.patch_info h g
  have f := s.disk.from_patch h g
  have label : (patch b c j a).V = {a,b,c,j} := by ext i; simp [patch]
  have tn : t ∉ ({a,b,c,j} : Finset I) := fun e => nt (f.sub.1 (by rw [← label] at e;exact e))
  have dn : d ∉ ({a,b,c,j} : Finset I) := fun e => nd (f.sub.1 (by rw [← label] at e;exact e))
  have dd : d ∉ ({a,b,c,j,t} : Finset I) := by
    simp only [mem_insert,mem_singleton,not_or] at dn ⊢; exact ⟨dn.1,dn.2.1,dn.2.2.1,dn.2.2.2,td.symm⟩
  obtain ⟨l,r⟩ := pair_positive m n
  apply Change.grow (H := book4 a b c j t d) _ f nt nd (.inl rfl)
  refine divide_quad sd p label ab bc ac.symm ja jb cj.symm tn dd
    (star_ring4' tn ab bc cj ja jb.symm m l r) ?_ ?_
  · intro i k u
    have a := u.on_patch
    tauto
  intro k
  obtain ⟨b,c,d,e⟩ := patch_pos bc cj jb ja ab m l r k
  exact ⟨e,b,c,d⟩

lemma Placed.across (s : D.Placed p) (h : (a,b,c) ∈ D.T) (m : w ∈ simplex {b,c})
    (n : ¬ Corner w) (free : ¬ D.OnRim w)
    (td : t ≠ d) (nt : t ∉ D.V) (nd : d ∉ D.V) : ∃ H, Change D H p a d t d w := by
  have ex : ∃ j, (c,b,j) ∈ D.T := by
    by_contra! bad
    exact free ⟨c,b,⟨by rw [Sym2.eq_swap];exact (s.disk.edges h).2.1,bad⟩,by rwa [pair_comm]⟩
  obtain ⟨j,r⟩ := ex
  exact s.across_diagonal (s.disk.cycle r) (s.disk.cycle (s.disk.cycle h)) m n td nt nd

lemma Placed.incise (s : D.Placed p) (f : D.Hop (basis a) w) (n : ¬ Corner w) (free : ¬ D.OnRim w)
    (td : t ≠ d) (nt : t ∉ D.V) (nd : d ∉ D.V) : ∃ H, Change D H p a d t d w := by
  obtain ⟨b,c,h,m⟩ := s.star_face f
  have pair (i j : I) (e : s(i,j) ∈ D.E) (k : w ∈ simplex {i,j}) : ∃ l, (i,j,l) ∈ D.T := by
    by_contra! no
    exact free ⟨_,_,⟨e,no⟩,k⟩
  by_cases q : 0 < w a
  · by_cases u : 0 < w b
    · by_cases v : 0 < w c
      · exact s.insert_in_face h m q u v td nt nd
      have z : w ∈ simplex {a,b} := by
        refine ⟨m.1,m.2.1,fun i hi => ?_⟩
        by_cases k : i = c
        · exact k.symm ▸ le_antisymm (le_of_not_gt v) (m.1 c)
        exact m.2.2 _ (by simp at hi ⊢;tauto)
      obtain ⟨l,j⟩ := pair b a (by rw [Sym2.eq_swap];exact (s.disk.edges h).1) (by rwa [pair_comm])
      exact s.along_diagonal (s.disk.cycle j) (s.disk.cycle h) z n td nt nd
    have z : w ∈ simplex {a,c} := by
      refine ⟨m.1,m.2.1,fun i hi => ?_⟩
      by_cases k : i = b
      · exact k.symm ▸ le_antisymm (le_of_not_gt u) (m.1 b)
      exact m.2.2 _ (by simp at hi ⊢;tauto)
    obtain ⟨l,j⟩ := pair a c (by rw [Sym2.eq_swap];exact (s.disk.edges h).2.2.1) z
    exact s.along_diagonal h (s.disk.cycle j) z n td nt nd
  apply s.across h _ n free td nt nd
  refine ⟨m.1,m.2.1,fun i hi => ?_⟩
  by_cases k : i = a
  · exact k.symm ▸ le_antisymm (le_of_not_gt q) (m.1 a)
  exact m.2.2 _ (by simp at hi ⊢;tauto)

end GP.Poly
end
