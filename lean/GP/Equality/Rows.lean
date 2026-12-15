module

public import GP.Equality.Triangle

/-!
# The tiles form two rows
-/

@[expose] public section

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {T W : Tile} {a d : ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

abbrev Node (A : Network (space D p k)) := {v : A.V // v ∉ Set.range A.m}

def Next (A : Network (space D p k)) (v x : Node A) :=
  v≠x ∧ ∃ i, A.N.Touch v.val i ∧ A.N.Touch x.val i

namespace Layout
variable (H : Layout A w b)
include H

lemma count : Fintype.card (Node A)+2=Fintype.card J := by
  let marks := univ.image A.m
  have deg : ∀ v, A.N.deg v = if v ∈ marks then 1 else 3 := by
    intro v
    split
    · next h =>
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact H.best.leaves j
    · next h =>
      exact H.best.degree (fun ⟨j,e⟩ => h (mem_image.mpr ⟨j,mem_univ _,e⟩))
  have edges := H.best.red.tree.full_count marks deg
  have m : marks.card = Fintype.card J :=
    (card_image_of_injective _ H.best.red.inj).trans (card_univ)
  have a : Fintype.card (Node A) = (univ \ marks).card := by
    rw [← Fintype.card_coe]
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    simp [marks,Set.mem_range]
  rw [card_sdiff_of_subset (subset_univ _),card_univ,m] at a
  have t := H.best.red.tree.count
  have e := H.best.atLeastThree
  omega

lemma nonempty : Nonempty (Node A) := by
  have a := H.count
  have e := H.best.atLeastThree
  exact Fintype.card_pos_iff.mp (by omega)

lemma near (o : J) : ∃ v : Node A, ∃ i, A.N.Touch v.val i ∧ A.N.Touch (A.m o) i := by
  obtain ⟨i,m⟩ := H.best.barrier.incidence (A.m o)
  obtain ⟨x,ne,t⟩ := other_end H.best m
  have p : x ∉ Set.range A.m := by
    rintro ⟨j,rfl⟩
    apply H.best.barrier.no_pair i
    change loc A (A.N.src i) ∈ Set.range D.mark ∧ loc A (A.N.dst i) ∈ Set.range D.mark
    have e : A.N.Joins i (A.m o) (A.m j) := by
      unfold Net.Joins
      change A.N.Touch (A.m o) i at m
      unfold Net.Touch at m t
      grind
    rcases e with ⟨a,c⟩|⟨a,c⟩ <;> rw [a,c,at_mark,at_mark] <;> exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  exact ⟨⟨x,p⟩,i,t,m⟩

lemma connected (P : Node A → Prop) (step : ∀ v x, Next A v x → P v → P x)
    {v : Node A} (pv : P v) (x : Node A) : P x := by
  let G (e : A.E) := ∃ y : Node A, A.N.Touch y.val e ∧ P y
  let F (a : A.V) := ∃ e, A.N.Touch a e ∧ G e
  have prop (y : Node A) (e : A.E) (t : A.N.Touch y.val e) : G e ↔ P y := by
    refine ⟨?_,fun k => ⟨y,t,k⟩⟩
    rintro ⟨u,l,p⟩
    by_cases h : u=y
    · exact h ▸ p
    exact step u y ⟨h,e,l,t⟩ p
  have eq (a : A.V) (e : A.E) (m : A.N.Touch a e) : F a ↔ G e := by
    refine ⟨?_,fun k => ⟨e,m,k⟩⟩
    rintro ⟨j,t,h⟩
    by_cases y : a ∈ Set.range A.m
    · obtain ⟨o,rfl⟩ := y
      have same : j=e := card_le_one.mp
        ((Net.around_count H.best.red.tree.no_loop _).trans (H.best.leaves o)).le
        _ (Net.mem_around.mpr t) _ (Net.mem_around.mpr m)
      exact same ▸ h
    exact (prop ⟨a,y⟩ e m).mpr ((prop ⟨a,y⟩ j t).mp h)
  have q := A.conn.const F (fun e => propext ((eq _ e (.inl rfl)).trans
    (eq _ e (.inr rfl)).symm)) v.val x.val
  obtain ⟨i,t⟩ := H.best.barrier.incidence v.val
  obtain ⟨j,l⟩ := H.best.barrier.incidence x.val
  exact (prop x j l).mp ((eq _ j l).mp (q ▸ (show F v.val from ⟨i,t,(prop v i t).mpr pv⟩)))

lemma simple {y : A.V} (ne : v≠y) (a : A.N.Touch v i) (c : A.N.Touch y i)
    (s : A.N.Touch v j) (t : A.N.Touch y j) : j=i := by
  obtain ⟨U,u⟩ := exists_branch H.best a
  exact (u.2.2.1 j s).mp ((u.2.2.2 y ne.symm _ _ c t).mp u.1)

end Layout

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {T W : Tile} {a d : ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

lemma Tile.rot_pts (T : Tile) : T.rot.pts=T.pts := by
  ext z
  simp only [pts,rot,mem_insert,mem_singleton];tauto

lemma Tile.left_pts (T : Tile) : T.left.pts ⊆ insert (T.a+T.b-T.c) T.pts := by
  intro z
  simp only [pts,left,mem_insert,mem_singleton]
  tauto

lemma Tile.right_pts (T : Tile) : T.right.pts ⊆ insert (T.a+T.c-T.b) T.pts := by
  intro z
  simp only [pts,right,mem_insert,mem_singleton]
  tauto

lemma Fan.at_edge (h : Fan A w b v T) (m : A.N.Touch v i) :
    ∃ W d, View A w b v i W d ∧ W.pts=T.pts := by
  obtain ⟨j,l,r,_,_,_,ar,s,t,u⟩ := h
  have a := Net.mem_around.mpr m
  rw [ar,mem_insert,mem_insert,mem_singleton] at a
  rcases a with rfl|rfl|rfl
  · exact ⟨_,_,s,rfl⟩
  · exact ⟨_,_,t,T.rot_pts⟩
  exact ⟨_,_,u,T.rot.rot_pts.trans T.rot_pts⟩

def covered (s : Finset (Finset ℂ)) := s.biUnion id
def faces (F : Node A → Tile) := univ.image fun v => (F v).pts
def points (A : Network (space D p k)) (w b : ℂ) := univ.image (fun o => point A b w (A.m o))

namespace Layout
variable (H : Layout A w b) {F : Node A → Tile} (fans : ∀ v : Node A, Fan A w b v.val (F v))
include H fans

lemma one_more {v x : Node A} (h : Next A v x) :
    ∃ z, (F x).pts ⊆ insert z (F v).pts := by
  obtain ⟨ne,i,m,t⟩ := h
  obtain ⟨T,d,q,e⟩ := (fans v).at_edge m
  have k := H.three v.property x.property (fun l => ne (Subtype.ext l)) q t (fans x)
  rw [← e]
  rcases k with ⟨_,l⟩|⟨_,l⟩|⟨_,l⟩
  · rw [l];exact ⟨_,T.left_pts⟩
  · rw [← (F x).rot_pts,l];exact ⟨_,T.right_pts⟩
  rw [← (F x).rot_pts,← (F x).rot.rot_pts,l];exact ⟨_,T.right_pts⟩

lemma covers : points A w b ⊆ covered (faces F) := by
  intro z hz
  obtain ⟨o,_,rfl⟩ := mem_image.mp hz
  obtain ⟨v,i,t,m⟩ := H.near o
  obtain ⟨W,d,q,e⟩ := (fans v).at_edge t
  apply mem_biUnion.mpr
  refine ⟨(F v).pts,mem_image.mpr ⟨v,mem_univ _,rfl⟩,?_⟩
  rw [id,← e,(H.leaf v.property q o m).2]
  simp [Tile.pts]

lemma budget : (covered (faces F)).card ≤ (faces F).card+2 := by
  let Good (s : Finset (Finset ℂ)) := s.Nonempty ∧ (covered s).card ≤ s.card+2
  let G := (faces F).powerset.filter Good
  obtain ⟨v⟩ := H.nonempty
  have start : {(F v).pts} ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
      (mem_image.mpr ⟨v,mem_univ _,rfl⟩)),singleton_nonempty _,?_⟩
    simp only [covered, singleton_biUnion, id,card_singleton]
    unfold Tile.pts
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by simp)) _)
  obtain ⟨s,ms,big⟩ := exists_max_image G card ⟨_,start⟩
  obtain ⟨sub,⟨B,hB⟩,small⟩ := mem_filter.mp ms
  have sf := mem_powerset.mp sub
  obtain ⟨o,_,rfl⟩ := mem_image.mp (sf hB)
  let P (v : Node A) := (F v).pts ∈ s
  have step (u v : Node A) (adj : Next A u v) (hu : P u) : P v := by
    by_contra bad
    obtain ⟨z,hz⟩ := H.one_more fans adj
    have bound : covered (insert (F v).pts s) ⊆ insert z (covered s) := by
      intro a m
      obtain ⟨t,p,q⟩ := mem_biUnion.mp m
      rcases mem_insert.mp p with rfl|m
      · rcases mem_insert.mp (hz q) with e|l
        · exact mem_insert.mpr (.inl e)
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,hu,l⟩)
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,m,q⟩)
    have new : insert (F v).pts s ∈ G := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
        (mem_image.mpr ⟨v,mem_univ _,rfl⟩) sf),insert_nonempty _ _,?_⟩
      rw [card_insert_of_notMem bad]
      have a := (card_le_card bound).trans (card_insert_le _ _)
      omega
    have old := big _ new
    rw [card_insert_of_notMem bad] at old
    omega
  have full : faces F ⊆ s := by
    intro a h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    exact H.connected P step (v:=o) hB u
  rwa [Subset.antisymm full sf]

lemma distinct (inj : Function.Injective (fun o => point A b w (A.m o))) :
    Function.Injective (fun v => (F v).pts) ∧ points A w b = covered (faces F) := by
  have a := H.count
  have m : (points A w b).card=Fintype.card J := by
    rw [points,card_image_of_injective _ inj,card_univ]
  have p := H.covers fans
  have q := card_le_card p
  have l := H.budget fans
  have r : (faces F).card ≤ Fintype.card (Node A) := card_image_le.trans (card_univ.le)
  have eq : (faces F).card=(univ : Finset (Node A)).card := by rw [card_univ];omega
  have t := card_image_iff.mp (show (univ.image (fun v => (F v).pts)).card = univ.card from eq)
  exact ⟨fun _ _ h => t (mem_univ _) (mem_univ _) h,eq_of_subset_of_card_le p (by omega)⟩

end Layout

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {T W : Tile} {a d : ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

def Tile.next (T : Tile) : Tile := ⟨T.b+T.c-T.a,T.c,T.b⟩

namespace Layout
variable (H : Layout A w b) {F : Node A → Tile} (fans : ∀ v : Node A, Fan A w b v.val (F v))
    (inj : Function.Injective fun v => (F v).pts)
include H fans

lemma mate {v : Node A} (m : View A w b v.val i (F v) 1) :
    ∃ x : Node A, v ≠ x ∧ A.N.Touch x.val i ∧ F x=(F v).left := by
  obtain ⟨x,ne,t⟩ := other_end H.best m.touch
  have nx : x ∉ Set.range A.m := by
    rintro ⟨o,rfl⟩
    exact one_ne_zero (H.leaf v.property m o t).1
  refine ⟨⟨x,nx⟩,fun h => ne (congrArg Subtype.val h),t,?_⟩
  rcases H.three v.property nx ne m t (fans ⟨x,nx⟩) with ⟨_,e⟩|⟨h,_⟩|⟨h,_⟩
  · exact e
  · exact (one_ne_zero h).elim
  exact (one_ne_zero h).elim

lemma left {v : Node A} : ∃ x, F x=(F v).left := by
  obtain ⟨_,_,_,_,_,_,_,m,_⟩ := fans v
  obtain ⟨x,_,_,e⟩ := H.mate fans (v:=v) m
  exact ⟨x,e⟩

include inj

lemma second {v x : Node A} (ne : v.val ≠ x.val) (ij : i≠j)
    (m : View A w b v.val i (F v) 1) (s : View A w b v.val j (F v).rot 0)
    (t : A.N.Touch x.val j) : False := by
  obtain ⟨y,_,r,e⟩ := H.mate fans (v:=v) m
  have same : (F x).pts=((F v).rot.right).pts := by
    rcases H.three v.property x.property ne s t (fans x) with ⟨h,_⟩|⟨_,p⟩|⟨_,p⟩
    · exact (zero_ne_one h).elim
    · rw [← (F x).rot_pts,p]
    rw [← (F x).rot_pts,← (F x).rot.rot_pts,p]
  have eq : x=y := by
    apply inj
    change (F x).pts=(F y).pts
    rw [same,e]
    ext z
    simp only [Tile.left,Tile.right,Tile.rot,Tile.pts,mem_insert,mem_singleton,add_comm]
    tauto
  subst y
  exact ij (H.simple ne s.touch t m.touch r)

lemma step (v x : Node A) (h : Next A v x) :
    F x=(F v).left ∨ F x=(F v).next := by
  obtain ⟨ne,i,m,t⟩ := h
  have d : v.val≠x.val := fun h => ne (Subtype.ext h)
  obtain ⟨a,b,c,ab,_,_,ar,p,q,r⟩ := fans v
  have u := Net.mem_around.mpr m
  rw [ar,mem_insert,mem_insert,mem_singleton] at u
  rcases u with h|h|h
  · subst i
    rcases H.three v.property x.property d p t (fans x) with ⟨_,e⟩|⟨e,_⟩|⟨e,_⟩
    · exact .inl e
    · exact (one_ne_zero e).elim
    exact (one_ne_zero e).elim
  · subst i
    exact (H.second fans inj d ab p q t).elim
  subst i
  obtain ⟨e,j,l,ej,_,_,br,s,y,z⟩ := fans x
  have w := Net.mem_around.mpr t
  rw [br,mem_insert,mem_insert,mem_singleton] at w
  rcases w with h|h|h
  · subst e
    exact (zero_ne_one (H.cross v.property x.property d r s).1).elim
  · subst j
    exact (H.second fans inj d.symm ej s y m).elim
  subst l
  have same := (H.cross v.property x.property d r z).2.2 rfl
  have eq := congrArg Tile.rot same
  right
  simpa only [Tile.next,Tile.rot,Tile.right,add_comm] using eq

end Layout

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

namespace Tile
variable {T W : Tile} {j l : ℤ}

def row (T : Tile) (j : ℤ) : Tile :=
  let z := (j:ℂ)*(T.a-T.c)
  ⟨T.a+z,T.b+z,T.c+z⟩

def Index (T : Tile) (j : ℤ) (W : Tile) := W=T.row j ∨ W=(T.row j).left

lemma row_zero (T : Tile) : T.row 0=T := by simp [row]

lemma flip_twice (T : Tile) : T.left.left=T := by
  cases T
  unfold left
  dsimp
  congr 1
  ring

lemma before (T : Tile) (j : ℤ) : (T.row j).next=(T.row (j-1)).left := by
  simp only [next,row,left,Int.cast_sub,Int.cast_one]
  congr 1 <;> ring

lemma after (T : Tile) (j : ℤ) : (T.row j).left.next=T.row (j+1) := by
  simp only [next,row,left,Int.cast_add,Int.cast_one]
  congr 1 <;> ring

lemma Index.move {V : Tile} (p : T.Index j W) (q : V=W.left ∨ V=W.next) :
    ∃ l, T.Index l V ∧ j-1 ≤ l ∧ l ≤ j+1 := by
  rcases q with rfl|rfl <;> rcases p with rfl|rfl
  · exact ⟨j,.inr rfl,by omega,by omega⟩
  · exact ⟨j,.inl (flip_twice _),by omega,by omega⟩
  · exact ⟨j-1,.inr (before _ _),by omega,by omega⟩
  exact ⟨j+1,.inl (after _ _),by omega,by omega⟩

lemma row_inj (h : T.Unit) : Function.Injective T.row := by
  intro j k e
  have ne : T.a-T.c≠0 := fun q => by have := h.1;rw [q,map_zero] at this;exact zero_ne_one this
  have u := congrArg Tile.a e
  simp only [row,add_right_inj] at u
  exact_mod_cast mul_right_cancel₀ ne u

lemma opposed (h : T.Unit) (j l : ℤ) : T.row j ≠ (T.row l).left := by
  intro e
  have a := congrArg (fun W => W.a-W.c) e
  simp only [row,left] at a
  have k : T.a-T.c=0 := by linear_combination (norm := ring) a/2
  have z := h.1
  rw [k,map_zero] at z
  exact zero_ne_one z

lemma Index.unique (a : T.Unit) (p : T.Index j W) (q : T.Index l W) : j=l := by
  rcases p with rfl|rfl <;> rcases q with m|m
  · exact row_inj a m
  · exact (opposed a _ _ m).elim
  · exact (opposed a _ _ m.symm).elim
  apply row_inj a
  rw [← flip_twice (T.row j),m,flip_twice]

def onRow (T : Tile) (j : ℤ) (z : ℂ) : Prop :=
  z=T.c + j*(T.a-T.c) ∨ z=T.b + j*(T.a-T.c)

lemma pair_points (T : Tile) (j : ℤ) (z : ℂ) :
    (z ∈ (T.row j).pts ∨ z ∈ (T.row j).left.pts) ↔
    (T.onRow j z ∨ T.onRow (j+1) z) := by
  have eq1 : T.c+((j+1:ℤ):ℂ)*(T.a-T.c) = T.a+j*(T.a-T.c) := by push_cast;ring
  have eq2 : T.b+((j+1:ℤ):ℂ)*(T.a-T.c) =
      T.a+j*(T.a-T.c)+(T.b+j*(T.a-T.c))-(T.c+j*(T.a-T.c)) := by push_cast;ring
  simp only [row,pts,left,mem_insert,mem_singleton,onRow,eq1,eq2]
  tauto

end Tile

end GP.Chroma.Equality.Hex
end

noncomputable section
namespace GP.Chroma.Equality.Hex
open Finset Poly Complex
open scoped Classical ComplexConjugate

variable {T W : Tile} {a d : ℝ}
variable {I J : Type} [Fintype I] [Fintype J] {D : Poly I} {p : I → Plane}
    {k : J → D.V} {A : Network (space D p k)} {v x : A.V} {w b : ℂ}
    {i j l : A.E} {S U R : Finset A.E}

lemma mem_covered {F : Node A → Tile} {z : ℂ} :
    z ∈ covered (faces F) ↔ ∃ v, z ∈ (F v).pts := by
  simp [covered,faces]

namespace Layout
variable (H : Layout A w b) {F : Node A → Tile} (fans : ∀ v : Node A, Fan A w b v.val (F v))
    (inj : Function.Injective fun v => (F v).pts)
include H fans inj

lemma interval (o : Node A) :
    ∃ lo hi : ℤ, lo  ≤  hi ∧ ∀ W : Tile, (∃ v, F v = W) ↔
      ∃ j : ℤ, lo  ≤  j ∧ j  ≤  hi ∧ (F o).Index j W := by
  let T := F o
  have unit : T.Unit := (fans o).unit
  let Y (v : Node A) := ∃ j, T.Index j (F v)
  have start : Y o := ⟨0,.inl (Tile.row_zero _).symm⟩
  have move (v x : Node A) (h : Next A v x) : Y v → Y x := by
    rintro ⟨j,p⟩
    obtain ⟨l,r,_⟩ := p.move (H.step fans inj v x h)
    exact ⟨l,r⟩
  have every (v : Node A) : ∃ j, T.Index j (F v) := H.connected Y move start v
  choose idx atIdx using every
  have near (v x : Node A) (e : Next A v x) : idx x  ≤  idx v + 1 := by
    obtain ⟨j,t,_,h⟩ := (atIdx v).move (H.step fans inj v x e)
    rwa [← (atIdx x).unique unit t] at h
  have ne : (univ : Finset (Node A)).Nonempty := ⟨o,mem_univ _⟩
  obtain ⟨a,_,low⟩ := exists_min_image univ idx ne
  obtain ⟨b,_,high⟩ := exists_max_image univ idx ne
  have hit (j : ℤ) (l : idx a  ≤  j) (r : j  ≤  idx b) : ∃ x, idx x = j := by
    by_contra! avoid
    let P (x) := idx x < j
    have step (v x) (e : Next A v x) (y : P v) : P x := by
      have := near v x e
      have z := avoid x
      unfold P at *
      omega
    exact (not_lt_of_ge r) (H.connected P step (v:=a) (lt_of_le_of_ne l (avoid a)) b)
  refine ⟨idx a,idx b,low b (mem_univ _),?_⟩
  intro W
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨idx v,low _ (mem_univ _),high _ (mem_univ _),atIdx v⟩
  rintro ⟨j,l,h,r⟩
  obtain ⟨v,rfl⟩ := hit j l h
  obtain ⟨x,e⟩ := H.left fans (v:=v)
  rcases atIdx v with m|m <;> rcases r with p|p
  · exact ⟨v,m.trans p.symm⟩
  · exact ⟨x,e.trans ((congrArg Tile.left m).trans p.symm)⟩
  · rw [m,Tile.flip_twice] at e
    exact ⟨x,e.trans p.symm⟩
  exact ⟨v,m.trans p.symm⟩

omit inj fans in
lemma strip (sep : Function.Injective (fun o => point A b w (A.m o))) :
    ∃ T : Tile, T.Unit ∧ ∃ lo hi : ℤ, lo ≤ hi ∧
      ∀ z, z ∈ points A w b ↔ ∃ j : ℤ, lo  ≤  j ∧ j  ≤  hi+1 ∧ T.onRow j z := by
  have f (v : Node A) := H.fan v.property
  choose F h using f
  obtain ⟨one,eq⟩ := H.distinct h sep
  obtain ⟨o⟩ := H.nonempty
  obtain ⟨lo,hi,le,s⟩ := H.interval h one o
  refine ⟨F o,(h o).unit,lo,hi,le,?_⟩
  intro z
  rw [eq,mem_covered]
  constructor
  · rintro ⟨v,p⟩
    obtain ⟨j,l,r,t⟩ := (s _).mp ⟨v,rfl⟩
    have q := ((F o).pair_points j z).mp (by
      rcases t with e|e
      · exact .inl (e ▸ p)
      exact .inr (e ▸ p))
    rcases q with q|q
    · exact ⟨j,l,by omega,q⟩
    exact ⟨j+1,by omega,by omega,q⟩
  rintro ⟨j,l,r,t⟩
  have take (i : ℤ) (a : lo ≤ i) (c : i ≤ hi)
      (m : (F o).onRow i z ∨ (F o).onRow (i+1) z) : ∃ v, z ∈ (F v).pts := by
    rcases ((F o).pair_points i z).mpr m with y|y
    · obtain ⟨v,e⟩ := (s ((F o).row i)).mpr ⟨i,a,c,.inl rfl⟩
      exact ⟨v,by rw [e];exact y⟩
    obtain ⟨v,e⟩ := (s ((F o).row i).left).mpr ⟨i,a,c,.inr rfl⟩
    exact ⟨v,by rw [e];exact y⟩
  by_cases q : j ≤ hi
  · exact take j l q (.inl t)
  rw [show j=hi+1 by omega] at t
  exact take hi le le_rfl (.inr t)

end Layout

end GP.Chroma.Equality.Hex
end
