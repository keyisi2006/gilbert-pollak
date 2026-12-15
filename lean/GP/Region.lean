module

public import GP.Metric

/-!
# 平坦区域的组合结构和度量

Disk 从一条边开始，沿空闲的有向边添加新三角形。用抽象重心坐标区分区域上的点，
所以展开位置相同的两个点可以分处切缝两岸。
-/

@[expose] public section

/-!
## Oriented combinatorial disks

A nonempty polygon starts with one edge. A new ear consumes a free
oriented side and has a new opposite vertex. We retain both the
unoriented edge set and the set of positively ordered face triples
(in all three cyclic orders). Coordinates are not used in this file.
-/

noncomputable section
namespace GP
open Finset
open scoped Classical

@[ext] structure Poly (I : Type) where
  V : Finset I
  E : Finset (Sym2 I)
  T : Finset (I × I × I)

namespace Poly

variable {I : Type}

def data (D : Poly I) := (D.V,D.E,D.T)
theorem data_inj : Function.Injective (data (I := I)) := by
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  simpa [data] using h

instance [Finite I] : Finite (Poly I) := Finite.of_injective data data_inj

instance : Max (Poly I) := ⟨fun D L => ⟨D.V ∪ L.V,D.E ∪ L.E,D.T ∪ L.T⟩⟩
instance : LE (Poly I) := ⟨fun D L => D.data ≤ L.data⟩
instance : LT (Poly I) := ⟨fun D L => D.data < L.data⟩

instance : SemilatticeSup (Poly I) :=
  data_inj.semilatticeSup data (fun {_ _} => Iff.rfl) (fun {_ _} => Iff.rfl) (fun _ _ => rfl)

@[simp] lemma sup_V (D L : Poly I) : (D ⊔ L).V = D.V ∪ L.V := rfl
@[simp] lemma sup_E (D L : Poly I) : (D ⊔ L).E = D.E ∪ L.E := rfl
@[simp] lemma sup_T (D L : Poly I) : (D ⊔ L).T = D.T ∪ L.T := rfl

def rod (a b : I) : Poly I := ⟨{a,b},{s(a,b)},∅⟩
def tri (a b c : I) : Poly I :=
  ⟨{a,b,c},{s(a,b),s(b,c),s(c,a)},{(a,b,c),(b,c,a),(c,a,b)}⟩

def Free (D : Poly I) (a b : I) := s(a,b) ∈ D.E ∧ ∀ c, (a,b,c) ∉ D.T

/-- The root is a free oriented side that we preserve at every step. -/
inductive Grows : Poly I → I → I → Prop where
  | edge {a b} : a ≠ b → Grows (rod a b) a b
  | ear {D a b x y z} : Grows D a b → D.Free x y → (x,y) ≠ (a,b) → z ∉ D.V →
      Grows (D ⊔ tri x y z) a b

def Disk (D : Poly I) := ∃ a b, D.Grows a b

variable {D L : Poly I} {a b c x y z i j k : I}

@[simp] lemma rod_V (a b : I) : (rod a b).V = {a,b} := rfl
@[simp] lemma rod_E (a b : I) : (rod a b).E = {s(a,b)} := rfl
@[simp] lemma rod_T (a b : I) : (rod a b).T = ∅ := rfl
@[simp] lemma tri_V (a b c : I) : (tri a b c).V = {a,b,c} := rfl
@[simp] lemma tri_E (a b c : I) : (tri a b c).E = {s(a,b),s(b,c),s(c,a)} := rfl
@[simp] lemma tri_T (a b c : I) : (tri a b c).T = {(a,b,c),(b,c,a),(c,a,b)} := rfl

lemma rod_comm (a b : I) : rod a b = rod b a := by
  ext1
  · exact pair_comm _ _
  · simp only [rod_E,Sym2.eq_swap (a := a) (b := b)]
  · rfl

lemma tri_cycle (a b c : I) : tri a b c = tri b c a := by
  ext1 <;> ext u <;> simp <;> tauto

lemma Free.both (f : (D ⊔ L).Free a b) :
    D.Free a b ∨ L.Free a b := by
  rcases mem_union.mp f.1 with h|h
  · exact Or.inl ⟨h,fun _ m => f.2 _ (mem_union_left _ m)⟩
  · exact Or.inr ⟨h,fun _ m => f.2 _ (mem_union_right _ m)⟩

lemma fi_rod (a b : I) : (rod a b).Free a b := by simp [Free]

lemma free_flip (h : a ≠ b) : (b,a) ≠ (a,b) :=
  fun he => h (Prod.mk.inj he).2

lemma Grows.disk (h : D.Grows a b) : D.Disk := ⟨_,_,h⟩

lemma Disk.verts (d : D.Disk) (h : s(i,j) ∈ D.E) : i ∈ D.V ∧ j ∈ D.V ∧ i ≠ j := by
  obtain ⟨u,v,r⟩ := d
  induction r generalizing i j with
  | edge ne =>
    simp only [rod_E,mem_singleton,Sym2.eq_iff] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> grind
  | @ear D _ _ x y z r f _ fresh ih =>
    rcases mem_union.mp h with old|new
    · obtain ⟨a,b,ne⟩ := ih old
      exact ⟨mem_union_left _ a,mem_union_left _ b,ne⟩
    have ep : x ∈ D.V ∧ y ∈ D.V ∧ x ≠ y := by
      -- use the same statement on the earlier edge
      exact ih f.1
    have xz : x ≠ z := fun e => fresh (e ▸ ep.1)
    have yz : y ≠ z := fun e => fresh (e ▸ ep.2.1)
    simp only [tri_E,mem_insert,mem_singleton,Sym2.eq_iff] at new
    rw [sup_V,tri_V]
    rcases new with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      <;> simp <;> grind

lemma Disk.edges (d : D.Disk) (h : (i,j,k) ∈ D.T) :
    s(i,j) ∈ D.E ∧ s(j,k) ∈ D.E ∧ s(k,i) ∈ D.E ∧ (j,k,i) ∈ D.T := by
  obtain ⟨u,v,r⟩ := d
  induction r with
  | edge => simp at h
  | ear _ _ _ _ ih =>
    rcases mem_union.mp h with old|new
    · obtain ⟨a,b,c,e⟩ := ih old
      exact ⟨mem_union_left _ a,mem_union_left _ b,mem_union_left _ c,mem_union_left _ e⟩
    simp only [tri_T,mem_insert,mem_singleton,Prod.mk.injEq] at new
    rcases new with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp

lemma Disk.rod_le (d : D.Disk) (e : s(x,y) ∈ D.E) : rod x y ≤ D := by
  obtain ⟨a,b,_⟩ := d.verts e
  exact ⟨show {x,y} ⊆ D.V by simp [insert_subset_iff,a,b],singleton_subset_iff.mpr e,empty_subset _⟩

lemma Disk.tri_le (d : D.Disk) (t : (x,y,z) ∈ D.T) : tri x y z ≤ D := by
  obtain ⟨a,b,c,r⟩ := d.edges t
  have v := d.verts a
  have w := d.verts b
  have s := (d.edges r).2.2.2
  refine ⟨?_,?_,?_⟩
  · change {x,y,z} ⊆ D.V
    simp [insert_subset_iff,v.1,v.2.1,w.2.1]
  · change {s(x,y),s(y,z),s(z,x)} ⊆ D.E
    simp [insert_subset_iff,a,b,c]
  · change {(x,y,z),(y,z,x),(z,x,y)} ⊆ D.T
    simp [insert_subset_iff,t,r,s]

lemma Free.keep (f : D.Free a b) (ne : (x,y) ≠ (a,b))
    (na : a ≠ z) (nb : b ≠ z) : (D ⊔ tri x y z).Free a b := by
  refine ⟨mem_union_left _ f.1,?_⟩
  intro i h
  rcases mem_union.mp h with old|new
  · exact f.2 i old
  · simp [na,nb] at new
    exact ne (Prod.ext new.1.symm new.2.1.symm)

lemma Grows.free (g : D.Grows a b) : D.Free a b := by
  induction g with
  | edge => exact fi_rod _ _
  | ear old _ ne nz ih =>
    obtain ⟨ma,mb,_⟩ := old.disk.verts ih.1
    exact ih.keep ne (fun e => nz (e ▸ ma)) (fun e => nz (e ▸ mb))

lemma Grows.ends (g : D.Grows a b) : a ∈ D.V ∧ b ∈ D.V ∧ a ≠ b :=
  g.disk.verts g.free.1

lemma ear_V (d : D.Disk) (e : s(x,y) ∈ D.E) :
    (D ⊔ tri x y z).V = insert z D.V := by
  obtain ⟨a,b,_⟩ := d.verts e
  ext q
  simp
  grind

lemma ear_E (e : s(x,y) ∈ D.E) :
    (D ⊔ tri x y z).E = insert s(y,z) (insert s(z,x) D.E) := by
  ext q
  simp
  grind

theorem Disk.count (d : D.Disk) : D.E.card + 3 = 2 * D.V.card := by
  obtain ⟨_,_,g⟩ := d
  induction g with
  | edge ne => simp [card_pair ne]
  | @ear D _ _ x y z g f _ fresh ih =>
    rw [ear_V g.disk f.1,ear_E f.1]
    obtain ⟨a,b,ne⟩ := g.disk.verts f.1
    have yz : s(y,z) ∉ D.E := fun h => fresh (g.disk.verts h).2.1
    have zx : s(z,x) ∉ D.E := fun h => fresh (g.disk.verts h).1
    have diff : s(y,z) ≠ s(z,x) := by
      rw [Ne,Sym2.eq_iff]
      rintro (⟨_,eq⟩|⟨eq,_⟩)
      · exact fresh (eq.symm ▸ a)
      · exact ne eq.symm
    have h : s(y,z) ∉ insert s(z,x) D.E := by simp [diff,yz]
    rw [card_insert_of_notMem h,card_insert_of_notMem zx,card_insert_of_notMem fresh]
    omega

end Poly
end GP
end

/-!
## Gluing and changing the root side
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

def Meet (D L : Poly I) (a b : I) :=
  ∀ i, i ∈ D.V → i ∈ L.V → i = a ∨ i = b

lemma Meet.symm (h : D.Meet L a b) : L.Meet D b a :=
  fun i u v => (h i v u).symm

lemma Meet.shared (h : D.Meet L a b) (d : D.Disk) (l : L.Disk)
    (e : s(x,y) ∈ D.E) (e' : s(x,y) ∈ L.E) (ne : (x,y) ≠ (a,b)) :
    x = b ∧ y = a := by
  obtain ⟨i,j,n⟩ := d.verts e
  obtain ⟨i',j',_⟩ := l.verts e'
  have hx := h x i i'
  have hy := h y j j'
  grind

theorem Grows.graft (d : D.Grows u v) (f : D.Free b a) (n : (b,a) ≠ (u,v))
    (g : L.Grows a b) (h : D.Meet L a b) :
    (D ⊔ L).Grows u v := by
  induction g with
  | @edge a b _ =>
    rw [rod_comm, sup_eq_left.mpr (d.disk.rod_le f.1)]
    exact d
  | @ear L a b x y z g e ne fresh ih =>
    have h' : D.Meet L a b := fun i a b => h i a (mem_union_left _ b)
    have ok : (D ⊔ L).Free x y := by
      refine ⟨mem_union_right _ e.1,?_⟩
      intro j m
      rcases mem_union.mp m with old|old
      · obtain ⟨rfl,rfl⟩ := h'.shared d.disk g.disk (d.disk.edges old).1 e.1 ne
        exact f.2 j old
      · exact e.2 j old
    have pair : (x,y) ≠ (u,v) := by
      intro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨rfl,rfl⟩ := h'.shared d.disk g.disk d.free.1 e.1 ne
      exact n rfl
    have new : z ∉ D.V := by
      intro hz
      rcases h z hz (by simp) with rfl|rfl
      · exact fresh g.ends.1
      · exact fresh g.ends.2.1
    rw [← sup_assoc]
    exact (ih f n h').ear ok pair (by simp [fresh,new])

lemma triangle (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    (tri x y z).Grows x z := by
  have r := Grows.edge zx.symm
  have f : (rod x z).Free z x := by rw [rod_comm]; exact fi_rod _ _
  have h := r.ear f (free_flip zx.symm) (show y ∉ (rod x z).V by simp [xy.symm,yz])
  rw [tri_cycle z] at h
  have le : rod x z ≤ tri x y z := by
    refine ⟨?_,?_,empty_subset _⟩
    · change {x,z} ⊆ ({x,y,z} : Finset I)
      simp [insert_subset_iff]
    · change {s(x,z)} ⊆ ({s(x,y),s(y,z),s(z,x)} : Finset (Sym2 I))
      simp
  rwa [sup_eq_right.mpr le] at h

lemma Free.after_ear (f : (D ⊔ tri x y z).Free u v) (e : D.Free x y) :
    (D.Free u v ∧ (x,y) ≠ (u,v)) ∨ (u = x ∧ v = z) ∨ (u = z ∧ v = y) := by
  have xy : (x,y) ≠ (u,v) := by
    intro eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact f.2 z (by simp)
  rcases f.both with h|h
  · exact Or.inl ⟨h,xy⟩
  have m := h.1
  simp only [tri_E,mem_insert,mem_singleton,Sym2.eq_iff] at m
  rcases m with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact (xy rfl).elim
  · left
    refine ⟨⟨Sym2.eq_swap ▸ e.1,fun i m => f.2 i (mem_union_left _ m)⟩,xy⟩
  · exact (h.2 x (by simp)).elim
  · exact Or.inr (.inr ⟨rfl,rfl⟩)
  · exact (h.2 y (by simp)).elim
  · exact Or.inr (.inl ⟨rfl,rfl⟩)

theorem Disk.reroot (d : D.Disk) (e : D.Free u v) : D.Grows u v := by
  obtain ⟨_,_,r⟩ := d
  induction r generalizing u v with
  | @edge a b ne =>
    have hv := e.1
    simp only [rod_E,mem_singleton,Sym2.eq_iff] at hv
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Grows.edge ne
    · rw [rod_comm]; exact Grows.edge ne.symm
  | @ear D _ _ x y z g f _ fresh ih =>
    rcases e.after_ear f with ⟨a,b⟩ | extra
    · exact (ih a).ear f b fresh
    obtain ⟨mx,my,xy⟩ := g.disk.verts f.1
    have yz : y ≠ z := fun eq => fresh (eq ▸ my)
    have zx : z ≠ x := fun eq => fresh (eq.symm ▸ mx)
    have cut : (tri x y z).Free y x := by
      rw [tri_cycle]
      exact (triangle yz zx xy).free
    have meet : (tri x y z).Meet D x y := by
      intro i m n
      simp at m
      grind
    rw [sup_comm]
    refine Grows.graft ?_ cut ?_ (ih f) meet
    · rcases extra with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact triangle xy yz zx
      · rw [tri_cycle, tri_cycle _ _ x]; exact triangle zx xy yz
    · grind

lemma Grows.other (d : D.Grows a b) :
    ∃ u v, D.Grows u v ∧ (a,b) ≠ (u,v) := by
  cases d with
  | edge ne =>
    exact ⟨b,a,by rw [rod_comm]; exact Grows.edge ne.symm,free_flip ne.symm⟩
  | @ear D _ _ x y z g f n fresh =>
    obtain ⟨mx,my,xy⟩ := g.disk.verts f.1
    have yz : y ≠ z := fun eq => fresh (eq ▸ my)
    have zx : z ≠ x := fun eq => fresh (eq.symm ▸ mx)
    have old := (g.ear f n fresh).disk
    have free : (D ⊔ tri x y z).Free x z := by
      refine ⟨mem_union_right _ (triangle xy yz zx).free.1,?_⟩
      intro i m
      rcases mem_union.mp m with mm|mm
      · exact fresh (g.disk.verts (g.disk.edges mm).1).2.1
      · exact (triangle xy yz zx).free.2 i mm
    exact ⟨x,z,old.reroot free,fun eq => fresh ((Prod.mk.inj eq).2 ▸ g.ends.2.1)⟩

lemma Disk.combine (d : D.Disk) (e : D.Free b a) (g : L.Grows a b) (h : D.Meet L a b) :
    (D ⊔ L).Disk := by
  obtain ⟨_,_,t,n⟩ := (d.reroot e).other
  exact (t.graft e n g h).disk

lemma Disk.unique (d : D.Disk) (f : (x,y,i) ∈ D.T) (t : (x,y,j) ∈ D.T) : i = j := by
  obtain ⟨_,_,g⟩ := d
  induction g generalizing x y i j with
  | edge => simp at f
  | @ear D _ _ a b c g e _ fresh ih =>
    have old (u v w : I) (m : (u,v,w) ∈ D.T) : ∀ k, (u,v,k) ∉ (tri a b c).T := by
      obtain ⟨mu,mv,_⟩ := g.disk.verts (g.disk.edges m).1
      have uc : u ≠ c := fun eq => fresh (eq ▸ mu)
      have vc : v ≠ c := fun eq => fresh (eq ▸ mv)
      intro k hk
      simp [uc,vc] at hk
      obtain ⟨rfl,rfl,_⟩ := hk
      exact e.2 w m
    rcases mem_union.mp f with ff|ff <;> rcases mem_union.mp t with tt|tt
    · exact ih ff tt
    · exact (old _ _ _ ff _ tt).elim
    · exact (old _ _ _ tt _ ff).elim
    · have av := g.disk.verts e.1
      simp at ff tt
      grind

end GP.Poly
end

/-!
## Cutting at an arbitrary triangulation edge
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

structure Hinge (L R : Poly I) (a b : I) : Prop where
  l : L.Grows a b
  r : R.Grows b a
  meet : L.Meet R a b

lemma Hinge.symm (s : Hinge L R a b) : Hinge R L b a :=
  ⟨s.r,s.l,s.meet.symm⟩

lemma Hinge.total (s : Hinge L R a b) : (L ⊔ R).Disk :=
  s.l.disk.combine s.l.free s.r (fun i u v => (s.meet i u v).symm)

lemma Hinge.adjoin (s : Hinge L R a b)
    (f : L.Free x y) (ne : (x,y) ≠ (a,b)) (fresh : z ∉ (L ⊔ R).V) :
    Hinge (L ⊔ tri x y z) R a b := by
  rw [sup_V,mem_union,not_or] at fresh
  refine ⟨s.l.ear f ne fresh.1,s.r,?_⟩
  intro i mi mj
  rw [ear_V s.l.disk f.1,mem_insert] at mi
  rcases mi with rfl | old
  · exact (fresh.2 mj).elim
  · exact s.meet i old mj

lemma Hinge.side (s : Hinge L R a b) (f : (L ⊔ R).Free x y) :
    (L.Free x y ∧ (x,y) ≠ (a,b)) ∨ (R.Free x y ∧ (x,y) ≠ (b,a)) := by
  by_cases same : (x,y) = (a,b)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact Or.inr ⟨⟨Sym2.eq_swap ▸ s.r.free.1,fun i m => f.2 i (mem_union_right _ m)⟩,
      free_flip s.r.ends.2.2⟩
  by_cases rev : (x,y) = (b,a)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj rev
    exact Or.inl ⟨⟨Sym2.eq_swap ▸ s.l.free.1,fun i m => f.2 i (mem_union_left _ m)⟩,same⟩
  exact f.both.imp (fun h => ⟨h,same⟩) (fun h => ⟨h,rev⟩)

lemma Hinge.trivial (g : D.Grows a b) : Hinge D (rod b a) a b := by
  refine ⟨g,Grows.edge g.ends.2.2.symm,?_⟩
  intro i _ m
  simpa using (show i = b ∨ i = a from by simpa using m).symm

def Cut (D : Poly I) (a b : I) :=
  ∃ L R, Hinge L R a b ∧ D = L ⊔ R

lemma Cut.symm (c : D.Cut a b) : D.Cut b a := by
  obtain ⟨L,R,h,rfl⟩ := c
  exact ⟨R,L,h.symm,sup_comm _ _⟩

lemma Grows.cut (g : D.Grows a b) : D.Cut a b :=
  ⟨_,_,Hinge.trivial g,by rw [rod_comm,sup_eq_left.mpr (g.disk.rod_le g.free.1)]⟩

theorem Disk.cut (d : D.Disk) (e : s(a,b) ∈ D.E) : D.Cut a b := by
  obtain ⟨_,_,g⟩ := d
  induction g with
  | edge ne =>
    simp only [rod_E,mem_singleton,Sym2.eq_iff] at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (Grows.edge ne).cut
    · exact (Grows.edge ne).cut.symm
  | @ear D u v x y z g f n fresh ih =>
    by_cases old : s(a,b) ∈ D.E
    · obtain ⟨L,R,s,rfl⟩ := ih old
      rcases s.side f with ⟨l,ne⟩|⟨r,ne⟩
      · exact ⟨_,_,s.adjoin l ne fresh,by ac_rfl⟩
      · exact ⟨_,_,(s.symm.adjoin r ne (by rw [sup_comm]; exact fresh)).symm,by ac_rfl⟩
    have d' := (g.ear f n fresh).disk
    have mv := g.disk.verts f.1
    have yz : (D ⊔ tri x y z).Free z y := by
      refine ⟨by simp,fun i h => ?_⟩
      rcases mem_union.mp h with m|m
      · exact fresh (g.disk.verts (g.disk.edges m).1).1
      simp at m
      grind
    have zx : (D ⊔ tri x y z).Free x z := by
      refine ⟨by simp,fun i h => ?_⟩
      rcases mem_union.mp h with m|m
      · exact fresh (g.disk.verts (g.disk.edges m).1).2.1
      simp at m
      grind
    rw [ear_E f.1,mem_insert,mem_insert,Sym2.eq_iff,Sym2.eq_iff] at e
    rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|h
    · exact (d'.reroot yz).cut.symm
    · exact (d'.reroot yz).cut
    · exact (d'.reroot zx).cut.symm
    · exact (d'.reroot zx).cut
    · exact (old h).elim

end GP.Poly
end

/-!
## Recursive description and exposure of an arbitrary triangle
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

def glue (L R : Poly I) (x y z : I) := L ⊔ R ⊔ tri x y z

structure Fork (L R : Poly I) (x y z : I) : Prop where
  l : L.Grows x y
  r : R.Grows y z
  meet : ∀ i, i ∈ L.V → i ∈ R.V → i = y

lemma Fork.info (s : Fork L R x y z) :
    x ∈ L.V ∧ y ∈ L.V ∧ y ∈ R.V ∧ z ∈ R.V ∧ x ≠ y ∧ y ≠ z ∧ z ≠ x ∧ x ∉ R.V ∧ z ∉ L.V := by
  obtain ⟨a,b,n⟩ := s.l.ends
  obtain ⟨c,d,m⟩ := s.r.ends
  have xr : x ∉ R.V := fun h => n (s.meet _ a h)
  have zl : z ∉ L.V := fun h => m (s.meet _ h d).symm
  exact ⟨a,b,c,d,n,m,fun h => xr (h ▸ d),xr,zl⟩

lemma Fork.verts (s : Fork L R x y z) : (glue L R x y z).V = L.V ∪ R.V := by
  have t := s.info
  ext i
  simp [glue]
  grind

lemma Fork.edges (s : Fork L R x y z) :
    (glue L R x y z).E = insert s(x,z) (L.E ∪ R.E) := by
  have a := s.l.free.1
  have b := s.r.free.1
  ext e
  simp only [glue,sup_E,tri_E,mem_union,mem_insert,mem_singleton,
    Sym2.eq_swap (a := z) (b := x)]
  grind

theorem Fork.build (s : Fork L R x y z) : (glue L R x y z).Grows x z := by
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
  have gl := t.graft fl (by simp [xy.symm]) s.l pl
  have e : (tri x y z ⊔ L).Free z y := by
    refine ⟨mem_union_left _ fr.1,?_⟩
    intro i m
    rcases mem_union.mp m with h|h
    · exact fr.2 _ h
    · exact zl (s.l.disk.verts (s.l.disk.edges h).1).1
  have pr : (tri x y z ⊔ L).Meet R y z := by
    intro i m n
    simp at m
    have q := s.meet i
    grind
  have gg := gl.graft e (by simp [zx]) s.r pr
  rwa [show glue L R x y z = tri x y z ⊔ L ⊔ R by unfold glue; ac_rfl]

lemma Fork.first (s : Fork L R x y z)
    (f : (glue L R x y z).Free a b) (ne : (a,b) ≠ (x,z)) :
    (L.Free a b ∧ (a,b) ≠ (x,y)) ∨ (R.Free a b ∧ (a,b) ≠ (y,z)) := by
  have e := f.1
  rw [s.edges,mem_insert,Sym2.eq_iff] at e
  rcases e with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|old
  · exact (ne rfl).elim
  · exact (f.2 y (by simp [glue])).elim
  have h : (L ⊔ R).Free a b := ⟨old,fun _ m => f.2 _ (mem_union_left _ m)⟩
  rcases h.both with l|r
  · left
    refine ⟨l,fun eq => ?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact f.2 z (by simp [glue])
  · right
    refine ⟨r,fun eq => ?_⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact f.2 x (by simp [glue])

lemma Fork.trivial (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    Fork (rod x y) (rod y z) x y z := by
  refine ⟨Grows.edge xy,Grows.edge yz,?_⟩
  intro i a b
  simp at a b
  grind

lemma simple_glue (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    glue (rod x y) (rod y z) x y z = tri x y z := by
  have d := (triangle xy yz zx).disk
  exact sup_eq_right.mpr (sup_le (d.rod_le (by simp)) (d.rod_le (by simp)))

theorem Grows.fork (d : D.Grows x z) :
    D = rod x z ∨ ∃ L R y, Fork L R x y z ∧ D = glue L R x y z := by
  induction d with
  | edge => exact Or.inl rfl
  | @ear D x z a b c g f n fresh ih =>
    right
    rcases ih with rfl|⟨L,R,y,s,rfl⟩
    · have e := f.1
      simp only [rod_E,mem_singleton,Sym2.eq_iff] at e
      rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (n rfl).elim
      have ac : a ≠ c := fun h => fresh (h ▸ g.ends.2.1)
      have cb : c ≠ b := fun h => fresh (h.symm ▸ g.ends.1)
      have ab := g.ends.2.2.symm
      refine ⟨_,_,c,Fork.trivial cb.symm ac.symm ab,?_⟩
      rw [simple_glue cb.symm ac.symm ab,tri_cycle a]
      exact sup_eq_right.mpr ((triangle cb.symm ac.symm ab).disk.rod_le (by simp))
    · rw [s.verts,mem_union,not_or] at fresh
      rcases s.first f n with ⟨l,m⟩|⟨r,m⟩
      · refine ⟨_,R,y,⟨s.l.ear l m fresh.1,s.r,?_⟩,by unfold glue; ac_rfl⟩
        intro i mi ni
        rw [ear_V s.l.disk l.1,mem_insert] at mi
        exact mi.elim (fun h => (fresh.2 (h ▸ ni)).elim) (fun h => s.meet _ h ni)
      · refine ⟨L,_,y,⟨s.l,s.r.ear r m fresh.2,?_⟩,by unfold glue; ac_rfl⟩
        intro i mi ni
        rw [ear_V s.r.disk r.1,mem_insert] at ni
        exact ni.elim (fun h => (fresh.1 (h ▸ mi)).elim) (fun h => s.meet _ mi h)

lemma Fork.lt (s : Fork L R x y z) :
    L.V.card < (glue L R x y z).V.card ∧ R.V.card < (glue L R x y z).V.card := by
  rw [s.verts]
  obtain ⟨a,_,_,b,_,_,_,r,l⟩ := s.info
  exact ⟨card_lt_card ⟨subset_union_left,fun h => l (h (mem_union_right _ b))⟩,
    card_lt_card ⟨subset_union_right,fun h => r (h (mem_union_left _ a))⟩⟩

lemma Grows.root (g : D.Grows a c) (m : (a,b,c) ∈ D.T) :
    ∃ L R, Fork L R a b c ∧ D = glue L R a b c := by
  rcases g.fork with rfl|⟨L,R,y,s,rfl⟩
  · simp at m
  have yx := g.disk.unique (g.disk.edges (g.disk.edges m).2.2.2).2.2.2
    (show (c,a,y) ∈ (glue L R a y c).T by simp [glue])
  subst y
  exact ⟨_,_,s,rfl⟩

lemma Grows.both (g : D.Grows a b) (f : D.Free b a) : D = rod a b := by
  rcases g.fork with e|⟨L,R,c,_,rfl⟩
  · exact e
  exact (f.2 c (by simp [glue])).elim

lemma Disk.expose (d : D.Disk) (m : (a,b,c) ∈ D.T) :
    ∃ L R H, Fork L R a b c ∧ Hinge (glue L R a b c) H a c ∧
      D = glue L R a b c ⊔ H := by
  have rot := (d.edges (d.edges m).2.2.2).2.2.2
  obtain ⟨U,H,s,rfl⟩ := d.cut (a := a) (b := c) (by rw [Sym2.eq_swap]; exact (d.edges rot).1)
  rcases mem_union.mp rot with l|r
  · have t := (s.l.disk.edges l).2.2.2
    obtain ⟨L,R,q,rfl⟩ := s.l.root t
    exact ⟨_,_,_,q,s,rfl⟩
  · exact (s.r.free.2 b r).elim

end GP.Poly
end

/-!
## The two diagonals of a four-sided patch
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

variable {A B C F : Poly I} {d : I}

structure Quad (A B C F : Poly I) (a b c d : I) : Prop where
  l : Fork A B a b c
  r : Fork C F c d a
  center : Hinge (glue A B a b c) (glue C F c d a) a c

def square (A B C F : Poly I) (a b c d : I) :=
  glue A B a b c ⊔ glue C F c d a

lemma Quad.disk (q : Quad A B C F a b c d) : (square A B C F a b c d).Disk :=
  q.center.total

lemma Quad.apart (q : Quad A B C F a b c d) (i : I) :
    (i ∈ A.V ∨ i ∈ B.V) → (i ∈ C.V ∨ i ∈ F.V) → i = a ∨ i = c := by
  have h := q.center.meet i
  rwa [q.l.verts,q.r.verts,mem_union,mem_union] at h

theorem Quad.rotate (q : Quad A B C F a b c d) : Quad B C F A b c d a := by
  have l := q.l.info
  have r := q.r.info
  have s : Fork B C b c d := by
    refine ⟨q.l.r,q.r.l,?_⟩
    intro i u v
    have h := q.apart i (.inr u) (.inl v)
    grind
  have t : Fork F A d a b := by
    refine ⟨q.r.r,q.l.l,?_⟩
    intro i u v
    have h := q.apart i (.inl v) (.inr u)
    grind
  refine ⟨s,t,s.build,t.build,?_⟩
  intro i u v
  rw [s.verts,mem_union] at u
  rw [t.verts,mem_union] at v
  have ll := q.l.meet i
  have rr := q.r.meet i
  have m := q.apart i
  grind

lemma Quad.refl (q : Quad A B C F a b c d) : Quad C F A B c d a b :=
  q.rotate.rotate

lemma Quad.same_vertices (q : Quad A B C F a b c d) :
    (square A B C F a b c d).V = (square B C F A b c d a).V := by
  rw [square,square,sup_V,sup_V,q.l.verts,q.r.verts,q.rotate.l.verts,q.rotate.r.verts]
  ac_rfl

lemma Quad.edges (q : Quad A B C F a b c d) :
    (square A B C F a b c d).E = insert s(a,c) (A.E ∪ B.E ∪ C.E ∪ F.E) := by
  rw [square,sup_E,q.l.edges,q.r.edges,Sym2.eq_swap (a := c) (b := a)]
  ext i
  simp only [mem_union,mem_insert]
  tauto

lemma Quad.left_miss (q : Quad A B C F a b c d) :
    s(a,c) ∉ A.E ∪ B.E := by
  obtain ⟨_,_,_,_,_,_,_,l,r⟩ := q.l.info
  intro h
  rcases mem_union.mp h with m|m
  · exact r (q.l.l.disk.verts m).2.1
  · exact l (q.l.r.disk.verts m).1

lemma Quad.diagonal (q : Quad A B C F a b c d) :
    s(a,c) ∉ A.E ∪ B.E ∪ C.E ∪ F.E := by
  rw [union_assoc (A.E ∪ B.E)]
  have h := q.refl.left_miss
  rw [Sym2.eq_swap] at h
  exact fun m => (mem_union.mp m).elim q.left_miss h

theorem Disk.patch (ds : D.Disk) (m : (a,b,c) ∈ D.T) (n : (c,d,a) ∈ D.T) :
    ∃ A B C F, Quad A B C F a b c d ∧ D = square A B C F a b c d := by
  obtain ⟨A,B,H,f,s,rfl⟩ := ds.expose m
  have rot := (ds.edges (ds.edges n).2.2.2).2.2.2
  rcases mem_union.mp rot with l|r
  · exact (s.l.free.2 d l).elim
  have h := (s.r.disk.edges r).2.2.2
  obtain ⟨C,F,g,rfl⟩ := s.r.root h
  exact ⟨A,B,C,F,⟨f,g,s⟩,rfl⟩

end GP.Poly
end

/-!
## Positive and weak developments of a combinatorial disk
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

variable {p q : I → Plane} {A B C F : Poly I} {d : I}

def Weak (D : Poly I) (p : I → Plane) :=
  ∀ ⦃x y z⦄, (x,y,z) ∈ D.T → 0 ≤ area2 (p x) (p y) (p z)

def Positive (D : Poly I) (p : I → Plane) :=
  ∀ ⦃x y z⦄, (x,y,z) ∈ D.T → 0 < area2 (p x) (p y) (p z)

def Separate (D : Poly I) (p : I → Plane) :=
  ∀ ⦃x y⦄, s(x,y) ∈ D.E → p x ≠ p y

lemma Positive.weak (g : D.Positive p) : D.Weak p := fun _ _ _ h => (g h).le

lemma Weak.sub (h : D.Weak p) (s : L ≤ D) : L.Weak p := fun _ _ _ m => h (s.2.2 m)

lemma Positive.sub (h : D.Positive p) (s : L ≤ D) : L.Positive p := fun _ _ _ m => h (s.2.2 m)

theorem weak_sup : (D ⊔ L).Weak p ↔ D.Weak p ∧ L.Weak p := by
  refine ⟨fun h => ⟨h.sub le_sup_left,h.sub le_sup_right⟩,?_⟩
  rintro ⟨h,g⟩ x y z m
  exact (mem_union.mp m).elim (fun a => h a) (fun a => g a)

theorem positive_sup : (D ⊔ L).Positive p ↔ D.Positive p ∧ L.Positive p := by
  refine ⟨fun h => ⟨h.sub le_sup_left,h.sub le_sup_right⟩,?_⟩
  rintro ⟨h,g⟩ x y z m
  exact (mem_union.mp m).elim (fun a => h a) (fun a => g a)

lemma tri_values (p : I → Plane) (m : (i,j,k) ∈ (tri x y z).T) :
    area2 (p i) (p j) (p k) = area2 (p x) (p y) (p z) := by
  simp at m
  rcases m with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rfl
  · exact (area_cycle _ _ _).symm
  · exact area_cycle _ _ _

theorem weak_tri : (tri x y z).Weak p ↔ 0 ≤ area2 (p x) (p y) (p z) :=
  ⟨fun h => h (by simp),fun h _ _ _ m => (tri_values p m).symm ▸ h⟩

theorem positive_tri : (tri x y z).Positive p ↔ 0 < area2 (p x) (p y) (p z) :=
  ⟨fun h => h (by simp),fun h _ _ _ m => (tri_values p m).symm ▸ h⟩

theorem area_cont (i j k : I) : Continuous (fun p : I → Plane => area2 (p i) (p j) (p k)) := by
  simp only [area2,det,PiLp.sub_apply]
  fun_prop

theorem weak_closed (D : Poly I) : IsClosed {p | D.Weak p} := by
  simp only [Weak,Set.ofPred_forall]
  exact isClosed_iInter (fun i => isClosed_iInter (fun j =>
    isClosed_iInter (fun k => isClosed_iInter (fun _ =>
      isClosed_le continuous_const (area_cont i j k)))))

lemma weak_square : (square A B C F a b c d).Weak p ↔
    ((A.Weak p ∧ B.Weak p) ∧ 0 ≤ area2 (p a) (p b) (p c)) ∧
    ((C.Weak p ∧ F.Weak p) ∧ 0 ≤ area2 (p c) (p d) (p a)) := by
  simp only [square,glue,weak_sup,weak_tri]

lemma turn_weak (w : (square A B C F a b c d).Weak p)
    (l : 0 ≤ area2 (p a) (p b) (p d)) (r : 0 ≤ area2 (p b) (p c) (p d)) :
    (square B C F A b c d a).Weak p := by
  obtain ⟨⟨⟨h,g⟩,_⟩,⟨⟨i,j⟩,_⟩⟩ := weak_square.mp w
  rw [weak_square,area_cycle (p d)]
  exact ⟨⟨⟨g,i⟩,r⟩,⟨⟨j,h⟩,l⟩⟩

end GP.Poly
end

/-!
## Signed sides and barycentric coordinates in the development plane
-/

noncomputable section
namespace GP
open Family

lemma area_reverse (a b c : Plane) : area2 b a c = -area2 a b c :=
  (area_cycle _ _ _).trans (area_swap _ _ _)

@[simp] lemma area13 (a b : Plane) : area2 a b a = 0 := by simp [area2,det]
@[simp] lemma area23 (a b : Plane) : area2 a b b = 0 := by simp [area2,det]; ring

lemma area_parts (a b c u : Plane) :
    area2 b c u + area2 c a u + area2 a b u = area2 a b c := by
  simp only [area2,det,PiLp.sub_apply]
  ring

lemma area_resolve (a b c u : Plane) :
    area2 b c u • a + area2 c a u • b + area2 a b u • c = area2 a b c • u := by
  ext i
  fin_cases i <;> simp [area2,det] <;> ring

lemma area_mix (a b c u : Plane) (t : ℝ) :
    area2 a b (mix c u t) = (1-t)*area2 a b c + t*area2 a b u := by
  simp only [area2,det,PiLp.sub_apply,mix,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

variable {a b c d x y z : Plane} {u v w : ℝ}

lemma area_affine (a b x y z : Plane) (m : u+v+w=1) :
    area2 a b (u • x + v • y + w • z) =
      u*area2 a b x + v*area2 a b y + w*area2 a b z := by
  simp only [area2,det,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination (a 0*b 1 - a 1*b 0) * -m

lemma Tri.side_test (t : Tri x y z c) (a b : Plane)
    (l : 0 ≤ area2 a b x) (r : 0 ≤ area2 a b y) (s : 0 ≤ area2 a b z) :
    0 ≤ area2 a b c := by
  obtain ⟨u,v,w,hu,hv,hw,m,rfl⟩ := t
  rw [area_affine _ _ _ _ _ m]
  exact add_nonneg (add_nonneg (mul_nonneg hu l) (mul_nonneg hv r)) (mul_nonneg hw s)

theorem tri_iff (h : 0 < area2 a b c) :
    Tri a b c x ↔ 0 ≤ area2 a b x ∧ 0 ≤ area2 b c x ∧ 0 ≤ area2 c a x := by
  constructor
  · intro t
    refine ⟨t.side_test _ _ (by simp) (by simp) h.le,?_,?_⟩
    · exact t.side_test _ _ (by rw [← area_cycle a b c]; exact h.le) (by simp) (by simp)
    · exact t.side_test _ _ (by simp) (by rw [area_cycle c a b]; exact h.le) (by simp)
  · rintro ⟨l,m,n⟩
    let g := (area2 a b c)⁻¹
    have pos : 0 ≤ g := inv_nonneg.mpr h.le
    refine ⟨g*area2 b c x,g*area2 c a x,g*area2 a b x,mul_nonneg pos m,mul_nonneg pos n,
      mul_nonneg pos l,?_,?_⟩
    · rw [← mul_add,← mul_add,area_parts]
      exact inv_mul_cancel₀ h.ne'
    · simp only [mul_smul,← smul_add,area_resolve]
      exact (inv_smul_smul₀ h.ne' x).symm

lemma bary (h : u+v+w=1) (eq : x = u • a + v • b + w • c) :
    area2 b c x = u*area2 a b c ∧ area2 c a x = v*area2 a b c ∧
    area2 a b x = w*area2 a b c := by
  rw [eq,area_affine _ _ _ _ _ h,area_affine _ _ _ _ _ h,area_affine _ _ _ _ _ h,
    ← area_cycle a b c,area_cycle c a b]
  simp

lemma Tri.on_side (g : 0 < area2 a b c) (h : Tri a b c x) (z : area2 a b x = 0) :
    ∃ t : Interval, x = mix a b t.val := by
  obtain ⟨u,v,w,hu,hv,hw,m,eq⟩ := h
  have h0 := (bary m eq).2.2
  rw [z] at h0
  have zero := (mul_eq_zero.mp h0.symm).resolve_right g.ne'
  subst w
  refine ⟨⟨v,hv,by linarith⟩,?_⟩
  change x = mix a b v
  rw [mix_eq,eq,zero_smul,add_zero,show 1-v=u by linarith]

theorem between_sides (left : 0 ≤ area2 a b x) (right : 0 ≤ area2 b a y) :
    ∃ t : Interval, area2 a b (mix x y t.val) = 0 := by
  obtain ⟨t,h⟩ := Tri.balance left right
  rw [area_reverse a b y] at h
  exact ⟨t,by rw [area_mix]; linarith⟩

end GP
end

/-!
## A common barycentric coordinate space for subdisks and patches
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh

def cells (D : Poly I) : Finset (Finset I) :=
  D.V.image (fun i => {i}) ∪ D.E.image Sym2.toFinset ∪
    D.T.image (fun f => {f.1,f.2.1,f.2.2})

theorem cells_sup (D L : Poly I) : (D ⊔ L).cells = D.cells ∪ L.cells := by
  simp only [cells,sup_V,sup_E,sup_T,image_union]
  ac_rfl

theorem cells_sub (h : D ≤ L) : D.cells ⊆ L.cells :=
  union_subset_union (union_subset_union (image_mono _ h.1) (image_mono _ h.2.1)) (image_mono _ h.2.2)

lemma cellV (h : i ∈ D.V) : {i} ∈ D.cells :=
  mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨_,h,rfl⟩))

lemma cellE (h : s(i,j) ∈ D.E) : {i,j} ∈ D.cells :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,h,Sym2.toFinset_mk_eq⟩))

lemma cellT (h : (i,j,k) ∈ D.T) : {i,j,k} ∈ D.cells :=
  mem_union_right _ (mem_image.mpr ⟨_,h,rfl⟩)

theorem Disk.cell (g : D.Disk) {F : Finset I} (h : F ∈ D.cells) : F ⊆ D.V := by
  rcases mem_union.mp h with base|t
  · rcases mem_union.mp base with v|e
    · obtain ⟨_,m,rfl⟩ := mem_image.mp v
      exact singleton_subset_iff.mpr m
    obtain ⟨u,m,rfl⟩ := mem_image.mp e
    induction u using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨a,b,_⟩ := g.verts m
      rw [Sym2.toFinset_mk_eq]
      simp [insert_subset_iff,a,b]
  obtain ⟨⟨a,b,c⟩,m,rfl⟩ := mem_image.mp t
  exact (g.tri_le m).1

variable [Fintype I]
abbrev Wt (I : Type) := I → ℝ

def basis (i : I) : Wt I := fun j => if j = i then 1 else 0

def dev (p : I → Plane) (u : Wt I) := ∑ i, u i • p i

variable {u v w : Wt I} {F G : Finset I}

theorem simplex_sub (h : F ⊆ G) : simplex F ⊆ simplex G := by
  rintro t ⟨a,b,c⟩
  exact ⟨a,b,fun i ni => c i (fun m => ni (h m))⟩

theorem simplex_inter (a : u ∈ simplex F) (b : u ∈ simplex G) (H : Finset I)
    (sub : ∀ i, i ∈ F → i ∈ G → i ∈ H) : u ∈ simplex H := by
  refine ⟨a.1,a.2.1,?_⟩
  intro i ni
  by_cases h : i ∈ F
  · exact b.2.2 i (fun g => ni (sub i h g))
  · exact a.2.2 i h

@[simp] lemma basis_mem (i : I) (F : Finset I) :
    basis i ∈ simplex F ↔ i ∈ F := by
  constructor
  · intro h
    by_contra no
    simpa [basis] using h.2.2 i no
  · intro m
    refine ⟨?_,by simp [basis],?_⟩
    · intro j
      simp [basis]
      split <;> norm_num
    · intro j hj
      simp [basis,show j ≠ i from fun h => hj (h.symm ▸ m)]

@[simp] lemma dev_basis (p : I → Plane) (i : I) : dev p (basis i) = p i := by
  simp [dev,basis,ite_smul]

def Hop (D : Poly I) (u v : Wt I) :=
  ∃ F ∈ D.cells, u ∈ simplex F ∧ v ∈ simplex F

def At (D : Poly I) (u : Wt I) := D.Hop u u

lemma Hop.left (h : D.Hop u v) : D.At u := by
  obtain ⟨F,a,b,_⟩ := h
  exact ⟨F,a,b,b⟩

lemma Hop.right (h : D.Hop u v) : D.At v := by
  obtain ⟨F,a,_,c⟩ := h
  exact ⟨F,a,c,c⟩

lemma Hop.sub (h : D.Hop u v) (s : D ≤ L) : L.Hop u v := by
  obtain ⟨F,a,b,c⟩ := h
  exact ⟨F,cells_sub s a,b,c⟩

lemma At.sub (h : D.At u) (s : D ≤ L) : L.At u := Hop.sub h s

lemma Disk.support (g : D.Disk) (h : D.At u) : u ∈ simplex D.V := by
  obtain ⟨F,a,b,_⟩ := h
  exact simplex_sub (g.cell a) b

lemma hop_sup : (D ⊔ L).Hop u v ↔ D.Hop u v ∨ L.Hop u v := by
  constructor
  · rintro ⟨F,a,b,c⟩
    rw [cells_sup,mem_union] at a
    exact a.imp (fun h => ⟨F,h,b,c⟩) (fun h => ⟨F,h,b,c⟩)
  · exact Or.rec (fun h => h.sub le_sup_left) (fun h => h.sub le_sup_right)

lemma at_sup : (D ⊔ L).At u ↔ D.At u ∨ L.At u := hop_sup

lemma at_simplex (m : F ∈ D.cells) (h : u ∈ simplex F) : D.At u := ⟨F,m,h,h⟩

lemma at_basis (h : i ∈ D.V) : D.At (basis i) :=
  at_simplex (cellV h) (by simp)

lemma at_rod : (rod a b).At u ↔ u ∈ simplex {a,b} := by
  refine ⟨?_,at_simplex (cellE (by simp))⟩
  by_cases h : a = b
  · subst b
    rintro ⟨F,m,t,_⟩
    simp [cells,Sym2.toFinset_mk_eq] at m
    subst F
    simpa using t
  exact (Grows.edge h).disk.support

lemma at_tri (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x) :
    (tri x y z).At u ↔ u ∈ simplex {x,y,z} :=
  ⟨(triangle xy yz zx).disk.support,at_simplex (cellT (by simp))⟩

lemma hop_full (g : D.Disk) (cell : D.V ∈ D.cells) (hu : D.At u) (hv : D.At v) :
    D.Hop u v := ⟨_,cell,g.support hu,g.support hv⟩

def Conn (D : Poly I) := ∀ f : Wt I → ℝ,
  (∀ u v, D.Hop u v → f u = f v) → ∀ u, D.At u → ∀ v, D.At v → f u = f v

lemma Conn.full (g : D.Disk) (cell : D.V ∈ D.cells) : D.Conn :=
  fun _ h _ hu _ hv => h _ _ (hop_full g cell hu hv)

lemma Conn.sup (l : D.Conn) (r : L.Conn) (a : D.At w) (b : L.At w) : (D ⊔ L).Conn := by
  intro f h
  have all (z : Wt I) (hz : (D ⊔ L).At z) : f z = f w := by
    rcases at_sup.mp hz with u|u
    · exact l f (fun i j s => h i j (hop_sup.mpr (.inl s))) _ u _ a
    · exact r f (fun i j s => h i j (hop_sup.mpr (.inr s))) _ u _ b
  exact fun _ u _ v => (all _ u).trans (all _ v).symm

theorem Disk.conn (d : D.Disk) : D.Conn := by
  obtain ⟨_,_,g⟩ := d
  induction g with
  | @edge a b h => exact Conn.full (Grows.edge h).disk (cellE (by simp))
  | @ear D _ _ x y z g f _ fresh ih =>
    obtain ⟨a,b,xy⟩ := g.disk.verts f.1
    have yz : y ≠ z := fun h => fresh (h ▸ b)
    have zx : z ≠ x := fun h => fresh (h.symm ▸ a)
    exact ih.sup (Conn.full (triangle xy yz zx).disk (cellT (by simp)))
      (at_basis a) (at_basis (by simp))

end GP.Poly
end

/-!
## Intrinsic distance on any connected patch of the triangulation
-/

noncomputable section
namespace GP.Poly
open Finset
open scoped Classical

variable {I : Type} {D L R H : Poly I} {a b c u v x y z i j k : I}

open Mesh
variable [Fintype I] {p q : I → Plane} {u v w : Wt I}

abbrev X (D : Poly I) := {u : Wt I // D.At u}

instance (D : Poly I) : CompactSpace D.X := by
  apply (isCompact_iff_compactSpace (s := {u : Wt I | D.At u})).mp
  have h : {u : Wt I | D.At u} = ⋃ F : D.cells, simplex F.val := by
    ext u
    simp [At,Hop]
  rw [h]
  exact isCompact_iUnion (fun i => compact_simplex i.val)

def tiles (D : Poly I) : Sheet D.cells D.X where
  cell F := {x | x.val ∈ simplex F.val}
  cover u := by
    obtain ⟨F,h,l,_⟩ := u.property
    exact ⟨⟨F,h⟩,l⟩

lemma tiles_closed (D : Poly I) : D.tiles.Closed := fun F =>
  (compact_simplex F.val).isClosed.preimage continuous_subtype_val

lemma shared {x y : D.X} : D.tiles.shares x y ↔ D.Hop x.val y.val := by
  constructor
  · rintro ⟨⟨F,h⟩,u,v⟩
    exact ⟨F,h,u,v⟩
  · rintro ⟨F,h,u,v⟩
    exact ⟨⟨F,h⟩,u,v⟩

lemma Conn.connected (h : D.Conn) : D.tiles.Connected := by
  intro f localEq x y
  let g : Wt I → ℝ := fun u => if hu : D.At u then f ⟨u,hu⟩ else 0
  have l (u v) (m : D.Hop u v) : g u = g v := by
    simp only [g,m.left,m.right,↓reduceDIte]
    exact localEq _ _ (shared.mpr m)
  simpa only [g,x.property,y.property,↓reduceDIte] using h g l _ x.property _ y.property

def proj (D : Poly I) (p : I → Plane) (u : D.X) := dev p u.val

theorem cont_proj (D : Poly I) :
    Continuous (fun t : (I → Plane) × D.X => D.proj t.1 t.2) := by
  unfold proj dev
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
    ((continuous_apply i).comp continuous_fst)

theorem proj_cont (D : Poly I) (p : I → Plane) : Continuous (D.proj p) :=
  D.cont_proj.comp ((continuous_const (y := p)).prodMk continuous_id)

abbrev intrinsic (D : Poly I) (p : I → Plane) := D.tiles.d (D.proj p)

lemma Conn.laws (h : D.Conn) (p : I → Plane) : Laws (D.intrinsic p) :=
  h.connected.laws _

lemma Conn.cont (h : D.Conn) :
    Continuous (fun t : (I → Plane) × D.X × D.X => D.intrinsic t.1 t.2.1 t.2.2) :=
  Sheet.continuous_d D.tiles_closed h.connected D.cont_proj

def cost (D : Poly I) (p : I → Plane) (u v : Wt I) :=
  if hu : D.At u then if hv : D.At v then D.intrinsic p ⟨u,hu⟩ ⟨v,hv⟩ else 0 else 0

lemma cost_at (a : D.At u) (b : D.At v) (p : I → Plane) :
    D.cost p u v = D.intrinsic p ⟨u,a⟩ ⟨v,b⟩ := by simp [cost,a,b]

lemma cost_proj (D : Poly I) (p : I → Plane) (x y : D.X) :
    D.cost p x.val y.val = D.intrinsic p x y := cost_at x.property y.property p

lemma Conn.lower (h : D.Conn) (p : I → Plane) (a : D.At u) (b : D.At v) :
    euclid (dev p u) (dev p v) ≤ D.cost p u v := by
  rw [cost_at a b]
  exact h.connected.develop (D.proj p) ⟨u,a⟩ ⟨v,b⟩

lemma Conn.refl (h : D.Conn) (p : I → Plane) (a : D.At u) : D.cost p u u = 0 := by
  rw [cost_at a a,(h.laws p).refl]

lemma Conn.symm (h : D.Conn) (p : I → Plane) (a : D.At u) (b : D.At v) :
    D.cost p u v = D.cost p v u := by
  rw [cost_at a b,cost_at b a,(h.laws p).symm]

lemma Conn.tri (h : D.Conn) (p : I → Plane) (a : D.At u) (b : D.At v) (c : D.At w) :
    D.cost p u w ≤ D.cost p u v + D.cost p v w := by
  rw [cost_at a c,cost_at a b,cost_at b c]
  exact (h.laws p).tri _ _ _

lemma Conn.hop (h : D.Conn) (p : I → Plane) (s : D.Hop u v) :
    D.cost p u v = euclid (dev p u) (dev p v) := by
  rw [cost_at s.left s.right]
  exact h.connected.same_cell _ (shared.mpr s)

lemma Conn.maximal (h : D.Conn) {d : Wt I → Wt I → ℝ}
    (l : ∀ u, D.At u → d u u ≤ 0)
    (s : ∀ u v w, D.At u → D.At v → D.At w → d u w ≤ d u v + d v w)
    (localEq : ∀ u v, D.Hop u v → d u v ≤ euclid (dev p u) (dev p v))
    (a : D.At u) (b : D.At v) : d u v ≤ D.cost p u v := by
  rw [cost_at a b]
  apply h.connected.lower
  intro n c r
  generalize hx : (⟨u,a⟩ : D.X) = x at r
  generalize hy : (⟨v,b⟩ : D.X) = y at r
  change d (⟨u,a⟩ : D.X).val (⟨v,b⟩ : D.X).val ≤ c
  rw [hx,hy]
  clear hx hy
  induction r with
  | nil => exact l _ x.property
  | @step z w _ _ _ m ih =>
    exact (s _ _ _ x.property z.property w.property).trans
      (add_le_add ih (localEq _ _ (shared.mp m)))

lemma Conn.include_cost (h : D.Conn) (hl : L.Conn) (sub : D ≤ L)
    (p : I → Plane) (a : D.At u) (b : D.At v) :
    L.cost p u v ≤ D.cost p u v :=
  h.maximal (fun _ t => (hl.refl p (t.sub sub)).le)
    (fun _ _ _ r s t => hl.tri _ (r.sub sub) (s.sub sub) (t.sub sub))
    (fun _ _ m => (hl.hop p (m.sub sub)).le) a b

abbrev mark (D : Poly I) (i : D.V) : D.X := ⟨basis i.val,at_basis i.property⟩
abbrev obj (D : Poly I) (p : I → Plane) := instanceOf D.mark (D.intrinsic p)

@[simp] lemma proj_mark (D : Poly I) (p : I → Plane) (i : D.V) : D.proj p (D.mark i) = p i :=
  dev_basis _ _

lemma Conn.side (h : D.Conn) (p : I → Plane) {i j : D.V} (e : s(i.val,j.val) ∈ D.E) :
    (D.obj p).dist i j = euclid (p i) (p j) := by
  have q := h.connected.same_cell (D.proj p) (x := D.mark i) (y := D.mark j)
    (shared.mpr ⟨_,cellE e,(basis_mem _ _).mpr (by simp),(basis_mem _ _).mpr (by simp)⟩)
  rw [proj_mark,proj_mark] at q
  exact q

end GP.Poly
end
