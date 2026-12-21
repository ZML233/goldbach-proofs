import Conjectures.CaccettaHaggkvist.TargetAlphaThreeFourFreeCore.Horizon
-- SPDX-License-Identifier: Apache-2.0

/-!
Choose a minimum positive two-ball with interior D and boundary S.
No vertex of S is reached from all three members of an independent
triple in D in at most two steps, since an exit would extend that triple.

The second half of the proof compares degrees on the set F of vertices
that send or receive as a pair in such a triple. Every sender has positive
outdegree minus indegree on F. For every vertex without that property
we exhibit enough predecessors of large outdegree.
-/

namespace ShortCore
open Finset OddTower
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {A : V → V → Prop} {r : ℕ}
variable {a b c d x y z : V} {M S T U X D : Finset V} {f : Index → V}

def nextIn (A : V → V → Prop) (D : Finset V) (x : V) := D.filter (A x)
def prevIn (A : V → V → Prop) (D : Finset V) (x : V) := D.filter (fun u => A u x)
def near2 (A : V → V → Prop) (x y : V) : Prop := A x y ∨ ∃ u, A x u ∧ A u y

section
omit [Fintype V]
lemma memNext : y ∈ nextIn A D x ↔ y ∈ D ∧ A x y := mem_filter
lemma memPrev : y ∈ prevIn A D x ↔ y ∈ D ∧ A y x := mem_filter

lemma balance (A : V → V → Prop) (ne : D.Nonempty) :
    ∃ x ∈ D, (nextIn A D x).card ≤ (prevIn A D x).card := by
  by_contra! h
  have le := sum_lt_sum_of_nonempty ne h
  simp only [nextIn,prevIn,card_filter] at le
  rw [sum_comm] at le
  exact Nat.lt_irrefl _ le

lemma No4.noBack (h : No4 A) (e : near2 A x y) : ¬near2 A y x := by
  rintro (yx|⟨u,yu,ux⟩) <;> rcases e with xy|⟨v,xv,vy⟩
  · exact h.two xy yx
  · exact h.three xv vy yx
  · exact h.three xy yu ux
  · exact h.four xv vy yu ux

lemma No4.ball (h : No4 A) (ne : D.Nonempty) :
    ∃ x ∈ D, 2*(nextIn (near2 A) D x).card < D.card := by
  obtain ⟨x,hx,le⟩ := balance (near2 A) ne
  have dis : Disjoint (nextIn (near2 A) D x) (prevIn (near2 A) D x) :=
    disjoint_left.mpr fun _ a b => h.noBack (memNext.mp a).2 (memPrev.mp b).2
  have sub : nextIn (near2 A) D x ∪ prevIn (near2 A) D x ⊆ D.erase x := by
    intro y hy
    rcases mem_union.mp hy with t|t
    · obtain ⟨yd,xy⟩ := memNext.mp t
      exact mem_erase.mpr ⟨by rintro rfl; exact h.noBack xy xy,yd⟩
    obtain ⟨yd,yx⟩ := memPrev.mp t
    exact mem_erase.mpr ⟨by rintro rfl; exact h.noBack yx yx,yd⟩
  have k := card_le_card sub
  rw [card_union_of_disjoint dis, card_erase_of_mem hx] at k
  have := card_pos.mpr ne
  exact ⟨x,hx,by omega⟩

end

structure Inner (A : V → V → Prop) [Fintype V] (r : ℕ) (D S : Finset V) : Prop
    extends Core A r where
  dis : Disjoint D S
  thin : S.card < r
  room : D.card + S.card < 2*r
  send : ∀ {x}, x ∈ D → out A x ⊆ D ∪ S
  exit : ∀ {x}, x ∈ S → ∃ t ∉ D ∪ S, A x t
  step : ∀ {x}, x ∈ D → ∃ y ∈ S, A x y
  triple : ¬ Solid A D

lemma Core.inner [Nonempty V] (g : Core A r) :
    ∃ D S, Inner A r D S := by
  obtain ⟨v,_,mi⟩ := univ.exists_min_image (fun x => (nextIn (near2 A) univ x).card)
    (univ_nonempty (α := V))
  let B := nextIn (near2 A) univ v
  let D := interior A B
  let S := B \ D
  have db : D ⊆ B := filter_subset _ _
  have eq : D ∪ S = B := union_sdiff_of_subset db
  have dis : Disjoint D S := disjoint_left.mpr fun _ hd hs => (mem_sdiff.mp hs).2 hd
  have room : D.card + S.card < 2*r := by
    rw [← card_union_of_disjoint dis,eq]
    obtain ⟨x,hx,b⟩ := g.no.ball (univ_nonempty (α := V))
    have d : B.card ≤ (nextIn (near2 A) univ x).card := mi _ hx
    rw [card_univ] at b
    have := g.small
    omega
  have ds : ∀ {x}, x ∈ D → out A x ⊆ D ∪ S := by
    rw [eq]
    exact fun {_} h => (mem_filter.mp h).2
  have big : r ≤ D.card := by
    refine (g.deg v).trans (card_le_card ?_)
    intro x hx
    have e := memO.mp hx
    refine mem_filter.mpr ⟨memNext.mpr ⟨mem_univ _,Or.inl e⟩,?_⟩
    intro y hy
    exact memNext.mpr ⟨mem_univ _,Or.inr ⟨x,e,memO.mp hy⟩⟩
  have go : ∀ {x}, x ∈ S → ∃ t ∉ D ∪ S, A x t := by
    rw [eq]
    intro x hx
    obtain ⟨xb,no⟩ := mem_sdiff.mp hx
    have fail : ¬ out A x ⊆ B := fun sub => no (mem_filter.mpr ⟨xb,sub⟩)
    obtain ⟨t,ht,tb⟩ := not_subset.mp fail
    exact ⟨t,tb,memO.mp ht⟩
  have three : ¬ Solid A D := by
    intro so
    have := g.pos
    have le := g.expands (M := D ∪ S) subset_union_left (by omega) (fun {_} h => ds h) so
      (by rw [card_union_of_disjoint dis]; omega)
    rw [card_union_of_disjoint dis] at le
    omega
  refine ⟨D,S,g,dis,by omega,room,ds,go,?_,three⟩
  intro x hx
  by_contra! no
  have sub : nextIn (near2 A) univ x ⊆ B.erase x := by
    intro y hy
    have e := (memNext.mp hy).2
    refine mem_erase.mpr ⟨by rintro rfl; exact g.no.noBack e e,?_⟩
    rcases e with xy|⟨w,xw,wy⟩
    · exact (mem_filter.mp hx).2 (memO.mpr xy)
    have wd := (mem_union.mp (ds hx (memO.mpr xw))).resolve_right (fun h => no _ h xw)
    exact (mem_filter.mp wd).2 (memO.mpr wy)
  have lt : B.card ≤ (B.erase x).card := (mi x (mem_univ _)).trans (card_le_card sub)
  exact (card_erase_lt_of_mem (db hx)).not_ge lt

section
omit [Fintype V]

structure Far (A : V → V → Prop) (x y : V) : Prop where
  ne : x ≠ y
  left : ¬ A x y
  right : ¬ A y x

lemma Far.symm (e : Far A x y) : Far A y x := ⟨e.ne.symm,e.right,e.left⟩

structure Trio (A : V → V → Prop) (D : Finset V) (x y z : V) : Prop where
  fst : x ∈ D
  snd : y ∈ D
  thd : z ∈ D
  xy : Far A x y
  xz : Far A x z
  yz : Far A y z

lemma Trio.turn (t : Trio A D x y z) : Trio A D y z x :=
  ⟨t.snd,t.thd,t.fst,t.yz,t.xy.symm,t.xz.symm⟩

lemma Trio.swap (t : Trio A D x y z) : Trio A D y x z :=
  ⟨t.snd,t.fst,t.thd,t.xy.symm,t.yz,t.xz⟩

lemma Trio.ind (t : Trio A D x y z) : Ind A {x,y,z} := by
  intro u hu v hv ne
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | exact t.xy.left | exact t.xy.right | exact t.xz.left
          | exact t.xz.right | exact t.yz.left | exact t.yz.right

lemma Trio.card (t : Trio A D x y z) : ({x,y,z} : Finset V).card = 3 :=
  card_eq_three.mpr ⟨x,y,z,t.xy.ne,t.xz.ne,t.yz.ne,rfl⟩

lemma hasTrio (n : ¬ Solid A D) : ∃ x y z, Trio A D x y z := by
  unfold Solid at n
  push Not at n
  obtain ⟨s,sub,i,k⟩ := n
  obtain ⟨x,hx,y,hy,z,hz,e,f,l⟩ := two_lt_card.mp k
  exact ⟨x,y,z,sub hx,sub hy,sub hz,
    ⟨e,i _ hx _ hy e,i _ hy _ hx e.symm⟩,⟨f,i _ hx _ hz f,i _ hz _ hx f.symm⟩,
    ⟨l,i _ hy _ hz l,i _ hz _ hy l.symm⟩⟩

def choices (A : V → V → Prop) (D : Finset V) (x y : V) :=
  D.filter (fun z => Far A x z ∧ Far A y z)

lemma Trio.member (t : Trio A D x y z) : z ∈ choices A D x y :=
  mem_filter.mpr ⟨t.thd,t.xz,t.yz⟩

lemma Trio.change (t : Trio A D x y z) (ha : a ∈ choices A D x y) : Trio A D x y a :=
  ⟨t.fst,t.snd,(mem_filter.mp ha).1,t.xy,(mem_filter.mp ha).2.1,(mem_filter.mp ha).2.2⟩

end

lemma Core.choiceClique (g : Core A r) (e : Far A x y) (D : Finset V) :
    Clique A (choices A D x y) := by
  have sep : Apart A {x,y} (choices A D x y) := by
    intro a ha b hb
    obtain ⟨_,bx,by'⟩ := mem_filter.mp hb
    rcases mem_insert.mp ha with rfl|h
    · exact ⟨bx.ne,bx.left,bx.right⟩
    obtain rfl := mem_singleton.mp h
    exact ⟨by'.ne,by'.left,by'.right⟩
  exact (sep.dichotomy g.ind).resolve_left fun n =>
    (n x (by simp) y (by simp) e.ne).elim e.left e.right

def load (A : V → V → Prop) (D : Finset V) (x : V) := (nextIn A D x).card

/-- Targets receiving from two members of an independent triple. -/
def pairs (A : V → V → Prop) (D : Finset V) :=
  D.filter (fun v => ∃ x y z, Trio A D x y z ∧ A x v ∧ A y v)

namespace Inner
variable (p : Inner A r D S)
include p

lemma miss (hs : a ∈ S) (t : Trio A D x y z)
    (ex : near2 A x a) (ey : near2 A y a) (ez : near2 A z a) : False := by
  obtain ⟨u,hu,au⟩ := p.exit hs
  have away' : ∀ v ∈ D, near2 A v a → v ∈ away A u := by
    intro v hv e
    refine memN.mpr ⟨by rintro rfl; exact hu (mem_union_left _ hv),fun f => hu (p.send hv (memO.mpr f)),?_⟩
    rcases e with va|⟨w,vw,wa⟩
    · exact p.no.three va au
    exact p.no.four vw wa au
  have sub : ({x,y,z} : Finset V) ⊆ away A u := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact away' _ t.fst ex
    · exact away' _ t.snd ey
    · exact away' _ t.thd ez
  have h := p.awaySolid u _ sub t.ind
  rw [t.card] at h
  omega

lemma noAll (ha : a ∈ D) (t : Trio A D x y z) (xa : A x a) (ya : A y a) (za : A z a) :
    False := by
  obtain ⟨u,hu,au⟩ := p.step ha
  exact p.miss hu t (.inr ⟨a,xa,au⟩) (.inr ⟨a,ya,au⟩) (.inr ⟨a,za,au⟩)

lemma splitDegree (ha : a ∈ D) : r ≤ load A D a + (nextIn A S a).card := by
  have sub : out A a ⊆ nextIn A D a ∪ nextIn A S a := by
    intro w hw
    rcases mem_union.mp (p.send ha hw) with h|h
    · exact mem_union_left _ (memNext.mpr ⟨h,memO.mp hw⟩)
    exact mem_union_right _ (memNext.mpr ⟨h,memO.mp hw⟩)
  exact ((p.deg a).trans (card_le_card sub)).trans (card_union_le _ _)

/-- The sum holds on any smaller set retaining every common successor. -/
lemma conflict (ha : a ∈ D) (hb : b ∈ D) (t : Trio A D x y z) (xa : A x a) (ya : A y a)
    (e : z=b ∨ A z b) : D.card < load A D a + load A D b := by
  have dis : Disjoint (nextIn A S a) (nextIn A S b) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨s,au⟩ := memNext.mp hu
    have bu := (memNext.mp hv).2
    apply p.miss s t (.inr ⟨a,xa,au⟩) (.inr ⟨a,ya,au⟩)
    rcases e with rfl|zb
    · exact Or.inl bu
    exact Or.inr ⟨b,zb,bu⟩
  have sub : nextIn A S a ∪ nextIn A S b ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_le_card sub
  rw [card_union_of_disjoint dis] at h
  have := p.splitDegree ha
  have := p.splitDegree hb
  have := p.room
  omega

omit p [Fintype V] in
lemma joint (e : D.card < load A D a + load A D b) : ∃ u ∈ D, A a u ∧ A b u := by
  by_contra! n
  have dis : Disjoint (nextIn A D a) (nextIn A D b) := by
    refine disjoint_left.mpr fun u hu hv =>
      n _ (memNext.mp hu).1 (memNext.mp hu).2 (memNext.mp hv).2
  have sub : nextIn A D a ∪ nextIn A D b ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have h := card_le_card sub
  rw [card_union_of_disjoint dis] at h
  exact e.not_ge h

lemma three (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (no : ∀ u ∈ S, A x u → A y u → A z u → False) :
    D.card < load A D x + load A D y + load A D z := by
  have sub : nextIn A S x ∪ nextIn A S y ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
  have inter : nextIn A S x ∩ nextIn A S y ∪ nextIn A S z ⊆ S :=
    union_subset (inter_subset_left.trans (filter_subset _ _)) (filter_subset _ _)
  have d : Disjoint (nextIn A S x ∩ nextIn A S y) (nextIn A S z) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    obtain ⟨e,f⟩ := mem_inter.mp hu
    exact no _ (memNext.mp hv).1 (memNext.mp e).2 (memNext.mp f).2 (memNext.mp hv).2
  have k := card_le_card inter
  rw [card_union_of_disjoint d] at k
  have := card_le_card sub
  have := card_union_add_card_inter (nextIn A S x) (nextIn A S y)
  have := p.splitDegree hx
  have := p.splitDegree hy
  have := p.splitDegree hz
  have := p.room
  have := p.thin
  omega

lemma hasPair : (pairs A D).Nonempty := by
  obtain ⟨x,y,z,t⟩ := hasTrio p.triple
  have le := p.three t.fst t.snd t.thd
    (fun _ h e f i => p.miss h t (.inl e) (.inl f) (.inl i))
  by_contra no
  have dis : ∀ {i j k}, Trio A D i j k → Disjoint (nextIn A D i) (nextIn A D j) := by
    intro i j k u
    refine disjoint_left.mpr fun v a b => no ⟨v,mem_filter.mpr ?_⟩
    exact ⟨(memNext.mp a).1,i,j,k,u,(memNext.mp a).2,(memNext.mp b).2⟩
  have sub : nextIn A D x ∪ nextIn A D y ∪ nextIn A D z ⊆ D :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have sz := card_le_card sub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis t.turn.turn.swap, dis t.turn⟩),
    card_union_of_disjoint (dis t)] at sz
  exact le.not_ge sz

end Inner

/-- The vertices that send as one of the two members of a pair. -/
def sendsPair (A : V → V → Prop) (D : Finset V) :=
  D.filter (fun x => ∃ y z, Trio A D x y z ∧ ∃ a ∈ D, A x a ∧ A y a)

section
omit [Fintype V]
lemma No4.prev (f : No4 A) (e : near2 A x y) :
    Disjoint (prevIn A D x) (nextIn A D y) := by
  refine disjoint_left.mpr fun _ a b => ?_
  have ax := (memPrev.mp a).2
  have ya := (memNext.mp b).2
  rcases e with xy|⟨u,xu,uy⟩
  · exact f.three ax xy ya
  exact f.four ax xu uy ya

lemma No4.nearBound (f : No4 A) (e : near2 A x y) :
    (prevIn A D x).card + load A D y ≤ D.card := by
  have s : prevIn A D x ∪ nextIn A D y ⊆ D := union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card s
  rwa [card_union_of_disjoint (f.prev e)] at this

lemma No4.commonExtra (f : No4 A) (lo : load A D x ≤ (prevIn A D x).card)
    (xa : near2 A x a) (xb : near2 A x b) (h : D.card < load A D a + load A D b) :
    ∃ u ∈ D, A a u ∧ A b u ∧ ¬ A x u := by
  have d : Disjoint (prevIn A D x) (nextIn A D a ∪ nextIn A D b) :=
    disjoint_union_right.mpr ⟨f.prev xa,f.prev xb⟩
  have s : prevIn A D x ∪ (nextIn A D a ∪ nextIn A D b) ⊆ D :=
    union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _))
  have le := card_le_card s
  rw [card_union_of_disjoint d] at le
  by_contra! bad
  have sub : nextIn A D a ∩ nextIn A D b ⊆ nextIn A D x := by
    intro u hu
    obtain ⟨i,j⟩ := mem_inter.mp hu
    have ud := (memNext.mp i).1
    exact memNext.mpr ⟨ud,bad _ ud (memNext.mp i).2 (memNext.mp j).2⟩
  have := card_le_card sub
  have := card_union_add_card_inter (nextIn A D a) (nextIn A D b)
  unfold load at *
  omega
end

/-! Restrict the comparison to the vertices that send or receive as a pair.
Any common successor omitted from this comparison is a possible replacement
for exactly one member of the independent triple. -/

def Active (A : V → V → Prop) (D F : Finset V) : Prop :=
  F = pairs A D ∪ sendsPair A D

variable {F J L B C : Finset V} {u v w o : V}

section
omit [Fintype V]

lemma near1 (e : A x y) : near2 A x y := Or.inl e

lemma nearStep (e : A x y) (h : A y z) : near2 A x z := Or.inr ⟨y,e,h⟩

lemma No4.nextFar (g : No4 A) (e : A x a) (h : A a b) (n : ¬ A x b) :
    Far A x b := ⟨by rintro rfl; exact g.two e h,n,g.three e h⟩

lemma No4.cliqueAfter (g : No4 A) (cl : Clique A X) (hx : x ∈ X) (hu : u ∈ X)
    (xy : A x y) (yu : A y u) : A x u :=
  (cl _ hx _ hu (by rintro rfl; exact g.two xy yu)).resolve_right (g.three xy yu)

end

lemma Trio.hit (t : Trio A D x y z) (ha : a ∈ D) (xa : A x a) (ya : A y a) :
    a ∈ pairs A D := mem_filter.mpr ⟨ha,x,y,z,t,xa,ya⟩

lemma Trio.sends (t : Trio A D x y z) (ha : a ∈ D) (xa : A x a) (ya : A y a) :
    x ∈ sendsPair A D := mem_filter.mpr ⟨t.fst,y,z,t,a,ha,xa,ya⟩

lemma Active.sub (e : Active A D F) : F ⊆ D := by
  rw [show F = _ from e]
  exact union_subset (filter_subset _ _) (filter_subset _ _)

lemma Active.recv (e : Active A D F) (ha : a ∈ pairs A D) : a ∈ F := by
  rw [show F = _ from e]
  exact mem_union_left _ ha

lemma Active.send (e : Active A D F) (ha : a ∈ sendsPair A D) : a ∈ F := by
  rw [show F = _ from e]
  exact mem_union_right _ ha

section
omit [Fintype V]

lemma load_compl (s : F ⊆ D) (x : V) :
    load A F x + load A (D \ F) x = load A D x := by
  unfold load nextIn
  rw [← card_union_of_disjoint
    (show Disjoint (F.filter (A x)) ((D \ F).filter (A x)) from
      disjoint_left.mpr fun _ a b => (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_filter.mp a).1)]
  rw [← filter_union,union_sdiff_of_subset s]

/-- Losing any number of targets that are not shared preserves a strict
degree sum comparison. -/
lemma restrictSum (s : F ⊆ D) (h : D.card < load A D a + load A D b)
    (keep : ∀ u ∈ D, A a u → A b u → u ∈ F) : F.card < load A F a + load A F b := by
  have dis : Disjoint (nextIn A (D \ F) a) (nextIn A (D \ F) b) := by
    refine disjoint_left.mpr fun u i j => ?_
    obtain ⟨o,k⟩ := memNext.mp i
    obtain ⟨ud,n⟩ := mem_sdiff.mp o
    exact n (keep u ud k (memNext.mp j).2)
  have sub : nextIn A (D \ F) a ∪ nextIn A (D \ F) b ⊆ D \ F :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis,card_sdiff_of_subset s] at le
  change load A (D \ F) a + load A (D \ F) b ≤ _ at le
  have := load_compl (A := A) s a
  have := load_compl (A := A) s b
  have := card_le_card s
  omega

lemma sum_degrees (A : V → V → Prop) (F : Finset V) :
    ∑ a ∈ F, load A F a = ∑ a ∈ F, (prevIn A F a).card := by
  simp only [load,nextIn,prevIn,card_filter]
  rw [sum_comm]

lemma No4.degrees (g : No4 A) (F : Finset V) (x : V) :
    load A F x + (prevIn A F x).card ≤ F.card := by
  have d : Disjoint (nextIn A F x) (prevIn A F x) :=
    disjoint_left.mpr fun _ a b => g.two (memNext.mp a).2 (memPrev.mp b).2
  have s : nextIn A F x ∪ prevIn A F x ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  have := card_le_card s
  rwa [card_union_of_disjoint d] at this

lemma No4.sum_degrees_le (g : No4 A) (F : Finset V) :
    2*(∑ a ∈ F, load A F a) ≤ F.card*F.card := by
  have le := sum_le_sum (s := F) (fun a _ => g.degrees F a)
  rw [sum_add_distrib,← sum_degrees,sum_const,smul_eq_mul] at le
  omega

lemma No4.twoParts (g : No4 A) (dis : Disjoint B C) (ne : B.Nonempty)
    (hb : ∀ b ∈ B, B.card < load A (B ∪ C) b)
    (hc : ∀ c ∈ C, C.card < load A (B ∪ C) c) : False := by
  have b := sum_lt_sum_of_nonempty ne hb
  have c := sum_le_sum (s := C) (fun x h => (hc x h).le)
  rw [sum_const,smul_eq_mul] at b c
  have le := g.sum_degrees_le (B ∪ C)
  rw [sum_union dis,card_union_of_disjoint dis] at le
  have sq : (B.card+C.card)*(B.card+C.card) ≤ 2*(B.card*B.card+C.card*C.card) := by
    rcases le_total B.card C.card with k|k
    · obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le k
      rw [e]
      ring_nf
      omega
    · obtain ⟨n,e⟩ := Nat.exists_eq_add_of_le k
      rw [e]
      ring_nf
      omega
  omega

end

/-- Choose the last available third vertex outside F. -/
structure Late (A : V → V → Prop) [Fintype V] (D F : Finset V) (x y b : V) : Prop where
  core : Active A D F
  trio : Trio A D x y b
  drop : b ∉ F
  final : nextIn A (choices A D x y) b ⊆ F

lemma Core.late (g : Core A r) (e : Active A D F) (t : Trio A D x y z) (nz : z ∉ F) :
    ∃ b, Late A D F x y b ∧ (z=b ∨ A z b) := by
  let H := choices A D x y \ F
  have sub : H ⊆ choices A D x y := sdiff_subset
  have cl : Clique A H := fun _ ha _ hb => g.choiceClique t.xy D _ (sub ha) _ (sub hb)
  have zh : z ∈ H := mem_sdiff.mpr ⟨t.member,nz⟩
  obtain ⟨b,hb,ls⟩ := g.no.sink cl ⟨_,zh⟩
  refine ⟨b,⟨e,t.change (sub hb),(mem_sdiff.mp hb).2,?_⟩,or_iff_not_imp_left.mpr (ls _ zh)⟩
  intro u hu
  obtain ⟨uk,bu⟩ := memNext.mp hu
  by_contra uf
  exact g.no.two bu (ls _ (mem_sdiff.mpr ⟨uk,uf⟩) (by rintro rfl; exact g.no.loop _ bu))

namespace Late
variable (l : Late A D F x y b)
include l

lemma avoid (hu : u ∈ D) (bu : A b u) : ¬ A x u ∧ ¬ A y u := by
  constructor
  · exact fun f => l.drop (l.core.send (l.trio.turn.turn.sends hu bu f))
  exact fun f => l.drop (l.core.send (l.trio.turn.swap.sends hu bu f))

lemma after (g : No4 A) (xa : A x a) (ya : A y a) (hu : u ∈ D) (au : A a u) (bu : A b u) :
    u ∈ nextIn A (choices A D x y) b := by
  have pair := l.avoid hu bu
  exact memNext.mpr ⟨mem_filter.mpr ⟨hu,g.nextFar xa au pair.1,g.nextFar ya au pair.2⟩,bu⟩

lemma compare (p : Inner A r D S) (ha : a ∈ D) (xa : A x a) (ya : A y a) :
    F.card < load A F a + load A F b := by
  have h := p.conflict ha l.trio.thd l.trio xa ya (Or.inl rfl)
  exact restrictSum l.core.sub h (fun _ hu au bu => l.final (l.after p.no xa ya hu au bu))

lemma stop (p : Inner A r D S) (lo : load A F v ≤ (prevIn A F v).card)
    (vb : A v b) (all : ∀ u ∈ nextIn A (choices A D x y) b, A v u)
    (ha : a ∈ D) (xa : A x a) (ya : A y a) (va : near2 A v a) : False := by
  obtain ⟨u,hu,au,bu,vu⟩ := p.no.commonExtra lo va (near1 vb) (l.compare p ha xa ya)
  exact vu (all _ (l.after p.no xa ya (l.core.sub hu) au bu))

end Late

namespace Inner
variable (p : Inner A r D S) (e : Active A D F)
include p e

lemma activeOpposite (t : Trio A D x y z) (lo : load A F x ≤ (prevIn A F x).card)
    (ha : a ∈ D) (xa : near2 A x a) (ya : A y a) (za : A z a) : False := by
  have h := p.conflict ha t.fst t.turn ya za (Or.inl rfl)
  have bound := p.no.nearBound (D := F) xa
  have miss : ∃ u ∈ D, A a u ∧ A x u ∧ u ∉ F := by
    by_contra! no
    have := restrictSum e.sub h no
    omega
  obtain ⟨u,ud,au,xu,uf⟩ := miss
  have yu : ¬ A y u := fun q => uf (e.recv (t.hit ud xu q))
  have zu : ¬ A z u := fun q => uf (e.recv (t.turn.turn.hit ud q xu))
  have hu : u ∈ choices A D y z :=
    mem_filter.mpr ⟨ud,p.no.nextFar ya au yu,p.no.nextFar za au zu⟩
  obtain ⟨b,hb,step⟩ := p.late e (t.turn.change hu) uf
  have cl := p.choiceClique t.yz D
  have xb : A x b := by
    rcases step with rfl|q
    · exact xu
    exact p.no.cliqueAfter cl t.turn.member hb.trio.member xu q
  apply hb.stop p lo xb _ ha ya za xa
  intro w hw
  exact p.no.cliqueAfter cl t.turn.member (memNext.mp hw).1 xb (memNext.mp hw).2

lemma activeReplace (t : Trio A D x y z) (lo : load A F x ≤ (prevIn A F x).card)
    (ha : a ∈ D) (xa : A x a) (ya : A y a) (xz : near2 A x z) : False := by
  let L := (choices A D x y).filter (near2 A x)
  have cl : Clique A L := fun _ h _ g n =>
    p.choiceClique t.xy D _ (mem_filter.mp h).1 _ (mem_filter.mp g).1 n
  obtain ⟨b,hb,last⟩ := p.no.sink cl ⟨z,mem_filter.mpr ⟨t.member,xz⟩⟩
  have tb := t.change (mem_filter.mp hb).1
  have get (u : V) (ud : u ∈ D) (au : A a u) (bu : A b u) : A x u := by
    have reach := nearStep xa au
    have yu : ¬ A y u := fun q => p.activeOpposite e tb lo ud reach q bu
    by_contra n
    have ul : u ∈ L := mem_filter.mpr ⟨mem_filter.mpr ⟨ud,
      p.no.nextFar xa au n,p.no.nextFar ya au yu⟩,reach⟩
    exact p.no.two bu (last _ ul (by rintro rfl; exact p.no.loop _ bu))
  have h := p.conflict ha tb.thd tb xa ya (Or.inl rfl)
  have h' := restrictSum e.sub h (fun u hu au bu =>
    e.recv (tb.turn.turn.hit hu bu (get u hu au bu)))
  obtain ⟨u,uf,au,bu,xu⟩ := p.no.commonExtra lo (near1 xa) (mem_filter.mp hb).2 h'
  exact xu (get u (e.sub uf) au bu)

end Inner

def shared (A : V → V → Prop) (D : Finset V) (x y : V) :=
  nextIn A D x ∩ nextIn A D y

section
omit [Fintype V]

lemma memShared : a ∈ shared A D x y ↔ a ∈ D ∧ A x a ∧ A y a := by
  simp only [shared,mem_inter,memNext]
  tauto

lemma sharedSub : shared A D x y ⊆ D := fun _ h => (memShared.mp h).1

lemma sharedSum :
    load A D x + load A D y = (nextIn A D x ∪ nextIn A D y).card + (shared A D x y).card :=
  (card_union_add_card_inter _ _).symm

lemma No4.lowerCommon (g : No4 A) (va : v=a ∨ near2 A v a)
    (p : F.card < load A F a + load A F z) :
    (prevIn A F v).card < (shared A F a z).card + (prevIn A F v ∩ nextIn A F z).card := by
  let U := nextIn A F a ∪ nextIn A F z
  have d : Disjoint (prevIn A F v) (nextIn A F a) := by
    rcases va with rfl|h
    · exact disjoint_left.mpr fun _ i j => g.two (memPrev.mp i).2 (memNext.mp j).2
    exact g.prev h
  have eq : prevIn A F v ∩ U = prevIn A F v ∩ nextIn A F z := by
    rw [show U = _ from rfl,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp d,empty_union]
  have le := card_le_card (show prevIn A F v ∪ U ⊆ F from
    union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)))
  have i := card_union_add_card_inter (prevIn A F v) U
  rw [eq] at i
  rw [sharedSum] at p
  change F.card < U.card + _ at p
  omega

end

namespace Inner
variable (p : Inner A r D S) (e : Active A D F)
include p

lemma disShared (t : Trio A D x y z) : Disjoint (shared A D x y) (shared A D x z) := by
  refine disjoint_left.mpr fun a h k => ?_
  obtain ⟨ad,xa,ya⟩ := memShared.mp h
  exact p.noAll ad t xa ya (memShared.mp k).2.2

include e

lemma moreSelf (t : Trio A D x y z) (lo : load A F x ≤ (prevIn A F x).card)
    (ha : a ∈ shared A D x y) :
    (shared A D x y).card < load A (shared A D x y ∪ shared A D x z) a := by
  obtain ⟨ad,xa,ya⟩ := memShared.mp ha
  let B := shared A D x y
  let C := shared A D x z
  have keep (b : V) (bd : b ∈ D) (ab : A a b) (zb : A z b) : b ∈ B ∪ C := by
    have rch := nearStep xa ab
    have yb : ¬ A y b := fun q => p.activeOpposite e t lo bd rch q zb
    have xb : A x b := by
      by_contra no
      have tb : Trio A D x y b := ⟨t.fst,t.snd,bd,t.xy,
        p.no.nextFar xa ab no,p.no.nextFar ya ab yb⟩
      exact p.activeReplace e tb lo ad xa ya rch
    exact mem_union_right _ (memShared.mpr ⟨bd,xb,zb⟩)
  have sub : nextIn A (B ∪ C) z ⊆ C := by
    intro b hb
    obtain ⟨h,zb⟩ := memNext.mp hb
    rcases mem_union.mp h with h|h
    · obtain ⟨bd,xb,yb⟩ := memShared.mp h
      exact (p.noAll bd t xb yb zb).elim
    exact h
  have k : load A (B ∪ C) z ≤ C.card := card_le_card sub
  have cmp := restrictSum (F := B ∪ C) (union_subset sharedSub sharedSub)
    (p.conflict ad t.thd t xa ya (Or.inl rfl)) keep
  rw [card_union_of_disjoint (p.disShared t)] at cmp
  change B.card + C.card < load A (B ∪ C) a + load A (B ∪ C) z at cmp
  change B.card < load A (B ∪ C) a
  omega

/-- All pair senders have positive excess outdegree after restriction. -/
lemma activeSender (hx : x ∈ sendsPair A D) : (prevIn A F x).card < load A F x := by
  by_contra! lo
  obtain ⟨_,y,z,t,a,ad,xa,ya⟩ := mem_filter.mp hx
  apply p.no.twoParts (p.disShared t) ⟨a,memShared.mpr ⟨ad,xa,ya⟩⟩
    (fun _ h => p.moreSelf e t lo h)
  intro c hc
  rw [union_comm]
  exact p.moreSelf e t.turn.turn.swap lo hc

end Inner

/-- The only vertices with indegree at least outdegree on F can be pair
receivers. A last choice for their third coordinate supplies the other
vertex z. -/
structure Low (A : V → V → Prop) [Fintype V] (r : ℕ) (D S F : Finset V) (v z : V) : Prop
    extends Inner A r D S where
  active : Active A D F
  inside : v ∈ F
  zd : z ∈ D
  low : load A F v ≤ (prevIn A F v).card
  far : Far A v z
  cmp : F.card < load A F v + load A F z

lemma Inner.lastChoice (p : Inner A r D S) (e : Active A D F) (vf : v ∈ F)
    (lo : load A F v ≤ (prevIn A F v).card) :
    ∃ x y z u, Low A r D S F v z ∧ Trio A D x y z ∧ A x v ∧ A y v ∧
      (∀ h ∈ choices A D x y, h ≠ z → A h z) ∧ u ∈ F ∧ A v u ∧ A z u ∧ A x u := by
  have hit : v ∈ pairs A D := by
    have h : v ∈ pairs A D ∪ sendsPair A D := (show F = _ from e) ▸ vf
    exact (mem_union.mp h).resolve_right fun g => lo.not_gt (p.activeSender e g)
  obtain ⟨vd,i,j,k,tr,iv,jv⟩ := mem_filter.mp hit
  obtain ⟨z,hz,last⟩ := p.no.sink (p.choiceClique tr.xy D) ⟨_,tr.member⟩
  have t := tr.change hz
  have get (u) (ud : u ∈ D) (vu : A v u) (zu : A z u) : A i u ∨ A j u := by
    by_contra! n
    have ch : u ∈ choices A D i j := mem_filter.mpr
      ⟨ud,p.no.nextFar iv vu n.1,p.no.nextFar jv vu n.2⟩
    exact p.no.two zu (last _ ch (by rintro rfl; exact p.no.loop _ zu))
  have keep (u) (ud : u ∈ D) (vu : A v u) (zu : A z u) : u ∈ F := by
    apply e.recv
    rcases get u ud vu zu with h|h
    · exact t.turn.turn.hit ud zu h
    exact t.turn.hit ud h zu
  have cmp := restrictSum e.sub (p.conflict vd t.thd t iv jv (Or.inl rfl)) keep
  have far : Far A v z := by
    refine ⟨by rintro rfl; exact t.xz.left iv,?_,p.noAll vd t iv jv⟩
    intro vz
    have := p.no.nearBound (D := F) (near1 vz)
    omega
  have low : Low A r D S F v z := ⟨p,e,vf,t.thd,lo,far,cmp⟩
  obtain ⟨u,uf,vu,zu⟩ := joint cmp
  rcases get u (e.sub uf) vu zu with h|h
  · exact ⟨i,j,z,u,low,t,iv,jv,last,uf,vu,zu,h⟩
  refine ⟨j,i,z,u,low,t.swap,jv,iv,?_,uf,vu,zu,h⟩
  intro b hb
  obtain ⟨bd,jb,ib⟩ := mem_filter.mp hb
  exact last b (mem_filter.mpr ⟨bd,ib,jb⟩)

namespace Low
variable (g : Low A r D S F v z)
include g

lemma vd : v ∈ D := g.active.sub g.inside

lemma force (hw : w ∈ D) (zw : Far A z w) (d : v ≠ w) (n : ¬ A w v) : A v w := by
  by_contra h
  have tr : Trio A D v z w := ⟨g.vd,g.zd,hw,g.far,⟨d,h,n⟩,zw⟩
  obtain ⟨a,ha,va,za⟩ := Inner.joint g.cmp
  exact g.low.not_gt (g.activeSender g.active (tr.sends (g.active.sub ha) va za))

lemma forward (hu : u ∈ D) (zu : Far A z u) (vw : A v w) (wu : A w u) : A v u :=
  g.force hu zu (by rintro rfl; exact g.no.two vw wu) (g.no.three vw wu)

lemma tail (t : Trio A D y z w) (vw : A v w) (wf : w ∉ F) :
    ∃ b, Late A D F y z b ∧ A v b ∧ nextIn A (choices A D y z) b ⊆ nextIn A F v := by
  obtain ⟨b,l,n⟩ := g.late g.active t wf
  have vb : A v b := by
    rcases n with rfl|q
    · exact vw
    exact g.forward l.trio.thd l.trio.yz vw q
  refine ⟨b,l,vb,?_⟩
  intro u hu
  obtain ⟨h,bu⟩ := memNext.mp hu
  have tu := t.change h
  exact memNext.mpr ⟨l.final hu,g.forward tu.thd tu.yz vb bu⟩

lemma excluded (t : Trio A D y z w) (vw : A v w) (wf : w ∉ F)
    (ha : a ∈ D) (ya : A y a) (za : A z a) (va : near2 A v a) : False := by
  obtain ⟨_,l,vb,sub⟩ := g.tail t vw wf
  exact l.stop g.toInner g.low vb (fun _ h => (memNext.mp (sub h)).2) ha ya za va

end Low

/-- Two overlapping pairs share their first member. -/
structure Fork (A : V → V → Prop) [Fintype V] (r : ℕ) (D S F : Finset V)
    (v z x y u : V) : Prop extends Low A r D S F v z where
  tr : Trio A D x y z
  xv : A x v
  yv : A y v
  last : ∀ h ∈ choices A D x y, h ≠ z → A h z
  uf : u ∈ F
  vu : A v u
  zu : A z u
  xu : A x u

namespace Fork
variable (g : Fork A r D S F v z x y u)
include g

lemma ud : u ∈ D := g.active.sub g.uf

lemma outTrio (hw : w ∈ D) (vw : A v w) (uw : A u w) (wf : w ∉ F) :
    Trio A D y z w := by
  have zw : ¬ A z w := by
    intro zw
    have xw : ¬ A x w := fun h => wf (g.active.recv (g.tr.turn.turn.hit hw zw h))
    have yw : ¬ A y w := fun h => wf (g.active.recv (g.tr.turn.hit hw h zw))
    have ch : w ∈ choices A D x y :=
      mem_filter.mpr ⟨hw,g.no.nextFar g.xv vw xw,g.no.nextFar g.yv vw yw⟩
    exact g.no.two zw (g.last _ ch (by rintro rfl; exact g.no.loop _ zw))
  have fz := g.no.nextFar g.zu uw zw
  have yw : ¬ A y w := by
    intro yw
    have xw : ¬ A x w := fun h => wf (g.active.recv (g.tr.hit hw h yw))
    have t : Trio A D x z w :=
      ⟨g.tr.fst,g.zd,hw,g.tr.xz,g.no.nextFar g.xv vw xw,fz⟩
    exact g.excluded t vw wf g.ud g.xu g.zu (near1 g.vu)
  exact ⟨g.tr.snd,g.zd,hw,g.tr.yz,g.no.nextFar g.yv vw yw,fz⟩

/-- The last available replacement outside F determines a transitive tail. -/
lemma getTail : ∃ b, Late A D F y z b ∧ A v b ∧
    nextIn A (choices A D y z) b ⊆ nextIn A F v := by
  have h := g.conflict g.vd g.ud g.tr g.xv g.yv (Or.inr g.zu)
  have miss : ∃ w ∈ D, A v w ∧ A u w ∧ w ∉ F := by
    by_contra! no
    have := restrictSum g.active.sub h no
    have := g.no.nearBound (D := F) (near1 g.vu)
    have := g.low
    omega
  obtain ⟨w,hw,vw,uw,wf⟩ := miss
  exact g.tail (g.outTrio hw vw uw wf) vw wf

lemma sharedBack (l : Late A D F y z b) (vb : A v b)
    (hw : w ∈ D) (uw : A u w) (yw : A y w) :
    w ∈ F ∧ A v w ∧ ¬ A z w := by
  have zw : ¬ A z w := fun h =>
    g.excluded l.trio vb l.drop hw yw h (nearStep g.vu uw)
  have fz := g.no.nextFar g.zu uw zw
  have vw := g.forward hw fz g.vu uw
  refine ⟨?_,vw,zw⟩
  by_contra wf
  have xw : ¬ A x w := fun h => wf (g.active.recv (g.tr.hit hw h yw))
  have t : Trio A D x z w :=
    ⟨g.tr.fst,g.zd,hw,g.tr.xz,g.no.nextFar g.xv vw xw,fz⟩
  exact g.excluded t vw wf g.ud g.xu g.zu (near1 g.vu)

lemma secondSum : F.card < load A F u + load A F y := by
  obtain ⟨b,l,vb,_⟩ := g.getTail
  have h := g.conflict g.ud g.tr.snd g.tr.turn.turn g.zu g.xu (Or.inl rfl)
  exact restrictSum g.active.sub h (fun _ hw uw yw => (g.sharedBack l vb hw uw yw).1)

lemma thirdSum : F.card < load A F y + load A F z := by
  have := g.cmp
  have := g.secondSum
  have := g.no.nearBound (D := F) (near1 g.vu)
  have := g.low
  omega

lemma disBC : Disjoint (shared A F u y) (shared A F v z) := by
  obtain ⟨b,l,vb,_⟩ := g.getTail
  refine disjoint_left.mpr fun w h k => ?_
  obtain ⟨wf,uw,yw⟩ := memShared.mp h
  exact (g.sharedBack l vb (g.active.sub wf) uw yw).2.2 (memShared.mp k).2.2

lemma manyBC (l : Late A D F y z b)
    (sub : nextIn A (choices A D y z) b ⊆ nextIn A F v) :
    (shared A F u y).card + (shared A F v z).card + (nextIn A (choices A D y z) b).card ≤
      load A F v := by
  let L := nextIn A (choices A D y z) b
  have d : Disjoint (shared A F u y ∪ shared A F v z) L := by
    refine disjoint_left.mpr fun w h k => ?_
    have tr := l.trio.change (memNext.mp k).1
    rcases mem_union.mp h with q|q
    · exact tr.xz.left (memShared.mp q).2.2
    exact tr.yz.left (memShared.mp q).2.2
  have left : shared A F u y ⊆ nextIn A F v := by
    obtain ⟨o,ll,vo,_⟩ := g.getTail
    intro w hw
    obtain ⟨wf,uw,yw⟩ := memShared.mp hw
    exact memNext.mpr ⟨wf,(g.sharedBack ll vo (g.active.sub wf) uw yw).2.1⟩
  have s : shared A F u y ∪ shared A F v z ∪ L ⊆ nextIn A F v :=
    union_subset (union_subset left inter_subset_left) sub
  have k := card_le_card s
  rw [card_union_of_disjoint d,card_union_of_disjoint g.disBC] at k
  exact k

end Fork

namespace Late
variable (l : Late A D F y z b)
include l

lemma high (p : Inner A r D S) (ht : a ∈ shared A F y z) :
    (nextIn A F y ∪ nextIn A F z).card < load A F a := by
  obtain ⟨af,ya,za⟩ := memShared.mp ht
  have c := l.compare p (l.core.sub af) ya za
  have d : Disjoint (nextIn A F y ∪ nextIn A F z) (nextIn A F b) := by
    refine disjoint_left.mpr fun w h k => ?_
    have n := l.avoid (l.core.sub (memNext.mp k).1) (memNext.mp k).2
    rcases mem_union.mp h with m|m
    · exact n.1 (memNext.mp m).2
    exact n.2 (memNext.mp m).2
  have s : nextIn A F y ∪ nextIn A F z ∪ nextIn A F b ⊆ F :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have le := card_le_card s
  rw [card_union_of_disjoint d] at le
  unfold load at *
  omega

lemma count (p : Inner A r D S) (ht : a ∈ shared A F y z) :
    (shared A F y z).card < (out A a ∩ shared A F y z).card +
      (nextIn A (choices A D y z) b).card := by
  let T := shared A F y z
  let L := nextIn A (choices A D y z) b
  obtain ⟨af,ya,za⟩ := memShared.mp ht
  have td : T ⊆ D := sharedSub.trans l.core.sub
  have ld : L ⊆ D := l.final.trans l.core.sub
  have dis : Disjoint T L := by
    refine disjoint_left.mpr fun w h k => ?_
    exact (l.trio.change (memNext.mp k).1).xz.left (memShared.mp h).2.1
  have j := restrictSum (union_subset td ld)
    (p.conflict (l.core.sub af) l.trio.thd l.trio ya za (.inl rfl))
    (fun _ h aw bw => mem_union_right _ (l.after p.no ya za h aw bw))
  rw [card_union_of_disjoint dis] at j
  have s : nextIn A (T ∪ L) b ⊆ L := by
    intro w hw
    obtain ⟨h,bw⟩ := memNext.mp hw
    exact (mem_union.mp h).resolve_left fun m => (l.avoid (td m) bw).1 (memShared.mp m).2.1
  have s' : nextIn A (T ∪ L) a ⊆ (out A a ∩ T) ∪ L := by
    intro w hw
    obtain ⟨h,aw⟩ := memNext.mp hw
    rcases mem_union.mp h with m|m
    · exact mem_union_left _ (mem_inter.mpr ⟨memO.mpr aw,m⟩)
    exact mem_union_right _ m
  have k := card_le_card s
  have h := (card_le_card s').trans (card_union_le _ _)
  unfold load at j
  change T.card < (out A a ∩ T).card + L.card
  omega

lemma many (p : Inner A r D S) (ne : (shared A F y z).Nonempty) :
    71*(shared A F y z).card < 100*(nextIn A (choices A D y z) b).card := by
  obtain ⟨a,ha,le⟩ := p.no.density ne
  have := l.count p ha
  omega

end Late

/-- For a vertex with excess indegree there is a set J of predecessors
with high outdegree. The larger set of common targets has size n. -/
structure Payment (A : V → V → Prop) (F : Finset V) (v : V) (J : Finset V) (n : ℕ) : Prop where
  sub : J ⊆ prevIn A F v
  size : J.card ≤ n
  ne : J.Nonempty
  bound : 100*(prevIn A F v).card + 71*n < 100*(load A F v + J.card)
  high : ∀ a ∈ J, F.card < load A F a + load A F v ∧
      F.card < load A F a + n ∧ n < load A F a

namespace Fork
variable (g : Fork A r D S F v z x y u)
include g

lemma debt (l : Late A D F y z b) (sub : nextIn A (choices A D y z) b ⊆ nextIn A F v) :
    (prevIn A F v).card + (nextIn A (choices A D y z) b).card <
      load A F v + (prevIn A F v ∩ shared A F y z).card := by
  have le := g.manyBC l sub
  have i := g.no.lowerCommon (v := v) (Or.inl rfl) g.cmp
  have j := g.no.lowerCommon (v := v) (Or.inr (near1 g.vu)) g.secondSum
  let I := prevIn A F v
  have e : I ∩ nextIn A F y ∩ (I ∩ nextIn A F z) = I ∩ shared A F y z := by
    ext a
    simp only [shared,mem_inter]
    tauto
  have s := card_le_card (show I ∩ nextIn A F y ∪ (I ∩ nextIn A F z) ⊆ I from
    union_subset inter_subset_left inter_subset_left)
  have k := card_union_add_card_inter (I ∩ nextIn A F y) (I ∩ nextIn A F z)
  rw [e] at k
  unfold I at k s
  omega

lemma pay : Payment A F v (prevIn A F v ∩ shared A F y z) (shared A F y z).card := by
  obtain ⟨b,l,_,sub⟩ := g.getTail
  have d := g.debt l sub
  have n := g.low
  have pos : (prevIn A F v ∩ shared A F y z).Nonempty := card_pos.mp (by omega)
  have many := l.many g.toInner (pos.mono inter_subset_right)
  refine ⟨inter_subset_left,card_le_card inter_subset_right,pos,by omega,?_⟩
  intro a ha
  have h := l.high g.toInner (mem_inter.mp ha).2
  have ss := sharedSum (A := A) (D := F) (x := y) (y := z)
  have c := g.cmp
  have sc := g.thirdSum
  have i : load A F z ≤ (nextIn A F y ∪ nextIn A F z).card := card_le_card subset_union_right
  have j : (shared A F y z).card ≤ load A F z := card_le_card inter_subset_right
  omega

end Fork

lemma Inner.payment (p : Inner A r D S) (e : Active A D F) (vf : v ∈ F)
    (lo : load A F v ≤ (prevIn A F v).card) : ∃ J n, Payment A F v J n := by
  obtain ⟨x,y,z,u,g,t,xv,yv,last,uf,vu,zu,xu⟩ := p.lastChoice e vf lo
  have k : Fork A r D S F v z x y u := ⟨g,t,xv,yv,last,uf,vu,zu,xu⟩
  exact ⟨_,_,k.pay⟩

variable {n : ℕ}

namespace Payment
variable (q : Payment A F v J n)
include q
omit [Fintype V]

lemma inside : J ⊆ F := q.sub.trans (filter_subset _ _)

lemma countPred (g : No4 A) (ha : a ∈ J) :
    (prevIn A F a).card + J.card + load A F v ≤ F.card + (prevIn A J a).card := by
  have av := (memPrev.mp (q.sub ha)).2
  have dis : Disjoint (prevIn A F a ∪ J) (nextIn A F v) := by
    refine disjoint_union_left.mpr ⟨g.prev (near1 av),?_⟩
    exact disjoint_left.mpr fun _ h k => g.two (memPrev.mp (q.sub h)).2 (memNext.mp k).2
  have s : prevIn A F a ∪ J ∪ nextIn A F v ⊆ F :=
    union_subset (union_subset (filter_subset _ _) q.inside) (filter_subset _ _)
  have le := card_le_card s
  rw [card_union_of_disjoint dis] at le
  have c := card_union_add_card_inter (prevIn A F a) J
  have e : prevIn A F a ∩ J = prevIn A J a := by
    ext x
    simp only [mem_inter,memPrev]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨q.inside h.1,h.2⟩,h.1⟩⟩
  rw [e] at c
  unfold load
  omega

lemma inSum (g : No4 A) :
    2*(∑ a ∈ J, (prevIn A F a).card) + J.card*J.card + 2*(J.card*load A F v)
      ≤ 2*(J.card*F.card) := by
  have h := sum_le_sum (s := J) (fun _ ha => q.countPred g ha)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at h
  have k := g.sum_degrees_le J
  rw [sum_degrees] at k
  omega

end Payment

end
end ShortCore
