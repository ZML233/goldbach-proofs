import Mathlib.Algebra.Group.Action.Defs
import Conjectures.CaccettaHaggkvist.TargetAlphaThreeFourFreeCore.Stars
-- SPDX-License-Identifier: Apache-2.0

/-!
Expansion of a set with no independent triple.

In a region of independence number at most two, moving one vertex of a
directed pentagon forward decreases the number of vertices receiving two
or more arcs from the pentagon. This gives a cycle with just one possible
incoming arc at each vertex of a specified successor set.
-/

namespace ShortCore
open Finset OddTower
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {A : V → V → Prop} {r : ℕ}
variable {a b c d x y z : V} {M S T U X : Finset V}

abbrev Index := Fin 5

def Solid (A : V → V → Prop) (M : Finset V) : Prop :=
  ∀ S ⊆ M, Ind A S → S.card ≤ 2

def Circuit (A : V → V → Prop) (f : Index → V) : Prop :=
  ∀ i, A (f i) (f (i+1))

def ins (A : V → V → Prop) (f : Index → V) (x : V) : Finset Index :=
  univ.filter fun i => A (f i) x

def outs (A : V → V → Prop) (f : Index → V) (x : V) : Finset Index :=
  univ.filter fun i => A x (f i)

def bad (A : V → V → Prop) (f : Index → V) (S : Finset V) : Finset V :=
  S.filter fun x => 2 ≤ (ins A f x).card

def Shut (A : V → V → Prop) (X S : Finset V) : Prop :=
  S.Nonempty ∧ S ⊆ X ∧ ∀ x ∈ S, ∀ y ∈ X, A x y → y ∈ S

variable {f : Index → V} {i j : Index}

section
omit [Fintype V]

lemma memI : i ∈ ins A f x ↔ A (f i) x := by simp [ins]
lemma memP : i ∈ outs A f x ↔ A x (f i) := by simp [outs]

private lemma turn (i j : Index) :
    j = i ∨ j = i+1 ∨ j = i+1+1 ∨ j = i+1+1+1 ∨ j = i+1+1+1+1 := by
  revert i j
  decide

private lemma loop5 (i : Index) : i+1+1+1+1+1 = i := by revert i; decide

lemma Circuit.only (cy : Circuit A f) (h : No4 A) (e : A (f i) (f j)) :
    j = i+1 := by
  rcases turn i j with rfl|rfl|rfl|rfl|rfl
  · exact (h.loop _ e).elim
  · rfl
  · have v := cy (i+1+1+1+1)
    rw [loop5] at v
    exact (h.four e (cy _) (cy _) v).elim
  · have v := cy (i+1+1+1+1)
    rw [loop5] at v
    exact (h.three e (cy _) v).elim
  · have v := cy (i+1+1+1+1)
    rw [loop5] at v
    exact (h.two e v).elim

lemma Circuit.inj (cy : Circuit A f) (h : No4 A) : Function.Injective f := by
  intro i j e
  have v := cy j
  rw [← e] at v
  exact (show ∀ i j : Index, j+1 = i+1 → i = j by decide) i j (cy.only h v)

lemma Circuit.one (cy : Circuit A f) (h : No4 A) (i : Index) :
    (ins A f (f i)).card ≤ 1 := by
  refine card_le_one.mpr fun j hj k hk => ?_
  exact (show ∀ u v : Index, u+1 = v+1 → u = v by decide) j k
    ((cy.only h (memI.mp hj)).symm.trans (cy.only h (memI.mp hk)))

lemma Circuit.pair (cy : Circuit A f) (h : No4 A) {J : Finset Index}
    (n : 3 ≤ J.card) :
    ∃ i ∈ J, ∃ j ∈ J, f i ≠ f j ∧ ¬ A (f i) (f j) ∧ ¬ A (f j) (f i) := by
  obtain ⟨i,hi,j,hj,d⟩ := one_lt_card.mp (show 1 < J.card by omega)
  by_contra! bad
  have near : ∀ p ∈ J, ∀ q ∈ J, p = q ∨ q = p+1 ∨ p = q+1 := by
    intro p hp q hq
    by_cases ne : p = q
    · exact .inl ne
    by_cases e : A (f p) (f q)
    · exact .inr (.inl (cy.only h e))
    exact .inr (.inr (cy.only h (bad p hp q hq ((cy.inj h).ne ne) e)))
  have sub : J ⊆ {i,j} := by
    intro k hk
    have l : ∀ i j k : Index, i ≠ j → (i = j ∨ j = i+1 ∨ i = j+1) →
        (i = k ∨ k = i+1 ∨ i = k+1) → (j = k ∨ k = j+1 ∨ j = k+1) →
        k = i ∨ k = j := by decide
    simpa only [mem_insert,mem_singleton] using l i j k d (near i hi j hj)
      (near i hi k hk) (near j hj k hk)
  have := (card_le_card sub).trans card_le_two
  omega

lemma Solid.touches (so : Solid A M) (cy : Circuit A f) (h : No4 A)
    (sub : ∀ i, f i ∈ M) (hx : x ∈ M) (ne : ∀ i, x ≠ f i) :
    3 ≤ (ins A f x).card + (outs A f x).card := by
  by_contra! b
  let J := univ \ (ins A f x ∪ outs A f x)
  have n : 3 ≤ J.card := by
    unfold J
    rw [card_sdiff_of_subset (subset_univ _),card_fin]
    have := card_union_le (ins A f x) (outs A f x)
    omega
  obtain ⟨i,hi,j,hj,d,n₁,n₂⟩ := cy.pair h n
  have quiet : Quiet A {x} {f i,f j} := by
    refine ⟨single _ _,?_⟩
    have go (k : Index) (hk : k ∈ J) : x ≠ f k ∧ ¬ A x (f k) ∧ ¬ A (f k) x := by
      have nn := (mem_sdiff.mp hk).2
      exact ⟨ne k,fun e => nn (mem_union_right _ (memP.mpr e)),
        fun e => nn (mem_union_left _ (memI.mpr e))⟩
    intro a ha y hy
    obtain rfl := mem_singleton.mp ha
    rcases mem_insert.mp hy with rfl|hy
    · exact go i hi
    · rw [mem_singleton.mp hy]
      exact go j hj
  have two : Ind A {f i,f j} := by
    intro u hu v hv e
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · exact (e rfl).elim
    · exact n₁
    · exact n₂
    · exact (e rfl).elim
  obtain ⟨ll,cnt⟩ := quiet.fuse (Subset.rfl) two
  have z := so _ (union_subset (singleton_subset_iff.mpr hx)
    (insert_subset (sub i) (singleton_subset_iff.mpr (sub j)))) ll
  rw [card_singleton,card_pair d] at cnt
  omega

end

section
omit [Fintype V]

lemma Circuit.next (cy : Circuit A f) (h : No4 A) (e : A (f i) x) (u : A x (f j)) :
    j = i+1 ∨ j = i+1+1 := by
  rcases turn i j with rfl|rfl|rfl|rfl|rfl
  · exact (h.two e u).elim
  · exact .inl rfl
  · exact .inr rfl
  · have v := cy (i+1+1+1+1)
    rw [loop5] at v
    exact (h.four e u (cy _) v).elim
  · have v := cy (i+1+1+1+1)
    rw [loop5] at v
    exact (h.three e u v).elim

lemma Circuit.mixed (cy : Circuit A f) (h : No4 A)
    (g : 2 ≤ (ins A f x).card) (e : A x (f j)) :
    (ins A f x).card = 2 ∧ A (f (j-1-1)) x ∧ A (f (j-1)) x := by
  have sub : ins A f x ⊆ {j-1-1,j-1} := by
    intro i hi
    simp only [mem_insert, mem_singleton]
    exact (show ∀ a b : Index, (b = a+1 ∨ b = a+1+1) → (a = b-1-1 ∨ a = b-1) by
      decide) i j (cy.next h (memI.mp hi) e)
  have bound := (card_le_card sub).trans card_le_two
  have eq := eq_of_subset_of_card_le sub (card_le_two.trans g)
  exact ⟨by omega,memI.mp (by rw [eq]; simp),memI.mp (by rw [eq]; simp)⟩

lemma Circuit.low (cy : Circuit A f) (h : No4 A) (g : 2 ≤ (ins A f x).card) :
    (outs A f x).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  obtain ⟨_,v,w⟩ := cy.mixed h g (memP.mp hi)
  have tiny : ∀ a b : Index,
      (b = a-1-1+1 ∨ b = a-1-1+1+1) → (b = a-1+1 ∨ b = a-1+1+1) → a=b := by decide
  exact tiny i j (cy.next h v (memP.mp hj)) (cy.next h w (memP.mp hj))

/-- Move the vertex at index i along its outgoing edge. -/
def shift (f : Index → V) (i : Index) (x : V) (j : Index) := if j = i then x else f j

lemma Circuit.step (cy : Circuit A f) (l : A (f (i-1)) x) (rgt : A x (f (i+1))) :
    Circuit A (shift f i x) := by
  intro j
  by_cases e : j = i
  · subst j
    have ne : i+1 ≠ i := (show ∀ a : Index, a+1 ≠ a by decide) i
    simpa only [shift,ite_true,ne,ite_false] using rgt
  by_cases u : j+1 = i
  · have jv : j=i-1 := (show ∀ a b : Index, a+1=b → a=b-1 by decide) j i u
    simp only [shift,e,u,ite_true,ite_false]
    rw [jv]
    exact l
  simpa only [shift,e,u,ite_false] using cy j

lemma Circuit.decrease (cy : Circuit A f) (h : No4 A) (so : Solid A M)
    (sub : X ⊆ M) (cf : ∀ j, f j ∈ X) (ex : x ∈ X)
    (p : 2 ≤ (ins A f x).card) (fw : A (f i) x) (cz : Circuit A (shift f i x)) :
    (bad A (shift f i x) X).card < (bad A f X).card := by
  let l := shift f i x
  have keep : bad A l X ⊆ bad A f X := by
    intro y hy
    obtain ⟨yx,high⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨yx,?_⟩
    by_contra! low
    have xy : A x y := by
      by_contra q
      have le : ins A l y ⊆ ins A f y := by
        intro j hj
        have e := memI.mp hj
        by_cases ji : j = i
        · subst j
          exact (q (by simpa only [l, shift,ite_true] using e)).elim
        exact memI.mpr (by simpa only [l, shift,ji,ite_false] using e)
      have := card_le_card le
      omega
    have newhigh : 2 ≤ (ins A l y).card := high
    have ny : ∀ k, y ≠ f k := by
      intro k eq
      by_cases ki : k=i
      · exact h.two fw (by rwa [eq,ki] at xy)
      have yk : y = l k := by simp [l,shift,ki,eq]
      rw [yk] at newhigh
      exact (cz.one h k).not_gt newhigh
    have bound := so.touches cy h (fun k => sub (cf k)) (sub yx) ny
    have inc : outs A f y ⊆ outs A l y := by
      intro k hk
      have e := memP.mp hk
      have ki : k ≠ i := by rintro rfl; exact h.three fw xy e
      exact memP.mpr (by simpa only [l,shift,ki,ite_false] using e)
    have le := (card_le_card inc).trans (cz.low h newhigh)
    omega
  apply card_lt_card
  refine ⟨keep,fun k => ?_⟩
  have got := (mem_filter.mp (k (mem_filter.mpr ⟨ex,p⟩))).2
  have lox := cz.one h i
  simp only [shift,ite_true] at lox
  omega

end

def prior (I : Finset Index) := univ.filter fun i => i ∈ I ∨ i+1 ∈ I

lemma prior_size {I : Finset Index} (n : 0 < I.card) :
    I.card+1 ≤ (prior I).card ∨ prior I = univ := by
  have sub : I ⊆ prior I := fun _ hi => mem_filter.mpr ⟨mem_univ _,.inl hi⟩
  by_cases e : I=prior I
  · right
    have back (k : Index) (mem : k+1 ∈ I) : k ∈ I := by
      rw [e]
      exact mem_filter.mpr ⟨mem_univ _,.inr mem⟩
    obtain ⟨j,hj⟩ := card_pos.mp n
    refine eq_univ_of_forall fun i => sub ?_
    rcases turn i j with h|h|h|h|h <;> rw [h] at hj
    · exact hj
    · exact back _ hj
    · exact back _ (back _ hj)
    · exact back _ (back _ (back _ hj))
    · exact back _ (back _ (back _ (back _ hj)))
  exact .inl (card_lt_card (ssubset_of_subset_of_ne sub e))

lemma prior_four {I : Finset Index} (n : 3 ≤ I.card) : 4 ≤ (prior I).card := by
  rcases prior_size (show 0 < I.card by omega) with a|a
  · omega
  · rw [a,card_fin]; decide

lemma prior_all {I : Finset Index} (n : 4 ≤ I.card) : prior I = univ := by
  rcases prior_size (show 0 < I.card by omega) with a|a
  · exact eq_of_subset_of_card_le (subset_univ _) (by rw [card_fin]; omega)
  · exact a

lemma cross_five {I J : Finset Index} (di : Disjoint I J) :
    I.card + J.card ≤ 5 := by
  rw [← card_union_of_disjoint di]
  simpa only [Index, Fintype.card_fin] using card_le_univ (I ∪ J)

omit [Fintype V] in
lemma Circuit.stop (cy : Circuit A f) (h : No4 A) (xy : A x y) :
    Disjoint (prior (ins A f x)) (outs A f y) := by
  apply disjoint_left.mpr
  intro k hk ho
  have g := memP.mp ho
  rcases (mem_filter.mp hk).2 with e|e
  · exact h.three (memI.mp e) xy g
  · exact h.four (cy k) (memI.mp e) xy g

omit [Fintype V] in
lemma Circuit.narrow (cy : Circuit A f) (h : No4 A) (xy : A x y)
    (n : 3 ≤ (ins A f x).card) : (outs A f y).card ≤ 1 := by
  have w := cross_five (cy.stop h xy)
  have := prior_four n
  omega

lemma Solid.hasCircuit (so : Solid A M) (h : No4 A) (sx : S ⊆ M) (ne : S.Nonempty)
    (grow : ∀ x ∈ S, ∃ y ∈ S, A x y) :
    ∃ f : Index → V, Circuit A f ∧ ∀ i, f i ∈ S := by
  let G := fun x y : S => A x.val y.val
  have le : IndepLe G 2 := by
    intro Z hz
    have db : Ind A (Z.image Subtype.val) := by
      intro u hu v hv d
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      exact hz _ hi _ hj (fun e => d (e ▸ rfl))
    have sub : Z.image Subtype.val ⊆ M := by
      intro v hv
      obtain ⟨y,_,rfl⟩ := mem_image.mp hv
      exact sx y.property
    rw [← card_image_of_injective Z (show Function.Injective (Subtype.val : ↥S → V) from
      Subtype.val_injective)]
    exact so _ sub db
  by_contra fail
  have ac : ∀ x n, 0 < n → ¬ Walk G n x x := by
    apply acyclic le
    intro x n hp hn walk
    by_cases small : n ≤ 4
    · obtain ⟨g,g0,g1,e⟩ := walk
      exact h x.val _ hp small ⟨fun i => (g i).val,congrArg Subtype.val g0,
        congrArg Subtype.val g1,e⟩
    have nn : n=5 := by omega
    subst n
    obtain ⟨g,g0,g1,e⟩ := walk
    refine fail ⟨fun i => (g i.val).val,?_,fun i => (g i.val).property⟩
    intro i
    change G (g i.val) (g ((i.val + 1) % 5))
    by_cases bd : i.val+1 < 5
    · rw [Nat.mod_eq_of_lt bd]
      exact e _ i.isLt
    have eq : i.val + 1 = 5 := by omega
    have hh := e _ i.isLt
    rw [eq,g1] at hh
    rw [eq,Nat.mod_self,g0]
    exact hh
  obtain ⟨b,hb⟩ := ne
  obtain ⟨w,_,_,_,hw⟩ := smallSink le ac ⟨b,hb⟩
  obtain ⟨y,hy,e⟩ := grow _ w.property
  exact hw ⟨y,hy⟩ e

lemma Solid.polygon (so : Solid A M) (h : No4 A) (sx : X ⊆ M) (ne : X.Nonempty)
    (grow : ∀ x ∈ X, ∃ y ∈ X, A x y) :
    ∃ f : Index → V, Circuit A f ∧ (∀ i, f i ∈ X) ∧
      ∀ x ∈ X, (ins A f x).card ≤ 1 := by
  let L := X.powerset.filter (Shut A X)
  have lx : X ∈ L := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,ne,Subset.rfl,
    fun _ _ _ hy _ => hy⟩
  obtain ⟨S,ls,small⟩ := L.exists_min_image Finset.card ⟨_,lx⟩
  obtain ⟨sn,sub,sh⟩ := (mem_filter.mp ls).2
  have step (x : V) (hx : x ∈ S) : ∃ y ∈ S, A x y := by
    obtain ⟨y,hy,p⟩ := grow _ (sub hx)
    exact ⟨y,sh _ hx _ hy p,p⟩
  let K := univ.filter fun f : Index → V => Circuit A f ∧ ∀ i, f i ∈ S
  obtain ⟨l,hl,sl⟩ := so.hasCircuit h (sub.trans sx) sn step
  have lk : l ∈ K := mem_filter.mpr ⟨mem_univ _,hl,sl⟩
  obtain ⟨f,hf,min⟩ := K.exists_min_image (fun g => (bad A g X).card) ⟨_,lk⟩
  obtain ⟨cy,cf⟩ := (mem_filter.mp hf).2
  have fx (i : Index) := sub (cf i)
  have cnt {x : V} (hx : x ∈ bad A f X) : ∃ i, A (f i) x := by
    obtain ⟨i,hi⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp hx).2)
    exact ⟨i,memI.mp hi⟩
  have bs : bad A f X ⊆ S := by
    intro x hx
    obtain ⟨i,hi⟩ := cnt hx
    exact sh _ (cf i) _ (mem_filter.mp hx).1 hi
  have heavy {x : V} (hx : x ∈ bad A f X) : 3 ≤ (ins A f x).card := by
    obtain ⟨xm,p⟩ := mem_filter.mp hx
    have ne : ∀ i, x ≠ f i := by
      intro i eq
      rw [eq] at p
      exact (cy.one h i).not_gt p
    have inc := so.touches cy h (fun i => sx (fx i)) (sx xm) ne
    by_contra! lo
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (outs A f x).card by omega)
    obtain ⟨_,pre,arr⟩ := cy.mixed h p (memP.mp hj)
    have rwf : A x (f (j-1+1)) := by
      rw [(show ∀ i : Index, i-1+1=i by decide) j]
      exact memP.mp hj
    have st := cy.step (i := j-1) pre rwf
    apply (cy.decrease h so sx fx xm p arr st).not_ge
    refine min _ (mem_filter.mpr ⟨mem_univ _,st,?_⟩)
    intro i
    unfold shift
    split
    · exact bs hx
    · exact cf i
  refine ⟨f,cy,fx,?_⟩
  intro x hx
  by_contra! n
  have hit : x ∈ bad A f X := mem_filter.mpr ⟨hx,n⟩
  have bx : bad A f X ⊆ X := filter_subset _ _
  have shut : Shut A X (bad A f X) := by
    refine ⟨⟨x,hit⟩,bx,?_⟩
    intro u hu v hv e
    have narrow := cy.narrow h e (heavy hu)
    have vn : ∀ i, v ≠ f i := by
      intro i eq
      have hhi := heavy hu
      rw [eq] at e
      have := (cy.mixed h (by omega : 2 ≤ (ins A f u).card) e).1
      omega
    have touch := so.touches cy h (fun k => sx (fx k)) (sx hv) vn
    exact mem_filter.mpr ⟨hv,by omega⟩
  have sz := small _ (mem_filter.mpr ⟨mem_powerset.mpr bx,shut⟩)
  have eq := eq_of_subset_of_card_le bs sz
  have large := heavy (show f 0 ∈ bad A f X from eq.symm ▸ cf 0)
  have := cy.one h 0
  omega

def away (A : V → V → Prop) (b : V) : Finset V :=
  univ.filter fun x => x ≠ b ∧ ¬ A x b ∧ ¬ A b x

lemma memN : x ∈ away A b ↔ x ≠ b ∧ ¬ A x b ∧ ¬ A b x := by simp [away]

lemma Core.awaySolid (g : Core A r) (b : V) : Solid A (away A b) := by
  have q : Quiet A {b} (away A b) := by
    refine ⟨single _ _,?_⟩
    intro y hy x hx
    obtain rfl := mem_singleton.mp hy
    obtain ⟨a,t,u⟩ := memN.mp hx
    exact ⟨a.symm,u,t⟩
  intro S sub i
  obtain ⟨v,e⟩ := q.fuse sub i
  rw [card_singleton] at e
  have := g.ind _ v
  omega

/-! Suppose X has no independent triple and its successors stay in M,
where |M| ≤ 2r and |M ∖ X| < r. Choose a directed pentagon in X as above.
The elements of M receiving at least three edges from the pentagon are
called high. Their successors outside M form a transitive clique. We
consider this clique and the vertices outside M reached by all of it.
The two resulting bounds force 43|X| ≤ 29r. -/

structure Horizon (A : V → V → Prop) [Fintype V] (r : ℕ) (M X : Finset V) (f : Index → V) : Prop
    extends Core A r where
  inc : X ⊆ M
  send : ∀ {x}, x ∈ X → out A x ⊆ M
  solid : Solid A X
  few : M.card ≤ 2*r
  interiorLarge : M.card < X.card + r
  cy : Circuit A f
  sub : ∀ i, f i ∈ X
  bound : ∀ x ∈ X, (ins A f x).card ≤ 1

lemma Core.horizon (g : Core A r) (sub : X ⊆ M) (ne : X.Nonempty)
    (send : ∀ {x}, x ∈ X → out A x ⊆ M) (so : Solid A X)
    (few : M.card ≤ 2*r) (lt : M.card < X.card + r) :
    ∃ f : Index → V, Horizon A r M X f := by
  have grow (x : V) (hx : x ∈ X) : ∃ y ∈ X, A x y := by
    by_contra! h
    have d : Disjoint (out A x) X := disjoint_left.mpr fun y hy e => h _ e (memO.mp hy)
    have le := card_le_card (union_subset (send hx) sub)
    rw [card_union_of_disjoint d] at le
    have := g.deg x
    omega
  obtain ⟨k,cy,cf,bd⟩ := so.polygon g.no Subset.rfl ne grow
  exact ⟨k,g,sub,send,so,few,lt,cy,cf,bd⟩

def high (A : V → V → Prop) (M : Finset V) (f : Index → V) :=
  M.filter fun x => 3 ≤ (ins A f x).card

def restM (A : V → V → Prop) (M X : Finset V) (f : Index → V) :=
  M \ (X ∪ high A M f)

def gates (A : V → V → Prop) (M : Finset V) (f : Index → V) :=
  (univ \ M).filter fun t => ∃ y ∈ high A M f, A y t

def strong (A : V → V → Prop) (M : Finset V) (f : Index → V) :=
  (high A M f).filter fun w => 4 ≤ (ins A f w).card

def weak (A : V → V → Prop) (M X : Finset V) (f : Index → V) :=
  (restM A M X f).filter fun w =>
    (ins A f w).card ≤ 1 ∧ ∀ u ∈ strong A M f, ¬ A u w

def bare (A : V → V → Prop) (M X : Finset V) (f : Index → V) :=
  (X.filter fun w => (ins A f w).card = 0).filter fun w => Disjoint (out A w) (high A M f)

namespace Horizon
variable (D : Horizon A r M X f)
include D

lemma members (i : Index) : f i ∈ M := D.inc (D.sub i)

lemma high_dis : Disjoint (X) (high A M f) := by
  refine disjoint_left.mpr fun u hu hv => ?_
  have := D.bound _ hu
  have := (mem_filter.mp hv).2
  omega

lemma parts : X.card + (high A M f).card + (restM A M X f).card = M.card := by
  have sub : X ∪ high A M f ⊆ M := union_subset D.inc (filter_subset _ _)
  rw [← card_union_of_disjoint D.high_dis]
  unfold restM
  rw [card_sdiff_of_subset sub]
  have := card_le_card sub
  omega

lemma high_avoids (hy : y ∈ high A M f) : Disjoint (out A y) (X) := by
  obtain ⟨_,major⟩ := mem_filter.mp hy
  refine disjoint_left.mpr fun x hx hy => ?_
  have lo := D.bound x hy
  have e := memO.mp hx
  have hn : ∀ i, x ≠ f i := by
    intro i eq
    rw [eq] at e
    have := (D.cy.mixed D.no (by omega : 2 ≤ (ins A f y).card) e).1
    omega
  have := D.solid.touches D.cy D.no D.sub hy hn
  have := D.cy.narrow D.no e major
  omega

lemma exterior (h : Disjoint (out A y) X) : ∃ z ∉ M, A y z := by
  by_contra! no
  have sub : out A y ⊆ M := by
    intro z hz
    by_contra e
    exact no z e (memO.mp hz)
  have k := card_le_card (union_subset sub D.inc)
  rw [card_union_of_disjoint h] at k
  have := D.deg y
  have := D.interiorLarge
  omega

lemma escape (hy : y ∈ high A M f) : ∃ t ∈ gates A M f, A y t := by
  obtain ⟨t,ht,e⟩ := D.exterior (D.high_avoids hy)
  exact ⟨t,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ht⟩,y,hy,e⟩,e⟩

def hits (A : V → V → Prop) (f : Index → V) (J : Finset Index) (x : V) :=
  (J.filter fun i => A (f i) x).card

omit D [Fintype V] in
lemma hits_le (A : V → V → Prop) (f : Index → V) (J : Finset Index) (x : V) :
    hits A f J x ≤ (ins A f x).card :=
  card_le_card (fun _ hi => memI.mpr (mem_filter.mp hi).2)

lemma count (J : Finset Index) :
    J.card * r + (weak A M X f).card ≤ (∑ x ∈ X, hits A f J x) +
      (∑ x ∈ high A M f, hits A f J x) + 2 * (restM A M X f).card := by
  have lower : J.card * r ≤ ∑ x ∈ M, hits A f J x := by
    unfold hits
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ J, r := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rw [← card_filter]
        apply (D.deg _).trans
        refine card_le_card fun x hx => ?_
        exact mem_filter.mpr ⟨D.send (D.sub i) hx,memO.mp hx⟩
  have sub : X ∪ high A M f ⊆ M := union_subset D.inc (filter_subset _ _)
  rw [← sum_sdiff sub, sum_union D.high_dis] at lower
  let Z := restM A M X f
  let W := weak A M X f
  have wz : W ⊆ Z := filter_subset _ _
  have lo := sum_le_card_nsmul W (fun x => hits A f J x) 1 (fun x hx =>
    (hits_le _ _ _ _).trans (mem_filter.mp hx).2.1)
  have hi := sum_le_card_nsmul (Z \ W) (fun x => hits A f J x) 2 (by
    intro x hx
    obtain ⟨s,t⟩ := mem_sdiff.mp (mem_sdiff.mp hx).1
    have le : ¬ 3 ≤ (ins A f x).card :=
      fun h => t (mem_union_right _ (mem_filter.mpr ⟨s,h⟩))
    exact (hits_le _ _ _ _).trans (by omega))
  rw [smul_eq_mul,card_sdiff_of_subset wz] at hi
  rw [smul_eq_mul] at lo
  have cnt := sum_sdiff (f := fun x => hits A f J x) wz
  have := card_le_card wz
  unfold W Z restM at *
  omega

omit D [Fintype V] in
lemma limit (A : V → V → Prop) (f : Index → V) (J : Finset Index) (S : Finset V) :
    ∑ x ∈ S, hits A f J x ≤ S.card * J.card := by
  simpa only [smul_eq_mul] using sum_le_card_nsmul S (fun x => hits A f J x) J.card
    (fun _ _ => card_filter_le _ _)

lemma countX (J : Finset Index) {B : Finset V} (sub : B ⊆ X)
    (off : ∀ x ∈ B, ∀ i ∈ J, ¬ A (f i) x) :
    (∑ x ∈ X, hits A f J x) + B.card ≤ X.card := by
  have sm := sum_le_card_nsmul (X \ B) (fun x => hits A f J x) 1 (fun x hx =>
    (hits_le _ _ _ _).trans (D.bound x (mem_sdiff.mp hx).1))
  have z : ∑ x ∈ B, hits A f J x = 0 := by
    refine sum_eq_zero fun x hx => card_eq_zero.mpr (eq_empty_of_forall_notMem ?_)
    intro i hi
    obtain ⟨k,e⟩ := mem_filter.mp hi
    exact off _ hx _ k e
  rw [← sum_sdiff sub, z]
  rw [smul_eq_mul, card_sdiff_of_subset sub] at sm
  have := card_le_card sub
  omega

lemma fourHit : ∃ y ∈ high A M f, 4 ≤ (ins A f y).card := by
  by_contra! no
  have le := D.count univ
  have hi := sum_le_card_nsmul (high A M f) (fun x => hits A f univ x) 3
    (fun x hx => (hits_le _ _ _ _).trans (Nat.le_of_lt_succ (no x hx)))
  have lo := D.countX univ (empty_subset _) (by simp)
  rw [card_empty] at lo
  rw [card_fin] at le
  rw [smul_eq_mul] at hi
  have := D.parts
  have := D.few
  have := D.interiorLarge
  omega

lemma firstCount :
    5*r + (bare A M X f).card + (weak A M X f).card ≤
      X.card + 5*(high A M f).card + 2*(restM A M X f).card := by
  have le := D.count univ
  have hi := limit A f univ (high A M f)
  rw [card_fin] at le hi
  have sub : bare A M X f ⊆ X := (filter_subset _ _).trans (filter_subset _ _)
  have lo := D.countX univ sub (by
    intro x hx i _ e
    have p := (mem_filter.mp (mem_filter.mp hx).1).2
    have pos := card_pos.mpr (show (ins A f x).Nonempty from ⟨i,memI.mpr e⟩)
    omega)
  omega

lemma gateCount :
    100*r ≤ 100*(restM A M X f).card + 29*(high A M f).card + 100*(gates A M f).card := by
  obtain ⟨y,hy,_⟩ := D.fourHit
  obtain ⟨x,hx,l⟩ := D.no.density (show (high A M f).Nonempty from ⟨_,hy⟩)
  have sub : out A x ⊆ restM A M X f ∪ (out A x ∩ high A M f) ∪ gates A M f := by
    intro z hz
    by_cases v : z ∈ M
    swap
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,v⟩,x,hx,memO.mp hz⟩)
    refine mem_union_left _ ?_
    by_cases hh : z ∈ high A M f
    · exact mem_union_right _ (mem_inter.mpr ⟨hz,hh⟩)
    refine mem_union_left _ (mem_sdiff.mpr ⟨v,?_⟩)
    exact fun h => disjoint_left.mp (D.high_avoids hx) hz ((mem_union.mp h).resolve_right hh)
  have bnd := ((D.deg x).trans (card_le_card sub)).trans (card_union_le _ _)
  have := card_union_le (restM A M X f) (out A x ∩ high A M f)
  omega

lemma bareCount : (bare A M X f).card = 0 ∨ 71*(bare A M X f).card + 100*r ≤
    100*X.card + 100*(restM A M X f).card := by
  by_cases ne : (bare A M X f).Nonempty
  · right
    obtain ⟨x,hx,d⟩ := D.no.density ne
    have sub : bare A M X f ⊆ X := (filter_subset _ _).trans (filter_subset _ _)
    have sub' : out A x ⊆ X ∪ restM A M X f := by
      intro y hy
      by_cases inx : y ∈ X
      · exact mem_union_left _ inx
      have no := disjoint_left.mp (mem_filter.mp hx).2 hy
      exact mem_union_right _ (mem_sdiff.mpr ⟨D.send (sub hx) hy,
        by simpa only [mem_union,not_or] using And.intro inx no⟩)
    have bnd := card_le_card (union_subset sub' (sub.trans (subset_union_left (s₁ := X)
      (s₂ := restM A M X f))))
    have tot := card_union_add_card_inter (out A x) (bare A M X f)
    have := card_union_le (X) (restM A M X f)
    have := D.deg x
    omega
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
  have := D.parts
  have := D.interiorLarge
  omega

lemma closeArc (hx : x ∈ X) (e : A (f i) x) :
    (x = f (i+1) ∨ A x (f (i+1))) ∧ A x (f (i+1+1)) := by
  by_cases v : ∃ j, x=f j
  · obtain ⟨j,rfl⟩ := v
    rw [D.cy.only D.no e]
    exact ⟨.inl rfl,D.cy _⟩
  push Not at v
  have l := D.solid.touches D.cy D.no D.sub hx v
  have bound := D.bound _ hx
  have sub : outs A f x ⊆ {i+1,i+1+1} := by
    intro k hk
    simpa only [mem_insert,mem_singleton] using D.cy.next D.no e (memP.mp hk)
  have eq := eq_of_subset_of_card_le sub (card_le_two.trans (by omega))
  exact ⟨.inr (memP.mp (by rw [eq]; simp)),memP.mp (by rw [eq]; simp)⟩

lemma blockThree (e : A (f i) y) (u : A y x) (hx : x ∈ X)
    (j : Index) (jj : j ∈ ({i-1,i-1-1,i-1-1-1} : Finset Index)) : ¬ A (f j) x := by
  intro k
  obtain ⟨left,right⟩ := D.closeArc hx k
  simp only [mem_insert,mem_singleton] at jj
  rcases jj with rfl|rfl|rfl
  · rw [(show ∀ a : Index, a-1+1=a by decide) i] at left
    rcases left with rfl|b
    · exact D.no.two e u
    · exact D.no.three e u b
  · rw [(show ∀ a : Index, a-1-1+1+1=a by decide) i] at right
    exact D.no.three e u right
  · rw [(show ∀ a : Index, a-1-1-1+1+1=a-1 by decide) i] at right
    have step : A (f (i-1)) (f i) := by
      simpa only [(show ∀ a : Index, a-1+1=a by decide) i] using D.cy (i-1)
    exact D.no.four e u right step

lemma mustHit (e : A (f i) y) (sub : out A y ⊆ M) :
    ¬ Disjoint (out A y) (high A M f) := by
  intro dis
  let J : Finset Index := {i-1,i-1-1,i-1-1-1}
  have three : J.card = 3 := by
    have sz : ∀ k : Index, ({k-1,k-1-1,k-1-1-1} : Finset Index).card = 3 := by decide
    exact sz i
  have b₁ := D.count J
  have b₂ := limit A f J (high A M f)
  have b₃ := D.countX J (inter_subset_right (s₁ := out A y) (s₂ := X))
    (by intro x hx; exact D.blockThree e (memO.mp (mem_inter.mp hx).1) (mem_inter.mp hx).2)
  rw [three] at b₁ b₂
  have covering : out A y ⊆ (out A y ∩ X) ∪ restM A M X f := by
    intro w hw
    by_cases k : w ∈ X
    · exact mem_union_left _ (mem_inter.mpr ⟨hw,k⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨sub hw,fun h => disjoint_left.mp dis hw
      ((mem_union.mp h).resolve_left k)⟩)
  have le := ((D.deg y).trans (card_le_card covering)).trans (card_union_le _ _)
  have := D.parts
  have := D.few
  have := D.interiorLarge
  omega

def misses (A : V → V → Prop) (f : Index → V) (x : V) : Finset Index :=
  univ.filter fun i => ¬ A x (f i)

omit D [Fintype V] in
lemma memMiss : i ∈ misses A f x ↔ ¬ A x (f i) := by simp [misses]

lemma adjacent (hx : x ∉ M) (hy : y ∉ M) (d : x ≠ y)
    (n : 3 ≤ (misses A f x ∩ misses A f y).card) : A x y ∨ A y x := by
  obtain ⟨i,hi,j,hj,dij,u,v⟩ := D.cy.pair D.no n
  have sep : Apart A {x,y} {f i,f j} := by
    intro a ha w hw
    have aa : a ∉ M := by
      rcases mem_insert.mp ha with rfl|e
      · exact hx
      · rwa [mem_singleton.mp e]
    have pre (k : Index) (hk : k ∈ misses A f x ∩ misses A f y) :
        a ≠ f k ∧ ¬ A a (f k) ∧ ¬ A (f k) a := by
      refine ⟨by rintro rfl; exact aa (D.members _),?_,
        fun e => aa (D.send (D.sub k) (memO.mpr e))⟩
      obtain ⟨s,t⟩ := mem_inter.mp hk
      rcases mem_insert.mp ha with rfl|eq
      · exact memMiss.mp s
      · rw [mem_singleton.mp eq]
        exact memMiss.mp t
    rcases mem_insert.mp hw with rfl|eq
    · exact pre i hi
    · rw [mem_singleton.mp eq]
      exact pre j hj
  rcases sep.dichotomy D.ind with cl|cl
  · exact cl x (by simp) y (by simp) d
  · exact ((cl _ (mem_insert_self _ _) _ (mem_insert_of_mem (mem_singleton_self _)) dij).elim u v).elim

omit D [Fintype V] in
lemma common {I J : Finset Index} (n : 4 ≤ I.card) (m : 4 ≤ J.card) :
    3 ≤ (I ∩ J).card := by
  have h := card_union_add_card_inter I J
  have l : (I ∪ J).card ≤ 5 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  omega

lemma gateMany (hx : x ∈ gates A M f) : 4 ≤ (misses A f x).card := by
  obtain ⟨_,y,hy,e⟩ := mem_filter.mp hx
  apply (prior_four (mem_filter.mp hy).2).trans
  apply card_le_card
  intro i hi
  exact memMiss.mpr fun a => disjoint_left.mp (D.cy.stop D.no e) hi (memP.mpr a)

lemma gateClique : Clique A (gates A M f) := by
  intro x hx y hy d
  exact D.adjacent ((mem_sdiff.mp (mem_filter.mp hx).1).2) ((mem_sdiff.mp (mem_filter.mp hy).1).2) d
    (common (D.gateMany hx) (D.gateMany hy))

lemma gateFull : ∃ t ∈ gates A M f, misses A f t = univ := by
  obtain ⟨y,hy,n⟩ := D.fourHit
  obtain ⟨t,ht,e⟩ := D.escape hy
  refine ⟨t,ht,eq_univ_of_forall fun i => memMiss.mpr fun a => ?_⟩
  exact disjoint_left.mp (D.cy.stop D.no e) (by rw [prior_all n]; exact mem_univ _)
    (memP.mpr a)

lemma chainMiss {u : V} (uy : A u x) (xy : A x y) :
    ins A f u ⊆ misses A f y := by
  intro i hi
  exact memMiss.mpr (D.no.four (memI.mp hi) uy xy)

lemma secondCount :
    5*r + (bare A M X f).card + (weak A M X f).card ≤ X.card +
      3*(high A M f).card + 2*(strong A M f).card + 2*(restM A M X f).card := by
  have le := D.count univ
  have hi := limit A f univ (strong A M f)
  rw [card_fin] at le hi
  have sub : bare A M X f ⊆ X := (filter_subset _ _).trans (filter_subset _ _)
  have lo := D.countX univ sub (by
    intro x hx i _ e
    have p := (mem_filter.mp (mem_filter.mp hx).1).2
    have pos := card_pos.mpr (show (ins A f x).Nonempty from ⟨i,memI.mpr e⟩)
    omega)
  have ss : strong A M f ⊆ high A M f := filter_subset _ _
  have cnt := sum_sdiff (f := fun x => hits A f univ x) ss
  have bnd := sum_le_card_nsmul (high A M f \ strong A M f) (fun x => hits A f univ x) 3
    (fun x hx => by
      obtain ⟨xg,xs⟩ := mem_sdiff.mp hx
      have low : ¬ 4 ≤ (ins A f x).card := fun n => xs (mem_filter.mpr ⟨xg,n⟩)
      exact (hits_le _ _ _ _).trans (by omega))
  rw [smul_eq_mul,card_sdiff_of_subset ss] at bnd
  have := card_le_card ss
  omega

lemma strongCount :
    100*r + 71*(strong A M f).card + 100*(weak A M X f).card ≤
      100*(high A M f).card + 100*(restM A M X f).card + 100*(gates A M f).card := by
  obtain ⟨y,hy,n⟩ := D.fourHit
  have sy : y ∈ strong A M f := mem_filter.mpr ⟨hy,n⟩
  obtain ⟨x,hx,lo⟩ := D.no.density (show (strong A M f).Nonempty from ⟨_,sy⟩)
  have xh := (mem_filter.mp hx).1
  have sub : out A x ∪ strong A M f ⊆
      high A M f ∪ (restM A M X f \ weak A M X f) ∪ gates A M f := by
    intro z hz
    rcases mem_union.mp hz with p|p
    · have xz := memO.mp p
      by_cases zm : z ∈ M
      · apply mem_union_left
        by_cases h : z ∈ high A M f
        · exact mem_union_left _ h
        have zr : z ∈ restM A M X f := by
          refine mem_sdiff.mpr ⟨zm,fun hi => ?_⟩
          exact disjoint_left.mp (D.high_avoids xh) p ((mem_union.mp hi).resolve_right h)
        exact mem_union_right _ (mem_sdiff.mpr ⟨zr,fun k => (mem_filter.mp k).2.2 _ hx xz⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,zm⟩,x,xh,xz⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mp p).1)
  have le := (card_le_card sub).trans (card_union_le _ _)
  have bnd := card_union_le (high A M f) (restM A M X f \ weak A M X f)
  have ss : weak A M X f ⊆ restM A M X f := filter_subset _ _
  rw [card_sdiff_of_subset ss] at bnd
  have := card_le_card ss
  have := card_union_add_card_inter (out A x) (strong A M f)
  have := D.deg x
  omega

lemma twoStep (hu : x ∈ strong A M f) (e : A x y) : Disjoint (out A y) X := by
  refine disjoint_left.mpr fun z hz zx => ?_
  have n := (mem_filter.mp hu).2
  have yz := memO.mp hz
  have ext : ∀ i, z ≠ f i := by
    intro i eq
    apply disjoint_left.mp (D.cy.stop D.no e) (show i ∈ prior (ins A f x) by
      rw [prior_all n]; exact mem_univ _)
    exact memP.mpr (eq ▸ yz)
  have large := D.solid.touches D.cy D.no D.sub zx ext
  have low := D.bound _ zx
  have d : Disjoint (ins A f x) (outs A f z) := by
    refine disjoint_left.mpr fun i hi h => ?_
    exact D.no.four (memI.mp hi) e yz (memP.mp h)
  have := cross_five d
  omega

lemma rich {w : V} (hw : w ∈ restM A M X f) (n : w ∉ weak A M X f)
    (dis : Disjoint (out A w) (high A M f)) :
    ∃ z ∉ M, A w z ∧ 3 ≤ (misses A f z).card := by
  by_cases k : (ins A f w).card ≤ 1
  · have bad : ¬ ∀ u ∈ strong A M f, ¬ A u w := fun h => n (mem_filter.mpr ⟨hw,k,h⟩)
    push Not at bad
    obtain ⟨u,hu,e⟩ := bad
    obtain ⟨z,hz,wz⟩ := D.exterior (D.twoStep hu e)
    have reach := card_le_card (D.chainMiss e wz)
    have := (mem_filter.mp hu).2
    exact ⟨z,hz,wz,by omega⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (ins A f w).card by omega)
  have fail : ¬ out A w ⊆ M := fun sub => D.mustHit (memI.mp hi) sub dis
  obtain ⟨z,hz,zm⟩ := not_subset.mp fail
  have wz := memO.mp hz
  have sub : prior (ins A f w) ⊆ misses A f z :=
    fun i t => memMiss.mpr fun e => disjoint_left.mp (D.cy.stop D.no wz) t (memP.mpr e)
  refine ⟨z,zm,wz,le_trans ?_ (card_le_card sub)⟩
  rcases prior_size (show 0 < (ins A f w).card by omega) with h|h
  · omega
  · rw [h,card_fin]; decide

/-- Exterior vertices after all the gates. -/
def remote (A : V → V → Prop) (M : Finset V) (f : Index → V) :=
  (univ \ M).filter fun x => ∀ t ∈ gates A M f, A t x

omit D in
lemma gate_out (hx : x ∈ gates A M f) : x ∉ M :=
  (mem_sdiff.mp (mem_filter.mp hx).1).2

omit D in
lemma remote_out (hx : x ∈ remote A M f) : x ∉ M :=
  (mem_sdiff.mp (mem_filter.mp hx).1).2

lemma follows (hy : y ∉ M) (after : ∀ t ∈ gates A M f, t ≠ y ∧ ¬ A y t)
    (le : 3 ≤ (misses A f y).card) : y ∈ remote A M f := by
  obtain ⟨u,hu,h4⟩ := D.fourHit
  obtain ⟨s,hs,us⟩ := D.escape hu
  have fs : misses A f s = univ := by
    refine eq_univ_of_forall fun k => memMiss.mpr fun e => ?_
    exact disjoint_left.mp (D.cy.stop D.no us) (by rw [prior_all h4]; exact mem_univ _)
      (memP.mpr e)
  have sy := (D.adjacent (gate_out hs) hy (after s hs).1
    (by rwa [fs,univ_inter])).resolve_right (after s hs).2
  have four := h4.trans (card_le_card (D.chainMiss us sy))
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,fun t ht => ?_⟩
  exact (D.adjacent (gate_out ht) hy (after _ ht).1 (common (D.gateMany ht) four)).resolve_right
    (after _ ht).2

lemma goRemote (hx : x ∈ gates A M f) (last : ∀ t ∈ gates A M f, t ≠ x → A t x)
    (xy : A x y) (hy : y ∉ M) : y ∈ remote A M f := by
  obtain ⟨_,u,hu,ux⟩ := mem_filter.mp hx
  refine D.follows hy ?_ ((mem_filter.mp hu).2.trans (card_le_card (D.chainMiss ux xy)))
  intro t ht
  by_cases e : t=x
  · subst t
    exact ⟨by rintro rfl; exact D.no.loop _ xy,D.no.two xy⟩
  have tx := last _ ht e
  exact ⟨by rintro rfl; exact D.no.two tx xy,D.no.three tx xy⟩

lemma remoteClique : Clique A (remote A M f) := by
  intro x hx y hy d
  obtain ⟨u,hu,h4⟩ := D.fourHit
  obtain ⟨s,hs,us⟩ := D.escape hu
  have p := h4.trans (card_le_card (D.chainMiss us ((mem_filter.mp hx).2 _ hs)))
  have q := h4.trans (card_le_card (D.chainMiss us ((mem_filter.mp hy).2 _ hs)))
  exact D.adjacent (remote_out hx) (remote_out hy) d (common p q)

lemma gateExit (hx : x ∈ gates A M f) (last : ∀ y ∈ gates A M f, y ≠ x → A y x)
    (w : V) (xw : A x w) (wm : w ∈ M) :
    w ∈ restM A M X f := by
  obtain ⟨_,a,ha,ax⟩ := mem_filter.mp hx
  have few : (outs A f w).card ≤ 2 := by
    have off : Disjoint (ins A f a) (outs A f w) := by
      refine disjoint_left.mpr fun i hi hv => ?_
      exact D.no.four (memI.mp hi) ax xw (memP.mp hv)
    have := cross_five off
    have := (mem_filter.mp ha).2
    omega
  have wh : w ∉ high A M f := by
    intro k
    obtain ⟨z,hz,wz⟩ := D.escape k
    by_cases e : z=x
    · exact D.no.two xw (e ▸ wz)
    exact D.no.three xw wz (last _ hz e)
  have wc : w ∉ X := by
    intro wc
    have pos : 0 < (ins A f w).card := by
      by_cases n : ∀ k, w ≠ f k
      · have touch := D.solid.touches D.cy D.no D.sub wc n
        omega
      push Not at n
      obtain ⟨i,rfl⟩ := n
      have e : A (f (i-1)) (f i) := by
        simpa only [(show ∀ k : Index, k-1+1=k by decide) i] using D.cy (i-1)
      exact card_pos.mpr ⟨_,memI.mpr e⟩
    obtain ⟨i,hi⟩ := card_pos.mp pos
    apply D.mustHit (memI.mp hi) (D.send wc)
    refine disjoint_left.mpr fun u hu uh => ?_
    obtain ⟨z,hz,uz⟩ := D.escape uh
    by_cases e : z=x
    · exact D.no.three xw (memO.mp hu) (e ▸ uz)
    exact D.no.four xw (memO.mp hu) uz (last _ hz e)
  exact mem_sdiff.mpr ⟨wm,fun e => wh ((mem_union.mp e).resolve_left wc)⟩

lemma gateBound : r ≤ (remote A M f).card + (restM A M X f).card := by
  obtain ⟨s,hs,_⟩ := D.gateFull
  obtain ⟨x,hx,ls⟩ := D.no.sink D.gateClique ⟨_,hs⟩
  have sub : out A x ⊆ remote A M f ∪ restM A M X f := by
    intro w hw
    by_cases wm : w ∈ M
    · exact mem_union_right _ (D.gateExit hx ls w (memO.mp hw) wm)
    · exact mem_union_left _ (D.goRemote hx ls (memO.mp hw) wm)
  exact ((D.deg x).trans (card_le_card sub)).trans (card_union_le _ _)

lemma remoteExit (hx : x ∈ remote A M f) (last : ∀ y ∈ remote A M f, y ≠ x → A y x)
    (e : A x y) (ym : y ∈ M) :
    y ∈ bare A M X f ∪ weak A M X f := by
  have dis : Disjoint (out A y) (high A M f) := by
    refine disjoint_left.mpr fun z hz h => ?_
    obtain ⟨u,hu,zu⟩ := D.escape h
    exact D.no.four e (memO.mp hz) zu ((mem_filter.mp hx).2 _ hu)
  by_cases k : y ∈ X
  · apply mem_union_left
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨k,?_⟩,dis⟩
    by_contra! nz
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero nz)
    exact D.mustHit (memI.mp hi) (D.send k) dis
  have nh : y ∉ high A M f := by
    intro h
    obtain ⟨u,hu,yu⟩ := D.escape h
    exact D.no.three e yu ((mem_filter.mp hx).2 _ hu)
  have yr : y ∈ restM A M X f := mem_sdiff.mpr ⟨ym,fun h => nh ((mem_union.mp h).resolve_left k)⟩
  apply mem_union_right
  by_contra bad
  obtain ⟨u,um,yu,n⟩ := D.rich yr bad dis
  have far : u ∈ remote A M f := by
    refine D.follows um ?_ n
    intro t ht
    have tx := (mem_filter.mp hx).2 _ ht
    exact ⟨by rintro rfl; exact D.no.three tx e yu,D.no.four tx e yu⟩
  exact D.no.three e yu (last _ far (by rintro rfl; exact D.no.two e yu))

lemma remoteBound :
    r + M.card + (remote A M f).card + (gates A M f).card ≤
      Fintype.card V + (bare A M X f).card + (weak A M X f).card := by
  have ne : (remote A M f).Nonempty := by
    have := D.gateBound
    have := D.interiorLarge
    have := D.parts
    exact card_pos.mp (by omega)
  obtain ⟨x,hx,ls⟩ := D.no.sink D.remoteClique ne
  let H := M ∪ remote A M f ∪ gates A M f
  have d : Disjoint M (remote A M f) := disjoint_left.mpr fun _ m u => remote_out u m
  have d' : Disjoint (M ∪ remote A M f) (gates A M f) := by
    refine disjoint_left.mpr fun u hu ug => ?_
    rcases mem_union.mp hu with e|e
    · exact gate_out ug e
    · exact D.no.loop _ ((mem_filter.mp e).2 _ ug)
  have sub : out A x ⊆ (univ \ H) ∪ (bare A M X f ∪ weak A M X f) := by
    intro y hy
    have e := memO.mp hy
    by_cases yM : y ∈ M
    · exact mem_union_right _ (D.remoteExit hx ls e yM)
    refine mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,fun m => ?_⟩)
    rcases mem_union.mp m with p|p
    · have k := (mem_union.mp p).resolve_left yM
      exact D.no.two e (ls _ k (by rintro rfl; exact D.no.loop _ e))
    · exact D.no.two e ((mem_filter.mp hx).2 _ p)
  have le := ((D.deg x).trans (card_le_card sub)).trans (card_union_le _ _)
  have h := card_le_univ H
  rw [card_sdiff_of_subset (subset_univ H),card_univ] at le
  have := card_union_le (bare A M X f) (weak A M X f)
  unfold H at h le
  rw [card_union_of_disjoint d',card_union_of_disjoint d] at h le
  omega

omit D [Fintype V] in
private lemma accounting (r x s z w a g t : ℕ) (sm : x+s+z ≤ 2*r) (n : s+z < r) (hg : g ≤ s) (large : 87*r < 129*x)
    (cnt : 5*r + a + w ≤ x + 5*s + 2*z)
    (cnt' : 5*r + a + w ≤ x + 3*s + 2*g + 2*z)
    (q : a=0 ∨ 71*a + 100*r ≤ 100*x + 100*z)
    (gate : 100*r ≤ 100*z + 29*s + 100*t)
    (tight : 100*r + 71*g + 100*w ≤ 100*s + 100*z + 100*t)
    (sum : x+s+t ≤ 2*r+a+w) : False := by
  omega

lemma impossible (large : 87*r < 129*X.card) : False := by
  have n : (strong A M f).card ≤ (high A M f).card := card_le_card (filter_subset _ _)
  have s := D.parts
  have := D.interiorLarge
  have := D.few
  refine accounting r X.card (high A M f).card (restM A M X f).card
    (weak A M X f).card (bare A M X f).card (strong A M f).card (gates A M f).card
    (by omega) (by omega) n large D.firstCount D.secondCount D.bareCount D.gateCount D.strongCount ?_
  have := D.remoteBound
  have := D.gateBound
  have := D.small
  omega

end Horizon

theorem Core.expands (g : Core A r) (sub : X ⊆ M) (large : 87*r < 129*X.card)
    (send : ∀ {x}, x ∈ X → out A x ⊆ M) (so : Solid A X) (few : M.card ≤ 2*r) :
    X.card + r ≤ M.card := by
  by_contra! h
  have ne : X.Nonempty := card_pos.mp (by omega)
  obtain ⟨_,D⟩ := g.horizon sub ne send so few h
  exact D.impossible large

end
end ShortCore
