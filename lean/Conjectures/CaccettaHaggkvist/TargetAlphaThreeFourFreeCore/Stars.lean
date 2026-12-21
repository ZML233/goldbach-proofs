import Conjectures.CaccettaHaggkvist.HompeOddSinkTower
import Conjectures.CaccettaHaggkvist.IndependenceGirthAndSinkPath
import Conjectures.CaccettaHaggkvist.FourCycleDensityThreshold
-- SPDX-License-Identifier: Apache-2.0

/-!
Basic facts about a putative counterexample. Any induced transitive clique
has a sink. We also use the verified four-cycle density threshold on
arbitrary nonempty subsets.
-/

namespace ShortCore
open Finset OddTower
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {A : V → V → Prop} {r : ℕ}
variable {a b c d x y : V} {S T U : Finset V}

def No4 (A : V → V → Prop) : Prop :=
  ∀ x m, 0 < m → m ≤ 4 → ¬ Walk A m x x

structure Core (A : V → V → Prop) [Fintype V] (r : ℕ) : Prop where
  pos : 0 < r
  deg : ∀ x, r ≤ (out A x).card
  no : No4 A
  ind : IndepLe A 3
  small : Fintype.card V ≤ 4*r

def Clique (A : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → A x y ∨ A y x

def Apart (A : V → V → Prop) (S T : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ A x y ∧ ¬ A y x

section
omit [Fintype V]

lemma No4.loop (f : No4 A) (x : V) : ¬ A x x :=
  fun e => f x 1 (by decide) (by decide) (edge e)

lemma No4.two (f : No4 A) (e : A a b) : ¬ A b a :=
  fun h => f _ 2 (by decide) (by decide) ((edge e).join (edge h))

lemma No4.three (f : No4 A) (e : A a b) (g : A b c) : ¬ A c a :=
  fun h => f _ 3 (by decide) (by decide) (((edge e).join (edge g)).join (edge h))

lemma No4.four (f : No4 A) (e : A a b) (g : A b c) (h : A c d) : ¬ A d a :=
  fun i => f _ 4 (by decide) (by decide) ((((edge e).join (edge g)).join (edge h)).join (edge i))

lemma notClique (h : ¬ Clique A S) : ∃ U ⊆ S, Ind A U ∧ U.card = 2 := by
  unfold Clique at h
  push Not at h
  obtain ⟨x,hx,y,hy,n,e,g⟩ := h
  refine ⟨{x,y},by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption,?_,card_pair n⟩
  intro u hu v hv ne
  simp only [mem_insert,mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (ne rfl).elim
  · exact e
  · exact g
  · exact (ne rfl).elim

lemma Apart.dichotomy (h : Apart A S T) (ind : IndepLe A 3) :
    Clique A S ∨ Clique A T := by
  by_contra! n
  obtain ⟨X,hX,iX,cX⟩ := notClique n.1
  obtain ⟨Y,hY,iY,cY⟩ := notClique n.2
  have q : Quiet A X T := ⟨iX,fun x hx => h x (hX hx)⟩
  obtain ⟨hi,hc⟩ := q.fuse hY iY
  have := ind _ hi
  omega

end

lemma No4.sink (f : No4 A) (cl : Clique A S) (ne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, y ≠ x → A y x := by
  obtain ⟨x,hx,min⟩ := S.exists_min_image (fun v => (S ∩ out A v).card) ne
  refine ⟨x,hx,fun y hy ny => (cl y hy x hx ny).resolve_right ?_⟩
  intro e
  apply (not_lt_of_ge (min y hy))
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨zs,zout⟩ := mem_inter.mp hz
    have yz := memO.mp zout
    have nz : x ≠ z := by rintro rfl; exact f.two e yz
    exact mem_inter.mpr ⟨zs,memO.mpr ((cl x hx z zs nz).resolve_right (f.three e yz))⟩
  · intro h
    exact f.loop y (memO.mp (mem_inter.mp (h (mem_inter.mpr ⟨hy,memO.mpr e⟩))).2)

lemma No4.density (f : No4 A) (ne : S.Nonempty) :
    ∃ x ∈ S, 100 * (out A x ∩ S).card ≤ 29 * S.card := by
  obtain ⟨x,hx,min⟩ := S.exists_min_image (fun v => (out A v ∩ S).card) ne
  refine ⟨x,hx,?_⟩
  let G := fun a b : S => A a.val b.val
  let k := (out A x ∩ S).card
  have sub (m) (p : 0 < m) (h : m ≤ 4) (cy : Cycle G m) : False := by
    obtain ⟨a,g,ha,hb,hs⟩ := SinkPaths.close (A := G) (m := m) cy p
    exact f a.val m p h ⟨fun i => (g i).val,congrArg Subtype.val ha,congrArg Subtype.val hb,hs⟩
  have deg (a : S) : k ≤ (out G a).card := by
    have e : out A a.val ∩ S ⊆ (out G a).image Subtype.val := by
      intro y hy
      obtain ⟨g,h⟩ := mem_inter.mp hy
      exact mem_image.mpr ⟨⟨y,h⟩,memO.mpr (show G a ⟨y,h⟩ from (memO (A := A)).mp g),rfl⟩
    exact ((min _ a.property).trans (card_le_card e)).trans card_image_le
  change 100*k ≤ 29*S.card
  by_contra! h
  let _ : Nonempty (↥S) := ⟨⟨x,hx⟩⟩
  rcases Conjectures.CaccettaHaggkvist.FourCycleDensityThreshold S G k
    ⟨by omega,fun y => f.loop y.val,deg⟩ (by rw [Fintype.card_coe]; omega) with e|e|e
  · exact sub 2 (by decide) (by decide) e
  · exact sub 3 (by decide) (by decide) e
  · exact sub 4 (by decide) (by decide) e

def interior (A : V → V → Prop) (S : Finset V) : Finset V :=
  S.filter (fun x => out A x ⊆ S)

end
end ShortCore
