import Mathlib
import Conjectures.TriangleLogSaving.Jy16.Collision

open Finset PositiveCollision

set_option maxHeartbeats 5000000 in
theorem Conjectures.TriangleLogSaving.Jy16 : (open scoped Classical in
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let test3 := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => (x ∈ U ↔ y ∉ U) ∧ (x ∈ U ↔ z ∉ U)).card
let full := fun (D : Finset ℕ) (H : Finset (Finset ℕ)) =>
  ∀ d : ℕ → ℝ, (∀ U ∈ H,
    (∑ x ∈ D, if x ∈ U then -d x else d x) = 0) → ∀ x ∈ D, d x = 0
let D := Finset.range 171
let rel : ℕ := 1947006162945369443858205634890126033527866820221024
let S := D.filter fun x => (rel / 2^x) % 2 = 1
let test4 := fun (H : Finset (Finset ℕ)) =>
  ∀ W ∈ D.powerset, W.card = 4 → ∀ E ∈ H,
    3 ≤ (W.filter fun x => ∃ U ∈ H.erase E,
      W ∩ U = {x} ∨ W \ U = {x}).card
∃ H : Finset (Finset ℕ), H ⊆ D.powerset ∧ H.card = 175 ∧
  (∀ U ∈ H, Even (U ∩ S).card) ∧ test3 D H ∧ test4 H ∧ (∀ E ∈ H, full D (H.erase E)) ∧
  ∃ w v : ℕ → ℝ, (∀ x ∈ D, 0 < w x ∧ 0 < v x) ∧
    (H.filter fun U => sq D U w ≠ sq D U v).card = 1) := by
  classical
  intro sq test3 full D rel S test4
  have sizeD : D.card = 171 := card_range _
  have sizeS : S.card = 80 := by unfold S D rel; decide +kernel
  have sd : S ⊆ D := filter_subset _ _
  have cs : core ⊆ S := by unfold S D rel; decide +kernel
  let T := D \ S
  have sizeT : T.card = 91 := by rw [show T = D \ S from rfl,card_sdiff_of_subset sd]; omega
  have ts : Disjoint T S := sdiff_disjoint
  have td : T ⊆ D := sdiff_subset
  obtain ⟨F,hf⟩ := pack (S \ core) 4 15 ⟨extra,⟨large,large_design⟩,extra_size⟩
    (by rw [card_sdiff_of_subset cs,sizeS,core_size])
  obtain ⟨G,hg⟩ := pack T 6 13 ⟨core,⟨base,base_design⟩,core_size⟩ (by omega)
  let B := F ∪ base
  have hb : Design S B := by
    have h := hf.join base_design (show Disjoint (S \ core) core from sdiff_disjoint)
    rw [sdiff_union_of_subset cs] at h
    exact h
  let R := G ∪ B
  have hr : Design D R := by
    have h := hg.join hb ts
    rw [show T ∪ S = D from sdiff_union_of_subset sd] at h
    exact h
  let J : Rows := {∅,D,S,T}
  let H := R ∪ J
  have rsub : R ⊆ H := subset_union_left
  have bsub : base ⊆ H := (show base ⊆ R from subset_union_right.trans subset_union_right).trans rsub
  have extras (U : Cut) (hu : U ∈ J) : U = ∅ ∨ U = D ∨ U = S ∨ U = T := by
    simpa only [J,mem_insert,mem_singleton] using hu
  have sub : H ⊆ D.powerset := by
    intro U hu
    apply mem_powerset.mpr
    rcases mem_union.mp hu with u|u
    · exact (hr.data U u).1
    rcases extras U u with rfl|rfl|rfl|rfl
    · exact empty_subset _
    · exact Subset.rfl
    · exact sd
    · exact td
  have hsize : H.card = 175 := by
    have dj : Disjoint R J := by
      refine disjoint_left.mpr fun U hu h => ?_
      have four := (hr.data U hu).2
      rcases extras U h with rfl|rfl|rfl|rfl <;> simp_all only [card_empty] <;> omega
    have eD : ∅ ≠ D := by intro h; have := congrArg card h; simp [sizeD] at this
    have eS : ∅ ≠ S := by intro h; have := congrArg card h; simp [sizeS] at this
    have eT : ∅ ≠ T := by intro h; have := congrArg card h; simp [sizeT] at this
    have ds : D ≠ S := fun h => by have := congrArg card h; omega
    have dt : D ≠ T := fun h => by have := congrArg card h; omega
    have st : S ≠ T := fun h => by have := congrArg card h; omega
    rw [show H = R ∪ J from rfl, card_union_of_disjoint dj,hr.size,sizeD]
    simp [J,eD,eS,eT,ds,dt,st]
  have parity (U : Cut) (hu : U ∈ H) : Even (U ∩ S).card := by
    rcases mem_union.mp hu with r|j
    · rcases mem_union.mp r with g|b
      · rw [disjoint_iff_inter_eq_empty.mp (ts.mono_left (hg.data U g).1)]; simp
      · rw [inter_eq_left.mpr (hb.data U b).1, (hb.data U b).2]; decide
    · rcases extras U j with rfl|rfl|rfl|rfl
      · simp
      · rw [inter_eq_right.mpr sd,sizeS]; decide
      · rw [inter_self,sizeS]; decide
      · rw [disjoint_iff_inter_eq_empty.mp ts]; simp
  have empty : ∅ ∈ H := mem_union_right _ (by simp [J])
  have allD : D ∈ H := mem_union_right _ (by simp [J])
  have hne : D ≠ ∅ := by simp [D]
  refine ⟨H,sub,hsize,parity,?_,?_,?_,?_⟩
  · exact fun x hx y _ z _ xy xz _ => triple hr rsub x hx y z xy xz
  · exact fun W hw size E _ => quadruple hr rsub W (mem_powerset.mp hw) size E
  · exact fun E _ => afterErase hr rsub empty allD hne E
  · apply collision sub bsub
    intro U hu
    rcases mem_union.mp hu with r|j
    · rcases mem_union.mp r with g|b
      · exact Or.inr (Or.inr (ts.symm.mono cs (hg.data U g).1))
      · rcases mem_union.mp b with u|u
        · exact Or.inr (Or.inr ((show Disjoint core (S \ core) from
            sdiff_disjoint.symm).mono_right (hf.data U u).1))
        · exact Or.inl u
    · rcases extras U j with rfl|rfl|rfl|rfl
      · exact Or.inr (Or.inr (by simp))
      · exact Or.inr (Or.inl (cs.trans sd))
      · exact Or.inr (Or.inl cs)
      · exact Or.inr (Or.inr (ts.symm.mono_left cs))
