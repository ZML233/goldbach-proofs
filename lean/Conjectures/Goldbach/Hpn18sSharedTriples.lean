import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
open scoped BigOperators

theorem Conjectures.Goldbach.Hpn18sSharedTriples : by
  classical
  exact
    ∀ (I : Finset ℕ) (R : ℕ → Finset ℕ) (D : ℕ → Finset ℕ)
      (T : ℕ → Finset (Finset ℕ)) (w : ℕ → ℕ),
    let U := I.biUnion R
    let V := I.biUnion T
    let F := fun i => (R i).filter (fun r => (D r).card = 3)
    let b := fun t => ∑ i ∈ I.filter (fun i => t ∈ T i), w i
    (∀ i ∈ I, ∀ r ∈ F i, D r ∈ T i ∧ (∏ p ∈ D r, p) = r) →
    ∃ W ⊆ V, (∑ i ∈ I, w i * (F i).card) ≤ (∑ t ∈ W, b t) ∧
      ∀ t ∈ W, ∀ u ∈ W, t ≠ u → ∀ a ∈ (t ∩ u).powersetCard 2,
        2 ≤ (U.filter (fun r => a ⊆ D r)).card
:= by
  intro I R D T w
  dsimp only
  intro h
  let F := fun i => (R i).filter (fun r => (D r).card = 3)
  let W := I.biUnion fun i => (F i).image D
  have hW : ∀ t ∈ W, ∃ i ∈ I, ∃ r ∈ F i, D r = t := by
    intro t ht
    obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨r,hr,e⟩ := Finset.mem_image.mp ht
    exact ⟨i,hi,r,hr,e⟩
  refine ⟨W, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨i,hi,r,hr,rfl⟩ := hW t ht
    exact Finset.mem_biUnion.mpr ⟨i,hi,(h i hi r hr).1⟩
  · simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro i hi
    have hinj : Set.InjOn D (F i) := by
      intro x hx y hy e
      rw [← (h i hi x hx).2, ← (h i hi y hy).2, e]
    have hsub : (F i).image D ⊆ W.filter (fun t => t ∈ T i) := by
      intro t ht
      obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image.mpr ⟨r,hr,rfl⟩⟩,(h i hi r hr).1⟩
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [mul_comm (w i), ← Finset.card_image_of_injOn hinj]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
  · intro t ht u hu hne a ha
    obtain ⟨it,hit,rt,hrt,ert⟩ := hW t ht
    obtain ⟨iu,hiu,ru,hru,eru⟩ := hW u hu
    have hru_ne : rt ≠ ru := by
      intro e
      apply hne
      rw [← ert, ← eru, e]
    have hs := (Finset.mem_powersetCard.mp ha).1
    have rtMem : rt ∈ (I.biUnion R).filter (fun r => a ⊆ D r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨it,hit,(Finset.mem_filter.mp hrt).1⟩,
        ert ▸ hs.trans Finset.inter_subset_left⟩
    have ruMem : ru ∈ (I.biUnion R).filter (fun r => a ⊆ D r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨iu,hiu,(Finset.mem_filter.mp hru).1⟩,
        eru ▸ hs.trans Finset.inter_subset_right⟩
    exact Finset.one_lt_card.mpr ⟨rt,rtMem,ru,ruMem,hru_ne⟩

