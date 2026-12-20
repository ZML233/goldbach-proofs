import Mathlib

open Finset


theorem Conjectures.Goldbach.Hpz43vActive : (by
  classical
  exact
    ∀ (I E : Finset ℕ) (r : ℕ → ℚ) (w : ℕ → ℕ → ℚ) (k : ℕ),
      k ≤ E.card → (∀ i ∈ I, 0 ≤ r i ∧ ∀ e ∈ E, 0 ≤ w i e) →
      let M := fun (Q : Finset ℕ) (i : ℕ) => ∑ e ∈ E \ Q, w i e
      let W := fun Q : Finset ℕ => ∑ i ∈ I, min (r i) (M Q i)
      ∃ Q ∈ E.powersetCard k, ∃ U : Finset ℕ, U ⊆ I ∧
        (∀ B ∈ E.powersetCard k, W Q ≤ W B) ∧
        (∀ i ∈ U, M Q i ≤ r i) ∧ (∀ i ∈ I \ U, r i ≤ M Q i) ∧
        ∀ x ∈ Q, ∀ y ∈ E \ Q, (∑ i ∈ U, w i y) ≤ ∑ i ∈ U, w i x) := by
  classical
  intro I E r w k hk _ M W
  obtain ⟨Q,hQ,hmin⟩ := exists_min_image (E.powersetCard k) W (powersetCard_nonempty.mpr hk)
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hQ
  let U := I.filter (fun i => M Q i ≤ r i)
  refine ⟨Q,hQ,U,filter_subset _ _,hmin,fun i hi => (mem_filter.mp hi).2,?_,?_⟩
  · intro i hi
    obtain ⟨a,b⟩ := mem_sdiff.mp hi
    exact le_of_not_ge (fun c => b (mem_filter.mpr ⟨a,c⟩))
  intro x hx y hy
  obtain ⟨hye,hyq⟩ := mem_sdiff.mp hy
  let B := insert y (Q.erase x)
  have hb : B ∈ E.powersetCard k := by
    refine mem_powersetCard.mpr ⟨insert_subset hye ((erase_subset _ _).trans hsub), ?_⟩
    have hpos := card_pos.mpr (show Q.Nonempty from ⟨x,hx⟩)
    unfold B
    rw [card_insert_of_notMem (by simp [hyq]),card_erase_of_mem hx]
    omega
  have hswap (i) : M B i + w i y = M Q i + w i x := by
    have hd : insert y (E \ B) = insert x (E \ Q) := by
      have hxe := hsub hx
      ext z
      simp only [B,mem_insert,mem_sdiff,mem_erase]
      grind
    unfold M
    rw [add_comm, ← sum_insert (by simp [B] : y ∉ E \ B), hd,
        sum_insert (by simp [hx] : x ∉ E \ Q), add_comm]
  have bound : W B + (∑ i ∈ U, w i y) ≤ W Q + (∑ i ∈ U, w i x) := by
    unfold W U
    rw [sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases ha : M Q i ≤ r i
    · rw [if_pos ha, if_pos ha, min_eq_right ha, ← hswap]
      exact add_le_add (min_le_right _ _) le_rfl
    · rw [if_neg ha,if_neg ha,min_eq_left (le_of_not_ge ha)]
      exact add_le_add (min_le_left _ _) le_rfl
  linarith [hmin B hb]
