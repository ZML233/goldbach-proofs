import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators

private def NestedLaw (I : Finset ℕ) (p : ℕ → ℝ) : Prop :=
  ∃ (C : Finset (Finset ℕ)) (w : Finset ℕ → ℝ),
    C.card ≤ I.card + 1 ∧ (∀ A ∈ C, A ⊆ I ∧ 0 < w A) ∧
    (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) ∧ (∑ A ∈ C, w A) = 1 ∧
    ∀ i ∈ I, (∑ A ∈ C, if i ∈ A then w A else 0) = p i

private theorem nestedAll (I : Finset ℕ) (p : ℕ → ℝ)
    (hp : ∀ i ∈ I, p i = 1) : NestedLaw I p := by
  refine ⟨{I}, fun _ => 1, by simp, ?_, ?_, by simp, ?_⟩
  · intro A hA
    have h : A = I := mem_singleton.mp hA
    subst A
    exact ⟨Subset.rfl, zero_lt_one⟩
  · intro A hA B hB
    rw [mem_singleton.mp hA, mem_singleton.mp hB]
    exact Or.inl Subset.rfl
  · intro i hi
    rw [sum_singleton, ite_eq_left hi, hp i hi]

private theorem nestedExtend {I K : Finset ℕ} {p q : ℕ → ℝ} {m : ℝ}
    (hK : K ⊂ I) (hm : 0 < m) (hm' : m < 1)
    (hin : ∀ i ∈ K, m + (1 - m) * q i = p i)
    (hout : ∀ i ∈ I, i ∉ K → p i = m)
    (hyp : NestedLaw K q) : NestedLaw I p := by
  obtain ⟨C, w, hc, hs, hchain, hmass, hq⟩ := hyp
  have hnot : I ∉ C := by
    intro h
    exact (not_le_of_gt hK) (hs I h).1
  let W : Finset ℕ → ℝ := fun A => if A = I then m else (1 - m) * w A
  have hW {A : Finset ℕ} (hA : A ∈ C) : W A = (1 - m) * w A := by
    have hne : A ≠ I := ne_of_mem_of_not_mem hA hnot
    simp [W, hne]
  have hWI : W I = m := by simp [W]
  have hsub {A : Finset ℕ} (hA : A ∈ C) : A ⊆ I := (hs A hA).1.trans hK.le
  have hcard := card_lt_card hK
  refine ⟨insert I C, W, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hnot]
    omega
  · intro A hA
    rcases mem_insert.mp hA with rfl | ha
    · exact ⟨Subset.rfl, hWI.symm ▸ hm⟩
    · exact ⟨hsub ha, hW ha ▸ mul_pos (sub_pos.mpr hm') (hs A ha).2⟩
  · intro A hA B hB
    rcases mem_insert.mp hA with rfl | ha
    · rcases mem_insert.mp hB with rfl | hb
      · exact Or.inl Subset.rfl
      · exact Or.inr (hsub hb)
    · rcases mem_insert.mp hB with rfl | hb
      · exact Or.inl (hsub ha)
      · exact hchain A ha B hb
  · rw [sum_insert hnot, hWI]
    calc
      m + ∑ A ∈ C, W A = m + ∑ A ∈ C, (1 - m) * w A := by
        congr 1
        exact sum_congr rfl fun A ha => hW ha
      _ = 1 := by rw [← mul_sum, hmass, mul_one]; linarith
  · intro i hi
    rw [sum_insert hnot, ite_eq_left hi, hWI]
    by_cases hik : i ∈ K
    · have hsum : (∑ A ∈ C, if i ∈ A then W A else 0) =
          ∑ A ∈ C, (1 - m) * (if i ∈ A then w A else 0) := by
        refine sum_congr rfl fun A ha => ?_
        by_cases hia : i ∈ A <;> simp [hia, hW ha]
      rw [hsum, ← mul_sum, hq i hik]
      exact hin i hik
    · have hzero : (∑ A ∈ C, if i ∈ A then W A else 0) = 0 := by
        refine sum_eq_zero fun A ha => ?_
        exact ite_eq_right fun hia => hik ((hs A ha).1 hia)
      rw [hzero, add_zero, hout i hi hik]

private theorem nestedEraseZero {I : Finset ℕ} {p : ℕ → ℝ} {a : ℕ} (_ha : a ∈ I)
    (hz : p a = 0) (hyp : NestedLaw (I.erase a) p) : NestedLaw I p := by
  obtain ⟨C, w, hc, hs, hchain, hmass, hq⟩ := hyp
  refine ⟨C, w, hc.trans (Nat.add_le_add_right (card_le_card (erase_subset _ _)) 1),
    fun A hA => ⟨(hs A hA).1.trans (erase_subset _ _), (hs A hA).2⟩,
    hchain, hmass, ?_⟩
  intro i hi
  by_cases he : i = a
  · subst i
    rw [hz]
    refine sum_eq_zero fun A hA => ?_
    exact ite_eq_right fun hia => notMem_erase a I ((hs A hA).1 hia)
  · exact hq i (mem_erase.mpr ⟨he, hi⟩)

private theorem nestedCore (I : Finset ℕ) :
    ∀ p : ℕ → ℝ, (∀ i ∈ I, 0 ≤ p i ∧ p i ≤ 1) → NestedLaw I p := by
  classical
  refine Finset.strongInductionOn I ?_
  intro I ih p hp
  by_cases hn : I.Nonempty
  · obtain ⟨a, ha, hmin⟩ := exists_min_image I p hn
    let K := I.erase a
    have hK : K ⊂ I := erase_ssubset ha
    by_cases hz : p a = 0
    · apply nestedEraseZero ha hz
      exact ih K hK p (fun i hi => hp i (mem_of_mem_erase hi))
    by_cases hone : p a = 1
    · apply nestedAll
      intro i hi
      have hi' := hmin i hi
      have hi'' := (hp i hi).2
      linarith
    have hm : 0 < p a := lt_of_le_of_ne (hp a ha).1 (Ne.symm hz)
    have hm' : p a < 1 := lt_of_le_of_ne (hp a ha).2 hone
    let q := fun i => (p i - p a) / (1 - p a)
    have hden : 0 < 1 - p a := sub_pos.mpr hm'
    have hq : ∀ i ∈ K, 0 ≤ q i ∧ q i ≤ 1 := by
      intro i hi
      have hi' := mem_of_mem_erase hi
      refine ⟨div_nonneg (sub_nonneg.mpr (hmin i hi')) hden.le, ?_⟩
      change (p i - p a) / (1 - p a) ≤ 1
      apply (div_le_iff₀ hden).mpr
      linarith [(hp i hi').2]
    apply nestedExtend hK hm hm' ?_ ?_ (ih K hK q hq)
    · intro i _
      change p a + (1 - p a) * ((p i - p a) / (1 - p a)) = p i
      rw [mul_div_cancel₀ _ (ne_of_gt hden)]
      linarith
    · intro i hi hik
      have : i = a := by
        by_contra hne
        exact hik (mem_erase.mpr ⟨hne, hi⟩)
      rw [this]
  · exact nestedAll I p fun i hi => (hn ⟨i, hi⟩).elim

theorem Conjectures.Goldbach.Hpz56sNested : (by
  classical
  exact
    ∀ (I : Finset ℕ) (p : ℕ → ℝ), (∀ i ∈ I, 0 ≤ p i ∧ p i ≤ 1) →
      ∃ (C : Finset (Finset ℕ)) (w : Finset ℕ → ℝ),
        C.card ≤ I.card + 1 ∧ (∀ A ∈ C, A ⊆ I ∧ 0 < w A) ∧
        (∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A) ∧ (∑ A ∈ C, w A) = 1 ∧
        ∀ i ∈ I, (∑ A ∈ C, if i ∈ A then w A else 0) = p i) := by
  intro I p hp
  exact nestedCore I p hp
