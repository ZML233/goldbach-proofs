import Mathlib
open Finset


theorem Conjectures.Goldbach.Hpz70aCuts : (by
  classical
  exact
    ∀ (n g R : ℕ) (A B : Option (Fin n) → Finset ℕ) (l h : Fin n → ℤ),
      (∀ i, l i ≤ h i) →
      let test := fun (S T : Finset (Option (Fin n))) (p r : ℕ) =>
        let z := (p : ℤ) - r
        g ≤ p ∧ r ≤ R ∧
        (∑ i ∈ S, i.elim p (fun j => (z - h j).toNat)) ≤ (S.biUnion A).card ∧
        (∑ i ∈ T, i.elim r (fun j => (l j - z).toNat)) ≤ (T.biUnion B).card
      (∀ S T, ∃ p r, test S T p r) → ∃ p r, ∀ S T, test S T p r) := by
  classical
  intro n g R A B l h _ test ht
  choose p r hp using ht
  let z := fun S T => (p S T : ℤ) - r S T
  have hm : ∀ S, ∃ T, ∀ U, z S U ≤ z S T := by
    intro S
    obtain ⟨T, _, hT⟩ := exists_max_image univ (z S) univ_nonempty
    exact ⟨T, fun U => hT U (mem_univ _)⟩
  choose t hmax using hm
  obtain ⟨s, _, hmin⟩ := exists_min_image univ (fun S => z S (t S)) univ_nonempty
  let a := z s (t s)
  have hg := (hp s (t s)).1
  have hr := (hp s (t s)).2.1
  refine ⟨max g a.toNat, ((g : ℤ) - a).toNat, ?_⟩
  intro S T
  have he : (↑(max g a.toNat) : ℤ) - ↑((g : ℤ) - a).toNat = a := by omega
  refine ⟨le_max_left _ _, by unfold a z; omega, ?_, ?_⟩
  · have hu : a ≤ (p S (t S) : ℤ) - r S (t S) := hmin S (mem_univ _)
    have hv := (hp S (t S)).1
    apply le_trans _ (hp S (t S)).2.2.1
    apply sum_le_sum
    intro i _
    cases i <;> simp only [Option.elim] <;> omega
  · have hu : (p s T : ℤ) - r s T ≤ a := hmax s T
    have hv := (hp s T).1
    apply le_trans _ (hp s T).2.2.2
    apply sum_le_sum
    intro i _
    cases i <;> simp only [Option.elim] <;> omega


