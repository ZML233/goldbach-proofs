import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose

theorem Conjectures.Goldbach.Hpz41sPriority : (by
  classical
  exact
    ∀ (I S D : Finset ℕ) (E : ℕ → Finset ℕ) (c : ℕ → ℕ),
      (∀ i ∈ I, c i ∈ S → ¬ Disjoint (E i) D) →
      (I.filter (fun i => c i ∈ S ∧
        ∀ j ∈ I, j < i → c j ∈ S → Disjoint (E i) (E j))).card ≤ D.card) := by
  classical
  intro I S D E c h
  have sel : ∀ i ∈ I, c i ∈ S → ∃ x ∈ E i, x ∈ D :=
    fun i hi hc => Finset.not_disjoint_iff.mp (h i hi hc)
  choose! f hf hd using sel
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨hi, hc, _⟩ := Finset.mem_filter.mp hi
    exact hd i hi hc
  · intro i hi j hj e
    obtain ⟨hi,hci,di⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hcj,dj⟩ := Finset.mem_filter.mp hj
    have u := hf i hi hci
    have v := hf j hj hcj
    rw [e] at u
    rcases lt_trichotomy i j with l | l | l
    · exact False.elim (Finset.disjoint_left.mp (dj i hi l hci) v u)
    · exact l
    · exact False.elim (Finset.disjoint_left.mp (di j hj l hcj) u v)
