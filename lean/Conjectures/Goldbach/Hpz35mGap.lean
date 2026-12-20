import Mathlib

theorem Conjectures.Goldbach.Hpz35mGap : (by
  classical
  exact
    let A : Finset ℕ := {3,5,11,13,17,29,37,43,47}
    let B : Finset ℕ := {19,31,53,61}
    let H : Finset ℕ := {29,37,41,47}
    let ok := fun (X : Finset ℕ) (l h : ℕ) =>
      ∀ n ∈ Finset.Icc l h, Even n → ∃ x ∈ A, ∃ y ∈ B ∪ X, x+y=n
    (∃ X ⊆ H, X.card = 3 ∧ ok X 40 76) ∧
    (∀ X ⊆ H, ok X 40 76 → 3 ≤ X.card) ∧
    (∀ (w : ℕ → ℚ) (a b : ℚ),
      (∀ X ⊆ H, ok X 40 52 → a ≤ ∑ q ∈ X, w q) →
      (∀ Y ⊆ H, ok Y 54 76 → b ≤ ∑ q ∈ Y, (1-w q)) → a+b ≤ 2)) := by
  classical
  intro A B H ok
  have hfull : ok ({29,37,41} : Finset ℕ) 40 76 := by
    dsimp only [ok, A, B]
    decide
  have least : ∀ X ∈ H.powerset, ok X 40 76 → 3 ≤ X.card := by
    dsimp only [H, ok, A, B]
    decide
  have hl₁ : ok ({37,41} : Finset ℕ) 40 52 := by
    dsimp only [ok, A, B]
    decide
  have hl₂ : ok ({29,47} : Finset ℕ) 40 52 := by
    dsimp only [ok, A, B]
    decide
  have hr₁ : ok ({29,37} : Finset ℕ) 54 76 := by
    dsimp only [ok, A, B]
    decide
  have hr₂ : ok ({41,47} : Finset ℕ) 54 76 := by
    dsimp only [ok, A, B]
    decide
  refine ⟨⟨{29,37,41}, ?_, by decide, hfull⟩, ?_, ?_⟩
  · dsimp only [H]
    decide
  · intro X hX h
    exact least X (Finset.mem_powerset.mpr hX) h
  · intro w a b hl hr
    have h₁ := hl {37,41} (by dsimp only [H]; decide) hl₁
    have h₂ := hl {29,47} (by dsimp only [H]; decide) hl₂
    have h₃ := hr {29,37} (by dsimp only [H]; decide) hr₁
    have h₄ := hr {41,47} (by dsimp only [H]; decide) hr₂
    norm_num [Finset.sum_insert, Finset.sum_singleton] at h₁ h₂ h₃ h₄
    linarith only [h₁, h₂, h₃, h₄]
