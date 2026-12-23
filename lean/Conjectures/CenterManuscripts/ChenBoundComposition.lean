import Mathlib

theorem Conjectures.CenterManuscripts.ChenBoundComposition : (by
  classical
  exact ∀ (W U V D : ℕ → ℝ) (L J K : ℝ), (∀ n, Even n → W n-U n-V n ≤ D n) → (∀ ε : ℝ, 0<ε → ∃ m : ℕ, ∀ n ≥ m, Even n → L-ε ≤ W n) → (∀ ε : ℝ, 0<ε → ∃ m : ℕ, ∀ n ≥ m, Even n → U n ≤ J+ε) → (∀ ε : ℝ, 0<ε → ∃ m : ℕ, ∀ n ≥ m, Even n → V n ≤ K+ε) → ∀ ε : ℝ, 0<ε → ∃ m : ℕ, ∀ n ≥ m, Even n → L-J-K-ε ≤ D n) := by
  classical
  intro W U V D L J K h hw hu hv ε hε
  obtain ⟨a,ha⟩ := hw (ε/3) (by positivity)
  obtain ⟨b,hb⟩ := hu (ε/3) (by positivity)
  obtain ⟨c,hc⟩ := hv (ε/3) (by positivity)
  refine ⟨a+b+c, ?_⟩
  intro n hn he
  linarith [h n he, ha n (by omega) he, hb n (by omega) he, hc n (by omega) he]
