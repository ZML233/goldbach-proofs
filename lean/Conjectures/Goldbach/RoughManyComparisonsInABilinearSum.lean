import Conjectures.Goldbach.RoughManyComparisonsInABilinearSum.Core
open Finset MultiCompare
set_option maxHeartbeats 1200000 in

theorem Conjectures.Goldbach.RoughManyComparisonsInABilinearSum : (by
  classical
  exact
    ∀ (S T : Finset ℕ) (F : ℕ → ℕ → ℂ) (B : ℝ) (K r : ℕ)
      (f g : ℕ → ℕ → ℕ),
    let bounded := fun (U : Finset ℕ) (a : ℕ → ℂ) => ∀ i ∈ U, ‖a i‖ ≤ 1
    0 ≤ B →
    (∀ h < r, ∀ i ∈ S, f h i < 2^K) →
    (∀ h < r, ∀ j ∈ T, g h j < 2^K) →
    (∀ a b : ℕ → ℂ, bounded S a → bounded T b →
      ‖∑ i ∈ S, ∑ j ∈ T, F i j * a i * b j‖ ≤ B) →
    ∀ a b : ℕ → ℂ, bounded S a → bounded T b →
    ‖∑ i ∈ S, ∑ j ∈ T,
      if (∀ h < r, f h i ≤ g h j) then F i j * a i * b j else 0‖ ≤
      ((K : ℝ) + 1)^r * B) := by
  classical
  intro S T F B K r f g bounded hB hf hg base
  have fin : cut S T (fun i j => if ∀ h < r, f h i ≤ g h j then F i j else 0)
      (((K:ℝ)+1)^r * B) := by
    induction r with
    | zero =>
      simpa using (show cut S T F B from base)
    | succ r ih =>
      have y := one (ih (fun h hh => hf h (by omega)) (fun h hh => hg h (by omega))) K
        (f r) (g r) (hf r (by omega)) (hg r (by omega))
      rw [pow_succ',mul_assoc]
      have eq : (fun i j => if ∀ h < r+1, f h i ≤ g h j then F i j else 0) =
          (fun i j => if f r i ≤ g r j then
            (if ∀ h < r, f h i ≤ g h j then F i j else 0) else 0) := by
        funext i j
        have iff : (∀ h < r+1, f h i ≤ g h j) ↔ ((∀ h < r, f h i ≤ g h j) ∧ f r i ≤ g r j) := by
          constructor
          · exact fun a => ⟨fun h t => a h (by omega), a r (by omega)⟩
          · intro a h t
            by_cases d : h=r
            · exact d.symm ▸ a.2
            exact a.1 h (by omega)
        by_cases h : f r i ≤ g r j <;> simp only [iff,h,and_true,and_false,ite_true,ite_false]
      rw [eq]
      exact y
  intro a b ha hb
  simpa only [ite_mul, zero_mul] using fin a b ha hb
