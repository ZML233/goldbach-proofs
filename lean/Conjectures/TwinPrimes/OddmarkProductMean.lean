import Mathlib
import Conjectures.TwinPrimes.OddmarkWeightedProducts

open Polynomial Finset

theorem Conjectures.TwinPrimes.OddmarkProductMean : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F],
      Odd (Fintype.card F) →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let mu : Polynomial F → ℤ := fun f => UniqueFactorizationMonoid.moebius f
      let gamma : ℕ → ℕ → Polynomial F → ℝ := fun N d Y =>
        ∑ C : Fin (N - d) → F, if mkM (N - d) C ∣ Y then (mu (mkM (N - d) C) : ℝ) else 0
      ∀ (N d : ℕ) (g : Polynomial F), d ≤ N →
        (∑ Y : Fin N → F, if IsCoprime (mkM _ Y) g then gamma N d (mkM _ Y) else 0) =
         (∑ C : Fin (N-d) → F, if IsCoprime (mkM _ C) g then (mu (mkM _ C) : ℝ) else 0) *
         ((Finset.univ : Finset (Fin d → F)).filter (fun B => IsCoprime (mkM _ B) g)).card) := by
  classical
  intro F _ _ ho _q _v M mu gamma N d g hd
  let w := fun X : Polynomial F => if IsCoprime X g then (1:ℝ) else 0
  have he : (∑ Y : Fin N → F, gamma N d (M N Y) * w (M N Y)) =
      ∑ C : Fin (N-d) → F, ∑ B : Fin d → F, (mu (M _ C) : ℝ) * w (M _ C * M _ B) :=
    Conjectures.TwinPrimes.OddmarkWeightedProducts F ho N d w hd
  simp only [w,mul_ite,mul_one,mul_zero,IsCoprime.mul_left_iff] at he
  rw [he,sum_mul]
  refine sum_congr rfl fun c _ => ?_
  by_cases h : IsCoprime (M _ c) g
  · simp only [h,true_and,ite_true,← sum_filter,sum_const,nsmul_eq_mul]
    rw [mul_comm]
  simp [h]
