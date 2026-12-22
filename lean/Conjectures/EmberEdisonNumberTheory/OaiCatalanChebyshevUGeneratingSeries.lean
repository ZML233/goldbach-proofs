import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCatalanChebyshevUGeneratingSeries.OAI_NumberTheory_Catalan_Energy_BarrierChebyshevUSeries

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Catalan/Energy/BarrierChebyshevUSeries.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCatalanChebyshevUGeneratingSeries : (∀ (x : ℝ) (z : ℂ), |x| ≤ 1 → ‖z‖ < 1 →
      HasSum (fun k : ℕ => Complex.ofReal ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x) * z ^ k)
        (1 / (1 - 2 * (x : ℂ) * z + z ^ 2))) := by
  intro x z hx hz
  exact OAI.InternalCatalan.barrierChebyshevU_hasSum hx hz
