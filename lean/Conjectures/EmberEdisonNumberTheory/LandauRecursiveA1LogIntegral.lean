import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveA1LogIntegral.A1LogIntegral

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/paper/landau_lpf_1_323.tex
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveA1LogIntegral : (∀ (n b i : ℕ), 0 < n → 0 < b → i + 1 < n →
      ∀ α : ℝ, α ∈ Set.Icc (((14 * n + i : ℕ) : ℝ) / ((12 * n : ℕ) : ℝ))
        (((14 * n + i + 1 : ℕ) : ℝ) / ((12 * n : ℕ) : ℝ)) →
        let gamma : ℝ := (5 - 4 * α) / 3
        let tau : ℝ := (3 / 2 - α) / 2
        let logLower := (List.range b).foldl (fun tot k =>
          tot + Landau.floorScaled (4 * n + 5 * i - 3) (Landau.commonBetaNum n b i (k + 1))) 0
        let prefactor := Landau.floorScaled (3 * (14 * n + i)) (4 * (n - i))
        (Landau.mulDown (Landau.mulDown Landau.omegaLower prefactor) logLower : ℝ) / (Landau.scale : ℝ) ≤
          ((Landau.omegaLower : ℝ) / (Landau.scale : ℝ)) * ((α / gamma) * ∫ β in gamma..tau, β⁻¹)) := by
  intro n b i hn hb hi α hα
  exact Landau.a1LowerComponent_le_analyticA1 n b i hn hb hi hα
