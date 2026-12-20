import Mathlib
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaObstructionProbeParameters.ProbeParameters

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeParameters.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaObstructionProbeParameters : (∀ (S : OAI.NumberTheory.ABC.Scale) (s : ℕ) (K H : ℝ) (star : Fin S.N)
      (p : Fin S.N → ℕ) (hs₀ : 10 ^ 6 ≤ s) (hs₁ : (s : ℝ) ≤ S.S)
      (hK : Real.exp (Real.exp (Real.exp S.S)) ≤ K)
      (hn : Real.exp K ≤ (S.n : ℝ))
      (hH : Real.exp (Real.exp (S.n : ℝ)) ≤ H)
      (hp : ∀ i, i ≠ star → (p i).Prime)
      (hd : ∀ i j, i ≠ star → j ≠ star → i ≠ j → p i ≠ p j)
      (hlo : ∀ i, i ≠ star → Real.exp (-400 * (S.n * S.B)) * H ≤ Real.log (p i))
      (hhi : ∀ i, i ≠ star → Real.log (p i) ≤ Real.exp (-399 * (S.n * S.B)) * H)
      (T : ℕ),
      ∃ prec : ℕ, prec = ⌊Real.exp (-10 * (S.n * S.B)) * T⌋₊ ∧
        (prec : ℝ) ≤ Real.exp (-10 * (S.n * S.B)) * T ∧
        Real.exp (-10 * (S.n * S.B)) * T < (prec : ℝ) + 1) := by
  intro S s K H star p hs₀ hs₁ hK hn hH hp hd hlo hhi T
  let P : OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters := ⟨S, s, hs₀, hs₁, K, hK, hn, H, hH, star, p, hp, hd, hlo, hhi⟩
  exact ⟨P.prec T, rfl, P.precision_le T, P.precision_gt_sub_one T⟩
