import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
SPDX-License-Identifier: Apache-2.0
Adapt the effective Vojta probe parameters and make the Taylor rounding bounds available.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeParameters.lean
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Real (exp log)

set_option maxHeartbeats 1800000 in
/-- Fixed-scale parameters for the one-target obstruction. -/
structure ProbeParameters where
  /-- `σ.S`: master scale for radii, savings, Witt length etc.;
  `σ.n`: number of channels; `σ.N`: number of labels. -/
  σ : OAI.NumberTheory.ABC.Scale
  /-- Witt length. -/
  s : ℕ
  s_lo : 10 ^ 6 ≤ s
  s_hi : (s : ℝ) ≤ σ.S
  /-- Digit parameter. -/
  K : ℝ
  K_lo : exp (exp (exp σ.S)) ≤ K
  n_lo : exp K ≤ (σ.n : ℝ)
  /-- Height. -/
  H : ℝ
  H_lo : exp (exp (σ.n : ℝ)) ≤ H
  /-- Target label. Every other label is called a helper. -/
  star : Fin σ.N
  /-- Simulation prime assigned to each helper.
  (Value at the target irrelevant.) -/
  prime : Fin σ.N → ℕ
  prime_prime : ∀ i, i ≠ star → (prime i).Prime
  prime_distinct : ∀ i j, i ≠ star → j ≠ star → i ≠ j → prime i ≠ prime j
  prime_lo : ∀ i, i ≠ star → exp (-400 * ((σ.n : ℝ) * σ.B)) * H ≤ log (prime i : ℝ)
  prime_hi : ∀ i, i ≠ star → log (prime i : ℝ) ≤ exp (-399 * ((σ.n : ℝ) * σ.B)) * H

/-- Governs the helper count and activation length. -/
def ProbeParameters.X (P : ProbeParameters) : ℝ := (P.σ.n : ℝ) * P.σ.B

/-- Simulation precision (`prime i`-adic) at degree parameter `T`. -/
def ProbeParameters.prec (P : ProbeParameters) (T : ℕ) : ℕ :=
  ⌊exp (-10 * P.X) * (T : ℝ)⌋₊

end OAI.NumberTheory.EffectiveVojta.Obstruction

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters

theorem precision_le (P : ProbeParameters) (T : ℕ) :
    (P.prec T : ℝ) ≤ Real.exp (-10 * P.X) * T :=
  Nat.floor_le (by positivity)

theorem precision_gt_sub_one (P : ProbeParameters) (T : ℕ) :
    Real.exp (-10 * P.X) * T < (P.prec T : ℝ) + 1 :=
  Nat.lt_floor_add_one _

theorem helper_prime_bounds (P : ProbeParameters) {i : Fin P.σ.N} (hi : i ≠ P.star) :
    (P.prime i).Prime ∧ Real.exp (-400 * P.X) * P.H ≤ Real.log (P.prime i) ∧
      Real.log (P.prime i) ≤ Real.exp (-399 * P.X) * P.H :=
  ⟨P.prime_prime i hi, P.prime_lo i hi, P.prime_hi i hi⟩

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeParameters
