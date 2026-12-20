import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaObstructionProbeParameters.ProbeParameters
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
SPDX-License-Identifier: Apache-2.0
Adapt the certified probe interfaces and their polynomial row count bound.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CertifiedProbes.lean
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter
open Real (exp log)

set_option maxHeartbeats 1800000 in
/-- Small integer vectors at the target and helpers.
`Q` and the divisibility condition are for polarization. -/
structure Inputs (P : ProbeParameters) where
  Axis : Type
  [axisFin : Fintype Axis]
  [axisDec : DecidableEq Axis]
  [axisNe : Nonempty Axis]
  Q : ℕ
  two_le_Q : 2 ≤ Q
  power_two : ∃ l : ℕ, Q = 2 ^ l
  card_le_Q : Fintype.card Axis ≤ Q
  n_mult : Q ^ 2 ∣ P.σ.n
  z : Fin P.σ.N → Axis → ℤ
  small : ∀ x, |(z P.star x : ℝ)| ≤ exp (2 * P.H / P.K)
  tiny : ∀ i, i ≠ P.star → ∀ x, |(z i x : ℝ)| ≤ exp (exp (-390 * P.X) * P.H)
  sim : ∀ i, i ≠ P.star → ∀ x, (P.prime i : ℤ) ^ P.s ∣ z i x - z P.star x


instance {P : ProbeParameters} (w : Inputs P) : Fintype w.Axis := w.axisFin
instance {P : ProbeParameters} (w : Inputs P) : DecidableEq w.Axis := w.axisDec
instance {P : ProbeParameters} (w : Inputs P) : Nonempty w.Axis := w.axisNe

set_option maxHeartbeats 1800000 in
/-- Two probes per label, with height control, gain at the target,
and simulation. First probe indexed by `false`, second by `true`. -/
structure Probes (P : ProbeParameters) (T : ℕ) where
  Row : Type
  Col : Type
  [rowFin : Fintype Row]
  [colFin : Fintype Col]
  [rowDec : DecidableEq Row]
  [colDec : DecidableEq Col]
  [rowNe : Nonempty Row]
  [colNe : Nonempty Col]
  aspect : log (Fintype.card Row) ≤ (P.σ.n : ℝ) + log (Fintype.card Col)
  probe : Fin P.σ.N → Bool → Matrix Row Col ℤ
  small : ∀ a r c, |(probe P.star a r c : ℝ)| ≤ exp (3 * (T : ℝ) * P.H)
  tiny : ∀ i, i ≠ P.star → ∀ a r c,
    |(probe i a r c : ℝ)| ≤ exp (exp (-160 * P.X) * (T : ℝ) * P.H)
  gain : ∃ (e : ℝ) (d : ℤ), d ≠ 0 ∧
    (∀ r c, |(probe P.star false r c : ℝ)| ≤ exp e) ∧
    (∀ r c, d ∣ probe P.star true r c) ∧
    e + P.σ.zeta * (T : ℝ) * P.H ≤ log |(d : ℝ)|
  sim : ∀ i, i ≠ P.star → ∀ r c, (P.prime i : ℤ) ^ P.prec T ∣
    (probe i false r c - probe i true r c) -
      (probe P.star false r c - probe P.star true r c)


instance {P : ProbeParameters} {T : ℕ} (d : Probes P T) : Fintype d.Row := d.rowFin
instance {P : ProbeParameters} {T : ℕ} (d : Probes P T) : Fintype d.Col := d.colFin
instance {P : ProbeParameters} {T : ℕ} (d : Probes P T) : DecidableEq d.Row := d.rowDec
instance {P : ProbeParameters} {T : ℕ} (d : Probes P T) : DecidableEq d.Col := d.colDec
instance {P : ProbeParameters} {T : ℕ} (d : Probes P T) : Nonempty d.Row := d.rowNe
instance {P : ProbeParameters} {T : ℕ} (d : Probes P T) : Nonempty d.Col := d.colNe

/-- The probes have a polynomial certificate for the distinguished target. -/
def Inputs.Certified {P : ProbeParameters} (w : Inputs P) {T : ℕ} (d : Probes P T)
    (p : ℕ) [Fact p.Prime] : Prop :=
  OAI.NumberTheory.ABC.HasCert
    (fun i x => (w.z i x : OAI.NumberTheory.ABC.Witt.W p P.s (ZMod p)))
    (fun i a => (d.probe i a).map Int.cast)
    false P.star
    (P.σ.Cstar * (T : ℝ) * (p : ℝ) ^ (P.s - 1))
    (P.σ.rho * (T : ℝ) * (p : ℝ) ^ (P.s - 1))

/-- Probes exist for arbitrarily large `T` with polynomial size control,
and certificates for arbitrarily large primes `p`. -/
def Inputs.GivesProbes {P : ProbeParameters} (w : Inputs P) : Prop :=
  ∃ growth : ℕ, ∃ᶠ T : ℕ in atTop,
    ∃ d : Probes P T,
      Fintype.card d.Row ≤ T ^ growth ∧
      Fintype.card d.Col ≤ T ^ growth ∧
      ∃ᶠ p : ℕ in atTop,
        ∃ _ : Fact p.Prime, w.Certified d p

/-- One-target obstruction. -/
def ProbeObstruction : Prop :=
  ∀ (P : ProbeParameters) (w : Inputs P), ¬ w.GivesProbes

end OAI.NumberTheory.EffectiveVojta.Obstruction

namespace OAI.NumberTheory.EffectiveVojta.Obstruction

theorem row_count_of_log_aspect : (∀ {R C : Type*} [Fintype R] [Fintype C] [Nonempty R] [Nonempty C]
    (n : ℝ) (T k : ℕ),
    Real.log (Fintype.card R : ℝ) ≤ n + Real.log (Fintype.card C : ℝ) →
    Real.exp n ≤ (T : ℝ) → Fintype.card C ≤ T ^ k →
    Fintype.card R ≤ T ^ (k + 1)) := by
  intro R C _ _ _ _ n T k hAspect hT hCol
  have hRowPos : 0 < (Fintype.card R : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := R))
  have hColPos : 0 < (Fintype.card C : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := C))
  have hRow : (Fintype.card R : ℝ) ≤ Real.exp n * (Fintype.card C : ℝ) := by
    have h := Real.exp_le_exp.mpr hAspect
    rwa [Real.exp_log hRowPos, Real.exp_add, Real.exp_log hColPos] at h
  have hCol' : (Fintype.card C : ℝ) ≤ (T : ℝ) ^ k := by exact_mod_cast hCol
  have h := hRow.trans (mul_le_mul hT hCol' hColPos.le (by positivity))
  rw [mul_comm (T : ℝ), ← pow_succ] at h
  exact_mod_cast h

end OAI.NumberTheory.EffectiveVojta.Obstruction
