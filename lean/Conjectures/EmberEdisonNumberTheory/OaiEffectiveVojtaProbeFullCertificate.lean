import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiVojtaIntegerJacobianBound.Geometry_Jacobian_PowerSplitting
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeFullCertificate.FullProbeCertificate

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/FullProbeCertificate.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeFullCertificate : (∀ (g : OAI.NumberTheory.EffectiveVojta.Obstruction.JetAgreement) [DecidableEq g.σ] {ι : Type} [Fintype ι]
    (z : ι → g.σ → ℤ) (star : ι), (∀ i, g.label (z i)) → z star = g.z₀ →
    ∀ T : ℕ, Fintype.card g.σ ≤ T →
    Filter.Frequently (fun p : ℕ => ∃ _ : Fact p.Prime,
      OAI.NumberTheory.ABC.HasCert (fun i t => (z i t : OAI.NumberTheory.ABC.Witt.W p g.s (ZMod p)))
        (fun i a => (g.full T (z i) a).map Int.cast) false star
        (g.scale.Cstar * T * (p : ℝ) ^ (g.s - 1))
        (g.scale.rho * T * (p : ℝ) ^ (g.s - 1))) Filter.atTop) := by
  intro g _ ι _ z star hz hstar T hT
  exact g.full_certificate z star hz hstar T hT
