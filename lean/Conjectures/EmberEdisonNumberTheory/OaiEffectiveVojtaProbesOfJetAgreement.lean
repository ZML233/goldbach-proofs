import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaCertifiedProbes.CertifiedProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbesOfJetAgreement.CertifiedAssembly

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of openai.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbesOfJetAgreement.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbesOfJetAgreement : (OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeObstruction → OAI.NumberTheory.EffectiveVojta.Obstruction.NoJetAgreement) := by
  exact OAI.NumberTheory.EffectiveVojta.Obstruction.adapted_no_jet_agreement_of_probe_obstruction
