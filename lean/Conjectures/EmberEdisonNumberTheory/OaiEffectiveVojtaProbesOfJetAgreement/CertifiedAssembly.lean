import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbesOfJetAgreement.FixedLabels
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaSimulationLabels
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaCertifiedProbes.CertifiedProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaTaylorProbes.TaylorProbes
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeDimensions
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeSimulateHelper
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeHelperBounds.ProbeHelperBounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeGain
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeFullCertificate
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeColumnRestrictions

/-
SPDX-License-Identifier: Apache-2.0
Assemble the certified probes from the adapted component bounds.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbesOfJetAgreement.lean
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Obstruction

open Filter JetAgreement

set_option maxHeartbeats 1800000 in
private theorem gives (g : JetAgreement) [DecidableEq g.σ] (v : g.Labels) :
    v.inputs.GivesProbes := by
  obtain ⟨growth, hg⟩ := Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeDimensions g
  refine ⟨growth, Eventually.frequently ?_⟩
  filter_upwards [eventually_ge_atTop (Fintype.card g.σ), hg] with T hT ⟨hr, hc, ha⟩
  have ht : 0 < T := Fintype.card_pos.trans_le hT
  choose M tiny sim using fun (i : Fin g.scale.N) (hi : i ≠ v.star) ↦
    Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeSimulateHelper g T (v.prime i) (v.z i) ht
      (v.prime_prime i) (v.sim i) (v.prime_hi i) (v.tiny i hi)
  let f (i) (a) : Matrix (g.Row T) (g.Col T) ℤ :=
    if h : i = v.star then (g.full T g.z₀ a).submatrix id (g.inc T)
    else g.full T (v.z i) a * M i h
  have hstar (a) : f v.star a = (g.full T g.z₀ a).submatrix id (g.inc T) := dite_eq_left rfl
  have hmix (i) (hi : i ≠ v.star) (a) :
      f i a = g.full T (v.z i) a * M i hi := dite_eq_right hi
  let d : Probes v.params T := {
    Row := g.Row T
    Col := g.Col T
    rowNe := g.row_nonempty T
    aspect := ha
    probe := f
    small := by
      simp only [show v.params.star = v.star from rfl, hstar]
      exact fun a r c ↦ g.probe_target_small T ht a r (g.inc T c)
    tiny := by
      intro i hi a
      rw [hmix i hi]
      exact tiny i hi a
    gain := by
      simp only [show v.params.star = v.star from rfl, hstar]
      obtain ⟨e, d, ne, cost, dvd, saved⟩ := Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeGain g T ht
      exact ⟨e, d, ne, fun r c ↦ cost r (g.inc T c), fun r c ↦ dvd r (g.inc T c), saved⟩
    sim := by
      intro i hi r c
      simp only [show v.params.star = v.star from rfl, hstar, hmix i hi]
      exact ((sim i hi false r c).sub (sim i hi true r c)).symm.dvd
  }
  refine ⟨d, hr, hc, ?_⟩
  refine (Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeFullCertificate g v.z v.star v.label v.at_star T hT).mono ?_
  rintro p ⟨hp, cert⟩
  refine ⟨hp, Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaProbeColumnRestrictions (Int.castRingHom (ZMod p))
    (S := fun i ↦ g.full T (v.z i)) (S' := f) (target := v.star)
    (g.inc T) (g.inc_inj T) ?_ (fun i hi ↦ ⟨_, hmix i hi⟩) cert⟩
  intro a; rw [hstar, v.at_star]

/-- The one-target obstruction excludes glued data. -/
theorem adapted_no_jet_agreement_of_probe_obstruction (h : ProbeObstruction) : NoJetAgreement := by
  classical
  intro g
  obtain ⟨v⟩ := g.fixedLabels
  exact h _ _ (gives g v)

end OAI.NumberTheory.EffectiveVojta.Obstruction
