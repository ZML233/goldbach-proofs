import Mathlib
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineCoverEighteenChunks.BuchstabSwitchingK2.FiniteSlabs.CoverBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineApEnvelope.BuchstabSwitchingK2.FiniteSlabs.OrdinaryBudget
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksBridge
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.Bins18AllSound
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.HeadProfiles18Local
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTable
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh.SwitchedAll18

open BuchstabSwitchingK2.FiniteSlabs

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FinePureGrh : (BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise →
  ∀ N : ℕ, 4 * 10 ^ 18 ≤ N → N ≤ 10 ^ 1600 → Even N →
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ ArithmeticFunction.cardFactors m ≤ 2) := by
  intro hGRH
  have hOrd := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksBridge
    hGRH
    (BuchstabSwitchingK2.FiniteSlabs.bins18AllSound_local hGRH)
    BuchstabSwitchingK2.FiniteSlabs.HeadProfLocal.headProfiles18Sound_local
    Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryAllChunksChecks
    Conjectures.EmberEdisonNumberTheory.BuchstabK2FineTreeMetaTable
  have hSw := BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.switched_all18_bound_of_grh hGRH
  refine finite_slab_4e18_to_1e1600_of_cell_sound ?_
  intro ch hch c hc hchk _ N heven haN hNb
  obtain ⟨d⟩ := checkCellCert_extract hchk
  obtain ⟨grid, hfg, hGrid, ⟨hProg⟩⟩ := hOrd ch hch c hc hchk N heven haN hNb
  have hswB := hSw ch hch c hc hchk d.totMainHi d.totRemHi d.totEndHi d.hSwitch N heven haN hNb
  obtain ⟨p, m, hp, hpm, hm2, _, hsemiprime⟩ :=
    cell_chen_1p2_of_ordinary_and_switched hchk hfg d.hSwitch heven haN hNb hGrid hProg hswB
  have hOmega : ArithmeticFunction.cardFactors m ≤ 2 := by
    rcases hsemiprime with hmP | ⟨q, r, hq, hr, rfl⟩
    · rw [ArithmeticFunction.cardFactors_apply_prime hmP]; decide
    · rw [ArithmeticFunction.cardFactors_mul hq.ne_zero hr.ne_zero,
          ArithmeticFunction.cardFactors_apply_prime hq,
          ArithmeticFunction.cardFactors_apply_prime hr]
  exact ⟨p, m, hp, by lia, hpm.symm, hOmega⟩
