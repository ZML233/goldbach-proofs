import Conjectures.Goldbach.Ogp16DarmonIndex.MoveTrace
import Conjectures.Goldbach.Ogp16DarmonIndex.NonComm
import Conjectures.Goldbach.Ogp16DarmonIndex.Corner
import Conjectures.Goldbach.Ogp16DarmonIndex.TransferDen
import Conjectures.Goldbach.Ogp16DarmonIndex.OrderDen

noncomputable section
namespace RM
open Matrix Module NumberField ProfiniteInt Cyc

variable {L : Type} [Field L] [NumberField L] [IsTotallyReal L]

/-- For bounded degree, one trace denominator works on the original summand of the period lattice.
    Its bound depends only on the degree bound and the dimension. -/
theorem denominator (L : Type) [Field L] [NumberField L] [IsTotallyReal L] (d : ℕ) :
    ∃ B : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
      Fintype.card κ = 2 * Module.finrank ℚ L →
      ∀ (j : Matrix κ κ ℝ), j * j = -1 →
      ∀ (R : Subring (RingOfIntegers L)), Full R → (R ≃+* End j) →
      ∀ τ : SiegelSpace (PairIndex κ), τ.IsReduced → (τ.levelStabilizer 1).index ∈ Set.Icc 1 d →
      Copies j τ.complexStructure → LatticeTest j τ.complexStructure 1 0 →
      ∃ N ≤ B, HasTraceDenominator (End j) N := by
  let g := Module.finrank ℚ L
  let σ := (GrowthScale.ackermann 4 le_rfl).polySameDim (d + 1)
  have hσ : σ.DimAbsorbs (ack 4) := (GrowthScale.absorbs_ackermann le_rfl).dimAbsorbs.polySameDim _
  let s := ack 5 (16 * g + 80)
  have hdeg : d ≤ σ s := le_trans (Nat.le_succ _) (GrowthScale.le_polySameDim ..)
  refine ⟨σ (s + 123), ?_⟩
  intro κ _ _ card j hj R full e τ reduced index copies T
  have gp : 0 < g := Module.finrank_pos
  change Fintype.card κ = 2 * g at card
  have pc : Fintype.card (PairIndex κ) = 16 * g := by
    simp only [PairIndex, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    omega
  have : Nonempty (PairIndex κ) := Fintype.card_pos_iff.mp (by omega)
  have ack_le : ack 5 (ack 5 (Fintype.card (PairIndex κ) + 80)) ≤ σ.dim s :=
    ack_mono_right 5 (ack_mono_right 5 (Nat.add_le_add_right pc.le _))
  obtain ⟨N, le, den⟩ | moving := Siegel.cyc_dichotomy reduced hσ.two_pow_of_ack ack_le
    (Set.Icc_subset_Icc_right hdeg index)
  · refine ⟨N, le, down_den T (C := τ.endomorphismRing) (fun _ h => h) ?_ den⟩
    intro z hz
    exact (T.hb.mul hz).mul T.ha
  · obtain ⟨τ', ne, S, u, small, ⟨N, ring⟩, mem, lie⟩ := moving
    obtain ⟨a, ha, b, hb, non⟩ := noncomm ne.symm copies ring mem lie T
    have cut := corner ring lie T
      (trace_compression full e card hj T ring.le ha hb non)
    have card_le : Fintype.card (PairIndex κ) ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
    have two := GrowthScale.add_le_dim card_le card_le
    have four := hσ.two_pow_of_ack.mul_le_dim_add_two two two
    obtain ⟨M, m_le, mden⟩ := exists_hasTraceDenominator_centralizer
      (σ := σ) (s := s + 53) (a := u)
      (by rw [Fintype.card_prod, Fintype.card_sum]; exact GrowthScale.le_dim_of_level_le four (by omega))
      small (regular ring.toHasTraceDenominator)
    exact ⟨M, m_le.trans (σ.mono (by omega)), down_den T ring.le cut mden⟩

theorem input (L : Type) [Field L] [NumberField L] [IsTotallyReal L] : IndexInput L := by
  intro d
  obtain ⟨B, bound⟩ := denominator L d
  refine ⟨B, ?_⟩
  intro K _ _ _ degree A dim R full iso p hp large
  obtain ⟨e⟩ := iso
  obtain ⟨f⟩ := A.exists_finiteMorphismToProj
  let H := (MulSemiringAction.toRingAut Gal(ℂ/K) ℂ).range
  have index_H : H.index ∈ Set.Icc 1 d :=
    Complex.index_range_toRingAut K ▸ ⟨Module.finrank_pos, degree⟩
  obtain ⟨τ, red, fixed, copies, ⟨T⟩⟩ :
      ∃ τ : SiegelSpace (PairIndex A.PeriodIndex), τ.IsReduced ∧ H ≤ τ.levelStabilizer 1 ∧
      Copies A.periodMap.complexStructure τ.complexStructure ∧
      Nonempty (LatticeTest A.periodMap.complexStructure τ.complexStructure 1 0) := by
    refine pair_test (D := ⊤) f.ample.isRiemannForm (by simp) (by simp) ?_ ?_
    · exact fun a _ => ⟨0, a, by simp⟩
    · rintro _ ⟨σ, rfl⟩
      refine ⟨A.tateRepresentation σ, f.isTorusMarking σ, ?_⟩
      intro a _
      obtain ⟨b, hb⟩ := exists_mulVecModEq 1 (A.tateRepresentation σ) a
      exact ⟨b, by simp, hb⟩
  obtain ⟨N, le, den⟩ := bound A.PeriodIndex (by simp [dim, two_mul]) _
    f.ample.isRiemannForm.mul_self R full e τ red (Subgroup.index_mem_Icc_of_le fixed index_H) copies T
  refine ⟨N, hp.coprime_iff_not_dvd.mpr ?_, order_den full e den⟩
  exact fun h => (le.trans_lt large).not_ge (Nat.le_of_dvd den.pos h)

end RM
end
