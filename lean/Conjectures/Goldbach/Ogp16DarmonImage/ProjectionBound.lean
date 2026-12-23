import Conjectures.Goldbach.Ogp16DarmonImage.BlockPair

noncomputable section
namespace Large
open Matrix Module NumberField ProfiniteInt Cyc
variable {κ I : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I]
variable {L : Type} [Field L] [NumberField L] [IsTotallyReal L]
variable {j : Matrix κ κ ℝ} {R : Subring (RingOfIntegers L)}

/-- A uniform trace projection on an auxiliary period lattice that still detects true
    endomorphisms on the given summand. Retaining the ambient ring will allow tests
    with nonsquare inclusions of sublattices. -/
theorem projection_bound (L : Type) [Field L] [NumberField L] [IsTotallyReal L] (d : ℕ) :
    ∃ B : ℕ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
      Fintype.card κ = 2 * finrank ℚ L →
      ∀ (j : Matrix κ κ ℝ), j * j = -1 →
      ∀ (R : Subring (RingOfIntegers L)), RM.Full R → (R ≃+* RM.End j) →
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (_ : Nonempty ι),
      Fintype.card ι ≤ 32 * finrank ℚ L → ∀ τ : SiegelSpace ι, τ.IsReduced →
      (τ.levelStabilizer 1).index ∈ Set.Icc 1 d →
      Copies j τ.complexStructure → ∀ T : LatticeTest j τ.complexStructure 1 0,
      ∃ N ≤ B, ∃ C : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ),
        HasTraceDenominator C N ∧ RM.End τ.complexStructure ≤ C ∧
        ∀ x ∈ C, T.b * x * T.a ∈ RM.End j := by
  let g := finrank ℚ L
  let σ := (GrowthScale.ackermann 4 le_rfl).polySameDim (d + 1)
  have hσ : σ.DimAbsorbs (ack 4) := (GrowthScale.absorbs_ackermann le_rfl).dimAbsorbs.polySameDim _
  let s := ack 5 (32 * g + 80)
  have hdeg : d ≤ σ s := le_trans (Nat.le_succ _) (GrowthScale.le_polySameDim ..)
  refine ⟨σ (s + 123), ?_⟩
  intro κ _ _ card j hj R full e ι _ _ hι pc τ reduced index copies T
  have ack_le : ack 5 (ack 5 (Fintype.card ι + 80)) ≤ σ.dim s :=
    ack_mono_right 5 (ack_mono_right 5 (Nat.add_le_add_right pc _))
  obtain ⟨N, le, den⟩ | moving := Siegel.cyc_dichotomy reduced hσ.two_pow_of_ack ack_le
    (Set.Icc_subset_Icc_right hdeg index)
  · refine ⟨N, le, RM.End τ.complexStructure, den, le_rfl, ?_⟩
    intro z hz
    exact (T.hb.mul hz).mul T.ha
  · obtain ⟨τ', ne, S, u, small, ⟨N, ring⟩, mem, lie⟩ := moving
    obtain ⟨a, ha, b, hb, non⟩ := RM.noncomm ne.symm copies ring mem lie T
    have cut := RM.corner ring lie T
      (RM.trace_compression full e card hj T ring.le ha hb non)
    have card_le : Fintype.card ι ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
    have two := GrowthScale.add_le_dim card_le card_le
    have four := hσ.two_pow_of_ack.mul_le_dim_add_two two two
    obtain ⟨M, m_le, mden⟩ := exists_hasTraceDenominator_centralizer
      (σ := σ) (s := s + 53) (a := u)
      (by rw [Fintype.card_prod, Fintype.card_sum]; exact GrowthScale.le_dim_of_level_le four (by omega))
      small (RM.regular ring.toHasTraceDenominator)
    exact ⟨M, m_le.trans (σ.mono (by omega)), _, mden, ring.le, cut⟩

end Large
end
