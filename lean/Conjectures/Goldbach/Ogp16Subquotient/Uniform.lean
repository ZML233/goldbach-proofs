import Conjectures.Goldbach.Ogp16Subquotient.Slice
import Conjectures.Goldbach.Ogp16Subquotient.Tower
import Conjectures.Goldbach.Ogp16Subquotient.Small
import Conjectures.Goldbach.Ogp16Subquotient.Frame

noncomputable section
namespace Subq
open Matrix Siegel SiegelSpace HermitianDatum Module Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι}
  {d : ℕ} {k : IntermediateField ℚ ℂ}

abbrev ST (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Siegel.tower (dvd_refl (largeThetaLevel (Fintype.card ι)))

def level (ι : Type) [Fintype ι] := 2 * largeThetaLevel (Fintype.card ι) ^ 2

theorem st_defined [Nonempty ι] (idx : (τ.levelStabilizer 1).index ∈ Set.Icc 1 d) :
    ∃ k, (ST ι).IsDefinedOver k (periodPoint τ) ∧
      finrank ℚ k ≤ (level ι) ^ Fintype.card (ι ⊕ ι) ^ 2 * d := by
  let M := largeThetaLevel (Fintype.card ι)
  have few := index_levelStabilizer_mem_Icc_pow_mul (2 * M ^ 2) idx
  obtain ⟨nf, le⟩ := numberField_fixedPoints few
  refine ⟨τ.fieldOfModuli (2 * M ^ 2), ⟨periodPoint_mem_domain _, ?_, ?_, ?_⟩, le⟩
  · infer_instance
  · exact thetaRootOfUnity_mem_fieldOfModuli
  · change HasRatiosIn _ ((periodMatrix (periodPoint τ)).thetaNull M)
    rw [periodMatrix_periodPoint]
    exact hasRatiosIn_fieldOfModuli

theorem st_index (defn : (ST ι).IsDefinedOver k (periodPoint τ)) :
    (τ.levelStabilizer 1).index ∈ Set.Icc 1 (finrank ℚ k) := by
  let M := largeThetaLevel (Fintype.card ι)
  have := defn.finiteDimensional
  have ratios : HasRatiosIn k ((periodMatrix (periodPoint τ)).thetaNull M) := defn.hasRatiosIn
  rw [periodMatrix_periodPoint] at ratios
  have le := fixingSubgroup_le_levelStabilizer (dvd_refl M) defn.ζ_mem ratios
  apply Subgroup.index_mem_Icc_of_le (le.trans (levelStabilizer_anti (one_dvd _)))
  have eq := k.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ)
  exact ⟨finrank_pos.trans_eq eq, eq.ge⟩

theorem index_move (γ : symplecticGroup ι ℤ) (idx : (τ.levelStabilizer 1).index ∈ Set.Icc 1 d) :
    ((γ • τ).levelStabilizer 1).index ∈ Set.Icc 1 d := by
  refine Subgroup.index_mem_Icc_of_le ?_ idx
  rintro σ ⟨u, h, -⟩
  have m := τ.isMarking_one_smul γ
  exact ⟨_, by simpa using (m.symm.trans h).trans m, Subsingleton.elim ..⟩

variable [Nonempty ι]

theorem next_point (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ℕ) (σ : GrowthScale) (s : ℕ) :
    ∃ D : ℕ, ∀ τ : SiegelSpace ι, (τ.levelStabilizer 1).index ∈ Set.Icc 1 d →
      FramedMove τ σ s →
      ∃ ξ : SiegelSpace ι, ξ.IsReduced ∧ (ξ.levelStabilizer 1).index ∈ Set.Icc 1 D ∧
        finrank ℝ (endSpace τ) < finrank ℝ (endSpace ξ) ∧
        ∀ M, HasTraceDenominator ξ.endomorphismRing M →
        ∃ N ≤ σ (s+10), HasTraceDenominator τ.endomorphismRing (N*M) := by
  obtain ⟨B,bnd⟩ := bound_dirSp ι (σ s)
  obtain ⟨t, cov, size, hB⟩ : ∃ t, (datum ι).SiegelSetCovers (ST ι).Γ (σ t) ∧
      (datum ι).toLieLattice.SizeLE (σ.dim t) ∧ B ≤ σ t := by
    refine Filter.Eventually.exists (f := atTop) ?_
    filter_upwards [eventually_siegelSetCovers (ST ι).Γ σ, (datum ι).eventually_sizeLE σ,
      eventually_ge_atTop B] with t cov size le
    exact ⟨cov, size, le.trans σ.strictMono.le_apply⟩
  refine ⟨σ (t+160) * (level ι ^ Fintype.card (ι ⊕ ι) ^ 2 * d), ?_⟩
  rintro τ idx ⟨τ', ne, S, γ, small, ⟨N, hN, av⟩, diff, lie⟩
  obtain ⟨k, hy, deg⟩ := st_defined idx
  obtain ⟨x, k₁, hx, low, mem, strict⟩ := step_slice size cov hy (normal_dirSp lie)
    ((bnd S γ small).trans hB) (slice_iff.mpr diff) (isEmbedding_periodPoint.injective.ne ne)
  obtain ⟨ξ, rfl⟩ := (show x ∈ Set.range (periodPoint (ι := ι)) from (range_periodPoint (ι := ι)).symm ▸ hx.mem)
  have shift := slice_iff.mp mem
  obtain ⟨δ,red⟩ := ξ.exists_isReduced_smul
  refine ⟨δ • ξ, red, index_move δ (Set.Icc_subset_Icc_right
    (low.trans (Nat.mul_le_mul_left _ deg)) (st_index hx)), ?_, fun M den ↦ ?_⟩
  · exact lt_of_lt_of_le (lt_of_not_ge fun h ↦ strict (centralizer_of_no_jump av shift h))
      (rank_smul δ)
  · exact ⟨N,hN,pull_trace av lie shift (den_smul_back δ den)⟩

theorem uniform_rank (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (r d : ℕ) :
    ∃ B : ℕ, ∀ τ : SiegelSpace ι, τ.IsReduced →
      (τ.levelStabilizer 1).index ∈ Set.Icc 1 d →
      finrank ℝ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) < finrank ℝ (endSpace τ) + r →
      ∃ N ≤ B, HasTraceDenominator τ.endomorphismRing N := by
  induction r generalizing d with
  | zero =>
    refine ⟨0, fun τ _ _ h ↦ ?_⟩
    exact False.elim (not_lt_of_ge (Submodule.finrank_le (endSpace τ)) (by simpa using h))
  | succ r ih =>
    let σ := GrowthScale.ackermann 4 le_rfl
    have hσ : σ.DimAbsorbs (ack 4) := (GrowthScale.absorbs_ackermann le_rfl).dimAbsorbs
    let s := d + ack 5 (ack 5 (Fintype.card ι + 80))
    have ack_le : ack 5 (ack 5 (Fintype.card ι + 80)) ≤ σ.dim s :=
      GrowthScale.le_dim_of_le_add_two (by unfold s; omega)
    have dl : d ≤ σ s := (Nat.le_add_right _ _).trans σ.strictMono.le_apply
    obtain ⟨D, step⟩ := next_point ι d σ (s+53)
    obtain ⟨B, bound⟩ := ih D
    refine ⟨max (σ (s+123)) (σ (s+53+10) * B), fun τ red idx lt ↦ ?_⟩
    obtain ⟨N,hN,den⟩ | moves := framed_dichotomy red hσ.two_pow_of_ack ack_le
      (Set.Icc_subset_Icc_right dl idx)
    · exact ⟨N,hN.trans (le_max_left ..),den⟩
    obtain ⟨ξ,red',idx',jump,back⟩ := step τ idx moves
    obtain ⟨M,hM,den⟩ := bound ξ red' idx' (by omega)
    obtain ⟨N,hN,den'⟩ := back M den
    exact ⟨N*M,(Nat.mul_le_mul hN hM).trans (le_max_right ..),den'⟩

theorem uniform (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (d : ℕ) :
    ∃ B : ℕ, ∀ τ : SiegelSpace ι, τ.IsReduced →
      (τ.levelStabilizer 1).index ∈ Set.Icc 1 d →
      ∃ N ≤ B, HasTraceDenominator τ.endomorphismRing N := by
  obtain ⟨B,b⟩ := uniform_rank ι (finrank ℝ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) + 1) d
  exact ⟨B,fun τ red idx ↦ b τ red idx (by omega)⟩

end Subq
end
