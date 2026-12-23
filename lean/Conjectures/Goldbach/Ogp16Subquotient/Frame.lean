import Conjectures.Goldbach.Ogp15Cyclic.CycDichotomy

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from SiegelVariety.Bounds (lsernau/abc-lean, revision 6b1a33c),
and Ogp15Cyclic.CycDichotomy. We retain the symplectic frame and
the bound on the trace denominator of the full centralizer.
-/
noncomputable section
open Matrix NumberField Module SiegelSpace ProfiniteInt
namespace Siegel
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s M : ℕ}
  [NeZero M] {large : largeThetaLevel (Fintype.card ι) ∣ M}

def spUnit (ι : Type) [Fintype ι] [DecidableEq ι] :
    symplecticGroup ι ℤ →* GL (ι ⊕ ι) ℤ :=
  (symplecticGroup ι ℤ).subtype.toHomUnits

def framedVariation (large : largeThetaLevel (Fintype.card ι) ∣ M) :
    (thetaNullModel large).HodgeVariation (ι ⊕ ι) :=
  { periodVariation large with frames := (spUnit ι).range }

theorem sp_comparable {σ : GrowthScale} {s : ℕ} (g_le : Fintype.card ι ≤ σ.dim s)
    {τ : SiegelSpace ι} (far : IsFarFromZeroLocus (cuspSupports ι (largeThetaLevel (Fintype.card ι))) (τ.thetaNull (largeThetaLevel (Fintype.card ι))) (σ s)) :
    ∃ a ∈ (spUnit ι).range, IsComparable (σ (s + 250)) τ.polarizationForm
      (gramCols 1 a.1) := by
  obtain ⟨δ, reduced⟩ := τ.exists_isReduced_smul
  have entry_le (i j) : |(δ • τ).complexStructure i j| ≤ σ (s + 30) :=
    (reduced.abs_complexStructure_le_of_isFarFromZeroLocus (four_dvd_largeThetaLevel _) g_le
      (by positivity) far i j).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity))
  let Q := (δ • τ).polarizationForm
  have le (i) : |Q i i| ≤ _ ∧ |Q⁻¹ i i| ≤ _ := abs_polarizationForm_apply_le entry_le i i
  have standard : IsComparable (σ (s + 250)) Q 1 :=
    (δ • τ).posDef_polarizationForm.isComparable_one_of_diag_le_of_inv_diag_le
      (fun i ↦ le_of_abs_le (le i).1) (fun i ↦ le_of_abs_le (le i).2) (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))) (σ.one_le_cast _)
  exact ⟨spUnit ι δ, ⟨δ, rfl⟩,
    standard.of_gramCols_eq (τ.polarizationForm_smul δ)⟩
theorem framed_size :
    (framedVariation (dvd_refl (largeThetaLevel (Fintype.card ι)))).SizeLE
      (ack 5 (ack 5 (Fintype.card ι + 80))) := by
  have h := sizeLE_periodVariation (ι := ι)
  refine { toHasEquationsOfSize := h.toHasEquationsOfSize
           rank_le := h.rank_le
           hasLevelCovers := h.hasLevelCovers
           exists_isLatticeMetric σ' s' b_le := ?_ }
  have le : Fintype.card ι ≤ σ'.dim s' := le_of_ack_ack_le (by omega) b_le
  exact ⟨_, (framedVariation (dvd_refl (largeThetaLevel (Fintype.card ι)))).isLatticeMetric
    fun _ ↦ sp_comparable le⟩

def FramedMove (τ : SiegelSpace ι) (σ : GrowthScale) (s : ℕ) : Prop :=
  ∃ τ' : SiegelSpace ι, τ' ≠ τ ∧
  ∃ S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ), ∃ γ : symplecticGroup ι ℤ,
  (∀ z ∈ S, ∀ i j, ((γ.1 * z * γ⁻¹.1) i j).natAbs ≤ σ s) ∧
  (∃ N ≤ σ (s + 10), τ.IsAveragingRing N (Subring.centralizer S)) ∧
  let A := Algebra.adjoin ℝ ((·.map (Int.cast : ℤ → ℝ)) '' S)
  τ.complexStructure - τ'.complexStructure ∈ A ∧
  ∀ v ∈ A, v * τ.complexStructure - τ.complexStructure * v ∈ A

set_option maxHeartbeats 1600000 in
theorem framed_moving
    (card : Fintype.card ((ι ⊕ ι) × (ι ⊕ ι)) ≤ σ.dim s)
    (link : (framedVariation large).HasGaloisDegeneration τ (σ s)) :
    FramedMove τ σ s := by
  obtain ⟨𝔡, start, generators, spans⟩ := link
  set J := τ.complexStructure
  let L := framedVariation large
  let T := Set.range (L.φ ∘ 𝔡.monodromyQuotient)
  let A := 𝔡.monodromyAlgebra (L.ρ ℝ)
  obtain ⟨⟨τ', τ'_ne, u_mem⟩, lie_mem⟩ :
      (∃ τ' ≠ τ, J - τ'.complexStructure ∈ A) ∧ ∀ v ∈ A, v * J - J * v ∈ A := by
    simpa [start, L, framedVariation, periodVariation, Ring.lie_def, neg_add_eq_sub]
      using! L.exists_K_sub_mem_and_lie_mem 𝔡
  set u := J - τ'.complexStructure
  have J_mul_mem : J * u ∈ A := by
    have eq : J * u = (2⁻¹ : ℝ) • (u * u - (u * J - J * u)) := by
      simp only [u, J, mul_sub, sub_mul, complexStructure_mul_self]
      module
    rw [eq]
    exact A.smul_mem (sub_mem (mul_mem u_mem u_mem) (lie_mem u u_mem)) _
  let C := Subring.centralizer T
  have mem_C (k : Type) [Field k] [CharZero k] {z} :
      z ∈ C ↔ ∀ v ∈ 𝔡.monodromyAlgebra (L.ρ k), Commute v (z.map (↑)) := by
    rw [mem_centralizer_iff_forall_mem_adjoin k, ← Set.range_comp]
    rfl
  have commute {z} (hz : z ∈ C) : ∀ v ∈ A, Commute v (z.map (↑)) := (mem_C ℝ).1 hz
  have mem (e) (he : IsComplexTorusHom J J e) : e ∈ C :=
    Set.forall_mem_range.2 fun i ↦ commute_of_mem_galoisSpan he (spans i)
  have adjoint_mem (z) (hz : z ∈ C) : (SiegelSpace.symplecticAdjoint z) ∈ C :=
    Set.forall_mem_range.2 fun i ↦ commute_symplecticAdjoint (hz _ ⟨i, rfl⟩)
  have stable (z) (hz : z ∈ C) : J * z.map (↑) * J ∈ spanOver ℤ ℝ C :=
    mem_spanOver_centralizer <| Set.forall_mem_range.2 fun i ↦ mul_mul_mem_centralizer
      τ.complexStructure_mul_self lie_mem (commute hz) _ (Algebra.subset_adjoin ⟨i, rfl⟩)
  have regular := eq_zero_of_forall_trace_mul_eq_zero adjoint_mem stable
  obtain ⟨a, ha, S, small, adjoin_eq⟩ := generators.exists_adjoin_real
  have C_eq : Subring.centralizer S = C := Subring.ext fun z ↦ by
    rw [mem_centralizer_iff_forall_mem_adjoin ℝ, adjoin_eq, mem_C ℝ]
  obtain ⟨N, hN, den⟩ := exists_hasTraceDenominator_centralizer card small (by rwa [C_eq])
  rw [C_eq] at den
  obtain ⟨γ, rfl⟩ := (show a ∈ (spUnit ι).range from ha)
  refine ⟨τ', τ'_ne, S, γ, small, ⟨N, hN, ?_⟩, ?_⟩
  · rw [C_eq]
    exact { den with
      le := mem
      stable
      exists_commute := ⟨u, sub_ne_zero.2 (complexStructure_injective.ne τ'_ne.symm),
        fun _ hw ↦ ⟨commute hw u u_mem, commute hw _ J_mul_mem⟩⟩ }
  · dsimp only
    rw [adjoin_eq]
    exact ⟨u_mem, lie_mem⟩

theorem framed_dichotomy [Nonempty ι] (reduced : τ.IsReduced) (hσ : σ.DimAbsorbs (2 ^ ·))
    (ack_le : ack 5 (ack 5 (Fintype.card ι + 80)) ≤ σ.dim s)
    (index : (τ.levelStabilizer 1).index ∈ Set.Icc 1 (σ s)) :
    (∃ N ≤ σ (s + 123), HasTraceDenominator τ.endomorphismRing N) ∨
    FramedMove τ σ (s + 53) := by
  let M := largeThetaLevel (Fintype.card ι)
  have large : largeThetaLevel (Fintype.card ι) ∣ M := dvd_rfl
  have M_le : M ≤ σ.dim s := (largeThetaLevel_le_ack _).trans <|
    (ack_mono_right 5 ((lt_ack_right ..).le.trans' (by omega))).trans ack_le
  have card_le : Fintype.card ι ≤ σ.dim s := le_of_ack_ack_le (by omega) ack_le
  have few : (τ.levelStabilizer (2 * M ^ 2)).index ∈ Set.Icc 1 (σ (s + 13)) :=
    index_levelStabilizer_mem_Icc_size (r := 5) hσ card_le index
      (GrowthScale.mul_le (s := s + 4)
        (GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)
        (GrowthScale.pow_le_size_succ_of_le_dim (s := s + 3)
          (GrowthScale.le_size_of_le_dim M_le (by omega)) (GrowthScale.le_dim_of_le_add_two (by omega))))
  let k := τ.fieldOfModuli (2 * M ^ 2)
  obtain ⟨_, degree_le⟩ : NumberField k ∧ Module.finrank ℚ k ≤ σ (s + 13) :=
    numberField_fixedPoints few
  obtain (height_le : NumberField.absLogHeight (τ.thetaNull M) ≤ σ (s + 53)) |
      (link : (framedVariation large).HasGaloisDegeneration τ (σ (s + 53))) :=
    framed_size.height_le_or_hasGaloisDegeneration
      (σ.le_dim_of_level_le ack_le le_self_add) hasSzpiroBound hasRatiosIn_fieldOfModuli degree_le
      hσ
  ·
    have low : NumberField.absLogHeight (τ.thetaNull 4) ≤ σ (s + 53) :=
      (absLogHeight_thetaNull_four_le (k := k) hasRatiosIn_fieldOfModuli
        (four_dvd_of_largeThetaLevel_dvd large)).trans height_le
    obtain ⟨N, N_le, den⟩ := endomorphism_estimate (s := s + 53) reduced hσ
      (GrowthScale.le_dim_of_level_le card_le (by omega))
      (index_levelStabilizer_mem_Icc_size (r := 45) hσ card_le index
        (GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) low
    exact Or.inl ⟨N, N_le, den⟩
  · right
    have two := GrowthScale.add_le_dim card_le card_le
    have four := hσ.mul_le_dim_add_two two two
    apply framed_moving _ link
    rw [Fintype.card_prod, Fintype.card_sum]
    exact GrowthScale.le_dim_of_level_le four (by omega)


end Siegel

end
