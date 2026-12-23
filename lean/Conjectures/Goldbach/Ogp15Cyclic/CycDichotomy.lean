import Conjectures.Goldbach.Ogp15Cyclic.CycBase

/-
SPDX-License-Identifier: Apache-2.0
Portions Copyright 2026 Anthropic, PBC
Adapted from the work of Alpöge et al. with Claude, as simplified by Luke Sernau with Claude
in lsernau/abc-lean at revision 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Source modules New.Shimura.GaloisOrbit.Families.GaloisDegeneration and
New.Shimura.CMTorsion.Antilinear. We keep the real monodromy generators and the two periods. See the package entry for acknowledgments.
-/

noncomputable section
section
open Matrix Set Filter Size AffineBranch
namespace UniformizedModel
open PairChart FamilyThroughPair Degeneration
variable {Pt ι : Type} [TopologicalSpace Pt] [Fintype ι] [DecidableEq ι] {M : UniformizedModel Pt}
  {y : Pt} {x : Bool → Pt} {b d X Z N N' r s t : ℕ} {σ : GrowthScale}
  {C : M.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
namespace PairChart.FamilyThroughPair.Degeneration.HasSmallMonodromy
variable {L : M.LevelLattice ι} {𝔡 : R.Degeneration}
theorem exists_adjoin_real (h : 𝔡.HasSmallMonodromy L N) :
    ∃ a ∈ L.frames, ∃ S : Set (Matrix ι ι ℤ),
      (∀ z ∈ S, ∀ i j, ((a * z * a⁻¹.1) i j).natAbs ≤ N) ∧
        Algebra.adjoin ℝ ((·.map (↑)) '' S) = 𝔡.monodromyAlgebra (L.ρ ℝ) := by
  obtain ⟨a, a_mem, D, ⟨pos, -⟩, spans⟩ := h
  let S := 𝔡.smallMatrices N L.φ a
  have mem {S} {z : Matrix ι ι ℤ} (hz : z ∈ Submodule.span ℤ S) :
      z.map (↑) ∈ Algebra.adjoin ℝ ((·.map ((↑) : ℤ → ℝ)) '' S) :=
    Algebra.span_le_adjoin ℝ _ <| Submodule.span_subset_span ℤ ℝ _ <|
      Submodule.apply_mem_span_image_of_mem_span (Algebra.linearMap ℤ ℝ).mapMatrix hz
  refine ⟨a, a_mem, S, fun _ ↦ And.right, le_antisymm ?_ ?_⟩
  ·
    refine Algebra.adjoin_le (forall_mem_image.2 fun z hz ↦ ?_)
    simpa only [← range_comp'] using! mem hz.1
  ·
    refine Algebra.adjoin_le (range_subset_iff.2 fun i ↦ ?_)
    have multiple : D • L.φ (𝔡.monodromyQuotient i) ∈ Submodule.span ℤ S :=
      spans _ 1 one_ne_zero (by simpa using! Submodule.subset_span (mem_range_self i))
    replace multiple := mem multiple
    rwa [map_intCast_nsmul_eq_smul, ← Subalgebra.mem_toSubmodule,
      Submodule.smul_mem_iff _ (by positivity)] at multiple

end PairChart.FamilyThroughPair.Degeneration.HasSmallMonodromy
end UniformizedModel
end

open Matrix Module SiegelSpace ProfiniteInt
namespace Cyc

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Moving (τ : SiegelSpace ι) (H : ℕ) : Prop :=
  ∃ τ' : SiegelSpace ι, τ' ≠ τ ∧
  ∃ S : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ), ∃ a : (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)ˣ,
  (∀ z ∈ S, ∀ i j, ((a.1 * z * a⁻¹.1) i j).natAbs ≤ H) ∧
  (∃ N, τ.IsAveragingRing N (Subring.centralizer S)) ∧
  let A := Algebra.adjoin ℝ ((·.map (Int.cast : ℤ → ℝ)) '' S)
  τ.complexStructure - τ'.complexStructure ∈ A ∧
  ∀ v ∈ A, v * τ.complexStructure - τ.complexStructure * v ∈ A

end Cyc

namespace Siegel
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s M : ℕ}
  [NeZero M] {large : largeThetaLevel (Fintype.card ι) ∣ M}

theorem cyc_moving
    (card : Fintype.card ((ι ⊕ ι) × (ι ⊕ ι)) ≤ σ.dim s)
    (link : (periodVariation large).HasGaloisDegeneration τ (σ s)) :
    Cyc.Moving τ (σ s) := by
  obtain ⟨𝔡, start, generators, spans⟩ := link
  set J := τ.complexStructure
  let L := periodVariation large
  let T := Set.range (L.φ ∘ 𝔡.monodromyQuotient)
  let A := 𝔡.monodromyAlgebra (L.ρ ℝ)
  obtain ⟨⟨τ', τ'_ne, u_mem⟩, lie_mem⟩ :
      (∃ τ' ≠ τ, J - τ'.complexStructure ∈ A) ∧ ∀ v ∈ A, v * J - J * v ∈ A := by
    simpa [start, L, periodVariation, Ring.lie_def, neg_add_eq_sub]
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
  obtain ⟨a, -, S, small, adjoin_eq⟩ := generators.exists_adjoin_real
  have C_eq : Subring.centralizer S = C := Subring.ext fun z ↦ by
    rw [mem_centralizer_iff_forall_mem_adjoin ℝ, adjoin_eq, mem_C ℝ]
  obtain ⟨N, -, den⟩ := exists_hasTraceDenominator_centralizer card small (by rwa [C_eq])
  rw [C_eq] at den
  refine ⟨τ', τ'_ne, S, a, small, ⟨N, ?_⟩, ?_⟩
  · rw [C_eq]
    exact { den with
      le := mem
      stable
      exists_commute := ⟨u, sub_ne_zero.2 (complexStructure_injective.ne τ'_ne.symm),
        fun _ hw ↦ ⟨commute hw u u_mem, commute hw _ J_mul_mem⟩⟩ }
  · dsimp only
    rw [adjoin_eq]
    exact ⟨u_mem, lie_mem⟩

theorem cyc_dichotomy [Nonempty ι] (reduced : τ.IsReduced) (hσ : σ.DimAbsorbs (2 ^ ·))
    (ack_le : ack 5 (ack 5 (Fintype.card ι + 80)) ≤ σ.dim s)
    (index : (τ.levelStabilizer 1).index ∈ Set.Icc 1 (σ s)) :
    (∃ N ≤ σ (s + 123), HasTraceDenominator τ.endomorphismRing N) ∨
    Cyc.Moving τ (σ (s + 53)) := by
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
      (link : (periodVariation large).HasGaloisDegeneration τ (σ (s + 53))) :=
    sizeLE_periodVariation.height_le_or_hasGaloisDegeneration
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
    apply cyc_moving _ link
    rw [Fintype.card_prod, Fintype.card_sum]
    exact GrowthScale.le_dim_of_level_le four (by omega)


end Siegel
