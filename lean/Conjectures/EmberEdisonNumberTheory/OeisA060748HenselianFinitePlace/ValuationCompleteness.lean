import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.Valuation.Discrete.RankOne
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Topology.Algebra.Valued.ValuedField

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Naganori Yamaguchi (assisted by OpenAI Codex).
https://github.com/n-yamaguchi-0729/SawinTotallyRealTowers
-/

universe u v
namespace ValuationTheory
noncomputable section
namespace Valuations

private theorem mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
    {K : Type u} [Field K] {Gamma : Type v} [LinearOrderedCommGroupWithZero Gamma]
    (val : Valuation K Gamma) [val.IsRankOneDiscrete]
    {pi x : val.valuationSubring}
    (hpi : val.IsUniformizer (pi : K)) (n : ℕ) :
    x ∈ IsLocalRing.maximalIdeal val.valuationSubring ^ n ↔
      val (x : K) ≤ val ((pi ^ n : val.valuationSubring) : K) := by
  rw [hpi.is_generator, Ideal.span_singleton_pow]
  simpa [Ideal.mem_span_singleton] using
    (Valuation.Integers.dvd_iff_le
      (Valuation.valuationSubring.integers (v := val))
      (x := pi ^ n) (y := x))

theorem rankOneDiscreteValuationSubring_isAdic
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete] :
    IsAdic
      (IsLocalRing.maximalIdeal
        (Valued.v : Valuation K Gamma).valuationSubring) := by
  let val := (Valued.v : Valuation K Gamma)
  let : IsTopologicalRing val.valuationSubring :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  rcases Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial val with
    ⟨pi, hpi⟩
  rw [isAdic_iff]
  constructor
  · intro n
    have h_radius_ne :
        val (((pi ^ n : val.valuationSubring) : K)) ≠ 0 := by
      change val ((pi : K) ^ n) ≠ 0
      rw [map_pow]
      exact pow_ne_zero n hpi.val_ne_zero
    have h_restrict_radius_ne :
        val.restrict (((pi ^ n : val.valuationSubring) : K)) ≠ 0 := by
      simpa using h_radius_ne
    have h_open_ball_restrict : IsOpen
        {x : K |
          val.restrict x ≤
            val.restrict (((pi ^ n : val.valuationSubring) : K))} :=
      Valued.isOpen_closedBall K h_restrict_radius_ne
    have h_open_ball : IsOpen
        {x : K |
          val x ≤ val (((pi ^ n : val.valuationSubring) : K))} := by
      simpa only [val.restrict_le_iff] using h_open_ball_restrict
    have h_preimage_open : IsOpen
        {x : val.valuationSubring |
          val (x : K) ≤ val (((pi ^ n : val.valuationSubring) : K))} :=
      h_open_ball.preimage continuous_subtype_val
    convert h_preimage_open using 1
    ext x
    exact
      (mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
          (val := val) (pi := pi) hpi n)
  · intro s hs
    rcases
        (mem_nhds_subtype (val.valuationSubring : Set K)
          (0 : val.valuationSubring) s).1 hs with
      ⟨t, ht, hts⟩
    rcases (Valued.hasBasis_nhds_zero K Gamma).mem_iff.mp ht with
      ⟨gamma, _hgamma, hgamma_t⟩
    have : MulArchimedean val.ValueGroup₀ :=
      (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt val).symm.mulArchimedean
    have hpi_restrict : val.restrict (pi : K) < 1 :=
      val.restrict_lt_one_iff.mpr hpi.val_lt_one
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hpi_restrict gamma
    refine ⟨n, ?_⟩
    intro x hx
    apply hts
    apply hgamma_t
    change val.restrict (x : K) < gamma.1
    have hx_le :=
      (mem_maximalIdeal_pow_iff_valuation_le_uniformizer_pow
        (val := val) (pi := pi) hpi n).mp hx
    calc
      val.restrict (x : K) ≤ val.restrict (((pi ^ n : val.valuationSubring) : K)) :=
        val.restrict_le_iff.mpr hx_le
      _ = val.restrict (pi : K) ^ n := map_pow val.restrict (pi : K) n
      _ < gamma.1 := hn

 
theorem rankOneDiscreteValuationSubring_isAdicComplete
    {K : Type u} [Field K] {Gamma : Type v}
    [LinearOrderedCommGroupWithZero Gamma]
    [Valued K Gamma]
    [(Valued.v : Valuation K Gamma).IsRankOneDiscrete]
    [CompleteSpace K] :
    IsAdicComplete
      (IsLocalRing.maximalIdeal
        (Valued.v : Valuation K Gamma).valuationSubring)
      (Valued.v : Valuation K Gamma).valuationSubring := by
  let val := (Valued.v : Valuation K Gamma)
  let : IsUniformAddGroup val.valuationSubring :=
    val.valuationSubring.toAddSubgroup.isUniformAddGroup
  let : IsTopologicalRing val.valuationSubring :=
    Subring.instIsTopologicalRing val.valuationSubring.toSubring
  let : CompleteSpace val.valuationSubring :=
    (Valued.isClosed_valuationSubring K).completeSpace_coe
  exact rankOneDiscreteValuationSubring_isAdic.isAdicComplete_iff.2
    ⟨inferInstance, inferInstance⟩

 

end Valuations
end
end ValuationTheory
