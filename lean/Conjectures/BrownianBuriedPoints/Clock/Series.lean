import Conjectures.BrownianBuriedPoints.Clock.Grid

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

lemma dy_sum {C : ℝ} (hc : 0 ≤ C) :
    (∑' j : ℕ, ENNReal.ofReal (C*(dy j)^4)) < ∞ := by
  have he (j : ℕ) : ENNReal.ofReal (C*(dy j)^4) =
      ENNReal.ofReal C * (ENNReal.ofReal ((1/2:ℝ)^4))^j := by
    rw [dy,pow_right_comm,ENNReal.ofReal_mul hc,ENNReal.ofReal_pow (by positivity)]
  simp_rw [he]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  have h : ENNReal.ofReal ((1/2:ℝ)^4) < 1 := ENNReal.ofReal_lt_one.mpr (by norm_num)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt h))

lemma grid_ae {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (E : ∀ j, Cell j → Set α) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ j i, μ (E j i) ≤ ENNReal.ofReal (C*(dy j)^12)) :
    ∀ᵐ p ∂μ, ∀ᶠ j in atTop, ∀ i, p ∉ E j i := by
  have hu (j) : μ (⋃ i, E j i) ≤ ENNReal.ofReal (C*(dy j)^4) := by
    rw [← ofReal_measureReal (measure_ne_top μ (⋃ i, E j i))]
    apply ENNReal.ofReal_le_ofReal
    refine (measureReal_iUnion_fintype_le (E j)).trans ?_
    calc
      _ ≤ ∑ _ : Cell j, C*(dy j)^12 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h j i)
        rwa [ENNReal.toReal_ofReal (by positivity)] at he
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        calc
          _ = C*(dy j)^4*((count j : ℝ)*(dy j)^8) := by ring
          _ = _ := by rw [grid_size,mul_one]
  have he := ae_eventually_notMem (s := fun j => ⋃ i, E j i)
    ((tsum_le_tsum (f := fun j => μ (⋃ i, E j i)) (g := fun j => ENNReal.ofReal (C*(dy j)^4)) hu).trans_lt (dy_sum hc)).ne
  filter_upwards [he] with p hp
  exact hp.mono fun _ hj i h' => hj (mem_iUnion.mpr ⟨i,h'⟩)

end
end Conjectures.BrownianBuriedPoints.ClockAux
