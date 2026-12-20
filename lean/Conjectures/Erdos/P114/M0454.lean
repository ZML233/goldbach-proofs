import Conjectures.Erdos.P114.M0437
noncomputable section
open Polynomial MeasureTheory Filter
open scoped ENNReal
namespace EHP
theorem affineLineDeficit_eq_of_inverse_eq (p q : ℂ[X]) (hp : p.Monic) (hq : q.Monic)
    (hn : 0 < p.natDegree) (hdeg : q.natDegree = p.natDegree)
    (w₀ u w₁ v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (heq : affineRealInverse p w₀ u = affineRealInverse q w₁ v) :
    affineLineDeficit p w₀ u = affineLineDeficit q w₁ v := by
  have hnq : 0 < q.natDegree := by rwa [hdeg]
  have H₁ := affineLineDeficit_crofton p hp hn w₀ u hu
  have H₂ := affineLineDeficit_crofton q hq hnq w₁ v hv
  rw [hdeg, ← heq] at H₂
  have H := congrArg ENNReal.toReal (H₁.trans H₂.symm)
  have hp0 := affineLineDeficit_nonneg p hp hn w₀ u hu
  have hq0 := affineLineDeficit_nonneg q hq hnq w₁ v hv
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * affineLineDeficit p w₀ u),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * affineLineDeficit q w₁ v)] at H
  linarith
theorem affineLineTruncation_add_C (p : ℂ[X]) (c w₀ u : ℂ) (R : ℝ) :
    affineLineTruncation (p + C c) (w₀ + c) u R = affineLineTruncation p w₀ u R := by
  ext z
  simp only [affineLineTruncation, natDegree_add_C, Set.mem_preimage, Set.mem_image, eval_add, eval_C]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, by linear_combination he⟩
  · rintro ⟨t, ht, he⟩
    exact ⟨t, ht, by linear_combination he⟩
theorem affineLineDeficit_add_C (p : ℂ[X]) (c w₀ u : ℂ) :
    affineLineDeficit (p + C c) (w₀ + c) u = affineLineDeficit p w₀ u := by
  simp only [affineLineDeficit, natDegree_add_C, affineLineTruncation_add_C]
theorem affineRealInverse_neg_direction (p : ℂ[X]) (w₀ u : ℂ) :
    affineRealInverse p w₀ (-u) = affineRealInverse p w₀ u := by
  ext z
  simp only [affineRealInverse, Set.mem_preimage, Set.mem_range]
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨-t, ?_⟩ <;>
    simpa only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using ht
theorem affineLineDeficit_neg_direction (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    affineLineDeficit p w₀ (-u) = affineLineDeficit p w₀ u :=
  affineLineDeficit_eq_of_inverse_eq p p hp hp hn rfl w₀ (-u) w₀ u (by simpa using hu) hu
    (affineRealInverse_neg_direction p w₀ u)
theorem affineRealInverse_change_origin (p : ℂ[X]) (w₀ u : ℂ) (s : ℝ) :
    affineRealInverse p (w₀ + u * (s : ℂ)) u = affineRealInverse p w₀ u := by
  ext z
  simp only [affineRealInverse, Set.mem_preimage, Set.mem_range]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨s + t, ?_⟩
    rw [Complex.ofReal_add]
    linear_combination ht
  · rintro ⟨t, ht⟩
    refine ⟨t - s, ?_⟩
    rw [Complex.ofReal_sub]
    linear_combination ht
theorem affineLineDeficit_change_origin (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) (s : ℝ) :
    affineLineDeficit p (w₀ + u * (s : ℂ)) u = affineLineDeficit p w₀ u :=
  affineLineDeficit_eq_of_inverse_eq p p hp hp hn rfl (w₀ + u * (s : ℂ)) u w₀ u hu hu
    (affineRealInverse_change_origin p w₀ u s)
end EHP
