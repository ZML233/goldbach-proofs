import Conjectures.BrownianBuriedPoints.Clock.Motion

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

variable {P : Measure F} [IsProbabilityMeasure P] {r a b : ℝ}

lemma quiet_bound (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (ha : 0 ≤ a) (hr : 0 < r) (hab : b-a = r^8) :
    (P.prod P) {f | ¬quiet f a b r} ≤ ENNReal.ofReal (2*(fourth P * 256^4)*r^12) := by
  let u : ℝ≥0 := ⟨a,ha⟩
  let d : ℝ≥0 := ⟨r^8,by positivity⟩
  have hd : 0 < (d:ℝ) := by change 0 < r^8; positivity
  have hs : Real.sqrt d = r^4 := by
    rw [show (d:ℝ) = (r^4)^2 by change r^8 = _; ring,Real.sqrt_sq (by positivity)]
  let φ := scaleMap2 d ∘ shiftMap2 u
  have mp : MeasurePreserving φ (P.prod P) (P.prod P) :=
    (measurePreserving_scaleMap2 hB (NNReal.coe_pos.mp hd).ne').comp (measurePreserving_shiftMap2 hB _)
  refine le_trans (measure_mono ?_) ((mp.measure_preimage_le _).trans (large_bound hB hr))
  intro f hn
  by_contra he
  have h (s : ℝ) (hss : s ∈ Icc a b) : dist (X f s) (X f a) ≤ r/128 := by
    have h₀ := sub_nonneg.mpr hss.1
    have h₁ : (s-a)/d ∈ I_unit :=
      ⟨div_nonneg h₀ hd.le,(div_le_one hd).mpr
        ((sub_le_sub_right hss.2 a).trans_eq hab)⟩
    have hle : ‖X (φ f) ((s-a)/d)‖ ≤ 1/(128*r^3) :=
      le_of_not_gt fun h' => he ⟨_,h₁,h'⟩
    rw [show φ f = scaleMap2 d (shiftMap2 u f) from rfl,X_scaleMap2 _ _ h₁.1,hs,
      mul_div_cancel₀ _ hd.ne',X_shiftMap2 _ _ h₀,show (u:ℝ) = a by rfl,add_sub_cancel,
      norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀
        (by positivity : 0 < r^4)] at hle
    rw [dist_eq_norm]
    exact hle.trans_eq (by field_simp)
  apply hn
  intro s hs' t ht
  exact (dist_triangle _ (X f a) _).trans (by
    rw [dist_comm (X f a)]; linarith [h s hs',h t ht])

end
end Conjectures.BrownianBuriedPoints.ClockAux
