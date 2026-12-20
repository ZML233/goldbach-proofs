import Conjectures.BrownianBuriedPoints.ContinuousFront.Skipped
import Conjectures.BrownianBuriedPoints.ContinuousFront.Seal
import Conjectures.BrownianBuriedPoints.ContinuousFront.Porous

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

lemma zoom_timed {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsPreBrownianReal (fun t (x : F) => x t) P) {k : ℂ} (hk : k ≠ 0) :
    ∃ τ : ℝ≥0, 0 < (τ:ℝ) ∧ (τ:ℝ) = ‖k‖^2 ∧ ∃ φ : Ω → Ω, MeasurePreserving φ (P.prod P) (P.prod P) ∧
      ∀ f t, 0 ≤ t → X (φ f) (τ*t) = k * X f t := by
  let τ : ℝ≥0 := ⟨‖k‖^2,sq_nonneg _⟩
  have hk0 := norm_pos_iff.mpr hk
  have ht : 0 < (τ:ℝ) := sq_pos_of_pos hk0
  have ht' : τ ≠ 0 := by exact_mod_cast ht.ne'
  refine ⟨τ,ht,rfl,_,(measurePreserving_scaleMap2 hB (inv_ne_zero ht')).comp
    (measurePreserving_rotMap2 hB k.arg),?_⟩
  intro f t h
  have hs : Real.sqrt ((τ⁻¹:ℝ≥0) : ℝ) = ‖k‖⁻¹ := by
    rw [NNReal.coe_inv,Real.sqrt_inv]
    exact congrArg Inv.inv (Real.sqrt_sq hk0.le)
  rw [Function.comp_apply,X_scaleMap2 _ _ (mul_nonneg ht.le h),hs,Complex.ofReal_inv,
    inv_inv,NNReal.coe_inv,inv_mul_cancel_left₀ ht.ne',X_rotMap2,← mul_assoc,
    Complex.norm_mul_exp_arg_mul_I]

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {h a : ℝ}

def fast (h : ℝ) (M : ℕ) := {g | ∃ t ∈ Icc (0:ℝ) M,
  withdrawn h g t ∧ present (package h) (T g t)}

lemma fast_pos (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Lock (P.prod P)) (hh : 0 < h) (hh' : h ≤ 1/64000) :
    ∃ M : ℕ, 0 < (P.prod P).real (fast h M) := by
  by_contra! hn
  have hz (M : ℕ) : (P.prod P) (fast h M) = 0 :=
    by rw [← measureReal_eq_zero_iff]; exact le_antisymm (hn M) measureReal_nonneg
  apply (pattern_pos hB L hh hh').ne'
  rw [measureReal_eq_zero_iff]
  refine measure_mono_null ?_ (measure_iUnion_null hz)
  rintro g ⟨t,ht,hi,hp⟩
  obtain ⟨M,hm⟩ := exists_nat_gt t
  exact mem_iUnion.mpr ⟨M,t,⟨ht,hm.le⟩,hi,hp⟩

lemma holes_choose (he : holes f a (1000*h)) (M m : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r, 0 < r ∧ r < 1/(m+1:ℝ) ∧ r^2*M ≤ δ ∧ emptyDisk f a h r := by
  obtain ⟨r,hr,hb,hr'⟩ := he (min (1/(m+1:ℝ)) (min 1 (δ/(M+1:ℝ)))) (by positivity)
  obtain ⟨hm,hb'⟩ := lt_min_iff.mp hb
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb'
  have ht := (lt_div_iff₀ (show 0 < (M+1:ℝ) by positivity)).mp h₂
  refine ⟨r,hr,hm,?_,hr'⟩
  exact (mul_le_mul_of_nonneg_right (show r^2 ≤ r by nlinarith)
    (Nat.cast_nonneg M)).trans (by linarith)

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
