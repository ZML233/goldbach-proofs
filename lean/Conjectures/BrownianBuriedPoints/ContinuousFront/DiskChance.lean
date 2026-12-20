import Conjectures.BrownianBuriedPoints.ContinuousFront.FrameMargin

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

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P] {ι : Type}
  {d : ι → ℝ} {B : Set ℝ} {z u w : ℂ} {a b ε p : ℝ}

lemma displaced_disk (ha : 0 < a) (hu : dist u (z - a) ≤ ε*a)
    (hw : ε*(1+b/a) < dist (-1+w) (-((b/a:ℝ):ℂ))) :
    ε*b < dist (u + (a:ℂ)*w) (z-b) := by
  have he : dist (z - a + (a:ℂ)*w) (z-b) = a * dist (-1+w) (-((b/a:ℝ):ℂ)) := by
    rw [dist_eq_norm,dist_eq_norm,← show ‖(a:ℂ)‖ * ‖-1+w - -((b/a:ℝ):ℂ)‖ = a * ‖-1+w - -((b/a:ℝ):ℂ)‖ by rw [Complex.norm_real,Real.norm_of_nonneg ha.le],← norm_mul]
    congr 1
    rw [Complex.ofReal_div,mul_sub,mul_neg,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]
    ring
  have hl := mul_lt_mul_of_pos_left hw ha
  rw [← he,← mul_assoc,mul_comm a ε,mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ ha.ne'] at hl
  have ht := dist_triangle (z - a + (a:ℂ)*w) (u+(a:ℂ)*w) (z-b)
  rw [dist_add_right,dist_comm (z - a)] at ht
  linarith

def ratios (d : ι → ℝ) (B : Set ℝ) :=
  ∀ i j, j ≠ i → d j / d i ∈ Icc (1/4:ℝ) 4 → d j / d i ∈ B

lemma scale_clearFrame (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (hd : ∀ i, 0 < d i) (hb : ratios d B)
    (hp : p ≤ (P.prod P).real (clearFrame B ε)) : diskChance (P.prod P) p ε d := by
  intro z i u hu
  have ha := hd i
  obtain ⟨τ,hτ,φ,hφ,hs⟩ := zoom hB.toIsPreBrownianReal (Complex.ofReal_ne_zero.mpr ha.ne')
  refine hp.trans (image_probability hφ ?_)
  rintro f ⟨t,ht,hf,hsafe⟩
  let y := u + (d i:ℂ)
  refine ⟨τ*t,mul_nonneg hτ.le ht,?_,y,?_,?_⟩
  · intro s hst j hj
    have h₀ := div_nonneg hst.1 hτ.le
    have h₁ : s/τ ≤ t := (div_le_iff₀ hτ).mpr (by rw [mul_comm]; exact hst.2)
    have he := hs f (s/τ) h₀
    rw [mul_div_cancel₀ _ hτ.ne'] at he
    rw [he]
    exact displaced_disk ha hu (hsafe _ ⟨h₀,h₁⟩ _ (div_pos (hd j) ha) (hb i j hj))
  · change dist (u + (d i:ℂ)) z ≤ _
    rw [dist_eq_norm,show u + (d i:ℂ) - z = u - (z - d i) from by abel,← dist_eq_norm]; exact hu
  refine fence_scale ha ?_ hf
  rintro _ ⟨s,hst,rfl⟩
  refine ⟨τ*s,⟨mul_nonneg hτ.le hst.1,mul_le_mul_of_nonneg_left hst.2 hτ.le⟩,?_⟩
  dsimp only [y]
  rw [hs f s hst.1]
  ring

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
