import Conjectures.BrownianBuriedPoints.Clock.Paid
import Conjectures.BrownianBuriedPoints.Clock.Foundation.Travel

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

variable {P : Measure F} [IsProbabilityMeasure P] {D ε t : ℝ} {f g : Ω}
  {v w z : ℂ} {a : ℝ≥0}

lemma steer (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (hD : 0 < D) (he : 0 < ε) :
    ∃ t : ℝ≥0, ∃ p : ℝ, 0 < p ∧ ∀ w : ℂ, ‖w‖ ≤ D →
      p ≤ (P.prod P).real (travel w ε t) := by
  let d := ε/7
  have hd : 0 < d := div_pos he (by norm_num)
  obtain ⟨τ,c,hc,h⟩ := step_exists hB hd
  obtain ⟨n,hn⟩ := exists_nat_gt (D/d)
  have hn0 : 0 < (n:ℝ) := (by positivity : 0 < D/d).trans hn
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  refine ⟨n*τ,c^n,pow_pos hc n,fun w hw => ?_⟩
  have hv : ‖w/(n:ℂ)‖ ≤ d := by
    rw [norm_div,Complex.norm_natCast,div_le_iff₀ hn0,mul_comm]
    exact hw.trans ((div_lt_iff₀ hd).mp hn).le
  refine (steps hB hc hd h hv n).trans (measureReal_mono ?_)
  rintro f ⟨hf,hs⟩
  rw [mul_div_cancel₀ _ hn'] at hf
  rw [NNReal.coe_mul,NNReal.coe_natCast]
  refine ⟨hf.trans (by unfold d; linarith),?_⟩
  intro s hs'
  obtain ⟨i,hi,hh⟩ := hs s hs'
  refine ⟨i/(n:ℝ),⟨by positivity,(div_le_one hn0).mpr (by exact_mod_cast hi)⟩,?_⟩
  rw [Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast,div_mul_eq_mul_div]
  rw [← mul_div_assoc] at hh
  exact hh.trans_eq (by unfold d; ring)

lemma travel_bound (hf : f ∈ travel w ε t) (s : ℝ) (hs : s ∈ Icc 0 t) :
    ‖v + X f s‖ ≤ ‖v‖ + ‖w‖ + ε := by
  obtain ⟨b,hb,hb'⟩ := hf.2 s hs
  have h := norm_sub_norm_le (X f s) ((b:ℂ)*w)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hb.1] at h
  exact (norm_add_le _ _).trans (by
    linarith [mul_le_of_le_one_left (norm_nonneg w) hb.2])

lemma paste_before (a : ℝ≥0) (z : ℂ) (f g : Ω) {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (fun w => z+w) (T f a) (trace z (paste a f g) (a+t)) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,⟨hs.1,by linarith [hs.2]⟩,by dsimp only; rw [X_paste_before hs.2]⟩

lemma paste_late (a : ℝ≥0) (z : ℂ) (f : Ω) (hg : X g 0 = 0) (t : ℝ) :
    trace (z+X f a) g t ⊆ trace z (paste a f g) (a+t) := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨a+s,⟨add_nonneg a.2 hs.1,add_le_add_right hs.2 _⟩,by
    dsimp only; rw [X_paste_after hs.1 _ _ hg,add_assoc]⟩

lemma paste_stay (hg : X g 0 = 0)
    (hf : ∀ s ∈ Icc (0:ℝ) a, ‖z+X f s‖ < D)
    (hs : ∀ s ∈ Icc 0 t, ‖z+X f a + X g s‖ < D) :
    ∀ s ∈ Icc 0 ((a:ℝ)+t), ‖z+X (paste a f g) s‖ < D := by
  intro s hs'
  rcases le_total s (a:ℝ) with h|h
  · rw [X_paste_before h]; exact hf _ ⟨hs'.1,h⟩
  have he := X_paste_after (t := a) (sub_nonneg.mpr h) f g hg
  rw [add_sub_cancel] at he
  rw [he,← add_assoc]
  exact hs _ ⟨sub_nonneg.mpr h,by linarith [hs'.2]⟩

end
end Conjectures.BrownianBuriedPoints.ClockAux
