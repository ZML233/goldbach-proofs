import Conjectures.BrownianBuriedPoints.Clock.Paid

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

variable {S U : Set ℂ} {r k B m : ℝ} {x u z : ℂ} {f g : Ω}

lemma scale_fence (hk : 0 < k) (hs : MapsTo (fun z => (k:ℂ)*z) S U)
    (hf : fence r S) : fence (k*r) U := by
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  intro F
  obtain ⟨E,he⟩ := pull_finite F (mul_right_injective₀ hk')
  obtain ⟨C,hc,hb⟩ := hf E
  refine ⟨(fun z => (k:ℂ)*z) '' C,?_,hb.1.image _ (by fun_prop),?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact ⟨hs (hc hw).1,fun h' => (hc hw).2 (he w h')⟩
  intro D hd x hx hx' y hy hy'
  obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := hb.2 _ (hd.image (fun z => z/(k:ℂ)) (by fun_prop))
    _ (mem_image_of_mem _ hx) (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hk.le,div_le_iff₀ hk]; linarith)
    _ (mem_image_of_mem _ hy) (by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hk.le,le_div_iff₀ hk]; linarith)
  exact ⟨w,hw,_,hw',mul_div_cancel₀ _ hk'⟩

lemma scale_pocket (hk : 0 < k) (hs : MapsTo (fun z => (k:ℂ)*z) S U)
    (hp : pocket S r x) : pocket U (k*r) ((k:ℂ)*x) := by
  obtain ⟨hx,y,hy,hh⟩ := hp
  refine ⟨?_,(k:ℂ)*y,?_,convey (by fun_prop)
    (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr hk.ne')) hs hh⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le]
    linarith [mul_le_mul_of_nonneg_left hx hk.le]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le]
  linarith [mul_le_mul_of_nonneg_left hy hk.le]

lemma scale_paid (hk : 0 < k) (hz : z = (k:ℂ)*u)
    (he : ∀ s : ℝ, 0 ≤ s → X g (k^2*s) = (k:ℂ) * X f s) (hf : f ∈ paid u B m) :
    g ∈ paid z (B*k) (m*k^2) := by
  obtain ⟨t,ht,hs,r,hr,hr',hF,A,hA,hA',hp⟩ := hf
  have hk' := sq_pos_of_pos hk
  have hh (s) (h : 0 ≤ s) : z + X g (k^2*s) = (k:ℂ)*(u+X f s) := by
    rw [he _ h,hz,mul_add]
  have hi (s) (h : s ∈ Icc 0 t) : k^2*s ∈ Icc 0 (k^2*t) :=
    ⟨mul_nonneg hk'.le h.1,mul_le_mul_of_nonneg_left h.2 hk'.le⟩
  have hm : MapsTo (fun w => (k:ℂ)*w) (trace u f t) (trace z g (k^2*t)) := by
    rintro _ ⟨s,h,rfl⟩
    exact ⟨_,hi _ h,hh _ h.1⟩
  refine ⟨k^2*t,mul_nonneg hk'.le ht,?_,k*r,mul_pos hk hr,?_,scale_fence hk hm hF,
    (fun s => k^2*s) '' A,?_,?_,?_⟩
  · intro s h
    have h₀ := div_nonneg h.1 hk'.le
    have h₁ : s/k^2 ≤ t := (div_le_iff₀ hk').mpr (by rw [mul_comm]; exact h.2)
    have he' := hh _ h₀
    rw [mul_div_cancel₀ _ hk'.ne'] at he'
    rw [he',norm_mul,Complex.norm_real,Real.norm_of_nonneg hk.le,mul_comm B]
    exact mul_lt_mul_of_pos_left (hs _ ⟨h₀,h₁⟩) hk
  · rw [mul_comm B]; exact mul_le_mul_of_nonneg_left hr' hk.le
  · rintro _ ⟨s,h,rfl⟩
    exact hi _ (hA h)
  · rw [time_scale hk',mul_comm m]
    exact mul_le_mul_of_nonneg_left hA' hk'.le
  rintro _ ⟨s,h,rfl⟩
  rw [hh _ (hA h).1]
  exact scale_pocket hk hm (hp _ h)

variable {P : Measure F} [IsProbabilityMeasure P] {p : ℝ}

def supply (μ : Measure Ω) (B m p : ℝ) :=
  ∀ k : ℝ, 0 < k → ∀ z : ℂ, ‖z‖ = k → p ≤ μ.real (paid z (B*k) (m*k^2))

lemma grow (hB : IsPreBrownianReal (fun t (x : F) => x t) P)
    (h : ∀ u : ℂ, ‖u‖ = 1 → p ≤ (P.prod P).real (paid u B m)) :
    supply (P.prod P) B m p := by
  intro k hk z hz
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  obtain ⟨τ,_,ht,φ,hφ,hx⟩ := zoom_timed hB hk'
  rw [Complex.norm_real,Real.norm_of_nonneg hk.le] at ht
  have hu : ‖z/(k:ℂ)‖ = 1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hk.le,hz,div_self hk.ne']
  refine (h _ hu).trans (image_probability hφ ?_)
  intro f hf
  refine scale_paid hk (mul_div_cancel₀ _ hk').symm ?_ hf
  intro s hs
  rw [← ht]; exact hx f _ hs

end
end Conjectures.BrownianBuriedPoints.ClockAux
