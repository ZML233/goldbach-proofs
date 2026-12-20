import Conjectures.BrownianBuriedPoints.FiniteContact.Links

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules Excursions, Avoidance, FrozenTargets,
Splice and Intersection, Apache-2.0.
-/

open Set Topology Filter MeasureTheory ProbabilityTheory
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def Limits (μ : Measure Ω) := ∃ c : ℕ → ℝ,
  (∀ n : ℕ, 2 ≤ n → 0 < c n ∧
    Tendsto (fun r => Real.log (-Real.log r) * μ.real (arms r n)) (𝓝[>] 0) (𝓝 (c n))) ∧
    sInf (c '' Ici 2) = 0

lemma normalized_small {μ : Measure Ω} [IsProbabilityMeasure μ] (hl : Limits μ)
    (ε : ℝ) (he : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (1 + Real.log n) * μ.real {f | ∀ m, f ∈ arms ((1/2:ℝ)^n) m} < ε := by
  obtain ⟨c,hc,hc0⟩ := hl
  obtain ⟨_,⟨m,hm,rfl⟩,hcm⟩ := exists_lt_of_csInf_lt
    (show (c '' Ici 2).Nonempty from ⟨_,2,by simp,rfl⟩)
    (show sInf (c '' Ici 2) < ε/2 by rw [hc0]; linarith)
  have ht := (hc m hm).2.comp (tendsto_pow_atTop_nhdsWithin_zero_of_lt_one
    (by norm_num : (0:ℝ) < 1/2) (by norm_num))
  have ht' : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually (gt_mem_nhds hcm),
    ht'.eventually (eventually_ge_atTop (1 - 2 * Real.log (Real.log 2)))] with n hn h hlog
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by linarith
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hid : Real.log (-Real.log ((1/2:ℝ)^n)) = Real.log n + Real.log (Real.log 2) := by
    rw [Real.log_pow,one_div,Real.log_inv,mul_neg,neg_neg,Real.log_mul hn0.ne' hl2.ne']
  change Real.log (-Real.log ((1/2:ℝ)^n)) * μ.real (arms _ m) < ε/2 at h
  rw [hid] at h
  have hnlog := Real.log_nonneg hn1
  have hle := measureReal_mono (μ := μ) (s₁ := {f | ∀ j, f ∈ arms ((1/2:ℝ)^n) j})
    (s₂ := arms ((1/2:ℝ)^n) m) (fun _ hf => hf m)
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle (by linarith)) ?_
  linarith only [h,mul_le_mul_of_nonneg_right (show 1 + Real.log n ≤
    2 * (Real.log n + Real.log (Real.log 2)) by linarith)
    (measureReal_nonneg (μ := μ) (s := arms ((1/2:ℝ)^n) m))]

theorem no_uniform_links {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (hl : Limits (P.prod P))
    {L : Links} {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hu : L.uniform (P.prod P) p) : False := by
  refine Walk.not_small hp hp' fun ε he => ?_
  filter_upwards [normalized_small hl ε he,eventually_ge_atTop 2] with n hn hn'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (amplify hB hp hp' hu n hn')
    (add_nonneg zero_le_one (Real.log_nonneg hn1))) hn

theorem reduction {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (hl : Limits (P.prod P))
    (build : (0 < (P.prod P) {f | ¬BoundedOrder (T f 1)}) →
      ∃ L : Links, ∃ p : ℝ, 0 < p ∧ p ≤ 1 ∧ L.uniform (P.prod P) p) :
    (∀ᶠ f in ae (P.prod P), Good (T f 1)) ∧
      (P.prod P) {f | ¬IsTotallyDisconnected (KSet (T f 1))} = 0 := by
  apply conclusions_of_bounded
  rw [ae_iff]
  by_contra h
  obtain ⟨L,p,hp,hp',hu⟩ := build (pos_of_ne_zero h)
  exact no_uniform_links hB hl hp hp' hu

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
