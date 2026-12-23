import Mathlib

theorem Conjectures.CenterManuscripts.ParityLocalFactorisation : (
by
  classical
  exact ∀ (F g : ℂ → ℂ) (m : ℕ) (w : ℂ), ContinuousAt g 0 → g 0 ≠ 0 → (∀ᶠ t in nhdsWithin (0 : ℂ) ({0}ᶜ), F (1+t)=t^m*g t) → (∀ᶠ t in nhdsWithin (0 : ℂ) ({0}ᶜ), F (1-t)=w*F (1+t)) → w=(-1:ℂ)^m) := by
  classical
  intro F g m w hg hg0 hA hB
  have hneg_tend : Filter.Tendsto (fun t : ℂ => -t) (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhdsWithin (0 : ℂ) ({0}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(show ContinuousAt (fun t : ℂ => -t) 0 from continuous_neg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
    intro hzero
    exact ht (neg_eq_zero.mp hzero)
  have hA_neg : ∀ᶠ t in nhdsWithin (0 : ℂ) ({0}ᶜ), F (1 - t) = (-t)^m * g (-t) := by
    have h := hneg_tend.eventually hA
    simpa [sub_eq_add_neg] using h
  have heq : ∀ᶠ t in nhdsWithin (0 : ℂ) ({0}ᶜ), (-1 : ℂ)^m * g (-t) = w * g t := by
    filter_upwards [hA, hA_neg, hB, self_mem_nhdsWithin] with t htA htAneg htB htmem
    have ht0 : t ≠ 0 := by simpa using htmem
    have h1 : (-t)^m * g (-t) = w * (t^m * g t) := by
      rw [← htAneg, htB, htA]
    have hpow : (-t)^m = (-1 : ℂ)^m * t^m := by
      rw [← neg_one_mul t, mul_pow]
    rw [hpow] at h1
    have h2 : t^m * ((-1 : ℂ)^m * g (-t)) = t^m * (w * g t) := by
      calc t^m * ((-1 : ℂ)^m * g (-t)) = ((-1 : ℂ)^m * t^m) * g (-t) := by ring
        _ = w * (t^m * g t) := h1
        _ = t^m * (w * g t) := by ring
    exact mul_left_cancel₀ (pow_ne_zero m ht0) h2
  have hlimL : Filter.Tendsto (fun t : ℂ => (-1 : ℂ)^m * g (-t)) (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhds ((-1 : ℂ)^m * g 0)) := by
    have hnegcont : ContinuousAt (fun t : ℂ => -t) 0 := continuous_neg.continuousAt
    have hcomp : ContinuousAt (g ∘ fun t : ℂ => -t) 0 := ContinuousAt.comp (f := fun t : ℂ => -t) (x := (0 : ℂ)) (by simpa using hg) hnegcont
    have hcg : ContinuousAt (fun t : ℂ => g (-t)) 0 := by
      change ContinuousAt (g ∘ fun t : ℂ => -t) 0
      exact hcomp
    exact (hcg.const_mul ((-1 : ℂ)^m)).tendsto.mono_left nhdsWithin_le_nhds
  have hlimR : Filter.Tendsto (fun t : ℂ => w * g t) (nhdsWithin (0 : ℂ) ({0}ᶜ)) (nhds (w * g 0)) := by
    exact (hg.const_mul w).tendsto.mono_left nhdsWithin_le_nhds
  have hlimEq : (-1 : ℂ)^m * g 0 = w * g 0 := tendsto_nhds_unique (hlimL.congr' heq) hlimR
  exact (mul_right_cancel₀ hg0 hlimEq).symm
