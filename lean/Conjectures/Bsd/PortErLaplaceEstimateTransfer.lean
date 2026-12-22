import Mathlib

open Filter

theorem Conjectures.Bsd.PortErLaplaceEstimateTransfer : (by
  classical
  exact
    ∀ (L : ℂ → ℂ) (Z A M : ℝ → ℝ) (r : ℕ), ContinuousAt Z 0 → ContinuousAt M 0 → 0 < M 0 →
     (∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re = Z x - A x / M x) →
     (∀ d : ℝ, d < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), d * M 0 < -x * A x) →
     ∀ c : ℝ, c < r → ∀ᶠ x : ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)), c < (fun x : ℝ => x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re) x) := by
  classical
  intro L Z A M r hZ hM hM0 heq hA c hc
  obtain ⟨d, hcd, hdr⟩ : ∃ d : ℝ, c < d ∧ d < (r : ℝ) :=
    ⟨(c + (r : ℝ)) / 2, by linarith, by linarith⟩
  have hxZ : Tendsto (fun x : ℝ => x * Z x) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    have hx : Tendsto (fun x : ℝ => x) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (0 : ℝ)) :=
      (tendsto_id (x := nhds (0 : ℝ))).mono_left nhdsWithin_le_nhds
    have hZt : Tendsto Z (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (Z 0)) :=
      (show Tendsto Z (nhds (0 : ℝ)) (nhds (Z 0)) from hZ).mono_left nhdsWithin_le_nhds
    have h := hx.mul hZt
    simpa using h
  have hT : Tendsto (fun x : ℝ => x * Z x + d * M 0 / M x)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds d) := by
    have hMt : Tendsto M (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (M 0)) :=
      (show Tendsto M (nhds (0 : ℝ)) (nhds (M 0)) from hM).mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun x : ℝ => d * M 0 / M x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (d * M 0 / M 0)) :=
      (tendsto_const_nhds (x := d * M 0)).div hMt hM0.ne'
    have h := hxZ.add hdiv
    have hd : d * M 0 / M 0 = d := mul_div_cancel_right₀ d hM0.ne'
    rw [hd] at h
    simpa using h
  have hpos : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), c < x * Z x + d * M 0 / M x :=
    hT.eventually (Ioi_mem_nhds hcd)
  have hMpos : ∀ᶠ x : ℝ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < M x := by
    have h := (show Tendsto M (nhds (0 : ℝ)) (nhds (M 0)) from hM).eventually (Ioi_mem_nhds hM0)
    exact h.filter_mono nhdsWithin_le_nhds
  filter_upwards [hpos, hA d hdr, heq, hMpos] with x hx hAd heqhd hMx
  have hstep : x * Z x + d * M 0 / M x < x * Z x + (-x * A x) / M x := by
    have hq := div_lt_div_of_pos_right hAd hMx
    linarith
  have heq2 : x * Z x + (-x * A x) / M x = x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re := by
    rw [heqhd]
    field_simp [hMx.ne']
    ring
  calc c < x * Z x + d * M 0 / M x := hx
    _ < x * Z x + (-x * A x) / M x := hstep
    _ = x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re := heq2
