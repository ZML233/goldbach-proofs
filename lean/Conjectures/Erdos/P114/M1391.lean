import Conjectures.Erdos.P114.M0441
noncomputable section
namespace EHP
theorem sexticDeficit_interpolation (a₀ a₁ a₂ a₃ a₄ f g r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hv : 0 ≤ v)
    (h₂ : a₂ ≤ f ^ 2) (h₃ : |a₃| ≤ 4 * g) (h₄ : a₄ ≤ 4 * f)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * sexticDeficit a₀ a₁ a₂ a₃ a₄ a + t * sexticDeficit a₀ a₁ a₂ a₃ a₄ b -
      max 0 (48 * f * r ^ 2 + 24 * g * r + 2 * f ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    sexticDeficit a₀ a₁ a₂ a₃ a₄ ((1 - t) * a + t * b) := by
  apply interpolation_lower_bound _ (sexticDeficitFirst a₁ a₂ a₃ a₄)
    (sexticDeficitSecond a₂ a₃ a₄) a b _ t hab (le_max_left _ _) ht
  · exact (show Continuous (sexticDeficit a₀ a₁ a₂ a₃ a₄) from
      continuous_iff_continuousAt.mpr (fun h => (sexticDeficit_hasDerivAt a₀ a₁ a₂ a₃ a₄ h).continuousAt)).continuousOn
  · exact fun h _ => sexticDeficit_hasDerivAt a₀ a₁ a₂ a₃ a₄ h
  · exact fun h _ => sexticDeficitFirst_hasDerivAt a₁ a₂ a₃ a₄ h
  · intro h hh
    exact sexticDeficitSecond_upper_bound a₂ a₃ a₄ f g r v h hf hg hv h₂ h₃ h₄
      (hcell h ⟨hh.1.le, hh.2.le⟩).1 (hcell h ⟨hh.1.le, hh.2.le⟩).2
theorem cubicPhase_height_interpolation (n α β f g F G θ r v a b t : ℝ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hcell : ∀ h ∈ Set.Icc a b, v ≤ |h| ∧ |h| ≤ r) :
    (1 - t) * cubicPhaseTest n α β f g θ a + t * cubicPhaseTest n α β f g θ b -
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (b - a) ^ 2 / 8 ≤
    cubicPhaseTest n α β f g θ ((1 - t) * a + t * b) := by
  have hc := cubicPhase_height_coeff_bounds n α β f g θ hf hg
  rw [cubicPhaseTest_as_sextic]
  apply sexticDeficit_interpolation _ _ _ _ _ F G r v a b t (hf.trans hF) (hg.trans hG) hv
  · exact hc.1.trans (by nlinarith)
  · exact hc.2.1.trans (by linarith)
  · exact hc.2.2.trans (by linarith)
  · exact hab
  · exact ht
  · exact hcell
end EHP
