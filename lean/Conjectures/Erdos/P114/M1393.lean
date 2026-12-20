import Conjectures.Erdos.P114.M1390
import Conjectures.Erdos.P114.M1391
import Conjectures.Erdos.P114.M0751
noncomputable section
namespace EHP
theorem rectangle_lower_bound (F : ℝ → ℝ → ℝ) (a b c d Eθ Eh m : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hEθ : 0 ≤ Eθ) (hEh : 0 ≤ Eh)
    (hθ : ∀ h ∈ Set.Icc c d, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F a h + t * F b h - Eθ ≤ F ((1 - t) * a + t * b) h)
    (hh : ∀ θ ∈ Set.Icc a b, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 - t) * F θ c + t * F θ d - Eh ≤ F θ ((1 - t) * c + t * d))
    (hac : m ≤ F a c) (had : m ≤ F a d) (hbc : m ≤ F b c) (hbd : m ≤ F b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, m - Eh - Eθ ≤ F θ h := by
  intro θ hθmem h hhmem
  have hleft : m - Eh ≤ F a h := interval_lower_bound_from_interpolation
    (F a) c d Eh m hcd hEh (hh a ⟨le_rfl, hab⟩) hac had h hhmem
  have hright : m - Eh ≤ F b h := interval_lower_bound_from_interpolation
    (F b) c d Eh m hcd hEh (hh b ⟨hab, le_rfl⟩) hbc hbd h hhmem
  exact interval_lower_bound_from_interpolation (fun θ => F θ h) a b Eθ (m - Eh)
    hab hEθ (hθ h hhmem) hleft hright θ hθmem
theorem cubicPhase_positive_on_rectangle
    (n α β f g F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hf : 0 ≤ f) (hg : 0 ≤ g) (hF : f ≤ F) (hG : g ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ cubicPhaseTest n α β f g a c) (had : m ≤ cubicPhaseTest n α β f g a d)
    (hbc : m ≤ cubicPhaseTest n α β f g b c) (hbd : m ≤ cubicPhaseTest n α β f g b d)
    (hm : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicPhaseTest n α β f g θ h := by
  have hr : 0 ≤ r := (abs_nonneg c).trans (hcell c ⟨le_rfl, hcd⟩).2
  have haerr := cubicAngularError_nonneg n F G r (hf.trans hF) (hg.trans hG) hr
  have H := rectangle_lower_bound (cubicPhaseTest n α β f g) a b c d
    (cubicAngularError n F G r * (b - a) ^ 2 / 8)
    (max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2 / 8) m
    hab hcd (by positivity) (by positivity)
    (fun h hh t ht => cubicPhase_angular_interpolation n α β f g F G h r a b t
      hn hf hg hF hG (hcell h hh).2 hab ht)
    (fun θ _ t ht => cubicPhase_height_interpolation n α β f g F G θ r v c d t
      hf hg hF hG hv hcd ht hcell) hac had hbc hbd
  intro θ hθ h hh
  have H' := H θ hθ h hh
  linarith
end EHP
