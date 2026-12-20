import Conjectures.Erdos.P114.M0704
import Conjectures.Erdos.P114.M4515
import Conjectures.Erdos.P114.M0295
noncomputable section
open Polynomial Complex
namespace EHP.Certificates
theorem conditional_bounds_for_moments (line : ℚ) (hl : 0<line)
    (w : CollinearMomentRow) (n : ℕ)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hu : ‖u‖=1) (hline : affineLineDeficit F v₀ u≤(line:ℝ))
    (steps : List ConditionalDescentStep) (old : Array ℕ) (hold : CoefficientsWithin F n old)
    (hsteps : conditionalDescentCovers line w n old steps=true) :
    ∀ j, 2≤j → j<n → ‖F.coeff j‖≤(w.entry w.coefficients j:ℝ) := by
  induction steps generalizing old with
  | nil =>
    exact descent_bounds_for_moments_at line hl w n F hF hd hc v₀ u hu hline [] old hold
      (by simpa only [conditionalDescentCovers,descentCoversAt] using hsteps)
  | cons s steps ih =>
    simp only [conditionalDescentCovers,Bool.and_eq_true,decide_eq_true_eq] at hsteps
    exact ih s.after (s.propagate n old line hl hsteps.1 F hF hd hc v₀ u hu hline hold) hsteps.2
theorem collinear_line_of_conditional_descent (line : ℚ) (hl : 0<line)
    (w : CollinearMomentRow) (n : ℕ) (hw : w.valid n)
    (steps : List ConditionalDescentStep)
    (hsteps : conditionalDescentCovers line w n #[] steps=true) :
    CollinearLineBound n (line:ℝ) := by
  intro F hF hd hc hdiam v₀ u hu hcol
  by_contra! hline
  have hinit : CoefficientsWithin F n #[] := by
    intro j _ hj
    simp at hj
  have hh := conditional_bounds_for_moments line hl w n F hF hd hc v₀ u hu hline steps #[] hinit hsteps
  exact w.excludes n hw F hF hd hc hdiam v₀ u
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol hh
end EHP.Certificates
