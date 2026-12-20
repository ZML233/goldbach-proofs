import Conjectures.Erdos.P114.M0698
import Conjectures.Erdos.P114.M4407
import Conjectures.Erdos.P114.M4504
import Conjectures.Erdos.P114.M0676
noncomputable section
open Polynomial Complex Metric Set
namespace EHP.Certificates
theorem descent_bounds_for_moments_at (line : ℚ) (hl : 0<line)
    (w : CollinearMomentRow) (n : ℕ)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hu : ‖u‖=1) (hline : affineLineDeficit F v₀ u≤(line:ℝ))
    (steps : List DerivativeDescentStep) (old : Array ℕ) (hold : CoefficientsWithin F n old)
    (hsteps : descentCoversAt line w n old steps=true) :
    ∀ j, 2≤j → j<n → ‖F.coeff j‖≤(w.entry w.coefficients j:ℝ) := by
  induction steps generalizing old with
  | nil =>
    simp only [descentCoversAt,decide_eq_true_eq] at hsteps
    intro j hj hjn
    have h := hsteps ⟨j-2,by omega⟩
    dsimp only at h
    rw [Nat.sub_add_cancel hj] at h
    have hh := hold (n-j) (by omega) h.1
    rw [Nat.sub_sub_self hjn.le] at hh
    exact hh.trans ((Rat.cast_le (K:=ℝ)).mpr h.2)
  | cons s steps ih =>
    simp only [descentCoversAt,Bool.and_eq_true,decide_eq_true_eq] at hsteps
    exact ih s.after (s.propagate_at n old line hl hsteps.1 F hF hd hc v₀ u hu hline hold) hsteps.2
theorem collinear_line_of_descent_at (line : ℚ) (hl : 0<line)
    (w : CollinearMomentRow) (n : ℕ) (hw : w.valid n)
    (steps : List DerivativeDescentStep) (hsteps : descentCoversAt line w n #[] steps=true) :
    CollinearLineBound n (line:ℝ) := by
  intro F hF hd hc hdiam v₀ u hu hcol
  by_contra! hline
  have hinit : CoefficientsWithin F n #[] := by
    intro j _ hj
    simp at hj
  have hb := descent_bounds_for_moments_at line hl w n F hF hd hc v₀ u hu hline steps #[] hinit hsteps
  exact w.excludes n hw F hF hd hc hdiam v₀ u
    (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) hcol hb
theorem descent_bounds_for_moments (w : CollinearMomentRow) (n : ℕ)
    (F : ℂ[X]) (hF : F.Monic) (hd : F.natDegree=n) (hc : IsCentered F)
    (v₀ u : ℂ) (hu : ‖u‖=1) (hline : affineLineDeficit F v₀ u≤49/60)
    (steps : List DerivativeDescentStep) (old : Array ℕ) (hold : CoefficientsWithin F n old)
    (hsteps : descentCovers w n old steps=true) :
    ∀ j, 2≤j → j<n → ‖F.coeff j‖≤(w.entry w.coefficients j:ℝ) :=
  descent_bounds_for_moments_at (49/60) (by norm_num) w n F hF hd hc v₀ u hu
    (by simpa only [Rat.cast_div,Rat.cast_ofNat] using hline) steps old hold hsteps
theorem collinear_line_of_descent (w : CollinearMomentRow) (n : ℕ) (hw : w.valid n)
    (steps : List DerivativeDescentStep) (hsteps : descentCovers w n #[] steps=true) :
    CollinearLineBound n (49/60) := by
  simpa only [Rat.cast_div,Rat.cast_ofNat] using
    collinear_line_of_descent_at (49/60) (by norm_num) w n hw steps hsteps
end EHP.Certificates
