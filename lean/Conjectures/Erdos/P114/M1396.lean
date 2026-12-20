import Conjectures.Erdos.P114.M0471
import Conjectures.Erdos.P114.M1393
noncomputable section
namespace EHP
theorem cubicCoordinate_positive_on_rectangle
    (n : ℕ) (A B u : ℂ) (F G r v a b c d m : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (hac : m ≤ cubicCoordinateTest n A B u a c)
    (had : m ≤ cubicCoordinateTest n A B u a d)
    (hbc : m ≤ cubicCoordinateTest n A B u b c)
    (hbd : m ≤ cubicCoordinateTest n A B u b d)
    (hm : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicCoordinateTest n A B u θ h := by
  let s := A.arg / 2
  let α := (n : ℝ) * s - u.arg
  let β := B.arg - 3 * s
  have he (x h : ℝ) : cubicCoordinateTest n A B u x h =
      cubicPhaseTest n α β ‖A‖ ‖B‖ (x - s) h := by
    simpa only [s, α, β, sub_add_cancel] using cubicCoordinate_phase n (by omega) A B u hu (x - s) h
  rw [he] at hac had hbc hbd
  have herror : (cubicAngularError n F G r * ((b - s) - (a - s)) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 < m := by
    simpa only [sub_sub_sub_cancel_right] using hm
  have H := cubicPhase_positive_on_rectangle n α β ‖A‖ ‖B‖ F G r v
    (a - s) (b - s) c d m (by exact_mod_cast hn) (norm_nonneg _) (norm_nonneg _)
    hF hG hv (sub_le_sub_right hab s) hcd hcell hac had hbc hbd herror
  intro θ hθ h hh
  rw [he]
  exact H (θ - s) ⟨sub_le_sub_right hθ.1 s, sub_le_sub_right hθ.2 s⟩ h hh
theorem cubicCoordinate_positive_of_strict_vertices
    (n : ℕ) (A B u : ℂ) (F G r v a b c d e : ℝ)
    (hn : 4 ≤ n) (hu : ‖u‖ = 1) (hF : ‖A‖ ≤ F) (hG : ‖B‖ ≤ G) (hv : 0 ≤ v)
    (hab : a ≤ b) (hcd : c ≤ d)
    (hcell : ∀ h ∈ Set.Icc c d, v ≤ |h| ∧ |h| ≤ r)
    (he : (cubicAngularError n F G r * (b - a) ^ 2 +
      max 0 (48 * F * r ^ 2 + 24 * G * r + 2 * F ^ 2 - 120 * v ^ 4) * (d - c) ^ 2) / 8 ≤ e)
    (hac : e < cubicCoordinateTest n A B u a c)
    (had : e < cubicCoordinateTest n A B u a d)
    (hbc : e < cubicCoordinateTest n A B u b c)
    (hbd : e < cubicCoordinateTest n A B u b d) :
    ∀ θ ∈ Set.Icc a b, ∀ h ∈ Set.Icc c d, 0 < cubicCoordinateTest n A B u θ h := by
  let m := min (min (cubicCoordinateTest n A B u a c) (cubicCoordinateTest n A B u a d))
    (min (cubicCoordinateTest n A B u b c) (cubicCoordinateTest n A B u b d))
  have hm : e < m := lt_min (lt_min hac had) (lt_min hbc hbd)
  exact cubicCoordinate_positive_on_rectangle n A B u F G r v a b c d m
    hn hu hF hG hv hab hcd hcell
    ((min_le_left _ _).trans (min_le_left _ _))
    ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _)) (he.trans_lt hm)
end EHP
