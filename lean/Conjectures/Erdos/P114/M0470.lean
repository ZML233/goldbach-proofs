import Conjectures.Erdos.P114.M0100
import Conjectures.Erdos.P114.M0455
import Mathlib.Topology.Order.Compact
noncomputable section
open Polynomial
namespace EHP
theorem finite_affine_line_extremes (S : Set ℂ) (hS : S.Finite)
    (hpair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y) (w₀ u : ℂ) (hu : u ≠ 0)
    (hline : S ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ z ∈ S,
      ∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - (t : ℂ)) * a + (t : ℂ) * b := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hpair
  let c : ℂ → ℝ := fun z => (u⁻¹ * (z - w₀)).re
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hrepr (z : ℂ) (hz : z ∈ S) : w₀ + u * (c z : ℂ) = z := by
    obtain ⟨t, rfl⟩ := hline hz
    dsimp only [c]
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hu, Complex.ofReal_re]
  obtain ⟨a, ha, hmin⟩ := hS.isCompact.exists_isMinOn ⟨x, hx⟩ hc.continuousOn
  obtain ⟨b, hb, hmax⟩ := hS.isCompact.exists_isMaxOn ⟨x, hx⟩ hc.continuousOn
  have hcb : c a < c b := by
    by_contra h
    have hba : c b ≤ c a := le_of_not_gt h
    have hxa : c x = c a := le_antisymm ((hmax hx).trans hba) (hmin hx)
    have hya : c y = c a := le_antisymm ((hmax hy).trans hba) (hmin hy)
    apply hxy
    rw [← hrepr x hx, ← hrepr y hy, hxa, hya]
  refine ⟨a, ha, b, hb, fun he => (ne_of_lt hcb) (congrArg c he), ?_⟩
  intro z hz
  let t := (c z - c a) / (c b - c a)
  have hd : 0 < c b - c a := sub_pos.mpr hcb
  have ht : t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr (hmin hz)) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right (hmax hz) _)⟩
  have hreal : (1 - t) * c a + t * c b = c z := by
    dsimp [t]
    field_simp
    ring
  refine ⟨t, ht, ?_⟩
  calc
    z = w₀ + u * (c z : ℂ) := (hrepr z hz).symm
    _ = w₀ + u * (((1 - t) * c a + t * c b : ℝ) : ℂ) := by rw [hreal]
    _ = (1 - (t : ℂ)) * (w₀ + u * (c a : ℂ)) +
        (t : ℂ) * (w₀ + u * (c b : ℂ)) := by push_cast; ring
    _ = _ := by rw [hrepr a ha, hrepr b hb]
theorem diameter_eq_of_segment_bounds (S : Set ℂ) (hS : S.Finite) (a b : ℂ)
    (ha : a ∈ S) (hb : b ∈ S)
    (hseg : ∀ z ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      z = (1 - (t : ℂ)) * a + (t : ℂ) * b) : Metric.diam S = dist a b := by
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le dist_nonneg
    intro z hz w hw
    obtain ⟨t, ht, rfl⟩ := hseg z hz
    obtain ⟨s, hs, rfl⟩ := hseg w hw
    have hdiff : (1 - (t : ℂ)) * a + (t : ℂ) * b -
        ((1 - (s : ℂ)) * a + (s : ℂ) * b) = ((t - s : ℝ) : ℂ) * (b - a) := by
      push_cast
      ring
    rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hts : |t - s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
    calc
      |t - s| * ‖b - a‖ ≤ 1 * ‖b - a‖ := mul_le_mul_of_nonneg_right hts (norm_nonneg _)
      _ = dist a b := by rw [one_mul, ← dist_eq_norm, dist_comm]
  · exact Metric.dist_le_diam_of_mem hS.isCompact.isBounded ha hb
theorem collinear_critical_extremes (p : ℂ[X]) (hn : 0 < p.natDegree)
    (hpair : ∃ x ∈ criticalValues p, ∃ y ∈ criticalValues p, x ≠ y)
    (w₀ u : ℂ) (hu : u ≠ 0)
    (hline : criticalValues p ⊆ Set.range (fun t : ℝ => w₀ + u * (t : ℂ))) :
    ∃ ζ₁ ζ₂ : ℂ, IsCriticalPoint p ζ₁ ∧ IsCriticalPoint p ζ₂ ∧
      p.eval ζ₁ ≠ p.eval ζ₂ ∧ ζ₁ ≠ ζ₂ ∧
      Metric.diam (criticalValues p) = dist (p.eval ζ₁) (p.eval ζ₂) ∧
      ∀ ζ : ℂ, IsCriticalPoint p ζ →
        ∃ t ∈ Set.Icc (0 : ℝ) 1,
          p.eval ζ = (1 - (t : ℂ)) * p.eval ζ₁ + (t : ℂ) * p.eval ζ₂ := by
  have hfin := criticalValues_finite p hn
  obtain ⟨a, ha, b, hb, hneq, hseg⟩ := finite_affine_line_extremes
    (criticalValues p) hfin hpair w₀ u hu hline
  have hdiam := diameter_eq_of_segment_bounds (criticalValues p) hfin a b ha hb hseg
  obtain ⟨ζ₁, h₁, rfl⟩ := ha
  obtain ⟨ζ₂, h₂, rfl⟩ := hb
  refine ⟨ζ₁, ζ₂, h₁, h₂, hneq, fun he => hneq (congrArg p.eval he), hdiam, ?_⟩
  intro ζ hζ
  exact hseg _ ⟨ζ, hζ, rfl⟩
end EHP
