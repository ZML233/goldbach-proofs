import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SignedSquarefreeRange
import Conjectures.TriangleLogSaving.By12.Layout

namespace BY
open OAI.Ostmann

private theorem quad_real (N : ℕ) (z : ℕ → ℝ) (b : ℕ) :
    ‖quadraticSieveSum N (fun a => (z a : ℂ)) b‖ ^ 2 =
      (∑ a ∈ sf N, z a * chi a b)^2 := by
  have he : quadraticSieveSum N (fun a => (z a : ℂ)) b =
      ((∑ a ∈ sf N, z a * chi a b : ℝ) : ℂ) := by
    simp only [quadraticSieveSum, oddSquarefreeRange, sf, chi, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_intCast]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem quad_energy (N : ℕ) (z : ℕ → ℝ) :
    quadraticSieveEnergy N (fun a => (z a : ℂ)) =
      ∑ a ∈ sf N, (z a)^2 := by
  simp only [quadraticSieveEnergy, oddSquarefreeRange, sf, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem sieve_bridge (hs : PublishedQuadraticLargeSieve) : Sieve := by
  intro δ hδ
  obtain ⟨C,hC,h⟩ := hs (δ/2) (half_pos hδ)
  refine ⟨max 1 (2*C), le_max_left _ _, ?_⟩
  intro N hN z
  have hs0 := h N N hN hN (fun a => (z a : ℂ))
  simp only [quad_real, quad_energy] at hs0
  have hn : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hp : ((N:ℝ)*N)^(δ/2) = (N:ℝ)^δ := by
    rw [← sq, ← Real.rpow_natCast_mul hn]
    norm_num
    rw [show (2:ℝ) * (δ/2) = δ by ring]
  rw [hp] at hs0
  apply hs0.trans
  have hnpos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [Real.rpow_add hnpos]
  rw [Real.rpow_one]
  calc
    _ = 2 * C * ((N:ℝ) * (N:ℝ)^δ) * ∑ a ∈ sf N, (z a)^2 := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end BY
