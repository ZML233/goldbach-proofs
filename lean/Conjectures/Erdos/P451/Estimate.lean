import Conjectures.Erdos.P451.Products
import Conjectures.Erdos.P451.Waves
import Conjectures.Erdos.P451.Frequency

/-!
Bounds for the near and far frequencies, and the contribution of
the zero mode to the sum on a consecutive interval.
-/
noncomputable section
namespace Erdos451
open Finset Real

lemma near_coeff {k : ℕ} (hk : 2 ≤ k) {P : Finset ℕ} {R : ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hu : ∀ p ∈ P, p < 2*k)
    (hc : ∀ p ∈ P, Nat.Coprime p R)
    {η ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (c : (p : ↥P) → ZMod p.val → ℂ)
    (hz : ∀ p, c p 0 = 1)
    (hb : ∀ p, ∀ j : ZMod p.val, j ≠ 0 → ‖c p j‖ ≤ ρ)
    (h : Freq P) (hne : h ≠ 0) (hn : gap (theta R h) ≤ exp (-η * k)) :
    ‖prodCoeff c h‖ ≤ ρ ^ (η * scale k) := by
  refine (coeff_decay c hz hb h).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hρ hρ1.le
    (support_many k hk P R hp hu hc η h hne hn)

lemma far_wave (M N k : ℕ) (η x : ℝ) (hx : exp (-η * k) < gap x) :
    ‖waveSum M N x‖ ≤ exp (η*k) := by
  refine (waveSum_far M N x ((exp_pos _).trans hx)).trans ?_
  refine (one_div_le_one_div_of_le (exp_pos _) hx.le).trans_eq ?_
  rw [neg_mul, exp_neg, one_div, inv_inv]

lemma term_of_tail {P : Finset ℕ} [∀ p : ↥P, NeZero p.val] {R M N : ℕ}
    (c : (p : ↥P) → ZMod p.val → ℂ)
    (hz : ∀ p, c p 0 = 1)
    (ht : ‖∑ h ∈ univ.erase (0 : Freq P),
      prodCoeff c h * waveSum M N (theta R h)‖ < (N : ℝ)) :
    ∃ t ∈ Ico M (M+N), ∀ p : ↥P, localSum (c p) (R*t) ≠ 0 := by
  apply term_ne_of_sum_ne c
  rw [prod_expand]
  apply sum_ne_of_tail
  rw [prodCoeff_zero c hz, theta_zero, waveSum_zero, one_mul, Complex.norm_natCast]
  exact ht

end Erdos451
