import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkGamma
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.WeightedBanach

/- The scaling argument generalizes the approved
PrimeGap186Kloosterman2Correlation.SixScales, adapted from
FriedlanderIwaniec1985Tau3Ap58over115, Apache-2.0. -/
noncomputable section
namespace Kl3Mill
open Dwork

variable {p : ℕ} [Fact p.Prime]

def xVarGen (R : PosReal) (a : ℂ_[p]) (m : ℕ) : TateDisk p R :=
  (dworkGamma p ^ 2 * a) • (TateDisk.T ^ m)

lemma exists_norm_coordinate {R : PosReal} {m n : ℕ} (hn : 0 < n)
    (hR : R.1 = (p : ℝ) ^ ((m : ℝ) / (n : ℝ))) :
    ∃ γ : ℂ_[p], ‖γ‖ * R.1 = 1 := by
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((p : ℂ_[p]) ^ m) hn
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hRn : R.1 ^ n = (p : ℝ)^m := by
    rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hp.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_natCast]
  refine ⟨γ, (pow_left_inj₀ (mul_nonneg (norm_nonneg γ) R.2.le) zero_le_one hn.ne').mp ?_⟩
  rw [mul_pow, ← norm_pow, hγ, norm_pow, norm_p_padicComplex, hRn, one_pow,
    inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hp.ne')]

/-- Exponents `2*n+1` and `2*n` give the two growing normalization constants. -/
theorem exists_scales_gen {R : PosReal} (n : ℕ) {a b : ℂ_[p]}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hR : 1 < R.1)
    (hcoord : ∃ γ : ℂ_[p], ‖γ‖ * R.1 = 1)
    (hu : 1 < ‖dworkGamma p‖^2 * R.1^(2*n+1))
    (hv : 1 < ‖dworkGamma p‖^6 * R.1^(6*n+1)) :
    ∃ γ u z : ℂ_[p], ‖γ‖ * R.1 = 1 ∧ 1 < ‖u‖ ∧ 1 < ‖u*z‖ ∧ ‖z‖ < 1 ∧
      xVarGen R a (2*n+1) = (-(u^2)) • ((γ • TateDisk.T)^ (2*n+1)) ∧
      xVarGen R b (2*n) = (u^2*z^3) • ((γ • TateDisk.T)^(2*n)) := by
  obtain ⟨γ,hγ⟩ := hcoord
  have hγ₀ : γ ≠ 0 := fun h => by simp [h] at hγ
  have ha₀ : a ≠ 0 := fun h => by simp [h] at ha
  have hγinv : ‖γ‖⁻¹ = R.1 := inv_eq_of_mul_eq_one_right hγ
  have hγlt : ‖γ‖ < 1 := by
    by_contra! h
    exact hR.not_ge ((le_mul_of_one_le_left R.2.le h).trans_eq hγ)
  obtain ⟨u,huEq⟩ := IsAlgClosed.exists_pow_nat_eq
    (-(dworkGamma p^2*a)/γ^(2*n+1)) (by decide : 0 < 2)
  obtain ⟨z,hzEq⟩ := IsAlgClosed.exists_pow_nat_eq (-(b/a)*γ) (by decide : 0 < 3)
  have hx : -(u^2) * γ^(2*n+1) = dworkGamma p^2 * a := by
    rw [huEq, neg_mul, div_mul_cancel₀ _ (pow_ne_zero _ hγ₀), neg_neg]
  have hy : u^2 * z^3 * γ^(2*n) = dworkGamma p^2 * b := by
    rw [huEq, hzEq, pow_succ]
    field_simp
    rw [pow_succ]
    ring
  have hu₂ : ‖u‖^2 = ‖dworkGamma p‖^2 * R.1^(2*n+1) := by
    rw [← norm_pow, huEq, norm_div, norm_neg, norm_mul, ha, norm_pow, norm_pow,
      div_eq_mul_inv, ← inv_pow, hγinv, mul_one]
  have hu₁ : 1 < ‖u‖ := by
    by_contra! hle
    have h := pow_le_one₀ (norm_nonneg u) hle (n := 2)
    rw [hu₂] at h
    exact hu.not_ge h
  have hz₃ : ‖z‖^3 = ‖γ‖ := by
    rw [← norm_pow, hzEq, norm_mul, norm_neg, norm_div, ha, hb, div_one, one_mul]
  have hz₁ : ‖z‖ < 1 := by
    by_contra! hle
    have h := one_le_pow₀ hle (n := 3)
    rw [hz₃] at h
    exact hγlt.not_ge h
  have hR0 : R.1 ≠ 0 := R.2.ne'
  have hv₆ : ‖u*z‖^6 = ‖dworkGamma p‖^6 * R.1^(6*n+1) := by
    have hcancel : ‖u*z‖^6 * R.1^2 = (‖dworkGamma p‖^6 * R.1^(6*n+1)) * R.1^2 := by
      calc
        _ = (‖u‖^2)^3 * (‖z‖^3)^2 * R.1^2 := by rw [norm_mul]; ring
        _ = (‖dworkGamma p‖^2 * R.1^(2*n+1))^3 * ‖γ‖^2 * R.1^2 := by rw [hu₂,hz₃]
        _ = (‖dworkGamma p‖^2 * R.1^(2*n+1))^3 * (‖γ‖*R.1)^2 := by ring
        _ = _ := by
          rw [hγ,one_pow,mul_one,mul_pow,← pow_mul,← pow_mul, mul_assoc,← pow_add]
          rw [show (2*n+1)*3 = 6*n+1+2 by omega]
    exact mul_right_cancel₀ (pow_ne_zero _ hR0) hcancel
  have hv₁ : 1 < ‖u*z‖ := by
    by_contra! hle
    have h := pow_le_one₀ (norm_nonneg (u*z)) hle (n := 6)
    rw [hv₆] at h
    exact hv.not_ge h
  refine ⟨γ,u,z,hγ,hu₁,hv₁,hz₁,?_,?_⟩
  · rw [xVarGen, smul_pow, smul_smul, hx]
  · rw [xVarGen, smul_pow, smul_smul, hy]

end Kl3Mill
