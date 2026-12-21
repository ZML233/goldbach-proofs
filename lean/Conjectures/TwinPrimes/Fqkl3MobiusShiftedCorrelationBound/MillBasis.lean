import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillControl

/- Polynomial stage of the smaller-radius Dwork projection. -/
open Dwork
noncomputable section
namespace Kl3Mill.Linear
open TateDisk
variable (p : ℕ) [Fact p.Prime]

def deg (v : Fin 3 → ℕ) := v 0 + v 1 + v 2

def fac (v : Fin 3 → ℕ) : EndV p := fall (θ p) (v 0) * fall (θ p) (v 1) * fall (θ p) (v 2)

def basis (v : Fin 3 → ℕ) : V p :=
  (dworkGamma p)⁻¹ ^ deg v • fac p v (e p 0)

lemma gamma_ne : dworkGamma p ≠ 0 :=
  norm_pos_iff.mp (by rw [gamma_eq]; exact Real.rpow_pos_of_pos (zero_lt_one.trans (p_gt p)) _)

lemma basis_bound (v : Fin 3 → ℕ) :
    Controlled (dworkWeight p 3 (rho p) v).1 (basis p v) := by
  have h := zero_lt_one.trans (p_gt p)
  have hg : ‖(dworkGamma p)⁻¹‖ * W p = (p:ℝ)^rho p := by
    rw [norm_inv, gamma_eq, ← Real.rpow_neg h.le, neg_neg, W, ← Real.rpow_add h]
    rfl
  have hw : (dworkWeight p 3 (rho p) v).1 =
      ‖(dworkGamma p)⁻¹ ^ deg v‖ * (W p ^ v 0 * (W p ^ v 1 * (W p ^ v 2 * 1))) := by
    rw [mul_one, ← pow_add, ← pow_add, ← add_assoc, norm_pow, deg, ← mul_pow, hg,
      ← Real.rpow_natCast, ← Real.rpow_mul h.le, dworkWeight_val, Fin.sum_univ_three]
    push_cast
    rfl
  rw [hw]
  exact ((((e0_bound (p := p)).falling (v 2)).falling (v 1)).falling (v 0)).smul _

lemma basis_zero : basis p 0 = e p 0 := by simp [basis,fac,deg,fall]

private def extract : Disk p →L[ℂ_[p]] ℂ_[p] :=
  (evalZero (p := p) (r := rad p)).toLinearMap.mkContinuous 1 (by
    intro f
    rw [one_mul]
    exact norm_eval_le 0 (by rw [norm_zero]; exact (rad p).2.le) f)

private def baseProj : EndV p := ((extract p).comp (row p 0)).smulRight (e p 0)

private lemma fac_add_one (v : Fin 3 → ℕ) :
    fac p (v + 1) (e p 0) = tMul p (fac p v (e p 0)) := by
  have he : θ p ^ 3 * baseProj p = tMul p * baseProj p := by
    apply ContinuousLinearMap.ext
    intro f
    change (θ p ^ 3) (extract p (f 0) • e p 0) = tMul p (extract p (f 0) • e p 0)
    rw [map_smul, map_smul, θ_cube]
  have h := projection_parameter (θ p) (tMul p) (baseProj p) θ_tMul he (v 0) (v 1) (v 2)
  have h0 : baseProj p (e p 0) = e p 0 := by
    change evalZero (e p 0 0) • e p 0 = _
    rw [show e p 0 0 = 1 by simp [e], map_one, one_smul]
  have h' := DFunLike.congr_fun h (e p 0)
  change fac p (v + 1) (baseProj p (e p 0)) = tMul p (fac p v (baseProj p (e p 0))) at h'
  rwa [h0] at h'

lemma basis_param (v : Fin 3 → ℕ) (i : Fin 3) :
    basis p (v + 1) i = T * basis p v i := by
  have hd : deg (v + 1) = deg v + 3 := by simp [deg]; omega
  rw [basis, basis, fac_add_one, hd, pow_add, Pi.smul_apply, Pi.smul_apply, tMul_apply,
    ← mul_smul, mul_assoc, inv_pow _ 3, inv_mul_cancel₀ (pow_ne_zero 3 (gamma_ne p)), mul_one,
    mul_smul_comm]

private lemma fac_step (v : Fin 3 → ℕ) (i : Fin 3) :
    fac p (v + Pi.single i 1) = (θ p - v i) * fac p v := by
  have hc (n k : ℕ) : Commute (fall (θ p) n) (θ p - k) :=
    ((fall_comm _ _ (Commute.refl (θ p)) n).symm).sub_right (Nat.cast_commute k _).symm
  fin_cases i <;> simp [fac, Pi.single_apply, fall, mul_assoc]
  · rw [← mul_assoc, (hc _ _).eq, mul_assoc]
  · rw [← mul_assoc (fall _ (v 1)), (hc _ _).eq, mul_assoc, ← mul_assoc, (hc _ _).eq, mul_assoc]

lemma basis_step (v : Fin 3 → ℕ) (i : Fin 3) :
    (v i : ℂ_[p]) • basis p v + dworkGamma p • basis p (v + Pi.single i 1) =
      θ p (basis p v) := by
  have hd : deg (v + Pi.single i 1) = deg v + 1 := by
    fin_cases i <;> simp [deg, Pi.single_apply] <;> omega
  rw [basis, basis, hd, pow_succ', fac_step, ← mul_smul (dworkGamma p), ← mul_assoc, mul_inv_cancel₀ (gamma_ne p),
    one_mul, mul_apply_eq_comp, sub_apply, ContinuousLinearMap.natCast_apply,
    ← Nat.cast_smul_eq_nsmul ℂ_[p], smul_sub, smul_comm (v i : ℂ_[p]), map_smul]
  abel

end Kl3Mill.Linear
end
