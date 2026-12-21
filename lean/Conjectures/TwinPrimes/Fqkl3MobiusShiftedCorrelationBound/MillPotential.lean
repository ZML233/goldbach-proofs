import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkSpace
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillRadius
import Mathlib.Analysis.SpecificLimits.Basic

/- Adaptation of PrimeGap186Kloosterman2Correlation.AHSpace for p ≥ 3
   with a smaller radius and a sharper estimate of the Artin-Hasse logarithm.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0. -/
open Dwork
noncomputable section
namespace Kl3Mill
open DworkSpace Filter Topology

variable {p n : ℕ} [Fact p.Prime] {ρ : ℝ}

lemma rho_le_B (p : ℕ) [Fact p.Prime] : rho p ≤ dworkB p := by
  unfold rho lam dworkB
  linarith

lemma lam_half (hp : 3 ≤ p) : lam p ≤ 1/2 := by
  have hh : (3:ℝ) ≤ p := by exact_mod_cast hp
  exact (div_le_iff₀ (show 0 < (p:ℝ)-1 by linarith)).mpr (by linarith)

lemma p_lam (p : ℕ) [Fact p.Prime] : (p:ℝ)*lam p = lam p + 1 := by
  have h := p_gt p
  have hh := sub_pos.mpr h
  unfold lam
  field_simp
  ring

lemma gamma_eq (p : ℕ) [Fact p.Prime] : ‖dworkGamma p‖ = (p:ℝ)^(-lam p) := by
  rw [norm_dworkGamma,lam,neg_div]

namespace AH
private def aTerm (p : ℕ) [Fact p.Prime] (ρ : ℝ) (i : Fin n) (m : ℕ) : DworkSpace p n ρ :=
  monomial (Pi.single i (p ^ (m+1))) (dworkACoeff p (m+1))

/-- The logarithm of the gauge, with the linear term removed. -/
def potential (p : ℕ) [Fact p.Prime] (ρ : ℝ) (i : Fin n) : DworkSpace p n ρ :=
  ∑' m : ℕ, aTerm p ρ i m

private lemma norm_aTerm (hp : 3 ≤ p) (hρ : ρ ≤ rho p) (i : Fin n) (m : ℕ) :
    ‖aTerm p ρ i m‖ ≤ (p:ℝ)^(-(11:ℝ)/20) * ((p:ℝ)^(-(1:ℝ)/20))^m := by
  have hp1 := p_gt p
  have hp0 := zero_lt_one.trans hp1
  have hg := gauge_decay (by exact_mod_cast hp : (3:ℝ) ≤ p) (Nat.succ_pos m)
  have he : (p:ℝ)*lam p - ρ ≥ 17/20 := by
    unfold rho at hρ
    linarith [p_lam p]
  have hm := mul_le_mul_of_nonneg_right he (pow_pos hp0 (m+1)).le
  rw [aTerm, norm_monomial, dworkWeight_single, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right (norm_dworkACoeff_le (p := p) (m+1))
    (Real.rpow_nonneg hp0.le _)).trans ?_
  rw [← Real.rpow_add hp0, ← Real.rpow_natCast ((p:ℝ)^(-(1:ℝ)/20)) m, ← Real.rpow_mul hp0.le,
    ← Real.rpow_add hp0]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  push_cast at hg ⊢
  rw [pow_succ (p:ℝ) (m+1)]
  simp only [lam, div_eq_mul_inv] at hm ⊢
  rw [Nat.succ_eq_add_one] at hg
  linarith

private lemma summable_aTerm (hp : 3 ≤ p) (hρ : ρ ≤ rho p) (i : Fin n) :
    Summable (aTerm p ρ i) := by
  have h := p_gt p
  have hp0 := zero_lt_one.trans h
  have ht := summable_geometric_of_lt_one
    (Real.rpow_nonneg hp0.le (-(1:ℝ)/20))
    (Real.rpow_lt_one_of_one_lt_of_neg h (by norm_num))
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_aTerm hp hρ i)
    (ht.mul_left ((p:ℝ)^(-(11:ℝ)/20)))).of_norm

lemma margin (hp : 3 ≤ p) : (p:ℝ)^(-(11:ℝ)/20) < ‖dworkGamma p‖ := by
  rw [gamma_eq]
  exact Real.rpow_lt_rpow_of_exponent_lt (p_gt p) (by linarith [lam_half hp])

lemma norm_potential_le (hp : 3 ≤ p) (hρ : ρ ≤ rho p) (i : Fin n) :
    ‖potential p ρ i‖ ≤ (p:ℝ)^(-(11:ℝ)/20) := by
  have h := p_gt p
  have hp0 := zero_lt_one.trans h
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun m =>
    (norm_aTerm hp hρ i m).trans ?_
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg h (by norm_num)).le)

lemma norm_potential_lt (hp : 3 ≤ p) (hρ : ρ ≤ rho p) (i : Fin n) :
    ‖potential p ρ i‖ < ‖dworkGamma p‖ :=
  (norm_potential_le hp hρ i).trans_lt (margin hp)

lemma euler_potential (hp : 3 ≤ p) (hρ : ρ ≤ rho p)
    (hρ' : ρ < (p:ℝ) / ((p:ℝ)-1)) (i : Fin n) :
    eulerOp i (potential p ρ i) = etaTail hρ' i := by
  rw [potential, ContinuousLinearMap.map_tsum _ (summable_aTerm hp hρ i), etaTail]
  refine tsum_congr fun m => ?_
  rw [aTerm, eulerOp_monomial, Pi.single_eq_same, Nat.cast_pow, dworkEtaCoeff, monomial_smul]

lemma euler_potential_ne (hp : 3 ≤ p) (hρ : ρ ≤ rho p) {i j : Fin n} (h : i ≠ j) :
    eulerOp i (potential p ρ j) = 0 := by
  rw [potential, ContinuousLinearMap.map_tsum _ (summable_aTerm hp hρ j)]
  simp only [aTerm, eulerOp_monomial, Pi.single_eq_of_ne h, Nat.cast_zero, zero_smul, tsum_zero]

lemma eval_potential (hp : 3 ≤ p) (hρ : ρ ≤ rho p)
    (x : Fin n → ℂ_[p]) (hx : ∀ j, ‖x j‖ ≤ (p:ℝ) ^ ρ) (i : Fin n) :
    eval x hx (potential p ρ i) =
      ∑' m : ℕ, dworkACoeff p (m+1) * x i ^ (p ^ (m+1)) := by
  rw [potential, ← evalCLM_apply, ContinuousLinearMap.map_tsum _ (summable_aTerm hp hρ i)]
  refine tsum_congr fun m => ?_
  rw [evalCLM_apply, aTerm, eval_monomial, Finset.prod_eq_single i]
  · simp
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · exact fun h => absurd (Finset.mem_univ i) h


end AH
end Kl3Mill
end
