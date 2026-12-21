import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillUnit
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.DworkFrobeniusMatrix
import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound.FrobeniusDescent

/- Adapted from PrimeGap186Kloosterman2Correlation.Kl3Frobenius based on
   gfhdhytghd and Google DeepMind formal-papers, Apache-2.0. Here the
   change of basis runs in the opposite direction after restriction. -/
noncomputable section
open Dwork Dwork.Birch
namespace Kl3Mill.Linear
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

lemma krPow_le_rad (p : ℕ) [Fact p.Prime] : (PosReal.pow (millK p) p).1 ≤ (rad p).1 := by
  rw [millK, disk_pow, rad, dworkRadius_val]
  apply Real.rpow_le_rpow_of_exponent_le (p_gt p).le
  have ht : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hl : lam p ≤ 1 := (div_le_iff₀ (sub_pos.mpr (p_gt p))).mpr (by linarith)
  norm_num [bigX, tau, rho]
  linarith

lemma kr_le_rad (p : ℕ) [Fact p.Prime] : (millK p).1 ≤ (rad p).1 :=
  (PosReal.le_pow (millK_gt p).le (Fact.out : p.Prime).one_le).trans (krPow_le_rad p)

lemma kr_le_orig (p : ℕ) [Fact p.Prime] : (millK p).1 ≤ (dworkRadius p 3 (dworkC p)).1 := by
  apply (pow_le_pow_iff_left₀ (millK p).2.le (dworkRadius p 3 (dworkC p)).2.le
    (Fact.out : p.Prime).ne_zero).mp
  exact (krPow_le_rad p).trans ((dworkRadius_mono ((rho_le_B p).trans dworkB_le_p_mul_dworkC)).trans_eq
    (dworkRadius_mul p 3 (dworkC p)))

def baseRes (p : ℕ) [Fact p.Prime] : TateDisk p (rad p) →ₐ[ℂ_[p]] TateDisk p (millK p) :=
  TateDisk.restrict (kr_le_rad p)

def pull (p : ℕ) [Fact p.Prime] : TateDisk p (rad p) →ₐ[ℂ_[p]] TateDisk p (millK p) :=
  tateFrobRes p (Fact.out : p.Prime).pos (krPow_le_rad p)

def orig (p : ℕ) [Fact p.Prime] : Mat p (millK p) :=
  (dworkFrobMatrixP p 2 1).map (TateDisk.restrict (kr_le_orig p))

def frobH (h : X p) : Mat p (millK p) := (H h).map (pull p)
def baseH (h : X p) : Mat p (millK p) := (H h).map (baseRes p)

def mat (h : X p) : Mat p (millK p) :=
  frobH h * orig p * ((H h)⁻¹).map (baseRes p)

abbrev G3 (p : ℕ) [Fact p.Prime] := three p ((millK p).pow p)

lemma H_inv {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) : H h * (H h)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (H_unit hh hs))

lemma inv_H {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) : (H h)⁻¹ * H h = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (H_unit hh hs))

lemma intertwine {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) :
    mat h * baseH h = frobH h * orig p := by
  rw [baseH, mat, mul_assoc, ← Matrix.map_mul, inv_H hh hs,
    Matrix.map_one _ (map_zero (baseRes p)) (map_one (baseRes p)), mul_one]

private def dm (Y : Mat p (millK p)) : Mat p (millK p) := Y.map TateDisk.D

private lemma dm_mul (X Y : Mat p (millK p)) : dm (X * Y) = dm X * Y + X * dm Y := by
  apply Matrix.ext
  intro i j
  simp only [dm, Matrix.map_apply, Matrix.mul_apply, map_sum, TateDisk.D_mul,
    Finset.sum_add_distrib, Matrix.add_apply]

private lemma transport {U V Y A L G L' G' : Mat p (millK p)}
    (hV : IsUnit V) (he : Y * V = U * A)
    (hu : dm U + L' * U = U * L) (hv : dm V + G' * V = V * G)
    (ha : dm A + L * A = A * G) :
    dm Y + L' * Y = Y * G' := by
  apply hV.mul_right_cancel
  apply add_right_cancel (b := Y * dm V)
  calc
    _ = dm (Y * V) + L' * (Y * V) := by rw [dm_mul, add_mul, mul_assoc]; abel
    _ = dm (U * A) + L' * (U * A) := by rw [he]
    _ = (dm U + L' * U) * A + U * dm A := by rw [dm_mul, add_mul, mul_assoc]; abel
    _ = U * (dm A + L * A) := by rw [hu, mul_add, mul_assoc, add_comm]
    _ = Y * (dm V + G' * V) := by rw [ha, hv, ← mul_assoc, ← he, mul_assoc]
    _ = _ := by rw [mul_add, mul_assoc, add_comm]

private lemma D_res {r s : PosReal} (h : r.1 ≤ s.1) (f : TateDisk p s) :
    TateDisk.D (TateDisk.restrict h f) = TateDisk.restrict h (TateDisk.D f) :=
  TateDisk.ext fun _ => rfl

private lemma baseH_ode {h : X p} (hh : Gauge h) :
    dm (baseH h) + (three p (rad p)).map (baseRes p) * baseH h =
      baseH h * (oldSmall p).map (baseRes p) := by
  apply Matrix.ext
  intro i j
  simpa only [baseH, baseRes, dm, Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, D_res,
    map_add, map_sum, map_mul] using congrArg (baseRes p) (H_ode hh i j)

private lemma frobH_ode {h : X p} (hh : Gauge h) :
    dm (frobH h) + ((p : ℂ_[p]) • (three p (rad p)).map (pull p)) * frobH h =
      frobH h * ((p : ℂ_[p]) • (oldSmall p).map (pull p)) := by
  rw [Matrix.smul_mul, Matrix.mul_smul]
  apply Matrix.ext
  intro i j
  simpa only [frobH, pull, dm, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.mul_apply, D_tateFrobRes, map_add, map_sum, map_mul, smul_add] using
      congrArg (fun x => (p : ℂ_[p]) • pull p x) (H_ode hh i j)

private lemma pull_aux {r s t : PosReal} {k : ℕ} (hk : 0 < k)
    (h₁ : (PosReal.pow s k).1 ≤ t.1) (h₂ : t.1 ≤ (PosReal.pow r k).1) (h₃ : s.1 ≤ r.1)
    (f : TateDisk p (PosReal.pow r k)) :
    tateFrobRes k hk h₁ (TateDisk.restrict h₂ f) =
      TateDisk.restrict h₃ (TateDisk.frob k hk f) := by
  apply TateDisk.ext
  intro n
  simp only [coeff_tateFrobRes, TateDisk.coeff_restrict, TateDisk.coeff_frob]

private lemma base_aux {r s t u : PosReal} (h₁ : s.1 ≤ t.1) (h₂ : t.1 ≤ u.1)
    (h₃ : s.1 ≤ r.1) (h₄ : r.1 ≤ u.1) (f : TateDisk p u) :
    TateDisk.restrict h₁ (TateDisk.restrict h₂ f) =
      TateDisk.restrict h₃ (TateDisk.restrict h₄ f) := by
  apply TateDisk.ext
  intro n
  simp only [TateDisk.coeff_restrict]

private lemma aux_rad (p : ℕ) [Fact p.Prime] :
    (rad p).1 ≤ (PosReal.pow (dworkRadius p 3 (dworkC p)) p).1 :=
  (dworkRadius_mono ((rho_le_B p).trans dworkB_le_p_mul_dworkC)).trans_eq (dworkRadius_mul p 3 (dworkC p))

private lemma old_small_eq (i j : Fin 3) :
    TateDisk.restrict (aux_rad p) (dworkConnMatrixAtPow p 2 1 i j) = oldSmall p i j := by
  change _ = TateDisk.restrict (rad_le p) (dworkConnMatrix le_rfl dworkB_le_p_mul_dworkC 1 i j)
  rw [← dworkConnMatrixAtPow_restrict_dworkB p 2 1 i j]
  exact TateDisk.ext fun _ => rfl

private lemma pull_old (i j : Fin 3) :
    pull p (oldSmall p i j) = TateDisk.restrict (kr_le_orig p)
      (TateDisk.frob p (Fact.out : p.Prime).pos (dworkConnMatrixAtPow p 2 1 i j)) :=
  (congrArg (pull p) (old_small_eq i j).symm).trans
    (pull_aux (Fact.out : p.Prime).pos (krPow_le_rad p) (aux_rad p) (kr_le_orig p)
      (dworkConnMatrixAtPow p 2 1 i j))

private lemma base_old (i j : Fin 3) :
    baseRes p (oldSmall p i j) = TateDisk.restrict (kr_le_orig p)
      (TateDisk.restrict (dworkRadius_dworkC_le_pow p 2) (dworkConnMatrixAtPow p 2 1 i j)) :=
  (congrArg (baseRes p) (old_small_eq i j).symm).trans
    (base_aux (kr_le_rad p) (aux_rad p) (kr_le_orig p) (dworkRadius_dworkC_le_pow p 2)
      (dworkConnMatrixAtPow p 2 1 i j))

private lemma orig_ode (p : ℕ) [Fact p.Prime] :
    dm (orig p) + ((p : ℂ_[p]) • (oldSmall p).map (pull p)) * orig p =
      orig p * (oldSmall p).map (baseRes p) := by
  rw [Matrix.smul_mul]
  apply Matrix.ext
  intro i j
  have ht := congrArg (TateDisk.restrict (kr_le_orig p)) (dworkFrobMatrixP_ode p 2 1 i j)
  simp only [map_add, map_smul, map_sum, map_mul] at ht
  simp only [dm, orig, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
    D_res, pull_old, base_old]
  exact ht

private lemma restrict_conn (p : ℕ) [Fact p.Prime] (i j : Fin 3) :
    TateDisk.restrict (krPow_le_rad p) (three p (rad p) i j) = G3 p i j := by
  have ht : TateDisk.restrict (krPow_le_rad p) (TateDisk.T : TateDisk p (rad p)) =
      TateDisk.T := TateDisk.ext fun _ => rfl
  simp only [G3, three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, nil3_apply, top3_apply,
    map_add, map_mul, map_smul, ht, apply_ite (TateDisk.restrict _), map_zero, map_one]

theorem mat_ode {h : X p} (hh : Gauge h) (hs : ‖h - 1‖ < 1) (i j : Fin 3) :
    TateDisk.D (mat h i j) +
      (p : ℂ_[p]) • ∑ k, TateDisk.frob p (Fact.out : p.Prime).pos (G3 p i k) * mat h k j =
      ∑ k, mat h i k *
        TateDisk.restrict (PosReal.le_pow (millK_gt p).le (Fact.out : p.Prime).one_le) (G3 p k j) := by
  have hv : IsUnit (baseH h) := (H_unit hh hs).map (baseRes p).mapMatrix
  have he := transport hv (intertwine hh hs) (frobH_ode hh) (baseH_ode hh) (orig_ode p)
  rw [Matrix.smul_mul] at he
  simp only [← restrict_conn]
  exact congrArg (fun x => x i j) he

end Kl3Mill.Linear
end
