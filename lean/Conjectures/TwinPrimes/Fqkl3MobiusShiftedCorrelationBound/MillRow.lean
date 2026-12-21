import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAPI
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillAlgebra
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillJBound
import Conjectures.TwinPrimes.Fqkl3MobiusShiftedCorrelationBound.MillPowers
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.JReduction

/- Adapted from PrimeGap186Kloosterman2Correlation, JDisk, JRadius and JReduction.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch
open Dwork.Birch.JDisk
open scoped Matrix.Norms.Elementwise

variable {p : ℕ} [Fact p.Prime] (r s : ℕ)

def row9 (a b : ℂ_[p]) (k : ℕ) : Matrix I9 I9 (TateDisk p (millB p r)) :=
  JDisk.C N9 ((dworkGamma p)⁻¹ • J9 (millVar (millB p r) r a) (millVar (millB p r) s b)) k

@[simp] theorem row9_zero (a b : ℂ_[p]) : row9 r s a b 0 = 1 := rfl

theorem row9_succ (a b : ℂ_[p]) (k : ℕ) :
    row9 r s a b (k+1) = - ((dworkGamma p)⁻¹ •
      (row9 r s a b k * K N9 k * J9 (millVar (millB p r) r a) (millVar (millB p r) s b))) := by
  rw [row9, C_succ, Matrix.mul_smul, row9]

theorem row9_succ_factor (a b : ℂ_[p]) (k : ℕ) :
    ∃ H, row9 r s a b (k+1) = N9 * H := C_succ_factor _ _ _

theorem invJ9_eval (a b z : ℂ_[p]) (hz : ‖z‖ ≤ (millB p r).1) :
    ((dworkGamma p)⁻¹ • J9 (millVar (millB p r) r a) (millVar (millB p r) s b)).map (TateDisk.eval z hz) =
      (dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * z ^ r) (dworkGamma p ^ 2 * b * z ^ s) := by
  let f := TateDisk.eval z hz
  rw [Matrix.map_smul _ _ (map_smul f _)]
  congr 1
  have h := J9_map f.toRingHom (millVar (millB p r) r a) (millVar (millB p r) s b)
  simpa [f,millVar] using h

theorem row9_eval (a b z : ℂ_[p]) (hz : ‖z‖ ≤ (millB p r).1) (k : ℕ) :
    (row9 r s a b k).map (TateDisk.eval z hz) =
      JDisk.C N9 ((dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * z ^ r)
        (dworkGamma p ^ 2 * b * z ^ s)) k := by
  let f := TateDisk.eval z hz
  have he := C_map f.toRingHom N9 ((dworkGamma p)⁻¹ • J9 (millVar (millB p r) r a) (millVar (millB p r) s b)) k
  rw [N9_map] at he
  exact he.trans (congrArg (fun B => JDisk.C N9 B k) (invJ9_eval r s a b z hz))

private theorem norm_E_le {R : Type*} [NormedCommRing R] [NormOneClass R] :
    ‖(E1 : Matrix I9 I9 R)‖ ≤ 1 ∧ ‖(E2 : Matrix I9 I9 R)‖ ≤ 1 := by
  constructor <;> refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_ <;>
    simp only [E1,E2, Matrix.kroneckerMap_apply, Matrix.one_apply, top3_apply] <;>
    split_ifs <;> simp

private theorem norm_extra_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] {x y : R} {u v : ℝ} (hx : ‖x‖ ≤ u) (hy : ‖y‖ ≤ v) :
    ‖(x*y) • (E1 * E2 : Matrix I9 I9 R)‖ ≤ u*v := by
  have hu := (norm_nonneg _).trans hx
  have hv := (norm_nonneg _).trans hy
  have h : ‖(E1 * E2 : Matrix I9 I9 R)‖ ≤ 1 :=
    (norm_mat_mul_le _ _).trans ((mul_le_mul norm_E_le.1 norm_E_le.2
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  exact (norm_smul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) hu)) h
      (norm_nonneg _) (by positivity)).trans_eq (mul_one _))

private theorem norm_factor_le {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
    [NormOneClass R] {E : Matrix I9 I9 R} (hE : ‖E‖ ≤ 1) {x : R} {c : ℝ}
    (h1 : 1 ≤ c) (hx : ‖x‖ ≤ c) : ‖1 - x • E‖ ≤ c := by
  rw [sub_eq_add_neg]
  refine (norm_mat_add_le _ _).trans (max_le (norm_mat_one_le.trans h1) ?_)
  rw [norm_neg]
  exact (norm_smul_le _ _).trans ((mul_le_mul hx hE (norm_nonneg _)
    (zero_le_one.trans h1)).trans_eq (mul_one _))

theorem norm_inv_path (hr : 1 ≤ r) (hs : s ≤ r) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖(dworkGamma p)⁻¹ • J9 (millVar (millB p r) r a) (millVar (millB p r) s b)‖ <
      (millE p).1 := by
  obtain ⟨c,hc,h₁,h₂,hlt⟩ := mill_inv_bound p hr hs
  have hx : ‖millVar (millB p r) r a‖ ≤ c := by
    rw [millVar, norm_smul, norm_mul, norm_pow, ha, mul_one]
    exact (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (sq_nonneg _)).trans (by
      rw [TateDisk.norm_T]; exact h₁)
  have hy : ‖millVar (millB p r) s b‖ ≤ c := by
    rw [millVar, norm_smul, norm_mul, norm_pow, hb, mul_one]
    exact (mul_le_mul_of_nonneg_left (norm_pow_le _ _) (sq_nonneg _)).trans (by
      rw [TateDisk.norm_T]; exact h₂)
  rw [norm_smul, norm_inv, J9_split]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_mat_add_le _ _).trans (max_le
    ((norm_mat_mul_le _ _).trans (mul_le_mul (norm_factor_le norm_E_le.1 hc hx)
      (norm_factor_le norm_E_le.2 hc hy) (norm_nonneg _) (zero_le_one.trans hc)))
    (norm_extra_le hx hy))) (inv_nonneg.mpr (norm_nonneg _))) hlt

theorem norm_row9 (hr : 1 ≤ r) (hs : s ≤ r) {a b : ℂ_[p]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (k : ℕ) :
    ‖row9 r s a b k‖ ≤ (millE p).1 ^ k :=
  norm_C (norm_N9_le _) (norm_inv_path r s hr hs ha hb).le k

theorem norm_inv_eval (hr : 1 ≤ r) (hs : s ≤ r) {a b z : ℂ_[p]} (ha : ‖a‖ = 1)
    (hb : ‖b‖ = 1) (hz : ‖z‖ ≤ 1) :
    ‖(dworkGamma p)⁻¹ • J9 (dworkGamma p ^ 2 * a * z ^ r) (dworkGamma p ^ 2 * b * z ^ s)‖ <
      (millE p).1 := by
  rw [← invJ9_eval r s a b z (hz.trans (millB_gt p r).le)]
  refine lt_of_le_of_lt ((Matrix.norm_le_iff (norm_nonneg _)).mpr ?_) (norm_inv_path r s hr hs ha hb)
  intro i j
  exact (TateDisk.norm_eval_le z (hz.trans (millB_gt p r).le) _).trans (Matrix.norm_apply_le_norm _)

private theorem C_origin {R : Type*} [CommRing R] (z : R) (k : ℕ) {i j : I9}
    (h : i.1.val + i.2.val ≤ j.1.val + j.2.val) :
    JDisk.C N9 (z • (1 : Matrix I9 I9 R)) (k+1) i j = 0 := by
  induction k generalizing i j with
  | zero =>
    simp [C_succ, N9_zero_of_wt h]
  | succ k ih =>
    rw [C_succ, Matrix.mul_smul, mul_one, Matrix.neg_apply, Matrix.smul_apply]
    suffices (JDisk.C N9 (z • (1 : Matrix I9 I9 R)) (k+1) * K (N9 : Matrix I9 I9 R) (k+1)) i j = 0 by
      rw [this, smul_zero, neg_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hh : i.1.val + i.2.val ≤ l.1.val + l.2.val
    · rw [ih hh, zero_mul]
    have hl : l.1.val + l.2.val < j.1.val + j.2.val := by omega
    have hne : l ≠ j := by intro he; subst l; omega
    simp [K, Matrix.natCast_apply, hne, N9_zero_of_wt hl.le]

theorem row9_succ_evalZero (hr : 1 ≤ r) (hs : 1 ≤ s) (a b : ℂ_[p]) (k : ℕ) {i j : I9}
    (h : i.1.val + i.2.val ≤ j.1.val + j.2.val) :
    TateDisk.evalZero (row9 r s a b (k+1) i j) = 0 := by
  change (row9 r s a b (k+1)).map (TateDisk.eval 0 (by simp [(millB p r).2.le])) i j = 0
  rw [row9_eval]
  simp only [J9, zero_pow (Nat.ne_of_gt hr), zero_pow (Nat.ne_of_gt hs), mul_zero, zero_smul, sub_zero, add_zero]
  exact C_origin _ k h

theorem K_mul_L (R : Type*) [CommRing R] (i : ℕ) :
    K (N9 : Matrix I9 I9 R) i * L r s = L r s * K N9 i := by
  rw [K, add_mul, mul_add, Nat.cast_comm, N_L_comm]

theorem K_mul_F {R : Type*} [CommRing R] (x y : R) (i : ℕ) :
    R9 x y * L r s - L r s * R9 x y + (K N9 i * F r s x y - F r s x y * K N9 i) = 0 := by
  rw [K, add_mul, mul_add, Nat.cast_comm, add_sub_add_left_eq_sub]
  exact R_L_comm r s x y

theorem D_var (R : PosReal) (a : ℂ_[p]) (k : ℕ) :
    TateDisk.D (millVar R k a) = (k : TateDisk p R) * millVar R k a := by
  rw [millVar,D_monomial,Algebra.smul_def,map_natCast]

theorem D_R (R : PosReal) (a b : ℂ_[p]) :
    (R9 (millVar R r a) (millVar R s b)).map TateDisk.D =
      F r s (millVar R r a) (millVar R s b) := by
  simp only [R9, F, Matrix.map_add _ (map_add TateDisk.D), D_mat_one, D_mat_scale,
    D_var, D_E1, D_E2, smul_zero, add_zero, zero_add]

theorem D_J (R : PosReal) (a b : ℂ_[p]) :
    let x := millVar R r a
    let y := millVar R s b
    (J9 x y).map TateDisk.D = -(J9 x y * F r s x y * J9 x y) := by
  dsimp only
  have h := D_mat_mul (J9 (millVar R r a) (millVar R s b)) (R9 (millVar R r a) (millVar R s b))
  rw [J9_mul_R9, D_mat_one, D_R] at h
  have hh := congrArg (· * J9 (millVar R r a) (millVar R s b)) h.symm
  rw [add_mul, mul_assoc _ (R9 _ _), R9_mul_J9, mul_one, zero_mul] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem D_row9 (a b : ℂ_[p]) (k : ℕ) :
    let x := millVar (millB p r) r a
    let y := millVar (millB p r) s b
    (row9 r s a b k).map TateDisk.D + gNine r s x y * row9 r s a b k = row9 r s a b k * (L r s - K N9 k * Q r s x y) := by
  dsimp only
  induction k with
  | zero => rw [row9_zero, D_mat_one, mul_one, zero_add, K_zero, one_mul, gNine, L, Q, F]
  | succ k ih =>
    rw [row9_succ, Matrix.map_neg _ (map_neg TateDisk.D),
      Matrix.map_smul _ _ (map_smul TateDisk.D _), D_mat_mul, D_mat_mul, D_K9,
      mul_zero, add_zero, D_J, mul_neg (gNine _ _ _ _), neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← neg_add, ← smul_add, K_succ]
    have hs := ode_step (J9_mul_R9 (millVar (millB p r) r a) (millVar (millB p r) s b))
      (R9_mul_J9 _ _) (F_mul_R r s _ _) (K_mul_F r s _ _ k) (K_mul_L r s _ k) ih
    rw [hs]
    rfl

end Kl3Mill.Nine
end
