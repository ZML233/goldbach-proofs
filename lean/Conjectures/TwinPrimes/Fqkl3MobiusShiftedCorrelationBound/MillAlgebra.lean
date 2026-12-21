import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.MatrixRelations
import Mathlib.Tactic.NoncommRing

/- Adapted from PrimeGap186Kloosterman2Correlation, Matrix, MatrixRelations and JReduction.
   Based on gfhdhytghd and Google DeepMind formal-papers, Apache-2.0,
   via FriedlanderIwaniec1985Tau3Ap58over115, revision
   f4c721348ad9eaa771f94ca31ca511989fca50c4. -/
noncomputable section
namespace Kl3Mill.Nine
open Dwork Dwork.Birch


variable {R : Type*} [CommRing R]

def L (r s : ℕ) : Matrix I9 I9 R := (r : R) • N1 + (s : R) • N2
def F (r s : ℕ) (x y : R) : Matrix I9 I9 R := ((r:R)*x) • E1 + ((s:R)*y) • E2
def Q (r s : ℕ) (x y : R) : Matrix I9 I9 R := J9 x y * F r s x y

variable (r s : ℕ)
lemma R_L_comm (x y : R) :
    R9 x y * L r s - L r s * R9 x y + (N9 * F r s x y - F r s x y * N9) = 0 := by
  simp only [R9, L, N9, F, mul_add, add_mul, one_mul, mul_one,
    smul_mul_assoc, mul_smul_comm, N1_mul_E2, N2_mul_E1]
  module

lemma N_L_comm (R : Type*) [CommRing R] : (N9 : Matrix I9 I9 R) * L r s = L r s * N9 := by
  simp only [L, N9, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, N1_mul_N2]
  module

theorem F_mul_R (x y : R) : F r s x y * R9 x y = R9 x y * F r s x y := by
  simp only [F, R9, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, E1_mul_E2]
  module

theorem L_map {S : Type*} [CommRing S] (f : R →+* S) :
    (L r s (R := R)).map f = L r s := by
  ext i j
  simp [L, N1, N2, Matrix.kroneckerMap_apply, nil3_apply, Matrix.one_apply, apply_ite f]

private theorem inverse_comm {A : Type*} [Ring A] {J R F : A}
    (hl : J * R = 1) (hr : R * J = 1) (hf : F * R = R * F) : F * J = J * F := by
  calc
    _ = J * (R * F) * J := by rw [← mul_assoc, hl, one_mul]
    _ = J * F := by rw [← hf, mul_assoc, mul_assoc, hr, mul_one]

private theorem flat_step {A : Type*} [Ring A] {J R F L H : A}
    (hl : J * R = 1) (hr : R * J = 1) (hf : F * R = R * F)
    (hc : R * L - L * R + (H * F - F * H) = 0) (hh : H * L = L * H) :
    (L - H * (J * F)) * H * J + H * -(J * F * J) =
      H * J * (L - (H + 1) * (J * F)) := by
  have hj := inverse_comm hl hr hf
  have h : L * J - J * F * H * J = J * L - J * H * (J * F) := by
    have h0 : L * J - J * L + (J * H * (J * F) - J * F * H * J) = 0 := by
      calc
        _ = (J * R) * L * J - J * L * (R * J) + (J * H * (F * J) - J * F * H * J) := by
          rw [hl, hr, hj, one_mul, mul_one]
        _ = J * (R * L - L * R + (H * F - F * H)) * J := by noncomm_ring
        _ = 0 := by rw [hc, mul_zero, zero_mul]
    apply sub_eq_zero.mp
    rw [← h0]
    abel
  calc
    _ = H * (L * J - J * F * H * J - J * F * J) := by
      rw [sub_mul, ← hh]
      noncomm_ring
    _ = _ := by rw [h, mul_assoc J F J, hj]; noncomm_ring

theorem ode_step {A : Type*} [Ring A] {J R F L H G B B' : A}
    (hl : J * R = 1) (hr : R * J = 1) (hf : F * R = R * F)
    (hc : R * L - L * R + (H * F - F * H) = 0) (hh : H * L = L * H)
    (hB : B' + G * B = B * (L - H * (J * F))) :
    B' * H * J + B * H * -(J * F * J) + G * (B * H * J) =
      B * H * J * (L - (H + 1) * (J * F)) := by
  calc
    _ = (B' + G * B) * H * J + B * H * -(J * F * J) := by noncomm_ring
    _ = B * ((L - H * (J * F)) * H * J + H * -(J * F * J)) := by rw [hB]; noncomm_ring
    _ = _ := by rw [flat_step hl hr hf hc hh]; simp only [mul_assoc]
section
variable {A : Type*} [Ring A]

theorem project_identity (q : ℕ) (U dU G' L K Q' M dM V T W V₀ N Q X : A)
    (hu : dU + q • (G' * U) = q • (U * (L - K * Q')))
    (hm : dM + q • (L * M + T * X) = M * L + W * (V₀ * Q))
    (hk : q • (K * M + V * X) = M * N + W * V₀) :
    dU * M + U * dM + q • (G' * (U * M)) - (U * M) * (L - N * Q) =
      q • (U * K * (M * Q - Q' * M)) - q • (U * (T * X - V * X * Q)) := by
  rw [eq_sub_of_add_eq hu, eq_sub_of_add_eq hm]
  have hw : W * V₀ = q • (K * M + V * X) - M * N := eq_sub_of_add_eq' hk.symm
  rw [← mul_assoc W V₀, hw]
  simp only [mul_sub, mul_add, sub_mul, add_mul, smul_sub, smul_add, mul_smul_comm,
    smul_mul_assoc, mul_assoc]
  abel

end

end Kl3Mill.Nine
end
