import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/- Rank-six calculation with two free exponents, adapting the basis in
PrimeGap186Kloosterman2Correlation.Matrix, SixMatrices and SixEisenstein.
Based on the verified adaptation of gfhdhytghd and Google DeepMind formal-papers, Apache-2.0.
All identities before the field section hold over arbitrary commutative rings. -/
namespace Kl3Mill
open Matrix
variable {R : Type*} [CommRing R]

def conn (r s x y : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0, -s*y, 0, -r*x, 0, (r+s)*x*y;
     s, 0, 0, 0, -r*x, 0;
     0, s, 0, -r, 0, -r*x+s*y;
     r, 0, -s*y, 0, -s*y, 0;
     0, r, 0, r+s, 0, -s*y;
     0, 0, r, 0, r+s, 0]

def diagWt (u z : R) : Fin 6 → R :=
  ![1, u*z, (u*z)^2, u, u*(u*z), u*(u*z)^2]

def first (r s a b z : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0, -b*s*z^2, 0, a*r, 0, -a*b*(r+s)*z;
     s*z, 0, 0, 0, a*r, 0;
     0, s*z, 0, -r*z^2, 0, a*r+b*s*z^3;
     r, 0, -b*s*z, 0, -b*s*z^2, 0;
     0, r, 0, (r+s)*z, 0, -b*s*z^2;
     0, 0, r, 0, (r+s)*z, 0]

def second (r s a b z : R) : Matrix (Fin 6) (Fin 6) R :=
  let c := r*(r+2*s)
  let d := s*(2*r+s)
  !![-b*s^2*z^2, 0, -a*b*c, 0, -a*b*(c+d)*z, 0;
     0, -b*s^2*z^2, 0, a*c, 0, -a*b*d*z;
     (s^2-r^2)*z, 0, 2*b*r*s*z^2, 0, a*c+b*d*z^3, 0;
     0, -b*d*z, 0, -b*s^2*z^2, 0, -a*b*c;
     c, 0, -b*d*z, 0, -2*b*s*(r+s)*z^2, 0;
     0, c, 0, d*z, 0, -b*s^2*z^2]

set_option maxHeartbeats 3500000 in
theorem shear (r s u a b z : R) (i j : Fin 6) :
    diagWt u z j * (u * first r s a b z i j) =
      diagWt u z i * conn r s (-(u^2)*a) (u^2*z^3*b) i j := by
  fin_cases i <;> fin_cases j <;> simp [diagWt, first, conn] <;> ring

set_option maxHeartbeats 6500000 in
theorem square (r s a b z : R) :
    first r s a b z * first r s a b z - (r^2*a) • (1 : Matrix (Fin 6) (Fin 6) R) =
      z • second r s a b z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [first, second, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] <;> ring

def cycle (a b : R) : Matrix (Fin 6) (Fin 6) R :=
  !![0,0,0,0,0,-a^2*b;
     a,0,0,0,0,0;
     0,a,0,0,0,0;
     0,0,-a*b,0,0,0;
     0,0,0,a,0,0;
     0,0,0,0,a,0]

set_option maxHeartbeats 4000000 in
theorem reduced (r s a b : R) :
    first r s a b 0 * second r s a b 0 = (r^2*(r+2*s)) • cycle a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [first,second,cycle,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

set_option maxHeartbeats 6000000 in
theorem sixth (a b : R) :
    cycle a b ^ 6 = (a^7*b^2) • (1 : Matrix (Fin 6) (Fin 6) R) := by
  have step (v : Fin 6 → R) : cycle a b *ᵥ v =
      ![-a^2*b*v 5,a*v 0,a*v 1,-a*b*v 2,a*v 3,a*v 4] := by
    ext i
    fin_cases i <;> simp [cycle, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  apply Matrix.ext_of_mulVec_single
  intro j
  simp only [pow_succ, pow_zero, ← Matrix.mulVec_mulVec, step, one_mulVec, smul_mulVec]
  ext i
  fin_cases i <;> simp <;> ring

theorem choose_path {K : Type*} [Field K] :
    (17^2*(17+2*16) : K) ≠ 0 ∨ (19^2*(19+2*18) : K) ≠ 0 := by
  by_contra! h
  have : (1:K) = 0 := by
    linear_combination 17306 * h.1 + (-12343) * h.2
  exact one_ne_zero this

theorem coordinate {K : Type*} [Field K] (r s t : K) (ht : t ≠ 0)
    (hu : r^2*(r+2*s) ≠ 0) (n : ℕ) :
    (((r^2*(r+2*s)*t^(3*n+1))⁻¹) •
      (first r s (t^(2*n+1)) (t^(2*n)) 0 * second r s (t^(2*n+1)) (t^(2*n)) 0)) ^ 6 =
      t • (1 : Matrix (Fin 6) (Fin 6) K) := by
  rw [reduced, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hu, mul_one,
    smul_pow, sixth, smul_smul, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add,
    show (2*n+1)*7+2*n*2 = (3*n+1)*6+1 by omega, pow_succ,
    inv_mul_cancel_left₀ (pow_ne_zero _ ht)]
end Kl3Mill
