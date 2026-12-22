import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
open Finset BettinChandee
noncomputable section
open scoped ComplexConjugate
namespace Mixed

def factor (C t : ℝ) := C + 2*C^2*(1/t+1)
def loss (Q : ℕ) : ℝ :=
  (Q.divisors.card:ℝ) + 2*(Q.divisors.card:ℝ)^2*(Real.log Q+1)
lemma lg {X t : ℝ} (x : 1 ≤ X) (h : 0 < t) :
    Real.log X + 1 ≤ (1/t+1)*X^t := by
  have xp : 0 < X := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos xp t)
  rw [Real.log_rpow xp] at h1
  have h2 : Real.log X ≤ 1/t * X^t := by
    rw [one_div,inv_mul_eq_div]
    exact (le_div_iff₀ h).mpr (by linarith)
  rw [add_mul,one_mul]
  exact add_le_add h2 (Real.one_le_rpow x h.le)

lemma grow {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (b : ∀ n : ℕ, 1 ≤ n → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^t)
    {Q : ℕ} (hQ : 1 ≤ Q) {Y : ℝ} (hY : 1 ≤ Y) (h : (Q:ℝ) ≤ Y^2) :
    loss Q ≤ factor C t * Y^(6*t) := by
  have Q1 : 1 ≤ (Q:ℝ) := by exact_mod_cast hQ
  have Y0 : 0 ≤ Y := by linarith
  let R := (Y^2)^t
  have QR : (Q:ℝ)^t ≤ R := Real.rpow_le_rpow (by positivity) h ht.le
  have R1 : 1 ≤ R := (Real.one_le_rpow Q1 ht.le).trans QR
  have R0 : 0 ≤ R := by linarith
  have bd := (b Q hQ).trans (mul_le_mul_of_nonneg_left QR hC.le)
  have bl := (lg Q1 ht).trans (mul_le_mul_of_nonneg_left QR (by positivity))
  have log0 := Real.log_nonneg Q1
  have E : Y^(6*t) = R^3 := by
    unfold R
    have e : 6*t = ((2:ℕ):ℝ)*t*((3:ℕ):ℝ) := by norm_num;ring
    rw [e, Real.rpow_mul Y0,Real.rpow_natCast,Real.rpow_mul Y0,Real.rpow_natCast]
  rw [E]
  unfold loss factor
  calc
    _ ≤ C*R^3 + 2*(C*R)^2*((1/t+1)*R) := by
      apply add_le_add
      · exact bd.trans (mul_le_mul_of_nonneg_left (by simpa using
          (pow_le_pow_right₀ R1 (show 1 ≤ (3:ℕ) by decide))) hC.le)
      · gcongr
    _ = _ := by ring

lemma rootBound {q X Q : ℕ} (h : Q ≤ X^2*q) :
    Real.sqrt Q ≤ (X:ℝ)*Real.sqrt q := by
  have b : (Q:ℝ) ≤ (X:ℝ)^2*q := by exact_mod_cast h
  apply (Real.sqrt_le_sqrt b).trans
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma frequency {q W D m g L Q : ℕ} (hm : 1 ≤ m) (hq : 1 ≤ q) (hQ : Q=m*q)
    (hg : g ≤ m*D) (hL : L ≤ W) :
    (g:ℝ)*((L:ℝ)/Q) ≤ (W:ℝ)*D/q := by
  subst Q
  calc
    _ ≤ ((m:ℝ)*D)*((W:ℝ)/((m*q:ℕ):ℝ)) := by
      apply mul_le_mul (by exact_mod_cast hg) (by gcongr) (by positivity) (by positivity)
    _ = _ := by push_cast;field_simp

end Mixed
