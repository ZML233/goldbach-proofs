import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Scale

noncomputable section
open Finset
open scoped Classical
namespace QCov

theorem diff_main {N d q l r : ℕ} {η P : ℝ} (h : B N η)
    (hl : l ≤ r) (hr : r ≤ N) (hp : 1 ≤ P)
    (hno : |φ N * TS.V (m N η) / S N - T N η ^ 2| ≤ P / z N η) :
    |gain N * density N η l r d q -
      ((r-l:ℕ):ℝ)/N * F N η d * F N η q| ≤
    P * A N^2 / z N η * ((d:ℝ)⁻¹ * (q:ℝ)⁻¹) + A N^2 * conflict d q := by
  let w : ℝ := ((r-l:ℕ):ℝ)/N
  let k : ℝ := (d:ℝ)⁻¹ * (q:ℝ)⁻¹
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hw1 : w ≤ 1 := by
    apply (div_le_one (nr h)).mpr
    have hh : r-l ≤ r := calc
      r-l ≤ r-l+l := Nat.le_add_right _ _
      _ = r := Nat.sub_add_cancel hl
    exact_mod_cast hh.trans hr
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hL := (lp h).le
  have hA := (ap h).le
  have hLA : L N ^ 2 ≤ A N ^ 2 := by unfold A; nlinarith
  have hscale : w * L N ^ 2 ≤ A N ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hw1).trans hLA
  have hP : 0 ≤ P := by linarith
  have hz := zp h
  have hbase : 0 ≤ P * A N^2 / z N η * k := by positivity
  by_cases hc : d.Coprime q
  · rw [conflict,ite_eq_left hc,mul_zero,add_zero]
    have heq : gain N * density N η l r d q -
        w * F N η d * F N η q =
        (w * L N^2 * k) * (φ N * TS.V (m N η) / S N - T N η^2) := by
      simp only [gain,density,ite_eq_left hc,TS.L,φ,F,w,k]
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    change |gain N * density N η l r d q - w * F N η d * F N η q| ≤ _
    rw [heq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ w * L N^2 * k)]
    calc
      _ ≤ (w * L N^2 * k) * (P / z N η) :=
        mul_le_mul_of_nonneg_left hno (by positivity)
      _ ≤ (A N^2 * k) * (P / z N η) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hk) (by positivity)
      _ = _ := by dsimp [k]; ring
  · rw [density,ite_eq_right hc,mul_zero,zero_sub,abs_neg,conflict,ite_eq_right hc]
    change |w * F N η d * F N η q| ≤ _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hw (frange h d).1) (frange h q).1)]
    have heq : w * F N η d * F N η q = (w * L N^2 * k) * T N η^2 := by
      simp only [F,k,div_eq_mul_inv]
      ring
    rw [heq]
    have ht := t_range h
    have hT : T N η ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
    calc
      _ ≤ w * L N^2 * k := mul_le_of_le_one_right (by positivity) hT
      _ ≤ A N^2 * k := mul_le_mul_of_nonneg_right hscale hk
      _ ≤ _ := by dsimp [k] at hbase ⊢; linarith
end QCov
