import Conjectures.Goldbach.RoughAsymmetricMaximalSiftedCovariance.Basic

noncomputable section
open Finset
open scoped Classical
namespace QCov

private lemma product_M_nonneg {N : ℕ} {η : ℝ} (h : B N η) (d : ℕ) :
    0 ≤ M N η d := by
  unfold M
  exact mul_nonneg (div_nonneg (lp h).le (nr h).le) (Nat.cast_nonneg _)

private lemma product_point {a b c d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) :
    |a*b-c*d| ≤ a*|b-d| + |a-c| * d := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hd])

set_option maxHeartbeats 1000000 in
theorem marginal_product (C : ℝ) (hc : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (N U V : ℕ) (η : ℝ), B N η → U ≤ N → V ≤ N →
    (∀ R : ℕ, R ≤ max U V →
      (∑ d ∈ D N η R, F N η d) ≤ C / η^2 ∧
      (∑ d ∈ D N η R, F N η d) ≤ A N^2 ∧
      (∑ d ∈ D N η R, M N η d) ≤ A N^2 ∧
      (∑ d ∈ D N η R, |M N η d - F N η d|) ≤
        C * (δ η / η^2 + A N^3 * (E N η + 1/z N η))) →
    (∑ d ∈ D N η U, ∑ q ∈ D N η V,
      |M N η d * M N η q - F N η d * F N η q|) ≤
      K * (δ η / η^4 + A N^10 * (E N η + 1 / Real.sqrt (z N η))) := by
  refine ⟨8*C^2, by nlinarith, ?_⟩
  intro N U V η h _ _ hh
  let f (R : ℕ) := ∑ d ∈ D N η R, F N η d
  let m (R : ℕ) := ∑ d ∈ D N η R, M N η d
  let e (R : ℕ) := ∑ d ∈ D N η R, |M N η d - F N η d|
  let x := δ η / η^2
  let y := A N^3 * (E N η + 1/z N η)
  let Y := A N^10 * (E N η + 1 / Real.sqrt (z N η))
  have hη := h.2.2.1
  have hz0 := zp h
  have hC : 0 ≤ C := by linarith
  have hA := a1 h
  have hA0 := (ap h).le
  have hx : 0 ≤ x := div_nonneg (dp η).le (sq_nonneg _)
  have hy : 0 ≤ y := by
    dsimp [y]
    exact mul_nonneg (pow_nonneg hA0 _) (add_nonneg (ep N η) (by positivity))
  have hy' : A N^2 * y ≤ Y := by
    have hs : 1 ≤ Real.sqrt (z N η) := by exact (Real.le_sqrt (by norm_num) hz0.le).mpr (by simpa using z1 h)
    have hs0 : 0 < Real.sqrt (z N η) := by linarith
    have hsz : Real.sqrt (z N η) ≤ z N η := by
      have hh := Real.sq_sqrt (zp h).le
      nlinarith
    have hp : A N^5 ≤ A N^10 := pow_le_pow_right₀ hA (by norm_num)
    dsimp [y,Y]
    rw [← mul_assoc,← pow_add]
    norm_num
    exact mul_le_mul hp (add_le_add le_rfl (by simpa [one_div] using one_div_le_one_div_of_le hs0 hsz))
      (add_nonneg (ep N η) (by positivity)) (pow_nonneg hA0 _)
  have hY : 0 ≤ Y := (mul_nonneg (pow_nonneg hA0 _) hy).trans hy'
  have hu := hh U (le_max_left _ _)
  have hv := hh V (le_max_right _ _)
  change f U ≤ C/η^2 ∧ f U ≤ A N^2 ∧ m U ≤ A N^2 ∧ e U ≤ C*(x+y) at hu
  change f V ≤ C/η^2 ∧ f V ≤ A N^2 ∧ m V ≤ A N^2 ∧ e V ≤ C*(x+y) at hv
  have hf0 (R : ℕ) : 0 ≤ f R := sum_nonneg fun d _ => (frange h d).1
  have hm0 (R : ℕ) : 0 ≤ m R := sum_nonneg fun d _ => product_M_nonneg h d
  have he0 (R : ℕ) : 0 ≤ e R := sum_nonneg fun _ _ => abs_nonneg _
  have hmle (R : ℕ) : m R ≤ f R + e R := by
    dsimp [m,f,e]
    rw [← sum_add_distrib]
    exact sum_le_sum fun d _ => by linarith [le_abs_self (M N η d - F N η d)]
  have hmain :
      ∑ d ∈ D N η U, ∑ q ∈ D N η V,
        |M N η d * M N η q - F N η d * F N η q| ≤ m U * e V + e U * f V := by
    calc
      _ ≤ ∑ d ∈ D N η U, ∑ q ∈ D N η V,
          (M N η d * |M N η q - F N η q| + |M N η d - F N η d| * F N η q) :=
        sum_le_sum fun d _ => sum_le_sum fun q _ => product_point (product_M_nonneg h d) (frange h q).1
      _ = _ := by
        simp only [sum_add_distrib,← mul_sum,← sum_mul,m,e,f]
  refine hmain.trans ?_
  by_cases hxy : y ≤ x
  · have heU : e U ≤ 2*C*x := hu.2.2.2.trans (by nlinarith)
    have heV : e V ≤ 2*C*x := hv.2.2.2.trans (by nlinarith)
    have hδ : δ η ≤ 1 := d1 η
    have hx' : x ≤ 1/η^2 := div_le_div_of_nonneg_right hδ (sq_nonneg _)
    have hmU : m U ≤ 3*C/η^2 := by
      have ht := mul_le_mul_of_nonneg_left hx' (show 0 ≤ 2*C by positivity)
      have heq : 2*C*(1/η^2) = 2*C/η^2 := by ring
      rw [heq] at ht
      calc
        m U ≤ f U + e U := hmle U
        _ ≤ C/η^2 + 2*C/η^2 := add_le_add hu.1 (heU.trans ht)
        _ = _ := by ring
    calc
      _ ≤ (3*C/η^2)*(2*C*x) + (2*C*x)*(C/η^2) := add_le_add (mul_le_mul hmU heV (he0 V) (by positivity))
          (mul_le_mul heU hv.1 (hf0 V) (by positivity))
      _ = 8*C^2*(δ η/η^4) := by dsimp [x]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hY) (by positivity)
  · have hxy' : x ≤ y := le_of_not_ge hxy
    have heU : e U ≤ 2*C*y := hu.2.2.2.trans (by nlinarith)
    have heV : e V ≤ 2*C*y := hv.2.2.2.trans (by nlinarith)
    have hδ : 0 ≤ δ η/η^4 := div_nonneg (dp η).le (pow_nonneg hη.le _)
    calc
      _ ≤ A N^2*(2*C*y) + (2*C*y)*A N^2 := add_le_add (mul_le_mul hu.2.2.1 heV (he0 V) (sq_nonneg _))
          (mul_le_mul heU hv.2.1 (hf0 V) (by positivity))
      _ = 4*C*(A N^2*y) := by ring
      _ ≤ 4*C*Y := mul_le_mul_of_nonneg_left hy' (by positivity)
      _ ≤ _ := by
        have hC' : 4*C ≤ 8*C^2 := by nlinarith
        exact (mul_le_mul_of_nonneg_right hC' hY).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hδ) (by positivity))
end QCov
