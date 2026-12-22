import Mathlib

namespace EDemp
open Finset

def mu {J I : Type*} (S : Finset J) (w : J → ℝ) (f : I → J → ℝ) (i : I) : ℝ := ∑ j ∈ S, w j * f i j
def sg (t : Bool) : ℝ := if t then 1 else -1
def hh {J I : Type*} (S : Finset J) (w : J → ℝ) (f : I → J → ℝ) (p : I × Bool) (j : J) : ℝ :=
  sg p.2 * (f p.1 j - mu S w f p.1)
noncomputable def cc (b : ℝ) : ℝ := 1 / (8 * b ^ 3)

lemma abs_sg (t : Bool) : |sg t| = 1 := by cases t <;> simp [sg]

lemma exp_le {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1 + x + x ^ 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le hx
  have := le_abs_self (Real.exp x - 1 - x)
  linarith

lemma mu_le {J I : Type*} (S : Finset J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j ∈ S, w j = 1)
    (f : I → J → ℝ) {b : ℝ} (hf : ∀ i j, j ∈ S → |f i j| ≤ b) (i : I) : |mu S w f i| ≤ b := by
  unfold mu
  calc |∑ j ∈ S, w j * f i j| ≤ ∑ j ∈ S, |w j * f i j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, w j * b := by
        apply sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (hw j)]
        exact mul_le_mul_of_nonneg_left (hf i j hj) (hw j)
    _ = b := by rw [← sum_mul, hsum, one_mul]

lemma hh_le {J I : Type*} (S : Finset J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j ∈ S, w j = 1)
    (f : I → J → ℝ) {b : ℝ} (hf : ∀ i j, j ∈ S → |f i j| ≤ b) (p : I × Bool) (j : J) (hj : j ∈ S) :
    |hh S w f p j| ≤ 2 * b := by
  unfold hh
  rw [abs_mul, abs_sg, one_mul]
  have h1 := abs_le.mp (hf p.1 j hj)
  have h2 := abs_le.mp (mu_le S w hw hsum f hf p.1)
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma hh_mean {J I : Type*} (S : Finset J) (w : J → ℝ) (hsum : ∑ j ∈ S, w j = 1)
    (f : I → J → ℝ) (p : I × Bool) : ∑ j ∈ S, w j * hh S w f p j = 0 := by
  have e : ∑ j ∈ S, w j * hh S w f p j =
      sg p.2 * (∑ j ∈ S, w j * f p.1 j) - sg p.2 * mu S w f p.1 * ∑ j ∈ S, w j := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold hh
    ring
  rw [e, hsum]
  unfold mu
  ring

lemma mgf {J I : Type*} (S : Finset J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (hsum : ∑ j ∈ S, w j = 1)
    (f : I → J → ℝ) {b : ℝ} (hb : 10 ≤ b) (hf : ∀ i j, j ∈ S → |f i j| ≤ b) (p : I × Bool) :
    ∑ j ∈ S, w j * Real.exp (cc b * hh S w f p j) ≤ 1 + 4 * b ^ 2 * (cc b) ^ 2 := by
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < cc b := by unfold cc; positivity
  have hcb : cc b * (2 * b) ≤ 1 := by
    unfold cc
    have hb2 : 100 ≤ b ^ 2 := by nlinarith
    have hb3 : b ^ 3 = b * b ^ 2 := by ring
    have h8 : 2 * b ≤ 8 * b ^ 3 := by rw [hb3]; nlinarith
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    exact h8
  calc ∑ j ∈ S, w j * Real.exp (cc b * hh S w f p j)
      ≤ ∑ j ∈ S, (w j + cc b * (w j * hh S w f p j) + 4 * b ^ 2 * (cc b) ^ 2 * w j) := by
        apply sum_le_sum
        intro j hj
        have hhj := hh_le S w hw hsum f hf p j hj
        have ht : |cc b * hh S w f p j| ≤ 1 := by
          rw [abs_mul, abs_of_pos hc0]
          exact (mul_le_mul_of_nonneg_left hhj hc0.le).trans hcb
        have hsq : (cc b * hh S w f p j) ^ 2 ≤ 4 * b ^ 2 * (cc b) ^ 2 := by
          have hab := abs_le.mp hhj
          have h2 : (hh S w f p j) ^ 2 ≤ (2 * b) ^ 2 := sq_le_sq' hab.1 hab.2
          calc (cc b * hh S w f p j) ^ 2 = (cc b) ^ 2 * (hh S w f p j) ^ 2 := by ring
            _ ≤ (cc b) ^ 2 * (2 * b) ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            _ = 4 * b ^ 2 * (cc b) ^ 2 := by ring
        have he : Real.exp (cc b * hh S w f p j) ≤ 1 + cc b * hh S w f p j + 4 * b ^ 2 * (cc b) ^ 2 := by
          have := exp_le ht
          linarith
        calc w j * Real.exp (cc b * hh S w f p j)
            ≤ w j * (1 + cc b * hh S w f p j + 4 * b ^ 2 * (cc b) ^ 2) :=
              mul_le_mul_of_nonneg_left he (hw j)
          _ = w j + cc b * (w j * hh S w f p j) + 4 * b ^ 2 * (cc b) ^ 2 * w j := by ring
    _ = ∑ j ∈ S, w j + cc b * ∑ j ∈ S, w j * hh S w f p j
          + 4 * b ^ 2 * (cc b) ^ 2 * ∑ j ∈ S, w j := by
        rw [sum_add_distrib, sum_add_distrib, mul_sum, mul_sum]
    _ = 1 + 4 * b ^ 2 * (cc b) ^ 2 := by rw [hsum, hh_mean S w hsum f p]; ring

lemma main {J I : Type*} [Fintype I] (S : Finset J) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hsum : ∑ j ∈ S, w j = 1) (f : I → J → ℝ) {b : ℝ} (hb : 10 ≤ b)
    (hf : ∀ i j, j ∈ S → |f i j| ≤ b) (hcard : (Fintype.card I : ℝ) ≤ Real.exp b)
    {n : ℕ} (hn : b ^ 8 ≤ n) :
    ∃ x : Fin n → J, (∀ k, x k ∈ S) ∧
      ∀ i, |(∑ k, f i (x k)) / n - ∑ j ∈ S, w j * f i j| ≤ 1 / b := by
  classical
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < cc b := by unfold cc; positivity
  have key : ∀ g : J → ℝ, ∑ y : Fin n → S, ∏ k, g (y k) = (∑ j ∈ S, g j) ^ n := by
    intro g
    have h := Fintype.prod_sum (fun (_ : Fin n) (j : S) => g j)
    beta_reduce at h
    rw [← h, prod_const, card_univ, Fintype.card_fin, sum_coe_sort]
  have hW1 : ∑ y : Fin n → S, ∏ k, w (y k) = 1 := by rw [key w, hsum, one_pow]
  have hmgf : ∀ p : I × Bool, ∑ y : Fin n → S, (∏ k, w (y k)) *
      Real.exp (cc b * ∑ k, hh S w f p (y k)) ≤ (1 + 4 * b ^ 2 * (cc b) ^ 2) ^ n := by
    intro p
    have e : ∀ y : Fin n → S, (∏ k, w (y k)) * Real.exp (cc b * ∑ k, hh S w f p (y k)) =
        ∏ k, (w (y k) * Real.exp (cc b * hh S w f p (y k))) := by
      intro y
      rw [mul_sum, Real.exp_sum, ← prod_mul_distrib]
    rw [sum_congr rfl fun y _ => e y]
    have h := key (fun j => w j * Real.exp (cc b * hh S w f p j))
    beta_reduce at h
    rw [h]
    have h0 : 0 ≤ ∑ j ∈ S, w j * Real.exp (cc b * hh S w f p j) :=
      sum_nonneg fun j _ => mul_nonneg (hw j) (Real.exp_pos _).le
    exact pow_le_pow_left₀ h0 (mgf S w hw hsum f hb hf p) n
  have hexp : -(cc b * n / b) + n * (4 * b ^ 2 * (cc b) ^ 2) = -(n / (16 * b ^ 4)) := by
    unfold cc
    field_simp
    ring
  have hn4 : b ^ 4 / 16 ≤ n / (16 * b ^ 4) := by
    rw [le_div_iff₀ (by positivity)]
    have : b ^ 4 / 16 * (16 * b ^ 4) = b ^ 8 := by ring
    linarith
  have h1 : (1 + 4 * b ^ 2 * (cc b) ^ 2) ^ n ≤ Real.exp (n * (4 * b ^ 2 * (cc b) ^ 2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (4 * b ^ 2 * (cc b) ^ 2)]) n
  have hfin : ((Fintype.card I * 2 : ℕ) : ℝ) *
      (Real.exp (-(cc b * n / b)) * (1 + 4 * b ^ 2 * (cc b) ^ 2) ^ n) < 1 := by
    have hE : Real.exp (-(cc b * n / b)) * (1 + 4 * b ^ 2 * (cc b) ^ 2) ^ n ≤ Real.exp (-(b ^ 4 / 16)) := by
      calc Real.exp (-(cc b * n / b)) * (1 + 4 * b ^ 2 * (cc b) ^ 2) ^ n
          ≤ Real.exp (-(cc b * n / b)) * Real.exp (n * (4 * b ^ 2 * (cc b) ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = Real.exp (-(n / (16 * b ^ 4))) := by rw [← Real.exp_add, hexp]
        _ ≤ Real.exp (-(b ^ 4 / 16)) := Real.exp_le_exp.mpr (by linarith [hn4])
    have hc2 : ((Fintype.card I * 2 : ℕ) : ℝ) ≤ Real.exp b * 2 := by push_cast; linarith [hcard]
    have hb2 : 100 ≤ b ^ 2 := by nlinarith
    have hb10 : 10 * b ≤ b ^ 2 := by nlinarith
    have hb4 : b ^ 4 = b ^ 2 * b ^ 2 := by ring
    have hgap : b - b ^ 4 / 16 ≤ -1 := by rw [hb4]; nlinarith
    calc ((Fintype.card I * 2 : ℕ) : ℝ) * (Real.exp (-(cc b * n / b)) * (1 + 4 * b ^ 2 * (cc b) ^ 2) ^ n)
        ≤ (Real.exp b * 2) * Real.exp (-(b ^ 4 / 16)) :=
          mul_le_mul hc2 hE (mul_nonneg (Real.exp_pos _).le (pow_nonneg (by positivity) n))
            (by positivity)
      _ = 2 * Real.exp (b - b ^ 4 / 16) := by rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-1) := by
          have := Real.exp_le_exp.mpr hgap
          linarith
      _ < 1 := by linarith [Real.exp_neg_one_lt_half]
  have hbig : ∑ y : Fin n → S, (∏ k, w (y k)) * ∑ p : I × Bool,
      Real.exp (cc b * ∑ k, hh S w f p (y k)) * Real.exp (-(cc b * n / b)) <
      ∑ y : Fin n → S, ∏ k, w (y k) := by
    rw [hW1]
    calc ∑ y : Fin n → S, (∏ k, w (y k)) * ∑ p : I × Bool,
          Real.exp (cc b * ∑ k, hh S w f p (y k)) * Real.exp (-(cc b * n / b))
        = ∑ p : I × Bool, Real.exp (-(cc b * n / b)) * ∑ y : Fin n → S,
            (∏ k, w (y k)) * Real.exp (cc b * ∑ k, hh S w f p (y k)) := by
          rw [show (∑ y : Fin n → S, (∏ k, w (y k)) * ∑ p : I × Bool,
              Real.exp (cc b * ∑ k, hh S w f p (y k)) * Real.exp (-(cc b * n / b))) =
              ∑ y : Fin n → S, ∑ p : I × Bool, Real.exp (-(cc b * n / b)) *
                ((∏ k, w (y k)) * Real.exp (cc b * ∑ k, hh S w f p (y k))) from
              sum_congr rfl fun y _ => by rw [mul_sum]; exact sum_congr rfl fun p _ => by ring,
            sum_comm]
          exact sum_congr rfl fun p _ => (mul_sum _ _ _).symm
      _ ≤ ∑ p : I × Bool, Real.exp (-(cc b * n / b)) * (1 + 4 * b ^ 2 * (cc b) ^ 2) ^ n :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hmgf p) (Real.exp_pos _).le
      _ = ((Fintype.card I * 2 : ℕ) : ℝ) *
            (Real.exp (-(cc b * n / b)) * (1 + 4 * b ^ 2 * (cc b) ^ 2) ^ n) := by
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
      _ < 1 := hfin
  obtain ⟨y, -, hy⟩ := exists_lt_of_sum_lt hbig
  have hWy : 0 ≤ ∏ k, w (y k) := prod_nonneg fun k _ => hw _
  have hPhi : ∑ p : I × Bool, Real.exp (cc b * ∑ k, hh S w f p (y k)) *
      Real.exp (-(cc b * n / b)) < 1 := by
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hWy
    linarith
  have hHs : ∀ p : I × Bool, ∑ k, hh S w f p (y k) < n / b := by
    intro p
    have hle := single_le_sum (f := fun q : I × Bool => Real.exp (cc b * ∑ k, hh S w f q (y k)) *
      Real.exp (-(cc b * n / b))) (fun q _ => by positivity) (mem_univ p)
    have h1 : Real.exp (cc b * ∑ k, hh S w f p (y k) - cc b * n / b) < 1 := by
      rw [sub_eq_add_neg, Real.exp_add]
      exact lt_of_le_of_lt hle hPhi
    have h2 : cc b * ∑ k, hh S w f p (y k) - cc b * n / b < 0 :=
      Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
    have h3 : cc b * ∑ k, hh S w f p (y k) < cc b * (n / b) := by rw [← mul_div_assoc]; linarith
    exact lt_of_mul_lt_mul_left h3 hc0.le
  refine ⟨fun k => (y k : J), fun k => (y k).2, fun i => ?_⟩
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (pow_pos hb0 8) hn
  have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
  have eH : ∀ t : Bool, ∑ k, hh S w f (i, t) (y k) =
      sg t * ((∑ k, f i (y k)) - n * mu S w f i) := by
    intro t
    unfold hh
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hT := hHs (i, true)
  have hF := hHs (i, false)
  rw [eH] at hT hF
  simp only [sg, Bool.false_eq_true, ↓reduceIte] at hT hF
  show |(∑ k, f i (y k)) / n - mu S w f i| ≤ 1 / b
  have e2 : (∑ k, f i (y k)) / n - mu S w f i = ((∑ k, f i (y k)) - n * mu S w f i) / n := by
    field_simp
  rw [e2, abs_div, abs_of_pos hn0, div_le_iff₀ hn0, abs_le]
  have e3 : 1 / b * n = n / b := by ring
  rw [e3]
  constructor <;> linarith

end EDemp

theorem Conjectures.Bsd.ClosureEmpiricalApproximationGeometricSampling : (
by classical exact ∀ {J : Type} (S : Finset J) (w : J → ℝ), (∀ j, 0 ≤ w j) → (∑ j ∈ S, w j) = 1 → ∀ {I : Type*} [Finite I] (f : I → J → ℝ) {b : ℝ}, 10 ≤ b → (∀ i j, j ∈ S → |f i j| ≤ b) → Real.log (Nat.card I) ≤ b → ∀ {n : ℕ}, b ^ 8 ≤ n → ∃ x : Fin n → J, (∀ k, x k ∈ S) ∧ ∀ i, |(∑ k, f i (x k)) / n - ∑ j ∈ S, w j * f i j| ≤ 1 / b
) := by
  intro J S w hw hsum I _ f b hb hf hlog n hn
  have : Fintype I := Fintype.ofFinite I
  have hcard : (Fintype.card I : ℝ) ≤ Real.exp b := by
    rw [← Nat.card_eq_fintype_card]
    rcases Nat.eq_zero_or_pos (Nat.card I) with h0 | hpos
    · rw [h0, Nat.cast_zero]
      exact (Real.exp_pos b).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp hlog
  exact EDemp.main S w hw hsum f hb hf hcard hn
