import Conjectures.Goldbach.RoughMarkedTranslationEnergy.Core

noncomputable section
open Finset
open scoped Classical
namespace QMark

private lemma hmono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : h t ≤ h s := by
  unfold h
  apply one_div_le_one_div_of_le (mul_pos hs (Real.sqrt_pos.2 hs))
  exact mul_le_mul hst (Real.sqrt_le_sqrt hst) (Real.sqrt_nonneg _) (hs.le.trans hst)

private lemma hsmall {d t : ℝ} (hd : 0 < d) (ht : 0 < t) :
    h t ≤ 2*b d t + (4/d)*h d*t := by
  have hb : 0 ≤ b d t := le_max_right _ _
  have hh := hpos hd
  by_cases ht4 : t ≤ d/4
  · have hs : Real.sqrt t ≤ Real.sqrt d := Real.sqrt_le_sqrt (by linarith)
    have hp : t * Real.sqrt t ≤ (d/4)*Real.sqrt d :=
      mul_le_mul ht4 hs (Real.sqrt_nonneg _) (by positivity)
    have hh4 : 4*h d ≤ h t := by
      unfold h
      apply (le_div_iff₀ (mul_pos ht (Real.sqrt_pos.2 ht))).2
      calc
        4 * (1 / (d * Real.sqrt d)) * (t * Real.sqrt t) ≤
            4 * (1 / (d * Real.sqrt d)) * (d/4 * Real.sqrt d) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ = 1 := by field_simp
    have hb' : h t - h d ≤ b d t := le_max_left _ _
    have hn : 0 ≤ (4/d)*h d*t := by positivity
    linarith
  · have hc : h d ≤ (4/d)*h d*t := by
      have hz : 1 ≤ 4*t/d := (le_div_iff₀ hd).2 (by linarith)
      rw [show (4/d)*h d*t = (4*t/d)*h d by ring]
      exact le_mul_of_one_le_left hh.le hz
    have hb' : h t - h d ≤ b d t := le_max_left _ _
    linarith

private lemma exp_est {s : ℝ} (hs : 0 < s) : Real.exp (-s) ≤ h s := by
  have h1 : 1+s/2 ≤ Real.exp (s/2) := by simpa [add_comm] using Real.add_one_le_exp (s/2)
  have h2 : (1+s/2)^2 ≤ Real.exp s := by
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1+s/2) h1 2
    rw [pow_two (Real.exp _), ← Real.exp_add] at hp
    rw [show s/2+s/2 = s by ring] at hp
    exact hp
  have h3 : s*Real.sqrt s ≤ (1+s/2)^2 := by
    have hsq := Real.sq_sqrt hs.le
    have hn := mul_nonneg hs.le (sq_nonneg (Real.sqrt s/2-1))
    nlinarith
  unfold h
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (mul_pos hs (Real.sqrt_pos.2 hs)) (h3.trans h2)

private lemma exp_scaled {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.exp (-(16:ℝ)^n*t) ≤ h t / (64:ℝ)^n := by
  have hs : 0 < (16:ℝ)^n*t := by positivity
  have hh := exp_est hs
  rw [neg_mul]
  refine hh.trans_eq ?_
  unfold h
  have he : Real.sqrt ((16:ℝ)^n) = (4:ℝ)^n := by
    rw [show (16:ℝ)^n = ((4:ℝ)^n)^2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    exact Real.sqrt_sq (by positivity)
  rw [Real.sqrt_mul (by positivity : 0 ≤ (16:ℝ)^n), he]
  rw [show (64:ℝ)^n = (16:ℝ)^n*(4:ℝ)^n by rw [← mul_pow]; norm_num]
  field_simp

private lemma prod_lower {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (ha1 : ∀ i, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1-a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [sum_insert his, prod_insert his]
    have hsum : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j _ => ha j
    have hm := mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (ha1 i))
    nlinarith [mul_nonneg (ha i) hsum]

theorem dyadic {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1/25) (k : ℕ)
    (x : Fin (k+1) → ℝ) (hx : ∀ i, 0 < x i) (hs : ∑ i, x i = 1) :
    ∃ n : ℕ, (32:ℝ)^n ≤ (512 * (2 + 4/d)) * W d k x * (P (16^n) k x)^2 := by
  let C := 2+4/d
  let B := W d k x
  have hB : 0 < B := wpos hd k x
  have hC : 0 < C := by dsimp [C]; positivity
  have hsum : ∑ i, h (x i) ≤ C*B := by
    calc
      _ ≤ ∑ i, (2*b d (x i) + (4/d)*h d*x i) :=
        sum_le_sum fun i _ => hsmall hd (hx i)
      _ = 2*(∑ i, b d (x i)) + (4/d)*h d := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hs, mul_one]
      _ ≤ C*B := by
        have hnn : 0 ≤ ∑ i, b d (x i) := sum_nonneg fun _ _ => le_max_right _ _
        have hh := hpos hd
        have hd4 : 0 ≤ 4/d := by positivity
        dsimp [C, B, W]
        nlinarith [mul_nonneg hd4 hnn]
  have hB1 : 1 ≤ B := by
    have hh : 1 ≤ h d := by
      have hd1' : d ≤ 1 := by linarith
      have hm := hmono hd hd1'
      have h1 : h 1 = 1 := by norm_num [h]
      rwa [h1] at hm
    dsimp [B,W]
    have hnn : 0 ≤ ∑ i, b d (x i) := sum_nonneg fun i _ => le_max_right (h (x i)-h d) 0
    linarith
  have hC2 : 2 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ 4/d by positivity]
  have hCB : 1 ≤ 2*(C*B) := by nlinarith
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near (y := (64:ℝ)) hCB (by norm_num)
  let n := m+1
  have hnlo : 2*(C*B) ≤ (64:ℝ)^n := hm'.le
  have hnhi : (64:ℝ)^n ≤ 128*(C*B) := by
    dsimp [n]
    rw [pow_succ]
    linarith
  have hexp : (∑ i, Real.exp (-(16:ℝ)^n*x i)) ≤ 1/2 := by
    calc
      _ ≤ ∑ i, h (x i) / (64:ℝ)^n := sum_le_sum fun i _ => exp_scaled (hx i) n
      _ = (∑ i, h (x i)) / (64:ℝ)^n := by rw [sum_div]
      _ ≤ 1/2 := (div_le_iff₀ (by positivity)).2 (by linarith)
  have hp : 1/2 ≤ P (16^n) k x := by
    unfold P
    have hprod := prod_lower univ (fun i : Fin (k+1) => Real.exp (-(16:ℝ)^n*x i))
      (fun _ => (Real.exp_pos _).le)
      (fun i => Real.exp_le_one_iff.mpr (by
        have hpow : 0 < (16:ℝ)^n := by positivity
        nlinarith [hx i]))
    linarith
  have hn32 : (32:ℝ)^n ≤ (64:ℝ)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  refine ⟨n, ?_⟩
  change (32:ℝ)^n ≤ 512*C*B*(P (16^n) k x)^2
  have hsq : 1/4 ≤ (P (16^n) k x)^2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 512*C*B by positivity)
  linarith

end QMark
