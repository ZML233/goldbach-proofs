import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Pair

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


open Real
variable {N p : ℕ} {B C : ℝ}

def Scale (N : ℕ) := (1 + E N) / H N * L N

structure Small (N : ℕ) (C : ℝ) : Prop where
  coeff : C * A N ^ 3 / L N ≤ 1
  e : E N ≤ 1
  h : 0 < H N
  factor : 1 ≤ Scale N
  bound : Scale N ≤ 4
  relative : Scale N - 1 ≤ 18 * Err N

private theorem small_rate (C : ℝ) (hc : 1 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (C+32) * Err N ≤ 1 := by
  have hd : 0 < 1 / (8 * (C+32)) := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0:ℝ)<1/2)).bound hd
  filter_upwards [log_lim.eventually h,log_lim.eventually (eventually_ge_atTop (Real.exp 1))]
    with N hn hL
  have hl := (exp_pos _).trans_le hL
  have hlog := Real.log_le_log (exp_pos _) hL
  rw [Real.log_exp] at hlog
  have hh : Real.log (L N)^3 ≤ 1 / (8*(C+32)) * √(L N) := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.rpow_natCast,Real.norm_of_nonneg (show 0 ≤ (L N)^(1/2:ℝ) by positivity)] using
      (le_trans (le_abs_self _) (show |Real.log (L N) ^ ((3:ℕ):ℝ)| ≤ _ from hn))
  unfold Err
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul]
  have ht : A N ≤ 2*log (L N) := by unfold A; linarith
  have ha : 0 ≤ A N := by unfold A; linarith
  calc
    _ ≤ (C+32) * (2*log (L N))^3 := by gcongr
    _ = 8*(C+32)*log (L N)^3 := by ring
    _ ≤ 8*(C+32)*(1 / (8*(C+32)) * √(L N)) := by gcongr
    _ = _ := by field_simp

theorem small (C : ℝ) (hc : 1 ≤ C) : ∀ᶠ N : ℕ in atTop, Good N → Small N C := by
  filter_upwards [small_rate C hc] with N he
  intro g
  obtain ⟨he0,_,he3,hE⟩ := err_lims g
  have hl := g.logpos
  have hlog := log_nonneg g.one
  have he1 : Err N ≤ 1/32 := by nlinarith
  have he2 : C * A N ^ 3 / L N ≤ 1 := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left he3 (show 0 ≤ C by linarith)).trans (by linarith)
  have h1 : log (L N) ≤ A N^3 := by
    have ht := pow_le_pow_right₀ g.A1 (by decide : 1 ≤ (3:ℕ))
    rw [pow_one] at ht
    exact le_trans (by unfold A; linarith : Real.log (L N) ≤ A N) ht
  have h2 : log (L N) ≤ Err N * L N := h1.trans ((div_le_iff₀ hl).mp he3)
  have hH : L N / 2 ≤ H N := by unfold H; nlinarith
  have hH' : 0 < H N := by linarith
  have he' : 0 ≤ E N := by unfold E; positivity
  have hf : 1 ≤ Scale N := by
    unfold Scale
    rw [div_mul_eq_mul_div,le_div_iff₀ hH']
    unfold H
    nlinarith
  have hd : Scale N - 1 ≤ 18 * Err N := by
    unfold Scale
    rw [div_mul_eq_mul_div, sub_le_iff_le_add,div_le_iff₀ hH']
    have h3 := mul_le_mul_of_nonneg_left hH he0.le
    unfold H at *
    nlinarith [mul_le_mul_of_nonneg_right hE hl.le]
  exact ⟨he2,by linarith,hH',hf,by linarith,hd⟩

theorem scalar (g : Good N) (hs : Small N C) (hp : p ∈ P N) (hb : 1 ≤ B)
    (d : ℝ) (hd : |d| ≤ 1) :
    (1+E N) / H N * (Y N * L N / ((p:ℝ)-2) * (d + B * Err N)) ≤
      Y N * (d / ((p:ℝ)-2) + ((18 + 4*B) * Err N) * (1/((p:ℝ)-2))) := by
  have hp' := ppm hp
  have hy := ypositive g
  have he := (err_lims g).1
  have h1 : (Scale N - 1) * d ≤ 18 * Err N :=
    (mul_le_of_le_one_right (sub_nonneg.mpr hs.factor) (abs_le.mp hd).2).trans hs.relative
  have h2 : Scale N * (B * Err N) ≤ 4 * (B * Err N) := by
    exact mul_le_mul_of_nonneg_right hs.bound (by positivity)
  calc
    _ = Y N / ((p:ℝ)-2) * (Scale N * (d + B * Err N)) := by unfold Scale; ring
    _ ≤ Y N / ((p:ℝ)-2) * (d + (18+4*B)*Err N) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end QMix
