import Conjectures.BenGreen.U4Dilation.Transfer

namespace GreenDilation
noncomputable section
open Conjectures.BenGreen.U4Mixture.AffineFit

variable {K P l L B : ℝ}

lemma large_loss {d : ℕ} (hk : (d : ℝ) * (2+12*slope) ≤ K) (hp : 0 < P)
    (hl : 0 ≤ l) (hL : 0 ≤ L) (h : Real.log P ≤ (2 + 12*slope) * l * L) :
    Real.exp (-(K*l*L) - Real.exp (K*l)) ≤ (P^d)⁻¹ := by
  have h1 := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk hl) hL
  rw [← Real.exp_log (pow_pos hp d),Real.log_pow,← Real.exp_neg, Real.exp_le_exp]
  linarith only [h1,h2,Real.exp_pos (K*l)]

lemma small_loss (hk : 4*B + 3*(60*slope) ≤ K) (hk0 : 0 < K) (hb : 0 < B)
    (hl : 1/2 ≤ l) (hL : 0 ≤ L) (h : L ≤ Real.exp (60*slope*l)) :
    Real.exp (-(K*l*L) - Real.exp (K*l)) ≤ Real.exp (-(B * (L^3 + l*L^2))) := by
  have hl0 : 0 ≤ l := by linarith
  have h1 := exp_absorb hb (by norm_num [slope] : 1 ≤ 60*slope) hl hL h
  have h2 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk hl0)
  rw [Real.exp_le_exp]
  linarith only [h1,h2,mul_nonneg (mul_nonneg hk0.le hl0) hL]

theorem inverse : ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ (n : ℕ) (f : V p n → ℂ),
    (∀ x, ‖f x‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ^16 ≤ rawFourth f →
    let l := Real.log (2/δ)
    Correlates f (Real.exp (-(K*l*Real.log p) - Real.exp (K*l))) := by
  obtain ⟨B,hB,hT⟩ := transfer_estimate
  obtain ⟨C,hC,hS⟩ := rank_stability
  let D := 4*B + 3*(60*slope)
  let E := (totalExp C : ℝ) * (2 + 12*slope)
  let K := max D E
  have hd : D ≤ K := le_max_left _ _
  have he : E ≤ K := le_max_right _ _
  have hk : 0 < K := lt_of_lt_of_le (by
    have hs := slope_pos
    unfold D
    positivity) hd
  refine ⟨K,hk,?_⟩
  intro p _ hp n f hf δ hδ hδ' hu
  have hl := log_ratio_ge hδ hδ'
  have hL : 0 ≤ Real.log p := zero_le_one.trans (one_le_log_of_five_le hp)
  have ht := scale_ge hδ hδ'
  have hs := log_scale δ
  by_cases hcut : Real.exp ((scale δ)^60) ≤ p
  · obtain ⟨P,hP,hlog⟩ := large_parameter hp hδ hδ' ht hs hcut
    have h4 : 4 * (rowBase δ)⁻¹ ≤ rawFourth f := (initial_density hδ).trans hu
    have hc := large_core (q := rowBase δ) hP (rowBase_ge hδ hδ') hC hS hf h4
    exact hc.mono (large_loss he hP.pos (by linarith only [hl]) hL hlog)
  · have hlog := small_cut hp ht hs hcut
    exact (hT p hp n f hf δ hδ hδ' hu).mono (small_loss hd hk hB hl hL hlog)

end
end GreenDilation
