import Conjectures.BenGreen.U4Dilation.Integrate
import Conjectures.BenGreen.U4Mixture.AffineFit

namespace GreenDilation
noncomputable section
open Conjectures.BenGreen.U4Mixture.AffineFit

def rowBase (δ : ℝ) := (2 / δ)^16
def scale (δ : ℝ) := boost ((rowBase δ)^128)
def slope : ℝ := 16 * 128 * 128 * 128

lemma slope_pos : 0 < slope := by unfold slope; positivity

lemma log_scale (δ : ℝ) : Real.log (scale δ) = slope * Real.log (2/δ) := by
  simp only [scale, boost, rowBase, Real.log_pow, slope]
  norm_num
  ring

variable {δ : ℝ} {p : ℕ}

lemma log_two_half : 1/2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]

lemma ratio_ge (hd : 0 < δ) (hd' : δ ≤ 1) : 2 ≤ 2 / δ :=
  (le_div_iff₀ hd).mpr (by linarith)

lemma log_ratio_ge (hd : 0 < δ) (hd' : δ ≤ 1) : 1/2 ≤ Real.log (2/δ) :=
  log_two_half.trans (Real.log_le_log (by norm_num) (ratio_ge hd hd'))

lemma rowBase_ge (hd : 0 < δ) (hd' : δ ≤ 1) : 2 ≤ rowBase δ :=
  (ratio_ge hd hd').trans (base_le (ratio_ge hd hd') (by decide))

lemma scale_ge (hd : 0 < δ) (hd' : δ ≤ 1) : 2 ≤ scale δ := by
  have hl := rowBase_ge hd hd'
  have hh : 2 ≤ rowBase δ ^ 128 := hl.trans (base_le hl (by decide))
  exact hh.trans (le_boost hh)

lemma initial_density (hd : 0 < δ) : 4 * (rowBase δ)⁻¹ ≤ δ^16 := by
  rw [rowBase, div_pow, inv_div]
  field_simp
  norm_num

lemma steps_le (hp : 5 ≤ p) : (steps p : ℝ) ≤ 12 * Real.log p := by
  unfold steps
  push_cast
  linarith only [(PFRLogM.Inverse.cost_bound hp).2,one_le_log_of_five_le hp]

lemma large_parameter (hp : 5 ≤ p) (hd : 0 < δ) (hd' : δ ≤ 1)
    {T : ℝ} (ht : 2 ≤ T) (hlog : Real.log T = slope * Real.log (2/δ))
    (hcut : Real.exp (T^60) ≤ p) :
    ∃ P, Large p T P ∧ Real.log P ≤ (2 + 12*slope) * Real.log (2/δ) * Real.log p := by
  let P := (p : ℝ) * T ^ steps p
  have ht0 : 0 < T := by linarith
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0:ℝ) < p := by linarith
  have hT : T ≤ T ^ steps p := base_le ht (by unfold steps; omega)
  have hdigit : T ^ steps p ≤ P :=
    le_mul_of_one_le_left (by positivity) hp1
  have hpP : (p:ℝ) ≤ P := le_mul_of_one_le_right hp0.le
    ((show (1:ℝ) ≤ 2 by norm_num).trans (ht.trans hT))
  refine ⟨P,⟨hp,ht,hT.trans hdigit,hpP,hdigit,hcut⟩,?_⟩
  have hl := log_ratio_ge hd hd'
  have hl0 : 0 ≤ Real.log (2/δ) := by linarith
  have hp' := one_le_log_of_five_le hp
  have hs := slope_pos
  rw [show P = (p:ℝ) * T ^ steps p by rfl,
    Real.log_mul hp0.ne' (pow_pos ht0 (steps p)).ne',Real.log_pow,hlog]
  have h1 := mul_le_mul_of_nonneg_right (steps_le hp)
    (mul_nonneg hs.le hl0)
  have h2 := mul_le_mul_of_nonneg_right hl (by linarith : 0 ≤ Real.log p)
  linarith only [h1,h2]

lemma small_cut (hp : 5 ≤ p) {T : ℝ} (ht' : 2 ≤ T) (hlog : Real.log T = slope * Real.log (2/δ))
    (hcut : ¬ Real.exp (T^60) ≤ p) :
    Real.log p ≤ Real.exp ((60*slope) * Real.log (2/δ)) := by
  have ht : 0 < T := by linarith
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h := Real.log_le_log hp0 (not_le.mp hcut).le
  rw [Real.log_exp] at h
  refine h.trans_eq ?_
  rw [← Real.exp_log (pow_pos ht 60),Real.log_pow,hlog]
  push_cast
  ring_nf

end
end GreenDilation
