import Mathlib
import Conjectures.Goldbach.GmDirichletZeroCount
import Conjectures.Goldbach.AlpogeLiLiuFixedSmoothPrimeZeroTransfer

/-!
SPDX-License-Identifier: Apache-2.0

Multiplicity bounds for the full open strip, with both signs of the height.
The argument adapts HighTail.count by @songhongzhang
(0951e90f8fc62d00c720c2c70b466d60ec3ca820). We use the complete count
including conductor one by @lokinko and the change of level theorem
by @songhongzhang. No oddness or critical line restriction is needed.
-/

noncomputable section
namespace THZ

lemma scalar {d N H x : ℝ} (hd : 0 < d) (hdN : d ≤ N) (hn : 4 ≤ N) (hH : 1 ≤ H)
    (hx : |x - (2*H / Real.pi)*Real.log (d*(2*H)/(2 * Real.pi * Real.exp 1))| ≤
        0.35*Real.log (d*(2*H)) + 6.5) : x ≤ 12 * H * Real.log (N*H) := by
  have hp : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
  have hu : 4 ≤ N*H := hn.trans (le_mul_of_one_le_right (by linarith) hH)
  have hl : 1 ≤ Real.log (N*H) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hu' : d*(2*H) ≤ 2*(N*H) := by
    rw [mul_left_comm]
    gcongr
  have hb : Real.log (d*(2*H)) ≤ 2 * Real.log (N*H) := by
    rw [two_mul (Real.log (N*H)), ← Real.log_mul (by linarith : N*H≠0) (by linarith : N*H≠0)]
    exact Real.log_le_log (by positivity) (hu'.trans (by nlinarith))
  have hq : 1 ≤ 2 * Real.pi * Real.exp 1 :=
    (show 1 ≤ 2 * Real.pi by linarith).trans
      (le_mul_of_one_le_right (by positivity) he)
  have hlog : Real.log (d*(2*H)/(2 * Real.pi * Real.exp 1)) ≤ 2 * Real.log (N*H) :=
    (Real.log_le_log (by positivity) (div_le_self (by positivity) hq)).trans hb
  have hcoe : 2*H / Real.pi ≤ H := by
    rw [div_le_iff₀ Real.pi_pos, mul_comm]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have ht := (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 2*H / Real.pi)).trans
    (mul_le_mul_of_nonneg_right hcoe (by linarith : 0 ≤ 2*Real.log (N*H)))
  have hm := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log (N*H)) hH
  linarith [le_trans (le_abs_self _) hx]

end THZ
end

namespace THZ

lemma kernel {N : ℕ} (hn : 4 ≤ N) {z : ℂ} (hr : z.re < 1) {H : ℝ} (hH : 1 ≤ H)
    (hi : H ≤ |z.im|) : ‖(Complex.exp (z * (Real.log (N:ℝ) : ℂ)) -
    Complex.exp (z * (Real.log ((N:ℝ)/2) : ℂ))) / (z * (z+1))‖ ≤ 2 * (N:ℝ) / H^2 := by
  have hn' : (4:ℝ) ≤ N := by exact_mod_cast hn
  have h0 : 0 < H := by linarith
  have he (x : ℝ) (hx : 1 ≤ x) : ‖Complex.exp (z * (Real.log x : ℂ))‖ ≤ x := by
    rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact (Real.exp_le_exp.mpr (mul_le_of_le_one_left (Real.log_nonneg hx) hr.le)).trans_eq
      (Real.exp_log (by linarith))
  have hz : H ≤ ‖z‖ := hi.trans (Complex.abs_im_le_norm z)
  have hz' : H ≤ ‖z+1‖ := by
    apply le_trans _ (Complex.abs_im_le_norm (z+1))
    simpa only [Complex.add_im,Complex.one_im,add_zero] using hi
  rw [norm_div,norm_mul]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · refine (norm_sub_le _ _).trans ?_
    linarith only [he N (by linarith),he ((N:ℝ)/2) (by linarith),hn']
  · rw [sq]
    exact mul_le_mul hz hz' h0.le (norm_nonneg _)

end THZ

namespace THZ
open Finset DirichletCharacter

lemma mass {N : ℕ} [NeZero N] (hn : 4 ≤ N) (χ : DirichletCharacter ℂ N)
    {H : ℝ} (hH : 1 ≤ H) (B : Finset ℂ)
    (hb : ∀ z ∈ B, 0 < z.re ∧ z.re < 1 ∧ |z.im| ≤ 2*H ∧ χ.LFunction z = 0) :
    (∑ z ∈ B, (analyticOrderNatAt χ.LFunction z : ℝ)) ≤
      12 * H * Real.log ((N:ℝ)*H) := by
  classical
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  obtain ⟨Z,hZ,hnum⟩ := Conjectures.Goldbach.GmDirichletZeroCount
    χ.conductor χ.primitiveCharacter χ.primitiveCharacter_isPrimitive (2*H) (by linarith)
  have htrans (z : ℂ) (hz : z ∈ B) := by
    obtain ⟨hr,hu,_,_⟩ := hb z hz
    have hs : z ≠ 1 := by intro h; simp [h] at hu
    have ht := FixedTransfer.changeLevel_zero_order χ.conductor_dvd_level
      χ.primitiveCharacter hr hs
    rw [χ.changeLevel_primitiveCharacter] at ht
    exact ht
  have hsub : B ⊆ Z := by
    intro z hz
    obtain ⟨hr,hu,hi,hzero⟩ := hb z hz
    exact (hZ z).mpr ⟨hr,hu,hi,(htrans z hz).1.mp hzero⟩
  have heq : (∑ z ∈ B, (analyticOrderNatAt χ.LFunction z : ℝ)) =
      ∑ z ∈ B, (analyticOrderNatAt χ.primitiveCharacter.LFunction z : ℝ) :=
    sum_congr rfl fun z hz => by rw [(htrans z hz).2]
  rw [heq]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  push_cast at hnum
  exact scalar (by exact_mod_cast NeZero.pos χ.conductor)
    (by exact_mod_cast Nat.le_of_dvd (NeZero.pos N) χ.conductor_dvd_level)
    (by exact_mod_cast hn) hH hnum

end THZ

theorem Conjectures.Goldbach.FerrNextTentHighZeroBlock : (by
  classical
  exact ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N], 4 ≤ N → Even N →
    let K := fun z : ℂ => (Complex.exp (z * (Real.log (N:ℝ) : ℂ)) - Complex.exp (z * (Real.log ((N:ℝ)/2) : ℂ))) / (z * (z+1))
    ∀ χ : DirichletCharacter ℂ N, ∀ B : Finset ℂ, ∀ H : ℝ, 1 ≤ H →
    (∀ z ∈ B, 0 < z.re ∧ z.re < 1 ∧ H ≤ |z.im| ∧ |z.im| < 2*H ∧ DirichletCharacter.LFunction χ z = 0) →
    (∑ z ∈ B, (analyticOrderNatAt (DirichletCharacter.LFunction χ) z : ℝ) * ‖K z‖) ≤ C * (N:ℝ) * Real.log ((N:ℝ)*H) / H) := by
  classical
  refine ⟨24, by norm_num, ?_⟩
  intro N inst hn _ K χ B H hH hb
  have hpos : 0 < H := by linarith
  have hm := THZ.mass hn χ hH B (fun z hz => by
    obtain ⟨hr,hu,_,hi,hz⟩ := hb z hz
    exact ⟨hr,hu,hi.le,hz⟩)
  calc
    _ ≤ ∑ z ∈ B, (analyticOrderNatAt χ.LFunction z : ℝ) * (2 * (N:ℝ) / H^2) := by
      refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      exact THZ.kernel hn (hb z hz).2.1 hH (hb z hz).2.2.1
    _ ≤ (12 * H * Real.log ((N:ℝ)*H)) * (2 * (N:ℝ) / H^2) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp; ring
