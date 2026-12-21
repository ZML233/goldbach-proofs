import Conjectures.Goldbach.BuchstabD1aMultibandL4.Edge.LowChar
import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part007
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.ArithmeticSums

/- SPDX-License-Identifier: Apache-2.0
   The character orthogonality calculation is adapted from Goldbach-Proofs,
   BuchstabD1aMultibandL2c.Switch.Bills, in turn following
   PortWangSieveSbbSameBandPairLowerPremise.HBLow. -/
noncomputable section
namespace L4Edge.Low
open Finset Goldbach.Dyadic2k.HighModulus
open scoped Classical

private lemma kernel_sum {H r : ℕ} [NeZero r] (hcop : H.Coprime r) (x : ℕ) :
    (hbKernel H r x : ℂ) =
      ((r.totient : ℂ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => 1 < χ.conductor),
          χ ((H : ZMod r)⁻¹) * χ (x : ZMod r) := by
  have ha : IsUnit (H : ZMod r) := (ZMod.isUnit_iff_coprime H r).mpr hcop
  have hφ : (r.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  rw [nonprincipal_character_sum ha (x : ZMod r)]
  have hmod : ((H : ZMod r) = (x : ZMod r)) ↔ (x % r = H % r) := by
    rw [ZMod.natCast_eq_natCast_iff', eq_comm]
  have hunit : IsUnit (x : ZMod r) ↔ x.Coprime r := ZMod.isUnit_iff_coprime x r
  unfold hbKernel
  simp only [hmod, hunit]
  split_ifs <;> push_cast <;> field_simp [hφ] <;> ring

private theorem err_le {L d : ℕ} [NeZero d] (z : Finset Point) (hc : L.Coprime d)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ z, χ (prod q : ZMod d)‖ ≤ b) :
    |(∑ q ∈ z, hbKernel L d (prod q))| ≤ b := by
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor)
  have he : ((∑ q ∈ z, hbKernel L d (prod q)) : ℂ) = (d.totient : ℂ)⁻¹ *
      ∑ χ ∈ S, χ ((L : ZMod d)⁻¹) * ∑ q ∈ z, χ (prod q : ZMod d) := by
    simp only [kernel_sum hc,mul_sum]
    rw [sum_comm (s:=S)]
  have hc' : S.card ≤ d.totient := by
    apply (card_le_univ S).trans
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum, he, norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hφ).mpr
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => b) ?_).trans ?_)
  · intro χ hχ
    have hn : χ ≠ 1 := by
      intro ht
      have ht' := (mem_filter.mp hχ).2
      simp [ht,DirichletCharacter.conductor_one] at ht'
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
      (h χ hn)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hb

theorem model_bound {C m : ℝ} {H L M d : ℕ} (hl : 1 < L) (hu : L ≤ H)
    (hM : 0 < M) (hC : 0 < C) (htw : Twist C) (hd₀ : 0 < d) (hd : d ≤ H) :
    |FIGold.apSum L (model L m M) d| ≤
      6 * (M:ℝ)^3 * (scale H C ^ 3 * Real.sqrt H) := by
  let : NeZero d := ⟨hd₀.ne'⟩
  have hc : 0 ≤ scale H C := by unfold scale; positivity
  apply model_rect hl hM (by positivity)
  intro s t u hs ht hu' i j k he
  by_cases h : L.Coprime d
  · simp only [FIGold.apKernel,ite_eq_left h]
    exact err_le _ h (by positivity) (rect_twist hl hu hC htw hs ht hu' he hd)
  simp only [FIGold.apKernel,ite_eq_right h,sum_const_zero,abs_zero]
  positivity

end L4Edge.Low
end
