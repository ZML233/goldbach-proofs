import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Series
import Conjectures.Goldbach.RoughTwoAndThreePrimeCountsWithACommonCap.Vol

noncomputable section
open Finset
open scoped Classical
namespace CapRow


private def phase (b:ℝ) := 3-1/b
private def vprime (t:ℝ) := -Real.log (1-t)/(2-t)
private def remTerm (m:ℕ) (x:ℝ) := x^(m+2)/((m:ℝ)+2)

private lemma der_rem (m:ℕ) (x:ℝ) : HasDerivAt (remTerm m) (x^(m+1)) x := by
  unfold remTerm
  convert ((hasDerivAt_id' x).pow (m+2)).div_const ((m:ℝ)+2) using 1
  simp only [Nat.cast_add,Nat.cast_ofNat,mul_one,show m+2-1=m+1 by omega]
  field_simp

private lemma der_pair {b:ℝ} (hb:1/3 ≤ b) (hb':b ≤ 2/5) :
    0 ≤ phase b ∧ phase b ≤ 1/2 ∧
    HasDerivAt phase (1/b^2) b ∧ HasDerivAt vol (vprime (phase b)*(1/b^2)) b := by
  have hp : 0 < b := by linarith
  have h1 : 0 < 1-b := by linarith
  have lo : 1/b ≤ 3 := (div_le_iff₀ hp).mpr (by linarith)
  have hi : 5/2 ≤ 1/b := (le_div_iff₀ hp).mpr (by linarith)
  refine ⟨by unfold phase;linarith,by unfold phase;linarith,?_,?_⟩
  · unfold phase
    convert (((hasDerivAt_const b (1:ℝ)).div (hasDerivAt_id' b) hp.ne').const_sub 3) using 1
    simp
    ring
  · have h : 2-phase b = (1-b)/b := by unfold phase;field_simp;ring
    unfold vprime
    rw [h,show -Real.log (1-phase b)/((1-b)/b)*(1/b^2) =
      -Real.log (1-phase b)/(b*(1-b)) by field_simp]
    exact volume_deriv hb (by linarith)

theorem compare {b:ℝ} (hb:1/3 ≤ b) (hb':b ≤ 2/5) {m:ℕ} (hm:1 ≤ m) :
    poly m (3-1/b) ≤ vol b ∧
    vol b ≤ poly m (3-1/b)+(3-1/b)^(m+2)/((m:ℝ)+2) := by
  have h0 : phase (1/3) = 0 := by norm_num [phase]
  constructor
  · have h := incr (f:=fun x => vol x-poly m (phase x)) hb (by
      intro x hx
      obtain ⟨h,h',ht,hv⟩ := der_pair hx.1 (hx.2.trans hb')
      refine ⟨_,?_,hv.sub ((der_poly m _).comp x ht)⟩
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (rate h h' hm).1 (by positivity)))
    rw [h0,volume_zero,poly_zero,sub_zero,sub_nonneg] at h
    exact h
  · have h := incr (f:=fun x => poly m (phase x)+remTerm m (phase x)-vol x) hb (by
      intro x hx
      obtain ⟨h,h',ht,hv⟩ := der_pair hx.1 (hx.2.trans hb')
      refine ⟨_,?_,(((der_poly m _).add (der_rem m _)).comp x ht).sub hv⟩
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right (rate h h' hm).2 (by positivity)))
    rw [h0,volume_zero,poly_zero,show remTerm m 0=0 by simp [remTerm],add_zero,
      sub_zero,sub_nonneg] at h
    exact h

theorem shift {b δ:ℝ} (hb:1/3 ≤ b) (hb':b ≤ 2/5) (hd:0<δ) (hd':δ ≤ 1/100) :
    vol (b+δ) ≤ vol b + 20*δ := by
  have h := incr (f:=fun x => 20*x-vol x) (show b ≤ b+δ by linarith) (by
    intro x hx
    have lo : 1/3 ≤ x := hb.trans hx.1
    have hi : x ≤ 41/100 := by linarith [hx.2]
    have hp : 0 < x := by linarith
    have h1 : 0 < 1-x := by linarith
    have ht : 1/3 ≤ 1-(3-1/x) := by
      have ht' : 7/3 ≤ 1/x := (le_div_iff₀ hp).mpr (by linarith)
      linarith
    refine ⟨_,?_,((hasDerivAt_id' x).const_mul (20:ℝ)).sub (volume_deriv lo hi)⟩
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1-(3-1/x)))
    rw [Real.log_inv] at hl
    have hu : (1-(3-1/x))⁻¹ ≤ 3 := by
      rw [←one_div,div_le_iff₀ (by linarith : 0 < 1-(3-1/x))]
      linarith
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul lo (show (59:ℝ)/100 ≤ 1-x by linarith) (by norm_num) hp.le])
  linarith
