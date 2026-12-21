import Conjectures.Goldbach.FctBalanced.Compare

/-
SPDX-License-Identifier: Apache-2.0
Explicit readings of the two adjacent bands. The overlapped reading at 2
uses the simultaneous first and second jet columns of OrderTriple.Column.
-/
noncomputable section
namespace SquareProfile
open OrderTriple OrderTriple.Column Real MeasureTheory
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open Spectral Jets
open scoped Classical Matrix

def income (s w c d : ℝ) :=
  cut 1 2 w d + cut 1 2 w (2*c-d) + cut 2 3 w c -
    (log 2 + (log 3 - log 2)/2 + s)*w

theorem income_eq (s w c d : ℝ) (hd : d ≤ c) :
    income s w c d = amount 1 2 (two w c d) + amount 2 3 (one w c) - s*w := by
  have hv : amount 1 2 (two w c d) = cut 1 2 w d + cut 1 2 w (2*c-d) - log 2*w := by
    have hi (x : ℝ) : IntervalIntegrable (fun t => min w (x * exp (-t))) volume (log 1) (log 2) :=
      Continuous.intervalIntegrable (by fun_prop) ..
    rw [amount,cut,cut,← intervalIntegral.integral_add (hi _) (hi _),
      show log 2 * w = ∫ _t in log 1..log 2, w by simp,
      ← intervalIntegral.integral_sub ((hi _).add (hi _)) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [two, sub_mul]
    have h := mul_le_mul_of_nonneg_right hd (exp_pos (-t)).le
    grind
  have hu : amount 2 3 (one w c) = cut 2 3 w c - (log 3 - log 2)*(w/2) := by
    have hi : Continuous fun t => min w (c * exp (-t)) := by fun_prop
    rw [amount,cut, show (log 3 - log 2)*(w/2) = ∫ _t in log 2..log 3, w/2 by
        rw [intervalIntegral.integral_const, smul_eq_mul],
      ← intervalIntegral.integral_sub (hi.intervalIntegrable ..) intervalIntegrable_const]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [one]
    grind
  rw [hv,hu,income]
  ring

lemma scaling (s w d c : ℝ) (hc : 0 ≤ c) :
    income s (c*w) c (c*d) = c * income s w 1 d := by
  unfold income
  rw [show 2*c-c*d=c*(2*1-d) by ring,cut_smul _ _ _ _ hc,cut_smul _ _ _ _ hc,
    show cut 2 3 (c*w) c = c * cut 2 3 w 1 by
      simpa only [mul_one] using cut_smul 2 3 w 1 hc]
  ring

variable {p : Nat.Primes} {t : PadicAlgCl p.val} {g g' c d s w : ℝ}

def Chart (t : PadicAlgCl p.val) (s c d : ℝ) : Prop :=
  ∃ A : Flag, Shape.square.penalty A = s ∧ A.pivot (row t) ≠ 0 ∧
    JBound (A.slope (row t)) c d

lemma Gain.mono (h : Gain p t g) (e : g' ≤ g) : Gain p t g' := by
  obtain ⟨w,A,hw,hp,hv,h⟩ := h
  refine ⟨w,A,hw,hp,hv,fun F => ?_⟩
  have he := add_le_add_left (mul_le_mul_of_nonneg_left e (Energy.mass_posGP .D).le)
    (Shape.square.penalty A*w)
  cases h F with
  | iso hf hh hg => exact .iso hf hh (he.trans hg)
  | dyad hp hf hh hg => exact .dyad hp hf hh (he.trans hg)

lemma Net.mono (h : Net p t g) (e : g' ≤ g) : Net p t g' :=
  Gain.mono h (add_le_add_left e _)

lemma Chart.iso (h : Chart t s c d) (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w)
    (hg : 7/6*g ≤ income s w c d) : Gain p t g := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  refine ⟨w,A,hw,hp,hj.val.mono hc,fun F => .iso
    (two_seg F hj.val.coe (deriv_val F hj) hc hw _ _) (one_seg F hj.val.coe _ _ _) ?_⟩
  rw [income_eq _ _ _ _ hd] at hg
  rw [Energy.R_val]
  exact le_sub_iff_add_le.mp hg

lemma Chart.rate {a b : ℝ} (h : Chart t s c d) (hc : 0 ≤ c)
    (ha : a ≤ 1) (hd : c*a ≤ d) (hw : 0 ≤ w) (hg : 7/6*b ≤ income s w 1 a) :
    Gain p t (c*b) := by
  have hh : Chart t s c (c*a) := by
    obtain ⟨A,he,hp,hj⟩ := h
    exact ⟨A,he,hp,hj.mono le_rfl hd⟩
  refine hh.iso hc (mul_le_of_le_one_right hc ha) (mul_nonneg hc hw) ?_
  rw [scaling _ _ _ _ hc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg hc

lemma Chart.loss (h : Chart t s c d) (hc : 0 ≤ c) (hd : d ≤ 0) :
    Gain p t (3/7*d) := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  have hj' := hj.mono hc (show -(-d) ≤ d by linarith)
  refine ⟨0,A,le_rfl,hp,hj'.val,fun F => .iso
    (two_seg F hj'.val.coe (deriv_val F hj') le_rfl le_rfl _ _)
    (one_seg F hj'.val.coe _ _ _) ?_⟩
  rw [Energy.R_val,amount,zero_two (by norm_num) (by norm_num) (neg_nonneg.mpr hd)]
  simp [amount,one]
  linarith

lemma Chart.dyad (h : Chart t s c d) (hp' : p.val = 2) (hc : 0 ≤ c)
    (hg : 7/6*g ≤ joint (1/2) 0 c d * (1-((3:ℝ)/2)⁻¹) + min 0 d * (((3:ℝ)/2)⁻¹-2⁻¹)) :
    Gain p t g := by
  obtain ⟨A,rfl,hp,hj⟩ := h
  refine ⟨0,A,le_rfl,hp,hj.val.mono hc,fun F => ?_⟩
  obtain ⟨δ,hδ,he⟩ := choose_deriv F (deriv_val F hj) c
  have hd := joint_seg F hj.val.coe he hδ le_rfl (by simpa using hc : 2*0 ≤ c)
    (a:=1) (b:=3/2) (by norm_num) (by norm_num) (by norm_num)
  rw [show (p.val:ℝ) = 2 by exact_mod_cast hp'] at hd
  have hu : Segment (Two F ((A.slope (row t) : PadicAlgCl p.val) : ℂ_[p])) 0 (3/2) 2
      (two 0 0 (-(-min 0 d))) :=
    two_seg F (hj.val.mono hc).coe ((deriv_val F hj).mono (by simp))
      le_rfl le_rfl _ _
  refine .dyad hp' hd hu ?_
  rw [Energy.R_val,mul_zero,add_zero,amount,amount,zero_two (by norm_num) (by norm_num)
    (neg_nonneg.mpr (min_le_left _ _)),neg_neg]
  exact hg.trans_eq (by rw [← jointF_zero (by norm_num : (0:ℝ) < 3/2)]; rfl)

end SquareProfile
end
