import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CharacteristicQuantization.lean
section
open scoped BigOperators
namespace Green17.CharacteristicQuantization
open Classical
variable {Ω : Type*} [Fintype Ω]

noncomputable def clip (M : ℝ) (z : ℂ) : ℂ := if ‖z‖ ≤ M then z else 0

noncomputable def corr (w : Ω → ℝ) (R V : Ω → ℂ) : ℂ :=
  ∑ x, (w x : ℂ) * R x * star (V x)

noncomputable def energy (w : Ω → ℝ) (V : Ω → ℂ) : ℝ :=
  ∑ x, w x * ‖V x‖^2

theorem clip_norm_le (M : ℝ) (z : ℂ) : ‖clip M z‖ ≤ ‖z‖ := by
  unfold clip
  split <;> simp

theorem clip_norm_bound (M : ℝ) (hM : 0 ≤ M) (z : ℂ) : ‖clip M z‖ ≤ M := by
  unfold clip
  split <;> simp_all

theorem clip_error_le (M : ℝ) (hM : 0 < M) (z : ℂ) :
    ‖z - clip M z‖ ≤ ‖z‖^2/M := by
  unfold clip
  split_ifs with hz
  · simp
    positivity
  · rw [sub_zero,le_div_iff₀ hM,pow_two]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hz) (norm_nonneg _)

theorem corr_error_le (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (R V U : Ω → ℂ) :
    ‖corr w R V - corr w R U‖ ≤ ∑ x, w x * ‖R x‖ * ‖V x-U x‖ := by
  unfold corr
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_eq ?_
  apply Finset.sum_congr rfl
  intro x _
  rw [← mul_sub, ← star_sub, Complex.norm_mul, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hw x), Complex.star_def, Complex.norm_conj]

 
theorem corr_clip_error (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x) (R V : Ω → ℂ)
    (B M : ℝ) (hB : 0 ≤ B) (hR : ∀ x, ‖R x‖ ≤ B) (hM : 0 < M)
    (hV : energy w V ≤ 1) :
    ‖corr w R V - corr w R (fun x => clip M (V x))‖ ≤ B/M := by
  refine (corr_error_le w hw R V _).trans ?_
  calc
    _ ≤ ∑ x, w x * B * (‖V x‖^2/M) := by
      apply Finset.sum_le_sum
      intro x _
      rw [mul_assoc,mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hR x) (clip_error_le M hM (V x)) (norm_nonneg _) hB) (hw x)
    _ = (B/M) * energy w V := by
      unfold energy
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hV (div_nonneg hB hM.le)).trans_eq (mul_one _)

noncomputable def bin (q : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re/q⌋,⌊z.im/q⌋)

noncomputable def binValue (q : ℝ) (ij : ℤ × ℤ) : ℂ :=
  ⟨q*(ij.1 : ℝ),q*(ij.2 : ℝ)⟩

noncomputable def bins (M q : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌊-M/q⌋ ⌊M/q⌋ ×ˢ Finset.Icc ⌊-M/q⌋ ⌊M/q⌋

theorem bins_card (M q : ℝ) :
    (bins M q).card = (⌊M/q⌋ + 1 - ⌊-M/q⌋).toNat^2 := by
  rw [bins,Finset.card_product,Int.card_Icc,pow_two]

theorem bin_mem (M q : ℝ) (hq : 0 < q) (z : ℂ) (hz : ‖z‖ ≤ M) : bin q z ∈ bins M q := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right hr.1 hq.le),
        Int.floor_mono (div_le_div_of_nonneg_right hr.2 hq.le)⟩,
    Finset.mem_Icc.mpr
      ⟨Int.floor_mono (div_le_div_of_nonneg_right hi.1 hq.le),
        Int.floor_mono (div_le_div_of_nonneg_right hi.2 hq.le)⟩⟩

theorem coord_round_error (q u : ℝ) (hq : 0 < q) : |u-q*(⌊u/q⌋ : ℤ)| ≤ q := by
  have hh : q*(⌊u/q⌋ : ℤ) ≤ u := by
    rw [mul_comm]
    exact (le_div_iff₀ hq).mp (Int.floor_le _)
  have hs := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one (u/q))
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  nlinarith

theorem quantize_error (q : ℝ) (hq : 0 < q) (z : ℂ) :
    ‖z-binValue q (bin q z)‖ ≤ 2*q := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |z.re-q*(⌊z.re/q⌋ : ℤ)| + |z.im-q*(⌊z.im/q⌋ : ℤ)| ≤ _
  linarith [coord_round_error q z.re hq,coord_round_error q z.im hq]

 
theorem exists_quantized_witness (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hw1 : ∑ x, w x = 1) (R V : Ω → ℂ) (B M q : ℝ)
    (hB : 0 ≤ B) (hR : ∀ x, ‖R x‖ ≤ B) (hM : 0 < M)
    (hq : 0 < q) (hq1 : q ≤ 1/2) (hV : energy w V ≤ 1) :
    ∃ b : Ω → ℤ × ℤ, (∀ x, b x ∈ bins M q) ∧
      (∀ x, ‖clip M (V x)-binValue q (b x)‖ ≤ 2*q) ∧
      energy w (fun x => binValue q (b x)) ≤ 4 ∧
      ‖corr w R V - corr w R (fun x => binValue q (b x))‖ ≤ B/M+2*B*q := by
  let W (x : Ω) := clip M (V x)
  let b (x : Ω) := bin q (W x)
  let Q (x : Ω) := binValue q (b x)
  have hqu (x : Ω) : ‖W x-Q x‖ ≤ 2*q := quantize_error q hq _
  refine ⟨b,fun x => bin_mem M q hq _ (clip_norm_bound M hM.le _),hqu,?_,?_⟩
  · change energy w Q ≤ 4
    have hqW (x : Ω) : ‖Q x‖ ≤ ‖W x‖ + 1 := by
      have h := norm_add_le (W x) (Q x-W x)
      rw [show W x+(Q x-W x)=Q x by ring,norm_sub_rev] at h
      linarith [hqu x]
    have hpt (x : Ω) : ‖Q x‖^2 ≤ 2*‖V x‖^2+2 := by
      have he := (hqW x).trans (add_le_add_left (clip_norm_le M (V x)) 1)
      have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
      nlinarith [sq_nonneg (‖V x‖-1)]
    calc
      _ ≤ ∑ x, w x * (2*‖V x‖^2+2) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hpt x) (hw x)
      _ = 2*energy w V + 2 := by
        unfold energy
        conv_rhs => rhs; rw [show (2 : ℝ) = (∑ x, w x) * 2 by rw [hw1,one_mul], Finset.sum_mul]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by linarith
  · change ‖corr w R V - corr w R Q‖ ≤ _
    have ha := norm_add_le (corr w R V-corr w R W) (corr w R W-corr w R Q)
    rw [show (corr w R V-corr w R W)+(corr w R W-corr w R Q) =
        corr w R V-corr w R Q by ring] at ha
    refine ha.trans (add_le_add (corr_clip_error w hw R V B M hB hR hM hV) ?_)
    refine (corr_error_le w hw R W Q).trans ?_
    calc
      _ ≤ ∑ x, w x * (2*B*q) := by
        apply Finset.sum_le_sum
        intro x _
        rw [mul_assoc,show 2*B*q = B*(2*q) by ring]
        apply mul_le_mul_of_nonneg_left _ (hw x)
        exact mul_le_mul (hR x) (hqu x) (norm_nonneg _) hB
      _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]

end Green17.CharacteristicQuantization
end

-- Green17/ShiftedCharacteristicQuantization.lean
section
open scoped BigOperators
namespace Green17.CharacteristicQuantization
open Classical

noncomputable def shiftedBin (o₁ o₂ q : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊(z.re-o₁)/q⌋,⌊(z.im-o₂)/q⌋)

noncomputable def shiftedBins (M o₁ o₂ q : ℝ) : Finset (ℤ × ℤ) :=
  Finset.Icc ⌊(-M-o₁)/q⌋ ⌊(M-o₁)/q⌋ ×ˢ Finset.Icc ⌊(-M-o₂)/q⌋ ⌊(M-o₂)/q⌋

noncomputable def shiftedValue (o₁ o₂ q : ℝ) (j : Option (ℤ × ℤ)) : ℂ :=
  match j with
  | none => 0
  | some ij => ⟨o₁+q*(ij.1 : ℝ),o₂+q*(ij.2 : ℝ)⟩

noncomputable def shiftedLabel (M o₁ o₂ q : ℝ) (z : ℂ) : Option (ℤ × ℤ) :=
  if ‖z‖ ≤ M then some (shiftedBin o₁ o₂ q z) else none

theorem shiftedBins_card (M o₁ o₂ q : ℝ) :
    (shiftedBins M o₁ o₂ q).card =
      (⌊(M-o₁)/q⌋+1-⌊(-M-o₁)/q⌋).toNat * (⌊(M-o₂)/q⌋+1-⌊(-M-o₂)/q⌋).toNat := by
  rw [shiftedBins,Finset.card_product,Int.card_Icc,Int.card_Icc]

theorem shiftedBin_mem (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) (hz : ‖z‖ ≤ M) :
    shiftedBin o₁ o₂ q z ∈ shiftedBins M o₁ o₂ q := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hi := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hr.1 _) hq.le),
      Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hr.2 _) hq.le)⟩,
    Finset.mem_Icc.mpr
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hi.1 _) hq.le),
      Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hi.2 _) hq.le)⟩⟩

noncomputable def shiftedFiniteLabel (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    Option ↥(shiftedBins M o₁ o₂ q) :=
  if h : ‖z‖ ≤ M then some ⟨shiftedBin o₁ o₂ q z,shiftedBin_mem M o₁ o₂ q hq z h⟩ else none

theorem shiftedFiniteLabel_val (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    (shiftedFiniteLabel M o₁ o₂ q hq z).map Subtype.val = shiftedLabel M o₁ o₂ q z := by
  by_cases h : ‖z‖ ≤ M <;> simp [shiftedFiniteLabel,shiftedLabel,h]

theorem shifted_approximation (M o₁ o₂ q : ℝ) (hq : 0 < q) (z : ℂ) :
    ‖clip M z - shiftedValue o₁ o₂ q (shiftedLabel M o₁ o₂ q z)‖ ≤ 2*q := by
  by_cases hz : ‖z‖ ≤ M
  · simp only [clip,shiftedLabel,hz,ite_true,shiftedValue]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |z.re-(o₁+q*(⌊(z.re-o₁)/q⌋ : ℤ))| +
      |z.im-(o₂+q*(⌊(z.im-o₂)/q⌋ : ℤ))| ≤ _
    rw [sub_add_eq_sub_sub,sub_add_eq_sub_sub]
    linarith [coord_round_error q (z.re-o₁) hq,coord_round_error q (z.im-o₂) hq]
  · simp [clip,shiftedLabel,hz,shiftedValue,hq.le]

 
theorem shifted_quantized_witness {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (hw : ∀ x, 0 ≤ w x) (hw1 : ∑ x, w x = 1) (R V : Ω → ℂ)
    (B M o₁ o₂ q : ℝ) (hB : 0 ≤ B) (hR : ∀ x, ‖R x‖ ≤ B) (hM : 0 < M)
    (hq : 0 < q) (hq1 : q ≤ 1/2) (hV : energy w V ≤ 1) :
    let b (x : Ω) := shiftedFiniteLabel M o₁ o₂ q hq (V x)
    let Q (x : Ω) := shiftedValue o₁ o₂ q ((b x).map Subtype.val)
    (∀ x, ‖clip M (V x)-Q x‖ ≤ 2*q) ∧ energy w Q ≤ 4 ∧
      ‖corr w R V-corr w R Q‖ ≤ B/M+2*B*q := by
  dsimp only
  let W (x : Ω) := clip M (V x)
  let Q (x : Ω) := shiftedValue o₁ o₂ q ((shiftedFiniteLabel M o₁ o₂ q hq (V x)).map Subtype.val)
  have hqu (x : Ω) : ‖W x-Q x‖ ≤ 2*q := by
    unfold W Q
    rw [shiftedFiniteLabel_val]
    exact shifted_approximation M o₁ o₂ q hq (V x)
  refine ⟨hqu,?_,?_⟩
  · change energy w Q ≤ 4
    have hqW (x : Ω) : ‖Q x‖ ≤ ‖W x‖ + 1 := by
      have h := norm_add_le (W x) (Q x-W x)
      rw [show W x+(Q x-W x)=Q x by ring,norm_sub_rev] at h
      linarith [hqu x]
    have hpt (x : Ω) : ‖Q x‖^2 ≤ 2*‖V x‖^2+2 := by
      have he := (hqW x).trans (add_le_add_left (clip_norm_le M (V x)) 1)
      have he2 := pow_le_pow_left₀ (norm_nonneg _) he 2
      nlinarith [sq_nonneg (‖V x‖-1)]
    calc
      _ ≤ ∑ x, w x * (2*‖V x‖^2+2) := Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (hpt x) (hw x)
      _ = 2*energy w V + 2 := by
        unfold energy
        conv_rhs => rhs; rw [show (2 : ℝ) = (∑ x, w x) * 2 by rw [hw1,one_mul], Finset.sum_mul]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := by linarith
  · change ‖corr w R V-corr w R Q‖ ≤ _
    have ha := norm_add_le (corr w R V-corr w R W) (corr w R W-corr w R Q)
    rw [show (corr w R V-corr w R W)+(corr w R W-corr w R Q) =
      corr w R V-corr w R Q by ring] at ha
    refine ha.trans (add_le_add (corr_clip_error w hw R V B M hB hR hM hV) ?_)
    refine (corr_error_le w hw R W Q).trans ?_
    calc
      _ ≤ ∑ x, w x * (2*B*q) := by
        apply Finset.sum_le_sum
        intro x _
        rw [mul_assoc,show 2*B*q = B*(2*q) by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hR x) (hqu x) (norm_nonneg _) hB) (hw x)
      _ = _ := by rw [← Finset.sum_mul,hw1,one_mul]

end Green17.CharacteristicQuantization
end
