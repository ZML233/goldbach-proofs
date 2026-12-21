import Conjectures.TwinPrimes.OddtwinLowUnsignedCounts.Moving
import Conjectures.TwinPrimes.OddtwinLowUnsignedCounts.Fast
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Emp

namespace MovingLow
open DswCubicOT DswCubicOT.Mark DswCubicOT.Char3ClosureAssembly DswCubicOT.WeightedBox
open DswCubicOT.Char3UnsignedClosure DswCubicOT.RoughDiscrepancy
open Hat Finset Filter
open scoped Classical
noncomputable section

def restricted (c κ : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  if ∀ j ∈ m, Hat.y κ n < j then RemainderModel.low c n m else 0

lemma model_eq (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :
    Hat.model κ n f = modelMeasure κ n f := by
  unfold Hat.model modelMeasure lambdaWeight
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp [roughPartitions, Nat.Partition.restricted, Hat.y, roughCutoff]

lemma model_bound {κ : ℝ} (hk : 0 < κ) (hk1 : κ < 1) {n : ℕ} (hn : 0 < n)
    (T : Multiset ℕ → ℝ) (hb : ∀ m, |T m| ≤ 2^m.card) :
    |modelMeasure κ n T| ≤ 3 * (κ⁻¹)^2 := by
  have h : |modelMeasure κ n T| ≤ modelMeasure κ n (fun m => (2:ℝ)^m.card) := by
    unfold modelMeasure
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
    have hp : 0 ≤ lambdaWeight n p := by unfold lambdaWeight; positivity
    change |lambdaWeight n p * T p.parts| ≤ lambdaWeight n p * 2^p.parts.card
    rw [abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hb _) hp
  refine (h.trans (modelMeasure_two_pow_le hk hk1 hn)).trans ?_
  have hκ : 1 / κ ≤ 1 / κ ^ 2 := by
    rw [div_le_div_iff₀ hk (pow_pos hk 2)]; nlinarith
  rw [inv_pow,← one_div,show 2 / κ = 2 * (1 / κ) by ring]
  linarith only [hκ]

lemma model_small (c : ℝ) (hc : 0 < c) (T : ℕ → Multiset ℕ → ℝ)
    (hT : ∀ n m, |T n m| ≤ 2^m.card) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, |Hat.model κ n (T n) * Hat.model κ n (RemainderModel.low c n)| ≤ ε := by
  intro ε he
  obtain ⟨k,hk,H⟩ := RemainderModel.lm_fast 2 hc (show 0 < ε/3 by positivity)
  refine ⟨min k (1/2), by positivity, fun κ hk0 hle => ?_⟩
  have hk1 : κ < 1 := lt_of_le_of_lt (hle.trans (min_le_right _ _)) (by norm_num)
  filter_upwards [H κ hk0 (hle.trans (min_le_left _ _)),eventually_ge_atTop 1] with n h hn
  rw [abs_mul,model_eq]
  refine (mul_le_mul_of_nonneg_right (model_bound hk0 hk1 hn _ (hT n)) (abs_nonneg _)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3)).trans (by linarith)

lemma restricted_eq (c κ ρ : ℝ) (hr : ρ ≤ κ) (n : ℕ) :
    modelMeasure ρ n (restricted c κ n) =
      RemainderModel.lm c (min ⌊κ*n⌋₊ (n-1)) n := by
  rw [← model_eq]
  have hcut : Hat.y ρ n ≤ Hat.y κ n :=
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg n))) le_rfl
  unfold Hat.model RemainderModel.lm
  rw [Finset.sum_filter,Finset.sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold restricted
  by_cases h : ∀ j ∈ p.parts, Hat.y κ n < j
  · have h' : ∀ j ∈ p.parts, Hat.y ρ n < j := fun j hj => hcut.trans_lt (h j hj)
    rw [ite_eq_left h',ite_eq_left h]
    unfold Hat.y at h
    rw [ite_eq_left h]
    try rfl
  · rw [ite_eq_right h,mul_zero,ite_self]
    unfold Hat.y at h
    rw [ite_eq_right h]

lemma mark_bound (n : ℕ) (b : ℝ) (φ : Multiset ℕ → ℝ) (hp : ∀ m, |φ m| ≤ 1)
    (m : Multiset ℕ) : |multiMark n b φ m| ≤ 2^m.card := by
  unfold multiMark
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun S _ => ?_).trans_eq ?_
  · split
    · rw [abs_mul,mobiusSign,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact hp _
    · norm_num
  · rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_coe,card_partLabels,
      nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]

lemma low_bound (c : ℝ) (hc : 0 < c) (n : ℕ) (m : Multiset ℕ) :
    |RemainderModel.low c n m| ≤ (c+1)*2^m.card := by
  unfold RemainderModel.low
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => c+1) fun S _ => ?_).trans_eq ?_
  · dsimp only
    split
    next h =>
      obtain ⟨hl,hu⟩ := h
      rw [ite_eq_right (by intro h; linarith),one_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,abs_le]
      constructor <;> linarith
    · rw [abs_zero]; positivity
  · have h := congrArg Multiset.card (TPLowSq.stored m)
    simp only [Multiset.card_map,Finset.card_val,card_univ] at h
    rw [sum_const,card_univ,Fintype.card_finset,h,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
theorem far (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (φ : ℝ → ℕ → Multiset ℕ → ℝ)
    (hφ : ∀ κ n m, |φ κ n m| ≤ 1) :
    Hat.Vanish (F:=F) (fun κ n s h => Hat.emp (κ^512) n s h
      (multiMark n (1/2-κ^256) (φ κ n)) (restricted c κ n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hv := vanishes_moving hq (C := c+1) (by positivity) φ (fun t _ _ => hφ t)
    (restricted c) (fun t _ _ n _ m _ _ => by
      unfold restricted
      split
      · exact low_bound c hc n m
      · rw [abs_zero]; positivity)
  intro ε he
  obtain ⟨k,hk,H⟩ := hv (ε/2) (by positivity)
  obtain ⟨k',hk',H'⟩ := RemainderModel.lm_fast 1024 hc (show 0 < ε/6 by positivity)
  refine ⟨min (min k k') (1/2), by positivity, fun κ hk0 hle => ?_⟩
  have hk1 : κ < 1 := lt_of_le_of_lt (hle.trans (min_le_right _ _)) (by norm_num)
  have hr : κ^512 ≤ κ := pow_le_of_le_one hk0.le hk1.le (by decide)
  have h1 := hle.trans (min_le_left _ _)
  filter_upwards [H κ hk0 (h1.trans (min_le_left _ _)),H' κ hk0 (h1.trans (min_le_right _ _)),
    eventually_ge_atTop 1] with n hd hm hn s h hh
  have h₁ := hd s h ((BoxUnsigned.good_iff n s h).mp hh)
  dsimp only [directedRoughDiscrepancy] at h₁
  have h₂ : |modelMeasure (κ^512) n (multiMark n (1/2-κ^256) (φ κ n)) *
      modelMeasure (κ^512) n (restricted c κ n)| ≤ ε/2 := by
    rw [abs_mul,restricted_eq c κ _ hr]
    refine (mul_le_mul_of_nonneg_right (model_bound (pow_pos hk0 512) (hr.trans_lt hk1) hn _
      (mark_bound n _ _ (hφ κ n))) (abs_nonneg _)).trans ?_
    rw [mul_assoc,← inv_pow,← pow_mul]
    exact (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 3)).trans (by linarith)
  have heq (f g : Multiset ℕ → ℝ) :
      Hat.emp (κ^512) n s h f g = empiricalPairMeasure F (κ^512) n s h f g :=
    BoxUnsigned.emp_eq _ _ _ _ f g
  rw [heq]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
end
end MovingLow
