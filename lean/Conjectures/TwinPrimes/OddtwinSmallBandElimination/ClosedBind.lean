import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedCut
import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedSwitchFar
import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedModel
import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedSwitchNarrow
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Emp

namespace SmallBandClosed
open Hat SmallBandSelected Finset EightSecondProof
open DswCubicOT DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned
open scoped Classical
noncomputable section

private def lower (φ : ℝ → ℝ) (κ : ℝ) := sel φ (1/2 - κ^256)

private def rim (φ : ℝ → ℝ) (κ : ℝ) :=
  sel (fun t => if 1/2 - κ^256 < t then φ t else 0) (1/2)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma rim_support (φ : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ)
    (h : rim φ κ n m ≠ 0) : ∃ S : Finset ↥(mLabels m),
      1/2 - κ^256 < mass n m S ∧ mass n m S ≤ 1/2 := by
  by_contra hs
  apply h
  unfold rim sel
  apply sum_eq_zero
  intro S _
  split
  next ht =>
    dsimp only
    rw [ite_eq_right (show ¬ 1/2 - κ^256 < mass n m S from
      fun hu => hs ⟨S, hu, ht⟩), mul_zero]
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma split_sel (φ : ℝ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :
    lower φ κ n m + rim φ κ n m = sel φ (1/2) n m := by
  unfold lower rim sel
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  have hk : 0 ≤ κ^256 := by positivity
  by_cases hl : mass n m S ≤ 1/2 - κ^256
  · have hu : mass n m S ≤ 1/2 := by linarith
    simp only [hl, hu, not_lt.mpr hl, ↓reduceIte, mul_zero, add_zero]
  · simp only [hl, lt_of_not_ge hl, ↓reduceIte, zero_add]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma split_emp {F : Type} [Field F] [Fintype F] (φ : ℝ → ℝ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (g : Multiset ℕ → ℝ) :
    emp κ n s h (lower φ κ n) g + emp κ n s h (rim φ κ n) g =
      emp κ n s h (sel φ (1/2) n) g := by
  unfold emp
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [ite_add_ite, ← add_mul, split_sel, zero_add]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma far_dir (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g φ : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1) :
    Vanish (F:=F) (fun κ n s h =>
      dir (κ^512) n s h (lower φ κ n) (restricted I g κ n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hv := far hq φ hp (restricted I g) (restricted_bound I g hg)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ hkκ] with n hn s h hh
  have he (f g : Multiset ℕ → ℝ) :
      emp (κ^512) n s h f g = empiricalPairMeasure F (κ^512) n s h f g :=
    BoxUnsigned.emp_eq _ _ _ _ f g
  have hm (f : Multiset ℕ → ℝ) : model (κ^512) n f = modelMeasure (κ^512) n f := by
    unfold model modelMeasure lambdaWeight
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp [roughPartitions, Nat.Partition.restricted, Hat.y, roughCutoff]
  have hs : lower φ κ n = unsignedMarkType n (1/2-κ^256) φ := by
    funext m
    unfold lower sel unsignedMarkType
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  unfold dir
  rw [he, hm, hm, hs]
  exact hn s h ((BoxUnsigned.good_iff n s h).mp hh)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma lower_emp (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g φ : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19/40 → φ t = 0) :
    Vanish (F:=F) (fun κ n s h => emp κ n s h (lower φ κ n) (raw I g n)) := by
  have hv := far_dir F h2 I g φ hg hp
  have hc := SmallBandClosed.cut F h2 I g hI hg (lower φ) (fun κ => sel_bound φ hp _)
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨k₁, hk₁, H₁⟩ := hv _ h3
  obtain ⟨k₂, hk₂, H₂⟩ := hc _ h3
  obtain ⟨k₃, hk₃, H₃⟩ := SmallBandClosed.model_small I g φ hI hg hp hp0 _ (lt_min h3 zero_lt_one)
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
  obtain ⟨ha, hb⟩ := le_min_iff.mp hkκ
  obtain ⟨hb, hd⟩ := le_min_iff.mp hb
  filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
  obtain ⟨hm, _, hl, he⟩ := hn₃
  have hprod : |model (κ^512) n (lower φ κ n) * model (κ^512) n (restricted I g κ n)| ≤ ε/3 := by
    rw [abs_mul, he]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm.trans (min_le_right _ _))).trans
      (hl.trans (min_le_left _ _))
  have h₁ := hn₁ s h hh
  unfold dir at h₁
  have h₂ := hn₂ s h hh
  rw [abs_le] at h₁ h₂ hprod ⊢
  constructor <;> linarith only [h₁, h₂, hprod]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
theorem switch (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g φ : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19/40 → φ t = 0) :
    Vanish (F:=F) (fun κ n s h => D κ n s h (raw I g n) (sel φ (1/2) n)) := by
  have hr := narrow F h2 (rim φ) (raw I g)
    (fun κ => sel_bound (fun t => if 1/2 - κ^256 < t then φ t else 0)
      (fun t => by split; exact hp t; norm_num) (1/2))
    (raw_bound I g hg) (rim_support φ)
  have hl := lower_emp F h2 I g φ hI hg hp hp0
  have hv : Vanish (F:=F) (fun κ n s h => emp κ n s h (sel φ (1/2) n) (raw I g n)) := by
    have ha := Hat.van_add hl hr
    simp only [split_emp] at ha
    exact ha
  have hv' := Hat.van_flip F h2 _ _ hv
  intro ε hε
  obtain ⟨k₁, hk₁, H₁⟩ := hv _ (half_pos hε)
  obtain ⟨k₂, hk₂, H₂⟩ := hv' _ (half_pos hε)
  obtain ⟨k₃, hk₃, H₃⟩ := SmallBandClosed.model_small I g φ hI hg hp hp0 _ (lt_min (half_pos hε) zero_lt_one)
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
  obtain ⟨ha, hb⟩ := le_min_iff.mp hkκ
  obtain ⟨hb, hd⟩ := le_min_iff.mp hb
  filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
  obtain ⟨hm, hs, _, _⟩ := hn₃
  have hprod : |model κ n (raw I g n) * model κ n (sel φ (1/2) n)| ≤ ε/2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hs.trans (min_le_right _ _))).trans
      (hm.trans (min_le_left _ _))
  have h₁ := hn₁ s h hh
  have h₂ := hn₂ s h hh
  unfold D dir
  rw [abs_le] at h₁ h₂ hprod ⊢
  constructor <;> linarith only [h₁, h₂, hprod]

end
end SmallBandClosed
