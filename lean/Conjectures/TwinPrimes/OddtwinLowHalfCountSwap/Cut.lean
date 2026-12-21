import Conjectures.TwinPrimes.OddtwinLowHalfCountSwap.Dual
import Conjectures.TwinPrimes.OddtwinLowHalfCountSwap.Band
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Peel
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear
import Conjectures.Goldbach.DswCubic.ModelDecay

section
/- Adapted from the Apache-2.0 goldbach-proofs file
   OddtwinHalfSelectedSwitch.Compare. Here the left endpoint
   may be zero. The small-degree exclusion uses 4d < 1. -/
namespace ClosedLow
open LowBandAux

open Hat EightSecondProof Finset
open scoped Classical

private lemma Z_W_bound (I : Set ℝ) (g : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |Z (W I g κ) n m| ≤ (2 : ℝ)^m.card := by
  unfold Z
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S : Finset ↥(mLabels m), (1 : ℝ) := by
      refine sum_le_sum fun S _ => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact W_bound I g κ hg n _ S
    _ = (2 : ℝ)^m.card := by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
        nsmul_eq_mul, mul_one]
      norm_cast

private lemma compare_terms (I : Set ℝ) (g : ℝ → ℝ) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (κ K : ℝ) (hk : 0 < κ)
    (hK : ∀ N : ℕ, (8 : ℝ)^N ≤ K → κ * N ≤ 1 / 100)
    (n : ℕ) (f : Multiset ℕ → ℝ) (hf : ∀ m, |f m| ≤ (2 : ℝ)^m.card)
    (x y : Multiset ℕ) :
    |f x * restricted I g κ n y - f x * Z (W I g κ) n y| ≤ 12 * BoxDual.tail K x y := by
  by_cases hy : (8 : ℝ)^y.card ≤ K
  · rw [equal I g κ n y hk (hK _ hy), sub_self, abs_zero]
    unfold BoxDual.tail
    exact mul_nonneg (by norm_num)
      (add_nonneg (by split <;> positivity) (by split <;> positivity))
  have ht : (8 : ℝ)^y.card * 2^x.card ≤ BoxDual.tail K x y := by
    unfold BoxDual.tail
    rw [ite_eq_left (lt_of_not_ge hy)]
    exact le_add_of_nonneg_left (by split <;> positivity)
  have h2 : (2 : ℝ)^y.card ≤ 8^y.card :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hterm (a : ℝ) (ha : |a| ≤ (2 : ℝ)^y.card) :
      |f x * a| ≤ BoxDual.tail K x y := by
    rw [abs_mul, mul_comm]
    exact (mul_le_mul (ha.trans h2) (hf x) (abs_nonneg _) (by positivity)).trans ht
  have ht0 : 0 ≤ BoxDual.tail K x y := le_trans (by positivity) ht
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (hterm _ (restricted_bound I g hg κ n y))
      (hterm _ (Z_W_bound I g hg κ n y))).trans ?_
  linarith only [ht0]

private lemma emp_mon {F : Type} [Field F] [Fintype F]
    (ρ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f u : Multiset ℕ → ℝ) :
    emp ρ n s h f u =
      (n : ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) *
        ∑ X ∈ FqtShort.mon F n,
          let Y := Polynomial.C (s : F) * X + h
          if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
              (∀ j ∈ TubeSieve.shape X, TubeSieve.cutoff ρ n < j) ∧
              (∀ j ∈ TubeSieve.shape Y, TubeSieve.cutoff ρ n < j)
          then f (TubeSieve.shape X) * u (TubeSieve.shape Y) else 0 := by
  dsimp only [Hat.emp]
  rw [show Hat.sing h = TubeSieve.sing h from TubeSieve.series_eq h]
  congr 1
  refine (TubeSieve.mon_sum n (fun X =>
    let Y := Polynomial.C (s : F) * X + h
    if Y.Monic ∧ Y.natDegree = n ∧ Squarefree (X * Y) ∧
        (∀ j ∈ Hat.typ X, Hat.y ρ n < j) ∧ (∀ j ∈ Hat.typ Y, Hat.y ρ n < j)
    then f (Hat.typ X) * u (Hat.typ Y)
    else 0)).trans ?_
  refine Finset.sum_congr rfl fun X _ => ?_
  dsimp only [Hat.typ, TubeSieve.shape, Hat.y, TubeSieve.cutoff]
  exact if_congr Iff.rfl rfl rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1000000 in
lemma compare (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ) (_hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (hf : ∀ κ n m, |f κ n m| ≤ (2 : ℝ)^m.card) :
    Vanish (F := F) (fun κ n s h =>
      emp (κ^512) n s h (f κ n) (restricted I g κ n) -
      emp (κ^512) n s h (f κ n) (Z (W I g κ) n)) := by
  intro ε hε
  obtain ⟨k₁, hk₁, htail⟩ := BoxDual.tail_bound h2 hε
  obtain ⟨k₂, hk₂, hsmall⟩ := LowBandAux.small
  refine ⟨min (min k₁ k₂) 1, lt_min (lt_min hk₁ hk₂) zero_lt_one, fun κ hk hκ => ?_⟩
  have hk1 : κ ≤ k₁ := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hk2 : κ ≤ k₂ := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hk3 : κ ≤ 1 := hκ.trans (min_le_right _ _)
  let ρ := κ ^ 512
  have hρ : ρ ≤ κ := pow_le_of_le_one hk.le hk3 (by decide : (512 : ℕ) ≠ 0)
  filter_upwards [htail ρ (pow_pos hk _) (hρ.trans hk1)] with n hn
  intro s h hh
  have hs : 0 < TubeSieve.sing h := TubeSieve.sing_pos (TubeSieve.parity h2) hh.1
  have hq : 0 < FqtShort.orderF F := FqtShort.order_pos
  have hp : 0 ≤ (n : ℝ)^2 / (FqtShort.orderF F ^ n * TubeSieve.sing h) := by positivity
  rw [emp_mon ρ n s h (f κ n) (restricted I g κ n),
    emp_mon ρ n s h (f κ n) (Z (W I g κ) n), ← mul_sub, abs_mul, abs_of_nonneg hp,
    ← Finset.sum_sub_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hp) (hn s h hh.1 hh.2)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun X _ => ?_)
  dsimp only
  split
  · exact compare_terms I g hg κ _ hk (hsmall κ hk hk2) n (f κ n) (hf κ n) _ _
  · rw [sub_self, abs_zero]

end ClosedLow
end

section
/- Adapted from the Apache-2.0 goldbach-proofs file
   OddtwinHalfSelectedSwitch.Cut and .Mark. Here the left endpoint
   may be zero. The small-degree exclusion uses 4d < 1. -/
namespace ClosedLow
open LowBandAux
open Hat Finset
open scoped Classical
noncomputable section

private def extra (f : ℝ → ℕ → Multiset ℕ → ℝ) (κ : ℝ) (n : ℕ) (m : Multiset ℕ) :=
  if ∀ j ∈ m, Hat.y κ n < j then 0 else f κ n m

private lemma extra_zero (f : ℝ → ℕ → Multiset ℕ → ℝ)
    (κ : ℝ) (hκ : 0 < κ) (hk : κ ≤ 1/100) (n : ℕ) (m : Multiset ℕ)
    (h : ∀ j ∈ m, 1/50 ≤ (j:ℝ)/n) : extra f κ n m = 0 := by
  unfold extra
  apply ite_eq_left
  intro j hj
  have h1 := h _ hj
  have hn : 0 < (n:ℝ) := by
    by_contra! hnot
    have hz := le_antisymm hnot (Nat.cast_nonneg n)
    rw [hz, div_zero] at h1
    norm_num at h1
  have h2 : κ * (n:ℝ) < (j:ℝ) := (lt_div_iff₀ hn).mp (by linarith only [hk, h1])
  exact lt_of_le_of_lt (min_le_left _ _) (Nat.floor_lt (by positivity) |>.mpr h2)

set_option maxHeartbeats 1200000 in
private lemma extra_eq {F : Type} [Field F] [Fintype F] (I : Set ℝ) (g : ℝ → ℝ)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (κ η : ℝ) (hκη : η ≤ κ)
    (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    emp η n s h (f κ n) (restricted I g κ n) - emp κ n s h (f κ n) (raw I g n) =
      emp η n s h (extra f κ n) (restricted I g κ n) := by
  have hcut : Hat.y η n ≤ Hat.y κ n :=
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right
      hκη (Nat.cast_nonneg n))) le_rfl
  have aux (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (x z : Multiset ℕ) :
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y η n < j) ∧ (∀ j ∈ z, Hat.y η n < j)
       then f κ n x * restricted I g κ n z else 0) -
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y κ n < j) ∧ (∀ j ∈ z, Hat.y κ n < j)
       then f κ n x * raw I g n z else 0) =
      (if A ∧ B ∧ C ∧ (∀ j ∈ x, Hat.y η n < j) ∧ (∀ j ∈ z, Hat.y η n < j)
       then extra f κ n x * restricted I g κ n z else 0) := by
    unfold restricted extra
    by_cases hz : ∀ j ∈ z, Hat.y κ n < j
    · by_cases hx : ∀ j ∈ x, Hat.y κ n < j
      · have hz' : ∀ j ∈ z, Hat.y η n < j :=
          fun j hj => hcut.trans_lt (hz j hj)
        have hx' : ∀ j ∈ x, Hat.y η n < j :=
          fun j hj => hcut.trans_lt (hx j hj)
        simp [eq_true hz, eq_true hx, eq_true hz', eq_true hx']
      · simp [hx]
    · simp [hz]
  unfold emp
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  let X := Hat.enc n x
  let Y := Polynomial.C (s:F) * X + h
  exact aux Y.Monic (Y.natDegree = n) (Squarefree (X * Y)) (Hat.typ X) (Hat.typ Y)

lemma valid_zero (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ)
    (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20) :
    Valid (0) (46/100) (W I g κ) := by
  constructor
  · intro n ι η _ _ f deg S hf
    have hmass (A : Finset ι) :
        (∑ x ∈ A.image f, (deg x : ℝ) / n) = ∑ x ∈ A, (deg (f x) : ℝ) / n :=
      sum_image hf.injOn
    simp only [W, Function.comp_apply, filter_image, ← image_sdiff _ _ hf, hmass]
  · intro n ι _ deg S hnz
    dsimp only [W] at hnz
    split at hnz
    next ht =>
      let A := S.filter fun x => Hat.y κ n < deg x
      have hA : (∑ x ∈ A, (deg x : ℝ) / n) ∈ I := ht.1
      have hB : (∑ x ∈ S \ A, (deg x : ℝ) / n) ≤ 1/100 := ht.2
      have hB0 : 0 ≤ ∑ x ∈ S \ A, (deg x : ℝ) / n := sum_nonneg fun _ _ => by positivity
      have hAS : A ⊆ S := filter_subset _ _
      rw [← sum_sdiff hAS]
      obtain ⟨hl, hr⟩ := hI _ hA
      exact ⟨by linarith only [hl, hB0], by linarith only [hr, hB]⟩
    next => exact (hnz rfl).elim

theorem cut (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (hf : ∀ κ n m, |f κ n m| ≤ (2:ℝ)^m.card) :
    Vanish (F := F) (fun κ n s h =>
      emp (κ^512) n s h (f κ n) (restricted I g κ n) - emp κ n s h (f κ n) (raw I g n)) := by
  have hfb (κ : ℝ) (n : ℕ) (m : Multiset ℕ) : |extra f κ n m| ≤ (2:ℝ)^m.card := by
    unfold extra
    split
    · rw [abs_zero]; positivity
    · exact hf κ n m
  have ha := ClosedLow.compare F h2 I g hI hg (extra f) hfb
  have hb := ClosedLow.peel F h2 (1/50) 0 (46/100) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (extra f) (W I g) (fun κ _ _ => valid_zero I g κ hI)
    (fun κ hκ hk => extra_zero f κ hκ hk)
    (fun κ _ _ => Or.inr ⟨fun n m => (hfb κ n m).trans
      ((pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 8) _).trans
        (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 6))),
      fun n {_} [_] deg S => W_bound I g κ hg n deg S⟩)
  have hv := Hat.van_add ha hb
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨min k 1, lt_min hk zero_lt_one, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ (hkκ.trans (min_le_left _ _))] with n hn s h hh
  have hh' := hn s h hh
  rw [sub_add_cancel] at hh'
  have hpow : κ^512 ≤ κ :=
    pow_le_of_le_one hκ.le (hkκ.trans (min_le_right _ _)) (by decide : (512:ℕ) ≠ 0)
  rw [extra_eq I g f κ _ hpow]
  exact hh'

end
end ClosedLow
end

section
open scoped Classical
open Finset Filter Hat LowBandAux
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned
open DswCubicOT.Char3UnsignedClosure Conjectures.Goldbach.DswCubic.ModelDecay

namespace ClosedLow

theorem raw_model (κ : ℝ) (n : ℕ) (I : Set ℝ) (g : ℝ → ℝ) :
    Hat.model κ n (raw I g n) = modelMeasure κ n (ZRawType n I g) := by
  unfold Hat.model modelMeasure
  apply sum_congr
  · ext m
    simp only [mem_filter,mem_univ,true_and,mem_roughPartitions]
    rfl
  · intro m _
    rfl

theorem match_restricted {κ δ : ℝ} (h : δ ≤ κ) (n : ℕ) (I : Set ℝ) (g : ℝ → ℝ) :
    Hat.model δ n (restricted I g κ n) = Hat.model κ n (raw I g n) := by
  have hy : Hat.y δ n ≤ Hat.y κ n :=
    min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)))
  unfold Hat.model
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases hκ : ∀ j ∈ m.parts, Hat.y κ n < j
  · have hδ : ∀ j ∈ m.parts, Hat.y δ n < j :=
      fun j hj => hy.trans_lt (hκ j hj)
    rw [ite_eq_left hδ, ite_eq_left hκ, restricted, ite_eq_left hκ]
  · simp [restricted,hκ]

theorem bounded_model {δ : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    {n : ℕ} (hn : 0 < n) (f : Multiset ℕ → ℝ)
    (hf : ∀ m, |f m| ≤ (2:ℝ)^m.card) :
    |Hat.model δ n f| ≤ 3 / δ ^ 2 := by
  have hm : Hat.model δ n f = modelMeasure δ n f := by
    unfold Hat.model modelMeasure
    apply sum_congr
    · ext m
      simp only [mem_filter,mem_univ,true_and,mem_roughPartitions]
      rfl
    · intro m _
      rfl
  rw [hm]
  calc
    _ ≤ modelMeasure δ n (fun m => (2:ℝ)^m.card) := by
      unfold modelMeasure
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro m _
      have hw : 0 ≤ lambdaWeight n m := by
        unfold lambdaWeight
        exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun _ _ => by positivity)
      rw [abs_mul,abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (hf _) hw
    _ ≤ 2 / δ + 1 / δ ^ 2 := modelMeasure_two_pow_le hd hd1 hn
    _ ≤ 3 / δ ^ 2 := by
      field_simp
      linarith

theorem model_by_exponent (L : ℕ) (hL : 1 ≤ L) (I : Set ℝ) (g : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (f : ℝ → ℕ → Multiset ℕ → ℝ)
    (hf : ∀ κ n m, |f κ n m| ≤ (2:ℝ)^m.card) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k → ∀ᶠ n in Filter.atTop,
      |Hat.model κ n (f κ n) * Hat.model κ n (raw I g n)| ≤ ε ∧
      |Hat.model (κ^L) n (f κ n) * Hat.model (κ^L) n (restricted I g κ n)| ≤ ε := by
  obtain ⟨C,hC,K,hK,hdec⟩ := abs_modelMeasure_ZRawType_le (by norm_num : (0:ℝ) < 1/2)
    I g (fun t ht => (hI t ht).2.trans (by norm_num)) hg (L*2+2)
  refine ⟨min K (min (1/2) (ε/(3*C))),by positivity,?_⟩
  intro κ hk h
  obtain ⟨hkK,h'⟩ := le_min_iff.mp h
  obtain ⟨hhalf,he⟩ := le_min_iff.mp h'
  have hk1 : κ < 1 := hhalf.trans_lt (by norm_num)
  have hp : κ^L ≤ κ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hk.le hk1.le hL
  have hpos : 0 < κ^L := pow_pos hk L
  filter_upwards [hdec κ hk hkK,eventually_gt_atTop (0:ℕ)] with n hraw hn
  rw [match_restricted hp,raw_model]
  have hz (δ : ℝ) (hd : κ^L ≤ δ) (hd1 : δ < 1) :
      |Hat.model δ n (f κ n) * modelMeasure κ n (ZRawType n I g)| ≤ ε := by
    have hδ := hpos.trans_le hd
    have hm := (bounded_model hδ hd1 hn (f κ n) (hf κ n)).trans
      (div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hpos)
        (pow_le_pow_left₀ hpos.le hd 2))
    rw [abs_mul]
    refine (mul_le_mul hm hraw (abs_nonneg _) (by positivity)).trans ?_
    have he' := (le_div_iff₀ (by positivity : 0 < 3*C)).mp he
    have h2 : κ ^ 2 ≤ κ := by rw [sq]; exact mul_le_of_le_one_right hk.le hk1.le
    calc
      3 / (κ^L)^2 * (C * κ^(L*2+2)) = κ^2 * (3*C) := by
        rw [show κ^(L*2+2) = (κ^L)^2 * κ^2 by rw [← pow_mul,← pow_add]]
        field_simp
      _ ≤ κ * (3*C) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ ε := he'
  exact ⟨hz κ hp hk1,hz _ le_rfl (hp.trans_lt hk1)⟩

theorem small_model (I : Set ℝ) (g : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (f : ℝ → ℕ → Multiset ℕ → ℝ)
    (hf : ∀ κ n m, |f κ n m| ≤ (2:ℝ)^m.card) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k → ∀ᶠ n in Filter.atTop,
      |Hat.model κ n (f κ n) * Hat.model κ n (raw I g n)| ≤ ε ∧
      |Hat.model (κ^512) n (f κ n) * Hat.model (κ^512) n (restricted I g κ n)| ≤ ε :=
  model_by_exponent 512 (by decide) I g hI hg f hf ε hε

end ClosedLow
end
