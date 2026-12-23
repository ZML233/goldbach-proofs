import Conjectures.TwinPrimes.OddtwinLowUnsignedCounts.Peel
import Conjectures.Goldbach.DswResidual.LowUnsignedCountsHSMark
import Conjectures.Goldbach.DswResidual.LowUnsignedCountsHSSmall

-- Copy of OddtwinLowUnsignedCounts.Compare by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).
/- SPDX-License-Identifier: Apache-2.0
Source: CGandGameEngineLearner/goldbach-proofs, OddtwinHalfSelectedSwitch (PR #13068,
a399d7a2791003b33ef914a740fd632ef1fedd6a), contributor kanfanle233.
Adapted for this proof with local module references and names. -/

/- Adapted from OddtwinHalfSelectedSwitch, goldbach-proofs PR #13068 (a399d7a). -/
namespace SmallCut
open HalfSelectedLow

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
lemma compareLow (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ) (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 6/25)
    (hg : ∀ t ∈ I, |g t| ≤ 1)
    (f : ℝ → ℕ → Multiset ℕ → ℝ) (hf : ∀ κ n m, |f κ n m| ≤ (2 : ℝ)^m.card) :
    Vanish (F := F) (fun κ n s h =>
      emp (κ^512) n s h (f κ n) (restricted I g κ n) -
      emp (κ^512) n s h (f κ n) (Z (W I g κ) n)) := by
  intro ε hε
  obtain ⟨k₁, hk₁, htail⟩ := BoxDual.tail_bound h2 hε
  obtain ⟨k₂, hk₂, hsmall⟩ := HalfSelectedLow.small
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

end SmallCut
