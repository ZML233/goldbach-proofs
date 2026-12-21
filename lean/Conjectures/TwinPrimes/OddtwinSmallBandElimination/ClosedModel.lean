import Conjectures.TwinPrimes.OddtwinSmallBandElimination.ClosedSwitchModel
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace SmallBandClosed

open Hat SmallBandSelected Finset
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned
open Conjectures.Goldbach.DswCubic.ModelDecay
open scoped Classical

private lemma raw_model_eq (I : Set ℝ) (g : ℝ → ℝ) (κ : ℝ) (n : ℕ) :
    model κ n (raw I g n) = modelMeasure κ n (ZRawType n I g) := by
  have he : raw I g n = ZRawType n I g := by
    funext m
    unfold raw ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [he]
  unfold model modelMeasure lambdaWeight
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp [roughPartitions, Nat.Partition.restricted, Hat.y, roughCutoff]

private lemma model_restricted_eq (I : Set ℝ) (g : ℝ → ℝ) (κ' κ : ℝ)
    (hκ : κ' ≤ κ) (n : ℕ) :
    model κ' n (restricted I g κ n) = model κ n (raw I g n) := by
  have hy : Hat.y κ' n ≤ Hat.y κ n :=
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg n))) le_rfl
  unfold model
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold restricted
  by_cases h : ∀ j ∈ p.parts, Hat.y κ n < j
  · have h' : ∀ j ∈ p.parts, Hat.y κ' n < j := fun j hj => hy.trans_lt (h j hj)
    simp only [ite_eq_left h, ite_eq_left h']
  · simp only [ite_eq_right h, mul_zero, ite_self]

lemma model_small (I : Set ℝ) (g φ : ℝ → ℝ)
    (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9 / 20)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ t, |φ t| ≤ 1)
    (hp0 : ∀ t, t < 19 / 40 → φ t = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop,
        |model κ n (raw I g n)| ≤ ε ∧
        |model κ n (sel φ (1 / 2) n)| ≤ ε ∧
        |model (κ ^ 512) n (sel φ (1 / 2 - κ ^ 256) n)| ≤ ε ∧
        model (κ ^ 512) n (restricted I g κ n) = model κ n (raw I g n) := by
  have hhi : ∀ t ∈ I, t ≤ 1 - 1 / 2 :=
    fun t ht => (hI t ht).2.trans (by norm_num)
  obtain ⟨C, hC, k₁, hk₁, hraw⟩ := abs_modelMeasure_ZRawType_le
    (by norm_num : (0 : ℝ) < 1 / 2) I g hhi hg 1
  obtain ⟨k₂, hk₂, hsel⟩ := SmallBandSelected.model_small (∅ : Set ℝ) g φ
    (by simp) (by simp) hp hp0 ε hε
  refine ⟨min (min k₁ k₂) (min (ε / C) 1),
    lt_min (lt_min hk₁ hk₂) (lt_min (div_pos hε hC) zero_lt_one),
    fun κ hκ hκk => ?_⟩
  obtain ⟨hκ₁₂, hκc⟩ := le_min_iff.mp hκk
  obtain ⟨hκ₁, hκ₂⟩ := le_min_iff.mp hκ₁₂
  obtain ⟨hc, h1⟩ := le_min_iff.mp hκc
  have hpow : κ ^ 512 ≤ κ := pow_le_of_le_one hκ.le h1 (by decide : (512 : ℕ) ≠ 0)
  filter_upwards [hraw κ hκ hκ₁, hsel κ hκ hκ₂] with n hn hs
  refine ⟨?_, hs.2.1, hs.2.2.1, model_restricted_eq I g _ _ hpow n⟩
  rw [raw_model_eq]
  rw [pow_one] at hn
  exact hn.trans ((le_div_iff₀' hC).mp hc)

end SmallBandClosed
