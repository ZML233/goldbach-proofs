import Conjectures.TwinPrimes.OddtwinLowerBandCompression.Peel
import Conjectures.TwinPrimes.OddtwinLowerBandCompression.Swap
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear
import Conjectures.Goldbach.DswCubic.Prop26Bridge

namespace Compress

open Hat LowerRectSelected Finset
open DswCubicOT.RoughDiscrepancy DswCubicOT.Char3ConcreteUnsigned
open Conjectures.Goldbach.DswCubic.ModelDecay
open scoped Classical

private lemma band_model_eq (c : ℝ) (I : Set ℝ) (κ : ℝ) (n : ℕ) :
    model κ n (B c I n) = modelMeasure κ n (ZRawType n I (w c)) := by
  have he : B c I n = ZRawType n I (w c) := by
    funext m
    unfold B raw ZRawType DswCubicOT.Char3ClosureAssembly.ZRaw
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [he]
  unfold model modelMeasure lambdaWeight
  refine sum_congr ?_ fun _ _ => rfl
  ext a
  simp [roughPartitions, Nat.Partition.restricted, Hat.y, roughCutoff]

private lemma band_model_small (c : ℝ) (hc : 0 < c) (I : Set ℝ)
    (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 1 - 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (B c I n)| ≤ ε := by
  have hw : ∀ t ∈ I, |w c t| ≤ 1 := fun t ht =>
    w_bound c hc t ⟨(hI t ht).1, (hI t ht).2.trans (by norm_num)⟩
  obtain ⟨C, hC, k, hk, hm⟩ := abs_modelMeasure_ZRawType_le
    (by norm_num : (0 : ℝ) < 1 / 2) I (w c) (fun t ht => (hI t ht).2) hw 1
  refine ⟨min k (ε / C), lt_min hk (div_pos hε hC), fun κ hκ hκk => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hκk
  filter_upwards [hm κ hκ h₁] with n hn
  rw [band_model_eq]
  rw [pow_one] at hn
  exact hn.trans ((le_div_iff₀' hC).mp h₂)

set_option maxHeartbeats 800000 in
lemma big (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) (c : ℝ) (hc : 0 < c) :
    Vanish (F:=F) (fun κ n s h => D κ n s h (B c low n) (B c high n)) := by
  have hhl : Vanish (F:=F) (fun κ n s h => emp κ n s h (B c high n) (B c low n)) := by
    simpa only [sub_add_cancel] using
      van_add (Compress.peel F h2 c hc) (Compress.swap F h2 c hc)
  have hlh := van_flip F h2 (B c high) (B c low) hhl
  have hlow : ∀ t ∈ low, 0 ≤ t ∧ t ≤ 1 - 1 / 2 := by
    intro t ht
    change 6/25 ≤ t ∧ t < 1/3 at ht
    exact ⟨le_trans (by norm_num : (0:ℝ) ≤ 6/25) ht.1, ht.2.le.trans (by norm_num)⟩
  have hhigh : ∀ t ∈ high, 0 ≤ t ∧ t ≤ 1 - 1 / 2 := by
    intro t ht
    change 42/100 ≤ t ∧ t < 19/40 at ht
    exact ⟨le_trans (by norm_num : (0:ℝ) ≤ 42/100) ht.1, ht.2.le.trans (by norm_num)⟩
  intro ε hε
  obtain ⟨u, hu, hsum⟩ := van_add hlh hhl ε hε
  obtain ⟨v, hv, hlo⟩ := band_model_small c hc low hlow _ (half_pos hε)
  obtain ⟨w', hw, hhi⟩ := band_model_small c hc high hhigh 1 one_pos
  refine ⟨min u (min v w'), lt_min hu (lt_min hv hw), fun κ hκ hk => ?_⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hk
  obtain ⟨h₃, h₄⟩ := le_min_iff.mp h₂
  filter_upwards [hsum κ hκ h₁, hlo κ hκ h₃, hhi κ hκ h₄] with n hs hl hh
  intro s h hgood
  have hpair := hs s h hgood
  have hprod : |model κ n (B c low n) * model κ n (B c high n)| ≤ ε / 2 := by
    rw [abs_mul]
    exact (mul_le_mul hl hh (abs_nonneg _) (half_pos hε).le).trans_eq (mul_one _)
  unfold D dir
  rw [mul_comm (model κ n (B c high n)) (model κ n (B c low n))]
  rw [abs_le] at hpair hprod ⊢
  constructor <;> linarith only [hpair, hprod]

end Compress
