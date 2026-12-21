import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Cost
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Major
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Positive
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation.Transfer
import Conjectures.TwinPrimes.OddtwinHalfOddPeeling.Model

namespace SubCompress

open Hat Finset
open scoped Classical

private lemma thin_model (c : ℝ) (hc : 0 < c) (I : Set ℝ) (hi : Inside I)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, |model κ n (B c I n)| ≤ ε := by
  have hI : ∀ t ∈ I, 1/5 ≤ t ∧ t ≤ 21/40 := fun t ht =>
    ⟨le_trans (by norm_num : (1:ℝ)/5 ≤ 6/25) (hi t ht).1, (hi t ht).2.trans (by norm_num)⟩
  have hw : ∀ t ∈ I, |w c t| ≤ 1 := fun t ht =>
    w_bound c hc t ⟨le_trans (by norm_num : (0:ℝ) ≤ 6/25) (hi t ht).1,
      (hi t ht).2.trans (by norm_num)⟩
  obtain ⟨k, hk, H⟩ := OddtwinHalfOddPeelingProof.model_bound_wide I (w c) hI hw hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [H κ hκ hκk] with n hn
  have he : B c I n = OddtwinHalfOddPeelingProof.mark n I (w c) := by
    funext m
    unfold B SubRectSelected.raw OddtwinHalfOddPeelingProof.mark
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  rw [he]
  exact hn

private lemma gate_model_le (I : Set ℝ) (hi : Inside I) (κ : ℝ) (n : ℕ) :
    |model κ n (SubCompress.gate I n)| ≤ |model κ n (SubCompress.major I n)| := by
  refine le_trans ?_ (le_abs_self _)
  unfold model
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have hp : 0 ≤ (n:ℝ) * ∏ j ∈ p.parts.toFinset,
      ((j:ℝ)^(p.parts.count j) * ((p.parts.count j).factorial:ℝ))⁻¹ := by positivity
  have hg : 0 ≤ SubCompress.gate I n p.parts :=
    (abs_nonneg _).trans (cut_le_gate 1 one_pos I hi n p.parts)
  rw [abs_mul, abs_of_nonneg hp, abs_of_nonneg hg]
  exact mul_le_mul_of_nonneg_left (gate_le_major I n p.parts) hp

private lemma transfer_major {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (hh : good n s h) :
    |emp κ n s h (SubCompress.piece c I n) (cut c J n)| ≤
      emp κ n s h (SubCompress.major I n) (SubCompress.gate J n) := by
  have hsing : 0 < Hat.sing h := by
    change 0 < TubeSieve.series h
    rw [TubeSieve.series_eq]
    exact TubeSieve.sing_pos (TubeSieve.parity h2) hh.1
  have hpre : 0 ≤ (n:ℝ)^2 / ((Fintype.card F : ℝ)^n * Hat.sing h) := by positivity
  unfold emp
  rw [abs_mul, abs_of_nonneg hpre]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) hpre
  refine sum_le_sum fun x _ => ?_
  dsimp only
  split
  · rw [abs_mul]
    have hp := piece_le_major c hc I hi n (Hat.typ (Hat.enc n x))
    exact mul_le_mul hp (cut_le_gate c hc J hj n _) (abs_nonneg _)
      ((abs_nonneg _).trans hp)
  · exact abs_zero.le

private lemma thin_error {x y z u v M ε : ℝ}
    (hx : |x - y| ≤ ε/3) (hy : |y| ≤ z) (hz : |z - u| ≤ ε/3)
    (hu : |u| ≤ M) (hv : |v| ≤ ε/3) : |x - v| ≤ M + ε := by
  rw [abs_le] at hx hy hz hu hv ⊢
  constructor <;> linarith only [hx, hy, hz, hu, hv]

set_option maxHeartbeats 1000000 in
private lemma thin_dir (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (c : ℝ) (hc : 0 < c) (I J : Set ℝ) (hi : Inside I) (hj : Inside J)
    (R : ℝ) (hR : 0 ≤ R)
    (hI : ∀ κ : ℝ, 0 < κ → ∀ᶠ n in Filter.atTop, |model κ n (SubCompress.major I n)| ≤ R)
    (hJ : ∀ κ : ℝ, 0 < κ → ∀ᶠ n in Filter.atTop, |model κ n (SubCompress.major J n)| ≤ R)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) h, good n s h →
        |dir κ n s h (B c I n) (B c J n)| ≤ R^2 + ε := by
  have he : 0 < ε/3 := by positivity
  obtain ⟨k₁, hk₁, h₁⟩ := transfer F h2 c hc I J hi hj _ he
  obtain ⟨k₂, hk₂, h₂⟩ := SubCompress.positive F h2 I J hi hj _ he
  obtain ⟨k₃, hk₃, h₃⟩ := thin_model c hc I hi _ he
  obtain ⟨k₄, hk₄, h₄⟩ := thin_model c hc J hj 1 one_pos
  refine ⟨min (min k₁ k₂) (min k₃ k₄), lt_min (lt_min hk₁ hk₂) (lt_min hk₃ hk₄),
    fun κ hκ hκk => ?_⟩
  obtain ⟨hu, hv⟩ := le_min_iff.mp hκk
  obtain ⟨hu₁, hu₂⟩ := le_min_iff.mp hu
  obtain ⟨hv₁, hv₂⟩ := le_min_iff.mp hv
  filter_upwards [h₁ κ hκ hu₁, h₂ κ hκ hu₂, h₃ κ hκ hv₁, h₄ κ hκ hv₂,
    hI κ hκ, hJ κ hκ] with n ht hp hbi hbj hmi hmj
  intro s h hh
  have hmain : |model κ n (SubCompress.major I n) * model κ n (SubCompress.gate J n)| ≤ R^2 := by
    rw [abs_mul, sq]
    exact mul_le_mul hmi ((gate_model_le J hj κ n).trans hmj) (abs_nonneg _) hR
  have herr : |model κ n (B c I n) * model κ n (B c J n)| ≤ ε/3 := by
    rw [abs_mul]
    exact (mul_le_mul hbi hbj (abs_nonneg _) he.le).trans_eq (mul_one _)
  have hpos := hp s h hh
  unfold dir at hpos ⊢
  exact thin_error (ht s h hh) (transfer_major h2 c hc I J hi hj κ n s h hh)
    hpos hmain herr

lemma thin (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (I J : Set ℝ) (a b δ : ℝ), Inside I → Inside J → 0 < δ →
      (∀ t ∈ I, a ≤ t ∧ t ≤ a+δ) → (∀ t ∈ J, b ≤ t ∧ t ≤ b+δ) →
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) h, good n s h →
          |pair c I J κ n s h| ≤ C*δ^2 + ε := by
  obtain ⟨C, hC, H⟩ := cost
  refine ⟨C^2, by positivity, fun I J a b δ hi hj hδ hI hJ ε hε => ?_⟩
  have hi' := H I a δ hi hδ hI
  have hj' := H J b δ hj hδ hJ
  have hR : 0 ≤ C*δ := by positivity
  obtain ⟨u, hu, h₁⟩ := thin_dir F h2 c hc I J hi hj _ hR hi' hj' ε hε
  obtain ⟨v, hv, h₂⟩ := thin_dir F h2 c hc J I hj hi _ hR hj' hi' ε hε
  refine ⟨min u v, lt_min hu hv, fun κ hκ hκk => ?_⟩
  obtain ⟨hu', hv'⟩ := le_min_iff.mp hκk
  filter_upwards [h₁ κ hκ hu', h₂ κ hκ hv'] with n hn₁ hn₂
  intro s h hh
  have hleft := hn₁ s h hh
  have hright := hn₂ s h hh
  unfold pair D
  rw [mul_pow] at hleft hright
  rw [abs_le] at hleft hright ⊢
  constructor <;> linarith only [hleft, hright]

end SubCompress
