import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Emp
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Discrepancy
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Moment
import Conjectures.TwinPrimes.OddtwinBoxUnsignedSwitch.Raw

namespace BoxUnsigned

open scoped Classical
open Filter Finset DswCubicOT.RoughDiscrepancy

private lemma model_abs {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 0 < n)
    (g : Multiset ℕ → ℝ) (hg : ∀ m, |g m| ≤ (8 : ℝ)^m.card) :
    |modelMeasure κ n g| ≤ 8 * (2/κ)^8 := by
  refine le_trans (b := modelMeasure κ n (fun m => |g m|)) ?_
    (model_moment hκ hκ1 hn (fun m => ⟨abs_nonneg _, hg m⟩))
  unfold modelMeasure
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  have hp : 0 ≤ lambdaWeight n p := by unfold lambdaWeight; positivity
  rw [abs_mul, abs_of_nonneg hp]

private lemma field_card {F : Type} [Field F] [Fintype F] (h2 : (2:F) ≠ 0) :
    3 ≤ Fintype.card F := by
  have h21 : (2:F) ≠ 1 := by
    intro h
    rw [← one_add_one_eq_two] at h
    exact one_ne_zero (add_left_cancel (h.trans (add_zero (1:F)).symm))
  have hcard : ({(2:F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
  exact hcard.ge.trans (card_le_univ _)

set_option maxHeartbeats 1000000 in
theorem body (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (a b : ℝ) (ha : 1/5 ≤ a) (hb0 : 0 ≤ b) (hb : b < 1/2)
    (g : ℝ → ℕ → Multiset ℕ → ℝ)
    (hg : ∀ κ n m, |g κ n m| ≤ (8 : ℝ)^m.card) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
        |emp κ n s h (raw a b n) (g κ n)| ≤ ε := by
  intro ε hε
  have hε2 : 0 < ε/2 := half_pos hε
  obtain ⟨k₁, hk₁, hdisc⟩ :=
    vanish (F := F) (field_card h2) hb0 hb zero_le_one (phi a b) (phi_bound ha hb)
      g hg (@model_moment) (ε/2) hε2
  obtain ⟨k₂, hk₂, hmodel⟩ := model_raw_bound a b ha hb hε2
  refine ⟨min (min k₁ k₂) (1/2), lt_min (lt_min hk₁ hk₂) (by norm_num), fun κ hκ hκk => ?_⟩
  have hκ1 : κ < 1 := lt_of_le_of_lt (hκk.trans (min_le_right _ _)) (by norm_num)
  have hk' := hκk.trans (min_le_left _ _)
  filter_upwards [hdisc κ hκ (hk'.trans (min_le_left _ _)),
    hmodel κ hκ (hk'.trans (min_le_right _ _)), eventually_ge_atTop 1] with n hd hm hn
  intro s h hh
  have h₁ := hd s h ((good_iff n s h).mp hh)
  dsimp only [directedRoughDiscrepancy] at h₁
  rw [← raw_eq a b n] at h₁
  have h₂ : |modelMeasure κ n (raw a b n) * modelMeasure κ n (g κ n)| ≤ ε/2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (model_abs hκ hκ1 hn (g κ n) (hg κ n))
      (abs_nonneg _)).trans hm
  rw [emp_eq]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

end BoxUnsigned
