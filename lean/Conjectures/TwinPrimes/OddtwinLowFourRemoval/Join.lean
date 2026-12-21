import Conjectures.TwinPrimes.OddtwinLowSquareRemainder
import Conjectures.TwinPrimes.OddtwinLowFourRemoval.Emp
import Conjectures.TwinPrimes.OddtwinLowFourRemoval.Price
open OddCarrier OddGoldbach Polynomial Finset Filter DswLeastPrime
open RemainderLift (L emp y)
open scoped Classical
noncomputable section
namespace LowFour
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

lemma emp_left (κ b : ℝ) (n : ℕ) (s : 𝓚ˣ) (h : Poly) (f : Multiset ℕ → ℝ) :
    emp κ n s h (test b n) f =
      emp κ n s h prime f - emp κ n s h (Q n) f - 2 * emp κ n s h (four b n) f := by
  unfold emp
  rw [mul_left_comm 2,← mul_sub,← mul_sub,mul_sum _ _ 2,← sum_sub_distrib,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp only [test]
  split <;> ring

lemma emp_right (κ b : ℝ) (n : ℕ) (s : 𝓚ˣ) (h : Poly) (f : Multiset ℕ → ℝ) :
    emp κ n s h f (test b n) =
      emp κ n s h f prime - emp κ n s h f (Q n) - 2 * emp κ n s h f (four b n) := by
  unfold emp
  rw [mul_left_comm 2,← mul_sub,← mul_sub,mul_sum _ _ 2,← sum_sub_distrib,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  dsimp only [test]
  split <;> ring

lemma model_sub (b : ℝ) (n z : ℕ) :
    model z n (test b n) =
      model z n prime - model z n (Q n) - 2 * model z n (four b n) := by
  unfold model
  rw [mul_sum _ _ 2,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold test
  ring

def D (κ : ℝ) (n : ℕ) (s : 𝓚ˣ) (h : Poly) (f g : Multiset ℕ → ℝ) :=
  ((emp κ n s h f g - model (y κ n) n f * model (y κ n) n g) +
   (emp κ n s h g f - model (y κ n) n g * model (y κ n) n f))/2

theorem both (c : ℝ) (hc : 0 < c) (b : ℝ) (hb : 238/1000 ≤ b) (hb' : b < 1/4)
    (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n : ℕ in atTop, ∀ (s : 𝓚ˣ) (h : Poly),
        h ≠ 0 ∧ h - C (1-(s:𝓚))*X^n ∈ degreeLT 𝓚 n →
        |D κ n s h prime (L c n) - D κ n s h (Q n) (L c n) -
          2 * D κ n s h (four b n) (L c n)| ≤ ε := by
  have he2 : 0 < ε/2 := by positivity
  obtain ⟨k,hk,hK⟩ := direct (baseChar:=baseChar) c hc b hb hb' (ε/2) he2
  obtain ⟨d,hd,hD⟩ := model_limit b hc he2
  refine ⟨min k d,lt_min hk hd,?_⟩
  intro κ hκ hκ'
  filter_upwards [hK κ hκ (hκ'.trans (min_le_left _ _)),
    hD κ hκ (hκ'.trans (min_le_right _ _))] with n hn hm
  intro s h hh
  have h1 := hn s h hh
  have h2 : |emp κ n s h (L c n) (test b n)| ≤ ε/2 := by
    rw [RemainderLift.swap κ n s h (test b n) (L c n) hh]
    exact hn s⁻¹ (RemainderLift.rev s h) (RemainderLift.rev_good s h hh)
  have h3 : |model (y κ n) n (test b n) * model (y κ n) n (L c n)| ≤ ε/2 := hm
  rw [emp_left] at h1
  rw [emp_right] at h2
  rw [model_sub] at h3
  obtain ⟨h11,h12⟩ := abs_le.mp h1
  obtain ⟨h21,h22⟩ := abs_le.mp h2
  obtain ⟨h31,h32⟩ := abs_le.mp h3
  unfold D
  exact abs_le.mpr ⟨by linarith only [h11,h21,h32],by linarith only [h12,h22,h31]⟩
end LowFour
