import Conjectures.Cuts.Refute400895c1c96b4519222533ca.Core

namespace E432
open Filter OAI.Ostmann

def Thin (A : Set ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ((summandPrefix A n).card : ℝ) ≤ C * (n : ℝ) / Real.log n ^ 2

theorem Sizes.symm {A B : Set ℕ} (hs : Sizes A B) : Sizes B A := by
  obtain ⟨a,C,h₁,h₂,N,h⟩ := hs
  refine ⟨a,C,h₁,h₂,N,?_⟩
  intro n hN hn
  obtain ⟨b,d,f,g⟩ := h n hN hn
  exact ⟨f,g,b,d⟩

theorem pos_count (A : Set ℕ) (l n : ℕ) :
    (positiveSummandTail A l n).card = (summandTail A l n).card :=
  Finset.card_image_of_injective _ Nat.cast_injective

theorem neg_count (A : Set ℕ) (l n : ℕ) :
    (negativeSummandTail A l n).card = (summandTail A l n).card :=
  Finset.card_image_of_injective _ (fun _ _ h => Nat.cast_injective (neg_injective h))

theorem Tails.symm {A B : Set ℕ} {a : ℝ} (ht : Tails A B a) : Tails B A a := by
  unfold Tails at *
  simp only [pos_count, neg_count] at *
  filter_upwards [ht] with L hL n hn using (hL n hn).symm

end E432
