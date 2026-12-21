import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FallingFactorialError

/- Based on the analytic method of OpenAI, The additive indecomposability of the primes
   (September 24, 2026), §§2–9, and the public OAI.Ostmann interfaces. -/

namespace E432
open Filter OAI.Ostmann

def sums (A B : Set ℕ) : Set ℕ := {s | ∃ a ∈ A, ∃ b ∈ B, s = a + b}

def DistinctCoprime (A B : Set ℕ) : Prop :=
  ∀ x ∈ sums A B, ∀ y ∈ sums A B, x ≠ y → Nat.Coprime x y

structure Candidate (A B : Set ℕ) : Prop where
  left : A.Infinite
  right : B.Infinite
  cop : DistinctCoprime A B
  dense : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * (n : ℝ) / Real.log n ≤ ((sums A B ∩ Set.Icc 1 n).ncard : ℝ)

def Sizes (A B : Set ℕ) : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 2 ≤ n →
    a * Real.sqrt n / Real.log n ^ 3 ≤ ((summandPrefix A n).card : ℝ) ∧
    ((summandPrefix A n).card : ℝ) ≤ C * Real.sqrt n * Real.log n ^ 2 ∧
    a * Real.sqrt n / Real.log n ^ 3 ≤ ((summandPrefix B n).card : ℝ) ∧
    ((summandPrefix B n).card : ℝ) ≤ C * Real.sqrt n * Real.log n ^ 2

def Tails (A B : Set ℕ) (a : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, (n : ℝ) = Real.exp L →
    a * Real.exp (L / 2) / L ^ 3 ≤
      ((positiveSummandTail A (summandTailCutoff L) n).card : ℝ) ∧
    a * Real.exp (L / 2) / L ^ 3 ≤
      ((negativeSummandTail B (summandTailCutoff L) n).card : ℝ)

lemma sums_comm (A B : Set ℕ) : sums A B = sums B A := by
  ext s
  constructor <;> rintro ⟨a, ha, b, hb, rfl⟩ <;> exact ⟨b, hb, a, ha, Nat.add_comm a b⟩

theorem Candidate.symm {A B : Set ℕ} (h : Candidate A B) : Candidate B A := by
  refine ⟨h.right, h.left, ?_, ?_⟩
  · rw [DistinctCoprime, sums_comm B A]
    exact h.cop
  · rw [sums_comm B A]
    exact h.dense

theorem Candidate.unique {A B : Set ℕ} (h : Candidate A B) {p a b u v : ℕ}
    (hp : p.Prime) (ha : a ∈ A) (hb : b ∈ B) (hu : u ∈ A) (hv : v ∈ B)
    (h₁ : p ∣ a + b) (h₂ : p ∣ u + v) : a + b = u + v := by
  by_contra hne
  have hc := h.cop _ ⟨a, ha, b, hb, rfl⟩ _ ⟨u, hu, v, hv, rfl⟩ hne
  have hh := Nat.dvd_gcd h₁ h₂
  rw [hc.gcd_eq_one] at hh
  exact hp.not_dvd_one hh

end E432
