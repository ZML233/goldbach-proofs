import Conjectures.Goldbach.FctBalanced.Precision

/-
SPDX-License-Identifier: Apache-2.0
An imaginary unit separates the conjugates of the marked direction.
The half-density argument uses OrderTriple.Quadratic.
-/
noncomputable section
namespace SquareProfile
open OrderTriple OrderTriple.Quadratic
open NumberField Filter Finset
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open scoped Classical

lemma nonsquare : ¬ IsSquare (-1 : ℚ) := by
  rintro ⟨r,hr⟩
  nlinarith [sq_nonneg r]

lemma fourth {K : Type} [Field K] [CharZero K] {i : K}
    (hi : i^2 = -1) : IsPrimitiveRoot i 4 := by
  refine .mk_of_lt i (by decide) ?_ ?_
  · rw [show 4 = 2*2 by decide,pow_mul,hi]
    norm_num
  intro n hn hn' h
  interval_cases n
  · rw [pow_one] at h
    rw [h] at hi
    norm_num at hi
  · rw [hi] at h
    norm_num at h
  rw [pow_succ,hi,neg_one_mul] at h
  rw [show i = -1 by linear_combination -h] at hi
  norm_num at hi

lemma adequate : Adequate 4 (-1) := by
  intro E _ _ ζ h
  rw [Rat.cast_neg,Rat.cast_one]
  exact ⟨ζ,by rw [← sq,half_power (n:=2) h (by decide)]⟩

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] {i t : K}

def Separated (i t : K) := ∀ σ τ : Gal(K/ℚ), σ t = τ t → σ i = τ i

lemma nonrational (hi : i^2 = -1) (h : Separated i t) (r : ℚ) : t ≠ r := by
  intro he
  obtain ⟨τ,hτ⟩ := moves nonsquare (x:=i) (by simpa using hi)
  apply hτ
  exact h τ 1 (by simp [he])

lemma splitting (hi : i^2 = -1) (h : Separated i t) : Nonempty (Split t) := by
  have hζ := fourth hi
  refine ⟨4,inferInstance,choices hζ t,?_,?_⟩
  · intro y
    by_cases hn : (choices hζ t y).Nonempty
    · obtain ⟨a,ha⟩ := hn
      obtain ⟨τ,_,hτ⟩ := choice_spec hζ ha
      have hsub : choices hζ t y ⊆ choices hζ i (τ i) := by
        intro b hb
        obtain ⟨σ,rfl,hσ⟩ := choice_spec hζ hb
        rw [← h σ τ (hσ.trans hτ.symm)]
        exact choice_mem hζ _ _
      exact (Nat.mul_le_mul_left 2 (card_le_card hsub)).trans
        (half hζ adequate nonsquare (by simpa using hi) _)
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  filter_upwards [frob_residues hζ] with v hv
  exact ⟨_,choice_mem hζ _ _,hv⟩

end SquareProfile
end
