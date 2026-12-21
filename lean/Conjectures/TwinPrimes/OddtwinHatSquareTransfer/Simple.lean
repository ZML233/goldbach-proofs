import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Defs

namespace Hat
open Finset EightSecondProof
open scoped Classical
noncomputable section

def simple (i a : ℕ) (cut : ℝ) : Mark := by
  intro n ι inst deg S
  exact if (∀ x ∈ S, cut ≤ (deg x : ℝ) / n) ∧ (∑ x ∈ S, (deg x : ℝ) / n) ∈ box i
    then hat i a (∑ x ∈ S, (deg x : ℝ) / n) else 0

lemma simple_eq (i a : ℕ) (cut : ℝ) (n : ℕ) :
    plain i a cut n = Z (simple i a cut) n := by
  funext m
  simp only [plain, mass, Z, simple, ite_mul, zero_mul]
  refine sum_congr rfl fun S _ => ?_
  exact if_congr Iff.rfl rfl rfl

lemma simple_valid (i a : ℕ) (cut : ℝ) :
    Valid ((i : ℝ) / 7200) (((i : ℝ) + 1) / 7200) (simple i a cut) := by
  constructor
  · intro n ι η _ _ f deg S hf
    simp only [simple, Function.comp_apply, forall_mem_image, sum_image hf.injOn]
  · intro n ι _ deg S hn
    unfold simple at hn
    split at hn
    next h => exact ⟨h.2.1, h.2.2.le⟩
    next => exact (hn rfl).elim

lemma simple_bound (i a : ℕ) (cut : ℝ) (n : ℕ)
    {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι) :
    |simple i a cut n deg S| ≤ 1 := by
  unfold simple
  split
  next h => exact hat_bound i a h.2
  next => norm_num

lemma plain_bound (i a : ℕ) (cut : ℝ) (n : ℕ) (m : Multiset ℕ) :
    |plain i a cut n m| ≤ (2 : ℝ)^m.card := by
  rw [simple_eq, Z]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _S : Finset ↥(mLabels m), (1 : ℝ) := by
      refine sum_le_sum fun S _ => ?_
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact simple_bound i a cut n (fun x : ↥(mLabels m) => x.1.1) S
    _ = (2 : ℝ)^m.card := by
      rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_coe, card_mLabels,
        nsmul_eq_mul, mul_one]
      norm_cast

end
end Hat
