import Conjectures.Cuts.Refuteff6e2a7d2766564563e7c4fa.ArcBase

/-!
Truncated inclusion-exclusion for a complex sequence. At a node, S
contains the selected divisors and Q the primes still to be processed.
The discrepancy has the same deletion identity as the exact sum.
This permits stopping at cardinality j without a parity restriction.
-/

namespace GN06.Arc.Sieve

open Finset
open GN06.Centers (modulus)
noncomputable section

variable {R Q S : Finset ℕ} {p j J : ℕ}

def clean (Q : Finset ℕ) : ℝ := ∏ p ∈ Q, (1 - 1 / (p:ℝ))

def den (S : Finset ℕ) : ℝ := 1 / (modulus S : ℝ)

def sift (J : ℕ) (y : ℕ → ℕ) (A : ℕ → ℂ) (Q S : Finset ℕ) : ℂ :=
  ∑ n ∈ range J, if (∀ p ∈ Q, ¬p ∣ y n) ∧ (∀ p ∈ S, p ∣ y n) then A n else 0

def dev (J : ℕ) (y : ℕ → ℕ) (A : ℕ → ℂ) (Q S : Finset ℕ) : ℂ :=
  sift J y A Q S - (clean Q : ℂ) * (den S : ℂ) * ∑ n ∈ range J, A n

theorem den_nonneg (S : Finset ℕ) : 0 ≤ den S := by
  unfold den
  positivity

theorem den_insert (hs : p ∉ S) : den (insert p S) = 1 / (p:ℝ) * den S := by
  rw [den, den, modulus, modulus, prod_insert hs, Nat.cast_mul, div_mul_div_comm, one_mul]

theorem dev_insert (J : ℕ) (y : ℕ → ℕ) (A : ℕ → ℂ) (hq : p ∉ Q) (hs : p ∉ S) :
    dev J y A (insert p Q) S = dev J y A Q S - dev J y A Q (insert p S) := by
  have he : sift J y A (insert p Q) S = sift J y A Q S - sift J y A Q (insert p S) := by
    rw [sift, sift, sift, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : p ∣ y n <;> simp [h]
  have hc : clean (insert p Q) = (1 - 1 / (p:ℝ)) * clean Q := prod_insert hq
  rw [dev, dev, dev, he, hc, den_insert hs, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- Charge each selected set only once. Branches with j selected primes
stop even if some primes of Q remain unprocessed. -/
theorem truncate {y : ℕ → ℕ} {A : ℕ → ℂ} {w : Finset ℕ → ℝ}
    (hw : ∀ S, 0 ≤ w S)
    (hleaf : ∀ S ⊆ R, S.card ≤ j → ‖dev J y A ∅ S‖ ≤ w S)
    (hstop : ∀ S ⊆ R, S.card = j → ∀ Q ⊆ R, ‖dev J y A Q S‖ ≤ w S) :
    ‖dev J y A R ∅‖ ≤ ∑ S ∈ R.powerset, w S := by
  have walk (Q : Finset ℕ) (hq : Q ⊆ R) (S : Finset ℕ) (hs : S ⊆ R)
      (hd : Disjoint Q S) (hj : S.card ≤ j) :
      ‖dev J y A Q S‖ ≤ ∑ U ∈ Q.powerset, w (S ∪ U) := by
    induction Q using Finset.induction_on generalizing S with
    | empty => simpa using hleaf S hs hj
    | @insert p Q hnot ih =>
      obtain ⟨hp,hq'⟩ := insert_subset_iff.mp hq
      obtain ⟨hp',hd'⟩ := disjoint_insert_left.mp hd
      by_cases hj' : S.card = j
      · refine (hstop S hs hj' _ hq).trans ?_
        have he := single_le_sum (s := (insert p Q).powerset)
          (f := fun U => w (S ∪ U)) (fun _ _ => hw _) (mem_powerset.mpr (empty_subset _))
        simpa only [union_empty] using he
      rw [dev_insert J y A hnot hp', sum_powerset_insert hnot]
      have hs' : insert p S ⊆ R := insert_subset_iff.mpr ⟨hp,hs⟩
      have hd'' : Disjoint Q (insert p S) := disjoint_insert_right.mpr ⟨hnot,hd'⟩
      have hj'' : (insert p S).card ≤ j := by rw [card_insert_of_notMem hp']; omega
      refine (norm_sub_le ..).trans (add_le_add (ih hq' S hs hd' hj) ?_)
      have he (U : Finset ℕ) : insert p S ∪ U = S ∪ insert p U := by
        ext q
        simp only [mem_union, mem_insert]
        tauto
      simpa only [he] using ih hq' (insert p S) hs' hd'' hj''
  simpa using walk R (Subset.refl R) ∅ (empty_subset _) (by simp) (by simp)

end
end GN06.Arc.Sieve
