import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

namespace Hph18aRowLinksAux

open Finset

private lemma nat_sum_comm {α β : Type*} [DecidableEq α] (s : Finset α) (t : Finset β)
    (f : α → β → ℕ) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
      rw [Finset.sum_insert hau, ih, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by rw [Finset.sum_insert hau]

private lemma nat_sum_le_sum {α : Type*} [DecidableEq α] (s : Finset α) (f g : α → ℕ)
    (h : ∀ a ∈ s, f a ≤ g a) : ∑ a ∈ s, f a ≤ ∑ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
      rw [Finset.sum_insert hat, Finset.sum_insert hat]
      exact Nat.add_le_add (h a (Finset.mem_insert_self a t))
        (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

private lemma two_mul_le_desc2_add (K m : ℕ) :
    2 * K * m ≤ m * (m - 1) + K * (K + 1) := by
  rcases m with _ | m
  · simp
  · have h : ((2 * K * (m + 1) : ℕ) : ℤ) ≤ (((m + 1) * m + K * (K + 1) : ℕ) : ℤ) := by
      push_cast
      have hdiff : ((m : ℤ) + 1) * (m : ℤ) + (K : ℤ) * ((K : ℤ) + 1) -
          2 * (K : ℤ) * ((m : ℤ) + 1) =
          ((m : ℤ) - (K : ℤ)) * ((m : ℤ) - (K : ℤ) + 1) := by ring
      have hprod : 0 ≤ ((m : ℤ) - (K : ℤ)) * ((m : ℤ) - (K : ℤ) + 1) := by
        rcases le_or_gt 0 ((m : ℤ) - (K : ℤ)) with h0 | h0
        · exact Int.mul_nonneg h0 (by omega)
        · have heq : ((m : ℤ) - (K : ℤ)) * ((m : ℤ) - (K : ℤ) + 1) =
              (-((m : ℤ) - (K : ℤ))) * (-((m : ℤ) - (K : ℤ) + 1)) := by ring
          rw [heq]
          exact Int.mul_nonneg (by omega) (by omega)
      omega
    exact Int.ofNat_le.mp h

private lemma descFactorial_three (n : ℕ) :
    n.descFactorial 3 = n * ((n - 1) * (n - 2)) := by
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
  ring

end Hph18aRowLinksAux

theorem Conjectures.Goldbach.Hph18aRowLinks : (by
  classical
  exact
    ∀ A B T : Finset ℤ, ∀ J : Finset ℕ, ∀ g : ℤ → ℤ → ℕ,
    (∀ a ∈ A, ∀ x ∈ T, x-a ∈ B → g a x ∈ J) →
    ∀ k : ℤ → ℕ → ℕ,
    let r := fun x : ℤ => (A.filter (fun a => x-a ∈ B)).card
    let R := fun (a : ℤ) (j : ℕ) => T.filter (fun x => x-a ∈ B ∧ g a x = j)
    let d := fun (a : ℤ) (j : ℕ) => ∑ b ∈ A.erase a, ((R a j).filter (fun x => x-b ∈ B)).card
    (∑ a ∈ A, ∑ j ∈ J, 2*k a j*d a j) ≤
      (∑ x ∈ T, (r x).descFactorial 3) +
        ∑ a ∈ A, ∑ j ∈ J, k a j*(k a j+1)*(R a j).card) := by
  classical
  intro A B T J g hg k r R d
  let f : ℤ → ℕ := fun x => (r x - 1) * (r x - 2)
  have hd_eq : ∀ a ∈ A, ∀ j : ℕ, d a j = ∑ x ∈ R a j, (r x - 1) := by
    intro a ha j
    dsimp [d]
    have hcard : ∀ b ∈ A.erase a,
        ((R a j).filter (fun x => x - b ∈ B)).card =
          ∑ x ∈ R a j, if x - b ∈ B then 1 else 0 := by
      intro b _
      rw [Finset.card_filter]
    rw [Finset.sum_congr rfl hcard, Hph18aRowLinksAux.nat_sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.card_filter]
    have hxB : x - a ∈ B := (Finset.mem_filter.mp hx).2.1
    have hfilt : (A.erase a).filter (fun b => x - b ∈ B) =
        (A.filter (fun b => x - b ∈ B)).erase a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hxB⟩)]
  have hpoint : ∀ a ∈ A, ∀ j ∈ J,
      2 * k a j * d a j ≤ (∑ x ∈ R a j, f x) + k a j * (k a j + 1) * (R a j).card := by
    intro a ha j _
    rw [hd_eq a ha j, Finset.mul_sum]
    calc ∑ x ∈ R a j, 2 * k a j * (r x - 1)
        ≤ ∑ x ∈ R a j, (f x + k a j * (k a j + 1)) := by
          refine Hph18aRowLinksAux.nat_sum_le_sum (R a j) _ _ fun x _ => ?_
          dsimp [f]
          have hsub : r x - 1 - 1 = r x - 2 := Nat.sub_sub (r x) 1 1
          rw [← hsub]
          exact Hph18aRowLinksAux.two_mul_le_desc2_add (k a j) (r x - 1)
      _ = (∑ x ∈ R a j, f x) + ∑ _x ∈ R a j, k a j * (k a j + 1) :=
          Finset.sum_add_distrib
      _ = (∑ x ∈ R a j, f x) + k a j * (k a j + 1) * (R a j).card := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
  have hsum_le :
      (∑ a ∈ A, ∑ j ∈ J, 2 * k a j * d a j) ≤
        (∑ a ∈ A, ∑ j ∈ J, ∑ x ∈ R a j, f x) +
          ∑ a ∈ A, ∑ j ∈ J, k a j * (k a j + 1) * (R a j).card := by
    calc ∑ a ∈ A, ∑ j ∈ J, 2 * k a j * d a j
        ≤ ∑ a ∈ A, ∑ j ∈ J, ((∑ x ∈ R a j, f x) + k a j * (k a j + 1) * (R a j).card) := by
          refine Hph18aRowLinksAux.nat_sum_le_sum A _ _ fun a ha => ?_
          exact Hph18aRowLinksAux.nat_sum_le_sum J _ _ fun j hj => hpoint a ha j hj
      _ = ∑ a ∈ A, ((∑ j ∈ J, ∑ x ∈ R a j, f x) +
            ∑ j ∈ J, k a j * (k a j + 1) * (R a j).card) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib
      _ = (∑ a ∈ A, ∑ j ∈ J, ∑ x ∈ R a j, f x) +
            ∑ a ∈ A, ∑ j ∈ J, k a j * (k a j + 1) * (R a j).card :=
          Finset.sum_add_distrib
  have htriple :
      (∑ a ∈ A, ∑ j ∈ J, ∑ x ∈ R a j, f x) = ∑ x ∈ T, (r x).descFactorial 3 := by
    have hinner : ∀ a ∈ A,
        (∑ j ∈ J, ∑ x ∈ R a j, f x) = ∑ x ∈ T, if x - a ∈ B then f x else 0 := by
      intro a ha
      have hR_sum : ∀ j ∈ J,
          (∑ x ∈ R a j, f x) = ∑ x ∈ T, if x - a ∈ B ∧ g a x = j then f x else 0 := by
        intro j _
        dsimp [R]
        rw [Finset.sum_filter]
      rw [Finset.sum_congr rfl hR_sum, Hph18aRowLinksAux.nat_sum_comm]
      refine Finset.sum_congr rfl fun x hx => ?_
      by_cases hxB : x - a ∈ B
      · simp [hxB, hg a ha x hx hxB]
      · simp [hxB]
    rw [Finset.sum_congr rfl hinner, Hph18aRowLinksAux.nat_sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    exact (Hph18aRowLinksAux.descFactorial_three (r x)).symm
  rw [← htriple]
  exact hsum_le
