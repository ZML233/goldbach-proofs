import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace Conjectures.Goldbach

private noncomputable def ct (A U : Finset ℤ) (x : ℤ) : ℤ :=
  ((A.filter (fun a => x-a ∈ U)).card : ℤ)

private theorem countPair (A T U V : Finset ℤ) :
    (∑ a ∈ A, ∑ b ∈ A, ((U.filter (fun u => a+u ∈ T ∧ a+u-b ∈ V)).card : ℤ)) =
    ∑ x ∈ T, ct A U x * ct A V x := by
  classical
  let F := fun (a b x : ℤ) => (if x-a ∈ U ∧ x-b ∈ V then (1:ℤ) else 0)
  have reindex (a b : ℤ) :
      ((U.filter (fun u => a+u ∈ T ∧ a+u-b ∈ V)).card : ℤ) = ∑ x ∈ T, F a b x := by
    dsimp [F]
    rw [Finset.sum_boole]
    congr 1
    refine Finset.card_bij' (fun u _ => a+u) (fun x _ => x-a) ?_ ?_ ?_ ?_
    · intro u hu
      simpa [Finset.mem_filter, and_assoc, and_left_comm, and_comm] using hu
    · intro x hx
      have e : a + (x-a) = x := by omega
      simpa [Finset.mem_filter, e, and_assoc, and_left_comm, and_comm] using hx
    · intros; omega
    · intros; omega
  simp_rw [reindex]
  calc
    (∑ a ∈ A, ∑ b ∈ A, ∑ x ∈ T, F a b x) =
      ∑ a ∈ A, ∑ x ∈ T, ∑ b ∈ A, F a b x := by
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      unfold ct
      rw [← Finset.sum_boole, ← Finset.sum_boole, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      by_cases ha : x-a ∈ U <;> by_cases hb : x-b ∈ V <;> simp [F, ha, hb]

theorem Hpj18aShiftEnergy : (by
  classical
  exact
    ∀ (A B T : Finset ℤ) (h : ℤ),
    let D := B.image (fun b => b-h)
    let P := D \ B
    let M := B \ D
    let r := fun x : ℤ => ((A.filter (fun a => x-a ∈ B)).card : ℤ)
    let C := fun U V : Finset ℤ =>
      ∑ a ∈ A, ∑ b ∈ A, ((U.filter (fun u => a+u ∈ T ∧ a+u-b ∈ V)).card : ℤ)
    (∑ x ∈ T, (r (x+h)-r x)^2) + 2*C P M = C P P + C M M) := by
  classical
  intro A B T h
  dsimp only
  simp_rw [countPair]
  change (∑ x ∈ T, (ct A B (x+h) - ct A B x)^2) +
    2 * (∑ x ∈ T, ct A (B.image (fun b => b-h) \ B) x *
      ct A (B \ B.image (fun b => b-h)) x) = _
  let D := B.image (fun b => b-h)
  change _ = (∑ x ∈ T, ct A (D \ B) x * ct A (D \ B) x) +
    (∑ x ∈ T, ct A (B \ D) x * ct A (B \ D) x)
  have shift (x : ℤ) : ct A B (x+h) = ct A D x := by
    unfold ct
    congr 2
    ext a
    simp only [D, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨ha, x+h-a, hb, by omega⟩
    · rintro ⟨ha, b, hb, he⟩
      exact ⟨ha, (show x+h-a = b by omega) ▸ hb⟩
  have boundary (x : ℤ) : ct A D x - ct A B x =
      ct A (D \ B) x - ct A (B \ D) x := by
    unfold ct
    simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hd : x-a ∈ D <;> by_cases hb : x-a ∈ B <;>
      simp [Finset.mem_sdiff, hd, hb]
  simp_rw [shift, boundary, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

