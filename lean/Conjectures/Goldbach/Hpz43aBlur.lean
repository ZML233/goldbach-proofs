import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Union

open Finset

theorem Conjectures.Goldbach.Hpz43aBlur : (by
  classical
  exact
    ∀ (L R : Finset ℕ) (u v : ℕ → ℤ) (h : ℕ),
      let W := fun t : ℤ => Finset.Icc (t - h) (t + h)
      (∑ c ∈ L.biUnion (fun i => W (u i)),
        (L.filter (fun i => c ∈ W (u i))).card *
        (R.filter (fun j => c ∈ W (v j))).card) =
        ∑ i ∈ L, ∑ j ∈ R, (2*h+1 - (u i - v j).natAbs)) := by
  classical
  intro L R u v h W
  let C := L.biUnion (fun i => W (u i))
  have count (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ i ∈ S, if p i then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
  simp only [count, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  let J := Icc (max (u i - h) (v j - h)) (min (u i + h) (v j + h))
  have hj (c : ℤ) : c ∈ J ↔ c ∈ W (u i) ∧ c ∈ W (v j) := by
    simp only [J,W,mem_Icc,max_le_iff,le_min_iff]
    grind only
  have sub : J ⊆ C := fun c hc => mem_biUnion.mpr ⟨i,hi,((hj c).mp hc).1⟩
  calc
    _ = J.card := by
      rw [card_eq_sum_ite sub]
      apply sum_congr rfl
      intro c _
      by_cases a : c ∈ W (u i) <;> by_cases b : c ∈ W (v j) <;> simp [hj,a,b]
    _ = 2*h+1 - (u i-v j).natAbs := by
      dsimp only [J]
      rw [Int.card_Icc]
      omega
