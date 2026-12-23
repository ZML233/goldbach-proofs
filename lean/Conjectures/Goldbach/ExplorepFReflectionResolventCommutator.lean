import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExplorepFReflectionResolventCommutator : (by
  classical
  exact ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (N-m).Prime ∧
      (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let B := A.filter (fun m => m.Prime)
    let d := fun m : ℕ => ∑ j ∈ (Finset.Ico 2 m).filter (fun j => j ∣ m), j
    let x := fun m : ℕ => (d m : ℝ)^2 / (m : ℝ)
    let I := A ∪ A.image (fun m => N-m)
    let U := fun f : ℕ → ℝ => fun m : ℕ => f (N-m)
    let V := fun f : ℕ → ℝ => fun m : ℕ => f m / (1+x m)
    let e := fun _ : ℕ => (1:ℝ)
    (∑ m ∈ I, (U (V e) m - V (U e) m)^2) =
      2 * ∑ m ∈ A, (x m / (1+x m))^2) := by
  classical
  intro N _ _ A _ d x I U V e
  let r : ℕ → ℕ := fun m => N-m
  let F : ℕ → ℝ := fun m => (1/(1+x (r m))-1/(1+x m))^2
  let G : ℕ → ℝ := fun m => (x m/(1+x m))^2
  change (∑ m ∈ A ∪ A.image r, F m) = 2 * ∑ m ∈ A, G m
  have hle {m : ℕ} (hm : m ∈ A) : m ≤ N :=
    (Finset.mem_range.mp (Finset.mem_filter.mp hm).1).le
  have hprime {m : ℕ} (hm : m ∈ A) : (r m).Prime :=
    (Finset.mem_filter.mp hm).2.2.2.1
  have hrev {m : ℕ} (hm : m ≤ N) : r (r m) = m := by
    dsimp [r]; omega
  have h0 {m : ℕ} (hm : m.Prime) : x m = 0 := by
    have hd : d m = 0 := by
      dsimp [d]
      apply Finset.sum_eq_zero
      intro j hj
      have hjb := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      have h := (Nat.dvd_prime hm).mp (Finset.mem_filter.mp hj).2
      omega
    change (d m : ℝ)^2/(m:ℝ) = 0
    rw [hd]
    simp
  have hnon (m : ℕ) : 0 ≤ x m := div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hA : (∑ m ∈ A, F m) = ∑ m ∈ A, G m := by
    apply Finset.sum_congr rfl
    intro m hm
    change (1/(1+x (r m))-1/(1+x m))^2=(x m/(1+x m))^2
    rw [h0 (hprime hm), add_zero, div_one]
    have hn : 1+x m ≠ 0 := by
      exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (hnon m))
    field_simp [hn]
    <;> ring
  have hInj : Set.InjOn r (A : Set ℕ) := by
    intro m hm n hn h
    rw [← hrev (hle hm), ← hrev (hle hn), h]
  have hI : (∑ m ∈ A.image r, F m) = ∑ m ∈ A, F m := by
    rw [Finset.sum_image hInj]
    apply Finset.sum_congr rfl
    intro m hm
    change (1/(1+x (r (r m)))-1/(1+x (r m)))^2 =
      (1/(1+x (r m))-1/(1+x m))^2
    rw [hrev (hle hm)]
    ring
  have hZ : (∑ m ∈ A ∩ A.image r, F m) = 0 := by
    apply Finset.sum_eq_zero
    intro m hm
    obtain ⟨ha,hi⟩ := Finset.mem_inter.mp hm
    obtain ⟨n,hn,hr⟩ := Finset.mem_image.mp hi
    have hp : m.Prime := hr ▸ hprime hn
    simp only [F, h0 hp, h0 (hprime ha), sub_self, zero_pow (by decide : (2:ℕ) ≠ 0)]
  calc
    _ = (∑ m ∈ A, F m) + ∑ m ∈ A.image r, F m := by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := A.image r) (f := F)
      simpa only [hZ, add_zero] using h
    _ = _ := by rw [hI,hA,two_mul]
