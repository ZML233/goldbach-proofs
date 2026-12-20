import Mathlib

open Finset

theorem Conjectures.Goldbach.Hpz52mSpacing : (by
  classical
  exact
    ∀ (S : Finset ℕ) (r u : ℕ → ℕ) (d H : ℕ),
      0 < d → Set.InjOn r (S : Set ℕ) →
      (∀ i ∈ S, 0 < r i ∧ d * r i ≤ u i) →
      let q := H / d
      let B := ∑ j ∈ Finset.range q, (H - d*(j+1))
      (∑ i ∈ S, (H-u i)) ≤ B ∧ 2*B = d*q*(q-1) + 2*q*(H % d)) := by
  classical
  intro S r u d H hd hr hu q B
  have hdq : d*q ≤ H := Nat.mul_div_le H d
  constructor
  · let T := S.filter (fun i => r i ≤ q)
    have he : (∑ i ∈ S, (H-u i)) = ∑ i ∈ T, (H-u i) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro i hi hi'
      have h : q < r i := lt_of_not_ge fun h => hi' (mem_filter.mpr ⟨hi,h⟩)
      exact Nat.sub_eq_zero_of_le (le_trans (le_of_lt (Nat.div_lt_iff_lt_mul hd |>.mp h |>.trans_eq (Nat.mul_comm _ _))) (hu i hi).2)
    let e i := r i - 1
    have ht : T.image e ⊆ range q := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      obtain ⟨hm,h⟩ := mem_filter.mp hi
      have := (hu i hm).1
      exact mem_range.mpr (by unfold e; omega)
    have hin : Set.InjOn e (↑T : Set ℕ) := by
      intro i hi j hj he
      have h1 := (mem_filter.mp hi).1
      have h2 := (mem_filter.mp hj).1
      have := (hu i h1).1
      have := (hu j h2).1
      apply hr h1 h2
      unfold e at he
      omega
    rw [he]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:= fun j => H - d*(j+1)) ht (by intros;omega))
    rw [sum_image hin]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hp,he⟩ := hu i (mem_filter.mp hi).1
    rw [show e i+1 = r i by unfold e; omega]
    exact Nat.sub_le_sub_left he _
  have aux (n : ℕ) (hn : d*n ≤ H) :
      2*(∑ j ∈ range n, (H-d*(j+1))) + d*n*(n+1) = 2*n*H := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := ih (by nlinarith)
      have := Nat.sub_add_cancel hn
      rw [sum_range_succ]
      nlinarith
  have hh : H % d+d*q = H := Nat.mod_add_div H d
  have he : d*q*(q-1)+d*q = d*q*q := by
    by_cases hz : q=0
    · simp [hz]
    rw [← Nat.mul_succ, show (q-1).succ = q from Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]
  unfold B
  nlinarith only [aux q hdq,he,congrArg (fun t => q*t) hh]
