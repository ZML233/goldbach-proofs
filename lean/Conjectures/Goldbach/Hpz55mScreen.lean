import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset

namespace GridScreen

private def base (n : ℕ) := ∑ i ∈ range n, i
private def grid (n T i : ℕ) := i + T/n + if n - T % n ≤ i then 1 else 0
private def cost (n s : ℕ) := ∑ i ∈ range n, (grid n (s-base n) i)^2

private theorem total {n : ℕ} (hn : 0 < n) (T : ℕ) :
    ∑ i ∈ range n, grid n T i = base n + T := by
  have hset : ((range n).filter fun i => n - T % n ≤ i) = Ico (n - T % n) n := by
    ext i
    simp [and_comm]
  have hm := Nat.mod_lt T hn
  unfold grid base
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, smul_eq_mul, sum_boole,
    hset, Nat.card_Ico, Nat.cast_id, add_assoc]
  have := Nat.div_add_mod T n
  omega

private theorem spread {n : ℕ} (x : ℕ → ℕ)
    (h : ∀ i j, i < j → j < n → x i < x j)
    (i j : ℕ) (hij : i ≤ j) (hj : j < n) : x i + j ≤ x j + i := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i
            exact le_rfl
  | succ j ih =>
    by_cases e : i = j+1
    · subst i
      exact le_rfl
    · have := ih (by omega) (by omega)
      have := h j (j+1) (by omega) hj
      omega

/-- The excess over the balanced grid changes sign at most once, ignoring ties. -/
private theorem balance {n : ℕ} (T : ℕ) (x : ℕ → ℕ)
    (h : ∀ i j, i < j → j < n → x i < x j)
    (he : ∑ i ∈ range n, grid n T i = ∑ i ∈ range n, x i) :
    ∑ i ∈ range n, (grid n T i)^2 ≤ ∑ i ∈ range n, (x i)^2 := by
  let U := (range n).filter fun i => grid n T i < x i
  by_cases hu : U.Nonempty
  · let k := U.min' hu
    have hk : k ∈ U := U.min'_mem hu
    have h1 := (mem_filter.mp hk).2
    have aux : ∀ i ∈ range n,
        (grid n T i)^2 + (2*grid n T k) * x i ≤
        (x i)^2 + (2*grid n T k) * grid n T i := by
      intro i hi
      rcases lt_or_ge i k with hl | hl
      · have h2 : x i ≤ grid n T i := by
          by_contra! hb
          exact hl.not_ge (U.min'_le i (mem_filter.mpr ⟨hi,hb⟩))
        have h3 : grid n T i ≤ grid n T k := by unfold grid; split_ifs <;> omega
        nlinarith [Nat.mul_le_mul h2 (show x i + grid n T i ≤ 2 * grid n T k by omega),
          Nat.mul_le_mul_left (x i) (show x i + grid n T i ≤ 2 * grid n T k by omega)]
      · have h2 : grid n T i ≤ x i := by
          have hx := spread x h k i hl (mem_range.mp hi)
          unfold grid at h1 ⊢
          split_ifs at * <;> omega
        have h3 : grid n T k ≤ grid n T i := by unfold grid; split_ifs <;> omega
        nlinarith
    have H := sum_le_sum aux
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, he] at H
    exact Nat.le_of_add_le_add_right H
  · have hx : ∀ i ∈ range n, x i ≤ grid n T i := by
      intro i hi
      by_contra! hb
      exact hu ⟨i,mem_filter.mpr ⟨hi,hb⟩⟩
    have hh : ∀ i ∈ range n, x i = grid n T i :=
      (sum_eq_sum_iff_of_le hx).mp he.symm
    exact le_of_eq (sum_congr rfl fun i hi => by rw [hh i hi])

private theorem bound (A : Finset ℕ) :
    base A.card ≤ ∑ i ∈ A, i ∧ cost A.card (∑ i ∈ A, i) ≤ ∑ i ∈ A, i^2 := by
  by_cases ha : A.card = 0
  · rw [ha]; simp [base,cost]
  let e := A.orderEmbOfFin rfl
  let x : ℕ → ℕ := fun i => if h : i < A.card then e ⟨i,h⟩ else 0
  have h : ∀ i j, i < j → j < A.card → x i < x j := by
    intro i j hij hj
    dsimp [x]
    rw [dite_eq_left (hij.trans hj),dite_eq_left hj]
    exact e.strictMono hij
  have hm : ∀ f : ℕ → ℕ, (∑ i ∈ A, f i) = ∑ i ∈ range A.card, f (x i) := by
    intro f
    calc
      _ = ∑ i : Fin A.card, f (e i) := by
        have hs := sum_map univ e.toEmbedding f
        rw [show univ.map e.toEmbedding = A from map_orderEmbOfFin_univ A rfl] at hs
        exact hs
      _ = ∑ i : Fin A.card, f (x i) := sum_congr rfl fun i _ => by simp [x,i.isLt]
      _ = _ := Fin.sum_univ_eq_sum_range (fun i => f (x i)) A.card
  have hb : base A.card ≤ ∑ i ∈ range A.card, x i := by
    exact sum_le_sum fun i hi => by
      have := spread x h 0 i (Nat.zero_le _) (mem_range.mp hi)
      omega
  rw [hm (fun i => i),hm (fun i => i^2)]
  refine ⟨hb,balance _ x h ?_⟩
  rw [total (Nat.pos_of_ne_zero ha)]
  exact Nat.add_sub_of_le hb

end GridScreen

theorem Conjectures.Goldbach.Hpz55mScreen : (by
  classical
  exact
    ∀ (A B : Finset ℕ),
      let h := (A ∩ B).card
      let c := A.card + B.card - h
      let S := (∑ i ∈ A, i) + ∑ i ∈ B, i
      let base := fun n => ∑ i ∈ Finset.range n, i
      let cost := fun n s : ℕ =>
        let T := s - base n
        ∑ i ∈ Finset.range n, (i + T/n + if n - T % n ≤ i then 1 else 0)^2
      ∃ s ≤ S, (h = 0 → s = 0) ∧ base h ≤ s ∧ base c ≤ S-s ∧
        cost h s + cost c (S-s) ≤ (∑ i ∈ A, i^2) + ∑ i ∈ B, i^2) := by
  intro A B
  have hx := GridScreen.bound (A ∩ B)
  have hy := GridScreen.bound (A ∪ B)
  have h0 := card_union_add_card_inter A B
  have h1 := sum_union_inter (s₁:=A) (s₂:=B) (f:=fun i => i)
  have h2 := sum_union_inter (s₁:=A) (s₂:=B) (f:=fun i => i^2)
  dsimp only
  refine ⟨∑ i ∈ A ∩ B, i, by omega, ?_, hx.1, ?_⟩
  · intro hh
    rw [card_eq_zero.mp hh, sum_empty]
  · rw [← h0,← h1,Nat.add_sub_cancel,Nat.add_sub_cancel,← h2]
    exact ⟨hy.1,by rw [add_comm]; exact Nat.add_le_add hy.2 hx.2⟩
