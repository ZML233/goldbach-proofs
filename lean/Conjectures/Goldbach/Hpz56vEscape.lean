import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin

theorem Conjectures.Goldbach.Hpz56vEscape : (by
  classical
  exact
    ∀ (X I : Finset ℕ) (R : ℕ → Finset ℕ) (H b : ℕ),
      3 ≤ I.card →
      let m := fun x => (I.filter (fun i => x ∈ R i)).card
      let T := ∑ x ∈ X, m x
      let d := I.card - 2
      let M := T + I.card * b + 2 * H - 2 * X.card
      2 * (T + H) + M / d * d * (d + 1) + M % d * (M % d + 1) <
        (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card) + 2 * X.card →
      (H < (X.filter (fun x => m x = 0)).card ∨
        ∃ i ∈ I, b < (X.filter (fun x => x ∈ R i ∧ m x = 1)).card)) := by
  classical
  intro X I R H b hi m T d M lt
  have pack : ∀ (X : Finset ℕ) (e : ℕ → ℕ) (M d : ℕ),
      0 < d → (∀ x ∈ X, e x ≤ d) → (∑ x ∈ X, e x) ≤ M →
      (∑ x ∈ X, e x * (e x + 1)) ≤
        M / d * d * (d + 1) + M  %  d * (M  %  d + 1) := by
    intro X e M d hd he h
    let F := fun n => n / d * d * (d+1) + n  %  d * (n  %  d + 1)
    have step (n a : ℕ) (ha : a ≤ d) : F n + a*(a+1) ≤ F (n+a) := by
      let r := n % d
      have hr : r < d := Nat.mod_lt _ hd
      have form (m) : F m + m % d*(d+1) = m*(d+1) + m % d*(m % d+1) := by
        unfold F
        rw [add_right_comm, ← Nat.add_mul,Nat.div_add_mod']
      have old := form n
      have new := form (n+a)
      have eq : (n+a) % d = (r+a) % d := Nat.mod_add_mod _ _ _ |>.symm
      rw [eq] at new
      change F n + r*(d+1) = n*(d+1) + r*(r+1) at old
      by_cases u : r+a < d
      · rw [Nat.mod_eq_of_lt u] at new
        nlinarith only [old,new,Nat.zero_le (r*a)]
      · let k := r+a-d
        have v : r+a = k+d := by unfold k; omega
        rw [v,Nat.add_mod_right,Nat.mod_eq_of_lt (show k < d by omega)] at new
        have b : k ≤ a := by omega
        have c : k ≤ r := by omega
        have z : 0 ≤ (a-k)*(r-k) := Nat.zero_le _
        have ne : k + (a-k) = a := by omega
        have nf : k + (r-k) = r := by omega
        have nd : d = k+(a-k)+(r-k) := by omega
        have bound : r*(r+1)+a*(a+1) ≤ d*(d+1)+k*(k+1) := by
          conv_lhs => rw [← ne,← nf]
          rw [nd]
          nlinarith only [z]
        nlinarith only [old,new,bound,congrArg (fun m => m*(d+1)) v]
    have mono : Monotone F := monotone_nat_of_le_succ fun n =>
      (Nat.le_add_right _ _).trans (step n 1 hd)
    refine le_trans ?_ (mono h)
    clear h
    induction X using Finset.induction_on with
    | empty => simp [F]
    | @insert i X hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,add_comm,add_comm (e i) (∑ x ∈ X, e x)]
      exact (Nat.add_le_add_right (ih fun j hj => he j (Finset.mem_insert_of_mem hj)) _).trans
        (step _ _ (he i (Finset.mem_insert_self _ _)))
  have inc : ∀ (X I : Finset ℕ) (R : ℕ → Finset ℕ),
      let m := fun x => (I.filter (fun i => x ∈ R i)).card
      (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card) + 2 * X.card =
        2 * ((∑ x ∈ X, m x) + (X.filter (fun x => m x = 0)).card) +
          ∑ x ∈ X, (m x - 2) * (m x - 2 + 1) := by
    intro X I R m
    have eq (i j) : (X ∩ R i ∩ R j).card =
        ∑ x ∈ X, if x ∈ R i ∧ x ∈ R j then 1 else 0 := by
      rw [← Finset.sum_filter,show X.filter (fun x => x ∈ R i ∧ x ∈ R j) = X ∩ R i ∩ R j by
        ext; simp]
      simp
    have e (x) : (∑ i ∈ I, ∑ j ∈ I.erase i, if x ∈ R i ∧ x ∈ R j then 1 else 0)
        = m x * (m x-1) := by
      let T := I.filter (fun i => x ∈ R i)
      have u (i) (hi : i ∈ I) :
          (∑ j ∈ I.erase i, if x ∈ R i ∧ x ∈ R j then 1 else 0) =
            if x ∈ R i then m x - 1 else 0 := by
        by_cases h : x ∈ R i
        · have sub : i ∈ T := Finset.mem_filter.mpr ⟨hi,h⟩
          simp only [h,true_and,ite_true]
          rw [← Finset.sum_filter,show (I.erase i).filter (fun j => x ∈ R j) = T.erase i by
            ext; simp [T,and_assoc]]
          simpa [m,T] using Finset.card_erase_of_mem sub
        · simp [h]
      rw [Finset.sum_congr rfl u,← Finset.sum_filter,Finset.sum_const]
      rfl
    have count :
        (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card) = ∑ x ∈ X, m x * (m x-1) := by
      simp only [eq,← e]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [count,show 2*X.card = ∑ _x ∈ X, 2 by simp [mul_comm],
      Finset.card_filter,← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    generalize m x = u
    cases u with
    | zero => simp
    | succ u =>
      cases u with
      | zero => simp
      | succ u =>
        rw [show u.succ.succ - 2 = u by omega,show u.succ.succ - 1 = u+1 by omega,
          ite_eq_right (show u.succ.succ ≠ 0 by omega)]
        ring
  by_contra! bad
  obtain ⟨hz,hu⟩ := bad
  have single : (X.filter (fun x => m x = 1)).card ≤ I.card*b := by
    have v := Finset.sum_le_sum hu
    rw [Finset.sum_const] at v
    refine le_trans (le_of_eq ?_) v
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : m x = 1
    · simp only [h, and_true, ite_true]
      rw [← Finset.card_filter]
      exact h.symm
    · simp [h]
  have identity : (∑ x ∈ X, (m x - 2)) + 2*X.card =
      T + (X.filter (fun x => m x = 1)).card + 2*(X.filter (fun x => m x = 0)).card := by
    unfold T
    rw [show 2*X.card = ∑ _i ∈ X, 2 by simp [mul_comm]]
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> omega
  have u := pack X (fun x => m x - 2) M d (by unfold d; omega)
    (fun x _ => Nat.sub_le_sub_right (Finset.card_filter_le _ _) 2)
    (by unfold M; omega)
  have e : (∑ i ∈ I, ∑ j ∈ I.erase i, (X ∩ R i ∩ R j).card) + 2 * X.card =
        2 * (T + (X.filter (fun x => m x = 0)).card) +
          ∑ x ∈ X, (m x - 2) * (m x - 2 + 1) := inc X I R
  omega
