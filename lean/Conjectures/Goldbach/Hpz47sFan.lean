import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

theorem Conjectures.Goldbach.Hpz47sFan : (by
  classical
  exact
    ∀ (P : Finset ℕ) (A : ℕ → Finset ℕ) (k d : ℕ),
      (∀ x ∈ P, k ≤ (A x).card) →
      let Q := P.biUnion A
      k * P.card ≤ d * Q.card +
        ∑ S ∈ P.powersetCard (d + 1), (Q.filter (fun y => ∀ x ∈ S, y ∈ A x)).card) := by
  classical
  intro P A k d h Q
  let B := fun y => P.filter (fun x => y ∈ A x)
  have aux (m : ℕ) : m ≤ d + m.choose (d+1) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hd : d ≤ m
      · have t := Nat.choose_pos hd
        rw [Nat.choose_succ_succ]
        change m ≤ d + m.choose d.succ at ih
        omega
      · omega
  have e : ∑ x ∈ P, (A x).card = ∑ y ∈ Q, (B y).card := by
    have a (x) (hx : x ∈ P) : (A x).card = ∑ y ∈ Q, if y ∈ A x then 1 else 0 := by
      rw [Finset.sum_boole,Nat.cast_id]
      congr 1
      ext y
      rw [Finset.mem_filter]
      exact (and_iff_right_of_imp fun hy => Finset.mem_biUnion.mpr ⟨x,hx,hy⟩).symm
    rw [Finset.sum_congr rfl a,Finset.sum_comm]
    simp only [B,Finset.sum_boole,Nat.cast_id]
  have eq : (∑ S ∈ P.powersetCard (d+1), (Q.filter (fun y => ∀ x ∈ S, y ∈ A x)).card) =
      ∑ y ∈ Q, (B y).card.choose (d+1) := by
    have a (S : Finset ℕ) : (Q.filter (fun y => ∀ x ∈ S, y ∈ A x)).card =
        ∑ y ∈ Q, if ∀ x ∈ S, y ∈ A x then 1 else 0 := by rw [Finset.sum_boole,Nat.cast_id]
    simp only [a]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_boole,Nat.cast_id,← Finset.card_powersetCard]
    congr 1
    ext S
    simp only [B,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_iff]
    grind
  have t := Finset.sum_le_sum h
  rw [Finset.sum_const,Nat.nsmul_eq_mul,mul_comm,e] at t
  rw [eq,mul_comm d,← Nat.nsmul_eq_mul Q.card d,← Finset.sum_const,← Finset.sum_add_distrib]
  exact t.trans (Finset.sum_le_sum fun _ _ => aux _)
