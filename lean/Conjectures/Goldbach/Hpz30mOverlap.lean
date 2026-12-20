import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.Hpz30mOverlap : (by
  classical
  exact
    ∀ (J G : Finset ℕ) (B : ℕ → Finset ℕ) (h : ℕ → ℕ) (u : ℕ → ℕ → ℕ) (r : ℕ),
      0 < r → (∀ j ∈ J, h j ≤ (G ∩ B j).card) →
      (∀ j ∈ J, ∀ k ∈ J.erase j, (G ∩ B j ∩ B k).card ≤ u j k) →
      2*r*(∑ j ∈ J, h j) ≤ r*(r+1)*G.card + ∑ j ∈ J, ∑ k ∈ J.erase j, u j k) := by
  classical
  intro J G B h u r _ hh hu
  let b := fun (x j : ℕ) => if x ∈ B j then (1 : ℕ) else 0
  let t := fun x => ∑ j ∈ J, b x j
  let d := fun x => ∑ j ∈ J, ∑ k ∈ J.erase j, b x j * b x k
  have cnt (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
      (∑ x ∈ s, if p x then 1 else 0) = (s.filter p).card := by
    rw [← Finset.sum_filter]; simp
  have hsing (j : ℕ) : (∑ x ∈ G, b x j) = (G ∩ B j).card := by
    rw [show (∑ x ∈ G, b x j) = _ from cnt G (fun x => x ∈ B j)]
    congr 1
  have hpair (j k : ℕ) : (∑ x ∈ G, b x j * b x k) = (G ∩ B j ∩ B k).card := by
    trans ∑ x ∈ G, if x ∈ B j ∧ x ∈ B k then (1 : ℕ) else 0
    · apply Finset.sum_congr rfl; intro x hx
      by_cases hj : x ∈ B j <;> by_cases hk : x ∈ B k <;> simp [b,hj,hk]
    rw [cnt]; congr 1; ext x; simp [and_assoc]
  have hcount (x : ℕ) : d x + t x = t x * t x := by
    unfold d t
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mul_sum]
    convert Finset.sum_erase_add _ (fun k => b x j * b x k) hj using 1
    by_cases hj' : x ∈ B j <;> simp [b,hj']
  have hpoint (x : ℕ) : 2*r*t x ≤ r*(r+1) + d x := by
    have hx := hcount x
    by_cases hle : t x ≤ r
    · nlinarith [Nat.mul_le_mul hle (show t x ≤ r+1 by omega),
        Nat.sub_add_cancel hle, Nat.zero_le ((r - t x)*(r - t x+1))]
    · have hge : r+1 ≤ t x := by omega
      nlinarith [Nat.sub_add_cancel hge, Nat.zero_le ((t x-(r+1)) * (t x-(r+1)+1))]
  have htot : (∑ j ∈ J, h j) ≤ ∑ x ∈ G, t x := by
    unfold t
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun j hj => (hh j hj).trans_eq (hsing j).symm)
  have hd : (∑ x ∈ G, d x) ≤ ∑ j ∈ J, ∑ k ∈ J.erase j, u j k := by
    unfold d
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro j hj
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun k hk => (hpair j k).le.trans (hu j hj k hk))
  calc
    2*r*(∑ j ∈ J, h j) ≤ 2*r*(∑ x ∈ G, t x) := Nat.mul_le_mul_left _ htot
    _ = ∑ x ∈ G, 2*r*t x := Finset.mul_sum ..
    _ ≤ ∑ x ∈ G, (r*(r+1) + d x) := Finset.sum_le_sum (fun x _ => hpoint x)
    _ = r*(r+1)*G.card + ∑ x ∈ G, d x := by simp [Finset.sum_add_distrib, Nat.mul_comm]
    _ ≤ _ := Nat.add_le_add_left hd _