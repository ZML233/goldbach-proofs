import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Conjectures.CaccettaHaggkvist.TargetAlphaThreeFourFreeCore.Pocket
-- SPDX-License-Identifier: Apache-2.0

/-!
# Four-free oriented graphs of independence number at most three

Consider a minimum positive two-ball and the vertices whose successors
stay inside it. Their incidence with the boundary gives a strict degree-sum
inequality. Restrict it to the vertices sending and receiving in pairs from
independent triples. A vertex of excess outdegree gives each successor the
same fraction of its excess. Every vertex of nonpositive excess receives
strictly more than its deficit, contradicting the degree sum identity.
-/

namespace ShortCore
open Finset OddTower
open scoped Classical
noncomputable section

variable {V : Type} {A : V → V → Prop} {D S F J : Finset V} {r n : ℕ} {a v : V}

/-- Compare the total indegree i of j predecessors with their smallest
outdegree m. The two upper bounds on i use the degree bound on each
vertex and the count of internal edges of the predecessor set. -/
private lemma numeric (f j n k p m i : ℕ)
    (size : j ≤ n) (bound : 100*p + 71*n < 100*(k+j))
    (hi : f < m+k) (big : f < m+n) (nm : n < m)
    (each : i + j*m ≤ j*f) (total : 2*i + j*j + 2*(j*k) ≤ 2*(j*f)) :
    p*m + i < (k+j)*m := by
  have pos : 0 < m := by omega
  have pr := Nat.mul_lt_mul_of_pos_right bound pos
  by_cases h : 3*f ≤ 5*m
  · have a := Nat.mul_le_mul_left j h
    have b := Nat.mul_le_mul_right m size
    have c := Nat.zero_le (j*m)
    ring_nf at a b c pr each ⊢
    omega
  have u : 2*m ≤ 3*n := by omega
  have a := Nat.mul_le_mul_left j hi.le
  have b := Nat.mul_le_mul_left n u
  have le : 2*m*j + n*n ≤ 2*m*n + j*j := by
    have l := Nat.mul_le_mul_right (n-j) (show n+j ≤ 2*m by omega)
    rw [Nat.mul_sub,Nat.mul_sub] at l
    have l₁ := Nat.mul_le_mul_left (n+j) size
    have l₂ := Nat.mul_le_mul_left (2*m) size
    have q : (n+j)*n + 2*m*j ≤ 2*m*n + (n+j)*j := by omega
    ring_nf at q ⊢
    omega
  ring_nf at a b pr total le ⊢
  omega

lemma Payment.control (q : Payment A F v J n) (g : No4 A)
    (ha : a ∈ J) (mi : ∀ b ∈ J, load A F a ≤ load A F b) :
    (prevIn A F v).card * load A F a + (∑ b ∈ J, (prevIn A F b).card) <
      (load A F v + J.card) * load A F a := by
  have h := sum_le_sum (s := J) (fun b hb =>
    show (prevIn A F b).card + load A F a ≤ F.card by
      have := g.degrees F b
      have := mi b hb
      omega)
  simp only [sum_add_distrib,sum_const,smul_eq_mul] at h
  obtain ⟨k,l,p⟩ := q.high _ ha
  exact numeric _ _ _ _ _ _ _ q.size q.bound k l p h (q.inSum g)

def fee (A : V → V → Prop) (F : Finset V) (a : V) : ℚ :=
  if (prevIn A F a).card < load A F a then
    1 - (prevIn A F a).card / (load A F a : ℚ) else 0

lemma fee_nn (A : V → V → Prop) (F : Finset V) (a : V) : 0 ≤ fee A F a := by
  unfold fee
  split
  next h =>
    have k : (0 : ℚ) < load A F a := by exact_mod_cast (show 0 < load A F a by omega)
    exact sub_nonneg.mpr ((div_le_iff₀ k).mpr (by rw [one_mul]; exact_mod_cast h.le))
  exact le_rfl

lemma fee_high (h : (prevIn A F a).card < load A F a) :
    (prevIn A F a).card + (load A F a : ℚ) * fee A F a = load A F a := by
  have pos : (0 : ℚ) < load A F a := by exact_mod_cast (show 0 < load A F a by omega)
  rw [fee,ite_eq_left h,mul_sub,mul_one,mul_div_cancel₀ _ pos.ne']
  ring

lemma Payment.paid (q : Payment A F v J n) (g : No4 A)
    (lo : load A F v ≤ (prevIn A F v).card) :
    ((prevIn A F v).card : ℚ) < load A F v + ∑ a ∈ prevIn A F v, fee A F a := by
  obtain ⟨x,hx,mi⟩ := J.exists_min_image (load A F) q.ne
  have pos : (0 : ℚ) < load A F x := by
    exact_mod_cast (show 0 < load A F x from Nat.zero_le n |>.trans_lt (q.high _ hx).2.2)
  have sm : (∑ a ∈ J, (1 - (prevIn A F a).card / (load A F x : ℚ))) ≤
      ∑ a ∈ J, fee A F a := by
    apply sum_le_sum
    intro a ha
    have h : (prevIn A F a).card < load A F a := by
      have := g.degrees F v
      have := g.degrees F a
      have := (q.high a ha).1
      omega
    rw [fee,ite_eq_left h]
    exact sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg _) pos
      (by exact_mod_cast mi a ha)) 1
  have le := sm.trans (sum_le_sum_of_subset_of_nonneg q.sub (fun a _ _ => fee_nn A F a))
  apply lt_of_lt_of_le _ (add_le_add_right le (load A F v : ℚ))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_div,← Nat.cast_sum]
  have h : ((prevIn A F v).card : ℚ) * load A F x + ↑(∑ a ∈ J, (prevIn A F a).card) <
      ((load A F v : ℚ) + J.card)*load A F x := by
    exact_mod_cast q.control g hx mi
  have cmp : (↑(∑ a ∈ J, (prevIn A F a).card) : ℚ) / load A F x <
      (load A F v : ℚ) + J.card - (prevIn A F v).card := by
    apply (div_lt_iff₀ pos).mpr
    rw [sub_mul]
    exact lt_sub_iff_add_lt'.mpr h
  linarith only [cmp]

lemma sum_fees (A : V → V → Prop) (F : Finset V) :
    (∑ v ∈ F, ∑ a ∈ prevIn A F v, fee A F a) =
      ∑ a ∈ F, (load A F a : ℚ) * fee A F a := by
  simp only [prevIn,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

lemma Inner.impossible [Fintype V] (p : Inner A r D S) : False := by
  let F := pairs A D ∪ sendsPair A D
  have e : Active A D F := rfl
  have ne : F.Nonempty := p.hasPair.mono subset_union_left
  let costIn := fun v => ((prevIn A F v).card : ℚ) + (load A F v : ℚ) * fee A F v
  let costOut := fun v => (load A F v : ℚ) + ∑ a ∈ prevIn A F v, fee A F a
  have strict (v) (hv : v ∈ F) (lo : load A F v ≤ (prevIn A F v).card) :
      costIn v < costOut v := by
    obtain ⟨_,_,q⟩ := p.payment e hv lo
    have z : fee A F v = 0 := ite_eq_right lo.not_gt
    unfold costIn costOut
    rw [z,mul_zero,add_zero]
    exact q.paid p.no lo
  have all (v) (hv : v ∈ F) : costIn v ≤ costOut v := by
    rcases lt_or_ge (prevIn A F v).card (load A F v) with h|h
    · unfold costIn costOut
      rw [fee_high h]
      exact le_add_of_nonneg_right (sum_nonneg fun a _ => fee_nn A F a)
    exact (strict v hv h).le
  obtain ⟨v,hv,lo⟩ := balance A ne
  have lt := sum_lt_sum all ⟨v,hv,strict v hv lo⟩
  unfold costIn costOut at lt
  rw [sum_add_distrib,sum_add_distrib,sum_fees,← Nat.cast_sum,← Nat.cast_sum,
    sum_degrees] at lt
  exact (lt_irrefl _) lt

theorem Core.impossible [Fintype V] [Nonempty V] (g : Core A r) : False := by
  obtain ⟨_,_,p⟩ := g.inner
  exact p.impossible

end
end ShortCore

theorem Conjectures.CaccettaHaggkvist.TargetAlphaThreeFourFreeCore : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let OutTwo : Rel → V → Finset V := fun A v =>
      Finset.univ.filter (fun w => w ≠ v ∧ ¬ A v w ∧ ∃ u, A v u ∧ A u w)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let FourFree : Rel → Prop := fun A =>
      (∀ i, ¬ A i i) ∧ ¬ Cycle A 2 ∧ ¬ Cycle A 3 ∧ ¬ Cycle A 4
    let IndepSet : Rel → Finset V → Prop := fun A S =>
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ A x y
    let IndepEq : Rel → ℕ → Prop := fun A a =>
      (∀ S : Finset V, IndepSet A S → S.card ≤ a) ∧ ∃ S : Finset V, IndepSet A S ∧ S.card = a
    let IsClique : Rel → Finset V → Prop := fun A K =>
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
    let ThreeCliques : Rel → Prop := fun A =>
      ∃ K1 K2 K3 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ IsClique A K3 ∧
        ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3
    let OutCycle567 : Rel → V → Prop := fun A v =>
      ∃ m, 5 ≤ m ∧ m ≤ 7 ∧ ∃ f : Fin m → V, Function.Injective f ∧ (∀ i, A v (f i)) ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    ∀ A r, FourFree A → Prem A r → IndepEq A 3 → ¬ ThreeCliques A → 5 ≤ r →
      100000 * r < 28866 * Fintype.card V → 3 * r < Fintype.card V → Fintype.card V ≤ 4 * r →
      Cycle A 5 → (∃ v0, (OutTwo A v0).card < r ∧ OutCycle567 A v0) → False) := by
  classical
  intro V inst ne
  dsimp only
  intro A r free prem ind _ _ _ _ size _ _
  have no : ShortCore.No4 A := by
    apply OddTower.none free.1
    intro m lo hi
    rcases show m = 2 ∨ m = 3 ∨ m = 4 by omega with rfl|rfl|rfl
    · exact free.2.1
    · exact free.2.2.1
    exact free.2.2.2
  exact ShortCore.Core.impossible (A := A) (r := r) ⟨prem.1,prem.2.2,no,ind.1,size⟩
