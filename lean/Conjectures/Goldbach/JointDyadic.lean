import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
open scoped BigOperators

private theorem joint_split : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
    let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
    let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
    let H := fun S : Finset ℕ => ((S.filter (fun m => m.Prime ∧ (N-m).Prime)).card : ℝ)
    let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
    let L := fun S : Finset ℕ => if H S < E S then E S - H S + H S * Real.log (H S / E S) else 0
    let T := fun q r : ℕ => W.filter (fun m => m % q = r)
    let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
    let D := fun q : ℕ => ∑ r ∈ Finset.range q, L (T q r)
    ∀ S ⊆ W, ∀ U ⊆ W, Disjoint S U →
    let a := (S.card:ℝ)
    let b := (U.card:ℝ)
    E S + E U - E (S ∪ U) = a*b/(a+b)*(A S/a-A U/b)*(B S/a-B U/b)) := by
  classical
  intro N hN hEven W A B H E L T M D S hS U hU hd a b
  by_cases hs : S = ∅
  · subst S
    simp [A,B,E,a]
  by_cases hu : U = ∅
  · subst U
    simp [A,B,E,b]
  have hcard (p : ℕ → Prop) [DecidablePred p] :
      ((S ∪ U).filter p).card = (S.filter p).card + (U.filter p).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint]
    exact Finset.disjoint_left.mpr (fun i hi hj => Finset.disjoint_left.mp hd (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1)
  have ha : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
  have hb : 0 < (U.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hu)
  have hA : A (S ∪ U) = A S + A U := by
    dsimp [A]
    exact_mod_cast hcard Nat.Prime
  have hB : B (S ∪ U) = B S + B U := by
    dsimp [B]
    exact_mod_cast hcard (fun m => (N-m).Prime)
  have hC : ((S ∪ U).card:ℝ) = (S.card:ℝ) + (U.card:ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hd
  dsimp [E,a,b]
  rw [hA,hB,hC]
  field_simp [ne_of_gt ha,ne_of_gt hb,ne_of_gt (add_pos ha hb)]
  <;> ring


theorem Conjectures.Goldbach.JointDyadic : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let W := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ (m*(N-m)).Coprime 6)
    let A := fun S : Finset ℕ => ((S.filter Nat.Prime).card : ℝ)
    let B := fun S : Finset ℕ => ((S.filter (fun m => (N-m).Prime)).card : ℝ)
    let H := fun S : Finset ℕ => ((S.filter (fun m => m.Prime ∧ (N-m).Prime)).card : ℝ)
    let E := fun S : Finset ℕ => A S * B S / (S.card:ℝ)
    let L := fun S : Finset ℕ => if H S < E S then E S - H S + H S * Real.log (H S / E S) else 0
    let T := fun q r : ℕ => W.filter (fun m => m % q = r)
    let M := fun q : ℕ => ∑ r ∈ Finset.range q, E (T q r)
    let D := fun q : ℕ => ∑ r ∈ Finset.range q, L (T q r)
    ∀ q : ℕ, 0 < q →
    M (2*q)-M q = ∑ r ∈ Finset.range q,
      let S := T (2*q) r
      let U := T (2*q) (r+q)
      let a := (S.card:ℝ)
      let b := (U.card:ℝ)
      a*b/(a+b)*(A S/a-A U/b)*(B S/a-B U/b)) := by
  classical
  intro N hN hEven W A B H E L T M D q hq
  have hpart (r : ℕ) (hr : r < q) : T (2*q) r ∪ T (2*q) (r+q) = T q r := by
    ext m
    simp only [T,Finset.mem_union,Finset.mem_filter]
    have hmod := Nat.mod_mod_of_dvd m (show q ∣ 2*q from ⟨2,by omega⟩)
    have hlt : m % (2*q) < 2*q := Nat.mod_lt _ (by omega)
    constructor
    · rintro (⟨hw,he⟩ | ⟨hw,he⟩)
      · exact ⟨hw,by rw [he,Nat.mod_eq_of_lt hr] at hmod; exact hmod.symm⟩
      · refine ⟨hw,?_⟩
        rw [he,Nat.mod_eq_sub_mod (by omega : q ≤ r+q),Nat.add_sub_cancel,Nat.mod_eq_of_lt hr] at hmod
        exact hmod.symm
    · rintro ⟨hw,he⟩
      by_cases hh : m % (2*q) < q
      · rw [Nat.mod_eq_of_lt hh,he] at hmod
        exact Or.inl ⟨hw,hmod⟩
      · rw [Nat.mod_eq_sub_mod (by omega : q ≤ m % (2*q)),
            Nat.mod_eq_of_lt (by omega : m % (2*q)-q < q), he] at hmod
        exact Or.inr ⟨hw,by omega⟩
  have hdis (r : ℕ) : Disjoint (T (2*q) r) (T (2*q) (r+q)) := by
    refine Finset.disjoint_left.mpr ?_
    intro m hm hn
    have h1 := (Finset.mem_filter.mp hm).2
    have h2 := (Finset.mem_filter.mp hn).2
    omega
  have hi (r : ℕ) (hr : r ∈ Finset.range q) :
      E (T (2*q) r) + E (T (2*q) (r+q)) - E (T q r) =
      let S := T (2*q) r
      let U := T (2*q) (r+q)
      let a := (S.card:ℝ)
      let b := (U.card:ℝ)
      a*b/(a+b)*(A S/a-A U/b)*(B S/a-B U/b) := by
    have hh := joint_split N hN hEven (T (2*q) r) (Finset.filter_subset _ _)
      (T (2*q) (r+q)) (Finset.filter_subset _ _) (hdis r)
    change E (T (2*q) r) + E (T (2*q) (r+q)) - E (T (2*q) r ∪ T (2*q) (r+q)) = _ at hh
    rwa [hpart r (Finset.mem_range.mp hr)] at hh
  change (∑ r ∈ Finset.range (2*q), E (T (2*q) r)) - ∑ r ∈ Finset.range q, E (T q r) = _
  have hsplit : (∑ r ∈ Finset.range (2*q), E (T (2*q) r)) =
      (∑ r ∈ Finset.range q, E (T (2*q) r)) + (∑ r ∈ Finset.range q, E (T (2*q) (r+q))) := by
    simpa only [two_mul, add_comm] using Finset.sum_range_add (fun r => E (T (2*q) r)) q q
  rw [hsplit, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl hi
