import Mathlib

theorem Conjectures.Goldbach.JointSplit : (by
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
  intro N _hN _hEven
  dsimp only
  intro S _hS U _hU hdisj
  have hcard : ((S ∪ U).card : ℝ) = (S.card : ℝ) + (U.card : ℝ) := by
    exact_mod_cast Finset.card_union_of_disjoint hdisj
  have hA : (((S ∪ U).filter Nat.Prime).card : ℝ) =
      ((S.filter Nat.Prime).card : ℝ) + ((U.filter Nat.Prime).card : ℝ) := by
    rw [Finset.filter_union]
    exact_mod_cast Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hB : (((S ∪ U).filter (fun m => (N - m).Prime)).card : ℝ) =
      ((S.filter (fun m => (N - m).Prime)).card : ℝ) + ((U.filter (fun m => (N - m).Prime)).card : ℝ) := by
    rw [Finset.filter_union]
    exact_mod_cast Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  rw [hcard, hA, hB]
  by_cases ha : (S.card : ℝ) = 0
  · have hSe : S = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast ha)
    subst hSe
    simp
  by_cases hb : (U.card : ℝ) = 0
  · have hUe : U = ∅ := Finset.card_eq_zero.mp (by exact_mod_cast hb)
    subst hUe
    simp
  have hab : (S.card : ℝ) + (U.card : ℝ) ≠ 0 := by
    have hpa : (0 : ℝ) < (S.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm ha)
    have hpb : (0 : ℝ) < (U.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hb)
    linarith
  field_simp [ha, hb, hab]
  ring
