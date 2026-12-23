import Mathlib

theorem Conjectures.Goldbach.JointEntropyWitness : (by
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
    ∀ q : ℕ, 0 < q → D q < M q → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p+r=N ∧ N ≤ 4*p ∧ 4*p ≤ 3*N) := by
  classical
  intro N _ _ W A B H E L T M D q _ hlt
  by_contra hno
  have hzero (S : Finset ℕ) (hS : S ⊆ W) : H S = 0 := by
    have he : S.filter (fun m => m.Prime ∧ (N - m).Prime) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun m hm hp => ?_
      have hmW := Finset.mem_filter.mp (hS hm)
      exact hno ⟨m, N - m, hp.1, hp.2, Nat.add_sub_cancel' (le_of_lt (Finset.mem_range.mp hmW.1)),
        hmW.2.1, hmW.2.2.1⟩
    simp [H, he]
  have hEq : D q = M q := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hE0 : 0 ≤ E (T q r) := by
      dsimp only [E]
      positivity
    have hz : H (T q r) = 0 := hzero _ (Finset.filter_subset _ _)
    dsimp only [L]
    rw [hz]
    split_ifs with h
    · simp
    · linarith
  linarith
