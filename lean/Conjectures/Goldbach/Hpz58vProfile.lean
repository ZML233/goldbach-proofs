import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.Hpz58vProfile : (by
  classical
  exact
    ∀ (X T : Finset ℕ) (A : ℕ → Finset ℕ) (f : ℕ → ℚ),
      (∀ t ∈ T, A t ⊆ X) →
      let s := fun t => ∑ j ∈ A t, f j
      let S := ∑ t ∈ T, s t
      let c := fun (i j : ℕ) => ((T.filter (fun t => i ∈ A t ∧ j ∈ A t)).card : ℚ)
      ∀ i ∈ X, (∑ t ∈ T.filter (fun t => i ∈ A t), ((T.card : ℚ) * s t - S)) =
        (T.card : ℚ) * (∑ j ∈ X, f j * c i j) - S * c i i) := by
  classical
  intro X T A f hAX s S c i _hi
  have hc_diag : c i i = ((T.filter (fun t => i ∈ A t)).card : ℚ) := by
    simp [c]
  have hsum_s :
      ∑ t ∈ T.filter (fun t => i ∈ A t), s t = ∑ j ∈ X, f j * c i j := by
    have hstep1 :
        ∑ t ∈ T.filter (fun t => i ∈ A t), s t =
          ∑ t ∈ T.filter (fun t => i ∈ A t), ∑ j ∈ X, if j ∈ A t then f j else 0 := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      have htT : t ∈ T := (Finset.mem_filter.mp ht).1
      dsimp only [s]
      rw [← Finset.sum_filter]
      have hsub : X.filter (fun j => j ∈ A t) = A t := by
        ext j
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun hj => hAX t htT hj
      rw [hsub]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _hj
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    dsimp only [c]
    have hfilt :
        (T.filter (fun t => i ∈ A t)).filter (fun t => j ∈ A t) =
          T.filter (fun t => i ∈ A t ∧ j ∈ A t) := by
      ext t
      simp only [Finset.mem_filter, and_assoc]
    rw [hfilt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    hsum_s, hc_diag]
  ring
