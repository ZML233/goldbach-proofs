import Mathlib
import Conjectures.QuadraticPrimes.RedACofactorPrimeAboveFifth.Conclusion

theorem Conjectures.QuadraticPrimes.CommonMarkerSmallFactorLogDeficit : (by
  classical
  exact
    ∃ c δ : ℝ, 0<c ∧ 0<δ ∧ δ<1 ∧ ∃ X₀ : ℕ, 3≤X₀ ∧ ∀ X≥X₀, ∃ q : ℕ,
        q.Prime ∧ 2*X<q^5 ∧ q^4<X ∧
        let W := (Finset.Ioc X (2*X)).filter (fun n => Even n ∧ Squarefree (n^2+1) ∧ q ∣ n^2+1)
        c*(X : ℝ)^(3/4 : ℝ)*Real.log (X : ℝ) ≤ (W.card : ℝ) ∧
        (∑ n ∈ W, ∑ p ∈ (n^2+1).primeFactors.filter (fun p => p^1000≤n^1323), Real.log (p : ℝ)) ≤
          (2-δ)*(W.card : ℝ)*Real.log (X : ℝ)) := by
  classical
  obtain ⟨δ, hδ0, hδ1, X₀, hX₀, h⟩ :=
    Conjectures.QuadraticPrimes.MarkedCofactor.Profile.Lift.Rosser.Scope.Desk.Engine.Packed.Island.simultaneous
  refine ⟨1, δ, one_pos, hδ0, hδ1, X₀, hX₀, fun X hX => ?_⟩
  obtain ⟨q, hq, h5, h4, _, hcard, hlog⟩ := h X hX
  refine ⟨q, hq, h5, h4, ?_⟩
  dsimp only
  have hW : (Finset.Ioc X (2*X)).filter (fun n => Even n ∧ Squarefree (n^2+1) ∧ q ∣ n^2+1) =
      Conjectures.QuadraticPrimes.MarkedCofactor.Shared.block X q := by
    unfold Conjectures.QuadraticPrimes.MarkedCofactor.Shared.block
    exact Finset.filter_congr (fun _ _ => Iff.rfl)
  refine ⟨?_, ?_⟩
  · rw [one_mul, hW]
    exact hcard
  · rw [hW]
    refine le_trans (le_of_eq ?_) hlog
    apply Finset.sum_congr rfl
    intro n _
    unfold Conjectures.QuadraticPrimes.MarkedCofactor.Shared.logSmall
    have hset : ((n^2+1).primeFactors.filter (fun p => p^1000≤n^1323) : Finset ℝ) =
        ((n^2+1).primeFactors.filter (fun a : ℕ => a^1000 ≤ n^1323)).image (Nat.cast : ℕ → ℝ) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Bind.bind, Pure.pure,
        Finset.sup_eq_biUnion, Finset.mem_biUnion, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hle⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        exact_mod_cast hle
      · rintro ⟨a, ⟨ha, hle⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ?_⟩
        exact_mod_cast hle
    rw [hset, Finset.sum_image]
    intro a _ b _ hab
    exact Nat.cast_injective hab
