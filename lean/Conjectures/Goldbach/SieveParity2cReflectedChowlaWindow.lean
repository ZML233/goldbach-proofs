import Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow.Slices

theorem Conjectures.Goldbach.SieveParity2cReflectedChowlaWindow : (by
  classical
  exact (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) →
    ∀ (k : ℕ) (δ ε : ℝ), 1 ≤ k → 0 < δ → δ ≤ 1 / (k : ℝ) → 0 < ε → ε < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ H₀ : ℕ, 4 ≤ H₀ ∧
        ∀ H : ℕ, H₀ ≤ H → Even H →
          ∀ (M : Fin k → ℝ) (b : Bool),
            (∀ i, (H : ℝ) ^ δ ≤ M i) → (∏ i, M i) < (H : ℝ) →
            let prod := fun m : Fin k → Fin H => ∏ i, (m i : ℕ)
            let tuples := (Finset.univ : Finset (Fin k → Fin H)).filter (fun m =>
              (∀ i, 0 < (m i : ℕ) ∧ M i < (m i : ℝ) ∧ (m i : ℝ) ≤ M i * 2) ∧ prod m < H)
            let parity := fun n : ℕ =>
              if b then (ArithmeticFunction.liouville n : ℝ)
              else (ArithmeticFunction.moebius n : ℝ)
            |∑ m ∈ tuples, (∏ i, (ArithmeticFunction.moebius (m i) : ℝ)) * parity (H - prod m)| ≤
              C * ((H : ℝ) / (Real.log (H : ℝ)) ^ (((k : ℝ) + 1) / 2 - ε))) := by
  intro hGRH k δ ε hk hδ hδ' hε hε1
  have hq : GoldbachQuasiRh.q7f (1 / 2) := by
    intro q inst χ s _ _ hs hz
    refine le_of_not_gt fun h => hGRH q χ s h (Or.inr ?_) hz
    intro he
    subst s
    norm_num at hs
  obtain ⟨C, hC, H₀, h₀, hbound⟩ :=
    ReflectedWindow.finish hq k δ ε hk hδ hδ' hε hε1
  refine ⟨C, hC, H₀, h₀, ?_⟩
  intro H hH heven M b hM hprod
  exact (congrArg (fun x : ℝ => |x|) (ReflectedWindow.sum_windows_eq H M b)).le.trans
    (hbound H hH heven M b hM hprod)
