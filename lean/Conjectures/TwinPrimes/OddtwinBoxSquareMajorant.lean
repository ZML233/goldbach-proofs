import Mathlib

theorem Conjectures.TwinPrimes.OddtwinBoxSquareMajorant : (by
  classical
  exact
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let R := min ((1-2*e)/6) (199/100*dY)
    let dX := min l (1-2*e-2*R) - 1/10000
    let refl := 17 ≤ 50*l ∧ 0 < 2*a+3*l-2 ∧ 0 < 4*a+3*l-3 ∧ 0 < 9*a+2*l-5 ∧ 0 < 1-3*b+2*l
    ¬ (e ≤ dY ∨ refl) →
    ∀ lam : ℝ → ℕ → ℕ → ℝ, (∀ κ n, lam κ n 0 = 1) →
    (∀ κ n j, 0 ≤ lam κ n j ∧ lam κ n j ≤ 1) →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let mass := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) => ∑ x ∈ U, wt n m x
    let valid := fun (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Ico l e
    let sq := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(labels m)) =>
      (∑ V : Finset ↥(labels m),
        if Disjoint V U ∧ mass n m V ≤ R/2 then
          (-1:ℝ)^V.card * lam κ n (∑ x ∈ V, x.1.1) else 0)^2
    let T := fun (κ : ℝ) (n : ℕ) (m : Multiset ℕ) =>
      ∑ U : Finset ↥(labels m), if valid n m U then
        (mass n m U-c) * (-1:ℝ)^Uᶜ.card * sq κ n m U else 0
    ∀ (κ : ℝ) (n : ℕ) (m : Multiset ℕ),
      |T κ n m| ≤ ∑ U : Finset ↥(labels m),
        if (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Icc l e then
          |mass n m U-c| * sq κ n m U else 0) := by
  intro knots i j hi hj a b l e c dY R dX refl hbox lam hlam _ labels wt mass valid sq T κ n m
  unfold T
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro U _
  have hp : 0 ≤ sq κ n m U := sq_nonneg _
  by_cases h : valid n m U
  · have hh : (∀ x ∈ U, dY < wt n m x) ∧ mass n m U ∈ Set.Icc l e :=
      ⟨h.1, h.2.1, h.2.2.le⟩
    rw [if_pos h, if_pos hh]
    simp [abs_mul, abs_pow, abs_of_nonneg hp]
  · rw [if_neg h, abs_zero]
    split
    · exact mul_nonneg (abs_nonneg _) hp
    · exact le_rfl
