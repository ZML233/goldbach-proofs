import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity

/- Source: Conjectures.Erdos.SmoothTriplesExactSquareRootDensity, commit 5fa741f3e,
   based on the product law of Brice Pouly. -/

theorem Conjectures.Erdos.SmoothTriplesLogDensityOneOrdinaryScales : (by
  classical
  exact
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let Q := fun X : ℝ =>
      (((Finset.Icc 2 (⌊X⌋₊ - 1)).filter fun m : ℕ =>
        S X (m-1) ∧ S X m ∧ S X (m+1)).card : ℝ) / X
    let a := ((1 : ℝ) - Real.log 2)^3
    ∀ ε : ℝ, 0 < ε →
      Filter.Tendsto (fun T : ℝ =>
        (∫ x in (2 : ℝ)..T, (if ε < |Q x-a| then (1 : ℝ)/x else 0)) /
          Real.log T) Filter.atTop (nhds 0)) := by
  classical
  intro S Q a ε hε
  have h : Filter.Tendsto Q Filter.atTop (nhds a) :=
    Conjectures.Erdos.SmoothTriplesExactSquareRootDensity
  let f : ℝ → ℝ := fun x => if ε < |Q x - a| then 1 / x else 0
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (Metric.tendsto_nhds.mp h ε hε)
  let R : ℝ := max 2 B
  have hr : 2 ≤ R := le_max_left _ _
  have tail (x : ℝ) (hx : R ≤ x) : f x = 0 := by
    have hd := hB x (le_trans (le_max_right 2 B) hx)
    rw [Real.dist_eq] at hd
    simp only [f, if_neg (not_lt.mpr hd.le)]
  have steady (T : ℝ) (hT : R ≤ T) :
      (∫ x in (2 : ℝ)..T, f x) = (∫ x in (2 : ℝ)..R, f x) := by
    rw [intervalIntegral.integral_of_le (hr.trans hT), intervalIntegral.integral_of_le hr]
    apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc
    · intro x hx
      exact ⟨hx.1, hx.2.trans hT⟩
    · intro x hx
      apply tail
      exact (lt_of_not_ge (fun hxr : x ≤ R => hx.2 ⟨hx.1.1, hxr⟩)).le
  have hlim : Filter.Tendsto
      (fun T : ℝ => (∫ x in (2 : ℝ)..R, f x) / Real.log T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply hlim.congr'
  filter_upwards [Filter.eventually_ge_atTop R] with T hT
  exact congrArg (fun u : ℝ => u / Real.log T) (steady T hT).symm
