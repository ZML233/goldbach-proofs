import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

private theorem poisson_divergence_unit (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    0 ≤ 1 - t^2 + 2*t*Real.log t := by
  let f : ℝ → ℝ := fun x => 1 - x^2 + 2*x*Real.log x
  have hderiv (x : ℝ) (hx : 0 < x) :
      HasDerivAt f (2*(1-x+Real.log x)) x := by
    unfold f
    convert (((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2)).add
      (((hasDerivAt_id x).const_mul 2).mul (Real.hasDerivAt_log hx.ne'))) using 1
    · funext y
      simp
    · simp
      field_simp [hx.ne']
      ring
  have hcont : ContinuousOn f (Set.Ioc 0 1) := by
    intro x hx
    exact (hderiv x hx.1).continuousAt.continuousWithinAt
  have hm : AntitoneOn f (Set.Ioc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1) hcont
    · intro x hx
      have hx' : x ∈ Set.Ioc (0:ℝ) 1 := interior_subset hx
      exact (hderiv x hx'.1).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioc (0:ℝ) 1 := interior_subset hx
      linarith [Real.log_le_sub_one_of_pos hx'.1]
  have h := hm (show t ∈ Set.Ioc (0:ℝ) 1 from ⟨ht,ht₁⟩)
    (show (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 from ⟨zero_lt_one, le_rfl⟩) ht₁
  simpa [f] using h

private theorem poisson_divergence_clipped (e h : ℝ) (he : 0 ≤ e) (hh : 0 ≤ h) :
    (max 0 (e-h))^2 ≤ 2*e*(if h < e then e-h+h*Real.log (h/e) else 0) := by
  by_cases hlt : h < e
  · rw [if_pos hlt,max_eq_right (sub_nonneg.mpr hlt.le)]
    by_cases hz : h = 0
    · rw [hz]
      simp
      nlinarith [sq_nonneg e]
    · have hh' : 0 < h := lt_of_le_of_ne hh (Ne.symm hz)
      have he' : 0 < e := lt_trans hh' hlt
      have ht : 0 < h/e := div_pos hh' he'
      have ht₁ : h/e ≤ 1 := (div_le_one he').mpr hlt.le
      have hunit := poisson_divergence_unit (h/e) ht ht₁
      have hmul := mul_nonneg (sq_nonneg e) hunit
      have hid : e^2 * (1 - (h/e)^2 + 2*(h/e)*Real.log (h/e)) =
          2*e*(e-h+h*Real.log (h/e))-(e-h)^2 := by
        field_simp [he'.ne'] <;> ring
      rw [hid] at hmul
      linarith
  · rw [if_neg hlt,max_eq_left (sub_nonpos.mpr (le_of_not_gt hlt))]
    simp

theorem Conjectures.Goldbach.JointKlCell : (by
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
    ∀ S ⊆ W, (max 0 (E S-H S))^2 ≤ 2*E S*L S) := by
  classical
  intro N _ _ W A B H E L T M D S hS
  have he : 0 ≤ E S := by
    dsimp [E,A,B]
    positivity
  have hh : 0 ≤ H S := by
    dsimp [H]
    positivity
  exact poisson_divergence_clipped (E S) (H S) he hh
