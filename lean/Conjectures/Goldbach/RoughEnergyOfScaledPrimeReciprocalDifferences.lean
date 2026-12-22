import Conjectures.Goldbach.RoughEnergyOfScaledPrimeReciprocalDifferences.Energy
import Conjectures.Goldbach.RoughEnergyOfScaledPrimeReciprocalDifferences.Count

open RecipDiff

theorem Conjectures.Goldbach.RoughEnergyOfScaledPrimeReciprocalDifferences : (by
  classical
  exact
    ∀ (P D : ℕ) (S : Finset (ℕ × ℕ × ℕ)) (w : (ℕ × ℕ × ℕ) → ℂ),
    2 ≤ P →
    (∀ n : ℕ, 0 < n → n < P^3 → n.divisors.card ≤ D) →
    (∀ x ∈ S, x.1.Prime ∧ x.2.1.Prime ∧
      P ≤ x.2.1 ∧ x.2.1 < x.1 ∧ x.1 < 2*P ∧ 0 < x.2.2 ∧ x.2.2 < P^2) →
    let a := fun x : ℕ × ℕ × ℕ => x.2.2 * (x.1 - x.2.1)
    let b := fun x : ℕ × ℕ × ℕ => x.1 * x.2.1
    let T := fun x : ℕ × ℕ × ℕ => S.filter fun y => a x * b y = a y * b x
    (∀ x ∈ S, (T x).card ≤ 2*D) ∧
    (∑ x ∈ S, ∑ y ∈ T x, ‖w x‖ * ‖w y‖) ≤
      2 * (D:ℝ) * ∑ x ∈ S, ‖w x‖^2) := by
  intro P D S w hP hd hs
  let R : X → X → Prop := fun x y => A x * B y = A y * B x
  letI : DecidableRel R := fun x y => Nat.decEq _ _
  have h : ∀ x ∈ S, (S.filter (R x)).card ≤ 2 * D :=
    fun _ hx => RecipDiff.count hP hd hs hx
  exact ⟨h,energy S R (fun _ _ => eq_comm) D w h⟩
