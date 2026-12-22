import Conjectures.Goldbach.RoughAlignmentOfResidueAveragesWithLatticeDensity.Mean
import Conjectures.Goldbach.RoughAlignmentOfResidueAveragesWithLatticeDensity.Count
open Finset Ral

theorem Conjectures.Goldbach.RoughAlignmentOfResidueAveragesWithLatticeDensity : (by
  classical
  exact
    ∀ (M K N X : ℕ) (f : ℕ → ℝ), 1 ≤ M → 1 ≤ K → 1 ≤ N →
    let g := Nat.gcd N K
    let m := K / g
    let k := Nat.gcd M K
    let c : ℝ := if k ∣ N then 1 else 0
    let Z := c * (k:ℝ) / ((M:ℝ) * (K:ℝ)) * ∑ n ∈ Finset.Icc 1 X, f n
    let V := |f X| + ∑ n ∈ Finset.Ico 1 X, |f (n+1) - f n|
    let I := Finset.Icc 1 (X / M)
    |(∑ u ∈ I.filter (fun u => Nat.gcd (M*u) K = g), f (M*u)) /
      (m.totient:ℝ) - Z| ≤ (2:ℝ)^m.primeFactors.card / (m.totient:ℝ) * V ∧
    |(∑ u ∈ I.filter (fun u => (M*u) % K = N % K), f (M*u)) - Z| ≤ c * V) := by
  classical
  intro M K N X f hM hK hN g m k c Z V I
  have h0 := switchSum M X hM (fun x => x.gcd K = g) f
  have h1 := switchSum M X hM (fun x => x % K = N % K) f
  unfold I
  rw [h0,h1]
  by_cases h : k ∣ N
  · have one : c = 1 := ite_eq_left h
    unfold Z
    rw [one,one_mul,one_mul]
    exact ⟨av M K N X f hM hK hN h (fun L hL => stepBound M L 0 X hM hL (dvd_zero _) f),
      stepBound M K N X hM hK h f⟩
  have zero : c = 0 := ite_eq_right h
  have no (x : ℕ) (hx : M ∣ x) : k ∣ x := (Nat.gcd_dvd_left _ _).trans hx
  have en (x : ℕ) : ¬ (M ∣ x ∧ x.gcd K = g) := by
    rintro ⟨hx,he⟩
    have a := Nat.dvd_gcd (no x hx) (Nat.gcd_dvd_right M K)
    rw [he] at a
    exact h (a.trans (Nat.gcd_dvd_left _ _))
  have er (x : ℕ) : ¬ (M ∣ x ∧ x % K = N % K) := by
    rintro ⟨hx,he⟩
    have ev : x ≡ N [MOD K] := he
    exact h ((ev.dvd_iff (Nat.gcd_dvd_right M K)).mp (no x hx))
  have vn : 0 ≤ V := add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  simp only [total,sum_filter,en,er,ite_false,sum_const_zero,Z,zero,zero_mul,zero_div,
    sub_zero,abs_zero,le_refl,and_true]
  positivity
