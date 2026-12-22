import Mathlib
import Conjectures.Goldbach.FerrNextFejerRadialCurvature

open Finset

-- Odd distance from an even center forces exactly one even prime.
private theorem oddShellParity {p q n h : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : Even n) (hh : Odd h) (hd : |(p : ℝ) + q - n| = (h : ℝ)) :
    (p = 2 ∧ q ≠ 2) ∨ (q = 2 ∧ p ≠ 2) := by
  have hz : |(p : ℤ) + q - n| = (h : ℤ) := by exact_mod_cast hd
  have hs := (abs_eq (by positivity : (0 : ℤ) ≤ h)).mp hz
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hh
  have hp' := hp.eq_two_or_odd
  have hq' := hq.eq_two_or_odd
  omega

theorem Conjectures.Goldbach.FerrNextFejerOddShellExact : (by
  classical
  exact ∀ n : ℕ, 4 ≤ n → Even n →
    let m := 4*n+1
    let J := Finset.range m
    let P := (Finset.range n).filter Nat.Prime
    let w := fun p : ℕ => Real.log (p:ℝ)
    let e := fun t : ℝ => Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)
    let Z := fun k : ℕ => ∑ p ∈ P, (w p : ℂ) * e ((2*(p:ℝ)-(n:ℝ))*(k:ℝ)/(m:ℝ))
    let D := fun k : ℕ => ((Z k)^2).re
    let K := fun (h k : ℕ) => ‖∑ j ∈ Finset.range (2*h), e ((j:ℝ)*(k:ℝ)/(m:ℝ))‖^2
    let A := fun h : ℕ => (∑ k ∈ J, K h k * D k) / (2*(m:ℝ))
    let R := fun d : ℕ => ∑ p ∈ P, ∑ q ∈ P, if |(p:ℝ)+(q:ℝ)-(n:ℝ)| = (d:ℝ) then w p * w q else 0
    ∀ h : ℕ, Odd h → 2*(h+1) ≤ n →
    A (h+1) + A (h-1) - 2*A h = 2 * w 2 * (∑ q ∈ P, if |2+(q:ℝ)-(n:ℝ)|=(h:ℝ) then w q else 0)) := by
  classical
  intro n hn en m J P w e Z D K A R h hh hsize
  have hpos : 1 ≤ h := by obtain ⟨b, hb⟩ := hh; omega
  have htwo : 2 ∈ P := mem_filter.mpr ⟨mem_range.mpr (by omega), Nat.prime_two⟩
  let f := fun p q : ℕ =>
    if |(p:ℝ)+(q:ℝ)-(n:ℝ)| = (h:ℝ) then w p * w q else 0
  let row := fun p q : ℕ => if p = 2 then f 2 q else 0
  have symm (p q : ℕ) : f p q = f q p := by
    dsimp only [f]
    rw [add_comm (p : ℝ), mul_comm]
  have diag : f 2 2 = 0 := by
    apply ite_eq_right
    intro hd
    have := oddShellParity Nat.prime_two Nat.prime_two en hh hd
    simp at this
  have splitPair (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      f p q = row p q + row q p := by
    by_cases hp2 : p = 2
    · subst p
      by_cases hq2 : q = 2
      · subst q
        simp [row, diag]
      · simp [row, hq2]
    by_cases hq2 : q = 2
    · subst q
      rw [symm]
      simp [row, hp2]
    have hoff : f p q = 0 := by
      apply ite_eq_right
      intro hd
      have := oddShellParity (mem_filter.mp hp).2 (mem_filter.mp hq).2 en hh hd
      tauto
    simp [row, hp2, hq2, hoff]
  have hrow : (∑ p ∈ P, ∑ q ∈ P, row p q) = ∑ q ∈ P, f 2 q := by
    rw [sum_comm]
    simp [row, htwo]
  have hcol : (∑ p ∈ P, ∑ q ∈ P, row q p) = ∑ p ∈ P, f 2 p :=
    sum_comm.trans hrow
  calc
    _ = R h := Conjectures.Goldbach.FerrNextFejerRadialCurvature n hn en h hpos hsize
    _ = ∑ p ∈ P, ∑ q ∈ P, (row p q + row q p) :=
      sum_congr rfl fun p hp => sum_congr rfl fun q hq => splitPair p hp q hq
    _ = 2 * (∑ q ∈ P, f 2 q) := by
      simp only [sum_add_distrib, hrow, hcol, two_mul]
    _ = _ := by
      rw [mul_assoc, mul_sum (s := P) (a := w 2)]
      simp only [f, Nat.cast_ofNat, mul_ite, mul_zero]
