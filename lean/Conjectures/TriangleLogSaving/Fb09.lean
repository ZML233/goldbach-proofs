import Mathlib
import Conjectures.TriangleLogSaving.Fb09.SemiprimeCountAP
import Conjectures.TriangleLogSaving.Fb09.ExpectationsBridge
import Conjectures.TriangleLogSaving.Fb09.AssemblyBridge

theorem Conjectures.TriangleLogSaving.Fb09 : (open scoped Classical in
let win := fun n : ℕ => (Finset.range n).filter fun q => n < 2*q ∧ 4*q ≤ 3*n
let rough := fun n x : ℕ =>
 ∀ p ∈ Finset.Icc 2 n, Nat.Prime p → p^3 ≤ n → ¬ p ∣ x
let hit := fun n q : ℕ => ∃ p ∈ Finset.Icc 2 n,
 Nat.Prime p ∧ n < p^3 ∧ p^5 ≤ n^2 ∧ p ∣ n-q
let scale := fun n : ℕ => (n:ℝ)/(Real.log n)^2
let keep := fun (n : ℕ) (S : Finset ℕ) => S.filter fun q => rough n (n-q)
let r := fun n S => ((keep n S).card:ℝ)
let hits := fun n S => (keep n S).filter (hit n)
let margin := fun n S => r n S - 4*((hits n S).card:ℝ)
let gap := fun n S =>
 let a := ((hits n S).card:ℝ)
 let d := (((keep n S).filter fun q => ¬ Nat.Prime (n-q)).card:ℝ)
 r n S + 30*a - 10*d
∃ c : ℝ, 0 < c ∧ ∀ b : ℕ, ∃ k : ℕ, b ≤ k ∧ 11 ≤ k ∧
 let X : ℕ := 2^k
 let L := Real.log X
 let H := ⌈L^2⌉₊
 let lo := (X:ℝ)/2
 let hi := 3*((X:ℝ)+2*H)/4
 let J : Finset ℕ := (Finset.range (X+2*H)).filter fun (q : ℕ) => Odd q ∧ lo < (q:ℝ) ∧ (q:ℝ) ≤ hi
 ∃ Q ∈ J.powerset,
  (∀ d ∈ Finset.Icc 1 ⌊Real.log L⌋₊, ∀ a < d,
   ∀ l t : ℝ, lo ≤ l → l ≤ t → t ≤ hi → ∀ e f : Bool,
    let V := Q.filter fun q => q % d=a ∧
     (l < (q:ℝ) ∨ (e = true ∧ l = q)) ∧ ((q:ℝ) < t ∨ (f = true ∧ (q:ℝ) = t))
    let main := if Nat.Coprime a d then (∫ y in l..t, 1/Real.log y)/(Nat.totient d:ℝ) else 0
    |(V.card:ℝ)-main| ≤ Real.sqrt X * L^2) ∧
  ∀ h ∈ Finset.range (H+1),
   let n := X+2*h
   let S := Q ∩ win n
   c*scale n ≤ r n S ∧ c*scale n ≤ margin n S ∧
    (if h = 0 then gap n S ≤ -(c*scale n) else c*scale n ≤ gap n S)) := by
  exact Fb09.fb09_of_expectations
    (Fb09.expectations_all_eventually Fb09.hitXSet_eventually Fb09.highXSet_eventually)
