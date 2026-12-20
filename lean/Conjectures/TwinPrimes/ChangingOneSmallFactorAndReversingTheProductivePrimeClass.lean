import Mathlib
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Transfer
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Flip
import Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass.Assembly
import Conjectures.Goldbach.SiegelWalfisz1936PrimesInApLogPower

open Filter Finset Topology ProductiveT70

theorem Conjectures.TwinPrimes.ChangingOneSmallFactorAndReversingTheProductivePrimeClass : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ 1 ≤ m ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ 3 ≤ X ∧
    let P := fun a b : ℝ => (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
    let L := Real.log X
    let u := (X:ℝ)
    let W := 3
    let Y := fun i : Fin m => L^(m*16^i.val)
    let T := fun i => (P (Y i) ((1+1/(100*(m:ℝ)))*Y i)).filter fun p => p % W=1
    let A := Fintype.piFinset T
    let e := fun a : Fin m → ℕ => ∏ i, a i
    let F := fun (a : Fin m → ℕ) (v : Bool) =>
     let C := (P u (1.1*u)).filter fun p => p % 3=if v then 1 else 2
     L*(C.filter (fun q => Nat.Prime (if v then e a*q-2 else e a*q+2))).card/C.card
    let R := fun a => (if 0.01 ≤ F a true then (1:ℤ) else 0) - (if 0.01 ≤ F a false then 1 else 0)
    (∑ a ∈ A, ∑ i, ((T i).filter (fun p => R a*R (Function.update a i p) = -1)).card / ((T i).card:ℝ))/(A.card*(m:ℝ)) ≤ 0.10+ε) := by
  have sw : SW := by
    intro A hA
    obtain ⟨C,c,hC,hc,hw⟩ := Conjectures.Goldbach.SiegelWalfisz1936PrimesInApLogPower A hA
    refine ⟨C,c,hC,hc,?_⟩
    intro N q a hN hq ht ha
    convert hw N q a hN hq ht ha using 1
    congr 2
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    simp
  have count : Count := Conjectures.Goldbach.KcShiftProp71WeightedCountT70
  classical
  intro ε hε M
  let m := max M 100000000000
  have hm : 100000000000 ≤ m := le_max_right _ _
  have hm' : 1 ≤ m := by omega
  refine ⟨m,le_max_left _ _,hm',?_⟩
  intro N
  have hX : ∀ᶠ X : ℕ in atTop,
      N ≤ X ∧ 3 ≤ X ∧
      (∑ a ∈ box m (Real.log X), flip_sum X a) /
        (((box m (Real.log X)).card:ℝ) * (m:ℝ)) ≤ 0.10 + ε := by
    filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 3,
      bad_size sw hm' true (raw_of_count count hm true),
      bad_size sw hm' false (raw_of_count count hm false)] with X hn hx ht hf
    exact ⟨hn,hx,flip_avg hε ht hf⟩
  exact hX.exists
