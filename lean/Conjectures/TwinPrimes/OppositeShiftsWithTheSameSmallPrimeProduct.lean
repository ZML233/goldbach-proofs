import Mathlib
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.MeanSquare
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Progressions
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Normalize
import Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct.Vaughan

open Filter Finset Topology ProductiveT70 OppositeT75

private lemma primorial_23 (u : ℕ) (hu : 3 ≤ u) :
    let W := ∏ p ∈ (Finset.Icc 2 u).filter Nat.Prime, p
    2 ≤ W ∧ 2 ∣ W ∧ 3 ∣ W := by
  let S := (Finset.Icc 2 u).filter Nat.Prime
  have h₂ : 2 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,Nat.prime_two⟩
  have h₃ : 3 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hu⟩,Nat.prime_three⟩
  have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (mem_filter.mp hp).2.pos
  have h₂' := dvd_prod_of_mem (fun p : ℕ => p) h₂
  exact ⟨Nat.le_of_dvd hpos h₂',h₂',dvd_prod_of_mem (fun p : ℕ => p) h₃⟩

theorem Conjectures.TwinPrimes.OppositeShiftsWithTheSameSmallPrimeProduct : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧ 1 ≤ m ∧ ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧ 3 ≤ X ∧
    let P := fun a b : ℝ => (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
    let L := Real.log X
    let u := (X:ℝ)
    let W := ∏ p ∈ (Finset.Icc 2 10000).filter Nat.Prime, p
    let Y := fun i : Fin m => L^(m*16^i.val)
    let T := fun i => (P (Y i) ((1+1/(100*(m:ℝ)))*Y i)).filter fun p => p % W=1
    let A := Fintype.piFinset T
    let e := fun a : Fin m → ℕ => ∏ i, a i
    let C := fun (x : ℝ) (r : Bool) => (P x (1.1*x)).filter fun p => p % W=if r then 1 else W-1
    let D := fun a r s =>
     let Z := C (u^(7/20:ℝ)) r ×ˢ C (u^(13/20:ℝ)) s
     let K := Z.filter fun z => Nat.Prime (if r=s then e a*z.1*z.2-2 else e a*z.1*z.2+2)
     L*W.totient/W*K.card/Z.card
    (∑ a ∈ A, (D a true true + D a false false - D a true false - D a false true)^2)/A.card ≤ 3.8+ε) := by
  classical
  intro ε hε M
  let m := max M 1000000000000
  have hm : 1000000000000 ≤ m := le_max_right _ _
  refine ⟨m,le_max_left _ _,by omega,?_⟩
  intro N
  obtain ⟨hw,h2,h3⟩ := primorial_23 10000 (by norm_num)
  have h := balance_mean ap75 normalize75 vaughan75 local_estimate hw h2 h3 hm
  obtain ⟨X,hX,hX',hval⟩ := ((eventually_ge_atTop N).and ((eventually_ge_atTop 3).and h)).exists
  exact ⟨X,hX,hX',hval.trans (show (3:ℝ) ≤ 3.8+ε by linarith)⟩
