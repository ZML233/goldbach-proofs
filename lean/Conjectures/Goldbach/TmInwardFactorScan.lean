import Conjectures.Goldbach.TmInwardFactorScan.Build
open Inward
set_option maxHeartbeats 2400000 in

theorem Conjectures.Goldbach.TmInwardFactorScan : (by
  classical
  exact
    ∀ (T : Fin 18 → Bool → Option (Bool × Bool × Fin 18)),
    let Z := Fin 18 × ℤ × (ℤ → Bool)
    let a := fun (v r : Bool) (s : Fin 18) => some (v,r,s)
    let tick := fun z : Z =>
      (T z.1 (z.2.2 z.2.1)).map fun (v,r,s) =>
        (s,z.2.1 + (if r then 1 else -1 : ℤ), fun i => if i = z.2.1 then v else z.2.2 i)
    ∀ r w : Bool,
    T 14 true = a false true 9 → T 9 true = a true true 1 →
    T 1 true = a true true 3 → T 3 true = a (!r) true 4 →
    T 4 true = a r true 8 → T 8 false = a w false 13 →
    T 13 r = a false false 0 → T 0 r = a true false 0 →
    T 0 (!r) = a false false 10 → T 10 false = a false true 9 →
    T 9 false = a false true 3 →
    let steps := fun (j x z s : ℕ) => ∑ i ∈ Finset.range s,
      (2*(z+i-((x+i)/j)) + 2*((x+i) % j) + 9)
    let cut := fun (g : ℤ → Bool) (t : ℤ) (j x z m s : ℕ) =>
      let h := t+z+2
      let u := t+↑((x+s)/j)
      ((8,h+s,fun i => if t-j-1 ≤ i ∧ i < h+m then
        if i < u then decide (i ≠ u-j-1 ∧ i < u-↑((x+s) % j)) else
        if i=u then !r else if i < h+s then r else true
        else g i) : Z)
    let good := fun (v : ℕ → Z) (i : ℕ) =>
      tick (v i) = some (v (i+1)) ∧ (v i).1 ≠ 14 ∧
        ((v i).1 = 10 → (v i).2.2 (v i).2.1 = false) ∧
        (((v i).1 = 3 ∨ (v i).1 = 4) → (v i).2.2 (v i).2.1 = true)
    (∀ (g : ℤ → Bool) (t : ℤ) (j x z m : ℕ), 2 ≤ j → x < j →
      ∃ v : ℕ → Z, v 0 = cut g t j x z m 0 ∧
        v (steps j x z m) = cut g t j x z m m ∧
        ∀ i < steps j x z m, good v i ∧
          t-j-1 ≤ (v i).2.1 ∧ (v i).2.1 < t+z+2+m) →
    ∀ (b : ℤ) (f : ℤ → Bool) (n : ℕ), 4 ≤ n → f (b+n+1) = false →
    let band := fun (g : ℤ → Bool) i => if b ≤ i ∧ i ≤ b+n+1 then g i else f i
    let e := fun j : ℕ => b+n-j+2
    let q := fun j : ℕ => (n-1)/j
    let z := fun j : ℕ => q j + 1 - j
    let t := fun j : ℕ => b+n-↑(q j)
    let x := fun j : ℕ => j - (n-j*q j)
    let fee := fun j : ℕ =>
      let y := if j=2 then 2 else n % (j-1)
      let m := if j=2 then n-4 else n/(j-1)-j
      steps j (j-y) 0 m + z j + 3
    let time := fun d : ℕ => 5 + (∑ j ∈ Finset.Ico 2 d, (fee j+4)) + fee d
    let surface := fun (j : ℕ) => band (fun i =>
      if e j < i then w else decide ((i < t j-↑(x j) ∧ i ≠ t j-j-1) ∨ (t j < i ∧ i < e j)))
    let checkpoint := fun j : ℕ => ((10,t j-1,surface j) : Z)
    let exit := fun j : ℕ =>
      if n.Prime then
        if z j = 0 then ((3,e j,surface j) : Z)
        else ((4,e j,fun i => if i=t j+1 then !r else surface j i) : Z)
      else checkpoint j
    ∃ d : ℕ, 2 ≤ d ∧
      (if n.Prime then d*(d-1) < n ∧ n < d*(d+1) ∧ z d ≤ 1
       else d=n.minFac) ∧
      let last := time d + (if n.Prime then 2+z d else 0)
      ∃ v : ℕ → Z, v 0 = (14,b,band (fun i => decide (i ≤ b+n))) ∧
        v last = exit d ∧ (∀ j, 2 ≤ j → j ≤ d → v (time j) = checkpoint j) ∧
        ∀ i < last, (i = 0 ∨ good v i) ∧ tick (v i) = some (v (i+1)) ∧
          b ≤ (v i).2.1 ∧ (v i).2.1 ≤ b+n+1) := by
  intro T Z₀ a tick₀ r w h14 h9 h1 h3 h4 h8 h13 h0 h0b h10 h9b steps₀ cut₀ good S b f n hn _
  have L : Rules T r w := ⟨h14,h9,h1,h3,h4,h8,h13,h0,h0b,h10,h9b⟩
  have G : Scan T r := fun g t j x m a b => S g t j x 0 m a b
  exact total L G b f hn
