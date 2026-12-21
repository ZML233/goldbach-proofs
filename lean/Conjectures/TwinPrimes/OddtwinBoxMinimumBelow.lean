import Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable
import Conjectures.TwinPrimes.OddtwinBoxMinimumTube
import Conjectures.TwinPrimes.OddtwinBoxMinimumAbove

open scoped Classical

private lemma splitMarksBelow {ι : Type} [Fintype ι] (t w : ι → ℝ)
    (I : Set ℝ) (P Q : ℝ → Prop) :
    let Z := fun U : Set ℝ => ∑ i, if t i ∈ U then w i else 0
    Z I = Z {x | x ∈ I ∧ P x} + Z {x | x ∈ I ∧ ¬ P x ∧ Q x} +
      Z {x | x ∈ I ∧ ¬ P x ∧ ¬ Q x} := by
  intro Z
  dsimp only [Z]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : t i ∈ I <;> by_cases hp : P (t i) <;> by_cases hq : Q (t i) <;>
    simp [hi, hp, hq]

private lemma absBelowBound {x y z t ε : ℝ} (heq : x = y + z + t)
    (hx : |x| ≤ ε/3) (hy : |y| ≤ ε/3) (hz : |z| ≤ ε/3) : |t| ≤ ε := by
  rw [abs_le] at hx hy hz ⊢
  constructor <;> linarith

set_option maxHeartbeats 1800000 in
theorem Conjectures.TwinPrimes.OddtwinBoxMinimumBelow : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let Z := fun (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
    let Zc := fun (n : ℕ) (c : ℝ) (I : Set ℝ) => Z n I (fun t => t-c)
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let both := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let knots : List ℝ := [240/1000,309/1000,400/1000,455/1000,475/1000]
    ∀ i j : ℕ, i < 4 → j ≤ i →
    let a := knots[i]?.getD 0
    let b := knots[i+1]?.getD 0
    let l := knots[j]?.getD 0
    let e := knots[j+1]?.getD 0
    let c := (425:ℝ)/1000
    let dY := min (1-2*b) ((1+a)/4) - 1/10000
    let least := fun (m : Multiset ℕ) =>
      if hm : m.toFinset.Nonempty then m.toFinset.min' hm else 0
    let gap := fun (n : ℕ) (u : ℝ) (m : Multiset ℕ) => (least m:ℝ) - u*n
    vanish (fun κ n s h => both κ n s h (fun r m =>
      if ∀ j ∈ m, dY*(n:ℝ) < (j:ℝ) then 0 else
      Zc n c {u | u ∈ Set.Ico a b ∧ ¬ (gap n u m)^2 < (n:ℝ) ∧ ¬ 0 < gap n u m} r * Zc n c (Set.Ico l e) m))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ both vanish knots
  intro i j hi hj a b l e c dY least gap
  let f := fun n => Zc n c (Set.Ico a b)
  let g := fun n => Zc n c (Set.Ico l e)
  let cut := fun (n : ℕ) (m : Multiset ℕ) => ∀ j ∈ m, dY*(n:ℝ) < (j:ℝ)
  let total := fun n r m => f n r * g n m
  let kept := fun n r m => f n r * (if cut n m then g n m else 0)
  let tube := fun n r m => if cut n m then 0 else
    Zc n c {u | u ∈ Set.Ico a b ∧ (gap n u m)^2 < (n:ℝ)} r * g n m
  let above := fun n r m => if cut n m then 0 else
    Zc n c {u | u ∈ Set.Ico a b ∧ ¬ (gap n u m)^2 < (n:ℝ) ∧ 0 < gap n u m} r * g n m
  let below := fun n r m => if cut n m then 0 else
    Zc n c {u | u ∈ Set.Ico a b ∧ ¬ (gap n u m)^2 < (n:ℝ) ∧ ¬ 0 < gap n u m} r * g n m
  have htotal : vanish (fun κ n s h =>
      both κ n s h (total n) - both κ n s h (kept n)) :=
    Conjectures.TwinPrimes.OddtwinEightBoxSecondVariable F h2 i j hi hj
  have htube : vanish (fun κ n s h => both κ n s h (tube n)) :=
    Conjectures.TwinPrimes.OddtwinBoxMinimumTube F h2 i j hi hj
  have habove : vanish (fun κ n s h => both κ n s h (above n)) :=
    Conjectures.TwinPrimes.OddtwinBoxMinimumAbove F h2 i j hi hj
  have splitWeight (n : ℕ) (r m : Multiset ℕ) :
      total n r m - kept n r m = tube n r m + above n r m + below n r m := by
    by_cases hc : cut n m
    · simp only [total, kept, tube, above, below, hc, ↓reduceIte, sub_self, zero_add]
    simp only [total, kept, tube, above, below, hc, ↓reduceIte, mul_zero, sub_zero, ← add_mul]
    exact congrArg (fun v => v * g n m) (splitMarksBelow (ι := Finset ↥(labels r))
      (fun S => ∑ x ∈ S, wt n r x)
      (fun S => let t := ∑ x ∈ S, wt n r x
                (if t = 1/2 then (1:ℝ)/2 else 1) * (t-c) * (-1:ℝ)^Sᶜ.card)
      (Set.Ico a b) (fun u => (gap n u m)^2 < (n:ℝ)) (fun u => 0 < gap n u m))
  have splitSum (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
      both κ n s h (total n) - both κ n s h (kept n) =
        both κ n s h (tube n) + both κ n s h (above n) + both κ n s h (below n) := by
    dsimp only [both]
    rw [← mul_sub, ← mul_add, ← mul_add, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ite_sub_ite, ite_add_ite, ite_add_ite, sub_self, zero_add, zero_add, splitWeight]
  change vanish (fun κ n s h => both κ n s h (below n))
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨k₁, hk₁, h₁⟩ := htotal (ε/3) he
  obtain ⟨k₂, hk₂, h₂⟩ := htube (ε/3) he
  obtain ⟨k₃, hk₃, h₃⟩ := habove (ε/3) he
  refine ⟨min (min k₁ k₂) k₃, lt_min (lt_min hk₁ hk₂) hk₃, fun κ hκ hk => ?_⟩
  obtain ⟨h12, h3⟩ := le_min_iff.mp hk
  obtain ⟨h1, h2'⟩ := le_min_iff.mp h12
  filter_upwards [h₁ κ hκ h1, h₂ κ hκ h2', h₃ κ hκ h3] with n A B C
  intro s h hh
  exact absBelowBound (splitSum κ n s h) (A s h hh) (B s h hh) (C s h hh)
