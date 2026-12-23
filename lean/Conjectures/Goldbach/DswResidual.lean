import Mathlib
import Conjectures.TwinPrimes.OddtwinPrimeToHalfBand
import Conjectures.Goldbach.DswResidual.SmallBandElimination
import Conjectures.TwinPrimes.OddtwinUpperBandElimination
import Conjectures.Goldbach.DswResidual.SpectralKernelTransport
import Conjectures.TwinPrimes.OddtwinSpectralDiscardedCells
import Conjectures.Goldbach.DswResidual.SpectralBuchstabEnvelope
import Conjectures.TwinPrimes.OddtwinSpectralGridCertificate
import Conjectures.Goldbach.DswStepEulerRatio
import Conjectures.TwinPrimes.OddtwinAffineCountCoordinates

-- Assembly of blueprint lemmas by zsyty, kanfanle233, carl-joseph-lee, sosupro, rinseikensetsu67, jiuj1u and the author of the spectral discarded-cells lemma; model: DswSpecial by dts0.

namespace DswResidualLocal

private abbrev HalfBandFact : Prop := (by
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
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    ∀ c : ℝ, 0 < c → vanish (fun κ n slope h => D κ n slope h p1 p1 - D κ n slope h (Zc n c (Set.Iic (1 / 2))) (Zc n c (Set.Iic (1 / 2)))))

private abbrev SmallBandFact : Prop := (by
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
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    ∀ c : ℝ, 0 < c → vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico 0 (6 / 25))) (Zc n c (Set.Ico 0 (6 / 25)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Ico 0 (6 / 25)))))

private abbrev UpperBandFact : Prop := (by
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
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    ∀ c : ℝ, 0 < c → vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (19 / 40) (1 / 2))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico (6 / 25) (19 / 40))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))))

private abbrev KernelFact : Prop := (by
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
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 391/1000
    let k : ℝ := 1247157000031/4320000000000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(7/2)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let S := fun (T : Finset (ℕ × ℕ)) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      ∑ x ∈ T,
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
    let I : Set ℝ := Set.Ico (6/25) (19/40)
    vanish (fun κ n s h => D κ n s h (Zc n c I) (Zc n c I) - S grid κ n s h))

private abbrev DiscardedFact : Prop := (by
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
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 391/1000
    let k : ℝ := 1247157000031/4320000000000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(7/2)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let keep := fun i j : ℕ =>
      let N : ℕ := 7200
      let x := N-2*(j+1)
      ¬ (50*j ≥ 17*N ∧ 2*i+3*j>2*N ∧ 4*i+3*j>3*N ∧ 9*i+2*j>5*N ∧ N+2*j>3*(i+1)) ∧
      ¬ (4*x>N ∧ i+2*x>N) ∧ 7*j ≤ 3*N ∧ 2*i+5*j ≤ 3*N ∧ 5*i+2*j ≤ 3*N
    let live := grid.filter (fun p => keep p.1 p.2)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let S := fun (T : Finset (ℕ × ℕ)) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      ∑ x ∈ T,
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
    vanish (fun κ n s h => S grid κ n s h - S live κ n s h))

private abbrev EnvelopeFact : Prop := (by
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
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 391/1000
    let k : ℝ := 1247157000031/4320000000000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(7/2)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let keep := fun i j : ℕ =>
      let N : ℕ := 7200
      let x := N-2*(j+1)
      ¬ (50*j ≥ 17*N ∧ 2*i+3*j>2*N ∧ 4*i+3*j>3*N ∧ 9*i+2*j>5*N ∧ N+2*j>3*(i+1)) ∧
      ¬ (4*x>N ∧ i+2*x>N) ∧ 7*j ≤ 3*N ∧ 2*i+5*j ≤ 3*N ∧ 5*i+2*j ≤ 3*N
    let live := grid.filter (fun p => keep p.1 p.2)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let S := fun (T : Finset (ℕ × ℕ)) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      ∑ x ∈ T,
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
    let rho := fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
      else max (1/(i:ℝ)) top
    let cost : ℝ := ∑ x ∈ live,
      let i := x.1
      let j := x.2
      let A := 7200-2*(j+1)
      let B := 7200-2*(i+1)
      let w := fun (u v : ℝ) => |(u-c)*(v-c) - step j*(v-1/3) - step i*(u-1/3) - k|
      let corners := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, w (((j:ℝ)+a)/7200) (((i:ℝ)+b)/7200)
      6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |S live κ n s h| ≤ cost + ε)

private abbrev CertFact : Prop := (by
  classical
  exact
        let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 391/1000
    let k : ℝ := 1247157000031/4320000000000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(7/2)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let keep := fun i j : ℕ =>
      let N : ℕ := 7200
      let x := N-2*(j+1)
      ¬ (50*j ≥ 17*N ∧ 2*i+3*j>2*N ∧ 4*i+3*j>3*N ∧ 9*i+2*j>5*N ∧ N+2*j>3*(i+1)) ∧
      ¬ (4*x>N ∧ i+2*x>N) ∧ 7*j ≤ 3*N ∧ 2*i+5*j ≤ 3*N ∧ 5*i+2*j ≤ 3*N
    let live := grid.filter (fun p => keep p.1 p.2)
    let rho := fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
      else max (1/(i:ℝ)) top
    let cost : ℝ := ∑ x ∈ live,
      let i := x.1
      let j := x.2
      let A := 7200-2*(j+1)
      let B := 7200-2*(i+1)
      let w := fun (u v : ℝ) => |(u-c)*(v-c) - step j*(v-1/3) - step i*(u-1/3) - k|
      let corners := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, w (((j:ℝ)+a)/7200) (((i:ℝ)+b)/7200)
      6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))
    cost ≤ (383830131653603708912388797612005611726719152760548000000000 : ℝ) / 100000000000000000000000000000000000000000000000000000000000000)

private abbrev EulerRatioFact : Prop := (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let I := {P : Polynomial K // P.Monic ∧ Irreducible P}
    let f := fun (h : Polynomial K) (P : I) =>
      let x : ℝ := (q : ℝ)^P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    Odd q → 0 < (∏' P : I, f 1 P) ∧
      ∀ h : Polynomial K, h ≠ 0 →
      (∏' P : I, f h P) = (∏' P : I, f 1 P) *
        ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors h).toFinset,
          (((q : ℝ)^P.natDegree - 1) / ((q : ℝ)^P.natDegree - 2)))

private abbrev CountCoordFact : Prop := (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    ∀ (n : ℕ) (s : Fˣ) (h : Polynomial F), good n s h →
      let affine := fun X : Polynomial F => Polynomial.C (s:F)*X+h
      let P := fun X : Polynomial F => X.Monic ∧ X.natDegree=n ∧ Irreducible X
      ((Finset.univ : Finset (Fin n → F)).filter
        (fun x => Irreducible (enc n x) ∧ Irreducible (affine (enc n x)))).card =
      Nat.card {X : Polynomial F // P X ∧ P (affine X)})

section DswCore

open Polynomial Finset Filter
open scoped BigOperators Topology Classical

/- generic pieces, free of the blueprint context -/

private theorem ev_and {Q1 Q2 : ℝ → ℕ → Prop}
    (h1 : ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k → ∀ᶠ n in Filter.atTop, Q1 κ n)
    (h2 : ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k → ∀ᶠ n in Filter.atTop, Q2 κ n) :
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k → ∀ᶠ n in Filter.atTop, Q1 κ n ∧ Q2 κ n := by
  obtain ⟨k1, hk1, p1⟩ := h1
  obtain ⟨k2, hk2, p2⟩ := h2
  exact ⟨min k1 k2, lt_min hk1 hk2, fun κ hκ hle =>
    (p1 κ hκ (hle.trans (min_le_left _ _))).and (p2 κ hκ (hle.trans (min_le_right _ _)))⟩

private theorem stage1_abs {U V : Type*} (good : ℕ → U → V → Prop)
    (x xI a mua u mu mm sg sl : ℝ → ℕ → U → V → ℝ) (cost : ℝ)
    (key : ∀ κ n s h, xI κ n s h =
      a κ n s h + 2 * mua κ n s h + (u κ n s h + 2 * mu κ n s h + mm κ n s h))
    (H1 : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |x κ n s h - xI κ n s h| ≤ ε)
    (H2 : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |a κ n s h| ≤ ε)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |mua κ n s h| ≤ ε)
    (H4 : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |u κ n s h| ≤ ε)
    (H5 : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |mu κ n s h| ≤ ε)
    (H6 : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |mm κ n s h - sg κ n s h| ≤ ε)
    (H7 : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |sg κ n s h - sl κ n s h| ≤ ε)
    (H8 : ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |sl κ n s h| ≤ cost + ε) :
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |x κ n s h| ≤ cost + ε := by
  intro ε hε
  have hε' : 0 < ε / 10 := by positivity
  obtain ⟨k, hk, hC⟩ := ev_and (H1 _ hε') (ev_and (H2 _ hε') (ev_and (H3 _ hε')
    (ev_and (H4 _ hε') (ev_and (H5 _ hε') (ev_and (H6 _ hε') (ev_and (H7 _ hε') (H8 _ hε')))))))
  refine ⟨k, hk, fun κ hκ hle => ?_⟩
  filter_upwards [hC κ hκ hle] with n hn
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := hn
  intro s h hg
  have b1 : |x κ n s h - xI κ n s h| ≤ ε / 10 := a1 s h hg
  have b2 : |a κ n s h| ≤ ε / 10 := a2 s h hg
  have b3 : |mua κ n s h| ≤ ε / 10 := a3 s h hg
  have b4 : |u κ n s h| ≤ ε / 10 := a4 s h hg
  have b5 : |mu κ n s h| ≤ ε / 10 := a5 s h hg
  have b6 : |mm κ n s h - sg κ n s h| ≤ ε / 10 := a6 s h hg
  have b7 : |sg κ n s h - sl κ n s h| ≤ ε / 10 := a7 s h hg
  have b8 : |sl κ n s h| ≤ cost + ε / 10 := a8 s h hg
  have hkey := key κ n s h
  rw [abs_le] at b1 b2 b3 b4 b5 b6 b7 b8 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2,
    b6.1, b6.2, b7.1, b7.2, b8.1, b8.2]

private theorem bil2 {α : Type*} (E : (α → ℝ) → (α → ℝ) → ℝ) (M : (α → ℝ) → ℝ)
    (hE1 : ∀ f1 f2 g, E (fun m => f1 m + f2 m) g = E f1 g + E f2 g)
    (hE2 : ∀ f g1 g2, E f (fun m => g1 m + g2 m) = E f g1 + E f g2)
    (hM : ∀ f1 f2, M (fun m => f1 m + f2 m) = M f1 + M f2)
    (f a b : α → ℝ) (h : f = fun m => a m + b m) :
    ((E f f - M f * M f) + (E f f - M f * M f)) / 2 =
      ((E a a - M a * M a) + (E a a - M a * M a)) / 2
        + 2 * (((E b a - M b * M a) + (E a b - M a * M b)) / 2)
        + ((E b b - M b * M b) + (E b b - M b * M b)) / 2 := by
  subst h
  rw [hE1 a b, hE2 a a b, hE2 b a b, hM a b]
  ring

private theorem ite_term (c R : Prop) {dc : Decidable c} {dR : Decidable R} (a b : ℝ)
    (h1 : R → c ∧ a = 1 ∧ b = 1) (h2 : c → ¬ R → a * b = 0) :
    @ite ℝ c dc (a * b) 0 = @ite ℝ R dR 1 0 := by
  by_cases hR : R
  · obtain ⟨hc, ha, hb⟩ := h1 hR
    rw [ite_eq_left hR, ite_eq_left hc, ha, hb, mul_one]
  · rw [ite_eq_right hR]
    by_cases hc : c
    · rw [ite_eq_left hc]
      exact h2 hc hR
    · rw [ite_eq_right hc]

private theorem card_filter_near {ι : Type*} (s : Finset ι) (P R : ι → Prop)
    {dP : DecidablePred P} {dR : DecidablePred R} (hRP : ∀ x, R x → P x)
    (hone : ∀ x y, P x → ¬ R x → P y → ¬ R y → x = y) :
    (@Finset.filter ι R dR s).card ≤ (@Finset.filter ι P dP s).card ∧
    (@Finset.filter ι P dP s).card ≤ (@Finset.filter ι R dR s).card + 1 := by
  constructor
  · apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hRP x hx.2⟩
  · have hsub : @Finset.filter ι P dP s ⊆
        @Finset.filter ι R dR s ∪ s.filter (fun x => P x ∧ ¬ R x) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hr : R x
      · exact Or.inl ⟨hx.1, hr⟩
      · exact Or.inr ⟨hx.1, hx.2, hr⟩
    have h1 : (s.filter (fun x => P x ∧ ¬ R x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact hone x y hx.2.1 hx.2.2 hy.2.1 hy.2.2
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_union_le (@Finset.filter ι R dR s) (s.filter (fun x => P x ∧ ¬ R x))
    omega

private theorem near_arith (A c c' cost ε : ℝ) (hA0 : 0 ≤ A) (hA : A ≤ ε / 2)
    (h1 : c' ≤ c) (h2 : c ≤ c' + 1) (hb : |A * c' - 1| ≤ cost + ε / 2) :
    |A * c - 1| ≤ cost + ε := by
  have e1 := mul_le_mul_of_nonneg_left h1 hA0
  have e2 := mul_le_mul_of_nonneg_left h2 hA0
  rw [abs_le] at hb ⊢
  constructor <;> nlinarith [hb.1, hb.2]

private theorem A_small (qn c₀ sg n2 ε : ℝ) (hq : 0 < qn) (hc : 0 < c₀) (hs : c₀ ≤ sg)
    (_hn : 0 ≤ n2) (hε : 0 < ε) (hsmall : n2 / qn ≤ ε / 2 * c₀) :
    0 ≤ n2 / (qn * sg) ∧ n2 / (qn * sg) ≤ ε / 2 := by
  have hsg : 0 < sg := lt_of_lt_of_le hc hs
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  have h1 := (div_le_iff₀ hq).mp hsmall
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ ε / 2 * qn)
  nlinarith [h1, h2]

private theorem model_one (n y : ℕ) (hy : y < n) (T : Finset (Nat.Partition n))
    (hT : ∀ a, a ∈ T ↔ ∀ j ∈ a.parts, y < j) :
    (∑ a ∈ T, ((n : ℝ) * ∏ j ∈ a.parts.toFinset,
        ((j : ℝ) ^ (a.parts.count j) * ((a.parts.count j).factorial : ℝ))⁻¹) *
          (if Multiset.card a.parts = 1 then (1 : ℝ) else 0)) = 1 := by
  have hn : n ≠ 0 := by omega
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hmem : Nat.Partition.indiscrete n ∈ T := by
    rw [hT, Nat.Partition.indiscrete_parts hn]
    intro j hj
    rw [Multiset.mem_singleton] at hj
    omega
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · rw [Nat.Partition.indiscrete_parts hn, Multiset.toFinset_singleton, Finset.prod_singleton,
      Multiset.count_singleton_self, Multiset.card_singleton]
    simp [hn']
  · intro b _ hb
    have hc : ¬ Multiset.card b.parts = 1 := by
      intro hc
      obtain ⟨m, hm⟩ := Multiset.card_eq_one.mp hc
      apply hb
      apply Nat.Partition.ext
      have hsum := b.parts_sum
      rw [hm, Multiset.sum_singleton] at hsum
      rw [Nat.Partition.indiscrete_parts hn, hm, hsum]
    rw [ite_eq_right hc, mul_zero]

variable {F : Type} [Field F]

private theorem enc_spec {n : ℕ} (x : Fin n → F) :
    (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ) : F[X]).Monic ∧
    (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ) : F[X]).natDegree = n := by
  have hv := Polynomial.degree_sum_fin_lt x
  refine ⟨Polynomial.monic_X_pow_add hv, ?_⟩
  calc
    (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ) : F[X]).natDegree
        = (X ^ n : F[X]).natDegree := by
      apply Polynomial.natDegree_eq_of_degree_eq
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])]
    _ = n := Polynomial.natDegree_X_pow n

private theorem affine_spec {n : ℕ} (x : Fin n → F) (a : F) (h : F[X])
    (hlow : h - C (1 - a) * X ^ n ∈ Polynomial.degreeLT F n) :
    (C a * (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ)) + h).Monic ∧
    (C a * (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ)) + h).natDegree = n := by
  have hv : (∑ i : Fin n, C (x i) * X ^ (i : ℕ) : F[X]) ∈ Polynomial.degreeLT F n :=
    Polynomial.mem_degreeLT.mpr (Polynomial.degree_sum_fin_lt x)
  have hCV : C a * (∑ i : Fin n, C (x i) * X ^ (i : ℕ) : F[X]) ∈ Polynomial.degreeLT F n := by
    rw [← Polynomial.smul_eq_C_mul a]
    exact (Polynomial.degreeLT F n).smul_mem a hv
  have hL := Polynomial.mem_degreeLT.mp ((Polynomial.degreeLT F n).add_mem hCV hlow)
  have hEq : C a * (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ)) + h =
      X ^ n + (C a * (∑ i : Fin n, C (x i) * X ^ (i : ℕ)) + (h - C (1 - a) * X ^ n)) := by
    rw [map_sub, map_one]
    ring
  rw [hEq]
  refine ⟨Polynomial.monic_X_pow_add hL, ?_⟩
  calc
    (X ^ n + (C a * (∑ i : Fin n, C (x i) * X ^ (i : ℕ)) + (h - C (1 - a) * X ^ n))).natDegree
        = (X ^ n : F[X]).natDegree := by
      apply Polynomial.natDegree_eq_of_degree_eq
      rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])]
    _ = n := Polynomial.natDegree_X_pow n

private theorem enc_inj {n : ℕ} (x y : Fin n → F)
    (h : (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ) : F[X]) =
      X ^ n + ∑ i : Fin n, C (y i) * X ^ (i : ℕ)) : x = y := by
  have h' := add_left_cancel h
  funext i
  have hc := congrArg (fun p : F[X] => p.coeff (i : ℕ)) h'
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hc
  simpa [Fin.val_inj] using hc

private theorem fix_unique {n : ℕ} (x y : Fin n → F) (s : F) (h : F[X]) (hh : h ≠ 0)
    (hx : (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ) : F[X]) =
      C s * (X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ)) + h)
    (hy : (X ^ n + ∑ i : Fin n, C (y i) * X ^ (i : ℕ) : F[X]) =
      C s * (X ^ n + ∑ i : Fin n, C (y i) * X ^ (i : ℕ)) + h) : x = y := by
  have hz : (1 - C s) * ((X ^ n + ∑ i : Fin n, C (x i) * X ^ (i : ℕ) : F[X]) -
      (X ^ n + ∑ i : Fin n, C (y i) * X ^ (i : ℕ))) = 0 := by
    linear_combination hx - hy
  rcases mul_eq_zero.mp hz with h1 | h1
  · exfalso
    apply hh
    have h1' : C s = (1 : F[X]) := (sub_eq_zero.mp h1).symm
    rw [h1', one_mul] at hx
    linear_combination (-1 : F[X]) * hx
  · exact enc_inj x y (sub_eq_zero.mp h1)

private theorem typ_facts {P : F[X]} {n y : ℕ} (hm : P.Monic) (hd : P.natDegree = n)
    (hi : Irreducible P) (hy : y < n) :
    (∀ j ∈ (UniqueFactorizationMonoid.normalizedFactors P).map Polynomial.natDegree, y < j) ∧
    (if Multiset.card ((UniqueFactorizationMonoid.normalizedFactors P).map Polynomial.natDegree) = 1
      then (1 : ℝ) else 0) = 1 := by
  have hnf : UniqueFactorizationMonoid.normalizedFactors P = {P} := by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hi, hm.normalize_eq_self]
  rw [hnf, Multiset.map_singleton, hd]
  refine ⟨fun j hj => ?_, ?_⟩
  · rw [Multiset.mem_singleton] at hj
    omega
  · rw [Multiset.card_singleton, ite_eq_left rfl]

private theorem irr_of_typ {P : F[X]} (h0 : P ≠ 0)
    (h : (if Multiset.card ((UniqueFactorizationMonoid.normalizedFactors P).map Polynomial.natDegree) = 1
      then (1 : ℝ) else 0) ≠ 0) : Irreducible P := by
  have hc : Multiset.card (UniqueFactorizationMonoid.normalizedFactors P) = 1 := by
    by_contra hc
    apply h
    rw [Multiset.card_map, ite_eq_right hc]
  obtain ⟨p, hp⟩ := Multiset.card_eq_one.mp hc
  have hpi : Irreducible p := UniqueFactorizationMonoid.irreducible_of_normalized_factor p
    (by rw [hp]; exact Multiset.mem_singleton_self p)
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors h0
  rw [hp, Multiset.prod_singleton] at hassoc
  exact hassoc.irreducible hpi

private theorem sqf_of_ne {P Q : F[X]} (hPm : P.Monic) (hQm : Q.Monic)
    (hP : Irreducible P) (hQ : Irreducible Q) (hne : P ≠ Q) : Squarefree (P * Q) := by
  rw [squarefree_mul_iff]
  refine ⟨?_, hP.squarefree, hQ.squarefree⟩
  rw [hP.isRelPrime_iff_not_dvd]
  intro hdvd
  exact hne (Polynomial.eq_of_monic_of_associated hPm hQm (hP.associated_of_dvd hQ hdvd))

private theorem not_sqf_eq {P Q : F[X]} (hi : Irreducible P) (heq : P = Q)
    (h : Squarefree (P * Q)) : False := by
  subst heq
  exact hi.not_isUnit (h P (dvd_refl _))

private theorem degreeLT_of_natDegree_lt {n : ℕ} {P : F[X]} (hp : P.natDegree < n) :
    P ∈ Polynomial.degreeLT F n := by
  rw [Polynomial.mem_degreeLT]
  by_cases hz : P = 0
  · simp [hz]
  · exact (Polynomial.natDegree_lt_iff_degree_lt hz).mp hp

private theorem euler_lower (hE : EulerRatioFact) : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : Polynomial F, h ≠ 0 → c₀ ≤ sing h) := by
  classical
  intro F _ _ h2 q sing
  have hodd : Odd (Fintype.card F) := by
    rcases Nat.even_or_odd (Fintype.card F) with he | ho
    · exfalso
      apply h2
      have hch : ringChar F = 2 := FiniteField.even_card_iff_char_two.mpr (Nat.even_iff.mp he)
      have h0 := CharP.cast_eq_zero F (ringChar F)
      rw [hch] at h0
      exact_mod_cast h0
    · exact ho
  have hcard3 : 3 ≤ Fintype.card F := by
    have h1 := Fintype.one_lt_card (α := F)
    have h2' := Nat.odd_iff.mp hodd
    omega
  obtain ⟨hpos, hfac⟩ := hE F hodd
  refine ⟨_, hpos, fun h hh => ?_⟩
  have hs : sing h = ∏' P : {P : Polynomial F // P.Monic ∧ Irreducible P},
      (let x : ℝ := ((Fintype.card F : ℕ) : ℝ) ^ P.val.natDegree
       if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1) ^ 2) := by
    dsimp only [sing]
    apply tprod_congr
    intro P
    simp only [one_div, inv_pow, q]
  have hprod : (1 : ℝ) ≤ ∏ P ∈ (UniqueFactorizationMonoid.normalizedFactors h).toFinset,
      ((((Fintype.card F : ℕ) : ℝ) ^ P.natDegree - 1) /
        (((Fintype.card F : ℕ) : ℝ) ^ P.natDegree - 2)) := by
    refine Finset.one_le_prod₀ (fun P hP => ?_)
    have hPi : Irreducible P := UniqueFactorizationMonoid.irreducible_of_normalized_factor P
      (Multiset.mem_toFinset.mp hP)
    have hd : 0 < P.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hPi)
    have hq3 : (3 : ℝ) ≤ ((Fintype.card F : ℕ) : ℝ) := by exact_mod_cast hcard3
    have hpow : (3 : ℝ) ≤ ((Fintype.card F : ℕ) : ℝ) ^ P.natDegree :=
      le_trans hq3 (le_self_pow₀ (by linarith) (by omega))
    rw [le_div_iff₀ (by linarith)]
    linarith
  refine le_trans (le_mul_of_one_le_right hpos.le hprod) (le_of_eq ?_)
  rw [hs]
  exact (hfac h hh).symm

set_option maxHeartbeats 1000000 in
private theorem stage1 : (by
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
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    ∀ (c cost : ℝ) (Sg Sl : ℝ → ℕ → Fˣ → Polynomial F → ℝ), 0 < c →
    vanish (fun κ n slope h => D κ n slope h p1 p1 - D κ n slope h (Zc n c (Set.Iic (1 / 2))) (Zc n c (Set.Iic (1 / 2)))) →
    (vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico 0 (6 / 25))) (Zc n c (Set.Ico 0 (6 / 25)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Ico 0 (6 / 25))))) →
    (vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (19 / 40) (1 / 2))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico (6 / 25) (19 / 40))) (Zc n c (Set.Icc (19 / 40) (1 / 2))))) →
    vanish (fun κ n s h => D κ n s h (Zc n c (Set.Ico (6/25) (19/40))) (Zc n c (Set.Ico (6/25) (19/40))) - Sg κ n s h) →
    vanish (fun κ n s h => Sg κ n s h - Sl κ n s h) →
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |Sl κ n s h| ≤ cost + ε) →
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |D κ n s h p1 p1| ≤ cost + ε) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z Zc y typ emp vanish model dir D p1 c cost Sg Sl _
    H1 H2 H3 H4 H5 H6
  have hE1 : ∀ (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f1 f2 g : Multiset ℕ → ℝ),
      emp κ n s h (fun m => f1 m + f2 m) g = emp κ n s h f1 g + emp κ n s h f2 g := by
    intro κ n s h f1 f2 g
    simp only [emp]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hE2 : ∀ (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g1 g2 : Multiset ℕ → ℝ),
      emp κ n s h f (fun m => g1 m + g2 m) = emp κ n s h f g1 + emp κ n s h f g2 := by
    intro κ n s h f g1 g2
    simp only [emp]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  have hM : ∀ (κ : ℝ) (n : ℕ) (f1 f2 : Multiset ℕ → ℝ),
      model κ n (fun m => f1 m + f2 m) = model κ n f1 + model κ n f2 := by
    intro κ n f1 f2
    simp only [model]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have hZ : ∀ (n : ℕ) (I A B : Set ℝ), (∀ t : ℝ, 0 ≤ t → (t ∈ I ↔ (t ∈ A ∨ t ∈ B))) →
      (∀ t : ℝ, t ∈ A → t ∈ B → False) →
      Zc n c I = fun m => Zc n c A m + Zc n c B m := by
    intro n I A B hiff hdis
    funext m
    simp only [Zc, Z]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have ht : 0 ≤ ∑ a ∈ S, wt n m a :=
      Finset.sum_nonneg fun a _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    by_cases hA : (∑ a ∈ S, wt n m a) ∈ A
    · have hB : ¬ (∑ a ∈ S, wt n m a) ∈ B := fun hB => hdis _ hA hB
      rw [ite_eq_left ((hiff _ ht).mpr (Or.inl hA)), ite_eq_left hA, ite_eq_right hB, add_zero]
    · by_cases hB : (∑ a ∈ S, wt n m a) ∈ B
      · rw [ite_eq_left ((hiff _ ht).mpr (Or.inr hB)), ite_eq_right hA, ite_eq_left hB, zero_add]
      · rw [ite_eq_right (fun hI => ((hiff _ ht).mp hI).elim hA hB), ite_eq_right hA,
          ite_eq_right hB, add_zero]
  have hfI : ∀ n : ℕ, Zc n c (Set.Iic (1 / 2)) =
      fun m => Zc n c (Set.Ico 0 (6 / 25)) m + Zc n c (Set.Icc (6 / 25) (1 / 2)) m := by
    intro n
    refine hZ n _ _ _ (fun t ht => ?_) (fun t hA hB => ?_)
    · simp only [Set.mem_Iic, Set.mem_Ico, Set.mem_Icc]
      constructor
      · intro h
        rcases lt_or_ge t (6 / 25) with h1 | h1
        · exact Or.inl ⟨ht, h1⟩
        · exact Or.inr ⟨h1, h⟩
      · rintro (⟨_, h1⟩ | ⟨_, h1⟩)
        · linarith
        · exact h1
    · simp only [Set.mem_Ico, Set.mem_Icc] at hA hB
      linarith [hA.2, hB.1]
  have hfMU : ∀ n : ℕ, Zc n c (Set.Icc (6 / 25) (1 / 2)) =
      fun m => Zc n c (Set.Icc (19 / 40) (1 / 2)) m + Zc n c (Set.Ico (6 / 25) (19 / 40)) m := by
    intro n
    refine hZ n _ _ _ (fun t _ => ?_) (fun t hA hB => ?_)
    · simp only [Set.mem_Ico, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        rcases lt_or_ge t (19 / 40) with h3 | h3
        · exact Or.inr ⟨h1, h3⟩
        · exact Or.inl ⟨h3, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by linarith, h2⟩
        · exact ⟨h1, by linarith⟩
    · simp only [Set.mem_Ico, Set.mem_Icc] at hA hB
      linarith [hA.1, hB.2]
  have key : ∀ (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F),
      D κ n s h (Zc n c (Set.Iic (1 / 2))) (Zc n c (Set.Iic (1 / 2))) =
        D κ n s h (Zc n c (Set.Ico 0 (6 / 25))) (Zc n c (Set.Ico 0 (6 / 25)))
        + 2 * D κ n s h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Ico 0 (6 / 25)))
        + (D κ n s h (Zc n c (Set.Icc (19 / 40) (1 / 2))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))
          + 2 * D κ n s h (Zc n c (Set.Ico (6 / 25) (19 / 40))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))
          + D κ n s h (Zc n c (Set.Ico (6 / 25) (19 / 40))) (Zc n c (Set.Ico (6 / 25) (19 / 40)))) := by
    intro κ n s h
    have e1 : D κ n s h (Zc n c (Set.Iic (1 / 2))) (Zc n c (Set.Iic (1 / 2))) =
        D κ n s h (Zc n c (Set.Ico 0 (6 / 25))) (Zc n c (Set.Ico 0 (6 / 25)))
        + 2 * D κ n s h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Ico 0 (6 / 25)))
        + D κ n s h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Icc (6 / 25) (1 / 2))) :=
      bil2 (emp κ n s h) (model κ n) (hE1 κ n s h) (hE2 κ n s h) (hM κ n) _ _ _ (hfI n)
    have e2 : D κ n s h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Icc (6 / 25) (1 / 2))) =
        D κ n s h (Zc n c (Set.Icc (19 / 40) (1 / 2))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))
        + 2 * D κ n s h (Zc n c (Set.Ico (6 / 25) (19 / 40))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))
        + D κ n s h (Zc n c (Set.Ico (6 / 25) (19 / 40))) (Zc n c (Set.Ico (6 / 25) (19 / 40))) :=
      bil2 (emp κ n s h) (model κ n) (hE1 κ n s h) (hE2 κ n s h) (hM κ n) _ _ _ (hfMU n)
    rw [e1, e2]
  exact stage1_abs good _ _ _ _ _ _ _ Sg Sl cost key H1 H2.1 H2.2 H3.1 H3.2 H4 H5 H6

set_option maxHeartbeats 1000000 in
private theorem stage2 : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    ∀ (cost : ℝ),
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |D κ n s h p1 p1| ≤ cost + ε) →
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ h : Polynomial F, h ≠ 0 → c₀ ≤ sing h) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
      |(n:ℝ)^2 * (((Finset.univ : Finset (Fin n → F)).filter
        (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C (s:F) * enc n x + h))).card : ℝ)
        / (q^n * sing h) - 1| ≤ cost + ε) := by
  classical
  intro F _ _ _ q sing enc good y typ emp model dir D p1 cost H hS ε hε
  obtain ⟨c₀, hc₀, hsing⟩ := hS
  obtain ⟨k₀, hk₀, hk⟩ := H (ε / 2) (by positivity)
  have hev := hk k₀ hk₀ le_rfl
  have hq1 : (1 : ℝ) < q := by
    show (1 : ℝ) < ((Fintype.card F : ℕ) : ℝ)
    exact_mod_cast Fintype.one_lt_card
  have hq0 : (0 : ℝ) < q := by linarith
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 hq1
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ 2 / q ^ n ≤ ε / 2 * c₀ :=
    hlim.eventually (Iic_mem_nhds (by positivity))
  filter_upwards [hev, hsmall, Filter.eventually_ge_atTop 1] with n hn hsm hn1
  intro s h hg
  have hy : y k₀ n < n := by
    have hmin := min_le_right ⌊k₀ * (n : ℝ)⌋₊ (n - 1)
    show min ⌊k₀ * (n : ℝ)⌋₊ (n - 1) < n
    omega
  have hmodel : model k₀ n p1 = 1 :=
    model_one n (y k₀ n) hy _
      (fun a => by rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and])
  have hkey : ∃ c' : ℕ, D k₀ n s h p1 p1 = (n : ℝ) ^ 2 / (q ^ n * sing h) * (c' : ℝ) - 1 ∧
      c' ≤ ((Finset.univ : Finset (Fin n → F)).filter
        (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C (s:F) * enc n x + h))).card ∧
      ((Finset.univ : Finset (Fin n → F)).filter
        (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C (s:F) * enc n x + h))).card
          ≤ c' + 1 := by
    refine ⟨((Finset.univ : Finset (Fin n → F)).filter (fun x => Irreducible (enc n x) ∧
        Irreducible (Polynomial.C (s:F) * enc n x + h) ∧
          enc n x ≠ Polynomial.C (s:F) * enc n x + h)).card, ?_, ?_⟩
    · have hemp : emp k₀ n s h p1 p1 = (n : ℝ) ^ 2 / (q ^ n * sing h) *
          (((Finset.univ : Finset (Fin n → F)).filter (fun x => Irreducible (enc n x) ∧
            Irreducible (Polynomial.C (s:F) * enc n x + h) ∧
              enc n x ≠ Polynomial.C (s:F) * enc n x + h)).card : ℝ) := by
        rw [← Finset.sum_boole]
        simp only [emp]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        obtain ⟨hXm, hXd⟩ := enc_spec x
        obtain ⟨hYm, hYd⟩ := affine_spec x (s : F) h hg.2
        refine ite_term _ _ _ _ ?_ ?_
        · rintro ⟨hX, hY, hne⟩
          obtain ⟨tX1, tX2⟩ := typ_facts hXm hXd hX hy
          obtain ⟨tY1, tY2⟩ := typ_facts hYm hYd hY hy
          exact ⟨⟨hYm, hYd, sqf_of_ne hXm hYm hX hY hne, tX1, tY1⟩, tX2, tY2⟩
        · intro hc hR
          by_contra hab
          apply hR
          exact ⟨irr_of_typ hXm.ne_zero (left_ne_zero_of_mul hab),
            irr_of_typ hYm.ne_zero (right_ne_zero_of_mul hab),
            fun heq => not_sqf_eq (irr_of_typ hXm.ne_zero (left_ne_zero_of_mul hab)) heq hc.2.2.1⟩
      simp only [D, dir]
      rw [hemp, hmodel]
      ring
    · exact card_filter_near _ _ _ (fun x hx => ⟨hx.1, hx.2.1⟩)
        (fun x y hPx hRx hPy hRy => fix_unique x y (s : F) h hg.1
          (Classical.byContradiction fun hne => hRx ⟨hPx.1, hPx.2, hne⟩)
          (Classical.byContradiction fun hne => hRy ⟨hPy.1, hPy.2, hne⟩))
  obtain ⟨c', hD, hle1, hle2⟩ := hkey
  have hb : |D k₀ n s h p1 p1| ≤ cost + ε / 2 := hn s h hg
  rw [hD] at hb
  have hA := A_small (q ^ n) c₀ (sing h) ((n : ℝ) ^ 2) ε (pow_pos hq0 n) hc₀ (hsing h hg.1)
    (by positivity) hε hsm
  have h1 := (Nat.cast_le (α := ℝ)).mpr hle1
  have h2 := (Nat.cast_le (α := ℝ)).mpr hle2
  rw [Nat.cast_add, Nat.cast_one] at h2
  have hfin := near_arith _ _ _ cost ε hA.1 hA.2 h1 h2 hb
  rw [mul_div_right_comm]
  exact hfin

set_option maxHeartbeats 1000000 in
private theorem core (hE : EulerRatioFact) (hC : CountCoordFact) : (by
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
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let vanish := fun H : ℝ → ℕ → Fˣ → Polynomial F → ℝ =>
      ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
        ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    ∀ (c cost b : ℝ) (Sg Sl : ℝ → ℕ → Fˣ → Polynomial F → ℝ), 0 < c → cost ≤ b →
    vanish (fun κ n slope h => D κ n slope h p1 p1 - D κ n slope h (Zc n c (Set.Iic (1 / 2))) (Zc n c (Set.Iic (1 / 2)))) →
    (vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico 0 (6 / 25))) (Zc n c (Set.Ico 0 (6 / 25)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Ico 0 (6 / 25))))) →
    (vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (19 / 40) (1 / 2))) (Zc n c (Set.Icc (19 / 40) (1 / 2)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico (6 / 25) (19 / 40))) (Zc n c (Set.Icc (19 / 40) (1 / 2))))) →
    vanish (fun κ n s h => D κ n s h (Zc n c (Set.Ico (6/25) (19/40))) (Zc n c (Set.Ico (6/25) (19/40))) - Sg κ n s h) →
    vanish (fun κ n s h => Sg κ n s h - Sl κ n s h) →
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |Sl κ n s h| ≤ cost + ε) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : F, a ≠ 0 → ∀ h : Polynomial F, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * ((Set.ncard {P : Polynomial F | (P.Monic ∧ P.natDegree = n ∧ Irreducible P) ∧
          ((Polynomial.C a * P + h).Monic ∧ (Polynomial.C a * P + h).natDegree = n ∧
            Irreducible (Polynomial.C a * P + h))} : ℕ) : ℝ) /
        (((Fintype.card F : ℕ) : ℝ)^n * (∏' P : {P : Polynomial F // P.Monic ∧ Irreducible P},
          let x : ℝ := ((Fintype.card F : ℕ) : ℝ) ^ P.val.natDegree
          if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2)) - 1| ≤ b + ε) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish model dir D p1 c cost b Sg Sl hc hb
    H1 H2 H3 H4 H5 H6 ε hε
  have s1 := stage1 F h2 c cost Sg Sl hc H1 H2 H3 H4 H5 H6
  have s2 : ∀ᶠ n in Filter.atTop, ∀ (s : Fˣ) (h : Polynomial F), good n s h →
      |(n:ℝ)^2 * (((Finset.univ : Finset (Fin n → F)).filter
        (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C (s:F) * enc n x + h))).card : ℝ)
        / (q^n * sing h) - 1| ≤ cost + ε := stage2 F h2 cost s1 (euler_lower hE F h2) ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp s2
  refine ⟨N, fun n hn a ha h hh hlo => ?_⟩
  have hg : good n (Units.mk0 a ha) h := ⟨hh, degreeLT_of_natDegree_lt hlo⟩
  have hcount := hC F h2 n (Units.mk0 a ha) h hg
  have hbound := hN n hn (Units.mk0 a ha) h hg
  have hc' : Set.ncard {P : Polynomial F | (P.Monic ∧ P.natDegree = n ∧ Irreducible P) ∧
          ((Polynomial.C a * P + h).Monic ∧ (Polynomial.C a * P + h).natDegree = n ∧
            Irreducible (Polynomial.C a * P + h))} =
      ((Finset.univ : Finset (Fin n → F)).filter
        (fun x => Irreducible (enc n x) ∧ Irreducible (Polynomial.C a * enc n x + h))).card := by
    rw [← Nat.card_coe_set_eq]
    exact hcount.symm
  have hs' : (∏' P : {P : Polynomial F // P.Monic ∧ Irreducible P},
      (let x : ℝ := ((Fintype.card F : ℕ) : ℝ) ^ P.val.natDegree
       if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2)) = sing h := by
    dsimp only [sing]
    apply tprod_congr
    intro P
    simp only [one_div, inv_pow, q]
  rw [hc', hs']
  exact le_trans hbound (by linarith)

end DswCore

section DswWrap

private theorem assemble_Spectral (h1 : HalfBandFact) (h2 : SmallBandFact) (h3 : UpperBandFact)
    (h4 : KernelFact) (h5 : DiscardedFact) (h6 : EnvelopeFact) (h7 : CertFact)
    (h8 : EulerRatioFact) (h9 : CountCoordFact) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    (11 ≤ ringChar K ∧ q < 1087) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ 389 / 100000 + ε) := by
  classical
  intro K _ _ q S prime count hcond
  have hne : (2 : K) ≠ 0 := Ring.two_ne_zero (by have h11 := hcond.1; omega)
  exact core h8 h9 K hne _ _ _ _ _ (by norm_num) (le_trans h7 (by norm_num))
    (h1 K hne _ (by norm_num)) (h2 K hne _ (by norm_num)) (h3 K hne _ (by norm_num))
    (h4 K hne) (h5 K hne) (h6 K hne)

end DswWrap

end DswResidualLocal

theorem Conjectures.Goldbach.DswResidual : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    (11 ≤ ringChar K ∧ q < 1087) → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ 389 / 100000 + ε) := by
  exact DswResidualLocal.assemble_Spectral Conjectures.TwinPrimes.OddtwinPrimeToHalfBand
    Conjectures.Goldbach.DswResidual.SmallBandElimination Conjectures.TwinPrimes.OddtwinUpperBandElimination
    Conjectures.Goldbach.DswResidual.SpectralKernelTransport Conjectures.TwinPrimes.OddtwinSpectralDiscardedCells
    Conjectures.Goldbach.DswResidual.SpectralBuchstabEnvelope Conjectures.TwinPrimes.OddtwinSpectralGridCertificate
    Conjectures.Goldbach.DswStepEulerRatio Conjectures.TwinPrimes.OddtwinAffineCountCoordinates
