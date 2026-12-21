import Mathlib
import Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal
import Conjectures.TwinPrimes.OddtwinHalfComplementCross
import Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap
import Conjectures.TwinPrimes.OddtwinLowClosedSwap

set_option maxHeartbeats 800000 in
theorem Conjectures.TwinPrimes.OddtwinPrimeToHalfBand : (by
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
    ∀ c : ℝ, 0 < c → vanish (fun κ n slope h => D κ n slope h p1 p1 - D κ n slope h (Zc n c (Set.Iic (1 / 2))) (Zc n c (Set.Iic (1 / 2))))) := by
  classical
  intro F _ _ hF q sing enc good labels wt Z Zc y typ emp vanish model dir D p1 c hc
  have combine (a b z u v ε : ℝ)
      (r : |a - 2*b + z| ≤ ε/7) (s : |b - z - u| ≤ ε/7)
      (t : |u - v| ≤ ε/7) (w : |v| ≤ ε/7) : |a-z| ≤ ε := by
    rw [abs_le] at r s t w ⊢
    constructor <;> linarith only [r.1, r.2, s.1, s.2, t.1, t.2, w.1, w.2]
  intro ε hε
  have hδ : 0 < ε/7 := by positivity
  obtain ⟨kr, hkr, br⟩ := Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal F hF c hc (ε/7) hδ
  obtain ⟨ks, hks, bs⟩ := Conjectures.TwinPrimes.OddtwinHalfComplementCross F hF c hc (ε/7) hδ
  obtain ⟨kt, hkt, bt⟩ := Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap F hF c hc (ε/7) hδ
  obtain ⟨kw, hkw, bw⟩ := Conjectures.TwinPrimes.OddtwinLowClosedSwap F hF c hc (ε/7) hδ
  refine ⟨min (min kr ks) (min kt kw), lt_min (lt_min hkr hks) (lt_min hkt hkw), ?_⟩
  intro κ hk h
  obtain ⟨hrs, htw⟩ := le_min_iff.mp h
  obtain ⟨hr, hs⟩ := le_min_iff.mp hrs
  obtain ⟨ht, hw⟩ := le_min_iff.mp htw
  filter_upwards [br κ hk hr, bs κ hk hs, bt κ hk ht, bw κ hk hw] with n r s t w
  intro slope shift hadm
  exact combine _ _ _ _ _ ε (r slope shift hadm) (s slope shift hadm)
    (t slope shift hadm) (w slope shift hadm)
