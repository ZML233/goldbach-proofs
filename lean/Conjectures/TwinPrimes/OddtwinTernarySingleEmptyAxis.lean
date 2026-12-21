import Mathlib
import Conjectures.TwinPrimes.OddtwinTernaryDirectedRow

set_option maxHeartbeats 2000000 in
theorem Conjectures.TwinPrimes.OddtwinTernarySingleEmptyAxis : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 3],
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
        if t ∈ I then f t * (-1:ℝ)^Sᶜ.card else 0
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
    ∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ), 0 < δ → (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) → (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) → (∀ t ∈ I, |f t| ≤ 1) → (∀ t ∈ J, |g t| ≤ 1) → (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi → 0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) → vanish (fun κ n s h => dir κ n s h (Z n (I ∩ {0}) f) (Z n (J \ {0}) g) + dir κ n s h (Z n (I \ {0}) f) (Z n (J ∩ {0}) g))) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z y typ emp vanish model dir
    uLo uHi vLo vHi δ I J f g hδ hI hJ hf hg hr ε he
  have he2 : 0 < ε/2 := by positivity
  obtain ⟨k,hk,hK⟩ := Conjectures.TwinPrimes.OddtwinTernaryDirectedRow F
    uLo uHi vLo vHi δ (I ∩ {0}) (J \ {0}) f g hδ
    (fun t ht => hI t ht.1) (fun t ht => hJ t ht.1)
    (fun t ht => hf t ht.1) (fun t ht => hg t ht.1) hr (ε/2) he2
  obtain ⟨d,hd,hD⟩ := Conjectures.TwinPrimes.OddtwinTernaryDirectedRow F
    uLo uHi vLo vHi δ (I \ {0}) (J ∩ {0}) f g hδ
    (fun t ht => hI t ht.1) (fun t ht => hJ t ht.1)
    (fun t ht => hf t ht.1) (fun t ht => hg t ht.1) hr (ε/2) he2
  refine ⟨min k d,lt_min hk hd,?_⟩
  intro κ hκ hκ'
  filter_upwards [hK κ hκ (hκ'.trans (min_le_left _ _)),
    hD κ hκ (hκ'.trans (min_le_right _ _))] with n hn hm
  intro s h hh
  exact (abs_add_le _ _).trans ((add_le_add (hn s h hh) (hm s h hh)).trans_eq (add_halves ε))
