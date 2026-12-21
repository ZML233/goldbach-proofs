import Mathlib
import Conjectures.TwinPrimes.OddtwinTernaryPeelingFirst
import Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark

set_option maxHeartbeats 1800000 in
theorem Conjectures.TwinPrimes.OddtwinTernaryPeelAboveMark : (by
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
    let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
    let peeled := fun (n : ℕ) (m : Multiset ℕ) =>
      if ∃ i : ↥(labels m), wt n m i < 61/200 then
        let T := ∑ S : Finset ↥(labels m),
          let t := ∑ a ∈ S, wt n m a
          if 0<t ∧ t≤79/200 then (-1:ℝ)^S.card else 0
        6*p1 m - (1-(-1:ℝ)^m.card)*(3+T)
      else 0
    let weighted := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → ℝ) (g : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ X) (typ Y) else 0
    let side := fun (b : Bool) (n : ℕ) (a : Multiset ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := (∑ a ∈ S, wt n m a)
        if t ∈ Set.Ioc 0 (17/50) then
          if decide (∃ i : ↥(labels a), wt n a i ≤ t) = b then t * (-1:ℝ)^Sᶜ.card else 0
        else 0
    (∀ (uLo uHi vLo vHi δ : ℚ) (I J : Set ℝ) (f g : ℝ → ℝ), 0 < δ → (∀ t ∈ I, (uLo : ℝ) ≤ t ∧ t ≤ (uHi : ℝ)) → (∀ t ∈ J, (vLo : ℝ) ≤ t ∧ t ≤ (vHi : ℝ)) → (∀ t ∈ I, |f t| ≤ 1) → (∀ t ∈ J, |g t| ≤ 1) → (∀ u v : ℚ, uLo ≤ u → u ≤ uHi → vLo ≤ v → v ≤ vHi → 0 ≤ u ∧ 0 ≤ v ∧ δ ≤ 2 - 5 * max u v + min u v ∧ δ ≤ 1 - u - v) → vanish (fun κ n slope h => dir κ n slope h (Z n I f) (Z n J g))) →
    vanish (fun κ n s h => weighted κ n s h (peeled n) (side false n))) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z y typ emp vanish model dir p1 peeled weighted side hrow
  have hall : vanish (fun κ n s h =>
      emp κ n s h (peeled n) (Z n (Set.Ioc 0 (17/50)) id)) :=
    Conjectures.TwinPrimes.OddtwinTernaryPeelingFirst F hrow
  have hbelow : vanish (fun κ n s h =>
      weighted κ n s h (peeled n) (side true n)) :=
    Conjectures.TwinPrimes.OddtwinTernaryPeelBelowMark F
  have split_side (n : ℕ) (a m : Multiset ℕ) :
      side false n a m = Z n (Set.Ioc 0 (17/50)) id m - side true n a m := by
    dsimp only [side, Z, id_eq]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases ht : (∑ x ∈ S, wt n m x) ∈ Set.Ioc 0 (17/50 : ℝ)
    · simp only [ht, ↓reduceIte]
      cases decide (∃ i : ↥(labels a), wt n a i ≤ ∑ x ∈ S, wt n m x) <;> simp
    · simp only [ht, ↓reduceIte, sub_self]
  have split_weight (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
      weighted κ n s h (peeled n) (side false n) =
        emp κ n s h (peeled n) (Z n (Set.Ioc 0 (17/50)) id) -
        weighted κ n s h (peeled n) (side true n) := by
    dsimp only [weighted, emp]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split
    · rw [split_side, mul_sub]
    · rw [sub_self]
  intro ε hε
  obtain ⟨k₁, hk₁, h₁⟩ := hall (ε/2) (half_pos hε)
  obtain ⟨k₂, hk₂, h₂⟩ := hbelow (ε/2) (half_pos hε)
  refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun κ hκ hk => ?_⟩
  filter_upwards [h₁ κ hκ (le_min_iff.mp hk).1, h₂ κ hκ (le_min_iff.mp hk).2] with n h₁n h₂n
  intro s h hh
  rw [split_weight]
  exact (abs_sub _ _).trans ((add_le_add (h₁n s h hh) (h₂n s h hh)).trans_eq (add_halves ε))
