import Mathlib
import Conjectures.TwinPrimes.OddtwinTernaryPeelParity
import Conjectures.TwinPrimes.OddtwinTernaryPeelingSecond

set_option maxHeartbeats 2000000 in
theorem Conjectures.TwinPrimes.OddtwinTernaryPeelMidpoint : (by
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
    let midpoint := fun (n : ℕ) (m : Multiset ℕ) =>
      if ∃ i : ↥(labels m), wt n m i < 41/162 then
        let T := ∑ S : Finset ↥(labels m),
          let t := ∑ a ∈ S, wt n m a
          if t≤1/2 then (if t=1/2 then (1:ℝ)/2 else 1)*(-1:ℝ)^S.card else 0
        T
      else 0
    vanish (fun κ n s h => emp κ n s h (midpoint n) (Z n (Set.Ioc (17/50) (10/27)) id))) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z y typ emp vanish midpoint ε he
  let p1 := fun m : Multiset ℕ => if m.card = 1 then (1:ℝ) else 0
  let parity := fun (n : ℕ) (m : Multiset ℕ) =>
    if ∃ i : ↥(labels m), wt n m i < 41/162 then
      3*p1 m - 1 + (-1:ℝ)^m.card
    else 0
  have hparity : vanish (fun κ n s h => emp κ n s h (parity n) (Z n (Set.Ioc (17/50) (10/27)) id)) := Conjectures.TwinPrimes.OddtwinTernaryPeelParity F
  let peeled := fun (n : ℕ) (m : Multiset ℕ) =>
    if ∃ i : ↥(labels m), wt n m i < 41/162 then
      let T := ∑ S : Finset ↥(labels m),
        let t := ∑ a ∈ S, wt n m a
        if t≤1/2 then (if t=1/2 then (1:ℝ)/2 else 1)*(-1:ℝ)^S.card else 0
      3*p1 m - (T+1-(-1:ℝ)^m.card)
    else 0
  have hpeeled : vanish (fun κ n s h => emp κ n s h (peeled n) (Z n (Set.Ioc (17/50) (10/27)) id)) := Conjectures.TwinPrimes.OddtwinTernaryPeelingSecond F
  have eq (n : ℕ) (m : Multiset ℕ) : midpoint n m = parity n m - peeled n m := by
    dsimp only [midpoint, parity, peeled]
    split <;> ring
  obtain ⟨a,ha,hA⟩ := hparity (ε/2) (by positivity)
  obtain ⟨b,hb,hB⟩ := hpeeled (ε/2) (by positivity)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro κ hk hk'
  filter_upwards [hA κ hk (hk'.trans (min_le_left _ _)),
    hB κ hk (hk'.trans (min_le_right _ _))] with n hn hn'
  intro s h hg
  have diff (g : Multiset ℕ → ℝ) :
      emp κ n s h (midpoint n) g =
        emp κ n s h (parity n) g - emp κ n s h (peeled n) g := by
    unfold emp
    rw [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    dsimp only
    split
    · rw [eq,sub_mul]
    · exact (sub_zero _).symm
  rw [diff]
  exact (abs_sub _ _).trans ((add_le_add (hn s h hg) (hn' s h hg)).trans_eq (by ring))
