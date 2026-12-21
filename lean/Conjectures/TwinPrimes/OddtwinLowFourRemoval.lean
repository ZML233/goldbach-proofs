import Conjectures.TwinPrimes.OddtwinLowFourRemoval.Join
set_option maxHeartbeats 3000000 in

theorem Conjectures.TwinPrimes.OddtwinLowFourRemoval : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
    ∀ b : ℝ, 238/1000 ≤ b → b < 1/4 →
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
    let L := fun (n : ℕ) => Zc n c (Set.Ico 0 (6/25))
    let prime := fun (m : Multiset ℕ) => if m.card = 1 then (1:ℝ) else 0
    let count := fun (n j : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := ∑ x ∈ S, wt n m x
        if S.card = j ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0
    let Q := fun (n : ℕ) (m : Multiset ℕ) =>
      (2 - (-1:ℝ)^m.card - count n 1 m - count n 2 m)/3
    let four := fun (n : ℕ) (m : Multiset ℕ) =>
      if m.card = 4 ∧ ∀ i ∈ m, b*(n:ℝ) ≤ (i:ℝ) then (1:ℝ) else 0
    vanish (fun κ n s h => D κ n s h prime (L n) - D κ n s h (Q n) (L n) - 2 * D κ n s h (four n) (L n))) := by
  classical
  intro F _ _ h2 c hc b hb hb' q sing enc good labels wt Z Zc y typ emp vanish model dir D L prime count Q four ε he
  have hp : 3 ≤ ringChar F := by
    have h := (CharP.char_is_prime F (ringChar F)).two_le
    have hn : ringChar F ≠ 2 := by
      intro h'
      apply h2
      have he := CharP.cast_eq_zero F (ringChar F)
      rw [h'] at he
      simpa using he
    omega
  let _ : OddCarrier.Data (ringChar F) := DswLeastPrime.mkOddData3 F _ hp
  obtain ⟨k,hk,hK⟩ := LowFour.both (baseChar:=ringChar F) c hc b hb hb' ε he
  refine ⟨k,hk,?_⟩
  intro κ hκ hκ'
  filter_upwards [hK κ hκ hκ'] with n hn
  intro s h hgood
  have hlow : L n = RemainderModel.low c n := RemainderModel.onSet_eq c n
  rw [hlow]
  exact hn s h hgood
