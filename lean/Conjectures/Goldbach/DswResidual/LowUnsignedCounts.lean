import Mathlib
import Conjectures.TwinPrimes.OddtwinLowEmptyPair
import Conjectures.TwinPrimes.OddtwinLowOneZeroAxis
import Conjectures.Goldbach.DswResidual.LowUnsignedCountsJoin

-- Copy of OddtwinLowUnsignedCounts by zcxiaobao; module and space names changed only (HalfSelected to HalfSelectedLow).
open Finset Filter
set_option maxHeartbeats 3500000 in
theorem Conjectures.Goldbach.DswResidual.LowUnsignedCounts : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ c : ℝ, 0 < c →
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
    let count := fun (n j : ℕ) (m : Multiset ℕ) =>
      ∑ S : Finset ↥(labels m),
        let t := ∑ x ∈ S, wt n m x
        if S.card = j ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0
    let Q := fun (n : ℕ) (m : Multiset ℕ) =>
      (2 - (-1:ℝ)^m.card - count n 1 m - count n 2 m)/3
    vanish (fun κ n s h => D κ n s h (Q n) (L n))) := by
  classical
  intro F _ _ h2 c hc q sing enc good labels wt Z Zc y typ emp vanish model dir D L count Q ε he
  let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
  have hA : vanish (fun κ n s h => D κ n s h (E0 n) (L n) - D κ n s h (E0 n) (E0 n)) :=
    Conjectures.TwinPrimes.OddtwinLowOneZeroAxis F h2 c hc
  have hB : vanish (fun κ n s h => D κ n s h (E0 n) (E0 n)) :=
    Conjectures.TwinPrimes.OddtwinLowEmptyPair F h2 c hc
  have unit := LowJoin.central F h2 c hc LowJoin.unitWeight LowJoin.unit_bound (LowJoin.unit_emp F h2 c hc)
  have counted := LowJoin.central F h2 c hc LowEdge.count LowJoin.count_bound (LowJoin.count_emp F h2 c hc)
  have comb := Hat.van_add (Hat.van_mul (2*c) unit) (Hat.van_mul (-c) counted)
  have qeq (n : ℕ) : Q n = LowJoin.qwt n := by
    funext m
    have ce : count n 1 m + count n 2 m = LowEdge.count n m := by
      unfold count LowEdge.count
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      have single (k : ℕ) (t : ℝ) :
          (if k = 1 ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0) +
          (if k = 2 ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0) =
          (if (k = 1 ∨ k = 2) ∧ t ≤ 1/2 then (if t = 1/2 then (1:ℝ)/2 else 1) else 0) := by
        by_cases hx : k = 1
        · subst k
          norm_num
        · simp [hx]
      exact single S.card (∑ x ∈ S, wt n m x)
    unfold Q LowJoin.qwt
    rw [← ce]
    ring
  have hC : vanish (fun κ n s h => 3*c*D κ n s h (Q n) (L n) - D κ n s h (E0 n) (L n)) := by
    intro ε' he'
    obtain ⟨k,hk,H⟩ := comb ε' he'
    refine ⟨k,hk,fun κ hκ hkκ => ?_⟩
    filter_upwards [H κ hκ hkκ, eventually_ge_atTop 1] with n hn hn' s h hh
    rw [qeq]
    have leq : L n = RemainderModel.low c n := RemainderModel.onSet_eq c n
    rw [leq]
    change |3*c*Hat.D κ n s h (LowJoin.qwt n) (RemainderModel.low c n) -
      Hat.D κ n s h (LowJoin.axis c n) (RemainderModel.low c n)| ≤ ε'
    rw [LowJoin.relation κ c n hn',sub_eq_add_neg,← neg_mul]
    exact hn s h hh
  have hp : 0 < 3*c := by positivity
  let δ := c*ε
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a,ha,hα⟩ := hA δ hd
  obtain ⟨b,hb,hβ⟩ := hB δ hd
  obtain ⟨d,hk,hγ⟩ := hC δ hd
  refine ⟨min (min a b) d,lt_min (lt_min ha hb) hk,?_⟩
  intro κ hκ hk'
  obtain ⟨hab,hkd⟩ := le_min_iff.mp hk'
  obtain ⟨hka,hkb⟩ := le_min_iff.mp hab
  filter_upwards [hα κ hκ hka,hβ κ hκ hkb,hγ κ hκ hkd] with n h1 h2 h3
  intro s h hg
  have aux (x y z : ℝ) (h1 : |y-z| ≤ δ) (h2 : |z| ≤ δ)
      (h3 : |3*c*x-y| ≤ δ) : |x| ≤ ε := by
    apply le_of_mul_le_mul_left _ hp
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp]
    unfold δ at h1 h2 h3
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  exact aux _ _ _ (h1 s h hg) (h2 s h hg) (h3 s h hg)
