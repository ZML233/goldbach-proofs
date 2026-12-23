import Conjectures.TwinPrimes.OddtwinLowNonemptyRows
import Conjectures.TwinPrimes.OddtwinLowEmptyPair
import Conjectures.TwinPrimes.OddtwinSmallBandElimination.Closed
import Conjectures.TwinPrimes.OddtwinLowFourRemoval
import Conjectures.Goldbach.DswResidual.LowUnsignedCounts
import Conjectures.TwinPrimes.OddtwinLowSquareRemainder
import Conjectures.TwinPrimes.OddtwinLowSquareComparison
import Conjectures.TwinPrimes.OddtwinLowFourModel
import Conjectures.TwinPrimes.OddtwinLowSquareModel

-- Copy of OddtwinSmallBandElimination by kanfanle233; module and space names changed only (HalfSelected to HalfSelectedLow).

private lemma choose_four_cutoff {K η : ℝ} (hK : 0 < K) (hη : 0 < η) :
    ∃ b : ℝ, 238/1000 ≤ b ∧ b < 1/4 ∧ 4*(1-4*b)^3*K ≤ η := by
  let t := min (1/100 : ℝ) (η / (4*K))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht₁ : t ≤ 1/100 := min_le_left _ _
  have ht₂ : t * (4*K) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have ht₃ : t^3 ≤ t := by
    simpa only [pow_one] using pow_le_pow_of_le_one ht.le
      (by linarith only [ht₁] : t ≤ 1) (show 1 ≤ (3:ℕ) by decide)
  refine ⟨(1-t)/4, by linarith, by linarith, ?_⟩
  rw [show 1-4*((1-t)/4) = t by ring, mul_comm 4 (t^3), mul_assoc]
  exact (mul_le_mul_of_nonneg_right ht₃ (by positivity)).trans ht₂

private lemma low_band_self_close {x y ε : ℝ} (h₁ : |x-y| ≤ ε/2) (h₂ : |y| ≤ ε/2) :
    |x| ≤ ε := by
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

private lemma small_mixed {x l p q f r u v b K ε : ℝ}
    (hε : 0 < ε) (hK : 0 < K) (hb : 4*(1-4*b)^3*K ≤ ε/12)
    (h₁ : |l| ≤ ε/12) (h₂ : |p-l-x| ≤ ε/12)
    (h₃ : |p-q-2*f| ≤ ε/12) (h₄ : |q| ≤ ε/12)
    (h₅ : |f+r| ≤ ε/12) (h₆ : |r| ≤ u*v + ε/12)
    (h₇ : 0 ≤ u ∧ u ≤ 4*(1-4*b)^3) (h₈ : v ≤ K) :
    |x| ≤ ε := by
  have huv : u*v ≤ ε/12 :=
    (mul_le_mul_of_nonneg_left h₈ h₇.1).trans
      ((mul_le_mul_of_nonneg_right h₇.2 hK.le).trans hb)
  rw [abs_le] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  constructor <;> linarith only [hε, huv, h₁, h₂, h₃, h₄, h₅, h₆]

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem Conjectures.Goldbach.DswResidual.SmallBandElimination : (by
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
    ∀ c : ℝ, 0 < c → vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Ico 0 (6 / 25))) (Zc n c (Set.Ico 0 (6 / 25)))) ∧ vanish (fun κ n slope h => D κ n slope h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Ico 0 (6 / 25))))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish model dir D c hc
  have hself : vanish (fun κ n s h =>
      D κ n s h (Zc n c (Set.Ico 0 (6/25))) (Zc n c (Set.Ico 0 (6/25)))) := by
    intro ε hε
    obtain ⟨k₁,hk₁,H₁⟩ := Conjectures.TwinPrimes.OddtwinLowNonemptyRows F h2 c hc _ (half_pos hε)
    obtain ⟨k₂,hk₂,H₂⟩ := Conjectures.TwinPrimes.OddtwinLowEmptyPair F h2 c hc _ (half_pos hε)
    refine ⟨min k₁ k₂, lt_min hk₁ hk₂, fun κ hκ hk => ?_⟩
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp hk
    filter_upwards [H₁ κ hκ h₁, H₂ κ hκ h₂] with n hn₁ hn₂ s h hh
    exact low_band_self_close (hn₁ s h hh) (hn₂ s h hh)
  refine ⟨hself, ?_⟩
  intro ε hε
  have hη : 0 < ε/12 := by positivity
  obtain ⟨K,hK,k₀,hk₀,H₀⟩ := Conjectures.TwinPrimes.OddtwinLowSquareModel c hc
  obtain ⟨b,hb,hb',hsmall⟩ := choose_four_cutoff hK hη
  obtain ⟨k₁,hk₁,H₁⟩ := hself _ hη
  obtain ⟨k₂,hk₂,H₂⟩ := SmallClosed.complete F h2 c hc _ hη
  obtain ⟨k₃,hk₃,H₃⟩ := Conjectures.TwinPrimes.OddtwinLowFourRemoval F h2 c hc b hb hb' _ hη
  obtain ⟨k₄,hk₄,H₄⟩ := Conjectures.Goldbach.DswResidual.LowUnsignedCounts F h2 c hc _ hη
  obtain ⟨k₅,hk₅,H₅⟩ := Conjectures.TwinPrimes.OddtwinLowSquareRemainder F h2 c hc b hb hb' _ hη
  obtain ⟨k₆,hk₆,H₆⟩ := Conjectures.TwinPrimes.OddtwinLowSquareComparison F h2 c hc b hb hb' _ hη
  have H₇ := Conjectures.TwinPrimes.OddtwinLowFourModel b hb hb'
  refine ⟨min (min (min k₀ k₁) (min k₂ k₃)) (min (min k₄ k₅) k₆),
    lt_min (lt_min (lt_min hk₀ hk₁) (lt_min hk₂ hk₃)) (lt_min (lt_min hk₄ hk₅) hk₆),
    fun κ hκ hk => ?_⟩
  obtain ⟨h₀₃,h₄₆⟩ := le_min_iff.mp hk
  obtain ⟨h₀₁,h₂₃⟩ := le_min_iff.mp h₀₃
  obtain ⟨h₀,h₁⟩ := le_min_iff.mp h₀₁
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₂₃
  obtain ⟨h₄₅,h₆⟩ := le_min_iff.mp h₄₆
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₄₅
  filter_upwards [H₀ κ hκ h₀, H₁ κ hκ h₁, H₂ κ hκ h₂, H₃ κ hκ h₃, H₄ κ hκ h₄,
    H₅ κ hκ h₅, H₆ κ hκ h₆, H₇] with n hn₀ hn₁ hn₂ hn₃ hn₄ hn₅ hn₆ hn₇ s h hh
  exact small_mixed hε hK hsmall (hn₁ s h hh) (hn₂ s h hh) (hn₃ s h hh)
    (hn₄ s h hh) (hn₅ s h hh) (hn₆ s h hh) (hn₇ κ) hn₀
