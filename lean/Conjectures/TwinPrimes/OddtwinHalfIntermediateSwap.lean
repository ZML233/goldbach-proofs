import Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap.Parts
import Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap.SwitchBind
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Linear

open scoped Classical Polynomial
open DswCubicOT DswCubicOT.RoughDiscrepancy

namespace HalfIntermediate

lemma all_vanish (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (hq : 3 ≤ Fintype.card F) {c : ℝ} (hc : 0 < c) :
    Hat.Vanish (F := F) (fun κ n s h => (c+1)^2 * (
      roughDiscrepancy F κ n s h (initial c n) (mid c n) +
      roughDiscrepancy F κ n s h (mid c n) (finalPart c n))) := by
  have hlo : Hat.Vanish (F := F) (fun κ n s h =>
      roughDiscrepancy F κ n s h (initial c n) (mid c n)) :=
    initial_vanish hq hc
  have hhi := MidSelected.switch F h2 middle (test c) (last c)
    (fun _ ht => ⟨ht.1, ht.2⟩) (test_bound hc) (last_bound hc) (last_zero c)
  simp_rw [hat_D] at hhi
  exact Hat.van_mul ((c+1)^2) (Hat.van_add hlo hhi)

end HalfIntermediate

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 8192 in
theorem Conjectures.TwinPrimes.OddtwinHalfIntermediateSwap : (by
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
    ∀ c : ℝ, 0 < c →
    vanish (fun κ n slope h => D κ n slope h p1 (Zc n c (Set.Icc 0 (9 / 20))) - D κ n slope h (Zc n c (Set.Iic (1 / 2))) (Zc n c (Set.Icc 0 (9 / 20))) - (D κ n slope h p1 (Zc n c (Set.Ico 0 (6 / 25))) - D κ n slope h (Zc n c (Set.Ico 0 (6 / 25))) (Zc n c (Set.Ico 0 (6 / 25))) - D κ n slope h (Zc n c (Set.Icc (6 / 25) (1 / 2))) (Zc n c (Set.Ico 0 (6 / 25)))))) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z Zc y typ emp vanish model dir D p1 c hc
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hp : p1 = p1Type := funext fun m => (p1Type_eq_ite m).symm
  have hb (n : ℕ) (I : Set ℝ) : Zc n c I = HalfCross.band c I n := by
    funext m
    dsimp only [Zc, Z, HalfCross.band, DswCubicOT.Mark.Z]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  intro ε hε
  obtain ⟨k, hk, H⟩ := HalfIntermediate.all_vanish F h2 hq hc ε hε
  refine ⟨k, hk, fun κ hκ hk' => ?_⟩
  filter_upwards [H κ hκ hk'] with n hn s h hh
  have he (f g : Multiset ℕ → ℝ) :
      emp κ n s h f g = empiricalPairMeasure F κ n s h f g :=
    HalfCross.emp_eq κ n s h f g
  have hm (f : Multiset ℕ → ℝ) : model κ n f = modelMeasure κ n f :=
    HalfCross.model_eq κ n f
  have hd (f g : Multiset ℕ → ℝ) :
      D κ n s h f g = roughDiscrepancy F κ n s h f g := by
    dsimp only [D, dir]
    rw [he, he, hm, hm]
    rfl
  simp only [hp, hb, hd]
  have hcross := HalfIntermediate.inter_identity hc κ n s h
  dsimp only at hcross
  rw [hcross]
  exact hn s h hh
