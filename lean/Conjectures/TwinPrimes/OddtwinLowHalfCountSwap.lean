import Mathlib
import Conjectures.TwinPrimes.OddtwinLowHalfCountSwap.Far
import Conjectures.TwinPrimes.OddtwinLowHalfCountSwap.Cut
import Conjectures.TwinPrimes.OddtwinLowHalfCountSwap.Marks

section
/- Adapted from OddtwinHalfSelectedSwitch.Bind (goldbach-proofs, Apache-2.0).
   Replacing the first-moment calculation by the product decay in LowModel
   permits the full interval starting at zero and arbitrary bounded coefficients. -/
namespace ClosedLow
open Hat Finset EightSecondProof LowBandAux
open DswCubicOT DswCubicOT.RoughDiscrepancy DswCubicOT.WeightedBox
open scoped Classical
noncomputable section

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma far_dir (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ) (φ : ℕ → Multiset ℕ → ℝ)
    (hg : ∀ t ∈ I, |g t| ≤ 1) (hp : ∀ n t, |φ n t| ≤ 1) :
    Vanish (F:=F) (fun κ n s h =>
      dir (κ^512) n s h (lower φ κ n) (restricted I g κ n)) := by
  have hq : 3 ≤ Fintype.card F := by
    have h21 : (2 : F) ≠ 1 := by
      intro he
      have h : (1 : F) + 1 = 1 + 0 := by rw [one_add_one_eq_two, add_zero, he]
      exact one_ne_zero (add_left_cancel h)
    have hs : ({(2 : F), 1, 0} : Finset F).card = 3 := by simp [h2, h21]
    rw [← hs]
    exact Finset.card_le_univ _
  have hv := far_multi hq φ hp (restricted I g) (restricted_bound I g hg)
  intro ε hε
  obtain ⟨k, hk, H⟩ := hv ε hε
  refine ⟨k, hk, fun κ hκ hkκ => ?_⟩
  filter_upwards [H κ hκ hkκ] with n hn s h hh
  have hs : lower φ κ n = multiMark n (1/2-κ^256) (φ n) := by
    funext m
    unfold lower multiMark
    refine sum_congr rfl fun S _ => ?_
    exact if_congr Iff.rfl rfl rfl
  unfold dir
  rw [hatJoint, hatModel, hatModel, hs]
  exact hn s h hh

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
private lemma lower_emp (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ) (φ : ℕ → Multiset ℕ → ℝ)
    (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (hp : ∀ n t, |φ n t| ≤ 1) :
    Vanish (F:=F) (fun κ n s h => emp κ n s h (lower φ κ n) (raw I g n)) := by
  have hv := far_dir F h2 I g φ hg hp
  have hc := cut F h2 I g hI hg (lower φ) (lower_bound φ hp)
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  obtain ⟨k₁, hk₁, H₁⟩ := hv _ h3
  obtain ⟨k₂, hk₂, H₂⟩ := hc _ h3
  obtain ⟨k₃, hk₃, H₃⟩ := small_model I g hI hg (lower φ) (lower_bound φ hp) _ h3
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
  obtain ⟨ha, hb⟩ := le_min_iff.mp hkκ
  obtain ⟨hb, hd⟩ := le_min_iff.mp hb
  filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
  have hprod := hn₃.2
  have h₁ := hn₁ s h hh
  unfold dir at h₁
  have h₂ := hn₂ s h hh
  rw [abs_le] at h₁ h₂ hprod ⊢
  constructor <;> linarith only [h₁, h₂, hprod]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 16384 in
theorem switch (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (I : Set ℝ) (g : ℝ → ℝ) (φ : ℕ → Multiset ℕ → ℝ)
    (hI : ∀ t ∈ I, 0 ≤ t ∧ t ≤ 9/20) (hg : ∀ t ∈ I, |g t| ≤ 1)
    (hp : ∀ n t, |φ n t| ≤ 1) :
    Vanish (F:=F) (fun κ n s h => D κ n s h (raw I g n) (full φ n)) := by
  have hr := narrow F h2 (rim φ) (raw I g) (rim_bound φ hp)
    (raw_bound I g hg) (rim_support φ)
  have hl := lower_emp F h2 I g φ hI hg hp
  have hv : Vanish (F:=F) (fun κ n s h => emp κ n s h (full φ n) (raw I g n)) := by
    intro ε hε
    obtain ⟨k, hk, H⟩ := Hat.van_add hl hr ε hε
    refine ⟨k, hk, fun κ hκ hkκ => ?_⟩
    filter_upwards [H κ hκ hkκ] with n hn s h hh
    rw [← split_emp φ κ hκ]
    exact hn s h hh
  have hv' := Hat.van_flip F h2 _ _ hv
  intro ε hε
  obtain ⟨k₁, hk₁, H₁⟩ := hv _ (half_pos hε)
  obtain ⟨k₂, hk₂, H₂⟩ := hv' _ (half_pos hε)
  obtain ⟨k₃, hk₃, H₃⟩ := small_model I g hI hg (fun _ => full φ)
    (fun _ => full_bound φ hp) _ (half_pos hε)
  refine ⟨min k₁ (min k₂ k₃), lt_min hk₁ (lt_min hk₂ hk₃), fun κ hκ hkκ => ?_⟩
  obtain ⟨ha, hb⟩ := le_min_iff.mp hkκ
  obtain ⟨hb, hd⟩ := le_min_iff.mp hb
  filter_upwards [H₁ κ hκ ha, H₂ κ hκ hb, H₃ κ hκ hd] with n hn₁ hn₂ hn₃ s h hh
  have hprod := hn₃.1
  have h₁ := hn₁ s h hh
  have h₂ := hn₂ s h hh
  unfold D dir
  rw [abs_le] at h₁ h₂ hprod ⊢
  constructor <;> linarith only [h₁, h₂, hprod]

end
end ClosedLow
end

theorem Conjectures.TwinPrimes.OddtwinLowHalfCountSwap : (by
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
    let E0 := fun (n : ℕ) => Zc n c ({0} : Set ℝ)
    vanish (fun κ n s h => 3 * c * D κ n s h (Q n) (L n) - D κ n s h (E0 n) (L n))) := by
  exact ClosedLow.count_swap ClosedLow.switch
