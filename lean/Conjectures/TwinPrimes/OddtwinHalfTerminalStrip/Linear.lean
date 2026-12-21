import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OddtwinTerminalStripProof

set_option maxHeartbeats 1400000 in
lemma unscale (F : Type) [Field F] [Fintype F] (I J : Set ℝ) (c : ℝ) (hc : 0 < c) : (by
  classical
  exact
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
    vanish (fun κ n s h => D κ n s h
      (Z n I (fun t => (t-c)/(1+c))) (Z n J (fun t => (t-c)/(1+c)))) →
    vanish (fun κ n s h => D κ n s h (Zc n c I) (Zc n c J))) := by
  classical
  intro q sing enc good labels wt Z Zc y typ emp vanish model dir D bound
  have hp : 0 < 1+c := by positivity
  have cancel (a x b : ℝ) : a * x * b = (1+c) * (a * (x / (1+c)) * b) := by
    calc
      _ = a * ((1+c) * (x / (1+c))) * b := by rw [mul_div_cancel₀ _ hp.ne']
      _ = _ := by ring
  have hz (n : ℕ) (K : Set ℝ) :
      Zc n c K = fun m => (1+c) * Z n K (fun t => (t-c)/(1+c)) m := by
    funext m
    dsimp only [Zc, Z]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    split
    · exact cancel _ _ _
    · rw [mul_zero]
  have em (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :
      emp κ n s h (fun m => (1+c) * f m) (fun m => (1+c) * g m) =
        (1+c)^2 * emp κ n s h f g := by
    dsimp only [emp]
    rw [mul_left_comm ((1+c)^2)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> ring
  have mo (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :
      model κ n (fun m => (1+c) * f m) = (1+c) * model κ n f := by
    dsimp only [model]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have eq (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
      D κ n s h (Zc n c I) (Zc n c J) = (1+c)^2 * D κ n s h
        (Z n I (fun t => (t-c)/(1+c))) (Z n J (fun t => (t-c)/(1+c))) := by
    dsimp only [D, dir]
    simp only [hz, em, mo]
    ring
  intro ε hε
  have hp2 : 0 < (1+c)^2 := pow_pos hp _
  obtain ⟨k, hk, hbound⟩ := bound (ε / (1+c)^2) (div_pos hε hp2)
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  intro s h hh
  rw [eq, abs_mul, abs_of_pos hp2]
  exact (mul_le_mul_of_nonneg_left (hn s h hh) hp2.le).trans_eq (mul_div_cancel₀ ε hp2.ne')

private lemma strip_indicator (x w : ℝ) :
    letI := Classical.propDecidable
    (if x ∈ Set.Ico (46/125 : ℝ) (19/40) then w else 0) =
      (if x ∈ Set.Ico (6/25 : ℝ) (19/40) then w else 0) -
      (if x ∈ Set.Ico (6/25 : ℝ) (46/125) then w else 0) := by
  by_cases hl : x < 6/25
  · have hm : x < 46/125 := by linarith
    simp [Set.mem_Ico, not_le.mpr hl, not_le.mpr hm]
  have he := le_of_not_gt hl
  by_cases hm : x < 46/125
  · have hr : x < 19/40 := by linarith
    simp [Set.mem_Ico, he, hm, hr, not_le.mpr hm]
  simp [Set.mem_Ico, he, hm, le_of_not_gt hm]

set_option maxHeartbeats 1400000 in
lemma split_strip (F : Type) [Field F] [Fintype F] (c : ℝ) : (by
  classical
  exact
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
    vanish (fun κ n s h => D κ n s h
      (Zc n c (Set.Ico (46/125) (19/40))) (Zc n c (Set.Icc (19/40) (1/2)))) →
    vanish (fun κ n s h =>
      D κ n s h (Zc n c (Set.Ico (6/25) (19/40))) (Zc n c (Set.Icc (19/40) (1/2))) -
      D κ n s h (Zc n c (Set.Ico (6/25) (46/125))) (Zc n c (Set.Icc (19/40) (1/2))))) := by
  classical
  intro q sing enc good labels wt Z Zc y typ emp vanish model dir D bound
  have hz (n : ℕ) :
      Zc n c (Set.Ico (46/125) (19/40)) = fun m =>
        Zc n c (Set.Ico (6/25) (19/40)) m - Zc n c (Set.Ico (6/25) (46/125)) m := by
    funext m
    dsimp only [Zc, Z]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    exact strip_indicator _ _
  have emL (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
      emp κ n s h (fun m => f m - g m) t = emp κ n s h f t - emp κ n s h g t := by
    dsimp only [emp]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> ring
  have emR (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g t : Multiset ℕ → ℝ) :
      emp κ n s h t (fun m => f m - g m) = emp κ n s h t f - emp κ n s h t g := by
    dsimp only [emp]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    split <;> ring
  have mo (κ : ℝ) (n : ℕ) (f g : Multiset ℕ → ℝ) :
      model κ n (fun m => f m - g m) = model κ n f - model κ n g := by
    dsimp only [model]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact mul_sub _ _ _
  have eq (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (g : Multiset ℕ → ℝ) :
      D κ n s h (Zc n c (Set.Ico (6/25) (19/40))) g -
      D κ n s h (Zc n c (Set.Ico (6/25) (46/125))) g =
      D κ n s h (Zc n c (Set.Ico (46/125) (19/40))) g := by
    dsimp only [D, dir]
    rw [hz, emL, emR, mo]
    ring
  intro ε hε
  obtain ⟨k, hk, hbound⟩ := bound ε hε
  refine ⟨k, hk, fun κ hκ hκk => ?_⟩
  filter_upwards [hbound κ hκ hκk] with n hn
  intro s h hh
  rw [eq]
  exact hn s h hh

end OddtwinTerminalStripProof
