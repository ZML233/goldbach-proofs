import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OddtwinFourMarginCellProof

private def decays {A B : Type} (good : ℕ → A → B → Prop)
    (H : ℝ → ℕ → A → B → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε

private theorem decayMix {A B : Type} {good : ℕ → A → B → Prop}
    {U V : ℝ → ℕ → A → B → ℝ} (a b : ℝ)
    (hu : decays good U) (hv : decays good V) :
    decays good (fun κ n s h => a * U κ n s h + b * V κ n s h) := by
  intro ε hε
  let δ := ε / (|a| + |b| + 1)
  have hp : 0 < |a| + |b| + 1 := by positivity
  have hd : 0 < δ := div_pos hε hp
  obtain ⟨k, hk, u⟩ := hu δ hd
  obtain ⟨l, hl, v⟩ := hv δ hd
  refine ⟨min k l, lt_min hk hl, fun κ hκ hkl => ?_⟩
  filter_upwards [u κ hκ (le_min_iff.mp hkl).1, v κ hκ (le_min_iff.mp hkl).2]
    with n hn hm
  intro s h hh
  calc
    _ ≤ |a * U κ n s h| + |b * V κ n s h| := abs_add_le _ _
    _ ≤ |a| * δ + |b| * δ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hn s h hh) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hm s h hh) (abs_nonneg _))
    _ ≤ (|a| + |b| + 1) * δ := by linarith
    _ = ε := mul_div_cancel₀ ε hp.ne'

private noncomputable def mix {A : Type} (a b : ℝ) (f g : A → ℝ) : A → ℝ :=
  fun x => a * f x + b * g x

private theorem extendAffine {A B : Type} (good : ℕ → A → B → Prop)
    (P : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℕ → A → B → ℝ)
    (left : ∀ a b f g t κ n s h, P (mix a b f g) t κ n s h =
      a * P f t κ n s h + b * P g t κ n s h)
    (right : ∀ a b f g t κ n s h, P t (mix a b f g) κ n s h =
      a * P t f κ n s h + b * P t g κ n s h)
    (bound : ∀ c d : ℝ, c ∈ Set.Icc (0:ℝ) 1 → d ∈ Set.Icc (0:ℝ) 1 →
      decays good (P (fun x => x-c) (fun x => x-d)))
    (w c k α β : ℝ) :
    decays good (fun κ n s h =>
      let t := fun x : ℝ => x-c
      let b := fun x : ℝ => x-1/3
      let o := fun _ : ℝ => (1:ℝ)
      w * (P t t κ n s h - α * P o b κ n s h - β * P b o κ n s h - k * P o o κ n s h)) := by
  let T := fun c x : ℝ => x-c
  let o := fun _ : ℝ => (1:ℝ)
  have zero : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have both (a b u v : ℝ) :
      decays good (P (mix a b (T 0) (T 1)) (mix u v (T 0) (T 1))) := by
    have row (d : ℝ) (hd : d ∈ Set.Icc (0:ℝ) 1) :
        decays good (P (T d) (mix u v (T 0) (T 1))) := by
      have eq : P (T d) (mix u v (T 0) (T 1)) =
          (fun κ n s h => u * P (T d) (T 0) κ n s h + v * P (T d) (T 1) κ n s h) := by
        funext κ n s h
        exact right _ _ _ _ _ _ _ _ _
      rw [eq]
      exact decayMix u v (bound _ _ hd zero) (bound _ _ hd one)
    let g := mix u v (T 0) (T 1)
    have eq : P (mix a b (T 0) (T 1)) g =
        (fun κ n s h => a * P (T 0) g κ n s h + b * P (T 1) g κ n s h) := by
      funext κ n s h
      exact left _ _ _ _ _ _ _ _ _
    rw [eq]
    exact decayMix a b (row _ zero) (row _ one)
  have affine (d : ℝ) : mix (1-d) d (T 0) (T 1) = T d := by
    funext x
    dsimp only [mix, T]
    ring
  have const : mix 1 (-1) (T 0) (T 1) = o := by
    funext x
    dsimp only [mix, T, o]
    ring
  have tt := both (1-c) c (1-c) c
  have ob := both 1 (-1) (1-1/3) (1/3)
  have bo := both (1-1/3) (1/3) 1 (-1)
  have oo := both 1 (-1) 1 (-1)
  rw [affine] at tt
  rw [affine, const] at ob bo
  rw [const] at oo
  have total := decayMix 1 (-k) (decayMix 1 (-β) (decayMix 1 (-α) tt ob) bo) oo
  simpa only [one_mul, neg_mul, sub_eq_add_neg, zero_mul, add_zero, T, o] using
    decayMix w 0 total total

set_option maxHeartbeats 1600000 in
theorem linear (F : Type) [Field F] [Fintype F] (i j : ℕ) : (by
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
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    (∀ c d : ℝ, c ∈ Set.Icc (0:ℝ) 1 → d ∈ Set.Icc (0:ℝ) 1 →
      vanish (fun κ n s h => D κ n s h (Z n (box i) (fun x => x-c))
        (Z n (box j) (fun x => x-d)))) →
      ∀ c k α β : ℝ, vanish (fun κ n s h =>
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - α * pair o b - β * pair b o - k * pair o o))) := by
  classical
  intro q sing enc good labels wt Z y typ emp vanish model dir D box bound
  have linearZ (n : ℕ) (I : Set ℝ) (a b : ℝ) (f g : ℝ → ℝ) :
      Z n I (mix a b f g) = mix a b (Z n I f) (Z n I g) := by
    funext m
    dsimp only [Z, mix]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    split <;> ring
  have linearModel (κ : ℝ) (n : ℕ) (a b : ℝ) (f g : Multiset ℕ → ℝ) :
      model κ n (mix a b f g) = a * model κ n f + b * model κ n g := by
    dsimp only [model, mix]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have empLeft (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (a b : ℝ)
      (f g t : Multiset ℕ → ℝ) :
      emp κ n s h (mix a b f g) t = a * emp κ n s h f t + b * emp κ n s h g t := by
    dsimp only [emp, mix]
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> ring
  have empRight (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (a b : ℝ)
      (f g t : Multiset ℕ → ℝ) :
      emp κ n s h t (mix a b f g) = a * emp κ n s h t f + b * emp κ n s h t g := by
    dsimp only [emp, mix]
    rw [mul_left_comm a, mul_left_comm b, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    split <;> ring
  let P := fun (f g : ℝ → ℝ) κ n s h => D κ n s h (Z n (box i) f) (Z n (box j) g)
  refine extendAffine good P ?_ ?_ bound (if i=j then 1 else 2)
  · intro a b f g t κ n s h
    dsimp only [P, D, dir]
    rw [linearZ, empLeft, empRight, linearModel]
    ring
  · intro a b f g t κ n s h
    dsimp only [P, D, dir]
    rw [linearZ, empLeft, empRight, linearModel]
    ring

end OddtwinFourMarginCellProof
