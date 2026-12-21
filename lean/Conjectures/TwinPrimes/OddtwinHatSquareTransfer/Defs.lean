import Conjectures.TwinPrimes.OddtwinBoxSingleAuxiliary.Bridge
import Mathlib.Combinatorics.Enumerative.Partition.Basic

namespace Hat
open Finset EightSecondProof
open scoped Classical
noncomputable section

abbrev Mark := ℕ → ∀ {ι : Type} [DecidableEq ι], (ι → ℕ) → Finset ι → ℝ

def Valid (l e : ℝ) (W : Mark) : Prop :=
  (∀ n {ι η : Type} [DecidableEq ι] [DecidableEq η]
    (f : ι → η) (deg : η → ℕ) (S : Finset ι),
    Function.Injective f → W n (deg ∘ f) S = W n deg (S.image f)) ∧
  (∀ n {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι),
    W n deg S ≠ 0 → (∑ x ∈ S, (deg x : ℝ) / n) ∈ Set.Icc l e)

def Z (W : Mark) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ S : Finset ↥(mLabels m), W n (fun x : ↥(mLabels m) => x.1.1) S * (-1:ℝ)^Sᶜ.card

def clip (W : Mark) (K : ℝ) : Mark :=
  fun n {_} [_] deg S => if (8:ℝ)^S.card ≤ K then W n deg S else 0

def Growth (f : ℕ → Multiset ℕ → ℝ) (W : Mark) : Prop :=
  ((∀ n m, |f n m| ≤ 6*(2:ℝ)^m.card) ∧
    (∀ n {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι), |W n deg S| ≤ (8:ℝ)^S.card) ∧
    (∀ K n m, |Z (clip W K) n m| ≤ (8:ℝ)^m.card)) ∨
  ((∀ n m, |f n m| ≤ 6*(8:ℝ)^m.card) ∧
    (∀ n {ι : Type} [DecidableEq ι] (deg : ι → ℕ) (S : Finset ι), |W n deg S| ≤ 1))

def box (i : ℕ) := Set.Ico ((i:ℝ)/7200) (((i:ℝ)+1)/7200)
def hat (i a : ℕ) (t : ℝ) := if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
def ramp (h gap t : ℝ) := min 1 (max (h-t) 0 / gap)
def mass (n : ℕ) (m : Multiset ℕ) (S : Finset ↥(mLabels m)) :=
  ∑ x ∈ S, (x.1.1:ℝ)/n

lemma hat_nonneg (i a : ℕ) {t : ℝ} (ht : t ∈ box i) : 0 ≤ hat i a t := by
  unfold hat
  split <;> linarith [ht.1, ht.2]

lemma hat_bound (i a : ℕ) {t : ℝ} (ht : t ∈ box i) : |hat i a t| ≤ 1 := by
  rw [abs_of_nonneg (hat_nonneg i a ht)]
  unfold hat
  split <;> linarith [ht.1, ht.2]

lemma ramp_bound (h gap t : ℝ) (hg : 0 < gap) :
    0 ≤ ramp h gap t ∧ ramp h gap t ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hg.le), min_le_left _ _⟩

def plain (i a : ℕ) (cut : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ U : Finset ↥(mLabels m),
    if (∀ x ∈ U, cut ≤ (x.1.1:ℝ)/n) ∧ mass n m U ∈ box i then
      hat i a (mass n m U) * (-1:ℝ)^Uᶜ.card else 0

def P (h gap : ℝ) (n : ℕ) (m : Multiset ℕ) (U : Finset ↥(mLabels m)) : ℝ :=
  ∑ V : Finset ↥(mLabels m), if Disjoint V U then
    (-1:ℝ)^V.card * ramp h gap (mass n m V) else 0

def piece (j b : ℕ) (cut h k gap : ℝ) (n : ℕ) (m : Multiset ℕ) : ℝ :=
  ∑ U : Finset ↥(mLabels m),
    if (∀ x ∈ U, cut ≤ (x.1.1:ℝ)/n) ∧ mass n m U ∈ box j then
      hat j b (mass n m U) * (-1:ℝ)^Uᶜ.card * P h gap n m U * P k gap n m U else 0

def y (κ : ℝ) (n : ℕ) := min ⌊κ * n⌋₊ (n-1)
def model (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :=
  ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
    ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
      ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts

variable {F : Type} [Field F]

def enc (n : ℕ) (x : Fin n → F) :=
  Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
def good (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
def typ (X : Polynomial F) :=
  (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree

def Vanish (H : ℝ → ℕ → Fˣ → Polynomial F → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε

variable [Fintype F]

def sing (h : Polynomial F) :=
  let q : ℝ := Fintype.card F
  ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
    if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
    else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2

def joint (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f : Multiset ℕ → Multiset ℕ → ℝ) :=
  (n:ℝ)^2 / ((Fintype.card F : ℝ)^n * sing h) * ∑ x : Fin n → F,
    let X := enc n x
    let Y := Polynomial.C (s:F)*X+h
    if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
        (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
    then f (typ X) (typ Y) else 0

def emp (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f g : Multiset ℕ → ℝ) :=
  (n:ℝ)^2 / ((Fintype.card F : ℝ)^n * sing h) * ∑ x : Fin n → F,
    let X := enc n x
    let Y := Polynomial.C (s:F)*X+h
    if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
        (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
    then f (typ X) * g (typ Y) else 0

def dir (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  emp κ n s h f g - model κ n f * model κ n g
def D (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  (dir κ n s h f g + dir κ n s h g f)/2

end
end Hat
