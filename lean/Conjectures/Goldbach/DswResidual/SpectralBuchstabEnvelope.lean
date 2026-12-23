import Conjectures.TwinPrimes.OddtwinHatCornerExpansion
import Conjectures.TwinPrimes.OddtwinHatLayerDensity
import Conjectures.TwinPrimes.OddtwinHatModelLayers
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer
import Conjectures.TwinPrimes.OddtwinHatUnsignedAverage
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Tactic

-- Copy of OddtwinSpectralBuchstabEnvelope by sosupro; module and space names changed only (MCell to MCellEnv).

section
open Finset Polynomial
open scoped Classical
noncomputable section
namespace MCellEnv

variable {F : Type} [Field F] [Fintype F]

def sing (h : Polynomial F) := ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
  if π.val ∣ h then (1 - ((Fintype.card F:ℝ) ^ π.val.natDegree)⁻¹)⁻¹
  else 1 - (((Fintype.card F:ℝ) ^ π.val.natDegree) - 1)⁻¹ ^ 2

def enc (n : ℕ) (x : Fin n → F) := Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)

def good (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n

def labels (m : Multiset ℕ) := m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)

def wt (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) := (x.1.1:ℝ) / n

def Z (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) :=
  ∑ S : Finset ↥(labels m),
    let t := (∑ a ∈ S, wt n m a)
    if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0

def y (κ : ℝ) (n : ℕ) := min ⌊κ * n⌋₊ (n-1)

def typ (X : Polynomial F) := (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree

def emp (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  (n:ℝ)^2 / ((Fintype.card F:ℝ)^n * sing h) * ∑ x : Fin n → F,
    let X := enc n x
    let Y := Polynomial.C (s:F)*X+h
    if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
        (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
    then f (typ X) * g (typ Y) else 0

def vanish (H : ℝ → ℕ → Fˣ → Polynomial F → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |H κ n s h| ≤ ε

def model (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) :=
  ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
    ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
      ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts

def dir (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  emp κ n s h f g - model κ n f * model κ n g

def D (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) :=
  (dir κ n s h f g + dir κ n s h g f)/2

end MCellEnv
end
end

section
open scoped Classical Polynomial
noncomputable section
namespace Buch
open MCellEnv
variable {F : Type} [Field F] [Fintype F]

def box (i : ℕ) := Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
def hat (i a : ℕ) (t : ℝ) := if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
def rho (fine : Bool) : ℕ → ℕ → ℝ := if fine then (fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
      else max (1/(i:ℝ)) top) else (fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else max (1/(i:ℝ)) top)
def bound (fine : Bool) (i j : ℕ) : ℝ :=
  let A := 7200 - 2*(j+1)
  let B := 7200 - 2*(i+1)
  3*(71/125)*7200^2 * rho fine i A * rho fine j B / ((A:ℝ)^2)

def pair (i j : ℕ) (f g : ℝ → ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) :=
  D κ n s h (Z n (box i) f) (Z n (box j) g)

def Up (f : ℝ → ℕ → Fˣ → F[X] → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
    ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |f κ n s h| ≤ b + ε

def Valid (i j : ℕ) : Prop :=
  2400 ≤ j ∧ j ≤ i ∧ i < 3420 ∧ 7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) ∧
  2*(7200 - 2*(j+1)) < 3*j ∧ 4*(7200 - 2*(j+1)) < 3*(7200-i-1)

def cell (i j : ℕ) (c k u v : ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) :=
  let t := fun x : ℝ => x-c
  let b := fun x : ℝ => x-1/3
  let o := fun _ : ℝ => (1:ℝ)
  (if i=j then (1:ℝ) else 2) *
    (pair i j t t κ n s h - u * pair i j o b κ n s h - v * pair i j b o κ n s h - k * pair i j o o κ n s h)
def price (fine : Bool) (i j : ℕ) (c k u v : ℝ) : ℝ :=
  let A := 7200-2*(j+1)
  let B := 7200-2*(i+1)
  let w := fun (p q : ℝ) => |(p-c)*(q-c) - v*(q-1/3) - u*(p-1/3) - k|
  let corners := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, w (((j:ℝ)+a)/7200) (((i:ℝ)+b)/7200)
  6*(71/125)*7200^2 * corners * rho fine i A * rho fine j B / ((A:ℝ)^2 * (if i=j then 2 else 1))
end Buch
end
end

section
open scoped Classical Polynomial
open Finset Filter

namespace Buch
variable {F : Type} [Field F] [Fintype F]

theorem up_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℕ → Fˣ → Polynomial F → ℝ)
    (b : ι → ℝ) (hs : ∀ i ∈ S, Up (f i) (b i)) :
    Up (fun κ n s h => ∑ i ∈ S, f i κ n s h) (∑ i ∈ S, b i) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε hε
    refine ⟨1, one_pos, fun _ _ _ => Eventually.of_forall fun _ _ _ _ => ?_⟩
    simpa using hε.le
  | @insert i S hi ih =>
    intro ε hε
    have ht := half_pos hε
    obtain ⟨k,hk,h₁⟩ := hs i (mem_insert_self i S) (ε/2) ht
    obtain ⟨l,hl,h₂⟩ := ih (fun j hj => hs j (mem_insert_of_mem hj)) (ε/2) ht
    refine ⟨min k l, lt_min hk hl, fun κ hκ hk' => ?_⟩
    filter_upwards [h₁ κ hκ (hk'.trans (min_le_left _ _)),
      h₂ κ hκ (hk'.trans (min_le_right _ _))] with n hn hn'
    intro s h hh
    rw [sum_insert hi, sum_insert hi]
    exact (abs_add_le _ _).trans ((add_le_add (hn s h hh) (hn' s h hh)).trans_eq (by ring))

theorem up_mul {f : ℝ → ℕ → Fˣ → Polynomial F → ℝ} {b : ℝ} (a : ℝ) (h : Up f b) :
    Up (fun κ n s z => a * f κ n s z) (|a| * b) := by
  intro ε hε
  by_cases ha : a = 0
  · refine ⟨1, one_pos, fun _ _ _ => Eventually.of_forall fun _ _ _ _ => ?_⟩
    simpa [ha] using hε.le
  have hp := abs_pos.mpr ha
  obtain ⟨k,hk,h₁⟩ := h (ε / |a|) (div_pos hε hp)
  refine ⟨k, hk, fun κ hκ hk' => ?_⟩
  filter_upwards [h₁ κ hκ hk'] with n hn
  intro s z hz
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hn s z hz) hp.le).trans_eq
    (by rw [mul_add, mul_div_cancel₀ _ hp.ne'])

theorem up_eq {f g : ℝ → ℕ → Fˣ → Polynomial F → ℝ} {a b : ℝ} (hf : Up f a)
    (he : ∀ κ n s h, g κ n s h = f κ n s h) (hab : a = b) : Up g b := by
  have e : g = f := funext fun κ => funext fun n => funext fun s => funext fun h => he κ n s h
  rw [e, ← hab]
  exact hf

end Buch
end

section
open scoped Classical Polynomial
namespace Buch

private theorem chain_quarters {ε x y z w t : ℝ}
    (h₁ : x ≤ y + ε / 4) (h₂ : y ≤ z + ε / 4)
    (h₃ : z ≤ w + ε / 4) (h₄ : w ≤ t + ε / 4) : x ≤ t + ε := by
  linarith

section
variable (hDensity :
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) →
    2*(7200 - 2*(j+1)) < 3*j → 4*(7200 - 2*(j+1)) < 3*(7200-i-1) →
    ∀ a b : ℕ, a < 2 → b < 2 →
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    ∀ fine : Bool,
    let rho := if fine then (fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
      else max (1/(i:ℝ)) top) else (fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else max (1/(i:ℝ)) top)
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, 0 < m ∧ ∃ ξ : ℝ, 0 < ξ ∧ ξ < (A:ℝ)/7200 ∧
    5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 ∧
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    let mass := fun (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) => ∑ x ∈ S, wt n X x
    let gate := fun (n : ℕ) (X : Multiset ℕ) (r : Fin m) =>
      if ∀ x ∈ X, d r ≤ (x:ℝ)/n then alpha r else 0
    let PX := fun (n : ℕ) (X : Multiset ℕ) =>
      ∑ S : Finset ↥(labels X), if (∀ x ∈ S, cutX ≤ wt n X x) ∧ mass n X S ∈ box i
        then hat i a (mass n X S) else 0
    let marked := fun (n : ℕ) =>
      ∑ v ∈ Finset.range (n+1), if (v:ℝ)/n ∈ box j then
        hat j b ((v:ℝ)/n) * ∑ u ∈ (Finset.univ : Finset (Nat.Partition v)).filter
          (fun u => ∀ x : ℕ, x ∈ u.parts → cutY ≤ (x:ℝ)/n),
          ∏ x ∈ u.parts.toFinset, ((x:ℝ)^(u.parts.count x) * ((u.parts.count x).factorial:ℝ))⁻¹
        else 0
    let cost := fun (κ : ℝ) (n : ℕ) =>
      marked n * model κ n (fun X => PX n X * ∑ r : Fin m, (gate n X r)^2 / gap)
    ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, cost κ n ≤ 3*(71/125)*7200^2 * rho i A * rho j B / ((A:ℝ)^2) + ε)

variable (hLayers :
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) →
    2*(7200 - 2*(j+1)) < 3*j → 4*(7200 - 2*(j+1)) < 3*(7200-i-1) →
    ∀ a b : ℕ, a < 2 → b < 2 →
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    ∀ m : ℕ, 0 < m → ∀ ξ : ℝ, 0 < ξ → ξ < (A:ℝ)/7200 →
    5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 →
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    let mass := fun (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) => ∑ x ∈ S, wt n X x
    let gate := fun (n : ℕ) (X : Multiset ℕ) (r : Fin m) =>
      if ∀ x ∈ X, d r ≤ (x:ℝ)/n then alpha r else 0
    let PX := fun (n : ℕ) (X : Multiset ℕ) =>
      ∑ S : Finset ↥(labels X), if (∀ x ∈ S, cutX ≤ wt n X x) ∧ mass n X S ∈ box i
        then hat i a (mass n X S) else 0
    let P := fun (n : ℕ) (Y : Multiset ℕ) (U : Finset ↥(labels Y)) (r : Fin m) =>
      ∑ V : Finset ↥(labels Y), if Disjoint V U then
        (-1:ℝ)^V.card * min 1 (max (height r - mass n Y V) 0 / gap) else 0
    let major := fun (n : ℕ) (X Y : Multiset ℕ) =>
      PX n X * ∑ U : Finset ↥(labels Y), if (∀ x ∈ U, cutY ≤ wt n Y x) ∧ mass n Y U ∈ box j
        then hat j b (mass n Y U) * (∑ r : Fin m, gate n X r * P n Y U r)^2 else 0
    let modelPair := fun (κ : ℝ) (n : ℕ) =>
      model κ n (fun X => model κ n (major n X))
    let marked := fun (n : ℕ) =>
      ∑ v ∈ Finset.range (n+1), if (v:ℝ)/n ∈ box j then
        hat j b ((v:ℝ)/n) * ∑ u ∈ (Finset.univ : Finset (Nat.Partition v)).filter
          (fun u => ∀ x : ℕ, x ∈ u.parts → cutY ≤ (x:ℝ)/n),
          ∏ x ∈ u.parts.toFinset, ((x:ℝ)^(u.parts.count x) * ((u.parts.count x).factorial:ℝ))⁻¹
        else 0
    let cost := fun (κ : ℝ) (n : ℕ) =>
      marked n * model κ n (fun X => PX n X * ∑ r : Fin m, (gate n X r)^2 / gap)
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, modelPair κ n ≤ cost κ n + ε)

variable (hTransfer :
    ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) →
    2*(7200 - 2*(j+1)) < 3*j → 4*(7200 - 2*(j+1)) < 3*(7200-i-1) →
    ∀ a b : ℕ, a < 2 → b < 2 →
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    ∀ m : ℕ, 0 < m → ∀ ξ : ℝ, 0 < ξ → ξ < (A:ℝ)/7200 →
    5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 →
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
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let joint := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) (typ Y) else 0
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let pair := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : ℝ → ℝ) =>
      D κ n s h (Z n (box i) f) (Z n (box j) g)
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    let mass := fun (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) => ∑ x ∈ S, wt n X x
    let gate := fun (n : ℕ) (X : Multiset ℕ) (r : Fin m) =>
      if ∀ x ∈ X, d r ≤ (x:ℝ)/n then alpha r else 0
    let PX := fun (n : ℕ) (X : Multiset ℕ) =>
      ∑ S : Finset ↥(labels X), if (∀ x ∈ S, cutX ≤ wt n X x) ∧ mass n X S ∈ box i
        then hat i a (mass n X S) else 0
    let P := fun (n : ℕ) (Y : Multiset ℕ) (U : Finset ↥(labels Y)) (r : Fin m) =>
      ∑ V : Finset ↥(labels Y), if Disjoint V U then
        (-1:ℝ)^V.card * min 1 (max (height r - mass n Y V) 0 / gap) else 0
    let major := fun (n : ℕ) (X Y : Multiset ℕ) =>
      PX n X * ∑ U : Finset ↥(labels Y), if (∀ x ∈ U, cutY ≤ wt n Y x) ∧ mass n Y U ∈ box j
        then hat j b (mass n Y U) * (∑ r : Fin m, gate n X r * P n Y U r)^2 else 0
    let avg := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      (joint κ n s h (major n) + joint κ n s h (fun X Y => major n Y X))/2
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |pair κ n s h (hat i a) (hat j b)| ≤ avg κ n s h + ε)

variable (hAverage :
    ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    7200 - 2*(j+1) < 6*(7200 - 2*(i+1)) →
    2*(7200 - 2*(j+1)) < 3*j → 4*(7200 - 2*(j+1)) < 3*(7200-i-1) →
    ∀ a b : ℕ, a < 2 → b < 2 →
    let A := (7200 - 2*(j+1) : ℕ)
    let B := (7200 - 2*(i+1) : ℕ)
    ∀ m : ℕ, 0 < m → ∀ ξ : ℝ, 0 < ξ → ξ < (A:ℝ)/7200 →
    5*ξ < (6*(B:ℝ)-(A:ℝ))/7200 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
    let good := fun (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      h ≠ 0 ∧ h - Polynomial.C (1-(s:F)) * Polynomial.X^n ∈ Polynomial.degreeLT F n
    let labels := fun m : Multiset ℕ => m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
    let wt := fun (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) => (x.1.1:ℝ) / n
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let joint := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f : Multiset ℕ → Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) (typ Y) else 0
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let cutX := (A:ℝ)/7200 - ξ
    let cutY := (B:ℝ)/7200 - ξ
    let H := cutX / (2*(3+1/(m:ℝ)))
    let gap := H / (m:ℝ)
    let height := fun r : Fin m => ((r.val:ℝ)+1)*gap
    let d := fun r : Fin m => cutX - 2*H - 2*height r
    let alpha := fun r : Fin m => d r / ∑ t : Fin m, d t
    let mass := fun (n : ℕ) (X : Multiset ℕ) (S : Finset ↥(labels X)) => ∑ x ∈ S, wt n X x
    let gate := fun (n : ℕ) (X : Multiset ℕ) (r : Fin m) =>
      if ∀ x ∈ X, d r ≤ (x:ℝ)/n then alpha r else 0
    let PX := fun (n : ℕ) (X : Multiset ℕ) =>
      ∑ S : Finset ↥(labels X), if (∀ x ∈ S, cutX ≤ wt n X x) ∧ mass n X S ∈ box i
        then hat i a (mass n X S) else 0
    let P := fun (n : ℕ) (Y : Multiset ℕ) (U : Finset ↥(labels Y)) (r : Fin m) =>
      ∑ V : Finset ↥(labels Y), if Disjoint V U then
        (-1:ℝ)^V.card * min 1 (max (height r - mass n Y V) 0 / gap) else 0
    let major := fun (n : ℕ) (X Y : Multiset ℕ) =>
      PX n X * ∑ U : Finset ↥(labels Y), if (∀ x ∈ U, cutY ≤ wt n Y x) ∧ mass n Y U ∈ box j
        then hat j b (mass n Y U) * (∑ r : Fin m, gate n X r * P n Y U r)^2 else 0
    let avg := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      (joint κ n s h (major n) + joint κ n s h (fun X Y => major n Y X))/2
    let modelPair := fun (κ : ℝ) (n : ℕ) =>
      model κ n (fun X => model κ n (major n X))
    ∀ ε : ℝ, 0 < ε → ∃ k : ℝ, 0 < k ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → avg κ n s h ≤ modelPair κ n + ε)

include hDensity hLayers hTransfer hAverage

set_option maxHeartbeats 1800000 in
theorem hat_up (F : Type) [Field F] [Fintype F] (h2 : (2 : F) ≠ 0)
    (fine : Bool) (i j : ℕ) (hv : Valid i j) (a b : ℕ) (ha : a < 2) (hb : b < 2) :
    Up (F := F) (pair i j (hat i a) (hat j b)) (bound fine i j) := by
  intro ε hε
  have hq : 0 < ε / 4 := by positivity
  obtain ⟨hj, hji, hi, h₁, h₂, h₃⟩ := hv
  obtain ⟨m, hm, ξ, hξ, hx, hy, k₁, hk₁, hd⟩ :=
    hDensity i j hj hji hi h₁ h₂ h₃ a b ha hb fine (ε / 4) hq
  obtain ⟨k₂, hk₂, hl⟩ :=
    hLayers i j hj hji hi h₁ h₂ h₃ a b ha hb m hm ξ hξ hx hy (ε / 4) hq
  obtain ⟨k₃, hk₃, ht⟩ :=
    hTransfer F h2 i j hj hji hi h₁ h₂ h₃ a b ha hb m hm ξ hξ hx hy (ε / 4) hq
  obtain ⟨k₄, hk₄, hav⟩ :=
    hAverage F h2 i j hj hji hi h₁ h₂ h₃ a b ha hb m hm ξ hξ hx hy (ε / 4) hq
  refine ⟨min (min k₁ k₂) (min k₃ k₄), lt_min (lt_min hk₁ hk₂) (lt_min hk₃ hk₄), ?_⟩
  intro κ hκ hle
  obtain ⟨hl₁, hl₂⟩ := le_min_iff.mp (le_min_iff.mp hle).1
  obtain ⟨hl₃, hl₄⟩ := le_min_iff.mp (le_min_iff.mp hle).2
  filter_upwards [hd κ hκ hl₁, hl κ hκ hl₂, ht κ hκ hl₃, hav κ hκ hl₄]
    with n hdn hln htn han s h hh
  exact chain_quarters (ε := ε) (htn s h hh) (han s h hh) hln hdn

end
end Buch
end

section
open scoped Classical Polynomial
open Finset
namespace Buch
noncomputable section
variable (hCorner : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 →
    ∀ i j : ℕ, 2400 ≤ j → j ≤ i → i < 3420 →
    let q : ℝ := Fintype.card F
    let sing := fun h : Polynomial F => ∏' π : {P : Polynomial F // P.Monic ∧ Irreducible P},
      if π.val ∣ h then (1 - (q ^ π.val.natDegree)⁻¹)⁻¹
      else 1 - ((q ^ π.val.natDegree) - 1)⁻¹ ^ 2
    let enc := fun (n : ℕ) (x : Fin n → F) => Polynomial.X^n + ∑ i : Fin n, Polynomial.C (x i) * Polynomial.X^(i:ℕ)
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
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let hat := fun (i a : ℕ) (t : ℝ) =>
      if a = 0 then (i:ℝ)+1-7200*t else 7200*t-i
    let pair := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : ℝ → ℝ) =>
      D κ n s h (Z n (box i) f) (Z n (box j) g)
    ∀ (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (c k u v : ℝ),
      let t := fun x : ℝ => x-c
      let r := fun x : ℝ => x-1/3
      let o := fun _ : ℝ => (1:ℝ)
      let D0 := pair κ n s h
      D0 t t - u * D0 o r - v * D0 r o - k * D0 o o =
        ∑ y ∈ Finset.range 2, ∑ x ∈ Finset.range 2,
          let p := ((j:ℝ)+y)/7200
          let qx := ((i:ℝ)+x)/7200
          ((p-c)*(qx-c)-v*(qx-1/3)-u*(p-1/3)-k) * D0 (hat i x) (hat j y)))
variable (hHat : ∀ (F : Type) [Field F] [Fintype F], (2 : F) ≠ 0 → ∀ (fine : Bool) (i j : ℕ),
    Valid i j → ∀ a b : ℕ, a < 2 → b < 2 → Up (F:=F) (pair i j (hat i a) (hat j b)) (bound fine i j))
include hCorner hHat

set_option maxHeartbeats 1500000 in
theorem cell_up (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (fine : Bool) (i j : ℕ) (hv : Valid i j) (c k u v : ℝ) :
    Up (F:=F) (cell i j c k u v) (price fine i j c k u v) := by
  let w (a b : ℕ) :=
    let p := ((j:ℝ)+a)/7200
    let q := ((i:ℝ)+b)/7200
    (p-c)*(q-c)-v*(q-1/3)-u*(p-1/3)-k
  let f (a b : ℕ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : F[X]) :=
    w a b * pair i j (hat i b) (hat j a) κ n s h
  let g (a b : ℕ) := |w a b| * bound fine i j
  have hf (a : ℕ) (ha : a ∈ range 2) (b : ℕ) (hb : b ∈ range 2) : Up (f a b) (g a b) :=
    up_mul (w a b) (hHat F h2 fine i j hv b a (mem_range.mp hb) (mem_range.mp ha))
  have hsum := up_sum (range 2)
    (fun a κ n s h => ∑ b ∈ range 2, f a b κ n s h)
    (fun a => ∑ b ∈ range 2, g a b)
    (fun a ha => up_sum (range 2) (f a) (g a) (hf a ha))
  refine up_eq (up_mul (if i=j then (1:ℝ) else 2) hsum) ?_ ?_
  · intro κ n s h
    unfold cell
    apply congrArg (fun z : ℝ => (if i=j then (1:ℝ) else 2)*z)
    exact hCorner F h2 i j hv.1 hv.2.1 hv.2.2.1 κ n s h c k u v
  · dsimp only [g]
    simp_rw [← Finset.sum_mul]
    unfold price bound
    dsimp only [w]
    by_cases e : i=j
    · simp only [ite_eq_left e, abs_one]
      ring
    · simp only [ite_eq_right e, abs_of_pos (by norm_num : (0:ℝ)<2)]
      ring

theorem grid_up (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (fine : Bool) (S : Finset (ℕ × ℕ)) (hs : ∀ x ∈ S, Valid x.1 x.2)
    (c k : ℝ) (step : ℕ → ℝ) :
    Up (F:=F) (fun κ n s h => ∑ x ∈ S, cell x.1 x.2 c k (step x.1) (step x.2) κ n s h)
      (∑ x ∈ S, price fine x.1 x.2 c k (step x.1) (step x.2)) :=
  up_sum S (fun x => cell x.1 x.2 c k (step x.1) (step x.2))
    (fun x => price fine x.1 x.2 c k (step x.1) (step x.2))
    (fun x hx => cell_up hCorner hHat F h2 fine x.1 x.2 (hs x hx) c k (step x.1) (step x.2))

end
end Buch
end

open scoped Classical Polynomial

private theorem validBox {i j : ℕ} (hj : 2400 ≤ j) (hji : j ≤ i) (hi : i < 3420)
    (hl : i+7200 ≤ 4*(j+1)) : Buch.Valid i j := by
  unfold Buch.Valid
  omega


set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.DswResidual.SpectralBuchstabEnvelope : (by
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
    let y := fun (κ : ℝ) (n : ℕ) => min ⌊κ * n⌋₊ (n-1)
    let typ := fun X : Polynomial F => (UniqueFactorizationMonoid.normalizedFactors X).map Polynomial.natDegree
    let emp := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (n:ℝ)^2 / (q^n * sing h) * ∑ x : Fin n → F,
        let X := enc n x
        let Y := Polynomial.C (s:F)*X+h
        if Y.Monic ∧ Y.natDegree=n ∧ Squarefree (X*Y) ∧
            (∀ j ∈ typ X, y κ n < j) ∧ (∀ j ∈ typ Y, y κ n < j)
        then f (typ X) * g (typ Y) else 0
    let model := fun (κ : ℝ) (n : ℕ) (f : Multiset ℕ → ℝ) =>
      ∑ a ∈ (Finset.univ : Finset (Nat.Partition n)).filter (fun a => ∀ j ∈ a.parts, y κ n < j),
        ((n:ℝ) * ∏ j ∈ a.parts.toFinset,
          ((j:ℝ)^(a.parts.count j) * ((a.parts.count j).factorial:ℝ))⁻¹) * f a.parts
    let dir := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      emp κ n s h f g - model κ n f * model κ n g
    let D := fun (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) (f g : Multiset ℕ → ℝ) =>
      (dir κ n s h f g + dir κ n s h g f)/2
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 391/1000
    let k : ℝ := 1247157000031/4320000000000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i+1:ℝ)/7200
      let m := max (1/3+2/7200) (min (9/20) (1/3+(7/2)*(t-1/3)))
      (⌊(10:ℝ)^9 * 7200 * (t-c)*(m-c)/(m-1/3)⌋ : ℝ) / (10^9 * 7200)
    let keep := fun i j : ℕ =>
      let N : ℕ := 7200
      let x := N-2*(j+1)
      ¬ (50*j ≥ 17*N ∧ 2*i+3*j>2*N ∧ 4*i+3*j>3*N ∧ 9*i+2*j>5*N ∧ N+2*j>3*(i+1)) ∧
      ¬ (4*x>N ∧ i+2*x>N) ∧ 7*j ≤ 3*N ∧ 2*i+5*j ≤ 3*N ∧ 5*i+2*j ≤ 3*N
    let live := grid.filter (fun p => keep p.1 p.2)
    let box := fun i : ℕ => Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
    let S := fun (T : Finset (ℕ × ℕ)) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) =>
      ∑ x ∈ T,
        let i := x.1
        let j := x.2
        let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
        let t := fun x : ℝ => x-c
        let b := fun x : ℝ => x-1/3
        let o := fun _ : ℝ => (1:ℝ)
        (if i=j then (1:ℝ) else 2) *
          (pair t t - step i * pair o b - step j * pair b o - k * pair o o)
    let rho := fun i d : ℕ =>
      let top : ℝ := 71/(125*(d:ℝ))
      if i+1 ≤ 2*d then 1/(i:ℝ)
      else if 2*d ≤ i ∧ i+1 ≤ 3*d then min top ((1 + Real.log (((i:ℝ)+1-d)/d)) / i)
      else max (1/(i:ℝ)) top
    let cost : ℝ := ∑ x ∈ live,
      let i := x.1
      let j := x.2
      let A := 7200-2*(j+1)
      let B := 7200-2*(i+1)
      let w := fun (u v : ℝ) => |(u-c)*(v-c) - step j*(v-1/3) - step i*(u-1/3) - k|
      let corners := ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, w (((j:ℝ)+a)/7200) (((i:ℝ)+b)/7200)
      6*(71/125)*7200^2 * corners * rho i A * rho j B / ((A:ℝ)^2 * (if i=j then 2 else 1))
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ k₀ →
      ∀ᶠ n in Filter.atTop, ∀ s h, good n s h → |S live κ n s h| ≤ cost + ε) := by
  classical
  intro F _ _ h2 q sing enc good labels wt Z y typ emp model dir D grid c k step keep live box S rho cost
  have hv : ∀ x ∈ live, Buch.Valid x.1 x.2 := by
    simp only [live, grid, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    intro x hx
    let i := x.1
    let j := x.2
    have hi : i < 3420 := hx.1.1.1.2
    have hj : 2400 ≤ j := hx.1.1.2.1
    have hji : j ≤ i := hx.1.2
    have hk : keep i j := hx.2
    apply validBox hj hji hi
    dsimp only [keep] at hk
    have h := hk.2.1
    omega
  exact Buch.grid_up Conjectures.TwinPrimes.OddtwinHatCornerExpansion (Buch.hat_up Conjectures.TwinPrimes.OddtwinHatLayerDensity Conjectures.TwinPrimes.OddtwinHatModelLayers Conjectures.TwinPrimes.OddtwinHatSquareTransfer Conjectures.TwinPrimes.OddtwinHatUnsignedAverage) F h2 true live hv c k step
