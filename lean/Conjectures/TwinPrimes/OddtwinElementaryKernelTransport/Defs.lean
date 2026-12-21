import Conjectures.TwinPrimes.OddtwinHalfRemainderDiagonal

namespace ElementaryKernelTransport
open Finset
open scoped Classical
noncomputable section

def A := Set.Iic (1/2 : ℝ)
def L := Set.Ico 0 (6/25 : ℝ)
def B := Set.Icc (6/25) (1/2 : ℝ)
def H := Set.Icc (19/40) (1/2 : ℝ)
def I := Set.Ico (6/25) (19/40 : ℝ)
def M := Set.Ico (1/3) (19/40 : ℝ)
def box (i : ℕ) := Set.Ico ((i:ℝ)/7200) ((i+1:ℝ)/7200)
def grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter
    (fun p : ℕ × ℕ => p.2 ≤ p.1)
def prime (m : Multiset ℕ) : ℝ := if m.card = 1 then 1 else 0

def labels (m : Multiset ℕ) :=
  m.toFinset.biUnion fun d => (Finset.range (m.count d)).image fun i => (d,i)
def wt (n : ℕ) (m : Multiset ℕ) (x : ↥(labels m)) := (x.1.1:ℝ) / n
def Z (n : ℕ) (I : Set ℝ) (f : ℝ → ℝ) (m : Multiset ℕ) :=
  ∑ S : Finset ↥(labels m),
    let t := ∑ a ∈ S, wt n m a
    if t ∈ I then (if t = 1/2 then (1:ℝ)/2 else 1) * f t * (-1:ℝ)^Sᶜ.card else 0
def Zc (n : ℕ) (c : ℝ) (I : Set ℝ) := Z n I (fun t => t-c)
def flat (n : ℕ) := Z n M (fun _ => 1)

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
def d (c : ℝ) (X Y : Set ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  D κ n s h (Zc n c X) (Zc n c Y)

def remainder (c κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  D κ n s h prime prime - 2 * D κ n s h prime (Zc n c A) + d c M M κ n s h

def adj (step : ℕ → ℝ) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  2 * ∑ i ∈ Finset.Ico 2400 3420, step i *
    D κ n s h (Z n (box i) (fun _ => 1)) (Zc n (1/3) M)

def S (c k : ℝ) (step : ℕ → ℝ) (T : Finset (ℕ × ℕ)) (κ : ℝ)
    (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
  ∑ x ∈ T,
    let i := x.1
    let j := x.2
    let pair := fun (f g : ℝ → ℝ) => D κ n s h (Z n (box i) f) (Z n (box j) g)
    let t := fun x : ℝ => x-c
    let b := fun x : ℝ => x-1/3
    let o := fun _ : ℝ => (1:ℝ)
    (if i=j then (1:ℝ) else 2) *
      (pair t t - step i * pair o b - step j * pair b o - k * pair o o)

def Good (F : Type) [Field F] [Fintype F] : Prop :=
  (∀ c : ℝ, 0 < c → Vanish (F:=F) (fun κ n s h =>
    D κ n s h prime prime - 2 * D κ n s h prime (Zc n c A) + d c A A κ n s h)) ∧
  (∀ c : ℝ, 0 < c → Vanish (F:=F) (d c L L) ∧ Vanish (F:=F) (d c B L)) ∧
  (∀ c : ℝ, 0 < c → Vanish (F:=F) (d c H H) ∧ Vanish (F:=F) (d c I H)) ∧
  (∀ c : ℝ, 0 < c → Vanish (F:=F) (fun κ n s h => d c I I κ n s h - d c M M κ n s h)) ∧
  (∀ step : ℕ → ℝ, (∀ i, 8*(i+1) ≥ 3*7200 → step i = 0) → Vanish (F:=F) (adj step))

end
end ElementaryKernelTransport
