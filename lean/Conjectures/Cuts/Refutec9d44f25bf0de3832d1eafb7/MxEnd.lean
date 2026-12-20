import Conjectures.Cuts.Refutec9d44f25bf0de3832d1eafb7.MxFreq
noncomputable section
open Finset Filter
open scoped Classical
namespace Mx
def scalesGoal : Prop := ∀ {k i j : ℕ} (hk : 20 ≤ k) (hi : i < k) (hj : j < k),  Scale (8^k) (ax k i) (bx k j) (px k i) (qx k j)

def disjointSliceGoal : Prop := ∀ {k i j r s : ℕ} (h : (i,j) ≠ (r,s)),  Disjoint (edges (ax k i) (bx k j) (px k i) (qx k j)) (edges (ax k r) (bx k s) (px k r) (qx k s))

def sizeEdgesGoal : Prop := ∀ {Y A B P Q : ℕ} (h : Scale Y A B P Q), 
 ((edges A B P Q).image row).card ≤ Y^8005 ∧ ((edges A B P Q).image col).card ≤ Y^8003 ∧ ∀ e ∈ edges A B P Q, e.2.1 ≤ Y^3205 ∧ Y^4800 ≤ total e ∧ total e ≤ 32*Y^4800 ∧ (logN Y)^2 ≤ mass e

def legalGoal : Prop :=  ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q → ∀ e ∈ edges A B P Q, e ∈ goal (total e)

def wBoundGoal : Prop :=  ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q → ∀ e ∈ edges A B P Q, |w e| ≤ (Y:ℝ)^3/2

def graphGoal : Prop := ∀ (F : Finset E) (u v : V → ℝ) (z : E → ℝ) (W : ℝ) (R K : ℕ) (hw : 0 < W) (hr : 0 < R)
 (hp : ∀ e ∈ F, e.2.1 ≤ K) (hz : ∀ e ∈ F, |z e| ≤ 10) (hc : ∀ e ∈ F, |w e| ≤ W/2)
 (compress : ∀ (s : Finset ℕ) (U : ℕ → ℝ) (W : ℝ), 0 < W → ∀ R : ℕ, 0 < R →
 ∃ φ : ℝ → ℝ, (∀ t, |φ t| ≤ 8 * W * (s.card:ℝ) / R) ∧ (∀ t v, |(t-v)-(φ t-φ v)| ≤ |t-v|) ∧ ∀ i ∈ s, R ≤ (s.filter fun j => |U j - U i| ≤ 2*W).card → ∀ v, |U i - v| ≤ W → φ (U i) - φ v = U i - v)
 (light : ∀ (F L : Finset E) (R : ℕ), L ⊆ F → (∀ i ∈ L.image row, ((L.filter fun e => ∃ f ∈ L, row f = i ∧ col f = col e).image row).card ≤ R) → L.card ^ 4 ≤ (walks F).card * (F.image row).card * R * (F.image col).card ^ 2), 
 ∃ l : ℕ, l ^ 4 ≤ (walks F).card * (F.image row).card * R * (F.image col).card ^ 2 ∧
 |∑ e ∈ F, z e * w e| ≤ 30 * (∑ e ∈ F, err u v e) + 10*W*l + (8*W*((K:ℝ)+1)/R) * (dev F row z + dev F col z)

def compressGoal : Prop := ∀ (s : Finset ℕ) (U : ℕ → ℝ) (W : ℝ) (hw : 0 < W) (R : ℕ) (hr : 0 < R), 
 ∃ φ : ℝ → ℝ, (∀ t, |φ t| ≤ 8 * W * (s.card:ℝ) / R) ∧
 (∀ t v, |(t-v)-(φ t-φ v)| ≤ |t-v|) ∧
 ∀ i ∈ s, R ≤ (s.filter fun j => |U j - U i| ≤ 2*W).card → ∀ v, |U i - v| ≤ W → φ (U i) - φ v = U i - v

def lightGoal : Prop := ∀ (F : Finset E) (L : Finset E) (R : ℕ) (hs : L ⊆ F) (hl : ∀ i ∈ L.image row, ((L.filter fun e => ∃ f ∈ L, row f = i ∧ col f = col e).image row).card ≤ R), 
 L.card ^ 4 ≤ (walks F).card * (F.image row).card * R * (F.image col).card ^ 2


def wdGoal := ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q → (walks (edges A B P Q)).card ≤ Y^11230
def covGoal := ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q →
 (Y:ℝ)^9600 ≤ 10^35 * (logN Y)^4 * |∑ e ∈ edges A B P Q, weight Y e * w e|
def devGoal := ∀ {Y A B P Q : ℕ}, Scale Y A B P Q →
 dev (edges A B P Q) row (weight Y) + dev (edges A B P Q) col (weight Y) ≤ (Y:ℝ)^9500
def sliceGoal := ∀ᶠ Y : ℕ in atTop, ∀ A B P Q, Scale Y A B P Q → ∀ u v : V → ℝ,
 (Y:ℝ)^9600 ≤ 10^38 * (logN Y)^2 * slice A B P Q u v
def allCost (Y : ℕ) (u v : V → ℝ) :=
 ∑ n ∈ (Icc (Y^4800) (32*Y^4800)).filter Even, ∑ e ∈ goal n, mass e * err u v e
def target : Prop := (open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 4 ≤ N ∧ ∀ n : ℕ, N ≤ n → Even n →
let L := 1 + Real.log n
let m := ⌊(n:ℝ)/L^12⌋₊
let J := Finset.Icc 1 n
let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e =>
  let a := e.1.1
  let b := e.1.2
  let p := e.2.1
  let q := e.2.2
  a*p+b*q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p^2 ∧ n < q^2 ∧
  m < a*p ∧ a*p+m < n ∧ n < a^4 ∧ b^3 ≤ n ∧
  (a:ℝ)*Real.exp (L^(3/50:ℝ)) < b
let c := fun a : ℕ => -(∑ d ∈ (Finset.Icc 1 a).filter (fun d => d ∣ a ∧ d^16 ≤ n),
  (ArithmeticFunction.moebius d : ℝ))
let mass := fun e : (ℕ × ℕ) × (ℕ × ℕ) => Real.log e.2.1 * Real.log e.2.2
∃ u v : ℕ → ℝ,
 (∑ e ∈ E, mass e * |c e.1.1 * c e.1.2 - u e.2.1 - v e.2.2|) ≤ ε*n)
end Mx
