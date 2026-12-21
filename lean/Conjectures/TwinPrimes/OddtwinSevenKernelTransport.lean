import Mathlib
import Conjectures.TwinPrimes.OddtwinTriangularKernelIdentity
import Conjectures.TwinPrimes.OddtwinLowerBandCompression
import Conjectures.TwinPrimes.OddtwinFlatKernelCancellation
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation

namespace Transferseven
private lemma collected {a b g u v ε : ℝ}
    (eq : b - g = u + v) (h : |a - b| ≤ ε/3)
    (hu : |u| ≤ ε/3) (hv : |v| ≤ ε/3) : |a - g| ≤ ε := by
  rw [abs_le] at h hu hv ⊢
  constructor <;> linarith

end Transferseven

open Transferseven

theorem Conjectures.TwinPrimes.OddtwinSevenKernelTransport : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] [CharP F 7],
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
    let grid := ((Finset.Ico 2400 3420) ×ˢ (Finset.Ico 2400 3420)).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
    let c : ℝ := 3781749/10000000
    let k : ℝ := c^2-1426217/10000000
    let step := fun i : ℕ =>
      if 8*(i+1) ≥ 3*7200 then (0:ℝ) else
      let t : ℝ := (i + 1/2 : ℝ)/7200
      let top := min (min (4*t-1) ((3-2*t)/5)) (max ((9-14*t)/8) ((3-t)/6))
      let m := max (365/1000) ((top+t+(1-2*t)/7)/2)
      (⌊(10:ℝ)^7 * ((t-c)*(m-c)-k)/(m-1/3)⌋ : ℝ) / 10^7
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
    let I : Set ℝ := Set.Ico (6/25) (19/40)
    vanish (fun κ n s h => D κ n s h (Zc n c I) (Zc n c I) - S grid κ n s h)) := by
  classical
  intro F _ _ _ q sing enc good labels wt Z Zc y typ emp vanish model dir D grid c k step box S I
  have hF : (2 : F) ≠ 0 := by
    intro h
    have : 7 ∣ (2:ℕ) := (CharP.cast_eq_zero_iff F 7 2).mp (by simpa only [Nat.cast_ofNat] using h)
    exact (by decide : ¬ 7 ∣ (2:ℕ)) this
  have hc : 0 < c := by norm_num [c]
  have hs : ∀ i, 8*(i+1) ≥ 3*7200 → step i = 0 := by
    intro i hi
    exact if_pos hi
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨a,ha,fa⟩ := Conjectures.TwinPrimes.OddtwinLowerBandCompression F hF c hc _ hδ
  obtain ⟨b,hb,fb⟩ := Conjectures.TwinPrimes.OddtwinFlatKernelCancellation F hF k _ hδ
  obtain ⟨d,hd,fd⟩ := Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation F hF step hs _ hδ
  refine ⟨min a (min b d), lt_min ha (lt_min hb hd), ?_⟩
  intro κ hk h
  obtain ⟨h₁,h₂,h₃⟩ := (show κ ≤ a ∧ κ ≤ b ∧ κ ≤ d by simpa only [le_min_iff] using h)
  filter_upwards [fa κ hk h₁, fb κ hk h₂, fd κ hk h₃] with n f g r s t ht
  exact collected (Conjectures.TwinPrimes.OddtwinTriangularKernelIdentity F c k step κ n s t)
    (f s t ht) (g s t ht) (r s t ht)
