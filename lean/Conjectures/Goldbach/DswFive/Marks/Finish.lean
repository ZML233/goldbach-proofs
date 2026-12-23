import Conjectures.Goldbach.DswFive.Marks.Certify
import Conjectures.Goldbach.DswFive.CountTail
import Conjectures.Goldbach.DswResidual.SmallBandElimination
import Conjectures.Goldbach.DswStepEulerRatio
import Conjectures.TwinPrimes.OddtwinAffineCountCoordinates
import Conjectures.TwinPrimes.OddtwinDoubleCuspCell
import Conjectures.TwinPrimes.OddtwinCartierWedgeCell
import Conjectures.TwinPrimes.OddtwinFlatKernelCancellation
import Conjectures.TwinPrimes.OddtwinTriangularKernelIdentity
import Conjectures.TwinPrimes.OddtwinSubcriticalRowCancellation
-- SPDX-License-Identifier: Apache-2.0

/-! ## Transport -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinFiveKernelTransport in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound

open MCellEnv

def mainBand := ((band ×ˢ band).filter fun p : ℕ × ℕ => p.2 ≤ p.1)
def centered (n : ℕ) := Z n (Set.Ico (6/25) (19/40)) (fun t => t-center)

private lemma collected {a b g u v ε : ℝ}
    (eq : b - g = u + v) (h : |a - b| ≤ ε/3)
    (hu : |u| ≤ ε/3) (hv : |v| ≤ ε/3) : |a - g| ≤ ε := by
  rw [abs_le] at h hu hv ⊢
  constructor <;> linarith

theorem transport (F : Type) [Field F] [Fintype F] (hF : (2:F) ≠ 0) (p : ℕ) :
    vanish (F:=F) (fun κ n z h => D κ n z h (centered n) (centered n) -
      ∑ x ∈ mainBand, entry p x.1 x.2 κ n z h) := by
  let c := center
  let k := shift
  let step := s p
  have hc : 0 < c := by norm_num [c,center]
  have hs : ∀ i, 8*(i+1) ≥ 3*7200 → step i = 0 := by
    intro i hi
    exact ite_eq_left hi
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

end LatticeBound
end
end

/-! ## Discarded -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinSpectralDiscardedCells in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound


open MCellEnv
variable {p : ℕ}

theorem outside (F : Type) [Field F] [Fintype F] [CharP F p] (h₂ : (2:F) ≠ 0)
    (hp : p=5 ∨ p=7) (i j : ℕ) (hx : 2400 ≤ j) (hy : j ≤ i) (hz : i < 3420)
    (hmiss : ¬ keepRow p i j) : vanish (F:=F) (entry p i j) := by
  by_cases h : 5*i+2*j > 3*7200
  · exact Conjectures.TwinPrimes.OddtwinDoubleCuspCell F h₂ i j hx hy hz h
      center shift (s p i) (s p j)
  by_cases hu : 7200+(p-2)*j > p*(i+1)
  · exact Conjectures.TwinPrimes.OddtwinCartierWedgeCell p F hp i j hx hy hz hu
      center shift (s p i) (s p j)
  have hl : ¬ i+7200 ≤ 4*(j+1) :=
    fun e => hmiss ⟨e,le_of_not_gt h,le_of_not_gt hu⟩
  exact Conjectures.TwinPrimes.OddtwinMinimalPrimeCell F h₂ i j hx hy hz
    ⟨by omega,by omega⟩ center shift (s p i) (s p j)

theorem omit_outside (F : Type) [Field F] [Fintype F] [CharP F p] (h₂ : (2:F) ≠ 0)
    (hp : p=5 ∨ p=7) :
    vanish (F:=F) (fun κ n z h =>
      (∑ x ∈ mainBand, entry p x.1 x.2 κ n z h) - ∑ x ∈ cells p, entry p x.1 x.2 κ n z h) := by
  let f := fun x : ℕ × ℕ => entry (F:=F) p x.1 x.2
  let kept := fun x : ℕ × ℕ => keepRow p x.1 x.2
  let cut := mainBand.filter fun x => ¬ kept x
  have ht (x : ℕ × ℕ) : x ∈ cut → vanish (f x) := by
    unfold cut
    rw [mainBand,mem_filter,mem_filter,mem_product,band,mem_Ico,mem_Ico]
    intro h
    exact outside F h₂ hp x.1 x.2 h.1.1.2.1 h.1.2 h.1.1.1.2 h.2
  have vu {g : ℝ → ℕ → Fˣ → Polynomial F → ℝ} (hc : vanish g) : Buch.Up g 0 := by
    simpa only [Buch.Up,vanish,zero_add] using hc
  have hv := Buch.up_sum (F:=F) cut f (fun _ => 0)
    (fun x => vu ∘ ht x)
  rw [sum_const_zero] at hv
  have he (κ n) (z : Fˣ) (h : Polynomial F) :
      (∑ x ∈ mainBand, entry p x.1 x.2 κ n z h) - ∑ x ∈ cells p, entry p x.1 x.2 κ n z h =
      ∑ x ∈ cut, f x κ n z h :=
    sub_eq_iff_eq_add'.mpr (sum_filter_add_sum_filter_not mainBand kept
      (fun x => f x κ n z h)).symm
  simp_rw [he]
  simpa only [Buch.Up,vanish,zero_add] using hv

end LatticeBound
end
end

/-! ## Finish -/
section
/- Adapted from Conjectures.TwinPrimes.OddtwinPrimeToHalfBand and Goldbach.DswResidual in goldbach-proofs. -/
open scoped Classical
open Finset TwinCert62
noncomputable section
namespace LatticeBound


/-- Transfer the signed kernel estimate to polynomial pairs. -/
theorem settle {p : ℕ} (hp : p=5 ∨ p=7) {B : ℝ} (ht : tab p ≤ B) : (by
  classical
  exact ∀ (K : Type) [Field K] [Fintype K],
    let q := Fintype.card K
    let S := fun h : Polynomial K => ∏' P : {P : Polynomial K // P.Monic ∧ Irreducible P},
      let x : ℝ := (q : ℝ) ^ P.val.natDegree
      if P.val ∣ h then (1 - 1 / x)⁻¹ else 1 - 1 / (x - 1)^2
    let prime := fun (n : ℕ) (P : Polynomial K) => P.Monic ∧ P.natDegree = n ∧ Irreducible P
    let count := fun (n : ℕ) (a : K) (h : Polynomial K) =>
      Set.ncard {P : Polynomial K | prime n P ∧ prime n (Polynomial.C a * P + h)}
    ringChar K = p → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ a : K, a ≠ 0 → ∀ h : Polynomial K, h ≠ 0 →
      (h - Polynomial.C (1 - a) * Polynomial.X ^ n).natDegree < n →
      |(n : ℝ)^2 * (count n a h : ℝ) / ((q : ℝ)^n * S h) - 1| ≤ B + ε) := by
  intro K _ _ q S prime count hcond
  let _ : CharP K p := ringChar.of_eq hcond
  have hne : (2 : K) ≠ 0 := Ring.two_ne_zero (by omega)
  have hc : 0 < center := by norm_num [center]
  exact DswFiveLocal.core Conjectures.Goldbach.DswStepEulerRatio
    Conjectures.TwinPrimes.OddtwinAffineCountCoordinates K hne center (tab p) B
    (fun κ n z h => ∑ x ∈ mainBand, entry p x.1 x.2 κ n z h)
    (fun κ n z h => ∑ x ∈ cells p, entry p x.1 x.2 κ n z h) hc ht
    (Conjectures.TwinPrimes.OddtwinPrimeToHalfBand K hne center hc)
    (Conjectures.Goldbach.DswResidual.SmallBandElimination K hne center hc)
    (Conjectures.TwinPrimes.OddtwinUpperBandElimination K hne center hc)
    (transport K hne p) (omit_outside K hne hp) (whole K hne p hp)

end LatticeBound
end
end
