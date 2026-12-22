import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A049PrimeTwist

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.PrimeTwist.TestHeight
/-!
# Explicit height at a target edge density

The number of tests is linear in the inverse density. The height
also includes the cells for the simultaneous approximations.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {α : Type*} {Y Q ρ K : ℝ} {A r J : ℕ}

/-- Number of auxiliary frequencies needed at a prescribed density. -/
def testCount (A : ℕ) (ρ : ℝ) := ⌈48 * ((A : ℝ) + 1) * detectionMain / ρ⌉₊ + 1

def testHeight (r A : ℕ) (K ρ : ℝ) :=
  (cellCount r K : ℝ) ^ r * testCount A ρ

def primeThreshold (A : ℕ) (Q : ℝ) :=
  48 * ((A : ℝ) + 1) * detectionError * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3)

theorem testCount_pos (A : ℕ) (ρ : ℝ) : 0 < testCount A ρ := Nat.succ_pos _

theorem testHeight_nonneg (r A : ℕ) (K ρ : ℝ) : 0 ≤ testHeight r A K ρ := by
  unfold testHeight; positivity

theorem strip_cost_lt (hρ : 0 < ρ) (hQ : primeThreshold A Q ≤ ρ) :
    ((A : ℝ) + 1) * 12 * stripCost Q (testCount A ρ) < ρ := by
  have hcount : 48 * ((A : ℝ) + 1) * detectionMain / ρ < (testCount A ρ : ℝ) := by
    rw [testCount, Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hj : (0 : ℝ) < testCount A ρ := by exact_mod_cast testCount_pos A ρ
  rw [div_lt_iff₀ hρ] at hcount
  have hmain : ((A : ℝ) + 1) * 12 * (detectionMain * 2 / (testCount A ρ : ℝ)) < ρ / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hj]
    linarith
  rw [stripCost, mul_add]
  unfold primeThreshold at hQ
  linarith

theorem testHeight_le (r A : ℕ) (hρ : 0 < ρ) (hK : 1 ≤ K) :
    testHeight r A K ρ ≤
      (32 * ((r : ℝ) + 1) * K + 1) ^ r * (48 * ((A : ℝ) + 1) * detectionMain / ρ + 2) := by
  have hK₀ : 0 < K := by linarith
  have hc : (cellCount r K : ℝ) ≤ 32 * ((r : ℝ) + 1) * K + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hh := detectionMain_pos
  have ht : (testCount A ρ : ℝ) ≤ 48 * ((A : ℝ) + 1) * detectionMain / ρ + 2 := by
    rw [testCount, Nat.cast_add, Nat.cast_one]
    linarith [Nat.ceil_lt_add_one
      (show 0 ≤ 48 * ((A : ℝ) + 1) * detectionMain / ρ by positivity)]
  unfold testHeight
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _) ht (Nat.cast_nonneg _) (by positivity)

end ArrayChowla.PrimeTwist.Spectrum
end

-- Chowla.PrimeTwist.PowerControl
/-!
# Uniform polynomial bounds for real-valued costs

For a common base T at least two, polynomial costs are stable under
addition, multiplication, maxima, powers and rounding up.
-/

noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt Classical

namespace ArrayChowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

variable {β : Type*} {T f g : β → ℝ}

/-- A nonnegative quantity bounded by a fixed power of the scale. -/
def PowerControl (T f : β → ℝ) : Prop :=
  ∃ n : ℕ, ∀ x, 2 ≤ T x → 0 ≤ f x ∧ f x ≤ T x ^ n

namespace PowerControl

theorem const (T : β → ℝ) {a : ℝ} (ha : 0 ≤ a) : PowerControl T (fun _ => a) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt a (by norm_num : (1:ℝ) < 2)
  exact ⟨n, fun x hx => ⟨ha, hn.le.trans (pow_le_pow_left₀ (by norm_num) hx _)⟩⟩

theorem input (T : β → ℝ) : PowerControl T T :=
  ⟨1, fun x hx => ⟨by linarith, (pow_one _).symm.le⟩⟩

theorem nonneg (hf : PowerControl T f) {x} (hx : 2 ≤ T x) : 0 ≤ f x := by
  obtain ⟨n,hn⟩ := hf
  exact (hn x hx).1

theorem down (hf : PowerControl T f) (hg : ∀ x, 2 ≤ T x → 0 ≤ g x ∧ g x ≤ f x) :
    PowerControl T g := by
  obtain ⟨n,hn⟩ := hf
  exact ⟨n, fun x hx => ⟨(hg x hx).1, (hg x hx).2.trans (hn x hx).2⟩⟩

theorem add (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => f x + g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨max n m + 1, fun x hx => ?_⟩
  have ht : 1 ≤ T x := by linarith
  obtain ⟨h₁, h₂⟩ := hn x hx
  obtain ⟨h₃, h₄⟩ := hm x hx
  refine ⟨add_nonneg h₁ h₃, ?_⟩
  rw [pow_succ']
  calc
    _ ≤ T x ^ max n m + T x ^ max n m := add_le_add
      (h₂.trans (pow_le_pow_right₀ ht (le_max_left _ _)))
      (h₄.trans (pow_le_pow_right₀ ht (le_max_right _ _)))
    _ ≤ _ := by
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_right hx (pow_nonneg (zero_le_one.trans ht) _)

theorem mul (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => f x * g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m, fun x hx => ?_⟩
  obtain ⟨h₁, h₂⟩ := hn x hx
  obtain ⟨h₃, h₄⟩ := hm x hx
  rw [pow_add]
  exact ⟨mul_nonneg h₁ h₃, mul_le_mul h₂ h₄ h₃ (h₁.trans h₂)⟩

theorem pow (hf : PowerControl T f) (k : ℕ) :
    PowerControl T (fun x => f x ^ k) := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨n*k, fun x hx => ?_⟩
  obtain ⟨h₁,h₂⟩ := hn x hx
  rw [pow_mul]
  exact ⟨pow_nonneg h₁ _, pow_le_pow_left₀ h₁ h₂ _⟩

theorem sup (hf : PowerControl T f) (hg : PowerControl T g) :
    PowerControl T (fun x => max (f x) (g x)) := by
  refine (hf.add hg).down fun x hx => ?_
  have hf' := hf.nonneg hx
  have hg' := hg.nonneg hx
  exact ⟨hf'.trans (le_max_left _ _),
    max_le (le_add_of_nonneg_right hg') (le_add_of_nonneg_left hf')⟩

theorem ceil (hf : PowerControl T f) : PowerControl T (fun x => (⌈f x⌉₊ : ℝ)) :=
  (hf.add (const T zero_le_one)).down fun _ hx =>
    ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one (hf.nonneg hx)).le⟩

theorem cell (hf : PowerControl T f) (r : ℕ) :
    PowerControl T (fun x => (cellCount r (f x) : ℝ)) :=
  ((const T (by positivity : 0 ≤ 32 * ((r:ℝ)+1))).mul hf).ceil

theorem tests (hf : PowerControl T f) (hg : PowerControl T (fun x => (g x)⁻¹)) (r A : ℕ) :
    PowerControl T (fun x => testHeight r A (f x) (g x)) := by
  have hd := detectionMain_pos
  have h := const T (by positivity : 0 ≤ 48 * ((A:ℝ)+1) * detectionMain)
  simpa only [testHeight, testCount, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using
    ((hf.cell r).pow r).mul (((h.mul hg).ceil).add (const T zero_le_one))

end PowerControl

end ArrayChowla.PrimeTwist.Spectrum
end
