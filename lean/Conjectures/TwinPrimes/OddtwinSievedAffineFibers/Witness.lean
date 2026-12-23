import Conjectures.TwinPrimes.OddtwinSievedAffineFibers.Core

section
open scoped Classical Polynomial
open Polynomial Finset OddTwin Filter

noncomputable section
namespace FruitG1Affine.Reduction

variable {F : Type} [Field F] [Fintype F]

def support (F : Type) [Field F] [Fintype F] (n : ℕ) : ℝ :=
  let box := (Finset.range (2*n+1)).biUnion fun i =>
    (Finset.univ : Finset (Fin i → F)).image (enc i)
  let A := box.sup (fun T => (box.filter (fun K => K ∣ T^K.natDegree)).card)
  let B := box.sup (fun Z => (box.filter (fun K => K ∣ Z)).card)
  ((1+A : ℕ) : ℝ) * ((1+B : ℕ) : ℝ)

lemma support_ge_one (F : Type) [Field F] [Fintype F] (n : ℕ) :
    1 ≤ support F n := by
  unfold support
  dsimp only
  apply one_le_mul_of_one_le_of_one_le
  · exact_mod_cast Nat.le_add_right 1 _
  · exact_mod_cast Nat.le_add_right 1 _

def scale (F : Type) [Field F] [Fintype F] := 1 + (sing (1 : F[X]))⁻¹

lemma sing_min (hq : 2 < Fintype.card F) {h : F[X]} (hh : h ≠ 0) :
    0 < sing (1 : F[X]) ∧ sing (1 : F[X]) ≤ sing h := by
  rw [sing_eq, sing_eq]
  exact ⟨singularSeries_pos F hq one_ne_zero, singularSeries_one_le F hq hh⟩

lemma scale_pos (hq : 2 < Fintype.card F) : 0 < scale F := by
  have hp := (sing_min hq (one_ne_zero : (1 : F[X]) ≠ 0)).1
  unfold scale
  positivity

lemma rel_le (hq : 2 < Fintype.card F) {n : ℕ} {s : Fˣ} {h : F[X]} (hh : Good n s h) :
    rel n s h ≤ scale F * ((n:ℝ)+1)^2 := by
  have hc : (count n s h : ℝ) ≤ (Fintype.card F : ℝ)^n := by
    have hcard : count n s h ≤ Fintype.card F ^ n := by
      unfold count
      refine (card_filter_le _ _).trans ?_
      simp
    exact_mod_cast hcard
  obtain ⟨h1, h2⟩ := sing_min hq hh.1
  have hs := lt_of_lt_of_le h1 h2
  have hq0 : (0:ℝ) < (Fintype.card F : ℝ)^n := by positivity
  have ht : (n:ℝ)^2 * (count n s h : ℝ) / ((Fintype.card F:ℝ)^n * sing h) ≤
      (sing (1 : F[X]))⁻¹ * (n:ℝ)^2 := by
    rw [inv_mul_eq_div, div_le_div_iff₀ (mul_pos hq0 hs) h1]
    calc
      _ ≤ (n:ℝ)^2 * ((Fintype.card F:ℝ)^n) * sing h := by gcongr
      _ = _ := by ring
  unfold rel scale
  rw [add_mul, one_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_of_nonneg (by positivity :
    0 ≤ (n:ℝ)^2 * (count n s h : ℝ) / ((Fintype.card F:ℝ)^n * sing h)), add_comm]
  exact add_le_add (one_le_pow₀ (by simp))
    (ht.trans (mul_le_mul_of_nonneg_left (by gcongr; simp) (by positivity)))

def allowance (F : Type) [Field F] [Fintype F] (n : ℕ) (δ : ℝ) :=
  scale F * ((n:ℝ)+1)^2 * (Fintype.card F : ℝ)^(δ*(n:ℝ))

lemma allowance_pos (hq : 2 < Fintype.card F) (n : ℕ) (δ : ℝ) :
    0 < allowance F n δ := by
  have := scale_pos hq
  unfold allowance
  positivity

lemma allowance_le (hq : 2 < Fintype.card F) (n : ℕ) {δ η : ℝ} (h : δ ≤ η) :
    allowance F n δ ≤ allowance F n η * support F n := by
  refine le_trans ?_ (le_mul_of_one_le_right (allowance_pos hq n η).le (support_ge_one F n))
  have hq1 : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast (show 1 ≤ Fintype.card F by omega)
  unfold allowance
  have := scale_pos hq
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1
    (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n))) (by positivity)

set_option maxHeartbeats 1500000 in
theorem extract_product (hq : 2 < Fintype.card F) {n : ℕ} {s : Fˣ} {h : F[X]}
    (hh : Good n s h) {τ δ : ℝ} (hf : ¬ Small τ δ n h) :
    ∃ (N m d : ℕ) (g T : F[X]), Fits τ n N m d g h ∧ IsCoprime (T*1) g ∧
      rel n s h ≤ |allowance F n δ * productReal N m d g h T 1| := by
  unfold Small at hf
  push Not at hf
  obtain ⟨N, m, d, g, hfit, a, ha, hlarge⟩ := hf
  obtain ⟨T, hT, he⟩ := solve_unit ha hfit.2.2.2.2.2
  have he' : g ∣ T*1*a - h := by rw [mul_one, mul_comm]; exact he
  have hu : IsCoprime (T*1) g := by rwa [mul_one]
  refine ⟨N, m, d, g, T, hfit, hu, ?_⟩
  rw [abs_mul, abs_of_pos (allowance_pos hq _ _), abs_productReal, productSum_congr _ _ hu he']
  have hq0 : 0 < (Fintype.card F:ℝ) := by positivity
  have hupp := (lt_div_iff₀ (pow_pos hq0 (N-m))).mpr hlarge
  refine (rel_le hq hh).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hupp.le (allowance_pos hq n δ).le))
  unfold allowance
  rw [mul_assoc, ← Real.rpow_add hq0, neg_mul, add_neg_cancel, Real.rpow_zero, mul_one]

end FruitG1Affine.Reduction
end
end
