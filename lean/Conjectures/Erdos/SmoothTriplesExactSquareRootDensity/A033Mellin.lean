import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A001PrimeTwist
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A018MarkedArithmetic

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Mellin.Intervals
/-! # Disjoint intervals as one test with few boundary points -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {X Q : ℝ}

def block (X C : ℝ) : Finset ℕ := Icc ⌈X/4⌉₊ ⌊C*X⌋₊

theorem mem_block {n : ℕ} {C : ℝ} (h : 0 ≤ C*X) :
    n ∈ block X C ↔ X/4 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*X := by
  rw [block, mem_Icc, Nat.ceil_le, Nat.le_floor_iff h]

theorem block_pos {n : ℕ} {C : ℝ} (hX : 0 < X) (hn : n ∈ block X C) :
    0 < n := by
  have h : X/4 ≤ (n:ℝ) := Nat.ceil_le.mp (mem_Icc.mp hn).1
  exact_mod_cast (show (0:ℝ) < n by linarith)

theorem block_size (hX : 0 < X) (C : ℝ) (hC : 0 ≤ C) :
    ((block X C).card:ℝ) ≤ C*X := by
  have h : 0 < ⌈X/4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have he : (block X C).card ≤ ⌊C*X⌋₊ := by
    rw [block, Nat.card_Icc]; omega
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))

theorem Windows.subset (h : Windows A B X) (hX : 0 < X) {i} (hi : i ∈ A) :
    B i ⊆ block X 8 := by
  intro n hn
  obtain ⟨hl, hu⟩ := h.bounds i hi n hn
  exact (mem_block (by positivity)).mpr ⟨by linarith, by linarith⟩

/-- A single signed sum representing all the absolute interval sums. -/
def test (A : Finset ι) (B : ι → Finset ℕ) (c : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ A, if n ∈ B i then c i else 0

theorem Windows.norm_test (h : Windows A B X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (n : ℕ) : ‖test A B c n‖ ≤ 1 := by
  classical
  unfold test
  by_cases hn : ∃ i ∈ A, n ∈ B i
  · obtain ⟨i, hi, hn⟩ := hn
    rw [sum_eq_single_of_mem i hi, ite_eq_left hn]
    · exact hc i
    intro j hj hne
    exact ite_eq_right fun hjn => disjoint_left.mp (h.disjoint j hj i hi hne) hjn hn
  rw [sum_eq_zero (fun i hi => ite_eq_right (show n ∉ B i from fun h' => hn ⟨i,hi,h'⟩))]
  simp

theorem Windows.choose_test (h : Windows A B X) (hX : 0 < X) (a : ℕ → ℂ) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ‖∑ n ∈ block X 8, a n * test A B c n‖ = ∑ i ∈ A, ‖∑ n ∈ B i, a n‖ := by
  let z := fun i => ∑ n ∈ B i, a n
  let c := fun i => conj (z i) / (‖z i‖:ℂ)
  refine ⟨c, fun i => ?_, ?_⟩
  · by_cases hz : z i = 0
    · simp [c,hz]
    simp [c, div_self (norm_ne_zero_iff.mpr hz)]
  have hc (i : ι) : z i * c i = (‖z i‖:ℂ) := by
    by_cases hz : z i = 0
    · simp [hz]
    dsimp only [c]
    rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]
  have he (i : ι) (hi : i ∈ A) :
      (∑ n ∈ block X 8, a n * (if n ∈ B i then c i else 0)) = (‖z i‖:ℂ) := by
    simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
    rw [show (block X 8).filter (fun n => n ∈ B i) = B i by
      ext n; simpa using and_iff_right_of_imp (show n ∈ B i → n ∈ block X 8 from
        fun hn => h.subset hX hi hn)]
    exact hc i
  simp only [test, mul_sum]
  rw [sum_comm, sum_congr rfl he, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

def edge (F : Finset ℕ) (d : ℕ) : Finset ℕ :=
  if h : F.Nonempty then
    Icc (F.min' h - d) (F.min' h + d) ∪ Icc (F.max' h - d) (F.max' h + d)
  else ∅

theorem card_edge (F : Finset ℕ) (d : ℕ) : (edge F d).card ≤ 4*d + 2 := by
  rw [edge]; split
  · refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  simp

theorem edge_stable {F : Finset ℕ} {d n y : ℕ} (h : (F:Set ℕ).OrdConnected)
    (hn : n ∉ edge F d) (hny : n ≤ y+d) (hyn : y ≤ n+d) :
    n ∈ F ↔ y ∈ F := by
  by_cases hf : F.Nonempty
  · rw [edge, dite_eq_left hf] at hn
    have H (k : ℕ) : k ∈ F ↔ F.min' hf ≤ k ∧ k ≤ F.max' hf :=
      ⟨fun hk => ⟨min'_le _ _ hk, le_max' _ _ hk⟩,
       fun hk => h.out (min'_mem _ _) (max'_mem _ _) hk⟩
    rw [H n, H y]
    simp only [mem_union, mem_Icc] at hn
    omega
  simp [Finset.not_nonempty_iff_eq_empty.mp hf]

def edges (A : Finset ι) (B : ι → Finset ℕ) (Q : ℝ) : Finset ℕ :=
  A.biUnion (fun i => edge (B i) ⌊16*Q^2⌋₊)

theorem edges_size (hQ : 1 ≤ Q) (hs : A.card * Q^5 ≤ X) :
    ((edges A B Q).card:ℝ) ≤ 66 * X / Q^3 := by
  have hq : 0 < Q := by linarith
  have hc : (edges A B Q).card ≤ A.card * (4*⌊16*Q^2⌋₊ + 2) :=
    card_biUnion_le_card_mul _ _ _ (fun i _ => card_edge _ _)
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  have hd : 4 * (⌊16*Q^2⌋₊:ℝ) + 2 ≤ 66*Q^2 := by
    nlinarith [Nat.floor_le (show 0 ≤ 16*Q^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg A.card)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem Windows.stable (h : Windows A B X) (c : ι → ℂ) {n y : ℕ}
    (hn : n ∉ edges A B Q) (hny : |(n:ℝ) - y| ≤ 16*Q^2) :
    test A B c n = test A B c y := by
  have h1 : n ≤ y + ⌊16*Q^2⌋₊ := by
    rw [← Nat.sub_le_iff_le_add']
    by_cases hl : y ≤ n
    · apply Nat.le_floor
      rw [Nat.cast_sub hl]; exact (le_abs_self _).trans hny
    omega
  have h2 : y ≤ n + ⌊16*Q^2⌋₊ := by
    rw [← Nat.sub_le_iff_le_add']
    by_cases hl : n ≤ y
    · apply Nat.le_floor
      rw [Nat.cast_sub hl, ← neg_sub]; exact (neg_le_abs _).trans hny
    omega
  refine sum_congr rfl fun i hi => ?_
  have he : n ∉ edge (B i) ⌊16*Q^2⌋₊ := fun he => hn (mem_biUnion.mpr ⟨i,hi,he⟩)
  simp only [edge_stable (h.convex i hi) he h1 h2]

end ArrayChowla.Mellin
end

-- Chowla.Mellin.Energy
/-! # Weighted Mellin mean squares on the finite grid -/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace ArrayChowla.Mellin

open Complex (norm_conj)

theorem shifted_grid_tail (m : ℕ) (τ : ℝ) :
    ∑ z ∈ grid m, tailWeight (τ + time z) ≤ 131072 * (m : ℝ) := by
  rw [grid, sum_product]
  calc
    _ ≤ ∑ _k ∈ range m, (131072 : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ ≤ ∑ l ∈ range m, 16384 * tailWeight ((128*τ + k) - l) := by
          refine sum_le_sum fun l _ => ?_
          have he : τ + time (k,l) = ((128*τ + k) - l) / 128 := by rw [time]; ring
          rw [he]
          unfold tailWeight
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), ← mul_div_assoc, mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg (128*τ + k - l)]
        _ ≤ 131072 := by
          rw [← mul_sum]
          linarith [(range_localBound m).sum_tail (128*τ + k)]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem nat_localBound (S : Finset ℕ) : LocalBound S (fun n => (n:ℝ)) 2 := by
  intro a
  let m := S.sup id + 1
  have hs : S ⊆ range m :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans
    (range_localBound m a)

theorem weighted_energy (S : Finset ℕ) (w : ℕ → ℂ) {Y : ℝ} {m : ℕ}
    (hY : 0 < Y) (hm : Y ≤ (m:ℝ))
    (hS : ∀ n ∈ S, Y/10 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 10*Y) :
    ∑ z ∈ grid m, ‖series S w (fun i => Real.log i) (time z)‖^2 ≤
      10^9 * (m:ℝ)^2 * ∑ n ∈ S, ‖w n‖^2 := by
  let c := (5121 * (m:ℝ))^2
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let F := fun i j : ℕ => ‖w i‖^2 * (c * tailWeight ((i:ℝ)-j))
  have hF : (∑ i ∈ S, ∑ j ∈ S, F i j) ≤ 10^9 * (m:ℝ)^2 * ∑ n ∈ S, ‖w n‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only [F]
    rw [← mul_sum, ← mul_sum, mul_comm _ (‖w i‖^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left ((nat_localBound S).sum_tail (i:ℝ)) hc).trans ?_
    dsimp only [c]
    nlinarith [sq_nonneg (m:ℝ)]
  let f := fun i : ℕ => Real.log i
  have heq : (∑ z ∈ grid m, ‖series S w f (time z)‖ ^ 2) =
      ‖∑ z ∈ grid m, series S w f (time z) * conj (series S w f (time z))‖ := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq, grid_series]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i)/2 := by
      refine norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul, norm_mul, norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (fejer_nonneg _ _)]
      refine (mul_le_mul_of_nonneg_left (kernel_decay_on_scale hY hm (hS i hi) (hS j hj))
        (by positivity : (0:ℝ) ≤ ‖w i‖ * ‖w j‖)).trans ?_
      have htail : tailWeight ((j:ℝ)-i) = tailWeight ((i:ℝ)-j) := by
        rw [tailWeight, tailWeight, abs_sub_comm]
      dsimp only [F]
      rw [htail]
      have hw : ‖w i‖ * ‖w j‖ ≤ (‖w i‖^2 + ‖w j‖^2) / 2 := by
        nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
      refine (mul_le_mul_of_nonneg_right hw (mul_nonneg hc (tailWeight_nonneg _))).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i j => F j i)]
      linarith only [hF]

end ArrayChowla.Mellin
end

-- Chowla.Mellin.GridEstimate
/-! # A grid estimate for arbitrary bounded prime coefficients

Only the unweighted pair kernel needs prime cancellation. Its inverse
linear tail is squared before summation on the grid.
-/

noncomputable section
open Finset ArrayChowla.PrimeTwist.Spectrum
namespace ArrayChowla.Mellin

variable {m : ℕ} {Y U Q : ℝ}

theorem row_bound (hQ : 0 < Q) (hU : 1 ≤ U) (hY : 0 < Y)
    (b a : ℕ × ℕ → ℝ) (τ : ℝ)
    (ha : ∀ z ∈ grid m, 0 ≤ a z)
    (hp : ∀ z ∈ grid m, a z ≤ 10^7 * Q * (1/(1+|τ + time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, (b z)^2 ≤ (8*Y/U^4)^2)
    (he : ∑ z ∈ grid m, (b z)^2 ≤ 10^10 * (m:ℝ) * Y^2 * U^2) :
    ∑ z ∈ grid m, (b z)^2 * (a z)^2 ≤ 10^25 * Q^2 * (m:ℝ) * Y^2 / U^6 := by
  have hu := zero_lt_one.trans_le hU
  calc
    _ ≤ ∑ z ∈ grid m, (10^7 * Q)^2 * 2 *
        ((8*Y/U^4)^2 * tailWeight (τ + time z) + (b z)^2 / U^8) := by
      refine sum_le_sum fun z hz => ?_
      have hh := pow_le_pow_left₀ (ha _ hz) (hp _ hz) 2
      refine (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans ?_
      let A := 1/(1+|τ + time z|)
      have hz' : A^2 = tailWeight (τ + time z) := by
        simp only [A, tailWeight, div_pow, one_pow]
      rw [mul_pow, ← hz']
      have hg : (A + 1/U^4)^2 ≤ 2*(A^2 + (1/U^4)^2) := by
        nlinarith [sq_nonneg (A - 1/U^4)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (sq_nonneg _))
        (sq_nonneg _)).trans ?_
      rw [show ((1:ℝ) / U^4)^2 = 1/U^8 by ring]
      have h₁ := mul_le_mul_of_nonneg_right (hl _ hz) (sq_nonneg A)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_left h₁
        ((b z)^2 / U^8)) (by positivity : 0 ≤ (10^7*Q)^2 * 2))
      exact le_of_eq (by ring)
    _ ≤ (10^7*Q)^2 * 2 * ((8*Y/U^4)^2 * (131072*m) +
          (10^10 * (m:ℝ) * Y^2 * U^2) / U^8) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← sum_div]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (shifted_grid_tail m τ) (sq_nonneg _))
        (div_le_div_of_nonneg_right he (by positivity))) (by positivity)
    _ ≤ _ := by
      field_simp
      have h := mul_le_mul_of_nonneg_left (one_le_pow₀ hU (n:=2))
        (Nat.cast_nonneg (α := ℝ) m)
      linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Arbitrary prime phases are allowed in the first factor. -/
theorem grid_estimate {β : Type*} {T : Finset β} {r : ℝ}
    (hQ : 0 < Q) (hU : 1 ≤ U) (hY : 0 < Y) (hm : (m:ℝ) ≤ 2*Y)
    (hr : 0 ≤ r) (hcard : r * T.card ≤ 2*Q)
    (f : β → ℂ) (e : ℕ × ℕ → β → ℂ) (b : ℕ × ℕ → ℝ)
    (hf : ∀ p ∈ T, ‖f p‖ ≤ 1)
    (hp : ∀ i ∈ grid m, ∀ z ∈ grid m, r * ‖waveKernel T e i z‖ ≤
      10^7 * Q * (1/(1+|-time i + time z|) + 1/U^4))
    (hl : ∀ z ∈ grid m, (b z)^2 ≤ (8*Y/U^4)^2)
    (he : ∑ z ∈ grid m, (b z)^2 ≤ 10^9 * (m:ℝ)^2 * (Y*U^2)) :
    ∑ i ∈ grid m, (r * ‖∑ p ∈ T, f p * e i p‖ * b i)^2 ≤
      m * (10^16 * (Q*Y)/U)^2 := by
  have hu := zero_lt_one.trans_le hU
  have he' : ∑ z ∈ grid m, (b z)^2 ≤ 10^10 * (m:ℝ) * Y^2 * U^2 := by
    refine he.trans ?_
    have h := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ m * (Y*U^2))
    linarith [show (0:ℝ) ≤ m*Y^2*U^2 by positivity]
  have hsum : (∑ i ∈ grid m, (b i)^2 *
        ∑ z ∈ grid m, (b z)^2 * (r * ‖waveKernel T e i z‖)^2) ≤
      (10^10 * (m:ℝ) * Y^2 * U^2) * (10^25 * Q^2 * (m:ℝ) * Y^2 / U^6) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he' (by positivity))
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (row_bound hQ hU hY b (fun z => r * ‖waveKernel T e i z‖) (-time i)
        (fun _ _ => by positivity) (hp i hi) hl he') (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  refine (scaled_gram (grid m) T e f hf b r).trans ?_
  refine (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hcard 2)
    (by positivity)).trans ?_
  field_simp
  nlinarith [sq_nonneg (m:ℝ)]

end ArrayChowla.Mellin
end
