import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A004Basic
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A006Entropy
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A007Gram
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A008Direct

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.LinearForms.Comparison
/-! # Two estimates for the sampled progression

The first estimate controls a change in the distinguished weight on p,
with the p and v windows normalized explicitly. The second controls a
field character of p by the norm of the starting function on v. A separate
estimate includes the case with no other shift.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace ArrayChowla.LinearForms

section Normalization

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Take the cutoff out of an expectation and retain its exact density. -/
theorem expect_restrict_mul (Q : Finset X) (f g : X → ℂ) :
    (𝔼 x, restrictTo Q f x * g x) =
      (Q.card : ℂ) / Fintype.card X * 𝔼 x ∈ Q, f x * g x := by
  have he (x : X) : restrictTo Q f x * g x = restrictTo Q (fun y => f y * g y) x := by
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  simp_rw [he]
  rw [expect_restrictTo, ← Finset.card_mul_expect, div_mul_eq_mul_div]

/-- Exact translation from two zero extensions to the normalized averages
    on their respective windows. Also holds when either window is empty. -/
theorem norm_restrict_two (S T : Finset X) (f b : X → ℂ) (F : X → X → ℂ) :
    ‖𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)‖ =
      (S.card : ℝ) / Fintype.card X * ((T.card : ℝ) / Fintype.card X) *
        ‖𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)‖ := by
  have he : (𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)) =
      (S.card : ℂ) / Fintype.card X * ((T.card : ℂ) / Fintype.card X) *
        (𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)) := by
    simp_rw [← Finset.mul_expect]
    rw [expect_restrict_mul, mul_assoc]
    congr 1
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro p _
    rw [expect_restrict_mul, mul_left_comm]
  rw [he, norm_mul, norm_mul, norm_div, norm_div]
  simp only [Complex.norm_natCast]

end Normalization

section One

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The case of just the starting word, with any admissible linear twist. -/
theorem start_only_bound {s : ℕ} (hs : 2 ≤ s) {T : Finset G} {θ : G → ℂ}
    (hθ : IsFreimanPhase T θ) (f : G → ℂ) :
    (T.card : ℝ) / Fintype.card G * ‖𝔼 v ∈ T, θ v * f v‖ ≤
      restrictedGowersNorm s T f := by
  have h := norm_expect_le_gowersNorm (s - 1) (restrictTo T (fun v => θ v * f v))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s), expect_restrictTo, ← Finset.card_mul_expect,
    norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← div_mul_eq_mul_div] at h
  exact h.trans ((gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f))

end One

section Prime

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- Prime-weight comparison. There are k + 1 shifted functions, including b
    at the starting coordinate. The prime weight f may be unbounded. -/
theorem prime_window_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    {S : Finset R} (T : Finset R) {χ : R → ℂ} (hχ : IsFreimanPhase S χ)
    (f b : R → ℂ) (g : Fin k → R → ℂ)
    (hb : ∀ x ∈ T, ‖b x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (S.card : ℝ) / Fintype.card R * ((T.card : ℝ) / Fintype.card R) *
      ‖𝔼 p ∈ S, 𝔼 v ∈ T, (χ p * f p) * (b v * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm (k + 1) S f := by
  let H : Fin (k + 1) → R := Fin.cons 0 h
  let B : Fin (k + 1) → R → ℂ := Fin.cons (restrictTo T b) g
  have hB (i : Fin (k + 1)) (x : R) : ‖B i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero =>
      change ‖restrictTo T b x‖ ≤ 1
      by_cases hx : x ∈ T
      · simpa only [restrictTo, ite_eq_left hx] using hb x hx
      · simp [restrictTo, hx]
    | succ i => exact hg i x
  have hprod (p v : R) : (∏ i, B i (v + H i * p)) =
      restrictTo T b v * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [B, H, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
  have hmain := progression_bound (Nat.succ_pos k) H
    (restrictTo S (fun p => χ p * f p)) B hB
  simp only [hprod] at hmain
  rw [norm_restrict_two S T _ _ (fun p v => ∏ i, g i (v + h i * p))] at hmain
  exact hmain.trans ((gowersNorm_le_restricted (Nat.succ_pos k) _ _).trans_eq
    (restrictedGowersNorm_mul_phase (by omega : 2 ≤ k + 1) hχ f))

end Prime

section Start

variable {K : Type*} [Field K] [Fintype K]

/-- Absorb the field character of p into the starting coordinate v and a
    single shifted coordinate v + hⱼ p. The distinguished starting function
    need not itself be bounded. -/
theorem character_start_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    (b : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, χ p * (b v * ∏ i, g i (v + h i * p))‖ ≤ gowersNorm s b := by
  let j : Fin k := ⟨0, hk⟩
  let C : K → ℂ := fun v => χ (-v / h j)
  let G : Fin k → K → ℂ := fun i x =>
    (if i = j then χ (x / h j) else 1) * g i x
  have hC (x y : K) : C (x + y) = C x * C y := by
    unfold C
    rw [neg_add, add_div, hχ]
  have hG (i : Fin k) (x : K) : ‖G i x‖ ≤ 1 := by
    unfold G
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hg i x)
    split <;> simp [hu]
  have hprod (p v : K) : (∏ i, G i (v + h i * p)) =
      χ ((v + h j * p) / h j) * ∏ i, g i (v + h i * p) := by
    unfold G
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  have hfactor (p v : K) : C v * χ ((v + h j * p) / h j) = χ p := by
    unfold C
    rw [← hχ, ← add_div, neg_add_cancel_left, mul_comm, mul_div_cancel_right₀ _ (hn j)]
  have hpoint (p v : K) : C v * b v * (∏ i, G i (v + h i * p)) =
      χ p * (b v * ∏ i, g i (v + h i * p)) := by
    rw [hprod, ← hfactor p v]
    ring
  have H := (progression_start_bound hk 0 h (fun i => (hn i).symm)
    (fun v => C v * b v) G hG).trans (gowersNorm_mono hk hks _)
  simp only [zero_mul, add_zero, hpoint] at H
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact H.trans_eq (gowersNorm_mul_character n C b hC (fun _ => hu _))

variable [DecidableEq K]

/-- Normalized starting-window estimate including a Freiman twist of the
    starting word and an arbitrary field character of p. -/
theorem character_window_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    {T : Finset K} {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (T.card : ℝ) / Fintype.card K *
      ‖𝔼 p, 𝔼 v ∈ T, χ p * ((θ v * f v) * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm s T f := by
  have he := norm_restrict_two Finset.univ T χ (fun v => θ v * f v)
    (fun p v => ∏ i, g i (v + h i * p))
  have hc : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hχ' : restrictTo Finset.univ χ = χ := by
    funext x
    simp [restrictTo]
  rw [hχ', Finset.card_univ, div_self hc, one_mul] at he
  rw [← he]
  refine (character_start_bound hk hs hks h hn χ hχ hu _ g hg).trans ?_
  exact (gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f)

end Start

end ArrayChowla.LinearForms
end

-- Chowla.LinearForms.Approximation
/-! # A finite comparison with two Fourier approximations

The model for the prime weight and both finite Fourier sums are parameters.
The first approximation is uniform on the prime window, with arbitrary
real frequencies allowed there. The second uses field characters with a
mean absolute error over the field. All normalization factors are explicit.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace ArrayChowla.LinearForms

/-- Sum a finite set of test estimates, charging the mean absolute error
    of the approximation against a bounded observable. -/
theorem finite_test_bound {X I : Type*} [Fintype I] (Q : Finset X)
    (z : X → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (w : X → ℂ) (a : I → ℂ) (E : I → X → ℂ)
    {t B : ℝ} (ht : 0 ≤ t) (hE : ∀ i, t * ‖𝔼 x ∈ Q, E i x * z x‖ ≤ B)
    (err : X → ℝ) (he : ∀ x ∈ Q, ‖w x - ∑ i, a i * E i x‖ ≤ err x) :
    t * ‖𝔼 x ∈ Q, w x * z x‖ ≤ (∑ i, ‖a i‖) * B + t * 𝔼 x ∈ Q, err x := by
  let v := fun x => ∑ i, a i * E i x
  have hlin : (𝔼 x ∈ Q, v x * z x) = ∑ i, a i * (𝔼 x ∈ Q, E i x * z x) := by
    simp only [v, Finset.sum_mul, mul_assoc, Finset.expect_sum_comm, Finset.mul_expect]
  have hmain : t * ‖𝔼 x ∈ Q, v x * z x‖ ≤ (∑ i, ‖a i‖) * B := by
    rw [hlin, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)
  have herr : ‖𝔼 x ∈ Q, (w x - v x) * z x‖ ≤ 𝔼 x ∈ Q, err x := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz x)).trans (he x hx)
  have hsplit : (𝔼 x ∈ Q, w x * z x) =
      (𝔼 x ∈ Q, v x * z x) + (𝔼 x ∈ Q, (w x - v x) * z x) := by
    simp_rw [sub_mul, Finset.expect_sub_distrib, add_sub_cancel]
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans ?_
  rw [mul_add]
  exact add_le_add hmain (mul_le_mul_of_nonneg_left herr ht)

section Sample

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The starting word and its shifted copies, averaged on T. -/
noncomputable def sample {k : ℕ} (h : Fin k → K) (T : Finset K)
    (θ f : K → ℂ) (g : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v ∈ T, (θ v * f v) * ∏ i, g i (v + h i * p)

omit [Fintype K] [DecidableEq K] in
theorem norm_sample_le {k : ℕ} (h : Fin k → K) {T : Finset K} {θ : K → ℂ}
    (hθ : IsFreimanPhase T θ) (f : K → ℂ) (g : Fin k → K → ℂ)
    (hf : ∀ x ∈ T, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) (p : K) :
    ‖sample h T θ f g p‖ ≤ 1 := by
  by_cases hT : T.Nonempty
  · apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le hT
    intro v hv
    rw [norm_mul, norm_mul, hθ.unit v hv, one_mul, norm_prod]
    apply (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hf v hv)).trans
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hg i _)
  · simp [sample, Finset.not_nonempty_iff_eq_empty.mp hT]

/-- Compare a weight W to a model M on S in the sampled progression.
    The coefficients a approximate the outer factor A on S. The
    coefficients b approximate the entire zero-extended model A M.
    The difference W − M may take arbitrarily large values. -/
theorem sampled_comparison {I J : Type*} [Fintype I] [Fintype J]
    {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0) (S T : Finset K)
    {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hf : ∀ x ∈ T, ‖f x‖ ≤ 1)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (W M A : K → ℂ)
    (a : I → ℂ) (χ : I → K → ℂ) (hχ : ∀ i, IsFreimanPhase S (χ i))
    (b : J → ℂ) (ψ : J → K → ℂ) (hψ : ∀ j x y, ψ j (x + y) = ψ j x * ψ j y)
    (hu : ∀ j x, ‖ψ j x‖ = 1)
    {ε : ℝ} (hA : ∀ p ∈ S, ‖A p - ∑ i, a i * χ i p‖ ≤ ε) :
    (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
      ‖𝔼 p ∈ S, A p * W p * sample h T θ f g p‖ ≤
      ((∑ i, ‖a i‖) * restrictedGowersNorm (k + 1) S (fun p => W p - M p) +
        (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
          (ε * 𝔼 p ∈ S, ‖W p - M p‖)) +
      ((∑ j, ‖b j‖) * restrictedGowersNorm s T f +
        (T.card : ℝ) / Fintype.card K *
          𝔼 p, ‖restrictTo S (fun x => A x * M x) p - ∑ j, b j * ψ j p‖) := by
  let z := sample h T θ f g
  have hz : ∀ p, ‖z p‖ ≤ 1 := norm_sample_le h hθ f g hf hg
  let d := (S.card : ℝ) / Fintype.card K
  let e := (T.card : ℝ) / Fintype.card K
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have he : 0 ≤ e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let D := fun p => W p - M p
  let R := fun p => A p * M p
  have h₁ (i : I) : d * e * ‖𝔼 p ∈ S, χ i p * D p * z p‖ ≤
      restrictedGowersNorm (k + 1) S D := by
    have hθf (x : K) (hx : x ∈ T) : ‖θ x * f x‖ ≤ 1 := by
      rw [norm_mul, hθ.unit x hx, one_mul]
      exact hf x hx
    simpa only [z, sample, d, e, Finset.mul_expect] using
      prime_window_bound hk h T (hχ i) D (fun x => θ x * f x) g hθf hg
  have h₂ (j : J) : e * ‖𝔼 p, ψ j p * z p‖ ≤ restrictedGowersNorm s T f := by
    simpa only [z, sample, e, Finset.mul_expect] using
      character_window_bound hk hs hks h hn (ψ j) (hψ j) (hu j) hθ f g hg
  have herr (p : K) (hp : p ∈ S) :
      ‖A p * D p - ∑ i, a i * (χ i p * D p)‖ ≤ ε * ‖D p‖ := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA p hp) (norm_nonneg _)
  have hfirst := finite_test_bound S z hz (fun p => A p * D p) a
    (fun i p => χ i p * D p) (mul_nonneg hd he) h₁ (fun p => ε * ‖D p‖) herr
  rw [← Finset.mul_expect] at hfirst
  have hsecond := finite_test_bound Finset.univ z hz (restrictTo S R) b ψ he h₂
    (fun p => ‖restrictTo S R p - ∑ j, b j * ψ j p‖) (fun _ _ => le_rfl)
  rw [expect_restrict_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    ← mul_assoc, mul_comm e] at hsecond
  have hsplit : (𝔼 p ∈ S, A p * W p * z p) =
      (𝔼 p ∈ S, A p * D p * z p) + (𝔼 p ∈ S, R p * z p) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro p _
    unfold D R
    ring
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hd he)).trans ?_
  rw [mul_add]
  exact add_le_add hfirst hsecond

end Sample

end ArrayChowla.LinearForms
end

-- Chowla.LinearForms.Integer
/-! # Transport from integral windows to prime fields

The centered representatives agree with every specified integer argument.
Pair sums lift on the two windows, so both interval norms retain their
intrinsic integer normalization.
-/

noncomputable section

open scoped BigOperators
open OAI.Erdos3

namespace ArrayChowla.LinearForms

/-- The centered integer representative of a residue class. -/
def Centered (q : ℕ) (x : ℤ) : Prop := x * 2 ∈ Set.Ioc (-(q : ℤ)) q

/-- Conditions ensuring the centered representatives and the Gowers cubes
    on the window are the same before and after reduction modulo q. -/
structure Fits (q : ℕ) (Q : Finset ℤ) : Prop where
  centered : ∀ x ∈ Q, Centered q x
  reflects : ReflectsPairSums (Int.castAddHom (ZMod q)) (Q : Set ℤ)

variable {q : ℕ} {Q : Finset ℤ}

theorem centered_of_small {x : ℤ} (hx : 2 * |x| < (q : ℤ)) : Centered q x := by
  have h₁ := le_abs_self x
  have h₂ := neg_le_abs x
  exact ⟨by omega, by omega⟩

theorem fits_of_small (h : ∀ x ∈ Q, 4 * |x| < (q : ℤ)) : Fits q Q := by
  constructor
  · intro x hx
    apply centered_of_small
    have := h x hx
    omega
  · intro a ha b hb c hc d hd he
    have heq : ((a + b : ℤ) : ZMod q) = ((c + d : ℤ) : ZMod q) := by
      rw [Int.cast_add, Int.cast_add]
      exact he
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
    have hbnd (x : ℤ) (hx : x ∈ Q) : - (q : ℤ) < 4 * x ∧ 4 * x < (q : ℤ) := by
      have := h x hx
      have := le_abs_self x
      have := neg_le_abs x
      omega
    have := hbnd a ha
    have := hbnd b hb
    have := hbnd c hc
    have := hbnd d hd
    have he₀ := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega

variable [NeZero q]

theorem Centered.val {x : ℤ} (h : Centered q x) : (x : ZMod q).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, h⟩

namespace Fits

theorem lift_value (h : Fits q Q) {x : ℤ} (hx : x ∈ Q) :
    (Int.castAddHom (ZMod q) x).valMinAbs = x :=
  (h.centered x hx).val

theorem mem_lift (h : Fits q Q) {u : ZMod q} (hu : u ∈ Q.image (Int.castAddHom (ZMod q))) :
    u.valMinAbs ∈ Q := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  rw [h.lift_value hx]
  exact hx

theorem restrict_lift (h : Fits q Q) (f : ℤ → ℂ) :
    restrictTo (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      imageExtension (Int.castAddHom (ZMod q)) Q f := by
  funext u
  by_cases hu : u ∈ Q.image (Int.castAddHom (ZMod q))
  · rw [restrictTo, ite_eq_left hu]
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [h.lift_value hx, imageExtension_apply h.reflects.injOn f hx]
  · rw [restrictTo, ite_eq_right hu]
    exact (imageExtension_eq_zero f (by
      rintro ⟨x, hx, rfl⟩
      exact hu (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).symm

theorem norm_lift (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    restrictedGowersNorm s (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      finiteSupportGowersNorm s Q f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  unfold restrictedGowersNorm
  rw [h.restrict_lift f, restrictTo_imageExtension]

theorem gowersNorm_le (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    gowersNorm s (imageExtension (Int.castAddHom (ZMod q)) Q f) ≤
      finiteSupportGowersNorm s Q f := by
  rw [← h.restrict_lift, ← h.norm_lift hs]
  exact gowersNorm_le_restricted hs _ _

theorem phase_lift (h : Fits q Q) {θ : ℤ → ℂ} (hθ : IsFreimanPhase Q θ) :
    IsFreimanPhase (Q.image (Int.castAddHom (ZMod q))) (fun u => θ u.valMinAbs) := by
  refine ⟨fun _ hu => hθ.unit _ (h.mem_lift hu), ?_⟩
  intro t x y hx hxt hy hyt
  have he : x.valMinAbs + (y + t).valMinAbs = y.valMinAbs + (x + t).valMinAbs := by
    apply h.reflects _ (h.mem_lift hx) _ (h.mem_lift hyt) _ (h.mem_lift hy) _ (h.mem_lift hxt)
    simp only [Int.coe_castAddHom, ZMod.coe_valMinAbs]
    abel
  let d := (x + t).valMinAbs - x.valMinAbs
  have hdx : x.valMinAbs + d = (x + t).valMinAbs := by unfold d; omega
  have hdy : y.valMinAbs + d = (y + t).valMinAbs := by unfold d; omega
  have hi := hθ.parallel d x.valMinAbs y.valMinAbs (h.mem_lift hx)
    (hdx.symm ▸ h.mem_lift hxt) (h.mem_lift hy) (hdy.symm ▸ h.mem_lift hyt)
  simpa only [hdx, hdy] using hi

end Fits

end ArrayChowla.LinearForms
end

-- Chowla.Extract.Cubes
/-! # A single distinct pattern from a mean of short Gowers powers

The starting point is summed on a finite interval containing every possible
nonzero summand. Translating the minimum vertex to zero and conjugating the
whole product if necessary preserves its real part. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical

namespace ArrayChowla.Extract
open ArrayChowla.Reverse

variable {s K N L p j k : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ}

/-- The left margin covers even the largest displacement.
The denominator remains the original word length. -/
def energy (s K N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, (∑ x ∈ Ico (-(L:ℤ)) N,
    finiteSupportGowersNorm s (window K) (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s)) / N

/-- Starting at the minimum vertex gives the original function in the first slot. -/
def pattern (N : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) (h a : Fin k → ℕ) : ℂ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, 𝔼 x ∈ range N,
    B x * ∏ i, conjugationPower (a i) (B ((x:ℤ) + p * (j:ℤ) * h i))

def Supported (N : ℕ) (B : ℤ → ℂ) : Prop :=
  ∀ x : ℤ, x ∉ window N → B x = 0

def cubeTerm (q : Cube s K) (B : ℤ → ℂ) (p j : ℕ) (x : ℤ) : ℂ :=
  ∏ ω, conjugationPower (booleanWeight ω) (B (x + (p:ℤ) * j * vertex q ω))

def cubeMean (N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) (q : Cube s K) : ℝ :=
  𝔼 p ∈ S, 𝔼 j ∈ T, (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / N

private theorem norm_pow (hs : 0 < s) (p j : ℕ) (x : ℤ) (B : ℤ → ℂ) (K : ℕ) :
    finiteSupportGowersNorm s (window K) (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s) =
      (∑ q : Cube s K, (cubeTerm q B p j x).re) / Nat.card (Cube s K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hf : LinearForms.Fits (4*K+1) (window K) := by
    refine LinearForms.fits_of_small ?_
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := mem_Ico.mp hy
    rw [abs_of_nonneg hy₁]
    omega
  rw [finiteSupportGowersNorm_eq_restricted hf.reflects,
    restrictedGowersNorm_imageExtension_pow hf.reflects, supportedCubeSum, Complex.re_sum]
  congr 1
  refine Fintype.sum_congr _ _ fun q => congrArg Complex.re ?_
  unfold mixedCubeProduct cubeTerm
  refine prod_congr rfl fun ω _ => ?_
  rw [vertex, Int.toNat_of_nonneg (mem_Ico.mp (q.property ω)).1]

/-- Expand first, so a single cube can be chosen for every prime and start. -/
theorem energy_expand (hs : 0 < s) (K N L : ℕ) (S T : Finset ℕ) (B : ℤ → ℂ) :
    energy s K N L S T B =
      (∑ q : Cube s K, cubeMean N L S T B q) / Nat.card (Cube s K) := by
  have hx (p j : ℕ) :
      (∑ x ∈ Ico (-(L:ℤ)) N, finiteSupportGowersNorm s (window K)
          (fun t => B (x + (p:ℤ) * j * t)) ^ (2^s)) / (N:ℝ) =
        (∑ q : Cube s K, (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / (N:ℝ)) /
          Nat.card (Cube s K) := by
    simp_rw [norm_pow hs]
    rw [← sum_div, sum_comm, ← sum_div, div_right_comm]
  simp only [energy, hx, ← expect_div, expect_sum_comm, cubeMean]

private theorem conj_re (a : ℕ) (z : ℂ) : (conjugationPower a z).re = z.re := by
  induction a with
  | zero => rfl
  | succ a ha =>
    change (star (conjugationPower a z)).re = z.re
    rw [Complex.star_def, Complex.conj_re, ha]

private theorem conj_add (a b : ℕ) (z : ℂ) :
    conjugationPower a (conjugationPower b z) = conjugationPower (a+b) z := by
  induction a with
  | zero => simp [conjugationPower]
  | succ a ha =>
    rw [Nat.succ_add]
    exact congrArg star ha

private theorem conj_twice (a : ℕ) (z : ℂ) :
    conjugationPower a (conjugationPower a z) = z := by
  induction a with
  | zero => rfl
  | succ a ha =>
    change star (conjugationPower a (star (conjugationPower a z))) = z
    rw [conjugationPower_star, ha, star_star]

private theorem vertex_lt (q : Cube s K) (ω : Fin s → Bool) : vertex q ω < K := by
  have := mem_Ico.mp (q.property ω)
  unfold vertex
  omega

private theorem enumerate_min (hk : k+1 = 2^s) (q : Cube s K) :
    ∃ e : Fin (k+1) ≃ (Fin s → Bool), ∀ ω, vertex q (e 0) ≤ vertex q ω := by
  obtain ⟨ω, _, hw⟩ := exists_min_image univ (vertex q) univ_nonempty
  let f : Fin (k+1) ≃ (Fin s → Bool) :=
    (Fintype.equivFinOfCardEq (by simp [hk])).symm
  refine ⟨f.trans (Equiv.swap (f 0) ω), fun v => ?_⟩
  rw [Equiv.trans_apply, Equiv.swap_apply_left]
  exact hw v (mem_univ _)

private def shifts (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool)) (i : Fin k) : ℕ :=
  vertex q (e i.succ) - vertex q (e 0)

private def powers (e : Fin (k+1) ≃ (Fin s → Bool)) (i : Fin k) : ℕ :=
  booleanWeight (e 0) + booleanWeight (e i.succ)

private theorem translate_term (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (B : ℤ → ℂ) (p j x : ℕ) :
    (cubeTerm q B p j ((x:ℤ) - (p:ℤ)*j*vertex q (e 0))).re =
      (B x * ∏ i, conjugationPower (powers e i)
        (B ((x:ℤ) + (p:ℤ) * j * shifts q e i))).re := by
  unfold cubeTerm
  rw [← e.prod_comp, Fin.prod_univ_succ, sub_add_cancel, ← conj_re (booleanWeight (e 0)),
    map_mul, map_prod, conj_twice]
  refine congrArg Complex.re (congrArg (B x * ·) (prod_congr rfl fun i _ => ?_))
  rw [powers, conj_add, shifts, Nat.cast_sub (he _)]
  congr 2
  ring

private theorem translate_sum (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (hB : Supported N B)
    (hL : p*j*K ≤ L) :
    (∑ x ∈ Ico (-(L:ℤ)) N, (cubeTerm q B p j x).re) / (N:ℝ) =
      (𝔼 x ∈ range N, B x * ∏ i, conjugationPower (powers e i)
        (B ((x:ℤ) + (p:ℤ) * j * shifts q e i))).re := by
  let d := (p:ℤ) * j * vertex q (e 0)
  have hd : 0 ≤ d := by unfold d; positivity
  have hl : d ≤ L := by
    have := (Nat.mul_le_mul_left (p*j) (vertex_lt q (e 0)).le).trans hL
    unfold d
    exact_mod_cast this
  let u (x : ℕ) := (x:ℤ) - d
  have hu : Set.InjOn u (range N) := by
    intro a _ b _ heq
    unfold u at heq
    omega
  have hsub : (range N).image u ⊆ Ico (-(L:ℤ)) N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [mem_range] at hx
    unfold u
    exact mem_Ico.mpr (by omega)
  have hzero (y : ℤ) (_ : y ∈ Ico (-(L:ℤ)) N) (hy : y ∉ (range N).image u) :
      (cubeTerm q B p j y).re = 0 := by
    have hn : y + d ∉ window N := by
      intro hm
      obtain ⟨ha, hb⟩ := mem_Ico.mp hm
      exact hy (mem_image.mpr ⟨(y+d).toNat, mem_range.mpr (by omega),
        by unfold u; omega⟩)
    have hz : cubeTerm q B p j y = 0 := by
      unfold cubeTerm
      apply prod_eq_zero (mem_univ (e 0))
      rw [hB _ hn, map_zero]
    rw [hz, Complex.zero_re]
  rw [← sum_subset hsub hzero, sum_image hu, Complex.re_expect, expect_eq_sum_div_card,
    card_range]
  exact congrArg (· / (N:ℝ)) (sum_congr rfl fun x _ => translate_term q e he B p j x)

theorem pattern_bound (hN : 0 < N) (hS : S.Nonempty) (hT : T.Nonempty)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) : ‖pattern N S T B h a‖ ≤ 1 := by
  unfold pattern
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le hS fun p _ => ?_)
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le hT fun j _ => ?_)
  refine (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le ⟨0, mem_range.mpr hN⟩ fun x _ => ?_)
  rw [norm_mul, norm_prod]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hB _)
  exact (prod_le_one₀ (fun i _ => norm_nonneg _)
      (fun i _ => (conjugationPower_norm _ _).trans_le (hB _)))

private theorem cubeMean_pattern (q : Cube s K) (e : Fin (k+1) ≃ (Fin s → Bool))
    (he : ∀ ω, vertex q (e 0) ≤ vertex q ω) (hB : Supported N B)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L) :
    cubeMean N L S T B q = (pattern N S T B (shifts q e) (powers e)).re := by
  rw [cubeMean, pattern, Complex.re_expect]
  refine expect_congr rfl fun p hp => ?_
  rw [Complex.re_expect]
  exact expect_congr rfl fun j hj => translate_sum q e he hB (hL p hp j hj)

/-- The exact diagonal loss. This holds for any two finite nonempty step sets,
without any distribution or primality assumption. -/
theorem extract_pattern (hs : 0 < s) (hK : 0 < K) (hN : 0 < N) (hk : k+1 = 2^s)
    (hS : S.Nonempty) (hT : T.Nonempty) (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Cube s K) <
      energy s K N L S T B) :
    ∃ h a : Fin k → ℕ, Function.Injective h ∧ (∀ i, 0 < h i ∧ h i < K) ∧
      δ < ‖pattern N S T B h a‖ := by
  by_contra! h
  have hc (q : Cube s K) : cubeMean N L S T B q ≤ δ +
      (if ¬ Function.Injective (vertex q) then (1 : ℝ) else 0) := by
    obtain ⟨e, he⟩ := enumerate_min hk q
    rw [cubeMean_pattern q e he hsup hL]
    refine (Complex.re_le_norm _).trans ?_
    by_cases hi : Function.Injective (vertex q)
    · rw [ite_eq_right (not_not.mpr hi), add_zero]
      apply h
      · intro i j hij
        have hi₁ := he (e i.succ)
        have hj₁ := he (e j.succ)
        unfold shifts at hij
        exact Fin.succ_inj.mp (e.injective (hi (by omega)))
      · intro i
        have hn : vertex q (e i.succ) ≠ vertex q (e 0) :=
          fun h => Fin.succ_ne_zero i (e.injective (hi h))
        have hm := he (e i.succ)
        have ht := vertex_lt q (e i.succ)
        unfold shifts
        omega
    · rw [ite_eq_left hi]
      exact (pattern_bound hN hS hT hB _ _).trans (le_add_of_nonneg_left hδ)
  rw [energy_expand hs] at hlarge
  have hp := card_cube_pos s hK
  refine hlarge.not_ge ((div_le_div_of_nonneg_right
    (sum_le_sum (fun q _ => hc q)) hp.le).trans_eq ?_)
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, sum_boole, add_div, mul_div_cancel_left₀ _ hp.ne']
  rfl

end ArrayChowla.Extract
end
end

-- Chowla.Extract.Swap
/-! # Exchanging the two steps

Split the integer starts into residue classes of the auxiliary step.
The normalization is exact for the zero-extended word, even when the
last row has fewer than M points. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Extract
open ArrayChowla.Reverse

variable {M N j k : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ}

/-- The subsequence in one residue class of the auxiliary step. -/
def row (B : ℤ → ℂ) (j b : ℕ) (v : ℕ) : ℂ := B ((b:ℤ) + j * (v:ℤ))

/-- The prime progression average in the coordinates of a single row. -/
def sample (M : ℕ) (S : Finset ℕ) (B : ℤ → ℂ) (h a : Fin k → ℕ) (j b : ℕ) : ℂ :=
  𝔼 p ∈ S, 𝔼 v ∈ range M, row B j b v *
    ∏ i, conjugationPower (a i) (row B j b (v + p * h i))

def rowNorm (s M : ℕ) (B : ℤ → ℂ) (j b : ℕ) : ℝ :=
  finiteSupportGowersNorm s (window M) (fun y => B ((b:ℤ) + j * y))

def rows (s M : ℕ) (T : Finset ℕ) (B : ℤ → ℂ) : ℝ :=
  𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2^s)

/-- Divide by the auxiliary step. Zero extension makes the padding exact. -/
theorem split_starts (hj : 0 < j) (hcover : N ≤ j*M) (F : ℕ → ℂ)
    (hF : ∀ x, N ≤ x → F x = 0) :
    (𝔼 x ∈ range N, F x) =
      ((j:ℂ) * M / N) * (𝔼 b ∈ range j, 𝔼 y ∈ range M, F (b+j*y)) := by
  let r (u : ℕ × ℕ) := u.1 + j*u.2
  have he : (∑ x ∈ range N, F x) = ∑ u ∈ range j ×ˢ range M, F (r u) := by
    rw [sum_subset (range_mono hcover) (fun x _ hx => hF x (not_lt.mp (mt mem_range.mpr hx)))]
    refine sum_nbij' (fun x => (x % j, x/j)) r ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hu := mem_range.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hj),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hj).mpr (by rwa [mul_comm]))⟩
    · rintro ⟨b,y⟩ hu
      obtain ⟨hb,hy⟩ := mem_product.mp hu
      simp only [mem_range] at hb hy
      change b+j*y ∈ range (j*M)
      rw [mem_range]
      have h := Nat.mul_le_mul_left j hy
      rw [Nat.mul_succ] at h
      omega
    · intro x _
      exact Nat.mod_add_div _ _
    · rintro ⟨b,y⟩ hu
      have hb : b < j := mem_range.mp (mem_product.mp hu).1
      change ((b+j*y) % j,(b+j*y)/j) = (b,y)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left b y hj,
        Nat.div_eq_of_lt hb, zero_add]
    · intro x _
      change F x = F (x % j+j*(x/j))
      rw [Nat.mod_add_div]
  rw [expect_eq_sum_div_card, card_range, he, ← card_mul_expect,
    card_product, card_range, card_range, Nat.cast_mul, expect_product, div_mul_eq_mul_div]

/-- The two step averages commute before the prime estimate is made.
The smallest shift is zero, so padding is always legitimate. -/
theorem interchange (hB : Supported N B)
    (hT : ∀ j ∈ T, 0 < j ∧ N ≤ j*M) (S : Finset ℕ) (h a : Fin k → ℕ) :
    pattern N S T B h a =
      𝔼 j ∈ T, ((j:ℂ)*M/N) * (𝔼 b ∈ range j, sample M S B h a j b) := by
  rw [pattern, expect_comm]
  refine expect_congr rfl fun j hj => ?_
  unfold sample
  rw [expect_comm (range j) S, mul_expect]
  refine expect_congr rfl fun p _ => ?_
  let F (x : ℕ) := B x * ∏ i, conjugationPower (a i) (B ((x:ℤ) + p * (j:ℤ) * h i))
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun hx' => by
      have := (mem_Ico.mp hx').2
      omega
    unfold F
    rw [hB x hn, zero_mul]
  rw [split_starts (hT _ hj).1 (hT _ hj).2 F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => expect_congr rfl fun y _ => ?_)
  simp only [F, row, Nat.cast_add, Nat.cast_mul]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  congr 2
  ring

/-- Jensen for the powers of two occurring in the Gowers normalization. -/
theorem power_mean {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (f : ι → ℝ) (s : ℕ) :
    (𝔼 x ∈ A, f x) ^ (2^s) ≤ 𝔼 x ∈ A, f x ^ (2^s) := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    have h : (𝔼 x ∈ A, f x)^2 ≤ 𝔼 x ∈ A, f x^2 := by
      simpa only [mul_one, one_pow, expect_const hA] using
        expect_mul_sq_le_sq_mul_sq A f (fun _ => (1:ℝ))
    simp_rw [pow_succ' 2 s, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (ih (fun x => f x^2))

theorem power_rows (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j) (s M : ℕ) (B : ℤ → ℂ) :
    (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) ^ (2^s) ≤ rows s M T B := by
  refine (power_mean hT _ s).trans (expect_le_expect fun j hj' => ?_)
  exact power_mean ⟨0, mem_range.mpr (hj j hj')⟩ _ s

private theorem complex_mean_sq {ι : Type*} {A : Finset ι} (ha : A.Nonempty) (f : ι → ℂ) :
    ‖𝔼 x ∈ A, f x‖^2 ≤ 𝔼 x ∈ A, ‖f x‖^2 := by
  have hu := power_mean ha (fun x => ‖f x‖) 1
  rw [pow_one] at hu
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (RCLike.norm_expect_le (K := ℂ) (s := A) (f := f)) 2).trans hu

/-- Uniform bound for the mean of the squared prime samples after padding. -/
theorem interchange_sq (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (S : Finset ℕ) (h a : Fin k → ℕ) :
    ‖pattern N S T B h a‖^2 ≤
      9 * (𝔼 j ∈ T, 𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) := by
  rw [interchange (T := T) (M := M) hB (fun j hj₀ => ⟨(hj j hj₀).1, (hj j hj₀).2.1⟩) S h a]
  rw [mul_expect]
  refine (complex_mean_sq hT _).trans (expect_le_expect fun j hj' => ?_)
  have hi := hj _ hj'
  have hc : ‖(j:ℂ)*M/N‖ ≤ 3 := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr hN)]
    exact_mod_cast hi.2.2
  rw [norm_mul, mul_pow]
  have hleft : ‖(j:ℂ)*M/N‖ ^ 2 ≤ 9 :=
    (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (by norm_num)
  have hright := complex_mean_sq (A := range j) ⟨0, mem_range.mpr hi.1⟩ (sample M S B h a j)
  exact mul_le_mul hleft hright (sq_nonneg _) (by norm_num)

end ArrayChowla.Extract
end
end

-- Chowla.Witness.Lift
/-! # Centered lifts of zero-extended words and their residue classes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.LinearForms

namespace ArrayChowla.Witness

variable {N L p a M : ℕ} {f : ℤ → ℂ}

/-- The sequence along one residue class, on all integers. -/
def strand (p a : ℕ) (f : ℤ → ℂ) (i : ℤ) : ℂ := f (a + p * i)

/-- Use the centered representative also at negative shifts. -/
def placed (L : ℕ) (f : ℤ → ℂ) (x : ZMod L) : ℂ := f x.valMinAbs

theorem support_derivative (hf : Supported N f) (h : ℤ) :
    Supported N (multiplicativeDerivative f h) := by
  intro x hx
  simp [multiplicativeDerivative, hf x hx]

theorem strand_lower (ha : a < p) {i : ℤ} (hi : 0 ≤ (a : ℤ) + p * i) : 0 ≤ i := by
  by_contra hn
  have h := mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) (Int.natCast_nonneg p)
  rw [mul_neg_one] at h
  omega

theorem support_strand (hf : Supported N f) (ha : a < p) (hm : N ≤ a + p * M) :
    Supported M (strand p a f) := by
  intro i hi
  apply hf
  intro he
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp he
  apply hi
  apply Finset.mem_Ico.mpr
  refine ⟨strand_lower ha h₁, ?_⟩
  by_contra! hle
  have h := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg p)
  have he' : (N : ℤ) ≤ (a : ℤ) + p * (M : ℤ) := by exact_mod_cast hm
  exact not_le_of_gt h₂ (he'.trans (add_le_add le_rfl h))

theorem strand_supported (hf : Supported N f) (ha : a < p) :
    Supported N (strand p a f) :=
  support_strand hf ha ((Nat.le_mul_of_pos_left N (by omega : 0 < p)).trans (Nat.le_add_left _ _))

theorem strand_derivative (f : ℤ → ℂ) (p a : ℕ) (t : ℤ) :
    strand p a (multiplicativeDerivative f (p * t)) =
      multiplicativeDerivative (strand p a f) t := by
  funext x
  simp only [strand, multiplicativeDerivative, mul_add, add_assoc]

theorem window_fits (hL : 10 * N ≤ L) : Fits L (window N) := by
  refine fits_of_small ?_
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  rw [abs_of_nonneg hx₁]
  omega

variable [NeZero L]

theorem placed_eq (hf : Supported N f) (hL : 10 * N ≤ L) :
    placed L f = imageExtension (Int.castAddHom (ZMod L)) (window N) f := by
  rw [← (window_fits hL).restrict_lift]
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have he : x ∈ (window N).image (Int.castAddHom (ZMod L)) :=
      Finset.mem_image.mpr ⟨x.valMinAbs, hx, x.coe_valMinAbs⟩
    rw [restrictTo, ite_eq_left he]
    rfl
  · simp [placed, restrictTo, hf _ hx]

theorem centered_gap {x y : ZMod L} (hL : 10 * N ≤ L)
    (hx : x.valMinAbs ∈ window N) (hy : y.valMinAbs ∈ window N) :
    (y - x).valMinAbs = y.valMinAbs - x.valMinAbs := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
  exact ⟨by omega, by omega⟩

theorem placed_derivative (hf : Supported N f) (hL : 10 * N ≤ L)
    {t : ZMod L} (ht : |t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L f) t =
      placed L (multiplicativeDerivative f t.valMinAbs) := by
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have he : (x + t).valMinAbs = x.valMinAbs + t.valMinAbs := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      refine ⟨by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
      exact ⟨by omega, by omega⟩
    simp only [multiplicativeDerivative, placed, he]
  · simp [multiplicativeDerivative, placed, hf _ hx]

theorem placed_diff_zero (hf : Supported N f) (hL : 10 * N ≤ L)
    {t : ZMod L} (ht : ¬ |t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L f) t = fun _ => 0 := by
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have ht' : (x + t).valMinAbs ∉ window N := by
      intro hy
      have he := centered_gap hL hx hy
      rw [add_sub_cancel_left] at he
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
      exact ht (abs_lt.mpr ⟨by omega, by omega⟩)
    simp [multiplicativeDerivative, placed, hf _ ht']
  · simp [multiplicativeDerivative, placed, hf _ hx]

theorem strand_diff_zero (hf : Supported N f) (hL : 10 * N ≤ L) (ha : a < p)
    {t : ZMod L} (ht : ¬ |(p : ℤ) * t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L (strand p a f)) t = fun _ => 0 := by
  funext x
  by_cases hx : (a : ℤ) + p * x.valMinAbs ∈ window N
  · have hy : (a : ℤ) + p * (x + t).valMinAbs ∉ window N := by
      intro hy
      have hm (u : ℤ) (hu : (a : ℤ) + p * u ∈ window N) : u ∈ window N := by
        obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hu
        have h := strand_lower ha h₀
        have hp := le_mul_of_one_le_left h (by omega : 1 ≤ (p : ℤ))
        exact Finset.mem_Ico.mpr ⟨h, by omega⟩
      have he := centered_gap hL (hm _ hx) (hm _ hy)
      rw [add_sub_cancel_left] at he
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
      apply ht
      rw [he, mul_sub]
      exact abs_lt.mpr ⟨by omega, by omega⟩
    simp [multiplicativeDerivative, placed, strand, hf _ hy]
  · simp [multiplicativeDerivative, placed, strand, hf _ hx]

end ArrayChowla.Witness
end
end

-- Chowla.Witness.Split
/-! # Splitting a centered mean into residue classes -/

noncomputable section

noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace ArrayChowla.Witness

open ArrayChowla.Extract ArrayChowla.Reverse ArrayChowla.LinearForms

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

/-- Sum the centered lift over the complete cyclic group. -/
theorem placed_sum (hf : Supported N f) (hL : 10 * N ≤ L) :
    (∑ x, (placed L f x).re) = ∑ i ∈ Finset.range N, (f i).re := by
  have hval (i : ℕ) (hi : i ∈ Finset.range N) : (i : ZMod L).valMinAbs = (i : ℤ) := by
    have hlt := Finset.mem_range.mp hi
    have hc : Centered L i := ⟨by omega, by omega⟩
    simpa only [Int.cast_natCast] using hc.val
  symm
  refine Finset.sum_of_injOn (fun i : ℕ => (i : ZMod L)) ?_
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i hi j hj he
    have h := congrArg ZMod.valMinAbs he
    change (i : ZMod L).valMinAbs = (j : ZMod L).valMinAbs at h
    rw [hval i hi, hval j hj] at h
    exact Int.ofNat_inj.mp h
  · intro x _ hx
    have hnx : x.valMinAbs ∉ window N := by
      intro hm
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hm
      apply hx
      refine ⟨x.valMinAbs.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      change (↑x.valMinAbs.toNat : ZMod L) = x
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h₀, ZMod.coe_valMinAbs]
    simp [placed, hf _ hnx]
  · intro i hi
    rw [placed, hval i hi]

omit [NeZero L] in
theorem sum_strands (hf : Supported N f) (hp : 0 < p) :
    (∑ i ∈ Finset.range N, (f i).re) =
      ∑ a ∈ Finset.range p, ∑ j ∈ Finset.range N, (strand p a f j).re := by
  rw [← Finset.sum_product' (Finset.range p) (Finset.range N)
    (fun a j => (strand p a f j).re)]
  let e : ℕ → ℕ × ℕ := fun i => (i % p, i / p)
  refine Finset.sum_of_injOn e ?_ ?_ ?_ ?_
  · intro x _ y _ he
    have h := congrArg (fun r => r.1 + p * r.2) he
    simpa only [e, Nat.mod_add_div] using h
  · intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),
      Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (Finset.mem_range.mp hi))⟩
  · rintro ⟨a, j⟩ haj hne
    have ha := Finset.mem_range.mp (Finset.mem_product.mp haj).1
    change a < p at ha
    have hnj : a + p * j ∉ Finset.range N := by
      intro hlt
      apply hne
      refine ⟨a + p * j, hlt, ?_⟩
      simp only [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
        Nat.add_mul_div_left a j hp, Nat.div_eq_of_lt ha, zero_add]
    have hn : ((a : ℤ) + p * (j : ℤ)) ∉ window N := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      simp only [Finset.mem_range] at hnj
      simp only [window, Finset.mem_Ico]
      omega
    simp only [strand, hf _ hn, Complex.zero_re]
  · intro i _
    simp only [e, strand, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

/-- The zeroth Gowers moment of the lift is the sum of the moments
    of the lifted rows, with all means taken in the same ambient group. -/
theorem placed_zero_moment (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    (gowersMoment 0 (placed L f)).re =
      ∑ a ∈ Finset.range p, (gowersMoment 0 (placed L (strand p a f))).re := by
  simp only [gowersMoment, expect_re]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [placed_sum hf hL, sum_strands hf hp, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact (placed_sum (strand_supported hf (Finset.mem_range.mp ha)) hL).symm

variable {a : ℕ}

/-- The steps capable of joining two points in a length-N window. -/
def short (L : ℕ) [NeZero L] (N : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun h => |h.valMinAbs| < (N : ℤ)

/-- The corresponding set of row increments. -/
def scaled (L : ℕ) [NeZero L] (N p : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun k => |(p : ℤ) * k.valMinAbs| < (N : ℤ)

omit [NeZero L] in
theorem short_of_scaled (hp : 0 < p) (k : ℤ) (hk : |(p : ℤ) * k| < (N : ℤ)) :
    |k| < (N : ℤ) := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)] at hk
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ (p : ℤ))) hk

theorem short_cast (hL : 10 * N ≤ L) (k : ℤ) (hk : |k| < (N : ℤ)) :
    (k : ZMod L).valMinAbs = k := by
  obtain ⟨h₀, h₁⟩ := abs_lt.mp hk
  exact Centered.val ⟨by omega, by omega⟩

theorem sum_short_multiples (hL : 10 * N ≤ L) (hp : 0 < p) (F : ℤ → ℝ) :
    (∑ h ∈ short L N with (p : ℤ) ∣ h.valMinAbs, F h.valMinAbs) =
      ∑ k ∈ scaled L N p, F ((p : ℤ) * k.valMinAbs) := by
  have hv (k : ZMod L) (hk : k ∈ scaled L N p) :
      (↑((p : ℤ) * k.valMinAbs) : ZMod L).valMinAbs = (p : ℤ) * k.valMinAbs :=
    short_cast hL _ (Finset.mem_filter.mp hk).2
  symm
  refine Finset.sum_bij (fun k _ => (↑((p : ℤ) * k.valMinAbs) : ZMod L)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [short, Finset.mem_filter, Finset.mem_univ, true_and, hv k hk]
    exact ⟨(Finset.mem_filter.mp hk).2, dvd_mul_right _ _⟩
  · intro k hk k' hk' he
    have hh := congrArg ZMod.valMinAbs he
    rw [hv k hk, hv k' hk'] at hh
    exact ZMod.injective_valMinAbs (mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hh)
  · intro h hh
    obtain ⟨hh', k, hk⟩ := Finset.mem_filter.mp hh
    have hs : |h.valMinAbs| < (N : ℤ) := (Finset.mem_filter.mp hh').2
    rw [hk] at hs
    have hk' := short_cast hL k (short_of_scaled hp k hs)
    refine ⟨(k : ZMod L), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk']; exact hs⟩
    · rw [hk', ← hk, ZMod.coe_valMinAbs]
  · intro k hk
    rw [hv k hk]

omit [NeZero L] in
theorem derivative_zero {G : Type*} [AddCommGroup G] (h : G) :
    multiplicativeDerivative (fun _ : G => 0) h = fun _ => 0 := by
  funext x
  simp [multiplicativeDerivative]

omit [NeZero L] in
theorem gowersMoment_zero {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) :
    gowersMoment s (fun _ : G => 0) = 0 := by
  induction s with
  | zero => simp [gowersMoment]
  | succ s ih => simp [gowersMoment, derivative_zero, ih]

theorem strand_moment_succ (hf : Supported N f) (hL : 10 * N ≤ L) (ha : a < p) (s : ℕ) :
    (gowersMoment (s + 1) (placed L (strand p a f))).re =
      (∑ k ∈ scaled L N p, (gowersMoment s (placed L (strand p a
        (multiplicativeDerivative f (p * k.valMinAbs))))).re) / L := by
  rw [gowersMoment, expect_re, Fintype.expect_eq_sum_div_card, ZMod.card]
  congr 1
  have hzero (k : ZMod L) (_ : k ∈ Finset.univ) (hk : k ∉ scaled L N p) :
      (gowersMoment s (multiplicativeDerivative (placed L (strand p a f)) k)).re = 0 := by
    have hn : ¬ |(p : ℤ) * k.valMinAbs| < (N : ℤ) := by simpa [scaled] using hk
    rw [strand_diff_zero hf hL ha hn, gowersMoment_zero, Complex.zero_re]
  rw [← Finset.sum_subset (Finset.subset_univ (scaled L N p)) hzero]
  apply Finset.sum_congr rfl
  intro k hk
  have hks := short_of_scaled (N := N) (by omega : 0 < p) k.valMinAbs (Finset.mem_filter.mp hk).2
  rw [placed_derivative (strand_supported hf ha) hL hks, strand_derivative]

end ArrayChowla.Witness
end
end

-- Chowla.Extract.Energy
/-! # Passing from a correlation to the mean of local Gowers powers

Average over all integer starts in the same padded range as the later
cube extraction. Since the test is multiplied by a zero-extended word,
every translated correlation has exactly the original value. This also
covers starts with negative quotient on their residue progression. -/

noncomputable section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Extract
open ArrayChowla.Reverse

variable {N L K s p j : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ}
  {δ τ : ℝ}

/-- A short progression with integer start. -/
def slice (p j : ℕ) (x : ℤ) (B : ℤ → ℂ) (t : ℤ) := B (x + p * (j:ℤ) * t)

def localPair (K : ℕ) (B : ℤ → ℂ) (C : ℕ → ℤ → ℂ) (p j : ℕ) (x : ℤ) :=
  finiteCorrelation (window K) (slice p j x B) (slice p j x (C p))

def localPower (s K : ℕ) (B : ℤ → ℂ) (p j : ℕ) (x : ℤ) :=
  finiteSupportGowersNorm s (window K) (slice p j x B) ^ (2^s)

private lemma card_starts (L N : ℕ) : (Ico (-(L:ℤ)) N).card = L+N := by
  rw [Int.card_Ico]
  omega

theorem shift_corr (hB : Supported N B) (C : ℤ → ℂ)
    {d : ℤ} (hd : 0 ≤ d) (hL : d ≤ L) :
    finiteCorrelation (window N) B C =
      (∑ x ∈ Ico (-(L:ℤ)) N, B (x+d) * star (C (x+d))) / (N:ℂ) := by
  let u (x : ℤ) := x - d
  have hi : Set.InjOn u (window N) := by
    intro x _ y _ h
    unfold u at h
    omega
  have hsub : (window N).image u ⊆ Ico (-(L:ℤ)) N := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_Ico.mp hx
    unfold u
    exact mem_Ico.mpr (by omega)
  have hz (x : ℤ) (_ : x ∈ Ico (-(L:ℤ)) N) (hx : x ∉ (window N).image u) :
      B (x+d) * star (C (x+d)) = 0 := by
    rw [hB _ (fun h => hx (mem_image.mpr ⟨x+d,h,add_sub_cancel_right x d⟩)), zero_mul]
  have hw : (window N).card = N := by rw [window, Int.card_Ico]; omega
  rw [finiteCorrelation, expect_eq_sum_div_card, hw, ← sum_subset hsub hz, sum_image hi]
  simp only [u, sub_add_cancel]

theorem average_starts (hB : Supported N B) (hK : 0 < K) (hL : p*j*K ≤ L)
    (C : ℕ → ℤ → ℂ) :
    finiteCorrelation (window N) B (C p) =
      (∑ x ∈ Ico (-(L:ℤ)) N, localPair K B C p j x) / (N:ℂ) := by
  have hp : (window K).Nonempty := ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  unfold localPair finiteCorrelation slice
  rw [← expect_sum_comm, expect_div]
  refine (expect_const hp _).symm.trans (expect_congr rfl fun t ht => ?_)
  obtain ⟨ht₀,ht₁⟩ := mem_Ico.mp ht
  have hl : (p:ℤ) * j * t ≤ L := by
    have hu : (p:ℤ) * j * K ≤ L := by exact_mod_cast hL
    exact (mul_le_mul_of_nonneg_left ht₁.le (by positivity)).trans hu
  exact shift_corr hB (C p) (by positivity) hl

theorem mean_corr (S : Finset ℕ) (N : ℕ) (B : ℤ → ℂ) (C : ℕ → ℤ → ℂ) :
    finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x) =
      𝔼 p ∈ S, finiteCorrelation (window N) B (C p) := by
  rw [finiteCorrelation]
  conv_rhs =>
    unfold finiteCorrelation
    rw [expect_comm]
  refine expect_congr rfl fun x _ => ?_
  rw [← mul_expect]
  simp only [expect_eq_sum_div_card, Complex.star_def, map_div₀, map_sum, map_natCast]

/-- The affine upper bound on correlation is preserved by convex mixtures. -/
def Detects (s K : ℕ) (δ τ : ℝ) (F U : ℤ → ℂ) : Prop :=
  τ^(2^s) * ‖finiteCorrelation (window K) F U‖ ≤
    τ^(2^s) * δ + finiteSupportGowersNorm s (window K) F ^ (2^s)

theorem detects_of_direct (hs : 0 < s) (hK : 0 < K) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    {F U : ℤ → ℂ} (hF : ∀ x ∈ window K, ‖F x‖ ≤ 1)
    (hU : ∀ x ∈ window K, ‖U x‖ ≤ 1)
    (hd : δ ≤ ‖finiteCorrelation (window K) F U‖ →
      τ ≤ finiteSupportGowersNorm s (window K) F) : Detects s K δ τ F U := by
  unfold Detects
  by_cases h : δ ≤ ‖finiteCorrelation (window K) F U‖
  · have hc := norm_finiteCorrelation_le
      (show (window K).Nonempty from ⟨0, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩) F U hF hU
    exact (mul_le_of_le_one_right (by positivity) hc).trans
      ((pow_le_pow_left₀ hτ (hd h) _).trans (le_add_of_nonneg_left (by positivity)))
  · refine (mul_le_mul_of_nonneg_left (not_le.mp h).le (by positivity)).trans
      (le_add_of_nonneg_right ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [pow_succ, pow_mul]
    exact sq_nonneg _

private lemma bounded_starts {α : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hN : 0 < N) (hL : L ≤ N)
    (F : ℤ → ℂ) (G : ℤ → ℝ)
    (hd : ∀ x ∈ Ico (-(L:ℤ)) N, α * ‖F x‖ ≤ α * δ + G x) :
    α * ‖(∑ x ∈ Ico (-(L:ℤ)) N, F x) / (N:ℂ)‖ ≤
      α * (2 * δ) + (∑ x ∈ Ico (-(L:ℤ)) N, G x) / (N:ℝ) := by
  rw [norm_div, Complex.norm_natCast, ← mul_div_assoc,
    div_le_iff₀ (Nat.cast_pos.mpr hN), add_mul, div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα).trans ?_
  rw [mul_sum]
  refine (sum_le_sum hd).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_starts]
  refine add_le_add_left ?_ _
  have hc : ((L+N:ℕ):ℝ) ≤ 2*N := by exact_mod_cast (show L+N ≤ 2*N by omega)
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hα hδ)).trans_eq (by ring)

theorem energy_of_corr (hB : Supported N B)
    (hN : 0 < N) (hK : 0 < K) (hS : S.Nonempty) (hT : T.Nonempty)
    (hL : L ≤ N) (hspan : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hd : ∀ p ∈ S, ∀ j ∈ T, ∀ x ∈ Ico (-(L:ℤ)) N,
      Detects s K δ τ (slice p j x B) (slice p j x (C p)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 p ∈ S, C p x)‖) :
    2 * (τ^(2^s) * δ) ≤ energy s K N L S T B := by
  let α := τ^(2^s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  let G (p j : ℕ) := (∑ x ∈ Ico (-(L:ℤ)) N, localPower s K B p j x) / (N:ℝ)
  have hu (p : ℕ) (hp : p ∈ S) : α * ‖finiteCorrelation (window N) B (C p)‖ ≤
      α * (2 * δ) + (𝔼 j ∈ T, G p j) := by
    have hstep (j : ℕ) (hj : j ∈ T) : α * ‖finiteCorrelation (window N) B (C p)‖ ≤
        α * (2 * δ) + G p j := by
      rw [average_starts hB hK (hspan _ hp _ hj) C]
      exact bounded_starts hα hδ hN hL (localPair K B C p j)
        (localPower s K B p j) (hd p hp j hj)
    have h := expect_le_expect hstep
    rwa [expect_const hT, expect_add_distrib, expect_const hT] at h
  rw [mean_corr] at hc
  have hz := mul_le_mul_of_nonneg_left
    (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hz
  have hw := hz.trans (expect_le_expect hu)
  rw [expect_add_distrib, expect_const hS] at hw
  change 2 * (α * δ) ≤ 𝔼 p ∈ S, 𝔼 j ∈ T, G p j
  linarith only [hw]

end ArrayChowla.Extract
end
end

-- Chowla.Direct.Hull
/-! # Closed mixtures of interval detectors

The bound on the pairing supplied by a direct estimate is affine in
the Gowers power. Its sublevel set in the test variable is closed and
convex in the topology of pointwise convergence.
-/

noncomputable section

open OAI.Erdos3
open ArrayChowla.Extract ArrayChowla.Reverse
open scoped BigOperators

namespace ArrayChowla.Direct

variable {s M : ℕ} {δ τ : ℝ} {F U : ℤ → ℂ} {S : Set (ℤ → ℂ)}

theorem continuous_correlation (Q : Finset ℤ) (F : ℤ → ℂ) :
    Continuous (finiteCorrelation Q F) := by
  unfold finiteCorrelation
  simp only [Finset.expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul (continuous_apply x).star

theorem correlation_linear_right (Q : Finset ℤ) (F U V : ℤ → ℂ) (a b : ℝ) :
    finiteCorrelation Q F (a • U + b • V) =
      a • finiteCorrelation Q F U + b • finiteCorrelation Q F V := by
  simp only [finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.star_def,
    map_add, map_mul, Complex.conj_ofReal, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro _ _
  ring

/-- The same affine inequality passes to an arbitrary closed mixture. -/
theorem detects_hull (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, Detects s M δ τ F V) (hU : U ∈ closedConvexHull ℝ S) :
    Detects s M δ τ F U := by
  let α := τ ^ (2 ^ s)
  let R := α * δ + finiteSupportGowersNorm s (window M) F ^ (2 ^ s)
  let C := {W : ℤ → ℂ | α * ‖finiteCorrelation (window M) F W‖ ≤ R}
  have hc : IsClosed C :=
    isClosed_le (continuous_const.mul (continuous_correlation (window M) F).norm) continuous_const
  have hv : Convex ℝ C := by
    intro V hV W hW a b ha hb hab
    change α * ‖finiteCorrelation (window M) F V‖ ≤ R at hV
    change α * ‖finiteCorrelation (window M) F W‖ ≤ R at hW
    change α * ‖finiteCorrelation (window M) F (a • V + b • W)‖ ≤ R
    rw [correlation_linear_right]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hτ _)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hV ha, mul_le_mul_of_nonneg_left hW hb,
      congrArg (fun t : ℝ => t * R) hab]
  exact closedConvexHull_min (show S ⊆ C from fun V hV => hS V hV) hv hc hU

/-- Only equality on the tested window is needed. This accommodates a
short final progression, padded by a zero-extended first input. -/
theorem detects_of_direct_hull (hs : 0 < s) (hM : 0 < M) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hF : ∀ x ∈ window M, ‖F x‖ ≤ 1)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hU : ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M, F x ≠ 0 → V x = U x) :
    Detects s M δ τ F U := by
  obtain ⟨V,hV,he⟩ := hU
  have heq : finiteCorrelation (window M) F V = finiteCorrelation (window M) F U := by
    apply Finset.expect_congr rfl
    intro x hx
    by_cases h : F x = 0
    · simp [h]
    · rw [he x hx h]
  have hh := detects_hull hτ
    (fun W hW => detects_of_direct hs hM hδ hτ hF (hS W hW) (hd W hW)) hV
  unfold Detects at hh ⊢
  rwa [← heq]

end ArrayChowla.Direct
end

-- Chowla.Direct.Rows
/-! # From a mean of local words to the Gowers powers on rows -/

noncomputable section

open Finset OAI.Erdos3
open ArrayChowla.Extract ArrayChowla.Reverse
open scoped BigOperators

namespace ArrayChowla.Direct

variable {s N M P j : ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ} {T : Finset ℕ}

theorem window_expect (K : ℕ) (F : ℤ → ℂ) :
    (𝔼 x ∈ window K, F x) = 𝔼 y ∈ range K, F (y : ℤ) := by
  have he : window K = (range K).image (fun y : ℕ => (y : ℤ)) := by
    ext x
    rw [mem_Ico, mem_image]
    constructor
    · intro h
      exact ⟨x.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩
    · rintro ⟨y, hy, rfl⟩
      have := mem_range.mp hy
      omega
  rw [he, expect_image (show Set.InjOn (fun y : ℕ => (y : ℤ)) (range K) from
    fun _ _ _ _ h => Int.ofNat_injective h)]

/-- Exact normalization of the padded row expansion. -/
theorem split_correlation (hB : Supported N B) (hj : 0 < j) (hcover : N ≤ j * M)
    (U : ℤ → ℂ) :
    finiteCorrelation (window N) B U =
      ((j : ℂ) * M / N) * (𝔼 b ∈ range j, finiteCorrelation (window M)
        (fun y => B ((b : ℤ) + j * y)) (fun y => U ((b : ℤ) + j * y))) := by
  let F (x : ℕ) := B x * star (U x)
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun h => by
      have := (mem_Ico.mp h).2
      omega
    rw [show F x = B x * star (U x) from rfl, hB x hn, zero_mul]
  rw [finiteCorrelation, window_expect, split_starts hj hcover F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => ?_)
  rw [finiteCorrelation, window_expect]
  simp only [F, Nat.cast_add, Nat.cast_mul]

/-- A detector on each row yields a large mean of the row powers.
The padded length M need only cover every row and overcount the full
interval by a factor of at most two. -/
theorem rows_of_detects (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N)
    (hτ : 0 ≤ τ)
    (hd : ∀ j ∈ T, ∀ b ∈ range j, Detects s M δ τ
      (fun y => B ((b : ℤ) + j * y)) (fun y => C j ((b : ℤ) + j * y)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  let α := τ ^ (2 ^ s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  have hu (j) (h : j ∈ T) :
      α * ‖finiteCorrelation (window N) B (C j)‖ ≤
      2 * (α * δ + 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)) := by
    obtain ⟨hpos, hlo, hhi⟩ := hj j h
    have hfac : ‖(j : ℂ) * M / N‖ ≤ 2 := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr hN)]
      exact_mod_cast hhi
    rw [split_correlation hB hpos hlo, norm_mul, mul_left_comm]
    apply mul_le_mul hfac _ (by positivity) (by norm_num)
    apply (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K := ℂ)) hα).trans
    have hdj := hd j h
    unfold Detects at hdj
    have hr := expect_le_expect hdj
    rw [← mul_expect, expect_add_distrib, expect_const
      (show (range j).Nonempty from ⟨0, mem_range.mpr hpos⟩)] at hr
    exact hr
  rw [mean_corr] at hc
  have hmean := mul_le_mul_of_nonneg_left (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hmean
  have hh := hmean.trans (expect_le_expect hu)
  rw [← mul_expect, expect_add_distrib, expect_const hT] at hh
  change α * δ ≤ 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)
  linarith only [hh]

/-- Transfer from closed mixtures of local words. A witness may be
chosen separately on each progression and only needs to agree where
the row of B is nonzero. -/
theorem rows_of_direct_hull {S : Set (ℤ → ℂ)}
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, ∀ F : ℤ → ℂ, (∀ x ∈ window M, ‖F x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hC : ∀ j ∈ T, ∀ b ∈ range j, ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M,
      B ((b : ℤ) + j * x) ≠ 0 → V x = C j ((b : ℤ) + j * x))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ ?_ hc
  intro j h b hb
  exact detects_of_direct_hull hs hM hδ hτ (fun _ _ => hBu _) hS
    (fun V hV => hd V hV _ (fun _ _ => hBu _)) (hC j h b hb)

end ArrayChowla.Direct
end

-- Chowla.Swap.Moments
/-! # Prime divisor counts in the ordinary law

The finite count of multiples gives the pair covariance. Centering
the divisor count leaves only the diagonal in its second moment.
-/

noncomputable section

noncomputable section
open Filter Finset ArrayChowla.Law
open scoped Topology

namespace ArrayChowla.Swap

/-- Rounding error in the count of multiples. -/
lemma abs_sum_dvd_sub (N : ℕ) {d : ℕ} (hd : 0 < d) :
    |(∑ i ∈ range N, if d ∣ i + 1 then (1 : ℝ) else 0) - (N : ℝ) / d| ≤ 1 := by
  rw [sum_dvd]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hup : ((N / d : ℕ) : ℝ) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have hlo : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * d := by
    rw [add_mul, one_mul]
    exact_mod_cast Nat.lt_div_mul_add hd
  exact abs_le.mpr ⟨by linarith [(div_lt_iff₀ hd').mpr hlo],
    by linarith [(le_div_iff₀ hd').mpr hup]⟩

/-- The asymptotic density of multiples on an initial segment of length bX. -/
lemma tendsto_dvd (b : ℕ) {d : ℕ} (hd : 0 < d) :
    Tendsto (raw b (fun _ n => if d ∣ n then (1 : ℝ) else 0))
      atTop (𝓝 ((b : ℝ) * (d : ℝ)⁻¹)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun X => norm_nonneg _)) ?_
    tendsto_inv_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hx : (b : ℝ) * (d : ℝ)⁻¹ = (((b * X : ℕ) : ℝ) / d) / X := by
    rw [Nat.cast_mul, div_right_comm, mul_div_cancel_right₀ _ hX'.ne', div_eq_mul_inv]
  rw [Real.norm_eq_abs, raw, hx, ← sub_div, abs_div, Nat.abs_cast, ← one_div]
  exact div_le_div_of_nonneg_right (abs_sum_dvd_sub (b * X) hd) hX'.le

variable (u : Cut) (b : ℕ)

lemma bdd_dvd (d : ℕ) : Bdd fun _ n => if d ∣ n then (1 : ℝ) else 0 := by
  refine ⟨1, fun _ n => ?_⟩
  by_cases h : d ∣ n <;> simp [h]

lemma I_dvd {d : ℕ} (hd : 0 < d) :
    I u b (fun _ n => if d ∣ n then (1 : ℝ) else 0) = b * (d : ℝ)⁻¹ :=
  tendsto_nhds_unique (tendsto_I u b (bdd_dvd d)) ((tendsto_dvd b hd).mono_left u.large)

lemma I_dvd_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    I u b (fun _ n => (if p ∣ n then (1 : ℝ) else 0) * (if q ∣ n then 1 else 0)) =
    (b : ℝ) * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ +
      if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 := by
  by_cases h : p = q
  · subst q
    have he (n : ℕ) : (if p ∣ n then (1 : ℝ) else 0) * (if p ∣ n then 1 else 0) =
        if p ∣ n then (1 : ℝ) else 0 := by split <;> simp
    simp only [he, I_dvd u b hp.pos, ↓reduceIte]
    ring
  · have he : raw b (fun _ n => (if p ∣ n then (1 : ℝ) else 0) *
        (if q ∣ n then 1 else 0)) = raw b (fun _ n => if p * q ∣ n then (1 : ℝ) else 0) := by
      funext X
      simp only [raw, sum_dvd_pair (b * X) hp hq h, sum_dvd]
    rw [ite_eq_right h, add_zero, I, he, ← I, I_dvd u b (Nat.mul_pos hp.pos hq.pos),
      Nat.cast_mul, mul_inv, mul_assoc]

/-- Covariance vanishes for distinct prime labels. -/
lemma I_dvd_cov {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    I u b (fun _ n => ((if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹) *
      ((if q ∣ n then 1 else 0) - (q : ℝ)⁻¹)) =
      if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 := by
  have he (x y a c : ℝ) : (x - a) * (y - c) = x*y - x*c - a*y + a*c := by ring
  have xp := bdd_dvd p
  have xq := bdd_dvd q
  have ap := bdd_const ((p : ℝ)⁻¹)
  have aq := bdd_const ((q : ℝ)⁻¹)
  simp only [he]
  rw [I_add u b (((xp.mul xq).sub (xp.mul aq)).sub (ap.mul xq)) (ap.mul aq),
    I_sub u b ((xp.mul xq).sub (xp.mul aq)) (ap.mul xq),
    I_sub u b (xp.mul xq) (xp.mul aq), I_dvd_pair u b hp hq,
    I_mul_const u b xp, I_const_mul u b _ xq, I_dvd u b hp.pos, I_dvd u b hq.pos,
    I_const]
  ring

lemma bdd_dvd_count (a : Finset ℕ) :
    Bdd fun _ n => ∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0 :=
  bdd_sum a (fun p _ n => if p ∣ n then (1 : ℝ) else 0) (fun p _ => bdd_dvd p)

/-- Exact variance of a finite count of distinct prime divisors. -/
theorem I_prime_variance (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => ((∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹))^2) =
      ∑ p ∈ a, (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) := by
  let F : ℕ → Obs := fun p _ n => (if p ∣ n then (1 : ℝ) else 0) - (p : ℝ)⁻¹
  have hf (p : ℕ) : Bdd (F p) := (bdd_dvd p).sub (bdd_const _)
  have hfg (p q : ℕ) : Bdd (fun X n => F p X n * F q X n) := (hf p).mul (hf q)
  simp only [← sum_sub_distrib, sq, sum_mul_sum]
  rw [I_sum u b a (fun p X n => ∑ q ∈ a, F p X n * F q X n)
    (fun p _ => bdd_sum a (fun q X n => F p X n * F q X n) (fun q _ => hfg p q))]
  refine sum_congr rfl fun p hp => ?_
  rw [I_sum u b a (fun q X n => F p X n * F q X n) (fun q _ => hfg p q)]
  calc
    _ = ∑ q ∈ a, if p = q then (b : ℝ) * ((p : ℝ)⁻¹ - ((p : ℝ)⁻¹)^2) else 0 :=
      sum_congr rfl fun q hq => I_dvd_cov u b (ha p hp) (ha q hq)
    _ = _ := by simp [hp, sq]

theorem I_prime_variance_le (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => ((∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹))^2) ≤ (b : ℝ) * (∑ p ∈ a, (p : ℝ)⁻¹) := by
  rw [I_prime_variance u b a ha, mul_sum]
  exact sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg b)

end ArrayChowla.Swap
end
end
