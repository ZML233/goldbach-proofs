import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C076OAI

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.Direct.Unit
/-! # Unit bounds on normalized Gowers norms -/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Direct

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Fintype B] [DecidableEq B]
  {φ : A →+ B} {Q : Finset A}

/-- Unit-bounded entries give a unit-bounded normalized Gowers power.
The interval or finite support may be empty. -/
theorem finiteSupportGowersNorm_pow_le_one_of_embedding
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ^ (2 ^ (j + 1)) ≤ 1 := by
  rw [finiteSupportGowersNorm_eq_restricted hφ, restrictedGowersNorm_imageExtension_pow hφ]
  let X := SupportedCube (j + 1) (Q : Set A)
  by_cases hX : Nat.card X = 0
  · rw [hX, Nat.cast_zero, div_zero]
    exact zero_le_one
  have hpos : (0 : ℝ) < Nat.card X := by exact_mod_cast Nat.pos_of_ne_zero hX
  rw [div_le_iff₀ hpos, one_mul]
  apply (Complex.re_le_norm _).trans
  unfold supportedCubeSum
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p : X, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      simp only [mixedCubeProduct, norm_prod, conjugationPower_norm]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun ω _ => hf _ (p.property ω))
    _ = _ := by simp [Nat.card_eq_fintype_card]

/-- The normalized Gowers norm of a one-bounded sequence is at most one. -/
theorem finiteSupportGowersNorm_le_one_of_embedding
    (hφ : ReflectsPairSums φ (Q : Set A)) (j : ℕ) (f : A → ℂ)
    (hf : ∀ x ∈ Q, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm (j + 1) Q f ≤ 1 := by
  apply le_of_pow_le_pow_left₀ (pow_ne_zero (j + 1) (by decide : (2 : ℕ) ≠ 0)) zero_le_one
  rw [one_pow]
  exact finiteSupportGowersNorm_pow_le_one_of_embedding hφ j f hf

end ArrayChowla.Direct
end

-- Chowla.Direct.Padding
/-! # From cyclic detection to detection on a cut interval

The correlation uses the uniform measure of the full interval even when
the test has a shorter support. Move the cut to the zero-extended input,
then remove it inside the cyclic Gowers norm.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Direct

variable {N M a b : ℕ} [NeZero N] [NeZero M]

/-- The only loss in the pairing is the density of the original interval
inside the padded group. The indicator is transferred to the first slot. -/
theorem norm_padded_correlation (hMN : M ≤ N) (hab : a ≤ b) (hb : b ≤ M)
    (v u : ℤ → ℂ) :
    ‖finiteCorrelation Finset.univ
      (fun y : ZMod N =>
        imageExtension (integerCyclicMap N) (Finset.Ico 0 (M : ℤ)) v y *
        finiteIndicator (cyclicInterval (a : ZMod N) (b - a)) y)
      (fun y => u y.val)‖ =
    ((M : ℝ) / N) * ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ := by
  let Q := Finset.Ico 0 (M : ℤ)
  let I := cyclicInterval (a : ZMod N) (b - a)
  let J := Finset.Ico (a : ℤ) (b : ℤ)
  let φ := integerCyclicMap N
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hpair : (𝔼 x ∈ Q, v x * (finiteIndicator I (φ x) * star (u (φ x).val))) =
      finiteCorrelation Q v (fun x => u x * finiteIndicator J x) := by
    apply Finset.expect_congr rfl
    intro x hx
    obtain ⟨hx0, hxm⟩ := Finset.mem_Ico.mp hx
    have hval : ((φ x).val : ℤ) = x := by
      change (((x : ZMod N).val : ℕ) : ℤ) = x
      rw [ZMod.val_intCast, Int.emod_eq_of_lt hx0 (by omega)]
    have hmem : φ x ∈ I ↔ x ∈ J := by
      rw [mem_cyclicInterval_representatives a b hab (hb.trans hMN), Finset.mem_Ico]
      omega
    rw [hval]
    by_cases hxJ : x ∈ J <;> simp [finiteIndicator, hmem, hxJ]
  have he := expect_imageExtension_mul φ Q hQ v
    (fun y => finiteIndicator I y * star (u y.val))
  rw [hpair, hcard, ZMod.card] at he
  unfold finiteCorrelation
  simp only [mul_assoc]
  rw [he, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  rfl

/-- Quantitative detector transfer for an arbitrary word. The loss in
the output is polynomial in the cyclic lower bound, with exponent
depending only on the Gowers order. -/
theorem interval_cut_of_cyclic (s : ℕ) (hMN : 2 * M ≤ N) (hab : a ≤ b) (hb : b ≤ M)
    (v u : ℤ → ℂ) (hv : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1)
    {ρ η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : ρ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖)
    (hdet : ∀ f : ZMod N → ℂ, (∀ y, ‖f y‖ ≤ 1) →
      ((M : ℝ) / N) * ρ ≤ ‖finiteCorrelation Finset.univ f (fun y => u y.val)‖ →
      η ≤ gowersNorm (s + 2) f) :
    (η / 2) ^ (2 ^ (s + 2) + 1) / 4 ≤
      finiteSupportGowersNorm (s + 2) (Finset.Ico 0 (M : ℤ)) v := by
  let Q := Finset.Ico 0 (M : ℤ)
  let I := cyclicInterval (a : ZMod N) (b - a)
  let φ := integerCyclicMap N
  let g := imageExtension φ Q v
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums N 0 M (by omega)
  have hg (y : ZMod N) : ‖g y‖ ≤ 1 := imageExtension_norm_le_one φ Q v hφ.injOn hv y
  have hcut : η ≤ gowersNorm (s + 2) (fun y => g y * finiteIndicator I y) := by
    apply hdet
    · intro y
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one I y)).trans (hg y)
    · rw [norm_padded_correlation (by omega : M ≤ N) hab hb v u]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
  exact (gowersNorm_transfer_cyclicInterval s g hg (a : ZMod N) (b - a) hη hη1 hcut).trans
    (gowersNorm_imageExtension_le_finiteSupport (s + 1) φ Q hQ hφ v)

end ArrayChowla.Direct
end

-- Chowla.Direct.Transfer
/-! # A uniform quantitative bound for the interval detector -/

noncomputable section

open OAI.Erdos3

namespace ArrayChowla.Direct

/-- A test for which one has a cyclic Gowers lower bound. The extra
eight units in the input budget cover the density lost by padding. -/
def CyclicWitness (d c : ℕ) (p : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ (N : ℕ) [NeZero N] (f : ZMod N → ℂ), (∀ x, ‖f x‖ ≤ 1) →
    Real.exp (-(p + 8)) ≤ ‖finiteCorrelation Finset.univ f (fun x => u x.val)‖ →
    Real.exp (-((p + 8 + c) ^ c)) ≤ gowersNorm (d + 1) f

private theorem padded_threshold (M : ℕ) [NeZero M] (p : ℝ) :
    Real.exp (-(p + 8)) ≤ ((M : ℝ) / ((2 * M : ℕ) : ℝ)) * Real.exp (-p) := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  calc
    _ = Real.exp (-p - 8) := by congr 1; ring
    _ ≤ Real.exp (-p) / 8 := exp_sub_eight_le_eighth_exp _
    _ ≤ Real.exp (-p) / 2 := by gcongr; norm_num
    _ = _ := by push_cast; field_simp

private theorem cutoff_threshold (s c : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    Real.exp (-cyclicCutoffBudget s c p) ≤ Real.exp (-((p + 8 + c) ^ c)) := by
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  have hfac : (1 : ℝ) ≤ ((2 ^ (s + 2) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_two_pow
  unfold cyclicCutoffBudget
  exact (le_mul_of_one_le_left (by positivity) hfac).trans (le_add_of_nonneg_left (by positivity))

/-- Degree at least one is essential for removing an interval cutoff.
The resulting exponent is uniform in the test, the cut, and the length. -/
theorem exists_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨C, hC, hbound⟩ := exists_cyclicDetectionBudget_bound s c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu M _ a b hab hb v hv hc
  refine (Real.exp_le_exp.mpr (neg_le_neg (hbound p hp))).trans
    ((cyclic_transfer_exponential s c p).trans ?_)
  apply interval_cut_of_cyclic s (le_refl (2 * M)) hab hb v u hv (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (cyclicCutoffBudget_nonneg s c hp))) hc
  intro f hf h
  exact (cutoff_threshold s c hp).trans (hu (2 * M) f hf ((padded_threshold M p).trans h))

end ArrayChowla.Direct
end

-- Chowla.Direct.Moments
/-! # Controlling discarded entries by high moments

This comparison permits a large pointwise input in a direct test when
its values above the chosen truncation level have a small moment.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Direct

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A moment bound without any supremum assumption. -/
theorem norm_gowersMoment_le_moment (s : ℕ) (v : G → ℂ) :
    ‖gowersMoment s v‖ ≤ 𝔼 x, ‖v x‖ ^ (2 ^ s) := by
  induction s generalizing v with
  | zero =>
    simp only [gowersMoment, pow_zero, pow_one]
    exact RCLike.norm_expect_le (K := ℂ)
  | succ s ih =>
    let a (x : G) := ‖v x‖ ^ (2 ^ s)
    have hstep (h : G) : (𝔼 x, a x * a (x + h)) ≤ 𝔼 x, a x ^ 2 := by
      have he : (𝔼 x, a (x + h) ^ 2) = 𝔼 x, a x ^ 2 :=
        Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
      have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ a (fun x => a (x + h))
      rw [he, ← pow_two] at hcs
      exact le_of_sq_le_sq hcs (Finset.expect_nonneg fun x _ => sq_nonneg (a x))
    calc
      _ ≤ 𝔼 h, ‖gowersMoment s (multiplicativeDerivative v h)‖ :=
        RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _h : G, 𝔼 x, a x ^ 2 := by
        apply Finset.expect_le_expect
        intro h _
        apply (ih _).trans
        simpa only [a, multiplicativeDerivative, norm_mul, norm_star, mul_pow] using hstep h
      _ = _ := by simp only [a, Fintype.expect_const, pow_succ (2 : ℕ) s, pow_mul]

theorem gowersNorm_pow_le_moment (s : ℕ) (v : G → ℂ) :
    gowersNorm (s + 1) v ^ (2 ^ (s + 1)) ≤ 𝔼 x, ‖v x‖ ^ (2 ^ (s + 1)) := by
  rw [gowersNorm_pow, ← norm_gowersMoment]
  exact norm_gowersMoment_le_moment _ v

/-- An embedding into a larger group preserves unnormalized moments. -/
theorem sum_imageExtension_norm_pow {A : Type*} [AddCommGroup A]
    [DecidableEq G] (φ : A →+ G) (Q : Finset A) (hφ : Set.InjOn φ (Q : Set A))
    (v : A → ℂ) {k : ℕ} (hk : k ≠ 0) :
    ∑ y, ‖imageExtension φ Q v y‖ ^ k = ∑ x ∈ Q, ‖v x‖ ^ k := by
  calc
    _ = ∑ y ∈ Q.image φ, ‖imageExtension φ Q v y‖ ^ k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      rw [imageExtension_eq_zero v (by simpa using hy), norm_zero, zero_pow hk]
    _ = _ := by
      rw [Finset.sum_image hφ]
      exact Finset.sum_congr rfl fun x hx => by rw [imageExtension_apply hφ _ hx]

/-- Uniformly over all positive interval lengths, the normalized Gowers
norm is at most twice the normalized moment norm. -/
theorem finiteSupportGowersNorm_le_of_moment (s : ℕ) {M : ℕ} [NeZero M] (v : ℤ → ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (h : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1))) ≤ η ^ (2 ^ (s + 1))) :
    finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤ 2 * η := by
  let Q := Finset.Ico 0 (M : ℤ)
  let φ := integerCyclicMap (2 * M)
  let k := 2 ^ (s + 1)
  have hk : k ≠ 0 := pow_ne_zero _ (by decide)
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  have hp : (𝔼 y, ‖imageExtension φ Q v y‖ ^ k) ≤ η ^ k := by
    refine le_trans ?_ h
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
      sum_imageExtension_norm_pow φ Q hφ.injOn v hk, ZMod.card]
    apply div_le_div_of_nonneg_left
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · exact_mod_cast hQ.card_pos
    · exact_mod_cast hcard.trans_le (by omega : M ≤ 2 * M)
  have hg := le_of_pow_le_pow_left₀ hk hη
    ((gowersNorm_pow_le_moment s (imageExtension φ Q v)).trans hp)
  have hden := (density_mul_finiteSupportGowersNorm_le s φ Q hQ hφ v).trans hg
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hratio : (Q.card : ℝ) / Fintype.card (ZMod (2 * M)) = 1 / 2 := by
    rw [hcard, ZMod.card]
    push_cast
    field_simp
  rw [hratio] at hden
  change finiteSupportGowersNorm (s + 1) Q v ≤ 2 * η
  linarith

end ArrayChowla.Direct
end

-- Chowla.Direct.Periodic
/-! # Periodic factors in the direct estimate

A mask on a residue class contracts the normalized interval Gowers norm.
Take a cyclic model with modulus divisible by the period and reflecting
all additive quadruples in the interval. The support normalization in
the model cancels, even for a very large modulus.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Direct

/-- A multiplier factoring through a finite quotient is bounded on
Gowers norms of order at least two, with cost at most its ℓ¹ norm. -/
theorem gowersNorm_mul_pullback {G K : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup K] [Fintype K] [DecidableEq K]
    (s : ℕ) (φ : G →+ K) (w : K → ℂ) (f : G → ℂ) :
    gowersNorm (s + 2) (fun x => f x * w (φ x)) ≤
      (∑ a, ‖w a‖) * gowersNorm (s + 2) f := by
  let g (a : K) (x : G) := w a * (f x * finiteIndicator {a} (φ x))
  have he : (fun x => f x * w (φ x)) = (fun x => ∑ a, g a x) := by
    funext x
    rw [Finset.sum_eq_single (φ x)]
    · simp [g, finiteIndicator, mul_comm]
    · intro a _ h
      simp [g, finiteIndicator, Ne.symm h]
    · simp
  rw [he, Finset.sum_mul]
  apply (gowersNorm_sum (s + 1) g).trans
  apply Finset.sum_le_sum
  intro a _
  unfold g
  rw [gowersNorm_const_mul]
  exact mul_le_mul_of_nonneg_left (gowersNorm_mul_fiber s φ a f) (norm_nonneg _)

/-- Periodic multiplication on the integers. The embedding has no effect
on the normalized estimate, so the interval can have any length. -/
theorem finiteSupportGowersNorm_mul_periodic (s : ℕ) {q : ℕ} [NeZero q]
    (w : ZMod q → ℂ) (v : ℤ → ℂ) (a b : ℤ) :
    finiteSupportGowersNorm (s + 2) (Finset.Ico a b)
      (fun x => v x * w (x : ZMod q)) ≤
      (∑ j, ‖w j‖) * finiteSupportGowersNorm (s + 2) (Finset.Ico a b) v := by
  let M := 2 * (b - a).toNat + 1
  have hM : 0 < M := Nat.succ_pos _
  let N := M * q
  have hN : M ≤ N := Nat.le_mul_of_pos_right M (NeZero.pos q)
  let : NeZero N := ⟨(hM.trans_le hN).ne'⟩
  let φ := integerCyclicMap N
  let ψ := (ZMod.castHom (dvd_mul_left q M) (ZMod q)).toAddMonoidHom
  let I := Finset.Ico a b
  have hφ : ReflectsPairSums φ (I : Set ℤ) :=
    integerInterval_reflectsPairSums N a b (by unfold M at hN; omega)
  have he : imageExtension φ I (fun x => v x * w (x : ZMod q)) =
      fun y => imageExtension φ I v y * w (ψ y) := by
    funext y
    by_cases hy : y ∈ φ '' (I : Set ℤ)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
      have hcast : ψ (φ x) = (x : ZMod q) := by
        change (ZMod.castHom (dvd_mul_left q M) (ZMod q)) (x : ZMod N) = _
        rw [map_intCast]
      rw [hcast]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, zero_mul]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (gowersNorm_mul_pullback s ψ w _)
    (gowersNorm_nonneg (s + 1) _)

/-- Interval detection with a periodic weight. A bound by exp(B) on
the sum of the absolute weights costs B in the final exponent.
For a single residue class one can take B = 0. -/
theorem exists_periodic_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨C, hC, htr⟩ := exists_cut_transfer d hd c
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  refine ⟨C, hC, ?_⟩
  intro p hp u hu q _ w B hw hB M _ a b hab hb v hv hc
  let g : ℤ → ℂ := fun x => v x * star (w (x : ZMod q))
  have hg (x) (hx : x ∈ Finset.Ico 0 (M : ℤ)) : ‖g x‖ ≤ 1 := by
    dsimp only [g]
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hv x hx)
  have hcorr : Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g
      (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ := by
    simpa only [g, finiteCorrelation, star_mul, mul_assoc] using hc
  have hdet := htr p hp u hu M a b hab hb g hg hcorr
  have hnorm := finiteSupportGowersNorm_mul_periodic s (fun j => star (w j)) v 0 M
  simp only [norm_star] at hnorm
  have hn : 0 ≤ finiteSupportGowersNorm (s + 2) (Finset.Ico 0 (M : ℤ)) v := by
    rw [finiteSupportGowersNorm_eq_restricted
      (integerInterval_reflectsPairSums (2 * M) 0 M (by omega))]
    exact restrictedGowersNorm_nonneg (s + 1) _ _
  rw [show -((p + C) ^ C + B) = -(p + C) ^ C - B by ring,
    Real.exp_sub, div_le_iff₀ (Real.exp_pos _), mul_comm]
  exact hdet.trans (hnorm.trans (mul_le_mul_of_nonneg_right hB hn))

end ArrayChowla.Direct
end

-- Chowla.Direct.Truncation
/-! # A direct estimate under a high moment hypothesis

A bounded-input detector can be applied to a truncated and rescaled
input. A single higher moment controls both the error in the correlation
and the error in the normalized Gowers norm.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Direct

/-- Scalar homogeneity with the supported-cube normalization. -/
theorem finiteSupportGowersNorm_const_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype B] [DecidableEq B] {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (s : ℕ) (c : ℂ) (v : A → ℂ) :
    finiteSupportGowersNorm (s + 1) Q (fun x => c * v x) =
      ‖c‖ * finiteSupportGowersNorm (s + 1) Q v := by
  have he : imageExtension φ Q (fun x => c * v x) = fun y => c * imageExtension φ Q v y := by
    funext y
    by_cases hy : y ∈ φ '' (Q : Set A)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, mul_zero]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, gowersNorm_const_mul, mul_div_assoc]

/-- Signed correction which deletes all entries of modulus greater
than the cap. -/
noncomputable def correction (A : ℝ) (v : ℤ → ℂ) (x : ℤ) :=
  if ‖v x‖ ≤ A then 0 else -v x

theorem correction_moment {A R : ℝ} (hA : 1 ≤ A) (Q : Finset ℤ) (v : ℤ → ℂ)
    {k D : ℕ} (hm : (𝔼 x ∈ Q, ‖v x‖ ^ (D + k)) ≤ R * A ^ k)
    {j : ℕ} (hj : j ≠ 0) (hjD : j ≤ D) :
    (𝔼 x ∈ Q, ‖correction A v x‖ ^ j) ≤ R := by
  have hpos : 0 < A := zero_lt_one.trans_le hA
  apply le_of_mul_le_mul_right _ (pow_pos hpos k)
  rw [Finset.expect_mul]
  apply le_trans _ hm
  apply Finset.expect_le_expect
  intro x _
  unfold correction
  split_ifs with hx
  · rw [norm_zero, zero_pow hj, zero_mul]
    positivity
  · rw [norm_neg, pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (hA.trans ((lt_of_not_ge hx).le)) hjD)
      (pow_le_pow_left₀ hpos.le ((lt_of_not_ge hx).le) k) (by positivity) (by positivity)

/-- Transfer a bounded detector to inputs controlled only in a higher
moment. The final error is independent of the length. -/
theorem detector_of_moment (s : ℕ) {M : ℕ} [NeZero M] (u v : ℤ → ℂ)
    {A ε δ η : ℝ} {k : ℕ} (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hu : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖u x‖ ≤ 1)
    (hm : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1) + k)) ≤
      ε ^ (2 ^ (s + 1)) * A ^ k)
    (hc : A * δ + ε ^ (2 ^ (s + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v u‖)
    (hdet : ∀ g : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖g x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g u‖ →
      η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) g) :
    A * η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  let Q := Finset.Ico 0 (M : ℤ)
  let t := correction A v
  let f (x : ℤ) := v x + t x
  let g (x : ℤ) := (A : ℂ)⁻¹ * f x
  have hpos : 0 < A := zero_lt_one.trans_le hA
  have hscale : ‖(A : ℂ)⁻¹‖ = A⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hg (x) (_hx : x ∈ Q) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_mul, hscale, inv_mul_le_iff₀ hpos, mul_one]
    unfold f t correction
    split_ifs with h
    · simpa using h
    · simpa using hpos.le
  have ht : ‖finiteCorrelation Q t u‖ ≤ ε ^ (2 ^ (s + 1)) := by
    have h1 := correction_moment hA Q v hm (one_ne_zero : (1 : ℕ) ≠ 0) Nat.one_le_two_pow
    simp only [pow_one] at h1
    apply le_trans _ h1
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu x hx)
  have he : finiteCorrelation Q v u = finiteCorrelation Q f u - finiteCorrelation Q t u := by
    simp only [finiteCorrelation, f, add_mul, Finset.expect_add_distrib, add_sub_cancel_right]
  have hc' : δ ≤ ‖finiteCorrelation Q g u‖ := by
    have hcg : finiteCorrelation Q g u = (A : ℂ)⁻¹ * finiteCorrelation Q f u := by
      simp only [finiteCorrelation, g, mul_assoc, Finset.mul_expect]
    rw [hcg, norm_mul, hscale, le_inv_mul_iff₀ hpos]
    rw [he] at hc
    linarith [norm_sub_le (finiteCorrelation Q f u) (finiteCorrelation Q t u)]
  have hdet' := hdet g hg hc'
  have hφ := integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  rw [finiteSupportGowersNorm_const_mul hφ s (A : ℂ)⁻¹ f, hscale, le_inv_mul_iff₀ hpos] at hdet'
  have ht' : finiteSupportGowersNorm (s + 1) Q t ≤ 2 * ε :=
    finiteSupportGowersNorm_le_of_moment s t hε
      (correction_moment hA Q v hm (pow_ne_zero _ (by decide)) le_rfl)
  exact hdet'.trans ((finiteSupportGowersNorm_add_of_embedding hφ s v t).trans
    (add_le_add le_rfl ht'))

end ArrayChowla.Direct
end

-- Chowla.Direct.Weighted
/-! # A detector with periodic weights and high moments

This variant is useful when the tested sequence is an unbounded
sieve weight. The cap, moment, and tolerance may all vary with the
length. The detector exponent is independent of these parameters.
-/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Direct

/-- Take a periodic and interval cut of the test, and truncate the input
using one higher moment. This result also applies when the period is
longer than the interval. -/
theorem exists_weighted_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      A * Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  obtain ⟨C, hC, hdet⟩ := exists_periodic_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB M _ a b hab hb v A ε k hA hε hm hc
  refine detector_of_moment d _ v hA hε ?_ hm hc (hdet p hp u hu q w B hw hB M a b hab hb)
  intro x _
  rw [norm_mul, norm_mul]
  apply (mul_le_of_le_one_right (by positivity) (hw _)).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hunit x)

end ArrayChowla.Direct
end

-- Chowla.Direct.Cyclic
/-! # Using a high-moment detector with an ambient cyclic cube estimate -/

noncomputable section

open OAI.Erdos3
open scoped BigOperators

namespace ArrayChowla.Direct

variable {D M : ℕ} [NeZero D] [NeZero M]

/-- Zero extension via canonical nonnegative representatives. -/
noncomputable def padded (D M : ℕ) (v : ℤ → ℂ) (x : ZMod D) : ℂ :=
  if x.val < M then v (x.val : ℤ) else 0

omit [NeZero M] in
theorem padded_eq_imageExtension (hMD : 2 * M ≤ D) (v : ℤ → ℂ) :
    padded D M v = imageExtension (integerCyclicMap D) (Finset.Ico 0 (M : ℤ)) v := by
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  have hv (y : ℤ) (hy : y ∈ Finset.Ico 0 (M : ℤ)) :
      (((integerCyclicMap D y).val : ℕ) : ℤ) = y := by
    obtain ⟨hy0, hyM⟩ := Finset.mem_Ico.mp hy
    change (((y : ZMod D).val : ℕ) : ℤ) = y
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hy0 (by omega)]
  funext x
  by_cases h : x.val < M
  · have hx : (x.val : ℤ) ∈ Finset.Ico 0 (M : ℤ) := Finset.mem_Ico.mpr (by omega)
    have he := imageExtension_apply hφ.injOn v hx
    have he' : integerCyclicMap D (x.val : ℤ) = x := by
      change ((x.val : ℤ) : ZMod D) = x
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [he'] at he
    rw [padded, ite_eq_left h, he]
  · rw [padded, ite_eq_right h]
    symm
    apply imageExtension_eq_zero
    rintro ⟨y,hy,rfl⟩
    have := hv y hy
    have := (Finset.mem_Ico.mp hy).2
    omega

/-- Comparison with a cube average on any sufficiently large cyclic group. -/
theorem density_mul_norm_le_padded (hMD : 2 * M ≤ D) (s : ℕ) (v : ℤ → ℂ) :
    ((M : ℝ) / D) * finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤
      gowersNorm (s + 1) (padded D M v) := by
  rw [padded_eq_imageExtension hMD]
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  simpa using density_mul_finiteSupportGowersNorm_le s _ _ hQ hφ v

/-- The weighted direct proof can end with a cyclic Gowers norm.
No compatibility between the period q and the modulus D is required. -/
theorem exists_weighted_cyclic_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (D M : ℕ) [NeZero D] [NeZero M] (a b : ℕ), 2 * M ≤ D → a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      ((M : ℝ) / D) * (A * Real.exp (-((p + C) ^ C + B)) - 2 * ε) ≤
        gowersNorm (d + 1) (padded D M v) := by
  obtain ⟨C, hC, hdet⟩ := exists_weighted_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB D M _ _ a b hMD hab hb v A ε k hA hε hm hc
  have hh := hdet p hp u hu hunit q w B hw hB M a b hab hb v A ε k hA hε hm hc
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh)
    (by positivity : 0 ≤ (M : ℝ) / D)).trans (density_mul_norm_le_padded hMD d v)

end ArrayChowla.Direct
end

-- Chowla.Direct.Niltest
/-! # Direct estimate for a nilsequence on a subinterval

This is the interval-cut direct estimate of Appendix A.8 for the
rational filtered nilmanifolds in the Progressions library. It uses the
library's cyclic niltest detector, with the cut removed by the preceding
transfer theorem. The estimate is uniform in the dimension, the
polynomial orbit, and the location of the cut.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct

/-- A correlation of size at least exp(−p) with an interval-cut niltest
of degree s and log-complexity at most p gives a quantitative lower
bound for the normalized Gowers norm of order s + 1. -/
theorem exists_cut_niltest_detection.{u} (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → ∀ w : Fin 1 → ℕ, (∀ i, 0 < w i) →
      ∀ T : D.Niltest w, T.ComplexityLE p →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => T.eval (fun _ => x) * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨c, _, hdet⟩ := exists_cyclicNiltestDetection.{u} s
  obtain ⟨C, hC, htransfer⟩ := exists_cut_transfer s hs c
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp w hw T hT
  apply htransfer p hp (fun x => T.eval (fun _ => x))
  exact hdet D (p + 8) (by linarith) w hw T (hT.mono (by linarith))

end ArrayChowla.Direct
end

-- Chowla.Direct.Observable
/-! # Freezing a bounded equicontinuous family

At each fixed tolerance we retain actual observables from a compact
model. This keeps all their Lipschitz and pointwise bounds.
-/

noncomputable section

open Finset
open scoped Classical

namespace ArrayChowla.Direct

/-- One representative of every occupied label, allowing an empty domain. -/
theorem finite_representatives {X Y : Type*} [Fintype Y] (label : X → Y) :
    ∃ D : Finset X, D.card ≤ Fintype.card Y ∧ ∀ x, ∃ z ∈ D, label z = label x := by
  choose f hf using fun y : Set.range label => y.property
  refine ⟨univ.image f, ?_, fun x => ?_⟩
  · exact card_image_le.trans (by
      rw [card_univ]
      exact Fintype.card_subtype_le _)
  · exact ⟨f ⟨_,x,rfl⟩, mem_image_of_mem _ (mem_univ _), hf ⟨_,x,rfl⟩⟩

/-- The closed unit disk admits a finite labeling with mesh η/2. -/
theorem disk_labels {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 9 / η ∧
      ∃ label : {z : ℂ // ‖z‖ ≤ 1} → Fin n × Fin n,
        ∀ x y, label x = label y → ‖x.val - y.val‖ ≤ η / 2 := by
  let r := η / 4
  have hr : 0 < r := by unfold r; positivity
  let n := ⌊2 / r⌋₊ + 1
  have hn : (n : ℝ) ≤ 9 / η := by
    dsimp only [n]
    rw [Nat.cast_add, Nat.cast_one]
    refine (add_le_add_left (Nat.floor_le (by positivity : 0 ≤ 2 / r)) 1).trans ?_
    unfold r
    field_simp
    linarith
  let f (x : ℝ) (hx : |x| ≤ 1) : Fin n :=
    ⟨⌊(x + 1) / r⌋₊, Nat.lt_succ_of_le (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hr.le))⟩
  have hstep (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (he : f x hx = f y hy) :
      |x - y| ≤ r := by
    have hb (z : ℝ) (hz : |z| ≤ 1) :
        (f z hz : ℝ) * r ≤ z + 1 ∧ z + 1 < ((f z hz : ℝ) + 1) * r :=
      ⟨(le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hz).1]) hr.le)),
        (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one _)⟩
    have h₁ := hb x hx
    have h₂ := hb y hy
    rw [he] at h₁
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let tag (z : {z : ℂ // ‖z‖ ≤ 1}) :=
    (f z.val.re ((Complex.abs_re_le_norm _).trans z.property),
      f z.val.im ((Complex.abs_im_le_norm _).trans z.property))
  refine ⟨n, Nat.succ_pos _, hn, tag, ?_⟩
  intro x y he
  have h₁ := hstep x.val.re y.val.re
    ((Complex.abs_re_le_norm _).trans x.property) ((Complex.abs_re_le_norm _).trans y.property) (congrArg Prod.fst he)
  have h₂ := hstep x.val.im y.val.im
    ((Complex.abs_im_le_norm _).trans x.property) ((Complex.abs_im_le_norm _).trans y.property) (congrArg Prod.snd he)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  exact (add_le_add h₁ h₂).trans_eq (by unfold r; ring)

/-- A fixed finite family suffices at any fixed positive tolerance. -/
theorem finite_observables {X A : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (F : A → X → ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hunit : ∀ a x, ‖F a x‖ ≤ 1)
    (hlip : ∀ a x y, ‖F a x - F a y‖ ≤ K * dist x y)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ D : Finset A, ∀ a, ∃ b ∈ D, ∀ x, ‖F a x - F b x‖ ≤ η := by
  let r := η / (4 * (K + 1))
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨S,_,hfin,hcov⟩ := finite_cover_balls_of_compact (X := X) isCompact_univ hr
  let : Fintype S := hfin.fintype
  obtain ⟨n,_,_,lab,hlabel⟩ := disk_labels hη hη1
  let tag (a : A) (y : S) := lab ⟨F a y.val, hunit a y.val⟩
  obtain ⟨D,_,hD⟩ := finite_representatives tag
  refine ⟨D, fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := hD a
  refine ⟨b,hb,fun x => ?_⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  have ht : ∀ i, ‖F i x - F i y‖ ≤ η / 4 := by
    intro i
    refine (hlip i x y).trans ?_
    have hdist : dist x y < η / (4 * (K + 1)) := Metric.mem_ball.mp hxy
    have hh := (lt_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp hdist
    linarith [dist_nonneg (x := x) (y := y)]
  have hh : ‖F a y - F b y‖ ≤ η / 2 :=
    hlabel ⟨_,hunit a y⟩ ⟨_,hunit b y⟩ (congrFun he.symm ⟨y,hy⟩)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F a y) _).trans
  have hlast := norm_sub_le_norm_sub_add_norm_sub (F a y) (F b y) (F b x)
  rw [norm_sub_rev (F b y)] at hlast
  linarith [ht a, ht b]

end ArrayChowla.Direct
end

-- Chowla.Direct.Geometry
/-! # Bounded one-variable tests on a bundled rational nilmanifold

Dimensions and Lie algebras are allowed to vary across models. The
ambient topology and all instances are the ones used by the intrinsic
inverse theorem, so a test can be passed through without recoding its
orbit.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct

/-- A rational filtered nilmanifold with its own ambient Lie algebra. -/
structure Geometry (s d : ℕ) where
  L : Type
  [lie : LieRing L]
  [algebra : LieAlgebra ℚ L]
  [topology : TopologicalSpace (ℝ ⊗[ℚ] L)]
  [topologicalAdd : IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [continuousSMul : ContinuousSMul ℝ (ℝ ⊗[ℚ] L)]
  [hausdorff : T2Space (ℝ ⊗[ℚ] L)]
  model : RationalFilteredNilmanifold L s d

instance instGeometryLie {s d : ℕ} (B : Geometry s d) :
    LieRing B.L := B.lie

instance instGeometryAlgebra {s d : ℕ} (B : Geometry s d) :
    LieAlgebra ℚ B.L := B.algebra

instance instGeometryTopology {s d : ℕ} (B : Geometry s d) :
    TopologicalSpace (ℝ ⊗[ℚ] B.L) := B.topology

instance instGeometryTopologicaladd {s d : ℕ} (B : Geometry s d) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] B.L) := B.topologicalAdd

instance instGeometryContinuoussmul {s d : ℕ} (B : Geometry s d) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] B.L) := B.continuousSMul

instance instGeometryHausdorff {s d : ℕ} (B : Geometry s d) :
    T2Space (ℝ ⊗[ℚ] B.L) := B.hausdorff

/-- A one-variable polynomial orbit tested against a function of
supremum norm at most one and prescribed log-complexity budget. -/
def NativeWord (s : ℕ) (q : ℝ) (u : ℤ → ℂ) : Prop :=
  ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Unit => 1),
    T.ComplexityLE q ∧ T.normBound ≤ 1 ∧ (fun x : ℤ => T.eval (fun _ => x)) = u

namespace NativeWord

variable {s : ℕ} {q q' : ℝ} {u : ℤ → ℂ}

theorem bound (hu : NativeWord s q u) (x : ℤ) : ‖u x‖ ≤ 1 := by
  obtain ⟨_,_,T,_,hT,rfl⟩ := hu
  exact (T.norm_eval_le _).trans (by exact_mod_cast hT)

theorem mono (hu : NativeWord s q u) (hq : q ≤ q') : NativeWord s q' u := by
  obtain ⟨d,D,T,hT,hb,he⟩ := hu
  exact ⟨d,D,T,hT.mono hq,hb,he⟩

end NativeWord

namespace Geometry

variable {s d : ℕ} (D : Geometry s d)

/-- The original orbit stored in the observable is immaterial. It is
kept only to make the complexity predicate literal. -/
abbrev Observable (q : ℝ) :=
  {T : D.model.Niltest (fun _ : Unit => 1) // T.ComplexityLE q ∧ T.normBound ≤ 1}

abbrev Orbit := D.model.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)

variable {D} {q : ℝ}

def retest (a : D.Observable q) (g : D.Orbit) :
    D.model.Niltest (fun _ : Unit => 1) :=
  {a.val with orbit := g}

noncomputable def word (a : D.Observable q) (g : D.Orbit) (n : ℤ) : ℂ :=
  (retest a g).eval (fun _ => n)

theorem intrinsic_word (a : D.Observable q) (g : D.Orbit) :
    NativeWord s q (word a g) :=
  ⟨d,D,retest a g,a.property.1,a.property.2,rfl⟩

theorem word_bound (a : D.Observable q) (g : D.Orbit) (n : ℤ) :
    ‖word a g n‖ ≤ 1 := (intrinsic_word a g).bound n

end Geometry
end ArrayChowla.Direct
end

-- Chowla.Direct.GeometricFreeze
/-! # Freezing the observable on one intrinsic model -/

noncomputable section

open OAI.Erdos3 Real
open scoped TensorProduct

namespace ArrayChowla.Direct.Geometry

variable {s d : ℕ} (D : Geometry s d) (q : ℝ)

/-- The finite set of actual observables approximates uniformly at
every group point, hence along every polynomial orbit simultaneously. -/
theorem freeze (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : Finset (D.Observable q),
      ∀ a : D.Observable q, ∃ b ∈ S, ∀ g n, ‖word a g n - word b g n‖ ≤ ε := by
  let := D.model.metricSpace
  let F (a : D.Observable q) := a.val.observable
  have hunit (a : D.Observable q) (x : D.model.Space) : ‖F a x‖ ≤ 1 :=
    (a.val.norm_le x).trans (by exact_mod_cast a.property.2)
  have hlip (a : D.Observable q) (x y : D.model.Space) :
      ‖F a x - F a y‖ ≤ exp q * dist x y := by
    rw [← dist_eq_norm]
    have hb := RationalFilteredNilmanifold.Niltest.observable_budget a.property.1
    have hK : (a.val.lipBound : ℝ) ≤ exp q :=
      (le_add_of_nonneg_left (by positivity)).trans hb
    exact (a.val.lipschitz.dist_le_mul x y).trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
  obtain ⟨S,hS⟩ := @finite_observables D.model.Space (D.Observable q)
    D.model.metricSpace.toPseudoMetricSpace D.model.space_compact F (exp q)
    (exp_pos _).le hunit hlip ε hε hε1
  refine ⟨S, fun a => ?_⟩
  obtain ⟨b,hb,he⟩ := hS a
  exact ⟨b,hb,fun g n => he (QuotientGroup.mk
    (D.model.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => n) g))⟩

end ArrayChowla.Direct.Geometry
end

-- Chowla.Direct.Roster
/-! # A finite list of models with controlled geometry -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct

/-- A grid lattice makes the lattice itself recoverable from its scale
and the rational coordinate arrays of the space. -/
structure Grid (s d : ℕ) (q : ℝ) where
  base : Geometry s d
  budget : base.model.GeometryComplexityLE q
  lattice : bchSubgroupCoordinates base.model.basis base.model.lattice =
    scaledIntegerGrid base.model.grid

/-- The grid lattice is recorded explicitly because the rational
bracket and layer arrays alone would not determine it. -/
structure Roster (s : ℕ) (q : ℝ) where
  I : Type 1
  [fin : Fintype I]
  dim : I → ℕ
  space : ∀ i, Geometry s (dim i)
  bound : ∀ i, (space i).model.GeometryComplexityLE q
  grid : ∀ i, bchSubgroupCoordinates (space i).model.basis (space i).model.lattice =
    scaledIntegerGrid (space i).model.grid

instance instRosterFin {s : ℕ} {q : ℝ} (B : Roster s q) : Fintype B.I := B.fin

namespace Roster

variable {s : ℕ} {q : ℝ} (B : Roster s q)

/-- Exact realization on a member of the list, before any observables
are frozen. -/
def Realizes (u : ℤ → ℂ) : Prop :=
  ∃ i : B.I, ∃ a : (B.space i).Observable q, ∃ g : (B.space i).Orbit,
    Geometry.word a g = u

theorem Realizes.intrinsicWord {B : Roster s q} {u : ℤ → ℂ}
    (hu : B.Realizes u) : NativeWord s q u := by
  obtain ⟨i,a,g,rfl⟩ := hu
  exact Geometry.intrinsic_word a g

end Roster
end ArrayChowla.Direct
end

-- Chowla.Direct.Operations
/-! # Elementary operations preserving the intrinsic word budget -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct.NativeWord

variable {s : ℕ} {p : ℝ} {u : ℤ → ℂ}

theorem conj (hu : NativeWord s p u) : NativeWord s p (fun x => star (u x)) := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  exact ⟨d,D,T.conjugate,hT,hb,rfl⟩

/-- On the progression where the input is integral, the rational
affine substitution agrees with the original integer word. -/
theorem rationalAffine (hu : NativeWord s p u) (a b c : ℤ) (hc : c ≠ 0) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∀ x y : ℤ, c*y = a*x+b → v x = u y := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  let f (i : Unit) : MvPolynomial Unit ℚ :=
    MvPolynomial.C ((b:ℚ) / c) + MvPolynomial.C ((a:ℚ) / c) * MvPolynomial.X i
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
    apply Submodule.add_mem
    · exact weightedSupportLE_C _ _ _
    · simpa only [zero_add] using weightedSupportLE_mul
        (weightedSupportLE_C (fun _ : Unit => 1) 0 ((a:ℚ)/c)) (weightedSupportLE_X _ i)
  let F := D.model.filtration.realification
  let g := F.polynomialOrbitSubstitute f hf T.orbit
  let A : D.Observable p := ⟨T,hT,hb⟩
  refine ⟨Geometry.word A g,Geometry.intrinsic_word A g,?_⟩
  intro x y he
  refine congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => x) (fun _ => y) ?_)
  intro i
  have hc' : (c:ℚ) ≠ 0 := by exact_mod_cast hc
  have h : (c:ℚ)*y = (a:ℚ)*x+b := by exact_mod_cast he
  simp only [f, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_add, map_mul]
  change (b:ℚ) / c + (a:ℚ) / c * x = y
  field_simp
  linarith

theorem affine (hu : NativeWord s p u) (a b : ℤ) :
    NativeWord s p (fun x => u (a*x+b)) := by
  obtain ⟨v,hv,e⟩ := hu.rationalAffine a b 1 one_ne_zero
  have h : v = fun x => u (a*x+b) := funext fun x => e x _ (one_mul _)
  exact h ▸ hv

theorem phase (hu : NativeWord s p u) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    NativeWord s p (fun x => z * u x) := by
  obtain ⟨d,D,T,hT,hb,rfl⟩ := hu
  let S : D.model.Niltest (fun _ : Unit => 1) := {
    T with
    observable := fun x => z * T.observable x
    norm_le := fun x => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (T.norm_le x)
    lipschitz := by
      let := D.model.metricSpace
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm,← mul_sub,norm_mul,← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg hz).trans (T.lipschitz.dist_le_mul x y) }
  exact ⟨d,D,S,hT,hb,rfl⟩

end ArrayChowla.Direct.NativeWord
end
end

-- Chowla.Direct.Classes
/-! # Finite coding of the grid models at fixed complexity

The code records the lattice scale, all bracket coefficients and all
the filtration layers. Labels are finite because every entry has bounded
rational height. The representatives are actual admissible models.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct Classical

namespace ArrayChowla.Direct

namespace Grid

variable {s d : ℕ} {q : ℝ}

def Same (D E : Grid s d q) : Prop :=
  D.base.model.grid = E.base.model.grid ∧
    D.base.model.rationalModelCoordinates = E.base.model.rationalModelCoordinates

theorem exists_representatives (s d : ℕ) (hq : 0 ≤ q) :
    ∃ S : Finset (Grid s d q), ∀ D, ∃ E ∈ S, Same D E := by
  let T : Set (RationalModelCoordinateIndex s d → ℚ) :=
    {c | ∀ z, rationalLogHeight (c z) ≤ q}
  obtain ⟨hfin,_⟩ := finite_card_bounded_height_arrays T ⌈Real.exp q⌉₊
    (fun _ hc z => rationalHeightLE_ceil_exp (hc z))
  let : Fintype T := hfin.fintype
  let code (D : Grid s d q) : Fin (⌈Real.exp q⌉₊ + 1) × T :=
    (⟨D.base.model.grid, Nat.lt_succ_of_le
      (Nat.cast_le.mp (D.budget.2.1.trans (Nat.le_ceil _)))⟩,
      ⟨D.base.model.rationalModelCoordinates,
        D.base.model.rationalModelCoordinates_height hq D.budget⟩)
  obtain ⟨S,_,hS⟩ := finite_representatives code
  refine ⟨S, fun D => ?_⟩
  obtain ⟨E,hE,he⟩ := hS D
  exact ⟨E,hE,congrArg Fin.val (congrArg Prod.fst he.symm),
    congrArg Subtype.val (congrArg Prod.snd he.symm)⟩

end Grid

/-- The dimension is itself bounded by the budget, so the lists in all
dimensions combine to give a single finite list. -/
theorem exists_grid_roster (s : ℕ) {q r : ℝ} (hq : 0 ≤ q) (hr : q ≤ r) :
    ∃ B : Roster s r, ∀ d (D : Grid s d q),
      ∃ E : Grid s d q, Grid.Same D E ∧
        ∀ a : E.base.Observable r, B.Realizes (fun n => a.val.eval (fun _ => n)) := by
  choose S hS using fun d => Grid.exists_representatives s d hq
  let I := Σ d : Fin (⌈q⌉₊ + 1), ↥(S d.val)
  let B : Roster s r := {
    I := I
    dim := fun i => i.1.val
    space := fun i => i.2.val.base
    bound := fun i => i.2.val.budget.mono i.2.val.base.model hr
    grid := fun i => i.2.val.lattice }
  refine ⟨B, fun d D => ?_⟩
  obtain ⟨E,hE,he⟩ := hS d D
  have hd : d ≤ ⌈q⌉₊ := Nat.cast_le.mp (D.budget.1.trans (Nat.le_ceil _))
  let i : I := ⟨⟨d,Nat.lt_succ_of_le hd⟩,⟨E,hE⟩⟩
  exact ⟨E,he,fun a => ⟨i,a,a.val.orbit,rfl⟩⟩

end ArrayChowla.Direct
end

-- Chowla.Direct.Grid
/-! # Passing every intrinsic word to a grid lattice -/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct

theorem exists_grid (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p →
      let q := p + (p + c)^c
      ∀ u, NativeWord s p u → ∃ d, ∃ D : Grid s d q, ∃ a : D.base.Observable q,
        (fun n : ℤ => a.val.eval (fun _ => n)) = u := by
  obtain ⟨c,hc,hcover⟩ :=
    RationalFilteredNilmanifold.exists_intrinsic_integral_model_cover.{0} s
  refine ⟨c,hc,?_⟩
  rintro p hp q _ ⟨d,D,T,hT,hb,rfl⟩
  obtain ⟨B,Λ,hB,hin,hout,_,hΛ,he,hD⟩ := hcover D.model hp hT.1
  let E : Geometry s d := { L := D.L, model := D.model.withLattice Λ B hB hin hout }
  have hE : E.model.GeometryComplexityLE q :=
    hD.mono E.model (le_add_of_nonneg_left hp)
  let G : Grid s d q := ⟨E,hE,he⟩
  let T' := T.onSublattice Λ B hB hin hout hΛ
  have hT' : T'.ComplexityLE q := T.onSublattice_complexity Λ B hB hin hout hΛ
    (hT.mono (le_add_of_nonneg_right (by positivity))) hE
  exact ⟨d,G,⟨T',hT',hb⟩,rfl⟩

end ArrayChowla.Direct
end

-- Chowla.Direct.Models
/-! # Representing every test on one common finite list of models

Every original word is realized exactly. The only approximation in the
eventual inverse statement comes later, from freezing the observables.
-/

noncomputable section

open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.Direct

/-- The integral grid lets equality of the finite codes induce an
isomorphism, preserving the observable values exactly. -/
theorem Grid.Same.transport {s d : ℕ} {q r : ℝ} {D E : Grid s d q} (h : Grid.Same D E)
    (hq : 0 ≤ q) (hr : q + (q + 2)^2 ≤ r) (a : D.base.Observable q) :
    ∃ b : E.base.Observable r, ∀ n : ℤ, b.val.eval (fun _ => n) = a.val.eval (fun _ => n) := by
  have hD : bchSubgroupCoordinates D.base.model.basis D.base.model.lattice =
      scaledIntegerGrid E.base.model.grid := by rw [D.lattice,h.1]
  let e := RationalFilteredNilmanifold.intrinsicModelEquivOfCoordinates D.base.model
    E.base.model h.2 E.base.model.grid hD E.lattice
  exact ⟨⟨e.transport a.val,
    (e.transport_complexity a.val hq a.property.1 E.budget).mono hr, a.property.2⟩,
    fun n => e.transport_eval a.val (fun _ => n)⟩

/-- The same finite family works for all lengths, input words and
shifts. The complexity exponent depends only on the filtration degree. -/
theorem exists_roster (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C)^C),
      ∀ u, NativeWord s p u → B.Realizes u := by
  obtain ⟨c,_,hgrid⟩ := exists_grid s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C c)^c
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 2)^2)
  refine ⟨C,hC,?_⟩
  intro p hp
  let q := p + (p + c)^c
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : q + (q + 2)^2 ≤ (p + C)^C := by
    simpa [q,Q,X,Polynomial.eval₂_pow] using hbudget p hp
  have hqr : q ≤ (p + C)^C := (le_add_of_nonneg_right (sq_nonneg _)).trans hr
  obtain ⟨B,hB⟩ := exists_grid_roster s hq hqr
  refine ⟨B,fun u hu => ?_⟩
  obtain ⟨d,D,a,rfl⟩ := hgrid p hp u hu
  obtain ⟨E,he,hE⟩ := hB d D
  obtain ⟨b,hb⟩ := he.transport hq hr a
  rw [← show (fun n : ℤ => b.val.eval (fun _ => n)) =
    (fun n : ℤ => a.val.eval (fun _ => n)) from funext hb]
  exact hE b

end ArrayChowla.Direct
end

-- Chowla.Join.CRT
/-! # Differences of uniform multiples in a cyclic group

For coprime steps the representatives need not form subgroups. Place
each pair in a slot indexed by its difference and a quotient, allowing
one extra slot for the change from a wrapped to an ordinary difference.
Centering the test bounds the error by the number of empty slots.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace ArrayChowla.Join

/-- Residues whose canonical representatives are divisible by the step. -/
def multiples (L p : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter fun x => p ∣ x.val

@[simp] theorem mem_multiples {L p : ℕ} [NeZero L] {x : ZMod L} :
    x ∈ multiples L p ↔ p ∣ x.val := by
  simp [multiples]

theorem multiples_nonempty (L p : ℕ) [NeZero L] : (multiples L p).Nonempty :=
  ⟨0, by simp⟩

variable {L P p q : ℕ} [NeZero L]

/-- Rounding the representative down to a multiple and retaining the
remainder gives this lower bound even if the step does not divide L. -/
theorem le_card_multiples_mul (L : ℕ) [NeZero L] (hp : 0 < p) :
    L ≤ (multiples L p).card * p := by
  let f : ZMod L → ZMod L × ℕ := fun x => (↑(p * (x.val / p)), x.val % p)
  have hval (x : ZMod L) : (f x).1.val = p * (x.val / p) :=
    ZMod.val_natCast_of_lt ((Nat.mul_div_le x.val p).trans_lt x.val_lt)
  have hmap : Set.MapsTo f (↑(univ : Finset (ZMod L))) (↑(multiples L p ×ˢ range p)) := by
    intro x _
    exact mem_product.mpr ⟨mem_multiples.mpr ((hval x).symm ▸ dvd_mul_right p _),
      mem_range.mpr (Nat.mod_lt x.val hp)⟩
  have hinj : Set.InjOn f (↑(univ : Finset (ZMod L))) := by
    intro x _ y _ hxy
    have hrecon (z : ZMod L) : (f z).2 + (f z).1.val = z.val := by
      rw [hval]
      exact Nat.mod_add_div _ _
    exact ZMod.val_injective L ((hrecon x).symm.trans (by rw [hxy, hrecon]))
  simpa only [card_univ, ZMod.card, card_product, card_range] using
    card_le_card_of_injOn f hmap hinj

/-- On a fixed difference the representative of the second coordinate has
one possible jump. Increment the quotient at this jump. -/
private def slot (p q : ℕ) (z : ZMod L × ZMod L) : ℕ × ZMod L :=
  (z.1.val / (p * q) + (if z.2.val ≤ z.1.val then 1 else 0), z.1 - z.2)

private theorem slot_inj_ordered (hpq : p.Coprime q) {x y z w : ZMod L}
    (hx : p ∣ x.val) (hy : q ∣ y.val) (hz : p ∣ z.val) (hw : q ∣ w.val)
    (hxz : x.val ≤ z.val) (he : slot p q (x,y) = slot p q (z,w)) :
    (x,y) = (z,w) := by
  change (x.val / (p*q) + (if y.val ≤ x.val then 1 else 0), x - y) =
    (z.val / (p*q) + (if w.val ≤ z.val then 1 else 0), z - w) at he
  obtain ⟨hk, hd⟩ := Prod.mk.inj he
  have hh : x.val / (p*q) = z.val / (p*q) ∧ z.val - x.val = w.val - y.val := by
    by_cases hxy : y.val ≤ x.val
    · by_cases hzw : w.val ≤ z.val
      · rw [ite_eq_left hxy, ite_eq_left hzw] at hk
        have h := congrArg ZMod.val hd
        rw [ZMod.val_sub hxy, ZMod.val_sub hzw] at h
        omega
      · have hyw : y.val ≤ w.val := by omega
        have h := congrArg ZMod.val (sub_eq_sub_iff_sub_eq_sub.mp hd.symm)
        rw [ZMod.val_sub hxz, ZMod.val_sub hyw] at h
        omega
    · by_cases hzw : w.val ≤ z.val
      · rw [ite_eq_right hxy, ite_eq_left hzw] at hk
        have h := Nat.div_le_div_right (c := p*q) hxz
        omega
      · rw [ite_eq_right hxy, ite_eq_right hzw] at hk
        have h := congrArg ZMod.val (show y - x = w - z by
          rw [← neg_sub, hd, neg_sub])
        rw [ZMod.val_sub (not_le.mp hxy).le, ZMod.val_sub (not_le.mp hzw).le] at h
        omega
  have hmod : x.val % (p*q) = z.val % (p*q) :=
    (Nat.modEq_iff_dvd' hxz).mpr
      (hpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_sub hz hx) (hh.2.symm ▸ Nat.dvd_sub hw hy))
  have h : x = z := ZMod.val_injective L (by
    calc
      x.val = x.val % (p*q) + p*q * (x.val / (p*q)) := (Nat.mod_add_div _ _).symm
      _ = z.val := by rw [hmod, hh.1, Nat.mod_add_div])
  subst z
  exact Prod.ext rfl (sub_right_inj.mp hd)

private theorem slot_inj (L : ℕ) [NeZero L] (hpq : p.Coprime q) :
    Set.InjOn (slot (L := L) p q) ↑((multiples L p ×ˢ multiples L q) : Finset _) := by
  rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw he
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hz,hw⟩ := mem_product.mp hzw
  simp only [mem_multiples] at hx hy hz hw
  rcases le_total x.val z.val with h | h
  · exact slot_inj_ordered hpq hx hy hz hw h he
  · exact (slot_inj_ordered hpq hz hw hx hy h he.symm).symm

/-- A centered bounded function on a rectangle sums to zero. An injective
sample of the rectangle thus has discrepancy controlled by its complement. -/
private theorem expect_slot_bound {α β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (S : Finset α) (f : α → ℕ × β) (k : ℕ) (hi : Set.InjOn f (↑S))
    (hf : ∀ z ∈ S, (f z).1 < k) (B : β → ℂ) (hB : ∀ t, ‖B t‖ ≤ 1) :
    (S.card : ℝ) * ‖(𝔼 z ∈ S, B (f z).2) - 𝔼 t, B t‖ ≤
      ((k * Fintype.card β - S.card : ℕ) : ℝ) * 2 := by
  let T := range k ×ˢ (univ : Finset β)
  have hsub : S.image f ⊆ T := by
    intro u hu
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_range.mpr (hf z hz), mem_univ _⟩
  let m : ℂ := 𝔼 t, B t
  let g : ℕ × β → ℂ := fun z => m - B z.2
  have hm : ‖m‖ ≤ 1 := (RCLike.norm_expect_le (K := ℂ)).trans
    (expect_le univ_nonempty (fun t _ => hB t))
  have hzero : ∑ z ∈ T, g z = 0 := by
    unfold T
    rw [sum_product]
    apply sum_eq_zero
    intro i _
    simp only [g, m, sum_sub_distrib, sum_const, card_smul_expect, sub_self]
  have hsum : ∑ z ∈ T \ S.image f, g z =
      (S.card : ℂ) * ((𝔼 z ∈ S, B (f z).2) - m) := by
    rw [sum_sdiff_eq_sub hsub, hzero, sum_image hi, zero_sub]
    simp only [g, sum_sub_distrib, sum_const, nsmul_eq_mul, neg_sub, mul_sub, card_mul_expect]
  have hg (z : ℕ × β) : ‖g z‖ ≤ 2 :=
    (norm_sub_le m (B z.2)).trans ((add_le_add hm (hB z.2)).trans_eq one_add_one_eq_two)
  have h := norm_sum_le_of_le (T \ S.image f) (n := fun _ => 2) (fun z _ => hg z)
  rw [hsum, norm_mul, Complex.norm_natCast, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset hsub, card_image_of_injOn hi] at h
  simpa only [T, card_product, card_range, card_univ] using h

/-- The product of the two progression cardinalities is at least L²/(pq). -/
private theorem pair_count_lower (L : ℕ) [NeZero L] (hp : 0 < p) (hq : 0 < q) :
    L * L ≤ (multiples L p ×ˢ multiples L q).card * (p * q) := by
  rw [card_product, mul_mul_mul_comm]
  exact Nat.mul_le_mul (le_card_multiples_mul L hp) (le_card_multiples_mul L hq)

/-- The first two samples have total discrepancy at most 4L before
normalization. This does not require any coprimality with the group order. -/
theorem crt_sum_bound (hp : 0 < p) (hq : 0 < q) (hpq : p.Coprime q)
    (B : ZMod L → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ((multiples L p ×ˢ multiples L q).card : ℝ) *
      ‖(𝔼 x ∈ multiples L p, 𝔼 y ∈ multiples L q, B (x - y)) - 𝔼 u, B u‖ ≤
        4 * (L : ℝ) := by
  let S := multiples L p ×ˢ multiples L q
  let k := L / (p*q) + 2
  have hslot (z : ZMod L × ZMod L) (_ : z ∈ S) : (slot p q z).1 < k := by
    have h := Nat.div_le_div_right (c := p*q) z.1.val_lt.le
    simp only [slot, k]
    split <;> omega
  have hcard : L / (p*q) * L ≤ S.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp hq)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)).trans (pair_count_lower L hp hq)
  have hmiss : (k * L - S.card) * 2 ≤ 4 * L := by
    unfold k
    rw [Nat.add_mul]
    omega
  have h := expect_slot_bound S (slot p q) k (slot_inj L hpq) hslot B hB
  rw [ZMod.card] at h
  rw [← expect_product' (multiples L p) (multiples L q) (fun x y => B (x - y))]
  exact h.trans (by exact_mod_cast hmiss)

/-- Uniform difference estimate for two coprime steps in the same dyadic
band, tested against any one-bounded complex function. -/
theorem crt_mean_sub (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (B : ZMod L → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    ‖(𝔼 x ∈ multiples L p, 𝔼 y ∈ multiples L q, B (x - y)) - 𝔼 u, B u‖ ≤
      32 * (P : ℝ)^2 / L := by
  let S := multiples L p ×ˢ multiples L q
  have hpos : 0 < S.card :=
    card_pos.mpr ((multiples_nonempty L p).product (multiples_nonempty L q))
  have hsize : 4 * L * L ≤ S.card * (32 * P^2) := by
    calc
      4 * L * L = 4 * (L * L) := mul_assoc _ _ _
      _ ≤ 4 * (S.card * (p * q)) :=
        Nat.mul_le_mul_left _ (pair_count_lower L (hP.trans_le hp) (hP.trans_le hq))
      _ ≤ 4 * (S.card * (2 * P * (2 * P))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hp'.le hq'.le))
      _ = S.card * (16 * P^2) := by ring
      _ ≤ S.card * (32 * P^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide : 16 ≤ 32))
  have hL' : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hpos
  apply (le_div_iff₀ hL').mpr
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (crt_sum_bound (hP.trans_le hp) (hP.trans_le hq) hpq B hB) hL'.le).trans
      (by exact_mod_cast hsize)

end ArrayChowla.Join
end
