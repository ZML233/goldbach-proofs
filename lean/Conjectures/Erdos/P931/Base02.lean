import Conjectures.Erdos.P931.Base01

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- Surface -/
section
noncomputable section
open OAI.NumberTheory.Transcendence.Arith Polynomial Filter Real
open OAI.NumberTheory.Vojta.Unbounded OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step step_nonneg step_eq_log)

namespace JSP773

def blockPoly (k : ℕ) : ℚ[X] := ∏ i ∈ Finset.Icc 1 k, (X + C (i : ℚ))

lemma blockPoly_eval (k x : ℕ) :
    (blockPoly k).eval (x : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (x + i) : ℕ) : ℚ) := by
  simp [blockPoly, eval_prod]

lemma blockPoly_ne_zero (k : ℕ) : blockPoly k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => X_add_C_ne_zero _

lemma blockPoly_natDegree (k : ℕ) : (blockPoly k).natDegree = k := by
  unfold blockPoly
  rw [natDegree_prod _ _ (fun i _ => X_add_C_ne_zero _)]
  simp only [natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc]
  omega

lemma blockPoly_dvd {E : ℚ[X]} (k : ℕ) (h : ∀ i ∈ Finset.Icc 1 k, E.eval (-(i : ℚ)) = 0) :
    blockPoly k ∣ E := by
  unfold blockPoly
  have hf : ∀ i : ℕ, (X + C (i : ℚ)) = X - C (-(i : ℚ)) := fun i => by
    rw [C_neg, sub_neg_eq_add]
  simp_rw [hf]
  refine Finset.prod_dvd_of_coprime ?_ fun i hi => dvd_iff_isRoot.mpr (h i hi)
  intro i _ j _ hij
  exact pairwise_coprime_X_sub_C (fun a b hab => by
    have : (a : ℚ) = b := by simpa using hab
    exact_mod_cast this) hij

lemma dvd_pow_of_primeFactors_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a.primeFactors = b.primeFactors) : a ∣ b ^ a := by
  rw [← Nat.factorization_le_iff_dvd ha (pow_ne_zero _ hb), Nat.factorization_pow]
  intro p
  by_cases hp : p ∈ a.primeFactors
  · have hpb : p ∈ b.primeFactors := h ▸ hp
    have h1 : 1 ≤ b.factorization p :=
      (Nat.prime_of_mem_primeFactors hpb).factorization_pos_of_dvd hb
        (Nat.dvd_of_mem_primeFactors hpb)
    have h2 : a.factorization p ≤ a := (Nat.factorization_lt p ha).le
    simp only [Finsupp.smul_apply, smul_eq_mul]
    nlinarith
  · have h0 : a.factorization p = 0 := by
      rwa [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    rw [h0]
    exact Nat.zero_le _

variable {K : Type} [Field K] [NumberField K]

lemma eventually_coeff_le_one (P : K[X]) :
    ∀ᶠ v : Place K in cofinite, ∀ i, v.abv (P.coeff i) ≤ 1 := by
  have h : ∀ᶠ v : Place K in cofinite, ∀ i ∈ P.support, v.abv (P.coeff i) ≤ 1 :=
    (Filter.eventually_all_finset P.support).mpr fun i _ => Place.eventually_le_one _
  filter_upwards [h] with v hv i
  by_cases hi : i ∈ P.support
  · exact hv i hi
  · rw [notMem_support_iff.mp hi, map_zero]; exact zero_le_one

lemma nonarch_eval_le_one_aux {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) (n : ℕ) :
    ∀ P : F[X], P.natDegree ≤ n → (∀ i, w (P.coeff i) ≤ 1) →
      ∀ t, w t ≤ 1 → w (P.eval t) ≤ 1 := by
  induction n with
  | zero =>
    intro P hP hc t _
    rw [eq_C_of_natDegree_le_zero hP, eval_C]
    exact hc 0
  | succ n ih =>
    intro P hP hc t ht
    have hd : P.divX.natDegree ≤ n := by
      rw [natDegree_divX_eq_natDegree_tsub_one]; omega
    have hc' : ∀ i, w (P.divX.coeff i) ≤ 1 := fun i => by rw [coeff_divX]; exact hc _
    have e : P.eval t = t * P.divX.eval t + P.coeff 0 := by
      simpa only [eval_mul, eval_X, eval_add, eval_C] using
        (congrArg (Polynomial.eval t) (X_mul_divX_add P)).symm
    rw [e]
    refine (hw _ _).trans (max_le ?_ (hc 0))
    rw [map_mul]
    exact mul_le_one₀ ht (w.nonneg _) (ih _ hd hc' t ht)

lemma nonarch_eval_le_one {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) (P : F[X]) (hc : ∀ i, w (P.coeff i) ≤ 1) (t : F)
    (ht : w t ≤ 1) : w (P.eval t) ≤ 1 :=
  nonarch_eval_le_one_aux w hw _ P le_rfl hc t ht

lemma step_le_loc_inv (v : Place K) (w : K) (hw : w ≠ 0) (hv : ¬ v.IsInf)
    (h : v.abv w < 1) : step v ≤ loc v w⁻¹ := by
  have hinv : 1 < v.abv w⁻¹ := by
    rw [map_inv₀]; exact (one_lt_inv₀ (v.abv.pos hw)).mpr h
  unfold loc
  rw [max_eq_left hinv.le]
  cases v with
  | inf v => exact absurd (Place.isInf_inf v) hv
  | fin v =>
    rw [Place.abv_fin] at hinv ⊢
    rw [show (Place.fin v) = v.place from rfl, step_eq_log]
    exact log_le_log v.step_pos
      (not_lt.mp fun hl => (not_le.mpr hinv) ((v.abv_lt_step_iff _).mp hl))

def blk (k x : ℕ) : ℕ := ∏ i ∈ Finset.Icc 1 k, (x + i)

lemma blk_pos (k x : ℕ) : 0 < blk k x :=
  Finset.prod_pos fun i hi => by have := (Finset.mem_Icc.mp hi).1; omega

lemma abv_nat_le_one {v : Place ℚ} (hv : ¬ v.IsInf) (n : ℕ) : v.abv (n : ℚ) ≤ 1 :=
  (Place.isNonarchimedean v hv).apply_natCast_le_one (by simp) (by simp)

lemma abv_lt_one_of_pow {v : Place ℚ} {a : ℚ} (ha : v.abv a ≤ 1) {m : ℕ}
    (h : v.abv a ^ m < 1) : v.abv a < 1 := by
  by_contra hc
  push Not at hc
  exact h.not_ge (one_le_pow₀ hc)

def marks (R : ℚ[X]) (x y : ℕ) : Fin 2 → ℚ := ![R.eval (x : ℚ), R.eval (y : ℚ)]

theorem joint_bound {k ℓ N : ℕ} (R E L Gk Gl : ℚ[X])
    (hRE : R * (R - 1) = derivative R * E) (hL : E ^ N = R * (R - 1) * L)
    (hGk : E = blockPoly k * Gk) (hGl : E = blockPoly ℓ * Gl) :
    ∃ B : ℝ, ∀ x y : ℕ, (blk k x).primeFactors = (blk ℓ y).primeFactors →
      (∀ i, marks R x y i ≠ 0) → (∀ i, marks R x y i ≠ 1) →
      Gauge.mean (jointRad (marks R x y)) ≤
        height (E.eval (x : ℚ) * Gl.eval (y : ℚ)) + B := by
  classical
  let good (v : Place ℚ) : Prop := ¬ v.IsInf ∧ (∀ i, v.abv (R.coeff i) ≤ 1) ∧
    (∀ i, v.abv (L.coeff i) ≤ 1) ∧ (∀ i, v.abv (E.coeff i) ≤ 1) ∧
    (∀ i, v.abv (Gk.coeff i) ≤ 1) ∧ (∀ i, v.abv (Gl.coeff i) ≤ 1)
  let b (v : Place ℚ) : ℝ := if good v then 0 else step v
  have hb : Gauge.Light b := by
    rw [Gauge.light_iff_eventually]
    filter_upwards [Place.eventually_not_isInf, eventually_coeff_le_one R,
      eventually_coeff_le_one L, eventually_coeff_le_one E, eventually_coeff_le_one Gk,
      eventually_coeff_le_one Gl] with v h1 h2 h3 h4 h5 h6
    exact if_pos ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨Gauge.mean b, ?_⟩
  intro x y hsupp h0 h1

  have hEne : ∀ t : ℚ, R.eval t ≠ 0 → R.eval t ≠ 1 → E.eval t ≠ 0 := by
    intro t ht0 ht1 hz
    have h := congrArg (Polynomial.eval t) hRE
    rw [eval_mul, eval_mul, eval_sub, eval_one, hz, mul_zero] at h
    exact mul_ne_zero ht0 (sub_ne_zero.mpr ht1) h
  have hx0 : R.eval (x : ℚ) ≠ 0 := h0 0
  have hx1 : R.eval (x : ℚ) ≠ 1 := h1 0
  have hy0 : R.eval (y : ℚ) ≠ 0 := h0 1
  have hy1 : R.eval (y : ℚ) ≠ 1 := h1 1
  have hEx := hEne _ hx0 hx1
  have hEy := hEne _ hy0 hy1
  have hGly : Gl.eval (y : ℚ) ≠ 0 := by
    intro hz
    apply hEy
    rw [hGl, eval_mul, hz, mul_zero]
  set w := E.eval (x : ℚ) * Gl.eval (y : ℚ) with hwdef
  have hw : w ≠ 0 := mul_ne_zero hEx hGly
  rw [← height_inv w]
  refine (light_jointRad h0 h1).hasMean.le ((mean_loc w⁻¹).add hb.hasMean) (fun v => ?_)
  have hl := loc_nonneg v w⁻¹
  have hbn : 0 ≤ b v := by
    unfold b; split
    · exact le_rfl
    · exact step_nonneg v
  unfold jointRad
  split_ifs with hall
  · linarith
  by_cases hg : good v
  swap
  · rw [show b v = step v from if_neg hg]; linarith
  rw [show b v = 0 from if_pos hg, add_zero]
  obtain ⟨hinf, hR, hLc, hEc, hGkc, hGlc⟩ := hg
  have hna := Place.isNonarchimedean v hinf
  have hxv := abv_nat_le_one hinf x
  have hyv := abv_nat_le_one hinf y

  have detect : ∀ t : ℚ, v.abv t ≤ 1 →
      ¬ (v.abv (R.eval t) = 1 ∧ v.abv (1 - R.eval t) = 1) → v.abv (E.eval t) < 1 := by
    intro t ht hbad
    have hr := nonarch_eval_le_one v.abv hna R hR t ht
    have hr1 : v.abv (1 - R.eval t) ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (hna _ _).trans (max_le (by simp) ?_)
      rw [AbsoluteValue.map_neg]; exact hr
    have hl' := nonarch_eval_le_one v.abv hna L hLc t ht
    have prod : v.abv (R.eval t) * v.abv (1 - R.eval t) < 1 := by
      by_cases h : v.abv (R.eval t) = 1
      · rw [h, one_mul]; exact lt_of_le_of_ne hr1 (fun h' => hbad ⟨h, h'⟩)
      · exact (mul_le_of_le_one_right (v.abv.nonneg _) hr1).trans_lt (lt_of_le_of_ne hr h)
    have hEt := nonarch_eval_le_one v.abv hna E hEc t ht
    refine abv_lt_one_of_pow hEt (m := N) ?_
    rw [← map_pow, ← eval_pow, hL, eval_mul, eval_mul, eval_sub, eval_one, map_mul, map_mul,
      AbsoluteValue.map_sub]
    exact (mul_le_of_le_one_right (mul_nonneg (v.abv.nonneg _) (v.abv.nonneg _)) hl').trans_lt prod
  have hEx1 := nonarch_eval_le_one v.abv hna E hEc _ hxv
  have hGly1 := nonarch_eval_le_one v.abv hna Gl hGlc _ hyv
  have hGkx1 := nonarch_eval_le_one v.abv hna Gk hGkc _ hxv
  have hsmall : v.abv w < 1 := by
    rw [hwdef, map_mul]
    rw [Fin.forall_fin_two] at hall
    push Not at hall
    by_cases hbx : v.abv (R.eval (x : ℚ)) = 1 ∧ v.abv (1 - R.eval (x : ℚ)) = 1
    · have hby : ¬ (v.abv (R.eval (y : ℚ)) = 1 ∧ v.abv (1 - R.eval (y : ℚ)) = 1) :=
        fun hc => hall hbx hc.1 hc.2
      have hEy1 := detect _ hyv hby
      rw [hGl, eval_mul, map_mul, blockPoly_eval] at hEy1
      have hNy := abv_nat_le_one hinf (∏ i ∈ Finset.Icc 1 ℓ, (y + i))
      by_cases hNy1 : v.abv ((∏ i ∈ Finset.Icc 1 ℓ, (y + i) : ℕ) : ℚ) < 1
      ·
        have hdvd := dvd_pow_of_primeFactors_eq (blk_pos ℓ y).ne' (blk_pos k x).ne' hsupp.symm
        obtain ⟨t, ht⟩ := hdvd
        have hcast : ((blk k x : ℕ) : ℚ) ^ (blk ℓ y) = ((blk ℓ y : ℕ) : ℚ) * (t : ℚ) := by
          exact_mod_cast ht
        have hNx := abv_nat_le_one hinf (blk k x)
        have hpow : v.abv ((blk k x : ℕ) : ℚ) ^ (blk ℓ y) < 1 := by
          rw [← map_pow, hcast, map_mul]
          exact (mul_le_of_le_one_right (v.abv.nonneg _) (abv_nat_le_one hinf t)).trans_lt hNy1
        have hNx1 := abv_lt_one_of_pow hNx hpow
        have hEx' : v.abv (E.eval (x : ℚ)) < 1 := by
          rw [hGk, eval_mul, map_mul, blockPoly_eval]
          exact (mul_le_of_le_one_right (v.abv.nonneg _) hGkx1).trans_lt hNx1
        exact (mul_le_of_le_one_right (v.abv.nonneg _) hGly1).trans_lt hEx'
      · have hNy' : v.abv ((∏ i ∈ Finset.Icc 1 ℓ, (y + i) : ℕ) : ℚ) = 1 :=
          le_antisymm hNy (not_lt.mp hNy1)
        rw [hNy', one_mul] at hEy1
        exact (mul_le_of_le_one_left (v.abv.nonneg _) hEx1).trans_lt hEy1
    · exact (mul_le_of_le_one_right (v.abv.nonneg _) hGly1).trans_lt (detect _ hxv hbx)
  exact step_le_loc_inv v w hw hinf hsmall

open MvPolynomial in

def pullback (R : ℚ[X]) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin 2) ℚ :=
  bind₁ (fun i => Polynomial.aeval (X i) R) P

lemma pullback_inner (R : ℚ[X]) (t : Fin 2 → ℚ) (i : Fin 2) :
    MvPolynomial.eval t (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) R) =
      R.eval (t i) := by
  have h := Polynomial.aeval_algHom_apply (MvPolynomial.aeval t)
    (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) R
  rw [MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] at h
  rw [h]
  rfl

lemma eval_pullback (R : ℚ[X]) (P : MvPolynomial (Fin 2) ℚ) (t : Fin 2 → ℚ) :
    MvPolynomial.eval t (pullback R P) = MvPolynomial.eval (fun i => R.eval (t i)) P := by
  unfold pullback
  change MvPolynomial.eval₂Hom (RingHom.id ℚ) t (MvPolynomial.bind₁ _ P) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  have hf : (fun i => MvPolynomial.eval₂Hom (RingHom.id ℚ) t
      (Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ) R)) =
      fun i => R.eval (t i) := funext fun i => pullback_inner R t i
  rw [hf]
  rfl

lemma aeval_pullback_complex (R : ℚ[X]) (P : MvPolynomial (Fin 2) ℚ) (t : Fin 2 → ℂ) :
    MvPolynomial.aeval t (pullback R P) =
      MvPolynomial.aeval (fun i => Polynomial.aeval (t i) R) P := by
  unfold pullback
  rw [MvPolynomial.aeval_bind₁]
  have hf : (fun i => (MvPolynomial.aeval t)
      ((Polynomial.aeval (MvPolynomial.X i : MvPolynomial (Fin 2) ℚ)) R)) =
      fun i => Polynomial.aeval (t i) R := by
    funext i
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rw [hf]

open MvPolynomial in
lemma pullback_ne_zero (R : ℚ[X]) (hR : 0 < R.natDegree) (P : MvPolynomial (Fin 2) ℚ)
    (hP : P ≠ 0) : pullback R P ≠ 0 := by
  intro hQ
  apply hP
  apply MvPolynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  apply MvPolynomial.funext
  intro u
  have hsurj : ∀ c : ℂ, ∃ t : ℂ, Polynomial.aeval t R = c := by
    intro c
    have hdeg : (R.map (algebraMap ℚ ℂ) - Polynomial.C c).degree ≠ 0 := by
      rw [Polynomial.degree_sub_C (by
        rw [Polynomial.degree_map]; exact Polynomial.natDegree_pos_iff_degree_pos.mp hR)]
      rw [Polynomial.degree_map]
      exact (Polynomial.natDegree_pos_iff_degree_pos.mp hR).ne'
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root _ hdeg
    refine ⟨t, ?_⟩
    rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero,
      Polynomial.eval_map_algebraMap] at ht
    exact ht
  choose t ht using fun i => hsurj (u i)
  have h := aeval_pullback_complex R P t
  rw [hQ, map_zero] at h
  rw [MvPolynomial.eval_map, map_zero, ← MvPolynomial.aeval_def]
  have hu : u = fun i => Polynomial.aeval (t i) R := funext fun i => (ht i).symm
  rw [hu, ← h, map_zero]

lemma eval_vec_two (P : MvPolynomial (Fin 2) ℚ) (a b : ℚ) (f : ℚ → ℚ) :
    MvPolynomial.eval (fun i => f (![a, b] i)) P = MvPolynomial.eval ![f a, f b] P := by
  have h : (fun i => f (![a, b] i)) = ![f a, f b] := by
    funext i; fin_cases i <;> rfl
  rw [h]

lemma height_nat (n : ℕ) : height (n : ℚ) = log (max 1 (n : ℝ)) := by
  have h := height_intCast (K := ℚ) (n : ℤ)
  simpa using h

theorem surface_step (k ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ ∃ B : ℝ, ∀ x y : ℕ, x ≤ y →
      (blk k x).primeFactors = (blk ℓ y).primeFactors →
      MvPolynomial.eval ![(x : ℚ), (y : ℚ)] Q ≠ 0 → log (y : ℝ) ≤ B := by
  classical

  let S : Finset (AlgebraicClosure ℚ) :=
    (Finset.Icc 1 k).image fun i : ℕ => algebraMap ℚ (AlgebraicClosure ℚ) (-(i : ℚ))
  obtain ⟨R, E, hd, hE, hRE, hv, hS⟩ := exists_belyi S
  have hroot : ∀ i ∈ Finset.Icc 1 k, E.eval (-(i : ℚ)) = 0 := by
    intro i hi
    have h := hS _ (Finset.mem_image_of_mem _ hi)
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval] at h
    exact (map_eq_zero_iff _ (algebraMap ℚ (AlgebraicClosure ℚ)).injective).mp h
  obtain ⟨Gk, hGk⟩ := blockPoly_dvd k hroot
  obtain ⟨Gl, hGl⟩ := blockPoly_dvd ℓ (fun i hi => hroot i (Finset.Icc_subset_Icc_right hk hi))
  obtain ⟨L, hL⟩ := hv
  obtain ⟨B1, hB1⟩ := joint_bound R E L Gk Gl hRE hL hGk hGl
  set d := R.natDegree with hd_def
  have hEne : E ≠ 0 := ne_zero_of_natDegree_gt (show 0 < E.natDegree by omega)
  have hGlne : Gl ≠ 0 := by rintro rfl; rw [mul_zero] at hGl; exact hEne hGl
  have hGldeg : Gl.natDegree + ℓ = d + 1 := by
    have := congrArg natDegree hGl
    rw [natDegree_mul (blockPoly_ne_zero ℓ) hGlne, blockPoly_natDegree, hE] at this
    omega
  obtain ⟨CE, hCE⟩ := poly_upper E
  obtain ⟨CG, hCG⟩ := poly_upper Gl
  obtain ⟨CR, hCR⟩ := poly_lower R
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  set η : ℝ := 1 / (4 * d) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨P, hP, hPC⟩ := jointRadicalBound (Fin 2) η hηpos
  obtain ⟨C, hC⟩ := hPC 1 one_pos

  let P' : MvPolynomial (Fin 2) ℚ :=
    P * ∏ i : Fin 2, (MvPolynomial.X i * (MvPolynomial.X i - 1))
  have hP' : P' ≠ 0 := by
    refine mul_ne_zero hP (Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero
      (MvPolynomial.X_ne_zero _) ?_)
    intro h
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h
    simp at this
  refine ⟨pullback R P', pullback_ne_zero R hd P' hP', ?_⟩
  refine ⟨2 * (CE + CG + B1 + C * cost 1 ℚ + 2 * |CR|), ?_⟩
  intro x y hxy hsupp hQ
  rw [eval_pullback, eval_vec_two P' (x : ℚ) (y : ℚ) (fun t => R.eval t)] at hQ
  have hm : ![R.eval (x : ℚ), R.eval (y : ℚ)] = marks R x y := rfl
  rw [hm] at hQ
  simp only [P', map_mul, map_prod, map_sub, MvPolynomial.eval_X, map_one, ne_eq,
    mul_eq_zero, not_or, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists,
    sub_eq_zero] at hQ
  obtain ⟨hPz, hmk⟩ := hQ
  have h0 : ∀ i, marks R x y i ≠ 0 := fun i => (hmk i).1
  have h1 : ∀ i, marks R x y i ≠ 1 := fun i => (hmk i).2
  have hJ := hC ℚ (marks R x y) (by exact hPz) h0 h1
  have hJB := hB1 x y hsupp h0 h1
  rw [Fin.sum_univ_two] at hJ
  change (1 - η) * (height (R.eval (x : ℚ)) + height (R.eval (y : ℚ))) ≤ _ at hJ
  set hx := height (x : ℚ)
  set hy := height (y : ℚ)
  have hwx := height_mul_le (E.eval (x : ℚ)) (Gl.eval (y : ℚ))
  have hEx := hCE (x : ℚ)
  have hGy := hCG (y : ℚ)
  rw [show (Gl.natDegree : ℝ) = (d : ℝ) + 1 - ℓ by
    have : ((Gl.natDegree + ℓ : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := by rw [hGldeg]
    push_cast at this; linarith] at hGy
  rw [hE] at hEx
  push_cast at hEx
  have hRx := hCR (x : ℚ)
  have hRy := hCR (y : ℚ)
  have hpos : 0 ≤ 1 - η := by
    rw [hη]
    have : 1 / (4 * (d : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith
  have hlow := mul_le_mul_of_nonneg_left
    (show (d : ℝ) * hx + d * hy - 2 * CR ≤ height (R.eval (x : ℚ)) + height (R.eval (y : ℚ)) by
      linarith) hpos
  have heq : (1 - η) * ((d : ℝ) * hx + d * hy - 2 * CR) =
      ((d : ℝ) - 1 / 4) * (hx + hy) - 2 * (1 - η) * CR := by
    rw [hη]; field_simp
  rw [heq] at hlow
  have hηle : 2 * (1 - η) * CR ≤ 2 * |CR| := by
    have : (1 - η) ≤ 1 := by linarith
    have h2 : (1 - η) * CR ≤ |CR| := by
      calc (1 - η) * CR ≤ (1 - η) * |CR| := mul_le_mul_of_nonneg_left (le_abs_self _) hpos
        _ ≤ 1 * |CR| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
        _ = |CR| := one_mul _
    linarith

  have hxy' : hx ≤ hy := by
    simp only [hx, hy, height_nat]
    apply log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    exact max_le_max le_rfl (by exact_mod_cast hxy)
  have hhy0 : 0 ≤ hy := height_nonneg _
  have hlogy : log (y : ℝ) ≤ hy := by
    simp only [hy, height_nat]
    rcases Nat.eq_zero_or_pos y with h | h
    · rw [h]; simp
    · exact log_le_log (by exact_mod_cast h) (le_max_right _ _)
  have hℓr : (3 : ℝ) * hy ≤ ℓ * hy :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hℓ) hhy0
  linarith [hJ, hJB, hwx, hEx, hGy, hlow, hηle, hxy', hℓr, hlogy]

end JSP773
end
end

/- CurveFinite -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

lemma emb_abv_natCast_lt_one_iff (v : Emb K) (p : Nat.Primes) (hv : v.base = some p) (n : ℕ) :
    v.abv (n : K) < 1 ↔ p.val ∣ n := by
  have : Fact p.val.Prime := ⟨p.2⟩
  rcases v with ⟨_ | q, σ⟩
  · cases hv
  · cases hv
    have h1 : (⟨some p, σ⟩ : Emb K).abv (n : K) = ‖(σ (n : K) : PadicAlgCl p.val)‖ := rfl
    rw [h1, map_natCast]
    have h2 : ((n : PadicAlgCl p.val)) = (((n : ℚ_[p.val])) : PadicAlgCl p.val) :=
      (map_natCast (algebraMap ℚ_[p.val] (PadicAlgCl p.val)) n).symm
    rw [h2, PadicAlgCl.norm_extends, Padic.norm_natCast_lt_one_iff]

lemma emb_abv_natCast_le_one (v : Emb K) (hv : v.base ≠ none) (n : ℕ) : v.abv (n : K) ≤ 1 :=
  (v.isNonarchimedean hv).apply_natCast_le_one (by simp) (by simp)

def blockMv (k : ℕ) (j : Fin 2) : MvPolynomial (Fin 2) K :=
  ∏ i ∈ Finset.Icc 1 k, (X j + C (i : K))

def tupPoly (k ℓ : ℕ) : Fin 4 → MvPolynomial (Fin 2) K :=
  ![1, X 0 + 1, X 1 + 1, blockMv k 0 * blockMv ℓ 1]

lemma eval_blockMv (k : ℕ) (j : Fin 2) (z : Fin 2 → K) :
    eval z (blockMv k j) = ∏ i ∈ Finset.Icc 1 k, (z j + (i : K)) := by
  simp [blockMv, map_prod]

lemma eval_blockMv_nat (k x : ℕ) (j : Fin 2) (z : Fin 2 → K) (hz : z j = x) :
    eval z (blockMv k j) = (blk k x : K) := by
  rw [eval_blockMv, hz, blk]; push_cast; rfl

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

def tup (k ℓ : ℕ) (f g : F) : Fin 4 → F := fun j => aeval ![f, g] (tupPoly k ℓ j)

def blockFn (k : ℕ) (f g : F) (j : Fin 2) : F := aeval ![f, g] (blockMv k j)

def IsSol (k ℓ : ℕ) (f g : F) (P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F) (x y : ℕ) :
    Prop :=
  P.Reg f ∧ P.Reg g ∧ P.res f = x ∧ P.res g = y ∧ x ≤ y ∧
    (blk k x).primeFactors = (blk ℓ y).primeFactors

lemma reg_vec {f g : F} {P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F}
    (hf : P.Reg f) (hg : P.Reg g) : ∀ i, P.Reg (![f, g] i) := by
  intro i; fin_cases i
  · exact hf
  · exact hg

lemma res_vec {f g : F} {P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} {x y : ℕ}
    (hx : P.res f = x) (hy : P.res g = y) :
    P.res ∘ ![f, g] = ![(x : K), (y : K)] := by
  funext i; fin_cases i
  · exact hx
  · exact hy

def tupVal (k ℓ x y : ℕ) : Fin 4 → ℕ := ![1, x + 1, y + 1, blk k x * blk ℓ y]

lemma res_tup [PlaceTheory] {k ℓ : ℕ} {f g : F} {P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} {x y : ℕ}
    (hf : P.Reg f) (hg : P.Reg g) (hx : P.res f = x) (hy : P.res g = y) :
    P.res ∘ tup k ℓ f g = fun j => ((tupVal k ℓ x y j : ℕ) : K) := by
  funext j
  simp only [Function.comp_apply, tup]
  rw [P.res_mv (reg_vec hf hg), res_vec hx hy]
  fin_cases j
  · simp [tupPoly, tupVal]
  · simp [tupPoly, tupVal]
  · simp [tupPoly, tupVal]
  · simp only [tupPoly, tupVal, Fin.reduceFinMk, Matrix.cons_val, map_mul]
    rw [eval_blockMv_nat k x 0 _ rfl, eval_blockMv_nat ℓ y 1 _ rfl]
    push_cast; rfl

lemma res_blockFn [PlaceTheory] {k : ℕ} {f g : F} {P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} {x y : ℕ}
    (hf : P.Reg f) (hg : P.Reg g) (hx : P.res f = x) (hy : P.res g = y) (j : Fin 2) :
    P.res (blockFn k f g j) = (blk k (![x, y] j) : K) := by
  simp only [blockFn]
  rw [P.res_mv (reg_vec hf hg), res_vec hx hy]
  fin_cases j
  · exact eval_blockMv_nat k x 0 _ rfl
  · exact eval_blockMv_nat k y 1 _ rfl

lemma tupVal_pos (k ℓ x y : ℕ) (j : Fin 4) : 0 < tupVal k ℓ x y j := by
  fin_cases j <;> simp [tupVal, blk_pos]

lemma one_add_dvd_blk {k : ℕ} (hk : 1 ≤ k) (x : ℕ) : x + 1 ∣ blk k x := by
  unfold blk
  exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)

lemma charge_hyp {k ℓ x y : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ ℓ)
    (hpf : (blk k x).primeFactors = (blk ℓ y).primeFactors) (E : OAI.NumberTheory.Vojta.Unbounded.Four.Num) [NumberField E]
    (v : Emb K) (hv : v.base ≠ none)
    (hc : charge E (fun j => ((tupVal k ℓ x y j : ℕ) : K)) v ≠ 0) :
    v.abv (blk k x : K) < 1 ∧ v.abv (blk ℓ y : K) < 1 := by
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hv
  have hne : ¬ ∀ i j, v.abv ((tupVal k ℓ x y i : ℕ) : K) = v.abv ((tupVal k ℓ x y j : ℕ) : K) := by
    intro h; apply hc; unfold charge; rw [if_pos h]

  have hsome : ∃ i, v.abv ((tupVal k ℓ x y i : ℕ) : K) < 1 := by
    by_contra hcon
    push Not at hcon
    apply hne
    intro i j
    have hi := le_antisymm (emb_abv_natCast_le_one v hv _) (hcon i)
    have hj := le_antisymm (emb_abv_natCast_le_one v hv _) (hcon j)
    rw [hi, hj]
  obtain ⟨i, hi⟩ := hsome
  rw [emb_abv_natCast_lt_one_iff v p hp] at hi
  have hN : p.val ∣ blk k x * blk ℓ y := by
    fin_cases i
    · simp [tupVal] at hi
      exact absurd hi p.2.ne_one
    · exact (hi.trans (one_add_dvd_blk hk x)).mul_right _
    · exact (hi.trans (one_add_dvd_blk hl y)).mul_left _
    · exact hi
  have hpk : p.val ∣ blk k x ∧ p.val ∣ blk ℓ y := by
    have hmem : ∀ n : ℕ, n ≠ 0 → (p.val ∣ n ↔ p.val ∈ n.primeFactors) := fun n hn => by
      rw [Nat.mem_primeFactors]; exact ⟨fun h => ⟨p.2, h, hn⟩, fun h => h.2.1⟩
    have h1 := hmem _ (blk_pos k x).ne'
    have h2 := hmem _ (blk_pos ℓ y).ne'
    rcases (Nat.Prime.dvd_mul p.2).mp hN with h | h
    · exact ⟨h, h2.mpr (hpf ▸ h1.mp h)⟩
    · exact ⟨h1.mpr (hpf.symm ▸ h2.mp h), h⟩
  exact ⟨(emb_abv_natCast_lt_one_iff v p hp _).mpr hpk.1,
    (emb_abv_natCast_lt_one_iff v p hp _).mpr hpk.2⟩

lemma exists_weight (L dV R : ℝ) (g : ℕ) (hL : 0 < L) (hdV : 0 ≤ dV) (H : 2 ≤ g ∨ dV < R) :
    ∃ c : ℝ, 0 < c ∧ c * dV < L ∧ (2 ≤ g ∨ L < c * R) := by
  rcases H with H | H
  · refine ⟨L / (2 * (dV + 1)), by positivity, ?_, Or.inl H⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  · have hR : 0 < R + dV := by linarith
    refine ⟨2 * L / (R + dV), by positivity, ?_, Or.inr ?_⟩
    · rw [div_mul_eq_mul_div, div_lt_iff₀ hR]; nlinarith
    · rw [div_mul_eq_mul_div, lt_div_iff₀ hR]; nlinarith

lemma nat_mem (E : OAI.NumberTheory.Vojta.Unbounded.Four.Num) (n : ℕ) : (n : K) ∈ E :=
  IntermediateField.natCast_mem E n

lemma log_le_hgt (k ℓ x y : ℕ) :
    Real.log ((y : ℝ) + 1) ≤ hgt (fun j => ((tupVal k ℓ x y j : ℕ) : K)) := by
  have hfin : (Set.range fun j => (tupVal k ℓ x y j : ℤ)).Finite := Set.finite_range _
  have h := projectiveHeight_intCast_of_one K hfin 0 (by simp [tupVal])
  simp only [Int.cast_natCast] at h
  rw [hgt, h]
  apply Real.log_le_log (by positivity)
  refine le_ciSup_of_le (Set.finite_range _).bddAbove 2 ?_
  simp only [tupVal, Matrix.cons_val, Int.norm_natCast]
  push_cast; rfl

theorem curve_finite (k ℓ : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (f g : F)
    (hgen : IntermediateField.adjoin K ({f, g} : Set F) = ⊤)
    (H : 2 ≤ genus F ∨ (deg (commonZeros (blockFn k f g 0) (blockFn ℓ f g 1)) : ℝ) <
      2 * (genus F : ℝ) - 2 + (OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g)).ncard) :
    {q : ℕ × ℕ | ∃ P, IsSol k ℓ f g P q.1 q.2}.Finite := by
  haveI := functionFieldTheory
  haveI := heightMachine
  set S := {q : ℕ × ℕ | ∃ P, IsSol k ℓ f g P q.1 q.2} with hSdef
  rcases Set.eq_empty_or_nonempty S with hS | ⟨⟨x0, y0⟩, P0, hP0⟩
  · rw [hS]; exact Set.finite_empty
  set T := tup k ℓ f g with hTdef
  set A := blockFn k f g 0
  set B := blockFn ℓ f g 1
  obtain ⟨hf0, hg0, hx0, hy0, -, -⟩ := hP0
  dsimp only at hx0 hy0
  have hT0 : ∀ i, T i ≠ 0 := by
    intro i hi
    have h := congrFun (res_tup (k := k) (ℓ := ℓ) hf0 hg0 hx0 hy0) i
    simp only [Function.comp_apply] at h
    rw [hTdef] at hi
    rw [hi, P0.res_zero] at h
    exact (Nat.cast_ne_zero.mpr (tupVal_pos k ℓ x0 y0 i).ne') h.symm
  have hA0 : A ≠ 0 := by
    intro hi
    have h : P0.res A = _ := res_blockFn (k := k) hf0 hg0 hx0 hy0 0
    rw [hi, P0.res_zero] at h
    exact (Nat.cast_ne_zero.mpr (blk_pos k _).ne') h.symm
  have hT1 : T 1 = f + 1 := by simp [hTdef, tup, tupPoly]
  have hT2 : T 2 = g + 1 := by simp [hTdef, tup, tupPoly]
  have hadj : IntermediateField.adjoin K (Set.range T) = ⊤ := by
    rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    intro z hz
    rcases hz with hz | hz
    · have : f = T 1 - 1 := by rw [hT1]; ring
      rw [hz, this]
      exact sub_mem (IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩) (one_mem _)
    · have h : g = T 2 - 1 := by rw [hT2]; ring
      rw [Set.mem_singleton_iff.mp hz, h]
      exact sub_mem (IntermediateField.subset_adjoin _ _ ⟨2, rfl⟩) (one_mem _)

  by_cases hnc : Nonconstant (T 3)
  swap
  · obtain ⟨a, ha⟩ : ∃ a : K, algebraMap K F a = T 3 := not_not.mp hnc
    set N := blk k x0 * blk ℓ y0
    have key : ∀ x y P, IsSol k ℓ f g P x y → blk k x * blk ℓ y = N := by
      rintro x y P ⟨hf, hg, hx, hy, -, -⟩
      have e : ∀ P' : OAI.NumberTheory.Vojta.Unbounded.Four.Place F,
          P'.res (tup k ℓ f g 3) = a := fun P' => by
        rw [← (show T 3 = tup k ℓ f g 3 from rfl), ← ha, P'.res_algebraMap]
      have h1 := congrFun (res_tup (k := k) (ℓ := ℓ) hf hg hx hy) 3
      have h2 := congrFun (res_tup (k := k) (ℓ := ℓ) hf0 hg0 hx0 hy0) 3
      simp only [Function.comp_apply] at h1 h2
      rw [e] at h1 h2
      have h3 : tupVal k ℓ x y 3 = tupVal k ℓ x0 y0 3 := by exact_mod_cast h1.symm.trans h2
      simpa [tupVal] using h3
    refine ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset ?_
    rintro ⟨x, y⟩ ⟨P, hP⟩
    have hN := key x y P hP
    have hx1 : x + 1 ≤ blk k x := Nat.le_of_dvd (blk_pos k x) (one_add_dvd_blk hk x)
    have hy1 : y + 1 ≤ blk ℓ y := Nat.le_of_dvd (blk_pos ℓ y) (one_add_dvd_blk hl y)
    have hbx := Nat.le_mul_of_pos_right (blk k x) (blk_pos ℓ y)
    have hby := Nat.le_mul_of_pos_left (blk ℓ y) (blk_pos k x)
    constructor <;> simp only [Set.mem_Iic] <;> omega

  set V := commonZeros A B
  set L : ℝ := (deg (lineDiv T) : ℝ) with hLdef
  have hL : 0 < L := by
    have h3 : -divs (T 3) ≤ lineDiv T := by
      unfold lineDiv; exact Finset.le_sup' (fun i => -divs (T i)) (@Finset.mem_univ _ (Fintype.ofFinite (Fin 4)) _)
    have h0 : (0 : Divisor F) ≤ lineDiv T := by
      have := (show -divs (T 0) ≤ lineDiv T by
        unfold lineDiv; exact Finset.le_sup' (fun i => -divs (T i)) (@Finset.mem_univ _ (Fintype.ofFinite (Fin 4)) _))
      simpa [hTdef, tup, tupPoly] using this
    have hp : poles (T 3) ≤ lineDiv T := sup_le h3 h0
    have := deg_mono hp
    rw [deg_poles] at this
    have := hnc.fdeg_pos
    rw [hLdef]; exact_mod_cast (show (0 : ℤ) < deg (lineDiv T) by omega)
  set dV : ℝ := (deg V : ℝ) with hdVdef
  have hdV : 0 ≤ dV := by
    have := deg_mono (commonZeros_nonneg A B hA0)
    rw [map_zero] at this
    rw [hdVdef]; exact_mod_cast this
  obtain ⟨c, hc, hcV, hcR⟩ := exists_weight L dV _ (genus F) hL hdV H
  obtain ⟨C1, hC1⟩ := sufficiency_uncond F T hT0 hadj c hc hcR 1 one_pos
  obtain ⟨s, C2, hC2⟩ := rad_le_commonZeros A B hA0 T
  obtain ⟨E₀, hE₀, hG⟩ := HeightMachine.res_mem ({f, g} : Set F) hgen s
  have := hE₀
  obtain ⟨C3, hC3⟩ := HeightMachine.divHt_lineDiv T hT0
  set δ : ℝ := (L - c * dV) / (2 * L) with hδdef
  have hδ : 0 < δ := by rw [hδdef]; apply div_pos <;> linarith
  have hδ1 : δ ≤ 1 := by
    rw [hδdef, div_le_one (by linarith)]; nlinarith
  obtain ⟨C4, hC4⟩ := HeightMachine.divHt_lower ![lineDiv T, V] ![1 - δ, -c] (by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hLdef, ← hdVdef]
    have : (1 - δ) * L = L - (L - c * dV) / 2 := by rw [hδdef]; field_simp
    nlinarith)
  set M : ℝ := (1 - δ) * C3 - C4 + c * C2 + C1 * OAI.NumberTheory.Vojta.Unbounded.cost 1 E₀
  set N : ℕ := ⌈Real.exp (M / δ)⌉₊
  have hbad := Filter.eventually_cofinite.mp hG
  refine (((Set.finite_Iic N).prod (Set.finite_Iic N)).union
    (hbad.biUnion (t := fun P => {q : ℕ × ℕ | IsSol k ℓ f g P q.1 q.2}) fun P _ => ?_)).subset ?_
  · apply Set.Subsingleton.finite
    rintro ⟨x, y⟩ ⟨-, -, hx, hy, -, -⟩ ⟨x', y'⟩ ⟨-, -, hx', hy', -, -⟩
    have e1 : (x : K) = x' := hx.symm.trans hx'
    have e2 : (y : K) = y' := hy.symm.trans hy'
    simp only [Prod.mk.injEq]
    exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
  rintro ⟨x, y⟩ ⟨P, hP⟩
  by_cases hPg : P ∈ {P | ¬ ∀ E ≥ E₀, (∀ x ∈ ({f, g} : Set F), P.res x ∈ E) →
      ∀ x ∈ s, P.res x ∈ E}
  · exact Or.inr (Set.mem_biUnion hPg hP)
  left
  simp only [Set.mem_setOf_eq, not_not] at hPg
  obtain ⟨hf, hg, hx, hy, hxy, hpf⟩ := hP
  have hres := res_tup (k := k) (ℓ := ℓ) hf hg hx hy
  have hs : ∀ z ∈ s, P.res z ∈ E₀ := hPg E₀ le_rfl (by
    intro z hz
    rcases hz with hz | hz
    · rw [hz, hx]; exact nat_mem _ _
    · rw [Set.mem_singleton_iff.mp hz, hy]; exact nat_mem _ _)
  have h1 := hC1 P E₀ (fun i => by
    have := congrFun hres i; simp only [Function.comp_apply] at this
    rw [this]; exact nat_mem _ _)
  have hA := res_blockFn (k := k) hf hg hx hy 0
  have hB := res_blockFn (k := ℓ) hf hg hx hy 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hA hB
  have h2 := hC2 P E₀ hs
    (fun i => by
      have := congrFun hres i; simp only [Function.comp_apply] at this
      rw [this]; exact nat_mem _ _)
    (fun i => by
      have := congrFun hres i; simp only [Function.comp_apply] at this
      rw [this]; exact Nat.cast_ne_zero.mpr (tupVal_pos k ℓ x y i).ne')
    (by rw [hA]; exact Nat.cast_ne_zero.mpr (blk_pos k x).ne')
    (by rw [hB]; exact Nat.cast_ne_zero.mpr (blk_pos ℓ y).ne')
    (fun v hv hch => by
      rw [hres] at hch
      rw [hA, hB]
      exact charge_hyp hk hl hpf E₀ v hv hch)
  have h3 := hC3 P
  have h4 := hC4 P
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h4
  have hcost : OAI.NumberTheory.Vojta.Unbounded.cost 1 E₀ = OAI.NumberTheory.Vojta.Unbounded.cost 1 E₀ := rfl
  set h := hgt (P.res ∘ T)
  have hh : hgt (fun i => P.res (T i)) = h := rfl
  rw [hh] at h3
  have k1 : c * rad E₀ (P.res ∘ T) ≤ c * (divHt P V + C2) := mul_le_mul_of_nonneg_left h2 hc.le
  have k2 : (1 - δ) * divHt P (lineDiv T) ≤ (1 - δ) * (h + C3) :=
    mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp h3).2]) (by linarith)
  have hδh : δ * h ≤ M := by simp only [M]; nlinarith
  have hlog : Real.log ((y : ℝ) + 1) ≤ M / δ := by
    have := log_le_hgt k ℓ x y
    rw [← hres] at this
    rw [le_div_iff₀ hδ]
    nlinarith
  have hy' : (y : ℝ) + 1 ≤ Real.exp (M / δ) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < y + 1)]
    exact Real.exp_le_exp.mpr hlog
  have hyN : y ≤ N := by
    have := Nat.le_ceil (Real.exp (M / δ))
    have : (y : ℝ) ≤ N := by linarith
    exact_mod_cast this
  exact ⟨Set.mem_Iic.mpr (hxy.trans hyN), Set.mem_Iic.mpr hyN⟩

end JSP773
end
end

/- Gluing -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

def uf (s : Curve) : s.Fn := s.χ 0 - 1

def vf (s : Curve) : s.Fn := s.χ 1 - 1

def Exceptional (k ℓ : ℕ) (s : Curve) : Prop :=
  ¬ (2 ≤ genus s.Fn ∨
    (deg (commonZeros (blockFn k (uf s) (vf s) 0) (blockFn ℓ (uf s) (vf s) 1)) : ℝ) <
      2 * (genus s.Fn : ℝ) - 2 +
        (OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ (uf s) (vf s))).ncard)

lemma adjoin_uv (s : Curve) : IntermediateField.adjoin K ({uf s, vf s} : Set s.Fn) = ⊤ := by
  apply s.eq_top
  intro i
  fin_cases i
  · have : s.χ 0 = uf s + 1 := by simp [uf]
    rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, this]
    exact add_mem (IntermediateField.subset_adjoin _ _ (by simp)) (one_mem _)
  · have : s.χ 1 = vf s + 1 := by simp [vf]
    rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, this]
    exact add_mem (IntermediateField.subset_adjoin _ _ (by simp)) (one_mem _)

lemma exists_lift_reg [PlaceTheory] (s : Curve) {z : Fin 2 → K} (hz : z ∈ locus s.poly) :
    ∃ P : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn,
      (∀ i, P.Reg (s.χ i)) ∧ ∀ i, P.res (s.χ i) = z i := by
  let g := Ideal.Quotient.liftₐ s.ideal (aeval z) fun q hq ↦ by
    rw [aeval_eq_eval]
    exact (locus_subset_of_dvd (Ideal.mem_span_singleton.mp hq) hz).2
  obtain ⟨P, hP⟩ := exists_extends (IsScalarTower.toAlgHom K s.CoordRing s.Fn)
    (IsFractionRing.injective ..) g
  exact ⟨P, fun i ↦ (hP _).1, fun i ↦ (hP _).2.trans (aeval_X z i)⟩

def pt (x y : ℕ) : Fin 2 → K := ![(x : K) + 1, (y : K) + 1]

lemma U_pt (x y : ℕ) : U (pt x y) := by
  intro i
  fin_cases i <;> simp [coords, pt]
  · exact_mod_cast Nat.succ_ne_zero x
  · exact_mod_cast Nat.succ_ne_zero y
  · intro h
    have : ((x + y + 3 : ℕ) : K) = 0 := by push_cast; linear_combination -h
    exact (Nat.cast_ne_zero.mpr (by omega)) this

lemma sol_of_locus [PlaceTheory] (s : Curve) {k ℓ x y : ℕ} (hxy : x ≤ y)
    (hpf : (blk k x).primeFactors = (blk ℓ y).primeFactors)
    (h : eval (pt x y) s.poly = 0) : ∃ P, IsSol k ℓ (uf s) (vf s) P x y := by
  obtain ⟨P, hr, hres⟩ := exists_lift_reg s ⟨U_pt x y, h⟩
  refine ⟨P, P.reg_sub (hr 0) P.reg_one, P.reg_sub (hr 1) P.reg_one, ?_, ?_, hxy, hpf⟩
  · rw [uf, P.res_sub (hr 0) P.reg_one, hres, P.res_one]; simp [pt]
  · rw [vf, P.res_sub (hr 1) P.reg_one, hres, P.res_one]; simp [pt]

def shiftHom : Poly →ₐ[K] Poly := aeval (fun i => X i - 1)

def unshiftHom : Poly →ₐ[K] Poly := aeval (fun i => X i + 1)

lemma unshift_shift (p : Poly) : unshiftHom (shiftHom p) = p := by
  have h : unshiftHom.comp shiftHom = AlgHom.id K Poly := by
    apply MvPolynomial.algHom_ext; intro i; simp [shiftHom, unshiftHom]
  exact AlgHom.congr_fun h p

lemma eval_shift (p : Poly) (z : Fin 2 → K) :
    eval z (shiftHom p) = eval (fun i => z i - 1) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [shiftHom]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [shiftHom] at hp ⊢; rw [hp]; exact Or.inl rfl

lemma eval_shift_map (Q : MvPolynomial (Fin 2) ℚ) (x y : ℕ) :
    eval (pt x y) (shiftHom (map (algebraMap ℚ K) Q)) =
      algebraMap ℚ K (eval ![(x : ℚ), (y : ℚ)] Q) := by
  rw [eval_shift, eval_map]
  show _ = algebraMap ℚ K (eval₂ (RingHom.id ℚ) _ Q)
  rw [eval₂_comp_left]
  congr 1 with i
  fin_cases i <;> simp [pt]

def mon (p : Poly) : Poly := p * C (MonomialOrder.lex.leadingCoeff p)⁻¹

lemma planeCurve_mon {p : Poly} (hp : Irreducible p) (h : (locus p).Nonempty) :
    PlaneCurve (mon p) := by
  let c := MonomialOrder.lex.leadingCoeff p
  have hc : c ≠ 0 := MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hp.ne_zero
  have hu : IsUnit c⁻¹ := isUnit_iff_ne_zero.mpr <| inv_ne_zero hc
  have ha := associated_mul_unit_right p _ (hu.map C)
  refine ⟨ha.irreducible hp, ?_, h.mono (locus_subset_of_dvd ha.dvd)⟩
  rw [mon, MonomialOrder.leadingCoeff_mul, MonomialOrder.leadingCoeff_C]
  exact mul_inv_cancel₀ hc

lemma eval_mon (p : Poly) (z : Fin 2 → K) (h : eval z p = 0) : eval z (mon p) = 0 := by
  simp [mon, h]

lemma eval_mon_eq_zero {p : Poly} (hp : p ≠ 0) (z : Fin 2 → K) :
    eval z (mon p) = 0 ↔ eval z p = 0 := by
  have hc : MonomialOrder.lex.leadingCoeff p ≠ 0 :=
    MonomialOrder.lex.leadingCoeff_ne_zero_iff.mpr hp
  simp [mon, hc]

theorem reduce_to_curves (k ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) :
    ∃ ps : Finset Poly, (∀ p ∈ ps, ∃ s : Curve, s.poly = p ∧ Exceptional k ℓ s) ∧
      {q : ℕ × ℕ | q.1 ≤ q.2 ∧ (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧
        ∀ p ∈ ps, eval (pt q.1 q.2) p ≠ 0}.Finite := by
  classical
  have := functionFieldTheory
  obtain ⟨Q, hQ, B, hB⟩ := surface_step k ℓ hℓ hk
  set Q' : Poly := shiftHom (map (algebraMap ℚ K) Q) with hQ'def
  have hQ' : Q' ≠ 0 := by
    intro h
    have h1 := unshift_shift (map (algebraMap ℚ K) Q)
    rw [← hQ'def, h, map_zero] at h1
    apply hQ
    apply map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
    rw [← h1, map_zero]
  set fs := (UniqueFactorizationMonoid.factors Q').toFinset
  let good : Poly → Prop := fun p =>
    (locus p).Nonempty ∧ ∃ hc : PlaneCurve (mon p), Exceptional k ℓ ⟨mon p, hc⟩
  set ps := (fs.filter good).image mon
  refine ⟨ps, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨-, -, hc, hex⟩ := Finset.mem_filter.mp hp
    exact ⟨⟨mon p, hc⟩, rfl, hex⟩
  set N : ℕ := ⌈Real.exp B⌉₊
  let Sp : Poly → Set (ℕ × ℕ) := fun p => {q | q.1 ≤ q.2 ∧
    (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧ eval (pt q.1 q.2) p = 0 ∧
    ∀ p' ∈ ps, eval (pt q.1 q.2) p' ≠ 0}
  have hSp : ∀ p ∈ fs, (Sp p).Finite := by
    intro p hp
    have hpm : p ∈ UniqueFactorizationMonoid.factors Q' := Multiset.mem_toFinset.mp hp
    have hirr := UniqueFactorizationMonoid.irreducible_of_factor p hpm
    by_cases hl : (locus p).Nonempty
    swap
    · convert Set.finite_empty
      ext ⟨x, y⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, -, h0, -⟩
      exact hl ⟨_, U_pt x y, h0⟩
    have hc := planeCurve_mon hirr hl
    set s : Curve := ⟨mon p, hc⟩
    by_cases hex : Exceptional k ℓ s
    · convert Set.finite_empty
      ext ⟨x, y⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨-, -, h0, hne⟩
      have hmem : mon p ∈ ps :=
        Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hl, hc, hex⟩, rfl⟩
      exact hne _ hmem (eval_mon p _ h0)
    · have H := not_not.mp hex
      refine (curve_finite k ℓ (by omega) (by omega) (uf s) (vf s) (adjoin_uv s) H).subset ?_
      rintro ⟨x, y⟩ ⟨hxy, hpf, h0, -⟩
      exact sol_of_locus s hxy hpf (eval_mon p _ h0)
  refine (((Set.finite_Iic N).prod (Set.finite_Iic N)).union
    (fs.finite_toSet.biUnion hSp)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hpf, hne⟩
  by_cases hQ0 : eval ![(x : ℚ), (y : ℚ)] Q ≠ 0
  · left
    have hlog := hB x y hxy hpf hQ0
    have hyN : y ≤ N := by
      have h1 : (y : ℝ) ≤ Real.exp B := by
        rcases Nat.eq_zero_or_pos y with h | h
        · rw [h]; simp; positivity
        · have hy : (0 : ℝ) < y := by exact_mod_cast h
          rw [← Real.exp_log hy]; exact Real.exp_le_exp.mpr hlog
      have := Nat.le_ceil (Real.exp B)
      exact_mod_cast h1.trans this
    exact ⟨Set.mem_Iic.mpr (hxy.trans hyN), Set.mem_Iic.mpr hyN⟩
  · right
    push Not at hQ0
    have hz : eval (pt x y) Q' = 0 := by rw [hQ'def, eval_shift_map, hQ0, map_zero]
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hQ'
    rw [← hu, map_mul] at hz
    have hu0 : eval (pt x y) (u : Poly) ≠ 0 := ((u.isUnit).map (eval (pt x y))).ne_zero
    have hprod := (mul_eq_zero.mp hz).resolve_right hu0
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod
    obtain ⟨p, hpm, hp0⟩ := Multiset.mem_map.mp hprod
    exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hpm) ⟨hxy, hpf, hp0, hne⟩

end JSP773
end
end

/- Exceptional -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.CurveHeight
open OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

variable {F : Type} [Field F] [Algebra K F]

def poleSet (f g : F) : Set (OAI.NumberTheory.Vojta.Unbounded.Four.Place F) :=
  {P | P.ord f < 0 ∨ P.ord g < 0}

def czSet (a b : F) : Set (OAI.NumberTheory.Vojta.Unbounded.Four.Place F) :=
  {P | 0 < P.ord a ∧ 0 < P.ord b}

lemma ord_add_algebraMap_of_neg (P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F) {f : F}
    (hf : P.ord f < 0) (a : K) : P.ord (f + algebraMap K F a) = P.ord f :=
  P.ord_add_of_lt (P.ne_zero_of_ord_ne hf.ne) (by rw [P.ord_algebraMap]; exact hf)

lemma ord_block_neg (P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F) {f : F}
    (hf : P.ord f < 0) (s : Finset ℕ) (hs : s.Nonempty) :
    P.ord (∏ i ∈ s, (f + algebraMap K F (i : K))) < 0 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [Finset.prod_singleton, ord_add_algebraMap_of_neg P hf]; exact hf
  | cons a s ha hs ih =>
    rw [Finset.prod_cons]
    have h1 := ord_add_algebraMap_of_neg P hf (a : K)
    have hne : P.ord (∏ i ∈ s, (f + algebraMap K F (i : K))) ≠ 0 := ih.ne
    rw [P.ord_mul (P.ne_zero_of_ord_ne (by rw [h1]; exact hf.ne)) (P.ne_zero_of_ord_ne hne), h1]
    omega

lemma blockFn_zero (k : ℕ) (f g : F) :
    blockFn k f g 0 = ∏ i ∈ Finset.Icc 1 k, (f + algebraMap K F (i : K)) := by
  simp [blockFn, blockMv, map_prod]

lemma blockFn_one (k : ℕ) (f g : F) :
    blockFn k f g 1 = ∏ i ∈ Finset.Icc 1 k, (g + algebraMap K F (i : K)) := by
  simp [blockFn, blockMv, map_prod]

lemma tup_zero (k ℓ : ℕ) (f g : F) : tup k ℓ f g 0 = 1 := by simp [tup, tupPoly]
lemma tup_one (k ℓ : ℕ) (f g : F) : tup k ℓ f g 1 = f + 1 := by simp [tup, tupPoly]
lemma tup_two (k ℓ : ℕ) (f g : F) : tup k ℓ f g 2 = g + 1 := by simp [tup, tupPoly]
lemma tup_three (k ℓ : ℕ) (f g : F) :
    tup k ℓ f g 3 = blockFn k f g 0 * blockFn ℓ f g 1 := by
  simp [tup, tupPoly, blockFn]

lemma czSet_subset_marks (k ℓ : ℕ) (f g : F) :
    czSet (blockFn k f g 0) (blockFn ℓ f g 1) ⊆
      OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g) := by
  rintro P ⟨ha, hb⟩
  refine ⟨3, 0, ?_⟩
  rw [tup_three, tup_zero, P.ord_mul (P.ne_zero_of_ord_ne ha.ne') (P.ne_zero_of_ord_ne hb.ne'),
    P.ord_one]
  omega

lemma poleSet_subset_marks (k ℓ : ℕ) (f g : F) :
    poleSet f g ⊆ OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g) := by
  rintro P (h | h)
  · refine ⟨1, 0, ?_⟩
    have := ord_add_algebraMap_of_neg P h 1
    rw [map_one] at this
    rw [tup_one, tup_zero, this, P.ord_one]; exact h.ne
  · refine ⟨2, 0, ?_⟩
    have := ord_add_algebraMap_of_neg P h 1
    rw [map_one] at this
    rw [tup_two, tup_zero, this, P.ord_one]; exact h.ne

lemma poleSet_disjoint_czSet (k ℓ : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (f g : F) :
    Disjoint (poleSet f g) (czSet (blockFn k f g 0) (blockFn ℓ f g 1)) := by
  rw [Set.disjoint_left]
  rintro P (h | h) ⟨ha, hb⟩
  · have := ord_block_neg P h (Finset.Icc 1 k) (Finset.nonempty_Icc.mpr hk)
    rw [blockFn_zero] at ha; omega
  · have := ord_block_neg P h (Finset.Icc 1 ℓ) (Finset.nonempty_Icc.mpr hl)
    rw [blockFn_one] at hb; omega

variable [IsCurve F]

lemma deg_commonZeros [FinitenessOfSupport] (a b : F) :
    deg (commonZeros a b) = (czSet a b).ncard := by
  classical
  unfold commonZeros
  rw [map_sum]
  simp only [deg_single, Finset.sum_const]
  have : czSet a b = ↑((divs a).support.filter (fun Q => 0 < Q.ord a ∧ 0 < Q.ord b)) := by
    ext Q
    simp only [czSet, Set.mem_ofPred_eq, Finset.coe_filter, Finsupp.mem_support_iff]
    rw [divs_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1.ne', h1, h2⟩
    · rintro ⟨-, h⟩; exact h
  rw [this, Set.ncard_coe_finset]
  simp

lemma poleSet_nonempty [DivisorTheory] (f g : F)
    (hgen : IntermediateField.adjoin K ({f, g} : Set F) = ⊤) : (poleSet f g).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
  have hc : ∀ x ∈ ({f, g} : Set F), ¬ Nonconstant x := by
    intro x hx hnc
    obtain ⟨P, hP⟩ := hnc.exists_pole
    rcases hx with rfl | hx
    · exact hne P (Or.inl hP)
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hne P (Or.inr hP)
  have hbot : IntermediateField.adjoin K ({f, g} : Set F) = ⊥ := by
    rw [IntermediateField.adjoin_eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp (hc x hx)
    exact IntermediateField.algebraMap_mem _ a
  obtain ⟨x, hx⟩ := exists_nonconstant F
  have hmem : x ∈ (⊥ : IntermediateField K F) := by
    rw [← hbot, hgen]; trivial
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hmem
  exact hx ⟨a, ha⟩

theorem exceptional_shape [DivisorTheory] (k ℓ : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (f g : F)
    (hgen : IntermediateField.adjoin K ({f, g} : Set F) = ⊤)
    (hE : ¬ (2 ≤ genus F ∨ (deg (commonZeros (blockFn k f g 0) (blockFn ℓ f g 1)) : ℝ) <
      2 * (genus F : ℝ) - 2 + (OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g)).ncard)) :
    genus F = 0 ∧
      (OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g) \
        czSet (blockFn k f g 0) (blockFn ℓ f g 1)).ncard ≤ 2 ∧
      poleSet f g ⊆ OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g) \
        czSet (blockFn k f g 0) (blockFn ℓ f g 1) ∧
      (poleSet f g).Nonempty := by
  set M := OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g)
  set Cz := czSet (blockFn k f g 0) (blockFn ℓ f g 1)
  push Not at hE
  obtain ⟨hg, hd⟩ := hE
  have hMf : M.Finite := marks_finite _
  have hsub : Cz ⊆ M := czSet_subset_marks k ℓ f g
  have hdiff : (M \ Cz).ncard = M.ncard - Cz.ncard := Set.ncard_sdiff hsub (hMf.subset hsub)
  have hle : Cz.ncard ≤ M.ncard := Set.ncard_le_ncard hsub hMf
  rw [deg_commonZeros] at hd
  have hd' : 2 * genus F + M.ncard ≤ Cz.ncard + 2 := by
    have : (2 * (genus F : ℝ) - 2 + M.ncard) ≤ Cz.ncard := by exact_mod_cast hd
    exact_mod_cast (by linarith : (2 * (genus F : ℝ) + M.ncard) ≤ Cz.ncard + 2)
  have hI : poleSet f g ⊆ M \ Cz := fun P hP =>
    ⟨poleSet_subset_marks k ℓ f g hP,
      Set.disjoint_left.mp (poleSet_disjoint_czSet k ℓ hk hl f g) hP⟩
  have hne := poleSet_nonempty f g hgen
  have hpos : 0 < (M \ Cz).ncard :=
    (Set.ncard_pos (hMf.sdiff)).mpr (hne.mono hI)
  have hg0 : genus F = 0 := by omega
  exact ⟨hg0, by omega, hI, hne⟩

theorem exceptional_curve_shape (k ℓ : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (s : Curve)
    (h : Exceptional k ℓ s) :
    genus s.Fn = 0 ∧
      (OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ (uf s) (vf s)) \
        czSet (blockFn k (uf s) (vf s) 0) (blockFn ℓ (uf s) (vf s) 1)).ncard ≤ 2 ∧
      poleSet (uf s) (vf s) ⊆ OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ (uf s) (vf s)) \
        czSet (blockFn k (uf s) (vf s) 0) (blockFn ℓ (uf s) (vf s) 1) ∧
      (poleSet (uf s) (vf s)).Nonempty := by
  have := functionFieldTheory
  exact exceptional_shape k ℓ hk hl (uf s) (vf s) (adjoin_uv s) h

end JSP773
end
end

/- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.FirstOrderTest -/
section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open scoped Classical

variable {k : Type} [Field k]

def Source (g : ℕ) (a b : k) : Prop :=
  g = 0 ∨ g = 1 ∧ 4 * a^3 + 27 * b^2 ≠ 0

def On (g : ℕ) (a b : k) (p : Fin 3 → k) : Prop :=
  p = 0 ∨ p 0 = 1 ∧ (if g = 0 then p 2 = 0 else p 2 ^ 2 = p 1 ^ 3 + a * p 1 + b)

def Valid (g j : ℕ) : Prop := g = 0 ∨ j ≠ 1

def term (g j : ℕ) (x y : k) : k :=
  if g = 0 then x^j else if j % 2 = 0 then x^(j/2) else x^((j-3)/2)*y

def wt (g m j : ℕ) (p : Fin 3 → k) : k :=
  if Valid g j then (if p 0 = 0 then if j = m then 1 else 0 else term g j (p 1) (p 2)) else 0

def ev (g : ℕ) {m : ℕ} (s : Fin (m+1) → k) (p : Fin 3 → k) : k :=
  ∑ j, s j * wt g m j p

def Conditions (S : (Fin 3 → k) → Prop) (r : ℕ) (f : MvPolynomial (Fin 2) k)
    (v : Fin 4 → (Fin 3 → k) → k) : Prop :=
  (∀ p, S p → (∑ i, v i p) = 0) ∧
  (∀ p, S p → ∃ i, v i p ≠ 0) ∧
  (∀ i, ∃ p, S p ∧ v i p ≠ 0) ∧
  (∀ p, S p → v 0 p ≠ 0 → f.eval ![v 1 p / v 0 p, v 2 p / v 0 p] = 0) ∧
  (∃ mark : Fin r → Fin 3 → k, Function.Injective mark ∧
    ∀ p, (∃ j, mark j = p) ↔ S p ∧ ∃ i, v i p = 0)

def test (g m r : ℕ) (f : MvPolynomial (Fin 2) k) : Prop :=
  ∃ a b : k, Source g a b ∧ ∃ s : Fin 4 → Fin (m+1) → k,
    Conditions (On g a b) r f (fun i => ev g (s i))

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
end
end

/- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.ClassificationStatement -/
section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open scoped IntermediateField

variable {F : Type} [Field F] [Algebra K F]

structure CubicChart (O : Place F) where
  a : K
  b : K
  smooth : 4 * a^3 + 27 * b^2 ≠ 0
  x : F
  y : F
  equation : y^2 = x^3 + algebraMap K F a * x + algebraMap K F b
  poles_x : poles x = Finsupp.single O 2
  poles_y : poles y = Finsupp.single O 3

structure CubicData (O : Place F) extends CubicChart O where
  generate : K⟮x, y⟯ = ⊤
  lift (u v : K) (h : v^2 = u^3 + a*u + b) :
    ∃ P : Place F, P ≠ O ∧ P.res x = u ∧ P.res y = v
  σ : F ≃ₐ[K] F
  σx : σ x = x
  σy : σ y = -y
  σ_involutive : Function.Involutive σ
  div_x (P P' : Place F) (h : P ≠ O) (h' : ∀ z, P'.ord z = P.ord (σ z)) :
    divs (x - algebraMap K F (P.res x)) =
      Finsupp.single P 1 + Finsupp.single P' 1 - Finsupp.single O 2

class Classification : Prop where
  line {F : Type} [Field F] [Algebra K F] [IsCurve F] (h : genus F = 0) (O : Place F) :
    ∃ x : F, poles x = Finsupp.single O 1
  cubic {F : Type} [Field F] [Algebra K F] [IsCurve F] (h : genus F = 1) (O : Place F) :
    Nonempty (CubicData O)

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
end

/- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Equivalence -/
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four

variable {F G : Type} [Field F] [Field G] [Algebra K F] [Algebra K G]
  (e : F ≃ₐ[K] G)

def placeOfEquiv (P : Place G) : Place F where
  ord x := P.ord (e x)
  ord_zero := by simp
  ord_mul hx hy := by rw [map_mul, P.ord_mul (by simpa) (by simpa)]
  min_ord_le h := by
    rw [map_add]
    exact P.min_ord_le (by rwa [← map_add, map_ne_zero_iff _ e.injective])
  ord_algebraMap _ := by simp
  exists_ord_one := by
    obtain ⟨z, hz⟩ := P.exists_ord_one
    exact ⟨e.symm z, by simpa⟩

def placeEquiv : Place G ≃ Place F where
  toFun := placeOfEquiv e
  invFun := placeOfEquiv e.symm
  left_inv P := Place.ext fun x => by simp [placeOfEquiv]
  right_inv P := Place.ext fun x => by simp [placeOfEquiv]

@[simp] lemma placeEquiv_ord (P : Place G) (x : F) :
    (placeEquiv e P).ord x = P.ord (e x) := rfl

lemma placeEquiv_symm : (placeEquiv e).symm = placeEquiv e.symm := rfl

@[simp] lemma placeEquiv_reg (P : Place G) (x : F) :
    (placeEquiv e P).Reg x ↔ P.Reg (e x) := .rfl

@[simp] lemma placeEquiv_van (P : Place G) (x : F) :
    (placeEquiv e P).Van x ↔ P.Van (e x) := by simp [Place.Van]

@[simp] lemma placeEquiv_res (P : Place G) (x : F) :
    (placeEquiv e P).res x = P.res (e x) := by simp [Place.res]

def divisorEquiv : Divisor F ≃+ Divisor G :=
  Finsupp.domCongr (placeEquiv e).symm

variable (D : Divisor F)

@[simp] lemma divisorEquiv_apply (P : Place G) :
    divisorEquiv e D P = D (placeEquiv e P) := rfl

@[simp] lemma deg_divisorEquiv :
    deg (divisorEquiv e D) = deg D :=
  Finsupp.sum_equivMapDomain (placeEquiv e).symm D (fun _ x => x)

@[simp] lemma mem_space_divisorEquiv (x : F) :
    e x ∈ space (divisorEquiv e D) ↔ x ∈ space D := by
  change (e x = 0 ∨ ∀ P, -D (placeEquiv e P) ≤ P.ord (e x)) ↔
    (x = 0 ∨ ∀ P, -D P ≤ P.ord x)
  rw [← (placeEquiv e).forall_congr_right]
  simp

@[simp] lemma ell_divisorEquiv :
    ell (divisorEquiv e D) = ell D := by
  refine (e.toLinearEquiv.ofSubmodules _ _ ?_).finrank_eq.symm
  rw [Submodule.map_equiv_eq_comap_symm]
  exact Submodule.ext fun y => by
    change e.symm y ∈ space D ↔ _
    rw [← mem_space_divisorEquiv e, e.apply_symm_apply]

include e in
lemma genus_eq_of_equiv : genus F = genus G := by
  have h : (⨆ D, (deg (divisorEquiv e D) + 1 - (ell (divisorEquiv e D) : ℤ)).toNat)
      = genus G :=
    (divisorEquiv e).toEquiv.iSup_comp (g := fun D => (deg D + 1 - (ell D : ℤ)).toNat)
  simpa only [genus, deg_divisorEquiv, ell_divisorEquiv] using h

end OAI.NumberTheory.Vojta.Unbounded.Four
end
end

/- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.OrderTheory -/
section

end

/- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.PoleFiltration -/
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

structure Below (O : Place F) (n : ℕ) (x : F) : Prop where
  bound : -(n:ℤ) ≤ O.ord x
  reg {P} : P ≠ O → P.Reg x

structure Leading (O : Place F) (n : ℕ) (x : F) : Prop extends Below O n x where
  ne : x ≠ 0
  ord : O.ord x = -(n:ℤ)

variable {O : Place F} {x y : F} {m n : ℕ}

lemma Below.zero : Below O n 0 := ⟨by simp, fun _ => Place.reg_zero _⟩

lemma below_iff : Below O n x ↔ x ∈ space (Finsupp.single O (n:ℤ)) := by
  classical
  constructor
  · intro h
    refine .inr fun P => ?_
    by_cases e : P = O
    · simpa only [e, Finsupp.single_eq_same] using h.bound
    · simpa only [Finsupp.single_eq_of_ne e, neg_zero] using h.reg e
  · rintro (rfl | h)
    · exact .zero
    exact ⟨by simpa using h O, fun {P} e => by simpa [Finsupp.single_eq_of_ne e] using h P⟩

lemma Below.mono (h : Below O m x) (le : m ≤ n) : Below O n x :=
  ⟨le_trans (neg_le_neg (Int.ofNat_le.mpr le)) h.bound, h.reg⟩

lemma Below.const (c : K) : Below O n ((algebraMap K F) c) := ⟨by simp, fun _ => Place.reg_algebraMap ..⟩

lemma Below.add (hx : Below O n x) (hy : Below O n y) : Below O n (x + y) :=
  below_iff.mpr (Submodule.add_mem _ (below_iff.mp hx) (below_iff.mp hy))

lemma Below.sub (hx : Below O n x) (hy : Below O n y) : Below O n (x - y) :=
  below_iff.mpr (Submodule.sub_mem _ (below_iff.mp hx) (below_iff.mp hy))

lemma Below.cmul (h : Below O n x) (c : K) : Below O n ((algebraMap K F) c * x) := by
  rw [← Algebra.smul_def, below_iff]
  exact Submodule.smul_mem _ c (below_iff.mp h)

lemma Below.mul (hx : Below O m x) (hy : Below O n y) : Below O (m+n) (x*y) := by
  by_cases e : x*y = 0
  · rw [e]; exact .zero
  obtain ⟨x0, y0⟩ := mul_ne_zero_iff.mp e
  refine ⟨?_, fun ne => Place.reg_mul _ (hx.reg ne) (hy.reg ne)⟩
  rw [O.ord_mul x0 y0, Nat.cast_add, neg_add]
  exact add_le_add hx.bound hy.bound

lemma Below.reg_all (h : Below O 0 x) (P : Place F) : P.Reg x := by
  by_cases e : P = O
  · rw [e]; simpa using h.bound
  · exact h.reg e

lemma Leading.mk' (ne : x ≠ 0) (e : O.ord x = -(n:ℤ))
    (reg : ∀ {P}, P ≠ O → P.Reg x) : Leading O n x :=
  ⟨⟨e.ge, reg⟩, ne, e⟩

lemma Leading.of_pos (e : O.ord x = -(n:ℤ)) (reg : ∀ {P}, P ≠ O → P.Reg x)
    (hn : 0 < n) : Leading O n x :=
  .mk' (O.ne_zero_of_ord_ne (by omega)) e reg

lemma Leading.one : Leading O 0 1 :=
  .mk' one_ne_zero (by simp) (fun _ => Place.reg_one _)

lemma Leading.mul (hx : Leading O m x) (hy : Leading O n y) : Leading O (m+n) (x*y) :=
  ⟨hx.toBelow.mul hy.toBelow, mul_ne_zero hx.ne hy.ne,
    by rw [O.ord_mul hx.ne hy.ne, Nat.cast_add, neg_add, hx.ord, hy.ord]⟩

lemma Leading.cmul (h : Leading O n x) {c : K} (hc : c ≠ 0) : Leading O n ((algebraMap K F) c * x) :=
  ⟨h.toBelow.cmul c, mul_ne_zero ((map_ne_zero (algebraMap K F)).mpr hc) h.ne,
    (O.ord_C_mul hc x).trans h.ord⟩

lemma Leading.pow (h : Leading O n x) (d : ℕ) : Leading O (d * n) (x ^ d) := by
  induction d with
  | zero => rw [zero_mul, pow_zero]; exact .one
  | succ d ih => rw [Nat.succ_mul, pow_succ]; exact ih.mul h

lemma Leading.sub (hx : Leading O n x) (hy : Below O m y) (lt : m < n) :
    Leading O n (x - y) := by
  refine .of_pos ?_ (fun ne => Place.reg_sub _ (hx.reg ne) (hy.reg ne)) (by omega)
  have l : O.ord x < O.ord y := by have := hx.ord; have := hy.bound; omega
  exact (O.ord_sub_of_lt hx.ne l).trans hx.ord

lemma Leading.shift (hx : Leading O n x) (c : K) (hn : 0 < n) :
    Leading O n (x - (algebraMap K F) c) :=
  hx.sub (.const _) hn

lemma Leading.nonconstant (hx : Leading O n x) (hn : 0 < n) : Nonconstant x :=
  O.nonconstant_of_ord_ne (by rw [hx.ord]; omega)

lemma Leading.not_below (hx : Leading O (n+1) x) : ¬ Below O n x := by
  intro h
  have := hx.ord; have := h.bound; omega

lemma Below.drop (hx : Below O (n+1) x) (h : ¬ Leading O (n+1) x) : Below O n x := by
  refine ⟨?_, hx.reg⟩
  by_contra! lt
  exact h (.of_pos (by have := hx.bound; omega) hx.reg (by omega))

section
variable [PlaceTheory] [IsCurve F]

lemma Below.cancel (hx : Below O (n+1) x) (hy : Leading O (n+1) y) :
    ∃ c : K, Below O n (x - (algebraMap K F) c * y) := by
  have r : O.Reg (x/y) := by
    by_cases x0 : x = 0
    · simp [x0]
    rw [O.reg_div_iff x0 hy.ne, hy.ord]
    exact hx.bound
  obtain ⟨c, hc⟩ := PlaceTheory.residue O r
  refine ⟨c, (hx.sub (hy.toBelow.cmul c)).drop ?_⟩
  intro e
  rw [show x/y - (algebraMap K F) c = (x - (algebraMap K F) c * y)/y by rw [sub_div, mul_div_cancel_right₀ _ hy.ne],
    O.van_iff (div_ne_zero e.ne hy.ne), O.ord_div e.ne hy.ne, e.ord, hy.ord, sub_self] at hc
  exact lt_irrefl _ hc

lemma Leading.cancel (hx : Leading O (n+1) x) (hy : Leading O (n+1) y) :
    ∃ c : K, c ≠ 0 ∧ Below O n (x - (algebraMap K F) c * y) := by
  obtain ⟨c, hc⟩ := hx.toBelow.cancel hy
  exact ⟨c, fun e => hx.not_below (by simpa [e] using hc), hc⟩

end

namespace Leading

variable [DivisorTheory] [IsCurve F]
open scoped IntermediateField

lemma poles_eq (h : Leading O n x) : poles x = Finsupp.single O (n:ℤ) :=
  poles_single_of_ord (Int.natCast_nonneg _) (below_iff.mp h.toBelow) h.ord

lemma of_poles (h : poles x = Finsupp.single O (n:ℤ)) (hn : 0 < n) :
    Leading O n x := by
  refine .of_pos ?_ ?_ hn
  · have e := poles_apply x O
    rw [h, Finsupp.single_eq_same] at e
    omega
  · intro P ne
    rw [← poles_apply_eq_zero, h, Finsupp.single_eq_of_ne ne]

lemma degree (h : Leading O n x) : fdeg x = n := by
  rw [fdeg, h.poles_eq, deg_single, Int.toNat_natCast]

lemma rank (h : Leading O n x) (hn : 0 < n) : Module.finrank K⟮x⟯ F = n := by
  rw [← (h.nonconstant hn).fdeg_eq, h.degree]

lemma of_degree (h : O.ord x ≤ -(n:ℤ)) (h' : fdeg x ≤ n) (hn : 0 < n) :
    Leading O n x := by
  have le : Finsupp.single O (n:ℤ) ≤ poles x := by
    rw [single_le_divisor (poles_nonneg x), poles_apply]
    omega
  refine of_poles (eq_of_le_of_deg_eq le (le_antisymm (deg_mono le) ?_)).symm hn
  rw [deg_poles, deg_single]
  exact_mod_cast h'

lemma exists_res (h : Leading O n x) (hn : 0 < n) (c : K) :
    ∃ P : Place F, P ≠ O ∧ P.res x = c := by
  obtain ⟨P, hp⟩ := (h.nonconstant hn).exists_value (some c)
  obtain ⟨reg, e⟩ := P.value_eq_some_iff.mp hp
  exact ⟨P, by rintro rfl; rw [Place.Reg, h.ord] at reg; omega, e⟩

lemma pos_of_res (h : Leading O n x) (hn : 0 < n)
    {P : Place F} (ne : P ≠ O) {c : K} (e : P.res x = c) :
    0 < P.ord (x - (algebraMap K F) c) :=
  (P.van_iff (h.shift c hn).ne).mp ((P.res_eq_iff (h.reg ne)).mp e)

lemma exhaust (h : Leading O n x) (hn : 0 < n) {P : Place F}
    (hp : n ≤ P.ord x) : Leading P n x⁻¹ :=
  of_degree (by rw [P.ord_inv]; exact neg_le_neg hp) (by rw [fdeg_inv, h.degree]) hn

omit [DivisorTheory] [IsCurve F] in
lemma unique_pole (h : Leading O n x) {P : Place F} (hp : P.ord x < 0) : P = O :=
  of_not_not fun ne => hp.not_ge (h.reg ne)

lemma injective_one (h : Leading O 1 x) {P Q : Place F}
    (p : P ≠ O) (q : Q ≠ O) (e : P.res x = Q.res x) : P = Q := by
  have t := h.shift (Q.res x) (by decide)
  have lp := h.pos_of_res (by decide) p e
  have lq := h.pos_of_res (by decide) q rfl
  exact (t.exhaust (by decide) (P := Q) (by omega)).unique_pole (by simpa)

end Leading

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
end
end

/- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.SourceFields -/
section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F]

public lemma generates_of_coprime {x y : F}
    (h : Nat.Coprime (finrank k⟮x⟯ F) (finrank k⟮y⟯ F)) :
    k⟮x,y⟯ = ⊤ := by
  apply finrank_eq_one_iff_eq_top.mp
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd
    (finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr (mem_adjoin_pair_left k x y)))
    (finrank_dvd_of_le_left (adjoin_simple_le_iff.mpr (mem_adjoin_pair_right k x y))))

public lemma fixed_of_adjoin {s : Set F} (gen : adjoin k s = ⊤)
    (σ : F ≃ₐ[k] F) (fix : ∀ x ∈ s, σ x = x) (z : F) :
    σ z = z := by
  have : σ.toAlgHom.comp (⊤ : IntermediateField k F).val = (⊤ : IntermediateField k F).val :=
    algHom_ext_of_eq_adjoin k gen.symm (fun x hx => fix x hx)
  exact AlgHom.congr_fun this ⟨z, trivial⟩

public lemma exists_nontrivial_aut [CharZero k] (x : F) (h : finrank k⟮x⟯ F = 2) :
    ∃ σ : F ≃ₐ[k] F, σ x = x ∧ ¬ ∀ z, σ z = z := by
  have : CharZero k⟮x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  have : Algebra.IsQuadraticExtension k⟮x⟯ F := ⟨h⟩
  have : Nontrivial (F ≃ₐ[k⟮x⟯] F) := by
    rw [← Finite.one_lt_card_iff_nontrivial, IsGalois.card_aut_eq_finrank, h]
    decide
  obtain ⟨σ, ne⟩ := exists_ne (1 : F ≃ₐ[k⟮x⟯] F)
  refine ⟨σ.restrictScalars k, σ.commutes ⟨x, mem_adjoin_simple_self k x⟩, ?_⟩
  intro e
  exact ne (AlgEquiv.ext e)

open Polynomial in
private lemma rank_le_two (y : F) (gen : k⟮y⟯ = ⊤)
    (t : k) (e : y ^ 2 = algebraMap k F t) :
    1 ≤ finrank k F ∧ finrank k F ≤ 2 := by
  have mon : (X^2 - C t).Monic := monic_X_pow_sub_C _ (by decide)
  have root : aeval y (X^2 - C t) = 0 := by simp [e]
  have int : IsIntegral k y := ⟨_, mon, root⟩
  rw [← finrank_top', ← gen, adjoin.finrank int]
  exact ⟨minpoly.natDegree_pos int, natDegree_le_of_degree_le
    ((minpoly.min k y mon root).trans_eq (degree_X_pow_sub_C (by decide) _))⟩

private lemma pair_rank_le_two (x y : F) (gen : k⟮x, y⟯ = ⊤) (a b : k)
    (e : y^2 = x^3 + algebraMap k F a * x + algebraMap k F b) :
    1 ≤ finrank k⟮x⟯ F ∧ finrank k⟮x⟯ F ≤ 2 := by
  let x' : k⟮x⟯ := ⟨x, mem_adjoin_simple_self k x⟩
  refine rank_le_two y ?_ (x'^3 + algebraMap k _ a * x' + algebraMap k _ b) ?_
  · apply restrictScalars_injective k
    rw [restrictScalars_top, adjoin_simple_adjoin_simple, gen]
  · rw [map_add, map_add, map_pow, map_mul]; exact e

public lemma exists_line_field (k : Type) [Field k] :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (x : F),
    (¬ ∃ c : k, algebraMap k F c = x) ∧ finrank k⟮x⟯ F = 1 := by
  refine ⟨RatFunc k, inferInstance, inferInstance, RatFunc.X, ?_,
    finrank_eq_one_iff_eq_top.mpr RatFunc.adjoin_X⟩
  rintro ⟨c, hc⟩
  exact RatFunc.transcendental_X (hc ▸ (isIntegral_algebraMap).isAlgebraic)

private lemma ac_large (k : Type) [Field k] :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (_ : IsAlgClosed E) (x : E),
    ¬ ∃ c : k, algebraMap k E c = x := by
  obtain ⟨F, _, _, x, hx, -⟩ := exists_line_field k
  refine ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, algebraMap F _ x, ?_⟩
  rintro ⟨c, hc⟩
  rw [IsScalarTower.algebraMap_apply k F] at hc
  exact hx ⟨c, (algebraMap F _).injective hc⟩

public lemma exists_cubic_field (a b : k) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (x y : F),
      (¬ ∃ c : k, algebraMap k F c = x) ∧
      y ^ 2 = x ^ 3 + algebraMap k F a * x + algebraMap k F b ∧
      1 ≤ finrank k⟮x⟯ F ∧ finrank k⟮x⟯ F ≤ 2 := by
  obtain ⟨E, _, _, _, x, hx⟩ := ac_large k
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (n := 2)
    (x^3 + algebraMap k E a * x + algebraMap k E b) (by decide)
  let x' : k⟮x, y⟯ := ⟨x, mem_adjoin_pair_left k x y⟩
  let y' : k⟮x, y⟯ := ⟨y, mem_adjoin_pair_right k x y⟩
  have e' : y'^2 = x'^3 + algebraMap k _ a * x' + algebraMap k _ b := Subtype.ext hy
  refine ⟨k⟮x, y⟯, inferInstance, inferInstance, x', y', ?_, e', pair_rank_le_two _ _ ?_ a b e'⟩
  · rintro ⟨c, hc⟩
    exact hx ⟨c, congrArg Subtype.val hc⟩
  · apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_insert_eq, Set.image_singleton]

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
end

/- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.CubicChart -/
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

namespace CubicChart

open scoped IntermediateField
variable [DivisorTheory] [IsCurve F] {O P Q : Place F} (s : CubicChart O)

public lemma leading_x : Leading O 2 s.x := .of_poles s.poles_x (by decide)

public lemma leading_y : Leading O 3 s.y := .of_poles s.poles_y (by decide)

private lemma gen : K⟮s.x, s.y⟯ = ⊤ := by
  apply generates_of_coprime
  rw [s.leading_x.rank (by decide), s.leading_y.rank (by decide)]
  decide

private lemma fix_pair (σ : F ≃ₐ[K] F) (x : σ s.x = s.x) (y : σ s.y = s.y) :
    ∀ z, σ z = z :=
  fixed_of_adjoin s.gen σ (by simpa using And.intro x y)

private def swap : F ≃ₐ[K] F :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose

private lemma swap_x : s.swap s.x = s.x :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose_spec.1

private lemma swap_ne : ¬ ∀ z, s.swap z = z :=
  (exists_nontrivial_aut s.x (s.leading_x.rank (by decide))).choose_spec.2

private lemma swap_y : s.swap s.y = -s.y := by
  have e : (s.swap s.y)^2 = s.y^2 := by
    rw [← map_pow, s.equation]
    simp [s.swap_x]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left
    (fun h => s.swap_ne (s.fix_pair _ s.swap_x h))

private lemma invol : Function.Involutive s.swap :=
  s.fix_pair (s.swap.trans s.swap)
    (by rw [AlgEquiv.trans_apply, swap_x, swap_x])
    (by rw [AlgEquiv.trans_apply, swap_y, map_neg, swap_y, neg_neg])

private abbrev opp : Place F ≃ Place F := placeEquiv s.swap

private lemma opp_O : s.opp O = O := by
  apply s.leading_x.unique_pole
  unfold opp
  rw [placeEquiv_ord, swap_x, s.leading_x.ord]
  decide

private lemma opp_aff (p : P ≠ O) : s.opp P ≠ O :=
  fun e => p (s.opp.injective (e.trans s.opp_O.symm))

private lemma res_opp_x : (s.opp P).res s.x = P.res s.x := by
  rw [opp, placeEquiv_res, swap_x]

private lemma res_opp_y : (s.opp P).res s.y = -P.res s.y := by
  rw [opp, placeEquiv_res, swap_y, P.res_neg]

public lemma res_equation (p : P ≠ O) :
    (P.res s.y)^2 = (P.res s.x)^3 + s.a * P.res s.x + s.b := by
  have hx := s.leading_x.reg p
  have hx3 := P.reg_pow hx 3
  have ha := P.reg_algebraMap s.a
  have hax := P.reg_mul ha hx
  rw [← P.res_pow, s.equation, P.res_add (P.reg_add hx3 hax) (P.reg_algebraMap _),
    P.res_add hx3 hax, P.res_pow, P.res_mul ha hx, P.res_algebraMap, P.res_algebraMap]

public lemma exists_res (u v : K) (h : v^2 = u^3 + s.a*u + s.b) :
    ∃ P : Place F, P ≠ O ∧ P.res s.x = u ∧ P.res s.y = v := by
  obtain ⟨P, p, rfl⟩ := s.leading_x.exists_res (by decide) u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (s.res_equation p).symm) with rfl | rfl
  · exact ⟨P, p, rfl, rfl⟩
  · exact ⟨_, s.opp_aff p, s.res_opp_x, s.res_opp_y⟩

public lemma simple_root (p : P ≠ O) (hy : P.res s.y = 0) :
    3*(P.res s.x)^2 + s.a ≠ 0 := by
  intro e
  apply s.smooth
  have eq := s.res_equation p
  rw [hy] at eq
  have a : s.a = -3*(P.res s.x)^2 := by linear_combination e
  rw [a] at eq
  have b : s.b = 2*(P.res s.x)^3 := by linear_combination -eq
  rw [a, b]
  ring

private lemma ram_order (p : P ≠ O) (hy : P.res s.y = 0) :
    P.ord (s.x - (algebraMap K F) (P.res s.x)) = 2 * P.ord s.y := by
  let u := P.res s.x
  have root : 0 = u^3 + s.a*u + s.b := by
    simpa [hy] using s.res_equation p
  let f := s.x^2 + (algebraMap K F) u * s.x + (algebraMap K F) (u^2 + s.a)
  have factor : s.y^2 = (s.x - (algebraMap K F) u)*f := by
    have r := congrArg (algebraMap K F) root
    unfold f
    rw [s.equation]
    simp only [map_zero, map_add, map_pow, map_mul] at r ⊢
    linear_combination -r
  have hx := s.leading_x.reg p
  have hx2 := P.reg_pow hx 2
  have hu := P.reg_algebraMap u
  have hux := P.reg_mul hu hx
  have val : P.res f = 3*(P.res s.x)^2 + s.a := by
    unfold f
    rw [P.res_add (P.reg_add hx2 hux) (P.reg_algebraMap _), P.res_add hx2 hux,
      P.res_pow, P.res_mul hu hx, P.res_algebraMap, P.res_algebraMap]
    unfold u
    ring
  obtain ⟨f0, of0⟩ := P.res_ne_zero_iff.mp (val.symm ▸ s.simple_root p hy : P.res f ≠ 0)
  have ord := congrArg P.ord factor
  rw [P.ord_pow, P.ord_mul (s.leading_x.shift u (by decide)).ne f0, of0, add_zero] at ord
  exact ord.symm

private lemma ram_lower (p : P ≠ O) (hy : P.res s.y = 0) :
    2 ≤ P.ord (s.x - (algebraMap K F) (P.res s.x)) := by
  have pos := s.leading_x.pos_of_res (by decide) p rfl
  have eq := s.ram_order p hy
  omega

private lemma opp_fixed (p : P ≠ O) (hy : P.res s.y = 0) :
    s.opp P = P ∧ P.ord s.y = 1 := by
  have t := s.leading_x.shift (P.res s.x) (by decide)
  have sat := t.exhaust (by decide) (s.ram_lower p hy)
  constructor
  · exact sat.unique_pole (by
      rw [Place.ord_inv, neg_neg_iff_pos]
      exact s.leading_x.pos_of_res (by decide) (s.opp_aff p) s.res_opp_x)
  · have ord := sat.ord
    rw [P.ord_inv, s.ram_order p hy] at ord
    omega

private lemma y_zero (hy : (s.opp P).res s.y = P.res s.y) : P.res s.y = 0 := by
  rw [s.res_opp_y] at hy
  linear_combination -hy/2

open Finsupp (single)

private lemma zeros (p : P ≠ O) :
    poles (s.x - (algebraMap K F) (P.res s.x))⁻¹ = single P 1 + single (s.opp P) 1 := by
  classical
  symm
  apply eq_of_le_of_deg_eq
  · intro R
    rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply, poles_apply,
      Place.ord_inv, neg_neg]
    split_ifs with h1 h2 h2
    · subst R
      exact (s.ram_lower p (s.y_zero (by rw [h2]))).trans (le_max_left _ _)
    · subst R
      have := s.leading_x.pos_of_res (by decide) p rfl
      omega
    · subst R
      have := s.leading_x.pos_of_res (by decide) (s.opp_aff p) s.res_opp_x
      omega
    · rw [add_zero]
      exact le_max_right _ _
  · rw [map_add, deg_single, deg_single, deg_poles, fdeg_inv,
      (s.leading_x.shift _ (by decide)).degree]
    decide

public lemma res_injective (p : P ≠ O) (q : Q ≠ O)
    (x : P.res s.x = Q.res s.x) (y : P.res s.y = Q.res s.y) : P = Q := by
  by_cases ne : P = Q
  · exact ne
  by_cases e : P = s.opp Q
  · subst P
    exact (s.opp_fixed q (s.y_zero y)).1
  have val : 0 < poles (s.x - (algebraMap K F) (Q.res s.x))⁻¹ P := by
    rw [poles_apply_pos, Place.ord_inv, neg_neg_iff_pos]
    exact s.leading_x.pos_of_res (by decide) p x
  rw [s.zeros q, Finsupp.add_apply, Finsupp.single_eq_of_ne ne,
    Finsupp.single_eq_of_ne e, add_zero] at val
  exact absurd val (lt_irrefl _)

public def upgrade : CubicData O where
  toCubicChart := s
  generate := s.gen
  lift := s.exists_res
  σ := s.swap
  σx := s.swap_x
  σy := s.swap_y
  σ_involutive := s.invol
  div_x P Q p e := by
    rw [show Q = s.opp P from Place.ext e, ← s.zeros p, poles_inv, poles_sub_C,
      s.poles_x, add_sub_cancel_left]

include s in

public lemma no_simple {t : F} : ¬ Leading O 1 t := by
  intro ht
  have gen : K⟮t⟯ = ⊤ :=
    (fdeg_eq_one_iff (ht.nonconstant (by decide))).mp ht.degree
  have sf : Below O 1 (s.swap t) := by
    refine ⟨?_, fun p => ht.reg (s.opp_aff p)⟩
    change _ ≤ (s.opp O).ord t
    rw [s.opp_O, ht.ord]
  have sub := sf.sub ht.toBelow
  have ne : s.swap t - t ≠ 0 :=
    sub_ne_zero.mpr fun e => s.swap_ne (fixed_of_adjoin gen s.swap (by simpa))
  have lt : O.ord s.y < O.ord (s.swap t - t) := by
    rw [s.leading_y.ord]
    exact lt_of_lt_of_le (by decide) sub.bound
  have le : divs s.y ≤ divs (s.swap t - t) := by
    intro P
    rw [divs_apply, divs_apply]
    by_cases p : P = O
    · rw [p]; exact lt.le
    by_cases y : P.res s.y = 0
    · obtain ⟨e, ord⟩ := s.opp_fixed p y
      have z : P.res (s.swap t - t) = 0 := by
        rw [P.res_sub (sf.reg p) (ht.reg p), sub_eq_zero, ← placeEquiv_res]
        change (s.opp P).res _ = _
        rw [e]
      rw [P.res_eq_zero_iff (sub.reg p), P.van_iff ne] at z
      omega
    · rw [(P.res_ne_zero_iff.mp y).2]
      exact sub.reg p
  have eq := eq_of_le_of_deg_eq le (by simp)
  rw [← divs_apply, eq, divs_apply] at lt
  exact lt_irrefl _ lt

end CubicChart

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
end
end

/- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.CubicEquation -/
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

variable {O : Place F} {x y : F}

section
variable [PlaceTheory] [IsCurve F]

private theorem reduce6 (hx : Leading O 2 x) (hy : Leading O 3 y) :
    ∃ x', Leading O 2 x' ∧ Below O 5 (y^2 - x'^3) := by
  obtain ⟨c, hc, h⟩ := Leading.cancel (n := 5) (hy.pow 2) (hx.pow 3)
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < 3 by decide)
  refine ⟨(algebraMap K F) t * x, hx.cmul (fun e => hc (by rw [e]; norm_num)), ?_⟩
  rwa [mul_pow, ← map_pow]

private theorem reduce5 (hx : Leading O 2 x) (hy : Leading O 3 y)
    (h : Below O 5 (y^2 - x^3)) :
    ∃ y', Leading O 3 y' ∧ Below O 4 (y'^2 - x^3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.mul hy)
  obtain ⟨t, rfl⟩ : ∃ t, c = 2*t := ⟨c/2, by field_simp⟩
  refine ⟨y - (algebraMap K F) t * x, hy.sub (hx.toBelow.cmul t) (by decide), ?_⟩
  rw [show (y - (algebraMap K F) t * x)^2 - x^3 =
    (y^2 - x^3 - (algebraMap K F) (2*t) * (x*y)) + (algebraMap K F) (t^2) * x^2 by simp [map_ofNat]; ring]
  exact hc.add ((hx.pow 2).toBelow.cmul _)

private theorem reduce4 (hx : Leading O 2 x) (h : Below O 4 (y^2 - x^3)) :
    ∃ x', Leading O 2 x' ∧ Below O 3 (y^2 - x'^3) := by
  obtain ⟨c, hc⟩ := h.cancel (hx.pow 2)
  obtain ⟨t, rfl⟩ : ∃ t, c = -3*t := ⟨-(c/3), by field_simp⟩
  refine ⟨x - (algebraMap K F) t, hx.shift t (by decide), ?_⟩
  rw [show y^2 - (x - (algebraMap K F) t)^3 =
    (y^2 - x^3 - (algebraMap K F) (-3*t) * x^2) - (algebraMap K F) (3*t^2)*x + (algebraMap K F) (t^3) by simp [map_ofNat]; ring]
  exact (hc.sub ((hx.toBelow.cmul _).mono (by decide))).add (.const _)

private theorem reduce3 (hy : Leading O 3 y) (h : Below O 3 (y^2 - x^3)) :
    ∃ y', Leading O 3 y' ∧ Below O 2 (y'^2 - x^3) := by
  obtain ⟨c, hc⟩ := h.cancel hy
  obtain ⟨t, rfl⟩ : ∃ t, c = 2*t := ⟨c/2, by field_simp⟩
  refine ⟨y - (algebraMap K F) t, hy.shift t (by decide), ?_⟩
  rw [show (y - (algebraMap K F) t)^2 - x^3 =
    (y^2 - x^3 - (algebraMap K F) (2*t) * y) + (algebraMap K F) (t^2) by simp [map_ofNat]; ring]
  exact hc.add (.const _)

end

private theorem of_singular {a b : K} (h : 4*a^3 + 27*b^2 = 0) :
    ∃ r, a = -3*r^2 ∧ b = 2*r^3 := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-a/3) (show 0 < 2 by decide)
  obtain rfl : a = -3*r^2 := by rw [hr]; field_simp
  have e : b^2 = (2*r^3)^2 := by linear_combination h/27
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp e) with eq | eq
  · exact ⟨r, rfl, eq⟩
  · exact ⟨-r, by ring, by rw [eq]; ring⟩

private theorem simple_of_sq {t : F} (h : Leading O 2 (t^2)) : Leading O 1 t := by
  refine .of_pos ?_ ?_ (by decide)
  · have := h.ord
    rw [O.ord_pow] at this
    norm_num at this
    omega
  · intro P ne
    have := h.reg ne
    rw [Place.Reg, P.ord_pow] at this
    norm_num at this
    unfold Place.Reg
    omega

private theorem smooth (hx : Leading O 2 x) {a b : K}
    (e : y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b)
    (h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c) :
    4*a^3 + 27*b^2 ≠ 0 := by
  intro h
  obtain ⟨r, rfl, rfl⟩ := of_singular h
  let t := y / (x - (algebraMap K F) r)
  have eq : t^2 = x - (algebraMap K F) (-2*r) := by
    rw [show t = _/_ by rfl, div_pow, e]
    apply (div_eq_iff (pow_ne_zero _ (hx.shift r (by decide)).ne)).mpr
    simp [map_ofNat]
    ring
  have ht : Leading O 1 t := simple_of_sq (by rw [eq]; exact hx.shift _ (by decide))
  obtain ⟨c, hc⟩ := h1 t ht.toBelow
  exact ht.nonconstant (by decide) ⟨c, hc.symm⟩

public theorem exists_equation [PlaceTheory] [IsCurve F]
    (h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c)
    (h2 : ∃ x, Leading O 2 x) (h3 : ∃ y, Leading O 3 y) :
    ∃ x y a b, Leading O 2 x ∧ Leading O 3 y ∧
      y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b ∧ 4*a^3 + 27*b^2 ≠ 0 := by
  obtain ⟨x, hx⟩ := h2
  obtain ⟨y, hy⟩ := h3
  obtain ⟨x, hx, h⟩ := reduce6 hx hy
  obtain ⟨y, hy, h⟩ := reduce5 hx hy h
  obtain ⟨x, hx, h⟩ := reduce4 hx h
  obtain ⟨y, hy, h⟩ := reduce3 hy h
  obtain ⟨a, ha⟩ := h.cancel hx
  obtain ⟨b, hb⟩ := h1 _ ha
  have e : y^2 = x^3 + (algebraMap K F) a * x + (algebraMap K F) b := by rw [← hb]; ring
  exact ⟨x, y, a, b, hx, hy, e, smooth hx e h1⟩

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
end
end

/- OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus.Classification -/
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F]

variable [RiemannRochBounds] [IsCurve F] {O : Place F}

open Finsupp (single)

private theorem lead_iff (n : ℕ) :
    (∃ x, Leading O (n+1) x) ↔
      ell (single O (n:ℤ)) < ell (single O (↑(n+1 : ℕ) : ℤ)) := by
  have eq : single O (n:ℤ) = single O (↑(n+1 : ℕ) : ℤ) - single O 1 := by
    rw [Nat.cast_add, Nat.cast_one, Finsupp.single_add, add_sub_cancel_right]
  rw [eq, ell_jump_iff, Finsupp.single_eq_same]
  exact exists_congr fun x => ⟨fun h => ⟨below_iff.mp h.toBelow, h.ne, h.ord⟩,
    fun ⟨b, ne, ord⟩ => ⟨below_iff.mpr b, ne, ord⟩⟩

private theorem genus_le (g : ℕ) (h : ∀ n ≥ g, ∃ x, Leading O (n+1) x) : genus F ≤ g := by
  have low (n : ℕ) (hn : g ≤ n) : n + 1 ≤ ell (single O (n:ℤ)) + g := by
    induction n, hn using Nat.le_induction with
    | base =>
      have pos : 0 < ell (single O (g:ℤ)) :=
        ell_pos_iff.mpr ⟨1, one_mem_space.mpr
          (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _)), one_ne_zero⟩
      omega
    | succ n hn ih =>
      have := (lead_iff n).mp (h n hn)
      omega
  obtain ⟨m, hm⟩ := rr_high F
  specialize hm (single O (↑(g + m.toNat) : ℤ)) (by rw [deg_single]; omega)
  rw [deg_single] at hm
  have := low (g + m.toNat) (Nat.le_add_right ..)
  omega

public theorem Leading.genus_zero {x : F} (h : Leading O 1 x) : genus F = 0 := by
  refine Nat.eq_zero_of_le_zero (genus_le (O := O) 0 ?_)
  exact fun n _ => ⟨x^(n+1), by simpa using h.pow (n+1)⟩

public theorem exists_line (hg : genus F = 0) (O : Place F) : ∃ x, Leading O 1 x := by
  rw [lead_iff]
  have := ell_genus_zero (D := single O 1) hg (by simp)
  simp at this ⊢
  omega

public theorem CubicChart.leading_term (s : CubicChart O) {n : ℕ} (hn : n ≠ 1) :
    Leading O n (term 1 n s.x s.y) := by
  rw [term, ite_eq_right (by decide : (1:ℕ) ≠ 0)]
  split
  · simpa only [show n/2*2 = n by omega] using s.leading_x.pow (n/2)
  · simpa only [show (n-3)/2*2 + 3 = n by omega] using
      (s.leading_x.pow ((n-3)/2)).mul s.leading_y

public theorem CubicChart.genus_one (s : CubicChart O) : genus F = 1 := by
  have le : genus F ≤ 1 := genus_le (O := O) 1 fun n hn => ⟨_, s.leading_term (by omega)⟩
  by_contra ne
  obtain ⟨x, hx⟩ := exists_line (by omega) O
  exact s.no_simple hx

private theorem no_simple_of_genus_one (hg : genus F = 1) : ¬ ∃ x, Leading O 1 x := by
  rintro ⟨x, hx⟩
  have := hx.genus_zero; omega

private theorem lead_of_genus_one (hg : genus F = 1) (n : ℕ) (hn : 0 < n) :
    ∃ x, Leading O (n+1) x := by
  have one : ell (single O 1) ≤ 1 := by
    have := no_simple_of_genus_one (O := O) hg
    rw [lead_iff] at this
    simpa using this
  have up := deficiency_mono (show single O 1 ≤ single O (n:ℤ) from
    (single_le_divisor (Finsupp.single_nonneg.mpr (Int.natCast_nonneg _))).mpr
      (by rw [Finsupp.single_eq_same]; omega))
  have lo := rr_lower (single O (↑(n+1 : ℕ) : ℤ))
  simp only [deg_single] at up lo
  rw [lead_iff]
  omega

public theorem exists_chart (hg : genus F = 1) (O : Place F) : Nonempty (CubicChart O) := by
  have h1 : ∀ t, Below O 1 t → ∃ c, t = (algebraMap K F) c := by
    intro t ht
    have drop := ht.drop (fun e => no_simple_of_genus_one hg ⟨t, e⟩)
    obtain ⟨c, rfl⟩ := constant_of_reg drop.reg_all
    exact ⟨c, rfl⟩
  obtain ⟨x, y, a, b, hx, hy, eq, sm⟩ := exists_equation h1
    (lead_of_genus_one hg 1 (by decide)) (lead_of_genus_one hg 2 (by decide))
  exact ⟨⟨a, b, sm, x, y, eq, hx.poles_eq, hy.poles_eq⟩⟩

public theorem classification : Classification where
  line h O := by
    obtain ⟨x, hx⟩ := exists_line h O
    exact ⟨x, hx.poles_eq⟩
  cubic h O := by
    obtain ⟨s⟩ := exists_chart h O
    exact ⟨s.upgrade⟩

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
end
end

/- GenusZero -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

lemma poly_of_below [DivisorTheory] {O : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} {t : F}
    (ht : Leading O 1 t) : ∀ (n : ℕ) (z : F), Below O n z →
      ∃ p : Polynomial K, p.natDegree ≤ n ∧ Polynomial.aeval t p = z := by
  intro n
  induction n with
  | zero =>
    intro z hz
    obtain ⟨a, rfl⟩ := constant_of_reg hz.reg_all
    exact ⟨Polynomial.C a, by simp, by simp⟩
  | succ n ih =>
    intro z hz
    have hl : Leading O (n + 1) (t ^ (n + 1)) := by
      simpa using ht.pow (n + 1)
    obtain ⟨c, hc⟩ := hz.cancel hl
    obtain ⟨p, hp, hpz⟩ := ih _ hc
    refine ⟨p + Polynomial.C c * Polynomial.X ^ (n + 1), ?_, ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (hp.trans (Nat.le_succ n)) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · simp [hpz]

lemma laurent_of_reg [DivisorTheory] {O₁ O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place F}
    (hne : O₁ ≠ O₂) {t : F} (ht : Leading O₂ 1 t) (z : F)
    (hz : ∀ P, P ≠ O₁ → P ≠ O₂ → P.Reg z) :
    ∃ m : ℕ, ∃ p : Polynomial K, Polynomial.aeval t p = z * (t - (algebraMap K F) (O₁.res t)) ^ m := by
  have hreg1 : O₁.Reg t := ht.reg hne
  have hvan : O₁.Van (t - (algebraMap K F) (O₁.res t)) := (O₁.res_eq_iff hreg1).mp rfl
  have hu0 : t - (algebraMap K F) (O₁.res t) ≠ 0 := by
    intro h
    have := (ht.nonconstant one_pos)
    exact this ⟨O₁.res t, (sub_eq_zero.mp h).symm⟩
  have hu1 : 1 ≤ O₁.ord (t - (algebraMap K F) (O₁.res t)) := (O₁.van_iff hu0).mp hvan
  set u := t - (algebraMap K F) (O₁.res t)
  by_cases hz0 : z = 0
  · exact ⟨0, 0, by simp [hz0]⟩
  set m := (-O₁.ord z).toNat
  have hw0 : z * u ^ m ≠ 0 := mul_ne_zero hz0 (pow_ne_zero _ hu0)
  have hwreg : ∀ P, P ≠ O₂ → P.Reg (z * u ^ m) := by
    intro P hP
    by_cases h1 : P = O₁
    · subst h1
      show 0 ≤ P.ord (z * u ^ m)
      rw [P.ord_mul hz0 (pow_ne_zero _ hu0), P.ord_pow]
      have : (m : ℤ) ≥ -P.ord z := by simp [m]
      nlinarith
    · exact P.reg_mul (hz P h1 hP) (P.reg_pow (P.reg_sub (ht.reg hP) (P.reg_algebraMap _)) m)
  set N := (-O₂.ord (z * u ^ m)).toNat
  have hb : Below O₂ N (z * u ^ m) :=
    ⟨by have := Int.self_le_toNat (-O₂.ord (z * u ^ m)); omega, fun {P} hP => hwreg P hP⟩
  obtain ⟨p, -, hp⟩ := poly_of_below ht N _ hb
  exact ⟨m, p, hp⟩

lemma three_le_ncard {α : Type*} {S : Set α} (hS : S.Finite) {a b c : α} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ S.ncard := by
  classical
  have hsub : (({a, b, c} : Finset α) : Set α) ⊆ S := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have := Set.ncard_le_ncard hsub hS
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_pair hbc] at this
  exact this

theorem exceptional_param (k ℓ : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (s : Curve)
    (h : Exceptional k ℓ s) :
    genus s.Fn = 0 ∧ ∃ (O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn) (t : s.Fn),
      O₂ ∈ poleSet (uf s) (vf s) ∧ Leading O₂ 1 t ∧ ∃ (a : K) (m : ℕ) (pf pg : Polynomial K),
        Polynomial.aeval t pf = uf s * (t - algebraMap K s.Fn a) ^ m ∧
        Polynomial.aeval t pg = vf s * (t - algebraMap K s.Fn a) ^ m ∧
        ((poleSet (uf s) (vf s) = {O₂} ∧ m = 0) ∨
          ∃ O₁, O₁ ≠ O₂ ∧ poleSet (uf s) (vf s) = {O₁, O₂} ∧ O₁.res t = a) := by
  have := functionFieldTheory
  obtain ⟨hg, hcard, hsub, hne⟩ := exceptional_curve_shape k ℓ hk hl s h
  refine ⟨hg, ?_⟩
  set S := poleSet (uf s) (vf s)
  have hMf : (OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ (uf s) (vf s))).Finite :=
    marks_finite _
  have hSf : S.Finite := (hMf.sdiff).subset hsub
  have hS2 : S.ncard ≤ 2 := (Set.ncard_le_ncard hsub hMf.sdiff).trans hcard
  obtain ⟨O₂, hO₂⟩ := hne
  have := classification
  obtain ⟨t, htp⟩ := Classification.line hg O₂
  have ht : Leading O₂ 1 t := Leading.of_poles (by exact_mod_cast htp) one_pos
  refine ⟨O₂, t, hO₂, ht, ?_⟩
  have regS : ∀ P, P ∉ S → P.Reg (uf s) ∧ P.Reg (vf s) := by
    intro P hP
    simp only [S, poleSet, Set.mem_setOf_eq, not_or, not_lt] at hP
    exact hP
  by_cases hone : ∀ P ∈ S, P = O₂
  ·
    have hb : ∀ z : s.Fn, (∀ P, P ∉ S → P.Reg z) → ∃ p : Polynomial K, Polynomial.aeval t p = z := by
      intro z hz
      have hb : Below O₂ (-O₂.ord z).toNat z :=
        ⟨by have := Int.self_le_toNat (-O₂.ord z); omega,
          fun {P} hP => hz P (fun hm => hP (hone P hm))⟩
      obtain ⟨p, -, hp⟩ := poly_of_below ht _ _ hb
      exact ⟨p, hp⟩
    obtain ⟨pf, hpf⟩ := hb (uf s) (fun P hP => (regS P hP).1)
    obtain ⟨pg, hpg⟩ := hb (vf s) (fun P hP => (regS P hP).2)
    refine ⟨0, 0, pf, pg, by simp [hpf], by simp [hpg], Or.inl ⟨?_, rfl⟩⟩
    ext P
    simp only [Set.mem_singleton_iff]
    exact ⟨fun h => hone P h, fun h => h ▸ hO₂⟩
  · push Not at hone
    obtain ⟨O₁, hO₁, h12⟩ := hone
    have hin : ∀ P ∈ S, P = O₁ ∨ P = O₂ := by
      intro P hP
      by_contra hc
      push Not at hc
      have := three_le_ncard hSf hO₁ hO₂ hP h12 hc.1.symm hc.2.symm
      omega
    have hz : ∀ z : s.Fn, (∀ P, P ∉ S → P.Reg z) → ∀ P, P ≠ O₁ → P ≠ O₂ → P.Reg z := by
      intro z hz P h1 h2
      exact hz P (fun hm => (hin P hm).elim h1 h2)
    obtain ⟨m₁, p₁, hp₁⟩ := laurent_of_reg h12 ht (uf s) (hz _ (fun P hP => (regS P hP).1))
    obtain ⟨m₂, p₂, hp₂⟩ := laurent_of_reg h12 ht (vf s) (hz _ (fun P hP => (regS P hP).2))
    set a := O₁.res t
    refine ⟨a, m₁ + m₂, p₁ * (Polynomial.X - Polynomial.C a) ^ m₂,
      p₂ * (Polynomial.X - Polynomial.C a) ^ m₁, ?_, ?_, Or.inr ⟨O₁, h12, ?_, rfl⟩⟩
    · simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hp₁]
      ring
    · simp only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hp₂]
      ring
    · ext P
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h => hin P h, fun h => h.elim (fun e => e ▸ hO₁) (fun e => e ▸ hO₂)⟩

end JSP773
end
end

/- Assembly -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open MvPolynomial

def ExceptionalFinite : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ k → ∀ s : Curve, Exceptional k ℓ s →
    {q : ℕ × ℕ | q.1 + k ≤ q.2 ∧ (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧
      eval (pt q.1 q.2) s.poly = 0}.Finite

theorem erdos931_of_exceptionalFinite (h : ExceptionalFinite) : Erdos931Statement := by
  intro k ℓ hℓ hk
  obtain ⟨ps, hps, hfin⟩ := reduce_to_curves k ℓ hℓ hk
  have hcurve : ∀ p ∈ ps, {q : ℕ × ℕ | q.1 + k ≤ q.2 ∧
      (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧ eval (pt q.1 q.2) p = 0}.Finite := by
    intro p hp
    obtain ⟨s, rfl, hex⟩ := hps p hp
    exact h k ℓ hℓ hk s hex
  refine (hfin.union (ps.finite_toSet.biUnion hcurve)).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hpf⟩
  have hpf' : (blk k x).primeFactors = (blk ℓ y).primeFactors := hpf
  by_cases hall : ∀ p ∈ ps, eval (pt x y) p ≠ 0
  · exact Or.inl ⟨by omega, hpf', hall⟩
  · push Not at hall
    obtain ⟨p, hp, h0⟩ := hall
    exact Or.inr (Set.mem_biUnion hp ⟨hxy, hpf', h0⟩)

end JSP773
end
end

/- Param -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

def ParamSet (k ℓ : ℕ) (a : K) (m : ℕ) (pf pg : Polynomial K) : Set (ℕ × ℕ) :=
  {q | q.1 + k ≤ q.2 ∧ (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧
    ∃ τ : K, τ ≠ a ∧ pf.eval τ = (q.1 : K) * (τ - a) ^ m ∧ pg.eval τ = (q.2 : K) * (τ - a) ^ m}

theorem sols_subset_param [DivisorTheory] (k ℓ : ℕ) {f g : F}
    {O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} (hO : O₂ ∈ poleSet f g) {t : F}
    (ht : Leading O₂ 1 t) (a : K) (m : ℕ) (pf pg : Polynomial K)
    (hpf : Polynomial.aeval t pf = f * (t - algebraMap K F a) ^ m)
    (hpg : Polynomial.aeval t pg = g * (t - algebraMap K F a) ^ m) :
    ∃ Z : Set (ℕ × ℕ), Z.Finite ∧
      {q : ℕ × ℕ | q.1 + k ≤ q.2 ∧ ∃ P, IsSol k ℓ f g P q.1 q.2} ⊆ ParamSet k ℓ a m pf pg ∪ Z := by
  have hu0 : t - algebraMap K F a ≠ 0 := by
    intro h
    exact ht.nonconstant one_pos ⟨a, (sub_eq_zero.mp h).symm⟩
  set S := {P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F |
    P.ord (t - algebraMap K F a) ≠ 0}
  have hS : S.Finite := FinitenessOfSupport.finite _
  set φ : OAI.NumberTheory.Vojta.Unbounded.Four.Place F → K × K := fun P => (P.res f, P.res g)
  set Z := {q : ℕ × ℕ | ((q.1 : K), (q.2 : K)) ∈ φ '' S}
  have hZ : Z.Finite := by
    refine (hS.image φ).preimage ?_
    intro q _ q' _ h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  refine ⟨Z, hZ, ?_⟩
  rintro ⟨x, y⟩ ⟨hxk, P, hf, hg, hx, hy, -, hpr⟩
  have hPO : P ≠ O₂ := by
    rintro rfl
    rcases hO with h | h
    · exact absurd hf (not_le.mpr h)
    · exact absurd hg (not_le.mpr h)
  have htr : P.Reg t := ht.reg hPO
  have hur : P.Reg (t - algebraMap K F a) := P.reg_sub htr (P.reg_algebraMap a)
  have hres_u : P.res (t - algebraMap K F a) = P.res t - a := by
    rw [P.res_sub htr (P.reg_algebraMap a), P.res_algebraMap]
  by_cases hτ : P.res t = a
  · right
    refine ⟨P, ?_, ?_⟩
    · show P.ord (t - algebraMap K F a) ≠ 0
      have hvan : P.Van (t - algebraMap K F a) := by
        rw [← P.res_eq_zero_iff hur, hres_u, hτ, sub_self]
      exact ((P.van_iff hu0).mp hvan).ne'
    · simp [φ, hx, hy]
  · left
    refine ⟨hxk, hpr, P.res t, hτ, ?_, ?_⟩
    · rw [← P.res_aeval htr, hpf, P.res_mul hf (P.reg_pow hur m), P.res_pow, hres_u, hx]
    · rw [← P.res_aeval htr, hpg, P.res_mul hg (P.reg_pow hur m), P.res_pow, hres_u, hy]

def ParamFinite : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ k → ∀ s : Curve, Exceptional k ℓ s →
    ∀ (O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn) (t : s.Fn),
      O₂ ∈ poleSet (uf s) (vf s) → Leading O₂ 1 t →
      ∀ (a : K) (m : ℕ) (pf pg : Polynomial K),
        Polynomial.aeval t pf = uf s * (t - algebraMap K s.Fn a) ^ m →
        Polynomial.aeval t pg = vf s * (t - algebraMap K s.Fn a) ^ m →
        ((poleSet (uf s) (vf s) = {O₂} ∧ m = 0) ∨
          ∃ O₁, O₁ ≠ O₂ ∧ poleSet (uf s) (vf s) = {O₁, O₂} ∧ O₁.res t = a) →
        (ParamSet k ℓ a m pf pg).Finite

theorem exceptionalFinite_of_paramFinite (h : ParamFinite) : ExceptionalFinite := by
  intro k ℓ hℓ hk s hs
  have := functionFieldTheory
  obtain ⟨-, O₂, t, hO, ht, a, m, pf, pg, hpf, hpg, hc⟩ := exceptional_param k ℓ (by omega) (by omega) s hs
  obtain ⟨Z, hZ, hsub⟩ := sols_subset_param k ℓ hO ht a m pf pg hpf hpg
  refine ((h k ℓ hℓ hk s hs O₂ t hO ht a m pf pg hpf hpg hc).union hZ).subset ?_
  rintro ⟨x, y⟩ ⟨hxy, hpr, hev⟩
  exact hsub ⟨hxy, sol_of_locus s (by simp at hxy ⊢; omega) hpr hev⟩

theorem erdos931_of_paramFinite (h : ParamFinite) : Erdos931Statement :=
  erdos931_of_exceptionalFinite (exceptionalFinite_of_paramFinite h)

end JSP773
end
end

/- Matching -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
open Polynomial

def numPoly (k : ℕ) (a : K) (m : ℕ) (p : K[X]) : K[X] :=
  ∏ i ∈ Finset.Icc 1 k, (p + C (i : K) * (X - C a) ^ m)

lemma eval_numPoly (k : ℕ) (a : K) (m : ℕ) (p : K[X]) (τ : K) :
    (numPoly k a m p).eval τ = ∏ i ∈ Finset.Icc 1 k, (p.eval τ + (i : K) * (τ - a) ^ m) := by
  simp [numPoly, eval_prod]

def badSet (k ℓ : ℕ) (a : K) (m : ℕ) (pf pg : K[X]) : Set K :=
  {τ | ((numPoly k a m pf).eval τ = 0 ∧ (numPoly ℓ a m pg).eval τ ≠ 0) ∨
    ((numPoly k a m pf).eval τ ≠ 0 ∧ (numPoly ℓ a m pg).eval τ = 0)}

variable {F : Type} [Field F] [Algebra K F] [IsCurve F]

lemma exists_place_res [PlaceTheory] {t : F} (ht : Nonconstant t) (τ : K) :
    ∃ P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F, P.Reg t ∧ P.res t = τ := by
  obtain ⟨P, hP⟩ := exists_extends (Polynomial.aeval t)
    ((transcendental_iff_injective).mp ht.transcendental) (Polynomial.aeval τ)
  exact ⟨P, by simpa using (hP X).1, by simpa using (hP X).2⟩

lemma block_mul_pow (k : ℕ) {f t : F} {a : K} {m : ℕ} {p : K[X]}
    (hp : Polynomial.aeval t p = f * (t - algebraMap K F a) ^ m) :
    (∏ i ∈ Finset.Icc 1 k, (f + algebraMap K F (i : K))) * (t - algebraMap K F a) ^ (m * k) =
      Polynomial.aeval t (numPoly k a m p) := by
  have hk : (t - algebraMap K F a) ^ (m * k) =
      ∏ _i ∈ Finset.Icc 1 k, (t - algebraMap K F a) ^ m := by
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
  rw [hk, ← Finset.prod_mul_distrib, numPoly, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_add, map_mul, map_pow, map_sub, aeval_X, aeval_C, hp]
  ring

lemma place_mem_of_bad [PlaceTheory] (k ℓ : ℕ) {f g t : F} {a : K} {m : ℕ} {pf pg : K[X]}
    (hpf : Polynomial.aeval t pf = f * (t - algebraMap K F a) ^ m)
    (hpg : Polynomial.aeval t pg = g * (t - algebraMap K F a) ^ m)
    (hA : numPoly k a m pf ≠ 0) (hB : numPoly ℓ a m pg ≠ 0) (ht : Nonconstant t)
    {P : OAI.NumberTheory.Vojta.Unbounded.Four.Place F} (hf : P.Reg f) (hg : P.Reg g)
    (htr : P.Reg t) (hu : m = 0 ∨ P.res t ≠ a) (hbad : P.res t ∈ badSet k ℓ a m pf pg) :
    P ∈ OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ f g) \
      czSet (blockFn k f g 0) (blockFn ℓ f g 1) := by
  have hinj := (transcendental_iff_injective (R := K) (x := t)).mp ht.transcendental
  set u := t - algebraMap K F a
  have hur : P.Reg u := P.reg_sub htr (P.reg_algebraMap a)
  have hres_u : P.res u = P.res t - a := by
    rw [P.res_sub htr (P.reg_algebraMap a), P.res_algebraMap]
  have hpow : ∀ n, P.res u ^ (m * n) ≠ 0 := by
    intro n
    rcases hu with h | h
    · simp [h]
    · exact pow_ne_zero _ (by rw [hres_u]; exact sub_ne_zero.mpr h)

  have hAeq := block_mul_pow k hpf
  have hBeq := block_mul_pow ℓ hpg
  rw [← blockFn_zero (g := g)] at hAeq
  rw [← blockFn_one (f := f)] at hBeq
  have hAr : P.Reg (blockFn k f g 0) := by
    rw [blockFn_zero]; exact P.mem_O.mp (Subalgebra.prod_mem _ fun i _ => P.mem_O.mpr (P.reg_add hf (P.reg_algebraMap _)))
  have hBr : P.Reg (blockFn ℓ f g 1) := by
    rw [blockFn_one]; exact P.mem_O.mp (Subalgebra.prod_mem _ fun i _ => P.mem_O.mpr (P.reg_add hg (P.reg_algebraMap _)))
  set A := blockFn k f g 0
  set B := blockFn ℓ f g 1
  have hA0 : A ≠ 0 := by
    intro h
    apply hA
    apply hinj
    rw [map_zero, ← hAeq, h, zero_mul]
  have hB0 : B ≠ 0 := by
    intro h
    apply hB
    apply hinj
    rw [map_zero, ← hBeq, h, zero_mul]

  have key : ∀ (z : F) (n : ℕ) (q : K[X]), P.Reg z → z ≠ 0 →
      z * u ^ (m * n) = Polynomial.aeval t q → (0 < P.ord z ↔ q.eval (P.res t) = 0) := by
    intro z n q hz hz0 hq
    have h1 : P.res (z * u ^ (m * n)) = q.eval (P.res t) := by rw [hq, P.res_aeval htr]
    rw [P.res_mul hz (P.reg_pow hur _), P.res_pow] at h1
    rw [← P.van_iff hz0, ← P.res_eq_zero_iff hz, ← h1]
    constructor
    · intro h; rw [h, zero_mul]
    · intro h; exact (mul_eq_zero.mp h).resolve_right (hpow n)
  have kA := key A _ _ hAr hA0 hAeq
  have kB := key B _ _ hBr hB0 hBeq
  have hAnn : 0 ≤ P.ord A := hAr
  have hBnn : 0 ≤ P.ord B := hBr
  refine ⟨⟨3, 0, ?_⟩, ?_⟩
  · rw [tup_three, tup_zero, P.ord_mul hA0 hB0, P.ord_one]
    rcases hbad with ⟨h1, -⟩ | ⟨-, h2⟩
    · have := kA.mpr h1; omega
    · have := kB.mpr h2; omega
  · rintro ⟨h1, h2⟩
    rcases hbad with ⟨-, h⟩ | ⟨h, -⟩
    · exact h (kB.mp h2)
    · exact h (kA.mp h1)

theorem exceptional_badSet (k ℓ : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ ℓ) (s : Curve)
    (h : Exceptional k ℓ s) (O₂ : OAI.NumberTheory.Vojta.Unbounded.Four.Place s.Fn) (t : s.Fn)
    (ht : Leading O₂ 1 t) (a : K) (m : ℕ) (pf pg : K[X])
    (hpf : Polynomial.aeval t pf = uf s * (t - algebraMap K s.Fn a) ^ m)
    (hpg : Polynomial.aeval t pg = vf s * (t - algebraMap K s.Fn a) ^ m)
    (hcase : (poleSet (uf s) (vf s) = {O₂} ∧ m = 0) ∨
      ∃ O₁, O₁ ≠ O₂ ∧ poleSet (uf s) (vf s) = {O₁, O₂} ∧ O₁.res t = a)
    (hA : numPoly k a m pf ≠ 0) (hB : numPoly ℓ a m pg ≠ 0) :
    (m = 0 ∧ (badSet k ℓ a m pf pg).Finite ∧ (badSet k ℓ a m pf pg).ncard ≤ 1) ∨
      badSet k ℓ a m pf pg ⊆ {a} := by
  have := functionFieldTheory
  obtain ⟨-, hcard, hsub, -⟩ := exceptional_curve_shape k ℓ hk hl s h
  set M := OAI.NumberTheory.Vojta.Unbounded.Four.marks (tup k ℓ (uf s) (vf s))
  set Cz := czSet (blockFn k (uf s) (vf s) 0) (blockFn ℓ (uf s) (vf s) 1)
  set S := poleSet (uf s) (vf s)
  have hMf : M.Finite := marks_finite _
  have hMCf : (M \ Cz).Finite := hMf.sdiff
  set D := (M \ Cz) \ S
  have hDf : D.Finite := hMCf.sdiff
  have hD : D.ncard + S.ncard ≤ 2 := by
    have e : D.ncard = (M \ Cz).ncard - S.ncard := Set.ncard_sdiff hsub (hMCf.subset hsub)
    have := Set.ncard_le_ncard hsub hMCf
    omega
  have hnc : Nonconstant t := ht.nonconstant one_pos
  choose Pτ hPreg hPres using exists_place_res hnc
  have hne2 : ∀ τ, Pτ τ ≠ O₂ := by
    intro τ e
    have h1 := hPreg τ
    rw [e] at h1
    have := ht.ord
    exact absurd h1 (by unfold OAI.NumberTheory.Vojta.Unbounded.Four.Place.Reg; omega)
  have regS : ∀ P, P ∉ S → P.Reg (uf s) ∧ P.Reg (vf s) := by
    intro P hP
    simp only [S, poleSet, Set.mem_ofPred_eq, not_or, not_lt] at hP
    exact hP
  have hinj : Set.InjOn Pτ (badSet k ℓ a m pf pg) := by
    intro τ _ τ' _ e
    rw [← hPres τ, ← hPres τ', e]
  rcases hcase with ⟨hS, hm⟩ | ⟨O₁, h12, hS, hO₁⟩
  · left
    have hmaps : Set.MapsTo Pτ (badSet k ℓ a m pf pg) D := by
      intro τ hτ
      have hnS : Pτ τ ∉ S := by rw [hS]; exact hne2 τ
      obtain ⟨hf, hg⟩ := regS _ hnS
      exact ⟨place_mem_of_bad k ℓ hpf hpg hA hB hnc hf hg (hPreg τ) (Or.inl hm)
        (by rw [hPres τ]; exact hτ), hnS⟩
    have hS1 : S.ncard = 1 := by rw [hS, Set.ncard_singleton]
    refine ⟨hm, Set.Finite.of_finite_image (hDf.subset (hmaps.image_subset)) hinj, ?_⟩
    have := Set.ncard_le_ncard_of_injOn Pτ hmaps hinj hDf
    omega
  · right
    intro τ hτ
    by_contra hτa
    rw [Set.mem_singleton_iff] at hτa
    have hnS : Pτ τ ∉ S := by
      rw [hS]
      rintro (e | e)
      · apply hτa
        rw [← hPres τ, e, hO₁]
      · exact hne2 τ e
    obtain ⟨hf, hg⟩ := regS _ hnS
    have hmem : Pτ τ ∈ D := ⟨place_mem_of_bad k ℓ hpf hpg hA hB hnc hf hg (hPreg τ)
      (Or.inr (by rw [hPres τ]; exact hτa)) (by rw [hPres τ]; exact hτ), hnS⟩
    have hS2 : S.ncard = 2 := by rw [hS, Set.ncard_pair h12]
    have hpos : 0 < D.ncard := (Set.ncard_pos hDf).mpr ⟨_, hmem⟩
    omega

end JSP773
end
end

/- PolyReduction -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
open Polynomial

def PolyFinite : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ k → ∀ (a : K) (m : ℕ) (pf pg : K[X]),
    numPoly k a m pf ≠ 0 → numPoly ℓ a m pg ≠ 0 →
    ((m = 0 ∧ (badSet k ℓ a m pf pg).Finite ∧ (badSet k ℓ a m pf pg).ncard ≤ 1) ∨
      badSet k ℓ a m pf pg ⊆ {a}) →
    (ParamSet k ℓ a m pf pg).Finite

lemma paramSet_empty_of_numPoly_eq_zero {k : ℕ} {a : K} {m : ℕ} {p : K[X]}
    (h : numPoly k a m p = 0) (x : ℕ) (τ : K) (hτ : τ ≠ a)
    (hx : p.eval τ = (x : K) * (τ - a) ^ m) : False := by
  rw [numPoly, Finset.prod_eq_zero_iff] at h
  obtain ⟨i, hi, h0⟩ := h
  have := congrArg (eval τ) h0
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_zero, hx] at this
  have hpow : (τ - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hτ)
  have h2 : ((x + i : ℕ) : K) = 0 := by
    push_cast
    exact (mul_eq_zero.mp (by rw [add_mul]; exact this)).resolve_right hpow
  have : x + i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  exact this (by exact_mod_cast h2)

theorem paramFinite_of_polyFinite (H : PolyFinite) : ParamFinite := by
  intro k ℓ hℓ hk s hs O₂ t hO ht a m pf pg hpf hpg hc
  by_cases hA : numPoly k a m pf = 0
  · convert Set.finite_empty
    ext ⟨x, y⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, τ, hτ, hx, -⟩
    exact paramSet_empty_of_numPoly_eq_zero hA x τ hτ hx
  by_cases hB : numPoly ℓ a m pg = 0
  · convert Set.finite_empty
    ext ⟨x, y⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, τ, hτ, -, hy⟩
    exact paramSet_empty_of_numPoly_eq_zero hB y τ hτ hy
  exact H k ℓ hℓ hk a m pf pg hA hB
    (exceptional_badSet k ℓ (by omega) (by omega) s hs O₂ t ht a m pf pg hpf hpg hc hA hB)

theorem erdos931_of_polyFinite (H : PolyFinite) : Erdos931Statement :=
  erdos931_of_paramFinite (paramFinite_of_polyFinite H)

end JSP773
end
end

/- Interface -/
section
noncomputable section

namespace JSP773

open OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial

def cx (z : K) : ℂ := (toQbar z : ℂ)

def IsRealPoly (p : K[X]) : Prop := ∀ i, (cx (p.coeff i)).im = 0

def xorZeros (A B : K[X]) : Set K := {τ | (A.eval τ = 0 ∧ B.eval τ ≠ 0) ∨ (A.eval τ ≠ 0 ∧ B.eval τ = 0)}

structure OnePoleData (k ℓ : ℕ) where
  F : K[X]
  G : K[X]
  realF : IsRealPoly F
  realG : IsRealPoly G
  degF_pos : 1 ≤ F.natDegree
  deg_le : F.natDegree ≤ G.natDegree
  matching : (xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G)).Finite ∧
    (xorZeros (numPoly k 0 0 F) (numPoly ℓ 0 0 G)).ncard ≤ 1
  infinite : {τ : K | ∃ x y : ℕ, F.eval τ = x ∧ G.eval τ = y ∧ x + k ≤ y ∧
    (blk k x).primeFactors = (blk ℓ y).primeFactors}.Infinite

structure TwoPoleData (k ℓ : ℕ) where
  F : K[X]
  G : K[X]
  m : ℕ
  n : ℕ
  realF : IsRealPoly F
  realG : IsRealPoly G
  m_pos : 1 ≤ m
  m_le : m ≤ n
  F0 : F.eval 0 ≠ 0
  G0 : G.eval 0 ≠ 0
  degF : F.natDegree = 2 * m
  degG : G.natDegree = 2 * n
  matching : ∀ τ : K, τ ≠ 0 →
    ((∏ i ∈ Finset.Icc 1 k, (F.eval τ + (i : K) * τ ^ m)) = 0 ↔
      (∏ j ∈ Finset.Icc 1 ℓ, (G.eval τ + (j : K) * τ ^ n)) = 0)
  infinite : {τ : K | τ ≠ 0 ∧ ∃ x y : ℕ, F.eval τ = x * τ ^ m ∧ G.eval τ = y * τ ^ n ∧ x + k ≤ y ∧
    (blk k x).primeFactors = (blk ℓ y).primeFactors}.Infinite

def CoreExclusion : Prop :=
  ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ ≤ k → IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)

def GlueStatement : Prop := CoreExclusion → PolyFinite

theorem erdos931_of_core (hg : GlueStatement) (hc : CoreExclusion) : Erdos931Statement :=
  erdos931_of_polyFinite (hg hc)

end JSP773
end
end
