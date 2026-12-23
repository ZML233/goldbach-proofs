import Conjectures.Erdos.P931.Base02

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

/- Core -/
section
noncomputable section

namespace JSP773

theorem coreExclusion_of
    (hEq : ∀ k : ℕ, 3 ≤ k → IsEmpty (OnePoleData k k) ∧ IsEmpty (TwoPoleData k k))
    (hUn : ∀ k ℓ : ℕ, 3 ≤ ℓ → ℓ < k → IsEmpty (OnePoleData k ℓ) ∧ IsEmpty (TwoPoleData k ℓ)) :
    CoreExclusion := by
  intro k ℓ hℓ hk
  rcases eq_or_lt_of_le hk with h | h
  · exact h ▸ hEq ℓ hℓ
  · exact hUn k ℓ hℓ h

end JSP773
end
end

/- JSP773.Glue.Defs -/
section

end

/- JSP773.Glue.Basic -/
section
namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

noncomputable section

def IsPole (f : RatFunc K) (τ : K) : Prop := f.denom.eval τ = 0

def val (f : RatFunc K) (τ : K) : K := f.num.eval τ / f.denom.eval τ

def Marked (k : ℕ) (f : RatFunc K) (τ : K) : Prop :=
  ¬ IsPole f τ ∧ ∃ i ∈ Finset.Icc 1 k, val f τ = -(i : K)

def Bad (k ℓ : ℕ) (f g : RatFunc K) : Set K :=
  {τ | IsPole f τ ∨ IsPole g τ ∨ ¬ (Marked k f τ ↔ Marked ℓ g τ)}

def RegInf (f : RatFunc K) : Prop := f.num.natDegree ≤ f.denom.natDegree

def valInf (f : RatFunc K) : K := f.num.coeff f.denom.natDegree / f.denom.leadingCoeff

def MarkedInf (k : ℕ) (f : RatFunc K) : Prop := ∃ i ∈ Finset.Icc 1 k, valInf f = -(i : K)

def GoodInf (k ℓ : ℕ) (f g : RatFunc K) : Prop :=
  RegInf f ∧ RegInf g ∧ (MarkedInf k f ↔ MarkedInf ℓ g)

def Values (k ℓ : ℕ) (f g : RatFunc K) (S : Set K) : Set (ℕ × ℕ) :=
  {q | q.1 + k ≤ q.2 ∧ (blk k q.1).primeFactors = (blk ℓ q.2).primeFactors ∧
    ∃ τ ∈ S, ¬ IsPole f τ ∧ ¬ IsPole g τ ∧ val f τ = q.1 ∧ val g τ = q.2}

def ratPts : Set K := Set.range (algebraMap ℚ K)

def IsRat (f : RatFunc K) : Prop := (∀ i, f.num.coeff i ∈ ratPts) ∧ (∀ i, f.denom.coeff i ∈ ratPts)

structure Normal (k ℓ : ℕ) where
  f : RatFunc K
  g : RatFunc K
  bad_fin : (Bad k ℓ f g).Finite
  bad_card : (Bad k ℓ f g).ncard ≤ 2
  inf : GoodInf k ℓ f g
  vals : (Values k ℓ f g Set.univ).Infinite

open Classical in

def badCount (k ℓ : ℕ) (f g : RatFunc K) : ℕ :=
  (Bad k ℓ f g).ncard + if GoodInf k ℓ f g then 0 else 1

structure Curve (k ℓ : ℕ) where
  f : RatFunc K
  g : RatFunc K
  bad_fin : (Bad k ℓ f g).Finite
  bad_card : badCount k ℓ f g ≤ 2
  vals : (Values k ℓ f g Set.univ).Infinite

def Gen (f g : RatFunc K) : Prop :=
  IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) = ⊤

def RatData (k ℓ : ℕ) (f g : RatFunc K) : Prop :=
  IsRat f ∧ IsRat g ∧ (Values k ℓ f g ratPts).Infinite

end

end JSP773.Glue
end

/- JSP773.Glue.Normalize -/
section
namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

theorem Normal.toCurve {k ℓ : ℕ} (N : Normal k ℓ) : ∃ C : Curve k ℓ, C.f = N.f ∧ C.g = N.g := by
  classical
  refine ⟨⟨N.f, N.g, N.bad_fin, ?_, N.vals⟩, rfl, rfl⟩
  simp only [badCount, N.inf, reduceIte]
  simpa using N.bad_card

private theorem eval_reflect' {N : ℕ} {p : K[X]} (hp : p.natDegree ≤ N) {s : K} (hs : s ≠ 0) :
    (reflect N p).eval s = s ^ N * p.eval s⁻¹ := by
  let _ : Invertible s⁻¹ := invertibleOfNonzero (inv_ne_zero hs)
  have h := eval₂_reflect_mul_pow (RingHom.id K) s⁻¹ N p hp
  rw [invOf_eq_inv, inv_inv, inv_pow, eval₂_id, eval₂_id] at h
  rw [← h]
  field_simp

private theorem natDegree_reflect_le' {N : ℕ} {p : K[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  simp only [coeff_reflect, ← revAtFun_eq, revAtFun, show ¬ i ≤ N by omega, reduceIte]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem coeff_reflect_self (N : ℕ) (p : K[X]) : (reflect N p).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]

private theorem coeff_reflect_zero (N : ℕ) (p : K[X]) : (reflect N p).coeff 0 = p.coeff N := by
  rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero]

private theorem natDegree_shift (p : K[X]) (c : K) : (p.comp (X + C c)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]

private theorem coeff_shift_natDegree (p : K[X]) (c : K) :
    (p.comp (X + C c)).coeff p.natDegree = p.leadingCoeff := by
  have h := leadingCoeff_comp (p := p) (q := X + C c) (by rw [natDegree_X_add_C]; exact one_ne_zero)
  rw [leadingCoeff_X_add_C, one_pow, mul_one] at h
  rw [← h, leadingCoeff, natDegree_shift]

private theorem coeff_zero_shift (p : K[X]) (c : K) : (p.comp (X + C c)).coeff 0 = p.eval c := by
  rw [coeff_zero_eq_eval_zero, eval_comp]; simp

noncomputable section

private abbrev tN (f : RatFunc K) : ℕ := max f.num.natDegree f.denom.natDegree

private def tnum (c : K) (f : RatFunc K) : K[X] :=
  C (f.denom.eval c)⁻¹ * reflect (tN f) (f.num.comp (X + C c))

private def tden (c : K) (f : RatFunc K) : K[X] :=
  C (f.denom.eval c)⁻¹ * reflect (tN f) (f.denom.comp (X + C c))

private def tr (c : K) (f : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (tnum c f) / algebraMap K[X] (RatFunc K) (tden c f)

private theorem tnum_eval (c : K) (f : RatFunc K) {s : K} (hs : s ≠ 0) :
    (tnum c f).eval s = (f.denom.eval c)⁻¹ * s ^ tN f * f.num.eval (s⁻¹ + c) := by
  rw [tnum, eval_mul, eval_C, eval_reflect' _ hs, eval_comp, mul_assoc]
  · simp
  · rw [natDegree_shift]; exact le_max_left _ _

private theorem tden_eval (c : K) (f : RatFunc K) {s : K} (hs : s ≠ 0) :
    (tden c f).eval s = (f.denom.eval c)⁻¹ * s ^ tN f * f.denom.eval (s⁻¹ + c) := by
  rw [tden, eval_mul, eval_C, eval_reflect' _ hs, eval_comp, mul_assoc]
  · simp
  · rw [natDegree_shift]; exact le_max_right _ _

private theorem tnum_natDegree_le (c : K) (f : RatFunc K) : (tnum c f).natDegree ≤ tN f :=
  (natDegree_C_mul_le _ _).trans
    (natDegree_reflect_le' (by rw [natDegree_shift]; exact le_max_left _ _))

private theorem tden_natDegree_le (c : K) (f : RatFunc K) : (tden c f).natDegree ≤ tN f :=
  (natDegree_C_mul_le _ _).trans
    (natDegree_reflect_le' (by rw [natDegree_shift]; exact le_max_right _ _))

private theorem tnum_coeff (c : K) (f : RatFunc K) :
    (tnum c f).coeff (tN f) = f.num.eval c / f.denom.eval c := by
  rw [tnum, coeff_C_mul, coeff_reflect_self, coeff_zero_shift, div_eq_inv_mul]

private theorem tden_coeff (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tden c f).coeff (tN f) = 1 := by
  rw [tden, coeff_C_mul, coeff_reflect_self, coeff_zero_shift, inv_mul_cancel₀ hc]

private theorem tden_monic (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tden c f).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one _ (tden_natDegree_le c f) (tden_coeff c f hc)

private theorem tden_natDegree (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tden c f).natDegree = tN f :=
  natDegree_eq_of_le_of_coeff_ne_zero (tden_natDegree_le c f) (by rw [tden_coeff c f hc]; exact one_ne_zero)

private theorem t_coprime (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    IsCoprime (tnum c f) (tden c f) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K]
  intro a
  simp only [coe_aeval_eq_eval]
  have hu : (f.denom.eval c)⁻¹ ≠ 0 := inv_ne_zero hc
  by_cases ha : a = 0
  · subst ha
    rw [← coeff_zero_eq_eval_zero, ← coeff_zero_eq_eval_zero, tnum, tden, coeff_C_mul, coeff_C_mul,
      coeff_reflect_zero, coeff_reflect_zero]
    by_cases h : f.num.natDegree ≤ f.denom.natDegree
    · right
      rw [tN, max_eq_right h, coeff_shift_natDegree]
      exact mul_ne_zero hu (leadingCoeff_ne_zero.2 f.denom_ne_zero)
    · left
      have h' : f.denom.natDegree ≤ f.num.natDegree := by omega
      rw [tN, max_eq_left h', coeff_shift_natDegree]
      refine mul_ne_zero hu (leadingCoeff_ne_zero.2 ?_)
      rintro h0
      rw [h0, natDegree_zero] at h
      exact h (Nat.zero_le _)
  · have hcop := (isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K _ _).1 f.isCoprime_num_denom (a⁻¹ + c)
    simp only [coe_aeval_eq_eval] at hcop
    rw [tnum_eval c f ha, tden_eval c f ha]
    have hm : (f.denom.eval c)⁻¹ * a ^ tN f ≠ 0 := mul_ne_zero hu (pow_ne_zero _ ha)
    exact hcop.imp (mul_ne_zero hm) (mul_ne_zero hm)

private theorem tden_ne_zero (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) : tden c f ≠ 0 :=
  (tden_monic c f hc).ne_zero

open Classical in
private theorem t_gcd (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    gcd (tnum c f) (tden c f) = 1 := by
  rw [← normalize_gcd, normalize_eq_one]
  exact (gcd_isUnit_iff _ _).2 (t_coprime c f hc)

private theorem tr_num (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tr c f).num = tnum c f := by
  rw [tr, RatFunc.num_div, t_gcd c f hc, EuclideanDomain.div_one, EuclideanDomain.div_one,
    (tden_monic c f hc).leadingCoeff, inv_one, C_1, one_mul]

private theorem tr_denom (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    (tr c f).denom = tden c f := by
  rw [tr, RatFunc.denom_div _ (tden_ne_zero c f hc), t_gcd c f hc, EuclideanDomain.div_one,
    (tden_monic c f hc).leadingCoeff, inv_one, C_1, one_mul]

private theorem tr_isPole (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) {s : K} (hs : s ≠ 0) :
    IsPole (tr c f) s ↔ IsPole f (s⁻¹ + c) := by
  rw [IsPole, IsPole, tr_denom c f hc, tden_eval c f hs]
  have hm : (f.denom.eval c)⁻¹ * s ^ tN f ≠ 0 := mul_ne_zero (inv_ne_zero hc) (pow_ne_zero _ hs)
  simp [hm]

private theorem tr_val (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) {s : K} (hs : s ≠ 0) :
    val (tr c f) s = val f (s⁻¹ + c) := by
  rw [val, val, tr_denom c f hc, tr_num c f hc, tden_eval c f hs, tnum_eval c f hs]
  have hm : (f.denom.eval c)⁻¹ * s ^ tN f ≠ 0 := mul_ne_zero (inv_ne_zero hc) (pow_ne_zero _ hs)
  rw [mul_div_mul_left _ _ hm]

private theorem tr_marked (k : ℕ) (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) {s : K}
    (hs : s ≠ 0) : Marked k (tr c f) s ↔ Marked k f (s⁻¹ + c) := by
  rw [Marked, Marked, tr_isPole c f hc hs, tr_val c f hc hs]

private theorem tr_regInf (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) : RegInf (tr c f) := by
  rw [RegInf, tr_denom c f hc, tr_num c f hc, tden_natDegree c f hc]
  exact tnum_natDegree_le c f

private theorem tr_valInf (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    valInf (tr c f) = val f c := by
  rw [valInf, tr_denom c f hc, tr_num c f hc, tden_natDegree c f hc, tnum_coeff,
    (tden_monic c f hc).leadingCoeff, div_one, val]

private theorem tr_markedInf (k : ℕ) (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) :
    MarkedInf k (tr c f) ↔ Marked k f c := by
  rw [MarkedInf, Marked, tr_valInf c f hc]
  exact (and_iff_right (show ¬ IsPole f c from hc)).symm

private theorem tr_isRat (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) (hcr : c ∈ ratPts)
    (hf : IsRat f) : IsRat (tr c f) := by
  obtain ⟨c₀, rfl⟩ := hcr
  obtain ⟨hn, hd⟩ := hf
  obtain ⟨P, hP⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 hn)
  obtain ⟨Q, hQ⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 hd)
  have key : ∀ R : ℚ[X], C (f.denom.eval (algebraMap ℚ K c₀))⁻¹ *
      reflect (tN f) ((R.map (algebraMap ℚ K)).comp (X + C (algebraMap ℚ K c₀))) =
      map (algebraMap ℚ K) (C (Q.eval c₀)⁻¹ * reflect (tN f) (R.comp (X + C c₀))) := by
    intro R
    have hQ' : f.denom = Q.map (algebraMap ℚ K) := hQ.symm
    rw [hQ', eval_map, eval₂_at_apply, Polynomial.map_mul, map_C, ← reflect_map, map_comp,
      Polynomial.map_add, map_X, map_C, map_inv₀ (algebraMap ℚ K)]
  have hP' : f.num = P.map (algebraMap ℚ K) := hP.symm
  have hQ' : f.denom = Q.map (algebraMap ℚ K) := hQ.symm
  rw [IsRat, tr_num _ _ hc, tr_denom _ _ hc]
  refine ⟨(lifts_iff_coeff_lifts _).1 ((mem_lifts _).2
      ⟨C (Q.eval c₀)⁻¹ * reflect (tN f) (P.comp (X + C c₀)), ?_⟩),
    (lifts_iff_coeff_lifts _).1 ((mem_lifts _).2
      ⟨C (Q.eval c₀)⁻¹ * reflect (tN f) (Q.comp (X + C c₀)), ?_⟩)⟩
  · rw [tnum, ← key P, hP]
  · rw [tden, ← key Q, hQ]

private theorem aeval_shift (c : K) (p : K[X]) {N : ℕ} (hp : p.natDegree ≤ N) :
    aeval ((RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c) p * RatFunc.X ^ N =
      algebraMap K[X] (RatFunc K) (reflect N (p.comp (X + C c))) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  let _ : Invertible (RatFunc.X : RatFunc K)⁻¹ := invertibleOfNonzero (inv_ne_zero hX)
  have h := eval₂_reflect_mul_pow (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ N
    (p.comp (X + C c)) (by rw [natDegree_shift]; exact hp)
  rw [invOf_eq_inv, inv_inv, inv_pow] at h
  have h1 : eval₂ (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K)⁻¹ (p.comp (X + C c)) =
      aeval ((RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c) p := by
    rw [← aeval_def, aeval_comp]
    simp [RatFunc.algebraMap_eq_C]
  have h2 : eval₂ (algebraMap K (RatFunc K)) (RatFunc.X : RatFunc K) (reflect N (p.comp (X + C c))) =
      algebraMap K[X] (RatFunc K) (reflect N (p.comp (X + C c))) := by
    rw [← aeval_def, RatFunc.aeval_X_left_eq_algebraMap]
  rw [← h1, ← h2, ← h]
  field_simp

private theorem aeval_shift_ne_zero (c : K) {p : K[X]} (hp : p ≠ 0) :
    aeval ((RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c) p ≠ 0 := by
  intro h0
  have h := aeval_shift c p (le_refl p.natDegree)
  rw [h0, zero_mul] at h
  have h3 : reflect p.natDegree (p.comp (X + C c)) = 0 :=
    RatFunc.algebraMap_injective K (by rw [← h, map_zero])
  rw [reflect_eq_zero_iff] at h3
  have h4 := coeff_shift_natDegree p c
  rw [h3, coeff_zero] at h4
  exact hp (leadingCoeff_eq_zero.1 h4.symm)

private def sub (c : K) : RatFunc K →ₐ[K] RatFunc K :=
  RatFunc.liftAlgHom (aeval ((RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c)) (by
    intro p hp
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact aeval_shift_ne_zero c (nonZeroDivisors.ne_zero hp))

private theorem sub_apply (c : K) (f : RatFunc K) (hc : f.denom.eval c ≠ 0) : sub c f = tr c f := by
  have hX : (RatFunc.X : RatFunc K) ^ tN f ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  rw [sub, RatFunc.liftAlgHom_apply, ← mul_div_mul_right _ _ hX,
    aeval_shift c f.num (le_max_left _ _), aeval_shift c f.denom (le_max_right _ _), tr, tnum, tden,
    map_mul, map_mul]
  have hu : algebraMap K[X] (RatFunc K) (C (f.denom.eval c)⁻¹) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective K), C_eq_zero]
    exact inv_ne_zero hc
  rw [mul_div_mul_left _ _ hu]

private theorem sub_X (c : K) : sub c RatFunc.X = (RatFunc.X : RatFunc K)⁻¹ + RatFunc.C c := by
  rw [sub, RatFunc.liftAlgHom_apply]
  simp

private theorem sub_range (c : K) : (sub c).fieldRange = ⊤ := by
  rw [eq_top_iff, ← RatFunc.adjoin_X, IntermediateField.adjoin_le_iff]
  rintro x rfl
  refine ⟨(RatFunc.X - RatFunc.C c)⁻¹, ?_⟩
  show sub c _ = _
  rw [map_inv₀, map_sub, sub_X, ← RatFunc.algebraMap_eq_C, AlgHom.commutes]
  simp

private theorem tr_gen (c : K) (f g : RatFunc K) (hf : f.denom.eval c ≠ 0)
    (hg : g.denom.eval c ≠ 0) (h : Gen f g) : Gen (tr c f) (tr c g) := by
  rw [Gen] at h ⊢
  have : ({tr c f, tr c g} : Set (RatFunc K)) = sub c '' {f, g} := by
    rw [Set.image_pair, sub_apply c f hf, sub_apply c g hg]
  rw [this, ← IntermediateField.adjoin_map, h, ← AlgHom.fieldRange_eq_map, sub_range]

end

theorem Curve.normal' {k ℓ : ℕ} (C : Curve k ℓ) :
    ∃ N : Normal k ℓ, (Gen C.f C.g → Gen N.f N.g) ∧
      (RatData k ℓ C.f C.g → RatData k ℓ N.f N.g) := by
  classical
  by_cases hG : GoodInf k ℓ C.f C.g
  · refine ⟨⟨C.f, C.g, C.bad_fin, ?_, hG, C.vals⟩, id, id⟩
    have := C.bad_card
    simp only [badCount, hG, reduceIte] at this
    omega
  have hcard : (Bad k ℓ C.f C.g).ncard ≤ 1 := by
    have := C.bad_card
    simp only [badCount, hG, reduceIte] at this
    omega
  have hinf : (ratPts : Set K).Infinite :=
    Set.infinite_range_of_injective (algebraMap ℚ K).injective
  obtain ⟨c, hcr, hcB⟩ := (hinf.sdiff C.bad_fin).nonempty
  have hcf : C.f.denom.eval c ≠ 0 := fun h => hcB (Or.inl h)
  have hcg : C.g.denom.eval c ≠ 0 := fun h => hcB (Or.inr (Or.inl h))
  have hcm : Marked k C.f c ↔ Marked ℓ C.g c := by
    by_contra h
    exact hcB (Or.inr (Or.inr h))
  have hsub : Bad k ℓ (tr c C.f) (tr c C.g) ⊆
      insert 0 ((fun τ => (τ - c)⁻¹) '' Bad k ℓ C.f C.g) := by
    intro s hs
    by_cases h0 : s = 0
    · exact Or.inl h0
    · refine Or.inr ⟨s⁻¹ + c, ?_, by simp⟩
      simpa only [Bad, Set.mem_ofPred_eq, tr_isPole c _ hcf h0, tr_isPole c _ hcg h0,
        tr_marked k c _ hcf h0, tr_marked ℓ c _ hcg h0] using hs
  have hfin' : (insert 0 ((fun τ => (τ - c)⁻¹) '' Bad k ℓ C.f C.g)).Finite :=
    (C.bad_fin.image _).insert 0
  have vals : ∀ S S' : Set K, (∀ τ ∈ S, τ ≠ c → (τ - c)⁻¹ ∈ S') →
      (Values k ℓ C.f C.g S).Infinite → (Values k ℓ (tr c C.f) (tr c C.g) S').Infinite := by
    intro S S' hS hV
    have hT : ({q : ℕ × ℕ | (q.1 : K) = val C.f c ∧ (q.2 : K) = val C.g c}).Subsingleton := by
      rintro ⟨a, b⟩ ⟨h1, h2⟩ ⟨a', b'⟩ ⟨h1', h2'⟩
      have e1 : a = a' := Nat.cast_injective (R := K) (h1.trans h1'.symm)
      have e2 : b = b' := Nat.cast_injective (R := K) (h2.trans h2'.symm)
      rw [e1, e2]
    refine (hV.sdiff hT.finite).mono ?_
    rintro q ⟨⟨h1, h2, τ, hτS, hpf, hpg, hvf, hvg⟩, hq⟩
    have hτc : τ ≠ c := by
      rintro rfl
      exact hq ⟨hvf.symm, hvg.symm⟩
    have hs : (τ - c)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 hτc)
    have e : ((τ - c)⁻¹)⁻¹ + c = τ := by rw [inv_inv]; ring
    refine ⟨h1, h2, (τ - c)⁻¹, hS τ hτS hτc, ?_, ?_, ?_, ?_⟩
    · rw [tr_isPole c _ hcf hs, e]; exact hpf
    · rw [tr_isPole c _ hcg hs, e]; exact hpg
    · rw [tr_val c _ hcf hs, e]; exact hvf
    · rw [tr_val c _ hcg hs, e]; exact hvg
  refine ⟨⟨tr c C.f, tr c C.g, hfin'.subset hsub, ?_, ⟨tr_regInf c _ hcf, tr_regInf c _ hcg, ?_⟩,
    vals Set.univ Set.univ (fun _ _ _ => trivial) C.vals⟩, tr_gen c _ _ hcf hcg, ?_⟩
  · have h1 := Set.ncard_le_ncard hsub hfin'
    have h2 := Set.ncard_insert_le (0 : K) ((fun τ => (τ - c)⁻¹) '' Bad k ℓ C.f C.g)
    have h3 := Set.ncard_image_le (f := fun τ => (τ - c)⁻¹) C.bad_fin
    omega
  · rw [tr_markedInf k c _ hcf, tr_markedInf ℓ c _ hcg]
    exact hcm
  · rintro ⟨hf, hg, hv⟩
    refine ⟨tr_isRat c _ hcf hcr hf, tr_isRat c _ hcg hcr hg, vals ratPts ratPts ?_ hv⟩
    obtain ⟨c₀, rfl⟩ := hcr
    rintro _ ⟨a, rfl⟩ -
    exact ⟨(a - c₀)⁻¹, by rw [map_inv₀, map_sub]⟩

end JSP773.Glue
end

/- JSP773.Glue.Step1 -/
section
namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

private noncomputable def mk (a : K) (m : ℕ) (p : K[X]) : RatFunc K :=
  algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) ((X - C a) ^ m)

private lemma mk_spec (a : K) (m : ℕ) (p : K[X]) {τ : K} (hτ : (τ - a) ^ m ≠ 0) :
    ¬ IsPole (mk a m p) τ ∧ val (mk a m p) τ = p.eval τ / (τ - a) ^ m := by
  have hD : ((X - C a) ^ m : K[X]) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero a)
  have hdvd : (mk a m p).denom ∣ (X - C a) ^ m := RatFunc.denom_div_dvd p _
  have heq : (mk a m p).num * (X - C a) ^ m = p * (mk a m p).denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hD).2 rfl
  have hDe : ((X - C a) ^ m : K[X]).eval τ = (τ - a) ^ m := by simp
  have hden : (mk a m p).denom.eval τ ≠ 0 := by
    intro h0
    obtain ⟨c, hc⟩ := hdvd
    apply hτ
    rw [← hDe, hc, eval_mul, h0, zero_mul]
  refine ⟨hden, ?_⟩
  have h2 := congrArg (eval τ) heq
  rw [eval_mul, eval_mul, hDe] at h2
  unfold val
  rw [div_eq_div_iff hden hτ]
  exact h2

private lemma marked_iff (k : ℕ) (a : K) (m : ℕ) (p : K[X]) {τ : K} (hτ : (τ - a) ^ m ≠ 0) :
    Marked k (mk a m p) τ ↔ (numPoly k a m p).eval τ = 0 := by
  obtain ⟨hp, hv⟩ := mk_spec a m p hτ
  unfold Marked numPoly
  rw [eval_prod, Finset.prod_eq_zero_iff, hv]
  constructor
  · rintro ⟨-, i, hi, h⟩
    refine ⟨i, hi, ?_⟩
    rw [div_eq_iff hτ] at h
    simp [h]
  · rintro ⟨i, hi, h⟩
    refine ⟨hp, i, hi, ?_⟩
    rw [div_eq_iff hτ]
    simp at h
    linear_combination h

private lemma bad_sub (k ℓ : ℕ) (a : K) (m : ℕ) (pf pg : K[X]) {τ : K} (hτ : (τ - a) ^ m ≠ 0)
    (hb : τ ∈ Bad k ℓ (mk a m pf) (mk a m pg)) : τ ∈ badSet k ℓ a m pf pg := by
  rcases hb with h | h | h
  · exact absurd h (mk_spec a m pf hτ).1
  · exact absurd h (mk_spec a m pg hτ).1
  · rw [marked_iff k a m pf hτ, marked_iff ℓ a m pg hτ] at h
    unfold badSet
    simp only [Set.mem_setOf_eq]
    tauto

theorem exists_curve {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) {a : K} {m : ℕ} {pf pg : K[X]}
    (hf : numPoly k a m pf ≠ 0) (hg : numPoly ℓ a m pg ≠ 0)
    (hbad : (m = 0 ∧ (badSet k ℓ a m pf pg).Finite ∧ (badSet k ℓ a m pf pg).ncard ≤ 1) ∨
      badSet k ℓ a m pf pg ⊆ {a})
    (hinf : (ParamSet k ℓ a m pf pg).Infinite) : Nonempty (Curve k ℓ) := by
  have key : (Bad k ℓ (mk a m pf) (mk a m pg)).Finite ∧
      (Bad k ℓ (mk a m pf) (mk a m pg)).ncard ≤ 1 := by
    rcases hbad with ⟨hm, hfin, hcard⟩ | hsub
    · have hs : Bad k ℓ (mk a m pf) (mk a m pg) ⊆ badSet k ℓ a m pf pg := by
        intro τ hτ
        exact bad_sub k ℓ a m pf pg (by simp [hm]) hτ
      exact ⟨hfin.subset hs, (Set.ncard_le_ncard hs hfin).trans hcard⟩
    · have hs : Bad k ℓ (mk a m pf) (mk a m pg) ⊆ {a} := by
        intro τ hτ
        by_contra hne
        have hne' : τ ≠ a := hne
        exact hne (hsub (bad_sub k ℓ a m pf pg (pow_ne_zero _ (sub_ne_zero.2 hne')) hτ))
      refine ⟨(Set.finite_singleton a).subset hs, ?_⟩
      exact (Set.ncard_le_ncard hs (Set.finite_singleton a)).trans (by simp)
  refine ⟨⟨mk a m pf, mk a m pg, key.1, ?_, ?_⟩⟩
  · unfold badCount
    split_ifs <;> omega
  · refine hinf.mono ?_
    rintro q ⟨h1, h2, τ, hτ, hpf, hpg⟩
    have hτ' : (τ - a) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hτ)
    obtain ⟨hp1, hv1⟩ := mk_spec a m pf hτ'
    obtain ⟨hp2, hv2⟩ := mk_spec a m pg hτ'
    refine ⟨h1, h2, τ, Set.mem_univ _, hp1, hp2, ?_, ?_⟩
    · rw [hv1, hpf, mul_div_cancel_right₀ _ hτ']
    · rw [hv2, hpg, mul_div_cancel_right₀ _ hτ']

end JSP773.Glue
end

/- JSP773.Glue.Step2 -/
section
namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

noncomputable section

private def At : Option K → RatFunc K → K → Prop
  | some τ, u, c => ¬ IsPole u τ ∧ val u τ = c
  | none, u, c => RegInf u ∧ valInf u = c

private lemma rep_key {u : RatFunc K} {a b : K[X]} (hb : b ≠ 0)
    (hu : u = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) :
    a * u.denom = u.num * b := by
  have hd : algebraMap K[X] (RatFunc K) u.denom ≠ 0 := by
    simpa using u.denom_ne_zero
  have hb' : algebraMap K[X] (RatFunc K) b ≠ 0 := by simpa using hb
  have h1 := (RatFunc.num_div_denom u).trans hu
  rw [div_eq_div_iff hd hb'] at h1
  have h2 : algebraMap K[X] (RatFunc K) (a * u.denom) = algebraMap K[X] (RatFunc K) (u.num * b) := by
    rw [map_mul, map_mul, h1]
  exact RatFunc.algebraMap_injective K h2

private lemma coprime_eval {u : RatFunc K} {τ : K} (h1 : u.num.eval τ = 0)
    (h2 : u.denom.eval τ = 0) : False := by
  obtain ⟨s, t, hst⟩ := RatFunc.isCoprime_num_denom u
  have := congrArg (Polynomial.eval τ) hst
  simp [h1, h2] at this

private lemma at_some_of_rep {u : RatFunc K} {a b : K[X]} {τ : K} (hb : b.eval τ ≠ 0)
    (hu : u = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b) :
    At (some τ) u (a.eval τ / b.eval τ) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have key := congrArg (Polynomial.eval τ) (rep_key hb0 hu)
  simp only [eval_mul] at key
  have hd : u.denom.eval τ ≠ 0 := by
    intro hd
    rw [hd, mul_zero] at key
    exact coprime_eval ((mul_eq_zero.mp key.symm).resolve_right hb) hd
  refine ⟨hd, ?_⟩
  unfold val
  rw [div_eq_div_iff hd hb]
  linear_combination -key

private lemma at_none_of_rep {u : RatFunc K} {a b : K[X]} (hb : b ≠ 0)
    (hu : u = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b)
    (hdeg : a.natDegree ≤ b.natDegree) :
    At none u (a.coeff b.natDegree / b.leadingCoeff) := by
  have key := rep_key hb hu
  have hd0 : u.denom ≠ 0 := u.denom_ne_zero
  have hreg : u.num.natDegree ≤ u.denom.natDegree := by
    by_cases ha : a = 0
    · have : u.num = 0 := by
        rw [ha, zero_mul] at key
        exact (mul_eq_zero.mp key.symm).resolve_right hb
      simp [this]
    · have hn : u.num ≠ 0 := by
        rintro hn
        rw [hn, zero_mul] at key
        exact (mul_ne_zero ha hd0) key
      have := congrArg Polynomial.natDegree key
      rw [natDegree_mul ha hd0, natDegree_mul hn hb] at this
      omega
  refine ⟨hreg, ?_⟩
  have h1 := coeff_mul_add_eq_of_natDegree_le hdeg (le_refl u.denom.natDegree)
  have h2 := coeff_mul_add_eq_of_natDegree_le hreg (le_refl b.natDegree)
  rw [key, add_comm, h2] at h1
  unfold valInf
  have hl1 : u.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd0
  have hl2 : b.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hb
  rw [div_eq_div_iff hl1 hl2]
  simp only [Polynomial.leadingCoeff]
  simp only [Polynomial.coeff_natDegree] at h1
  simp only [Polynomial.leadingCoeff] at h1 ⊢
  linear_combination h1

private lemma at_unique {P : Option K} {u : RatFunc K} {c d : K} (h1 : At P u c) (h2 : At P u d) :
    c = d := by
  cases P with
  | none => exact h1.2.symm.trans h2.2
  | some τ => exact h1.2.symm.trans h2.2

private lemma self_rep (u : RatFunc K) :
    u = algebraMap K[X] (RatFunc K) u.num / algebraMap K[X] (RatFunc K) u.denom :=
  (RatFunc.num_div_denom u).symm

private lemma algMap_ne_zero {b : K[X]} (hb : b ≠ 0) : algebraMap K[X] (RatFunc K) b ≠ 0 := by
  simpa using hb

private lemma at_C (P : Option K) (c : K) : At P (RatFunc.C c) c := by
  have hu : RatFunc.C c = algebraMap K[X] (RatFunc K) (Polynomial.C c) /
      algebraMap K[X] (RatFunc K) 1 := by simp
  cases P with
  | some τ =>
    have := at_some_of_rep (τ := τ) (b := 1) (by simp) hu
    simpa using this
  | none =>
    have := at_none_of_rep (b := 1) one_ne_zero hu (by simp)
    simpa using this

private lemma at_one (P : Option K) : At P 1 1 := by
  simpa using at_C P 1

private lemma at_zero (P : Option K) : At P 0 0 := by
  simpa using at_C P 0

private lemma at_add {P : Option K} {u v : RatFunc K} {c d : K} (hu : At P u c) (hv : At P v d) :
    At P (u + v) (c + d) := by
  have hud := algMap_ne_zero u.denom_ne_zero
  have hvd := algMap_ne_zero v.denom_ne_zero
  have hrep : u + v = algebraMap K[X] (RatFunc K) (u.num * v.denom + u.denom * v.num) /
      algebraMap K[X] (RatFunc K) (u.denom * v.denom) := by
    conv_lhs => rw [self_rep u, self_rep v]
    rw [div_add_div _ _ hud hvd]
    simp only [map_mul, map_add]
  cases P with
  | some τ =>
    obtain ⟨hu1, rfl⟩ := hu
    obtain ⟨hv1, rfl⟩ := hv
    unfold IsPole at hu1 hv1
    have := at_some_of_rep (τ := τ) (b := u.denom * v.denom)
      (by simp [hu1, hv1]) hrep
    convert this using 1
    unfold val
    simp only [eval_mul, eval_add]
    field_simp
  | none =>
    obtain ⟨hu1, rfl⟩ := hu
    obtain ⟨hv1, rfl⟩ := hv
    unfold RegInf at hu1 hv1
    have hb : u.denom * v.denom ≠ 0 := mul_ne_zero u.denom_ne_zero v.denom_ne_zero
    have hnd : (u.denom * v.denom).natDegree = u.denom.natDegree + v.denom.natDegree :=
      natDegree_mul u.denom_ne_zero v.denom_ne_zero
    have := at_none_of_rep hb hrep (by
      rw [hnd]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact natDegree_mul_le.trans (by omega)
      · exact natDegree_mul_le.trans (by omega))
    convert this using 1
    rw [hnd, coeff_add, coeff_mul_add_eq_of_natDegree_le hu1 le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl hv1, leadingCoeff_mul]
    unfold valInf
    have hl1 : u.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr u.denom_ne_zero
    have hl2 : v.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr v.denom_ne_zero
    simp only [Polynomial.coeff_natDegree]
    field_simp

private lemma at_mul {P : Option K} {u v : RatFunc K} {c d : K} (hu : At P u c) (hv : At P v d) :
    At P (u * v) (c * d) := by
  have hrep : u * v = algebraMap K[X] (RatFunc K) (u.num * v.num) /
      algebraMap K[X] (RatFunc K) (u.denom * v.denom) := by
    conv_lhs => rw [self_rep u, self_rep v]
    rw [div_mul_div_comm]
    simp only [map_mul]
  cases P with
  | some τ =>
    obtain ⟨hu1, rfl⟩ := hu
    obtain ⟨hv1, rfl⟩ := hv
    unfold IsPole at hu1 hv1
    have := at_some_of_rep (τ := τ) (b := u.denom * v.denom)
      (by simp [hu1, hv1]) hrep
    convert this using 1
    unfold val
    simp only [eval_mul]
    field_simp
  | none =>
    obtain ⟨hu1, rfl⟩ := hu
    obtain ⟨hv1, rfl⟩ := hv
    unfold RegInf at hu1 hv1
    have hb : u.denom * v.denom ≠ 0 := mul_ne_zero u.denom_ne_zero v.denom_ne_zero
    have hnd : (u.denom * v.denom).natDegree = u.denom.natDegree + v.denom.natDegree :=
      natDegree_mul u.denom_ne_zero v.denom_ne_zero
    have := at_none_of_rep hb hrep (by
      rw [hnd]
      exact natDegree_mul_le.trans (by omega))
    convert this using 1
    rw [hnd, coeff_mul_add_eq_of_natDegree_le hu1 hv1, leadingCoeff_mul]
    unfold valInf
    have hl1 : u.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr u.denom_ne_zero
    have hl2 : v.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr v.denom_ne_zero
    field_simp

private lemma inv_rep (u : RatFunc K) :
    u⁻¹ = algebraMap K[X] (RatFunc K) u.denom / algebraMap K[X] (RatFunc K) u.num := by
  conv_lhs => rw [self_rep u]
  rw [inv_div]

private lemma at_inv {P : Option K} {u : RatFunc K} {c : K} (hu : At P u c) (hc : c ≠ 0) :
    At P u⁻¹ c⁻¹ := by
  cases P with
  | some τ =>
    obtain ⟨hu1, rfl⟩ := hu
    unfold val at hc
    have hn : u.num.eval τ ≠ 0 := fun h => hc (by rw [h, zero_div])
    have := at_some_of_rep hn (inv_rep u)
    convert this using 1
    unfold val
    rw [inv_div]
  | none =>
    obtain ⟨hu1, rfl⟩ := hu
    unfold RegInf at hu1
    unfold valInf at hc
    have hn : u.num.coeff u.denom.natDegree ≠ 0 := fun h => hc (by rw [h, zero_div])
    have hdeg : u.num.natDegree = u.denom.natDegree :=
      le_antisymm hu1 (le_natDegree_of_ne_zero hn)
    have hn0 : u.num ≠ 0 := by rintro h; simp [h] at hn
    have := at_none_of_rep hn0 (inv_rep u) hdeg.ge
    convert this using 1
    unfold valInf
    rw [inv_div, hdeg, Polynomial.coeff_natDegree, ← hdeg, Polynomial.coeff_natDegree]

private lemma at_pow {P : Option K} {u : RatFunc K} {c : K} (hu : At P u c) (n : ℕ) :
    At P (u ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using at_one P
  | succ n ih => rw [pow_succ, pow_succ]; exact at_mul ih hu

private def Pole (P : Option K) (u : RatFunc K) : Prop := u ≠ 0 ∧ At P u⁻¹ 0

private lemma not_at_of_pole {P : Option K} {u : RatFunc K} {c : K} (h1 : At P u c)
    (h2 : Pole P u) : False := by
  have h3 := at_mul h1 h2.2
  rw [mul_inv_cancel₀ h2.1, mul_zero] at h3
  exact zero_ne_one (at_unique h3 (at_one P))

private lemma pole_of_isPole {u : RatFunc K} {τ : K} (h : IsPole u τ) : Pole (some τ) u := by
  have hn : u.num.eval τ ≠ 0 := fun hn => coprime_eval hn h
  have hn0 : u.num ≠ 0 := by rintro h0; simp [h0] at hn
  refine ⟨fun h0 => hn0 (by simp [h0]), ?_⟩
  have := at_some_of_rep hn (inv_rep u)
  unfold IsPole at h
  rwa [h, zero_div] at this

private lemma pole_of_not_regInf {u : RatFunc K} (h : ¬ RegInf u) : Pole none u := by
  unfold RegInf at h
  push Not at h
  have hn0 : u.num ≠ 0 := by rintro h0; simp [h0] at h
  refine ⟨fun h0 => hn0 (by simp [h0]), ?_⟩
  have := at_none_of_rep hn0 (inv_rep u) h.le
  rwa [coeff_eq_zero_of_natDegree_lt h, zero_div] at this

private lemma at_or_pole (P : Option K) (u : RatFunc K) : (∃ c, At P u c) ∨ Pole P u := by
  cases P with
  | some τ =>
    by_cases h : IsPole u τ
    · exact Or.inr (pole_of_isPole h)
    · exact Or.inl ⟨_, h, rfl⟩
  | none =>
    by_cases h : RegInf u
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr (pole_of_not_regInf h)

private lemma at_aeval {P : Option K} {h : RatFunc K} {w : K} (hh : At P h w) (p : K[X]) :
    At P (aeval h p) (p.eval w) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simpa using at_C P a
  | add p q hp hq =>
    rw [map_add, eval_add]; exact at_add hp hq
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, eval_mul, aeval_X, eval_X]
    exact at_mul ih hh

private def comp (h u : RatFunc K) : RatFunc K := aeval h u.num / aeval h u.denom

private lemma at_ne_zero {P : Option K} {u : RatFunc K} {c : K} (hu : At P u c) (hc : c ≠ 0) :
    u ≠ 0 := by
  rintro rfl
  exact hc (at_unique hu (at_zero P))

private lemma comp_at_fin {P : Option K} {h u : RatFunc K} {w c : K} (hh : At P h w)
    (hu : At (some w) u c) : At P (comp h u) c := by
  obtain ⟨hu1, rfl⟩ := hu
  have := at_mul (at_aeval hh u.num) (at_inv (at_aeval hh u.denom) hu1)
  rwa [← div_eq_mul_inv, ← div_eq_mul_inv] at this

private lemma comp_pole_fin {P : Option K} {h u : RatFunc K} {w : K} (hh : At P h w)
    (hu : IsPole u w) (h0 : comp h u ≠ 0) : Pole P (comp h u) := by
  refine ⟨h0, ?_⟩
  have hn : u.num.eval w ≠ 0 := fun hn => coprime_eval hn hu
  have := at_mul (at_aeval hh u.denom) (at_inv (at_aeval hh u.num) hn)
  unfold IsPole at hu
  rw [hu, zero_mul, ← div_eq_mul_inv] at this
  unfold comp
  rwa [inv_div]

private lemma aeval_reverse {h : RatFunc K} (hh : h ≠ 0) (a : K[X]) :
    aeval h a = aeval h⁻¹ a.reverse * h ^ a.natDegree := by
  let _ := invertibleOfNonzero hh
  have := eval₂_reverse_mul_pow (algebraMap K (RatFunc K)) h a
  simp only [invOf_eq_inv] at this
  rw [aeval_def, aeval_def, this]

private lemma at_aeval_reverse {P : Option K} {h : RatFunc K} (hh : Pole P h) (a : K[X]) :
    At P (aeval h⁻¹ a.reverse) a.leadingCoeff := by
  have := at_aeval hh.2 a.reverse
  rwa [← coeff_zero_eq_eval_zero, coeff_zero_reverse] at this

private lemma alg1 (A B h : RatFunc K) (hh : h ≠ 0) (hB : B ≠ 0) (m j : ℕ) :
    A * h ^ m / (B * h ^ (m + j)) = A * B⁻¹ * h⁻¹ ^ j := by
  rw [inv_pow, pow_add]
  field_simp

private lemma alg2 (A B h : RatFunc K) (hh : h ≠ 0) (hA : A ≠ 0) (n j : ℕ) :
    (A * h ^ (n + j) / (B * h ^ n))⁻¹ = B * A⁻¹ * h⁻¹ ^ j := by
  rw [inv_pow, pow_add, inv_div]
  field_simp

private lemma comp_at_inf {P : Option K} {h u : RatFunc K} {c : K} (hh : Pole P h)
    (hu : At none u c) : At P (comp h u) c := by
  obtain ⟨hu1, rfl⟩ := hu
  unfold RegInf at hu1
  have hA := at_aeval_reverse hh u.num
  have hB := at_aeval_reverse hh u.denom
  have hl : u.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr u.denom_ne_zero
  have hB0 := at_ne_zero hB hl
  have key : comp h u = aeval h⁻¹ u.num.reverse * (aeval h⁻¹ u.denom.reverse)⁻¹ *
      h⁻¹ ^ (u.denom.natDegree - u.num.natDegree) := by
    unfold comp
    rw [aeval_reverse hh.1 u.num, aeval_reverse hh.1 u.denom]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hu1
    rw [hj, Nat.add_sub_cancel_left]
    exact alg1 _ _ _ hh.1 hB0 _ _
  rw [key]
  have := at_mul (at_mul hA (at_inv hB hl)) (at_pow hh.2 (u.denom.natDegree - u.num.natDegree))
  convert this using 1
  unfold valInf
  rcases hu1.eq_or_lt with h1 | h1
  · rw [← h1]; simp [div_eq_mul_inv]
  · rw [coeff_eq_zero_of_natDegree_lt h1, zero_pow (by omega)]; simp

private lemma comp_pole_inf {P : Option K} {h u : RatFunc K} (hh : Pole P h)
    (hu : ¬ RegInf u) (h0 : comp h u ≠ 0) : Pole P (comp h u) := by
  refine ⟨h0, ?_⟩
  unfold RegInf at hu
  push Not at hu
  have hA := at_aeval_reverse hh u.num
  have hB := at_aeval_reverse hh u.denom
  have hn0 : u.num ≠ 0 := by rintro h0; simp [h0] at hu
  have hl : u.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn0
  have hA0 := at_ne_zero hA hl
  have key : (comp h u)⁻¹ = aeval h⁻¹ u.denom.reverse * (aeval h⁻¹ u.num.reverse)⁻¹ *
      h⁻¹ ^ (u.num.natDegree - u.denom.natDegree) := by
    unfold comp
    rw [aeval_reverse hh.1 u.num, aeval_reverse hh.1 u.denom]
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hu.le
    rw [hj, Nat.add_sub_cancel_left]
    exact alg2 _ _ _ hh.1 hA0 _ _
  rw [key]
  have := at_mul (at_mul hB (at_inv hA hl)) (at_pow hh.2 (u.num.natDegree - u.denom.natDegree))
  rwa [zero_pow (by omega), mul_zero] at this

private def AtO (P : Option K) (h : RatFunc K) : Option K → Prop
  | some w => At P h w
  | none => Pole P h

private lemma atO_unique {P Q Q' : Option K} {h : RatFunc K} (h1 : AtO P h Q) (h2 : AtO P h Q') :
    Q = Q' := by
  cases Q with
  | some w =>
    cases Q' with
    | some w' => exact congrArg some (at_unique h1 h2)
    | none => exact (not_at_of_pole h1 h2).elim
  | none =>
    cases Q' with
    | some w' => exact (not_at_of_pole h2 h1).elim
    | none => rfl

private lemma exists_atO (P : Option K) (h : RatFunc K) : ∃ Q, AtO P h Q := by
  rcases at_or_pole P h with ⟨c, hc⟩ | hp
  · exact ⟨some c, hc⟩
  · exact ⟨none, hp⟩

private lemma comp_iff {P Q : Option K} {h u : RatFunc K} (hh : AtO P h Q)
    (h0 : u ≠ 0 → comp h u ≠ 0) (c : K) : At Q u c ↔ At P (comp h u) c := by
  have fwd : ∀ c, At Q u c → At P (comp h u) c := by
    intro c hc
    cases Q with
    | some w => exact comp_at_fin hh hc
    | none => exact comp_at_inf hh hc
  refine ⟨fwd c, fun hc => ?_⟩
  rcases at_or_pole Q u with ⟨c', hc'⟩ | hp
  · rwa [at_unique hc (fwd c' hc')]
  · exfalso
    refine not_at_of_pole hc ?_
    cases Q with
    | some w =>
      refine comp_pole_fin hh ?_ (h0 hp.1)
      by_contra hnp
      exact not_at_of_pole (show At (some w) u (val u w) from ⟨hnp, rfl⟩) hp
    | none =>
      refine comp_pole_inf hh ?_ (h0 hp.1)
      intro hr
      exact not_at_of_pole (show At none u (valInf u) from ⟨hr, rfl⟩) hp

private lemma eq_C_of_num_denom {h : RatFunc K} {c : K} (h1 : h.num = Polynomial.C c)
    (h2 : h.denom = 1) : h = RatFunc.C c := by
  rw [self_rep h, h1, h2]; simp

private lemma exists_pre {h : RatFunc K} (hnc : ∀ c, h ≠ RatFunc.C c) (Q : Option K) :
    ∃ P, AtO P h Q := by
  cases Q with
  | some w =>
    by_cases hr : (h.num - Polynomial.C w * h.denom).degree = 0
    · obtain ⟨c, hc⟩ : ∃ c, h.num - Polynomial.C w * h.denom = Polynomial.C c :=
        ⟨_, eq_C_of_degree_eq_zero hr⟩
      have hnum : h.num = Polynomial.C w * h.denom + Polynomial.C c := by
        rw [← hc]; ring
      have hnd : h.denom.natDegree ≠ 0 := by
        intro hnd
        have hd1 : h.denom = 1 := (h.monic_denom.natDegree_eq_zero).mp hnd
        refine hnc (w + c) (eq_C_of_num_denom ?_ hd1)
        rw [hnum, hd1]; simp
      refine ⟨none, ?_, ?_⟩
      · unfold RegInf
        rw [hnum]
        refine (natDegree_add_le _ _).trans (max_le (natDegree_C_mul_le _ _) ?_)
        simp
      · unfold valInf
        have hl : h.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr h.denom_ne_zero
        rw [hnum, coeff_add, coeff_C_mul, coeff_C_of_ne_zero hnd, add_zero, coeff_natDegree]
        field_simp
    · obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root _ hr
      rw [IsRoot.def, eval_sub, eval_mul, eval_C, sub_eq_zero] at hτ
      have hd : h.denom.eval τ ≠ 0 := by
        intro hd
        rw [hd, mul_zero] at hτ
        exact coprime_eval hτ hd
      refine ⟨some τ, hd, ?_⟩
      unfold val
      rw [hτ]; field_simp
  | none =>
    by_cases hr : h.denom.degree = 0
    · have hd1 : h.denom = 1 :=
        (h.monic_denom.natDegree_eq_zero).mp (natDegree_eq_of_degree_eq_some hr)
      refine ⟨none, pole_of_not_regInf ?_⟩
      intro hreg
      unfold RegInf at hreg
      rw [hd1, natDegree_one, Nat.le_zero] at hreg
      exact hnc _ (eq_C_of_num_denom (eq_C_of_natDegree_eq_zero hreg) hd1)
    · obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_root _ hr
      exact ⟨some τ, pole_of_isPole hτ⟩

private def BadP (k ℓ : ℕ) (f g : RatFunc K) (P : Option K) : Prop :=
  (¬ ∃ c, At P f c) ∨ (¬ ∃ c, At P g c) ∨
    ¬ ((∃ i ∈ Finset.Icc 1 k, At P f (-(i : K))) ↔ (∃ i ∈ Finset.Icc 1 ℓ, At P g (-(i : K))))

private lemma badP_some (k ℓ : ℕ) (f g : RatFunc K) (τ : K) :
    BadP k ℓ f g (some τ) ↔ τ ∈ Bad k ℓ f g := by
  simp only [BadP, At, Bad, Marked, Set.mem_ofPred_eq, exists_and_left, exists_eq', and_true,
    not_not]
  by_cases h1 : IsPole f τ <;> by_cases h2 : IsPole g τ <;> simp [h1, h2]

private lemma badP_none (k ℓ : ℕ) (f g : RatFunc K) :
    BadP k ℓ f g none ↔ ¬ GoodInf k ℓ f g := by
  simp only [BadP, At, GoodInf, MarkedInf, exists_and_left, exists_eq', and_true]
  by_cases h1 : RegInf f <;> by_cases h2 : RegInf g <;> simp [h1, h2]

private lemma algHom_eq_comp (ψ : RatFunc K →ₐ[K] RatFunc K) (u : RatFunc K) :
    ψ u = comp (ψ RatFunc.X) u := by
  have h1 : ∀ p : K[X], ψ (algebraMap K[X] (RatFunc K) p) = aeval (ψ RatFunc.X) p := by
    intro p
    rw [← RatFunc.aeval_X_left_eq_algebraMap, aeval_algHom_apply]
  conv_lhs => rw [self_rep u]
  rw [map_div₀, h1, h1, comp]

theorem exists_curve_gen {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : Normal k ℓ) :
    ∃ C : Curve k ℓ, Gen C.f C.g := by
  obtain ⟨f, g, bad_fin, bad_card, inf, vals⟩ := N
  have hfE : f ∈ IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) :=
    IntermediateField.subset_adjoin K _ (by simp)
  have hgE : g ∈ IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) :=
    IntermediateField.subset_adjoin K _ (by simp)
  have hE : IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) ≠ ⊥ := by
    intro hE
    rw [hE] at hfE hgE
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hfE
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp hgE
    refine vals (Set.Subsingleton.finite ?_)
    rintro q ⟨-, -, τ, -, h1, h2, h3, h4⟩ q' ⟨-, -, τ', -, h1', h2', h3', h4'⟩
    have e1 := at_unique (show At (some τ) _ _ from ⟨h1, h3⟩) (at_C (some τ) a)
    have e2 := at_unique (show At (some τ) _ _ from ⟨h2, h4⟩) (at_C (some τ) b)
    have e1' := at_unique (show At (some τ') _ _ from ⟨h1', h3'⟩) (at_C (some τ') a)
    have e2' := at_unique (show At (some τ') _ _ from ⟨h2', h4'⟩) (at_C (some τ') b)
    exact Prod.ext (Nat.cast_injective (R := K) (e1.trans e1'.symm))
      (Nat.cast_injective (R := K) (e2.trans e2'.symm))
  set E := IntermediateField.adjoin K ({f, g} : Set (RatFunc K)) with hEdef
  let e := RatFunc.Luroth.algEquiv hE
  let ψ : RatFunc K →ₐ[K] RatFunc K := E.val.comp (e : RatFunc K →ₐ[K] E)
  set h := ψ RatFunc.X with hh
  have hgen : h = RatFunc.Luroth.generator E := by
    simp [hh, ψ, e]
  have hnc : ∀ c, h ≠ RatFunc.C c := fun c hc =>
    RatFunc.Luroth.generator_ne_C hE ⟨c, hgen ▸ hc⟩
  have hψ : ∀ u, ψ u = comp h u := algHom_eq_comp ψ
  have h0 : ∀ u, u ≠ 0 → comp h u ≠ 0 := fun u hu => by
    rw [← hψ]; exact (map_ne_zero ψ).mpr hu
  let f' : RatFunc K := e.symm ⟨f, hfE⟩
  let g' : RatFunc K := e.symm ⟨g, hgE⟩
  have hf' : comp h f' = f := by rw [← hψ]; simp [ψ, f']
  have hg' : comp h g' = g := by rw [← hψ]; simp [ψ, g']
  have hF : ∀ {P Q}, AtO P h Q → ∀ c, At Q f' c ↔ At P f c := fun hPQ c => by
    rw [← hf']; exact comp_iff hPQ (h0 f') c
  have hG : ∀ {P Q}, AtO P h Q → ∀ c, At Q g' c ↔ At P g c := fun hPQ c => by
    rw [← hg']; exact comp_iff hPQ (h0 g') c
  have hbad : ∀ {P Q}, AtO P h Q → (BadP k ℓ f' g' Q ↔ BadP k ℓ f g P) := fun hPQ => by
    simp only [BadP, hF hPQ, hG hPQ]

  have hGen : Gen f' g' := by
    unfold Gen
    apply IntermediateField.map_injective ψ
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map]
    have himg : ψ '' ({f', g'} : Set (RatFunc K)) = {f, g} := by
      rw [Set.image_pair, hψ, hψ, hf', hg']
    rw [himg]
    have : ψ.fieldRange = E := by
      ext x
      rw [AlgHom.mem_fieldRange]
      constructor
      · rintro ⟨y, rfl⟩
        exact (e y).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp [ψ]⟩
    rw [this]

  have hvals : (Values k ℓ f' g' Set.univ).Infinite := by
    intro hfin
    refine vals ((hfin.union (Set.Subsingleton.finite (s := {q : ℕ × ℕ |
      (q.1 : K) = valInf f' ∧ (q.2 : K) = valInf g'}) ?_)).subset ?_)
    · rintro q ⟨h1, h2⟩ q' ⟨h1', h2'⟩
      exact Prod.ext (Nat.cast_injective (R := K) (h1.trans h1'.symm))
        (Nat.cast_injective (R := K) (h2.trans h2'.symm))
    · rintro q ⟨hq1, hq2, τ, -, h1, h2, h3, h4⟩
      obtain ⟨Q, hQ⟩ := exists_atO (some τ) h
      have a1 := (hF hQ _).mpr (show At (some τ) f _ from ⟨h1, h3⟩)
      have a2 := (hG hQ _).mpr (show At (some τ) g _ from ⟨h2, h4⟩)
      cases Q with
      | some w => exact Or.inl ⟨hq1, hq2, w, trivial, a1.1, a2.1, a1.2, a2.2⟩
      | none => exact Or.inr ⟨a1.2.symm, a2.2.symm⟩

  choose pre hpre using exists_pre hnc
  have hinj : Function.Injective pre := fun Q Q' hQQ =>
    atO_unique (hpre Q) (hQQ ▸ hpre Q')
  have hmaps : ∀ Q ∈ {Q | BadP k ℓ f' g' Q}, pre Q ∈ some '' Bad k ℓ f g := by
    intro Q hQ
    have hb := (hbad (hpre Q)).mp hQ
    cases hP : pre Q with
    | none => rw [hP] at hb; exact ((badP_none k ℓ f g).mp hb inf).elim
    | some τ => rw [hP] at hb; exact ⟨τ, (badP_some k ℓ f g τ).mp hb, rfl⟩
  have himgfin : (some '' Bad k ℓ f g).Finite := bad_fin.image _
  have hSfin : {Q | BadP k ℓ f' g' Q}.Finite :=
    Set.Finite.of_injOn hmaps hinj.injOn himgfin
  have hScard : {Q | BadP k ℓ f' g' Q}.ncard ≤ 2 := by
    refine (Set.ncard_le_ncard_of_injOn pre hmaps hinj.injOn himgfin).trans ?_
    rw [Set.ncard_image_of_injective _ (Option.some_injective K)]
    exact bad_card
  have hsub : some '' Bad k ℓ f' g' ⊆ {Q | BadP k ℓ f' g' Q} := by
    rintro _ ⟨τ, hτ, rfl⟩
    exact (badP_some k ℓ f' g' τ).mpr hτ
  have hbf : (Bad k ℓ f' g').Finite :=
    (hSfin.subset hsub).of_finite_image (Option.some_injective K).injOn
  have hcount : badCount k ℓ f' g' ≤ 2 := by
    refine le_trans ?_ hScard
    unfold badCount
    rw [← Set.ncard_image_of_injective _ (Option.some_injective K)]
    split_ifs with hgi
    · exact Set.ncard_le_ncard hsub hSfin
    · have hnone : none ∈ {Q | BadP k ℓ f' g' Q} := (badP_none k ℓ f' g').mpr hgi
      have hnot : (none : Option K) ∉ some '' Bad k ℓ f' g' := by simp
      rw [← Set.ncard_insert_of_notMem hnot (hbf.image _)]
      exact Set.ncard_le_ncard (Set.insert_subset hnone hsub) hSfin
  exact ⟨⟨f', g', hbf, hcount, hvals⟩, hGen⟩

end

end JSP773.Glue
end

/- JSP773.Glue.Step3 -/
section
namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

namespace Step3

noncomputable section

private lemma val_eq_eval (h : RatFunc K) (τ : K) : val h τ = RatFunc.eval (RingHom.id K) τ h := rfl

def Reg (τ : K) : Subalgebra K (RatFunc K) := {
  carrier := {h | h.denom.eval τ ≠ 0}, add_mem' := by
    intro a b ha hb hab
    have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) hab
    rw [Polynomial.eval_mul] at this
    rcases mul_eq_zero.mp this with h | h
    · exact ha h
    · exact hb h
  mul_mem' := by
    intro a b ha hb hab
    have := Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) hab
    rw [Polynomial.eval_mul] at this
    rcases mul_eq_zero.mp this with h | h
    · exact ha h
    · exact hb h
  algebraMap_mem' := by
    intro c
    change (RatFunc.denom (algebraMap K (RatFunc K) c)).eval τ ≠ 0
    rw [RatFunc.algebraMap_eq_C, RatFunc.denom_C]
    simp }

lemma mem_Reg {τ : K} {h : RatFunc K} : h ∈ Reg τ ↔ h.denom.eval τ ≠ 0 := Iff.rfl

lemma val_add {τ : K} {a b : RatFunc K} (ha : a ∈ Reg τ) (hb : b ∈ Reg τ) :
    val (a + b) τ = val a τ + val b τ := by
  simp only [val_eq_eval]
  exact RatFunc.eval_add _ _ ha hb

lemma val_mul {τ : K} {a b : RatFunc K} (ha : a ∈ Reg τ) (hb : b ∈ Reg τ) :
    val (a * b) τ = val a τ * val b τ := by
  simp only [val_eq_eval]
  exact RatFunc.eval_mul _ _ ha hb

lemma val_C (τ c : K) : val (RatFunc.C c) τ = c := by
  simp [val_eq_eval]

def evalAt (τ : K) : Reg τ →ₐ[K] K where
  toFun h := val h.1 τ
  map_one' := by simp [val_eq_eval]
  map_mul' a b := val_mul a.2 b.2
  map_zero' := by simp [val_eq_eval]
  map_add' a b := val_add a.2 b.2
  commutes' c := by
    change val (algebraMap K (RatFunc K) c) τ = c
    rw [RatFunc.algebraMap_eq_C, val_C]

lemma evalAt_mk {τ : K} {h : RatFunc K} (hh : h ∈ Reg τ) : evalAt τ ⟨h, hh⟩ = val h τ := rfl

lemma reg_poly (τ : K) (p : K[X]) :
    algebraMap K[X] (RatFunc K) p ∈ Reg τ ∧ val (algebraMap K[X] (RatFunc K) p) τ = p.eval τ := by
  constructor
  · rw [mem_Reg, RatFunc.denom_algebraMap]; simp
  · simp [val]

lemma reg_X (τ : K) : (RatFunc.X : RatFunc K) ∈ Reg τ ∧ val (RatFunc.X : RatFunc K) τ = τ := by
  have := reg_poly τ (Polynomial.X)
  rwa [RatFunc.algebraMap_X, Polynomial.eval_X] at this

lemma reg_inv {τ : K} {b : RatFunc K} (hb : b ∈ Reg τ) (hv : val b τ ≠ 0) :
    b⁻¹ ∈ Reg τ ∧ val b⁻¹ τ = (val b τ)⁻¹ := by
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hv
    simp [val]
  have hnum : b.num.eval τ ≠ 0 := by
    intro h
    apply hv
    simp [val, h]
  have hreg : b⁻¹ ∈ Reg τ := by
    intro h
    exact hnum (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_inv_dvd b) h)
  refine ⟨hreg, ?_⟩
  have h1 : val (b⁻¹ * b) τ = val b⁻¹ τ * val b τ := val_mul hreg hb
  rw [inv_mul_cancel₀ hb0] at h1
  have h2 : val (1 : RatFunc K) τ = 1 := by simp [val]
  rw [h2] at h1
  exact eq_inv_of_mul_eq_one_left h1.symm

lemma reg_div {τ : K} {a b : RatFunc K} (ha : a ∈ Reg τ) (hb : b ∈ Reg τ) (hv : val b τ ≠ 0) :
    a / b ∈ Reg τ ∧ val (a / b) τ = val a τ / val b τ := by
  obtain ⟨h1, h2⟩ := reg_inv hb hv
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨(Reg τ).mul_mem ha h1, by rw [val_mul ha h1, h2]⟩

lemma reg_aeval {τ : K} {ν : RatFunc K} (hν : ν ∈ Reg τ) (p : K[X]) :
    aeval ν p ∈ Reg τ ∧ val (aeval ν p) τ = p.eval (val ν τ) := by
  have h1 : aeval ν p = ((aeval (⟨ν, hν⟩ : Reg τ) p : Reg τ) : RatFunc K) :=
    Polynomial.aeval_algHom_apply (Reg τ).val (⟨ν, hν⟩ : Reg τ) p
  have h2 := Polynomial.aeval_algHom_apply (evalAt τ) (⟨ν, hν⟩ : Reg τ) p
  rw [h1]
  refine ⟨Subtype.property _, ?_⟩
  change evalAt τ _ = _
  rw [← h2, evalAt_mk, Polynomial.coe_aeval_eq_eval]

lemma reg_mvaeval {τ : K} {v : Fin 2 → RatFunc K} (hv : ∀ i, v i ∈ Reg τ)
    (A : MvPolynomial (Fin 2) K) :
    MvPolynomial.aeval v A ∈ Reg τ ∧
      val (MvPolynomial.aeval v A) τ = MvPolynomial.eval (fun i => val (v i) τ) A := by
  set w : Fin 2 → Reg τ := fun i => ⟨v i, hv i⟩
  have key : ∀ {B : Type} [CommSemiring B] [Algebra K B] (φ : Reg τ →ₐ[K] B),
      φ (MvPolynomial.aeval w A) = MvPolynomial.aeval (fun i => φ (w i)) A := by
    intro B _ _ φ
    rw [← MvPolynomial.comp_aeval]
    rfl
  have h1 : MvPolynomial.aeval v A = ((MvPolynomial.aeval w A : Reg τ) : RatFunc K) :=
    (key (Reg τ).val).symm
  have h2 := key (evalAt τ)
  rw [h1]
  refine ⟨Subtype.property _, ?_⟩
  change evalAt τ _ = _
  rw [h2, MvPolynomial.aeval_eq_eval]
  rfl

lemma eq_of_val_eq {h₁ h₂ : RatFunc K} {S : Set K} (hS : S.Infinite)
    (h : ∀ τ ∈ S, h₁ ∈ Reg τ ∧ h₂ ∈ Reg τ ∧ val h₁ τ = val h₂ τ) : h₁ = h₂ := by
  have hD : h₁.num * h₂.denom - h₂.num * h₁.denom = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine hS.mono ?_
    intro τ hτ
    obtain ⟨a, b, c⟩ := h τ hτ
    rw [mem_Reg] at a b
    simp only [val] at c
    rw [div_eq_div_iff a b] at c
    simp only [Set.mem_ofPred_eq, IsRoot.def, eval_sub, eval_mul]
    linear_combination c
  rw [← RatFunc.num_div_denom h₁, ← RatFunc.num_div_denom h₂,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
      (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)), ← map_mul, ← map_mul]
  congr 1
  linear_combination hD

lemma repr_at {h : RatFunc K} {P Q : K[X]} (hQ : Q ≠ 0)
    (hh : h = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) {τ : K}
    (hτ : ¬ (P.eval τ = 0 ∧ Q.eval τ = 0)) :
    (IsPole h τ ↔ Q.eval τ = 0) ∧ val h τ = P.eval τ / Q.eval τ := by
  have key : h.num * Q = P * h.denom := by
    apply RatFunc.algebraMap_injective
    have := RatFunc.num_div_denom h
    nth_rewrite 3 [hh] at this
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
      (RatFunc.algebraMap_ne_zero hQ), ← map_mul, ← map_mul] at this
    exact this
  have keyτ : h.num.eval τ * Q.eval τ = P.eval τ * h.denom.eval τ := by
    rw [← Polynomial.eval_mul, key, Polynomial.eval_mul]
  have hcop : ¬ (h.num.eval τ = 0 ∧ h.denom.eval τ = 0) := by
    rintro ⟨h1, h2⟩
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom h
    have := congrArg (Polynomial.eval τ) huv
    simp [h1, h2] at this
  have hiff : IsPole h τ ↔ Q.eval τ = 0 := by
    unfold IsPole
    constructor
    · intro hd
      rw [hd, mul_zero] at keyτ
      rcases mul_eq_zero.mp keyτ with h1 | h1
      · exact absurd ⟨h1, hd⟩ hcop
      · exact h1
    · intro hq
      rw [hq, mul_zero] at keyτ
      rcases mul_eq_zero.mp keyτ.symm with h1 | h1
      · exact absurd ⟨h1, hq⟩ hτ
      · exact h1
  refine ⟨hiff, ?_⟩
  by_cases hq : Q.eval τ = 0
  · have hd : h.denom.eval τ = 0 := hiff.mpr hq
    simp [val, hq, hd]
  · have hd : h.denom.eval τ ≠ 0 := fun hd => hq (hiff.mp hd)
    unfold val
    rw [div_eq_div_iff hd hq]
    exact keyτ

def Mb (a b d τ : K) : K := (a * τ + b) / (τ + d)

def hom (a b d : K) (n : ℕ) (p : K[X]) : K[X] :=
  ∑ i ∈ Finset.range (n + 1), C (p.coeff i) * (C a * X + C b) ^ i * (X + C d) ^ (n - i)

lemma hom_eval_ne (a b d : K) {n : ℕ} {p : K[X]} (hn : p.natDegree ≤ n) {τ : K}
    (hτ : τ + d ≠ 0) : (hom a b d n p).eval τ = (τ + d) ^ n * p.eval (Mb a b d τ) := by
  simp only [hom, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : (τ + d) ^ n = (τ + d) ^ i * (τ + d) ^ (n - i) := by
    rw [← pow_add]; congr 1; omega
  rw [h1, Mb, div_pow]
  field_simp

lemma hom_eval_eq (a b d : K) (n : ℕ) (p : K[X]) {τ : K} (hτ : τ + d = 0) :
    (hom a b d n p).eval τ = p.coeff n * (a * τ + b) ^ n := by
  simp only [hom, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_add, eval_X]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hin
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : n - i ≠ 0 := by omega
    rw [hτ, zero_pow this, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma hom_term_deg (a b d : K) (c : K) {n i : ℕ} (_hi : i ≤ n) :
    (C c * (C a * X + C b) ^ i).natDegree ≤ i ∧ ((X + C d : K[X]) ^ (n - i)).natDegree ≤ n - i := by
  constructor
  · refine (natDegree_C_mul_le _ _).trans ?_
    refine (natDegree_pow_le).trans ?_
    have : (C a * X + C b : K[X]).natDegree ≤ 1 := natDegree_linear_le
    calc i * (C a * X + C b : K[X]).natDegree ≤ i * 1 := Nat.mul_le_mul_left _ this
      _ = i := mul_one i
  · refine (natDegree_pow_le).trans ?_
    have : (X + C d : K[X]).natDegree ≤ 1 := (natDegree_X_add_C d).le
    calc (n - i) * (X + C d : K[X]).natDegree ≤ (n - i) * 1 := Nat.mul_le_mul_left _ this
      _ = n - i := mul_one _

lemma hom_natDegree_le (a b d : K) (n : ℕ) (p : K[X]) : (hom a b d n p).natDegree ≤ n := by
  unfold hom
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨h1, h2⟩ := hom_term_deg a b d (p.coeff i) hi'
  refine (natDegree_mul_le).trans ?_
  omega

lemma hom_coeff (a b d : K) {n : ℕ} {p : K[X]} (hn : p.natDegree ≤ n) :
    (hom a b d n p).coeff n = p.eval a := by
  unfold hom
  rw [finsetSum_coeff, eval_eq_sum_range' (Nat.lt_succ_of_le hn)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  obtain ⟨h1, h2⟩ := hom_term_deg a b d (p.coeff i) hi'
  have hn' : n = i + (n - i) := by omega
  have hmul := coeff_mul_add_eq_of_natDegree_le h1 h2
  rw [← hn'] at hmul
  rw [hmul, coeff_C_mul]
  have e1 : ((C a * X + C b : K[X]) ^ i).coeff i = a ^ i := by
    have := coeff_pow_of_natDegree_le (p := (C a * X + C b : K[X])) (n := 1) (m := i)
      natDegree_linear_le
    rw [mul_one] at this
    rw [this]; simp
  have e2 : ((X + C d : K[X]) ^ (n - i)).coeff (n - i) = 1 := by
    have := coeff_pow_of_natDegree_le (p := (X + C d : K[X])) (n := 1) (m := n - i)
      ((natDegree_X_add_C d).le)
    rw [mul_one] at this
    rw [this]; simp
  rw [e1, e2, mul_one]

lemma repr_inf {h : RatFunc K} {P Q : K[X]} {n : ℕ} (hQ : Q ≠ 0)
    (hh : h = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q)
    (hP : P.natDegree ≤ n) (hQn : Q.natDegree ≤ n) (hPQ : ¬ (P.coeff n = 0 ∧ Q.coeff n = 0)) :
    (RegInf h ↔ Q.coeff n ≠ 0) ∧ (Q.coeff n ≠ 0 → valInf h = P.coeff n / Q.coeff n) := by
  have key : h.num * Q = P * h.denom := by
    apply RatFunc.algebraMap_injective
    have := RatFunc.num_div_denom h
    nth_rewrite 3 [hh] at this
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
      (RatFunc.algebraMap_ne_zero hQ), ← map_mul, ← map_mul] at this
    exact this
  have hmon := RatFunc.monic_denom h
  have hc : h.num.natDegree ≤ h.denom.natDegree →
      h.num.coeff h.denom.natDegree * Q.coeff n = P.coeff n := by
    intro hr
    have h1 := coeff_mul_add_eq_of_natDegree_le hr hQn
    have h2 := coeff_mul_add_eq_of_natDegree_le hP (le_refl h.denom.natDegree)
    rw [key, add_comm, h2] at h1
    rw [← h1, coeff_natDegree, hmon.leadingCoeff, mul_one]
  have hreg : RegInf h ↔ Q.coeff n ≠ 0 := by
    unfold RegInf
    constructor
    · intro hr hq
      have := hc hr
      rw [hq, mul_zero] at this
      exact hPQ ⟨this.symm, hq⟩
    · intro hq
      by_cases h0 : h.num = 0
      · rw [h0]; simp
      have hQd : Q.natDegree = n := le_antisymm hQn (le_natDegree_of_ne_zero hq)
      have e1 : (h.num * Q).natDegree = h.num.natDegree + n := by
        rw [natDegree_mul h0 hQ, hQd]
      have e2 : (P * h.denom).natDegree ≤ n + h.denom.natDegree :=
        (natDegree_mul_le).trans (by omega)
      rw [key] at e1
      omega
  refine ⟨hreg, fun hq => ?_⟩
  have := hc (hreg.mpr hq)
  unfold valInf
  rw [hmon.leadingCoeff, div_one, eq_div_iff hq, this]

def mob (a b d : K) (h : RatFunc K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (hom a b d (max h.num.natDegree h.denom.natDegree) h.num) /
    algebraMap K[X] (RatFunc K) (hom a b d (max h.num.natDegree h.denom.natDegree) h.denom)

lemma Mb_sub (a b d : K) {τ : K} (hτ : τ + d ≠ 0) : Mb a b d τ - a = (b - a * d) / (τ + d) := by
  unfold Mb; field_simp; ring

lemma Mb_ne {a b d : K} (hD : b - a * d ≠ 0) {τ : K} (hτ : τ + d ≠ 0) : Mb a b d τ ≠ a := by
  intro h
  have := Mb_sub a b d hτ
  rw [h, sub_self] at this
  exact (div_ne_zero hD hτ) this.symm

lemma Mb_inj {a b d : K} (hD : b - a * d ≠ 0) {τ τ' : K} (hτ : τ + d ≠ 0) (hτ' : τ' + d ≠ 0)
    (h : Mb a b d τ = Mb a b d τ') : τ = τ' := by
  unfold Mb at h
  rw [div_eq_div_iff hτ hτ'] at h
  have : (b - a * d) * (τ - τ') = 0 := by linear_combination -h
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hD
  · exact sub_eq_zero.mp h1

lemma Mb_surj {a b d : K} (hD : b - a * d ≠ 0) {w : K} (hw : w ≠ a) :
    ∃ τ, τ + d ≠ 0 ∧ Mb a b d τ = w := by
  have hw' : w - a ≠ 0 := sub_ne_zero.mpr hw
  have e : (b - d * w) / (w - a) + d = (b - a * d) / (w - a) := by field_simp; ring
  refine ⟨(b - d * w) / (w - a), ?_, ?_⟩
  · rw [e]; exact div_ne_zero hD hw'
  · unfold Mb
    rw [e]
    field_simp
    ring

lemma coprime_eval (h : RatFunc K) (τ : K) : ¬ (h.num.eval τ = 0 ∧ h.denom.eval τ = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom h
  have := congrArg (Polynomial.eval τ) huv
  simp [h1, h2] at this

lemma hom_denom_ne_zero {a b d : K} (hD : b - a * d ≠ 0) (h : RatFunc K) :
    hom a b d (max h.num.natDegree h.denom.natDegree) h.denom ≠ 0 := by
  intro h0
  have hfin : ({w | h.denom.eval w = 0} ∪ {a} : Set K).Finite := by
    refine Set.Finite.union ?_ (Set.finite_singleton a)
    exact Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero h)
  obtain ⟨w, hw⟩ := (hfin.infinite_compl).nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    not_or] at hw
  obtain ⟨τ, hτ, rfl⟩ := Mb_surj hD hw.2
  have := hom_eval_ne a b d (le_max_right h.num.natDegree h.denom.natDegree) hτ
  rw [h0, eval_zero] at this
  rcases mul_eq_zero.mp this.symm with h1 | h1
  · exact pow_ne_zero _ hτ h1
  · exact hw.1 h1

lemma mob_pv {a b d : K} (hD : b - a * d ≠ 0) (h : RatFunc K) {τ : K} (hτ : τ + d ≠ 0) :
    (IsPole (mob a b d h) τ ↔ IsPole h (Mb a b d τ)) ∧
      val (mob a b d h) τ = val h (Mb a b d τ) := by
  have hpow : (τ + d) ^ (max h.num.natDegree h.denom.natDegree) ≠ 0 := pow_ne_zero _ hτ
  have eP := hom_eval_ne a b d (le_max_left h.num.natDegree h.denom.natDegree) hτ
  have eQ := hom_eval_ne a b d (le_max_right h.num.natDegree h.denom.natDegree) hτ
  have hnb : ¬ ((hom a b d (max h.num.natDegree h.denom.natDegree) h.num).eval τ = 0 ∧
      (hom a b d (max h.num.natDegree h.denom.natDegree) h.denom).eval τ = 0) := by
    rw [eP, eQ]
    rintro ⟨h1, h2⟩
    exact coprime_eval h _ ⟨(mul_eq_zero.mp h1).resolve_left hpow,
      (mul_eq_zero.mp h2).resolve_left hpow⟩
  obtain ⟨r1, r2⟩ := repr_at (hom_denom_ne_zero hD h) (rfl : mob a b d h = _) hnb
  constructor
  · rw [r1, eQ]
    unfold IsPole
    constructor
    · intro h2; exact (mul_eq_zero.mp h2).resolve_left hpow
    · intro h2; rw [h2, mul_zero]
  · rw [r2, eP, eQ, mul_div_mul_left _ _ hpow]
    rfl

lemma coeff_max_not_both (h : RatFunc K) :
    ¬ (h.num.coeff (max h.num.natDegree h.denom.natDegree) = 0 ∧
      h.denom.coeff (max h.num.natDegree h.denom.natDegree) = 0) := by
  rintro ⟨h1, h2⟩
  rcases le_total h.num.natDegree h.denom.natDegree with hle | hle
  · rw [max_eq_right hle, coeff_natDegree] at h2
    exact (RatFunc.monic_denom h).leadingCoeff ▸ one_ne_zero <| h2
  · rw [max_eq_left hle, coeff_natDegree, leadingCoeff_eq_zero] at h1
    rw [h1, natDegree_zero, max_eq_right (Nat.zero_le _), coeff_natDegree] at h2
    exact (RatFunc.monic_denom h).leadingCoeff ▸ one_ne_zero <| h2

lemma mob_at_d {a b d : K} (hD : b - a * d ≠ 0) (h : RatFunc K) :
    (IsPole (mob a b d h) (-d) ↔ ¬ RegInf h) ∧
      (RegInf h → val (mob a b d h) (-d) = valInf h) := by
  have hτ : -d + d = 0 := by ring
  have hlin : a * -d + b = b - a * d := by ring
  have hpow : (b - a * d) ^ (max h.num.natDegree h.denom.natDegree) ≠ 0 := pow_ne_zero _ hD
  have eP := hom_eval_eq a b d (max h.num.natDegree h.denom.natDegree) h.num hτ
  have eQ := hom_eval_eq a b d (max h.num.natDegree h.denom.natDegree) h.denom hτ
  rw [hlin] at eP eQ
  have hnb : ¬ ((hom a b d (max h.num.natDegree h.denom.natDegree) h.num).eval (-d) = 0 ∧
      (hom a b d (max h.num.natDegree h.denom.natDegree) h.denom).eval (-d) = 0) := by
    rw [eP, eQ]
    rintro ⟨h1, h2⟩
    exact coeff_max_not_both h ⟨(mul_eq_zero.mp h1).resolve_right hpow,
      (mul_eq_zero.mp h2).resolve_right hpow⟩
  obtain ⟨r1, r2⟩ := repr_at (hom_denom_ne_zero hD h) (rfl : mob a b d h = _) hnb
  have hmon := RatFunc.monic_denom h
  constructor
  · rw [r1, eQ]
    unfold RegInf
    constructor
    · intro h2 hr
      rw [max_eq_right hr] at h2 hpow
      rw [coeff_natDegree, hmon.leadingCoeff, one_mul] at h2
      exact hpow h2
    · intro hr
      rw [not_le] at hr
      rw [max_eq_left hr.le, coeff_eq_zero_of_natDegree_lt hr, zero_mul]
  · intro hr
    unfold RegInf at hr
    rw [r2, eP, eQ, mul_div_mul_right _ _ hpow, max_eq_right hr]
    rfl

lemma mob_inf {a b d : K} (hD : b - a * d ≠ 0) (h : RatFunc K) :
    (RegInf (mob a b d h) ↔ ¬ IsPole h a) ∧
      (¬ IsPole h a → valInf (mob a b d h) = val h a) := by
  have cP := hom_coeff a b d (le_max_left h.num.natDegree h.denom.natDegree)
  have cQ := hom_coeff a b d (le_max_right h.num.natDegree h.denom.natDegree)
  have hnb : ¬ ((hom a b d (max h.num.natDegree h.denom.natDegree) h.num).coeff
        (max h.num.natDegree h.denom.natDegree) = 0 ∧
      (hom a b d (max h.num.natDegree h.denom.natDegree) h.denom).coeff
        (max h.num.natDegree h.denom.natDegree) = 0) := by
    rw [cP, cQ]; exact coprime_eval h a
  obtain ⟨r1, r2⟩ := repr_inf (hom_denom_ne_zero hD h) (rfl : mob a b d h = _)
    (hom_natDegree_le _ _ _ _ _) (hom_natDegree_le _ _ _ _ _) hnb
  rw [cQ] at r1 r2
  rw [cP] at r2
  exact ⟨r1, r2⟩

lemma marked_mob {a b d : K} (hD : b - a * d ≠ 0) (k : ℕ) (h : RatFunc K) {τ : K}
    (hτ : τ + d ≠ 0) : Marked k (mob a b d h) τ ↔ Marked k h (Mb a b d τ) := by
  obtain ⟨h1, h2⟩ := mob_pv hD h hτ
  unfold Marked
  rw [h1, h2]

lemma marked_mob_d {a b d : K} (hD : b - a * d ≠ 0) (k : ℕ) (h : RatFunc K) (hr : RegInf h) :
    Marked k (mob a b d h) (-d) ↔ MarkedInf k h := by
  obtain ⟨h1, h2⟩ := mob_at_d hD h
  unfold Marked MarkedInf
  rw [h1, h2 hr]
  simp [hr]

lemma markedInf_mob {a b d : K} (hD : b - a * d ≠ 0) (k : ℕ) (h : RatFunc K)
    (hp : ¬ IsPole h a) : MarkedInf k (mob a b d h) ↔ Marked k h a := by
  obtain ⟨h1, h2⟩ := mob_inf hD h
  unfold Marked MarkedInf
  rw [h2 hp]
  simp [hp]

lemma bad_mob {k ℓ : ℕ} {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K)
    (hinf : GoodInf k ℓ f g) {τ : K} (hτ : τ ∈ Bad k ℓ (mob a b d f) (mob a b d g)) :
    τ + d ≠ 0 ∧ Mb a b d τ ∈ Bad k ℓ f g \ {a} := by
  obtain ⟨rf, rg, hm⟩ := hinf
  have hτd : τ + d ≠ 0 := by
    intro h0
    have : τ = -d := by linear_combination h0
    subst this
    rcases hτ with h | h | h
    · exact ((mob_at_d hD f).1.mp h) rf
    · exact ((mob_at_d hD g).1.mp h) rg
    · apply h
      rw [marked_mob_d hD k f rf, marked_mob_d hD ℓ g rg]
      exact hm
  refine ⟨hτd, ?_, fun h => Mb_ne hD hτd h⟩
  rcases hτ with h | h | h
  · exact Or.inl ((mob_pv hD f hτd).1.mp h)
  · exact Or.inr (Or.inl ((mob_pv hD g hτd).1.mp h))
  · refine Or.inr (Or.inr ?_)
    rwa [marked_mob hD k f hτd, marked_mob hD ℓ g hτd] at h

lemma goodInf_mob {k ℓ : ℕ} {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K)
    (ha : a ∉ Bad k ℓ f g) : GoodInf k ℓ (mob a b d f) (mob a b d g) := by
  have h1 : ¬ IsPole f a := fun h => ha (Or.inl h)
  have h2 : ¬ IsPole g a := fun h => ha (Or.inr (Or.inl h))
  have h3 : Marked k f a ↔ Marked ℓ g a := by
    by_contra h
    exact ha (Or.inr (Or.inr h))
  refine ⟨(mob_inf hD f).1.mpr h1, (mob_inf hD g).1.mpr h2, ?_⟩
  rw [markedInf_mob hD k f h1, markedInf_mob hD ℓ g h2]
  exact h3

lemma mob_bad {k ℓ : ℕ} {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K)
    (hbf : (Bad k ℓ f g).Finite) (hbc : (Bad k ℓ f g).ncard ≤ 2) (hinf : GoodInf k ℓ f g) :
    (Bad k ℓ (mob a b d f) (mob a b d g)).Finite ∧
      badCount k ℓ (mob a b d f) (mob a b d g) ≤ 2 := by
  have hmaps : ∀ τ ∈ Bad k ℓ (mob a b d f) (mob a b d g), Mb a b d τ ∈ Bad k ℓ f g \ {a} :=
    fun τ hτ => (bad_mob hD f g hinf hτ).2
  have hinj : Set.InjOn (Mb a b d) (Bad k ℓ (mob a b d f) (mob a b d g)) := by
    intro τ hτ τ' hτ' h
    exact Mb_inj hD (bad_mob hD f g hinf hτ).1 (bad_mob hD f g hinf hτ').1 h
  have hfin' : (Bad k ℓ f g \ {a}).Finite := hbf.subset Set.sdiff_subset
  have hcard := Set.ncard_le_ncard_of_injOn (Mb a b d) hmaps hinj hfin'
  refine ⟨Set.Finite.of_injOn hmaps hinj hfin', ?_⟩
  unfold badCount
  split_ifs with hg
  · have := Set.ncard_le_ncard (Set.sdiff_subset : Bad k ℓ f g \ {a} ⊆ Bad k ℓ f g) hbf
    omega
  · have ha : a ∈ Bad k ℓ f g := by
      by_contra ha
      exact hg (goodInf_mob hD f g ha)
    have := Set.ncard_sdiff_singleton_add_one ha hbf
    omega

lemma values_singleton_finite (k ℓ : ℕ) (f g : RatFunc K) (τ : K) :
    (Values k ℓ f g {τ}).Finite := by
  apply Set.Subsingleton.finite
  rintro q ⟨-, -, τ1, hτ1, -, -, h1, h2⟩ q' ⟨-, -, τ2, hτ2, -, -, h1', h2'⟩
  rw [Set.mem_singleton_iff] at hτ1 hτ2
  subst hτ1 hτ2
  apply Prod.ext
  · exact Nat.cast_injective (R := K) (h1.symm.trans h1')
  · exact Nat.cast_injective (R := K) (h2.symm.trans h2')

lemma values_finite (k ℓ : ℕ) (f g : RatFunc K) {S : Set K} (hS : S.Finite) :
    (Values k ℓ f g S).Finite := by
  refine (hS.biUnion (fun τ _ => values_singleton_finite k ℓ f g τ)).subset ?_
  rintro q ⟨c1, c2, τ, hτ, c3⟩
  simp only [Set.mem_iUnion]
  exact ⟨τ, hτ, c1, c2, τ, rfl, c3⟩

set_option maxHeartbeats 1000000 in
lemma mob_values {k ℓ : ℕ} {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K)
    (hv : (Values k ℓ f g Set.univ).Infinite) :
    (Values k ℓ (mob a b d f) (mob a b d g) Set.univ).Infinite := by
  intro hfin
  apply hv
  refine (hfin.union (values_singleton_finite k ℓ f g a)).subset ?_
  rintro q ⟨c1, c2, τ, -, c3, c4, c5, c6⟩
  by_cases hτ : τ = a
  · right
    exact ⟨c1, c2, τ, hτ, c3, c4, c5, c6⟩
  · left
    obtain ⟨τ', hτ', rfl⟩ := Mb_surj hD hτ
    refine ⟨c1, c2, τ', Set.mem_univ _, ?_, ?_, ?_, ?_⟩
    · exact fun e => c3 ((mob_pv hD f hτ').1.mp e)
    · exact fun e => c4 ((mob_pv hD g hτ').1.mp e)
    · exact (mob_pv hD f hτ').2.trans c5
    · exact (mob_pv hD g hτ').2.trans c6

def vv (f g : RatFunc K) (τ : K) : Fin 2 → K := fun i => val (![f, g] i) τ

def Rec (f g : RatFunc K) (A B : MvPolynomial (Fin 2) K) (E : Set K) : Prop :=
  E.Finite ∧ ∀ τ, τ ∉ E → ¬ IsPole f τ ∧ ¬ IsPole g τ ∧
    MvPolynomial.eval (vv f g τ) B ≠ 0 ∧
    τ * MvPolynomial.eval (vv f g τ) B = MvPolynomial.eval (vv f g τ) A

lemma reg_pair {f g : RatFunc K} {τ : K} (hf : ¬ IsPole f τ) (hg : ¬ IsPole g τ) :
    ∀ i, ![f, g] i ∈ Reg τ := by
  intro i
  fin_cases i
  · exact hf
  · exact hg

lemma finite_poles (h : RatFunc K) : {τ : K | IsPole h τ}.Finite :=
  Polynomial.finite_setOfPred_isRoot (RatFunc.denom_ne_zero h)

lemma rec_of_gen {f g : RatFunc K} (hgen : Gen f g) : ∃ A B E, Rec f g A B E := by
  have hX : (RatFunc.X : RatFunc K) ∈ IntermediateField.adjoin K (Set.range ![f, g]) := by
    rw [Matrix.range_cons_cons_empty]
    unfold Gen at hgen
    rw [hgen]
    exact IntermediateField.mem_top
  obtain ⟨A, B, hAB⟩ := (IntermediateField.mem_adjoin_range_iff K ![f, g] _).mp hX
  have hb0 : MvPolynomial.aeval ![f, g] B ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hAB
    exact RatFunc.X_ne_zero hAB
  have hXb : RatFunc.X * MvPolynomial.aeval ![f, g] B = MvPolynomial.aeval ![f, g] A := by
    rw [hAB, div_mul_cancel₀ _ hb0]
  refine ⟨A, B, {τ | IsPole f τ} ∪ {τ | IsPole g τ} ∪
    {τ | (MvPolynomial.aeval ![f, g] B : RatFunc K).num.eval τ = 0}, ?_, ?_⟩
  · exact ((finite_poles f).union (finite_poles g)).union
      (Polynomial.finite_setOfPred_isRoot (RatFunc.num_ne_zero hb0))
  · intro τ hτ
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hτ
    obtain ⟨⟨hf, hg⟩, hn⟩ := hτ
    obtain ⟨rA, vA⟩ := reg_mvaeval (reg_pair hf hg) A
    obtain ⟨rB, vB⟩ := reg_mvaeval (reg_pair hf hg) B
    have hvB : val (MvPolynomial.aeval ![f, g] B) τ ≠ 0 := by
      unfold val
      exact div_ne_zero hn rB
    refine ⟨hf, hg, ?_, ?_⟩
    · change MvPolynomial.eval (fun i => val (![f, g] i) τ) B ≠ 0
      rwa [← vB]
    · change τ * MvPolynomial.eval (fun i => val (![f, g] i) τ) B =
        MvPolynomial.eval (fun i => val (![f, g] i) τ) A
      rw [← vA, ← vB, ← hXb, val_mul (reg_X τ).1 rB, (reg_X τ).2]

lemma vv_mob {a b d : K} (hD : b - a * d ≠ 0) (f g : RatFunc K) {τ : K} (hτ : τ + d ≠ 0) :
    vv (mob a b d f) (mob a b d g) τ = vv f g (Mb a b d τ) := by
  funext i
  fin_cases i
  · exact (mob_pv hD f hτ).2
  · exact (mob_pv hD g hτ).2

lemma rec_mob {a b d : K} (hD : b - a * d ≠ 0) {f g : RatFunc K} {A B : MvPolynomial (Fin 2) K}
    {E : Set K} (hrec : Rec f g A B E) :
    Rec (mob a b d f) (mob a b d g) (MvPolynomial.C b * B - MvPolynomial.C d * A)
      (A - MvPolynomial.C a * B) {τ | τ + d = 0 ∨ Mb a b d τ ∈ E} := by
  obtain ⟨hE, hrec⟩ := hrec
  constructor
  · have h1 : ({τ | τ + d ≠ 0 ∧ Mb a b d τ ∈ E} : Set K).Finite := by
      refine Set.Finite.of_injOn (f := Mb a b d) (t := E) (fun τ hτ => hτ.2) ?_ hE
      intro τ hτ τ' hτ' h
      exact Mb_inj hD hτ.1 hτ'.1 h
    refine ((Set.finite_singleton (-d)).union h1).subset ?_
    intro τ hτ
    by_cases h0 : τ + d = 0
    · left
      rw [Set.mem_singleton_iff]
      linear_combination h0
    · right
      exact ⟨h0, hτ.resolve_left h0⟩
  · intro τ hτ
    simp only [Set.mem_ofPred_eq, not_or] at hτ
    obtain ⟨hτd, hτE⟩ := hτ
    obtain ⟨hf, hg, hB, hAB⟩ := hrec _ hτE
    have hw : Mb a b d τ * (τ + d) = a * τ + b := by
      unfold Mb
      rw [div_mul_cancel₀ _ hτd]
    refine ⟨fun h => hf ((mob_pv hD f hτd).1.mp h), fun h => hg ((mob_pv hD g hτd).1.mp h), ?_, ?_⟩
    · rw [vv_mob hD f g hτd]
      simp only [map_sub, map_mul, MvPolynomial.eval_C]
      rw [← hAB, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (Mb_ne hD hτd)) hB
    · rw [vv_mob hD f g hτd]
      simp only [map_sub, map_mul, MvPolynomial.eval_C]
      linear_combination (MvPolynomial.eval (vv f g (Mb a b d τ)) B) * hw - (τ + d) * hAB

lemma exists_mob {τ₁ τ₂ τ₃ : K} (h12 : τ₁ ≠ τ₂) (h13 : τ₁ ≠ τ₃) (h23 : τ₂ ≠ τ₃)
    (he : 2 * τ₂ - τ₁ - τ₃ ≠ 0) :
    ∃ a b d : K, b - a * d ≠ 0 ∧ ∀ n : ℕ, n < 3 →
      (n : K) + d ≠ 0 ∧ (Mb a b d n = τ₁ ∨ Mb a b d n = τ₂ ∨ Mb a b d n = τ₃) := by
  set e := 2 * τ₂ - τ₁ - τ₃ with he'
  set d := 2 * (τ₃ - τ₂) / e with hd'
  have hd : d * e = 2 * (τ₃ - τ₂) := by rw [hd', div_mul_cancel₀ _ he]
  have h0 : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    have : τ₃ - τ₂ = 0 := by
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      exact (mul_eq_zero.mp hd.symm).resolve_left h2
    exact h23 (sub_eq_zero.mp this).symm
  have h1 : 1 + d ≠ 0 := by
    intro h
    have : (1 + d) * e = τ₃ - τ₁ := by linear_combination hd
    rw [h, zero_mul] at this
    exact h13 (sub_eq_zero.mp this.symm).symm
  have h2 : 2 + d ≠ 0 := by
    intro h
    have : (2 + d) * e = 2 * (τ₂ - τ₁) := by linear_combination hd
    rw [h, zero_mul] at this
    have h2' : (2 : K) ≠ 0 := two_ne_zero
    exact h12 (sub_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left h2')).symm
  refine ⟨τ₂ * (1 + d) - τ₁ * d, τ₁ * d, d, ?_, ?_⟩
  · have : τ₁ * d - (τ₂ * (1 + d) - τ₁ * d) * d = d * (1 + d) * (τ₁ - τ₂) := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero h0 h1) (sub_ne_zero.mpr h12)
  · intro n hn
    interval_cases n
    · refine ⟨by simpa using h0, Or.inl ?_⟩
      unfold Mb
      simp only [Nat.cast_zero, mul_zero, zero_add]
      rw [mul_div_assoc, div_self h0, mul_one]
    · refine ⟨by simpa using h1, Or.inr (Or.inl ?_)⟩
      unfold Mb
      simp only [Nat.cast_one, mul_one]
      rw [div_eq_iff h1]
      ring
    · refine ⟨by simpa using h2, Or.inr (Or.inr ?_)⟩
      unfold Mb
      simp only [Nat.cast_ofNat]
      rw [div_eq_iff h2]
      linear_combination hd

lemma mvaeval_mem (S : Subalgebra K (RatFunc K)) {v : Fin 2 → RatFunc K} (hv : ∀ i, v i ∈ S)
    (A : MvPolynomial (Fin 2) K) : MvPolynomial.aeval v A ∈ S := by
  set w : Fin 2 → S := fun i => ⟨v i, hv i⟩
  have key : S.val (MvPolynomial.aeval w A) = MvPolynomial.aeval (fun i => S.val (w i)) A := by
    rw [← MvPolynomial.comp_aeval]
    rfl
  have h2 : MvPolynomial.aeval v A = ((MvPolynomial.aeval w A : S) : RatFunc K) := key.symm
  rw [h2]
  exact Subtype.property _

lemma eval_conj (s : K →+* K) (v : Fin 2 → K) (hv : ∀ i, s (v i) = v i)
    (A : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval v (MvPolynomial.map s A) = s (MvPolynomial.eval v A) := by
  rw [MvPolynomial.eval_map]
  have h := MvPolynomial.eval₂_comp_left s (RingHom.id K) v A
  have hv' : s ∘ v = v := funext hv
  rw [hv', RingHom.comp_id, MvPolynomial.eval₂_id] at h
  exact h.symm

lemma num_denom_unique {h : RatFunc K} {P Q : K[X]}
    (hh : h = algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) (hQ : Q.Monic)
    (hc : IsCoprime P Q) : P = h.num ∧ Q = h.denom := by
  have key : h.num * Q = P * h.denom := by
    apply RatFunc.algebraMap_injective
    have := RatFunc.num_div_denom h
    nth_rewrite 3 [hh] at this
    rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
      (RatFunc.algebraMap_ne_zero hQ.ne_zero), ← map_mul, ← map_mul] at this
    exact this
  have d1 : h.denom ∣ Q := by
    apply (RatFunc.isCoprime_num_denom h).symm.dvd_of_dvd_mul_left
    exact ⟨P, by linear_combination key⟩
  have d2 : Q ∣ h.denom := by
    apply hc.symm.dvd_of_dvd_mul_left
    exact ⟨h.num, by linear_combination -key⟩
  have e : Q = h.denom :=
    Polynomial.eq_of_monic_of_associated hQ (RatFunc.monic_denom h) (associated_of_dvd_dvd d2 d1)
  refine ⟨?_, e⟩
  rw [← e] at key
  exact (mul_right_cancel₀ hQ.ne_zero key).symm

lemma descent_step (s : K →+* K) {f g : RatFunc K} {A B : MvPolynomial (Fin 2) K} {E : Set K}
    (hrec : Rec f g A B E) {Sol : Set K} (hSol : Sol.Infinite)
    (hS : ∀ τ ∈ Sol, τ ∉ E ∧ s (val f τ) = val f τ ∧ s (val g τ) = val g τ)
    (h3 : ∀ n : ℕ, n < 3 → (n : K) ∈ Sol) :
    (∀ τ ∈ Sol, s τ = τ) ∧ f.num.map s = f.num ∧ f.denom.map s = f.denom ∧
      g.num.map s = g.num ∧ g.denom.map s = g.denom := by
  obtain ⟨hEfin, hrec⟩ := hrec
  set ν : RatFunc K := MvPolynomial.aeval ![f, g] (MvPolynomial.map s A) /
    MvPolynomial.aeval ![f, g] (MvPolynomial.map s B) with hνdef
  have hν : ∀ τ ∈ Sol, ν ∈ Reg τ ∧ val ν τ = s τ := by
    intro τ hτ
    obtain ⟨hE, hs1, hs2⟩ := hS τ hτ
    obtain ⟨hf, hg, hB, hAB⟩ := hrec τ hE
    have hv : ∀ i, s (vv f g τ i) = vv f g τ i := by
      intro i
      fin_cases i
      · exact hs1
      · exact hs2
    obtain ⟨rA, vA⟩ := reg_mvaeval (reg_pair hf hg) (MvPolynomial.map s A)
    obtain ⟨rB, vB⟩ := reg_mvaeval (reg_pair hf hg) (MvPolynomial.map s B)
    have vA' : val (MvPolynomial.aeval ![f, g] (MvPolynomial.map s A)) τ =
        s (MvPolynomial.eval (vv f g τ) A) := by
      rw [vA]; exact eval_conj s _ hv A
    have vB' : val (MvPolynomial.aeval ![f, g] (MvPolynomial.map s B)) τ =
        s (MvPolynomial.eval (vv f g τ) B) := by
      rw [vB]; exact eval_conj s _ hv B
    have hsB : s (MvPolynomial.eval (vv f g τ) B) ≠ 0 := (map_ne_zero s).mpr hB
    obtain ⟨r, v⟩ := reg_div rA rB (by rw [vB']; exact hsB)
    refine ⟨r, ?_⟩
    rw [v, vA', vB', ← hAB, map_mul, mul_div_assoc, div_self hsB, mul_one]
  have hcomp : ∀ h : RatFunc K, (∀ τ ∈ Sol, h ∈ Reg τ ∧ s (val h τ) = val h τ) →
      h = aeval ν (h.num.map s) / aeval ν (h.denom.map s) := by
    intro h hh
    apply eq_of_val_eq hSol
    intro τ hτ
    obtain ⟨hr, hsv⟩ := hh τ hτ
    obtain ⟨rν, vν⟩ := hν τ hτ
    obtain ⟨rP, vP⟩ := reg_aeval rν (h.num.map s)
    obtain ⟨rQ, vQ⟩ := reg_aeval rν (h.denom.map s)
    rw [vν, Polynomial.eval_map, Polynomial.eval₂_at_apply] at vP vQ
    have hsd : s (h.denom.eval τ) ≠ 0 := (map_ne_zero s).mpr hr
    obtain ⟨r, v⟩ := reg_div rP rQ (by rw [vQ]; exact hsd)
    refine ⟨hr, r, ?_⟩
    rw [v, vP, vQ, ← map_div₀]
    exact hsv.symm
  have hfν := hcomp f (fun τ hτ => ⟨(hrec τ (hS τ hτ).1).1, (hS τ hτ).2.1⟩)
  have hgν := hcomp g (fun τ hτ => ⟨(hrec τ (hS τ hτ).1).2.1, (hS τ hτ).2.2⟩)
  have hXrec : (RatFunc.X : RatFunc K) =
      MvPolynomial.aeval ![f, g] A / MvPolynomial.aeval ![f, g] B := by
    apply eq_of_val_eq hEfin.infinite_compl
    intro τ hτ
    obtain ⟨hf, hg, hB, hAB⟩ := hrec τ hτ
    obtain ⟨rA, vA⟩ := reg_mvaeval (reg_pair hf hg) A
    obtain ⟨rB, vB⟩ := reg_mvaeval (reg_pair hf hg) B
    have hB' : (MvPolynomial.eval fun i => val (![f, g] i) τ) B ≠ 0 := hB
    obtain ⟨r, v⟩ := reg_div rA rB (by rw [vB]; exact hB')
    refine ⟨(reg_X τ).1, r, ?_⟩
    rw [(reg_X τ).2, v, vA, vB, eq_div_iff hB']
    exact hAB
  have hfmem : f ∈ IntermediateField.adjoin K {ν} :=
    (IntermediateField.mem_adjoin_simple_iff K f).mpr ⟨_, _, hfν⟩
  have hgmem : g ∈ IntermediateField.adjoin K {ν} :=
    (IntermediateField.mem_adjoin_simple_iff K g).mpr ⟨_, _, hgν⟩
  have hpair : ∀ i, ![f, g] i ∈ (IntermediateField.adjoin K {ν}).toSubalgebra := by
    intro i
    fin_cases i
    · exact hfmem
    · exact hgmem
  have hXmem : (RatFunc.X : RatFunc K) ∈ IntermediateField.adjoin K {ν} := by
    have : MvPolynomial.aeval ![f, g] A / MvPolynomial.aeval ![f, g] B ∈
        IntermediateField.adjoin K {ν} :=
      div_mem (mvaeval_mem _ hpair A) (mvaeval_mem _ hpair B)
    rwa [← hXrec] at this
  have htop : IntermediateField.adjoin K {ν} = ⊤ := by
    rw [eq_top_iff, ← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_simple_le_iff.mpr hXmem
  have hdeg := RatFunc.finrank_eq_max_natDegree ν
  rw [htop, IntermediateField.finrank_top] at hdeg
  have hnum : ν.num.natDegree ≤ 1 := (le_max_left _ _).trans hdeg.symm.le
  have hden : ν.denom.natDegree ≤ 1 := (le_max_right _ _).trans hdeg.symm.le
  have hD : ν.num - Polynomial.X * ν.denom = 0 := by
    have hdegD : (ν.num - Polynomial.X * ν.denom).natDegree ≤ 2 := by
      have h2 : (Polynomial.X * ν.denom).natDegree ≤ 1 + 1 :=
        natDegree_mul_le_of_le natDegree_X_le hden
      have h3 := natDegree_sub_le_of_le (p := ν.num) (q := Polynomial.X * ν.denom) hnum h2
      exact h3.trans (by simp)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun i : Fin 3 => (((i : ℕ) : K)))
    · exact Nat.cast_injective.comp Fin.val_injective
    · intro i
      obtain ⟨r, v⟩ := hν _ (h3 i i.2)
      rw [map_natCast] at v
      unfold val at v
      rw [div_eq_iff r] at v
      simp only [eval_sub, eval_mul, eval_X]
      rw [v]; ring
    · simp only [Fintype.card_fin]
      omega
  have hνX : ν = RatFunc.X := by
    rw [← RatFunc.num_div_denom ν, sub_eq_zero.mp hD, map_mul, mul_div_assoc,
      div_self (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)), mul_one,
      RatFunc.algebraMap_X]
  have hfix : ∀ τ ∈ Sol, s τ = τ := by
    intro τ hτ
    rw [← (hν τ hτ).2, hνX, (reg_X τ).2]
  rw [hνX, RatFunc.aeval_X_left_eq_algebraMap, RatFunc.aeval_X_left_eq_algebraMap] at hfν hgν
  have cf := num_denom_unique hfν ((RatFunc.monic_denom f).map s)
    ((RatFunc.isCoprime_num_denom f).map (Polynomial.mapRingHom s))
  have cg := num_denom_unique hgν ((RatFunc.monic_denom g).map s)
    ((RatFunc.isCoprime_num_denom g).map (Polynomial.mapRingHom s))
  exact ⟨hfix, cf.1, cf.2, cg.1, cg.2⟩

lemma sol_infinite {k ℓ : ℕ} {f g : RatFunc K} {E : Set K} (hE : E.Finite)
    (hv : (Values k ℓ f g Set.univ).Infinite) :
    {τ : K | τ ∉ E ∧ ∃ x y : ℕ, val f τ = x ∧ val g τ = y}.Infinite := by
  intro hfin
  apply hv
  refine ((values_finite k ℓ f g hfin).union (values_finite k ℓ f g hE)).subset ?_
  rintro q ⟨c1, c2, τ, -, c3, c4, c5, c6⟩
  by_cases h : τ ∈ E
  · right
    exact ⟨c1, c2, τ, h, c3, c4, c5, c6⟩
  · left
    exact ⟨c1, c2, τ, ⟨h, q.1, q.2, c5, c6⟩, c3, c4, c5, c6⟩

lemma exists_three {T : Set K} (hT : T.Infinite) :
    ∃ τ₁ ∈ T, ∃ τ₂ ∈ T, ∃ τ₃ ∈ T, τ₁ ≠ τ₂ ∧ τ₁ ≠ τ₃ ∧ τ₂ ≠ τ₃ ∧ 2 * τ₂ - τ₁ - τ₃ ≠ 0 := by
  obtain ⟨τ₁, h1⟩ := hT.nonempty
  obtain ⟨τ₂, h2, h2'⟩ := (hT.sdiff (Set.finite_singleton τ₁)).nonempty
  obtain ⟨τ₃, h3, h3'⟩ := (hT.sdiff (((Set.finite_singleton τ₁).insert τ₂).insert
    (2 * τ₂ - τ₁))).nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2' h3'
  refine ⟨τ₁, h1, τ₂, h2, τ₃, h3, fun h => h2' h.symm, fun h => h3'.2.2 h.symm,
    fun h => h3'.2.1 h.symm, ?_⟩
  intro h
  apply h3'.1
  linear_combination -h

end

end Step3

theorem exists_curve_rat {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (N : Normal k ℓ) (hgen : Gen N.f N.g) :
    ∃ C : Curve k ℓ, RatData k ℓ C.f C.g := by
  obtain ⟨A, B, E, hrec⟩ := Step3.rec_of_gen hgen
  obtain ⟨τ₁, h1, τ₂, h2, τ₃, h3, h12, h13, h23, he⟩ :=
    Step3.exists_three (Step3.sol_infinite hrec.1 N.vals)
  obtain ⟨a, b, d, hD, hM⟩ := Step3.exists_mob h12 h13 h23 he
  have hbad := Step3.mob_bad hD N.f N.g N.bad_fin N.bad_card N.inf
  have hvals := Step3.mob_values hD N.f N.g N.vals
  refine ⟨⟨Step3.mob a b d N.f, Step3.mob a b d N.g, hbad.1, hbad.2, hvals⟩, ?_⟩
  change RatData k ℓ (Step3.mob a b d N.f) (Step3.mob a b d N.g)
  have hrec' := Step3.rec_mob hD hrec
  have hSol := Step3.sol_infinite hrec'.1 hvals
  have hn : ∀ n : ℕ, n < 3 → (n : K) ∈ {τ : K | τ ∉ {τ | τ + d = 0 ∨ Step3.Mb a b d τ ∈ E} ∧
      ∃ x y : ℕ, val (Step3.mob a b d N.f) τ = x ∧ val (Step3.mob a b d N.g) τ = y} := by
    intro n hn
    obtain ⟨hnd, hMn⟩ := hM n hn
    have hMT : Step3.Mb a b d n ∈ {τ : K | τ ∉ E ∧ ∃ x y : ℕ, val N.f τ = x ∧ val N.g τ = y} := by
      rcases hMn with h | h | h <;> rw [h] <;> assumption
    obtain ⟨hME, x, y, hx, hy⟩ := hMT
    refine ⟨?_, x, y, ?_, ?_⟩
    · rintro (h | h)
      · exact hnd h
      · exact hME h
    · rw [(Step3.mob_pv hD N.f hnd).2]; exact hx
    · rw [(Step3.mob_pv hD N.g hnd).2]; exact hy
  have hdesc : ∀ σ : K ≃ₐ[ℚ] K, _ := fun σ =>
    Step3.descent_step (σ : K →+* K) hrec' hSol (by
      rintro τ ⟨hτ, x, y, hx, hy⟩
      refine ⟨hτ, ?_, ?_⟩
      · rw [hx]; exact map_natCast _ x
      · rw [hy]; exact map_natCast _ y) hn
  have hcoef : ∀ (p : K[X]), (∀ σ : K ≃ₐ[ℚ] K, p.map (σ : K →+* K) = p) →
      ∀ i, p.coeff i ∈ ratPts := by
    intro p hp i
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    have := congrArg (fun q => q.coeff i) (hp σ)
    simpa [coeff_map] using this
  refine ⟨⟨hcoef _ fun σ => (hdesc σ).2.1, hcoef _ fun σ => (hdesc σ).2.2.1⟩,
    ⟨hcoef _ fun σ => (hdesc σ).2.2.2.1, hcoef _ fun σ => (hdesc σ).2.2.2.2⟩, ?_⟩
  intro hfin
  apply hvals
  refine (hfin.union (Step3.values_finite k ℓ (Step3.mob a b d N.f) (Step3.mob a b d N.g)
    hrec'.1)).subset ?_
  rintro q ⟨c1, c2, τ, -, c3, c4, c5, c6⟩
  by_cases h : τ ∈ {τ | τ + d = 0 ∨ Step3.Mb a b d τ ∈ E}
  · right
    exact ⟨c1, c2, τ, h, c3, c4, c5, c6⟩
  · left
    refine ⟨c1, c2, τ, ?_, c3, c4, c5, c6⟩
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    exact (hdesc σ).1 τ ⟨h, q.1, q.2, c5, c6⟩

end JSP773.Glue
end

/- JSP773.Glue.TwoRat -/
section
namespace JSP773.Glue

open Polynomial OAI.NumberTheory.Vojta.Unbounded.Four

def poles (f g : RatFunc K) : Set K := {τ | IsPole f τ ∨ IsPole g τ}

private lemma num_bound (P : ℚ[X]) (p q : ℚ) (a b : ℕ) (ha : 1 ≤ a)
    (hdeg : P.natDegree ≤ a + b) (hP : P.eval p ≠ 0) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ r : ℚ, r ≠ q → ∀ x : ℤ, P.eval r = x * (r - p) ^ a * (r - q) ^ b →
      IsFractionRing.num ℤ ((r - p) / (r - q)) ∣ M := by
  classical
  let G : ℚ[X] := ∑ j ∈ Finset.range (a + b + 1),
    C (P.coeff j) * (C q * X - C p) ^ j * (X - 1) ^ (a + b - j)
  obtain ⟨d, hd, hZ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) G
  set Z : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) G with hZdef
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  set c : ℚ := (q - p) ^ (a + b) with hc
  have hG0 : G.coeff 0 = (-1) ^ (a + b) * P.eval p := by
    rw [coeff_zero_eq_eval_zero, eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), eval_finsetSum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one, mul_zero, zero_sub]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj'
    rw [hm, Nat.add_sub_cancel_left, neg_pow p j]
    ring
  have hZ0 : ((Z.coeff 0 : ℤ) : ℚ) = d * G.coeff 0 := by
    have := congrArg (fun R : ℚ[X] => R.coeff 0) hZ
    simpa [coeff_map, zsmul_eq_mul] using this
  refine ⟨Z.coeff 0 * c.den, ?_, ?_⟩
  · have h1 : Z.coeff 0 ≠ 0 := by
      intro h0
      rw [h0, hG0] at hZ0
      have : (d : ℚ) ≠ 0 := by exact_mod_cast hd0
      have h2 : ((-1 : ℚ)) ^ (a + b) ≠ 0 := pow_ne_zero _ (by norm_num)
      exact (mul_ne_zero this (mul_ne_zero h2 hP)) (by simpa using hZ0.symm)
    exact mul_ne_zero h1 (by exact_mod_cast c.den_ne_zero)
  · intro r hr x hx
    have hrq : r - q ≠ 0 := sub_ne_zero.mpr hr
    obtain ⟨u, hu⟩ : ∃ u : ℚ, u = (r - p) / (r - q) := ⟨_, rfl⟩
    rw [← hu]
    have h1 : r - p = u * (r - q) := by rw [hu]; field_simp
    have h2 : q - p = (u - 1) * (r - q) := by rw [sub_mul, ← h1]; ring
    have h3 : q * u - p = r * (u - 1) := by linear_combination h1
    have hGu : G.eval u = x * c * u ^ a := by
      have e1 : G.eval u = (u - 1) ^ (a + b) * P.eval r := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), eval_finsetSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ a + b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_X, eval_one]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj'
        rw [hm, Nat.add_sub_cancel_left, h3, mul_pow]
        ring
      rw [e1, hx, hc, h2, h1]
      generalize u - 1 = w
      generalize r - q = t
      ring
    let W : ℤ[X] := Z * C (c.den : ℤ) - C (x * c.num * d) * X ^ a
    have hW : aeval u W = 0 := by
      have hZu : aeval u Z = d * G.eval u := by
        rw [aeval_def, eval₂_eq_eval_map, hZ]
        simp [zsmul_eq_mul]
      have hcn : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
      simp only [W, map_sub, map_mul, aeval_C, map_pow, aeval_X, hZu, hGu]
      simp only [eq_intCast, Int.cast_natCast, hcn]
      ring
    have hdiv := num_dvd_of_is_root hW
    have hW0 : W.coeff 0 = Z.coeff 0 * c.den := by
      have ha0 : a ≠ 0 := by omega
      simp [W, coeff_X_pow, mul_coeff_zero, Ne.symm ha0]
    rwa [hW0] at hdiv

private lemma pole_bound (h : RatFunc K) (hr : IsRat h) (hreg : RegInf h) (p q : ℚ) (hpq : p ≠ q)
    (hpoles : ∀ τ, IsPole h τ → τ = algebraMap ℚ K p ∨ τ = algebraMap ℚ K q)
    (hp : IsPole h (algebraMap ℚ K p)) :
    ∃ M : ℤ, M ≠ 0 ∧ ∀ r : ℚ, r ≠ q → ¬ IsPole h (algebraMap ℚ K r) → ∀ x : ℕ,
      val h (algebraMap ℚ K r) = x → IsFractionRing.num ℤ ((r - p) / (r - q)) ∣ M := by
  classical
  set p' : K := algebraMap ℚ K p with hp'
  set q' : K := algebraMap ℚ K q with hq'
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  have hpq' : p' ≠ q' := fun e => hpq (hinj e)
  have hden0 : h.denom ≠ 0 := h.monic_denom.ne_zero

  obtain ⟨a, b, hden⟩ : ∃ a b : ℕ, h.denom = (X - C p') ^ a * (X - C q') ^ b := by
    set s := h.denom.roots with hs
    have hprod : h.denom = (s.map fun r => X - C r).prod :=
      (IsAlgClosed.splits h.denom).eq_prod_roots_of_monic h.monic_denom
    have hmem : ∀ τ ∈ s, τ = p' ∨ τ = q' := fun τ hτ => hpoles τ ((mem_roots hden0).mp hτ)
    obtain ⟨A, B, hsplit⟩ : ∃ A B : ℕ, s = Multiset.replicate A p' + Multiset.replicate B q' := by
      have e1 := Multiset.filter_add_not (fun τ => τ = p') s
      have e2 : s.filter (fun τ => τ = p') = Multiset.replicate (s.count p') p' :=
        Multiset.filter_eq' s p'
      have e3 : s.filter (fun τ => ¬ τ = p') =
          Multiset.replicate (Multiset.card (s.filter fun τ => ¬ τ = p')) q' := by
        rw [Multiset.eq_replicate]
        refine ⟨rfl, fun τ hτ => ?_⟩
        rw [Multiset.mem_filter] at hτ
        exact (hmem τ hτ.1).resolve_left hτ.2
      exact ⟨_, _, by rw [← e2, ← e3, e1]⟩
    refine ⟨A, B, ?_⟩
    rw [hprod, hsplit]
    simp [Multiset.map_add, Multiset.map_replicate, Multiset.prod_replicate]
  have ha : 1 ≤ a := by
    by_contra hcon
    have ha0 : a = 0 := by omega
    have : h.denom.eval p' = 0 := hp
    rw [hden, ha0] at this
    simp [sub_eq_zero, hpq'] at this

  obtain ⟨P, hPmap⟩ : ∃ P : ℚ[X], P.map (algebraMap ℚ K) = h.num :=
    (mem_lifts _).mp ((lifts_iff_coeff_lifts _).mpr hr.1)
  have hev : ∀ r : ℚ, h.num.eval (algebraMap ℚ K r) = algebraMap ℚ K (P.eval r) := by
    intro r
    rw [← hPmap, eval_map, eval₂_at_apply]
  have hdeg : P.natDegree ≤ a + b := by
    have h1 : h.num.natDegree ≤ h.denom.natDegree := hreg
    have h2 : h.denom.natDegree ≤ a + b := by
      rw [hden]
      refine (natDegree_mul_le).trans (Nat.add_le_add ?_ ?_) <;>
        exact (natDegree_pow_le).trans (by simp)
    have h3 : P.natDegree = h.num.natDegree := by
      rw [← hPmap, natDegree_map]
    omega
  have hPp : P.eval p ≠ 0 := by
    intro h0
    obtain ⟨u, v, huv⟩ := h.isCoprime_num_denom
    have := congrArg (fun R : K[X] => R.eval p') huv
    have hd : h.denom.eval p' = 0 := hp
    have hn : h.num.eval p' = 0 := by rw [hp', hev, h0, map_zero]
    simp [hd, hn] at this
  obtain ⟨M, hM0, hM⟩ := num_bound P p q a b ha hdeg hPp
  refine ⟨M, hM0, fun r hrq hnp x hx => hM r hrq x ?_⟩
  have hd : h.denom.eval (algebraMap ℚ K r) ≠ 0 := hnp
  have hx' : h.num.eval (algebraMap ℚ K r) = x * h.denom.eval (algebraMap ℚ K r) := by
    have : h.num.eval (algebraMap ℚ K r) / h.denom.eval (algebraMap ℚ K r) = x := hx
    rw [div_eq_iff hd] at this
    exact this
  apply hinj
  rw [← hev, hx', hden]
  simp [hp', hq', mul_assoc]

private lemma finite_dvd (M : ℤ) (hM : M ≠ 0) : {m : ℤ | m ∣ M}.Finite := by
  refine (Set.finite_Icc (-(M.natAbs : ℤ)) M.natAbs).subset fun m hm => ?_
  have := Int.natAbs_le_of_dvd_ne_zero hm hM
  constructor <;> omega

theorem two_rat {k ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hk : ℓ ≤ k) (N : Normal k ℓ)
    (hrat : RatData k ℓ N.f N.g) {p q : K} (hpq : p ≠ q) (hP : poles N.f N.g = {p, q})
    (hp : p ∈ ratPts) (hq : q ∈ ratPts) : False := by
  classical
  obtain ⟨hfr, hgr, hinf⟩ := hrat
  obtain ⟨p0, rfl⟩ := hp
  obtain ⟨q0, rfl⟩ := hq
  have hinj : Function.Injective (algebraMap ℚ K) := (algebraMap ℚ K).injective
  have hpq0 : p0 ≠ q0 := fun e => hpq (by rw [e])
  have hpol : ∀ τ, IsPole N.f τ ∨ IsPole N.g τ →
      τ = algebraMap ℚ K p0 ∨ τ = algebraMap ℚ K q0 := by
    intro τ hτ
    have : τ ∈ poles N.f N.g := hτ
    rw [hP] at this
    simpa using this

  have key : ∀ a b : ℚ, a ≠ b →
      (∀ τ, IsPole N.f τ ∨ IsPole N.g τ → τ = algebraMap ℚ K a ∨ τ = algebraMap ℚ K b) →
      (IsPole N.f (algebraMap ℚ K a) ∨ IsPole N.g (algebraMap ℚ K a)) →
      ∃ M : ℤ, M ≠ 0 ∧ ∀ r : ℚ, r ≠ b → ¬ IsPole N.f (algebraMap ℚ K r) →
        ¬ IsPole N.g (algebraMap ℚ K r) → ∀ x y : ℕ, val N.f (algebraMap ℚ K r) = x →
        val N.g (algebraMap ℚ K r) = y → IsFractionRing.num ℤ ((r - a) / (r - b)) ∣ M := by
    intro a b hab hsub hpole
    rcases hpole with hpa | hpa
    · obtain ⟨M, hM0, hM⟩ := pole_bound N.f hfr N.inf.1 a b hab (fun τ hτ => hsub τ (Or.inl hτ)) hpa
      exact ⟨M, hM0, fun r hrb hnf _ x _ hx _ => hM r hrb hnf x hx⟩
    · obtain ⟨M, hM0, hM⟩ := pole_bound N.g hgr N.inf.2.1 a b hab
        (fun τ hτ => hsub τ (Or.inr hτ)) hpa
      exact ⟨M, hM0, fun r hrb _ hng _ y _ hy => hM r hrb hng y hy⟩
  have hpmem : algebraMap ℚ K p0 ∈ poles N.f N.g := by rw [hP]; simp
  have hqmem : algebraMap ℚ K q0 ∈ poles N.f N.g := by rw [hP]; simp
  obtain ⟨M1, hM1, hB1⟩ := key p0 q0 hpq0 hpol hpmem
  obtain ⟨M2, hM2, hB2⟩ := key q0 p0 hpq0.symm (fun τ hτ => (hpol τ hτ).symm) hqmem

  let φ : ℤ × ℤ → ℚ := fun mn =>
    (q0 * ((mn.1 : ℚ) / mn.2) - p0) / ((mn.1 : ℚ) / mn.2 - 1)
  have hfinR : (φ '' ({m : ℤ | m ∣ M1} ×ˢ {n : ℤ | n ∣ M2})).Finite :=
    ((finite_dvd M1 hM1).prod (finite_dvd M2 hM2)).image φ
  have hR : ∀ r : ℚ, r ≠ p0 → r ≠ q0 →
      IsFractionRing.num ℤ ((r - p0) / (r - q0)) ∣ M1 →
      IsFractionRing.num ℤ ((r - q0) / (r - p0)) ∣ M2 →
      r ∈ φ '' ({m : ℤ | m ∣ M1} ×ˢ {n : ℤ | n ∣ M2}) := by
    intro r hrp hrq h1 h2
    have hrp' : r - p0 ≠ 0 := sub_ne_zero.mpr hrp
    have hrq' : r - q0 ≠ 0 := sub_ne_zero.mpr hrq
    set u : ℚ := (r - p0) / (r - q0) with hu
    have hu' : (r - q0) / (r - p0) = u⁻¹ := by rw [hu, inv_div]
    rw [hu'] at h2
    have hu0 : u ≠ 0 := div_ne_zero hrp' hrq'
    set n1 := IsFractionRing.num ℤ u
    set d1 : ℤ := (IsFractionRing.den ℤ u : ℤ) with hd1
    set n2 := IsFractionRing.num ℤ u⁻¹
    set d2 : ℤ := (IsFractionRing.den ℤ u⁻¹ : ℤ) with hd2
    have hd1' : (d1 : ℚ) ≠ 0 := by
      have : d1 ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℤ u).2
      exact_mod_cast this
    have hd2' : (d2 : ℚ) ≠ 0 := by
      have : d2 ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den ℤ u⁻¹).2
      exact_mod_cast this
    have e1 : (n1 : ℚ) / d1 = u := IsFractionRing.mk'_num_den' ℤ u
    have e2 : (n2 : ℚ) / d2 = u⁻¹ := IsFractionRing.mk'_num_den' ℤ u⁻¹
    have hprod : n1 * n2 = d1 * d2 := by
      have : (n1 : ℚ) * n2 = d1 * d2 := by
        have h3 : (n1 : ℚ) = u * d1 := by rw [← e1]; field_simp
        have h4 : (n2 : ℚ) = u⁻¹ * d2 := by rw [← e2]; field_simp
        rw [h3, h4]
        field_simp
      exact_mod_cast this
    have hcop : IsRelPrime n1 d1 := IsFractionRing.num_den_reduced ℤ u
    have hd1n2 : d1 ∣ n2 :=
      hcop.symm.dvd_of_dvd_mul_left (Dvd.intro _ hprod.symm)
    refine ⟨(n1, d1), ⟨h1, hd1n2.trans h2⟩, ?_⟩
    simp only [φ]
    rw [e1]
    have hu1 : u - 1 ≠ 0 := by
      intro h0
      have : u = 1 := sub_eq_zero.mp h0
      rw [hu, div_eq_one_iff_eq hrq'] at this
      exact hpq0 (by linarith)
    rw [div_eq_iff hu1, hu]
    field_simp
    ring
  apply hinf
  refine Set.Finite.subset
    (hfinR.biUnion (t := fun r => {v : ℕ × ℕ | val N.f (algebraMap ℚ K r) = v.1 ∧
      val N.g (algebraMap ℚ K r) = v.2}) ?_) ?_
  · intro r _
    refine Set.Subsingleton.finite ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨x', y'⟩ ⟨hx', hy'⟩
    simp only at hx hy hx' hy'
    have ex : (x : K) = x' := hx.symm.trans hx'
    have ey : (y : K) = y' := hy.symm.trans hy'
    rw [Nat.cast_inj.mp ex, Nat.cast_inj.mp ey]
  · rintro ⟨x, y⟩ ⟨-, -, τ, ⟨r, rfl⟩, hnf, hng, hx, hy⟩
    have hrp : r ≠ p0 := by
      rintro rfl
      exact (hpmem : _ ∨ _).elim hnf hng
    have hrq : r ≠ q0 := by
      rintro rfl
      exact (hqmem : _ ∨ _).elim hnf hng
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨r, hR r hrp hrq (hB1 r hrq hnf hng x y hx hy) (hB2 r hrp hnf hng x y hx hy), hx, hy⟩

end JSP773.Glue
end
