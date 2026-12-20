import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleRedBasic
import Conjectures.TwinPrimes.FunctionFieldCharTwoUniformShifts.BundleSignBPowerful

/- FarHelpers -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

set_option maxHeartbeats 4000000 in
lemma isCoprime_X_sub_C_iff_eval_ne_zero' {K : Type*} [Field K] {p : K[X]} {r : K} :
    IsCoprime p (Polynomial.X - C r) ↔ p.eval r ≠ 0 := by
  constructor
  · intro hcop h0
    have hdvd : Polynomial.X - C r ∣ p := Polynomial.dvd_iff_isRoot.mpr h0
    have hunit : IsUnit (Polynomial.X - C r) := hcop.symm.isUnit_of_dvd' dvd_rfl hdvd
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact Nat.one_ne_zero hdeg
  · intro hne
    have hsub : Polynomial.X - C r ∣ p - C (p.eval r) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_C, sub_self]
    obtain ⟨q, hq⟩ := hsub
    refine ⟨C (p.eval r)⁻¹, -(C (p.eval r)⁻¹ * q), ?_⟩
    have h1 : C (p.eval r)⁻¹ * C (p.eval r) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hne, map_one]
    linear_combination C (p.eval r)⁻¹ * hq + h1

set_option maxHeartbeats 4000000 in
lemma ncard_biUnion_finset_le' {ι α : Type*} (s : Finset ι) (f : ι → Set α)
    (hfin : ∀ i ∈ s, (f i).Finite) :
    Set.ncard (⋃ i ∈ (s : Set ι), f i) ≤ ∑ i ∈ s, Set.ncard (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin_s : ∀ i ∈ s, (f i).Finite := fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hEq : (⋃ i ∈ ((insert a s : Finset ι) : Set ι), f i) =
        f a ∪ (⋃ i ∈ (s : Set ι), f i) := by
      ext x; simp
    rw [hEq, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (ih hfin_s) _)

set_option maxHeartbeats 4000000 in
lemma card_monicDivisors_le {F : Type*} [Field F] {h : F[X]} (hh : h ≠ 0) :
    (monicDivisors h).card ≤ 2 ^ h.natDegree := by
  classical
  simp only [monicDivisors, hh, ↓reduceIte]
  have h1 : ((normalizedFactors h).powerset.map Multiset.prod).toFinset.card ≤
      ((normalizedFactors h).powerset.map Multiset.prod).card := Multiset.toFinset_card_le _
  have h2 : ((normalizedFactors h).powerset.map Multiset.prod).card =
      2 ^ (normalizedFactors h).card := by
    rw [Multiset.card_map, Multiset.card_powerset]
  have h3 : (normalizedFactors h).card ≤ h.natDegree := by
    have hprod : ((normalizedFactors h).map Polynomial.natDegree).sum = h.natDegree := by
      have hne : (0 : F[X]) ∉ normalizedFactors h :=
        fun h0 ↦ (irreducible_of_normalized_factor 0 h0).ne_zero rfl
      have hdeg := Polynomial.natDegree_multiset_prod (normalizedFactors h) hne
      rw [prod_normalizedFactors_eq hh, Polynomial.natDegree_normalize] at hdeg
      exact hdeg.symm
    have hge1 : ∀ p ∈ normalizedFactors h, 1 ≤ p.natDegree :=
      fun p hp ↦ (irreducible_of_normalized_factor p hp).natDegree_pos
    have hsum_ge : (normalizedFactors h).card ≤ ((normalizedFactors h).map Polynomial.natDegree).sum := by
      have hcard : (normalizedFactors h).card = ((normalizedFactors h).map (fun _ ↦ 1)).sum := by
        simp
      rw [hcard]
      exact Multiset.sum_map_le_sum_map _ _ hge1
    omega
  exact h1.trans (h2.le.trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) h3))

set_option maxHeartbeats 4000000 in
lemma two_mul_natDegree_le_powPart_of_sq_dvd {F : Type*} [Field F] {P d : F[X]}
    (hP : P ∈ primes F) (hd : d.Monic) (hP2 : P ^ 2 ∣ d) :
    2 * P.natDegree ≤ (powPart d).natDegree := by
  classical
  have hP2_ne : P ^ 2 ≠ 0 := (hP.1.pow 2).ne_zero
  have hle_nf : normalizedFactors (P ^ 2) ≤ normalizedFactors d :=
    (dvd_iff_normalizedFactors_le_normalizedFactors hP2_ne hd.ne_zero).mp hP2
  have hnf_P2 : normalizedFactors (P ^ 2) = Multiset.replicate 2 P := by
    rw [normalizedFactors_pow, normalizedFactors_irreducible hP.2, hP.1.normalize_eq_self]
    simp [Multiset.nsmul_singleton]
  have hcnt : 2 ≤ (normalizedFactors d).count P := by
    have h := (Multiset.le_iff_count.mp hle_nf) P
    rwa [hnf_P2, Multiset.count_replicate_self] at h
  have hmem : P ∈ (normalizedFactors d).toFinset.filter (fun Q ↦ 2 ≤ (normalizedFactors d).count Q) :=
    Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), hcnt⟩
  have hP2_dvd_pow : P ^ 2 ∣ powPart d :=
    (pow_dvd_pow P hcnt).trans
      (show P ^ (normalizedFactors d).count P ∣ powPart d from
        Finset.dvd_prod_of_mem (fun Q ↦ Q ^ (normalizedFactors d).count Q) hmem)
  have hdeg := Polynomial.natDegree_le_of_dvd hP2_dvd_pow (powPart_monic d).ne_zero
  rwa [Polynomial.natDegree_pow] at hdeg

set_option maxHeartbeats 4000000 in
/-- Elementary polynomial-vs-exponential absorption: for `q > 1` and `c > 0`,
`(D + 1) * q ^ (-c * D)` is uniformly bounded over all `D : ℕ`. -/
lemma exists_poly_exp_bound {q c : ℝ} (hq : 1 < q) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, (D + 1 : ℝ) * q ^ (-c * (D : ℝ)) ≤ C := by
  have hq0 : 0 < q := by linarith
  have hlog : 0 < Real.log q := Real.log_pos hq
  set α : ℝ := c * Real.log q
  have hα : 0 < α := mul_pos hc hlog
  refine ⟨1 + 1 / α, by positivity, fun D ↦ ?_⟩
  have hpow : q ^ (-c * (D : ℝ)) = (Real.exp (α * (D : ℝ)))⁻¹ := by
    rw [Real.rpow_def_of_pos hq0, ← Real.exp_neg]
    congr 1; dsimp [α]; ring
  have hexp_pos : 0 < Real.exp (α * (D : ℝ)) := Real.exp_pos _
  have hlin : α * (D : ℝ) + 1 ≤ Real.exp (α * (D : ℝ)) := Real.add_one_le_exp (α * (D : ℝ))
  have hnum : (D : ℝ) + 1 ≤ (1 + 1 / α) * (α * (D : ℝ) + 1) := by
    have hmul : (1 + 1 / α) * (α * (D : ℝ) + 1) = α * (D : ℝ) + 1 + (D : ℝ) + 1 / α := by
      field_simp [hα.ne']; ring
    have hnn1 : 0 ≤ α * (D : ℝ) := by positivity
    have hnn2 : 0 ≤ 1 / α := by positivity
    linarith
  have hle : (D : ℝ) + 1 ≤ (1 + 1 / α) * Real.exp (α * (D : ℝ)) :=
    hnum.trans (mul_le_mul_of_nonneg_left hlin (by positivity))
  rw [hpow]
  calc ((D : ℝ) + 1) * (Real.exp (α * (D : ℝ)))⁻¹
      ≤ ((1 + 1 / α) * Real.exp (α * (D : ℝ))) * (Real.exp (α * (D : ℝ)))⁻¹ :=
        mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hexp_pos.le)
    _ = 1 + 1 / α := by rw [mul_assoc, mul_inv_cancel₀ hexp_pos.ne', mul_one]

set_option maxHeartbeats 4000000 in
/-- Absorption of `((n : ℝ) + 1) ^ k * q ^ (-c * n)` into a constant for `q > 1`, `c > 0`. -/
lemma exists_poly_pow_exp_bound {q c : ℝ} (hq : 1 < q) (hc : 0 < c) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ k * q ^ (-c * (n : ℝ)) ≤ C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, zero_lt_one, fun n ↦ ?_⟩
    rw [pow_zero, one_mul]
    have hle : -c * (n : ℝ) ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc q ^ (-c * (n : ℝ)) ≤ q ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hq.le hle
      _ = 1 := Real.rpow_zero q
  · have hck : 0 < c / (k : ℝ) := div_pos hc (by exact_mod_cast hk)
    obtain ⟨C₀, hC₀, hB⟩ := exists_poly_exp_bound hq hck
    refine ⟨C₀ ^ k, pow_pos hC₀ k, fun n ↦ ?_⟩
    have hq0 : 0 < q := by linarith
    have hpow_eq : (q ^ (-(c / (k : ℝ)) * (n : ℝ))) ^ k = q ^ (-c * (n : ℝ)) := by
      rw [← Real.rpow_natCast (q ^ (-(c / (k : ℝ)) * (n : ℝ))) k, ← Real.rpow_mul hq0.le]
      congr 1
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp [hk0]
    calc ((n : ℝ) + 1) ^ k * q ^ (-c * (n : ℝ))
        = (((n : ℝ) + 1) * q ^ (-(c / (k : ℝ)) * (n : ℝ))) ^ k := by rw [mul_pow, hpow_eq]
      _ ≤ C₀ ^ k := pow_le_pow_left₀ (by positivity) (hB n) k

set_option maxHeartbeats 4000000 in
/-- Evaluating `(Polynomial.degreeLTEquiv F D).symm v` at `b` in an extension `L`. -/
lemma eval₂_degreeLTEquiv_symm {F L : Type*} [Field F] [Field L] (ι : F →+* L)
    {D : ℕ} (v : Fin D → F) (b : L) :
    ((Polynomial.degreeLTEquiv F D).symm v : F[X]).eval₂ ι b =
      ∑ i : Fin D, ι (v i) * b ^ (i : ℕ) := by
  set p : F[X] := ((Polynomial.degreeLTEquiv F D).symm v : F[X])
  have hp_deg : p.degree < (D : ℕ) :=
    Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F D).symm v).2
  rcases Nat.eq_zero_or_pos D with rfl | hDpos
  · have hp0 : p = 0 := by
      by_contra hne
      rw [Polynomial.degree_eq_natDegree hne] at hp_deg
      exact absurd (WithBot.coe_lt_coe.mp hp_deg) (Nat.not_lt_zero _)
    simp [hp0]
  have hp_coeff : ∀ i : Fin D, p.coeff (i : ℕ) = v i := fun i ↦ by
    have h := congrFun ((Polynomial.degreeLTEquiv F D).apply_symm_apply v) i
    simpa [p, Polynomial.degreeLTEquiv] using h
  rw [Polynomial.eval₂_eq_sum_range' (n := D)]
  · rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ι (p.coeff k) * b ^ k) D]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hp_coeff i]
  · by_cases hp0 : p = 0
    · rw [hp0, Polynomial.natDegree_zero]; exact hDpos
    · rw [Polynomial.degree_eq_natDegree hp0] at hp_deg
      exact WithBot.coe_lt_coe.mp hp_deg

set_option maxHeartbeats 4000000 in
lemma two_rpow_eq_card_rpow {F : Type*} [Field F] [Fintype F] {a : ℕ}
    (hcard : Fintype.card F = 2 ^ a) (ha : 1 ≤ a) (x : ℝ) :
    (2 : ℝ) ^ x = (Fintype.card F : ℝ) ^ (x / (a : ℝ)) := by
  have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (show a ≠ 0 by omega)
  have hcardR : (Fintype.card F : ℝ) = (2 : ℝ) ^ (a : ℝ) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  rw [hcardR, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp [ha_ne]

set_option maxHeartbeats 4000000 in
lemma rpow_eq_card_rpow_logb {F : Type*} [Field F] [Fintype F] {a : ℕ}
    (hcard : Fintype.card F = 2 ^ a) (ha : 1 ≤ a) {y : ℝ} (hy : 0 < y) (D : ℕ) :
    y ^ D = (Fintype.card F : ℝ) ^ ((D : ℝ) * Real.logb 2 y / (a : ℝ)) := by
  have h1 : y = (2 : ℝ) ^ (Real.logb 2 y) :=
    (Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hy).symm
  calc y ^ D
      = ((2 : ℝ) ^ (Real.logb 2 y)) ^ ((D : ℕ) : ℝ) := by rw [Real.rpow_natCast, ← h1]
    _ = (2 : ℝ) ^ ((D : ℝ) * Real.logb 2 y) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
    _ = (Fintype.card F : ℝ) ^ ((D : ℝ) * Real.logb 2 y / (a : ℝ)) :=
        two_rpow_eq_card_rpow hcard ha _


end ChowlaAndTwinPrimeOverFqT
end

/- FarRaw -/
section
/-
Adapted from Zach Conn, char2-chowla-twin-primes, db019c0,
lean/New/TwinPrimes/Assembly.lean. Copyright (c) 2026 Zach Conn, Apache-2.0.
For the source notices see SignBStatements.lean. License in the repository LICENSE.
Split into modules, updated for the pinned compiler and library, and adapted
to estimates uniform in the nonzero polynomial shift.
-/

namespace ChowlaAndTwinPrimeOverFqT

open Polynomial UniqueFactorizationMonoid
open scoped Classical Polynomial

set_option maxHeartbeats 4000000 in
/-- Uncoprime quadruple set for `region4BTerm`: `(a, b, c, d)` with `a * b + h = c * d`,
`deg a = n - d_b`, `deg b = d_b`, `deg c = n - d_d`, `deg d = d_d`. -/
def rawQuads (F : Type*) [Field F] (h : F[X]) (n d_b d_d : ℕ) :
    Set (F[X] × F[X] × F[X] × F[X]) :=
  {q | q.1 ∈ monicOfDegree F (n - d_b) ∧
       q.2.1 ∈ monicOfDegree F d_b ∧
       q.2.2.1 ∈ monicOfDegree F (n - d_d) ∧
       q.2.2.2 ∈ monicOfDegree F d_d ∧
       q.1 * q.2.1 + h = q.2.2.1 * q.2.2.2}

set_option maxHeartbeats 4000000 in
lemma rawQuads_finite (F : Type*) [Field F] [Finite F] (h : F[X]) (n d_b d_d : ℕ) :
    (rawQuads F h n d_b d_d).Finite :=
  ((monicOfDegree_finite (n - d_b)).prod
    ((monicOfDegree_finite d_b).prod
      ((monicOfDegree_finite (n - d_d)).prod (monicOfDegree_finite d_d)))).subset
    fun _ hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1⟩

set_option maxHeartbeats 4000000 in
/-- The weighted Möbius sum over `rawQuads F h n d_b d_d`. -/
noncomputable def rawQuadSum (F : Type*) [Field F] [Finite F] (h : F[X]) (n d_b d_d : ℕ) : ℤ :=
  ∑ q ∈ (rawQuads_finite F h n d_b d_d).toFinset, moebius q.1 * moebius q.2.2.1

set_option maxHeartbeats 4000000 in
/-- Characteristic-2 symmetry `(a, b, c, d) ↦ (c, d, a, b)` for `rawQuadSum`. -/
lemma rawQuadSum_symm {F : Type*} [Field F] [Finite F] [CharP F 2]
    (h : F[X]) (n d_b d_d : ℕ) :
    rawQuadSum F h n d_b d_d = rawQuadSum F h n d_d d_b := by
  unfold rawQuadSum
  refine Finset.sum_nbij (fun q ↦ (q.2.2.1, q.2.2.2, q.1, q.2.1)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b, c, d⟩ hq
    rw [Set.Finite.mem_toFinset] at hq ⊢
    refine ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, ?_⟩
    have heq : a * b + h = c * d := hq.2.2.2.2
    rw [← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · rintro ⟨a₁, b₁, c₁, d₁⟩ _ ⟨a₂, b₂, c₂, d₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq; rfl
  · rintro ⟨c, d, a, b⟩ hq
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hq
    refine ⟨(a, b, c, d), ?_, rfl⟩
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    refine ⟨hq.2.2.1, hq.2.2.2.1, hq.1, hq.2.1, ?_⟩
    have heq : c * d + h = a * b := hq.2.2.2.2
    rw [← heq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · intro q _; exact mul_comm _ _

set_option maxHeartbeats 4000000 in
/-- Exact rewrite of `region4BTerm L n h` as a double sum of `rawQuadSum` over `d_b, d_d < n - L`
with `d_b + d_d < n`. -/
lemma region4BTerm_eq_sum_rawQuads {F : Type*} [Field F] [Finite F]
    {L n : ℕ} {h : F[X]} (hL : L < n) (hh_deg : h.degree < (n : WithBot ℕ)) :
    region4BTerm (F := F) L n h =
      ∑ d_b ∈ Finset.range (n - L),
        ∑ d_d ∈ Finset.range (n - L),
          if d_b + d_d < n then (d_b : ℤ) * (d_d : ℤ) * rawQuadSum F h n d_b d_d else 0 := by
  -- Flatten LHS to a single sigma sum over `⟨⟨f, a⟩, c⟩`.
  let M_n := (monicOfDegree_finite (F := F) n).toFinset
  let LHS_idx := (M_n.sigma fun f ↦ (monicDivisors f).filter (fun a ↦ L < a.natDegree)).sigma
    fun fa ↦ (monicDivisors (fa.1 + h)).filter (fun c ↦ L < c.natDegree ∧ n < fa.2.natDegree + c.natDegree)
  have hLHS : region4BTerm (F := F) L n h =
      ∑ x ∈ LHS_idx,
        moebius x.1.2 * ((x.1.1 / x.1.2).natDegree : ℤ) *
          (moebius x.2 * (((x.1.1 + h) / x.2).natDegree : ℤ)) := by
    unfold region4BTerm
    rw [Finset.sum_sigma, Finset.sum_sigma]
  -- Flatten RHS to a single sigma sum over `⟨(d_b, d_d), (a, b, c, d)⟩`.
  let Pairs := (Finset.range (n - L) ×ˢ Finset.range (n - L)).filter (fun p ↦ p.1 + p.2 < n)
  let RHS_idx := Pairs.sigma fun p ↦ (rawQuads_finite F h n p.1 p.2).toFinset
  have hRHS :
      (∑ d_b ∈ Finset.range (n - L),
        ∑ d_d ∈ Finset.range (n - L),
          if d_b + d_d < n then (d_b : ℤ) * (d_d : ℤ) * rawQuadSum F h n d_b d_d else 0) =
      ∑ y ∈ RHS_idx, (y.1.1 : ℤ) * (y.1.2 : ℤ) * (moebius y.2.1 * moebius y.2.2.2.1) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    unfold rawQuadSum; rw [Finset.mul_sum]
  rw [hLHS, hRHS]
  refine Finset.sum_nbij
    (fun x ↦ ⟨((x.1.1 / x.1.2).natDegree, ((x.1.1 + h) / x.2).natDegree),
      (x.1.2, x.1.1 / x.1.2, x.2, (x.1.1 + h) / x.2)⟩)
    ?_ ?_ ?_ ?_
  · rintro ⟨⟨f, a⟩, c⟩ hx
    simp only [LHS_idx, Finset.mem_sigma, M_n, Set.Finite.mem_toFinset, Finset.mem_filter] at hx
    obtain ⟨⟨hf, ha_div, ha_gt⟩, hc_div, hc_gt, hac_gt⟩ := hx
    have hfh_mem : f + h ∈ monicOfDegree F n := by
      have hdegf : f.degree = (n : WithBot ℕ) := by rw [Polynomial.degree_eq_natDegree hf.1.ne_zero, hf.2]
      have hlt : h.degree < f.degree := hh_deg.trans_eq hdegf.symm
      refine ⟨hf.1.add_of_left hlt, ?_⟩
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hf.2]
    obtain ⟨ha_mon, ha_dvd⟩ := (mem_monicDivisors hf.1.ne_zero).mp ha_div
    obtain ⟨hc_mon, hc_dvd⟩ := (mem_monicDivisors hfh_mem.1.ne_zero).mp hc_div
    have ha_le : a.natDegree ≤ n := hf.2 ▸ Polynomial.natDegree_le_of_dvd ha_dvd hf.1.ne_zero
    have hc_le : c.natDegree ≤ n := hfh_mem.2 ▸ Polynomial.natDegree_le_of_dvd hc_dvd hfh_mem.1.ne_zero
    have hb_deg : (f / a).natDegree = n - a.natDegree := by
      rw [natDegree_div_of_dvd hf.1.ne_zero ha_mon.ne_zero ha_dvd, hf.2]
    have hd_deg : ((f + h) / c).natDegree = n - c.natDegree := by
      rw [natDegree_div_of_dvd hfh_mem.1.ne_zero hc_mon.ne_zero hc_dvd, hfh_mem.2]
    have hb_mon : (f / a).Monic := monic_div_of_dvd hf.1 ha_mon ha_dvd
    have hd_mon : ((f + h) / c).Monic := monic_div_of_dvd hfh_mem.1 hc_mon hc_dvd
    have ha_eq : a * (f / a) = f := EuclideanDomain.mul_div_cancel' ha_mon.ne_zero ha_dvd
    have hc_eq : c * ((f + h) / c) = f + h := EuclideanDomain.mul_div_cancel' hc_mon.ne_zero hc_dvd
    simp only [RHS_idx, Pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Set.Finite.mem_toFinset, rawQuads, Set.mem_ofPred_eq]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩,
      ⟨ha_mon, by omega⟩, ⟨hb_mon, rfl⟩, ⟨hc_mon, by omega⟩, ⟨hd_mon, rfl⟩, ?_⟩
    rw [ha_eq, hc_eq]
  · rintro ⟨⟨f₁, a₁⟩, c₁⟩ h₁ ⟨⟨f₂, a₂⟩, c₂⟩ h₂ heq
    simp only [Finset.mem_coe, LHS_idx, Finset.mem_sigma, M_n, Set.Finite.mem_toFinset,
      Finset.mem_filter] at h₁ h₂
    have ha₁ := (mem_monicDivisors h₁.1.1.1.ne_zero).mp h₁.1.2.1
    have ha₂ := (mem_monicDivisors h₂.1.1.1.ne_zero).mp h₂.1.2.1
    have hq_eq : (a₁, f₁ / a₁, c₁, (f₁ + h) / c₁) = (a₂, f₂ / a₂, c₂, (f₂ + h) / c₂) := by
      simpa using (Sigma.mk.inj_iff.mp heq).2
    have ha_eq : a₁ = a₂ := congrArg Prod.fst hq_eq
    have hb_eq : f₁ / a₁ = f₂ / a₂ := congrArg (fun p ↦ p.2.1) hq_eq
    have hc_eq : c₁ = c₂ := congrArg (fun p ↦ p.2.2.1) hq_eq
    have hf_eq : f₁ = f₂ := by
      rw [← EuclideanDomain.mul_div_cancel' ha₁.1.ne_zero ha₁.2,
        ← EuclideanDomain.mul_div_cancel' ha₂.1.ne_zero ha₂.2, hb_eq, ha_eq]
    subst ha_eq hc_eq hf_eq; rfl
  · rintro ⟨⟨d_b, d_d⟩, ⟨a, b, c, d⟩⟩ hy
    simp only [Finset.mem_coe, RHS_idx, Pairs, Finset.mem_sigma, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Set.Finite.mem_toFinset, rawQuads, Set.mem_ofPred_eq] at hy
    obtain ⟨⟨⟨hdb_lt, hdd_lt⟩, hsum_lt⟩, ha, hb, hc, hd, heq⟩ := hy
    have hf_mem : a * b ∈ monicOfDegree F n := by
      refine ⟨ha.1.mul hb.1, ?_⟩
      rw [Polynomial.natDegree_mul ha.1.ne_zero hb.1.ne_zero, ha.2, hb.2]; omega
    have hfh_mem : a * b + h ∈ monicOfDegree F n := by
      rw [heq]; refine ⟨hc.1.mul hd.1, ?_⟩
      rw [Polynomial.natDegree_mul hc.1.ne_zero hd.1.ne_zero, hc.2, hd.2]; omega
    have hdiv_ab : a * b / a = b :=
      mul_left_cancel₀ ha.1.ne_zero (EuclideanDomain.mul_div_cancel' ha.1.ne_zero (dvd_mul_right a b))
    have hdiv_cd : (a * b + h) / c = d := by
      rw [heq]
      exact mul_left_cancel₀ hc.1.ne_zero (EuclideanDomain.mul_div_cancel' hc.1.ne_zero (dvd_mul_right c d))
    refine ⟨⟨⟨a * b, a⟩, c⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, LHS_idx, Finset.mem_sigma, M_n, Set.Finite.mem_toFinset,
        Finset.mem_filter]
      have ha2 := ha.2; have hc2 := hc.2
      refine ⟨⟨hf_mem, (mem_monicDivisors hf_mem.1.ne_zero).mpr ⟨ha.1, dvd_mul_right a b⟩, by omega⟩,
        (mem_monicDivisors hfh_mem.1.ne_zero).mpr ⟨hc.1, heq ▸ dvd_mul_right c d⟩, by omega, by omega⟩
    · refine Sigma.ext (Prod.ext (by dsimp only; rw [hdiv_ab, hb.2]) (by dsimp only; rw [hdiv_cd, hd.2])) ?_
      simp [hdiv_ab, hdiv_cd]
  · intro x _; dsimp only; ring

end ChowlaAndTwinPrimeOverFqT
end
