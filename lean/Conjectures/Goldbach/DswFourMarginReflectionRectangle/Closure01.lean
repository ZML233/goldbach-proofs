import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Basic
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.ExactIdentities
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Helpers
import Conjectures.Goldbach.DswFourMarginReflectionRectangle.Engine

/-
Copyright (c) 2026 Changlong Du. All rights reserved.
Released under the MIT License (adapted from 429349613/fq-char3-two-point-chowla,
commit d994ebab3f4e2baceafb299592dad49486b52fb1).
-/

open scoped BigOperators Classical Polynomial ComplexConjugate
open Polynomial Finset Filter UniqueFactorizationMonoid
open OddTwin OddTwin.ExactIdentities OddTwin.Char3SingleRowAndReflection OddTwin.Char3ReflectionEngine
open Cslib.NumberTheory

namespace OddTwin.Char3Prop26Closure
noncomputable section
variable {F : Type*} [Field F]

/-! ## Section 1: Polynomial Divisor, Smooth-Count, and Radical-Separated Ramanujan Bounds -/

section DivisorAndSmoothBounds

variable {F : Type*} [Field F]

/-- `normalizedFactors` of a prime power `p ^ k` for monic irreducible `p` is `replicate k p`. -/
theorem normalizedFactors_monic_irred_pow {p : F[X]} (hm : p.Monic) (hi : Irreducible p) (k : ℕ) :
    normalizedFactors (p ^ k) = Multiset.replicate k p := by
  rw [normalizedFactors_pow, normalizedFactors_irreducible hi, hm.normalize_eq_self,
    Multiset.nsmul_singleton]

/-- `normalizedFactors` count of a product of prime powers over a finset of monic irreducibles. -/
theorem normalizedFactors_prod_prime_pow_count {S : Finset F[X]}
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) (e : F[X] → ℕ) :
    (∏ p ∈ S, p ^ e p).Monic ∧
      ∀ q : F[X], (normalizedFactors (∏ p ∈ S, p ^ e p)).count q = if q ∈ S then e q else 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨by simp [monic_one], fun q => by simp⟩
  | @insert a S ha ih =>
    have haM : a.Monic := (hS a (mem_insert_self a S)).1
    have haI : Irreducible a := (hS a (mem_insert_self a S)).2
    have hS' : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp => hS p (mem_insert_of_mem hp)
    obtain ⟨hPm, hPc⟩ := ih hS'
    have hmulm : (a ^ e a * ∏ p ∈ S, p ^ e p).Monic := (haM.pow (e a)).mul hPm
    rw [Finset.prod_insert ha]
    refine ⟨hmulm, fun q => ?_⟩
    rw [normalizedFactors_mul (haM.pow (e a)).ne_zero hPm.ne_zero,
      normalizedFactors_monic_irred_pow haM haI (e a), Multiset.count_add,
      Multiset.count_replicate, hPc q]
    by_cases hqa : q = a
    · subst hqa
      simp [ha]
    · have hne : a ≠ q := fun h => hqa h.symm
      simp [hne, hqa]

/-- Any monic polynomial whose prime factors all lie in a finset `S` of monic irreducibles
equals `∏ p ∈ S, p ^ ((normalizedFactors d).count p)`. -/
theorem eq_prod_prime_pow_of_subset {S : Finset F[X]} (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p)
    {d : F[X]} (hd : d.Monic) (hsub : AsymmetricRough.factorSet d ⊆ S) :
    (∏ p ∈ S, p ^ (normalizedFactors d).count p) = d := by
  obtain ⟨hPm, hPc⟩ := normalizedFactors_prod_prime_pow_count hS (fun p => (normalizedFactors d).count p)
  have hnf : normalizedFactors (∏ p ∈ S, p ^ (normalizedFactors d).count p) = normalizedFactors d := by
    ext q
    rw [hPc q]
    by_cases hqS : q ∈ S
    · simp [hqS]
    · simp only [hqS, ite_false]
      symm
      exact Multiset.count_eq_zero_of_notMem fun hmem => hqS (hsub (Multiset.mem_toFinset.mpr hmem))
  have h1 := prod_normalizedFactors_eq hPm.ne_zero
  have h2 := prod_normalizedFactors_eq hd.ne_zero
  rw [hPm.normalize_eq_self, hnf] at h1
  rw [hd.normalize_eq_self] at h2
  exact h1.symm.trans h2

/-- Degree of a monic polynomial equals the multiplicity-weighted sum of degrees over any
superset `S` of its prime factors. -/
theorem natDegree_eq_sum_count_mul_natDegree {S : Finset F[X]}
    (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p) {d : F[X]} (hd : d.Monic)
    (hsub : AsymmetricRough.factorSet d ⊆ S) :
    d.natDegree = ∑ p ∈ S, (normalizedFactors d).count p * p.natDegree := by
  have hEq := eq_prod_prime_pow_of_subset hS hd hsub
  conv_lhs => rw [← hEq]
  rw [natDegree_prod_of_monic S (fun p => p ^ (normalizedFactors d).count p)
    (fun p hp => (hS p hp).1.pow _)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [(hS p hp).1.natDegree_pow]

/-- Exact multiplicative formula for the number of monic divisors of any nonzero polynomial:
`τ(f) = ∏_{p ∈ factorSet f} (v_p(f) + 1)`. -/
theorem card_monicDivisors_eq_prod {f : F[X]} (hf : f ≠ 0) :
    (monicDivisors f).card =
      ∏ p ∈ AsymmetricRough.factorSet f, ((normalizedFactors f).count p + 1) := by
  let S : Finset F[X] := AsymmetricRough.factorSet f
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf).mp hp
    ⟨h.2.1, h.1⟩
  let T : Finset (S → ℕ) :=
    Fintype.piFinset fun p : S => Finset.range ((normalizedFactors f).count p.1 + 1)
  have hTcard : T.card = ∏ p ∈ S, ((normalizedFactors f).count p + 1) := by
    rw [Fintype.card_piFinset]
    simp_rw [Finset.card_range]
    exact Finset.prod_coe_sort S (fun p => (normalizedFactors f).count p + 1)
  rw [← hTcard]
  refine Finset.card_bij
    (fun d _ => fun p : S => (normalizedFactors d).count p.1)
    (fun d hd => ?_) (fun d₁ hd₁ d₂ hd₂ hEq => ?_) (fun e he => ?_)
  · obtain ⟨hdm, hdf⟩ := (mem_monicDivisors_iff hf).mp hd
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hf).mp hdf
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Multiset.le_iff_count.mp hle p.1)
  · obtain ⟨hdm₁, hdf₁⟩ := (mem_monicDivisors_iff hf).mp hd₁
    obtain ⟨hdm₂, hdf₂⟩ := (mem_monicDivisors_iff hf).mp hd₂
    have hsub₁ : AsymmetricRough.factorSet d₁ ⊆ S := by
      intro p hp
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm₁.ne_zero hf).mp hdf₁
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
    have hsub₂ : AsymmetricRough.factorSet d₂ ⊆ S := by
      intro p hp
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hdm₂.ne_zero hf).mp hdf₂
      exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle (Multiset.mem_toFinset.mp hp))
    rw [← eq_prod_prime_pow_of_subset hS hdm₁ hsub₁, ← eq_prod_prime_pow_of_subset hS hdm₂ hsub₂]
    refine Finset.prod_congr rfl fun p hp => ?_
    exact congrArg (p ^ ·) (congrFun hEq ⟨p, hp⟩)
  · let eExt : F[X] → ℕ := fun p => if hp : p ∈ S then e ⟨p, hp⟩ else 0
    let d : F[X] := ∏ p ∈ S, p ^ eExt p
    obtain ⟨hdm, hdc⟩ := normalizedFactors_prod_prime_pow_count hS eExt
    have hmem : d ∈ monicDivisors f := by
      rw [mem_monicDivisors_iff hf]
      refine ⟨hdm, (dvd_iff_normalizedFactors_le_normalizedFactors hdm.ne_zero hf).mpr ?_⟩
      rw [Multiset.le_iff_count]
      intro q
      rw [hdc q]
      by_cases hq : q ∈ S
      · simp only [hq, ite_true, eExt, dite_eq_left hq]
        have hlt := Finset.mem_range.mp ((Fintype.mem_piFinset.mp he) ⟨q, hq⟩)
        dsimp only at hlt
        omega
      · simp [hq]
    refine ⟨d, hmem, ?_⟩
    funext p
    rw [hdc p.1, ite_eq_left p.2]
    simp [eExt, p.2]

/-- `2^{ω(f)} ≤ τ(f)` for every nonzero polynomial `f : F[X]`. -/
theorem two_pow_card_factorSet_le_card_monicDivisors {f : F[X]} (hf : f ≠ 0) :
    2 ^ (AsymmetricRough.factorSet f).card ≤ (monicDivisors f).card := by
  rw [card_monicDivisors_eq_prod hf, ← Finset.prod_const]
  gcongr with p hp
  have hpos : 0 < (normalizedFactors f).count p :=
    Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hp)
  omega

/-- Elementary bound `e + 1 ≤ 2 ^ e` for all `e : ℕ`. -/
theorem nat_succ_le_two_pow (e : ℕ) : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ e := one_le_pow₀ (by norm_num)
    linarith

/-- Elementary bound `e + 1 ≤ max 1 α⁻¹ * exp (α * e)` for all `α > 0` and `e : ℕ`. -/
theorem nat_succ_le_max_inv_mul_exp {α : ℝ} (hα : 0 < α) (e : ℕ) :
    (e : ℝ) + 1 ≤ max 1 α⁻¹ * Real.exp (α * (e : ℝ)) := by
  have hc1 : (1 : ℝ) ≤ max 1 α⁻¹ := le_max_left _ _
  have hca : α⁻¹ ≤ max 1 α⁻¹ := le_max_right _ _
  have he : (e : ℝ) ≤ max 1 α⁻¹ * (α * (e : ℝ)) := by
    calc
      (e : ℝ) = α⁻¹ * (α * (e : ℝ)) := by field_simp [hα.ne']
      _ ≤ max 1 α⁻¹ * (α * (e : ℝ)) :=
        mul_le_mul_of_nonneg_right hca (mul_nonneg hα.le (Nat.cast_nonneg e))
  have hlin : (e : ℝ) + 1 ≤ max 1 α⁻¹ * (α * (e : ℝ) + 1) := by nlinarith
  have hexp : α * (e : ℝ) + 1 ≤ Real.exp (α * (e : ℝ)) := Real.add_one_le_exp _
  exact hlin.trans (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
theorem finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (mem_insert_self a s)) (ih hfs hfgs)
      (Finset.prod_nonneg hfs) ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

/-- Helper: `normalizedFactors (normalize f) = normalizedFactors f` and same `natDegree`. -/
theorem normalizedFactors_and_natDegree_normalize {f : F[X]} (hf : f ≠ 0) :
    normalizedFactors (normalize f) = normalizedFactors f ∧
      (normalize f).natDegree = f.natDegree := by
  have hgm : (normalize f).Monic := Polynomial.monic_normalize hf
  have hassoc : Associated (normalize f) f := normalize_associated f
  have hnf : normalizedFactors (normalize f) = normalizedFactors f :=
    le_antisymm
      ((dvd_iff_normalizedFactors_le_normalizedFactors hgm.ne_zero hf).mp hassoc.dvd)
      ((dvd_iff_normalizedFactors_le_normalizedFactors hf hgm.ne_zero).mp hassoc.symm.dvd)
  have hdeg : (normalize f).natDegree = f.natDegree := by
    obtain ⟨u, hu⟩ := hassoc
    obtain ⟨c, hcU, hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
    have hfu : normalize f * C c = f := by simpa [hc] using hu
    conv_rhs => rw [← hfu]
    rw [natDegree_mul_C hcU.ne_zero]
  exact ⟨hnf, hdeg⟩

/-- **Polynomial Divisor Bound `τ(f) ≪_{q,ε} q^{ε deg f}` (Unconditional over ALL finite fields)**:
For every finite field `F` and every `ε > 0`, there exists `C > 0` (depending only on `|F|` and `ε`)
such that for EVERY nonzero polynomial `f : F[X]`, `τ(f) ≤ C * |F|^(ε * deg f)`. -/
theorem card_monicDivisors_le_rpow [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : F[X], f ≠ 0 →
      ((monicDivisors f).card : ℝ) ≤ C * (Fintype.card F : ℝ) ^ (ε * (f.natDegree : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let α : ℝ := ε * Real.log q
  have hα : 0 < α := mul_pos hε hlogq
  let D : ℕ := Nat.ceil (Real.log 2 / α) + 1
  have hDpos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have h2le : (2 : ℝ) ≤ q ^ (ε * (D : ℝ)) := by
    have hceil : Real.log 2 / α ≤ (D : ℝ) := by
      have hc := Nat.le_ceil (Real.log 2 / α)
      have hle : (Nat.ceil (Real.log 2 / α) : ℝ) ≤ (D : ℝ) := by
        exact_mod_cast Nat.le_succ _
      exact hc.trans hle
    have hlog2 : Real.log 2 ≤ α * (D : ℝ) := by
      have h := (div_le_iff₀ hα).mp hceil
      linarith
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (α * (D : ℝ)) := Real.exp_le_exp.mpr hlog2
      _ = q ^ (ε * (D : ℝ)) := by
        rw [Real.rpow_def_of_pos hq0]
        congr 1
        dsimp only [α]
        ring
  let c₀ : ℝ := max 1 α⁻¹
  have hc₀1 : 1 ≤ c₀ := le_max_left _ _
  have hc₀pos : 0 < c₀ := lt_of_lt_of_le zero_lt_one hc₀1
  let Nsmall : ℕ := (AsymmetricRough.smallPrimes (F := F) (D - 1)).card
  refine ⟨c₀ ^ Nsmall, pow_pos hc₀pos _, fun f hf => ?_⟩
  let S : Finset F[X] := AsymmetricRough.factorSet f
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hf).mp hp
    ⟨h.2.1, h.1⟩
  let Ssmall : Finset F[X] := S.filter fun p => p.natDegree < D
  let Sbig : Finset F[X] := S.filter fun p => ¬ p.natDegree < D
  have hcard_small : Ssmall.card ≤ Nsmall := by
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpm, hpi⟩ := hS p hpS
    exact AsymmetricRough.mem_smallPrimes.mpr ⟨hpm, hpi, by omega⟩
  have hpart : S = Ssmall ∪ Sbig := (Finset.filter_union_filter_not_eq _ S).symm
  have hdisj : Disjoint Ssmall Sbig := Finset.disjoint_filter_filter_not S S _
  have hsmall_pt : ∀ p ∈ Ssmall,
      (((normalizedFactors f).count p + 1 : ℕ) : ℝ) ≤
        c₀ * q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    have hpdeg : 1 ≤ p.natDegree := (hS p hpS).2.natDegree_pos
    have hstep := nat_succ_le_max_inv_mul_exp hα ((normalizedFactors f).count p)
    have hexp_eq : Real.exp (α * ((normalizedFactors f).count p : ℝ)) =
        q ^ (ε * ((normalizedFactors f).count p : ℝ)) := by
      rw [Real.rpow_def_of_pos hq0]
      congr 1; dsimp only [α]; ring
    rw [hexp_eq] at hstep
    have hmono : q ^ (ε * ((normalizedFactors f).count p : ℝ)) ≤
        q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
      have hmul_le : (normalizedFactors f).count p ≤ (normalizedFactors f).count p * p.natDegree :=
        Nat.le_mul_of_pos_right _ hpdeg
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hmul_le) hε.le
    have hfin := hstep.trans (mul_le_mul_of_nonneg_left hmono hc₀pos.le)
    simpa only [Nat.cast_add, Nat.cast_one] using hfin
  have hbig_pt : ∀ p ∈ Sbig,
      (((normalizedFactors f).count p + 1 : ℕ) : ℝ) ≤
        q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
    intro p hp
    have hpD : D ≤ p.natDegree := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have h2p : (2 : ℝ) ≤ q ^ (ε * (p.natDegree : ℝ)) :=
      h2le.trans (Real.rpow_le_rpow_of_exponent_le hq1.le
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hpD) hε.le))
    have h1 := nat_succ_le_two_pow ((normalizedFactors f).count p)
    have h2 : (2 : ℝ) ^ ((normalizedFactors f).count p) ≤
        (q ^ (ε * (p.natDegree : ℝ))) ^ ((normalizedFactors f).count p) :=
      pow_le_pow_left₀ (by norm_num) h2p _
    have h3 : (q ^ (ε * (p.natDegree : ℝ))) ^ ((normalizedFactors f).count p) =
        q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, Nat.cast_mul]
      congr 1; ring
    simpa only [Nat.cast_add, Nat.cast_one] using h1.trans (h2.trans_eq h3)
  have hdeg_sum : (∑ p ∈ S, (normalizedFactors f).count p * p.natDegree) = f.natDegree := by
    let g := normalize f
    have hgm : g.Monic := Polynomial.monic_normalize hf
    obtain ⟨hgnf, hgdeg⟩ := normalizedFactors_and_natDegree_normalize hf
    have hsub : AsymmetricRough.factorSet g ⊆ S := by
      intro p hp
      unfold AsymmetricRough.factorSet at hp
      rwa [hgnf] at hp
    have hEq := natDegree_eq_sum_count_mul_natDegree hS hgm hsub
    rw [hgdeg, hgnf] at hEq
    exact hEq.symm
  rw [card_monicDivisors_eq_prod hf, Nat.cast_prod]
  change (∏ p ∈ S, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)) ≤ c₀ ^ Nsmall * q ^ (ε * (f.natDegree : ℝ))
  rw [hpart, Finset.prod_union hdisj]
  have hPsmall :
      (∏ p ∈ Ssmall, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)) ≤
        c₀ ^ Ssmall.card *
          ∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
    calc
      ∏ p ∈ Ssmall, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)
        ≤ ∏ p ∈ Ssmall, (c₀ * q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) :=
          finset_prod_le_prod_real Ssmall _ _ (fun _ _ => by positivity) hsmall_pt
      _ = c₀ ^ Ssmall.card *
            ∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hPbig :
      (∏ p ∈ Sbig, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)) ≤
        ∏ p ∈ Sbig, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) :=
    finset_prod_le_prod_real Sbig _ _ (fun _ _ => by positivity) hbig_pt
  have hc_mono : c₀ ^ Ssmall.card ≤ c₀ ^ Nsmall := pow_le_pow_right₀ hc₀1 hcard_small
  have hprod_rpow :
      (∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) *
      (∏ p ∈ Sbig, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) =
        q ^ (ε * (f.natDegree : ℝ)) := by
    rw [← Finset.prod_union hdisj, ← hpart, ← Real.rpow_sum_of_pos hq0, ← Finset.mul_sum,
      ← Nat.cast_sum, hdeg_sum]
  calc
    (∏ p ∈ Ssmall, (((normalizedFactors f).count p + 1 : ℕ) : ℝ)) *
        (∏ p ∈ Sbig, (((normalizedFactors f).count p + 1 : ℕ) : ℝ))
      ≤ (c₀ ^ Ssmall.card *
          ∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) *
          ∏ p ∈ Sbig, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)) :=
        mul_le_mul hPsmall hPbig (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = c₀ ^ Ssmall.card *
          ((∏ p ∈ Ssmall, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ))) *
           (∏ p ∈ Sbig, q ^ (ε * (((normalizedFactors f).count p * p.natDegree : ℕ) : ℝ)))) := by ring
    _ = c₀ ^ Ssmall.card * q ^ (ε * (f.natDegree : ℝ)) := by rw [hprod_rpow]
    _ ≤ c₀ ^ Nsmall * q ^ (ε * (f.natDegree : ℝ)) :=
        mul_le_mul_of_nonneg_right hc_mono (Real.rpow_nonneg hq0.le _)

/-- Geometric-series upper bound: for `0 ≤ r < 1` and any `K : ℕ`,
`∑_{j ∈ range (K + 1)} r ^ j ≤ (1 - r)⁻¹`. -/
theorem sum_geom_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    (∑ j ∈ range (K + 1), r ^ j) ≤ (1 - r)⁻¹ := by
  have hsub : 0 < 1 - r := by linarith
  have hgeom : (∑ j ∈ range (K + 1), r ^ j) * (1 - r) = 1 - r ^ (K + 1) := by
    have h := geom_sum_mul r (K + 1)
    linarith
  have h1 : (∑ j ∈ range (K + 1), r ^ j) * (1 - r) ≤ 1 := by
    rw [hgeom]
    have : 0 ≤ r ^ (K + 1) := pow_nonneg hr0 _
    linarith
  have h2 := (le_div_iff₀ hsub).mpr h1
  simpa only [one_div] using h2

/-- Inductive Euler-product Rankin bound for polynomials whose prime factors lie in a finset `S`
of monic irreducibles. -/
theorem sum_subset_smooth_mul_pow_le_euler [Fintype F]
    (S : Finset F[X]) (hS : ∀ p ∈ S, p.Monic ∧ Irreducible p)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (K : ℕ) :
    (∑ i ∈ range (K + 1), z ^ i *
        (((Finset.univ : Finset (M F i)).filter
          (fun s => AsymmetricRough.factorSet s.val ⊆ S)).card : ℝ)) ≤
      ∏ p ∈ S, (1 - z ^ p.natDegree)⁻¹ := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_range_succ']
    have hrest :
        (∑ i ∈ range K, z ^ (i + 1) *
          (((Finset.univ : Finset (M F (i + 1))).filter
            (fun s => AsymmetricRough.factorSet s.val ⊆ ∅)).card : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hempty : ((Finset.univ : Finset (M F (i + 1))).filter
          (fun s => AsymmetricRough.factorSet s.val ⊆ ∅)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro s _ hsub
        have hs1 : s.val = 1 := by
          have h := eq_prod_prime_pow_of_subset (S := ∅) (fun _ h => absurd h (Finset.notMem_empty _))
            s.2.1 hsub
          simpa using h.symm
        have hdeg := s.2.2
        rw [hs1, natDegree_one] at hdeg
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    rw [hrest, zero_add, pow_zero, one_mul]
    have h0 : ((Finset.univ : Finset (M F 0)).filter
        (fun s => AsymmetricRough.factorSet s.val ⊆ ∅)).card ≤ 1 := by
      calc
        ((Finset.univ : Finset (M F 0)).filter _).card ≤ Fintype.card (M F 0) :=
          Finset.card_le_univ _
        _ = 1 := by rw [card_M, pow_zero]
    exact_mod_cast h0
  | @insert a S ha ih =>
    have haM : a.Monic := (hS a (mem_insert_self a S)).1
    have haI : Irreducible a := (hS a (mem_insert_self a S)).2
    have haDegPos : 1 ≤ a.natDegree := haI.natDegree_pos
    have hS' : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp => hS p (mem_insert_of_mem hp)
    let cnt (U : Finset F[X]) (i : ℕ) : ℕ :=
      ((Finset.univ : Finset (M F i)).filter (fun s => AsymmetricRough.factorSet s.val ⊆ U)).card
    have hconv : ∀ i : ℕ,
        cnt (insert a S) i ≤
          ∑ e ∈ range (i + 1), if e * a.natDegree ≤ i then cnt S (i - e * a.natDegree) else 0 := by
      intro i
      let A := (Finset.univ : Finset (M F i)).filter (fun s => AsymmetricRough.factorSet s.val ⊆ insert a S)
      let B (e : ℕ) : Finset (M F i) := A.filter fun s => (normalizedFactors s.val).count a = e
      have hpart : A.card = ∑ e ∈ range (i + 1), (B e).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext s
          simp only [Finset.mem_biUnion, Finset.mem_range, B, Finset.mem_filter]
          constructor
          · intro hs
            refine ⟨(normalizedFactors s.val).count a, ?_, hs, rfl⟩
            have hle1 : (normalizedFactors s.val).count a ≤ (normalizedFactors s.val).count a * a.natDegree :=
              Nat.le_mul_of_pos_right _ haDegPos
            have hdeg := natDegree_eq_sum_count_mul_natDegree hS s.2.1 (Finset.mem_filter.mp hs).2
            have hle2 : (normalizedFactors s.val).count a * a.natDegree ≤ s.val.natDegree := by
              rw [hdeg]
              exact Finset.single_le_sum (f := fun p => (normalizedFactors s.val).count p * p.natDegree)
                (fun _ _ => Nat.zero_le _) (mem_insert_self a S)
            have hsd : s.val.natDegree = i := s.2.2
            omega
          · rintro ⟨_, _, hs, _⟩; exact hs
        · intro e₁ _ e₂ _ hne
          change Disjoint (B e₁) (B e₂)
          rw [Finset.disjoint_left]
          intro s hs₁ hs₂
          exact hne ((Finset.mem_filter.mp hs₁).2.symm.trans (Finset.mem_filter.mp hs₂).2)
      change A.card ≤ _
      rw [hpart]
      refine Finset.sum_le_sum fun e _ => ?_
      by_cases hle : e * a.natDegree ≤ i
      · rw [ite_eq_left hle]
        let f : M F i → M F (i - e * a.natDegree) := fun s =>
          if h : a ^ e ∣ s.val then
            have hqm : (s.val / a ^ e).Monic := (haM.pow e).of_mul_monic_left
              ((EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero h).symm ▸ s.2.1)
            have hqdeg : (s.val / a ^ e).natDegree = i - e * a.natDegree := by
              have hm := congrArg Polynomial.natDegree
                (EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero h)
              rw [(haM.pow e).natDegree_mul hqm, haM.natDegree_pow, s.2.2] at hm
              omega
            ⟨s.val / a ^ e, hqm, hqdeg⟩
          else ⟨X ^ (i - e * a.natDegree), monic_X_pow _, natDegree_X_pow _⟩
        refine Finset.card_le_card_of_injOn f (fun s hs => ?_) (fun s₁ hs₁ s₂ hs₂ hEq => ?_)
        · obtain ⟨hsA, hcnt⟩ := Finset.mem_filter.mp hs
          have hsub := (Finset.mem_filter.mp hsA).2
          have hdvd : a ^ e ∣ s.val := by
            refine (dvd_iff_normalizedFactors_le_normalizedFactors (haM.pow e).ne_zero s.2.1.ne_zero).mpr ?_
            rw [normalizedFactors_monic_irred_pow haM haI e, Multiset.le_iff_count]
            intro q
            rw [Multiset.count_replicate]
            split_ifs with hqa
            · subst hqa; exact hcnt.ge
            · exact Nat.zero_le _
          have hmul : a ^ e * (s.val / a ^ e) = s.val :=
            EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero hdvd
          have hqm : (s.val / a ^ e).Monic := (haM.pow e).of_mul_monic_left (hmul.symm ▸ s.2.1)
          dsimp only [f]
          rw [dite_eq_left hdvd]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp => ?_⟩
          have hp_mem : p ∈ normalizedFactors (s.val / a ^ e) := Multiset.mem_toFinset.mp hp
          have hnf : normalizedFactors s.val = Multiset.replicate e a + normalizedFactors (s.val / a ^ e) := by
            conv_lhs => rw [← hmul]
            rw [normalizedFactors_mul (haM.pow e).ne_zero hqm.ne_zero,
              normalizedFactors_monic_irred_pow haM haI e]
          have hp_in_s : p ∈ AsymmetricRough.factorSet s.val :=
            Multiset.mem_toFinset.mpr (hnf ▸ Multiset.mem_add.mpr (Or.inr hp_mem))
          rcases Finset.mem_insert.mp (hsub hp_in_s) with hpa | hpS
          · exfalso
            subst hpa
            have hcnt' := congrArg (Multiset.count p) hnf
            rw [hcnt, Multiset.count_add, Multiset.count_replicate_self] at hcnt'
            have hpos : 0 < (normalizedFactors (s.val / p ^ e)).count p :=
              Multiset.count_pos.mpr hp_mem
            omega
          · exact hpS
        · obtain ⟨_, hcnt₁⟩ := Finset.mem_filter.mp hs₁
          obtain ⟨_, hcnt₂⟩ := Finset.mem_filter.mp hs₂
          have hdvd₁ : a ^ e ∣ s₁.val :=
            (dvd_iff_normalizedFactors_le_normalizedFactors (haM.pow e).ne_zero s₁.2.1.ne_zero).mpr <| by
              rw [normalizedFactors_monic_irred_pow haM haI e, Multiset.le_iff_count]
              intro q; rw [Multiset.count_replicate]; split_ifs with hqa
              · subst hqa; exact hcnt₁.ge
              · exact Nat.zero_le _
          have hdvd₂ : a ^ e ∣ s₂.val :=
            (dvd_iff_normalizedFactors_le_normalizedFactors (haM.pow e).ne_zero s₂.2.1.ne_zero).mpr <| by
              rw [normalizedFactors_monic_irred_pow haM haI e, Multiset.le_iff_count]
              intro q; rw [Multiset.count_replicate]; split_ifs with hqa
              · subst hqa; exact hcnt₂.ge
              · exact Nat.zero_le _
          dsimp only [f] at hEq
          rw [dite_eq_left hdvd₁, dite_eq_left hdvd₂] at hEq
          have hval : s₁.val / a ^ e = s₂.val / a ^ e := congrArg Subtype.val hEq
          apply Subtype.ext
          rw [← EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero hdvd₁,
            ← EuclideanDomain.mul_div_cancel' (haM.pow e).ne_zero hdvd₂, hval]
      · rw [ite_eq_right hle]
        have hempty : B e = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hsA hcnt
          have hdeg := natDegree_eq_sum_count_mul_natDegree hS s.2.1 (Finset.mem_filter.mp hsA).2
          have hle2 : (normalizedFactors s.val).count a * a.natDegree ≤ s.val.natDegree := by
            rw [hdeg]
            exact Finset.single_le_sum (f := fun p => (normalizedFactors s.val).count p * p.natDegree)
              (fun _ _ => Nat.zero_le _) (mem_insert_self a S)
          rw [s.2.2, hcnt] at hle2
          exact hle hle2
        rw [hempty, Finset.card_empty]
    have hsplit :
        (∑ i ∈ range (K + 1), z ^ i * (cnt (insert a S) i : ℝ)) ≤
          (∑ e ∈ range (K + 1), (z ^ a.natDegree) ^ e) *
            (∑ j ∈ range (K + 1), z ^ j * (cnt S j : ℝ)) := by
      have h1 :
          (∑ i ∈ range (K + 1), z ^ i * (cnt (insert a S) i : ℝ)) ≤
            ∑ i ∈ range (K + 1), ∑ e ∈ range (K + 1),
              if e * a.natDegree ≤ i then z ^ i * (cnt S (i - e * a.natDegree) : ℝ) else 0 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hile : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hc : (cnt (insert a S) i : ℝ) ≤
            ∑ e ∈ range (i + 1), if e * a.natDegree ≤ i then (cnt S (i - e * a.natDegree) : ℝ) else 0 := by
          have hnat := hconv i
          have hcast : (cnt (insert a S) i : ℝ) ≤
              ((∑ e ∈ range (i + 1), if e * a.natDegree ≤ i then cnt S (i - e * a.natDegree) else 0 : ℕ) : ℝ) := by
            exact_mod_cast hnat
          refine hcast.trans_eq ?_
          rw [Nat.cast_sum]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
        refine (mul_le_mul_of_nonneg_left hc (pow_nonneg hz0.le i)).trans ?_
        rw [Finset.mul_sum]
        have hsub : range (i + 1) ⊆ range (K + 1) := Finset.range_mono (by omega)
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> positivity).trans_eq' ?_
        refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
      refine h1.trans ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [Finset.mul_sum]
      let g : ℕ → ℝ := fun j => (z ^ a.natDegree) ^ e * (z ^ j * (cnt S j : ℝ))
      have hrew :
          (∑ i ∈ range (K + 1), if e * a.natDegree ≤ i then z ^ i * (cnt S (i - e * a.natDegree) : ℝ) else 0) =
            ∑ j ∈ (range (K + 1)).filter (fun j => j + e * a.natDegree ≤ K), g j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_nbij' (fun i => i - e * a.natDegree) (fun j => j + e * a.natDegree)
          (fun i hi => by
            obtain ⟨hiK, hle⟩ := Finset.mem_filter.mp hi
            have := mem_range.mp hiK
            exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
          (fun j hj => by
            obtain ⟨_, hle⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩)
          (fun i hi => by
            obtain ⟨_, hle⟩ := Finset.mem_filter.mp hi; omega)
          (fun j _ => by omega)
          (fun i hi => ?_)
        obtain ⟨_, hle⟩ := Finset.mem_filter.mp hi
        dsimp only [g]
        rw [← pow_mul, ← mul_assoc, ← pow_add, mul_comm a.natDegree e, Nat.add_sub_of_le hle]
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by
        dsimp only [g]; positivity
    rw [Finset.prod_insert ha]
    have haDegNe : a.natDegree ≠ 0 := by omega
    refine hsplit.trans ?_
    exact mul_le_mul
      (sum_geom_le_inv_one_sub (pow_nonneg hz0.le _) (pow_lt_one₀ hz0.le hz1 haDegNe) K)
      (ih hS')
      (Finset.sum_nonneg fun _ _ => by positivity)
      (inv_nonneg.mpr (by linarith [pow_lt_one₀ hz0.le hz1 haDegNe]))

/-- **General Weighted Smooth-Count Euler-Product Bound (Rankin Trick)**:
For any nonzero `N₀ : F[X]`, any `z ∈ (0, 1)`, and any `K : ℕ`:
`∑_{i=0}^K z ^ i * smoothCount N₀ i ≤ ∏_{p ∈ factorSet N₀} (1 - z ^ deg p)⁻¹`. -/
theorem sum_smoothCount_mul_pow_le_euler [Fintype F] {N₀ : F[X]} (hN₀ : N₀ ≠ 0)
    {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (K : ℕ) :
    (∑ i ∈ range (K + 1), z ^ i * (smoothCount (F := F) N₀ i : ℝ)) ≤
      ∏ p ∈ AsymmetricRough.factorSet N₀, (1 - z ^ p.natDegree)⁻¹ := by
  have hS : ∀ p ∈ AsymmetricRough.factorSet N₀, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hN₀).mp hp
    ⟨h.2.1, h.1⟩
  have hEq : ∀ i : ℕ, smoothCount (F := F) N₀ i =
      ((Finset.univ : Finset (M F i)).filter
        (fun s => AsymmetricRough.factorSet s.val ⊆ AsymmetricRough.factorSet N₀)).card := fun i => by
    unfold smoothCount
    congr 1
    ext s
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold isSmooth
    constructor
    · rintro ⟨_, hs⟩ p hp
      have hfac := (AsymmetricRough.mem_factorSet s.2.1.ne_zero).mp hp
      exact (AsymmetricRough.mem_factorSet hN₀).mpr ⟨hfac.1, hfac.2.1, hs p hp⟩
    · intro hsub
      exact ⟨s.2.1, fun p hp => ((AsymmetricRough.mem_factorSet hN₀).mp (hsub hp)).2.2⟩
  simp_rw [hEq]
  exact sum_subset_smooth_mul_pow_le_euler (AsymmetricRough.factorSet N₀) hS hz0 hz1 K

/-- **Parameter-Free Inverse-Power Smooth-Count Sum Bound**:
For EVERY finite field `F`, EVERY nonzero `N₀ : F[X]`, and EVERY `K : ℕ`:
`∑_{i=0}^K q^{-i} * smoothCount N₀ i ≤ 2 ^ ω(N₀)`. -/
theorem sum_smoothCount_inv_pow_le [Fintype F] {N₀ : F[X]} (hN₀ : N₀ ≠ 0) (K : ℕ) :
    (∑ i ∈ range (K + 1), ((Fintype.card F : ℝ) ^ i)⁻¹ * (smoothCount (F := F) N₀ i : ℝ)) ≤
      (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
  let q : ℝ := Fintype.card F
  have hq2 : (2 : ℝ) ≤ q := by
    have h : (2 : ℕ) ≤ Fintype.card F := Fintype.one_lt_card (α := F)
    dsimp only [q]
    exact_mod_cast h
  have hq0 : 0 < q := by linarith
  have hz0 : 0 < q⁻¹ := inv_pos.mpr hq0
  have hz1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hEq : (∑ i ∈ range (K + 1), (q ^ i)⁻¹ * (smoothCount (F := F) N₀ i : ℝ)) =
      ∑ i ∈ range (K + 1), (q⁻¹) ^ i * (smoothCount (F := F) N₀ i : ℝ) := by
    refine Finset.sum_congr rfl fun i _ => by rw [inv_pow]
  rw [hEq]
  refine (sum_smoothCount_mul_pow_le_euler hN₀ hz0 hz1 K).trans ?_
  rw [← Finset.prod_const]
  refine finset_prod_le_prod_real _ _ _ (fun p hp => ?_) (fun p hp => ?_)
  · have hpdeg : 1 ≤ p.natDegree := ((AsymmetricRough.mem_factorSet hN₀).mp hp).1.natDegree_pos
    have hlt : (q⁻¹) ^ p.natDegree < 1 := pow_lt_one₀ hz0.le hz1 (by omega)
    exact inv_nonneg.mpr (by linarith)
  · have hpdeg : 1 ≤ p.natDegree := ((AsymmetricRough.mem_factorSet hN₀).mp hp).1.natDegree_pos
    have hle : (q⁻¹) ^ p.natDegree ≤ (2 : ℝ)⁻¹ := by
      have h1 : (q⁻¹) ^ p.natDegree ≤ (q⁻¹) ^ 1 := pow_le_pow_of_le_one hz0.le hz1.le hpdeg
      rw [pow_one] at h1
      exact h1.trans (inv_anti₀ (by norm_num) hq2)
    have hsub : (2 : ℝ)⁻¹ ≤ 1 - (q⁻¹) ^ p.natDegree := by linarith
    have hinv : (1 - (q⁻¹) ^ p.natDegree)⁻¹ ≤ ((2 : ℝ)⁻¹)⁻¹ := inv_anti₀ (by norm_num) hsub
    simpa using hinv

/-- **Rankin-Trick Smooth-Count Bound `smoothCount N₀ k ≪_{q,ε} q^{ε (k + deg N₀)}`**:
For every finite field `F` and every `ε > 0`, there exists `C > 0` such that for EVERY nonzero
`N₀ : F[X]` and EVERY `k : ℕ`, `smoothCount N₀ k ≤ C * |F|^(ε * (k + deg N₀))`. -/
theorem smoothCount_le_rpow [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N₀ : F[X]), N₀ ≠ 0 → ∀ k : ℕ,
      (smoothCount (F := F) N₀ k : ℝ) ≤
        C * (Fintype.card F : ℝ) ^ (ε * ((k + N₀.natDegree : ℕ) : ℝ)) := by
  let q : ℝ := Fintype.card F
  have hq1 : 1 < q := Nat.one_lt_cast.mpr (Fintype.one_lt_card (α := F))
  have hq0 : 0 < q := by linarith
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  let z : ℝ := q ^ (-ε)
  have hz0 : 0 < z := Real.rpow_pos_of_pos hq0 _
  have hz1 : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (neg_lt_zero.mpr hε)
  let D : ℕ := Nat.ceil (Real.log 2 / (ε * Real.log q)) + 1
  have hDpos : 1 ≤ D := Nat.succ_le_succ (Nat.zero_le _)
  have h2le : (2 : ℝ) ≤ q ^ (ε * (D : ℝ)) := by
    have hα : 0 < ε * Real.log q := mul_pos hε hlogq
    have hceil : Real.log 2 / (ε * Real.log q) ≤ (D : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hlog2 : Real.log 2 ≤ ε * Real.log q * (D : ℝ) := by
      have h := (div_le_iff₀ hα).mp hceil
      linarith
    calc
      (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (ε * Real.log q * (D : ℝ)) := Real.exp_le_exp.mpr hlog2
      _ = q ^ (ε * (D : ℝ)) := by rw [Real.rpow_def_of_pos hq0]; congr 1; ring
  have hzD : z ^ D ≤ (2 : ℝ)⁻¹ := by
    have hEq : z ^ D = (q ^ (ε * (D : ℝ)))⁻¹ := by
      dsimp only [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_neg hq0.le]
      congr 1; ring
    rw [hEq]
    exact inv_anti₀ (by norm_num) h2le
  let c₁ : ℝ := (1 - z)⁻¹
  have hc₁ge1 : 1 ≤ c₁ := (one_le_inv₀ (by linarith)).mpr (by linarith)
  let Nsmall : ℕ := (AsymmetricRough.smallPrimes (F := F) (D - 1)).card
  refine ⟨c₁ ^ Nsmall, pow_pos (by linarith) _, fun N₀ hN₀ k => ?_⟩
  have hsingle : z ^ k * (smoothCount (F := F) N₀ k : ℝ) ≤
      ∑ i ∈ range (k + 1), z ^ i * (smoothCount (F := F) N₀ i : ℝ) :=
    Finset.single_le_sum (f := fun i => z ^ i * (smoothCount (F := F) N₀ i : ℝ))
      (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have heuler := hsingle.trans (sum_smoothCount_mul_pow_le_euler hN₀ hz0 hz1 k)
  let S : Finset F[X] := AsymmetricRough.factorSet N₀
  have hS : ∀ p ∈ S, p.Monic ∧ Irreducible p := fun p hp =>
    let h := (AsymmetricRough.mem_factorSet hN₀).mp hp
    ⟨h.2.1, h.1⟩
  let Ssmall : Finset F[X] := S.filter fun p => p.natDegree < D
  let Sbig : Finset F[X] := S.filter fun p => ¬ p.natDegree < D
  have hpart : S = Ssmall ∪ Sbig := (Finset.filter_union_filter_not_eq _ S).symm
  have hdisj : Disjoint Ssmall Sbig := Finset.disjoint_filter_filter_not S S _
  have hcard_small : Ssmall.card ≤ Nsmall := by
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpS, hpD⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpm, hpi⟩ := hS p hpS
    exact AsymmetricRough.mem_smallPrimes.mpr ⟨hpm, hpi, by omega⟩
  have hPsmall : (∏ p ∈ Ssmall, (1 - z ^ p.natDegree)⁻¹) ≤ c₁ ^ Nsmall := by
    calc
      ∏ p ∈ Ssmall, (1 - z ^ p.natDegree)⁻¹
        ≤ ∏ _p ∈ Ssmall, c₁ :=
          finset_prod_le_prod_real Ssmall _ _
            (fun p hp => by
              have hpdeg := (hS p (Finset.mem_filter.mp hp).1).2.natDegree_pos
              exact inv_nonneg.mpr (by linarith [pow_lt_one₀ hz0.le hz1 hpdeg.ne']))
            (fun p hp => by
              have hpdeg := (hS p (Finset.mem_filter.mp hp).1).2.natDegree_pos
              have hle : z ^ p.natDegree ≤ z := by
                simpa [pow_one] using pow_le_pow_of_le_one hz0.le hz1.le hpdeg
              exact inv_anti₀ (by linarith) (by linarith))
      _ = c₁ ^ Ssmall.card := Finset.prod_const _
      _ ≤ c₁ ^ Nsmall := pow_le_pow_right₀ hc₁ge1 hcard_small
  have hPbig : (∏ p ∈ Sbig, (1 - z ^ p.natDegree)⁻¹) ≤ q ^ (ε * (N₀.natDegree : ℝ)) := by
    have hsum_deg : (∑ p ∈ Sbig, p.natDegree) ≤ N₀.natDegree := by
      let g := normalize N₀
      have hgm : g.Monic := Polynomial.monic_normalize hN₀
      obtain ⟨hgnf, hgdeg⟩ := normalizedFactors_and_natDegree_normalize hN₀
      have hsub : AsymmetricRough.factorSet g ⊆ S := fun p hp => by
        unfold AsymmetricRough.factorSet at hp; rwa [hgnf] at hp
      have hEq := natDegree_eq_sum_count_mul_natDegree hS hgm hsub
      rw [hgdeg, hgnf] at hEq
      rw [hEq]
      calc
        ∑ p ∈ Sbig, p.natDegree
          ≤ ∑ p ∈ Sbig, (normalizedFactors N₀).count p * p.natDegree := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpos : 1 ≤ (normalizedFactors N₀).count p :=
              Nat.succ_le_of_lt (Multiset.count_pos.mpr
                (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1))
            exact Nat.le_mul_of_pos_left _ hpos
        _ ≤ ∑ p ∈ S, (normalizedFactors N₀).count p * p.natDegree :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    calc
      ∏ p ∈ Sbig, (1 - z ^ p.natDegree)⁻¹
        ≤ ∏ p ∈ Sbig, q ^ (ε * (p.natDegree : ℝ)) :=
          finset_prod_le_prod_real Sbig _ _
            (fun p hp => by
              have hpdeg := (hS p (Finset.mem_filter.mp hp).1).2.natDegree_pos
              exact inv_nonneg.mpr (by linarith [pow_lt_one₀ hz0.le hz1 hpdeg.ne']))
            (fun p hp => by
              have hpD : D ≤ p.natDegree := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
              have hzle : z ^ p.natDegree ≤ (2 : ℝ)⁻¹ :=
                (pow_le_pow_of_le_one hz0.le hz1.le hpD).trans hzD
              have hinv : (1 - z ^ p.natDegree)⁻¹ ≤ 2 := by
                have h := inv_anti₀ (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
                  (show (2 : ℝ)⁻¹ ≤ 1 - z ^ p.natDegree by linarith)
                simpa using h
              exact hinv.trans (h2le.trans (Real.rpow_le_rpow_of_exponent_le hq1.le
                (mul_le_mul_of_nonneg_left (by exact_mod_cast hpD) hε.le))))
      _ = q ^ (ε * ((∑ p ∈ Sbig, p.natDegree : ℕ) : ℝ)) := by
          rw [← Real.rpow_sum_of_pos hq0, ← Finset.mul_sum, Nat.cast_sum]
      _ ≤ q ^ (ε * (N₀.natDegree : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1.le
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_deg) hε.le)
  have heuler' : z ^ k * (smoothCount (F := F) N₀ k : ℝ) ≤
      c₁ ^ Nsmall * q ^ (ε * (N₀.natDegree : ℝ)) := by
    have heulerS : z ^ k * (smoothCount (F := F) N₀ k : ℝ) ≤ ∏ p ∈ S, (1 - z ^ p.natDegree)⁻¹ :=
      heuler
    rw [hpart, Finset.prod_union hdisj] at heulerS
    exact heulerS.trans (mul_le_mul hPsmall hPbig
      (Finset.prod_nonneg fun p hp => by
        have hpdeg := (hS p (Finset.mem_filter.mp hp).1).2.natDegree_pos
        exact inv_nonneg.mpr (by linarith [pow_lt_one₀ hz0.le hz1 hpdeg.ne']))
      (by positivity))
  have hzk_inv : (z ^ k)⁻¹ = q ^ (ε * (k : ℝ)) := by
    dsimp only [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_neg hq0.le]
    congr 1; ring
  have hmul_inv := mul_le_mul_of_nonneg_left heuler' (inv_nonneg.mpr (pow_nonneg hz0.le k))
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hz0.ne'), one_mul, hzk_inv] at hmul_inv
  refine hmul_inv.trans_eq ?_
  rw [Nat.cast_add, mul_add, Real.rpow_add hq0]
  ring

/-- **Zero-Frequency Radical-Smooth Weight Bound**:
Direct consequence of `smoothCount_le_rpow` bounding `‖radicalSmoothWeight N₀ k‖` (which equals
`‖∑_{d ∈ M F k, (d, N₀)=1} μ(d)‖` by `sum_M_moebius_coprime_eq_smooth_sub`)! -/
theorem norm_radicalSmoothWeight_le [Fintype F] {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N₀ : F[X]), N₀ ≠ 0 → ∀ k : ℕ,
      ‖radicalSmoothWeight (F := F) (R := ℂ) N₀ k‖ ≤
        C * (Fintype.card F : ℝ) ^ (ε * ((k + N₀.natDegree : ℕ) : ℝ)) := by
  obtain ⟨C₀, hC₀, hS⟩ := smoothCount_le_rpow (F := F) hε
  let q : ℝ := Fintype.card F
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr (Fintype.card_pos (α := F))
  refine ⟨(1 + q) * C₀, by positivity, fun N₀ hN₀ k => ?_⟩
  unfold radicalSmoothWeight
  cases k with
  | zero =>
    simp only [ite_true, sub_zero, Complex.norm_natCast]
    exact (hS N₀ hN₀ 0).trans (mul_le_mul_of_nonneg_right
      (by nlinarith) (Real.rpow_nonneg (by positivity) _))
  | succ k' =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have htri : ‖(smoothCount N₀ (k' + 1) : ℂ) - (Fintype.card F : ℂ) * (smoothCount N₀ k' : ℂ)‖ ≤
        (smoothCount N₀ (k' + 1) : ℝ) + q * (smoothCount N₀ k' : ℝ) := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have h1 := hS N₀ hN₀ (k' + 1)
    have hle_deg : ((k' + N₀.natDegree : ℕ) : ℝ) ≤ ((k' + 1 + N₀.natDegree : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.le_succ k') N₀.natDegree
    have h2 := (hS N₀ hN₀ k').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hq1 (mul_le_mul_of_nonneg_left hle_deg hε.le))
      hC₀.le)
    have hq0 : 0 ≤ q := by linarith
    have h2' := mul_le_mul_of_nonneg_left h2 hq0
    nlinarith

/-- **Unconditional Radical-Separated Ramanujan Sum Bound (`𝒩 ≠ 0`)**:
Combines `sum_M_ramanujan_divisors_coprime_eq_telescoped` with `sum_smoothCount_inv_pow_le`:
for EVERY `R₀ : ℕ`, EVERY nonzero `N₀ : F[X]`, and EVERY nonzero `𝒩 : F[X]`,
`‖∑_{Q ∈ M F R₀, (Q, N₀)=1} ∑_{g ∣ Q, g ∣ 𝒩} μ(Q/g) q^{deg g}‖ ≤ 2 * q^{R₀} * τ(𝒩) * 2^{ω(N₀)}`. -/
theorem norm_sum_ramanujan_divisors_coprime_le [Fintype F]
    (R₀ : ℕ) {N₀ 𝒩 : F[X]} (hN₀ : N₀ ≠ 0) (h𝒩 : 𝒩 ≠ 0) :
    ‖∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
        ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ 𝒩),
          (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree‖ ≤
      2 * (Fintype.card F : ℝ) ^ R₀ * ((monicDivisors 𝒩).card : ℝ) *
        (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
  rw [sum_M_ramanujan_divisors_coprime_eq_telescoped R₀ hN₀ 𝒩]
  let q : ℝ := Fintype.card F
  have hq0 : 0 < q := Nat.cast_pos.mpr (Fintype.card_pos (α := F))
  have hcard_le : ∀ d : ℕ,
      (((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card : ℝ) ≤
        ((monicDivisors 𝒩).card : ℝ) := fun d => by
    have hnat :
        ((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card ≤
          (monicDivisors 𝒩).card :=
      Finset.card_le_card_of_injOn (fun g : OddTwin.M F d => g.val)
        (fun g hg => (mem_monicDivisors_iff h𝒩).mpr ⟨g.2.1, (Finset.mem_filter.mp hg).2.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    exact_mod_cast hnat
  have hterm : ∀ d ∈ range (R₀ + 1),
      ‖(Fintype.card F : ℂ) ^ d *
          (((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card : ℂ) *
          radicalSmoothWeight (F := F) (R := ℂ) N₀ (R₀ - d)‖ ≤
        ((monicDivisors 𝒩).card : ℝ) *
          (q ^ d * (smoothCount N₀ (R₀ - d) : ℝ) +
            if R₀ - d = 0 then 0 else q ^ (d + 1) * (smoothCount N₀ (R₀ - d - 1) : ℝ)) := by
    intro d _
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    have hrad : ‖radicalSmoothWeight (F := F) (R := ℂ) N₀ (R₀ - d)‖ ≤
        (smoothCount N₀ (R₀ - d) : ℝ) +
          if R₀ - d = 0 then 0 else q * (smoothCount N₀ (R₀ - d - 1) : ℝ) := by
      unfold radicalSmoothWeight
      by_cases h0 : R₀ - d = 0
      · simp [h0]
      · rw [ite_eq_right h0, ite_eq_right h0]
        refine (norm_sub_le _ _).trans ?_
        rw [Complex.norm_natCast, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (hcard_le d) (pow_nonneg hq0.le d))
      hrad (norm_nonneg _) (by positivity)
    refine h1.trans_eq ?_
    by_cases h0 : R₀ - d = 0
    · simp only [h0, ite_true, add_zero]; ring
    · simp only [h0, ite_false, pow_succ]; ring
  have hsum1 :
      (∑ d ∈ range (R₀ + 1), q ^ d * (smoothCount N₀ (R₀ - d) : ℝ)) ≤
        q ^ R₀ * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
    have hrew : (∑ d ∈ range (R₀ + 1), q ^ d * (smoothCount N₀ (R₀ - d) : ℝ)) =
        q ^ R₀ * ∑ i ∈ range (R₀ + 1), (q ^ i)⁻¹ * (smoothCount N₀ i : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun d => R₀ - d) (fun i => R₀ - i)
        (fun d hd => mem_range.mpr (by have := mem_range.mp hd; omega))
        (fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
        (fun d hd => by have := mem_range.mp hd; omega)
        (fun i hi => by have := mem_range.mp hi; omega)
        (fun d hd => ?_)
      have hle : d ≤ R₀ := Nat.lt_succ_iff.mp (mem_range.mp hd)
      have hpow : q ^ R₀ = q ^ d * q ^ (R₀ - d) := by rw [← pow_add, Nat.add_sub_of_le hle]
      rw [hpow]
      field_simp [hq0.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (sum_smoothCount_inv_pow_le hN₀ R₀) (pow_nonneg hq0.le R₀)
  have hsum2 :
      (∑ d ∈ range (R₀ + 1), if R₀ - d = 0 then (0 : ℝ) else q ^ (d + 1) * (smoothCount N₀ (R₀ - d - 1) : ℝ)) ≤
        q ^ R₀ * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, ite_true, add_zero]
    cases R₀ with
    | zero => simp
    | succ R' =>
      have hrew :
          (∑ d ∈ range (R' + 1),
              if R' + 1 - d = 0 then (0 : ℝ) else q ^ (d + 1) * (smoothCount N₀ (R' + 1 - d - 1) : ℝ)) =
            q ^ (R' + 1) * ∑ i ∈ range (R' + 1), (q ^ i)⁻¹ * (smoothCount N₀ i : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij' (fun d => R' - d) (fun i => R' - i)
          (fun d hd => mem_range.mpr (by have := mem_range.mp hd; omega))
          (fun i hi => mem_range.mpr (by have := mem_range.mp hi; omega))
          (fun d hd => by have := mem_range.mp hd; omega)
          (fun i hi => by have := mem_range.mp hi; omega)
          (fun d hd => ?_)
        have hle : d ≤ R' := Nat.lt_succ_iff.mp (mem_range.mp hd)
        have hne : R' + 1 - d ≠ 0 := by omega
        rw [ite_eq_right hne, show R' + 1 - d - 1 = R' - d by omega]
        have hpow : q ^ (R' + 1) = q ^ (d + 1) * q ^ (R' - d) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]
        field_simp [hq0.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (sum_smoothCount_inv_pow_le hN₀ R') (pow_nonneg hq0.le _)
  calc
    ‖∑ d ∈ range (R₀ + 1), (Fintype.card F : ℂ) ^ d *
          (((Finset.univ : Finset (OddTwin.M F d)).filter (fun g => IsCoprime g.val N₀ ∧ g.val ∣ 𝒩)).card : ℂ) *
          radicalSmoothWeight (F := F) (R := ℂ) N₀ (R₀ - d)‖
      ≤ ∑ d ∈ range (R₀ + 1),
          ((monicDivisors 𝒩).card : ℝ) *
            (q ^ d * (smoothCount N₀ (R₀ - d) : ℝ) +
              if R₀ - d = 0 then 0 else q ^ (d + 1) * (smoothCount N₀ (R₀ - d - 1) : ℝ)) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ = ((monicDivisors 𝒩).card : ℝ) *
          ((∑ d ∈ range (R₀ + 1), q ^ d * (smoothCount N₀ (R₀ - d) : ℝ)) +
           (∑ d ∈ range (R₀ + 1), if R₀ - d = 0 then (0 : ℝ) else q ^ (d + 1) * (smoothCount N₀ (R₀ - d - 1) : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ ((monicDivisors 𝒩).card : ℝ) *
          (q ^ R₀ * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card +
           q ^ R₀ * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card) :=
        mul_le_mul_of_nonneg_left (add_le_add hsum1 hsum2) (Nat.cast_nonneg _)
    _ = 2 * q ^ R₀ * ((monicDivisors 𝒩).card : ℝ) * (2 : ℝ) ^ (AsymmetricRough.factorSet N₀).card := by
        ring

/-- **Diagonal (`𝒩 = 0`) Summed Ramanujan Bound**:
`‖∑_{Q ∈ M F R₀, (Q, N₀)=1} ∑_{g ∣ Q} μ(Q/g) q^{deg g}‖ ≤ q^{2 R₀}`. -/
theorem norm_sum_ramanujan_zero_le [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (R₀ : ℕ) (N₀ : F[X]) :
    ‖∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
        ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ (0 : F[X])),
          (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree‖ ≤
      (Fintype.card F : ℝ) ^ (2 * R₀) := by
  have hrew :
      (∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
          ∑ g ∈ (monicDivisors Q.val).filter (fun g => g ∣ (0 : F[X])),
            (moebius F (Q.val / g) : ℂ) * (Fintype.card F : ℂ) ^ g.natDegree) =
        ∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
          ramanujanSum ψ Q 0 := by
    refine Finset.sum_congr rfl fun Q _ => (ramanujanSum_eq_sum_divisors ψ hψ Q 0).symm
  rw [hrew]
  have hQ : ∀ Q : OddTwin.M F R₀, ‖ramanujanSum ψ Q 0‖ ≤ (Fintype.card F : ℝ) ^ R₀ := fun Q => by
    unfold ramanujanSum
    calc
      ‖∑ w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val),
          residueChar F ψ Q.val (w.val * 0)‖
        ≤ ∑ _w ∈ (Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val), (1 : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
          simp [residueChar_zero]
      _ = (((Finset.univ : Finset (V F R₀)).filter (fun w => IsCoprime w.val Q.val)).card : ℝ) := by
          simp
      _ ≤ (Fintype.card (V F R₀) : ℝ) := by exact_mod_cast Finset.card_le_univ _
      _ = (Fintype.card F : ℝ) ^ R₀ := by rw [card_V, Nat.cast_pow]
  calc
    ‖∑ Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
        ramanujanSum ψ Q 0‖
      ≤ ∑ _Q ∈ (Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀),
          (Fintype.card F : ℝ) ^ R₀ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun Q _ => hQ Q)
    _ = (((Finset.univ : Finset (OddTwin.M F R₀)).filter (fun Q => IsCoprime Q.val N₀)).card : ℝ) *
          (Fintype.card F : ℝ) ^ R₀ := by simp
    _ ≤ (Fintype.card (OddTwin.M F R₀) : ℝ) * (Fintype.card F : ℝ) ^ R₀ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) (by positivity)
    _ = (Fintype.card F : ℝ) ^ (2 * R₀) := by
        rw [card_M, Nat.cast_pow, ← pow_add, two_mul]

end DivisorAndSmoothBounds

end
end OddTwin.Char3Prop26Closure

