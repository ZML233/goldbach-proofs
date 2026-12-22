import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

noncomputable section

namespace RoughUniformShifts

open Finset

private def harm (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m, (k : ℝ)⁻¹

private lemma harm_succ (m : ℕ) : harm (m + 1) = harm m + ((m + 1 : ℕ) : ℝ)⁻¹ := by
  dsimp only [harm]
  have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by
    simp only [Finset.mem_Icc]
    omega
  rw [h1, Finset.sum_insert hnot, add_comm]

private lemma log_succ_sub_log_le (k : ℕ) (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ (k : ℝ)⁻¹ := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  rw [← Real.log_div hk1pos.ne' hkpos.ne']
  have h1 := Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
  refine h1.trans_eq ?_
  push_cast
  field_simp [hkpos.ne']
  ring

private lemma inv_succ_le_log_succ_sub_log (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have hratio : (k : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 - ((k + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast
    field_simp [hk1pos.ne']
    ring
  have hexp : (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.exp (-((k + 1 : ℕ) : ℝ)⁻¹) := by
    rw [hratio, sub_eq_add_neg, add_comm]
    exact Real.add_one_le_exp (-((k + 1 : ℕ) : ℝ)⁻¹)
  have hlog := Real.log_le_log (div_pos hkpos hk1pos) hexp
  rw [Real.log_div hkpos.ne' hk1pos.ne', Real.log_exp] at hlog
  linarith

private lemma harm_ge_log_succ : ∀ m : ℕ, 1 ≤ m → Real.log ((m + 1 : ℕ) : ℝ) ≤ harm m
  | 0, h0 => by omega
  | 1, _ => by
      have h1 : harm 1 = 1 := by simp [harm]
      rw [h1]
      have hlog := log_succ_sub_log_le 1 le_rfl
      simp only [Nat.cast_one, Real.log_one, sub_zero, inv_one] at hlog
      exact hlog
  | m + 2, _ => by
      have ih := harm_ge_log_succ (m + 1) (by omega)
      have hstep := log_succ_sub_log_le (m + 2) (by omega)
      rw [harm_succ]
      linarith

private lemma harm_sub_log_bounds :
    ∀ M m : ℕ, 1 ≤ m → m ≤ M →
      0 ≤ (harm m - Real.log (m : ℝ)) - (harm M - Real.log (M : ℝ)) ∧
      (harm m - Real.log (m : ℝ)) - (harm M - Real.log (M : ℝ)) ≤ (m : ℝ)⁻¹ - (M : ℝ)⁻¹ := by
  intro M
  induction M with
  | zero => intro m hm hle; omega
  | succ M ih =>
      intro m hm hle
      by_cases hmeq : m = M + 1
      · subst hmeq
        simp
      · have hmM : m ≤ M := by omega
        have hM1 : 1 ≤ M := by omega
        have ⟨hlo, hhi⟩ := ih m hm hmM
        have hstep_lo := inv_succ_le_log_succ_sub_log M hM1
        have hstep_hi := log_succ_sub_log_le M hM1
        rw [harm_succ]
        constructor <;> linarith

private lemma harm_le_one_add_log (M : ℕ) (hM : 1 ≤ M) :
    harm M ≤ 1 + Real.log (M : ℝ) := by
  have ⟨hlo, _⟩ := harm_sub_log_bounds M 1 le_rfl hM
  have h1 : harm 1 = 1 := by simp [harm]
  rw [h1, Nat.cast_one, Real.log_one, sub_zero] at hlo
  linarith

private lemma harm_sub_log_in_unit (M : ℕ) (hM : 1 ≤ M) :
    0 ≤ harm M - Real.log (M : ℝ) ∧ harm M - Real.log (M : ℝ) ≤ 1 := by
  have h1 := harm_le_one_add_log M hM
  have h2 := harm_ge_log_succ M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlog_le : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    Real.log_le_log hMpos (by exact_mod_cast (by omega : M ≤ M + 1))
  constructor <;> linarith

private lemma sum_moebius_divisors_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) = if n = 1 then 1 else 0 := by
  have hsum_int :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) = if n = 1 then 1 else 0 := by
    have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      Nat.sum_divisorsAntidiagonal (f := fun x y =>
        (ArithmeticFunction.moebius x : ℤ) * ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) y))] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_dvd : k ∣ n := Nat.dvd_of_mem_divisors hk
    have hq_ne : n / k ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) (Nat.pos_of_mem_divisors hk)).ne'
    simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hq_ne,
      Nat.cast_one, mul_one]
  have hcast :
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) =
        ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [hcast, hsum_int]
  by_cases hn1 : n = 1
  · simp only [hn1, ↓reduceIte, Int.cast_one]
  · simp only [hn1, ↓reduceIte, Int.cast_zero]

private lemma smooth_mobius_inversion (n : ℕ) (hn : 1 ≤ n) (z : ℝ) :
    ∑ d ∈ n.divisors.filter (fun d => ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ z),
        (ArithmeticFunction.moebius d : ℝ) =
      if (∀ p : ℕ, p ∈ n.primeFactors → z < (p : ℝ)) then 1 else 0 := by
  classical
  let Ps : Finset ℕ := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z)
  let ns : ℕ := ∏ p ∈ Ps, p ^ (n.factorization p)
  have hns_pos : 1 ≤ ns := by
    have hpos : 0 < ns := Finset.prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
    omega
  have hprod_fac : ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime) → ∀ p : ℕ,
      (∏ q ∈ S, q ^ n.factorization q).factorization p =
        if p ∈ S then n.factorization p else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _ p
        simp only [Finset.prod_empty, Nat.factorization_one, Finsupp.zero_apply,
          Finset.notMem_empty, ↓reduceIte]
    | @insert a S ha ih =>
        intro hprim p
        have hap : a.Prime := hprim a (Finset.mem_insert_self a S)
        have hSprim : ∀ q ∈ S, q.Prime := fun q hq => hprim q (Finset.mem_insert_of_mem hq)
        have hprod_ne : (∏ q ∈ S, q ^ n.factorization q) ≠ 0 :=
          (Finset.prod_pos fun q hq => pow_pos (hSprim q hq).pos _).ne'
        rw [Finset.prod_insert ha, Nat.factorization_mul (pow_ne_zero _ hap.ne_zero) hprod_ne,
          Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hap.factorization, Finsupp.single_apply, ih hSprim p]
        by_cases hpa : a = p
        · subst hpa
          simp only [↓reduceIte, mul_one, ha, Finset.mem_insert_self, add_zero]
        · have hpne : p ≠ a := Ne.symm hpa
          simp only [hpa, ↓reduceIte, mul_zero, zero_add, Finset.mem_insert, hpne, false_or]
  have hns_fac : ∀ p : ℕ, ns.factorization p = if p ∈ Ps then n.factorization p else 0 :=
    hprod_fac Ps (fun q hq => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)
  have hns_dvd : ns ∣ n := by
    rw [← Nat.factorization_le_iff_dvd (by omega : ns ≠ 0) (by omega : n ≠ 0)]
    intro p
    rw [hns_fac p]
    by_cases hp : p ∈ Ps
    · simp only [hp, ↓reduceIte, le_refl]
    · simp only [hp, ↓reduceIte, Nat.zero_le]
  have hfilt :
      n.divisors.filter (fun d => ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ z) = ns.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdn, _⟩, hdsmooth⟩
      refine ⟨?_, by omega⟩
      have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdn; omega
      rw [← Nat.factorization_le_iff_dvd hd0 (by omega : ns ≠ 0)]
      intro p
      by_cases hp : p ∈ d.primeFactors
      · have hple : (p : ℝ) ≤ z := hdsmooth p hp
        have hpn : p ∈ n.primeFactors :=
          Nat.primeFactors_mono hdn (by omega : n ≠ 0) hp
        have hpPs : p ∈ Ps := Finset.mem_filter.mpr ⟨hpn, hple⟩
        rw [hns_fac p, ite_eq_left hpPs]
        exact (Nat.factorization_le_iff_dvd hd0 (by omega)).mpr hdn p
      · have h0 : d.factorization p = 0 := by
          by_contra hne
          exact hp (Nat.mem_primeFactors.mpr
            ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hne |> fun h =>
              by rwa [Nat.support_factorization] at h),
             Nat.dvd_of_factorization_pos hne, hd0⟩)
        rw [h0]
        exact Nat.zero_le _
    · rintro ⟨hdns, _⟩
      refine ⟨⟨hdns.trans hns_dvd, by omega⟩, fun p hp => ?_⟩
      have hpns : p ∈ ns.primeFactors := Nat.primeFactors_mono hdns (by omega : ns ≠ 0) hp
      have hne : ns.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hpns
      have hpPs : p ∈ Ps := by
        by_contra hnot
        rw [hns_fac p, ite_eq_right hnot] at hne
        exact hne rfl
      exact (Finset.mem_filter.mp hpPs).2
  rw [hfilt, sum_moebius_divisors_eq ns hns_pos]
  have hiff : ns = 1 ↔ ∀ p : ℕ, p ∈ n.primeFactors → z < (p : ℝ) := by
    constructor
    · intro hns1 p hpn
      by_contra hle
      have hple : (p : ℝ) ≤ z := le_of_not_gt hle
      have hpPs : p ∈ Ps := Finset.mem_filter.mpr ⟨hpn, hple⟩
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpn
      have hfac_pos : 1 ≤ n.factorization p :=
        (hpp.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hpn)
      have hpdvd : p ∣ ns :=
        (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hpPs)
      rw [hns1] at hpdvd
      exact hpp.ne_one (Nat.dvd_one.mp hpdvd)
    · intro hrough
      have hPs_empty : Ps = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun p hp => ?_
        have h1 := Finset.mem_filter.mp hp
        linarith [hrough p h1.1]
      dsimp only [ns]
      rw [hPs_empty, Finset.prod_empty]
  by_cases hrough : ∀ p : ℕ, p ∈ n.primeFactors → z < (p : ℝ)
  · rw [ite_eq_left (hiff.mpr hrough), ite_eq_left hrough]
  · rw [ite_eq_right (hiff.not.mpr hrough), ite_eq_right hrough]

private lemma rough_recip_sum_bound (N K M : ℕ) (z : ℝ)
    (_hK : 1 ≤ K) (hz2 : 2 ≤ z) (hNzK : (N : ℝ) ≤ z ^ K) (hMN : M ≤ N) :
    let R := (Finset.Icc 1 M).filter (fun n => ∀ p : ℕ, p ∈ n.primeFactors → z < (p : ℝ))
    ∑ n ∈ R, (n : ℝ)⁻¹ ≤ (K : ℝ) + 3 := by
  classical
  dsimp only
  set R := (Finset.Icc 1 M).filter (fun n => ∀ p : ℕ, p ∈ n.primeFactors → z < (p : ℝ))
  set Z := Nat.floor z
  have hZ_pos : 1 ≤ Z := Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ z by norm_num; linarith)
  set S := Finset.Icc 1 Z
  have hmul_inj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) ↑(R ×ˢ S) := by
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have hR1 := Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1
    have hS1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp₁).2
    have hR2 := Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1
    have hS2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp₂).2
    have hcop12 : p₁.1.Coprime p₂.2 := by
      refine Nat.coprime_of_dvd fun q hq hq1 hq2 => ?_
      have hq_gt : z < (q : ℝ) :=
        hR1.2 q (Nat.mem_primeFactors.mpr ⟨hq, hq1, by have := (Finset.mem_Icc.mp hR1.1).1; omega⟩)
      have hq_le : (q : ℝ) ≤ z := by
        have hqleZ : q ≤ Z := (Nat.le_of_dvd (by omega) hq2).trans hS2.2
        exact (Nat.cast_le (α := ℝ).mpr hqleZ).trans (Nat.floor_le (by linarith))
      linarith
    have hcop21 : p₂.1.Coprime p₁.2 := by
      refine Nat.coprime_of_dvd fun q hq hq2 hq1 => ?_
      have hq_gt : z < (q : ℝ) :=
        hR2.2 q (Nat.mem_primeFactors.mpr ⟨hq, hq2, by have := (Finset.mem_Icc.mp hR2.1).1; omega⟩)
      have hq_le : (q : ℝ) ≤ z := by
        have hqleZ : q ≤ Z := (Nat.le_of_dvd (by omega) hq1).trans hS1.2
        exact (Nat.cast_le (α := ℝ).mpr hqleZ).trans (Nat.floor_le (by linarith))
      linarith
    have hn1_eq : p₁.1 = p₂.1 :=
      Nat.dvd_antisymm (hcop12.dvd_of_dvd_mul_right ⟨p₁.2, heq.symm⟩)
        (hcop21.dvd_of_dvd_mul_right ⟨p₂.2, heq⟩)
    have hn1_pos : 0 < p₁.1 := by have := (Finset.mem_Icc.mp hR1.1).1; omega
    have hm1_eq : p₁.2 = p₂.2 :=
      Nat.eq_of_mul_eq_mul_left hn1_pos (by rw [← hn1_eq] at heq; exact heq)
    exact Prod.ext hn1_eq hm1_eq
  set U := Nat.floor (z ^ (K + 1))
  have hU_pos : 1 ≤ U := Nat.le_floor (by
    have hz1 : 1 ≤ z := by linarith
    exact one_le_pow₀ hz1)
  have hsub : (R ×ˢ S).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ Finset.Icc 1 U := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    have hR := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).1
    have hS := Finset.mem_Icc.mp (Finset.mem_product.mp hp).2
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hR.1 hS.1, Nat.le_floor ?_⟩
    have hp1 : (p.1 : ℝ) ≤ z ^ K :=
      (Nat.cast_le (α := ℝ).mpr (hR.2.trans hMN)).trans hNzK
    have hp2 : (p.2 : ℝ) ≤ z :=
      (Nat.cast_le (α := ℝ).mpr hS.2).trans (Nat.floor_le (by linarith))
    have hmul := mul_le_mul hp1 hp2 (Nat.cast_nonneg _) (by positivity)
    rw [← pow_succ] at hmul
    exact_mod_cast hmul
  have hprod_le : (∑ n ∈ R, (n : ℝ)⁻¹) * harm Z ≤ harm U := by
    calc
      (∑ n ∈ R, (n : ℝ)⁻¹) * harm Z
        = ∑ p ∈ R ×ˢ S, ((p.1 * p.2 : ℕ) : ℝ)⁻¹ := by
            dsimp only [harm, S]
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            refine Finset.sum_congr rfl fun p _ => by push_cast; rw [mul_inv]
      _ = ∑ k ∈ (R ×ˢ S).image (fun p : ℕ × ℕ => p.1 * p.2), (k : ℝ)⁻¹ :=
            (Finset.sum_image (f := fun k : ℕ => (k : ℝ)⁻¹) hmul_inj).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 U, (k : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = harm U := rfl
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have h1 : (2 : ℝ) * (2 : ℝ) > Real.exp 1 := by linarith [Real.exp_one_lt_d9]
    have h2 : Real.log (Real.exp 1) < Real.log (2 * 2) := Real.log_lt_log (Real.exp_pos 1) h1
    rw [Real.log_exp, Real.log_mul (by norm_num) (by norm_num)] at h2
    linarith
  have hlogz_gt : (1 / 2 : ℝ) < Real.log z :=
    hlog2_gt.trans_le (Real.log_le_log (by norm_num) hz2)
  have hZ_lower : Real.log z ≤ harm Z := by
    have h1 := harm_ge_log_succ Z hZ_pos
    have hlt : z < ((Z + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one z
    exact (Real.log_le_log (by linarith) hlt.le).trans h1
  have hU_upper : harm U ≤ 1 + ((K : ℝ) + 1) * Real.log z := by
    have h1 := harm_le_one_add_log U hU_pos
    have hUle : (U : ℝ) ≤ z ^ (K + 1) := Nat.floor_le (by positivity)
    have hlogU : Real.log (U : ℝ) ≤ Real.log (z ^ (K + 1)) :=
      Real.log_le_log (by exact_mod_cast hU_pos) hUle
    rw [Real.log_pow] at hlogU
    push_cast at hlogU
    linarith
  have hR_nn : 0 ≤ ∑ n ∈ R, (n : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  have hmain : (∑ n ∈ R, (n : ℝ)⁻¹) * Real.log z ≤ 1 + ((K : ℝ) + 1) * Real.log z :=
    (mul_le_mul_of_nonneg_left hZ_lower hR_nn).trans (hprod_le.trans hU_upper)
  have h1le : (1 : ℝ) ≤ 2 * Real.log z := by linarith
  have hmul_le : (∑ n ∈ R, (n : ℝ)⁻¹) * Real.log z ≤ ((K : ℝ) + 3) * Real.log z := by linarith
  exact le_of_mul_le_mul_right hmul_le hlogz_pos

private lemma J1_bound (N K : ℕ) (z : ℝ)
    (hN : 2 ≤ N) (hK : 1 ≤ K) (hz2 : 2 ≤ z) (hNzK : (N : ℝ) ≤ z ^ K)
    (u : ℝ) (hu : u ≤ Real.log N) :
    let D := (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ z)
    |∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * max (u - Real.log d) 0| ≤
      (K : ℝ) + 8 := by
  classical
  dsimp only
  set D := (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ z)
  by_cases hu0 : u ≤ 0
  · have hzero :
        ∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * max (u - Real.log d) 0 = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
      rw [max_eq_right (by linarith), mul_zero]
    rw [hzero, abs_zero]
    positivity
  · have hu_pos : 0 < u := lt_of_not_ge hu0
    set X : ℝ := Real.exp u
    have hX_gt1 : 1 < X := Real.one_lt_exp_iff.mpr hu_pos
    have hX_leN : X ≤ (N : ℝ) := by
      have h := Real.exp_le_exp.mpr hu
      rwa [Real.exp_log (by exact_mod_cast (by omega : 0 < N))] at h
    set M : ℕ := Nat.floor X
    have hM_pos : 1 ≤ M := Nat.le_floor hX_gt1.le
    have hMN : M ≤ N := Nat.floor_le_of_le hX_leN
    have hMX : (M : ℝ) ≤ X := Nat.floor_le (by linarith)
    set DX := D.filter (fun d => d ≤ M)
    have hJ1_eq :
        ∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * max (u - Real.log d) 0 =
          ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * Real.log (X / (d : ℝ)) := by
      rw [show ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * Real.log (X / (d : ℝ)) =
          ∑ d ∈ D, if d ≤ M then (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * Real.log (X / (d : ℝ)) else 0
        from Finset.sum_filter _ _]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      by_cases hdM : d ≤ M
      · simp only [hdM, ↓reduceIte]
        have hdX : (d : ℝ) ≤ X := (Nat.cast_le (α := ℝ).mpr hdM).trans hMX
        have hlog_eq : u - Real.log (d : ℝ) = Real.log (X / (d : ℝ)) := by
          rw [Real.log_div (by linarith) hdpos.ne', Real.log_exp]
        rw [hlog_eq, max_eq_left (Real.log_nonneg ((one_le_div hdpos).mpr hdX))]
      · simp only [hdM, ↓reduceIte]
        have hXd : X < (d : ℝ) := by
          have : M < d := lt_of_not_ge hdM
          have h1 : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
          have h2 : (M : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
          linarith
        have hle : u ≤ Real.log (d : ℝ) := by
          have h := Real.log_le_log (by linarith) hXd.le
          rwa [Real.log_exp] at h
        rw [max_eq_right (by linarith), mul_zero]
    rw [hJ1_eq]
    set R := (Finset.Icc 1 M).filter (fun n => ∀ p : ℕ, p ∈ n.primeFactors → z < (p : ℝ))
    have hinv_DX : ∀ n ∈ Finset.Icc 1 M,
        ∑ d ∈ DX.filter (fun d => d ∣ n), (ArithmeticFunction.moebius d : ℝ) =
          if n ∈ R then 1 else 0 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnM : n ≤ M := (Finset.mem_Icc.mp hn).2
      have hfilt : DX.filter (fun d => d ∣ n) =
          n.divisors.filter (fun d => ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) ≤ z) := by
        ext d
        simp only [DX, D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨⟨⟨_, _⟩, hsm⟩, _⟩, hdn⟩
          exact ⟨⟨hdn, by omega⟩, hsm⟩
        · rintro ⟨⟨hdn, _⟩, hsm⟩
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hdM : d ≤ M := (Nat.le_of_dvd (by omega) hdn).trans hnM
          exact ⟨⟨⟨⟨hd1, hdM.trans hMN⟩, hsm⟩, hdM⟩, hdn⟩
      rw [hfilt, smooth_mobius_inversion n hn1 z]
      by_cases hrough : ∀ p : ℕ, p ∈ n.primeFactors → z < (p : ℝ)
      · have hmemR : n ∈ R := Finset.mem_filter.mpr ⟨hn, hrough⟩
        rw [ite_eq_left hrough, ite_eq_left hmemR]
      · have hmemR : n ∉ R := fun h => hrough (Finset.mem_filter.mp h).2
        rw [ite_eq_right hrough, ite_eq_right hmemR]
    -- Step A: |∑_{d ∈ DX} μ(d)/d| ≤ 2
    have hR_count :
        (R.card : ℝ) = ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) * ((M / d : ℕ) : ℝ) := by
      calc
        (R.card : ℝ) = ∑ n ∈ Finset.Icc 1 M, if n ∈ R then (1 : ℝ) else 0 := by
              rw [← Finset.sum_filter]
              have hsub : (Finset.Icc 1 M).filter (fun n => n ∈ R) = R := by
                ext n; simp [R]
              rw [hsub, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ DX,
              if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [← Finset.sum_filter, hinv_DX n hn]
        _ = ∑ d ∈ DX, ∑ n ∈ Finset.Icc 1 M,
              if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := Finset.sum_comm
        _ = ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) * ((M / d : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              congr 1
              have hbij : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card = M / d := by
                have hset : (Finset.Icc 1 M).filter (fun n => d ∣ n) =
                    (Finset.Icc 1 (M / d)).image (fun k => d * k) := by
                  ext n
                  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
                  constructor
                  · rintro ⟨⟨hn1, hnM⟩, ⟨k, rfl⟩⟩
                    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
                    · by_contra hk0
                      have : k = 0 := by omega
                      rw [this, mul_zero] at hn1
                      omega
                    · exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hnM)
                  · rintro ⟨k, ⟨hk1, hkM⟩, rfl⟩
                    refine ⟨⟨Nat.mul_pos (by omega) hk1, ?_⟩, dvd_mul_right d k⟩
                    have := (Nat.le_div_iff_mul_le (by omega)).mp hkM
                    rw [mul_comm] at this
                    exact this
                rw [hset, Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : d ≠ 0)),
                  Nat.card_Icc, Nat.add_sub_cancel]
              exact_mod_cast hbij
    have hmu_abs : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
      intro d
      have h1 : |ArithmeticFunction.moebius d| ≤ 1 := by
        by_cases hsf : Squarefree d
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf, abs_pow, abs_neg, abs_one, one_pow]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf, abs_zero]
          exact zero_le_one
      exact_mod_cast h1
    have hDX_card : (DX.card : ℝ) ≤ X := by
      have hsub : DX ⊆ Finset.Icc 1 M := fun d hd =>
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1,
          (Finset.mem_filter.mp hd).2⟩
      have hc : DX.card ≤ M := (Finset.card_le_card hsub).trans (by simp)
      exact (Nat.cast_le (α := ℝ).mpr hc).trans hMX
    have hR_leX : (R.card : ℝ) ≤ X := by
      have hc : R.card ≤ M := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
      exact (Nat.cast_le (α := ℝ).mpr hc).trans hMX
    have hfloor_div : ∀ d : ℕ, 1 ≤ d →
        ((M / d : ℕ) : ℝ) ≤ X / (d : ℝ) ∧ X / (d : ℝ) - ((M / d : ℕ) : ℝ) ≤ 1 := by
      intro d hd1
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      constructor
      · rw [le_div_iff₀ hdpos]
        have h1 : (M / d) * d ≤ M := Nat.div_mul_le_self M d
        exact (by exact_mod_cast h1 : ((M / d : ℕ) : ℝ) * (d : ℝ) ≤ (M : ℝ)).trans hMX
      · have h1 : M < (M / d + 1) * d := by
          have hdm := Nat.div_add_mod M d
          have hmod := Nat.mod_lt M (by omega : 0 < d)
          rw [add_mul, one_mul, mul_comm (M / d) d]
          omega
        have h2 : X < ((M / d + 1) * d : ℕ) := by
          have hM1 : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
          have h1' : (M : ℝ) + 1 ≤ (((M / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast h1
          linarith
        have h3 : X / (d : ℝ) < ((M / d : ℕ) : ℝ) + 1 := by
          rw [div_lt_iff₀ hdpos]
          push_cast at h2
          linarith
        linarith
    have hsum_mu_div : |∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤ 2 := by
      have hmulX :
          X * (∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) =
            (R.card : ℝ) + ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) * (X / (d : ℝ) - ((M / d : ℕ) : ℝ)) := by
        rw [hR_count, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by ring
      have herr :
          |∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) * (X / (d : ℝ) - ((M / d : ℕ) : ℝ))| ≤ X := by
        calc
          |∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) * (X / (d : ℝ) - ((M / d : ℕ) : ℝ))|
            ≤ ∑ d ∈ DX, |(ArithmeticFunction.moebius d : ℝ) * (X / (d : ℝ) - ((M / d : ℕ) : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ DX, (1 : ℝ) := by
                refine Finset.sum_le_sum fun d hd => ?_
                have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
                have ⟨hlo, hhi⟩ := hfloor_div d hd1
                rw [abs_mul, abs_of_nonneg (show 0 ≤ X / (d : ℝ) - ((M / d : ℕ) : ℝ) by linarith)]
                have hm := mul_le_mul (hmu_abs d) hhi (by linarith) zero_le_one
                simpa only [mul_one] using hm
          _ = (DX.card : ℝ) := by simp
          _ ≤ X := hDX_card
      have habsX : |X * (∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))| ≤ 2 * X := by
        rw [hmulX]
        have htri := abs_add_le (R.card : ℝ)
          (∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) * (X / (d : ℝ) - ((M / d : ℕ) : ℝ)))
        rw [abs_of_nonneg (show 0 ≤ (R.card : ℝ) from Nat.cast_nonneg _)] at htri
        linarith
      rw [abs_mul, abs_of_pos (by linarith : 0 < X)] at habsX
      nlinarith
    -- Step B: Harmonic weight ∑_{n ∈ R} 1/n = ∑_{d ∈ DX} (μ d / d) * harm (M / d)
    have hR_harm :
        ∑ n ∈ R, (n : ℝ)⁻¹ =
          ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * harm (M / d) := by
      calc
        ∑ n ∈ R, (n : ℝ)⁻¹ = ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ * (if n ∈ R then (1 : ℝ) else 0) := by
              have hsub : (Finset.Icc 1 M).filter (fun n => n ∈ R) = R := by ext n; simp [R]
              have h1 : ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ * (if n ∈ R then (1 : ℝ) else 0) =
                  ∑ n ∈ Finset.Icc 1 M, if n ∈ R then (n : ℝ)⁻¹ else 0 := by
                refine Finset.sum_congr rfl fun n _ => by
                  by_cases h : n ∈ R
                  · simp only [h, ↓reduceIte, mul_one]
                  · simp only [h, ↓reduceIte, mul_zero]
              rw [h1, ← Finset.sum_filter, hsub]
        _ = ∑ n ∈ Finset.Icc 1 M, ∑ d ∈ DX,
              if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * (n : ℝ)⁻¹ else 0 := by
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [← hinv_DX n hn, Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => by
                by_cases hd : d ∣ n
                · simp only [hd, ↓reduceIte]; ring
                · simp only [hd, ↓reduceIte, mul_zero]
        _ = ∑ d ∈ DX, ∑ n ∈ Finset.Icc 1 M,
              if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * (n : ℝ)⁻¹ else 0 := Finset.sum_comm
        _ = ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * harm (M / d) := by
              refine Finset.sum_congr rfl fun d hd => ?_
              have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
              rw [← Finset.sum_filter]
              dsimp only [harm]
              rw [Finset.mul_sum]
              refine Finset.sum_nbij (fun n => n / d) ?_ ?_ ?_ ?_
              · intro n hn
                have hnf := Finset.mem_filter.mp hn
                have hnI := Finset.mem_Icc.mp hnf.1
                exact Finset.mem_Icc.mpr
                  ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hnf.2) (by omega),
                   Nat.div_le_div_right hnI.2⟩
              · intro n₁ hn₁ n₂ hn₂ heq
                dsimp only at heq
                have h1 := (Finset.mem_filter.mp hn₁).2
                have h2 := (Finset.mem_filter.mp hn₂).2
                rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
              · intro k hk
                have hkI := Finset.mem_Icc.mp hk
                refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨Nat.mul_pos (by omega) hkI.1, by
                    have := (Nat.le_div_iff_mul_le (by omega)).mp hkI.2
                    rw [mul_comm] at this; exact this⟩, dvd_mul_right d k⟩, ?_⟩
                dsimp only
                exact Nat.mul_div_cancel_left k (by omega)
              · intro n hn
                have hdn := (Finset.mem_filter.mp hn).2
                have hmul : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by
                  exact_mod_cast (Nat.mul_div_cancel' hdn).symm
                rw [hmul, mul_inv]
                ring
    -- Step C: Compare harm (M / d) with log (X / d) + c0 where c0 = harm M - log M
    set c0 : ℝ := harm M - Real.log (M : ℝ)
    have ⟨hc0_nn, hc0_le1⟩ := harm_sub_log_in_unit M hM_pos
    have hdiff_id :
        ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * Real.log (X / (d : ℝ)) =
          (∑ n ∈ R, (n : ℝ)⁻¹) -
          c0 * (∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) -
          ∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) *
            (harm (M / d) - Real.log (X / (d : ℝ)) - c0) := by
      rw [hR_harm, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => by ring
    have hrem_bound :
        |∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) *
            (harm (M / d) - Real.log (X / (d : ℝ)) - c0)| ≤ 2 := by
      have hterm : ∀ d ∈ DX,
          |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) *
            (harm (M / d) - Real.log (X / (d : ℝ)) - c0)| ≤ 2 / X := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
        have hdM : d ≤ M := (Finset.mem_filter.mp hd).2
        have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        set m := M / d
        have hm1 : 1 ≤ m := Nat.div_pos hdM (by omega)
        have hmM : m ≤ M := Nat.div_le_self M d
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have ⟨h_lo1, h_hi1⟩ := harm_sub_log_bounds M m hm1 hmM
        have ⟨hfl_lo, hfl_hi⟩ := hfloor_div d hd1
        have h_lo2 : 0 ≤ Real.log (X / (d : ℝ)) - Real.log (m : ℝ) :=
          sub_nonneg.mpr (Real.log_le_log hmpos hfl_lo)
        have h_hi2 : Real.log (X / (d : ℝ)) - Real.log (m : ℝ) ≤ (m : ℝ)⁻¹ := by
          have hXpos : 0 < X := by linarith
          rw [← Real.log_div (div_pos hXpos hdpos).ne' hmpos.ne']
          have h1 := Real.log_le_sub_one_of_pos (div_pos (div_pos hXpos hdpos) hmpos)
          refine h1.trans ?_
          rw [sub_le_iff_le_add, div_le_iff₀ hmpos]
          have hmul : (1 + (m : ℝ)⁻¹) * (m : ℝ) = (m : ℝ) + 1 := by
            field_simp [hmpos.ne']
          linarith
        have habs_diff : |harm m - Real.log (X / (d : ℝ)) - c0| ≤ (m : ℝ)⁻¹ := by
          have heq : harm m - Real.log (X / (d : ℝ)) - c0 =
              ((harm m - Real.log (m : ℝ)) - c0) - (Real.log (X / (d : ℝ)) - Real.log (m : ℝ)) := by
            ring
          rw [heq, abs_le]
          have hMinv : 0 ≤ (M : ℝ)⁻¹ := by positivity
          constructor <;> linarith
        have hm_ge : X / (2 * (d : ℝ)) ≤ (m : ℝ) := by
          have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
          have h1 : X / (d : ℝ) ≤ 2 * (m : ℝ) := by linarith
          have h2 : X ≤ 2 * (m : ℝ) * (d : ℝ) := (div_le_iff₀ hdpos).mp h1
          rw [div_le_iff₀ (by positivity)]
          linarith
        have hinv_le : (m : ℝ)⁻¹ ≤ 2 * (d : ℝ) / X := by
          rw [inv_le_comm₀ hmpos (by positivity)]
          have : (2 * (d : ℝ) / X)⁻¹ = X / (2 * (d : ℝ)) := by rw [inv_div]
          rw [this]
          exact hm_ge
        rw [abs_mul, abs_div, abs_of_pos hdpos]
        calc
          |(ArithmeticFunction.moebius d : ℝ)| / (d : ℝ) * |harm m - Real.log (X / (d : ℝ)) - c0|
            ≤ 1 / (d : ℝ) * (2 * (d : ℝ) / X) :=
              mul_le_mul (div_le_div_of_nonneg_right (hmu_abs d) hdpos.le)
                (habs_diff.trans hinv_le) (abs_nonneg _) (by positivity)
          _ = 2 / X := by field_simp [hdpos.ne']
      calc
        |∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) *
            (harm (M / d) - Real.log (X / (d : ℝ)) - c0)|
          ≤ ∑ d ∈ DX, |(ArithmeticFunction.moebius d : ℝ) / (d : ℝ) *
              (harm (M / d) - Real.log (X / (d : ℝ)) - c0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ DX, (2 / X) := Finset.sum_le_sum hterm
        _ = (DX.card : ℝ) * (2 / X) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ X * (2 / X) := mul_le_mul_of_nonneg_right hDX_card (by positivity)
        _ = 2 := by field_simp [show X ≠ 0 by linarith]
    have hR_bound := rough_recip_sum_bound N K M z hK hz2 hNzK hMN
    have hR_nn : 0 ≤ ∑ n ∈ R, (n : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
    rw [hdiff_id]
    have h1 := abs_sub_le
      ((∑ n ∈ R, (n : ℝ)⁻¹) - c0 * (∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)))
      0
      (∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) *
        (harm (M / d) - Real.log (X / (d : ℝ)) - c0))
    have h2 := abs_sub_le (∑ n ∈ R, (n : ℝ)⁻¹) 0
      (c0 * (∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)))
    simp only [sub_zero, zero_sub, abs_neg] at h1 h2
    rw [abs_of_nonneg hR_nn, abs_mul, abs_of_nonneg hc0_nn] at h2
    have hc0_mul : c0 * |∑ d ∈ DX, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤ 2 := by
      have := mul_le_mul hc0_le1 hsum_mu_div (abs_nonneg _) zero_le_one
      linarith
    linarith

private lemma hasDerivAt_max_sq (a u : ℝ) :
    HasDerivAt (fun x : ℝ => (max (x - a) 0) ^ 2) (2 * max (u - a) 0) u := by
  by_cases hgt : a < u
  · have hfilt : (fun x : ℝ => (max (x - a) 0) ^ 2) =ᶠ[nhds u] (fun x : ℝ => (x - a) ^ 2) := by
      filter_upwards [eventually_gt_nhds hgt] with x hx
      rw [max_eq_left (by linarith)]
    have hd : HasDerivAt (fun x : ℝ => (x - a) ^ 2) (2 * (u - a)) u := by
      have h1 : HasDerivAt (fun x : ℝ => x - a) 1 u := (hasDerivAt_id' u).sub_const a
      convert h1.fun_pow 2 using 1
      norm_num
    rw [max_eq_left (by linarith)]
    exact hd.congr_of_eventuallyEq hfilt
  · by_cases hlt : u < a
    · have hfilt : (fun x : ℝ => (max (x - a) 0) ^ 2) =ᶠ[nhds u] (fun _ : ℝ => (0 : ℝ)) := by
        filter_upwards [eventually_lt_nhds hlt] with x hx
        rw [max_eq_right (by linarith), zero_pow (by norm_num)]
      rw [max_eq_right (by linarith), mul_zero]
      exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hfilt
    · have heq : u = a := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq
      rw [sub_self, max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ t : ℝ, ‖t⁻¹ • ((max (u + t - u) 0) ^ 2 - (max (u - u) 0) ^ 2)‖ ≤ |t| := by
        intro t
        simp only [add_sub_cancel_left, sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0),
          sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow]
        by_cases ht : t = 0
        · simp [ht]
        · have htpos : 0 < |t| := abs_pos.mpr ht
          have hmax : |max t 0| ≤ |t| := by
            by_cases h0 : 0 ≤ t
            · rw [max_eq_left h0]
            · rw [max_eq_right (le_of_not_ge h0), abs_zero]; exact abs_nonneg t
          have hsq : |max t 0| ^ 2 ≤ |t| ^ 2 := by nlinarith [abs_nonneg (max t 0), abs_nonneg t]
          calc
            |t|⁻¹ * |max t 0| ^ 2 ≤ |t|⁻¹ * |t| ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = |t| := by field_simp [htpos.ne']
      exact squeeze_zero_norm hbound
        (by simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)

private lemma mono_of_hasDerivAt_nonneg {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Set.Icc a b, 0 ≤ g x) :
    f a ≤ f b := by
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hf x (interior_subset hx)).deriv]
        exact hg x (interior_subset hx))
  exact hmono (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

end RoughUniformShifts

theorem Conjectures.Goldbach.RoughUniformShiftsOfSmoothDivisorLogarithmSums : (by
  classical
  exact
    ∀ (N K : ℕ) (z : ℝ), 2 ≤ N → 1 ≤ K → 2 ≤ z → z ≤ (N:ℝ) → (N:ℝ) ≤ z^K →
    let D := (Finset.Icc 1 N).filter (fun d : ℕ => ∀ p : ℕ, p ∈ d.primeFactors → (p:ℝ) ≤ z)
    let J := fun (i : ℕ) (u : ℝ) => ∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) / (d:ℝ) *
      (max (u - Real.log d) 0)^i
    ∀ u v : ℝ, u ≤ Real.log N → v ≤ Real.log N →
      |J 1 u| ≤ (K:ℝ) + 8 ∧ |J 2 u - J 2 v| ≤ (2*(K:ℝ) + 16)*|u-v|) := by
  classical
  intro N K z hN hK hz2 _hzN hNzK D J u v hu hv
  have hJ1 : ∀ w : ℝ, w ≤ Real.log N → |J 1 w| ≤ (K : ℝ) + 8 := by
    intro w hw
    simpa only [J, pow_one] using RoughUniformShifts.J1_bound N K z hN hK hz2 hNzK w hw
  refine ⟨hJ1 u hu, ?_⟩
  have hJ2_deriv : ∀ w : ℝ, HasDerivAt (J 2) (2 * J 1 w) w := by
    intro w
    have hsum : HasDerivAt (fun x : ℝ => ∑ d ∈ D,
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * (max (x - Real.log d) 0) ^ 2)
        (∑ d ∈ D, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * (2 * max (w - Real.log d) 0)) w :=
      HasDerivAt.fun_sum fun d _ =>
        (RoughUniformShifts.hasDerivAt_max_sq (Real.log d) w).const_mul _
    convert hsum using 1
    dsimp only [J]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by simp only [pow_one]; ring
  have hlip : ∀ a b : ℝ, a ≤ b → b ≤ Real.log N → |J 2 b - J 2 a| ≤ (2 * (K : ℝ) + 16) * (b - a) := by
    intro a b hab hb
    have hup : J 2 b - J 2 a ≤ (2 * (K : ℝ) + 16) * (b - a) := by
      have hm := RoughUniformShifts.mono_of_hasDerivAt_nonneg
        (f := fun x => (2 * (K : ℝ) + 16) * x - J 2 x)
        (g := fun x => (2 * (K : ℝ) + 16) - 2 * J 1 x) hab
        (fun x _ => by
          simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (2 * (K : ℝ) + 16)).fun_sub (hJ2_deriv x))
        (fun x hx => by
          have hb1 := abs_le.mp (hJ1 x (hx.2.trans hb))
          linarith)
      linarith
    have hlo : -(J 2 b - J 2 a) ≤ (2 * (K : ℝ) + 16) * (b - a) := by
      have hm := RoughUniformShifts.mono_of_hasDerivAt_nonneg
        (f := fun x => (2 * (K : ℝ) + 16) * x + J 2 x)
        (g := fun x => (2 * (K : ℝ) + 16) + 2 * J 1 x) hab
        (fun x _ => by
          simpa only [mul_one] using ((hasDerivAt_id' x).const_mul (2 * (K : ℝ) + 16)).fun_add (hJ2_deriv x))
        (fun x hx => by
          have hb1 := abs_le.mp (hJ1 x (hx.2.trans hb))
          linarith)
      linarith
    rw [abs_le]
    constructor <;> linarith
  by_cases huv : u ≤ v
  · rw [abs_sub_comm (J 2 u) (J 2 v), abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hlip u v huv hv
  · have hvu : v ≤ u := le_of_not_ge huv
    rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hlip v u hvu hu
