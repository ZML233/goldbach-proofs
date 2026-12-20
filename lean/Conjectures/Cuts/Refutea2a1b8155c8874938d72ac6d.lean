import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianAndSharpHigherAbc

/- Adapted from BarkaszPeter/erdos-311-reciprocal-subset-sums, c059fd3af78ee13e2824091bb4a7a8106c74af76. Research direction: BarkaszPeter. Proof and formalization: Astra. -/
/- The labelled height estimate below uses the relative Jacobian theorem from OpenAI/math (Apache-2.0). The local bounds follow the reciprocal proof cited above, based on the logarithmic tangent argument of Alpöge, an anonymous collaborator and Claude. -/
section ReciprocalRecordGate

open Filter

namespace PrivateReciprocal

theorem noPositiveRateOfBoundedRecords (u : ℕ → ℝ) (C : ℝ)
    (hC : 0 < C)
    (hrate : ∀ ε > 0, ∃ n0 : ℕ, ∀ n ≥ n0, |u n / (n:ℝ) - C| < ε)
    (hbounded : ∀ c > 0, ∃ K N0 : ℕ, ∀ N ≥ N0, ∀ f : Fin (K+1) → ℕ,
      (∀ i, f i ≤ N ∧ c*(N:ℝ) ≤ u (f i)) →
      ¬ Function.Injective (fun i => u (f i))) : False := by
  obtain ⟨K,N0,hK⟩ := hbounded (C/4) (by linarith)
  let A := K+1
  let ε := C/(8*(A:ℝ))
  have hA : 0 < (A:ℝ) := by dsimp [A]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨n0,hn0⟩ := hrate ε hε
  let b := max (max n0 N0) 1
  let N := 2*A*b
  let f (i : Fin (K+1)) := (A+i.val)*b
  have hb : (0:ℝ) < b := by
    have hh : 0 < b := by dsimp [b]; omega
    exact_mod_cast hh
  have hbn : n0 ≤ b := by dsimp [b]; omega
  have hbN : N0 ≤ b := by dsimp [b]; omega
  have haNat : 1 ≤ A := by dsimp [A]; omega
  have hNA : b ≤ N := by
    dsimp [N]
    calc
      b = 1*b := by simp
      _ ≤ (2*A)*b := Nat.mul_le_mul_right _ (by omega)
  have hcut (i : Fin (K+1)) : b ≤ f i ∧ f i ≤ N ∧ A*b ≤ f i := by
    have hi : i.val < A := i.isLt
    have hu := Nat.mul_le_mul_right b (show A+i.val ≤ 2*A by omega)
    have hl := Nat.mul_le_mul_right b (show A ≤ A+i.val by omega)
    exact ⟨(Nat.le_mul_of_pos_left b (by omega : 0 < A)).trans hl, hu, hl⟩
  have heN : ε*(N:ℝ) = C*(b:ℝ)/4 := by
    dsimp [ε,N]
    push_cast
    field_simp [hA.ne']
    ring
  have hu (i : Fin (K+1)) :
      C*(f i:ℝ)-C*(b:ℝ)/4 < u (f i) ∧
        u (f i) < C*(f i:ℝ)+C*(b:ℝ)/4 := by
    have hpos : (0:ℝ) < f i :=
      hb.trans_le (by exact_mod_cast (hcut i).1)
    have hh := abs_lt.mp (hn0 (f i) (hbn.trans (hcut i).1))
    have hlo := (lt_div_iff₀ hpos).1 (show C-ε < u (f i)/(f i:ℝ) by linarith [hh.1])
    have hhi := (div_lt_iff₀ hpos).1 (show u (f i)/(f i:ℝ) < C+ε by linarith [hh.2])
    have hsmall : ε*(f i:ℝ) ≤ C*(b:ℝ)/4 := by
      rw [← heN]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (hcut i).2.1) hε.le
    rw [sub_mul] at hlo
    rw [add_mul] at hhi
    exact ⟨by linarith, by linarith⟩
  have htargets (i : Fin (K+1)) : f i ≤ N ∧ (C/4)*(N:ℝ) ≤ u (f i) := by
    refine ⟨(hcut i).2.1, ?_⟩
    have hh : 0 ≤ (2*(f i:ℝ) - (N:ℝ)) := by
      have hh' : N ≤ 2*f i := by
        dsimp only [N]
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 (hcut i).2.2
      have hh'' : (N:ℝ) ≤ 2*(f i:ℝ) := by exact_mod_cast hh'
      linarith
    have hc : (N:ℝ) ≥ (b:ℝ) := by exact_mod_cast hNA
    have h1 := mul_nonneg hC.le hh
    have h2 := mul_nonneg hC.le (sub_nonneg.mpr hc)
    nlinarith [(hu i).1]
  have hinj : Function.Injective (fun i => u (f i)) := by
    apply StrictMono.injective
    intro i j hij
    have hij' : i.val+1 ≤ j.val := by exact Nat.succ_le_of_lt hij
    have hstep : f i + b ≤ f j := by
      dsimp only [f]
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hst : (f i:ℝ)+(b:ℝ) ≤ (f j:ℝ) := by exact_mod_cast hstep
    have hmul := mul_le_mul_of_nonneg_left hst hC.le
    nlinarith [(hu i).2,(hu j).1,mul_pos hC hb]
  exact hK N (hbN.trans hNA) f htargets hinj

end PrivateReciprocal

end ReciprocalRecordGate

section ReciprocalExactGate

open Filter Finset
open scoped Topology BigOperators

namespace PrivateReciprocal

noncomputable def subsetError (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

noncomputable def logError (n : ℕ) : ℝ := -Real.log (subsetError n)

def BoundedLogErrors : Prop :=
  ∀ c > (0:ℝ), ∃ K N0 : ℕ, ∀ N ≥ N0, ∀ f : Fin (K+1) → ℕ,
    (∀ i, f i ≤ N ∧ c*(N:ℝ) ≤ logError (f i)) →
    ¬ Function.Injective (fun i => logError (f i))

theorem exactDisproofOfBoundedLogErrors (hbound : BoundedLogErrors) :
    ¬ ∃ c ∈ Set.Ioo (0:ℝ) 1,
      Tendsto (fun n : ℕ => -Real.log (subsetError n) / (n:ℝ)) atTop (𝓝 c) := by
  rintro ⟨C,hC,hlim⟩
  apply noPositiveRateOfBoundedRecords logError C hC.1 _ hbound
  intro ε hε
  obtain ⟨n0,hn0⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨n0, ?_⟩
  intro n hn
  simpa only [Real.dist_eq, logError] using hn0 n hn

end PrivateReciprocal

end ReciprocalExactGate

section ReciprocalArithmetic

open Finset Chebyshev Nat
open scoped BigOperators

namespace PrivateReciprocal

theorem error_minimum (n : ℕ) :
    ∃ A ⊆ Icc 1 n, subsetError n = |1 - ∑ a ∈ A, (1:ℝ) / a| ∧ 0 < subsetError n := by
  let t (A : Finset ℕ) := |1 - ∑ a ∈ A, (1:ℝ) / a|
  let s := {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 n, x = t A}
  have hs : s.Finite := by
    refine ((((Icc 1 n).powerset : Finset (Finset ℕ)) : Set (Finset ℕ)).toFinite.image t).subset ?_
    rintro x ⟨_, A, hA, rfl⟩
    exact ⟨A, mem_powerset.mpr hA, rfl⟩
  have hn : s.Nonempty := ⟨1, one_ne_zero, ∅, empty_subset _, by simp [t]⟩
  classical
  let T := hs.toFinset
  have hT : T.Nonempty := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨x, hs.mem_toFinset.mpr hx⟩
  have hx : IsLeast s (T.min' hT) :=
    ⟨hs.mem_toFinset.mp (T.min'_mem hT),
      fun y hy => T.min'_le y (hs.mem_toFinset.mpr hy)⟩
  have hm : subsetError n ∈ s := by
    change sInf s ∈ s
    rw [hx.csInf_eq]
    exact hx.1
  obtain ⟨hne, A, ha, he⟩ := hm
  refine ⟨A, ha, he, lt_of_le_of_ne ?_ (Ne.symm hne)⟩
  rw [he]
  exact abs_nonneg _

theorem lcm_log_upper (N : ℕ) :
    Real.log (lcmUpto N) ≤ (Real.log 4 + 4) * N := by
  rw [← psi_eq_log_lcmUpto]
  exact psi_le_const_mul_self (by positivity)

theorem lcm_clears {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) :
    (lcmUpto N : ℝ) * (1 - ∑ a ∈ A, (1:ℝ) / a) =
      ((lcmUpto N : ℤ) - ∑ a ∈ A, ((lcmUpto N / a : ℕ) : ℤ) : ℤ) := by
  rw [mul_sub, mul_one, mul_sum]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  have ha' := hA ha
  have hap : 0 < a := (mem_Icc.mp ha').1
  have hd : a ∣ lcmUpto N := dvd_lcm (f := id) ha'
  rw [Nat.cast_div hd (by positivity : (a:ℝ) ≠ 0)]
  ring

theorem common_numerator {n N : ℕ} (hn : n ≤ N) :
    ∃ u : ℕ, 0 < u ∧ subsetError n = (u:ℝ) / lcmUpto N ∧
      logError n = Real.log (lcmUpto N) - Real.log u ∧
      ∃ A ⊆ Icc 1 n, u =
        ((lcmUpto N : ℤ) - ∑ a ∈ A, ((lcmUpto N / a : ℕ) : ℤ)).natAbs := by
  obtain ⟨A, hA, hE, hpos⟩ := error_minimum n
  let z := (lcmUpto N : ℤ) - ∑ a ∈ A, ((lcmUpto N / a : ℕ) : ℤ)
  have hL : 0 < (lcmUpto N : ℝ) := by exact_mod_cast lcmUpto_pos N
  have hA' : A ⊆ Icc 1 N := fun a ha =>
    mem_Icc.mpr ⟨(mem_Icc.mp (hA ha)).1, (mem_Icc.mp (hA ha)).2.trans hn⟩
  have hmul : (lcmUpto N : ℝ) * subsetError n = z.natAbs := by
    rw [hE, ← abs_of_pos hL, ← abs_mul, lcm_clears hA']
    simp [z]
  have hu : 0 < (z.natAbs : ℝ) := hmul ▸ mul_pos hL hpos
  have hdiv : subsetError n = (z.natAbs : ℝ) / lcmUpto N :=
    (eq_div_iff hL.ne').mpr ((mul_comm _ _).trans hmul)
  refine ⟨z.natAbs, by exact_mod_cast hu, hdiv, ?_, A, hA, rfl⟩
  rw [logError, hdiv, Real.log_div hu.ne' hL.ne']
  ring

end PrivateReciprocal

end ReciprocalArithmetic

section ReciprocalPrimeWeight

open Finset Nat
open scoped BigOperators
namespace PrivateReciprocal

def highPrimes (N H : ℕ) := (primesLE N).filter (fun p => H < p)

theorem highPrimes_spec {N H p : ℕ} (h : p ∈ highPrimes N H) :
    p ≤ N ∧ p.Prime ∧ H < p := by
  simpa [highPrimes, Nat.mem_primesLE, and_assoc] using h

theorem highProd_pos (N H : ℕ) : 0 < ∏ p ∈ highPrimes N H, p :=
  Finset.prod_pos fun _ hp => (highPrimes_spec hp).2.1.pos

theorem threshold_sq {N J : ℕ} (hJ : 0 < J) (hN : 2*J*J ≤ N) :
    J ≤ N/J ∧ N ≤ (N/J)^2 := by
  have h : 2*J ≤ N/J := (Nat.le_div_iff_mul_le hJ).mpr hN
  have h' := Nat.lt_mul_of_div_lt (Nat.lt_succ_self (N/J)) hJ
  constructor
  · omega
  · nlinarith [Nat.mul_le_mul_right (N/J) h]

theorem lcm_high_dvd {N H : ℕ} (hN : 0 < N) (hs : N ≤ H^2) :
    lcmUpto N ∣ lcmUpto H ^ 3 * ∏ p ∈ highPrimes N H, p := by
  have hn := (highProd_pos N H).ne'
  have hl := pow_ne_zero 3 (lcmUpto_ne_zero H)
  apply (Nat.factorization_prime_le_iff_dvd (lcmUpto_ne_zero N)
    (mul_ne_zero hl hn)).mp
  intro p hp
  rw [factorization_lcmUpto _ hp, Nat.factorization_mul hl hn, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, factorization_lcmUpto _ hp]
  have hpl := Nat.pow_log_le_self p hN.ne'
  by_cases hpH : p ≤ H
  · have hk : 1 ≤ Nat.log p H := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpH)
    have hpow : p ^ (Nat.log p N) < p ^ (2 * (Nat.log p H + 1)) := by
      rw [mul_comm 2, pow_mul]
      exact lt_of_le_of_lt (hpl.trans hs)
        (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self hp.one_lt H) (by decide))
    have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hpow
    omega
  · have hlt : p ^ (Nat.log p N) < p ^ 2 := lt_of_le_of_lt (hpl.trans hs)
      (Nat.pow_lt_pow_left (by omega) (by decide))
    have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    by_cases hpn : p ≤ N
    · have hpd : p ∣ ∏ q ∈ highPrimes N H, q :=
        Finset.dvd_prod_of_mem id (mem_filter.mpr ⟨mem_primesLE.mpr ⟨hpn,hp⟩, by omega⟩)
      have := (hp.dvd_iff_one_le_factorization hn).mp hpd
      omega
    · have : p ^ (Nat.log p N) < p ^ 1 := by rw [pow_one]; omega
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp this
      omega

theorem high_log_weight {N H : ℕ} (hN : 0 < N) (hs : N ≤ H^2) :
    Real.log (lcmUpto N) ≤ 3 * ((Real.log 4 + 4) * H) +
      Real.log ((∏ p ∈ highPrimes N H, p : ℕ) : ℝ) := by
  have hL : 0 < (lcmUpto N : ℝ) := by exact_mod_cast lcmUpto_pos N
  have hH : 0 < (lcmUpto H : ℝ) := by exact_mod_cast lcmUpto_pos H
  have hP : 0 < ((∏ p ∈ highPrimes N H, p : ℕ) : ℝ) := by exact_mod_cast highProd_pos N H
  have hu := Nat.le_of_dvd (mul_pos (pow_pos (lcmUpto_pos H) 3) (highProd_pos N H))
    (lcm_high_dvd hN hs)
  have he := Real.log_le_log hL (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by positivity) hP.ne', Real.log_pow] at he
  norm_num only [Nat.cast_ofNat] at he
  linarith [lcm_log_upper H]

end PrivateReciprocal

end ReciprocalPrimeWeight

section ReciprocalLabels

open Finset Nat
open scoped BigOperators
namespace PrivateReciprocal

def signedNum (N : ℕ) (A : Finset ℕ) : ℤ :=
  (lcmUpto N : ℤ) - ∑ a ∈ A, ((lcmUpto N / a : ℕ) : ℤ)

def labels (J : ℕ) : Finset ℤ :=
  (Icc 1 J).powerset.image (fun B => ∑ b ∈ B, ((lcmUpto J / b : ℕ) : ℤ))

theorem dividesL {a N : ℕ} (h : a ∈ Icc 1 N) : a ∣ lcmUpto N :=
  Finset.dvd_lcm (f := id) h

theorem label_exists {N J p : ℕ} (hJ : 0 < J)
    (hp : p ∈ highPrimes N (N / J)) {A : Finset ℕ} (ha : A ⊆ Icc 1 N) :
    ∃ v ∈ labels J, (p:ℤ) ∣ (lcmUpto J:ℤ) * signedNum N A + ((lcmUpto N / p : ℕ):ℤ) * v := by
  obtain ⟨hpN, hpr, hgt⟩ := highPrimes_spec hp
  have hpL : p ∣ lcmUpto N := dividesL (mem_Icc.mpr ⟨hpr.pos,hpN⟩)
  let B := A.filter (fun a => p ∣ a)
  let C := A.filter (fun a => ¬ p ∣ a)
  let g (a : ℕ) := a / p
  have mulg (a : ℕ) (h : a ∈ B) : p * g a = a :=
    Nat.mul_div_cancel' (mem_filter.mp h).2
  have hg (a : ℕ) (h : a ∈ B) : g a ∈ Icc 1 J := by
    obtain ⟨ha1,haN⟩ := mem_Icc.mp (ha (mem_filter.mp h).1)
    have hmul := mulg a h
    have hu := Nat.lt_mul_of_div_lt hgt hJ
    have : g a < J := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le p)
      omega
    have : g a ≠ 0 := by intro he; simp [he] at hmul; omega
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hinj : Set.InjOn g ↑B := by
    intro a ha b hb he
    exact (mulg a ha).symm.trans ((congrArg (p * ·) he).trans (mulg b hb))
  let v := ∑ b ∈ B.image g, ((lcmUpto J / b : ℕ) : ℤ)
  refine ⟨v, mem_image.mpr ⟨B.image g, mem_powerset.mpr ?_, rfl⟩, ?_⟩
  · intro b hb
    obtain ⟨a, hab, rfl⟩ := mem_image.mp hb
    exact hg a hab
  let f (a : ℕ) := ((lcmUpto N / a : ℕ) : ℤ)
  have he : (lcmUpto J : ℤ) * ∑ a ∈ B, f a = ((lcmUpto N / p : ℕ) : ℤ) * v := by
    dsimp only [v]
    rw [sum_image hinj, mul_sum, mul_sum]
    apply sum_congr rfl
    intro a h
    have hga := dividesL (hg a h)
    have hna := dividesL (ha (mem_filter.mp h).1)
    have hd : (lcmUpto N / a) * g a = lcmUpto N / p := by
      apply Nat.eq_of_mul_eq_mul_left hpr.pos
      rw [← mul_assoc, mul_comm p, mul_assoc, mulg a h,
        Nat.div_mul_cancel hna, Nat.mul_div_cancel' hpL]
    have heq : lcmUpto J * (lcmUpto N / a) = (lcmUpto N / p) * (lcmUpto J / g a) := by
      rw [← hd, mul_assoc, Nat.mul_div_cancel' hga, mul_comm]
    unfold f
    exact_mod_cast heq
  have hc : (p:ℤ) ∣ ∑ a ∈ C, f a := by
    apply Finset.dvd_sum
    intro a h
    obtain ⟨haA, hn⟩ := mem_filter.mp h
    have hdiv : p ∣ a * (lcmUpto N / a) := by
      rw [Nat.mul_div_cancel' (dividesL (ha haA))]
      exact hpL
    exact Int.ofNat_dvd.mpr ((hpr.dvd_mul.mp hdiv).resolve_left hn)
  have hs : ∑ a ∈ B, f a + ∑ a ∈ C, f a = ∑ a ∈ A, f a :=
    sum_filter_add_sum_filter_not A (fun a => p ∣ a) f
  change (p:ℤ) ∣ (lcmUpto J:ℤ) * ((lcmUpto N:ℤ) - ∑ a ∈ A, f a) + _
  rw [← he, ← hs, show (lcmUpto J:ℤ) * ((lcmUpto N:ℤ) -
    (∑ a ∈ B, f a + ∑ a ∈ C, f a)) + (lcmUpto J:ℤ) * ∑ a ∈ B, f a =
    (lcmUpto J:ℤ) * ((lcmUpto N:ℤ) - ∑ a ∈ C, f a) by ring]
  exact dvd_mul_of_dvd_right (dvd_sub (Int.ofNat_dvd.mpr hpL) hc) _

end PrivateReciprocal

end ReciprocalLabels

section ReciprocalInterpolation
/-
Copyright (c) 2024 Antoine Chambert-Loir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antoine Chambert-Loir
-/
-- Adapted from Mathlib.Combinatorics.Nullstellensatz, d13f23b7.
open Finsupp

open scoped Finset

variable {R : Type*} [CommRing R]

namespace MvPolynomial

open Finsupp Function

/-- A multivariate polynomial that vanishes on a large product finset is the zero polynomial. -/
theorem reciprocal_grid_zero {σ : Type*} [Finite σ] [IsDomain R]
    (P : MvPolynomial σ R) (S : σ → Finset R)
    (Hdeg : ∀ i, P.degreeOf i < #(S i))
    (Heval : ∀ (x : σ → R), (∀ i, x i ∈ S i) → eval x P = 0) :
    P = 0 := by
  induction σ using Finite.induction_empty_option with
  | @of_equiv σ τ e h =>
    suffices MvPolynomial.rename e.symm P = 0 by
      have that := MvPolynomial.rename_injective (R := R) e.symm (e.symm.injective)
      rw [RingHom.injective_iff_ker_eq_bot] at that
      rwa [← RingHom.mem_ker, that] at this
    apply h _ (fun i ↦ S (e i))
    · intro i
      convert! Hdeg (e i)
      conv_lhs => rw [← e.symm_apply_apply i, degreeOf_rename_of_injective e.symm.injective]
    · intro x hx
      simp only [MvPolynomial.eval_rename]
      apply Heval
      intro s
      simp only [Function.comp_apply]
      convert! hx (e.symm s)
      simp only [Equiv.apply_symm_apply]
  | h_empty =>
    suffices P = C (constantCoeff P) by
      specialize Heval default (fun i ↦ PEmpty.elim i)
      rw [this, eval_C] at Heval
      rw [this, Heval, C_0]
    ext m
    suffices m = 0 by simp [this, constantCoeff_eq]
    ext d; exact PEmpty.elim d
  | @h_option σ _ h =>
    set Q := optionEquivLeft R σ P with hQ
    suffices Q = 0 by
      rw [← AlgEquiv.symm_apply_apply (optionEquivLeft R σ) P, ← hQ, this, map_zero]
    have Heval' (x : σ → R) (hx : ∀ i, x i ∈ S (some i)) : Polynomial.map (eval x) Q = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ (S none)
      · intro y hy
        rw [← optionEquivLeft_elim_eval]
        apply Heval
        simp only [Option.forall, Option.elim_none, hy, Option.elim_some, hx, implies_true,
          and_self]
      · apply lt_of_le_of_lt _ (Hdeg none)
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro d hd
        simp only [hQ]
        rw [MvPolynomial.coeff_eval_eq_eval_coeff]
        convert! map_zero (MvPolynomial.eval x)
        ext m
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        set n := (embDomain Function.Embedding.some m).update none d with hn
        rw [eq_option_embedding_update_none_iff] at hn
        rw [← hn.1, ← hn.2, optionEquivLeft_coeff_some_coeff_none]
        by_contra hm
        apply not_le.mpr hd
        rw [MvPolynomial.degreeOf_eq_sup]
        rw [← ne_eq, ← MvPolynomial.mem_support_iff] at hm
        convert! Finset.le_sup hm
        exact hn.1.symm
    ext m d
    suffices Q.coeff m = 0 by simp [this]
    apply h _ (fun i ↦ S (some i))
    · intro i
      apply lt_of_le_of_lt _ (Hdeg (some i))
      simp only [degreeOf_eq_sup, Finset.sup_le_iff, mem_support_iff, ne_eq]
      intro e he
      set n := (embDomain Function.Embedding.some e).update none m with hn
      rw [eq_option_embedding_update_none_iff] at hn
      rw [hQ, ← hn.1, ← hn.2, optionEquivLeft_coeff_some_coeff_none, ← ne_eq,
        ← MvPolynomial.mem_support_iff] at he
      convert! Finset.le_sup he
      rw [← hn.2, some_apply]
    · intro x hx
      specialize Heval' x hx
      simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
        DFunLike.congr_fun (AddMonoidAlgebra.ext_iff.mp Heval') m
end MvPolynomial

end ReciprocalInterpolation

section ReciprocalProjective

open Finset Nat
open scoped BigOperators
namespace PrivateReciprocal

def HasLabel {t : ℕ} (T : Finset ℤ) (x : Fin t → ℤ) (p : ℕ) : Prop :=
  ∃ v : Fin t → ℤ, (∀ i, v i ∈ T) ∧ v ≠ 0 ∧
    ∀ i j, (p:ℤ) ∣ x i * v j - x j * v i

theorem grid_label {N J p t : ℕ} (ht : 0 < t) (hJ : 0 < J) (hN : 2*J*J ≤ N)
    (hp : p ∈ highPrimes N (N / J)) (x : Fin t → ℤ)
    (hx : ∀ i, ∃ A ⊆ Icc 1 N, x i = signedNum N A) :
    HasLabel (insert 1 (labels J)) x p := by
  have hp' := (highPrimes_spec hp).2.1
  have hlt : J < p := (threshold_sq hJ hN).1.trans_lt (highPrimes_spec hp).2.2
  have hc : ¬ (p:ℤ) ∣ (lcmUpto J:ℤ) := by
    intro hd
    have hm : p ∈ (lcmUpto J).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp',Int.ofNat_dvd.mp hd,lcmUpto_ne_zero J⟩
    rw [primeFactors_lcmUpto] at hm
    exact hlt.not_ge (mem_primesLE.mp hm).1
  have cancel (a : ℤ) (h : (p:ℤ) ∣ (lcmUpto J : ℤ) * a) : (p:ℤ) ∣ a :=
    ((Nat.prime_iff_prime_int.mp hp').dvd_or_dvd h).resolve_left hc
  let c : ℤ := ((lcmUpto N / p : ℕ) : ℤ)
  have ex (i : Fin t) : ∃ v ∈ labels J, (p:ℤ) ∣ (lcmUpto J:ℤ) * x i + c * v := by
    obtain ⟨A,hA,hxA⟩ := hx i
    rw [hxA]
    exact label_exists hJ hp hA
  choose v hv hd using ex
  by_cases hv0 : v = 0
  · have hx0 (i : Fin t) : (p:ℤ) ∣ x i := by
      apply cancel
      simpa [hv0] using hd i
    refine ⟨fun _ => 1, fun _ => mem_insert_self _ _, ?_, ?_⟩
    · intro he
      exact one_ne_zero (congrFun he ⟨0,ht⟩)
    · intro i j
      simp only [mul_one]
      exact dvd_sub (hx0 i) (hx0 j)
  refine ⟨v, fun i => mem_insert_of_mem (hv i), hv0, ?_⟩
  intro i j
  apply cancel
  have h := dvd_sub (dvd_mul_of_dvd_left (hd i) (v j))
    (dvd_mul_of_dvd_left (hd j) (v i))
  convert h using 1
  ring

/-- Rational projective height bound needed for the grid.
The vector may have a common factor. Each prime is counted at most once. -/
def RationalHeightBound : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ T : Finset ℤ,
  ∃ (P : MvPolynomial (Fin t) ℤ) (C : ℝ), P ≠ 0 ∧
  ∀ (x : Fin t → ℤ) (s : Finset ℕ) (H : ℝ),
    (∀ i, x i ≠ 0 ∧ Real.log ((x i).natAbs:ℝ) ≤ H) →
    (∀ p ∈ s, p.Prime ∧ HasLabel T x p) →
    MvPolynomial.eval x P ≠ 0 →
    ((t:ℝ) - 2) * Real.log ((∏ p ∈ s, p : ℕ) : ℝ) ≤ ((t:ℝ) + 1) * H + C

end PrivateReciprocal

end ReciprocalProjective

section ReciprocalGrid

open Finset Nat
open scoped BigOperators Topology
namespace PrivateReciprocal

theorem grid_growth {c C : ℝ} (hc : 0 < c) {t J N : ℕ} (ht : 3 ≤ t)
    (ht' : 3 * (Real.log 4 + 4) + 1 < (t:ℝ) * (c/2))
    (hJ : 0 < J) (hJ' : 3 * (Real.log 4 + 4) < (J:ℝ) * (c/2))
    (hN : 2*J*J ≤ N) (hC : C < N) :
    ((t:ℝ) + 1) * (Real.log (lcmUpto N) - c*N) + C <
      ((t:ℝ) - 2) * Real.log ((∏ p ∈ highPrimes N (N / J), p : ℕ) : ℝ) := by
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have hat : (2:ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
  have hc' : 0 < c/2 := by positivity
  have hdiv : ((N / J : ℕ):ℝ) * J ≤ N := by exact_mod_cast Nat.div_mul_le_self N J
  have hs : 3 * ((Real.log 4 + 4) * ((N / J : ℕ):ℝ)) ≤ c/2 * N := by
    nlinarith [mul_le_mul_of_nonneg_right hJ'.le (Nat.cast_nonneg (α := ℝ) (N / J)),
      mul_le_mul_of_nonneg_left hdiv hc'.le]
  have hl := high_log_weight hn (threshold_sq hJ hN).2
  have hh : Real.log (lcmUpto N) - c/2 * N ≤
      Real.log ((∏ p ∈ highPrimes N (N / J), p : ℕ) : ℝ) := by linarith
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hat))
  have hg := mul_lt_mul_of_pos_right ht' hn'
  nlinarith [lcm_log_upper N, mul_pos hc hn']

theorem signed_record {c : ℝ} {n N : ℕ} (hn : n ≤ N) (h : c*N ≤ logError n) :
    ∃ z : ℤ, (∃ A ⊆ Icc 1 N, z = signedNum N A) ∧ z ≠ 0 ∧
       Real.log (z.natAbs:ℝ) ≤ Real.log (lcmUpto N) - c*N ∧
       logError n = Real.log (lcmUpto N) - Real.log (z.natAbs:ℝ) := by
  obtain ⟨u,hu,_,he,A,hA,heq⟩ := common_numerator hn
  have hA' : A ⊆ Icc 1 N := fun a ha =>
    mem_Icc.mpr ⟨(mem_Icc.mp (hA ha)).1, (mem_Icc.mp (hA ha)).2.trans hn⟩
  change u = (signedNum N A).natAbs at heq
  rw [heq] at hu he
  refine ⟨signedNum N A, ⟨A,hA',rfl⟩, ?_, ?_, he⟩
  · intro hz
    simp [hz] at hu
  · linarith

theorem bounded_of_height (h : RationalHeightBound) : BoundedLogErrors := by
  intro c hc
  have hhalf : 0 < c/2 := by positivity
  obtain ⟨r, hr⟩ := exists_nat_gt ((3 * (Real.log 4 + 4) + 1) / (c/2))
  let t := r + 3
  let J := t
  have ht : 3 ≤ t := by dsimp [t]; omega
  have hJ : 0 < J := by dsimp [J]; omega
  have ht' : 3 * (Real.log 4 + 4) + 1 < (t:ℝ) * (c/2) := by
    apply (div_lt_iff₀ hhalf).mp
    exact hr.trans_le (by exact_mod_cast (show r ≤ t by dsimp [t]; omega))
  have hJ' : 3 * (Real.log 4 + 4) < (J:ℝ) * (c/2) := by dsimp [J]; linarith
  obtain ⟨P,C,hP,hheight⟩ := h t ht (insert 1 (labels J))
  obtain ⟨m, hm⟩ := exists_nat_gt C
  refine ⟨P.totalDegree, max m (2*J*J), ?_⟩
  intro N hN f hf hinj
  have hN' := (le_max_right m (2*J*J)).trans hN
  have hC : C < (N:ℝ) := hm.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans hN))
  choose z hz using fun i => signed_record (hf i).1 (hf i).2
  have hz_inj : Function.Injective z := by
    intro i j hij
    apply hinj
    dsimp only
    rw [(hz i).2.2.2, (hz j).2.2.2, hij]
  let S := univ.image z
  have hcard : S.card = P.totalDegree + 1 := by
    unfold S
    rw [card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
  apply hP
  apply MvPolynomial.reciprocal_grid_zero P (fun _ => S)
  · intro i
    rw [hcard]
    exact Nat.lt_succ_of_le (P.degreeOf_le_totalDegree i)
  intro x hx
  have hrec (i : Fin t) :
      (∃ A ⊆ Icc 1 N, x i = signedNum N A) ∧ x i ≠ 0 ∧
      Real.log ((x i).natAbs:ℝ) ≤ Real.log (lcmUpto N) - c*N := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hx i)
    rw [← hj]
    exact ⟨(hz j).1, (hz j).2.1, (hz j).2.2.1⟩
  by_contra hne
  have hgt := grid_growth hc ht ht' hJ hJ' hN' hC
  apply hgt.not_ge
  apply hheight x (highPrimes N (N/J)) _ (fun i => (hrec i).2) _ hne
  intro p hp
  exact ⟨(highPrimes_spec hp).2.1, grid_label (by omega) hJ hN' hp x (fun i => (hrec i).1)⟩

theorem exactDisproofOfHeight (h : RationalHeightBound) :
    ¬ ∃ c ∈ Set.Ioo (0:ℝ) 1,
      Filter.Tendsto (fun n : ℕ => -Real.log (subsetError n) / (n:ℝ)) Filter.atTop (𝓝 c) :=
  exactDisproofOfBoundedLogErrors (bounded_of_height h)

end PrivateReciprocal

end ReciprocalGrid

namespace PrivateReciprocal
open Filter Finset

/-- Generic points suffice. The index records a finite set of polynomials to avoid
and a lower bound on the height parameter. -/
abbrev TestIndex (t : ℕ) := Finset {P : MvPolynomial (Fin t) ℤ // P ≠ 0} × ℕ

def GenericHeightBound : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ T : Finset ℤ, ∀ u : Ultrafilter (TestIndex t),
  ∀ (x : TestIndex t → Fin t → ℤ) (s : TestIndex t → Finset ℕ) (H : TestIndex t → ℝ),
    Tendsto H u atTop →
    (∀ a i, x a i ≠ 0 ∧ Real.log ((x a i).natAbs : ℝ) ≤ H a) →
    (∀ a p, p ∈ s a → p.Prime ∧ HasLabel T (x a) p) →
    (∀ P : MvPolynomial (Fin t) ℤ, P ≠ 0 → ∀ᶠ a in u, MvPolynomial.eval (x a) P ≠ 0) →
    ∀ᶠ a in u, ((t:ℝ) - 2) * Real.log ((∏ p ∈ s a, p : ℕ) : ℝ) ≤ ((t:ℝ) + 1) * H a

theorem height_of_generic (h : GenericHeightBound) : RationalHeightBound := by
  classical
  intro t ht T
  by_contra hn
  push Not at hn
  let poly (a : TestIndex t) := ∏ P ∈ a.1, P.val
  have hp (a : TestIndex t) : poly a ≠ 0 := prod_ne_zero_iff.mpr fun P _ => P.property
  choose x s B hx hs he hbad using fun a : TestIndex t =>
    hn (poly a) (((t:ℝ) + 1) * (a.2 : ℝ)) (hp a)
  let H (a : TestIndex t) := B a + (a.2 : ℝ)
  let u := Ultrafilter.of (atTop : Filter (TestIndex t))
  have hB (a : TestIndex t) : 0 ≤ B a := by
    let i : Fin t := ⟨0, by omega⟩
    have hi : 1 ≤ (x a i).natAbs := Int.natAbs_pos.mpr (hx a i).1
    exact (Real.log_nonneg (by exact_mod_cast hi : (1:ℝ) ≤ (x a i).natAbs)).trans (hx a i).2
  have lim : Tendsto H u atTop := by
    refine tendsto_atTop.2 fun r => ?_
    obtain ⟨n, hn'⟩ := exists_nat_gt r
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop ((∅, n) : TestIndex t)] with a ha
    exact hn'.le.trans ((Nat.cast_le.mpr ha.2).trans (le_add_of_nonneg_left (hB a)))
  have gen (P : MvPolynomial (Fin t) ℤ) (hP : P ≠ 0) :
      ∀ᶠ a in u, MvPolynomial.eval (x a) P ≠ 0 := by
    apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop (({⟨P,hP⟩}, 0) : TestIndex t)] with a ha
    have e := he a
    unfold poly at e
    rw [map_prod] at e
    exact prod_ne_zero_iff.mp e ⟨P,hP⟩ (ha.1 (mem_singleton_self _))
  obtain ⟨a, ha⟩ := (h t ht T u x s H lim (fun a i => ⟨(hx a i).1,
    (hx a i).2.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))⟩) hs gen).exists
  unfold H at ha
  rw [mul_add] at ha
  exact (not_lt_of_ge ha) (hbad a)

end PrivateReciprocal

namespace PrivateReciprocal
open Finset
def labelContent (T : Finset ℤ) := ∏ z ∈ T.erase 0, z.natAbs

theorem labelContent_pos (T : Finset ℤ) : 0 < labelContent T :=
  Finset.prod_pos fun _ hz => Int.natAbs_pos.mpr (mem_erase.mp hz).1

end PrivateReciprocal
noncomputable section
namespace PrivateReciprocal.Tang
open NumberField Height MvPolynomial Finset
open scoped BigOperators

variable {t : ℕ} {T : Finset ℤ}

abbrev Form (t : ℕ) (T : Finset ℤ) :=
  {q : T × T × Fin t × Fin t // (q.1 : ℤ) ≠ 0 ∧ q.2.2.1 ≠ q.2.2.2}
abbrev Coord (t : ℕ) (T : Finset ℤ) := Fin t ⊕ Form t T
abbrev Idx (t : ℕ) (T : Finset ℤ) := Fin t → Coord t T
def a (q : Form t T) : ℤ := q.val.1
def b (q : Form t T) : ℤ := q.val.2.1
def k (q : Form t T) := q.val.2.2.1
def j (q : Form t T) := q.val.2.2.2

def L (q : Form t T) : MvPolynomial (Fin t) ℤ := C (a q) * X (j q) - C (b q) * X (k q)

def val (x : Fin t → ℤ) : Coord t T → ℤ :=
  Sum.elim x fun q => a q * x (j q) - b q * x (k q)
def pt (x : Fin t → ℤ) (l : Coord t T) : ℚ := val x l
def vec (i : Fin t) : Coord t T → ℚ :=
  Sum.elim (fun l => if i = l then 1 else 0)
    fun q => (a q : ℚ) * (if i = j q then 1 else 0) - (b q : ℚ) * (if i = k q then 1 else 0)

def matrixDet_3 (y : Coord t T → ℚ) (z : Fin t → Coord t T → ℚ) (I : Idx t T) :=
  (Matrix.of fun i j => z i (I j) / y (I j)).det

def det (x : Fin t → ℤ) (I : Idx t T) : ℚ := matrixDet_3 (pt x) vec I
def base : Idx t T := Sum.inl

set_option maxHeartbeats 1200000 in
theorem spike (x : Fin t → ℤ) (I : Idx t T) (r : Fin t)
    (h : ∀ u i, u ≠ i → (i = r ∨ u ≠ r) → vec u (I i) = 0) :
    det x I = ∏ i, vec i (I i) / pt x (I i) := by
  unfold det matrixDet_3
  rw [Matrix.det_apply, sum_eq_single 1]
  · simp
  · intro σ _ hn
    have hi : ∃ i, σ i ≠ i ∧ (i = r ∨ σ i ≠ r) := by
      by_cases he : σ r = r
      · by_contra! h'
        apply hn
        apply Equiv.ext
        intro i
        change σ i = i
        by_contra hh
        exact (h' i hh).1 (σ.injective ((h' i hh).2.trans he.symm))
      · exact ⟨r,he,.inl rfl⟩
    obtain ⟨i,hne,hi⟩ := hi
    rw [prod_eq_zero (mem_univ i) (by simp [h _ _ hne hi]), smul_zero]
  · simp

theorem base_eq (x : Fin t → ℤ) (r : Fin t) :
    det x (base (T:=T)) = ∏ i, (x i : ℚ)⁻¹ := by
  rw [spike _ _ r (by intro u i hu _; simp [vec,base,hu])]
  simp [vec,base,pt,val]

def pick {v : Fin t → ℤ} (hv : ∀ i, v i ∈ T) (r : Fin t) (hr : v r ≠ 0) : Idx t T :=
  fun i => if hi : i = r then .inl r
    else .inr ⟨(⟨v r,hv r⟩,⟨v i,hv i⟩,r,i),hr,Ne.symm hi⟩

set_option maxHeartbeats 1200000 in
theorem pick_eq (x : Fin t → ℤ) {v : Fin t → ℤ} (hv : ∀ i, v i ∈ T) (r : Fin t) (hr : v r ≠ 0) :
    det x (pick hv r hr) = ∏ i, (if i = r then (1:ℚ) else (v r : ℚ)) / pt x (pick hv r hr i) := by
  have hi : ∀ u i, u ≠ i → (i = r ∨ u ≠ r) → vec u (pick hv r hr i) = 0 := by
    intro u i hne h
    by_cases he : i = r
    · subst i; simp [pick,vec,hne]
    · simp [pick,he,vec,j,k,h.resolve_left he,hne]
  rw [spike x _ r hi]
  refine prod_congr rfl fun i _ => ?_
  by_cases he : i = r
  · subst i; simp [pick,vec]
  · simp [pick,he,vec,a,j,k]

abbrev Place := FinitePlace ℚ
def fee (w : Place) : ℝ := Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)
def wlog (w : Place) (z : ℤ) : ℝ := -Real.log (w (z : ℚ))

theorem int_le (w : Place) (z : ℤ) : w (z:ℚ) ≤ 1 := by
  have hw : IsNonarchimedean (w ·) := FinitePlace.add_le w
  exact hw.apply_intCast_le_one (map_zero_le w 1) (map_one w) (map_neg_eq_map w)

theorem wlog_nonneg (w : Place) (z : ℤ) : 0 ≤ wlog w z :=
  neg_nonneg.mpr (Real.log_nonpos (w.val.nonneg _) (int_le w z))

theorem wlog_mul (w : Place) {u z : ℤ} (hu : u ≠ 0) (hz : z ≠ 0) :
    wlog w (u*z) = wlog w u + wlog w z := by
  simp only [wlog,Int.cast_mul,map_mul, Real.log_mul ((map_ne_zero w).mpr (Int.cast_ne_zero.mpr hu))
    ((map_ne_zero w).mpr (Int.cast_ne_zero.mpr hz)),neg_add]

theorem wlog_dvd (w : Place) {u z : ℤ} (hz : z ≠ 0) (hu : u ∣ z) : wlog w u ≤ wlog w z := by
  obtain ⟨b,rfl⟩ := hu
  rw [wlog_mul w (left_ne_zero_of_mul hz) (right_ne_zero_of_mul hz)]
  exact le_add_of_nonneg_right (wlog_nonneg _ _)

theorem fee_nonneg (w : Place) : 0 ≤ fee w :=
  Real.log_nonneg (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)

theorem fee_le (w : Place) {z : ℤ} (hz : z ≠ 0) (hne : w (z:ℚ) ≠ 1) :
    fee w ≤ wlog w z := by
  have hp := FinitePlace.apply_mul_absNorm_pow_eq_one w
    (show (z : 𝓞 ℚ) ≠ 0 from Int.cast_ne_zero.mpr hz)
  have hzcast : ((z : 𝓞 ℚ) : ℚ) = (z : ℚ) := by simp
  rw [hzcast] at hp
  generalize multiplicity w.maximalIdeal.asIdeal (Ideal.span {(z : 𝓞 ℚ)}) = m at hp
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (fun h => hne (by simpa [h] using hp))
  have hw : 0 < w (z : ℚ) := FinitePlace.pos_iff.mpr (Int.cast_ne_zero.mpr hz)
  have hn : 0 < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    by exact_mod_cast (zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal))
  have he := congrArg Real.log hp
  rw [Real.log_mul hw.ne' (pow_pos hn _).ne', Real.log_pow, Real.log_one] at he
  have hh := le_mul_of_one_le_left (fee_nonneg w) (show (1:ℝ) ≤ m by exact_mod_cast hm)
  unfold wlog
  unfold fee at *
  linarith

theorem coprime_unit (w : Place) {p q : ℕ} (hp : w (p : ℚ) ≠ 1) (hc : p.Coprime q) :
    w (q : ℚ) = 1 := by
  have aux (z : ℕ) (h : w (z : ℚ) ≠ 1) (a : ℤ) : w ((a:ℚ) * z) < 1 := by
    rw [map_mul]
    have hh : w (z:ℚ) ≤ 1 := by simpa using int_le w z
    exact (mul_le_of_le_one_left (w.val.nonneg _) (int_le w _)).trans_lt (lt_of_le_of_ne hh h)
  by_contra hq
  obtain ⟨a,b,h⟩ := Nat.isCoprime_iff_coprime.mpr hc
  have he : (a:ℚ) * p + (b:ℚ) * q = 1 := by exact_mod_cast h
  have hh := (FinitePlace.add_le w _ _).trans_lt (max_lt (aux p hp a) (aux q hq b))
  simp [he] at hh

theorem wlog_prime (w : Place) {p : ℕ} {s : Finset ℕ}
    (hs : ∀ q ∈ s, q.Prime) (hp : p ∈ s) (hn : w (p : ℚ) ≠ 1) :
    wlog w (∏ q ∈ s, q : ℕ) = wlog w p := by
  have h : w ((∏ q ∈ s, q : ℕ) : ℚ) = w (p : ℚ) := by
    rw [Nat.cast_prod,map_prod,prod_eq_single_of_mem p hp]
    intro q hq hne
    exact coprime_unit w hn ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hne.symm)
  simpa [wlog] using congrArg (fun u => -Real.log u) h

open Classical in
def term (x : Fin t → ℤ) (I : Idx t T) (w : Place) :=
  Real.log (w (det x I)) -
    (if ∃ i, w (pt x (I i)) ≠ 1 then fee w else 0)

theorem base_good (x : Fin t → ℤ) (hx : ∀ i, x i ≠ 0) (r : Fin t) (w : Place) :
    det x (base (T:=T)) ≠ 0 ∧ 0 ≤ term x (base (T:=T)) w := by
  have hp (i : Fin t) : (x i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hx i)
  constructor
  · rw [base_eq _ r]
    exact prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hp i)
  unfold term
  rw [base_eq _ r,map_prod,Real.log_prod (fun i _ =>
    (map_ne_zero w).mpr (inv_ne_zero (hp i)))]
  simp only [map_inv₀,Real.log_inv]
  apply sub_nonneg.mpr
  split
  · next h =>
    obtain ⟨i,hi⟩ := h
    exact (fee_le w (hx i) hi).trans
      (single_le_sum (f := fun i => wlog w (x i)) (fun i _ => wlog_nonneg _ _) (mem_univ i))
  · exact sum_nonneg fun i _ => wlog_nonneg w (x i)

set_option maxHeartbeats 1200000 in
theorem picked_good (x : Fin t → ℤ) (hx : ∀ l : Coord t T, val x l ≠ 0)
    {v : Fin t → ℤ} (hv : ∀ i, v i ∈ T) (r : Fin t) (hr : v r ≠ 0)
    (w : Place) {p : ℕ} (hp : p ≠ 0) (hn : w (p : ℚ) ≠ 1)
    (hd : ∀ i j, (p:ℤ) ∣ x i * v j - x j * v i) :
    det x (pick hv r hr) ≠ 0 ∧
      ((t:ℝ)-2) * wlog w p - ((t:ℝ)-1) * wlog w (labelContent T) ≤ term x (pick hv r hr) w := by
  let I := pick hv r hr
  let f := fun i => (if i = r then (1:ℚ) else (v r:ℚ)) / pt x (I i)
  have hf (i : Fin t) : f i ≠ 0 := by
    apply div_ne_zero
    · split
      · exact one_ne_zero
      · exact Int.cast_ne_zero.mpr hr
    · exact Int.cast_ne_zero.mpr (hx (I i))
  have hl : wlog w (v r) ≤ wlog w (labelContent T) := by
    apply wlog_dvd _ (Int.natCast_ne_zero.mpr (labelContent_pos T).ne')
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact dvd_prod_of_mem Int.natAbs (mem_erase.mpr ⟨hr,hv r⟩)
  have hlog (i : Fin t) (hi : i ≠ r) :
      wlog w p - wlog w (labelContent T) ≤ Real.log (w (f i)) := by
    have hdiv : (p:ℤ) ∣ val x (I i) := by
      simpa [I,pick,hi,val,a,b,j,k,mul_comm] using hd i r
    have hh := wlog_dvd w (hx (I i)) hdiv
    dsimp [f,pt]
    rw [ite_eq_right hi, map_div₀, Real.log_div
      ((map_ne_zero w).mpr (Int.cast_ne_zero.mpr hr))
      ((map_ne_zero w).mpr (Int.cast_ne_zero.mpr (hx (I i))))]
    unfold wlog at *
    linarith
  have hr' : 0 ≤ Real.log (w (f r)) := by
    simp only [f,ite_true,one_div,map_inv₀,Real.log_inv]
    exact wlog_nonneg w (val x (I r))
  constructor
  · rw [pick_eq]
    exact prod_ne_zero_iff.mpr fun i _ => hf i
  unfold term
  rw [pick_eq,map_prod, Real.log_prod (fun i _ => (map_ne_zero w).mpr (hf i))]
  have hlo : (if ∃ i, w (pt x (I i)) ≠ 1 then fee w else 0) ≤ wlog w p := by
    split
    · exact fee_le w (Int.natCast_ne_zero.mpr hp) (by simpa)
    · exact wlog_nonneg w _
  have hsize : ((t:ℝ)-1) * (wlog w p - wlog w (labelContent T)) ≤
      ∑ i ∈ univ.erase r, Real.log (w (f i)) := by
    have hm := sum_le_sum (s := univ.erase r) (fun i hi => hlog i (mem_erase.mp hi).1)
    rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ r),card_univ,Fintype.card_fin,
      Nat.cast_sub (Nat.succ_le_of_lt (Fin.pos r)),Nat.cast_one] at hm
    exact hm
  change _ ≤ ∑ i, Real.log (w (f i)) - (if ∃ i, w (pt x (I i)) ≠ 1 then fee w else 0)
  rw [← sum_erase_add _ _ (mem_univ r)]
  linarith

theorem select_place (ht : 3 ≤ t) (x : Fin t → ℤ) (hx : ∀ l : Coord t T, val x l ≠ 0)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ HasLabel T x p) (w : Place) :
    ∃ I : Idx t T, det x I ≠ 0 ∧
      ((t:ℝ)-2) * wlog w (∏ q ∈ s, q : ℕ) - ((t:ℝ)-1) * wlog w (labelContent T) ≤ term x I w := by
  by_cases hp : ∃ p ∈ s, w (p : ℚ) ≠ 1
  · obtain ⟨p,hp,hn⟩ := hp
    rw [wlog_prime w (fun q hq => (hs q hq).1) hp hn]
    obtain ⟨hprime,v,hv,hv0,hd⟩ := hs p hp
    obtain ⟨r,hr⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
    exact ⟨pick hv r hr,picked_good x hx hv r hr w hprime.ne_zero hn hd⟩
  · push Not at hp
    have he : wlog w (∏ q ∈ s, q : ℕ) = 0 := by
      unfold wlog
      rw [Int.cast_natCast,Nat.cast_prod,map_prod,prod_eq_one hp,Real.log_one,neg_zero]
    rw [he,mul_zero]
    obtain ⟨hd,hh⟩ := base_good (T:=T) x (fun i => hx (.inl i)) ⟨0,by omega⟩ w
    have hm : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
    exact ⟨base,hd,(sub_le_self _ (mul_nonneg (sub_nonneg.mpr hm) (wlog_nonneg _ _))).trans hh⟩

set_option maxHeartbeats 1200000 in
theorem finite_term (x : Fin t → ℤ) (hx : ∀ l : Coord t T, val x l ≠ 0)
    (B : Place → Idx t T) (hd : ∀ w, det x (B w) ≠ 0) :
    Function.HasFiniteSupport (fun w => term x (B w) w) := by
  classical
  let S := (Set.range (det x (T:=T)) ∪ Set.range (pt x (T:=T))) \ {0}
  have hs : S.Finite := ((Set.finite_range _).union (Set.finite_range _)).sdiff
  have hf : (⋃ z ∈ S, {w : Place | w z ≠ 1}).Finite :=
    hs.biUnion fun z hz => FinitePlace.hasFiniteMulSupport (show z ≠ 0 from hz.2)
  apply hf.subset
  intro w hw
  change term x (B w) w ≠ 0 at hw
  by_contra h
  have hu (z : ℚ) (hz : z ∈ S) : w z = 1 := by
    by_contra hn
    exact h (Set.mem_iUnion.mpr ⟨z,Set.mem_iUnion.mpr ⟨hz,hn⟩⟩)
  have hj := hu (det x (B w)) ⟨.inl ⟨B w,rfl⟩,hd w⟩
  have hk (i : Fin t) := hu (pt x (B w i))
    ⟨.inr ⟨B w i,rfl⟩,Int.cast_ne_zero.mpr (hx (B w i))⟩
  exact hw (by simp [term,hj,hk])

theorem finite_wlog (n : ℕ) (hn : n ≠ 0) (c : ℝ) :
    Function.HasFiniteSupport (fun w : Place => c * wlog w n) := by
  have hf : {w : Place | w (n : ℚ) ≠ 1}.Finite :=
    FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.mpr hn)
  apply hf.subset
  intro w hw
  change c * wlog w n ≠ 0 at hw
  intro he
  exact hw (by simp [wlog,he])

theorem sum_wlog (n : ℕ) (hn : n ≠ 0) :
    ∑ᶠ w : Place, wlog w n = Real.log (n : ℝ) := by
  have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have h := FinitePlace.prod_eq_inv_abs_norm hq
  have hh : (∏ᶠ w : Place, w (n:ℚ)) = (n : ℝ)⁻¹ := by
    simpa [Algebra.norm_self,abs_of_nonneg] using h
  simp only [wlog,Int.cast_natCast, finsum_neg_distrib]
  rw [← Real.log_finprod (fun w : Place => (FinitePlace.pos_iff (w:=w)).mpr hq),hh,
    Real.log_inv,neg_neg]

theorem finite_estimate (ht : 3 ≤ t) (x : Fin t → ℤ) (hx : ∀ l : Coord t T, val x l ≠ 0)
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ HasLabel T x p) :
    ∃ B : Place → Idx t T, (∀ w, det x (B w) ≠ 0) ∧
      ((t:ℝ)-2) * Real.log ((∏ q ∈ s, q : ℕ):ℝ) - ((t:ℝ)-1) * Real.log (labelContent T) ≤
        ∑ᶠ w : Place, term x (B w) w := by
  choose B hd hh using select_place ht x hx s hs
  refine ⟨B,hd,?_⟩
  have hn : (∏ q ∈ s, q : ℕ) ≠ 0 := prod_ne_zero_iff.mpr fun q hq => (hs q hq).1.ne_zero
  have ht' := (labelContent_pos T).ne'
  have h1 := finite_wlog _ hn ((t:ℝ)-2)
  have h2 := finite_wlog _ ht' ((t:ℝ)-1)
  rw [← sum_wlog _ hn, ← sum_wlog _ ht', mul_finsum, mul_finsum, ← finsum_sub_distrib h1 h2]
  exact finsum_le_finsum (h1.sub h2) (finite_term x hx B hd) hh

set_option maxHeartbeats 1200000 in
theorem arch_estimate (ht : 3 ≤ t) (x : Fin t → ℤ) (H : ℝ)
    (hx : ∀ i, x i ≠ 0 ∧ Real.log ((x i).natAbs:ℝ) ≤ H) (T : Finset ℤ) :
    det x (base (T:=T)) ≠ 0 ∧
    -((t:ℝ)*H) ≤ ∑ w : InfinitePlace ℚ, (w.mult:ℝ) * Real.log (w (det x (base (T:=T)))) := by
  let r : Fin t := ⟨0,by omega⟩
  have hp (i : Fin t) : (x i : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hx i).1
  constructor
  · rw [base_eq _ r]
    exact prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (hp i)
  have hm : ∑ w : InfinitePlace ℚ, (w.mult:ℝ) = 1 := by
    rw [← Nat.cast_sum,InfinitePlace.sum_mult_eq,Module.finrank_self,Nat.cast_one]
  have hh (w : InfinitePlace ℚ) :
      -((t:ℝ)*H) ≤ Real.log (w (det x (base (T:=T)))) := by
    rw [base_eq _ r,map_prod,Real.log_prod (fun i _ =>
      (map_ne_zero w).mpr (inv_ne_zero (hp i)))]
    have he (i : Fin t) : w (x i : ℚ) = ((x i).natAbs:ℝ) := by
      rw [InfinitePlace.map_intCast,Int.norm_eq_abs]
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    simp only [map_inv₀,Real.log_inv,he,sum_neg_distrib,neg_le_neg_iff]
    calc
      _ ≤ ∑ _ : Fin t, H := sum_le_sum fun i _ => (hx i).2
      _ = _ := by simp
  calc
    _ = ∑ w : InfinitePlace ℚ, (w.mult:ℝ) * -((t:ℝ)*H) := by rw [← sum_mul,hm,one_mul]
    _ ≤ _ := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hh w) (by positivity)
end PrivateReciprocal.Tang
end

section
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open Filter Finset NumberField Module KaehlerDifferential
noncomputable section
namespace PrivateReciprocal.Tang
variable {t : ℕ} {T : Finset ℤ}
abbrev Pl := OAI.NumberTheory.Transcendence.Arith.Place ℚ
open ArithmeticJacobian

def score (x : Fin t → ℤ) (I : Idx t T) (v : Pl) :=
  v.weight * (Real.log (v.abv (det x I)) - penalty v (fun i => pt x (I i)))

theorem score_fin (x : Fin t → ℤ) (I : Idx t T) (w : FinPlace ℚ) :
    score x I (.fin w) = term x I w.mathlib := by
  classical
  have eq (q : ℚ) : w.abv q = 1 ↔ w.mathlib q = 1 := by
    rw [← w.abv_pow_deg]
    exact ⟨fun h => by rw [h,one_pow], fun h => (pow_eq_one_iff_of_nonneg
      (w.abv.nonneg q) w.deg_pos.ne').mp h⟩
  have fm : w.mathlib.maximalIdeal = w := FinitePlace.equivHeightOneSpectrum.apply_symm_apply w
  have logeq : (w.deg : ℝ) * Real.log (w.abv (det x I)) = Real.log (w.mathlib (det x I)) := by
    rw [← Real.log_pow, w.abv_pow_deg]
  have hfee : (w.deg : ℝ) * (Real.log (w.resPrime.val:ℝ) / w.e) = fee w.mathlib := by
    rw [fee, fm, w.absNorm_eq, Nat.cast_pow, Real.log_pow, FinPlace.deg, Nat.cast_mul]
    have h : (w.e:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr w.e_pos.ne'
    field_simp
  simp only [score, OAI.NumberTheory.Transcendence.Arith.Place.weight,
    OAI.NumberTheory.Transcendence.Arith.Place.deg, finrank_self, Nat.cast_one, div_one,
    penalty, OAI.NumberTheory.Transcendence.Arith.Place.abv_fin, eq, step, term, mul_sub, logeq]
  split
  · next h => rw [ite_eq_right (not_exists.mpr fun i => not_not.mpr (h i)),mul_zero]
  · next h => rw [ite_eq_left (not_forall.mp h),hfee]

theorem split_score (x : Fin t → ℤ) (hx : ∀ l : Coord t T, val x l ≠ 0)
    (B : Place → Idx t T) (hd : ∀ w, det x (B w) ≠ 0) :
    let g : Pl → Idx t T := fun v => match v with
      | .inf _ => base
      | .fin w => B w.mathlib
    (∑ᶠ v : Pl, score x (g v) v) =
      (∑ w : InfinitePlace ℚ, (w.mult:ℝ) * Real.log (w (det x (base (T:=T))))) +
      ∑ᶠ w : Place, term x (B w) w := by
  intro g
  have hf : Function.HasFiniteSupport (fun v : Pl => score x (g v) v) := by
    apply ((Set.finite_range (fun w : InfinitePlace ℚ => (OAI.NumberTheory.Transcendence.Arith.Place.inf w))).union
      ((finite_term x hx B hd).image (fun w => OAI.NumberTheory.Transcendence.Arith.Place.fin w.maximalIdeal))).subset
    rintro (w | w) hw
    · exact .inl ⟨w,rfl⟩
    · refine .inr ⟨w.mathlib, ?_, congrArg OAI.NumberTheory.Transcendence.Arith.Place.fin (FinitePlace.equivHeightOneSpectrum.apply_symm_apply w)⟩
      change score x (B w.mathlib) (.fin w) ≠ 0 at hw
      rwa [score_fin] at hw
  rw [OAI.NumberTheory.Transcendence.Arith.Place.finsum_split hf]
  congr 1
  · apply sum_congr rfl
    intro w _
    change score x base (.inf w) = _
    have hpen : penalty (.inf w) (fun i => pt x (base (T:=T) i)) = 0 := by
      unfold penalty
      split <;> rfl
    simp only [score,hpen, sub_zero,finrank_self,Nat.cast_one,div_one, OAI.NumberTheory.Transcendence.Arith.Place.weight,
      OAI.NumberTheory.Transcendence.Arith.Place.deg]
    rfl
  · change (∑ᶠ w : FinPlace ℚ, score x (B w.mathlib) (.fin w)) = _
    simp_rw [score_fin]
    exact finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w => term x (B w) w)
end PrivateReciprocal.Tang
end
end

section
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open Filter Finset NumberField Module KaehlerDifferential
noncomputable section
namespace PrivateReciprocal.Tang
variable {t : ℕ} {T : Finset ℤ}
open Ultrafield IntermediateField
variable {ι : Type} {u : Ultrafilter ι}
abbrev U (u : Ultrafilter ι) := Ultrafield u (fun _ => ℚ)
def liftX (u : Ultrafilter ι) (x : ι → Fin t → ℤ) (i : Fin t) : U u := mk (fun a => (x a i : ℚ))

theorem genericAI (x : ι → Fin t → ℤ)
    (gen : ∀ P : MvPolynomial (Fin t) ℤ, P ≠ 0 → ∀ᶠ a in u, MvPolynomial.eval (x a) P ≠ 0) :
    AlgebraicIndependent ℚ (liftX u x) := by
  let : Algebra.IsAlgebraic ℤ ℚ := ⟨fun q => (IsFractionRing.isAlgebraic_iff ℤ ℚ ℚ).mpr (.of_finite ℚ q)⟩
  let : IsScalarTower ℤ ℚ (U u) := IsScalarTower.of_algebraMap_eq fun z => by simp
  apply AlgebraicIndependent.extendScalars (R := ℤ)
  refine algebraicIndependent_iff.mpr fun P he => ?_
  have hh : MvPolynomial.aeval (liftX u x) P =
      mk (u := u) (F := fun _ => ℚ) (fun a => (MvPolynomial.eval (x a) P : ℚ)) := by
    clear he
    induction P using MvPolynomial.induction_on with
    | C z => rw [MvPolynomial.aeval_C]; simp only [MvPolynomial.eval_C, algebraMap_int_eq, Int.coe_castRingHom]
             exact (map_intCast (mk (u := u) (F := fun _ => ℚ)) z).symm
    | add P Q hp hq =>
      simp only [map_add,Int.cast_add,hp,hq]
      rw [← map_add (mk (u := u) (F := fun _ => ℚ))]; rfl
    | mul_X P i hp =>
      simp only [map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X,Int.cast_mul,hp,liftX]
      rw [← map_mul (mk (u := u) (F := fun _ => ℚ))]; rfl
  by_contra hn
  rw [hh] at he
  obtain ⟨a, h1,h2⟩ := ((gen P hn).and (mk_eq_zero.mp he)).exists
  exact h1 (Int.cast_eq_zero.mp h2)

theorem adjoinTB (y : Fin t → U u) (hy : AlgebraicIndependent ℚ y) :
    IsTranscendenceBasis ℚ (fun i => (⟨y i, subset_adjoin ℚ _ ⟨i,rfl⟩⟩ : adjoin ℚ (Set.range y))) := by
  let K := adjoin ℚ (Set.range y)
  let Y : Fin t → K := fun i => ⟨y i, subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  have top : adjoin ℚ (Set.range Y) = ⊤ := by
    apply IntermediateField.map_injective K.val
    rw [adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  refine IntermediateField.tb_iff.mpr ⟨(AlgHom.algebraicIndependent_iff K.val K.val.injective).mp hy, ?_⟩
  exact top_le_iff.mp (top ▸ (adjoin ℚ (Set.range Y)).le_acl : ⊤ ≤ _)

theorem small (H : ι → ℝ) (lim : Tendsto H u atTop) (x : ι → Fin t → ℤ)
    (hx : ∀ a i, x a i ≠ 0 ∧ Real.log ((x a i).natAbs:ℝ) ≤ H a)
    (z : U u) (hz : z ∈ adjoin ℚ (Set.range (liftX u x))) :
    ∃ C : ℝ, ∀ᶠ a in u, height (rep z a) ≤ C * H a := by
  simp only [height_eq,finrank_self,Nat.cast_one,div_one]
  induction hz using IntermediateField.adjoin_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    refine ⟨1, ?_⟩
    filter_upwards [eventually_rep_mk u (F := fun _ => ℚ) (fun a => (x a i : ℚ))] with a ha
    unfold liftX
    rw [ha,one_mul]
    have hp : 1 ≤ (x a i).natAbs := Int.natAbs_pos.mpr (hx a i).1
    simpa [Rat.logHeight₁_eq_log_max,max_eq_left hp] using (hx a i).2
  | algebraMap q =>
    have hq : mk (u := u) (F := fun _ => ℚ) (fun _ => q) = algebraMap ℚ (U u) q := by
      let f : ℚ →+* U u := (mk (u := u) (F := fun _ => ℚ)).comp (Pi.constRingHom ι ℚ)
      change f q = _
      simp
    refine ⟨1, ?_⟩
    filter_upwards [mk_eq_iff.mp hq,lim.eventually (eventually_ge_atTop (Height.logHeight₁ q))] with a ha h
    rw [← ha,one_mul]; exact h
  | add a b _ _ ha hb =>
    obtain ⟨C,hC⟩ := ha
    obtain ⟨D,hD⟩ := hb
    have he : mk (u := u) (rep a + rep b) = a + b := by rw [map_add,mk_rep,mk_rep]
    refine ⟨1+C+D, ?_⟩
    filter_upwards [mk_eq_iff.mp he,hC,hD, lim.eventually (eventually_ge_atTop
      (Height.totalWeight ℚ * Real.log 2))] with i hi h1 h2 h3
    rw [← hi, Pi.add_apply]
    exact (Height.logHeight₁_add_le _ _).trans (by linarith)
  | inv a _ ha =>
    obtain ⟨C,hC⟩ := ha
    have he : mk (u := u) (rep a)⁻¹ = a⁻¹ := by rw [mk_inv,mk_rep]
    refine ⟨C, ?_⟩
    filter_upwards [mk_eq_iff.mp he,hC] with i hi h1
    rwa [← hi, Pi.inv_apply, Height.logHeight₁_inv]
  | mul a b _ _ ha hb =>
    obtain ⟨C,hC⟩ := ha
    obtain ⟨D,hD⟩ := hb
    have he : mk (u := u) (rep a * rep b) = a * b := by rw [map_mul,mk_rep,mk_rep]
    refine ⟨C+D, ?_⟩
    filter_upwards [mk_eq_iff.mp he,hC,hD] with i hi h1 h2
    rw [← hi,Pi.mul_apply,add_mul]
    exact (Height.logHeight₁_mul_le _ _).trans (add_le_add h1 h2)
end PrivateReciprocal.Tang
end
end

section
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open Filter Finset NumberField Module KaehlerDifferential
noncomputable section
namespace PrivateReciprocal.Tang
variable {t : ℕ} {T : Finset ℤ}
open Ultrafield
variable {ι K : Type} {u : Ultrafilter ι} [Field K] [CharZero K]

def form (y : Fin t → K) : Coord t T → K :=
  Sum.elim y fun q => (a q:K) * y (j q) - (b q:K) * y (k q)

theorem coords (y : Fin t → K) (e : Basis (Fin t) K Ω[K⁄ℚ])
    (he : ∀ i, e i = D ℚ K (y i)) (i : Fin t) (l : Coord t T) :
    e.repr (D ℚ K (form y l)) i = algebraMap ℚ K (vec i l) := by
  have h (j : Fin t) : e.repr (D ℚ K (y j)) i = if i = j then 1 else 0 := by
    rw [← he, Basis.repr_self,Finsupp.single_apply]; simp [eq_comm]
  cases l with
  | inl r => simp [form,vec,h,apply_ite (algebraMap ℚ K)]
  | inr q =>
    simp [form,vec,Derivation.leibniz,h]
    split_ifs <;> simp

theorem mapForm (x : ι → Fin t → ℤ) (y : Fin t → K)
    (φ : K →+* Ultrafield u (fun _ => ℚ))
    (hy : ∀ i, φ (y i) = mk (fun a => (x a i:ℚ))) (l : Coord t T) :
    φ (form y l) = mk (fun a => pt (x a) l) := by
  cases l with
  | inl i => exact hy i
  | inr q =>
    change φ ((a q:K)*y (j q) - (b q:K)*y (k q)) = _
    have eq : (fun r => pt (x r) (.inr q)) =
        (a q : ι → ℚ) * (fun r => (x r (j q):ℚ)) - (b q : ι → ℚ) * (fun r => (x r (k q):ℚ)) := by
      ext r; simp [pt,val]
    rw [eq]; simp only [map_sub,map_mul,map_intCast,hy]

theorem mapDet (x : ι → Fin t → ℤ) (y : Fin t → K)
    (φ : K →+* Ultrafield u (fun _ => ℚ))
    (hy : ∀ i, φ (y i) = mk (fun a => (x a i:ℚ)))
    (e : Basis (Fin t) K Ω[K⁄ℚ]) (he : ∀ i, e i = D ℚ K (y i)) (I : Idx t T) :
    φ (e.det fun j => dlog ℚ (form y (I j))) = mk (fun a => det (x a) I) := by
  let M : Matrix (Fin t) (Fin t) (ι → ℚ) := Matrix.of fun i j r => vec i (I j) / pt (x r) (I j)
  have hm : (fun r => det (x r) I) = M.det := by
    funext r
    exact ((Pi.evalRingHom (fun _ : ι => ℚ) r).map_det M).symm
  rw [hm, Basis.det_apply,RingHom.map_det,RingHom.map_det]
  congr 1
  ext i j
  change φ (e.repr (dlog ℚ (form y (I j))) i) = mk (M i j)
  rw [dlog,map_smul,Finsupp.smul_apply,smul_eq_mul,coords y e he,← div_eq_inv_mul,
    map_div₀,mapForm x y φ hy]
  change _ = mk ((fun _ : ι => vec i (I j)) / (fun r => pt (x r) (I j)))
  rw [mk_div]
  congr 1
  let f : ℚ →+* Ultrafield u (fun _ => ℚ) := (mk (u := u) (F := fun _ => ℚ)).comp (Pi.constRingHom ι ℚ)
  change _ = f (vec i (I j))
  simp
end PrivateReciprocal.Tang
end
end

section
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open Filter Finset NumberField Module KaehlerDifferential Ultrafield Unbounded
noncomputable section
namespace PrivateReciprocal.Tang
variable {t : ℕ} {T : Finset ℤ} {ι K : Type} {u : Ultrafilter ι} [Field K] [CharZero K]

theorem evalRep (φ : K →+* U u) :
    ArithmeticJacobian.IsEval (F := fun _ => ℚ) u (fun z => rep (φ z)) := by
  constructor
  · rw [map_zero]; exact mk_eq_zero.mp (mk_rep _)
  · rw [map_one]; exact mk_eq_mk.mp ((mk_rep _).trans (map_one (Ultrafield.mk (u := u) (F := fun _ => ℚ))).symm)
  · intro a b
    have eq : mk (u := u) (rep (φ (a+b))) = mk (rep (φ a) + rep (φ b)) := by
      rw [map_add,map_add,mk_rep,mk_rep,mk_rep]
    exact mk_eq_mk.mp eq
  · intro a b
    have eq : mk (u := u) (rep (φ (a*b))) = mk (rep (φ a) * rep (φ b)) := by
      rw [map_mul,map_mul,mk_rep,mk_rep,mk_rep]
    exact mk_eq_mk.mp eq

set_option maxHeartbeats 1200000 in
theorem estimate [Algebra.EssFiniteType ℚ K] (h : RelativeJacobianBound)
    (ht : 3 ≤ t) (x : ι → Fin t → ℤ) (H : ι → ℝ) (lim : Tendsto H u atTop)
    (hx : ∀ᶠ r in u, ∀ l : Coord t T, val (x r) l ≠ 0)
    (y : Fin t → K) (φ : K →+* U u) (hy : ∀ i, φ (y i) = liftX u x i)
    (hs : ∀ z : K, ∃ C : ℝ, ∀ᶠ r in u, height (rep (φ z) r) ≤ C * H r)
    (e : Basis (Fin t) K Ω[K⁄ℚ]) (he : ∀ i, e i = D ℚ K (y i)) :
    ∀ᶠ r in u, ∀ g : Pl → Idx t T, (∀ v, det (x r) (g v) ≠ 0) →
      (∑ᶠ v, score (x r) (g v) v) ≤ charge ℚ ℚ + (1/2:ℝ) * H r := by
  classical
  let J (I : Idx t T) := e.det fun i => dlog ℚ (form y (I i))
  have jm (I : Idx t T) : mk (u := u) (F := fun _ => ℚ) (fun r => det (x r) I) = φ (J I) :=
    (mapDet x y φ hy e he I).symm
  have fm (l : Coord t T) : mk (u := u) (F := fun _ => ℚ) (fun r => pt (x r) l) = φ (form y l) :=
    (mapForm x y φ hy l).symm
  have fn (l : Coord t T) : form y l ≠ 0 := by
    apply (map_ne_zero φ).mp
    rw [← fm, mk_ne_zero]
    exact hx.mono fun r hr => Int.cast_ne_zero.mpr (hr l)
  let A := {I : Idx t T // J I ≠ 0}
  have hb : J base ≠ 0 := by
    apply (map_ne_zero φ).mp
    rw [← jm,mk_ne_zero]
    exact hx.mono fun r hr => (arch_estimate ht (x r) (∑ i, |Real.log ((x r i).natAbs:ℝ)|)
      (fun i => ⟨hr (.inl i), (le_abs_self _).trans (single_le_sum (f := fun j =>
      |Real.log ((x r j).natAbs:ℝ)|) (fun j _ => abs_nonneg _) (mem_univ i))⟩) T).1
  let : Nonempty A := ⟨⟨base,hb⟩⟩
  have cheap : NegligibleFieldCost u H (fun _ => ℚ) :=
    ⟨fun _ => 1, fun _ => one_pos, fun C => lim.eventually (eventually_ge_atTop (C 1 * cost 1 ℚ))⟩
  have main := h (F := fun _ => ℚ) (E := fun _ => ℚ) (evalRep φ)
    ⟨1,fun _ => (finrank_self ℚ).le⟩ lim cheap hs e
    (fun (I : A) i => form y (I.val i)) (fun _ _ => fn _) (fun I => J I.val)
    (fun _ => rfl) (fun I => I.property) (show (0:ℝ) < 1/2 by norm_num)
  have hj : ∀ᶠ r in u, ∀ I : Idx t T, det (x r) I = rep (φ (J I)) r :=
    eventually_all.mpr fun I => mk_eq_iff.mp (jm I)
  have hf : ∀ᶠ r in u, ∀ l : Coord t T, pt (x r) l = rep (φ (form y l)) r :=
    eventually_all.mpr fun l => mk_eq_iff.mp (fm l)
  have hz : ∀ᶠ r in u, ∀ I : Idx t T, J I = 0 → det (x r) I = 0 := by
    refine eventually_all.mpr fun I => ?_
    by_cases hi : J I = 0
    · exact (mk_eq_zero.mp ((jm I).trans (by rw [hi,map_zero]))).mono fun _ hr _ => hr
    · exact Eventually.of_forall fun _ heq => (hi heq).elim
  filter_upwards [main,hj,hf,hz] with r hm hjr hfr hzr
  intro g hg
  let sel : Pl → A := fun v => ⟨g v, fun h0 => hg v (hzr _ h0)⟩
  specialize hm sel
  simp only [score,hjr,hfr]
  exact hm
end PrivateReciprocal.Tang
end
end

section
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith
open Filter Finset NumberField Module KaehlerDifferential Ultrafield Unbounded
noncomputable section
namespace PrivateReciprocal.Tang

set_option maxHeartbeats 1200000 in
theorem generic_of_relative (h : RelativeJacobianBound) : GenericHeightBound := by
  classical
  intro t ht T u x s H lim hx hs gen
  have hv : ∀ᶠ r in u, ∀ l : Coord t T, val (x r) l ≠ 0 := by
    apply eventually_all.mpr
    rintro (i | q)
    · exact Eventually.of_forall fun r => (hx r i).1
    · have hl : L q ≠ 0 := by
        intro h0
        have h' := congrArg (MvPolynomial.eval fun i => if i = j q then (1:ℤ) else 0) h0
        have hkj : k q ≠ j q := q.property.2
        have ha : a q ≠ 0 := q.property.1
        simp [L,hkj,ha] at h'
      filter_upwards [gen _ hl] with r hr
      simpa [L,val] using hr
  let K := IntermediateField.adjoin ℚ (Set.range (liftX u x))
  let y : Fin t → K := fun i => ⟨liftX u x i, IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  have tb : IsTranscendenceBasis ℚ y := adjoinTB _ (genericAI x gen)
  let e := OAI.NumberTheory.Transcendence.Fields.kaehlerBasis tb
  have he : ∀ i, e i = D ℚ K (y i) := OAI.NumberTheory.Transcendence.Fields.kaehlerBasis_apply tb
  have hu := estimate h ht x H lim hv y K.val.toRingHom (fun _ => rfl)
    (fun z => small H lim x hx z.val z.property) e he
  let C := charge ℚ ℚ + ((t:ℝ)-1)*Real.log (labelContent T)
  filter_upwards [hv,hu,lim.eventually (eventually_ge_atTop (2*C))] with r hr hu' hC
  obtain ⟨B,hd,hf⟩ := finite_estimate ht (x r) hr (s r) (hs r)
  obtain ⟨hb,ha⟩ := arch_estimate ht (x r) (H r) (hx r) T
  let g : Pl → Idx t T := fun v => match v with
    | .inf _ => base
    | .fin w => B w.mathlib
  have hg : ∀ v, det (x r) (g v) ≠ 0 := by
    rintro (w|w)
    · exact hb
    · exact hd _
  have htotal := (split_score (x r) hr B hd).symm.le.trans (hu' g hg)
  unfold C at hC
  linarith only [htotal,hf,ha,hC]
end PrivateReciprocal.Tang
end
end

theorem Conjectures.Cuts.Refutea2a1b8155c8874938d72ac6d : ¬ (letI := Classical.propDecidable;
open Finset Filter Topology in
let delta (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|};
∃ c ∈ Set.Ioo (0 : ℝ) 1,
      Tendsto (fun N : ℕ => -Real.log (delta N) / N) atTop (𝓝 c)) := by
  exact PrivateReciprocal.exactDisproofOfHeight (PrivateReciprocal.height_of_generic
    (PrivateReciprocal.Tang.generic_of_relative OAI.NumberTheory.Vojta.Unbounded.relativeJacobianBound))
