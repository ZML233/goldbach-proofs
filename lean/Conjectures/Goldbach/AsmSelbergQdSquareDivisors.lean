import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace AsmSelbergQdSquareDivisorsAux

open Finset

private lemma moebius_sq_div_totient_nonneg (n : ℕ) :
    0 ≤ ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (Nat.totient n : ℝ) :=
  div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

private lemma sum_moebius_divisors_real (m : ℕ) :
    ∑ t ∈ m.divisors, (ArithmeticFunction.moebius t : ℝ) = if m = 1 then 1 else 0 := by
  have h : (∑ t ∈ m.divisors, ArithmeticFunction.moebius t) = if m = 1 then 1 else 0 := by
    have h1 := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h1
    exact h1
  have h2 : ((∑ t ∈ m.divisors, ArithmeticFunction.moebius t : ℤ) : ℝ) =
      ((if m = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) := by exact_mod_cast h
  rw [Int.cast_sum] at h2
  rw [h2]
  split_ifs <;> simp

private lemma sum_moebius_divisors_coprime {m L : ℕ} (hm : Squarefree m) :
    ∑ t ∈ m.divisors.filter (fun t => Nat.gcd t L = 1), (ArithmeticFunction.moebius t : ℝ) =
      if m ∣ L then 1 else 0 := by
  set g := Nat.gcd m L
  set m' := m / g
  have hgm : g ∣ m := Nat.gcd_dvd_left m L
  have hgL : g ∣ L := Nat.gcd_dvd_right m L
  have hmul : g * m' = m := Nat.mul_div_cancel' hgm
  have hsq_split : g.Coprime m' ∧ Squarefree g ∧ Squarefree m' := by
    rw [← Nat.squarefree_mul_iff, hmul]
    exact hm
  have hcop_gm' : g.Coprime m' := hsq_split.1
  have hcop_m'L : m'.Coprime L := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpm' : p ∣ m' := dvd_trans hpdvd (Nat.gcd_dvd_left m' L)
    have hpL : p ∣ L := dvd_trans hpdvd (Nat.gcd_dvd_right m' L)
    have hpm : p ∣ m := dvd_trans hpm' (hmul ▸ dvd_mul_left m' g)
    have hpg : p ∣ g := Nat.dvd_gcd hpm hpL
    have hp1 : p ∣ 1 := by
      rw [← hcop_gm'.gcd_eq_one]
      exact Nat.dvd_gcd hpg hpm'
    exact hp.not_dvd_one hp1
  have hm_ne : m ≠ 0 := hm.ne_zero
  have hm'_ne : m' ≠ 0 := hsq_split.2.2.ne_zero
  have hfilt : m.divisors.filter (fun t => Nat.gcd t L = 1) = m'.divisors := by
    ext t
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨ht_dvd, _⟩, htL⟩
      refine ⟨?_, hm'_ne⟩
      have htg : t.Coprime g := Nat.Coprime.coprime_dvd_right hgL htL
      rw [← hmul] at ht_dvd
      exact htg.dvd_of_dvd_mul_left ht_dvd
    · rintro ⟨ht_dvd, _⟩
      refine ⟨⟨dvd_trans ht_dvd (hmul ▸ dvd_mul_left m' g), hm_ne⟩, ?_⟩
      exact hcop_m'L.coprime_dvd_left ht_dvd
  rw [hfilt, sum_moebius_divisors_real]
  have hm'_eq_one : m' = 1 ↔ m ∣ L := by
    constructor
    · intro h1
      rw [← hmul, h1, mul_one]
      exact hgL
    · intro hmdvd
      have hg_eq : g = m := Nat.gcd_eq_left hmdvd
      have hg_pos : 0 < g := Nat.pos_of_ne_zero (hg_eq ▸ hm_ne)
      exact (Nat.mul_right_inj hg_pos.ne').mp (by rw [hmul, hg_eq, mul_one])
  by_cases h : m ∣ L
  · simp [hm'_eq_one.mpr h, h]
  · simp [mt hm'_eq_one.mp h, h]

private lemma sum_divisors_moebius_sq_div_totient {L : ℕ} (hL : 1 ≤ L) :
    ∑ u ∈ L.divisors, ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) =
      (L : ℝ) / (Nat.totient L : ℝ) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun n => ((ArithmeticFunction.moebius n : ℝ) ^ 2) / (Nat.totient n : ℝ), by simp⟩
  have hf_mult : f.IsMultiplicative := by
    rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
    refine ⟨by simp [f], fun {a b} _ _ hab => ?_⟩
    simp only [f, ArithmeticFunction.coe_mk]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab,
      Nat.totient_mul hab]
    push_cast
    ring
  have hfz_mult : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    hf_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have hmain : ∀ n : ℕ, 0 < n →
      (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
        (n : ℝ) / (Nat.totient n : ℝ) := by
    intro n
    induction n using Nat.recOnPosPrimePosCoprime with
    | zero => intro h0; exact (lt_irrefl 0 h0).elim
    | one =>
      intro _
      rw [ArithmeticFunction.coe_mul_zeta_apply]
      simp [f]
    | prime_pow p k hp hk =>
      intro _
      rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp,
        Finset.sum_range_succ']
      cases k with
      | zero => exact (lt_irrefl 0 hk).elim
      | succ k' =>
        rw [Finset.sum_range_succ']
        have hzero : ∑ i ∈ Finset.range k', f (p ^ (i + 1 + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          simp only [f, ArithmeticFunction.coe_mk]
          have hmu : ArithmeticFunction.moebius (p ^ (i + 1 + 1)) = 0 := by
            rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
            simp
          simp [hmu]
        rw [hzero, zero_add]
        simp only [f, ArithmeticFunction.coe_mk, Nat.zero_add, pow_zero, pow_one,
          ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp,
          Nat.totient_one, Nat.totient_prime hp, Nat.totient_prime_pow hp hk]
        have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
        have hpm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_lt.le, Nat.cast_one]
        have hsub_ne : (p : ℝ) - 1 ≠ 0 := by linarith
        have hpk : (p : ℝ) ^ (k' + 1) = (p : ℝ) ^ k' * (p : ℝ) := pow_succ (p : ℝ) k'
        simp only [Nat.add_sub_cancel, Int.cast_one, Int.cast_neg, one_pow, neg_sq,
          Nat.cast_one, div_one, Nat.cast_mul, Nat.cast_pow, hpm1, hpk]
        field_simp [hsub_ne, hp_pos.ne']
        ring
    | coprime a b ha hb hab iha ihb =>
      intro _
      rw [hfz_mult.map_mul_of_coprime hab, iha (by omega), ihb (by omega), Nat.totient_mul hab]
      push_cast
      ring
  have hres := hmain L (by omega)
  rw [ArithmeticFunction.coe_mul_zeta_apply] at hres
  simpa [f] using hres

private lemma coprime_lcm_iff {a b c : ℕ} :
    Nat.gcd (Nat.lcm a b) c = 1 ↔ Nat.gcd a c = 1 ∧ Nat.gcd b c = 1 := by
  change Nat.Coprime (Nat.lcm a b) c ↔ Nat.Coprime a c ∧ Nat.Coprime b c
  constructor
  · intro h
    exact ⟨h.coprime_dvd_left (Nat.dvd_lcm_left a b),
      h.coprime_dvd_left (Nat.dvd_lcm_right a b)⟩
  · rintro ⟨ha, hb⟩
    exact (ha.mul_left hb).coprime_dvd_left
      (Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a))

private lemma lam_div_self_eq {D N d : ℕ} {G : ℝ}
    (hd1 : 1 ≤ d) (hdD : d ≤ D) (hdN : Nat.gcd d N = 1) :
    (((ArithmeticFunction.moebius d : ℝ) * (d : ℝ)) / ((Nat.totient d : ℝ) * G) *
      ∑ r ∈ (Finset.Icc 1 (D / d)).filter (fun r => Nat.gcd r (d * N) = 1),
        ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)) / (d : ℝ) =
    ((ArithmeticFunction.moebius d : ℝ) / G) *
      ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ d ∣ k),
        ((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ) := by
  by_cases hsq : Squarefree d
  · have hd_pos : 0 < d := by omega
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hphi_ne : (Nat.totient d : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
    have hleft :
        (((ArithmeticFunction.moebius d : ℝ) * (d : ℝ)) / ((Nat.totient d : ℝ) * G) *
          ∑ r ∈ (Finset.Icc 1 (D / d)).filter (fun r => Nat.gcd r (d * N) = 1),
            ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)) / (d : ℝ) =
        ((ArithmeticFunction.moebius d : ℝ) / G) *
          ((Nat.totient d : ℝ)⁻¹ *
            ∑ r ∈ (Finset.Icc 1 (D / d)).filter (fun r => Nat.gcd r (d * N) = 1),
              ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)) := by
      set S := ∑ r ∈ (Finset.Icc 1 (D / d)).filter (fun r => Nat.gcd r (d * N) = 1),
        ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)
      have hcoef : ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ)) / ((Nat.totient d : ℝ) * G) / (d : ℝ) =
          ((ArithmeticFunction.moebius d : ℝ) / G) * (Nat.totient d : ℝ)⁻¹ := by
        by_cases hG : G = 0
        · simp [hG]
        · field_simp [hd_ne, hphi_ne, hG]
      calc (((ArithmeticFunction.moebius d : ℝ) * (d : ℝ)) / ((Nat.totient d : ℝ) * G) * S) / (d : ℝ)
          = (((ArithmeticFunction.moebius d : ℝ) * (d : ℝ)) / ((Nat.totient d : ℝ) * G) / (d : ℝ)) * S := by ring
        _ = ((ArithmeticFunction.moebius d : ℝ) / G) * ((Nat.totient d : ℝ)⁻¹ * S) := by
            rw [hcoef]; ring
    rw [hleft]
    congr 1
    rw [Finset.mul_sum]
    -- Restrict both sums to Squarefree elements
    have hS1 :
        ∑ r ∈ (Finset.Icc 1 (D / d)).filter (fun r => Nat.gcd r (d * N) = 1),
          (Nat.totient d : ℝ)⁻¹ * (((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)) =
        ∑ r ∈ ((Finset.Icc 1 (D / d)).filter (fun r => Nat.gcd r (d * N) = 1)).filter Squarefree,
          (Nat.totient d : ℝ)⁻¹ * (((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r hr hnot
      have hnsq : ¬ Squarefree r := by
        simpa [Finset.mem_filter, hr] using hnot
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    have hS2 :
        ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ d ∣ k),
          ((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ) =
        ∑ k ∈ ((Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ d ∣ k)).filter Squarefree,
          ((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      have hnsq : ¬ Squarefree k := by
        simpa [Finset.mem_filter, hk] using hnot
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    rw [hS1, hS2]
    refine Finset.sum_nbij (fun r => d * r) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      obtain ⟨⟨⟨hr1, hrD⟩, hrcop⟩, hrsq⟩ := hr
      have hcop_rd : r.Coprime d := (Nat.coprime_mul_iff_right.mp hrcop).1
      have hcop_rN : r.Coprime N := (Nat.coprime_mul_iff_right.mp hrcop).2
      have hcop_dr : d.Coprime r := hcop_rd.symm
      have hcop_dN : d.Coprime N := hdN
      refine ⟨⟨⟨?_, ?_⟩, hcop_dN.mul_left hcop_rN, dvd_mul_right d r⟩,
        (Nat.squarefree_mul_iff.mpr ⟨hcop_dr, hsq, hrsq⟩)⟩
      · exact Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd_pos.ne' (by omega))
      · exact (Nat.le_div_iff_mul_le hd_pos).mp hrD |> fun h => by rwa [mul_comm] at h
    · intro r1 _ r2 _ h
      exact Nat.eq_of_mul_eq_mul_left hd_pos h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
      obtain ⟨⟨⟨hk1, hkD⟩, hkN, hdk⟩, hksq⟩ := hk
      refine ⟨k / d, ?_, Nat.mul_div_cancel' hdk⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdk
      have hsplit := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hksq)
      have hcop_dk : d.Coprime (k / d) := hsplit.1
      have hsq_r : Squarefree (k / d) := hsplit.2.2
      have hr1 : 1 ≤ k / d :=
        Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
      have hrD : k / d ≤ D / d := (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm, hmul]; exact hkD)
      have hcop_rN : (k / d).Coprime N := (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hkN)).2
      have hcop_rdN : (k / d).Coprime (d * N) :=
        Nat.coprime_mul_iff_right.mpr ⟨hcop_dk.symm, hcop_rN⟩
      exact ⟨⟨⟨hr1, hrD⟩, hcop_rdN⟩, hsq_r⟩
    · intro r hr
      simp only [Finset.mem_filter] at hr
      obtain ⟨⟨_, hrcop⟩, hrsq⟩ := hr
      have hcop_dr : d.Coprime r := (Nat.coprime_mul_iff_right.mp hrcop).1.symm
      have hsq_dr : Squarefree (d * r) := Nat.squarefree_mul_iff.mpr ⟨hcop_dr, hsq, hrsq⟩
      rw [Nat.totient_mul hcop_dr]
      have hmu_r : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hrsq
      have hmu_dr : (ArithmeticFunction.moebius (d * r) : ℝ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq_dr
      rw [hmu_r, hmu_dr]
      push_cast
      ring
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

private lemma inner_sum_eval {D N L e : ℕ} {G : ℝ}
    (he1 : 1 ≤ e) (heD : e ≤ D) (heLN : Nat.gcd e (L * N) = 1) :
    let lam : ℕ → ℝ := fun d =>
      if Nat.gcd d N = 1 then
        ((ArithmeticFunction.moebius d : ℝ) * (d : ℝ)) / ((Nat.totient d : ℝ) * G) *
          ∑ r ∈ (Finset.Icc 1 (D / d)).filter (fun r => Nat.gcd r (d * N) = 1),
            ((ArithmeticFunction.moebius r : ℝ) ^ 2) / (Nat.totient r : ℝ)
      else 0
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d), lam d / (d : ℝ) =
      ((ArithmeticFunction.moebius e : ℝ) / ((Nat.totient e : ℝ) * G)) *
        ∑ u ∈ (Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1),
          ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by
  intro lam
  have he_pos : 0 < e := by omega
  have heL : e.Coprime L := (Nat.coprime_mul_iff_right.mp heLN).1
  have heN : e.Coprime N := (Nat.coprime_mul_iff_right.mp heLN).2
  -- Step 1: Rewrite lam d / d using lam_div_self_eq
  have hstep1 :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d), lam d / (d : ℝ) =
      G⁻¹ * ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d),
        ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ e ∣ k),
          if d ∣ k then
            (ArithmeticFunction.moebius d : ℝ) *
              (((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ))
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    obtain ⟨⟨hd1, hdD⟩, hdLN, hed⟩ := hd
    have hdN : Nat.gcd d N = 1 := (Nat.coprime_mul_iff_right.mp hdLN).2
    dsimp only [lam]
    rw [ite_eq_left hdN, lam_div_self_eq hd1 hdD hdN]
    have hfilt :
        ((Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ e ∣ k)).filter (fun k => d ∣ k) =
        (Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ d ∣ k) := by
      ext k
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hk1, hkN, _⟩, hdk⟩
        exact ⟨hk1, hkN, hdk⟩
      · rintro ⟨hk1, hkN, hdk⟩
        exact ⟨⟨hk1, hkN, dvd_trans hed hdk⟩, hdk⟩
    rw [← Finset.sum_filter, hfilt, ← Finset.mul_sum]
    ring
  rw [hstep1, Finset.sum_comm]
  -- Step 2: Evaluate the inner sum over d for each k
  have hstep2 :
      ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ e ∣ k),
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d),
          (if d ∣ k then
            (ArithmeticFunction.moebius d : ℝ) *
              (((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ))
          else 0) =
      ∑ k ∈ ((Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ e ∣ k)).filter Squarefree,
        if (k / e) ∣ L then
          (ArithmeticFunction.moebius e : ℝ) *
            (((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ))
        else 0 := by
    have hdrop :
        ∑ k ∈ (Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ e ∣ k),
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d),
            (if d ∣ k then
              (ArithmeticFunction.moebius d : ℝ) *
                (((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ))
            else 0) =
        ∑ k ∈ ((Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ e ∣ k)).filter Squarefree,
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d),
            (if d ∣ k then
              (ArithmeticFunction.moebius d : ℝ) *
                (((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ))
            else 0) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro k hk hnot
      have hnsq : ¬ Squarefree k := by simpa [Finset.mem_filter, hk] using hnot
      apply Finset.sum_eq_zero
      intro d _
      split_ifs <;> simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    rw [hdrop]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨⟨hk1, hkD⟩, hkN, hek⟩, hksq⟩ := hk
    set u := k / e
    have hmul : e * u = k := Nat.mul_div_cancel' hek
    have hsplit := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hksq)
    have hcop_eu : e.Coprime u := hsplit.1
    have hsq_u : Squarefree u := hsplit.2.2
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    have hbij :
        ∑ d ∈ ((Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d)).filter (fun d => d ∣ k),
          (ArithmeticFunction.moebius d : ℝ) =
        (ArithmeticFunction.moebius e : ℝ) *
          ∑ t ∈ u.divisors.filter (fun t => Nat.gcd t L = 1),
            (ArithmeticFunction.moebius t : ℝ) := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun t => e * t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc] at ht ⊢
        obtain ⟨⟨htu, hu_ne⟩, htL⟩ := ht
        have ht1 : 1 ≤ t := Nat.pos_of_dvd_of_pos htu (Nat.pos_of_ne_zero hu_ne)
        have het_dvd_k : e * t ∣ k := hmul ▸ mul_dvd_mul_left e htu
        have het1 : 1 ≤ e * t := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero he_pos.ne' (by omega))
        have hetD : e * t ≤ D := le_trans (Nat.le_of_dvd (by omega) het_dvd_k) hkD
        have hetN : (e * t).Coprime N := Nat.Coprime.coprime_dvd_left het_dvd_k hkN
        have hetL : (e * t).Coprime L := heL.mul_left htL
        exact ⟨⟨⟨het1, hetD⟩, Nat.coprime_mul_iff_right.mpr ⟨hetL, hetN⟩, dvd_mul_right e t⟩,
          het_dvd_k⟩
      · intro t1 _ t2 _ h
        exact Nat.eq_of_mul_eq_mul_left he_pos h
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hd
        obtain ⟨⟨⟨_, _⟩, hdLN, hed⟩, hdk⟩ := hd
        refine ⟨d / e, ?_, Nat.mul_div_cancel' hed⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors]
        have hdmul : e * (d / e) = d := Nat.mul_div_cancel' hed
        have htu : d / e ∣ u := (mul_dvd_mul_iff_left he_pos.ne').mp (by rw [hdmul, hmul]; exact hdk)
        have htL : (d / e).Coprime L :=
          (Nat.coprime_mul_iff_left.mp (hdmul.symm ▸ (Nat.coprime_mul_iff_right.mp hdLN).1)).2
        exact ⟨⟨htu, hsq_u.ne_zero⟩, htL⟩
      · intro t ht
        simp only [Finset.mem_filter, Nat.mem_divisors] at ht
        have hcop_et : e.Coprime t := hcop_eu.coprime_dvd_right ht.1.1
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_et]
        push_cast
        ring
    rw [hbij, sum_moebius_divisors_coprime hsq_u]
    split_ifs <;> ring
  rw [hstep2]
  -- Step 3: Case split on Squarefree e
  by_cases hsq_e : Squarefree e
  · have hsum_eq :
        ∑ k ∈ ((Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ e ∣ k)).filter Squarefree,
          (if k / e ∣ L then
            (ArithmeticFunction.moebius e : ℝ) *
              (((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ))
          else 0) =
        ((ArithmeticFunction.moebius e : ℝ) / (Nat.totient e : ℝ)) *
          ∑ u ∈ (Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1),
            ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by
      rw [← Finset.sum_filter]
      have hdrop_u :
          ∑ u ∈ (Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1),
            ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) =
          ∑ u ∈ ((Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1)).filter Squarefree,
            ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro u hu hnot
        have hnsq : ¬ Squarefree u := by simpa [Finset.mem_filter, hu] using hnot
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      rw [hdrop_u, Finset.mul_sum]
      symm
      refine Finset.sum_nbij (fun u => e * u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
        obtain ⟨⟨⟨hu1, huD⟩, huL, hucop⟩, husq⟩ := hu
        have hcop_ue : u.Coprime e := (Nat.coprime_mul_iff_right.mp hucop).1
        have hcop_uN : u.Coprime N := (Nat.coprime_mul_iff_right.mp hucop).2
        have heu1 : 1 ≤ e * u := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero he_pos.ne' (by omega))
        have heuD : e * u ≤ D := (Nat.le_div_iff_mul_le he_pos).mp huD |> fun h => by rwa [mul_comm] at h
        refine ⟨⟨⟨⟨heu1, heuD⟩, heN.mul_left hcop_uN, dvd_mul_right e u⟩,
          Nat.squarefree_mul_iff.mpr ⟨hcop_ue.symm, hsq_e, husq⟩⟩, ?_⟩
        rwa [Nat.mul_div_cancel_left u he_pos]
      · intro u1 _ u2 _ h
        exact Nat.eq_of_mul_eq_mul_left he_pos h
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk
        obtain ⟨⟨⟨⟨hk1, hkD⟩, hkN, hek⟩, hksq⟩, hkeL⟩ := hk
        refine ⟨k / e, ?_, Nat.mul_div_cancel' hek⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        have hmul : e * (k / e) = k := Nat.mul_div_cancel' hek
        have hsplit := Nat.squarefree_mul_iff.mp (hmul.symm ▸ hksq)
        have hu1 : 1 ≤ k / e :=
          Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
        have huD : k / e ≤ D / e :=
          (Nat.le_div_iff_mul_le he_pos).mpr (by rw [mul_comm, hmul]; exact hkD)
        have hcop_uN : (k / e).Coprime N := (Nat.coprime_mul_iff_left.mp (hmul.symm ▸ hkN)).2
        have hcop_ueN : (k / e).Coprime (e * N) :=
          Nat.coprime_mul_iff_right.mpr ⟨hsplit.1.symm, hcop_uN⟩
        exact ⟨⟨⟨hu1, huD⟩, hkeL, hcop_ueN⟩, hsplit.2.2⟩
      · intro u hu
        simp only [Finset.mem_filter] at hu
        obtain ⟨⟨_, _, hucop⟩, husq⟩ := hu
        have hcop_eu : e.Coprime u := (Nat.coprime_mul_iff_right.mp hucop).1.symm
        have hsq_eu : Squarefree (e * u) := Nat.squarefree_mul_iff.mpr ⟨hcop_eu, hsq_e, husq⟩
        rw [Nat.totient_mul hcop_eu]
        have hmu_u : (ArithmeticFunction.moebius u : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree husq
        have hmu_eu : (ArithmeticFunction.moebius (e * u) : ℝ) ^ 2 = 1 := by
          exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq_eu
        rw [hmu_u, hmu_eu]
        push_cast
        ring
    rw [hsum_eq]
    ring
  · have hzero :
        ∑ k ∈ ((Finset.Icc 1 D).filter (fun k => Nat.gcd k N = 1 ∧ e ∣ k)).filter Squarefree,
          (if k / e ∣ L then
            (ArithmeticFunction.moebius e : ℝ) *
              (((ArithmeticFunction.moebius k : ℝ) ^ 2) / (Nat.totient k : ℝ))
          else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_filter] at hk
      exact (hsq_e (hk.2.squarefree_of_dvd hk.1.2.2)).elim
    rw [hzero, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq_e]
    simp

end AsmSelbergQdSquareDivisorsAux

theorem Conjectures.Goldbach.AsmSelbergQdSquareDivisors : (by
  classical
  exact (
∀ (D N L : Nat), 1 ≤ D → 1 ≤ N → 1 ≤ L →
  let G : Real := Finset.sum ((Finset.Icc 1 D).filter (fun e => Nat.gcd e N = 1))
    (fun e => ((ArithmeticFunction.moebius e : Real) ^ 2) / (Nat.totient e : Real));
  let lam : Nat → Real := fun d =>
    if Nat.gcd d N = 1 then
      ((ArithmeticFunction.moebius d : Real) * (d : Real)) / ((Nat.totient d : Real) * G) *
        Finset.sum ((Finset.Icc 1 (D / d)).filter (fun r => Nat.gcd r (d * N) = 1))
          (fun r => ((ArithmeticFunction.moebius r : Real) ^ 2) / (Nat.totient r : Real))
    else 0;
  let QD : Real := Finset.sum (Finset.Icc 1 D) (fun d1 =>
    Finset.sum (Finset.Icc 1 D) (fun d2 =>
      if Nat.gcd (Nat.lcm d1 d2) (L * N) = 1 then
        (lam d1 * lam d2) / (Nat.lcm d1 d2 : Real)
      else 0));
  (QD = (G ^ 2)⁻¹ * Finset.sum ((Finset.Icc 1 D).filter (fun e => Nat.gcd e (L * N) = 1))
    (fun e => (((ArithmeticFunction.moebius e : Real) ^ 2) / (Nat.totient e : Real)) *
      (Finset.sum ((Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1))
        (fun u => ((ArithmeticFunction.moebius u : Real) ^ 2) / (Nat.totient u : Real))) ^ 2)) ∧
  (QD ≤ G⁻¹ * ((L : Real) / (Nat.totient L : Real)) ^ 2)
)) := by
  classical
  intro D N L hD hN hL G lam QD
  have hG_ge_one : 1 ≤ G := by
    have h1_mem : 1 ∈ (Finset.Icc 1 D).filter (fun e => Nat.gcd e N = 1) := by
      simp [hD]
    have hle := Finset.single_le_sum
      (f := fun e => ((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ))
      (fun e _ => AsmSelbergQdSquareDivisorsAux.moebius_sq_div_totient_nonneg e) h1_mem
    simpa [G] using hle
  have hG_pos : 0 < G := by linarith
  have hG_ne : G ≠ 0 := hG_pos.ne'
  set SD := (Finset.Icc 1 D).filter (fun e => Nat.gcd e (L * N) = 1) with hSD_def
  -- Part 1: Exact identity for QD
  have hQD_eq :
      QD = (G ^ 2)⁻¹ * Finset.sum SD
        (fun e => (((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ)) *
          (Finset.sum ((Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1))
            (fun u => ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ))) ^ 2) := by
    -- Rewrite QD over SD × SD and expand 1 / lcm = gcd / (d1 * d2)
    have h1 :
        QD = ∑ d1 ∈ SD, ∑ d2 ∈ SD,
          (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) * (Nat.gcd d1 d2 : ℝ) := by
      dsimp only [QD]
      rw [hSD_def, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d1 hd1 => ?_
      rw [Finset.sum_filter]
      by_cases h1LN : Nat.gcd d1 (L * N) = 1
      · rw [ite_eq_left h1LN]
        refine Finset.sum_congr rfl fun d2 hd2 => ?_
        by_cases h2LN : Nat.gcd d2 (L * N) = 1
        · have hlcm : Nat.gcd (Nat.lcm d1 d2) (L * N) = 1 :=
            AsmSelbergQdSquareDivisorsAux.coprime_lcm_iff.mpr ⟨h1LN, h2LN⟩
          rw [ite_eq_left h2LN, ite_eq_left hlcm]
          simp only [Finset.mem_Icc] at hd1 hd2
          have hd1_ne : (d1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hd2_ne : (d2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hlcm_ne : (Nat.lcm d1 d2 : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.lcm_ne_zero (by omega) (by omega))
          have hgl : (Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
            exact_mod_cast Nat.gcd_mul_lcm d1 d2
          field_simp [hd1_ne, hd2_ne, hlcm_ne]
          calc lam d1 * lam d2 * (d1 : ℝ) * (d2 : ℝ)
              = lam d1 * lam d2 * ((d1 : ℝ) * (d2 : ℝ)) := by ring
            _ = lam d1 * lam d2 * ((Nat.gcd d1 d2 : ℝ) * (Nat.lcm d1 d2 : ℝ)) := by rw [← hgl]
            _ = lam d1 * lam d2 * (Nat.lcm d1 d2 : ℝ) * (Nat.gcd d1 d2 : ℝ) := by ring
        · have hlcm : ¬ Nat.gcd (Nat.lcm d1 d2) (L * N) = 1 := by
            rw [AsmSelbergQdSquareDivisorsAux.coprime_lcm_iff]
            exact fun h => h2LN h.2
          rw [ite_eq_right h2LN, ite_eq_right hlcm]
      · rw [ite_eq_right h1LN]
        apply Finset.sum_eq_zero
        intro d2 _
        have hlcm : ¬ Nat.gcd (Nat.lcm d1 d2) (L * N) = 1 := by
          rw [AsmSelbergQdSquareDivisorsAux.coprime_lcm_iff]
          exact fun h => h1LN h.1
        rw [ite_eq_right hlcm]
    -- Expand gcd d1 d2 = ∑ e ∈ SD, if e ∣ d1 ∧ e ∣ d2 then totient e else 0
    have h2 :
        ∑ d1 ∈ SD, ∑ d2 ∈ SD,
          (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) * (Nat.gcd d1 d2 : ℝ) =
        ∑ e ∈ SD, (Nat.totient e : ℝ) *
          (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d),
            lam d / (d : ℝ)) ^ 2 := by
      have hgcd_expand : ∀ d1 ∈ SD, ∀ d2 ∈ SD,
          (Nat.gcd d1 d2 : ℝ) =
            ∑ e ∈ SD, if e ∣ d1 ∧ e ∣ d2 then (Nat.totient e : ℝ) else 0 := by
        intro d1 hd1 d2 hd2
        simp only [hSD_def, Finset.mem_filter, Finset.mem_Icc] at hd1 hd2
        rw [← Finset.sum_filter]
        have hset : SD.filter (fun e => e ∣ d1 ∧ e ∣ d2) = (Nat.gcd d1 d2).divisors := by
          ext e
          simp only [hSD_def, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
          constructor
          · rintro ⟨⟨⟨_, _⟩, _⟩, he1, he2⟩
            exact ⟨Nat.dvd_gcd he1 he2, (Nat.gcd_pos_of_pos_left d2 (by omega)).ne'⟩
          · rintro ⟨heg, hg_ne⟩
            have he1 : e ∣ d1 := dvd_trans heg (Nat.gcd_dvd_left d1 d2)
            have he2 : e ∣ d2 := dvd_trans heg (Nat.gcd_dvd_right d1 d2)
            have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he1 (by omega)
            have heD : e ≤ D := le_trans (Nat.le_of_dvd (by omega) he1) hd1.1.2
            have heLN : Nat.gcd e (L * N) = 1 :=
              Nat.Coprime.coprime_dvd_left he1 hd1.2
            exact ⟨⟨⟨he_pos, heD⟩, heLN⟩, he1, he2⟩
        rw [hset]
        exact_mod_cast (Nat.sum_totient (Nat.gcd d1 d2)).symm
      calc ∑ d1 ∈ SD, ∑ d2 ∈ SD,
            (lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)) * (Nat.gcd d1 d2 : ℝ)
          = ∑ d1 ∈ SD, ∑ d2 ∈ SD, ∑ e ∈ SD,
              if e ∣ d1 ∧ e ∣ d2 then
                (Nat.totient e : ℝ) * ((lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)))
              else 0 := by
            refine Finset.sum_congr rfl fun d1 hd1 => Finset.sum_congr rfl fun d2 hd2 => ?_
            rw [hgcd_expand d1 hd1 d2 hd2, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            split_ifs <;> ring
        _ = ∑ d1 ∈ SD, ∑ e ∈ SD, ∑ d2 ∈ SD,
              if e ∣ d1 ∧ e ∣ d2 then
                (Nat.totient e : ℝ) * ((lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)))
              else 0 := by
            refine Finset.sum_congr rfl fun d1 _ => Finset.sum_comm
        _ = ∑ e ∈ SD, ∑ d1 ∈ SD, ∑ d2 ∈ SD,
              if e ∣ d1 ∧ e ∣ d2 then
                (Nat.totient e : ℝ) * ((lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)))
              else 0 := Finset.sum_comm
        _ = ∑ e ∈ SD, (Nat.totient e : ℝ) *
              (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d),
                lam d / (d : ℝ)) ^ 2 := by
            refine Finset.sum_congr rfl fun e _ => ?_
            have hfilt_e :
                SD.filter (fun d => e ∣ d) =
                (Finset.Icc 1 D).filter (fun d => Nat.gcd d (L * N) = 1 ∧ e ∣ d) := by
              ext d; simp [hSD_def, and_assoc]
            rw [← hfilt_e, sq]
            symm
            calc (Nat.totient e : ℝ) *
                  ((∑ d1 ∈ SD.filter (fun d => e ∣ d), lam d1 / (d1 : ℝ)) *
                    (∑ d2 ∈ SD.filter (fun d => e ∣ d), lam d2 / (d2 : ℝ)))
                = (Nat.totient e : ℝ) *
                    ∑ d1 ∈ SD.filter (fun d => e ∣ d),
                      (lam d1 / (d1 : ℝ)) * (∑ d2 ∈ SD.filter (fun d => e ∣ d), lam d2 / (d2 : ℝ)) := by
                  rw [Finset.sum_mul]
              _ = ∑ d1 ∈ SD.filter (fun d => e ∣ d),
                    (Nat.totient e : ℝ) *
                      ((lam d1 / (d1 : ℝ)) * (∑ d2 ∈ SD.filter (fun d => e ∣ d), lam d2 / (d2 : ℝ))) := by
                  rw [Finset.mul_sum]
              _ = ∑ d1 ∈ SD, if e ∣ d1 then
                    (Nat.totient e : ℝ) *
                      ((lam d1 / (d1 : ℝ)) * (∑ d2 ∈ SD.filter (fun d => e ∣ d), lam d2 / (d2 : ℝ)))
                  else 0 := by
                  rw [Finset.sum_filter]
              _ = ∑ d1 ∈ SD, ∑ d2 ∈ SD,
                    if e ∣ d1 ∧ e ∣ d2 then
                      (Nat.totient e : ℝ) * ((lam d1 / (d1 : ℝ)) * (lam d2 / (d2 : ℝ)))
                    else 0 := by
                  refine Finset.sum_congr rfl fun d1 _ => ?_
                  by_cases he1 : e ∣ d1
                  · rw [ite_eq_left he1, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter]
                    refine Finset.sum_congr rfl fun d2 _ => ?_
                    by_cases he2 : e ∣ d2
                    · simp [he1, he2]
                    · simp [he1, he2]
                  · rw [ite_eq_right he1]
                    symm
                    apply Finset.sum_eq_zero
                    intro d2 _
                    simp [he1]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    simp only [hSD_def, Finset.mem_filter, Finset.mem_Icc] at he
    obtain ⟨⟨he1, heD⟩, heLN⟩ := he
    rw [AsmSelbergQdSquareDivisorsAux.inner_sum_eval he1 heD heLN]
    have hphi_ne : (Nat.totient e : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
    field_simp [hphi_ne, hG_ne]
  refine ⟨hQD_eq, ?_⟩
  -- Part 2: Upper bound QD ≤ G⁻¹ * (L / φ(L))²
  rw [hQD_eq]
  have hinner_bound : ∀ e ∈ SD,
      (Finset.sum ((Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1))
        (fun u => ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ))) ^ 2 ≤
      ((L : ℝ) / (Nat.totient L : ℝ)) ^ 2 := by
    intro e _
    have hsum_nonneg :
        0 ≤ Finset.sum ((Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1))
          (fun u => ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)) :=
      Finset.sum_nonneg fun u _ => AsmSelbergQdSquareDivisorsAux.moebius_sq_div_totient_nonneg u
    have hsum_le :
        Finset.sum ((Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1))
          (fun u => ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ)) ≤
        (L : ℝ) / (Nat.totient L : ℝ) := by
      rw [← AsmSelbergQdSquareDivisorsAux.sum_divisors_moebius_sq_div_totient hL]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ =>
        AsmSelbergQdSquareDivisorsAux.moebius_sq_div_totient_nonneg u)
      intro u hu
      simp only [Finset.mem_filter, Nat.mem_divisors] at hu ⊢
      exact ⟨hu.2.1, by omega⟩
    exact pow_le_pow_left₀ hsum_nonneg hsum_le 2
  have hsum_e_le :
      Finset.sum SD
        (fun e => (((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ)) *
          (Finset.sum ((Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1))
            (fun u => ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ))) ^ 2) ≤
      Finset.sum SD
        (fun e => (((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ)) *
          ((L : ℝ) / (Nat.totient L : ℝ)) ^ 2) := by
    refine Finset.sum_le_sum fun e he => ?_
    exact mul_le_mul_of_nonneg_left (hinner_bound e he)
      (AsmSelbergQdSquareDivisorsAux.moebius_sq_div_totient_nonneg e)
  have hSD_le_G :
      Finset.sum SD (fun e => ((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ)) ≤ G := by
    dsimp only [G]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ =>
      AsmSelbergQdSquareDivisorsAux.moebius_sq_div_totient_nonneg e)
    intro e he
    simp only [hSD_def, Finset.mem_filter] at he ⊢
    exact ⟨he.1, (Nat.coprime_mul_iff_right.mp he.2).2⟩
  calc (G ^ 2)⁻¹ * Finset.sum SD
        (fun e => (((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ)) *
          (Finset.sum ((Finset.Icc 1 (D / e)).filter (fun u => u ∣ L ∧ Nat.gcd u (e * N) = 1))
            (fun u => ((ArithmeticFunction.moebius u : ℝ) ^ 2) / (Nat.totient u : ℝ))) ^ 2)
      ≤ (G ^ 2)⁻¹ * Finset.sum SD
        (fun e => (((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ)) *
          ((L : ℝ) / (Nat.totient L : ℝ)) ^ 2) := by
        exact mul_le_mul_of_nonneg_left hsum_e_le (by positivity)
    _ = (G ^ 2)⁻¹ * (Finset.sum SD
          (fun e => ((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ))) *
          ((L : ℝ) / (Nat.totient L : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul]; ring
    _ ≤ (G ^ 2)⁻¹ * G * ((L : ℝ) / (Nat.totient L : ℝ)) ^ 2 := by
        have h1 : (G ^ 2)⁻¹ * Finset.sum SD
            (fun e => ((ArithmeticFunction.moebius e : ℝ) ^ 2) / (Nat.totient e : ℝ)) ≤
            (G ^ 2)⁻¹ * G :=
          mul_le_mul_of_nonneg_left hSD_le_G (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = G⁻¹ * ((L : ℝ) / (Nat.totient L : ℝ)) ^ 2 := by
        field_simp [hG_ne]
