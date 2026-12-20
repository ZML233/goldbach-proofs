import Mathlib
import Conjectures.TriangleLogSaving.SF4V2.Arith
import Conjectures.TriangleLogSaving.SF4V2.Kernel
import Conjectures.TriangleLogSaving.SF4V2.Abel
import Conjectures.TriangleLogSaving.SF9

namespace Conjectures.TriangleLogSaving.SF10V2Aux

open Finset Real MeasureTheory Filter Topology
open Conjectures.TriangleLogSaving.SF4V2

noncomputable section

private lemma sf10_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)))
        ((hf0 a (Finset.mem_insert_self _ _)).trans (hfg a (Finset.mem_insert_self _ _)))

private lemma sf10_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, (1 : ℝ) ≤ f i) : (1 : ℝ) ≤ ∏ i ∈ s, f i := by
  simpa using sf10_prod_le_prod (fun _ _ => zero_le_one) hf

private lemma sf10_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        Real.mul_rpow (hf a (Finset.mem_insert_self _ _))
          (Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma sf10_integrable_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma sf10_integral_finset_sum {ι : Type*} {μ : Measure ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha,
        MeasureTheory.integral_add (hf a (Finset.mem_insert_self _ _))
          (sf10_integrable_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))),
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma sf10_mult_trunc_le_prod (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (hf1 : f 1 = 1)
    (hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, f n) ≤
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (∑ k ∈ Finset.range (N + 1), f (p ^ k)) := by
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let S := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ P)
  have hS_eq : S = Finset.Icc 1 N := by
    ext n; simp only [S, P, Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    intro hn p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    exact ⟨⟨hpr.one_le, (Nat.le_of_dvd (by omega) hdvd).trans hn.2⟩, hpr⟩
  have hgeneral : ∀ (Q : Finset ℕ), (∀ p ∈ Q, p.Prime) →
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ Q), f n) ≤
        ∏ p ∈ Q, ∑ k ∈ Finset.range (N + 1), f (p ^ k) := by
    intro Q
    induction Q using Finset.induction_on with
    | empty =>
        intro _
        rw [Finset.prod_empty]
        have hsub : (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
          intro n hn
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
          have hemp : n.primeFactors = ∅ := by
            ext p; simp only [Finset.notMem_empty, iff_false]
            intro hp
            exact Finset.notMem_empty p ((Finset.mem_filter.mp hn).2 p hp)
          have heq1 : n = 1 := by
            by_contra hne
            obtain ⟨p, hpr, hdvd⟩ := Nat.exists_prime_and_dvd hne
            have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
            rw [hemp] at hmem; exact Finset.notMem_empty p hmem
          simp [heq1]
        calc (∑ n ∈ (Finset.Icc 1 N).filter _, f n)
            ≤ ∑ n ∈ ({1} : Finset ℕ), f n := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf0 _)
          _ = 1 := by simp [hf1]
    | @insert q Q hqnot ih =>
        intro hQpr
        have hqpr : q.Prime := hQpr q (Finset.mem_insert_self q Q)
        have hQpr' : ∀ p ∈ Q, p.Prime := fun p hp => hQpr p (Finset.mem_insert_of_mem hp)
        rw [Finset.prod_insert hqnot]
        let A := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ insert q Q)
        let B := (Finset.Icc 1 N).filter (fun n => ∀ p ∈ n.primeFactors, p ∈ Q)
        let img := (Finset.range (N + 1) ×ˢ B).image (fun km => q ^ km.1 * km.2)
        have hAsub : A ⊆ img := by
          intro n hn
          have hnIcc : n ∈ Finset.Icc 1 N := (Finset.mem_filter.mp hn).1
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
          have hnN : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
          have hnp : ∀ p ∈ n.primeFactors, p ∈ insert q Q := (Finset.mem_filter.mp hn).2
          let k := n.factorization q
          let m := n / q ^ k
          have hqk_dvd : q ^ k ∣ n := Nat.ordProj_dvd n q
          have hmul : q ^ k * m = n := Nat.mul_div_cancel' hqk_dvd
          have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hmul; omega)
          have hm_le : m ≤ N := (Nat.le_mul_of_pos_left m (pow_pos hqpr.pos k)).trans (hmul ▸ hnN)
          have hk_le : k < N + 1 := by
            have h1 : k < 2 ^ k := Nat.lt_two_pow_self
            have h2 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hqpr.two_le k
            have h3 : q ^ k ≤ n := Nat.le_of_dvd (by omega) hqk_dvd
            omega
          have hq_not_dvd_m : ¬ q ∣ m := by
            intro hqdiv
            have hqk1 : q ^ (k + 1) ∣ n := by
              rw [pow_succ, ← hmul]; exact Nat.mul_dvd_mul_left (q ^ k) hqdiv
            have hord := (hqpr.pow_dvd_iff_le_factorization (by omega)).mp hqk1
            omega
          have hmB : m ∈ B := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, fun p hp => ?_⟩
            have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
            have hpdvd_m : p ∣ m := Nat.dvd_of_mem_primeFactors hp
            have hpdvd_n : p ∣ n := hpdvd_m.trans (by rw [← hmul]; exact dvd_mul_left m (q ^ k))
            have hp_in := hnp p (Nat.mem_primeFactors.mpr ⟨hpr, hpdvd_n, by omega⟩)
            rcases Finset.mem_insert.mp hp_in with rfl | hpQ
            · exact absurd hpdvd_m hq_not_dvd_m
            · exact hpQ
          exact Finset.mem_image.mpr ⟨(k, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_le, hmB⟩, hmul⟩
        have hcop_km : ∀ km ∈ Finset.range (N + 1) ×ˢ B, Nat.Coprime (q ^ km.1) km.2 := by
          intro km hkm
          have hmB := (Finset.mem_product.mp hkm).2
          have hm1 : 1 ≤ km.2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmB).1).1
          refine Nat.Coprime.pow_left km.1 ?_
          rw [hqpr.coprime_iff_not_dvd]
          intro hdvd
          have hqQ := (Finset.mem_filter.mp hmB).2 q (Nat.mem_primeFactors.mpr ⟨hqpr, hdvd, by omega⟩)
          exact hqnot hqQ
        have hsum_img : (∑ n ∈ img, f n) ≤
            (∑ k ∈ Finset.range (N + 1), f (q ^ k)) * ∑ m ∈ B, f m := by
          calc (∑ n ∈ img, f n)
              ≤ ∑ km ∈ Finset.range (N + 1) ×ˢ B, f (q ^ km.1 * km.2) :=
                Finset.sum_image_le_of_nonneg (fun _ _ => hf0 _)
            _ = ∑ km ∈ Finset.range (N + 1) ×ˢ B, f (q ^ km.1) * f km.2 :=
                Finset.sum_congr rfl (fun km hkm => hfmul _ _ (hcop_km km hkm))
            _ = (∑ k ∈ Finset.range (N + 1), f (q ^ k)) * ∑ m ∈ B, f m := by
                rw [Finset.sum_product, Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])
        calc (∑ n ∈ A, f n)
            ≤ ∑ n ∈ img, f n := Finset.sum_le_sum_of_subset_of_nonneg hAsub (fun _ _ _ => hf0 _)
          _ ≤ (∑ k ∈ Finset.range (N + 1), f (q ^ k)) * ∑ m ∈ B, f m := hsum_img
          _ ≤ (∑ k ∈ Finset.range (N + 1), f (q ^ k)) * ∏ p ∈ Q, ∑ k ∈ Finset.range (N + 1), f (p ^ k) :=
              mul_le_mul_of_nonneg_left (ih hQpr') (Finset.sum_nonneg (fun _ _ => hf0 _))
  have hres := hgeneral P (fun p hp => (Finset.mem_filter.mp hp).2)
  change (∑ n ∈ S, f n) ≤ _ at hres
  rwa [hS_eq] at hres

private lemma sf10C_rpow_one_eighth_bound {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, 1 ≤ a →
      (∑' d : ℕ, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) ≤ C * (a : ℝ) ^ ξ := by
  let P₀ : ℕ := max 256 ⌈(2 : ℝ) ^ (1 / ξ)⌉₊
  have hsum98 : Summable (fun n : ℕ => (8 : ℝ) / (n : ℝ) ^ (9 / 8 : ℝ)) := by
    have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (9 / 8 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    simpa only [div_eq_mul_inv] using h1.mul_left (8 : ℝ)
  let Ksmall : ℝ := ∏ p ∈ (Finset.Icc 1 P₀).filter Nat.Prime, (1 + (3 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1))
  have hKsmall_pos : 0 < Ksmall := by
    refine Finset.prod_pos (fun p hp => ?_)
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hgt1 : 1 < (p : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_lt_rpow (by exact_mod_cast hpr.one_lt) (by norm_num)
    have hnn : 0 ≤ (3 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
    linarith
  let Ctot : ℝ := Ksmall * Real.exp (∑' n : ℕ, (8 : ℝ) / (n : ℝ) ^ (9 / 8 : ℝ))
  refine ⟨Ctot, mul_pos hKsmall_pos (Real.exp_pos _), ?_⟩
  intro a ha
  let f : ℕ → ℝ := fun d => if d = 0 then 0 else |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)
  have hf_eq : (fun d : ℕ => |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) = f := by
    ext d; unfold f
    by_cases hd : d = 0
    · subst hd; simp [sf4C]
    · simp [hd]
  rw [hf_eq]
  have hf0 : ∀ n, 0 ≤ f n := fun n => by unfold f; split_ifs <;> positivity
  have hf1 : f 1 = 1 := by unfold f; simp [sf4C_one]
  have hfmul : ∀ m n, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n hcop
    by_cases hm : m = 0
    · subst hm; simp [f]
    by_cases hn : n = 0
    · subst hn; simp [f]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    unfold f
    rw [ite_eq_right hmn, ite_eq_right hm, ite_eq_right hn,
      sf4C_mul_coprime a hcop, abs_mul, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n), mul_div_mul_comm]
  have hgeom : ∀ (p N : ℕ), p.Prime →
      (∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
        1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := by
    intro p N hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
    have hr_pos : 0 < (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hp0 _
    have hr_gt1 : 1 < (p : ℝ) ^ (1 / 8 : ℝ) :=
      Real.one_lt_rpow (by linarith) (by norm_num)
    let r : ℝ := ((p : ℝ) ^ (1 / 8 : ℝ))⁻¹
    have hr0 : 0 < r := inv_pos.mpr hr_pos
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    have hsplit : (∑ k ∈ Finset.range (N + 1), f (p ^ k)) =
        1 + ∑ j ∈ Finset.range N, |sf4Factor a p| * r ^ (j + 1) := by
      rw [Finset.sum_range_succ', pow_zero, hf1, add_comm]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hne : p ^ (j + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
      unfold f
      rw [ite_eq_right hne, sf4C_prime_pow a p (j + 1) hp (by omega), abs_mul, abs_pow,
        abs_neg, abs_one, one_pow, one_mul, Nat.cast_pow,
        ← Real.rpow_natCast (p : ℝ) (j + 1), ← Real.rpow_mul hp0.le,
        mul_comm ((j + 1 : ℕ) : ℝ) (1 / 8 : ℝ), Real.rpow_mul hp0.le,
        Real.rpow_natCast, div_eq_mul_inv, inv_pow]
    rw [hsplit]
    have hgeom_sum : (∑ j ∈ Finset.range N, r ^ (j + 1)) ≤ r / (1 - r) := by
      have h1 : (∑ j ∈ Finset.range N, r ^ (j + 1)) = r * ∑ j ∈ Finset.range N, r ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h1, geom_sum_eq hr1.ne]
      have hnum : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
        rw [← neg_div_neg_eq]; ring
      rw [hnum, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      have : 0 ≤ r ^ N := pow_nonneg hr0.le N
      nlinarith
    have hr_eq : r / (1 - r) = 1 / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := by
      unfold r
      field_simp [hr_pos.ne', (show (p : ℝ) ^ (1 / 8 : ℝ) - 1 ≠ 0 by linarith)]
    calc 1 + ∑ j ∈ Finset.range N, |sf4Factor a p| * r ^ (j + 1)
        = 1 + |sf4Factor a p| * ∑ j ∈ Finset.range N, r ^ (j + 1) := by rw [← Finset.mul_sum]
      _ ≤ 1 + |sf4Factor a p| * (r / (1 - r)) :=
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeom_sum (abs_nonneg _)))
      _ = 1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := by rw [hr_eq, mul_one_div]
  refine Real.tsum_le_of_sum_range_le hf0 (fun N => ?_)
  have hrange_le : (∑ n ∈ Finset.range N, f n) ≤ ∑ n ∈ Finset.Icc 1 N, f n := by
    have hsub : (Finset.range N).filter (fun n => 1 ≤ n) ⊆ Finset.Icc 1 N := by
      intro n hn; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hn ⊢; omega
    have h0eq : (∑ n ∈ Finset.range N, f n) = ∑ n ∈ (Finset.range N).filter (fun n => 1 ≤ n), f n := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => 1 ≤ n)]
      have hzero : (∑ n ∈ (Finset.range N).filter (fun n => ¬ 1 ≤ n), f n) = 0 :=
        Finset.sum_eq_zero (fun n hn => by
          have : n = 0 := by have := (Finset.mem_filter.mp hn).2; omega
          subst this; simp [f])
      linarith
    rw [h0eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf0 _)
  let P := (Finset.Icc 1 N).filter Nat.Prime
  let Psm := P.filter (fun p => p ≤ P₀)
  let Plg := P.filter (fun p => ¬ p ≤ P₀)
  let Pdiv := Plg.filter (fun p => p ∣ a)
  let Pgood := Plg.filter (fun p => ¬ p ∣ a)
  have hPsplit1 : (∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) =
      (∏ p ∈ Psm, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) *
      (∏ p ∈ Plg, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun p => p ≤ P₀) _).symm
  have hPsplit2 : (∏ p ∈ Plg, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) =
      (∏ p ∈ Pdiv, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) *
      (∏ p ∈ Pgood, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) :=
    (Finset.prod_filter_mul_prod_filter_not Plg (fun p => p ∣ a) _).symm
  have hsm_le : (∏ p ∈ Psm, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤ Ksmall := by
    have h1 : (∏ p ∈ Psm, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
        ∏ p ∈ Psm, (1 + (3 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1)) := by
      refine sf10_prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => hf0 _)) (fun p hp => ?_)
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      have hgt1 : 1 < (p : ℝ) ^ (1 / 8 : ℝ) :=
        Real.one_lt_rpow (by exact_mod_cast hpr.one_lt) (by norm_num)
      exact (hgeom p N hpr).trans (add_le_add le_rfl
        (div_le_div_of_nonneg_right (sf4Factor_abs_le_three hpr) (by linarith)))
    have hsub : Psm ⊆ (Finset.Icc 1 P₀).filter Nat.Prime := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_le, (Finset.mem_filter.mp hp).2⟩, hpr⟩
    have hge1 : ∀ p ∈ (Finset.Icc 1 P₀).filter Nat.Prime,
        (1 : ℝ) ≤ 1 + (3 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp hp).2
      have hgt1 : 1 < (p : ℝ) ^ (1 / 8 : ℝ) :=
        Real.one_lt_rpow (by exact_mod_cast hpr.one_lt) (by norm_num)
      have : 0 ≤ (3 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) := div_nonneg (by norm_num) (by linarith)
      linarith
    have hsub_le : (∏ p ∈ Psm, (1 + (3 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1))) ≤ Ksmall := by
      unfold Ksmall
      rw [← Finset.prod_sdiff hsub]
      have h1s : (1 : ℝ) ≤ ∏ p ∈ (Finset.Icc 1 P₀).filter Nat.Prime \ Psm,
          (1 + (3 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1)) :=
        sf10_one_le_prod (fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1)
      have hnn : 0 ≤ ∏ p ∈ Psm, (1 + (3 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1)) :=
        Finset.prod_nonneg (fun p hp => by linarith [hge1 p (hsub hp)])
      exact le_mul_of_one_le_left hnn h1s
    exact h1.trans hsub_le
  have hdiv_le : (∏ p ∈ Pdiv, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤ (a : ℝ) ^ ξ := by
    have h1 : (∏ p ∈ Pdiv, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
        ∏ p ∈ Pdiv, (p : ℝ) ^ ξ := by
      refine sf10_prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => hf0 _)) (fun p hp => ?_)
      have hplg := (Finset.mem_filter.mp hp).1
      have hdiv_a : p ∣ a := (Finset.mem_filter.mp hp).2
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hplg).1).2
      have hpgt : P₀ < p := Nat.lt_of_not_le (Finset.mem_filter.mp hplg).2
      have hp256 : (256 : ℝ) ≤ (p : ℝ) := by
        have : 256 ≤ P₀ := le_max_left _ _
        exact_mod_cast (show 256 ≤ p by omega)
      have hp18_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)]; norm_num
          _ = (256 : ℝ) ^ (1 / 8 : ℝ) := by norm_num
          _ ≤ (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) hp256 (by norm_num)
      have hfac1 : |sf4Factor a p| = 1 := by unfold sf4Factor; simp [hdiv_a]
      have hle2 : 1 + |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) ≤ 2 := by
        rw [hfac1]
        have : (1 : ℝ) / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by linarith)
        linarith
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ξ := by
        have hceil : (2 : ℝ) ^ (1 / ξ) ≤ (p : ℝ) := by
          have h1 : ⌈(2 : ℝ) ^ (1 / ξ)⌉₊ ≤ P₀ := le_max_right _ _
          have h2 : (⌈(2 : ℝ) ^ (1 / ξ)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / ξ)⌉₊ ≤ p by omega)
          exact (Nat.le_ceil _).trans h2
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ξ)) ^ ξ := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hξ.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ ξ := Real.rpow_le_rpow (by positivity) hceil hξ.le
      exact (hgeom p N hpr).trans (hle2.trans h2le)
    have hsub : Pdiv ⊆ a.primeFactors := by
      intro p hp
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
      exact Nat.mem_primeFactors.mpr ⟨hpr, (Finset.mem_filter.mp hp).2, by omega⟩
    have hge1 : ∀ p ∈ a.primeFactors, (1 : ℝ) ≤ (p : ℝ) ^ ξ := fun p hp =>
      Real.one_le_rpow (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le) hξ.le
    have h2 : (∏ p ∈ Pdiv, (p : ℝ) ^ ξ) ≤ ∏ p ∈ a.primeFactors, (p : ℝ) ^ ξ := by
      rw [← Finset.prod_sdiff hsub]
      have h1s : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors \ Pdiv, (p : ℝ) ^ ξ :=
        sf10_one_le_prod (fun p hp => hge1 p (Finset.mem_sdiff.mp hp).1)
      have hnn : 0 ≤ ∏ p ∈ Pdiv, (p : ℝ) ^ ξ :=
        Finset.prod_nonneg (fun p hp => by linarith [hge1 p (hsub hp)])
      exact le_mul_of_one_le_left hnn h1s
    have h3 : (∏ p ∈ a.primeFactors, (p : ℝ) ^ ξ) ≤ (a : ℝ) ^ ξ := by
      rw [← sf10_finset_prod_rpow a.primeFactors (fun p => (p : ℝ)) ξ (fun _ _ => Nat.cast_nonneg _)]
      refine Real.rpow_le_rpow (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)) ?_ hξ.le
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd a)
    exact h1.trans (h2.trans h3)
  have hgood_le : (∏ p ∈ Pgood, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
      Real.exp (∑' n : ℕ, (8 : ℝ) / (n : ℝ) ^ (9 / 8 : ℝ)) := by
    have h1 : (∏ p ∈ Pgood, ∑ k ∈ Finset.range (N + 1), f (p ^ k)) ≤
        ∏ p ∈ Pgood, Real.exp ((8 : ℝ) / (p : ℝ) ^ (9 / 8 : ℝ)) := by
      refine sf10_prod_le_prod (fun _ _ => Finset.sum_nonneg (fun _ _ => hf0 _)) (fun p hp => ?_)
      have hplg := (Finset.mem_filter.mp hp).1
      have hnd : ¬ p ∣ a := (Finset.mem_filter.mp hp).2
      have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hplg).1).2
      have hpgt : 256 < p := by
        have hgtP : P₀ < p := Nat.lt_of_not_le (Finset.mem_filter.mp hplg).2
        have : 256 ≤ P₀ := le_max_left _ _
        omega
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hp18_ge2 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) := by
        have h256 : (256 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 256 ≤ p by omega)
        calc (2 : ℝ) = ((2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) := by
              rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num)]; norm_num
          _ = (256 : ℝ) ^ (1 / 8 : ℝ) := by norm_num
          _ ≤ (p : ℝ) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) h256 (by norm_num)
      have hfac : |sf4Factor a p| ≤ 4 / (p : ℝ) := sf4Factor_abs_le_four_div hpr hnd (by omega)
      have hsub_ge : (1 / 2 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) ≤ (p : ℝ) ^ (1 / 8 : ℝ) - 1 := by linarith
      have hterm_le : |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1) ≤ 8 / (p : ℝ) ^ (9 / 8 : ℝ) := by
        calc |sf4Factor a p| / ((p : ℝ) ^ (1 / 8 : ℝ) - 1)
            ≤ (4 / (p : ℝ)) / ((1 / 2 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ)) :=
              div_le_div₀ (by positivity) hfac (by positivity) hsub_ge
          _ = 8 / ((p : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ)) := by ring
          _ = 8 / (p : ℝ) ^ (9 / 8 : ℝ) := by
              congr 1
              rw [show (p : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (1 / 8 : ℝ) by rw [Real.rpow_one],
                ← Real.rpow_add hp0]
              norm_num
      exact (hgeom p N hpr).trans ((add_le_add le_rfl hterm_le).trans
        (by linarith [Real.add_one_le_exp ((8 : ℝ) / (p : ℝ) ^ (9 / 8 : ℝ))]))
    rw [← Real.exp_sum] at h1
    exact h1.trans (Real.exp_le_exp.mpr
      (hsum98.sum_le_tsum Pgood (fun n _ => by positivity)))
  have hnn_div : 0 ≤ ∏ p ∈ Pdiv, ∑ k ∈ Finset.range (N + 1), f (p ^ k) :=
    Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf0 _))
  have hnn_good : 0 ≤ ∏ p ∈ Pgood, ∑ k ∈ Finset.range (N + 1), f (p ^ k) :=
    Finset.prod_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hf0 _))
  calc (∑ n ∈ Finset.range N, f n)
      ≤ ∑ n ∈ Finset.Icc 1 N, f n := hrange_le
    _ ≤ ∏ p ∈ P, ∑ k ∈ Finset.range (N + 1), f (p ^ k) := sf10_mult_trunc_le_prod f hf0 hf1 hfmul N
    _ = (∏ p ∈ Psm, _) * ((∏ p ∈ Pdiv, _) * (∏ p ∈ Pgood, _)) := by rw [hPsplit1, hPsplit2]
    _ ≤ Ksmall * ((a : ℝ) ^ ξ * Real.exp (∑' n : ℕ, (8 : ℝ) / (n : ℝ) ^ (9 / 8 : ℝ))) :=
        mul_le_mul hsm_le (mul_le_mul hdiv_le hgood_le hnn_good (by positivity))
          (mul_nonneg hnn_div hnn_good) hKsmall_pos.le
    _ = Ctot * (a : ℝ) ^ ξ := by unfold Ctot; ring

lemma sf10C_tail_quarter_bound {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a D : ℕ), 1 ≤ a →
      Summable (fun d : ℕ => if D < d then |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) else 0) ∧
      (∑' d : ℕ, if D < d then |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) else 0) ≤
        C * (a : ℝ) ^ ξ * ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := sf10C_rpow_one_eighth_bound hξ
  refine ⟨C, hC, fun a D ha => ?_⟩
  have hsum18 := sf4C_div_rpow_one_eighth_summable ha
  have hMpos : (0 : ℝ) < ((max D 1 : ℕ) : ℝ) := by
    have : 1 ≤ max D 1 := le_max_right D 1
    exact_mod_cast this
  have hle : ∀ d : ℕ, (if D < d then |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) else 0) ≤
      ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) * (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) := by
    intro d
    split_ifs with hd
    · have hd1 : 1 ≤ d := by omega
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hMd : ((max D 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (max_le hd.le hd1)
      have hrpow : (d : ℝ) ^ (-1 / 8 : ℝ) ≤ ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hMpos hMd (by norm_num)
      have hsplit : |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) =
          (d : ℝ) ^ (-1 / 8 : ℝ) * (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) := by
        rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by norm_num, Real.rpow_neg hd0.le, ← div_eq_inv_mul,
          div_div, ← Real.rpow_add hd0]
        norm_num
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right hrpow (by positivity)
    · positivity
  have hsum_tail : Summable (fun d : ℕ => if D < d then |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) else 0) :=
    Summable.of_nonneg_of_le (fun d => by split_ifs <;> positivity) hle (hsum18.mul_left _)
  refine ⟨hsum_tail, ?_⟩
  calc (∑' d : ℕ, if D < d then |sf4C a d| / (d : ℝ) ^ (1 / 4 : ℝ) else 0)
      ≤ ∑' d : ℕ, ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) * (|sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ)) :=
        hsum_tail.tsum_le_tsum hle (hsum18.mul_left _)
    _ = ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) * ∑' d : ℕ, |sf4C a d| / (d : ℝ) ^ (1 / 8 : ℝ) :=
        tsum_mul_left
    _ ≤ ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) * (C * (a : ℝ) ^ ξ) :=
        mul_le_mul_of_nonneg_left (hbd a ha) (by positivity)
    _ = C * (a : ℝ) ^ ξ * ((max D 1 : ℕ) : ℝ) ^ (-1 / 8 : ℝ) := by ring

private lemma sf10_card_multiples_Ioc (M q : ℕ) (hq : 0 < q) :
    ((Finset.Ioc 0 M).filter (fun n => q ∣ n)).card = M / q := by
  have heq : (Finset.Ioc 0 M).filter (fun n => q ∣ n) = (Finset.Ioc 0 (M / q)).image (fun k => q * k) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hn0, hnM⟩, ⟨k, rfl⟩⟩
      have hk0 : 0 < k := by
        by_contra h; have : k = 0 := by omega
        subst this; simp at hn0
      have hkM : k ≤ M / q := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; exact hnM)
      exact ⟨k, ⟨hk0, hkM⟩, rfl⟩
    · rintro ⟨k, ⟨hk0, hkM⟩, rfl⟩
      have hmul : q * k ≤ M := by
        have := (Nat.le_div_iff_mul_le hq).mp hkM
        linarith [mul_comm k q]
      exact ⟨⟨Nat.mul_pos hq hk0, hmul⟩, dvd_mul_right q k⟩
  rw [heq, Finset.card_image_of_injective _ (fun a b hab => Nat.eq_of_mul_eq_mul_left hq hab),
    Nat.card_Ioc, Nat.sub_zero]

lemma sf10_sqfree_error_le_four_sqrt (t : ℝ) (ht : 0 ≤ t) :
    |sf4CenterSum (fun n => (sf4Mu n) ^ 2) (6 / Real.pi ^ 2) t| ≤ 4 * Real.sqrt t := by
  unfold sf4CenterSum
  rw [ite_eq_right (not_lt.mpr ht)]
  by_cases ht4 : t < 4
  · have h6pi : (6 : ℝ) / Real.pi ^ 2 ≤ 1 :=
      div_le_one_of_le₀ (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hsum_le : (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2) ≤ t := by
      calc (∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2)
          ≤ ∑ _n ∈ Finset.Ioc 0 ⌊t⌋₊, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun n _ => ?_)
            have h := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one n) 2
            rwa [sq_abs, one_pow] at h
        _ = (⌊t⌋₊ : ℝ) := by rw [Finset.sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one]
        _ ≤ t := Nat.floor_le ht
    have hmt_nn : 0 ≤ 6 / Real.pi ^ 2 * t := by positivity
    have hmt_le : 6 / Real.pi ^ 2 * t ≤ t := by nlinarith
    have habs_le : |(∑ n ∈ Finset.Ioc 0 ⌊t⌋₊, (sf4Mu n) ^ 2) - 6 / Real.pi ^ 2 * t| ≤ t := by
      rw [abs_le]; constructor <;> linarith
    have hsqrt_le2 : Real.sqrt t ≤ 2 := by
      calc Real.sqrt t ≤ Real.sqrt 4 := Real.sqrt_le_sqrt ht4.le
        _ = 2 := by norm_num
    have ht_eq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht).symm
    nlinarith [Real.sqrt_nonneg t]
  · push Not at ht4
    let M : ℕ := ⌊t⌋₊
    let N : ℕ := ⌊Real.sqrt t⌋₊
    have hM_le : (M : ℝ) ≤ t := Nat.floor_le ht
    have hM_gt : t - 1 < (M : ℝ) := Nat.sub_one_lt_floor t
    have hN_le : (N : ℝ) ≤ Real.sqrt t := Nat.floor_le (Real.sqrt_nonneg t)
    have hN_gt : Real.sqrt t < (N : ℝ) + 1 := Nat.lt_floor_add_one (Real.sqrt t)
    have hsqrt_ge2 : (2 : ℝ) ≤ Real.sqrt t := by
      calc (2 : ℝ) = Real.sqrt 4 := by norm_num
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht4
    have hM_le_N1sq : M ≤ (N + 1) ^ 2 := by
      have h1 : t < ((N : ℝ) + 1) ^ 2 := by
        have hsq := pow_lt_pow_left₀ hN_gt (Real.sqrt_nonneg t) (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt ht] at hsq
      have h2 : (M : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 2 := by push_cast; linarith
      exact_mod_cast h2.le
    have hsum_eq : (∑ n ∈ Finset.Ioc 0 M, (sf4Mu n) ^ 2) =
        ∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * ((M / r ^ 2 : ℕ) : ℝ) := by
      have h1 : (∑ n ∈ Finset.Ioc 0 M, (sf4Mu n) ^ 2) =
          ∑ n ∈ Finset.Ioc 0 M, ∑ r ∈ Finset.Icc 1 (N + 1),
            sf4Mu r * (if r ^ 2 ∣ n then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun n hn => ?_)
        obtain ⟨hn0, hnM⟩ := Finset.mem_Ioc.mp hn
        exact SquareWindow.mu_square_sum hn0 (hnM.trans hM_le_N1sq)
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun r hr => ?_)
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        sf10_card_multiples_Ioc M (r ^ 2) (pow_pos (by omega) 2)]
    have hsplit : (∑ n ∈ Finset.Ioc 0 M, (sf4Mu n) ^ 2) - 6 / Real.pi ^ 2 * t =
        (∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * (((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2)) +
        (M : ℝ) * ((∑ r ∈ Finset.Icc 1 (N + 1), SquareWindow.den r) - 6 / Real.pi ^ 2) -
        (6 / Real.pi ^ 2) * (t - (M : ℝ)) := by
      rw [hsum_eq, mul_sub]
      have hden : (M : ℝ) * (∑ r ∈ Finset.Icc 1 (N + 1), SquareWindow.den r) =
          ∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * ((M : ℝ) / (r : ℝ) ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        unfold SquareWindow.den SquareWindow.muR sf4Mu
        ring
      rw [hden]
      have hlin : (∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * (((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2)) +
          (∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * ((M : ℝ) / (r : ℝ) ^ 2)) =
          ∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * ((M / r ^ 2 : ℕ) : ℝ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun r _ => by ring)
      linarith
    rw [hsplit]
    have hP1 : |∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * (((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2)| ≤
        (N : ℝ) + 1 := by
      calc |∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * (((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2)|
          ≤ ∑ r ∈ Finset.Icc 1 (N + 1), |sf4Mu r * (((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.Icc 1 (N + 1), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun r hr => ?_)
            have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
            have hr2pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
            rw [abs_mul]
            have hq_le : ((M / r ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) / (r : ℝ) ^ 2 := by
              rw [le_div_iff₀ hr2pos]; exact_mod_cast Nat.div_mul_le_self M (r ^ 2)
            have hq_gt : (M : ℝ) / (r : ℝ) ^ 2 - 1 < ((M / r ^ 2 : ℕ) : ℝ) := by
              have hlt : M < (M / r ^ 2 + 1) * r ^ 2 := by
                have := Nat.lt_div_mul_add (a := M) (b := r ^ 2) (pow_pos (by omega) 2)
                nlinarith
              have hlt' : (M : ℝ) < (((M / r ^ 2 : ℕ) : ℝ) + 1) * (r : ℝ) ^ 2 := by exact_mod_cast hlt
              rw [sub_lt_iff_lt_add, div_lt_iff₀ hr2pos]; exact hlt'
            have habs_q : |((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2| ≤ 1 := by
              rw [abs_le]; constructor <;> linarith
            calc |sf4Mu r| * |((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2|
                ≤ 1 * 1 := mul_le_mul (sf4Mu_abs_le_one r) habs_q (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
        _ = (N : ℝ) + 1 := by
            rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
            push_cast; ring
    have hP2 : |(M : ℝ) * ((∑ r ∈ Finset.Icc 1 (N + 1), SquareWindow.den r) - 6 / Real.pi ^ 2)| ≤
        2 * Real.sqrt t := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg M)]
      have htail := SquareWindow.den_tail (N + 1)
      have hden_ge : Real.sqrt t < ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
      have hsqrt_pos : 0 < Real.sqrt t := by linarith
      calc (M : ℝ) * |(∑ r ∈ Finset.Icc 1 (N + 1), SquareWindow.den r) - 6 / Real.pi ^ 2|
          ≤ t * (2 / (((N + 1 : ℕ) : ℝ) + 1)) := mul_le_mul hM_le htail (abs_nonneg _) ht
        _ ≤ t * (2 / Real.sqrt t) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hden_ge.le) ht
        _ = 2 * Real.sqrt t := by
            have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
            field_simp [hsqrt_pos.ne']; linarith
    have hP3 : |(6 / Real.pi ^ 2) * (t - (M : ℝ))| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (by linarith))]
      have h6pi : (6 : ℝ) / Real.pi ^ 2 ≤ 1 :=
        div_le_one_of_le₀ (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
      nlinarith
    have htri := abs_sub_le
      ((∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * (((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2)) +
        (M : ℝ) * ((∑ r ∈ Finset.Icc 1 (N + 1), SquareWindow.den r) - 6 / Real.pi ^ 2))
      0 ((6 / Real.pi ^ 2) * (t - (M : ℝ)))
    simp only [sub_zero, zero_sub, abs_neg] at htri
    have htri2 := abs_add_le
      (∑ r ∈ Finset.Icc 1 (N + 1), sf4Mu r * (((M / r ^ 2 : ℕ) : ℝ) - (M : ℝ) / (r : ℝ) ^ 2))
      ((M : ℝ) * ((∑ r ∈ Finset.Icc 1 (N + 1), SquareWindow.den r) - 6 / Real.pi ^ 2))
    linarith [htri, htri2, hP1, hP2, hP3, hN_le, hsqrt_ge2]

def sf10E1 (t : ℝ) : ℝ :=
  sf4CenterSum (fun n => (sf4Mu n) ^ 2) (6 / Real.pi ^ 2) t

lemma sf10_mu_sq_abs_le_one (n : ℕ) : |(sf4Mu n) ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _)]
  have h := pow_le_pow_left₀ (abs_nonneg _) (sf4Mu_abs_le_one n) 2
  rwa [sq_abs, one_pow] at h

lemma sf10_six_div_pi_sq_abs_le_one : |(6 : ℝ) / Real.pi ^ 2| ≤ 1 := by
  rw [abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)

lemma sf10_SF9_sqfree :
    ∃ C : ℝ, 0 < C ∧ ∀ Z u : ℝ, 2 ≤ Z → 0 < u → u ≤ Z →
      (∫ x in Set.Icc Z (2 * Z), (sf10E1 (x + u) - sf10E1 x) ^ 2) ≤
        Z * (C * (u ^ (1 / 4 : ℝ) + u / Z ^ (39 / 100 : ℝ))) ^ 2 := by
  obtain ⟨C, hC, hsf9⟩ := Conjectures.TriangleLogSaving.SF9 1 one_pos
  refine ⟨C, hC, fun Z u hZ hu huZ => ?_⟩
  have h := (hsf9 Z u 1 hZ hu huZ le_rfl).2.1
  have hcongr : (∫ x in Set.Icc Z (2 * Z), (sf10E1 (x + u) - sf10E1 x) ^ 2) =
      ∫ x in Set.Icc Z (2 * Z),
        ((∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + u⌋₊, (sf4Mu n) ^ 2) - 6 * u / Real.pi ^ 2) ^ 2 := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    unfold sf10E1
    rw [sf4CenterSum_sub_eq_Ioc (by linarith [hx.1]) hu.le]
    ring_nf
  rw [hcongr]
  exact h


end

end Conjectures.TriangleLogSaving.SF10V2Aux
