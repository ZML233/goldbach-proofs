import Conjectures.TriangleLogSaving.Pf09.SieveCore

/-!
Part A for `Conjectures.TriangleLogSaving.Pf09`:
- Harmonic sum bounds (`Jval_ge_half`, `Jval_sq_le`)
- Elementary 4th-moment Turán-Kubilius inequality (`turan_kubilius_4th`)
- Centered sum `U(q)` second-moment bound (`sum_U_sq_le`)
-/

namespace Pf09
noncomputable section

open scoped BigOperators Classical
open Finset

def Iset (H : ℕ) : Finset ℕ := (Finset.Icc 2 H).filter Nat.Prime
def Jval (H : ℕ) : ℝ := ∑ l ∈ Iset H, 1 / (l : ℝ)
def omegaI (H h : ℕ) : ℝ := ((Iset H).filter (fun l => l ∣ h)).card
def ctr (l h : ℕ) : ℝ := (if l ∣ h then (1 : ℝ) else 0) - 1 / (l : ℝ)
def gval (H h : ℕ) : ℝ := omegaI H h - Jval H

lemma mem_Iset {H l : ℕ} : l ∈ Iset H ↔ 2 ≤ l ∧ l ≤ H ∧ l.Prime := by
  simp [Iset, Finset.mem_filter, Finset.mem_Icc, and_assoc]

lemma Iset_eq_primesLE (H : ℕ) : Iset H = H.primesLE := by
  ext l
  simp only [mem_Iset, Nat.mem_primesLE]
  exact ⟨fun ⟨_, hle, hp⟩ => ⟨hle, hp⟩, fun ⟨hle, hp⟩ => ⟨hp.two_le, hle, hp⟩⟩

lemma gval_eq_sum_ctr (H h : ℕ) : gval H h = ∑ l ∈ Iset H, ctr l h := by
  unfold gval omegaI Jval ctr
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

lemma Jval_ge_half {H : ℕ} (hH : 2 ≤ H) : (1 : ℝ) / 2 ≤ Jval H := by
  have h2 : 2 ∈ Iset H := mem_Iset.mpr ⟨le_rfl, hH, Nat.prime_two⟩
  have hle := Finset.single_le_sum (f := fun l : ℕ => 1 / (l : ℝ))
    (fun _ _ => by positivity) h2
  simpa [Jval] using hle

lemma Jval_pos {H : ℕ} (hH : 2 ≤ H) : 0 < Jval H :=
  lt_of_lt_of_le (by norm_num) (Jval_ge_half hH)

lemma Jval_sq_le {H : ℕ} (hH : 2 ≤ H) : (Jval H) ^ 2 ≤ 25 * (H : ℝ) := by
  set s := Nat.sqrt H
  have hs1 : 1 ≤ s := Nat.sqrt_pos.mpr (by omega)
  have hs_sq : s * s ≤ H := Nat.sqrt_le H
  have hH_lt : H < (s + 1) * (s + 1) := Nat.lt_succ_sqrt H
  let A := (Iset H).filter (fun l => l ≤ s)
  let B := (Iset H).filter (fun l => s < l)
  have hsplit : Jval H = (∑ l ∈ A, 1 / (l : ℝ)) + (∑ l ∈ B, 1 / (l : ℝ)) := by
    unfold Jval A B
    rw [← Finset.sum_filter_add_sum_filter_not (Iset H) (fun l => l ≤ s)]
    congr 2
    ext l
    simp [not_le]
  have hA : ∑ l ∈ A, 1 / (l : ℝ) ≤ (s : ℝ) := by
    have hsub : A ⊆ Finset.Icc 1 s := fun l hl => by
      have hm := Finset.mem_filter.mp hl
      have hi := mem_Iset.mp hm.1
      exact Finset.mem_Icc.mpr ⟨by omega, hm.2⟩
    calc
      ∑ l ∈ A, 1 / (l : ℝ) ≤ ∑ _l ∈ A, (1 : ℝ) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hi := mem_Iset.mp (Finset.mem_filter.mp hl).1
        exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ l by omega)) (Nat.cast_nonneg l)
      _ = (A.card : ℝ) := by simp
      _ ≤ (s : ℝ) := by
        have hc : A.card ≤ s := by simpa using Finset.card_le_card hsub
        exact_mod_cast hc
  have hB : ∑ l ∈ B, 1 / (l : ℝ) ≤ (s : ℝ) + 1 := by
    have hsub : B ⊆ Finset.Icc 1 H := fun l hl => by
      have hi := mem_Iset.mp (Finset.mem_filter.mp hl).1
      exact Finset.mem_Icc.mpr ⟨by omega, hi.2.1⟩
    have hcard : (B.card : ℝ) ≤ H := by
      have hc : B.card ≤ H := by simpa using Finset.card_le_card hsub
      exact_mod_cast hc
    calc
      ∑ l ∈ B, 1 / (l : ℝ) ≤ ∑ _l ∈ B, 1 / ((s : ℝ) + 1) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlt : s < l := (Finset.mem_filter.mp hl).2
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show s + 1 ≤ l by omega))
      _ = (B.card : ℝ) / ((s : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      _ ≤ (H : ℝ) / ((s : ℝ) + 1) := div_le_div_of_nonneg_right hcard (by positivity)
      _ ≤ (s : ℝ) + 1 := by
        rw [div_le_iff₀ (by positivity)]
        have hltR : (H : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) := by
          exact_mod_cast hH_lt.le
        push_cast at hltR
        exact hltR
  have hJ : Jval H ≤ 2 * (s : ℝ) + 1 := by linarith
  have hJ0 : 0 ≤ Jval H := (Jval_pos hH).le
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsqR : (s : ℝ) * s ≤ H := by exact_mod_cast hs_sq
  have hlin : 2 * (s : ℝ) + 1 ≤ 3 * (s : ℝ) := by linarith
  nlinarith

/-! ### Elementary 4th-Moment Turán-Kubilius Inequality -/

lemma pow4_add_le (a b : ℝ) : (a + b) ^ 4 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
  have h1 : 0 ≤ (a - b) ^ 2 * (5 * (a + b) ^ 2 + 2 * a ^ 2 + 2 * b ^ 2) := by positivity
  linarith

lemma large_primes_div_card_le {H h : ℕ} (hh0 : 0 < h) (hhH : h ≤ H) :
    (((Iset H).filter (fun l => H < l ^ 4)).filter (fun l => l ∣ h)).card ≤ 3 := by
  set S := ((Iset H).filter (fun l => H < l ^ 4)).filter (fun l => l ∣ h)
  by_contra! hgt
  have h4 : 4 ≤ S.card := hgt
  have hprod_dvd : (∏ l ∈ S, l) ∣ h := by
    refine Finset.prod_primes_dvd h ?_ ?_
    · intro l hl
      exact (mem_Iset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).2.2.prime
    · intro l hl
      exact (Finset.mem_filter.mp hl).2
  have hprod_le : ∏ l ∈ S, l ≤ H := (Nat.le_of_dvd hh0 hprod_dvd).trans hhH
  have hpow_le : (∏ l ∈ S, l) ^ 4 ≤ H ^ 4 := Nat.pow_le_pow_left hprod_le 4
  have hpow_gt : H ^ 4 < (∏ l ∈ S, l) ^ 4 := by
    rw [← Finset.prod_pow]
    have hH1 : 1 ≤ H := hh0.trans_le hhH
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨l₀, hl₀⟩ := hne
    calc
      H ^ 4 ≤ H ^ S.card := Nat.pow_le_pow_right hH1 h4
      _ = ∏ _l ∈ S, H := by rw [Finset.prod_const]
      _ = H * ∏ _l ∈ S.erase l₀, H := (Finset.mul_prod_erase S (fun _ => H) hl₀).symm
      _ < l₀ ^ 4 * ∏ l ∈ S.erase l₀, l ^ 4 := by
        have hlt0 : H < l₀ ^ 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hl₀).1).2
        have hle1 : ∏ _l ∈ S.erase l₀, H ≤ ∏ l ∈ S.erase l₀, l ^ 4 := by
          refine Finset.prod_le_prod' fun l hl => ?_
          exact ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).1).2).le
        have hpos1 : 0 < ∏ l ∈ S.erase l₀, l ^ 4 := Finset.prod_pos fun l hl => by
          have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hl)).1).2
          omega
        nlinarith
      _ = ∏ l ∈ S, l ^ 4 := Finset.mul_prod_erase S (fun l => l ^ 4) hl₀
  omega

lemma large_primes_harm_le {H : ℕ} (hH : 2 ≤ H) :
    ∑ l ∈ (Iset H).filter (fun l => H < l ^ 4), 1 / (l : ℝ) ≤ 8 := by
  set I2 := (Iset H).filter (fun l => H < l ^ 4)
  have hlogH : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  have h1 : ∑ l ∈ I2, 1 / (l : ℝ) ≤
      (4 / Real.log (H : ℝ)) * ∑ l ∈ H.primesLE, Real.log (l : ℝ) / (l : ℝ) := by
    rw [Finset.mul_sum]
    have hsub : I2 ⊆ H.primesLE := by
      intro l hl
      rw [← Iset_eq_primesLE]
      exact (Finset.mem_filter.mp hl).1
    calc
      ∑ l ∈ I2, 1 / (l : ℝ)
          ≤ ∑ l ∈ I2, (4 / Real.log (H : ℝ)) * (Real.log (l : ℝ) / (l : ℝ)) := by
        refine Finset.sum_le_sum fun l hl => ?_
        have hlt : H < l ^ 4 := (Finset.mem_filter.mp hl).2
        have hp : l.Prime := (mem_Iset.mp (Finset.mem_filter.mp hl).1).2.2
        have hl0 : (0 : ℝ) < l := by exact_mod_cast hp.pos
        have hlog : Real.log (H : ℝ) ≤ 4 * Real.log (l : ℝ) := by
          have hcast : (H : ℝ) ≤ (l : ℝ) ^ 4 := by exact_mod_cast hlt.le
          have := Real.log_le_log (by exact_mod_cast (show 0 < H by omega)) hcast
          simpa [Real.log_pow] using this
        have hratio : 1 ≤ 4 * Real.log (l : ℝ) / Real.log (H : ℝ) :=
          (one_le_div hlogH).mpr hlog
        calc
          1 / (l : ℝ) = 1 * (1 / (l : ℝ)) := (one_mul _).symm
          _ ≤ (4 * Real.log (l : ℝ) / Real.log (H : ℝ)) * (1 / (l : ℝ)) :=
            mul_le_mul_of_nonneg_right hratio (by positivity)
          _ = (4 / Real.log (H : ℝ)) * (Real.log (l : ℝ) / (l : ℝ)) := by ring
      _ ≤ ∑ l ∈ H.primesLE, (4 / Real.log (H : ℝ)) * (Real.log (l : ℝ) / (l : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ => ?_
        have hp := (Nat.mem_primesLE.mp hl).2
        have hlogl := Real.log_nonneg (show (1 : ℝ) ≤ l by exact_mod_cast hp.one_le)
        positivity
  have hwh := weighted_harmonic H (by omega)
  have h2 := mul_le_mul_of_nonneg_left hwh (by positivity : 0 ≤ 4 / Real.log (H : ℝ))
  have h3 : (4 / Real.log (H : ℝ)) * (2 * Real.log (H : ℝ)) = 8 := by
    field_simp; ring
  linarith

lemma large_primes_moment4 {H : ℕ} (hH : 2 ≤ H) :
    ∑ h ∈ Ioc 0 H, (∑ l ∈ (Iset H).filter (fun l => H < l ^ 4), ctr l h) ^ 4 ≤
      16384 * (H : ℝ) * (Jval H) ^ 2 := by
  set I2 := (Iset H).filter (fun l => H < l ^ 4)
  have hJ2 : (1 : ℝ) ≤ 4 * (Jval H) ^ 2 := by
    have := Jval_ge_half hH
    nlinarith
  have hharm := large_primes_harm_le hH
  have hharm0 : 0 ≤ ∑ l ∈ I2, 1 / (l : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  calc
    ∑ h ∈ Ioc 0 H, (∑ l ∈ I2, ctr l h) ^ 4
        ≤ ∑ _h ∈ Ioc 0 H, (4096 : ℝ) := by
      refine Finset.sum_le_sum fun h hh => ?_
      obtain ⟨hh0, hhH⟩ := Finset.mem_Ioc.mp hh
      have heq : ∑ l ∈ I2, ctr l h =
          ((I2.filter (fun l => l ∣ h)).card : ℝ) - ∑ l ∈ I2, 1 / (l : ℝ) := by
        unfold ctr
        rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((I2.filter (fun l => l ∣ h)).card : ℝ) ≤ 3 := by
        exact_mod_cast large_primes_div_card_le hh0 hhH
      have hcard0 : (0 : ℝ) ≤ (I2.filter (fun l => l ∣ h)).card := Nat.cast_nonneg _
      have habs : |∑ l ∈ I2, ctr l h| ≤ 8 := by
        rw [heq, abs_le]
        constructor <;> linarith
      have hsq : (∑ l ∈ I2, ctr l h) ^ 2 ≤ 64 := by
        nlinarith [sq_abs (∑ l ∈ I2, ctr l h)]
      have h4 : (∑ l ∈ I2, ctr l h) ^ 4 ≤ 4096 := by
        have hsq0 : 0 ≤ (∑ l ∈ I2, ctr l h) ^ 2 := sq_nonneg _
        nlinarith [show (∑ l ∈ I2, ctr l h) ^ 4 = ((∑ l ∈ I2, ctr l h) ^ 2) ^ 2 by ring]
      exact h4
    _ = 4096 * (H : ℝ) := by simp [mul_comm]
    _ ≤ 16384 * (H : ℝ) * (Jval H) ^ 2 := by nlinarith

/-- For 4 primes `p : Fin 4 → ℕ`, the idealized main term in the 4th-moment expansion. -/
def main4 (p : Fin 4 → ℕ) : ℝ :=
  ∑ s : Finset (Fin 4),
    (1 / (∏ q ∈ s.image p, (q : ℝ))) * ∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))

lemma prod_ctr_eq_sum (p : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime) (h : ℕ) :
    (∏ i : Fin 4, ctr (p i) h) =
      ∑ s : Finset (Fin 4),
        (if (∏ q ∈ s.image p, q) ∣ h then (1 : ℝ) else 0) *
          ∏ i ∈ sᶜ, (-(1 / (p i : ℝ))) := by
  have h1 : (∏ i : Fin 4, ctr (p i) h) =
      ∑ s ∈ (Finset.univ : Finset (Fin 4)).powerset,
        (∏ i ∈ s, (if p i ∣ h then (1 : ℝ) else 0)) *
          (∏ i ∈ Finset.univ \ s, (-(1 / (p i : ℝ)))) := by
    have hfun : ∀ i : Fin 4, ctr (p i) h =
        (if p i ∣ h then (1 : ℝ) else 0) + (-(1 / (p i : ℝ))) := by
      intro i; unfold ctr; ring
    simp_rw [hfun]
    rw [Finset.prod_add]
  rw [h1]
  have hpow : (Finset.univ : Finset (Fin 4)).powerset = Finset.univ := by
    ext s; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc : Finset.univ \ s = sᶜ := by ext i; simp
  rw [hc]
  congr 1
  have hiff : (∀ i ∈ s, p i ∣ h) ↔ (∏ q ∈ s.image p, q) ∣ h := by
    constructor
    · intro hd
      refine Finset.prod_primes_dvd h ?_ ?_
      · intro q hq
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
        exact (hp i).prime
      · intro q hq
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
        exact hd i hi
    · intro hd i hi
      exact (Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem p hi)).trans hd
  by_cases hall : ∀ i ∈ s, p i ∣ h
  · rw [if_pos (hiff.mp hall)]
    exact Finset.prod_eq_one fun i hi => if_pos (hall i hi)
  · rw [if_neg (fun hd => hall (hiff.mpr hd))]
    push_neg at hall
    obtain ⟨i, hi, hnd⟩ := hall
    exact Finset.prod_eq_zero hi (if_neg hnd)

lemma sum_prod_ctr_sub_main4 (H : ℕ) (p : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime) :
    (∑ h ∈ Ioc 0 H, ∏ i : Fin 4, ctr (p i) h) - (H : ℝ) * main4 p ≤ 16 := by
  simp_rw [prod_ctr_eq_sum p hp]
  rw [Finset.sum_comm, main4, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    ∑ s : Finset (Fin 4),
        ((∑ h ∈ Ioc 0 H, (if (∏ q ∈ s.image p, q) ∣ h then (1 : ℝ) else 0) *
            ∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))) -
          (H : ℝ) * ((1 / (∏ q ∈ s.image p, (q : ℝ))) * ∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))))
        ≤ ∑ _s : Finset (Fin 4), (1 : ℝ) := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Nat.Ioc_filter_dvd_card_eq_div]
      set D := ∏ q ∈ s.image p, q
      have hDpos : (0 : ℝ) < D := by
        have hpos : 0 < D := Finset.prod_pos fun q hq => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
          exact (hp i).pos
        exact_mod_cast hpos
      have hDcast : (∏ q ∈ s.image p, (q : ℝ)) = (D : ℝ) := by
        simp [D]
      rw [hDcast]
      have hdiff : |((H / D : ℕ) : ℝ) - (H : ℝ) / D| ≤ 1 := by
        have hle : ((H / D : ℕ) : ℝ) ≤ (H : ℝ) / D := Nat.cast_div_le
        have hge : (H : ℝ) / D - 1 ≤ ((H / D : ℕ) : ℝ) := by
          have hdm : H < (H / D + 1) * D := by
            have := Nat.div_add_mod H D
            have hlt := Nat.mod_lt H (show 0 < D by exact_mod_cast hDpos)
            rw [Nat.mul_comm D] at this
            nlinarith
          have hdmR : (H : ℝ) ≤ (((H / D : ℕ) : ℝ) + 1) * D := by exact_mod_cast hdm.le
          have := (div_le_iff₀ hDpos).mpr hdmR
          linarith
        rw [abs_le]
        constructor <;> linarith
      have hprod_abs : |∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))| ≤ 1 := by
        rw [Finset.abs_prod]
        calc
          ∏ i ∈ sᶜ, |-(1 / (p i : ℝ))| ≤ ∏ _i ∈ sᶜ, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
            rw [abs_neg, abs_of_nonneg (by positivity)]
            exact div_le_one_of_le₀ (by exact_mod_cast (hp i).one_le) (Nat.cast_nonneg _)
          _ = 1 := by simp
      have hfac : ((H / D : ℕ) : ℝ) * (∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))) -
          (H : ℝ) * (1 / (D : ℝ) * ∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))) =
          (((H / D : ℕ) : ℝ) - (H : ℝ) / D) * (∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))) := by ring
      rw [hfac]
      calc
        (((H / D : ℕ) : ℝ) - (H : ℝ) / D) * (∏ i ∈ sᶜ, (-(1 / (p i : ℝ))))
            ≤ |(((H / D : ℕ) : ℝ) - (H : ℝ) / D) * (∏ i ∈ sᶜ, (-(1 / (p i : ℝ))))| :=
          le_abs_self _
        _ = |((H / D : ℕ) : ℝ) - (H : ℝ) / D| * |∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))| := abs_mul _ _
        _ ≤ 1 * 1 := mul_le_mul hdiff hprod_abs (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    _ = 16 := by simp

lemma main4_eq_zero_of_unique (p : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime)
    (i₀ : Fin 4) (huniq : ∀ j, j ≠ i₀ → p j ≠ p i₀) :
    main4 p = 0 := by
  unfold main4
  let S0 := (Finset.univ : Finset (Finset (Fin 4))).filter (fun s => i₀ ∉ s)
  let S1 := (Finset.univ : Finset (Finset (Fin 4))).filter (fun s => i₀ ∈ s)
  have hsplit : ∑ s : Finset (Fin 4),
      (1 / (∏ q ∈ s.image p, (q : ℝ))) * ∏ i ∈ sᶜ, (-(1 / (p i : ℝ))) =
      (∑ s ∈ S0, (1 / (∏ q ∈ s.image p, (q : ℝ))) * ∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))) +
      (∑ s ∈ S1, (1 / (∏ q ∈ s.image p, (q : ℝ))) * ∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Finset (Fin 4) => i₀ ∉ s)]
    congr 2
    ext s; simp [S1]
  rw [hsplit]
  have hS1 : S1 = S0.image (fun s => insert i₀ s) := by
    ext t
    simp only [S1, S0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      exact ⟨t.erase i₀, Finset.notMem_erase i₀ t, Finset.insert_erase ht⟩
    · rintro ⟨s, _, rfl⟩
      exact Finset.mem_insert_self i₀ s
  have hinj : Set.InjOn (fun s : Finset (Fin 4) => insert i₀ s) S0 := by
    intro a ha b hb hab
    have ha0 : i₀ ∉ a := (Finset.mem_filter.mp ha).2
    have hb0 : i₀ ∉ b := (Finset.mem_filter.mp hb).2
    have h1 := congrArg (fun t => t.erase i₀) hab
    simpa [Finset.erase_insert ha0, Finset.erase_insert hb0] using h1
  rw [hS1, Finset.sum_image (fun a ha b hb h => hinj ha hb h), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hs0 : i₀ ∉ s := (Finset.mem_filter.mp hs).2
  have hpnot : p i₀ ∉ s.image p := by
    intro hm
    obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
    exact huniq j (fun h => hs0 (h ▸ hj)) hjeq
  have himg : (insert i₀ s).image p = insert (p i₀) (s.image p) := Finset.image_insert p i₀ s
  have hcomp : sᶜ = insert i₀ (insert i₀ s)ᶜ := by
    ext j
    simp only [Finset.mem_compl, Finset.mem_insert, not_or]
    by_cases hji : j = i₀
    · subst hji; simp [hs0]
    · simp [hji]
  have hcomp_not : i₀ ∉ (insert i₀ s)ᶜ := by simp
  rw [himg, Finset.prod_insert hpnot, hcomp, Finset.prod_insert hcomp_not]
  have hp0 : (p i₀ : ℝ) ≠ 0 := by exact_mod_cast (hp i₀).ne_zero
  field_simp
  ring

lemma main4_eq_exp_all_eq {q : ℕ} (hq : q.Prime) (p : Fin 4 → ℕ) (hall : ∀ i, p i = q) :
    main4 p ≤ 2 / (q : ℝ) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hval : main4 p = (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ^ 4 +
      (1 - 1 / (q : ℝ)) * (-(1 / (q : ℝ))) ^ 4 := by
    unfold main4
    have hsum : (∑ s : Finset (Fin 4),
        (if s.Nonempty then (1 / (q : ℝ)) else 1) * (-(1 / (q : ℝ))) ^ sᶜ.card) =
        (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ^ 4 +
        (1 - 1 / (q : ℝ)) * (-(1 / (q : ℝ))) ^ 4 := by
      have h1 : ∑ s : Finset (Fin 4), (-(1 / (q : ℝ))) ^ sᶜ.card = (1 - 1 / (q : ℝ)) ^ 4 := by
        have hp' : (1 - 1 / (q : ℝ)) ^ 4 =
            ∏ _i : Fin 4, ((1 : ℝ) + (-(1 / (q : ℝ)))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
        rw [hp', Finset.prod_add]
        have hpow : (Finset.univ : Finset (Fin 4)).powerset = Finset.univ := by ext s; simp
        rw [hpow]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hc : Finset.univ \ s = sᶜ := by ext i; simp
        rw [hc, Finset.prod_const_one, one_mul, Finset.prod_const]
      have h2 : ∑ s : Finset (Fin 4),
          (if s.Nonempty then (1 / (q : ℝ)) else 1) * (-(1 / (q : ℝ))) ^ sᶜ.card =
          (1 / (q : ℝ)) * (∑ s : Finset (Fin 4), (-(1 / (q : ℝ))) ^ sᶜ.card) +
          (1 - 1 / (q : ℝ)) * (-(1 / (q : ℝ))) ^ 4 := by
        rw [Finset.mul_sum]
        have hsplit : ∑ s : Finset (Fin 4),
            ((if s.Nonempty then (1 / (q : ℝ)) else 1) * (-(1 / (q : ℝ))) ^ sᶜ.card -
             (1 / (q : ℝ)) * (-(1 / (q : ℝ))) ^ sᶜ.card) =
            (1 - 1 / (q : ℝ)) * (-(1 / (q : ℝ))) ^ 4 := by
          rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
          · simp; ring
          · intro s _ hs
            rw [if_pos (Finset.nonempty_iff_ne_empty.mpr hs)]; ring
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_sub_distrib] at hsplit
        linarith
      rw [h2, h1]
    rw [← hsum]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    · by_cases hs : s.Nonempty
      · rw [if_pos hs]
        have himg : s.image p = {q} := by
          ext x
          simp only [Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨i, _, hi⟩ => (hall i ▸ hi).symm,
            fun hx => ⟨hs.choose, hs.choose_spec, (hall _).trans hx.symm⟩⟩
        rw [himg, Finset.prod_singleton]
      · rw [if_neg hs, Finset.not_nonempty_iff_eq_empty.mp hs]
        simp
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun i _ => by rw [hall i]
  rw [hval]
  have hinv : 0 ≤ 1 / (q : ℝ) := by positivity
  have hinv1 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hq0.le
  have hpow1 : (1 - 1 / (q : ℝ)) ^ 4 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hpow2 : (-(1 / (q : ℝ))) ^ 4 ≤ 1 / (q : ℝ) := by
    have h4 : (-(1 / (q : ℝ))) ^ 4 = (1 / (q : ℝ)) ^ 4 := by ring
    rw [h4]
    calc
      (1 / (q : ℝ)) ^ 4 = (1 / (q : ℝ)) ^ 3 * (1 / (q : ℝ)) := by ring
      _ ≤ 1 * (1 / (q : ℝ)) := mul_le_mul_of_nonneg_right (pow_le_one₀ hinv hinv1) hinv
      _ = 1 / (q : ℝ) := one_mul _
  have h1m_le : 1 - 1 / (q : ℝ) ≤ 1 := by linarith
  have hpow2_nn : 0 ≤ (-(1 / (q : ℝ))) ^ 4 := by positivity
  calc
    (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) ^ 4 + (1 - 1 / (q : ℝ)) * (-(1 / (q : ℝ))) ^ 4
        ≤ (1 / (q : ℝ)) * 1 + 1 * (1 / (q : ℝ)) := add_le_add
      (mul_le_mul_of_nonneg_left hpow1 hinv)
        (mul_le_mul h1m_le hpow2 hpow2_nn zero_le_one)
    _ = 2 / (q : ℝ) := by ring

lemma main4_pair_le {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b)
    (p : Fin 4 → ℕ) (S : Finset (Fin 4)) (hS : S.card = 2)
    (h1 : ∀ i ∈ S, p i = a) (h2 : ∀ i ∉ S, p i = b) :
    main4 p ≤ 1 / ((a : ℝ) * (b : ℝ)) := by
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.pos
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.pos
  let fA : Finset (Fin 4) → ℝ := fun u =>
    (if u.Nonempty then 1 / (a : ℝ) else 1) * (-(1 / (a : ℝ))) ^ (S \ u).card
  let fB : Finset (Fin 4) → ℝ := fun v =>
    (if v.Nonempty then 1 / (b : ℝ) else 1) * (-(1 / (b : ℝ))) ^ (Sᶜ \ v).card
  have hsum_eq : main4 p =
      (∑ u ∈ S.powerset, fA u) * (∑ v ∈ Sᶜ.powerset, fB v) := by
    rw [Finset.sum_mul_sum]
    unfold main4
    let phi : Finset (Fin 4) → Finset (Fin 4) × Finset (Fin 4) := fun s => (s ∩ S, s ∩ Sᶜ)
    have hbij : Finset.sum Finset.univ (fun s : Finset (Fin 4) =>
        (1 / (∏ q ∈ s.image p, (q : ℝ))) * ∏ i ∈ sᶜ, (-(1 / (p i : ℝ)))) =
        ∑ uv ∈ S.powerset ×ˢ Sᶜ.powerset, fA uv.1 * fB uv.2 := by
      refine Finset.sum_bij (fun s _ => phi s) ?_ ?_ ?_ ?_
      · intro s _
        exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
          Finset.mem_powerset.mpr Finset.inter_subset_right⟩
      · intro s1 _ s2 _ h
        have h1' : s1 ∩ S = s2 ∩ S := congrArg Prod.fst h
        have h2' : s1 ∩ Sᶜ = s2 ∩ Sᶜ := congrArg Prod.snd h
        ext i
        by_cases hi : i ∈ S
        · have := Finset.ext_iff.mp h1' i; simpa [hi] using this
        · have := Finset.ext_iff.mp h2' i; simpa [hi] using this
      · rintro ⟨u, v⟩ huv
        obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
        have huS : u ⊆ S := Finset.mem_powerset.mp hu
        have hvS : v ⊆ Sᶜ := Finset.mem_powerset.mp hv
        refine ⟨u ∪ v, Finset.mem_univ _, ?_⟩
        ext i
        · simp only [phi, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hi⟩
            · exact h
            · exact absurd hi (Finset.mem_compl.mp (hvS h))
          · intro h; exact ⟨Or.inl h, huS h⟩
        · simp only [phi, Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨h | h, hi⟩
            · exact absurd (huS h) (Finset.mem_compl.mp hi)
            · exact h
          · intro h; exact ⟨Or.inr h, hvS h⟩
      · intro s _
        set u := s ∩ S
        set v := s ∩ Sᶜ
        have himg_u : u.image p = if u.Nonempty then {a} else ∅ := by
          split_ifs with hu
          · ext x; simp only [Finset.mem_image, Finset.mem_singleton]
            exact ⟨fun ⟨i, hi, hx⟩ => (h1 i (Finset.mem_inter.mp hi).2 ▸ hx).symm,
              fun hx => ⟨hu.choose, hu.choose_spec,
                (h1 _ (Finset.mem_inter.mp hu.choose_spec).2).trans hx.symm⟩⟩
          · simp [Finset.not_nonempty_iff_eq_empty.mp hu]
        have himg_v : v.image p = if v.Nonempty then {b} else ∅ := by
          split_ifs with hv
          · ext x; simp only [Finset.mem_image, Finset.mem_singleton]
            exact ⟨fun ⟨i, hi, hx⟩ =>
                (h2 i (Finset.mem_compl.mp (Finset.mem_inter.mp hi).2) ▸ hx).symm,
              fun hx => ⟨hv.choose, hv.choose_spec,
                (h2 _ (Finset.mem_compl.mp (Finset.mem_inter.mp hv.choose_spec).2)).trans hx.symm⟩⟩
          · simp [Finset.not_nonempty_iff_eq_empty.mp hv]
        have hsu : s = u ∪ v := by
          ext i; simp only [u, v, Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
          tauto
        have hdis_img : Disjoint (u.image p) (v.image p) := by
          rw [himg_u, himg_v]
          split_ifs <;> simp [hab]
        have hprod_img : ∏ q ∈ s.image p, (q : ℝ) =
            (∏ q ∈ u.image p, (q : ℝ)) * (∏ q ∈ v.image p, (q : ℝ)) := by
          rw [hsu, Finset.image_union, Finset.prod_union hdis_img]
        have hprod_u : (1 : ℝ) / (∏ q ∈ u.image p, (q : ℝ)) =
            if u.Nonempty then 1 / (a : ℝ) else 1 := by
          rw [himg_u]; split_ifs <;> simp
        have hprod_v : (1 : ℝ) / (∏ q ∈ v.image p, (q : ℝ)) =
            if v.Nonempty then 1 / (b : ℝ) else 1 := by
          rw [himg_v]; split_ifs <;> simp
        have hc_split : sᶜ = (S \ u) ∪ (Sᶜ \ v) := by
          ext i
          simp only [u, v, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          tauto
        have hc_disj : Disjoint (S \ u) (Sᶜ \ v) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp hi2).1) (Finset.mem_sdiff.mp hi1).1
        have hprod_c : ∏ i ∈ sᶜ, (-(1 / (p i : ℝ))) =
            (-(1 / (a : ℝ))) ^ (S \ u).card * (-(1 / (b : ℝ))) ^ (Sᶜ \ v).card := by
          rw [hc_split, Finset.prod_union hc_disj]
          congr 1
          · rw [← Finset.prod_const]
            exact Finset.prod_congr rfl fun i hi => by rw [h1 i (Finset.mem_sdiff.mp hi).1]
          · rw [← Finset.prod_const]
            exact Finset.prod_congr rfl fun i hi => by
              rw [h2 i (Finset.mem_compl.mp (Finset.mem_sdiff.mp hi).1)]
        have hdiv : (1 : ℝ) / ((∏ q ∈ u.image p, (q : ℝ)) * (∏ q ∈ v.image p, (q : ℝ))) =
            (1 / (∏ q ∈ u.image p, (q : ℝ))) * (1 / (∏ q ∈ v.image p, (q : ℝ))) := by ring
        rw [hprod_img, hdiv, hprod_u, hprod_v, hprod_c]
        dsimp only [phi, fA, fB]
        ring
    rw [hbij, ← Finset.sum_product']
  have h2sum : ∀ (T : Finset (Fin 4)) (q : ℕ), T.card = 2 → q.Prime →
      (∑ u ∈ T.powerset,
        (if u.Nonempty then 1 / (q : ℝ) else 1) * (-(1 / (q : ℝ))) ^ (T \ u).card) =
        (1 / (q : ℝ)) * (1 - 1 / (q : ℝ)) := by
    intro T q hT hq
    have hbin : ∑ u ∈ T.powerset, (-(1 / (q : ℝ))) ^ (T \ u).card =
        (1 - 1 / (q : ℝ)) ^ 2 := by
      have hp' : (1 - 1 / (q : ℝ)) ^ 2 = ∏ _i ∈ T, ((1 : ℝ) + (-(1 / (q : ℝ)))) := by
        rw [Finset.prod_const, hT]; ring
      rw [hp', Finset.prod_add]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_const_one, one_mul, Finset.prod_const]
    have hdiff : ∑ u ∈ T.powerset,
        ((if u.Nonempty then 1 / (q : ℝ) else 1) * (-(1 / (q : ℝ))) ^ (T \ u).card -
         (1 / (q : ℝ)) * (-(1 / (q : ℝ))) ^ (T \ u).card) =
        (1 - 1 / (q : ℝ)) * (-(1 / (q : ℝ))) ^ 2 := by
      rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
      · simp [hT]; ring
      · intro u _ hu
        rw [if_pos (Finset.nonempty_iff_ne_empty.mpr hu)]; ring
      · intro h; exact absurd (Finset.empty_mem_powerset T) h
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hbin] at hdiff
    linarith
  have hSc : Sᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  rw [hsum_eq, h2sum S a hS ha, h2sum Sᶜ b hSc hb]
  have ha1 : 0 ≤ 1 - 1 / (a : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast ha.one_le) ha0.le)
  have hb1 : 0 ≤ 1 - 1 / (b : ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast hb.one_le) hb0.le)
  have ha2 : 1 - 1 / (a : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hb2 : 1 - 1 / (b : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have hprod : (1 - 1 / (a : ℝ)) * (1 - 1 / (b : ℝ)) ≤ 1 := by nlinarith
  calc
    (1 / (a : ℝ)) * (1 - 1 / (a : ℝ)) * ((1 / (b : ℝ)) * (1 - 1 / (b : ℝ)))
        = (1 / ((a : ℝ) * (b : ℝ))) * ((1 - 1 / (a : ℝ)) * (1 - 1 / (b : ℝ))) := by ring
    _ ≤ (1 / ((a : ℝ) * (b : ℝ))) * 1 :=
      mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 1 / ((a : ℝ) * (b : ℝ)) := mul_one _

lemma main4_bound (p : Fin 4 → ℕ) (hp : ∀ i, (p i).Prime) :
    main4 p ≤
      (if p 0 = p 1 ∧ p 0 = p 2 ∧ p 0 = p 3 then 2 / (p 0 : ℝ) else 0) +
      (if p 0 = p 1 ∧ p 2 = p 3 then 1 / ((p 0 : ℝ) * (p 2 : ℝ)) else 0) +
      (if p 0 = p 2 ∧ p 1 = p 3 then 1 / ((p 0 : ℝ) * (p 1 : ℝ)) else 0) +
      (if p 0 = p 3 ∧ p 1 = p 2 then 1 / ((p 0 : ℝ) * (p 1 : ℝ)) else 0) := by
  have h1nn : 0 ≤ if p 0 = p 1 ∧ p 0 = p 2 ∧ p 0 = p 3 then 2 / (p 0 : ℝ) else 0 := by
    split_ifs <;> positivity
  have h2nn : 0 ≤ if p 0 = p 1 ∧ p 2 = p 3 then 1 / ((p 0 : ℝ) * (p 2 : ℝ)) else 0 := by
    split_ifs <;> positivity
  have h3nn : 0 ≤ if p 0 = p 2 ∧ p 1 = p 3 then 1 / ((p 0 : ℝ) * (p 1 : ℝ)) else 0 := by
    split_ifs <;> positivity
  have h4nn : 0 ≤ if p 0 = p 3 ∧ p 1 = p 2 then 1 / ((p 0 : ℝ) * (p 1 : ℝ)) else 0 := by
    split_ifs <;> positivity
  by_cases h01 : p 0 = p 1
  · by_cases h23 : p 2 = p 3
    · by_cases h02 : p 0 = p 2
      · have hall : ∀ i : Fin 4, p i = p 0 := fun i => by fin_cases i <;> dsimp <;> omega
        have hle := main4_eq_exp_all_eq (hp 0) p hall
        have h1eq : (if p 0 = p 1 ∧ p 0 = p 2 ∧ p 0 = p 3 then 2 / (p 0 : ℝ) else 0) =
            2 / (p 0 : ℝ) := ite_eq_left ⟨h01, h02, h02.trans h23⟩
        linarith
      · have hle := main4_pair_le (hp 0) (hp 2) h02 p ({0, 1} : Finset (Fin 4)) (by decide)
          (fun i hi => by fin_cases i <;> simp at hi <;> dsimp <;> omega)
          (fun i hi => by fin_cases i <;> simp at hi <;> dsimp <;> omega)
        have h2eq : (if p 0 = p 1 ∧ p 2 = p 3 then 1 / ((p 0 : ℝ) * (p 2 : ℝ)) else 0) =
            1 / ((p 0 : ℝ) * (p 2 : ℝ)) := ite_eq_left ⟨h01, h23⟩
        linarith
    · by_cases h02 : p 0 = p 2
      · have hz := main4_eq_zero_of_unique p hp 3 (fun j hj => by
          fin_cases j <;> first | exact absurd rfl hj | (dsimp; omega))
        linarith
      · have hz := main4_eq_zero_of_unique p hp 2 (fun j hj => by
          fin_cases j <;> first | exact absurd rfl hj | (dsimp; omega))
        linarith
  · by_cases h02 : p 0 = p 2
    · by_cases h13 : p 1 = p 3
      · have hle := main4_pair_le (hp 0) (hp 1) h01 p ({0, 2} : Finset (Fin 4)) (by decide)
          (fun i hi => by fin_cases i <;> simp at hi <;> dsimp <;> omega)
          (fun i hi => by fin_cases i <;> simp at hi <;> dsimp <;> omega)
        have h3eq : (if p 0 = p 2 ∧ p 1 = p 3 then 1 / ((p 0 : ℝ) * (p 1 : ℝ)) else 0) =
            1 / ((p 0 : ℝ) * (p 1 : ℝ)) := ite_eq_left ⟨h02, h13⟩
        linarith
      · have hz := main4_eq_zero_of_unique p hp 1 (fun j hj => by
          fin_cases j <;> first | exact absurd rfl hj | (dsimp; omega))
        linarith
    · by_cases h03 : p 0 = p 3
      · by_cases h12 : p 1 = p 2
        · have hle := main4_pair_le (hp 0) (hp 1) h01 p ({0, 3} : Finset (Fin 4)) (by decide)
            (fun i hi => by fin_cases i <;> simp at hi <;> dsimp <;> omega)
            (fun i hi => by fin_cases i <;> simp at hi <;> dsimp <;> omega)
          have h4eq : (if p 0 = p 3 ∧ p 1 = p 2 then 1 / ((p 0 : ℝ) * (p 1 : ℝ)) else 0) =
              1 / ((p 0 : ℝ) * (p 1 : ℝ)) := ite_eq_left ⟨h03, h12⟩
          linarith
        · have hz := main4_eq_zero_of_unique p hp 1 (fun j hj => by
            fin_cases j <;> first | exact absurd rfl hj | (dsimp; omega))
          linarith
      · have hz := main4_eq_zero_of_unique p hp 0 (fun j hj => by
          fin_cases j <;> first | exact absurd rfl hj | (dsimp; omega))
        linarith

lemma small_primes_card_pow4_le (H : ℕ) :
    (((Iset H).filter (fun l => l ^ 4 ≤ H)).card : ℝ) ^ 4 ≤ (H : ℝ) := by
  set I1 := (Iset H).filter (fun l => l ^ 4 ≤ H)
  by_cases hne : I1.Nonempty
  · set M := I1.max' hne
    have hM_mem : M ∈ I1 := Finset.max'_mem I1 hne
    have hM4 : M ^ 4 ≤ H := (Finset.mem_filter.mp hM_mem).2
    have hsub : I1 ⊆ Finset.Icc 1 M := fun l hl => by
      have hp := (mem_Iset.mp (Finset.mem_filter.mp hl).1).1
      exact Finset.mem_Icc.mpr ⟨by omega, Finset.le_max' I1 l hl⟩
    have hc : I1.card ≤ M := by simpa using Finset.card_le_card hsub
    have h4 : I1.card ^ 4 ≤ H := (Nat.pow_le_pow_left hc 4).trans hM4
    exact_mod_cast h4
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma small_primes_moment4 {H : ℕ} (hH : 2 ≤ H) :
    ∑ h ∈ Ioc 0 H, (∑ l ∈ (Iset H).filter (fun l => l ^ 4 ≤ H), ctr l h) ^ 4 ≤
      71 * (H : ℝ) * (Jval H) ^ 2 := by
  set I1 := (Iset H).filter (fun l => l ^ 4 ≤ H)
  have hI1_sub : I1 ⊆ Iset H := Finset.filter_subset _ _
  have hJ1 : ∑ l ∈ I1, 1 / (l : ℝ) ≤ Jval H :=
    Finset.sum_le_sum_of_subset_of_nonneg hI1_sub (fun _ _ _ => by positivity)
  have hJ1_nn : 0 ≤ ∑ l ∈ I1, 1 / (l : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hJ_half := Jval_ge_half hH
  have h1_le : (1 : ℝ) ≤ 4 * (Jval H) ^ 2 := by nlinarith
  have hJ_le : Jval H ≤ 2 * (Jval H) ^ 2 := by nlinarith
  let vec4 (a b c d : ℕ) : Fin 4 → ℕ := fun i =>
    match i with | 0 => a | 1 => b | 2 => c | 3 => d
  have hexp : ∑ h ∈ Ioc 0 H, (∑ l ∈ I1, ctr l h) ^ 4 =
      ∑ p0 ∈ I1, ∑ p1 ∈ I1, ∑ p2 ∈ I1, ∑ p3 ∈ I1,
        ∑ h ∈ Ioc 0 H, ∏ i : Fin 4, ctr (vec4 p0 p1 p2 p3 i) h := by
    have hpt : ∀ h ∈ Ioc 0 H, (∑ l ∈ I1, ctr l h) ^ 4 =
        ∑ p0 ∈ I1, ∑ p1 ∈ I1, ∑ p2 ∈ I1, ∑ p3 ∈ I1,
          ∏ i : Fin 4, ctr (vec4 p0 p1 p2 p3 i) h := by
      intro h _
      rw [pow_succ, pow_succ, pow_succ, pow_one]
      simp_rw [Fin.prod_univ_four]
      dsimp only [vec4]
      simp only [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p0 _ => Finset.sum_congr rfl fun p1 _ =>
        Finset.sum_congr rfl fun p2 _ => Finset.sum_congr rfl fun p3 _ => by ring
    rw [Finset.sum_congr rfl hpt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p0 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    rw [Finset.sum_comm]
  rw [hexp]
  have hterm : ∀ p0 ∈ I1, ∀ p1 ∈ I1, ∀ p2 ∈ I1, ∀ p3 ∈ I1,
      (∑ h ∈ Ioc 0 H, ∏ i : Fin 4, ctr (vec4 p0 p1 p2 p3 i) h) ≤
        (H : ℝ) * ((if p0 = p1 ∧ p0 = p2 ∧ p0 = p3 then 2 / (p0 : ℝ) else 0) +
          (if p0 = p1 ∧ p2 = p3 then 1 / ((p0 : ℝ) * (p2 : ℝ)) else 0) +
          (if p0 = p2 ∧ p1 = p3 then 1 / ((p0 : ℝ) * (p1 : ℝ)) else 0) +
          (if p0 = p3 ∧ p1 = p2 then 1 / ((p0 : ℝ) * (p1 : ℝ)) else 0)) + 16 := by
    intro p0 h0 p1 h1 p2 h2 p3 h3
    have hp : ∀ i : Fin 4, (vec4 p0 p1 p2 p3 i).Prime := fun i => by
      fin_cases i
      · exact (mem_Iset.mp (hI1_sub h0)).2.2
      · exact (mem_Iset.mp (hI1_sub h1)).2.2
      · exact (mem_Iset.mp (hI1_sub h2)).2.2
      · exact (mem_Iset.mp (hI1_sub h3)).2.2
    have hs := sum_prod_ctr_sub_main4 H (vec4 p0 p1 p2 p3) hp
    have hm := main4_bound (vec4 p0 p1 p2 p3) hp
    dsimp only [vec4] at hm
    have hHnn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    nlinarith
  calc
    ∑ p0 ∈ I1, ∑ p1 ∈ I1, ∑ p2 ∈ I1, ∑ p3 ∈ I1,
        ∑ h ∈ Ioc 0 H, ∏ i : Fin 4, ctr (vec4 p0 p1 p2 p3 i) h
        ≤ ∑ p0 ∈ I1, ∑ p1 ∈ I1, ∑ p2 ∈ I1, ∑ p3 ∈ I1,
            ((H : ℝ) * ((if p0 = p1 ∧ p0 = p2 ∧ p0 = p3 then 2 / (p0 : ℝ) else 0) +
              (if p0 = p1 ∧ p2 = p3 then 1 / ((p0 : ℝ) * (p2 : ℝ)) else 0) +
              (if p0 = p2 ∧ p1 = p3 then 1 / ((p0 : ℝ) * (p1 : ℝ)) else 0) +
              (if p0 = p3 ∧ p1 = p2 then 1 / ((p0 : ℝ) * (p1 : ℝ)) else 0)) + 16) :=
      Finset.sum_le_sum fun p0 h0 => Finset.sum_le_sum fun p1 h1 =>
        Finset.sum_le_sum fun p2 h2 => Finset.sum_le_sum fun p3 h3 =>
          hterm p0 h0 p1 h1 p2 h2 p3 h3
    _ = (H : ℝ) * (2 * (∑ p ∈ I1, 1 / (p : ℝ)) + 3 * (∑ p ∈ I1, 1 / (p : ℝ)) ^ 2) +
        16 * (I1.card : ℝ) ^ 4 := by
      have hconst : ∑ _p0 ∈ I1, ∑ _p1 ∈ I1, ∑ _p2 ∈ I1, ∑ _p3 ∈ I1, (16 : ℝ) =
          16 * (I1.card : ℝ) ^ 4 := by
        simp; ring
      have hdiag : ∑ p0 ∈ I1, ∑ p1 ∈ I1, ∑ p2 ∈ I1, ∑ p3 ∈ I1,
          (if p0 = p1 ∧ p0 = p2 ∧ p0 = p3 then 2 / (p0 : ℝ) else 0) =
          2 * ∑ p ∈ I1, 1 / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p0 hp0 => ?_
        rw [Finset.sum_eq_single p0]
        · rw [Finset.sum_eq_single p0]
          · rw [Finset.sum_eq_single p0]
            · simp; ring
            · intro p3 _ hne; rw [if_neg (by tauto)]
            · intro h; exact absurd hp0 h
          · intro p2 _ hne
            exact Finset.sum_eq_zero fun p3 _ => if_neg (by tauto)
          · intro h; exact absurd hp0 h
        · intro p1 _ hne
          exact Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => if_neg (by tauto)
        · intro h; exact absurd hp0 h
      have hpair1 : ∑ p0 ∈ I1, ∑ p1 ∈ I1, ∑ p2 ∈ I1, ∑ p3 ∈ I1,
          (if p0 = p1 ∧ p2 = p3 then 1 / ((p0 : ℝ) * (p2 : ℝ)) else 0) =
          (∑ p ∈ I1, 1 / (p : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p0 hp0 => ?_
        rw [Finset.sum_eq_single p0]
        · refine Finset.sum_congr rfl fun p2 hp2 => ?_
          rw [Finset.sum_eq_single p2]
          · simp; ring
          · intro p3 _ hne; rw [ite_eq_right (by tauto)]
          · intro h; exact absurd hp2 h
        · intro p1 _ hne
          exact Finset.sum_eq_zero fun p2 _ => Finset.sum_eq_zero fun p3 _ => ite_eq_right (by tauto)
        · intro h; exact absurd hp0 h
      have hpair2 : ∑ p0 ∈ I1, ∑ p1 ∈ I1, ∑ p2 ∈ I1, ∑ p3 ∈ I1,
          (if p0 = p2 ∧ p1 = p3 then 1 / ((p0 : ℝ) * (p1 : ℝ)) else 0) =
          (∑ p ∈ I1, 1 / (p : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p0 hp0 => Finset.sum_congr rfl fun p1 hp1 => ?_
        rw [Finset.sum_eq_single p0]
        · rw [Finset.sum_eq_single p1]
          · simp; ring
          · intro p3 _ hne; rw [ite_eq_right (by tauto)]
          · intro h; exact absurd hp1 h
        · intro p2 _ hne
          exact Finset.sum_eq_zero fun p3 _ => ite_eq_right (by tauto)
        · intro h; exact absurd hp0 h
      have hpair3 : ∑ p0 ∈ I1, ∑ p1 ∈ I1, ∑ p2 ∈ I1, ∑ p3 ∈ I1,
          (if p0 = p3 ∧ p1 = p2 then 1 / ((p0 : ℝ) * (p1 : ℝ)) else 0) =
          (∑ p ∈ I1, 1 / (p : ℝ)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun p0 hp0 => Finset.sum_congr rfl fun p1 hp1 => ?_
        rw [Finset.sum_eq_single p1]
        · rw [Finset.sum_eq_single p0]
          · simp; ring
          · intro p3 _ hne; rw [ite_eq_right (by tauto)]
          · intro h; exact absurd hp0 h
        · intro p2 _ hne
          exact Finset.sum_eq_zero fun p3 _ => ite_eq_right (by tauto)
        · intro h; exact absurd hp1 h
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp_rw [Finset.sum_add_distrib]
      rw [hconst, hdiag, hpair1, hpair2, hpair3]
      ring
    _ ≤ (H : ℝ) * (2 * Jval H + 3 * (Jval H) ^ 2) + 16 * (H : ℝ) := by
      have hsq : (∑ p ∈ I1, 1 / (p : ℝ)) ^ 2 ≤ (Jval H) ^ 2 :=
        pow_le_pow_left₀ hJ1_nn hJ1 2
      have h4 := small_primes_card_pow4_le H
      have hHnn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
      nlinarith
    _ ≤ 71 * (H : ℝ) * (Jval H) ^ 2 := by
      have hHnn : (0 : ℝ) ≤ H := Nat.cast_nonneg H
      nlinarith

def C_TK : ℝ := 8 * (71 + 16384)
lemma C_TK_pos : 0 < C_TK := by unfold C_TK; positivity

theorem turan_kubilius_4th {H : ℕ} (hH : 2 ≤ H) :
    ∑ h ∈ Ioc 0 H, (gval H h) ^ 4 ≤ C_TK * (H : ℝ) * (Jval H) ^ 2 := by
  set I1 := (Iset H).filter (fun l => l ^ 4 ≤ H)
  set I2 := (Iset H).filter (fun l => H < l ^ 4)
  have hsplit : ∀ h, gval H h = (∑ l ∈ I1, ctr l h) + (∑ l ∈ I2, ctr l h) := by
    intro h
    rw [gval_eq_sum_ctr]
    unfold I1 I2
    rw [← Finset.sum_filter_add_sum_filter_not (Iset H) (fun l => l ^ 4 ≤ H)]
    congr 2
    ext l; simp [not_le]
  calc
    ∑ h ∈ Ioc 0 H, (gval H h) ^ 4
        ≤ ∑ h ∈ Ioc 0 H, (8 * (∑ l ∈ I1, ctr l h) ^ 4 + 8 * (∑ l ∈ I2, ctr l h) ^ 4) := by
      refine Finset.sum_le_sum fun h _ => ?_
      rw [hsplit h]
      exact pow4_add_le _ _
    _ = 8 * (∑ h ∈ Ioc 0 H, (∑ l ∈ I1, ctr l h) ^ 4) +
        8 * (∑ h ∈ Ioc 0 H, (∑ l ∈ I2, ctr l h) ^ 4) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 8 * (71 * (H : ℝ) * (Jval H) ^ 2) + 8 * (16384 * (H : ℝ) * (Jval H) ^ 2) := add_le_add
      (mul_le_mul_of_nonneg_left (small_primes_moment4 hH) (by norm_num))
        (mul_le_mul_of_nonneg_left (large_primes_moment4 hH) (by norm_num))
    _ = C_TK * (H : ℝ) * (Jval H) ^ 2 := by unfold C_TK; ring

/-! ### Part A: Centered Sum `U(q)` Second Moment -/

lemma two_hit_bound {X H : ℕ} {t : ℝ} (hg : Good5 X H t) {h : ℕ} (hh : 0 < h) :
    ((hit X h).card : ℝ) ≤ (2 * K5 * nP X / Real.log X) * (V h) ^ 5 := by
  have hcard : ({0, h} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair (by omega)]
  have hdiff : diffProd {0, h} = h := by
    unfold diffProd
    have hfilt : (({0, h} : Finset ℕ) ×ˢ {0, h}).filter (fun ab => ab.1 < ab.2) = {(0, h)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hfilt, Finset.prod_singleton]
    simp
  have hcb := cluster_bound5 hg.s5 (A := {0, h}) (by omega) (by omega)
  rw [hcard, hdiff] at hcb
  change ((hit X h).card : ℝ) * (Real.log X) ^ 2 ≤ K5 * X * (V h) ^ 5 at hcb
  have hL := hg.lp
  rw [div_mul_eq_mul_div, le_div_iff₀ hL]
  have h1 : ((hit X h).card : ℝ) * Real.log X * Real.log X ≤
      K5 * (2 * nP X * Real.log X) * (V h) ^ 5 := by
    calc
      ((hit X h).card : ℝ) * Real.log X * Real.log X
          = ((hit X h).card : ℝ) * (Real.log X) ^ 2 := by ring
      _ ≤ K5 * X * (V h) ^ 5 := hcb
      _ ≤ K5 * (2 * nP X * Real.log X) * (V h) ^ 5 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hg.nl K5pos.le) (pow_nonneg (Vpos h).le 5)
  nlinarith

lemma three_hit_bound {X H : ℕ} {t : ℝ} (hg : Good5 X H t) {h k : ℕ}
    (hh : 0 < h) (hk : h < k) :
    ((hit X h ∩ hit X k).card : ℝ) ≤
      (2 * K5 * nP X / (Real.log X) ^ 2) * (V h) ^ 5 * (V k) ^ 5 * (V (k - h)) ^ 5 := by
  have heq : hit X h ∩ hit X k = cluster X {0, h, k} := by
    ext q
    simp only [Finset.mem_inter, hit, cluster, Finset.mem_filter,
      Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
    tauto
  rw [heq]
  have hcard : ({0, h, k} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]
  have hdiff : diffProd {0, h, k} = h * k * (k - h) := by
    unfold diffProd
    have hfilt : (({0, h, k} : Finset ℕ) ×ˢ {0, h, k}).filter (fun ab => ab.1 < ab.2) =
        {(0, h), (0, k), (h, k)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hfilt, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_singleton]
    simp only [Nat.sub_zero]
    ring
  have hV : V (h * k * (k - h)) ≤ V h * V k * V (k - h) := by
    calc
      V (h * k * (k - h)) ≤ V (h * k) * V (k - h) := V_mul (Nat.mul_pos hh (by omega)) (by omega)
      _ ≤ (V h * V k) * V (k - h) :=
        mul_le_mul_of_nonneg_right (V_mul hh (by omega)) (Vpos _).le
  have hcb := cluster_bound5 hg.s5 (A := {0, h, k}) (by omega) (by omega)
  rw [hcard, hdiff] at hcb
  have hL := hg.lp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hL 2)]
  have hV5 : (V (h * k * (k - h))) ^ 5 ≤ (V h) ^ 5 * (V k) ^ 5 * (V (k - h)) ^ 5 := by
    calc
      (V (h * k * (k - h))) ^ 5 ≤ (V h * V k * V (k - h)) ^ 5 :=
        pow_le_pow_left₀ (Vpos _).le hV 5
      _ = (V h) ^ 5 * (V k) ^ 5 * (V (k - h)) ^ 5 := by ring
  have h1 : ((cluster X {0, h, k}).card : ℝ) * (Real.log X) ^ 2 * Real.log X ≤
      K5 * (2 * nP X * Real.log X) * ((V h) ^ 5 * (V k) ^ 5 * (V (k - h)) ^ 5) := by
    calc
      ((cluster X {0, h, k}).card : ℝ) * (Real.log X) ^ 2 * Real.log X
          = ((cluster X {0, h, k}).card : ℝ) * (Real.log X) ^ 3 := by ring
      _ ≤ K5 * X * (V (h * k * (k - h))) ^ 5 := hcb
      _ ≤ K5 * (2 * nP X * Real.log X) * ((V h) ^ 5 * (V k) ^ 5 * (V (k - h)) ^ 5) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hg.nl K5pos.le) hV5
          (pow_nonneg (Vpos _).le 5) (by have := hg.npos; have := K5pos; positivity)
  have h2 : ((cluster X {0, h, k}).card : ℝ) * (Real.log X) ^ 2 ≤
      2 * K5 * nP X * (V h) ^ 5 * (V k) ^ 5 * (V (k - h)) ^ 5 := by
    nlinarith
  exact h2

lemma sum_V5_g2_le {H : ℕ} (hH : 2 ≤ H) :
    ∑ h ∈ Ioc 0 H, (V h) ^ 5 * (gval H h) ^ 2 ≤
      Real.sqrt (M50 * C_TK) * (H : ℝ) * Jval H := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ioc 0 H)
    (fun h => (V h) ^ 5) (fun h => (gval H h) ^ 2)
  have hV10 : ∑ h ∈ Ioc 0 H, ((V h) ^ 5) ^ 2 ≤ (H : ℝ) * M50 := by
    calc
      ∑ h ∈ Ioc 0 H, ((V h) ^ 5) ^ 2
          ≤ ∑ h ∈ Ioc 0 H, W50 h := by
        refine Finset.sum_le_sum fun h _ => ?_
        unfold W50
        rw [← pow_mul]
        exact pow_le_pow_right₀ (Vge h) (by decide)
      _ ≤ (H : ℝ) * M50 := W50_mean H
  have hg4 : ∑ h ∈ Ioc 0 H, ((gval H h) ^ 2) ^ 2 ≤ C_TK * (H : ℝ) * (Jval H) ^ 2 := by
    simpa [← pow_mul] using turan_kubilius_4th hH
  have hsq : (∑ h ∈ Ioc 0 H, (V h) ^ 5 * (gval H h) ^ 2) ^ 2 ≤
      (Real.sqrt (M50 * C_TK) * (H : ℝ) * Jval H) ^ 2 := by
    have hMC : 0 ≤ M50 * C_TK := mul_nonneg M50_pos.le C_TK_pos.le
    calc
      (∑ h ∈ Ioc 0 H, (V h) ^ 5 * (gval H h) ^ 2) ^ 2
          ≤ ((H : ℝ) * M50) * (C_TK * (H : ℝ) * (Jval H) ^ 2) :=
        hcs.trans (mul_le_mul hV10 hg4 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (mul_nonneg (Nat.cast_nonneg H) M50_pos.le))
      _ = (M50 * C_TK) * ((H : ℝ) * Jval H) ^ 2 := by ring
      _ = (Real.sqrt (M50 * C_TK)) ^ 2 * ((H : ℝ) * Jval H) ^ 2 := by rw [Real.sq_sqrt hMC]
      _ = (Real.sqrt (M50 * C_TK) * (H : ℝ) * Jval H) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg H))
    (Jval_pos hH).le)

def Ufun (X H q : ℕ) : ℝ := ∑ h ∈ Ioc 0 H, if q ∈ hit X h then gval H h else 0

lemma hit_subset_Pset (X h : ℕ) : hit X h ⊆ Pset X := fun q hq => (hit_mem X h q).mp hq |>.1

theorem sum_U_sq_le {X H : ℕ} {t : ℝ} (hg : Good5 X H t) :
    ∑ q ∈ Pset X, (Ufun X H q) ^ 2 ≤
      (2 * K5 * t * Real.sqrt (M50 * C_TK) +
        3 * K5 * t ^ 2 * M50 * Real.sqrt (M50 * C_TK)) * nP X * Jval H := by
  have hexp : ∑ q ∈ Pset X, (Ufun X H q) ^ 2 =
      ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 H,
        ((hit X h ∩ hit X k).card : ℝ) * (gval H h * gval H k) := by
    calc
      ∑ q ∈ Pset X, (Ufun X H q) ^ 2
          = ∑ q ∈ Pset X, ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 H,
              (if q ∈ hit X h ∩ hit X k then gval H h * gval H k else 0) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        unfold Ufun
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases h1 : q ∈ hit X h <;> by_cases h2 : q ∈ hit X k <;> simp [h1, h2]
      _ = ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 H, ∑ q ∈ Pset X,
            (if q ∈ hit X h ∩ hit X k then gval H h * gval H k else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_comm
      _ = ∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 H,
            ((hit X h ∩ hit X k).card : ℝ) * (gval H h * gval H k) := by
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : (Pset X).filter (fun q => q ∈ hit X h ∩ hit X k) = hit X h ∩ hit X k := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_inter]
          exact ⟨fun hq => hq.2, fun hq => ⟨hit_subset_Pset X h hq.1, hq⟩⟩
        rw [hfilt]
  rw [hexp]
  have hsplit : (∑ h ∈ Ioc 0 H, ∑ k ∈ Ioc 0 H,
        ((hit X h ∩ hit X k).card : ℝ) * (gval H h * gval H k)) =
      (∑ h ∈ Ioc 0 H, ((hit X h).card : ℝ) * (gval H h) ^ 2) +
      (∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
        ((hit X h ∩ hit X k).card : ℝ) * (gval H h * gval H k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [← Finset.add_sum_erase _ _ hh]
    congr 1
    · simp [sq]
    · congr 1
      ext k
      simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  rw [hsplit]
  have hdiag : ∑ h ∈ Ioc 0 H, ((hit X h).card : ℝ) * (gval H h) ^ 2 ≤
      2 * K5 * t * Real.sqrt (M50 * C_TK) * nP X * Jval H := by
    calc
      ∑ h ∈ Ioc 0 H, ((hit X h).card : ℝ) * (gval H h) ^ 2
          ≤ ∑ h ∈ Ioc 0 H, ((2 * K5 * nP X / Real.log X) * (V h) ^ 5) * (gval H h) ^ 2 :=
        Finset.sum_le_sum fun h hh =>
          mul_le_mul_of_nonneg_right (two_hit_bound hg (Finset.mem_Ioc.mp hh).1) (sq_nonneg _)
      _ = (2 * K5 * nP X / Real.log X) * ∑ h ∈ Ioc 0 H, (V h) ^ 5 * (gval H h) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
      _ ≤ (2 * K5 * nP X / Real.log X) * (Real.sqrt (M50 * C_TK) * (H : ℝ) * Jval H) :=
        mul_le_mul_of_nonneg_left (sum_V5_g2_le hg.h2)
          (by have := K5pos; have := hg.npos; have := hg.lp; positivity)
      _ ≤ 2 * K5 * t * Real.sqrt (M50 * C_TK) * nP X * Jval H := by
        have hHle : (H : ℝ) / Real.log X ≤ t := (div_le_iff₀ hg.lp).mpr hg.hle
        have hfac : (2 * K5 * nP X / Real.log X) * (Real.sqrt (M50 * C_TK) * (H : ℝ) * Jval H) =
            (2 * K5 * Real.sqrt (M50 * C_TK) * nP X * Jval H) * ((H : ℝ) / Real.log X) := by
          ring
        rw [hfac]
        have hnn : 0 ≤ 2 * K5 * Real.sqrt (M50 * C_TK) * nP X * Jval H := by
          have := K5pos; have := hg.npos; have := Jval_pos hg.h2; positivity
        exact (mul_le_mul_of_nonneg_left hHle hnn).trans_eq (by ring)
  have hoff : ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
        ((hit X h ∩ hit X k).card : ℝ) * (gval H h * gval H k) ≤
      3 * K5 * t ^ 2 * M50 * Real.sqrt (M50 * C_TK) * nP X * Jval H := by
    have hsym : ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
          ((hit X h ∩ hit X k).card : ℝ) * (gval H h * gval H k) ≤
        ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
          ((hit X h ∩ hit X k).card : ℝ) * (gval H h) ^ 2 := by
      have hhalf : ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
            ((hit X h ∩ hit X k).card : ℝ) * (gval H h * gval H k) ≤
          ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
            ((hit X h ∩ hit X k).card : ℝ) * (((gval H h) ^ 2 + (gval H k) ^ 2) / 2) := by
        refine Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun k _ => ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        nlinarith [sq_nonneg (gval H h - gval H k)]
      have hswap : ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
            ((hit X h ∩ hit X k).card : ℝ) * (gval H k) ^ 2 =
          ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
            ((hit X h ∩ hit X k).card : ℝ) * (gval H h) ^ 2 := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => ?_
        by_cases hne : k = h
        · simp [hne]
        · rw [if_pos (Ne.symm hne), if_pos hne, Finset.inter_comm]
      have hsplit2 : ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
            ((hit X h ∩ hit X k).card : ℝ) * (((gval H h) ^ 2 + (gval H k) ^ 2) / 2) =
          (1 / 2) * (∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
              ((hit X h ∩ hit X k).card : ℝ) * (gval H h) ^ 2) +
          (1 / 2) * (∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
              ((hit X h ∩ hit X k).card : ℝ) * (gval H k) ^ 2) := by
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k _ => by ring
      linarith
    have hinner : ∀ h ∈ Ioc 0 H,
        ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
          (V k) ^ 5 * (V (if h < k then k - h else h - k)) ^ 5 ≤ (3 / 2 : ℝ) * (H : ℝ) * M50 := by
      intro h hh
      obtain ⟨hh0, hhH⟩ := Finset.mem_Ioc.mp hh
      calc
        ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
            (V k) ^ 5 * (V (if h < k then k - h else h - k)) ^ 5
            ≤ ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
                ((1 / 2 : ℝ) * W50 k + (1 / 2 : ℝ) * W50 (if h < k then k - h else h - k)) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have h1 : (V k) ^ 5 * (V (if h < k then k - h else h - k)) ^ 5 ≤
              ((V k) ^ 10 + (V (if h < k then k - h else h - k)) ^ 10) / 2 := by
            nlinarith [sq_nonneg ((V k) ^ 5 - (V (if h < k then k - h else h - k)) ^ 5)]
          have h2 : (V k) ^ 10 ≤ W50 k := pow_le_pow_right₀ (Vge k) (by decide)
          have h3 : (V (if h < k then k - h else h - k)) ^ 10 ≤
              W50 (if h < k then k - h else h - k) := pow_le_pow_right₀ (Vge _) (by decide)
          linarith
        _ = (1 / 2 : ℝ) * (∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h), W50 k) +
            (1 / 2 : ℝ) * (∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
              W50 (if h < k then k - h else h - k)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (1 / 2 : ℝ) * ((H : ℝ) * M50) + (1 / 2 : ℝ) * (2 * ((H : ℝ) * M50)) := by
          apply add_le_add
          · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => (W50_pos _).le)).trans (W50_mean H)
          · refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have hsp : (Ioc 0 H).filter (fun k => k ≠ h) =
                (Ioc 0 H).filter (fun k => h < k) ∪ (Ioc 0 H).filter (fun k => k < h) := by
              ext k
              simp only [Finset.mem_filter, Finset.mem_union]
              constructor
              · rintro ⟨hk, hne⟩
                rcases lt_or_gt_of_ne hne with hlt | hgt
                · exact Or.inr ⟨hk, hlt⟩
                · exact Or.inl ⟨hk, hgt⟩
              · rintro (⟨hk, hgt⟩ | ⟨hk, hlt⟩) <;> exact ⟨hk, by omega⟩
            have hdis : Disjoint ((Ioc 0 H).filter (fun k => h < k))
                ((Ioc 0 H).filter (fun k => k < h)) := by
              rw [Finset.disjoint_left]
              intro k hk1 hk2
              have := (Finset.mem_filter.mp hk1).2
              have := (Finset.mem_filter.mp hk2).2
              omega
            rw [hsp, Finset.sum_union hdis]
            have hgt : ∑ k ∈ (Ioc 0 H).filter (fun k => h < k),
                W50 (if h < k then k - h else h - k) ≤ (H : ℝ) * M50 := by
              calc
                ∑ k ∈ (Ioc 0 H).filter (fun k => h < k),
                    W50 (if h < k then k - h else h - k)
                    = ∑ k ∈ (Ioc 0 H).filter (fun k => h < k), W50 (k - h) :=
                  Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_filter.mp hk).2]
                _ = ∑ d ∈ ((Ioc 0 H).filter (fun k => h < k)).image (fun k => k - h), W50 d := by
                  symm
                  refine Finset.sum_image fun a ha b hb hab => ?_
                  have := (Finset.mem_filter.mp ha).2
                  have := (Finset.mem_filter.mp hb).2
                  omega
                _ ≤ ∑ d ∈ Ioc 0 H, W50 d := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (W50_pos _).le)
                  intro d hd
                  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
                  obtain ⟨hkI, hlt⟩ := Finset.mem_filter.mp hk
                  obtain ⟨_, hkH⟩ := Finset.mem_Ioc.mp hkI
                  exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
                _ ≤ (H : ℝ) * M50 := W50_mean H
            have hlt_sum : ∑ k ∈ (Ioc 0 H).filter (fun k => k < h),
                W50 (if h < k then k - h else h - k) ≤ (H : ℝ) * M50 := by
              calc
                ∑ k ∈ (Ioc 0 H).filter (fun k => k < h),
                    W50 (if h < k then k - h else h - k)
                    = ∑ k ∈ (Ioc 0 H).filter (fun k => k < h), W50 (h - k) :=
                  Finset.sum_congr rfl fun k hk => by
                    rw [if_neg (not_lt.mpr (Finset.mem_filter.mp hk).2.le)]
                _ = ∑ d ∈ ((Ioc 0 H).filter (fun k => k < h)).image (fun k => h - k), W50 d := by
                  symm
                  refine Finset.sum_image fun a ha b hb hab => ?_
                  have := (Finset.mem_filter.mp ha).2
                  have := (Finset.mem_filter.mp hb).2
                  omega
                _ ≤ ∑ d ∈ Ioc 0 H, W50 d := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (W50_pos _).le)
                  intro d hd
                  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
                  obtain ⟨hkI, hlt⟩ := Finset.mem_filter.mp hk
                  obtain ⟨hk0, _⟩ := Finset.mem_Ioc.mp hkI
                  exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
                _ ≤ (H : ℝ) * M50 := W50_mean H
            linarith
        _ = (3 / 2 : ℝ) * (H : ℝ) * M50 := by ring
    calc
      ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
          ((hit X h ∩ hit X k).card : ℝ) * (gval H h * gval H k)
          ≤ ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
              ((hit X h ∩ hit X k).card : ℝ) * (gval H h) ^ 2 := hsym
      _ ≤ ∑ h ∈ Ioc 0 H, ∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
            ((2 * K5 * nP X / (Real.log X) ^ 2) * (V h) ^ 5 * (V k) ^ 5 *
              (V (if h < k then k - h else h - k)) ^ 5) * (gval H h) ^ 2 := by
        refine Finset.sum_le_sum fun h hh => Finset.sum_le_sum fun k hk => ?_
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        obtain ⟨hh0, _⟩ := Finset.mem_Ioc.mp hh
        obtain ⟨hkI, hne⟩ := Finset.mem_filter.mp hk
        obtain ⟨hk0, _⟩ := Finset.mem_Ioc.mp hkI
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [if_neg (not_lt.mpr hlt.le), Finset.inter_comm]
          exact (three_hit_bound hg hk0 hlt).trans_eq (by ring)
        · rw [if_pos hgt]
          exact three_hit_bound hg hh0 hgt
      _ = (2 * K5 * nP X / (Real.log X) ^ 2) *
          ∑ h ∈ Ioc 0 H, ((V h) ^ 5 * (gval H h) ^ 2) *
            (∑ k ∈ (Ioc 0 H).filter (fun k => k ≠ h),
              (V k) ^ 5 * (V (if h < k then k - h else h - k)) ^ 5) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (2 * K5 * nP X / (Real.log X) ^ 2) *
          ∑ h ∈ Ioc 0 H, ((V h) ^ 5 * (gval H h) ^ 2) * ((3 / 2 : ℝ) * (H : ℝ) * M50) := by
        refine mul_le_mul_of_nonneg_left ?_
          (by have := K5pos; have := hg.npos; have := hg.lp; positivity)
        refine Finset.sum_le_sum fun h hh =>
          mul_le_mul_of_nonneg_left (hinner h hh) (mul_nonneg (pow_nonneg (Vpos h).le 5) (sq_nonneg _))
      _ = (2 * K5 * nP X / (Real.log X) ^ 2) * ((3 / 2 : ℝ) * (H : ℝ) * M50) *
          (∑ h ∈ Ioc 0 H, (V h) ^ 5 * (gval H h) ^ 2) := by
        rw [← Finset.sum_mul]; ring
      _ ≤ (2 * K5 * nP X / (Real.log X) ^ 2) * ((3 / 2 : ℝ) * (H : ℝ) * M50) *
          (Real.sqrt (M50 * C_TK) * (H : ℝ) * Jval H) :=
        mul_le_mul_of_nonneg_left (sum_V5_g2_le hg.h2)
          (by have := K5pos; have := hg.npos; have := hg.lp; have := M50_pos; positivity)
      _ ≤ 3 * K5 * t ^ 2 * M50 * Real.sqrt (M50 * C_TK) * nP X * Jval H := by
        have hHle : ((H : ℝ) / Real.log X) ^ 2 ≤ t ^ 2 :=
          pow_le_pow_left₀ (by have := hg.lp; positivity) ((div_le_iff₀ hg.lp).mpr hg.hle) 2
        have hfac : (2 * K5 * nP X / (Real.log X) ^ 2) * ((3 / 2 : ℝ) * (H : ℝ) * M50) *
            (Real.sqrt (M50 * C_TK) * (H : ℝ) * Jval H) =
            (3 * K5 * M50 * Real.sqrt (M50 * C_TK) * nP X * Jval H) *
              ((H : ℝ) / Real.log X) ^ 2 := by ring
        rw [hfac]
        have hnn : 0 ≤ 3 * K5 * M50 * Real.sqrt (M50 * C_TK) * nP X * Jval H := by
          have := K5pos; have := M50_pos; have := hg.npos; have := Jval_pos hg.h2; positivity
        exact (mul_le_mul_of_nonneg_left hHle hnn).trans_eq (by ring)
  linarith

end
end Pf09
