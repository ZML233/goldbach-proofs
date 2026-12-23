import Mathlib
import Conjectures.TriangleLogSaving.Pf10.Defs
import Conjectures.TriangleLogSaving.Pf10.FSubCore
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.ArithmeticProgressions

namespace Pf10
noncomputable section

open scoped BigOperators Classical
open Finset
open LixiangAnalyticNumberTheory.PrimeDistribution
open LixiangAnalyticNumberTheory.AnalyticTools.Summation

private lemma unique_semiprime_eq {p₁ p₂ q₁ q₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (hp : p₁ < p₂) (hq : q₁ < q₂) (he : p₁ * p₂ = q₁ * q₂) :
    p₁ = q₁ ∧ p₂ = q₂ := by
  have hc1 : p₁ = q₁ ∨ p₁ = q₂ :=
    (hp₁.dvd_mul.mp ⟨p₂, he.symm⟩).imp
      (Nat.prime_dvd_prime_iff_eq hp₁ hq₁).mp (Nat.prime_dvd_prime_iff_eq hp₁ hq₂).mp
  have hc2 : q₁ = p₁ ∨ q₁ = p₂ :=
    (hq₁.dvd_mul.mp ⟨q₂, he⟩).imp
      (Nat.prime_dvd_prime_iff_eq hq₁ hp₁).mp (Nat.prime_dvd_prime_iff_eq hq₁ hp₂).mp
  have hp1q1 : p₁ = q₁ := by
    rcases hc1 with h | h
    · exact h
    · rcases hc2 with h' | h'
      · exact h'.symm
      · omega
  exact ⟨hp1q1, Nat.eq_of_mul_eq_mul_left hp₁.pos (by simpa [hp1q1] using he)⟩

private lemma fExp_eq_double_sum (Y c d : ℕ) (α : ℝ) :
    fExp Y c d α =
      ∑ p₁ ∈ (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ d).filter (fun p => p.Prime ∧ p ^ 2 < d),
        (((1 : ℝ) - (if p₁ ^ 5 ≤ Y ^ 2 then 1 / kappa else 0) : ℝ) : ℂ) *
          ∑ p₂ ∈ (Ioc (max p₁ (c / p₁)) (d / p₁)).filter Nat.Prime,
            eAdd (α * (p₁ : ℝ) * (p₂ : ℝ)) := by
  let L : ℕ := ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let P₁ := (Ioc L d).filter (fun p => p.Prime ∧ p ^ 2 < d)
  let P₂ : ℕ → Finset ℕ := fun p₁ => (Ioc (max p₁ (c / p₁)) (d / p₁)).filter Nat.Prime
  let wt : ℕ → ℝ := fun p₁ => 1 - (if p₁ ^ 5 ≤ Y ^ 2 then 1 / kappa else 0)
  have hgt_cube : ∀ p₁ : ℕ, L < p₁ ↔ Y < p₁ ^ 3 := by
    intro p₁
    rw [show L < p₁ ↔ (Y : ℝ) ^ (1 / 3 : ℝ) < (p₁ : ℝ) from Nat.floor_lt (by positivity)]
    constructor
    · intro h
      have hr : ((Y : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (p₁ : ℝ) ^ 3 := by gcongr
      rw [← Real.rpow_natCast ((Y : ℝ) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul (Nat.cast_nonneg Y)] at hr
      norm_num at hr; exact_mod_cast hr
    · intro h
      calc (Y : ℝ) ^ (1 / 3 : ℝ) < ((p₁ : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_lt_rpow (Nat.cast_nonneg Y) (by exact_mod_cast h) (by norm_num)
        _ = (p₁ : ℝ) := by
            rw [← Real.rpow_natCast (p₁ : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg p₁)]; norm_num
  have hfSub_eq : ∀ x ∈ Ioc c d, fSub Y x =
      ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂ p₁, if p₁ * p₂ = x then wt p₁ else 0 := by
    intro x hx
    simp only [mem_Ioc] at hx
    by_cases hD : isD Y x
    · obtain ⟨q₁, q₂, hq₁, hq₂, hcube, hlt, heq⟩ := hD
      have hq₁_mem : q₁ ∈ P₁ := by
        simp only [P₁, mem_filter, mem_Ioc]
        have hsq : q₁ ^ 2 < d := by
          calc q₁ ^ 2 = q₁ * q₁ := by ring
            _ < q₁ * q₂ := Nat.mul_lt_mul_of_pos_left hlt hq₁.pos
            _ = x := heq.symm
            _ ≤ d := hx.2
        exact ⟨⟨(hgt_cube q₁).mpr hcube, by have := hq₁.one_lt.le; nlinarith⟩, hq₁, hsq⟩
      have hq₂_mem : q₂ ∈ P₂ q₁ := by
        simp only [P₂, mem_filter, mem_Ioc]
        refine ⟨⟨max_lt hlt ?_, ?_⟩, hq₂⟩
        · rw [Nat.div_lt_iff_lt_mul hq₁.pos, mul_comm, ← heq]; exact hx.1
        · rw [Nat.le_div_iff_mul_le hq₁.pos, mul_comm, ← heq]; exact hx.2
      have hsum_single : ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂ p₁, (if p₁ * p₂ = x then wt p₁ else 0) = wt q₁ := by
        rw [Finset.sum_eq_single q₁]
        · rw [Finset.sum_eq_single q₂]
          · simp [heq]
          · intro p₂ hp₂ hne
            simp only [P₂, mem_filter, mem_Ioc] at hp₂
            rw [ite_eq_right]
            intro hm
            exact hne (unique_semiprime_eq hq₁ hp₂.2 hq₁ hq₂
              (lt_of_le_of_lt (le_max_left _ _) hp₂.1.1) hlt (hm.trans heq)).2
          · intro h; exact (h hq₂_mem).elim
        · intro p₁ hp₁ hne
          apply Finset.sum_eq_zero; intro p₂ hp₂
          simp only [P₁, P₂, mem_filter, mem_Ioc] at hp₁ hp₂
          rw [ite_eq_right]
          intro hm
          exact hne (unique_semiprime_eq hp₁.2.1 hp₂.2 hq₁ hq₂
            (lt_of_le_of_lt (le_max_left _ _) hp₂.1.1) hlt (hm.trans heq)).1
        · intro h; exact (h hq₁_mem).elim
      rw [hsum_single]
      unfold fSub wt
      rw [ite_eq_left ⟨q₁, q₂, hq₁, hq₂, hcube, hlt, heq⟩]
      by_cases h5 : q₁ ^ 5 ≤ Y ^ 2
      · rw [ite_eq_left h5, ite_eq_left ⟨q₁, q₂, hq₁, hq₂, hcube, h5, hlt, heq⟩]
      · rw [ite_eq_right h5, ite_eq_right]
        · simp
        · intro ⟨r₁, r₂, hr₁, hr₂, _, hr5, hrlt, hreq⟩
          exact h5 ((unique_semiprime_eq hr₁ hr₂ hq₁ hq₂ hrlt hlt (hreq.symm.trans heq)).1 ▸ hr5)
    · have hT : ¬ isT Y x := fun ⟨p₁, p₂, hp₁, hp₂, h1, _, h2, h3⟩ =>
        hD ⟨p₁, p₂, hp₁, hp₂, h1, h2, h3⟩
      simp only [fSub, ite_eq_right hD, ite_eq_right hT, zero_div, sub_zero]
      symm; apply Finset.sum_eq_zero; intro p₁ hp₁; apply Finset.sum_eq_zero; intro p₂ hp₂
      simp only [P₁, P₂, mem_filter, mem_Ioc] at hp₁ hp₂
      rw [ite_eq_right]
      intro hm
      exact hD ⟨p₁, p₂, hp₁.2.1, hp₂.2, (hgt_cube p₁).mp hp₁.1.1,
        lt_of_le_of_lt (le_max_left _ _) hp₂.1.1, hm.symm⟩
  unfold fExp
  calc ∑ x ∈ Ioc c d, (fSub Y x : ℂ) * eAdd (α * (x : ℝ))
      = ∑ x ∈ Ioc c d, ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂ p₁,
          (if p₁ * p₂ = x then (wt p₁ : ℂ) * eAdd (α * (x : ℝ)) else 0) := by
        apply Finset.sum_congr rfl; intro x hx
        rw [hfSub_eq x hx]; push_cast; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p₁ _; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p₂ _; split_ifs <;> simp
    _ = ∑ p₁ ∈ P₁, ∑ p₂ ∈ P₂ p₁, ∑ x ∈ Ioc c d,
          (if p₁ * p₂ = x then (wt p₁ : ℂ) * eAdd (α * (x : ℝ)) else 0) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro _ _; exact Finset.sum_comm
    _ = ∑ p₁ ∈ P₁, (wt p₁ : ℂ) * ∑ p₂ ∈ P₂ p₁, eAdd (α * (p₁ : ℝ) * (p₂ : ℝ)) := by
        apply Finset.sum_congr rfl; intro p₁ hp₁; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p₂ hp₂
        simp only [P₁, P₂, mem_filter, mem_Ioc] at hp₁ hp₂
        have hmem : p₁ * p₂ ∈ Ioc c d := by
          simp only [mem_Ioc]
          exact ⟨by have := (Nat.div_lt_iff_lt_mul hp₁.2.1.pos).mp (lt_of_le_of_lt (le_max_right _ _) hp₂.1.1); rwa [mul_comm] at this,
                 by have := (Nat.le_div_iff_mul_le hp₁.2.1.pos).mp hp₂.1.2; rwa [mul_comm] at this⟩
        rw [Finset.sum_eq_single (p₁ * p₂)]
        · simp only [↓reduceIte, Nat.cast_mul]; congr 1; ring
        · intro x _ hne; exact ite_eq_right (Ne.symm hne)
        · intro h; exact (h hmem).elim

private lemma vF_eq_double_sum (Y c d q : ℕ) (β : ℝ) :
    ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * vF Y c d β =
      ∑ p₁ ∈ (Ioc ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ d).filter (fun p => p.Prime ∧ p ^ 2 < d),
        (((1 : ℝ) - (if p₁ ^ 5 ≤ Y ^ 2 then 1 / kappa else 0) : ℝ) : ℂ) *
          (((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
            ∑ m ∈ Ioc (max (p₁ ^ 2) c) d,
              (((1 : ℝ) / ((p₁ : ℝ) * Real.log ((m : ℝ) / (p₁ : ℝ)))) : ℂ) * eAdd (β * (m : ℝ))) := by
  let L : ℕ := ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let P₁ := (Ioc L d).filter (fun p => p.Prime ∧ p ^ 2 < d)
  let wt : ℕ → ℝ := fun p₁ => 1 - (if p₁ ^ 5 ≤ Y ^ 2 then 1 / kappa else 0)
  let μφ : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
  unfold vF
  rw [Finset.mul_sum]
  calc ∑ m ∈ Ioc c d, μφ * ((wSub Y m : ℂ) * eAdd (β * (m : ℝ)))
      = ∑ m ∈ Ioc c d, ∑ p₁ ∈ P₁,
          (if p₁ ^ 2 < m then (wt p₁ : ℂ) * (μφ *
            ((((1 : ℝ) / ((p₁ : ℝ) * Real.log ((m : ℝ) / (p₁ : ℝ)))) : ℂ) * eAdd (β * (m : ℝ)))) else 0) := by
        apply Finset.sum_congr rfl; intro m hm
        simp only [mem_Ioc] at hm
        have hw_eq : wSub Y m = ∑ p₁ ∈ P₁,
            if p₁ ^ 2 < m then wt p₁ * ((1 : ℝ) / ((p₁ : ℝ) * Real.log ((m : ℝ) / (p₁ : ℝ)))) else 0 := by
          unfold wSub
          have hsub1 : (Ioc L m).filter (fun p => p.Prime ∧ p ^ 2 < m) = P₁.filter (fun p => p ^ 2 < m) := by
            ext p; simp only [P₁, mem_filter, mem_Ioc]
            exact ⟨fun ⟨⟨h1, h2⟩, hp, hsq⟩ => ⟨⟨⟨h1, h2.trans hm.2⟩, hp, hsq.trans_le hm.2⟩, hsq⟩,
                   fun ⟨⟨⟨h1, _⟩, hp, _⟩, hsq⟩ => ⟨⟨h1, by have := hp.one_lt.le; nlinarith⟩, hp, hsq⟩⟩
          have hsub2 : (Ioc L m).filter (fun p => p.Prime ∧ p ^ 5 ≤ Y ^ 2 ∧ p ^ 2 < m) =
              (P₁.filter (fun p => p ^ 2 < m)).filter (fun p => p ^ 5 ≤ Y ^ 2) := by
            rw [← hsub1]; ext p; simp only [mem_filter]; tauto
          rw [hsub1, hsub2, Finset.sum_div, Finset.sum_filter (s := P₁.filter _),
            ← Finset.sum_sub_distrib, Finset.sum_filter (s := P₁)]
          apply Finset.sum_congr rfl; intro p₁ _; dsimp only [wt]; split_ifs <;> ring
        rw [hw_eq]; push_cast
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro p₁ _; split_ifs <;> (push_cast; ring)
    _ = ∑ p₁ ∈ P₁, (wt p₁ : ℂ) * (μφ * ∑ m ∈ Ioc (max (p₁ ^ 2) c) d,
          (((1 : ℝ) / ((p₁ : ℝ) * Real.log ((m : ℝ) / (p₁ : ℝ)))) : ℂ) * eAdd (β * (m : ℝ))) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro p₁ _
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr
        · ext m; simp only [mem_filter, mem_Ioc]; omega
        · intro m _; rfl

private lemma partA_bound {Y c d q p₁ : ℕ} {a : ℤ} {β A Csw γ : ℝ}
    (hA : 0 ≤ A) (hCsw : 0 < Csw) (hγ : 0 < γ)
    (hsw : ∀ (x : ℝ) (q r : ℕ), 2 ≤ x → 1 ≤ q → (q : ℝ) ≤ Real.log x ^ (2 * A) → r.Coprime q →
      |piAP x q r - logIntegral x / q.totient| ≤ Csw * x * Real.exp (-γ * Real.sqrt (Real.log x)))
    (hY_pos : 0 < (Y : ℝ)) (hlogY : 40 ≤ Real.log (Y : ℝ)) (hlogY_gam : γ ≤ Real.sqrt (Real.log (Y : ℝ)))
    (hd : d ≤ Y) (hq1 : 1 ≤ q) (hq_bd : (q : ℝ) ≤ (Real.log (Y : ℝ)) ^ A)
    (hgcd : Int.gcd a q = 1) (hβ_bd : |β| ≤ (Real.log (Y : ℝ)) ^ A / (Y : ℝ))
    (hp₁_prime : p₁.Prime) (hp₁_gt_L : ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p₁)
    (hp₁_sq_lt_d : p₁ ^ 2 < d) (hq_lt_p₁ : q < p₁)
    (hL_lo : (Y : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ))
    (hL2 : 2 ≤ ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊)
    (hLU : max p₁ (c / p₁) < d / p₁)
    (hlog_q_le : ∀ t : ℝ, (⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ t → (q : ℝ) ≤ (Real.log t) ^ (2 * A)) :
    ‖(∑ p₂ ∈ (Ioc (max p₁ (c / p₁)) (d / p₁)).filter Nat.Prime,
        eAdd (((a : ℝ) / (q : ℝ) + β) * (p₁ : ℝ) * (p₂ : ℝ))) -
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
        ∑ k ∈ Ioc (max p₁ (c / p₁)) (d / p₁),
          ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ))‖ ≤
    4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ (2 * A) *
      Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)) := by
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hlogY_ge1 : 1 ≤ Real.log (Y : ℝ) := by linarith
  have hp₁_pos : (0 : ℝ) < p₁ := by exact_mod_cast hp₁_prime.pos
  have hp₁_cop : p₁.Coprime q := hp₁_prime.coprime_iff_not_dvd.mpr
    (fun hdvd => absurd (Nat.le_of_dvd (by omega) hdvd) (by omega))
  let L := ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let L₁ := max p₁ (c / p₁)
  let U₁ := d / p₁
  let Rq := (range q).filter (fun r => r.Coprime q)
  have hact_split :
      (∑ p₂ ∈ (Ioc L₁ U₁).filter Nat.Prime, eAdd (((a : ℝ) / (q : ℝ) + β) * (p₁ : ℝ) * (p₂ : ℝ))) =
      ∑ r ∈ Rq, eAdd ((a : ℝ) * (p₁ : ℝ) * (r : ℝ) / (q : ℝ)) *
        ∑ p₂ ∈ (Ioc L₁ U₁).filter (fun p => p.Prime ∧ p ≡ r [MOD q]),
          eAdd (β * (p₁ : ℝ) * (p₂ : ℝ)) := by
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := (Ioc L₁ U₁).filter Nat.Prime)
      (t := Rq) (g := fun p => p % q) (fun p hp => by
        simp only [mem_filter, mem_Ioc, Rq, mem_range] at hp ⊢
        refine ⟨Nat.mod_lt p (by omega), ?_⟩
        have hp_gt_q : q < p := hq_lt_p₁.trans ((le_max_left p₁ (c / p₁)).trans_lt hp.1.1)
        have hcp : q.Coprime p := (hp.2.coprime_iff_not_dvd.mpr
          (fun hdvd => absurd (Nat.le_of_dvd (by omega) hdvd) (by omega))).symm
        change Nat.gcd (p % q) q = 1
        exact (Nat.gcd_rec q p).symm.trans hcp.gcd_eq_one)
      (f := fun p₂ => eAdd (((a : ℝ) / (q : ℝ) + β) * (p₁ : ℝ) * (p₂ : ℝ)))).symm
    rw [hfib]
    apply Finset.sum_congr rfl; intro r hr
    have hr_lt : r < q := (mem_range.mp (mem_filter.mp hr).1)
    rw [Finset.mul_sum, Finset.filter_filter]
    apply Finset.sum_congr
    · ext p; simp only [mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hr_lt]
    · intro p₂ hp₂
      have hmod : p₂ ≡ r [MOD q] := (mem_filter.mp hp₂).2.2
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp (show (r : ℤ) ≡ (p₂ : ℤ) [ZMOD q] by exact_mod_cast hmod.symm)
      have hcast : (p₂ : ℝ) = (r : ℝ) + (q : ℝ) * (t : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) ht; push_cast at this; linarith
      rw [show ((a : ℝ) / (q : ℝ) + β) * (p₁ : ℝ) * (p₂ : ℝ) =
          (a : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) / (q : ℝ) + β * (p₁ : ℝ) * (p₂ : ℝ) by ring, eAdd_add]
      congr 1
      have hper : (a : ℝ) * (p₁ : ℝ) * (p₂ : ℝ) / (q : ℝ) =
          ((a * (p₁ : ℤ) * t : ℤ) : ℝ) + (a : ℝ) * (p₁ : ℝ) * (r : ℝ) / (q : ℝ) := by
        rw [hcast]; push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : q ≠ 0)]; ring
      rw [hper, eAdd_add, eAdd_int, one_mul]
  have hram : ∑ r ∈ Rq, eAdd ((a : ℝ) * (p₁ : ℝ) * (r : ℝ) / (q : ℝ)) =
      (ArithmeticFunction.moebius q : ℂ) := by
    have hcop : Int.gcd (a * (p₁ : ℤ)) q = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp ((Int.isCoprime_iff_gcd_eq_one.mpr hgcd).mul_left
        (Int.isCoprime_iff_gcd_eq_one.mpr (by simpa [Nat.Coprime] using hp₁_cop)))
    simpa [Rq, Int.cast_mul, Int.cast_natCast] using ramanujan_sum_int q hq1 (a * (p₁ : ℤ)) hcop
  have hmid_split :
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
        ∑ k ∈ Ioc L₁ U₁, ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ)) =
      ∑ r ∈ Rq, eAdd ((a : ℝ) * (p₁ : ℝ) * (r : ℝ) / (q : ℝ)) *
        ((q.totient : ℂ)⁻¹ *
          ∑ k ∈ Ioc L₁ U₁, ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ))) := by
    rw [← Finset.sum_mul, hram]; ring
  rw [hact_split, hmid_split, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hper_r : ∀ r ∈ Rq,
      ‖eAdd ((a : ℝ) * (p₁ : ℝ) * (r : ℝ) / (q : ℝ)) *
          (∑ p₂ ∈ (Ioc L₁ U₁).filter (fun p => p.Prime ∧ p ≡ r [MOD q]),
              eAdd (β * (p₁ : ℝ) * (p₂ : ℝ))) -
        eAdd ((a : ℝ) * (p₁ : ℝ) * (r : ℝ) / (q : ℝ)) *
          ((q.totient : ℂ)⁻¹ *
            ∑ k ∈ Ioc L₁ U₁, ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ)))‖ ≤
      4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ A *
        Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)) := by
    intro r hr
    have hr_cop : r.Coprime q := (mem_filter.mp hr).2
    rw [← mul_sub, norm_mul, norm_eAdd, one_mul]
    let bseq : ℕ → ℂ := fun k =>
      (if k.Prime ∧ k ≡ r [MOD q] then (1 : ℂ) else 0) -
        (q.totient : ℂ)⁻¹ * ((Real.log (k : ℝ))⁻¹ : ℂ)
    let gseq : ℕ → ℂ := fun k => eAdd (β * (p₁ : ℝ) * (k : ℝ))
    have hrew : (∑ p₂ ∈ (Ioc L₁ U₁).filter (fun p => p.Prime ∧ p ≡ r [MOD q]), gseq p₂) -
        (q.totient : ℂ)⁻¹ * ∑ k ∈ Ioc L₁ U₁, ((Real.log (k : ℝ))⁻¹ : ℂ) * gseq k =
        ∑ k ∈ Ioc L₁ U₁, bseq k * gseq k := by
      rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; dsimp only [bseq]; split_ifs <;> ring
    rw [hrew, abel_Ioc_from bseq gseq hLU.le]
    let E : ℝ := 2 * (Csw + 1) * ((Y : ℝ) / (p₁ : ℝ)) *
      Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ)))
    have hE_nn : 0 ≤ E := by positivity
    have hpart_r : ∀ k : ℕ, L₁ ≤ k → k ≤ U₁ → ‖∑ i ∈ Ioc L₁ k, bseq i‖ ≤ E := by
      intro k hLk hkU
      have hreal_eq : ∑ i ∈ Ioc L₁ k, bseq i =
          (((piAP (k : ℝ) q r - piAP (L₁ : ℝ) q r) -
            (q.totient : ℝ)⁻¹ * ∑ i ∈ Ioc L₁ k, (Real.log (i : ℝ))⁻¹ : ℝ) : ℂ) := by
        dsimp only [bseq]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hcard_eq : (∑ i ∈ Ioc L₁ k, if i.Prime ∧ i ≡ r [MOD q] then (1 : ℂ) else 0) =
            ((piAP (k : ℝ) q r - piAP (L₁ : ℝ) q r : ℝ) : ℂ) := by
          rw [← prime_card_Ioc_eq_piAP_sub (a := L₁) (b := k) (q := q) (r := r) hLk,
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
          push_cast; rfl
        rw [hcard_eq]; push_cast; rfl
      rw [hreal_eq, Complex.norm_real, Real.norm_eq_abs]
      have hL₁_ge_L : (L : ℝ) ≤ (L₁ : ℝ) :=
        by exact_mod_cast (hp₁_gt_L.le.trans (le_max_left p₁ (c / p₁)))
      have hL₁2 : 2 ≤ L₁ := hL2.trans (hp₁_gt_L.le.trans (le_max_left p₁ (c / p₁)))
      have hexp_ge : ∀ t : ℝ, (L : ℝ) ≤ t →
          Real.exp (-γ * Real.sqrt (Real.log t)) ≤
            Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) := by
        intro t ht
        have hlt : Real.log (Y : ℝ) / 4 ≤ Real.log t := by
          have := Real.log_le_log (by positivity) (hL_lo.trans ht)
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hY_pos] at this
          linarith [Real.log_two_lt_d9]
        have hs : Real.sqrt (Real.log (Y : ℝ)) / 2 ≤ Real.sqrt (Real.log t) := by
          calc Real.sqrt (Real.log (Y : ℝ)) / 2 = Real.sqrt (Real.log (Y : ℝ) / 4) := by
                rw [Real.sqrt_div hlogY_pos.le, show Real.sqrt 4 = 2 by norm_num]
            _ ≤ Real.sqrt (Real.log t) := Real.sqrt_le_sqrt hlt
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hsw_k := hsw (k : ℝ) q r (by exact_mod_cast (hL₁2.trans hLk)) hq1
        (hlog_q_le (k : ℝ) (hL₁_ge_L.trans (by exact_mod_cast hLk))) hr_cop
      have hsw_L := hsw (L₁ : ℝ) q r (by exact_mod_cast hL₁2) hq1
        (hlog_q_le (L₁ : ℝ) hL₁_ge_L) hr_cop
      have hli := liSum_sub_logIntegral_le hL₁2 hLk
      have hphi1 : (q.totient : ℝ)⁻¹ ≤ 1 := by
        rw [inv_le_one_iff₀]; right; exact_mod_cast Nat.totient_pos.mpr hq1
      have hU₁_le : (U₁ : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := by
        rw [le_div_iff₀ hp₁_pos]
        exact_mod_cast ((Nat.div_mul_le_self d p₁).trans hd)
      have hk_le : (k : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := (Nat.cast_le.mpr hkU).trans hU₁_le
      have hL₁_le : (L₁ : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := (Nat.cast_le.mpr hLU.le).trans hU₁_le
      have hYp_ge : Real.sqrt (Y : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := by
        rw [le_div_iff₀ hp₁_pos]
        have hp_le_sq : (p₁ : ℝ) ≤ Real.sqrt (Y : ℝ) :=
          (Real.le_sqrt hp₁_pos.le hY_pos.le).mpr (by exact_mod_cast (hp₁_sq_lt_d.le.trans hd))
        exact (mul_le_mul_of_nonneg_left hp_le_sq (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hY_pos.le)
      have h1_le : 1 ≤ ((Y : ℝ) / (p₁ : ℝ)) * Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) := by
        calc (1 : ℝ) ≤ Real.exp (Real.log (Y : ℝ) / 2 - (γ / 2) * Real.sqrt (Real.log (Y : ℝ))) := by
              rw [Real.one_le_exp_iff]; nlinarith [Real.sq_sqrt hlogY_pos.le, hlogY_gam]
          _ = Real.sqrt (Y : ℝ) * Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) := by
              rw [sub_eq_add_neg, Real.exp_add,
                show Real.exp (Real.log (Y : ℝ) / 2) = Real.sqrt (Y : ℝ) by
                  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hY_pos]; congr 1; ring]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hYp_ge (Real.exp_pos _).le
      have h3 : |(q.totient : ℝ)⁻¹ * ((∑ i ∈ Ioc L₁ k, (Real.log (i : ℝ))⁻¹) -
          (logIntegral (k : ℝ) - logIntegral (L₁ : ℝ)))| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        exact (mul_le_mul hphi1 hli (abs_nonneg _) zero_le_one).trans_eq (one_mul 2)
      have hsp : (piAP (k : ℝ) q r - piAP (L₁ : ℝ) q r) -
          (q.totient : ℝ)⁻¹ * ∑ i ∈ Ioc L₁ k, (Real.log (i : ℝ))⁻¹ =
        ((piAP (k : ℝ) q r - logIntegral (k : ℝ) / q.totient) -
          (piAP (L₁ : ℝ) q r - logIntegral (L₁ : ℝ) / q.totient)) -
        (q.totient : ℝ)⁻¹ * ((∑ i ∈ Ioc L₁ k, (Real.log (i : ℝ))⁻¹) -
          (logIntegral (k : ℝ) - logIntegral (L₁ : ℝ))) := by ring
      rw [hsp]
      have hk_e := mul_le_mul (mul_le_mul_of_nonneg_left hk_le hCsw.le)
        (hexp_ge (k : ℝ) (hL₁_ge_L.trans (by exact_mod_cast hLk))) (Real.exp_pos _).le (by positivity)
      have hL_e := mul_le_mul (mul_le_mul_of_nonneg_left hL₁_le hCsw.le)
        (hexp_ge (L₁ : ℝ) hL₁_ge_L) (Real.exp_pos _).le (by positivity)
      dsimp only [E]
      have htri : |((piAP (k : ℝ) q r - logIntegral (k : ℝ) / q.totient) -
            (piAP (L₁ : ℝ) q r - logIntegral (L₁ : ℝ) / q.totient)) -
          (q.totient : ℝ)⁻¹ * ((∑ i ∈ Ioc L₁ k, (Real.log (i : ℝ))⁻¹) -
            (logIntegral (k : ℝ) - logIntegral (L₁ : ℝ)))| ≤
          |piAP (k : ℝ) q r - logIntegral (k : ℝ) / q.totient| +
          |piAP (L₁ : ℝ) q r - logIntegral (L₁ : ℝ) / q.totient| +
          |(q.totient : ℝ)⁻¹ * ((∑ i ∈ Ioc L₁ k, (Real.log (i : ℝ))⁻¹) -
            (logIntegral (k : ℝ) - logIntegral (L₁ : ℝ)))| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      linarith
    have hbd1 : ‖(∑ i ∈ Ioc L₁ U₁, bseq i) * gseq U₁‖ ≤ E := by
      rw [norm_mul, norm_eAdd, mul_one]; exact hpart_r U₁ hLU.le le_rfl
    have hbd2 : ‖∑ k ∈ Ico L₁ U₁, (∑ i ∈ Ioc L₁ k, bseq i) * (gseq (k + 1) - gseq k)‖ ≤
        E * (2 * Real.pi * (Real.log (Y : ℝ)) ^ A) := by
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ k ∈ Ico L₁ U₁,
          ‖(∑ i ∈ Ioc L₁ k, bseq i) * (gseq (k + 1) - gseq k)‖ ≤
            E * (2 * Real.pi * |β| * (p₁ : ℝ)) := by
        intro k hk; simp only [mem_Ico] at hk
        rw [norm_mul]
        apply mul_le_mul (hpart_r k hk.1 hk.2.le) _ (norm_nonneg _) hE_nn
        refine (eAdd_sub_le _ _).trans ?_
        rw [show β * (p₁ : ℝ) * ((k + 1 : ℕ) : ℝ) - β * (p₁ : ℝ) * (k : ℝ) = β * (p₁ : ℝ) by push_cast; ring,
          abs_mul, abs_of_pos hp₁_pos]
        linarith
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have hlen : ((U₁ - L₁ : ℕ) : ℝ) * (p₁ : ℝ) ≤ (Y : ℝ) := by
        exact_mod_cast ((Nat.mul_le_mul_right p₁ (Nat.sub_le U₁ L₁)).trans
          ((Nat.div_mul_le_self d p₁).trans hd))
      have hβY : |β| * (Y : ℝ) ≤ (Real.log (Y : ℝ)) ^ A := (le_div_iff₀ hY_pos).mp hβ_bd
      calc ((U₁ - L₁ : ℕ) : ℝ) * (E * (2 * Real.pi * |β| * (p₁ : ℝ)))
          = E * (2 * Real.pi * (|β| * (((U₁ - L₁ : ℕ) : ℝ) * (p₁ : ℝ)))) := by ring
        _ ≤ E * (2 * Real.pi * (Real.log (Y : ℝ)) ^ A) := by
            gcongr; exact (mul_le_mul_of_nonneg_left hlen (abs_nonneg β)).trans hβY
    have h1log : 1 ≤ (Real.log (Y : ℝ)) ^ A := Real.one_le_rpow hlogY_ge1 hA
    have h12 := (norm_sub_le _ _).trans (add_le_add hbd1 hbd2)
    rw [show E + E * (2 * Real.pi * (Real.log (Y : ℝ)) ^ A) =
        E * (1 + 2 * Real.pi * (Real.log (Y : ℝ)) ^ A) by ring] at h12
    have hE_eq : E * (1 + 2 * Real.pi * (Real.log (Y : ℝ)) ^ A) ≤
        E * ((1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ A) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hE_nn
    refine h12.trans (hE_eq.trans ?_)
    dsimp only [E]
    have h2 : 2 * (Csw + 1) * ((Y : ℝ) / (p₁ : ℝ)) *
        Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) *
        ((1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ A) ≤
      4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ A *
        Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)) := by
      have : 0 ≤ (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ A *
          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)) := by positivity
      linarith
    exact h2
  refine (Finset.sum_le_sum hper_r).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (Rq.card : ℝ) ≤ (Real.log (Y : ℝ)) ^ A :=
    (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq (Finset.card_range q))).trans hq_bd
  calc (Rq.card : ℝ) * (4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ A *
          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)))
      ≤ (Real.log (Y : ℝ)) ^ A * (4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ A *
          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ (2 * A) *
          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)) := by
        have hsq : (Real.log (Y : ℝ)) ^ A * (Real.log (Y : ℝ)) ^ A =
            (Real.log (Y : ℝ)) ^ (2 * A) := by
          rw [← Real.rpow_add hlogY_pos]; congr 1; ring
        rw [← hsq]; ring

private lemma partB_cell_le {p₁ k r : ℕ} {β : ℝ}
    (hp₁_pos : (0 : ℝ) < p₁) (hk4 : (4 : ℝ) ≤ (k : ℝ)) (hr : r < p₁) :
    ‖(((1 : ℝ) / ((p₁ : ℝ) * Real.log (k : ℝ))) : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ)) -
      (((1 : ℝ) / ((p₁ : ℝ) * Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ)))) : ℂ) *
        eAdd (β * ((p₁ * k - r : ℕ) : ℝ))‖ ≤
    2 * Real.pi * |β| + 2 / ((p₁ : ℝ) * (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by linarith
  have hr_le : (r : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast hr.le
  have hm_cast : ((p₁ * k - r : ℕ) : ℝ) = (p₁ : ℝ) * (k : ℝ) - (r : ℝ) := by
    have hk1_nat : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
    have hle_nat : r ≤ p₁ * k := le_trans hr.le (Nat.le_mul_of_pos_right p₁ hk1_nat)
    rw [Nat.cast_sub hle_nat, Nat.cast_mul]
  have hratio_ge : (k : ℝ) - 1 ≤ ((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ) := by
    rw [hm_cast, le_div_iff₀ hp₁_pos]; nlinarith
  have hratio_le : ((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ) ≤ (k : ℝ) := by
    rw [hm_cast, div_le_iff₀ hp₁_pos]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have hk1_pos : 0 < (k : ℝ) - 1 := by linarith
  have hlogk1 : 1 ≤ Real.log ((k : ℝ) - 1) :=
    (Real.le_log_iff_exp_le hk1_pos).mpr (by linarith [Real.exp_one_lt_d9])
  have hlogm1 : 1 ≤ Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ)) :=
    hlogk1.trans (Real.log_le_log hk1_pos hratio_ge)
  have hlogk_ge1 : 1 ≤ Real.log (k : ℝ) :=
    hlogm1.trans (Real.log_le_log (by linarith) hratio_le)
  let c₁ : ℝ := 1 / ((p₁ : ℝ) * Real.log (k : ℝ))
  let c₂ : ℝ := 1 / ((p₁ : ℝ) * Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ)))
  have hsp : (c₁ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ)) -
      (c₂ : ℂ) * eAdd (β * ((p₁ * k - r : ℕ) : ℝ)) =
    (c₁ : ℂ) * (eAdd (β * (p₁ : ℝ) * (k : ℝ)) - eAdd (β * ((p₁ * k - r : ℕ) : ℝ))) +
    ((c₁ - c₂ : ℝ) : ℂ) * eAdd (β * ((p₁ * k - r : ℕ) : ℝ)) := by push_cast; ring
  have hcast_eq : (((1 : ℝ) / ((p₁ : ℝ) * Real.log (k : ℝ))) : ℂ) = (c₁ : ℂ) := by
    dsimp only [c₁]; push_cast; rfl
  have hcast_eq2 : (((1 : ℝ) / ((p₁ : ℝ) * Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ)))) : ℂ) =
      (c₂ : ℂ) := by dsimp only [c₂]; push_cast; rfl
  rw [hcast_eq, hcast_eq2, hsp]
  have h1 : ‖(c₁ : ℂ) * (eAdd (β * (p₁ : ℝ) * (k : ℝ)) -
      eAdd (β * ((p₁ * k - r : ℕ) : ℝ)))‖ ≤ 2 * Real.pi * |β| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [c₁]; positivity)]
    have hdist : |β * (p₁ : ℝ) * (k : ℝ) - β * ((p₁ * k - r : ℕ) : ℝ)| ≤ |β| * (p₁ : ℝ) := by
      rw [hm_cast,
        show β * (p₁ : ℝ) * (k : ℝ) - β * ((p₁ : ℝ) * (k : ℝ) - (r : ℝ)) = β * (r : ℝ) by ring,
        abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
      exact mul_le_mul_of_nonneg_left hr_le (abs_nonneg β)
    have he : ‖eAdd (β * (p₁ : ℝ) * (k : ℝ)) - eAdd (β * ((p₁ * k - r : ℕ) : ℝ))‖ ≤
        2 * Real.pi * (|β| * (p₁ : ℝ)) :=
      (eAdd_sub_le _ _).trans (mul_le_mul_of_nonneg_left hdist (by positivity))
    have hc₁_le : c₁ ≤ 1 / (p₁ : ℝ) :=
      one_div_le_one_div_of_le hp₁_pos (le_mul_of_one_le_right hp₁_pos.le hlogk_ge1)
    calc c₁ * ‖eAdd (β * (p₁ : ℝ) * (k : ℝ)) - eAdd (β * ((p₁ * k - r : ℕ) : ℝ))‖
        ≤ (1 / (p₁ : ℝ)) * (2 * Real.pi * (|β| * (p₁ : ℝ))) :=
          mul_le_mul hc₁_le he (norm_nonneg _) (by positivity)
      _ = 2 * Real.pi * |β| := by field_simp [hp₁_pos.ne']
  have h2 : ‖((c₁ - c₂ : ℝ) : ℂ) * eAdd (β * ((p₁ * k - r : ℕ) : ℝ))‖ ≤
      2 / ((p₁ : ℝ) * (k : ℝ)) := by
    rw [norm_mul, norm_eAdd, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hld_nn : 0 ≤ Real.log (k : ℝ) - Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ)) :=
      sub_nonneg.mpr (Real.log_le_log (by linarith) hratio_le)
    have hld_le : Real.log (k : ℝ) - Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ)) ≤ 2 / (k : ℝ) := by
      calc Real.log (k : ℝ) - Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ))
          = Real.log ((k : ℝ) / (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ))) :=
            (Real.log_div hk_pos.ne' (by linarith)).symm
        _ ≤ Real.log ((k : ℝ) / ((k : ℝ) - 1)) :=
            Real.log_le_log (div_pos hk_pos (by linarith))
              (div_le_div_of_nonneg_left hk_pos.le hk1_pos hratio_ge)
        _ ≤ (k : ℝ) / ((k : ℝ) - 1) - 1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        _ = 1 / ((k : ℝ) - 1) := by field_simp [hk1_pos.ne']; ring
        _ ≤ 2 / (k : ℝ) := by rw [div_le_div_iff₀ hk1_pos hk_pos]; linarith
    have hcd : |c₁ - c₂| = (Real.log (k : ℝ) - Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ))) /
        ((p₁ : ℝ) * Real.log (k : ℝ) * Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ))) := by
      dsimp only [c₁, c₂]
      have he : 1 / ((p₁ : ℝ) * Real.log (k : ℝ)) -
          1 / ((p₁ : ℝ) * Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ))) =
        -(Real.log (k : ℝ) - Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ))) /
        ((p₁ : ℝ) * Real.log (k : ℝ) * Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ))) := by
        field_simp; ring
      rw [he, neg_div, abs_neg, abs_of_nonneg (div_nonneg hld_nn (by positivity))]
    rw [hcd]
    have hden_ge : (p₁ : ℝ) ≤ (p₁ : ℝ) * Real.log (k : ℝ) *
        Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ)) := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right hp₁_pos.le
        (one_le_mul_of_one_le_of_one_le hlogk_ge1 hlogm1)
    calc (Real.log (k : ℝ) - Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ))) /
            ((p₁ : ℝ) * Real.log (k : ℝ) * Real.log (((p₁ * k - r : ℕ) : ℝ) / (p₁ : ℝ)))
        ≤ (2 / (k : ℝ)) / (p₁ : ℝ) := div_le_div₀ (by positivity) hld_le hp₁_pos hden_ge
      _ = 2 / ((p₁ : ℝ) * (k : ℝ)) := by field_simp
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma partB_bound {Y c d q p₁ : ℕ} {β A : ℝ}
    (hY_pos : 0 < (Y : ℝ)) (_hlogY : 40 ≤ Real.log (Y : ℝ))
    (hcd : c ≤ d) (hd : d ≤ Y) (hq1 : 1 ≤ q)
    (hβ_bd : |β| ≤ (Real.log (Y : ℝ)) ^ A / (Y : ℝ))
    (hp₁_prime : p₁.Prime) (hp₁_gt_L : ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ < p₁)
    (hp₁_sq_lt_d : p₁ ^ 2 < d)
    (hL_ge4 : (4 : ℝ) ≤ (⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ))
    (hLU : max p₁ (c / p₁) < d / p₁) :
    ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
        ((∑ k ∈ Ioc (max p₁ (c / p₁)) (d / p₁),
            ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ))) -
          ∑ m ∈ Ioc (max (p₁ ^ 2) c) d,
            (((1 : ℝ) / ((p₁ : ℝ) * Real.log ((m : ℝ) / (p₁ : ℝ)))) : ℂ) * eAdd (β * (m : ℝ)))‖ ≤
    4 + 2 * Real.pi * (Real.log (Y : ℝ)) ^ A + 2 * (1 + Real.log (Y : ℝ)) := by
  have hp₁_pos : (0 : ℝ) < p₁ := by exact_mod_cast hp₁_prime.pos
  have hmu : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_natCast]
    have hphi : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
    exact div_le_one_of_le₀ ((norm_moebius_le_one q).trans hphi) (by linarith)
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_right hmu (norm_nonneg _)).trans ?_
  rw [one_mul]
  let L₁ := max p₁ (c / p₁)
  let U₁ := d / p₁
  let g : ℕ → ℂ := fun m =>
    (((1 : ℝ) / ((p₁ : ℝ) * Real.log ((m : ℝ) / (p₁ : ℝ)))) : ℂ) * eAdd (β * (m : ℝ))
  have hblock_eq : ∑ k ∈ Ioc L₁ U₁, ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ)) =
      ∑ k ∈ Ioc L₁ U₁, ∑ r ∈ range p₁,
        (((1 : ℝ) / ((p₁ : ℝ) * Real.log (k : ℝ))) : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ)) := by
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; field_simp [show (p₁ : ℂ) ≠ 0 by exact_mod_cast hp₁_prime.ne_zero]
  have hprod_sum : ∑ m ∈ Ioc (p₁ * L₁) (p₁ * U₁), g m =
      ∑ k ∈ Ioc L₁ U₁, ∑ r ∈ range p₁, g (p₁ * k - r) := by
    have hbij : (Ioc L₁ U₁ ×ˢ range p₁).image (fun p => p₁ * p.1 - p.2) =
        Ioc (p₁ * L₁) (p₁ * U₁) := by
      ext m; simp only [mem_image, mem_product, mem_Ioc, mem_range]
      constructor
      · rintro ⟨⟨k, r⟩, ⟨⟨hk1, hk2⟩, hr⟩, rfl⟩
        have hstep : p₁ * L₁ + p₁ ≤ p₁ * k := by
          simpa [mul_add] using Nat.mul_le_mul_left p₁ hk1
        dsimp only
        exact ⟨by omega, (Nat.sub_le _ _).trans (Nat.mul_le_mul_left p₁ hk2)⟩
      · intro ⟨hm1, hm2⟩
        let k := (m - 1) / p₁ + 1
        let r := p₁ * k - m
        have hdiv := Nat.div_mul_le_self (m - 1) p₁
        have hlt := Nat.lt_div_mul_add hp₁_prime.pos (a := m - 1)
        have hkm : p₁ * k = (m - 1) / p₁ * p₁ + p₁ := by dsimp only [k]; ring
        refine ⟨⟨k, r⟩, ⟨⟨?_, ?_⟩, ?_⟩, by dsimp only [r]; omega⟩
        · have : L₁ ≤ (m - 1) / p₁ := (Nat.le_div_iff_mul_le hp₁_prime.pos).mpr (by rw [mul_comm]; omega)
          omega
        · have : (m - 1) / p₁ < U₁ := (Nat.div_lt_iff_lt_mul hp₁_prime.pos).mpr (by rw [mul_comm]; omega)
          omega
        · omega
    rw [← hbij, Finset.sum_image]
    · exact Finset.sum_product (Ioc L₁ U₁) (range p₁) (fun p => g (p₁ * p.1 - p.2))
    · intro x hx y hy hxy
      simp only [mem_coe, mem_product, mem_Ioc, mem_range] at hx hy
      dsimp only at hxy
      have hk_eq : x.1 = y.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have hstep : p₁ * x.1 + p₁ ≤ p₁ * y.1 := by
            simpa [mul_add] using Nat.mul_le_mul_left p₁ h
          omega
        · have hstep : p₁ * y.1 + p₁ ≤ p₁ * x.1 := by
            simpa [mul_add] using Nat.mul_le_mul_left p₁ h
          omega
      ext
      · exact hk_eq
      · have hle1 : x.2 ≤ p₁ * x.1 := Nat.le_of_lt (lt_of_lt_of_le hx.2
          (Nat.le_mul_of_pos_right p₁ (by omega : 0 < x.1)))
        have hle2 : y.2 ≤ p₁ * y.1 := Nat.le_of_lt (lt_of_lt_of_le hy.2
          (Nat.le_mul_of_pos_right p₁ (by omega : 0 < y.1)))
        have hmul_eq : p₁ * x.1 = p₁ * y.1 := by rw [hk_eq]
        omega
  have hdiff_block : ‖(∑ k ∈ Ioc L₁ U₁, ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ))) -
      ∑ m ∈ Ioc (p₁ * L₁) (p₁ * U₁), g m‖ ≤
      2 * Real.pi * (Real.log (Y : ℝ)) ^ A + 2 * (1 + Real.log (Y : ℝ)) := by
    rw [hblock_eq, hprod_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hper_k : ∀ k ∈ Ioc L₁ U₁,
        ‖(∑ r ∈ range p₁, (((1 : ℝ) / ((p₁ : ℝ) * Real.log (k : ℝ))) : ℂ) *
              eAdd (β * (p₁ : ℝ) * (k : ℝ))) - ∑ r ∈ range p₁, g (p₁ * k - r)‖ ≤
        2 * Real.pi * |β| * (p₁ : ℝ) + 2 / (k : ℝ) := by
      intro k hk; simp only [mem_Ioc] at hk
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hper_r : ∀ r ∈ range p₁,
          ‖(((1 : ℝ) / ((p₁ : ℝ) * Real.log (k : ℝ))) : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ)) -
            g (p₁ * k - r)‖ ≤ 2 * Real.pi * |β| + 2 / ((p₁ : ℝ) * (k : ℝ)) := by
        intro r hr; simp only [mem_range] at hr
        have hk4 : (4 : ℝ) ≤ (k : ℝ) :=
          hL_ge4.trans (by exact_mod_cast (hp₁_gt_L.le.trans ((le_max_left p₁ (c / p₁)).trans hk.1.le)))
        exact partB_cell_le hp₁_pos hk4 hr
      refine (Finset.sum_le_sum hper_r).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact le_of_eq (by field_simp [hp₁_pos.ne'])
    refine (Finset.sum_le_sum hper_k).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
    have h1 : ((U₁ - L₁ : ℕ) : ℝ) * (2 * Real.pi * |β| * (p₁ : ℝ)) ≤
        2 * Real.pi * (Real.log (Y : ℝ)) ^ A := by
      have hlen : ((U₁ - L₁ : ℕ) : ℝ) * (p₁ : ℝ) ≤ (Y : ℝ) := by
        exact_mod_cast ((Nat.mul_le_mul_right p₁ (Nat.sub_le U₁ L₁)).trans
          ((Nat.div_mul_le_self d p₁).trans hd))
      have hβY : |β| * (Y : ℝ) ≤ (Real.log (Y : ℝ)) ^ A := (le_div_iff₀ hY_pos).mp hβ_bd
      calc _ = 2 * Real.pi * (|β| * (((U₁ - L₁ : ℕ) : ℝ) * (p₁ : ℝ))) := by ring
        _ ≤ 2 * Real.pi * (Real.log (Y : ℝ)) ^ A := by
            gcongr; exact (mul_le_mul_of_nonneg_left hlen (abs_nonneg β)).trans hβY
    have h2 : ∑ k ∈ Ioc L₁ U₁, (2 : ℝ) / (k : ℝ) ≤ 2 * (1 + Real.log (Y : ℝ)) := by
      have hsub : Ioc L₁ U₁ ⊆ Icc 1 U₁ := fun k hk => by simp only [mem_Ioc, mem_Icc] at hk ⊢; omega
      have hrew : ∑ k ∈ Ioc L₁ U₁, (2 : ℝ) / (k : ℝ) = 2 * ∑ k ∈ Ioc L₁ U₁, (k : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
      rw [hrew]
      have hhs := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : ℕ => (k : ℝ)⁻¹) hsub (fun _ _ _ => by positivity)
      have hU₁_pos : 1 ≤ U₁ := Nat.succ_le_of_lt ((Nat.lt_of_lt_of_le hp₁_prime.pos (le_max_left p₁ (c / p₁))).trans hLU)
      have hhl := sum_inv_le_one_add_log (x := (U₁ : ℝ)) (by exact_mod_cast hU₁_pos)
      rw [Nat.floor_natCast] at hhl
      have hlogU : Real.log (U₁ : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by exact_mod_cast hU₁_pos) (by exact_mod_cast ((Nat.div_le_self d p₁).trans hd))
      linarith
    linarith
  have hdiff_bdy : ‖(∑ m ∈ Ioc (p₁ * L₁) (p₁ * U₁), g m) -
      ∑ m ∈ Ioc (max (p₁ ^ 2) c) d, g m‖ ≤ 4 := by
    have hle1 : p₁ * L₁ ≤ max (p₁ ^ 2) c := by
      rcases le_total p₁ (c / p₁) with h | h
      · rw [show L₁ = c / p₁ from max_eq_right h]
        exact (Nat.mul_div_le c p₁).trans (le_max_right _ _)
      · rw [show L₁ = p₁ from max_eq_left h, ← sq]; exact le_max_left _ _
    have hle2 : p₁ * U₁ ≤ d := by have := Nat.div_mul_le_self d p₁; rwa [mul_comm] at this
    have hlo_gap : max (p₁ ^ 2) c ≤ p₁ * L₁ + p₁ := by
      have hc_lt : c < (c / p₁) * p₁ + p₁ := Nat.lt_div_mul_add hp₁_prime.pos
      have h1 : p₁ ^ 2 ≤ p₁ * L₁ := by
        simpa [sq] using Nat.mul_le_mul_left p₁ (le_max_left p₁ (c / p₁))
      have h2 : c / p₁ * p₁ ≤ p₁ * L₁ := by
        rw [mul_comm]; exact Nat.mul_le_mul_left p₁ (le_max_right p₁ (c / p₁))
      omega
    have hhi_gap : d ≤ p₁ * U₁ + p₁ := by
      have := Nat.lt_div_mul_add hp₁_prime.pos (a := d); dsimp only [U₁]; nlinarith
    have hnorm_g : ∀ m : ℕ, p₁ * L₁ < m → ‖g m‖ ≤ 1 / (p₁ : ℝ) := by
      intro m hm
      dsimp only [g]
      rw [norm_mul, norm_eAdd, mul_one, norm_div, Complex.ofReal_one, norm_one, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      have hmp : (p₁ : ℝ) < (m : ℝ) / (p₁ : ℝ) := by
        rw [lt_div_iff₀ hp₁_pos]
        have hsq_le : p₁ * p₁ ≤ p₁ * L₁ := Nat.mul_le_mul_left p₁ (le_max_left p₁ (c / p₁))
        exact_mod_cast (hsq_le.trans_lt hm)
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hl1 : 1 ≤ Real.log ((m : ℝ) / (p₁ : ℝ)) :=
        (Real.le_log_iff_exp_le (div_pos hm_pos hp₁_pos)).mpr
          ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ)).trans
            ((by exact_mod_cast hp₁_gt_L.le : (⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊ : ℝ) ≤ p₁).trans hmp.le))
      rw [abs_of_pos hp₁_pos, abs_of_pos (by linarith)]
      exact one_div_le_one_div_of_le hp₁_pos (le_mul_of_one_le_right hp₁_pos.le hl1)
    have hIoc_split : ∀ {x y z : ℕ}, x ≤ y → y ≤ z →
        (∑ m ∈ Ioc x y, g m) + (∑ m ∈ Ioc y z, g m) = ∑ m ∈ Ioc x z, g m := by
      intro x y z hxy hyz
      have hdisj : Disjoint (Ioc x y) (Ioc y z) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [mem_Ioc] at h1 h2; omega
      have hunion : Ioc x y ∪ Ioc y z = Ioc x z := by
        ext m; simp only [mem_union, mem_Ioc]; omega
      rw [← Finset.sum_union hdisj, hunion]
    have hsub_eq : (∑ m ∈ Ioc (p₁ * L₁) (p₁ * U₁), g m) -
        ∑ m ∈ Ioc (max (p₁ ^ 2) c) d, g m =
        (∑ m ∈ Ioc (p₁ * L₁) (max (p₁ ^ 2) c), g m) - (∑ m ∈ Ioc (p₁ * U₁) d, g m) := by
      have h1 := hIoc_split hle1 (max_le hp₁_sq_lt_d.le hcd)
      have h2 := hIoc_split (Nat.mul_le_mul_left p₁ hLU.le) hle2
      change (∑ m ∈ Ioc (p₁ * L₁) (p₁ * U₁), g m) + (∑ m ∈ Ioc (p₁ * U₁) d, g m) =
        ∑ m ∈ Ioc (p₁ * L₁) d, g m at h2
      rw [← h1] at h2
      linear_combination h2
    rw [hsub_eq]
    have hb1 : ‖∑ m ∈ Ioc (p₁ * L₁) (max (p₁ ^ 2) c), g m‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _m ∈ Ioc (p₁ * L₁) (max (p₁ ^ 2) c), (1 : ℝ) / (p₁ : ℝ) :=
            Finset.sum_le_sum fun m hm => hnorm_g m (mem_Ioc.mp hm).1
        _ = ((Ioc (p₁ * L₁) (max (p₁ ^ 2) c)).card : ℝ) / (p₁ : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ (p₁ : ℝ) / (p₁ : ℝ) := div_le_div_of_nonneg_right
            (by exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Ioc (p₁ * L₁) (max (p₁ ^ 2) c)).card ≤ p₁)) hp₁_pos.le
        _ = 1 := div_self hp₁_pos.ne'
    have hb2 : ‖∑ m ∈ Ioc (p₁ * U₁) d, g m‖ ≤ 1 := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _m ∈ Ioc (p₁ * U₁) d, (1 : ℝ) / (p₁ : ℝ) :=
            Finset.sum_le_sum fun m hm => hnorm_g m
              ((Nat.mul_le_mul_left p₁ hLU.le).trans_lt (mem_Ioc.mp hm).1)
        _ = ((Ioc (p₁ * U₁) d).card : ℝ) / (p₁ : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ (p₁ : ℝ) / (p₁ : ℝ) := div_le_div_of_nonneg_right
            (by exact_mod_cast (by rw [Nat.card_Ioc]; omega : (Ioc (p₁ * U₁) d).card ≤ p₁)) hp₁_pos.le
        _ = 1 := div_self hp₁_pos.ne'
    exact (norm_sub_le _ _).trans (by linarith)
  rw [show (∑ k ∈ Ioc L₁ U₁, ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ))) -
      ∑ m ∈ Ioc (max (p₁ ^ 2) c) d, g m =
    ((∑ k ∈ Ioc L₁ U₁, ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ))) -
      ∑ m ∈ Ioc (p₁ * L₁) (p₁ * U₁), g m) +
    ((∑ m ∈ Ioc (p₁ * L₁) (p₁ * U₁), g m) - ∑ m ∈ Ioc (max (p₁ ^ 2) c) d, g m) by ring]
  exact (norm_add_le _ _).trans (by linarith)

theorem fExp_major_approx (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ c d : ℕ, Y / 4 ≤ c → c ≤ d → d ≤ Y →
    ∀ (q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q → (q : ℝ) ≤ (Real.log Y) ^ A →
      Int.gcd a q = 1 → |β| ≤ (Real.log Y) ^ A / (Y : ℝ) →
      ‖fExp Y c d ((a : ℝ) / q + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * vF Y c d β‖ ≤
        C * (Y : ℝ) / (Real.log Y) ^ B := by
  let A' : ℝ := 2 * A
  obtain ⟨Csw, hCsw, γ, hγ, hsw⟩ := siegelWalfisz_piAP_sub_logIntegral siegelWalfisz A' (by positivity)
  let Kexp : ℝ := 2 * A + B + 2
  obtain ⟨K1, hK1, hK1bd⟩ := exp_neg_sqrt_mul_pow_le (γ / 2) Kexp (by positivity) (by positivity)
  obtain ⟨K2, hK2, hK2bd⟩ := log_pow_le_rpow (1 / 2 : ℝ) (A + B + 1) (by norm_num) (by positivity)
  obtain ⟨K3, hK3, hK3bd⟩ := log_pow_le_rpow (1 / 6 : ℝ) A (by norm_num) hA
  let wtMax : ℝ := 1 + 1 / kappa
  have hwtMax_pos : 0 < wtMax := by have := kappa_pos; positivity
  let C_tot : ℝ := wtMax * (4 * (Csw + 1) * (1 + 2 * Real.pi) * K1 + (4 + 2 * Real.pi) * K2)
  let Y₀ : ℕ := max 1025 (max (⌈Real.exp 40⌉₊ + 10)
    (max (⌈Real.exp (γ ^ 2)⌉₊ + 10) (⌈(2 * K3) ^ (6 : ℕ)⌉₊ + 10)))
  refine ⟨C_tot, by positivity, Y₀, le_max_left _ _, ?_⟩
  intro Y hY c d _hc hcd hd q a β hq1 hq_bd hgcd hβ_bd
  have hY40 : Real.exp 40 ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      have := (le_max_left _ _).trans ((le_max_right _ _).trans hY); omega))
  have hY_gam : Real.exp (γ ^ 2) ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      have := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY))
      omega))
  have hY_K3 : (2 * K3) ^ (6 : ℕ) ≤ (Y : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by
      have := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY))
      omega))
  have hY_pos : (0 : ℝ) < Y := (Real.exp_pos 40).trans_le hY40
  have hlogY : 40 ≤ Real.log (Y : ℝ) := (Real.le_log_iff_exp_le hY_pos).mpr hY40
  have hlogY_gam : γ ≤ Real.sqrt (Real.log (Y : ℝ)) :=
    (Real.le_sqrt hγ.le (by linarith)).mpr ((Real.le_log_iff_exp_le hY_pos).mpr hY_gam)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := by linarith
  have hlogY_ge1 : 1 ≤ Real.log (Y : ℝ) := by linarith
  let L : ℕ := ⌊(Y : ℝ) ^ (1 / 3 : ℝ)⌋₊
  let P₁ := (Ioc L d).filter (fun p => p.Prime ∧ p ^ 2 < d)
  let wt : ℕ → ℝ := fun p₁ => 1 - (if p₁ ^ 5 ≤ Y ^ 2 then 1 / kappa else 0)
  have hwt_abs : ∀ p₁ : ℕ, |wt p₁| ≤ wtMax := by
    intro p₁; dsimp only [wt, wtMax]; split_ifs
    · have hk : 0 < 1 / kappa := by have := kappa_pos; positivity
      rw [abs_le]; constructor <;> linarith
    · norm_num; have := kappa_pos; positivity
  have hL_lo : (Y : ℝ) ^ (1 / 3 : ℝ) / 2 ≤ (L : ℝ) := by
    have hr : Real.exp 13 ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
      calc Real.exp 13 ≤ (Real.exp 40) ^ (1 / 3 : ℝ) := by
            rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by norm_num)
        _ ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 40).le hY40 (by norm_num)
    linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ (1 / 3 : ℝ)), Real.add_one_le_exp (13 : ℝ)]
  have hL_ge4 : (4 : ℝ) ≤ (L : ℝ) := by
    have hr : Real.exp 13 ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := by
      calc Real.exp 13 ≤ (Real.exp 40) ^ (1 / 3 : ℝ) := by
            rw [← Real.exp_mul]; exact Real.exp_le_exp.mpr (by norm_num)
        _ ≤ (Y : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 40).le hY40 (by norm_num)
    linarith [Nat.lt_floor_add_one ((Y : ℝ) ^ (1 / 3 : ℝ)), Real.add_one_le_exp (13 : ℝ)]
  have hL2 : 2 ≤ L := by exact_mod_cast (by linarith : (2 : ℝ) ≤ L)
  have hq_le_L : q ≤ L := by
    have h1 := hK3bd (Y : ℝ) (by linarith [Real.add_one_le_exp (40 : ℝ)])
    have h2 : 2 * K3 ≤ (Y : ℝ) ^ (1 / 6 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hY_K3 (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (2 * K3) 6, ← Real.rpow_mul (by positivity)] at this
      norm_num at this; exact this
    have h3 : (Y : ℝ) ^ (1 / 6 : ℝ) * (Y : ℝ) ^ (1 / 6 : ℝ) = (Y : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hY_pos]; norm_num
    have h4 : (q : ℝ) ≤ (Y : ℝ) ^ (1 / 3 : ℝ) / 2 := by
      calc (q : ℝ) ≤ (Real.log (Y : ℝ)) ^ A := hq_bd
        _ ≤ K3 * (Y : ℝ) ^ (1 / 6 : ℝ) := h1
        _ ≤ ((Y : ℝ) ^ (1 / 6 : ℝ) / 2) * (Y : ℝ) ^ (1 / 6 : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (Y : ℝ) ^ (1 / 3 : ℝ) / 2 := by linarith
    exact_mod_cast (h4.trans hL_lo)
  have hlog_q_le : ∀ t : ℝ, (L : ℝ) ≤ t → (q : ℝ) ≤ (Real.log t) ^ A' := by
    intro t htL
    have ht_log : Real.log (Y : ℝ) / 4 ≤ Real.log t := by
      have := Real.log_le_log (by positivity) (hL_lo.trans htL)
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hY_pos] at this
      linarith [Real.log_two_lt_d9]
    have h1 : (Real.log (Y : ℝ)) ^ A ≤ (Real.log (Y : ℝ) / 4) ^ A' := by
      calc (Real.log (Y : ℝ)) ^ A ≤ ((Real.log (Y : ℝ) / 4) ^ 2) ^ A :=
            Real.rpow_le_rpow hlogY_pos.le (by nlinarith) hA
        _ = (Real.log (Y : ℝ) / 4) ^ A' := by
            rw [← Real.rpow_natCast (Real.log (Y : ℝ) / 4) 2, ← Real.rpow_mul (by linarith)]
            dsimp only [A']; norm_num
    exact (hq_bd.trans h1).trans (Real.rpow_le_rpow (by linarith) ht_log (by dsimp only [A']; positivity))
  let actualP1 : ℕ → ℂ := fun p₁ =>
    ∑ p₂ ∈ (Ioc (max p₁ (c / p₁)) (d / p₁)).filter Nat.Prime,
      eAdd (((a : ℝ) / (q : ℝ) + β) * (p₁ : ℝ) * (p₂ : ℝ))
  let mainP1 : ℕ → ℂ := fun p₁ =>
    ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
      ∑ m ∈ Ioc (max (p₁ ^ 2) c) d,
        (((1 : ℝ) / ((p₁ : ℝ) * Real.log ((m : ℝ) / (p₁ : ℝ)))) : ℂ) * eAdd (β * (m : ℝ))
  rw [fExp_eq_double_sum Y c d, vF_eq_double_sum Y c d q β, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm_bd : ∀ p₁ ∈ P₁, ‖(wt p₁ : ℂ) * actualP1 p₁ - (wt p₁ : ℂ) * mainP1 p₁‖ ≤
      wtMax * (4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ (2 * A) *
          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)) +
        (4 + 2 * Real.pi * (Real.log (Y : ℝ)) ^ A + 2 * (1 + Real.log (Y : ℝ)))) := by
    intro p₁ hp₁
    simp only [P₁, mem_filter, mem_Ioc] at hp₁
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    apply mul_le_mul (hwt_abs p₁) _ (norm_nonneg _) hwtMax_pos.le
    by_cases hLU : d / p₁ ≤ max p₁ (c / p₁)
    · have hact0 : actualP1 p₁ = 0 := by
        dsimp only [actualP1]; rw [Finset.Ioc_eq_empty (by omega)]; simp
      have hmu : ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast]
        have hphi : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq1
        exact div_le_one_of_le₀ ((norm_moebius_le_one q).trans hphi) (by linarith)
      have hp₁_pos : (0 : ℝ) < p₁ := by exact_mod_cast hp₁.2.1.pos
      have hcard : (Ioc (max (p₁ ^ 2) c) d).card ≤ p₁ := by
        rw [Nat.card_Ioc]
        have h1 : d < (d / p₁) * p₁ + p₁ := Nat.lt_div_mul_add hp₁.2.1.pos
        have h2 : p₁ * max p₁ (c / p₁) ≤ max (p₁ ^ 2) c := by
          rcases le_total p₁ (c / p₁) with h | h
          · rw [max_eq_right h]; exact (Nat.mul_div_le c p₁).trans (le_max_right _ _)
          · rw [max_eq_left h, ← sq]; exact le_max_left _ _
        have h3 : (d / p₁) * p₁ ≤ p₁ * max p₁ (c / p₁) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left p₁ hLU
        omega
      have hmain_bd : ‖mainP1 p₁‖ ≤ 1 := by
        dsimp only [mainP1]; rw [norm_mul]
        refine (mul_le_mul_of_nonneg_right hmu (norm_nonneg _)).trans ?_
        rw [one_mul]; refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ m ∈ Ioc (max (p₁ ^ 2) c) d,
            ‖(((1 : ℝ) / ((p₁ : ℝ) * Real.log ((m : ℝ) / (p₁ : ℝ)))) : ℂ) * eAdd (β * (m : ℝ))‖ ≤
              1 / (p₁ : ℝ) := by
          intro m hm; simp only [mem_Ioc] at hm
          rw [norm_mul, norm_eAdd, mul_one, norm_div, Complex.ofReal_one, norm_one, norm_mul,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
          have hmp : (p₁ : ℝ) < (m : ℝ) / (p₁ : ℝ) := by
            rw [lt_div_iff₀ hp₁_pos]
            exact_mod_cast (by nlinarith [le_max_left (p₁ ^ 2) c, hm.1] : p₁ * p₁ < m)
          have hmp_pos : 0 < (m : ℝ) / (p₁ : ℝ) :=
            div_pos (Nat.cast_pos.mpr (by have := Nat.le_of_lt hm.1; omega)) hp₁_pos
          have hl1 : 1 ≤ Real.log ((m : ℝ) / (p₁ : ℝ)) :=
            (Real.le_log_iff_exp_le hmp_pos).mpr
              ((by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ (L : ℝ)).trans
                ((by exact_mod_cast hp₁.1.1.le : (L : ℝ) ≤ p₁).trans hmp.le))
          rw [abs_of_pos hp₁_pos, abs_of_pos (by linarith)]
          exact one_div_le_one_div_of_le hp₁_pos (le_mul_of_one_le_right hp₁_pos.le hl1)
        calc _ ≤ ∑ _m ∈ Ioc (max (p₁ ^ 2) c) d, (1 : ℝ) / (p₁ : ℝ) := Finset.sum_le_sum hterm
          _ = ((Ioc (max (p₁ ^ 2) c) d).card : ℝ) / (p₁ : ℝ) := by simp [div_eq_mul_inv]
          _ ≤ (p₁ : ℝ) / (p₁ : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hcard) hp₁_pos.le
          _ = 1 := div_self hp₁_pos.ne'
      rw [hact0, zero_sub, norm_neg]
      have hpos : 0 ≤ 4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ (2 * A) *
          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)) := by positivity
      have hpos2 : 0 ≤ 2 * Real.pi * (Real.log (Y : ℝ)) ^ A := by positivity
      linarith
    · push Not at hLU
      let midP1 : ℂ := ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) *
        ∑ k ∈ Ioc (max p₁ (c / p₁)) (d / p₁),
          ((Real.log (k : ℝ))⁻¹ : ℂ) * eAdd (β * (p₁ : ℝ) * (k : ℝ))
      have hA_bd := partA_bound hA hCsw hγ hsw hY_pos hlogY hlogY_gam hd hq1 hq_bd hgcd hβ_bd
        hp₁.2.1 hp₁.1.1 hp₁.2.2 (hq_le_L.trans_lt hp₁.1.1) hL_lo hL2 hLU hlog_q_le
      have hB_bd := partB_bound hY_pos hlogY hcd hd hq1 hβ_bd hp₁.2.1 hp₁.1.1 hp₁.2.2 hL_ge4 hLU
      rw [show actualP1 p₁ - mainP1 p₁ = (actualP1 p₁ - midP1) + (midP1 - mainP1 p₁) by ring]
      exact (norm_add_le _ _).trans (add_le_add hA_bd (by
        simpa only [midP1, mainP1, ← mul_sub] using hB_bd))
  calc ∑ p₁ ∈ P₁, ‖(wt p₁ : ℂ) * actualP1 p₁ - (wt p₁ : ℂ) * mainP1 p₁‖
      ≤ ∑ p₁ ∈ P₁, wtMax * (4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ (2 * A) *
          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * ((Y : ℝ) / (p₁ : ℝ)) +
        (4 + 2 * Real.pi * (Real.log (Y : ℝ)) ^ A + 2 * (1 + Real.log (Y : ℝ)))) :=
        Finset.sum_le_sum hterm_bd
    _ = wtMax * (4 * (Csw + 1) * (1 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ (2 * A) *
          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * (Y : ℝ) *
            (∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹) +
          (P₁.card : ℝ) * (4 + 2 * Real.pi * (Real.log (Y : ℝ)) ^ A + 2 * (1 + Real.log (Y : ℝ)))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum]
        have hsum_y : ∑ p₁ ∈ P₁, (Y : ℝ) / (p₁ : ℝ) = (Y : ℝ) * ∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p₁ _; ring
        rw [hsum_y]; ring
    _ ≤ C_tot * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
        have hP₁_sub : P₁ ⊆ Icc 1 Y := fun p hp => by
          simp only [P₁, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
          exact ⟨hp.2.1.one_lt.le, hp.1.2.trans hd⟩
        have hharm : ∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹ ≤ (Real.log (Y : ℝ)) ^ (2 : ℝ) := by
          have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (p : ℝ)⁻¹)
            hP₁_sub (fun _ _ _ => by positivity)
          have h2 := sum_inv_le_one_add_log (x := (Y : ℝ)) (by linarith [Real.add_one_le_exp (40 : ℝ)])
          rw [Nat.floor_natCast] at h2; rw [Real.rpow_two]; nlinarith
        have hcardP : (P₁.card : ℝ) ≤ Real.sqrt (Y : ℝ) := by
          have hsub : P₁ ⊆ Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊ := fun p hp => by
            simp only [P₁, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
            exact ⟨hp.2.1.one_lt.le, Nat.le_floor ((Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le).mpr
              (by exact_mod_cast (hp.2.2.le.trans hd)))⟩
          exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega))).trans
            (Nat.floor_le (Real.sqrt_nonneg _))
        have hT1 : (Real.log (Y : ℝ)) ^ (2 * A) *
            Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * (∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹) ≤
            K1 / (Real.log (Y : ℝ)) ^ B := by
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (Y : ℝ)) ^ (2 * A) * (Real.log (Y : ℝ)) ^ (2 : ℝ) *
              (Real.log (Y : ℝ)) ^ B = (Real.log (Y : ℝ)) ^ Kexp := by
            rw [← Real.rpow_add hlogY_pos, ← Real.rpow_add hlogY_pos]; dsimp only [Kexp]; congr 1; ring
          calc _ ≤ (Real.log (Y : ℝ)) ^ (2 * A) * Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) *
                  (Real.log (Y : ℝ)) ^ (2 : ℝ) * (Real.log (Y : ℝ)) ^ B :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hharm (by positivity)) (by positivity)
            _ = Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) * (Real.log (Y : ℝ)) ^ Kexp := by
                rw [← hpow]; ring
            _ ≤ K1 := hK1bd (Y : ℝ) (by linarith [Real.add_one_le_exp (40 : ℝ)])
        have hT2 : (P₁.card : ℝ) * (4 + 2 * Real.pi * (Real.log (Y : ℝ)) ^ A + 2 * (1 + Real.log (Y : ℝ))) ≤
            (4 + 2 * Real.pi) * K2 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B := by
          have hlin : 4 + 2 * Real.pi * (Real.log (Y : ℝ)) ^ A + 2 * (1 + Real.log (Y : ℝ)) ≤
              (4 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ (A + 1) := by
            have h1 := Real.rpow_le_rpow_of_exponent_le hlogY_ge1 (show A ≤ A + 1 by linarith)
            have h2 : Real.log (Y : ℝ) ≤ (Real.log (Y : ℝ)) ^ (A + 1) := by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlogY_ge1 (show (1 : ℝ) ≤ A + 1 by linarith)
            have h3 := Real.one_le_rpow hlogY_ge1 (show (0 : ℝ) ≤ A + 1 by linarith)
            have h4 : 6 ≤ 4 * (Real.log (Y : ℝ)) ^ (A + 1) - 2 * Real.log (Y : ℝ) := by
              have : 1 ≤ (Real.log (Y : ℝ)) ^ (A + 1) := h3
              nlinarith [Real.rpow_le_rpow_of_exponent_le hlogY_ge1 (show (1 : ℝ) ≤ A + 1 by linarith)]
            -- Actually 4 + 2*(1+L) = 6 + 2L ≤ 4 L ≤ 4 L^{A+1} since L ≥ 40!
            have _ := h4
            nlinarith [Real.pi_pos]
          rw [le_div_iff₀ (by positivity)]
          have hpow : (Real.log (Y : ℝ)) ^ (A + 1) * (Real.log (Y : ℝ)) ^ B =
              (Real.log (Y : ℝ)) ^ (A + B + 1) := by
            rw [← Real.rpow_add hlogY_pos]; congr 1; ring
          have hsqY : Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ) = (Y : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_add hY_pos]; norm_num
          calc _ ≤ Real.sqrt (Y : ℝ) * ((4 + 2 * Real.pi) * (Real.log (Y : ℝ)) ^ (A + 1)) *
                  (Real.log (Y : ℝ)) ^ B :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul hcardP hlin (by positivity) (Real.sqrt_nonneg _)) (by positivity)
            _ = (4 + 2 * Real.pi) * (Real.sqrt (Y : ℝ) * (Real.log (Y : ℝ)) ^ (A + B + 1)) := by
                rw [← hpow]; ring
            _ ≤ (4 + 2 * Real.pi) * (Real.sqrt (Y : ℝ) * (K2 * (Y : ℝ) ^ (1 / 2 : ℝ))) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left
                    (hK2bd (Y : ℝ) (by linarith [Real.add_one_le_exp (40 : ℝ)]))
                    (Real.sqrt_nonneg _))
                  (by positivity)
            _ = (4 + 2 * Real.pi) * K2 * (Real.sqrt (Y : ℝ) * (Y : ℝ) ^ (1 / 2 : ℝ)) := by ring
            _ = (4 + 2 * Real.pi) * K2 * (Y : ℝ) := by rw [hsqY]
        dsimp only [C_tot]
        calc _ ≤ wtMax * (4 * (Csw + 1) * (1 + 2 * Real.pi) * (Y : ℝ) * (K1 / (Real.log (Y : ℝ)) ^ B) +
                (4 + 2 * Real.pi) * K2 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B) := by
                apply mul_le_mul_of_nonneg_left _ hwtMax_pos.le
                apply add_le_add _ hT2
                calc _ = 4 * (Csw + 1) * (1 + 2 * Real.pi) * (Y : ℝ) *
                        ((Real.log (Y : ℝ)) ^ (2 * A) *
                          Real.exp (-(γ / 2) * Real.sqrt (Real.log (Y : ℝ))) *
                          (∑ p₁ ∈ P₁, (p₁ : ℝ)⁻¹)) := by ring
                  _ ≤ _ := mul_le_mul_of_nonneg_left hT1 (by positivity)
          _ = _ := by ring

theorem fExp_L2_le :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ c d : ℕ, Y / 4 ≤ c → c ≤ d → d ≤ Y →
      (∫ α in (0 : ℝ)..1, ‖fExp Y c d α‖ ^ 2) ≤ C * (Y : ℝ) := by
  obtain ⟨C, hC, Y₀, hY₀, h⟩ := fExp_L2_le_log
  refine ⟨C, hC, Y₀, hY₀, ?_⟩
  intro Y hY c d hc hcd hd
  have h1 := h Y hY c d hc hcd hd 0
  rw [zero_add] at h1
  have hlog : 1 ≤ Real.log (Y : ℝ) :=
    (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < Y by omega))).mpr
      (by have : (1025 : ℝ) ≤ Y := by exact_mod_cast (hY₀.trans hY)
          linarith [Real.exp_one_lt_d9])
  exact h1.trans (div_le_self (by positivity) hlog)

theorem fExp_major_bound (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℕ, 1025 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y →
    ∀ c d : ℕ, Y / 4 ≤ c → c ≤ d → d ≤ Y →
    ∀ (q : ℕ) (a : ℤ) (β : ℝ), 1 ≤ q → (q : ℝ) ≤ (Real.log Y) ^ A →
      Int.gcd a q = 1 → |β| ≤ (Real.log Y) ^ A / (Y : ℝ) →
      ‖fExp Y c d ((a : ℝ) / q + β)‖ ≤
        C * (Y : ℝ) / ((q.totient : ℝ) * (Real.log Y) ^ 2) +
          C * (Y : ℝ) / (Real.log Y) ^ B := by
  obtain ⟨C₁, hC₁, Y₁, hY₁, h1⟩ := norm_vF_le
  obtain ⟨C₂, hC₂, Y₂, hY₂, h2⟩ := fExp_major_approx A B hA hB
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), max Y₁ Y₂, hY₁.trans (le_max_left _ _), ?_⟩
  intro Y hY c d hc hcd hd q a β hq1 hq_bd hgcd hβ_bd
  have hv := h1 Y ((le_max_left _ _).trans hY) c d hc hcd hd β
  have ha := h2 Y ((le_max_right _ _).trans hY) c d hc hcd hd q a β hq1 hq_bd hgcd hβ_bd
  have htri : ‖fExp Y c d ((a : ℝ) / q + β)‖ ≤
      ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * vF Y c d β‖ +
      ‖fExp Y c d ((a : ℝ) / q + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * vF Y c d β‖ := by
    calc ‖fExp Y c d ((a : ℝ) / q + β)‖
        = ‖(((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * vF Y c d β) +
            (fExp Y c d ((a : ℝ) / q + β) -
              ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * vF Y c d β)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
  have hmain : ‖((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * vF Y c d β‖ ≤
      C₁ * (Y : ℝ) / ((q.totient : ℝ) * (Real.log Y) ^ 2) := by
    rw [norm_mul, norm_div, Complex.norm_natCast]
    have hphi : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq1
    calc ‖(ArithmeticFunction.moebius q : ℂ)‖ / (q.totient : ℝ) * ‖vF Y c d β‖
        ≤ (1 / (q.totient : ℝ)) * (C₁ * (Y : ℝ) / (Real.log Y) ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (norm_moebius_le_one q) hphi.le) hv
            (norm_nonneg _) (by positivity)
      _ = C₁ * (Y : ℝ) / ((q.totient : ℝ) * (Real.log Y) ^ 2) := by ring
  refine htri.trans (add_le_add ?_ ?_)
  · exact hmain.trans (by gcongr; exact le_max_left _ _)
  · exact ha.trans (by gcongr; exact le_max_right _ _)

end
end Pf10
