import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Base
import Main
import Conjectures.Goldbach.GrhWindowsMajorPhase

-- The reduced residue progression estimate is supplied by GoldbachMajorPhase
-- (wjxjmj, using the analytic input of dingpengcheng323-droid).
noncomputable section
open Finset
open scoped Classical

namespace QMix

private theorem pair_mod {N r p d e : ℕ} (hr : r ≤ N) (_hp : 0 < p) :
    (p*d ∣ N-r ∧ p*e ∣ N-r) ↔ r % (p * Nat.lcm d e) = N % (p * Nat.lcm d e) := by
  rw [← Nat.lcm_dvd_iff, Nat.lcm_mul_left]
  exact (Nat.modEq_iff_dvd' hr).symm

private theorem expand (N p : ℕ) (s t : ℝ) (hp : 0 < p) :
    (∑ r ∈ range (N+1), ArithmeticFunction.vonMangoldt r * G N p s (N-r) * G N p t (N-r)) =
    ∑ d ∈ SelTr.D (N*p) (rad N s), ∑ e ∈ SelTr.D (N*p) (rad N t),
      (coeff N p s d * coeff N p t e) *
        ∑ r ∈ (range (N+1)).filter (fun r => r % (p * Nat.lcm d e) = N % (p * Nat.lcm d e)),
          ArithmeticFunction.vonMangoldt r := by
  unfold G
  simp only [mul_sum, sum_mul]
  rw [sum_comm (s := range (N+1))]
  rw [sum_comm (s := SelTr.D (N*p) (rad N s)) (t := SelTr.D (N*p) (rad N t))]
  apply sum_congr rfl
  intro e he
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [sum_filter]
  apply sum_congr rfl
  intro r hr
  have h : r ≤ N := by simpa using hr
  simp only [← pair_mod h hp]
  by_cases h1 : p*d ∣ N-r <;> by_cases h2 : p*e ∣ N-r <;>
    simp [h1, h2, mul_comm, mul_left_comm, mul_assoc]

private theorem pair_est (C : ℝ) (hC : 0 < C)
    (hc : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (range (X+1)).filter (fun k => k % q = a % q),
          ArithmeticFunction.vonMangoldt k) - (X:ℝ) / (q.totient:ℝ)| ≤
        C * Real.sqrt X * (Real.log (2 * (q:ℝ) * X))^2)
    (N p d e : ℕ) (s t : ℝ) (g : Good N) (hp : p ∈ P N)
    (hs : adm N p s) (ht : adm N p t)
    (hd : d ∈ SelTr.D (N*p) (rad N s)) (he : e ∈ SelTr.D (N*p) (rad N t))
    (hds : |coeff N p s d| ≤ 2) (het : |coeff N p t e| ≤ 2) :
    |(coeff N p s d * coeff N p t e) *
        (∑ r ∈ (range (N+1)).filter (fun r => r % (p * Nat.lcm d e) = N % (p * Nat.lcm d e)),
          ArithmeticFunction.vonMangoldt r) -
      ((N:ℝ) / p.totient) * (coeff N p s d * coeff N p t e / ((Nat.lcm d e).totient:ℝ))| ≤
    4*C*Real.sqrt N*(3*L N)^2 := by
  obtain ⟨hp3, hpN, hpr, hpnd, hp2⟩ := PP hp
  simp only [SelTr.D, mem_filter, mem_Icc] at hd he
  obtain ⟨⟨hd1, hdR⟩, _, hdc⟩ := hd
  obtain ⟨⟨he1, heR⟩, _, hec⟩ := he
  let l := Nat.lcm d e
  let q := p*l
  have hl : 0 < l := Nat.lcm_pos (by omega) (by omega)
  have hq : 0 < q := Nat.mul_pos hpr.pos hl
  have hdc' := Nat.coprime_mul_iff_right.mp hdc
  have hec' := Nat.coprime_mul_iff_right.mp hec
  have hln : l.Coprime N := (hdc'.1.mul_left hec'.1).of_dvd_left (Nat.lcm_dvd_mul d e)
  have hlp : l.Coprime p := (hdc'.2.mul_left hec'.2).of_dvd_left (Nat.lcm_dvd_mul d e)
  have hpn := hpr.coprime_iff_not_dvd.mpr hpnd
  have hqn : N.Coprime q := (hpn.mul_left hln).symm
  have htot : (q.totient:ℝ) = (p.totient:ℝ) * (l.totient:ℝ) := by
    rw [show q = p*l from rfl, Nat.totient_mul hlp.symm, Nat.cast_mul]
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast g.pos
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hqle : (q:ℝ) ≤ N := by
    have h1 : (q:ℝ) ≤ (p:ℝ) * rad N s * rad N t := by
      have hl' : l ≤ d*e := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (Nat.lcm_dvd_mul d e)
      have h' : l ≤ rad N s * rad N t := hl'.trans (Nat.mul_le_mul hdR heR)
      exact_mod_cast (show q ≤ p * rad N s * rad N t by
        simpa [q, mul_assoc] using Nat.mul_le_mul_left p h')
    have hlog : 1 ≤ L N ^ 24 := one_le_pow₀ g.one
    calc
      _ ≤ Real.sqrt N / L N^24 := h1.trans (rad_pair g hp hs ht)
      _ ≤ Real.sqrt N := div_le_self (Real.sqrt_nonneg _) hlog
      _ ≤ N := by
        have hs1 := Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
        nlinarith [Real.sqrt_nonneg (N:ℝ)]
  have hlog0 : 0 ≤ Real.log (2*(q:ℝ)*N) := Real.log_nonneg (by nlinarith)
  have hlog : Real.log (2*(q:ℝ)*N) ≤ 3*L N := by
    have hn2 : (2:ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    calc
      _ ≤ Real.log ((N:ℝ)^3) := Real.log_le_log (by positivity) (by
        calc
          2*(q:ℝ)*N ≤ (N:ℝ)*N*N := by gcongr
          _ = (N:ℝ)^3 := by ring)
      _ = _ := by rw [Real.log_pow]; norm_num [L]
  have hb := hc q N N hq hqn (by omega)
  have hm : |(∑ r ∈ (range (N+1)).filter (fun r => r % q = N % q),
        ArithmeticFunction.vonMangoldt r) - (N:ℝ) / (q.totient:ℝ)| ≤
        C * Real.sqrt N * (3*L N)^2 := hb.trans (by gcongr)
  change |(coeff N p s d * coeff N p t e) * _ -
      ((N:ℝ) / p.totient) * (coeff N p s d * coeff N p t e / (l.totient:ℝ))| ≤ _
  rw [show ((N:ℝ) / p.totient) * (coeff N p s d * coeff N p t e / (l.totient:ℝ)) =
      (coeff N p s d * coeff N p t e) * ((N:ℝ) / (q.totient:ℝ)) by rw [htot]; ring]
  rw [← mul_sub, abs_mul, abs_mul]
  calc
    _ ≤ 2*2*(C * Real.sqrt N * (3*L N)^2) := by gcongr
    _ = _ := by ring

theorem prog : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (N p : ℕ) (s t : ℝ), Good N → p ∈ P N → adm N p s → adm N p t →
    (∀ d ∈ SelTr.D (N*p) (rad N s), |coeff N p s d| ≤ 2) →
    (∀ d ∈ SelTr.D (N*p) (rad N t), |coeff N p t d| ≤ 2) →
    |(∑ r ∈ range (N+1), ArithmeticFunction.vonMangoldt r * G N p s (N-r) * G N p t (N-r)) -
      ((N:ℝ) / (p.totient:ℝ)) *
      (∑ d ∈ SelTr.D (N*p) (rad N s), ∑ e ∈ SelTr.D (N*p) (rad N t),
        coeff N p s d * coeff N p t e / ((Nat.lcm d e).totient:ℝ))| ≤
      B * N / (p * L N^10) := by
  obtain ⟨C,hC,hc⟩ := GoldbachMajorPhase.progression_bound LFunction_eq_zero_re
  refine ⟨max 1 (36*C), le_max_left _ _, ?_⟩
  intro N p s t g hp hs ht hds het
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (PP hp).2.2.1.pos
  rw [expand N p s t (PP hp).2.2.1.pos]
  simp only [mul_sum, ← sum_sub_distrib]
  have hD (u : ℝ) : (SelTr.D (N*p) (rad N u)).card ≤ rad N u := by
    have hh := card_le_card (filter_subset (fun d => Squarefree d ∧ d.Coprime (N*p)) (Icc 1 (rad N u)))
    simpa [SelTr.D, Nat.card_Icc] using hh
  calc
    _ ≤ ∑ d ∈ SelTr.D (N*p) (rad N s), ∑ e ∈ SelTr.D (N*p) (rad N t),
          4*C*Real.sqrt N*(3*L N)^2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro d hd
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro e he
      simpa only [mul_sum] using pair_est C hC hc N p d e s t g hp hs ht hd he (hds d hd) (het e he)
    _ ≤ (rad N s:ℝ) * rad N t * (4*C*Real.sqrt N*(3*L N)^2) := by
      simp only [sum_const, nsmul_eq_mul]
      have h1 : ((SelTr.D (N*p) (rad N s)).card:ℝ) ≤ rad N s := by exact_mod_cast hD s
      have h2 : ((SelTr.D (N*p) (rad N t)).card:ℝ) ≤ rad N t := by exact_mod_cast hD t
      rw [← mul_assoc]
      gcongr
    _ ≤ (Real.sqrt N / L N^24 / p) * (4*C*Real.sqrt N*(3*L N)^2) := by
      gcongr
      apply (le_div_iff₀ hp0).mpr
      simpa [mul_comm, mul_left_comm, mul_assoc] using rad_pair g hp hs ht
    _ = 36*C*N/(p*L N^22) := by
      have hsq := Real.sq_sqrt (show (0:ℝ) ≤ N by positivity)
      field_simp [g.logpos.ne', hp0.ne']
      rw [hsq]
      ring
    _ ≤ _ := by
      gcongr
      · exact mul_pos hp0 (pow_pos g.logpos _)
      · exact le_max_right _ _
      · exact g.one
      · norm_num

end QMix
