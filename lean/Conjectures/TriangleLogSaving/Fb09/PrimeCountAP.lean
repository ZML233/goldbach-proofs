import Conjectures.TriangleLogSaving.Fb09.Defs
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.PrimeDistribution.SiegelWalfisz

noncomputable section

namespace Fb09

private lemma Ioc_filter_union (a b : ℕ) (hab : a ≤ b) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.Ioc 0 b).filter P = (Finset.Ioc 0 a).filter P ∪ (Finset.Ioc a b).filter P := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hp0, hpb⟩, hP⟩
    by_cases hpa : p ≤ a
    · exact Or.inl ⟨⟨hp0, hpa⟩, hP⟩
    · exact Or.inr ⟨⟨by omega, hpb⟩, hP⟩
  · rintro (⟨⟨hp0, hpa⟩, hP⟩ | ⟨⟨hpa, hpb⟩, hP⟩)
    · exact ⟨⟨hp0, hpa.trans hab⟩, hP⟩
    · exact ⟨⟨by omega, hpb⟩, hP⟩

private lemma Ioc_filter_disjoint (a b : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Disjoint ((Finset.Ioc 0 a).filter P) ((Finset.Ioc a b).filter P) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  have hle : p ≤ a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
  have hlt : a < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
  omega

private lemma thetaAP_sub_eq_sum_Ioc (a b q r : ℕ) (hab : a ≤ b) :
    LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP b q r -
      LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP a q r =
      ∑ p ∈ (Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q], Real.log (p : ℝ) := by
  rw [LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP_eq_sum_Ioc,
    LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP_eq_sum_Ioc,
    Nat.floor_natCast, Nat.floor_natCast]
  have h1 :
      ∑ p ∈ (Finset.Ioc 0 b).filter (fun p => Nat.Prime p ∧ p ≡ r [MOD q]), Real.log (p : ℝ) =
        ∑ p ∈ (Finset.Ioc 0 a).filter (fun p => Nat.Prime p ∧ p ≡ r [MOD q]), Real.log (p : ℝ) +
          ∑ p ∈ (Finset.Ioc a b).filter (fun p => Nat.Prime p ∧ p ≡ r [MOD q]), Real.log (p : ℝ) := by
    rw [Ioc_filter_union a b hab, Finset.sum_union (Ioc_filter_disjoint a b _)]
  have heqb :
      ∑ p ∈ Finset.Ioc 0 b with Nat.Prime p ∧ p ≡ r [MOD q], Real.log (p : ℝ) =
        ∑ p ∈ (Finset.Ioc 0 b).filter (fun p => Nat.Prime p ∧ p ≡ r [MOD q]), Real.log (p : ℝ) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp
  have heqa :
      ∑ p ∈ Finset.Ioc 0 a with Nat.Prime p ∧ p ≡ r [MOD q], Real.log (p : ℝ) =
        ∑ p ∈ (Finset.Ioc 0 a).filter (fun p => Nat.Prime p ∧ p ≡ r [MOD q]), Real.log (p : ℝ) := by
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp
  rw [heqb, heqa, h1]
  ring

lemma card_primes_Ioc_modEq_between_theta (a b q r : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP b q r -
      LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP a q r) / Real.log b ≤
      (((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ) ∧
    (((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ) ≤
      (LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP b q r -
        LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP a q r) / Real.log a := by
  set S : Finset ℕ := (Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hsum :
      LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP b q r -
        LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP a q r =
        ∑ p ∈ S, Real.log (p : ℝ) :=
    thetaAP_sub_eq_sum_Ioc a b q r hab
  have hlo : (S.card : ℝ) * Real.log (a : ℝ) ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
    calc
      (S.card : ℝ) * Real.log (a : ℝ) = ∑ _p ∈ S, Real.log (a : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, Real.log (p : ℝ) := by
        refine Finset.sum_le_sum fun p hpS => ?_
        have hp : a < p ∧ p ≤ b := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpS).1
        exact Real.log_le_log ha_pos (by exact_mod_cast hp.1.le)
  have hhi : ∑ p ∈ S, Real.log (p : ℝ) ≤ (S.card : ℝ) * Real.log (b : ℝ) := by
    calc
      ∑ p ∈ S, Real.log (p : ℝ) ≤ ∑ _p ∈ S, Real.log (b : ℝ) := by
        refine Finset.sum_le_sum fun p hpS => ?_
        have hp : a < p ∧ p ≤ b := Finset.mem_Ioc.mp (Finset.mem_filter.mp hpS).1
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
        exact Real.log_le_log hp_pos (by exact_mod_cast hp.2)
      _ = (S.card : ℝ) * Real.log (b : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum]
  exact ⟨(div_le_iff₀ hlogb).mpr hhi, (le_div_iff₀ hloga).mpr hlo⟩

theorem prime_count_Ioc_AP (A : ℝ) (hA : 0 ≤ A) :
    ∃ C > 0, ∃ c > 0, ∀ (a b q r : ℕ), 2 ≤ a → a ≤ b → 1 ≤ q →
      (q : ℝ) ≤ (Real.log a) ^ A → Nat.Coprime r q →
      (((b - a : ℕ) : ℝ) / (q.totient : ℝ) -
          2 * C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log a))) / Real.log b ≤
        (((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ) ∧
      (((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ) ≤
        (((b - a : ℕ) : ℝ) / (q.totient : ℝ) +
          2 * C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log a))) / Real.log a := by
  obtain ⟨C, hC, c, hc, hsw⟩ :=
    LixiangAnalyticNumberTheory.PrimeDistribution.siegelWalfisz_thetaAP
      LixiangAnalyticNumberTheory.PrimeDistribution.siegelWalfisz A hA
  refine ⟨C, hC, c, hc, fun a b q r ha hab hq hqA hcop => ?_⟩
  have ha_real : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha.trans hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith only [ha_real]
  have hab_real : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by linarith only [ha_real])
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith only [hb_real])
  have hlog_le : Real.log (a : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log ha_pos hab_real
  have hqB : (q : ℝ) ≤ (Real.log (b : ℝ)) ^ A :=
    hqA.trans (Real.rpow_le_rpow hloga.le hlog_le hA)
  have hswa := hsw (a : ℝ) q r ha_real hq hqA hcop
  have hswb := hsw (b : ℝ) q r hb_real hq hqB hcop
  have hexp_le :
      Real.exp (-c * Real.sqrt (Real.log (b : ℝ))) ≤
        Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have hsqrt : Real.sqrt (Real.log (a : ℝ)) ≤ Real.sqrt (Real.log (b : ℝ)) :=
      Real.sqrt_le_sqrt hlog_le
    nlinarith only [hc, hsqrt]
  have hEa :
      C * (a : ℝ) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) ≤
        C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab_real hC.le) (Real.exp_pos _).le
  have hEb :
      C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log (b : ℝ))) ≤
        C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) :=
    mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hba_sub :
      ((b - a : ℕ) : ℝ) / (q.totient : ℝ) =
        (b : ℝ) / (q.totient : ℝ) - (a : ℝ) / (q.totient : ℝ) := by
    rw [Nat.cast_sub hab, sub_div]
  have htheta_lo :
      ((b - a : ℕ) : ℝ) / (q.totient : ℝ) -
          2 * C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) ≤
        LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP b q r -
          LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP a q r := by
    have ha_hi := (abs_le.mp hswa).2
    have hb_lo := (abs_le.mp hswb).1
    linarith only [hba_sub, ha_hi, hb_lo, hEa, hEb]
  have htheta_hi :
      LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP b q r -
          LixiangAnalyticNumberTheory.PrimeDistribution.thetaAP a q r ≤
        ((b - a : ℕ) : ℝ) / (q.totient : ℝ) +
          2 * C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) := by
    have ha_lo := (abs_le.mp hswa).1
    have hb_hi := (abs_le.mp hswb).2
    linarith only [hba_sub, ha_lo, hb_hi, hEa, hEb]
  obtain ⟨hcard_lo, hcard_hi⟩ := card_primes_Ioc_modEq_between_theta a b q r ha hab
  exact ⟨(div_le_div_of_nonneg_right htheta_lo hlogb.le).trans hcard_lo,
    hcard_hi.trans (div_le_div_of_nonneg_right htheta_hi hloga.le)⟩

private lemma sw_exp_rpow_decay (A K c η : ℝ) (hA : 0 ≤ A) (hK : 0 < K) (hc : 0 < c)
    (hη : 0 < η) :
    ∀ᶠ L : ℝ in Filter.atTop, K * L ^ A * Real.exp (-c * Real.sqrt L) ≤ η := by
  have hA1 : 0 < A + 1 := by linarith only [hA]
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop (Real.log K - Real.log η)),
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound
      (div_pos hc hA1)] with L hL hl ho
  have hp : 0 < L := by linarith only [hL]
  change ‖Real.log L‖ ≤ c / (A + 1) * ‖L ^ (1 / 2 : ℝ)‖ at ho
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_pos (Real.rpow_pos_of_pos hp _), ← Real.sqrt_eq_rpow,
    div_mul_eq_mul_div] at ho
  have hm : (A + 1) * Real.log L ≤ c * Real.sqrt L := by
    have h1 := (le_div_iff₀ hA1).mp ho
    linarith only [h1]
  have hpos : 0 < K * L ^ A * Real.exp (-c * Real.sqrt L) := by positivity
  apply (Real.log_le_log_iff hpos hη).mp
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hK.ne' (Real.rpow_pos_of_pos hp A).ne',
    Real.log_rpow hp A, Real.log_exp]
  linarith only [hm, hl]

private lemma dyadic_threshold (A C c ε : ℝ) (hA : 0 ≤ A) (hC : 0 < C) (hc : 0 < c)
    (hε : 0 < ε) :
    ∀ᶠ a : ℕ in Filter.atTop,
      3 ≤ a ∧
      Real.log 3 ≤ Real.log (a : ℝ) ∧
      Real.log 3 ≤ (ε / 2) * Real.log (a : ℝ) ∧
      6 * C * (Real.log (a : ℝ)) ^ A * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) ≤ ε / 4 := by
  have hlog : Filter.Tendsto (fun a : ℕ => Real.log (a : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hK : 0 < 6 * C := by linarith only [hC]
  have hη : 0 < ε / 4 := by linarith only [hε]
  filter_upwards [Filter.eventually_ge_atTop 3,
    hlog.eventually (Filter.eventually_ge_atTop (Real.log 3)),
    hlog.eventually (Filter.eventually_ge_atTop (2 * Real.log 3 / ε)),
    hlog.eventually (sw_exp_rpow_decay A (6 * C) c (ε / 4) hA hK hc hη)] with a ha h1 h2 h3
  refine ⟨ha, h1, ?_, h3⟩
  have h2' : 2 * Real.log 3 ≤ Real.log (a : ℝ) * ε := (div_le_iff₀ hε).mp h2
  linarith only [h2']

private lemma dyadic_AP_pointwise {A C c ε : ℝ} {a b q r : ℕ}
    (hC : 0 < C) (hε : 0 < ε) (ha3 : 3 ≤ a) (hab2 : 2 * a ≤ b) (hab3 : b ≤ 3 * a)
    (hq : 1 ≤ q) (hqA : (q : ℝ) ≤ (Real.log (a : ℝ)) ^ A)
    (hlog3_1 : Real.log 3 ≤ Real.log (a : ℝ))
    (hlog3_2 : Real.log 3 ≤ (ε / 2) * Real.log (a : ℝ))
    (hdec :
      6 * C * (Real.log (a : ℝ)) ^ A * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) ≤ ε / 4)
    (hlo : (((b - a : ℕ) : ℝ) / (q.totient : ℝ) -
        2 * C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ)))) / Real.log (b : ℝ) ≤
      (((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ))
    (hhi : (((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ) ≤
      (((b - a : ℕ) : ℝ) / (q.totient : ℝ) +
        2 * C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ)))) / Real.log (a : ℝ)) :
    |(((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ) -
        ((b - a : ℕ) : ℝ) / ((q.totient : ℝ) * Real.log (b : ℝ))| ≤
      ε * ((b - a : ℕ) : ℝ) / ((q.totient : ℝ) * Real.log (b : ℝ)) := by
  set cardR : ℝ := (((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ)
  set E : ℝ := 2 * C * (b : ℝ) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ)))
  set M0 : ℝ := ((b - a : ℕ) : ℝ) / (q.totient : ℝ)
  set main : ℝ := ((b - a : ℕ) : ℝ) / ((q.totient : ℝ) * Real.log (b : ℝ))
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < a by omega))
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hba_nonneg : (0 : ℝ) ≤ ((b - a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmain_nonneg : 0 ≤ main := by positivity
  have hmain_eq : main = M0 / Real.log (b : ℝ) := by
    simp only [main, M0, div_div]
  have hb_le_3ba : (b : ℝ) ≤ 3 * ((b - a : ℕ) : ℝ) := by
    exact_mod_cast (show b ≤ 3 * (b - a) by omega)
  have hphi_le : (q.totient : ℝ) ≤ (Real.log (a : ℝ)) ^ A :=
    (by exact_mod_cast Nat.totient_le q : (q.totient : ℝ) ≤ (q : ℝ)).trans hqA
  have hE_mul : E * (q.totient : ℝ) ≤ (ε / 4) * ((b - a : ℕ) : ℝ) := by
    have h1a : 2 * C * (b : ℝ) ≤ 2 * C * (3 * ((b - a : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hb_le_3ba (by linarith only [hC])
    have h1b : E ≤ 2 * C * (3 * ((b - a : ℕ) : ℝ)) *
        Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) :=
      mul_le_mul_of_nonneg_right h1a (Real.exp_pos _).le
    have h1 : E * (q.totient : ℝ) ≤
        2 * C * (3 * ((b - a : ℕ) : ℝ)) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) *
          (Real.log (a : ℝ)) ^ A :=
      mul_le_mul h1b hphi_le hphi_pos.le (by positivity)
    have h2 :
        2 * C * (3 * ((b - a : ℕ) : ℝ)) * Real.exp (-c * Real.sqrt (Real.log (a : ℝ))) *
            (Real.log (a : ℝ)) ^ A =
          (6 * C * (Real.log (a : ℝ)) ^ A * Real.exp (-c * Real.sqrt (Real.log (a : ℝ)))) *
            ((b - a : ℕ) : ℝ) := by
      ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hdec hba_nonneg)
  have hE_le : E ≤ (ε / 4) * M0 := by
    rw [show (ε / 4) * M0 = ((ε / 4) * ((b - a : ℕ) : ℝ)) / (q.totient : ℝ) by
      simp only [M0]; ring]
    exact (le_div_iff₀ hphi_pos).mpr hE_mul
  have hlogb_le : Real.log (b : ℝ) ≤ Real.log 3 + Real.log (a : ℝ) := by
    have h3a : (b : ℝ) ≤ 3 * (a : ℝ) := by exact_mod_cast hab3
    calc
      Real.log (b : ℝ) ≤ Real.log (3 * (a : ℝ)) := Real.log_le_log hb_pos h3a
      _ = Real.log 3 + Real.log (a : ℝ) := Real.log_mul (by norm_num) ha_pos.ne'
  have hratio_eps : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 1 + ε / 2 := by
    rw [div_le_iff₀ hloga]
    linarith only [hlogb_le, hlog3_2]
  have hratio_two : Real.log (b : ℝ) / Real.log (a : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hloga]
    linarith only [hlogb_le, hlog3_1]
  have hM0_div_a : M0 / Real.log (a : ℝ) = main * (Real.log (b : ℝ) / Real.log (a : ℝ)) := by
    rw [hmain_eq]
    field_simp [hloga.ne', hlogb.ne']
  rw [mul_div_assoc, abs_le]
  constructor
  · have hlo' : main - E / Real.log (b : ℝ) ≤ cardR := by
      rw [hmain_eq, ← sub_div]
      exact hlo
    have hEb : E / Real.log (b : ℝ) ≤ (ε / 4) * main := by
      rw [hmain_eq, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hE_le hlogb.le
    nlinarith only [hlo', hEb, hε, hmain_nonneg]
  · have hhi' : cardR ≤ M0 / Real.log (a : ℝ) + E / Real.log (a : ℝ) := by
      rw [← add_div]
      exact hhi
    have hterm1 : M0 / Real.log (a : ℝ) ≤ main * (1 + ε / 2) := by
      rw [hM0_div_a]
      exact mul_le_mul_of_nonneg_left hratio_eps hmain_nonneg
    have hterm2 : E / Real.log (a : ℝ) ≤ (ε / 4) * (main * 2) := by
      have hEa : E / Real.log (a : ℝ) ≤ (ε / 4) * (M0 / Real.log (a : ℝ)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hE_le hloga.le
      rw [hM0_div_a] at hEa
      exact hEa.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio_two hmain_nonneg)
          (by linarith only [hε]))
    linarith only [hhi', hterm1, hterm2]

theorem prime_count_dyadic_AP (ε : ℝ) (hε : 0 < ε) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ (a b q r : ℕ),
      M ≤ a → 2 * a ≤ b → b ≤ 3 * a → 1 ≤ q → (q : ℝ) ≤ (Real.log a) ^ A → Nat.Coprime r q →
      |(((Finset.Ioc a b).filter fun p => Nat.Prime p ∧ p ≡ r [MOD q]).card : ℝ) -
          ((b - a : ℕ) : ℝ) / ((q.totient : ℝ) * Real.log b)| ≤
        ε * ((b - a : ℕ) : ℝ) / ((q.totient : ℝ) * Real.log b) := by
  obtain ⟨C, hC, c, hc, hIoc⟩ := prime_count_Ioc_AP A hA
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp (dyadic_threshold A C c ε hA hC hc hε)
  filter_upwards [Filter.eventually_ge_atTop M0] with M hM
  intro a b q r haM hab2 hab3 hq hqA hcop
  obtain ⟨ha3, hlog3_1, hlog3_2, hdec⟩ := hM0 a (hM.trans haM)
  obtain ⟨hlo, hhi⟩ := hIoc a b q r (by omega) (by omega) hq hqA hcop
  exact dyadic_AP_pointwise hC hε ha3 hab2 hab3 hq hqA hlog3_1 hlog3_2 hdec hlo hhi

end Fb09
