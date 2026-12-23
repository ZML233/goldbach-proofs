import Mathlib

import Conjectures.TriangleLogSaving.Bn07
import Conjectures.TriangleLogSaving.Bn04

/- BH05. Multiply the two regularized functions by finite products
to match their analytic orders. A fixed polynomial costs only a constant
in the logarithmic growth estimate of BN07. The logarithmic derivative
of the quotient leaves explicit simple fractions, which we evaluate by
translating the truncated Perron kernel. BN04 bounds the real parts of
the exceptional points. Only those on the boundary survive the limit. -/

namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

def ord (F : ℂ → ℂ) (w : ℂ) := (analyticOrderAt F w).toNat
def fact (S : Finset ℂ) (F : ℂ → ℂ) : ℂ → ℂ :=
  ∏ w ∈ S, (fun s => s - w) ^ ord F w
def cf (F Z : ℂ → ℂ) (w : ℂ) : ℂ := (ord Z w : ℂ) - (ord F w : ℂ)
def adjust (S : Finset ℂ) (F Z : ℂ → ℂ) := F * fact S Z
def dom (θ : ℝ) := {s : ℂ | θ < s.re}

theorem dom_cvx (θ : ℝ) : Convex ℝ (dom θ) := convex_halfSpace_re_gt θ
theorem dom_open (θ : ℝ) : IsOpen (dom θ) := isOpen_lt continuous_const Complex.continuous_re

variable {S : Finset ℂ} {θ : ℝ} {F Z H : ℂ → ℂ} {s : ℂ}

theorem diff_base (s w : ℂ) : AnalyticAt ℂ (fun z => z-w) s :=
  analyticAt_id.sub (analyticAt_const (v := w))

theorem fact_an (S : Finset ℂ) (F : ℂ → ℂ) (s : ℂ) : AnalyticAt ℂ (fact S F) s := by
  unfold fact
  induction S using Finset.induction_on with
  | empty => simp; exact analyticAt_const
  | insert w S hw ih =>
    rw [Finset.prod_insert hw]
    exact ((diff_base s w).pow _).mul ih

theorem fact_val (S : Finset ℂ) (F : ℂ → ℂ) (s : ℂ) :
    fact S F s = ∏ w ∈ S, (s-w)^ord F w := by simp [fact,Finset.prod_apply]

theorem fact_ne (F : ℂ → ℂ) (hs : s ∉ S) : fact S F s ≠ 0 := by
  rw [fact_val]
  exact Finset.prod_ne_zero_iff.mpr fun w hw =>
    pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; exact hs hw))

theorem fact_ord (S : Finset ℂ) (F : ℂ → ℂ) (s : ℂ) :
    analyticOrderAt (fact S F) s = if s ∈ S then (ord F s : ℕ∞) else 0 := by
  by_cases hs : s ∈ S
  · have h1 : fact S F = (fun z => z-s)^ord F s * fact (S.erase s) F := by
      unfold fact
      exact (Finset.mul_prod_erase S (fun w => (fun z => z-w)^ord F w) hs).symm
    rw [h1,analyticOrderAt_mul ((diff_base s s).pow _) (fact_an _ _ _),
       analyticOrderAt_pow (diff_base s s),analyticOrderAt_id_sub_const_self,
       (fact_an _ _ _).analyticOrderAt_eq_zero.mpr (fact_ne F (Finset.notMem_erase _ _))]
    simp [hs]
  · rw [(fact_an _ _ _).analyticOrderAt_eq_zero.mpr (fact_ne F hs), ite_eq_right hs]

theorem fact_log (F : ℂ → ℂ) (hs : s ∉ S) :
    logDeriv (fact S F) s = ∑ w ∈ S, (ord F w : ℂ)/(s-w) := by
  unfold fact
  rw [logDeriv_prod]
  · refine Finset.sum_congr rfl ?_
    intro w _
    change logDeriv (fun z => (z-w)^ord F w) s = _
    rw [logDeriv_fun_pow (diff_base s w).differentiableAt,logDeriv_apply,
      ((hasDerivAt_id' s).sub_const w).deriv,mul_one_div]
  · intro w hw
    exact pow_ne_zero _ (sub_ne_zero.mpr (by rintro rfl; exact hs hw))
  · exact fun w _ => ((diff_base _ w).pow _).differentiableAt

theorem fact_low (F : ℂ → ℂ) (h : ∀ w ∈ S, w.re ≤ 1) (hs : 2 ≤ s.re) :
    1 ≤ ‖fact S F s‖ := by
  rw [fact_val,norm_prod]
  refine Finset.one_le_prod₀ ?_
  intro w hw
  rw [norm_pow]
  apply one_le_pow₀
  have hp := Complex.re_le_norm (s-w)
  rw [Complex.sub_re] at hp
  linarith [h w hw]

theorem fact_high (F : ℂ → ℂ) (S : Finset ℂ) (s : ℂ) :
    ‖fact S F s‖ ≤ (∏ w ∈ S, (1+‖w‖)^ord F w) * (1+‖s‖)^(∑ w ∈ S, ord F w) := by
  rw [fact_val,norm_prod,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro w hw
  rw [norm_pow,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le s w).trans (by nlinarith [mul_nonneg (norm_nonneg s) (norm_nonneg w)])) _

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

/- Quotient construction adapted from zzgtzsgm, Bi02/Growth, 407c43093,
based on carl-joseph-lee, P052V2, ce5f3c7ce, Apache License 2.0. -/
private theorem quotient {F Z : ℂ → ℂ} {θ : ℝ}
    (hθ : θ < 1) (h1 : Z 1 ≠ 0)
    (hF : AnalyticOnNhd ℂ F (dom θ)) (hZ : AnalyticOnNhd ℂ Z (dom θ))
    (ho : ∀ s ∈ dom θ, analyticOrderAt F s = analyticOrderAt Z s) :
    ∃ H : ℂ → ℂ, ∀ s ∈ dom θ, AnalyticAt ℂ H s ∧ H s ≠ 0 ∧ F s = H s * Z s := by
  have hmem : (1:ℂ) ∈ dom θ := by simpa [dom] using hθ
  have hnt : ∀ u : dom θ, analyticOrderAt Z u ≠ ⊤ := by
    apply (hZ.exists_analyticOrderAt_ne_top_iff_forall
      ⟨⟨1,hmem⟩,(dom_cvx _).isPreconnected⟩).mp
    refine ⟨⟨1,hmem⟩,?_⟩
    change analyticOrderAt Z 1 ≠ ⊤
    rw [(hZ _ hmem).analyticOrderAt_eq_zero.mpr h1]
    simp
  let H := fun s : ℂ => limUnder (𝓝[≠] s) (fun z => F z / Z z)
  refine ⟨H, fun s hs => ?_⟩
  have hnat : analyticOrderAt Z s = ↑(analyticOrderAt Z s).toNat :=
    (ENat.natCast_toNat (hnt ⟨s,hs⟩)).symm
  obtain ⟨g,hg,gnz,hg'⟩ := (hZ s hs).analyticOrderAt_eq_natCast.mp hnat
  obtain ⟨f,hf,fnz,hf'⟩ := (hF s hs).analyticOrderAt_eq_natCast.mp ((ho s hs).trans hnat)
  have hl : H =ᶠ[𝓝 s] fun z => f z / g z := by
    filter_upwards [hg'.eventually_nhds, hf'.eventually_nhds,
      hf.eventually_analyticAt, hg.eventually_analyticAt, hg.continuousAt.eventually_ne gnz]
      with y hy hy' hfa hga hy0
    apply Tendsto.limUnder_eq
    apply ((hfa.continuousAt.div hga.continuousAt hy0).continuousWithinAt
      (s := {y}ᶜ)).tendsto.congr'
    have hneq : ∀ᶠ z in 𝓝[≠] y, z ≠ s := by
      by_cases hys : y = s
      · subst y; exact self_mem_nhdsWithin
      · exact (eventually_ne_nhds hys).filter_mono nhdsWithin_le_nhds
    filter_upwards [hneq, hy.filter_mono nhdsWithin_le_nhds,
      hy'.filter_mono nhdsWithin_le_nhds] with z hzs hz hz'
    rw [hz, hz', smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hzs))]
    rfl
  refine ⟨(hf.div hg gnz).congr hl.symm, hl.eq_of_nhds ▸ ?_, ?_⟩
  · exact div_ne_zero fnz gnz
  · rw [hl.eq_of_nhds, hf'.self_of_nhds, hg'.self_of_nhds, smul_eq_mul, smul_eq_mul]
    field_simp


variable {S : Finset ℂ} {θ : ℝ} {F Z H : ℂ → ℂ} {s : ℂ}

theorem fin_ord (hθ : θ < 1) (hf : AnalyticOnNhd ℂ F (dom θ))
    (h1 : F 1 ≠ 0) (s : ℂ) (hs : s ∈ dom θ) :
    (ord F s : ℕ∞) = analyticOrderAt F s := by
  have hm : (1:ℂ) ∈ dom θ := by simpa [dom] using hθ
  have ht : ∀ z : dom θ, analyticOrderAt F z ≠ ⊤ := by
    apply (hf.exists_analyticOrderAt_ne_top_iff_forall
      ⟨⟨1,hm⟩,(dom_cvx _).isPreconnected⟩).mp
    refine ⟨⟨1,hm⟩,?_⟩
    change analyticOrderAt F 1 ≠ ⊤
    rw [(hf _ hm).analyticOrderAt_eq_zero.mpr h1]
    simp
  exact ENat.natCast_toNat (ht ⟨s,hs⟩)

def good (F Z H : ℂ → ℂ) (θ : ℝ) :=
  ∀ s : ℂ, θ < s.re → AnalyticAt ℂ F s ∧ AnalyticAt ℂ Z s ∧ AnalyticAt ℂ H s ∧
    H s ≠ 0 ∧ F s = H s * Z s

theorem pole_cancel (hθ : θ < 1) (hf : AnalyticOnNhd ℂ F (dom θ))
    (hz : AnalyticOnNhd ℂ Z (dom θ)) (h1 : F 1 ≠ 0) (h2 : Z 1 ≠ 0)
    (hS : ∀ s : ℂ, s ∈ S ↔ θ < s.re ∧ analyticOrderAt F s ≠ analyticOrderAt Z s) :
    ∃ H : ℂ → ℂ, good (adjust S F Z) (adjust S Z F) H θ := by
  have hm : (1:ℂ) ∈ dom θ := by simpa [dom] using hθ
  have hn : (1:ℂ) ∉ S := by
    intro h
    exact (hS _ |>.mp h).2 (((hf _ hm).analyticOrderAt_eq_zero.mpr h1).trans
      ((hz _ hm).analyticOrderAt_eq_zero.mpr h2).symm)
  have hf' : AnalyticOnNhd ℂ (adjust S F Z) (dom θ) :=
    fun s hs => (hf s hs).mul (fact_an _ _ _)
  have hz' : AnalyticOnNhd ℂ (adjust S Z F) (dom θ) :=
    fun s hs => (hz s hs).mul (fact_an _ _ _)
  have ho : ∀ s ∈ dom θ, analyticOrderAt (adjust S F Z) s = analyticOrderAt (adjust S Z F) s := by
    intro s hs
    rw [adjust,adjust,analyticOrderAt_mul (hf s hs) (fact_an _ _ _),
      analyticOrderAt_mul (hz s hs) (fact_an _ _ _),fact_ord,fact_ord]
    by_cases h : s ∈ S
    · rw [ite_eq_left h,ite_eq_left h,fin_ord hθ hf h1 _ hs,fin_ord hθ hz h2 _ hs,add_comm]
    · have hh : analyticOrderAt F s = analyticOrderAt Z s :=
        Classical.byContradiction fun he => h ((hS s).mpr ⟨hs,he⟩)
      simp [h,hh]
  obtain ⟨H,hH⟩ := quotient (F := adjust S F Z) (Z := adjust S Z F) hθ (mul_ne_zero h2 (fact_ne F hn)) hf' hz' ho
  exact ⟨H,fun s hs => ⟨hf' s hs,hz' s hs,hH s hs⟩⟩

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

/- Elementary coefficient bound from Bi02/Series, zzgtzsgm, adapted from
fed4, Is1, commit 4fd4a84ee, Apache License 2.0. -/
private theorem part1_LFn_bounds (P : ℕ → Bool) (n : ℕ) :
    0 ≤ weight P n ∧ weight P n ≤ (n : ℝ) ^ 2 := by
  constructor
  · refine Finset.sum_nonneg fun p hp => ?_
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    · exact le_rfl
  · have hsum : weight P n ≤ ∑ _p ∈ Finset.Icc 2 n, (n : ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp hp).1
      have hpn : p ≤ n := (Finset.mem_Icc.mp hp).2
      split_ifs
      · have hlog : Real.log (p : ℝ) ≤ (p : ℝ) - 1 :=
          Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < p))
        have hpnR : (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpn
        linarith
      · exact Nat.cast_nonneg n
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcard : (Finset.Icc 2 n).card ≤ n := by
      rw [Nat.card_Icc]
      omega
    have hcardR : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith

def coeffs (P : ℕ → Bool) := fun n => (delta P n : ℂ)

theorem series_an (P : ℕ → Bool) : AnalyticOnNhd ℂ (LSeries (coeffs P)) (dom (7/2)) := by
  have hs : LSeriesSummable (coeffs P) (7/2 : ℂ) := by
    have h1 : LSeriesSummable (fun n => (weight P n : ℂ)) (7/2 : ℂ) := by
      refine LSeriesSummable_of_le_const_mul_rpow (x := 3) (by norm_num) ⟨1, fun n _ => ?_⟩
      obtain ⟨h0,h1⟩ := part1_LFn_bounds P n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0, one_mul,
        show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      exact h1
    have h2 : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (7/2 : ℂ) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
    have he : coeffs P = (fun n => (weight P n : ℂ)) -
        (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) := by
      funext n; simp [coeffs,delta]
    rw [he]
    exact h1.sub h2
  apply DifferentiableOn.analyticOnNhd _ (dom_open _)
  intro s hs'
  have hlt : LSeries.abscissaOfAbsConv (coeffs P) < (s.re : EReal) :=
    hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by
      change 7/2 < s.re at hs'
      simpa using hs'))
  exact (LSeries_hasDerivAt hlt).differentiableAt.differentiableWithinAt

theorem line (P : ℕ → Bool) (θ C : ℝ) (hθ : 0 < θ) (ht : θ < 1/4)
    (hC : 0 < C) (hA : ∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ)
    {H : ℂ → ℂ} {S : Finset ℂ}
    (hS : ∀ w ∈ S, w.re ≤ 1)
    (hg : good (adjust S (reg P) zreg) (adjust S zreg (reg P)) H θ) :
    LSeriesSummable (coeffs P) 4 ∧ ∀ s : ℂ, s.re = 4 →
      LSeries (coeffs P) s = ld H s + ∑ w ∈ S, cf (reg P) zreg w / (s-w) := by
  let Y := ∑ w ∈ S, |w.im|
  let G := H * fact S (reg P) / fact S zreg
  have hG : ∀ s : ℂ, θ < s.re → s ∉ S →
      AnalyticAt ℂ G s ∧ G s ≠ 0 ∧ reg P s = G s * zreg s := by
    intro s hs hn
    obtain ⟨_,_,hh,h0,h1⟩ := hg s hs
    have hn1 := fact_ne (reg P) hn
    have hn2 := fact_ne zreg hn
    refine ⟨(hh.mul (fact_an _ _ _)).div (fact_an _ _ _) hn2,
      div_ne_zero (mul_ne_zero h0 hn1) hn2,?_⟩
    change reg P s * fact S zreg s = H s * (zreg s * fact S (reg P) s) at h1
    change reg P s = H s * fact S (reg P) s / fact S zreg s * zreg s
    field_simp
    linear_combination h1
  have hnot (s : ℂ) (hs : 7/2 < s.re) : s ∉ S := fun h => by linarith [hS s h]
  obtain ⟨hsum,hu⟩ := VariationBN04.upperSeriesBN04 P θ C Y hθ ht hC hA G (by
    intro s hs hy
    refine hG s hs ?_
    intro he
    have hle : |s.im| ≤ Y := Finset.single_le_sum (f := fun w : ℂ => |w.im|)
      (fun w _ => abs_nonneg _) he
    linarith [le_abs_self s.im])
  have han : AnalyticOnNhd ℂ (ld G) (dom (7/2)) := by
    intro s hs
    change 7/2 < s.re at hs
    obtain ⟨ha,hn,_⟩ := hG s (by linarith) (hnot s hs)
    exact (ha.deriv.div ha hn).neg
  let u := vert 4 (Y+1)
  have hmem : u ∈ dom (7/2) := by change 7/2 < u.re; norm_num [u]
  have he : ld G =ᶠ[𝓝 u] LSeries (coeffs P) := by
    have hu1 : u ∈ {s : ℂ | 3 < s.re ∧ Y < s.im} := by norm_num [u]
    have ho : IsOpen {s : ℂ | 3 < s.re ∧ Y < s.im} :=
      (isOpen_lt (continuous_const (y := (3:ℝ))) Complex.continuous_re).inter
        (isOpen_lt (continuous_const (y := Y)) Complex.continuous_im)
    filter_upwards [ho.mem_nhds hu1] with s hs
    exact hu s hs.1 hs.2
  have heq := han.eqOn_of_preconnected_of_eventuallyEq (series_an P)
    (dom_cvx _).isPreconnected hmem he
  refine ⟨hsum, ?_⟩
  intro s hs
  have hh := (hg s (by linarith)).2.2
  have hs' : 7/2 < s.re := by linarith
  have hn := hnot s hs'
  rw [← heq hs']
  change -logDeriv (H * fact S (reg P) / fact S zreg) s =
    -logDeriv H s + ∑ w ∈ S, cf (reg P) zreg w / (s-w)
  have hf := (fact_an S (reg P) s).differentiableAt
  have hz := (fact_an S zreg s).differentiableAt
  rw [logDeriv_div (f := H * fact S (reg P)) (g := fact S zreg) s
    (mul_ne_zero hh.2.1 (fact_ne (reg P) hn)) (fact_ne zreg hn)
    (hh.1.differentiableAt.mul hf) hz,logDeriv_mul (f := H) (g := fact S (reg P)) s hh.2.1 (fact_ne (reg P) hn) hh.1.differentiableAt hf,
    fact_log _ hn,fact_log _ hn]
  simp only [cf,sub_div,Finset.sum_sub_distrib]
  ring

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

open Asymptotics

def raw (θ b K : ℝ) (F Z : ℂ → ℂ) :=
  (∀ s : ℂ, b ≤ s.re → 1 ≤ ‖F s‖ ∧ 1 ≤ ‖Z s‖) ∧
  ∀ d : ℝ, 0 < d → d ≤ 1 → ∀ s : ℂ, θ+d ≤ s.re →
    ‖F s‖ ≤ K / d * (1+‖s‖)^2 ∧ ‖Z s‖ ≤ K / d * (1+‖s‖)^2

/- The bounds before cancellation are adapted from BN07, commit 9953ac7a1.
Here we use them without assuming that the orders always agree. -/
namespace Init
/- Dirichlet series and integral identities adapted from zzgtzsgm,
Bi02/Growth, commit 407c43093, based on carl-joseph-lee, P052V2,
commit ce5f3c7ce, Apache License 2.0. We retain the explicit dependence
on the distance to the abscissa in the error integral. -/

private def partialCount (f : ℕ → ℝ) (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n
private def errorKernel (A : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  ((A x - x : ℝ) : ℂ) * (x : ℂ)^(-s-1)
private def regular (A : ℝ → ℝ) (s : ℂ) : ℂ :=
  s + s * (s-1) * (∫ x in Ici (1:ℝ), errorKernel A s x)
private def major (θ C : ℝ) (A : ℝ → ℝ) := ∀ x : ℝ, 1 ≤ x → |A x-x| ≤ C*x^θ
private def field (θ : ℝ) := {s : ℂ | θ < s.re}

private theorem sumO {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
  refine isBigO_iff.mpr ⟨C+1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have p := (abs_le.mp (h n hn')).2
  simp only [partialCount, Nat.floor_natCast] at p
  have hle := Real.rpow_le_rpow_of_exponent_le hn' hθ
  rw [Real.rpow_one] at hle
  rw [Real.rpow_one,Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => hf i),
    Real.norm_of_nonneg (by positivity)]
  nlinarith

private theorem ls_bound {f : ℕ → ℝ} (h1 : f 1 = 1) (hf : ∀ n, 0 ≤ f n)
    (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s) :
    ∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r →
      1 ≤ ‖(s-1) * LSeries (fun n => (f n : ℂ)) s‖ := by
  let w := fun n => (f n : ℂ)
  have ha := LSeries.tendsto_atTop (f := w)
    (lt_of_le_of_lt (hs 2 (by norm_num)).abscissaOfAbsConv_le (by simp))
  have hl := (Complex.continuous_re.tendsto _).comp ha
  have hlt : (w 1).re < 3/2 := by simp [w,h1]; norm_num
  filter_upwards [hl.eventually (gt_mem_nhds hlt), eventually_ge_atTop (3:ℝ)] with r hr h3
  intro s sr
  have he : ∀ z : ℂ, z.re = r → 1 + (∑' n : ℕ, LSeries.term w z (n+2)) = LSeries w z := by
    intro z hz
    have hs' : Summable (LSeries.term w z) := hs _ (by linarith)
    simpa [Finset.sum_range_succ, LSeries, LSeries.term, w, h1] using
      hs'.sum_add_tsum_nat_add 2
  have hsr : Summable (fun n : ℕ => LSeries.term w (r:ℂ) (n+2)) :=
    (summable_nat_add_iff 2).mpr (hs _ (by simpa using show 1 < r by linarith))
  have hss : Summable (fun n : ℕ => LSeries.term w s (n+2)) :=
    (summable_nat_add_iff 2).mpr (hs _ (by linarith))
  have hn (n : ℕ) : ‖LSeries.term w s (n+2)‖ = (LSeries.term w (r:ℂ) (n+2)).re := by
    rw [LSeries.norm_term_eq, sr]
    have hn : n + 2 ≠ 0 := by omega
    simp only [LSeries.term, hn, ↓reduceIte, w, Complex.norm_real, Real.norm_of_nonneg (hf _)]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_div,
      Complex.ofReal_re]
  change (LSeries w (r:ℂ)).re < 3/2 at hr
  rw [← he _ rfl, Complex.add_re, Complex.one_re, Complex.re_tsum hsr, ← funext hn] at hr
  have hu := norm_tsum_le_tsum_norm hss.norm
  have hw : 1/2 ≤ ‖LSeries w s‖ := by
    rw [← he _ sr]
    linarith [norm_sub_le (1 + (∑' n : ℕ, LSeries.term w s (n+2))) (∑' n : ℕ, LSeries.term w s (n+2)),
      show ‖1 + (∑' n : ℕ, LSeries.term w s (n+2)) - (∑' n : ℕ, LSeries.term w s (n+2))‖ = 1 by simp]
  have hu' : 2 ≤ ‖s - 1‖ := by
    have ht := Complex.re_le_norm (s-1)
    simp only [Complex.sub_re,Complex.one_re] at ht
    linarith
  rw [norm_mul]
  exact le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul hu' hw (by norm_num) (norm_nonneg _))

private theorem measurable_acc (f : ℕ → ℝ) : Measurable (partialCount f) :=
  (measurable_of_countable (f := fun n => ∑ k ∈ Finset.Icc 1 n, f k)).comp
    (measurable_id'.nat_floor : Measurable fun x : ℝ => ⌊x⌋₊)

private theorem err_bound {A : ℝ → ℝ} {C θ δ : ℝ}
    (hC : 0 < C) (h : major θ C A) (_hd : θ < δ) (s : ℂ) (hs : δ ≤ s.re) :
    ∀ᵐ x : ℝ ∂volume.restrict (Ioi 1), ‖errorKernel A s x‖ ≤ C*x^(θ + (-δ-1)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : 1 < x := hx
  have hx0 : 0 < x := by linarith
  rw [errorKernel,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, Real.rpow_add hx0, ← mul_assoc]
  exact mul_le_mul (h x hx.le)
    (Real.rpow_le_rpow_of_exponent_le hx.le (by simp; linarith)) (by positivity) (by positivity)

private theorem reg_L {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) (s : ℂ) (hs : 1 < s.re) :
    regular (partialCount f) s = (s-1) * LSeries (fun n => (f n : ℂ)) s := by
  have hI : IntegrableOn (errorKernel (partialCount f) s) (Ioi 1) := by
    have hi : IntegrableOn (fun x : ℝ => C*x^(θ + (-s.re-1))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)).const_mul _
    exact hi.mono' (by
      have hm := measurable_acc f
      unfold errorKernel
      fun_prop) (err_bound hC h (by linarith : θ < s.re) s le_rfl)
  have hz : (-s).re < -1 := by simp; linarith
  have hi : IntegrableOn (fun t : ℝ => (t:ℂ)^(-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt hz (by norm_num)
  have he : ∀ᵐ x : ℝ ∂volume.restrict (Ioi (1:ℝ)),
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (f k : ℂ)) * (x:ℂ)^(-(s+1)) =
      errorKernel (partialCount f) s x + (x:ℂ)^(-s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx : 1 < x := hx
    have h0 : (x:ℂ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by linarith)
    have ht : (x:ℂ)^(-s) = (x:ℂ)^(-s-1)*(x:ℂ) := by
      simpa [Complex.cpow_one] using Complex.cpow_add (-s-1) 1 h0
    rw [ht, errorKernel, partialCount, Complex.ofReal_sub, Complex.ofReal_sum, neg_add, ← sub_eq_add_neg]
    ring
  rw [regular, integral_Ici_eq_integral_Ioi, LSeries_eq_mul_integral_of_nonneg f
    (by norm_num : (0:ℝ) ≤ 1) hs (sumO hC hθ h hf) hf, integral_congr_ae he,
    integral_add hI hi, integral_Ioi_cpow_of_lt hz (by norm_num)]
  have hz' : -s + 1 ≠ 0 := by
    intro hz'
    have := congrArg Complex.re hz'
    simp at this
    linarith
  rw [Complex.ofReal_one, Complex.one_cpow]
  field_simp
  ring

private theorem large_line {f : ℕ → ℝ} {C θ : ℝ} (hC : 0 < C) (hθ : θ ≤ 1)
    (h : major θ C (partialCount f)) (hf : ∀ n, 0 ≤ f n) (h1 : f 1 = 1) :
    ∀ᶠ r : ℝ in atTop, ∀ s : ℂ, s.re = r → 1 ≤ ‖regular (partialCount f) s‖ := by
  have hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s := by
    intro s ss
    apply LSeriesSummable_of_sum_norm_bigO (r := 1) _ zero_le_one ss
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hf _)] using sumO hC hθ h hf
  filter_upwards [ls_bound h1 hf hs, eventually_gt_atTop 1] with r hr hr'
  intro s sr
  rw [reg_L hC hθ h hf _ (by linarith)]
  exact hr _ sr

private theorem fieldOpen (θ : ℝ) : IsOpen (field θ) :=
  isOpen_lt continuous_const Complex.continuous_re
private theorem fieldConv (θ : ℝ) : Convex ℝ (field θ) :=
  convex_halfSpace_gt (Complex.reCLM.isLinear) θ

private theorem onesMajor : major 0 1 (partialCount fun _ => 1) := by
  intro x hx
  have ha : (partialCount (fun _ => 1) x) = (⌊x⌋₊ : ℝ) := by simp [partialCount]
  rw [ha,Real.rpow_zero,one_mul]
  exact abs_le.mpr ⟨by linarith [Nat.lt_floor_add_one x],
    by linarith [Nat.floor_le (show 0 ≤ x by linarith)]⟩

private theorem regDiff {θ : ℝ} (hθ : 0 < θ) :
    AnalyticOnNhd ℂ (regular (partialCount fun _ => 1)) (field θ) := by
  let A := partialCount (fun _ => 1)
  let g : ℝ → ℂ := (Ioi (1:ℝ)).indicator (fun x => ((A x - x : ℝ) : ℂ))
  have gm : Measurable g := by
    have hA : Measurable A := measurable_acc _
    unfold g
    apply Measurable.indicator _ measurableSet_Ioi
    fun_prop
  have gb (x : ℝ) : ‖g x‖ ≤ 1 := by
    by_cases hx : x ∈ Ioi (1:ℝ)
    · rw [show g x = _ from indicator_of_mem hx _, Complex.norm_real, Real.norm_eq_abs]
      simpa [A] using onesMajor x (le_of_lt hx)
    · simp [g,hx]
  have gi : LocallyIntegrable g volume :=
    (locallyIntegrable_const (1:ℝ)).mono gm.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using gb x)
  have eq : regular A = fun s => s + s*(s-1)*mellin g (-s) := by
    ext1 s
    rw [regular, integral_Ici_eq_integral_Ioi,mellin]
    have he : (fun x : ℝ => (x:ℂ)^(-s-1) • g x) =
        (Ioi (1:ℝ)).indicator (errorKernel A s) := by
      ext1 x
      by_cases h : x ∈ Ioi (1:ℝ) <;> simp [g,errorKernel,h,mul_comm]
    rw [he,setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  rw [show regular (partialCount fun _ => 1) = _ from eq]
  apply DifferentiableOn.analyticOnNhd _ (fieldOpen _)
  intro z hz
  change θ < z.re at hz
  have d : DifferentiableAt ℂ (mellin g) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=(-z).re-1)
      (gi.locallyIntegrableOn _) ?_ (by simp; linarith) ?_ (by linarith)
    · exact IsBigO.of_bound 1 (Eventually.of_forall fun x => by simpa using gb x)
    · apply IsBigO.of_bound 1
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx
      have h : x ∉ Ioi (1:ℝ) := not_lt.mpr (le_of_lt (show x < 1 from hx))
      simp [g,h]
  have hi : DifferentiableAt ℂ (fun t : ℂ => t) z := differentiableAt_id
  exact (hi.add ((hi.mul (hi.sub_const 1)).mul (d.comp z hi.neg))).differentiableWithinAt

private theorem identify {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hZ : AnalyticOnNhd ℂ zreg (field θ)) :
    EqOn (regular (partialCount fun _ => 1)) zreg (field θ) := by
  apply (regDiff hθ).eqOn_of_preconnected_of_eventuallyEq hZ (fieldConv θ).isPreconnected
    (show (2:ℂ) ∈ field θ by change θ < (2:ℂ).re; norm_num; linarith)
  filter_upwards [Complex.continuous_re.continuousAt.preimage_mem_nhds (lt_mem_nhds
    (show (1:ℝ) < (2:ℂ).re by norm_num))] with s hs
  change 1 < s.re at hs
  rw [reg_L zero_lt_one zero_le_one onesMajor (fun _ => zero_le_one) s hs]
  have hne : s ≠ 1 := by rintro rfl; simp at hs
  simpa [zreg,hne,show (fun _ : ℕ => (1:ℂ)) = (1 : ℕ → ℂ) from rfl] using
    congrArg (fun a => (s-1)*a) (LSeries_one_eq_riemannZeta hs)


private theorem precise {A : ℝ → ℝ} {C θ d : ℝ}
    (hC : 0 < C) (h : major θ C A) (hd : 0 < d) (hd1 : d ≤ 1)
    (s : ℂ) (hs : θ+d ≤ s.re) :
    ‖regular A s‖ ≤ (1+C)/d * (1+‖s‖)^2 := by
  have hlt : θ + (-(θ+d)-1) < -1 := by linarith
  have hB : IntegrableOn (fun x : ℝ => C*x^(θ + (-(θ+d)-1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hlt (by norm_num)).const_mul _
  have hle : ‖∫ x in Ioi (1:ℝ), errorKernel A s x‖ ≤ C/d := by
    refine (norm_integral_le_of_norm_le hB (err_bound hC h (by linarith : θ < θ+d) s hs)).trans ?_
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hlt zero_lt_one,
      Real.one_rpow, show θ + (-(θ+d)-1)+1 = -d by ring]
    exact le_of_eq (by field_simp)
  rw [regular, integral_Ici_eq_integral_Ioi]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,add_div,add_mul]
  have h1 : ‖s-1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s 1
  have h2 : ‖s‖ * ‖s-1‖ ≤ (1+‖s‖)^2 := by
    rw [sq]; gcongr; linarith
  apply add_le_add
  · exact le_trans (show ‖s‖ ≤ (1+‖s‖)^2 by nlinarith [norm_nonneg s])
      (le_mul_of_one_le_left (sq_nonneg _) (by rwa [le_div_iff₀ hd,one_mul]))
  · rw [mul_comm (C/d)]
    exact mul_le_mul h2 hle (norm_nonneg _) (sq_nonneg _)


theorem get_raw (P : ℕ → Bool) (θ C : ℝ) (hθ : 0 < θ) (ht : θ < 1/4)
    (hC : 0 < C) (hA : ∀ x : ℝ, 1 ≤ x → |acc P x-x| ≤ C*x^θ)
    (hF : ∀ s : ℂ, θ < s.re →
      MeasureTheory.IntegrableOn (remInt P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (reg P) s ∧ AnalyticAt ℂ zreg s) :
    ∃ b K : ℝ, 8 ≤ b ∧ 1 ≤ K ∧ raw θ b K (reg P) zreg := by
  have ht' : θ < 1 := by linarith
  let f := fun n => (counts P n : ℝ)
  have hf : ∀ n, 0 ≤ f n := fun _ => Nat.cast_nonneg _
  have h1 : f 1 = 1 := by simp [f, counts]
  have h : major θ C (partialCount f) := hA
  have hZ : AnalyticOnNhd ℂ zreg (field θ) := fun s hs => (hF s hs).2.2
  have hi := identify hθ ht' hZ
  have hl : ∀ᶠ r : ℝ in atTop, 8 ≤ r ∧ ∀ s : ℂ, s.re = r →
      1 ≤ ‖reg P s‖ ∧ 1 ≤ ‖zreg s‖ := by
    filter_upwards [large_line hC ht'.le h hf h1,
      large_line zero_lt_one zero_le_one onesMajor (fun _ => zero_le_one) rfl,
      eventually_ge_atTop (8:ℝ)] with r ha hb hr
    refine ⟨hr, fun s hs => ?_⟩
    rw [← hi (show s ∈ field θ from (show θ < s.re by linarith))]
    exact ⟨ha s hs,hb s hs⟩
  obtain ⟨b,hb⟩ := eventually_atTop.1 hl
  refine ⟨b,2+C,(hb b le_rfl).1,by linarith,fun s hs => (hb s.re hs).2 _ rfl,?_⟩
  intro d hd hd1 s hs
  rw [← hi (show s ∈ field θ from (show θ < s.re by linarith))]
  have hzero : major θ 1 (partialCount fun _ => 1) := by
    intro x hx
    exact (onesMajor x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx hθ.le) zero_le_one)
  exact ⟨(precise hC h hd hd1 s hs).trans (by gcongr; linarith),
    (precise zero_lt_one hzero hd hd1 s hs).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hd.le) (sq_nonneg _))⟩


end Init

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

theorem factor_growth (F : ℂ → ℂ) (S : Finset ℂ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ A : ℝ, ∃ m : ℕ, 1 ≤ A ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : ℂ, 1+‖s‖ ≤ B*T →
      ‖fact S F s‖ ≤ A * T^m := by
  let m := ∑ w ∈ S, ord F w
  let J := ∏ w ∈ S, (1+‖w‖)^ord F w
  have hJ : 1 ≤ J := Finset.one_le_prod₀ (fun w _ =>
    one_le_pow₀ (by linarith [norm_nonneg w]))
  refine ⟨J*B^m,m,one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hB),?_⟩
  intro T _ s hs
  rw [mul_assoc,← mul_pow]
  exact (fact_high F S s).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hs m) (by linarith : 0 ≤ J))

theorem fact_both (F Z : ℂ → ℂ) (S : Finset ℂ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ A : ℝ, ∃ m : ℕ, 1 ≤ A ∧ ∀ T : ℝ, 1 ≤ T → ∀ s : ℂ, 1+‖s‖ ≤ B*T →
      ‖fact S F s‖ ≤ A * T^m ∧ ‖fact S Z s‖ ≤ A * T^m := by
  obtain ⟨A,m,ha,hf⟩ := factor_growth F S B hB
  obtain ⟨C,n,hc,hz⟩ := factor_growth Z S B hB
  refine ⟨max A C,max m n,ha.trans (le_max_left _ _),?_⟩
  intro T hT s hs
  have ht : 0 < T := by linarith
  have hk : 0 < max A C := by exact lt_of_lt_of_le (by linarith : 0 < A) (le_max_left _ _)
  exact ⟨(hf T hT s hs).trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_right₀ hT (le_max_left _ _)) (by positivity) hk.le),
    (hz T hT s hs).trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_right₀ hT (le_max_right _ _)) (by positivity) hk.le)⟩

/- BN07 with two fixed polynomial factors. The logarithm of their growth
only changes the constant in the rectangle estimates. -/
theorem box_poly {F Z H : ℂ → ℂ} {θ b K : ℝ} (hθ : 0 < θ) (ht : θ < 1/4)
    (hb : 8 ≤ b) (hK : 1 ≤ K) (h : raw θ b K F Z) {S : Finset ℂ}
    (hs : ∀ w ∈ S, w.re ≤ 1)
    (hg : good (adjust S F Z) (adjust S Z F) H θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      box (θ + 1 / Real.log X) (1 / Real.log X) (X^8) (C * Real.log X) (ld H) := by
  obtain ⟨A,m,hA,hfactors⟩ := fact_both F Z S (4+16*b^2) (by nlinarith [sq_nonneg b])
  let J := K * (4+16*b^2)^2 * A
  have hK' : 0 < K := by linarith
  have hA' : 0 < A := by linarith
  have hb0 : 0 < b := by linarith
  have hJ : 1 ≤ J := by
    unfold J
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK
      (one_le_pow₀ (by nlinarith [sq_nonneg b]))) hA
  have hj := Real.log_nonneg hJ
  refine ⟨1280*b*(Real.log J+8*(3+(m:ℝ))),by positivity,?_⟩
  intro X hX
  let d := 1 / Real.log X
  let T := X^8
  let M := J*T^(3+m)
  have h1 : 1 ≤ X := by linarith
  have hT : 1 ≤ T := one_le_pow₀ h1
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hT)
  have hl := log_ge hX
  have hl0 : 0 < Real.log X := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := by unfold d; rw [one_div]; exact inv_le_one_of_one_le₀ hl
  have hdt : 1/d ≤ T := by
    simp only [d,one_div,inv_inv]
    exact (Real.log_le_self (by linarith : 0 ≤ X)).trans (le_self_pow₀ h1 (by decide : 8 ≠ 0))
  have ha0 : 0 ≤ θ+d := by positivity
  have ha2 : θ+d ≤ 2 := by linarith
  have hmt : 1280*b*Real.log M ≤ 1280*b*(Real.log J+8*(3+(m:ℝ)))*Real.log X := by
    unfold M T
    rw [Real.log_mul (by linarith : J ≠ 0) (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    rw [mul_assoc (1280*b) (Real.log J+8*(3+(m:ℝ)))]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hs : box (θ+d) d T (1280*b*Real.log M) (ld H) := by
    refine strip hb hd hd1 ha0 ha2 hM
      (F := adjust S F Z) (Z := adjust S Z F) ?_
      (fun s hi => hg s (by linarith)) ?_
    · intro s hi
      have hs' : 2 ≤ s.re := by linarith
      obtain ⟨h1,h2⟩ := h.1 s (by linarith)
      simp only [adjust, Pi.mul_apply, norm_mul]
      exact ⟨one_le_mul_of_one_le_of_one_le h1 (fact_low Z hs hs'),
        one_le_mul_of_one_le_of_one_le h2 (fact_low F hs hs')⟩
    intro y hy z hz
    have hr := (rad_mem hb hd hd1).2
    have hm := (mob_at hb (θ+d) y (closedBall_subset_ball hr hz)).1
    have hu := mob_size hb hd hd1 ha0 ha2 hT hdt hy hz
    have hm' : K/d * (1+‖mob b (θ+d) y z‖)^2 ≤ K * (4+16*b^2)^2 * T^3 := by
      have hk : 0 < K := by linarith
      calc
        _ ≤ K * (1/d) * ((4+16*b^2)*T)^2 := by rw [mul_one_div]; gcongr
        _ ≤ K * T * ((4+16*b^2)*T)^2 := by gcongr
        _ = _ := by ring
    obtain ⟨hf,hz⟩ := h.2 d hd hd1 _ hm.le
    obtain ⟨hpf,hpz⟩ := hfactors T hT _ hu
    have he : M = (K * (4+16*b^2)^2 * T^3) * (A*T^m) := by unfold M J; rw [pow_add]; ring
    simp only [adjust,Pi.mul_apply,norm_mul]
    rw [he]
    exact ⟨mul_le_mul (hf.trans hm') hpz (norm_nonneg _) (by positivity),
      mul_le_mul (hz.trans hm') hpf (norm_nonneg _) (by positivity)⟩
  exact ⟨hs.1,fun x y hx hx4 hy => (hs.2.1 x y hx hx4 hy).trans
    (div_le_div_of_nonneg_right hmt (sq_nonneg _)), fun l r h1 h2 h3 =>
    (hs.2.2 l r h1 h2 h3).trans (div_le_div_of_nonneg_right hmt hd.le)⟩


end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

open AnalyticNumberTheory.DirichletSeries

def fac : ℂ := 1/(2*Real.pi)
def cut (D : ℂ → ℂ) (x T : ℝ) : ℂ :=
  fac * ∫ t in (-T)..T, intg D x (vert 4 t)
def mid (N : ℕ) : ℝ := (N:ℝ)+1/2
def heightN (N : ℕ) : ℝ := (2*(N:ℝ))^8

theorem fac_le : ‖fac‖ ≤ 1 := by
  have h0 : 0 < Real.pi := Real.pi_pos
  rw [fac,norm_div,norm_one,norm_mul,Complex.norm_two,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos h0,div_le_iff₀ (by positivity)]
  linarith [Real.pi_gt_three]

theorem cut_ld {D : ℂ → ℂ} {θ C : ℝ} (hθ : 0 < θ) (ht : θ < 1/4)
    (hC : 0 < C) (hbox : ∀ X : ℝ, 4 ≤ X →
      box (θ + 1 / Real.log X) (1 / Real.log X) (X^8) (C * Real.log X) D) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ, 2 ≤ N →
      ‖cut D (mid N) (heightN N)‖ ≤ B * (N:ℝ)^θ * (Real.log (2*(N:ℝ)))^3 := by
  refine ⟨(8*C + 36 * Real.exp 2 / θ * C) * 2^θ,by positivity,?_⟩
  intro N hN
  let X := 2*(N:ℝ)
  let x := (N:ℝ)+1/2
  let n := (2*N)^8
  let L := Real.log X
  let d := 1/L
  have hN' : 2 ≤ (N:ℝ) := by exact_mod_cast hN
  have hX : 4 ≤ X := by unfold X; linarith
  have hx : 1 ≤ x := by unfold x; linarith
  have h1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL : 1 ≤ L := log_ge hX
  have hL0 : 0 < L := by linarith
  have hd : 0 < d := by unfold d; positivity
  have hd1 : d ≤ 1 := by unfold d; rw [div_le_iff₀ hL0,one_mul]; exact hL
  have hn : (n:ℝ) = X^8 := by unfold n X; push_cast; rfl
  have hxn : x^4 ≤ (n:ℝ) := by
    rw [hn]
    have hxs : x ≤ X := by unfold x X; linarith
    exact (pow_le_pow_left₀ (by linarith) hxs 4).trans (pow_le_pow_right₀ h1 (by decide : 4 ≤ 8))
  have hpow : x^(θ+d+d) ≤ X^θ * Real.exp 2 := by
    refine (Real.rpow_le_rpow (by linarith : 0 ≤ x)
      (by unfold x X; linarith : x ≤ X) (show 0 ≤ θ+d+d by positivity)).trans ?_
    rw [add_assoc,Real.rpow_add hX0,Real.rpow_def_of_pos hX0 (d+d)]
    have hd' : Real.log X * (d+d) = 2 := by
      change L*(1/L+1/L) = 2
      field_simp
      ring
    rw [hd']
  have hlo : 1+Real.log (n:ℝ) ≤ 9*L := by
    rw [hn,Real.log_pow]
    push_cast
    change 1+8*L ≤ _
    linarith
  have hf : box (θ+d) d n (C*L) D := by rw [hn]; exact hbox X hX
  have hr := rect hf hd hθ (by linarith) (by linarith : θ ≤ θ+d)
    (by linarith) (by positivity) hx hxn
  have hX1 : 1 ≤ X^θ := Real.one_le_rpow h1 hθ.le
  have ha : 8*(C*L)/d^2 ≤ (8*C)*X^θ*L^3 := by
    rw [show 8*(C*L)/d^2 = (8*C)*L^3 by unfold d; field_simp]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hX1) (by positivity)
  have hv : 2*(2*x^(θ+d+d)/θ*(C*L/d))*(1+Real.log (n:ℝ)) ≤
      (36*Real.exp 2 / θ*C)*X^θ*L^3 := by
    have hn0 : 1 ≤ (n:ℝ) := by rw [hn]; exact one_le_pow₀ h1
    have hlog := Real.log_nonneg hn0
    calc
      _ ≤ 2*(2*(X^θ*Real.exp 2)/θ*(C*L/d))*(9*L) := by gcongr
      _ = _ := by unfold d; field_simp; ring
  have hcut : ‖cut D (mid N) (heightN N)‖ ≤ ‖∫ t in -(n:ℝ)..(n:ℝ), intg D x (vert 4 t)‖ := by
    rw [hn,cut,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) fac_le
  refine (hcut.trans hr).trans ((add_le_add ha hv).trans ?_)
  have hex : X^θ = 2^θ * (N:ℝ)^θ := Real.mul_rpow (by norm_num) (by positivity)
  rw [hex]
  change _ ≤ _ * (N:ℝ)^θ * L^3
  exact le_of_eq (by ring)

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

open AnalyticNumberTheory.DirichletSeries

def kerP (x c t : ℝ) : ℂ := (x:ℂ)^vert c t / vert c t
def shifted (x : ℝ) (w : ℂ) (t : ℝ) := (x:ℂ)^w * kerP x (4-w.re) t
def shiftedK (x T : ℝ) (w : ℂ) := fac * ∫ t in (-T)..T, shifted x w (t-w.im)
def poleTerm (b w : ℂ) (s : ℂ) := b/(s-w)

variable {w : ℂ} {x T c : ℝ}

theorem kerP_cont (hx : 0 < x) (hc : 0 < c) : Continuous (kerP x c) := by
  have h0 : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hv : Continuous (vert c) := by unfold vert; fun_prop
  exact (hv.const_cpow (Or.inl h0)).div hv fun t =>
    pos_re (by simpa using hc : 0 < (vert c t).re)

theorem shifted_cont (hx : 0 < x) (hw : w.re ≤ 1) : Continuous (shifted x w) :=
  continuous_const.mul (kerP_cont hx (by linarith : 0 < 4-w.re))

theorem shifted_eq (hx : 0 < x) (w : ℂ) (t : ℝ) :
    shifted x w (t-w.im) = (x:ℂ)^vert 4 t / (vert 4 t-w) := by
  have he : vert (4-w.re) (t-w.im) = vert 4 t-w := by
    apply Complex.ext <;> simp
  rw [shifted,kerP,he,← mul_div_assoc,← Complex.cpow_add _ _
    (Complex.ofReal_ne_zero.mpr hx.ne'),add_sub_cancel]

theorem pole_cont (hx : 0 < x) (hw : w.re ≤ 1) (b : ℂ) :
    Continuous (fun t => intg (poleTerm b w) x (vert 4 t)) := by
  have hv : Continuous (vert 4) := by unfold vert; fun_prop
  have hg : Continuous (fun t => b/(vert 4 t-w)) :=
    (continuous_const (y := b)).div (hv.sub (continuous_const (y := w))) (fun t =>
      pos_re (by rw [Complex.sub_re,vert_re]; linarith : 0 < (vert 4 t - w).re))
  exact (hg.mul (hv.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).div hv
      (fun t => pos_re (by simp : 0 < (vert 4 t).re))

theorem pole_cut (hx : 0 < x) (hw : w.re ≤ 1) (hw0 : w ≠ 0) (b : ℂ) (T : ℝ) :
    cut (poleTerm b w) x T =
      b/w * (shiftedK x T w - perronKernel x 4 T) := by
  have he : (fun t => intg (poleTerm b w) x (vert 4 t)) =
      fun t => b/w * (shifted x w (t-w.im) - kerP x 4 t) := by
    funext t
    have h1 := pos_re (by simp : 0 < (vert 4 t).re)
    have h2 := pos_re (by rw [Complex.sub_re,vert_re]; linarith : 0 < (vert 4 t-w).re)
    rw [intg,poleTerm,shifted_eq hx,kerP]
    field_simp
    ring
  have hc : Continuous (fun t => shifted x w (t-w.im)) :=
    (shifted_cont hx hw).comp (continuous_id'.sub continuous_const)
  rw [cut,he,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (hc.intervalIntegrable _ _) ((kerP_cont hx (by norm_num : (0:ℝ)<4)).intervalIntegrable _ _)]
  change _ = b/w * (fac * (∫ t in (-T)..T, shifted x w (t-w.im)) -
    fac * (∫ t in (-T)..T, kerP x 4 t))
  ring

theorem end_piece {g : ℝ → ℂ} {a v : ℝ}
    (h : ∀ t, T/2 ≤ |t| → ‖g t‖ ≤ 2)
    (ha : |a| = T) (hv : 2 * |v| ≤ T) :
    ‖∫ t in (a-v)..a, g t‖ ≤ 2 * |v| := by
  have hh : ∀ t ∈ uIoc (a-v) a, ‖g t‖ ≤ 2 := by
    intro t ht
    apply h
    have h1 := abs_le.mp (show |v| ≤ T/2 by linarith)
    simp only [uIoc] at ht
    rw [mem_Ioc,min_lt_iff,le_max_iff] at ht
    rcases le_total 0 a with h3|h3
    · rw [abs_of_nonneg h3] at ha
      rcases ht.1 with h4|h4 <;> linarith [le_abs_self t]
    · rw [abs_of_nonpos h3] at ha
      rcases ht.2 with h4|h4 <;> linarith [neg_le_abs t]
  simpa only [sub_sub_cancel] using intervalIntegral.norm_integral_le_of_norm_le_const hh

theorem translate_cut {g : ℝ → ℂ} {v : ℝ} (hT : 0 < T)
    (hg : Continuous g) (h : ∀ t, T/2 ≤ |t| → ‖g t‖ ≤ 2) (hv : 2 * |v| ≤ T) :
    ‖fac * (∫ t in (-T)..T, g (t-v)) - fac * (∫ t in (-T)..T, g t)‖ ≤ 4*|v| := by
  rw [← mul_sub,norm_mul,intervalIntegral.integral_comp_sub_right]
  refine (mul_le_of_le_one_left (norm_nonneg _) fac_le).trans ?_
  have he : (∫ t in (-T-v)..T-v, g t) - (∫ t in (-T)..T, g t) =
      (∫ t in (-T-v)..(-T), g t) - ∫ t in (T-v)..T, g t := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable (-T-v) (-T)) (hg.intervalIntegrable (-T) T)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg.intervalIntegrable (-T-v) (T-v)) (hg.intervalIntegrable (T-v) T)
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [h1,h2])
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hl := end_piece h (show |-T| = T by rw [abs_neg,abs_of_pos hT]) hv
  have hr := end_piece h (abs_of_pos hT) hv
  linarith

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

open AnalyticNumberTheory.DirichletSeries

variable {w : ℂ} {x T : ℝ}

theorem x_four (hx : 0 < x) (w : ℂ) :
    x^w.re * x^(4-w.re) = x^(4:ℕ) := by
  rw [← Real.rpow_add hx, add_sub_cancel]
  norm_num

theorem shifted_end (hx : 0 < x) (hT : x^(4:ℕ) ≤ T) (w : ℂ) (t : ℝ)
    (ht : T/2 ≤ |t|) : ‖shifted x w t‖ ≤ 2 := by
  have hn : T/2 ≤ ‖vert (4-w.re) t‖ := ht.trans (by
    simpa using Complex.abs_im_le_norm (vert (4-w.re) t))
  have hp : 0 < T := lt_of_lt_of_le (by positivity) hT
  rw [shifted,kerP,norm_mul,norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.norm_cpow_eq_rpow_re_of_pos hx,vert_re,← mul_div_assoc,x_four hx,
    div_le_iff₀ ((half_pos hp).trans_le hn)]
  linarith

theorem perron_near (hx : 2 ≤ x) (hT : x^(4:ℕ) ≤ T)
    (hw : w.re ≤ 1) :
    ‖(x:ℂ)^w * perronKernel x (4-w.re) T - (x:ℂ)^w‖ ≤ 1 := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hl : 1 ≤ Real.pi * Real.log x := by
    have hlg : 1/2 ≤ Real.log x := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (show (0:ℝ) < 2 by norm_num) hx]
    have hp : 3 ≤ Real.pi := Real.pi_gt_three.le
    linarith [mul_le_mul hp hlg (by norm_num) Real.pi_pos.le]
  rw [← mul_sub_one,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  refine (mul_le_mul_of_nonneg_left (norm_perronKernel_gt_one_sub_one_le
    (by linarith : 1 < x) (by linarith : 0 < 4-w.re) hT0) (by positivity)).trans ?_
  rw [← mul_div_assoc,x_four hx0,div_le_iff₀ (by
    have := Real.log_pos (by linarith : 1 < x)
    positivity),one_mul]
  linarith [mul_le_mul_of_nonneg_right hl hT0.le]

theorem perron_le (hx : 2 ≤ x) (hT : x^(4:ℕ) ≤ T) :
    ‖perronKernel x 4 T‖ ≤ 2 := by
  have h := perron_near hx hT (w := 0) (by simp)
  simp only [Complex.cpow_zero,one_mul,Complex.zero_re,sub_zero] at h
  exact (norm_le_norm_sub_add _ 1).trans (by rw [norm_one]; linarith)

theorem pole_err (hx : 2 ≤ x) (hT : x^(4:ℕ) ≤ T)
    (hw : w.re ≤ 1) (hw0 : w ≠ 0) (ht : 2*|w.im| ≤ T) (b : ℂ) :
    ‖cut (poleTerm b w) x T - b * (x:ℂ)^w / w‖ ≤
      ‖b/w‖ * (4*|w.im|+3) := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := translate_cut hT0 (shifted_cont hx0 hw) (shifted_end hx0 hT w) ht
  have he : fac * (∫ t in (-T)..T, shifted x w t) =
      (x:ℂ)^w * perronKernel x (4-w.re) T := by
    unfold shifted
    rw [intervalIntegral.integral_const_mul]
    exact mul_left_comm _ _ _
  rw [he] at h1
  have h2 : ‖shiftedK x T w - (x:ℂ)^w‖ ≤ 4*|w.im|+1 :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1 (perron_near hx hT hw))
  rw [pole_cut hx0 hw hw0, show b * (x:ℂ)^w / w = b/w * (x:ℂ)^w by ring,
    ← mul_sub,norm_mul,sub_right_comm]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  linarith [perron_le hx hT]

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

open AnalyticNumberTheory.DirichletSeries
variable {H F Z : ℂ → ℂ} {S : Finset ℂ} {θ : ℝ}

theorem separate (c : ℕ → ℂ) (b : ℂ → ℂ) (hθ : θ < 1/4)
    (hS : ∀ s ∈ S, s.re ≤ 1) (hg : good F Z H θ)
    (hser : ∀ s : ℂ, s.re = 4 →
      LSeries c s = ld H s + ∑ w ∈ S, b w / (s-w)) {x : ℝ} (hx : 0 < x) (T : ℝ) :
    dirichletContourIntegral c x 4 T = cut (ld H) x T + ∑ w ∈ S, cut (poleTerm (b w) w) x T := by
  have hv : Continuous (vert 4) := by unfold vert; fun_prop
  have hd : Continuous (fun t => ld H (vert 4 t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have h := (hg (vert 4 t) (by rw [vert_re]; linarith)).2.2
    exact (h.1.deriv.div h.1 h.2.1).neg.continuousAt.comp (f := vert 4) hv.continuousAt
  have hi : Continuous (fun t => intg (ld H) x (vert 4 t)) :=
    (hd.mul (hv.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')))).div hv
      (fun t => pos_re (by simp : 0 < (vert 4 t).re))
  let p := fun w t => intg (poleTerm (b w) w) x (vert 4 t)
  have hcp : ∀ w ∈ S, Continuous (p w) := fun w hw => pole_cont hx (hS w hw) _
  have hsum : Continuous (fun t => ∑ w ∈ S, p w t) :=
    continuous_finsetSum _ hcp
  have he : (fun t => LSeries c (vert 4 t) * (x:ℂ)^vert 4 t / vert 4 t) =
      fun t => intg (ld H) x (vert 4 t) + ∑ w ∈ S, p w t := by
    funext t
    rw [hser _ (vert_re _ _),add_mul,add_div,Finset.sum_mul,Finset.sum_div]
    rfl
  change fac * (∫ t in (-T)..T, LSeries c (vert 4 t) * (x:ℂ)^vert 4 t / vert 4 t) = _
  rw [he, intervalIntegral.integral_add (hi.intervalIntegrable _ _) (hsum.intervalIntegrable _ _),
    intervalIntegral.integral_finsetSum (f := p) (fun w hw => (hcp w hw).intervalIntegrable _ _),
    mul_add, Finset.mul_sum]
  rfl

theorem mid_large {N : ℕ} (h : 2 ≤ N) :
    2 ≤ mid N ∧ (mid N)^4 ≤ heightN N ∧ (N:ℝ) ≤ heightN N := by
  have h1 : 2 ≤ (N:ℝ) := by exact_mod_cast h
  have h2 : 1 ≤ 2*(N:ℝ) := by linarith
  have h3 : 2*(N:ℝ) ≤ (2*(N:ℝ))^8 := le_self_pow₀ h2 (by decide)
  unfold mid heightN
  exact ⟨by linarith,(pow_le_pow_left₀ (by positivity) (by linarith : (N:ℝ)+1/2 ≤ 2*N) 4).trans
    (pow_le_pow_right₀ h2 (by decide : 4 ≤ 8)), by linarith⟩

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

open Asymptotics

def scale (θ : ℝ) (N : ℕ) := (N:ℝ)^(2*θ)

theorem bounded_o {θ E : ℝ} (hθ : 0 < θ) {f : ℕ → ℂ} (h : ∀ᶠ N in atTop, ‖f N‖ ≤ E) :
    f =o[atTop] scale θ := by
  have ht : Tendsto (scale θ) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 2*θ)).comp tendsto_natCast_atTop_atTop
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [h,ht.eventually (eventually_ge_atTop (E/ε))] with N h1 h2
  exact h1.trans ((div_le_iff₀' he).mp (h2.trans (le_abs_self (scale θ N))))

theorem log_o {θ C : ℝ} (hθ : 0 < θ) (hC : 0 < C) {f : ℕ → ℂ}
    (h : ∀ N : ℕ, 2 ≤ N → ‖f N‖ ≤ C*(N:ℝ)^θ*(Real.log (2*(N:ℝ)))^3) :
    f =o[atTop] scale θ := by
  have h2 : Tendsto (fun N : ℕ => 2*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have ho := (isLittleO_log_rpow_rpow_atTop (3:ℝ) hθ).comp_tendsto h2
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [eventually_ge_atTop 2, ho.def (show 0 < ε/(C * 2^θ) by positivity)] with N hN hq
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2 : 4 ≤ 2*(N:ℝ) := by linarith [show 2 ≤ (N:ℝ) by exact_mod_cast hN]
  have hL := log_ge h2
  have hL0 : 0 ≤ Real.log (2*(N:ℝ)) := by linarith
  change ‖Real.log (2*(N:ℝ)) ^ (3:ℝ)‖ ≤ ε/(C*2^θ) * ‖(2*(N:ℝ))^θ‖ at hq
  norm_num [Real.norm_eq_abs,abs_of_nonneg hL0,abs_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 2*(N:ℝ)) θ)] at hq
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hN0.le] at hq
  refine (h _ hN).trans ((mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ C*(N:ℝ)^θ)).trans ?_)
  rw [scale,Real.norm_of_nonneg (by positivity),two_mul,Real.rpow_add hN0]
  exact le_of_eq (by field_simp)

theorem near_one {w : ℂ} (hw : 0 < w.re) :
    Tendsto (fun N : ℕ => (((1 + (1/2:ℝ) / N : ℝ) : ℂ)^w) - 1) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 1+(1/2:ℝ)/N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (1/2:ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 : Tendsto (fun N : ℕ => ((1+(1/2:ℝ)/N : ℝ):ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,Complex.ofReal_one] using Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have h3 := (Complex.continuousAt_cpow_const_of_re_pos
    (Or.inl (by simp : 0 ≤ (1:ℂ).re)) hw).tendsto.comp h2
  simpa [Function.comp_def] using h3.sub_const 1

theorem shift_o {w : ℂ} {θ : ℝ} (hw : 0 < w.re) (hs : w.re ≤ 2*θ) :
    (fun N : ℕ => (mid N:ℂ)^w - (N:ℂ)^w) =o[atTop] scale θ := by
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [eventually_ge_atTop 1,(near_one hw).norm.eventually
    (gt_mem_nhds (show ‖(0:ℂ)‖ < ε by simpa))] with N hN h1
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  let y : ℝ := 1 + (1/2:ℝ)/N
  have hm : mid N = (N:ℝ) * y := by
    unfold y mid
    field_simp
  have hh : ‖(y:ℂ)^w-1‖ < ε := h1
  have h2 := Complex.mul_cpow_ofReal_nonneg hp.le (show 0 ≤ y by unfold y; positivity) w
  rw [hm,Complex.ofReal_mul,h2,Complex.ofReal_natCast,← mul_sub_one,norm_mul,
      Complex.norm_natCast_cpow_of_pos (by omega : 0 < N),mul_comm]
  exact mul_le_mul hh.le ((Real.rpow_le_rpow_of_exponent_le hn hs).trans
    (le_abs_self _)) (by positivity) he.le

theorem below_o {w : ℂ} {θ : ℝ} (hs : w.re < 2*θ) :
    (fun N : ℕ => (N:ℂ)^w) =o[atTop] scale θ := by
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 2*θ-w.re)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply IsLittleO.of_bound
  intro ε he
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop (1/ε))] with N hN h1
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  change 1/ε ≤ (N:ℝ)^(2*θ-w.re) at h1
  rw [Real.rpow_sub hp] at h1
  rw [Complex.norm_natCast_cpow_of_pos hN,scale,Real.norm_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ he (by positivity),one_mul] at h1
  simpa only [mul_comm ε] using h1

end
end BHFive


namespace BHFive
noncomputable section
open Filter Topology Set Metric MeasureTheory VariationBI BNSeven
open scoped Classical

open Asymptotics AnalyticNumberTheory.DirichletSeries

theorem one_pole {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1/4)
    {w : ℂ} (hw : θ < w.re) (hw2 : w.re ≤ 2*θ) (b : ℂ) :
    (fun N : ℕ => cut (poleTerm b w) (mid N) (heightN N) -
      if w.re = 2*θ then b*(N:ℂ)^w/w else 0) =o[atTop] scale θ := by
  have hw1 : w.re ≤ 1 := by linarith
  have hw0 := pos_re (hθ.trans hw)
  have hu : (fun N : ℕ => cut (poleTerm b w) (mid N) (heightN N) -
      b*(mid N:ℂ)^w/w) =o[atTop] scale θ := by
    refine bounded_o (E := ‖b/w‖*(4*|w.im|+3)) hθ ?_
    filter_upwards [eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop
      (R := ℝ)).eventually (eventually_ge_atTop (2*|w.im|))] with N hN hN'
    obtain ⟨h1,h2,h3⟩ := mid_large hN
    exact pole_err h1 h2 hw1 hw0 (hN'.trans h3) b
  have hv : (fun N : ℕ => cut (poleTerm b w) (mid N) (heightN N) -
      b*(N:ℂ)^w/w) =o[atTop] scale θ := by
    refine (hu.add ((shift_o (hθ.trans hw) hw2).const_mul_left (b/w))).congr' ?_ .rfl
    filter_upwards with N
    ring
  by_cases he : w.re = 2*θ
  · simpa only [he,ite_true] using hv
  · refine (hv.add ((below_o (lt_of_le_of_ne hw2 he)).const_mul_left (b/w))).congr' ?_ .rfl
    filter_upwards with N
    simp only [he,ite_false]
    ring

theorem formula (c : ℕ → ℂ) (b : ℂ → ℂ)
    {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1/4)
    {F Z H : ℂ → ℂ} {S : Finset ℂ} (hS : ∀ s ∈ S, θ < s.re ∧ s.re ≤ 2*θ)
    (hg : good F Z H θ) (hc : LSeriesSummable c 4)
    (hser : ∀ s : ℂ, s.re = 4 → LSeries c s = ld H s + ∑ w ∈ S, b w / (s-w))
    (hbox : ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      box (θ + 1 / Real.log X) (1 / Real.log X) (X^8) (C * Real.log X) (ld H)) :
    (fun N : ℕ => (∑ n ∈ Finset.Icc 1 N, c n) -
      ∑ s ∈ S.filter (fun s => s.re = 2*θ), b s * (N:ℂ)^s / s) =o[atTop] scale θ := by
  obtain ⟨C,hC,hbox'⟩ := hbox
  obtain ⟨B,hB,hld⟩ := cut_ld hθ ht hC hbox'
  have hl := log_o hθ hB hld
  obtain ⟨E,_,herr⟩ := perron_error c hc
  have he : (fun N : ℕ => dirichletContourIntegral c (mid N) 4 (heightN N)
      - ∑ k ∈ Finset.Icc 1 N, c k) =o[atTop] scale θ := by
    apply bounded_o (E := E) hθ
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact herr N hN
  let A := fun w : ℂ => fun N : ℕ => cut (poleTerm (b w) w) (mid N) (heightN N) -
      if w.re = 2*θ then b w*(N:ℂ)^w/w else 0
  have hr : (∑ w ∈ S, A w) =o[atTop] scale θ :=
    IsLittleO.sum (fun w hw => one_pole hθ ht (hS w hw).1 (hS w hw).2 (b w))
  refine ((hl.add hr).sub he).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hs : ∀ w ∈ S, w.re ≤ 1 := fun w hw => by linarith [(hS w hw).2]
  have hx : 0 < mid N := by linarith [(mid_large hN).1]
  simp only [Finset.sum_apply,A,Finset.sum_sub_distrib,
    separate c b ht hs hg hser hx (heightN N),Finset.sum_filter]
  ring

end
end BHFive


open VariationBI BHFive in
theorem Conjectures.TriangleLogSaving.Bh05 : (open scoped Classical in
let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let J : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℂ → ℂ := fun P s =>
  s+s*(s-1)*(∫ x in Set.Ici (1:ℝ), J P s x)
let Z : ℂ → ℂ := fun s => if s = 1 then 1 else (s-1)*riemannZeta s
let L := fun (P : ℕ → Bool) (n : ℕ) =>
  ∑ p ∈ Finset.Icc 2 n, if P p ∧ ((Finset.Icc 1 n).filter (fun k : ℕ => p^k = n)).card > 0 then Real.log p else 0
let delta := fun P n => L P n - (ArithmeticFunction.vonMangoldt n : ℝ)
let regular := fun (P : ℕ → Bool) (θ C : ℝ) =>
  0 < θ ∧ 0 < C ∧ (∀ x : ℝ, 1 ≤ x → |A P x-x| ≤ C*x^θ) ∧
    ∀ s : ℂ, θ < s.re → MeasureTheory.IntegrableOn (J P s) (Set.Ici (1:ℝ)) ∧
      AnalyticAt ℂ (F P) s ∧ AnalyticAt ℂ Z s
let eqOrd := fun P (s : ℂ) => analyticOrderAt (F P) s = analyticOrderAt Z s
let coeff := fun P (s : ℂ) =>
  ((analyticOrderAt Z s).toNat : ℂ) - ((analyticOrderAt (F P) s).toNat : ℂ)
∀ (P : ℕ → Bool) (θ C : ℝ), θ < 1/4 → regular P θ C →
  ∀ S : Finset ℂ, (∀ s : ℂ, s ∈ S ↔ θ < s.re ∧ ¬ eqOrd P s) →
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ N : ℕ, 2 ≤ N → M ≤ N →
    ‖(∑ n ∈ Finset.Icc 1 N, (delta P n : ℂ)) -
      ∑ s ∈ S.filter (fun s => s.re = 2*θ), coeff P s * (N:ℂ)^s / s‖ ≤ ε*(N:ℝ)^(2*θ)) := by
  classical
  dsimp only
  intro P θ C ht hreg S hS ε hε
  have hreg' := hreg
  obtain ⟨hθ,hC,hA,hF⟩ := hreg'
  have hs : ∀ s : ℂ, s ∈ S ↔ θ < s.re ∧
      analyticOrderAt (reg P) s ≠ analyticOrderAt zreg s := hS
  have hfin : {s : ℂ | θ < s.re ∧
      analyticOrderAt (reg P) s ≠ analyticOrderAt zreg s}.Finite :=
    S.finite_toSet.subset (fun s h => (hs s).mpr h)
  have htop : ∀ w ∈ S, θ < w.re ∧ w.re ≤ 2*θ := by
    intro w hw
    have hm := (hs w).mp hw
    refine ⟨hm.1,le_of_not_gt (fun hgt => hm.2 ?_)⟩
    have hb := Conjectures.TriangleLogSaving.Bn04
    dsimp only at hb
    exact hb P θ C ht hreg hfin w hgt
  have hs' : ∀ w ∈ S, w.re ≤ 1 := fun w hw => by linarith [(htop w hw).2]
  have hf : AnalyticOnNhd ℂ (reg P) (dom θ) := fun s h => (hF s h).2.1
  have hz : AnalyticOnNhd ℂ zreg (dom θ) := fun s h => (hF s h).2.2
  obtain ⟨H,hg⟩ := pole_cancel (by linarith : θ < 1) hf hz (by simp [reg]) (by simp [zreg]) hs
  obtain ⟨hc,hser⟩ := line P θ C hθ ht hC hA hs' hg
  obtain ⟨a,K,ha,hK,hraw⟩ := BHFive.Init.get_raw P θ C hθ ht hC hA hF
  have hbox := box_poly hθ ht ha hK hraw hs' hg
  have hsmall := formula (coeffs P) (cf (reg P) zreg) hθ ht htop hg hc hser hbox
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (hsmall.def hε)
  refine ⟨M,fun N _ hN => ?_⟩
  have h := hM N hN
  rw [scale,Real.norm_of_nonneg (by positivity)] at h
  exact h
