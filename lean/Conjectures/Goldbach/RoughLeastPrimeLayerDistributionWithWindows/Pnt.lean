import Conjectures.Goldbach.RoughLeastPrimeLayerDistributionWithWindows.Defs
import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.JBPrimeBV

noncomputable section
open Finset Filter MeasureTheory
open scoped Classical
namespace Lay

-- The maximal prime count estimate and logarithmic integral properties are from the public JBPrimeBV development.
private lemma bv_uniform : ∃ B : ℝ, 0 < B ∧ ∀ᶠ u : ℝ in atTop,
    ∀ x : ℝ, 0 ≤ x → x ≤ u → |cnt x - ChenCore.li2 x| ≤ B*u/(Real.log u)^2 := by
  obtain ⟨B,hB,h⟩ := PrimeBV.max_prime_bv_weighted (1/4:ℝ) (by norm_num) 0 2 (by norm_num)
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),h] with u hu hb
  have hm : (1:ℕ) ∈ Icc 1 ⌊u^(1/4:ℝ)⌋₊ := mem_Icc.mpr ⟨le_rfl,
    Nat.le_floor (by simpa using Real.one_le_rpow (by linarith : 1 ≤ u) (by norm_num : (0:ℝ) ≤ 1/4))⟩
  have hs := single_le_sum (f := fun q => ((q.divisors.card:ℝ)^0)*ChenCore.maxPrimeAPError u q)
    (fun q _ => mul_nonneg (by positivity) (PrimeBV.maxPrimeAPError_nonneg u q)) hm
  simp only [pow_zero,one_mul] at hs hb
  rw [show (- (2:ℝ)) = -(2:ℕ) by norm_num, Real.rpow_neg ((Real.log_pos (by linarith : 1 < u)).le),
    Real.rpow_natCast, ← div_eq_mul_inv] at hb
  intro x hx hxu
  have hc : ChenCore.primeAPCount x 1 0 = (Nat.primesLE ⌊x⌋₊).card := by
    unfold ChenCore.primeAPCount
    rw [Nat.primesLE_eq_filter_Icc_one]
    congr 1
    ext n
    have hn : Nat.mod n 1 = 0 := Nat.mod_one n
    simp [hn]
  have he := PrimeBV.abs_primeAPCount_sub_li2_le_max hx hxu (by decide : 0 < (1:ℕ)) (Nat.coprime_one_right 0)
  rw [hc,Nat.totient_one,Nat.cast_one,div_one] at he
  exact he.trans (hs.trans hb)

private lemma parts {x : ℝ} (hx : 2 ≤ x) :
    ChenCore.li2 x = x / Real.log x - 2 / Real.log 2 + ∫ s in (2:ℝ)..x, 1 / Real.log s ^ 2 := by
  rw [PrimeBV.li2_eq_integral hx]
  have hd : ∀ s ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun x => x / Real.log x) (1 / Real.log s - 1 / Real.log s ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le hx] at hs
    have hs1 : 1 < s := by linarith [hs.1]
    have h1 := (hasDerivAt_id s).div (Real.hasDerivAt_log (by linarith : s ≠ 0)) (Real.log_pos hs1).ne'
    convert h1 using 1
    · rfl
    · simp only [id]
      field_simp [(Real.log_pos hs1).ne', (show s ≠ 0 by linarith)]
  have hc1 : ContinuousOn (fun s : ℝ => 1 / Real.log s) (Set.uIcc (2 : ℝ) x) := by
    rw [Set.uIcc_of_le hx]
    simpa [one_div] using (PrimeBV.continuousOn_inv_log (a:=2) (b:=x) (by norm_num))
  have hc2 : ContinuousOn (fun s : ℝ => 1 / Real.log s ^ 2) (Set.uIcc (2 : ℝ) x) := by
    convert hc1.pow 2 using 1
    ext s
    change 1 / Real.log s ^ 2 = (1 / Real.log s)^2
    rw [div_pow,one_pow]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.sub hc2).intervalIntegrable
  rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable] at hint
  simp only [one_div] at hint ⊢
  linarith

private lemma int_bound {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    0 ≤ (∫ s in a..b, 1 / Real.log s ^ 2) ∧
    (∫ s in a..b, 1 / Real.log s ^ 2) ≤ (b-a)/Real.log a^2 := by
  have hc : ContinuousOn (fun s : ℝ => 1 / Real.log s ^ 2) (Set.Icc a b) := by
    intro s hs
    have h : 1 < s := by linarith [hs.1]
    exact (continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2)
      (pow_ne_zero 2 (Real.log_pos h).ne')).continuousWithinAt
  refine ⟨intervalIntegral.integral_nonneg hab (fun s hs => by positivity),?_⟩
  have hi : IntervalIntegrable (fun s : ℝ => 1 / Real.log s ^ 2) volume a b := hc.intervalIntegrable_of_Icc hab
  calc
    _ ≤ ∫ _s in a..b, 1 / Real.log a ^ 2 := by
      apply intervalIntegral.integral_mono_on hab hi intervalIntegrable_const
      intro s hs
      apply one_div_le_one_div_of_le (sq_pos_of_pos (Real.log_pos (by linarith : 1 < a)))
      have h := Real.log_le_log (by linarith : 0 < a) hs.1
      have hp := Real.log_pos (by linarith : 1 < a)
      gcongr
    _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring

private lemma sqlog : ∀ᶠ u : ℝ in atTop, Real.sqrt u ≤ u / Real.log u^2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (s:=1/2) 2 (by norm_num)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [h,eventually_ge_atTop (4:ℝ)] with u hu h4
  have hp : 0 < Real.log u := Real.log_pos (by linarith)
  norm_cast at hu
  have hu' : ‖(Real.log u)^2‖ ≤ 1 * ‖u^(1/2:ℝ)‖ := by exact_mod_cast hu
  rw [← Real.sqrt_eq_rpow] at hu'
  clear hu
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log u)),abs_of_nonneg (Real.sqrt_nonneg u)] at hu'
  apply (le_div_iff₀ (sq_pos_of_pos hp)).2
  nlinarith [Real.sq_sqrt (by linarith : 0 ≤ u), mul_le_mul_of_nonneg_left hu' (Real.sqrt_nonneg u)]

private lemma li_uniform : ∃ K : ℝ, 0 < K ∧ ∀ᶠ u : ℝ in atTop,
    ∀ x : ℝ, 0 ≤ x → x ≤ u → |ChenCore.li2 x - x/Real.log u| ≤ K*u/Real.log u^2 := by
  let c : ℝ := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  refine ⟨1/c + 2/c + 1/c^2 + 10, by positivity, ?_⟩
  filter_upwards [sqlog,eventually_ge_atTop (4:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1] with u hs hu hl
  have hu0 : 0 < u := by linarith
  have hl0 : 0 < Real.log u := by linarith
  let E := u/Real.log u^2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hr : 2 ≤ Real.sqrt u := by nlinarith [Real.sq_sqrt hu0.le,Real.sqrt_nonneg u]
  have h2E : 2 ≤ E := hr.trans hs
  intro x hx hxu
  by_cases hxsmall : x ≤ Real.sqrt u
  · have ha := PrimeBV.li2_le_div_log_two hx
    have hb := PrimeBV.li2_nonneg x
    have hxE := hxsmall.trans hs
    have he : x / Real.log u ≤ E := by
      calc
        _ ≤ x / 1 := div_le_div_of_nonneg_left hx (by norm_num) hl
        _ ≤ E := by simpa using hxE
    have hcE : x / c ≤ E / c := div_le_div_of_nonneg_right hxE hc.le
    rw [abs_le]
    change -( (1/c + 2/c + 1/c^2 + 10) * u / Real.log u^2) ≤ _ ∧ _ ≤ _
    have hrewrite : (1/c + 2/c + 1/c^2 + 10)*u/Real.log u^2 =
        E/c + 2*(E/c) + E/c^2 + 10*E := by dsimp [E]; ring
    rw [hrewrite]
    change ChenCore.li2 x ≤ x/c at ha
    dsimp [c,E] at *
    constructor <;> linarith [div_nonneg hE hc.le,div_nonneg hE (sq_nonneg (Real.log 2)), div_nonneg hx hl0.le, div_nonneg (by norm_num : (0:ℝ) ≤ 2) hc.le]
  · have hh : Real.sqrt u ≤ x := le_of_not_ge hxsmall
    have hx2 := hr.trans hh
    have hx0 : 0 < x := by linarith
    have hlogx : Real.log u / 2 ≤ Real.log x := by
      rw [← Real.log_sqrt hu0.le]
      exact Real.log_le_log (by positivity) hh
    have hlogx0 : 0 < Real.log x := Real.log_pos (by linarith)
    have hlogle := Real.log_le_log hx0 hxu
    have hdiff : 0 ≤ x/Real.log x - x/Real.log u := by
      exact sub_nonneg.mpr (div_le_div_of_nonneg_left hx hlogx0 hlogle)
    have hratio := Real.log_le_sub_one_of_pos (div_pos hu0 hx0)
    rw [Real.log_div hu0.ne' hx0.ne'] at hratio
    have hmul := (le_div_iff₀ hx0).mp (show Real.log u - Real.log x + 1 ≤ u/x by linarith)
    have hdelta : x/Real.log x - x/Real.log u ≤ 2*E := by
      dsimp [E]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (sq_pos_of_pos hl0)).2
      have hiden : (x/Real.log x-x/Real.log u)*Real.log u^2 =
          x*(Real.log u-Real.log x)*(Real.log u/Real.log x) := by
        field_simp [hl0.ne',hlogx0.ne']
      rw [hiden]
      have hrat : Real.log u/Real.log x ≤ 2 := (div_le_iff₀ hlogx0).2 (by linarith)
      have hh' : 0 ≤ x*(Real.log u-Real.log x) := mul_nonneg hx (sub_nonneg.mpr hlogle)
      have hmul' : x*(Real.log u-Real.log x) ≤ u := by nlinarith
      calc
        _ ≤ x*(Real.log u-Real.log x)*2 := mul_le_mul_of_nonneg_left hrat hh'
        _ ≤ _ := by linarith
    have hi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
        IntervalIntegrable (fun s : ℝ => 1/Real.log s^2) volume a b := by
      apply ContinuousOn.intervalIntegrable_of_Icc hab
      intro s hs
      exact (continuousAt_const.div ((Real.continuousAt_log (by linarith [hs.1])).pow 2)
        (pow_ne_zero 2 (Real.log_pos (by linarith [hs.1])).ne')).continuousWithinAt
    obtain ⟨h1,h1'⟩ := int_bound (a:=2) (b:=Real.sqrt u) (by norm_num) hr
    obtain ⟨h2,h2'⟩ := int_bound hr hh
    have h1b : (∫ s in (2:ℝ)..Real.sqrt u, 1/Real.log s^2) ≤ E/c^2 :=
      h1'.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg c))
    have h2b : (∫ s in Real.sqrt u..x, 1/Real.log s^2) ≤ 4*E := by
      apply h2'.trans
      rw [Real.log_sqrt hu0.le]
      dsimp [E]
      have heq : (Real.log u/2)^2 = Real.log u^2/4 := by ring
      rw [heq,div_div_eq_mul_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.sqrt_nonneg u]) (sq_nonneg _)
    rw [parts hx2, ← intervalIntegral.integral_add_adjacent_intervals (hi 2 _ (by norm_num) hr) (hi _ _ hr hh)]
    rw [abs_le]
    have hrewrite : (1/c + 2/c + 1/c^2 + 10)*u/Real.log u^2 =
        E/c + 2*(E/c) + E/c^2 + 10*E := by dsimp [E]; ring
    rw [hrewrite]
    have hc' : 2/c ≤ E/c := div_le_div_of_nonneg_right h2E hc.le
    dsimp [c,E] at *
    constructor <;> linarith [div_nonneg hE hc.le,div_nonneg hE (sq_nonneg (Real.log 2)), div_nonneg hx hl0.le, div_nonneg (by norm_num : (0:ℝ) ≤ 2) hc.le]

theorem uniform_pi : ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℕ in atTop, 2 ≤ N →
    ∀ u : ℝ, L N / 4 ≤ Real.log u → 1 ≤ u →
    cnt u ≤ C * u / L N ∧ ∀ t ∈ I, |cnt (t*u) - t*u / Real.log u| ≤ C * u / L N^2 := by
  obtain ⟨B,hB,hb⟩ := bv_uniform
  obtain ⟨K,hK,hk⟩ := li_uniform
  obtain ⟨U,hU⟩ := eventually_atTop.1 (hb.and hk)
  let T := max U (Real.exp 1)
  have hT : 0 < T := lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)
  have hT1 : 1 ≤ T := (Real.one_le_exp (by norm_num)).trans (le_max_right _ _)
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (max 4 (4 * Real.log T))
  refine ⟨16*(B+K)+4, by linarith, ?_⟩
  filter_upwards [hL] with N hn hN u hu hu1
  have hLN : 4 ≤ L N := le_trans (le_max_left _ _) hn
  have hLN0 : 0 < L N := by linarith
  have hl : 1 ≤ Real.log u := by linarith
  have hl0 : 0 < Real.log u := by linarith
  have huT : T ≤ u := (Real.log_le_log_iff hT (by linarith)).mp (by
    have hh := le_trans (le_max_right (4:ℝ) (4*Real.log T)) hn
    change 4*Real.log T ≤ L N at hh
    linarith)
  obtain ⟨hb',hk'⟩ := hU u ((le_max_left _ _).trans huT)
  have he (x : ℝ) (hx : 0 ≤ x) (hxu : x ≤ u) :
      |cnt x - x/Real.log u| ≤ (B+K)*u/Real.log u^2 := by
    calc
      _ = |(cnt x-ChenCore.li2 x)+(ChenCore.li2 x-x/Real.log u)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ B*u/Real.log u^2 + K*u/Real.log u^2 := add_le_add (hb' x hx hxu) (hk' x hx hxu)
      _ = _ := by ring
  have hu0 : 0 ≤ u := by linarith
  have hcoef : 0 ≤ (B+K)*u := by positivity
  have hden : (L N/4)^2 ≤ Real.log u^2 := by gcongr
  have hbound : (B+K)*u/Real.log u^2 ≤ (16*(B+K))*u/L N^2 := by
    calc
      _ ≤ (B+K)*u/(L N/4)^2 := div_le_div_of_nonneg_left hcoef (by positivity) hden
      _ = _ := by ring
  refine ⟨?_,?_⟩
  · have hh := (abs_le.mp (he u hu0 le_rfl)).2
    have h1 : u/Real.log u ≤ 4*u/L N := by
      calc
        _ ≤ u/(L N/4) := div_le_div_of_nonneg_left hu0 (by positivity) hu
        _ = _ := by ring
    have h2 : (16*(B+K))*u/L N^2 ≤ (16*(B+K))*u/L N := by
      apply div_le_div_of_nonneg_left (by positivity) hLN0
      nlinarith
    calc
      cnt u ≤ u/Real.log u + (B+K)*u/Real.log u^2 := by linarith
      _ ≤ 4*u/L N + (16*(B+K))*u/L N := add_le_add h1 (hbound.trans h2)
      _ = _ := by ring
  · intro t ht
    have ht' : t ∈ Set.Icc (0:ℝ) 1 := ht
    exact (he _ (mul_nonneg ht'.1 hu0) (by nlinarith [mul_le_mul_of_nonneg_right ht'.2 hu0])).trans
      (hbound.trans (div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)))

end Lay
