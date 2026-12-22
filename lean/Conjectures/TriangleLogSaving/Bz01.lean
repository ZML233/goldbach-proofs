import Mathlib
import Conjectures.TriangleLogSaving.N05dV2
import Conjectures.TriangleLogSaving.N04cV2.Sec3
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.EmberEdisonNumberTheory.FrontierTwistedMangoldtInteger.Goldbach.TwistedMangoldtContour
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowSpectralAssembly
import Conjectures.Goldbach.AlpogeWangPrimeBoxStepWindowMeanSquare.StepWindowAdditiveTransfer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.SN1V2
import Conjectures.Goldbach.ZetaZeroCountExplicit

/-
PCC/AH BZ01. We use the verified N05dV2 band, the SN1V2 windows,
and the estimates on zero counts and derivatives in N04cV2. The short
twisted prime sums are obtained as in our work on N05c. For two comparable
windows, factor out their central frequencies. The product on the triangle
edge has a remaining phase involving log(n*(N-n)/X^2). Its variation is
controlled by the cancellation of the two zero sums. The error in replacing
the inner discrete sum by its primitive is handled separately by Abel summation.
-/

/- Window geometry and the absolute sum needed for the near pairs in BZ01.
   The analytic bound on a single pair is a hypothesis of the last lemma. -/

namespace BZ01
open Real Finset

/-- The final window may be shorter than the others. -/
structure Grid (A B R : ℝ) (W : ℕ) (t : ℕ → ℝ) : Prop where
  pos : 0 < A
  large : 1 ≤ R
  small : R ≤ √A
  first : t 0 = A
  last : t W = B
  step : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + R*√(t i))

variable {A B R : ℝ} {W H : ℕ} {t : ℕ → ℝ}

lemma rising (g : Grid A B R W t) {i j : ℕ} (h : i ≤ j) (h' : j ≤ W) :
    t i ≤ t j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (g.step j (by omega)).1.le

lemma left_le (g : Grid A B R W t) {i : ℕ} (hi : i ≤ W) : A ≤ t i := by
  simpa only [g.first] using rising g (Nat.zero_le i) hi

lemma sqrt_step (g : Grid A B R W t) {i : ℕ} (hi : i < W) :
    √(t (i+1)) ≤ √(t i)+R := by
  have hp := g.pos.trans_le (left_le g hi.le)
  have hr : 0 < R := by linarith [g.large]
  have hm := (g.step i hi).2.le.trans (min_le_right _ _)
  exact sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_sqrt hp.le, mul_nonneg hr.le (sqrt_nonneg (t i))]⟩

lemma sqrt_gap (g : Grid A B R W t) {i : ℕ} (hi : i+1 < W) :
    √(t i) + R/3 ≤ √(t (i+1)) := by
  have ha := left_le g (by omega : i ≤ W)
  have hp := g.pos.trans_le ha
  have hr : 0 < R := by linarith [g.large]
  have hl := g.small.trans (sqrt_le_sqrt ha)
  have hlt : t (i+1) < B := by
    rw [← g.last]
    exact (g.step _ hi).1.trans_le (rising g (by omega) le_rfl)
  have he : t (i+1) = t i + R*√(t i) := by
    have hm := (g.step i (by omega)).2
    rw [hm] at hlt
    refine hm.trans (min_eq_right ?_)
    by_contra! h
    rw [min_eq_left h.le] at hlt
    exact lt_irrefl _ hlt
  rw [he]
  apply (le_sqrt (by positivity) (by positivity)).mpr
  nlinarith [sq_sqrt hp.le,mul_le_mul_of_nonneg_left hl hr.le]

lemma grid_size (g : Grid A B R W t) :
    (W:ℝ) ≤ 1+3*√B := by
  have hr (i : ℕ) (hi : i < W) : (i:ℝ)/3 ≤ √(t i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      push_cast
      linarith [ih (by omega),sqrt_gap g hi,g.large]
  by_cases h : W = 0
  · rw [h,Nat.cast_zero]
    linarith [sqrt_nonneg B]
  have h₀ := (hr (W-1) (by omega)).trans (sqrt_le_sqrt (rising g (Nat.sub_le W 1) le_rfl))
  rw [g.last,Nat.cast_sub (by omega : 1 ≤ W),Nat.cast_one] at h₀
  linarith

lemma sqrt_shift (g : Grid A B R W t) {i j : ℕ} (h : i ≤ j) (hj : j ≤ W) :
    √(t j) ≤ √(t i)+((j:ℝ)-i)*R := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    push_cast
    linarith [sqrt_step g (by omega : j < W),ih (by omega)]

lemma near_upper (g : Grid A B R W t) (hh : (H:ℝ)*R ≤ √A)
    {i j : ℕ} (hi : i < W) (hj : j < W) (hd : Nat.dist i j ≤ H) :
    t i ≤ 4*t j := by
  rcases le_total i j with h | h
  · linarith [rising g h hj.le,g.pos,left_le g hj.le]
  have ha := left_le g hj.le
  have hb := left_le g hi.le
  have hsub : (i:ℝ) - j ≤ H := by
    unfold Nat.dist at hd
    have hv : i ≤ H+j := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast hv)
  have hr : 0 ≤ R := by linarith [g.large]
  have hq : √(t i) ≤ 2*√(t j) := by
    linarith only [sqrt_shift g h hi.le, mul_le_mul_of_nonneg_right hsub hr,hh,sqrt_le_sqrt ha]
  have hs := pow_le_pow_left₀ (sqrt_nonneg _) hq 2
  rw [sq_sqrt (g.pos.le.trans hb),mul_pow,sq_sqrt (g.pos.le.trans ha)] at hs
  linarith

def nearPairs (W H : ℕ) :=
  (range W ×ˢ range W).filter fun ij => Nat.dist ij.1 ij.2 ≤ H

lemma near_card (W H : ℕ) : (nearPairs W H).card ≤ W*(2*H+1) := by
  have hb : nearPairs W H ⊆ (range W).biUnion
      (fun i => ({i} : Finset ℕ) ×ˢ Icc (i-H) (i+H)) := by
    intro p hp
    obtain ⟨⟨hi,_⟩,hd⟩ := (show (p.1 ∈ range W ∧ p.2 ∈ range W) ∧ Nat.dist p.1 p.2 ≤ H
      from by simpa only [nearPairs,mem_filter,mem_product] using hp)
    unfold Nat.dist at hd
    exact mem_biUnion.mpr ⟨p.1,hi,mem_product.mpr ⟨mem_singleton_self _,mem_Icc.mpr (by omega)⟩⟩
  refine (card_le_card hb).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _i ∈ range W, (2*H+1) := by
      refine sum_le_sum fun i _ => ?_
      rw [card_product,card_singleton,one_mul,Nat.card_Icc]
      omega
    _ = W*(2*H+1) := by simp

lemma sum_near (g : Grid A B R W t) {M : ℝ} (hm : 0 ≤ M) (E : ℕ → ℕ → ℂ)
    (hone : ∀ i < W, ∀ j < W, Nat.dist i j ≤ H → ‖E i j‖ ≤ M) :
    (∑ ij ∈ nearPairs W H, ‖E ij.1 ij.2‖) ≤ (1+3*√B)*(2*(H:ℝ)+1)*M := by
  refine (sum_le_card_nsmul _ _ M (fun ij hij => ?_)).trans ?_
  · obtain ⟨hi,hd⟩ := mem_filter.mp hij
    exact hone _ (mem_range.mp (mem_product.mp hi).1) _ (mem_range.mp (mem_product.mp hi).2) hd
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hm
  have hc : ((nearPairs W H).card:ℝ) ≤ (W:ℝ)*(2*H+1) := by exact_mod_cast near_card W H
  exact hc.trans (mul_le_mul_of_nonneg_right (grid_size g) (by positivity))

end BZ01

namespace BZ01
open Real Filter Finset

lemma log_ten {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, log n^10 ≤ c * (n:ℝ)^(1/20:ℝ) := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := (isLittleO_log_rpow_rpow_atTop 10 (by norm_num : (0:ℝ) < 1/20)).bound hc
  filter_upwards [hn.eventually hs, eventually_ge_atTop 1] with n h h₁
  have h₂ : 0 ≤ log n := log_nonneg (by exact_mod_cast h₁)
  norm_num [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ log n^10),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) n) _)] at h
  simpa only [abs_of_nonneg h₂] using h

/- A uniform bound for just the comparable window pairs suffices.
    In particular the constant here may not depend on the pair. -/
set_option maxHeartbeats 950000 in
theorem close_near {C ε : ℝ} (hc : 0 < C) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {W : ℕ} {t : ℕ → ℝ} {B : ℝ},
    Grid ((n:ℝ)^(1/4:ℝ)) B (log n^2) W t → B ≤ √n →
    ∀ E : ℕ → ℕ → ℂ,
    (∀ i < W, ∀ j < W, t i ≤ 4*t j → t j ≤ 4*t i →
      ‖E i j‖ ≤ C*(n:ℝ)^(3/5:ℝ)*log n^13) →
    (∑ ij ∈ nearPairs W ⌊(n:ℝ)^(1/10:ℝ)⌋₊, ‖E ij.1 ij.2‖) ≤
      ε*(n:ℝ)*log n^3 := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hs := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/40)).bound
    (by norm_num : (0:ℝ)<1)
  filter_upwards [log_ten (show 0 < ε/(12*C) by positivity),hn.eventually hs,
    eventually_ge_atTop 1] with n h₁ h₂ h₃
  intro W t B g hb E hp
  have h₄ : 1 ≤ (n:ℝ) := by exact_mod_cast h₃
  have h₀ : 0 < (n:ℝ) := by linarith
  have hl := log_nonneg h₄
  let H := ⌊(n:ℝ)^(1/10:ℝ)⌋₊
  have hh : (H:ℝ) ≤ (n:ℝ)^(1/10:ℝ) := Nat.floor_le (by positivity)
  have hh' : (H:ℝ)*log n^2 ≤ √((n:ℝ)^(1/4:ℝ)) := by
    norm_num [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log n)),
      abs_of_nonneg (Real.rpow_nonneg h₀.le _)] at h₂
    have h₂' : log n^2 ≤ (n:ℝ)^(1/40:ℝ) := h₂
    refine (mul_le_mul hh h₂' (sq_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add h₀,Real.sqrt_eq_rpow,← Real.rpow_mul h₀.le]
    norm_num
  have hc₁ : 1+3*√B ≤ 4*(n:ℝ)^(1/4:ℝ) := by
    have h : √(√n) = (n:ℝ)^(1/4:ℝ) := by
      rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul h₀.le]
      norm_num
    linarith only [sqrt_le_sqrt hb,h,one_le_rpow h₄ (by norm_num : (0:ℝ)≤1/4)]
  have hc₂ : 2*(H:ℝ)+1 ≤ 3*(n:ℝ)^(1/10:ℝ) := by
    linarith only [hh,one_le_rpow h₄ (by norm_num : (0:ℝ)≤1/10)]
  have hsum := sum_near (H:=H) g (show 0 ≤ C*(n:ℝ)^(3/5:ℝ)*log n^13 by positivity)
    E (fun i hi j hj hd => hp i hi j hj (near_upper g hh' hi hj hd)
      (near_upper g hh' hj hi (by rwa [Nat.dist_comm])))
  refine hsum.trans ((mul_le_mul_of_nonneg_right (mul_le_mul hc₁ hc₂
    (by positivity) (by positivity)) (by positivity)).trans ?_)
  calc
    _ = (12*C*(n:ℝ)^(19/20:ℝ)*log n^3)*log n^10 := by
      rw [show (19/20:ℝ) = 1/4+1/10+3/5 by norm_num,Real.rpow_add h₀,Real.rpow_add h₀]
      ring
    _ ≤ (12*C*(n:ℝ)^(19/20:ℝ)*log n^3)*(ε/(12*C)*(n:ℝ)^(1/20:ℝ)) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = ε*(n:ℝ)*log n^3 := by
      have h : (n:ℝ)^(19/20:ℝ)*(n:ℝ)^(1/20:ℝ) = n := by rw [← Real.rpow_add h₀];norm_num
      field_simp
      linear_combination (log n^3) * h

end BZ01

-- RH short twists
-- Based on Conjectures.TriangleLogSaving.SN9 and the Goldbach Frontier
-- integer estimate. Only conductor one occurs in ntInteger.
namespace BZ01Prime
/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
-/

theorem auditFrontier (rh : RiemannHypothesis) :
    (by
  classical
  exact ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q = 1 → χ.IsPrimitive → ∀ (N : ℕ) (t : ℝ), 1 ≤ N →
      ‖(∑ n ∈ Finset.range (N + 1), χ (n : ZMod q) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) -
        (if χ = 1 then (N : ℂ) ^ (1 - t * Complex.I) / (1 - t * Complex.I) else 0)‖ ≤
        K * Real.sqrt ((N : ℝ) + 1) *
          Real.log (4 * q * (2 * |t| + ((N : ℝ) + 2) ^ 3 + 4)) ^ 2) := by
  classical
  refine ⟨FrontierTwist.primTwistedConst, FrontierTwist.primTwistedConst_pos, ?_⟩
  intro q _ χ he hprim N t hN
  subst q
  have hz : ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1/2 := by
    rw [DirichletCharacter.LFunction_modOne_eq]
    intro s hs hs' hzero
    apply rh s hzero
    · rintro ⟨n,rfl⟩
      simp at hs
      <;> linarith [Nat.cast_nonneg (α:=ℝ) n]
    · rintro rfl
      simp at hs'
  have h := FrontierTwist.primitive_twisted_vonMangoldt_bound χ hprim hN t
    hz
  simpa only [FrontierTwist.phase, add_assoc, show (2 : ℝ) + 2 = 4 by norm_num] using h













open Finset MeasureTheory
noncomputable section

private def ntP (t x : ℝ) := Complex.exp (Complex.I * ((t * Real.log x : ℝ) : ℂ))
private def ntA (t : ℝ) (n : ℕ) := (n:ℂ)^(1+(t:ℂ)*Complex.I)/(1+(t:ℂ)*Complex.I)
private lemma ntPn (t x : ℝ) : ‖ntP t x‖ = 1 := by simp [ntP,Complex.norm_exp]
private lemma ntPow (t : ℝ) {x : ℝ} (hx : 0 < x) :
    (x:ℂ)^((t:ℂ)*Complex.I) = ntP t x := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),← Complex.ofReal_log hx.le,ntP]
  push_cast;congr 1;ring

private lemma ntDist (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hd : y ≤ x+1) :
    ‖ntP t y - ntP t x‖ ≤ |t|/x := by
  have hp : 0 < y := by linarith
  have he : ntP t y - ntP t x =
      (Complex.exp (Complex.I * ((t*(Real.log y-Real.log x):ℝ):ℂ))-1)*ntP t x := by
    unfold ntP
    rw [sub_mul,one_mul,← Complex.exp_add]
    push_cast;congr 2;ring
  rw [he,norm_mul,ntPn,mul_one]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx hy)),div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← Real.log_div hp.ne' hx.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hx)).trans ?_
  field_simp;linarith

private lemma ntStep {X : ℝ} (hx : 4 ≤ X) (t : ℝ) (n : ℕ) (hn : X/2 ≤ (n:ℝ)) :
    ‖ntP t n - (ntA t n - ntA t (n-1))‖ ≤ 4*|t|/X := by
  have hX : 0 < X := by linarith
  have h1 : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith)
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hr : -1 < ((t:ℂ)*Complex.I).re := by simp
  have he : ntA t n - ntA t (n-1) =
      ∫ x : ℝ in (n:ℝ)-1..(n:ℝ), (x:ℂ)^((t:ℂ)*Complex.I) := by
    rw [integral_cpow (Or.inl hr),add_comm _ (1:ℂ),sub_div]
    simp only [ntA,Nat.cast_sub h1,Nat.cast_one,Complex.ofReal_sub,Complex.ofReal_natCast,
      Complex.ofReal_one]
  have hc : (∫ _x : ℝ in (n:ℝ)-1..(n:ℝ), ntP t n) = ntP t n := by
    rw [intervalIntegral.integral_const,sub_sub_cancel,one_smul]
  rw [he,← hc,← intervalIntegral.integral_sub intervalIntegrable_const (intervalIntegral.intervalIntegrable_cpow' hr)]
  have hl : (n:ℝ)-1 ≤ n := by linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 4*|t|/X) ?_).trans_eq
    (by rw [sub_sub_cancel,abs_one,mul_one])
  intro x hx'
  rw [Set.uIoc_of_le hl] at hx'
  obtain ⟨ha,hb⟩ := hx'
  have hxp : 0 < x := by linarith
  rw [ntPow _ hxp]
  refine (ntDist t hxp hb (by linarith)).trans ?_
  rw [div_le_div_iff₀ hxp hX]
  nlinarith [mul_le_mul_of_nonneg_left (show X ≤ 4*x by linarith) (abs_nonneg t)]

private def ntLam (t : ℝ) (n : ℕ) := (ArithmeticFunction.vonMangoldt n : ℂ) * ntP t n
private def ntHyp : Prop :=
    (by
  classical
  exact ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      q = 1 → χ.IsPrimitive → ∀ (N : ℕ) (t : ℝ), 1 ≤ N →
      ‖(∑ n ∈ Finset.range (N + 1), χ (n : ZMod q) *
          (ArithmeticFunction.vonMangoldt n : ℂ) * Complex.exp (((-t * Real.log (n : ℝ) : ℝ) : ℂ) * Complex.I)) -
        (if χ = 1 then (N : ℂ) ^ (1 - t * Complex.I) / (1 - t * Complex.I) else 0)‖ ≤
        K * Real.sqrt ((N : ℝ) + 1) *
          Real.log (4 * q * (2 * |t| + ((N : ℝ) + 2) ^ 3 + 4)) ^ 2)

private lemma ntInteger (H : ntHyp) : ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ,
    ‖(∑ n ∈ range (N+1), ntLam t n) - ntA t N‖ ≤
    K * Real.sqrt ((N:ℝ)+1) * Real.log (4*(2*|t|+((N:ℝ)+2)^3+4))^2 := by
  classical
  obtain ⟨K,hK,h⟩ := H
  refine ⟨K,hK,?_⟩
  intro N hn t
  have hq := h 1 1 rfl DirichletCharacter.isPrimitive_one_level_one N (-t) hn
  have hu (n : ℕ) : (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime n 1).mpr (Nat.coprime_one_right _))
  simp only [hu,one_mul,neg_neg,↓reduceIte,Complex.ofReal_neg,neg_mul,sub_neg_eq_add,
    Nat.cast_one,mul_one,abs_neg] at hq
  simpa only [ntLam,ntP,ntA,mul_comm Complex.I] using hq

private lemma ntMajor {X t : ℝ} (hx : 4 ≤ X) (ht : |t| ≤ 3*Real.sqrt X)
    (N : ℕ) (hn : (N:ℝ) ≤ 2*X) :
    Real.sqrt ((N:ℝ)+1) * Real.log (4*(2*|t|+((N:ℝ)+2)^3+4))^2 ≤
    400*Real.sqrt X*Real.log X^2 := by
  have hp : 0 < X := by linarith
  have hs := Real.sq_sqrt hp.le
  have hr : Real.sqrt X ≤ X := by nlinarith [sq_nonneg (Real.sqrt X-1)]
  have hu : Real.sqrt ((N:ℝ)+1) ≤ 2*Real.sqrt X := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (N:ℝ)+1 by positivity),Real.sqrt_nonneg X]
  have hl : 1/2 ≤ Real.log X := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ X)]
  let U := 4*(2*|t|+((N:ℝ)+2)^3+4)
  have hlu : 1 ≤ U := by unfold U; nlinarith [abs_nonneg t,show 0 ≤ ((N:ℝ)+2)^3 by positivity]
  have hUp : U ≤ X^7 := by
    have ha := pow_le_pow_left₀ (by positivity) (show (N:ℝ)+2 ≤ 3*X by linarith) 3
    have hb := pow_le_pow_left₀ (by norm_num) hx 4
    have hc : X ≤ X^3 := by nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ X^2 by nlinarith) hp.le]
    unfold U
    nlinarith [mul_le_mul_of_nonneg_right hb (show 0 ≤ X^3 by positivity)]
  have hs' := Real.log_le_log (show 0 < U by linarith) hUp
  rw [Real.log_pow] at hs'
  norm_num at hs'
  have he : Real.log U ^2 ≤ 200 * Real.log X^2 := by
    have h₂ := pow_le_pow_left₀ (Real.log_nonneg hlu) hs' 2
    nlinarith [sq_nonneg (Real.log X)]
  exact (mul_le_mul hu he (sq_nonneg _) (by positivity)).trans_eq (by ring)

private lemma ntPlain {X t : ℝ} (hx : 4 ≤ X) (ht : |t| ≤ 3*Real.sqrt X)
    {a b : ℕ} (ha : X/2 ≤ (a:ℝ)) (hab : a ≤ b) (hb : (b:ℝ) ≤ 2*X) :
    ‖(∑ n ∈ Icc a b, ntP t n) - (ntA t b - ntA t (a-1))‖ ≤ 24*Real.sqrt X := by
  have hp : 0 < X := by linarith
  have ha' : 1 ≤ a := by exact_mod_cast (show (1:ℝ) ≤ a by linarith)
  have he : (∑ n ∈ Icc a b, (ntA t n - ntA t (n-1))) = ntA t b - ntA t (a-1) := by
    rw [show Icc a b = Ico a (b+1) by ext n;simp only [mem_Icc,mem_Ico];omega]
    simpa only [Nat.add_sub_cancel] using sum_Ico_sub (fun j => ntA t (j-1)) (show a ≤ b+1 by omega)
  rw [← he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 4*|t|/X) ?_).trans ?_)
  · intro n hn
    exact ntStep hx t n (ha.trans (Nat.cast_le.mpr (mem_Icc.mp hn).1))
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hc : ((b+1-a:ℕ):ℝ) ≤ 2*X := (Nat.cast_le.mpr (show b+1-a ≤ b by omega)).trans hb
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 4*|t|/X)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ hp]
  nlinarith [mul_le_mul_of_nonneg_left ht hp.le]

private lemma ntCentered (H : ntHyp) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X t : ℝ) (a b : ℕ), 4 ≤ X →
      (X/2 ≤ (a:ℝ) ∧ a ≤ b ∧ (b:ℝ) ≤ 2*X ∧ |t| ≤ 3*Real.sqrt X) →
      ‖∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) *
        ntP t ((n:ℝ)/X)‖ ≤ C*Real.sqrt X*Real.log X^2 := by
  obtain ⟨K,hK,h⟩ := ntInteger H
  refine ⟨800*K+384,by positivity,?_⟩
  intro X t a b hx hh
  obtain ⟨ha,hab,hb,ht⟩ := hh
  have hp : 0 < X := by linarith
  have ha' : 2 ≤ a := by exact_mod_cast (show (2:ℝ) ≤ a by linarith)
  have hl : 1/2 ≤ Real.log X := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num),
      Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ X)]
  let U (N : ℕ) : ℂ := (∑ n ∈ range (N+1), ntLam t n) - ntA t N
  have hu (N : ℕ) (hn : 1 ≤ N) (hn' : N ≤ b) :
      ‖U N‖ ≤ K*(400*Real.sqrt X*Real.log X^2) := by
    refine (h N hn t).trans ?_
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left (ntMajor hx ht N ((Nat.cast_le.mpr hn').trans hb)) hK.le
  have he : ∑ n ∈ Icc a b, ((ArithmeticFunction.vonMangoldt n - 1:ℝ):ℂ) *
        ntP t ((n:ℝ)/X) = ((U b - U (a-1)) - ((∑ n ∈ Icc a b, ntP t n) -
        (ntA t b - ntA t (a-1)))) * ntP (-t) X := by
    have hsum := sum_range_add_sum_Ico (ntLam t) (show a ≤ b+1 by omega)
    rw [show Ico a (b+1) = Icc a b by ext n;simp only [mem_Ico,mem_Icc];omega] at hsum
    unfold U
    rw [Nat.sub_add_cancel (show 1 ≤ a by omega),← hsum]
    rw [show ∀ a b c d e : ℂ, a+b-c-(a-d)-(e-(c-d)) = b-e by intros;ring,
      ← sum_sub_distrib,sum_mul]
    refine sum_congr rfl fun n hn => ?_
    have hn' : 0 < n := by have := (mem_Icc.mp hn).1;omega
    have he : ntP t ((n:ℝ)/X) = ntP t n * ntP (-t) X := by
      unfold ntP
      rw [Real.log_div (by positivity) hp.ne',← Complex.exp_add]
      push_cast;congr 1;ring
    rw [he,ntLam,Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he,norm_mul,ntPn,mul_one]
  refine (norm_sub_le _ _).trans (le_trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (hu b (by omega) le_rfl) (hu (a-1) (by omega) (by omega))))
    (ntPlain hx ht ha hab hb)) ?_)
  have h4 := pow_le_pow_left₀ (by norm_num) hl 2
  linarith only [Real.sqrt_nonneg X,mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg X)]

theorem twists (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X t : ℝ) (a b : ℕ), 4 ≤ X →
      (X/2 ≤ (a:ℝ) ∧ a ≤ b ∧ (b:ℝ) ≤ 2*X ∧ |t| ≤ 3*Real.sqrt X) →
      ‖∑ n ∈ Icc a b, ND5.z n * sn13E (t*Real.log ((n:ℝ)/X))‖ ≤
        C*Real.sqrt X*Real.log X^2 := ntCentered (auditFrontier rh)
end
end BZ01Prime

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

-- The last interval may be arbitrarily short.
structure Packet (p : Band) (K : ℝ) where
  a : ℝ
  b : ℝ
  hk : 1 ≤ K
  hN : K^2 ≤ √p.N
  hA : p.A ≤ a
  hB : b ≤ p.B
  hab : a ≤ b
  lo : K^2 ≤ 4*a
  hi : a ≤ K^2
  width : b-a ≤ K*log p.N^2

def Packet.J (w : Packet p K) := p.Γ.filter fun y => w.a < y ∧ y ≤ w.b
def raw (w : Packet p K) (n : ℕ) := ∑ y ∈ w.J, (znM y:ℂ)*sn13E (y*u p n)
def part (w : Packet p K) (n : ℕ) := (tap p n:ℂ)*(-raw w n/(√n:ℂ))
def rho (y : ℝ) : ℂ := 1/2 + (y:ℂ)*I
def amp (w : Packet p K) (c : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∑ y ∈ w.J, (znM y:ℂ)*c y*sn13E ((y-w.a)*u p n)

set_option maxHeartbeats 1250000 in
lemma Packet.kp (w : Packet p K) : 0 < K := lt_of_lt_of_le zero_lt_one w.hk
set_option maxHeartbeats 1250000 in
lemma Packet.ap (w : Packet p K) : 0 < w.a := by linarith [w.hA,p.hA]
set_option maxHeartbeats 1250000 in
lemma Packet.bl (w : Packet p K) : w.b ≤ p.N := by
  refine (w.hB.trans p.hB).trans ?_
  exact sqrt_le_iff.mpr ⟨p.pos.le, by nlinarith [p.nlarge]⟩

set_option maxHeartbeats 1250000 in
lemma Packet.full (w : Packet p K) (y : ℝ) :
    y ∈ w.J ↔ w.a < y ∧ y ≤ w.b ∧ 0 < znM y := by
  rw [Packet.J,mem_filter,p.hg]
  change (_ ∧ _ ∧ 0 < znM y) ∧ _ ↔ _
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩, fun h =>
    ⟨⟨w.hA.trans_lt h.1,h.2.1.trans w.hB,h.2.2⟩,h.1,h.2.1⟩⟩

set_option maxHeartbeats 1250000 in
lemma Packet.mass (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis) :
    (∑ y ∈ w.J, (znM y:ℝ)) ≤ 12*K*log p.N^3 := by
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  have hv : 1 ≤ w.a + K*log p.N^2-w.a := by linarith [one_le_mul_of_one_le_of_one_le w.hk (one_le_pow₀ hl (n:=2))]
  have hb : p.B ≤ (p.N:ℝ) := p.hB.trans
    (sqrt_le_iff.mpr ⟨p.pos.le, by nlinarith [p.nlarge]⟩)
  have h := sn13IntervalMult zc rh p.Γ p.hA p.hLA p.hAB hb p.hg hv
  refine le_trans ?_ (h.trans_eq (by ring))
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨hy₁,h₁,h₂⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy₁,h₁,by linarith [w.width]⟩
  · intros; positivity

set_option maxHeartbeats 1250000 in
lemma Packet.range_y (w : Packet p K) {y : ℝ} (hy : y ∈ w.J) :
    0 < y ∧ y ≤ √p.N ∧ K^2 ≤ 4*y ∧ |y-w.a| ≤ K*log p.N^2 := by
  obtain ⟨h₁,h₂,_⟩ := (w.full y).mp hy
  rw [abs_of_pos (sub_pos.mpr h₁)]
  exact ⟨w.ap.trans h₁,h₂.trans (w.hB.trans p.hB),by linarith [w.lo],by linarith [w.width]⟩

set_option maxHeartbeats 1250000 in
lemma rho_norm (y : ℝ) : y ≤ ‖rho y‖ :=
  (le_abs_self _).trans (by simpa [rho] using Complex.abs_im_le_norm (rho y))

set_option maxHeartbeats 1250000 in
lemma rho_ne {y : ℝ} (hy : 0 < y) : rho y ≠ 0 := norm_pos_iff.mp (hy.trans_le (rho_norm y))

set_option maxHeartbeats 1250000 in
lemma exp_add (s t : ℝ) : sn13E (s+t) = sn13E s * sn13E t := by
  simp [sn13E,mul_add,Complex.exp_add]

set_option maxHeartbeats 1250000 in
lemma mem_steps {i : ℕ} (h : i ∈ Ico p.a p.b) : i ∈ p.I ∧ i+1 ∈ p.I := by
  simp only [Band.I,mem_Icc,mem_Ico] at *
  omega

set_option maxHeartbeats 1250000 in
lemma reflect_mem {n : ℕ} (hn : n ∈ p.I) : p.N-n ∈ p.I := by
  have hn₁ := p.nhi hn
  have hn₂ := p.npos hn
  obtain ⟨ha,hb⟩ := p.inside hn
  rw [Band.I,p.hI,mem_filter,mem_Icc,Nat.cast_sub hn₁]
  refine ⟨⟨?_,Nat.sub_le _ _⟩,by linarith [p.hX],by linarith [p.hX]⟩
  have h : (n:ℝ) < p.N := by nlinarith [p.hX,p.he1,p.x]
  have : n < p.N := by exact_mod_cast h
  omega

set_option maxHeartbeats 1250000 in
lemma reflect_step {n : ℕ} (h : n ∈ Ico p.a p.b) :
    p.N-(n+1) ∈ Ico p.a p.b ∧ p.N-(n+1)+1 = p.N-n := by
  obtain ⟨h₁,h₂⟩ := mem_steps (p:=p) h
  have ha := mem_Icc.mp (reflect_mem h₁)
  have hb := mem_Icc.mp (reflect_mem h₂)
  have := p.nhi h₂
  rw [mem_Ico]
  omega

set_option maxHeartbeats 1250000 in
lemma tap_le (p : Band) (n : ℕ) : |tap p n| ≤ 1 := abs_sinc_le_one _

set_option maxHeartbeats 1250000 in
lemma tap_step {n : ℕ} (h : n ∈ Ico p.a p.b) :
    |tap p n-tap p (n+1)| ≤ 4/p.N := by
  unfold tap
  refine (sinc_lip _ _).trans ?_
  rw [mul_div_right_comm,mul_div_right_comm π,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pi_rate p)).trans (u_diff h)

set_option maxHeartbeats 1250000 in
lemma phaseAbel {a b : ℕ} (hab : a ≤ b) (α : ℕ → ℂ) (f : ℕ → ℂ)
    {C : ℝ} (_hC : 0 ≤ C) (h : ∀ j, a ≤ j → j ≤ b → ‖∑ n ∈ Icc a j, f n‖ ≤ C) :
    ‖∑ n ∈ Icc a b, (α n : ℂ) * f n‖ ≤
      (‖α b‖ + ∑ j ∈ Ico a b, ‖α j - α (j + 1)‖) * C := by
  let S (j : ℕ) := ∑ n ∈ Icc a j, f n
  let T (j : ℕ) := ∑ n ∈ Icc a j, (α n : ℂ) * f n
  have hr (j : ℕ) (ha : a ≤ j) (hj : j ≤ b) :
      ‖T j - (α j : ℂ) * S j‖ ≤ (∑ i ∈ Ico a j, ‖α i - α (i + 1)‖) * C := by
    induction j, ha using Nat.le_induction with
    | base => simp [T, S]
    | succ j h1 ih =>
      have he : Icc a (j + 1) = insert (j + 1) (Icc a j) := by
        ext; simp only [mem_insert, mem_Icc]; omega
      have hico : Ico a (j + 1) = insert j (Ico a j) := by
        ext; simp only [mem_insert, mem_Ico]; omega
      have hh : T (j + 1) - (α (j + 1) : ℂ) * S (j + 1) =
          (T j - (α j : ℂ) * S j) + ((α j - α (j + 1) : ℂ) : ℂ) * S j := by
        unfold T S
        rw [he, sum_insert (by simp), sum_insert (by simp)]
        ring
      rw [hh, hico, sum_insert (by simp)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      calc
        ‖T j - (α j : ℂ) * S j‖ + ‖α j - α (j + 1)‖ * ‖S j‖
            ≤ (∑ i ∈ Ico a j, ‖α i - α (i + 1)‖) * C + ‖α j - α (j + 1)‖ * C := by
              exact add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left (h j h1 (by omega)) (norm_nonneg _))
        _ = (‖α j - α (j + 1)‖ + ∑ i ∈ Ico a j, ‖α i - α (i + 1)‖) * C := by ring
  refine (norm_le_norm_sub_add (T b) ((α b : ℂ) * S b)).trans ?_
  rw [norm_mul]
  calc
    ‖T b - (α b : ℂ) * S b‖ + ‖α b‖ * ‖S b‖
        ≤ (∑ i ∈ Ico a b, ‖α i - α (i + 1)‖) * C + ‖α b‖ * C := by
          exact add_le_add (hr b hab le_rfl) (mul_le_mul_of_nonneg_left (h b hab le_rfl) (norm_nonneg _))
    _ = (‖α b‖ + ∑ j ∈ Ico a b, ‖α j - α (j + 1)‖) * C := by ring


set_option maxHeartbeats 1250000 in
lemma wave_diff (x y : ℝ) : ‖sn13E x-sn13E y‖ ≤ |x-y| := by
  have he : sn13E x-sn13E y = (sn13E (x-y)-1)*sn13E y := by
    unfold sn13E
    rw [sub_mul,← Complex.exp_add,one_mul]
    push_cast
    ring_nf
  rw [he,norm_mul,sn13En,mul_one,sn13E,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : |sin ((x-y)/2)| ≤ |(x-y)/2| := abs_sin_le_abs
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  linarith

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

variable {C M : ℝ} {f : ℕ → ℂ}
def Pref (p : Band) (f : ℕ → ℂ) (M : ℝ) :=
  ∀ j, p.a ≤ j → j ≤ p.b → ‖∑ n ∈ Icc p.a j, f n‖ ≤ M

def twist (p : Band) (t : ℝ) (n : ℕ) := z n * sn13E (t*u p n)
def Prime (C : ℝ) := ∀ (p : Band) (t : ℝ), |t| ≤ √p.N →
  Pref p (twist p t) (C*√p.N*log p.N^2)

set_option maxHeartbeats 1250000 in
lemma prime_exists (rh : RiemannHypothesis) : ∃ C, 0 < C ∧ Prime C := by
  obtain ⟨C,hC,hs⟩ := BZ01Prime.twists rh
  refine ⟨C,hC,?_⟩
  intro p t ht j hj hj'
  have hx : 0 < p.X := by linarith [p.x]
  have ha : p.X/2 ≤ p.a := by linarith [p.lower (n:=p.a) (mem_Icc.mpr ⟨le_rfl,p.hab⟩),p.hX]
  have hb : (j:ℝ) ≤ p.N := by exact_mod_cast p.nhi (n:=j) (mem_Icc.mpr ⟨hj,hj'⟩)
  have h₀ := ht.trans (show √p.N ≤ 3*√p.X from sqrt_le_iff.mpr ⟨by positivity,
    by rw [mul_pow,sq_sqrt hx.le];linarith [p.hX]⟩)
  refine (hs p.X t p.a j p.x ⟨ha,hj,by linarith [p.hX],h₀⟩).trans ?_
  have hl : 0 ≤ log p.X := log_nonneg (by linarith [p.x])
  have : p.X ≤ p.N := by linarith [p.hX]
  gcongr

set_option maxHeartbeats 1250000 in
lemma Pref.nn (h : Pref p f M) : 0 ≤ M := (norm_nonneg _).trans (h p.b p.hab le_rfl)

set_option maxHeartbeats 1250000 in
lemma Pref.weight (h : Pref p f M) (α : ℕ → ℂ) (ha : ∀ j ∈ p.I,
    ‖α j‖ + ∑ n ∈ Ico p.a j, ‖α n-α (n+1)‖ ≤ C) :
    Pref p (fun n => α n*f n) (C*M) := by
  intro j hj hj'
  refine (phaseAbel hj α f h.nn (fun i hi hi' => h i hi (hi'.trans hj'))).trans ?_
  exact mul_le_mul_of_nonneg_right (ha j (mem_Icc.mpr ⟨hj,hj'⟩)) h.nn

set_option maxHeartbeats 1250000 in
lemma sum_steps {j : ℕ} (hj : j ∈ p.I) {D : ℝ} (hd : 0 ≤ D)
    (g : ℕ → ℝ) (h : ∀ n ∈ Ico p.a p.b, g n ≤ D) :
    ∑ n ∈ Ico p.a j, g n ≤ p.N*D := by
  have h₁ := p.nhi hj
  have h₂ := (mem_Icc.mp hj).2
  refine (sum_le_card_nsmul _ _ D (fun n hn => h n (mem_Ico.mpr
    ⟨(mem_Ico.mp hn).1,lt_of_lt_of_le (mem_Ico.mp hn).2 h₂⟩))).trans ?_
  rw [Nat.card_Ico,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j-p.a ≤ p.N)) hd

set_option maxHeartbeats 1250000 in
lemma Pref.withTap (h : Pref p f M) (r : ℕ → ℕ)
    (hr : ∀ i ∈ Ico p.a p.b, |tap p (r i)-tap p (r (i+1))| ≤ 4/p.N) :
    Pref p (fun n => (tap p (r n):ℂ)*f n) (5*M) := by
  apply h.weight
  intro j hj
  have hp := p.pos
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (add_le_add (tap_le _ _) (sum_steps hj (by positivity) _ hr)).trans_eq ?_
  field_simp
  <;> ring

set_option maxHeartbeats 1250000 in
lemma Pref.forward (h : Pref p f M) :
    Pref p (fun n => (tap p n:ℂ)*f n) (5*M) :=
  h.withTap id (fun _ hn => tap_step hn)

set_option maxHeartbeats 1250000 in
lemma Pref.backward (h : Pref p f M) :
    Pref p (fun n => (tap p (p.N-n):ℂ)*f n) (5*M) := by
  apply h.withTap
  intro i hi
  obtain ⟨hr,he⟩ := reflect_step (p:=p) hi
  simpa only [he,abs_sub_comm] using tap_step (p:=p) hr

set_option maxHeartbeats 1250000 in
lemma Pref.decreasing (h : Pref p f M) (r : ℕ → ℝ)
    (hr : ∀ j ∈ p.I, 0 ≤ r j ∧ r j ≤ C)
    (hs : ∀ i ∈ Ico p.a p.b, r (i+1) ≤ r i) :
    Pref p (fun n => (r n:ℂ)*f n) (C*M) := by
  apply h.weight
  intro j hj
  obtain ⟨haj,hjb⟩ := mem_Icc.mp hj
  simp only [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_of_nonneg (hr j hj).1]
  have he : ∑ i ∈ Ico p.a j, |r i-r (i+1)| = r p.a-r j := by
    induction j, haj using Nat.le_induction with
    | base => simp
    | succ j haj ih =>
      have hi : j ∈ Ico p.a p.b := mem_Ico.mpr ⟨haj,hjb⟩
      have hico : Ico p.a (j + 1) = insert j (Ico p.a j) := by
        ext; simp only [mem_insert,mem_Ico]; omega
      rw [hico,sum_insert (by simp),abs_of_nonneg (sub_nonneg.mpr (hs j hi)),
        ih (mem_steps (p:=p) hi).1 (by omega)]
      ring
  rw [he,add_sub_cancel]
  exact (hr p.a (mem_Icc.mpr ⟨le_rfl,p.hab⟩)).2

set_option maxHeartbeats 1250000 in
lemma Pref.root (h : Pref p f M) :
    Pref p (fun n => (√(p.N-n:ℕ):ℂ)*f n) (√p.N*M) := by
  refine h.decreasing (fun n => √(p.N-n:ℕ)) (fun j _ => ⟨by positivity,?_⟩) (fun i _ => ?_)
  · exact sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p.N j)
  · exact sqrt_le_sqrt (by exact_mod_cast (by omega : p.N-(i+1) ≤ p.N-i))

set_option maxHeartbeats 1250000 in
lemma Pref.invRoot (h : Pref p f M) :
    Pref p (fun n => ((1/√n:ℝ):ℂ)*f n) (2/√p.N*M) := by
  refine h.decreasing (fun n => 1/√n) (fun j hj => ⟨by positivity,?_⟩) (fun i hi => ?_)
  · have h₁ := p.npos hj
    have h₂ := p.pos
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact sqrt_le_iff.mpr ⟨by positivity,by rw [mul_pow,sq_sqrt h₁.le]; linarith [p.lower hj]⟩
  · have h₁ := p.npos (mem_steps (p:=p) hi).1
    exact one_div_le_one_div_of_le (by positivity) (sqrt_le_sqrt (by simp))

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

def rad (p : Band) (n : ℕ) : ℝ := 1 + |2*(n:ℝ) - p.N|
set_option maxHeartbeats 1250000 in
lemma rad_pos (p : Band) (n : ℕ) : 0 < rad p n := by unfold rad; positivity
set_option maxHeartbeats 1250000 in
lemma rad_mirror {n : ℕ} (h : n ∈ p.I) : rad p (p.N-n) = rad p n := by
  rw [rad,rad,Nat.cast_sub (p.nhi h),show 2*((p.N:ℝ)-n)-p.N = -(2*(n:ℝ)-p.N) by ring,abs_neg]

set_option maxHeartbeats 1250000 in
lemma rad_log {n : ℕ} (h : n ∈ p.I) : rad p n ≤ 1+2*p.N*|u p n| := by
  have hn := p.npos h
  have hx : 0 < p.X := by linarith [p.x]
  have ht : (n:ℝ) ≤ p.N := by exact_mod_cast p.nhi h
  have h₁ := log_le_sub_one_of_pos (div_pos hn hx)
  have h₂ := log_le_sub_one_of_pos (div_pos hx hn)
  rw [← inv_div,log_inv,inv_div] at h₂
  have ha := (le_div_iff₀ hx).mp (show u p n + 1 ≤ (n:ℝ)/p.X by unfold u;linarith)
  have hb := (le_div_iff₀ hn).mp (show -u p n + 1 ≤ p.X/(n:ℝ) by unfold u;linarith)
  unfold rad
  refine add_le_add le_rfl (abs_le.mpr ⟨?_,?_⟩)
  · linarith only [ha,p.hX,mul_le_mul_of_nonneg_left (neg_le_abs (u p n)) hx.le,
      mul_le_mul_of_nonneg_right (by linarith [p.hX] : p.X ≤ p.N) (abs_nonneg (u p n))]
  · linarith only [hb,p.hX,mul_le_mul_of_nonneg_left (le_abs_self (u p n)) hn.le,
      mul_le_mul_of_nonneg_right ht (abs_nonneg (u p n))]

set_option maxHeartbeats 1250000 in
lemma log_diff_aux {a b q : ℝ} (hq : 0 < q) (ha : q ≤ a) (hb : q ≤ b) :
    |log a-log b| ≤ |a-b|/q := by
  have hap := hq.trans_le ha
  have hbp := hq.trans_le hb
  have one (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : q ≤ b) :
      log a-log b ≤ |a-b|/q := by
    rw [← log_div ha.ne' hb.ne']
    refine (log_le_sub_one_of_pos (div_pos ha hb)).trans ?_
    rw [div_sub_one hb.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hb.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hq h)
  exact abs_sub_le_iff.mpr ⟨one a b hap hbp hb, by rw [abs_sub_comm a b]; exact one b a hbp hap ha⟩

set_option maxHeartbeats 1250000 in
lemma mirror_log {n : ℕ} (h : n ∈ Ico p.a p.b) :
    |(u p n+u p (p.N-n))-(u p (n+1)+u p (p.N-(n+1)))| ≤ 16*rad p n/(p.N:ℝ)^2 := by
  obtain ⟨h₀,h₁⟩ := mem_steps (p:=p) h
  have m₀ := reflect_mem h₀
  have m₁ := reflect_mem h₁
  have hp := p.pos
  have low {i j : ℕ} (hi : i ∈ p.I) (hj : j ∈ p.I) :
      (p.N:ℝ)^2/16 ≤ (i:ℝ)*j := by
    exact le_trans (by apply le_of_eq;ring) (mul_le_mul (p.lower hi) (p.lower hj)
      (by positivity) (by positivity))
  rw [u_eq h₀,u_eq h₁,u_eq m₀,u_eq m₁,
    show ∀ a b c d l : ℝ,(a-l+(b-l))-(c-l+(d-l))=a+b-(c+d) by intros;ring,
    ← log_mul (p.npos h₀).ne' (p.npos m₀).ne',← log_mul (p.npos h₁).ne' (p.npos m₁).ne']
  refine (log_diff_aux (by positivity) (low h₀ m₀) (low h₁ m₁)).trans ?_
  rw [Nat.cast_sub (p.nhi h₀),Nat.cast_sub (p.nhi h₁),Nat.cast_add,Nat.cast_one,
    show (n:ℝ)*(p.N-n)-(n+1)*(p.N-(n+1))=1+(2*(n:ℝ)-p.N) by ring]
  refine (div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity : 0 ≤ (p.N:ℝ)^2/16)).trans_eq ?_
  rw [abs_one,rad]
  ring

set_option maxHeartbeats 1250000 in
lemma rad_sum (p : Band) : ∑ n ∈ p.I, (rad p n)⁻¹ ≤ 4*log p.N := by
  have ha := harmonic_le_one_add_log (p.N+1)
  simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,
    Nat.cast_add,Nat.cast_one] at ha
  have hlog : log ((p.N:ℝ)+1) ≤ 1 + log p.N := by
    have hp := p.pos
    rw [← sub_le_iff_le_add,← log_div (by positivity) hp.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    have h₁ : ((p.N:ℝ)+1)/p.N ≤ 2 := (div_le_iff₀ hp).mpr (by linarith [p.nlarge])
    linarith
  have hs := fun (S : Finset ℕ) (f : ℕ → ℕ)
      (hinj : Set.InjOn f (S:Set ℕ)) (hb : ∀ i ∈ S, f i ≤ p.N)
      (he : ∀ i ∈ S, rad p i = (f i:ℝ)+1) => show ∑ i ∈ S, (rad p i)⁻¹ ≤ 2*log p.N from by
    have hm : S.image f ⊆ range (p.N+1) := by
      intro i h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_range.mpr (Nat.lt_succ_of_le (hb j hj))
    have h₁ := sum_le_sum_of_subset_of_nonneg (f:=fun j : ℕ => ((j:ℝ)+1)⁻¹) hm
      (by intros; positivity)
    rw [sum_image hinj] at h₁
    refine le_trans (le_of_eq (sum_congr rfl (fun i hi => congrArg Inv.inv (he i hi)))) ?_
    exact h₁.trans (by linarith [p.logs])
  rw [← sum_filter_add_sum_filter_not p.I (fun i => 2*i ≤ p.N)]
  refine (add_le_add (hs _ (fun i => p.N-2*i) ?_ ?_ ?_) (hs _ (fun i => 2*i-p.N) ?_ ?_ ?_)).trans_eq (by ring)
  · intro i hi j hj he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    dsimp at he
    omega
  · intros;exact Nat.sub_le _ _
  · intro i hi
    have h := (mem_filter.mp hi).2
    have hh : 2*(i:ℝ) ≤ p.N := by exact_mod_cast h
    rw [rad,abs_of_nonpos (sub_nonpos.mpr hh),Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · intro i hi j hj he
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hj).2
    dsimp at he
    omega
  · intro i hi
    have := p.nhi (mem_filter.mp hi).1
    omega
  · intro i hi
    have h := le_of_not_ge (mem_filter.mp hi).2
    have hh : (p.N:ℝ) ≤ 2*i := by exact_mod_cast h
    rw [rad,abs_of_nonneg (sub_nonneg.mpr hh),Nat.cast_sub h,Nat.cast_mul,Nat.cast_ofNat]
    ring

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}
def wave (v t : ℝ) : ℂ := Complex.exp (I*((t*v:ℝ):ℂ))
def freq (v : ℝ) := I*(v:ℂ)

set_option maxHeartbeats 1250000 in
@[simp] lemma wave_norm (v t : ℝ) : ‖wave v t‖ = 1 := by simp [wave,Complex.norm_exp]
set_option maxHeartbeats 1250000 in
@[simp] lemma freq_norm (v : ℝ) : ‖freq v‖ = |v| := by simp [freq]
set_option maxHeartbeats 1250000 in
lemma wave_der (v t : ℝ) : HasDerivAt (wave v) (freq v*wave v t) t := by
  unfold wave freq
  exact (((hasDerivAt_id' t).mul_const v).ofReal_comp.const_mul I).cexp.congr_deriv
    (by simp; ring)

set_option maxHeartbeats 1250000 in
lemma density_wave {a b N : ℝ} (v : ℝ) (ha : 10 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    |v| * ‖∫ t in a..b, wave v t * (znD t:ℂ)‖ ≤ 2*log N := by
  have ha0 : 0 < a := by linarith
  have ht {t : ℝ} (h : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le hab] at h
    exact ha0.trans_le h.1
  let d (t : ℝ) := 1/t/(2*π)
  have hd (t : ℝ) (h : t ∈ Set.uIcc a b) : HasDerivAt znD (d t) t := by
    have ht₀ := ht h
    refine ((((hasDerivAt_id' t).div_const (2*π)).log
      (div_ne_zero ht₀.ne' (by positivity))).div_const (2*π)).congr_deriv ?_
    unfold d
    field_simp
  have hd' : ContinuousOn d (Set.uIcc a b) :=
    (continuousOn_const.div continuousOn_id (fun t h => (ht h).ne')).div_const _
  have hc (t : ℝ) (h : t ∈ Set.uIcc a b) :
      HasDerivAt (fun t => (znD t:ℂ)) (d t:ℂ) t := (hd t h).ofReal_comp
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul hc (fun t _ => wave_der v t)
    (Complex.continuous_ofReal.comp_continuousOn hd').intervalIntegrable
    (Continuous.intervalIntegrable (by unfold wave; fun_prop) _ _)
  have herr : ‖∫ t in a..b, (d t:ℂ)*wave v t‖ ≤ znD b-znD a := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hd'.intervalIntegrable]
    refine intervalIntegral.norm_integral_le_of_norm_le hab (ae_of_all _ ?_) hd'.intervalIntegrable
    intro t h
    have h0 := ha0.trans h.1
    rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by unfold d; positivity : 0 ≤ d t)]
  have heq : freq v * (∫ t in a..b, wave v t * (znD t:ℂ)) =
      ∫ t in a..b, (znD t:ℂ)*(freq v * wave v t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hpos (t : ℝ) (h : a ≤ t) : 0 ≤ znD t :=
    div_nonneg (log_nonneg ((le_div_iff₀ (by positivity)).mpr
      (by linarith [pi_lt_four]))) (by positivity)
  have hb0 := ha0.trans_le hab
  have hup : znD b ≤ log N :=
    (div_le_self (log_nonneg ((le_div_iff₀ (by positivity : 0 < 2*π)).mpr
      (by linarith [pi_lt_four])) : 0 ≤ log (b/(2*π))) (by linarith [pi_gt_three] : 1 ≤ 2*π)).trans
      (log_le_log (by positivity) ((div_le_self hb0.le (by linarith [pi_gt_three])).trans hb))
  rw [← freq_norm v,← norm_mul,heq,hi]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_sub_le _ _) herr).trans ?_)
  rw [norm_mul,norm_mul,wave_norm,wave_norm,mul_one,mul_one,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (hpos _ hab),abs_of_nonneg (hpos _ le_rfl)]
  linarith

set_option maxHeartbeats 1250000 in
lemma raw_cancel (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis) {n : ℕ} (hn : n ∈ p.I) :
    |u p n| * ‖raw w n‖ ≤ 200 * log p.N^3 * (1+K*p.η^2) := by
  let v := u p n
  have ha := p.hA.trans w.hA
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  have hk := w.kp
  have habel := abel_sum_eq w.ap w.hab
    (fun y hy => ⟨((w.full y).mp hy).1,((w.full y).mp hy).2.1⟩)
    (fun t _ => wave_der v t) (by unfold wave; fun_prop)
  have herr := errE_bound zc rh (by linarith : 3 ≤ w.a) w.bl w.full
  have hbd : ‖(errE w.J w.a w.b:ℂ)*wave v w.b‖ ≤ 30*log p.N := by
    rw [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
    exact herr _ ⟨w.hab,le_rfl⟩
  have hi : ‖∫ t in w.a..w.b, (errE w.J w.a t:ℂ)*(freq v*wave v t)‖ ≤
      30*log p.N*|v| *(K*log p.N^2) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=30*log p.N*|v|) ?_).trans ?_
    · intro t ht
      rw [Set.uIoc_of_le w.hab] at ht
      rw [norm_mul,norm_mul,freq_norm,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (herr _ ⟨ht.1.le,ht.2⟩) (abs_nonneg _)
    · rw [abs_of_nonneg (sub_nonneg.mpr w.hab)]
      nlinarith only [mul_le_mul_of_nonneg_left w.width
        (by positivity : 0 ≤ 30*log p.N*|v|)]
  have hv : |v| ≤ 2*p.η := u_bd hn
  have hv' : |v| ≤ 1 := by linarith [p.he1]
  have hl' : log p.N ≤ log p.N^3 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 3)
  change |v| * ‖∑ y ∈ w.J, (znM y:ℂ)*wave v y‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _
    (∫ t in w.a..w.b, wave v t*(znD t:ℂ))) (abs_nonneg v)).trans ?_
  rw [habel,mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hbd hi)) (abs_nonneg v))
    (density_wave v ha w.hab w.bl)).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv 2)
    (by positivity : 0 ≤ K*log p.N^3)
  linarith only [h₁,hl',hl,mul_le_mul_of_nonneg_right hv' (by linarith : 0 ≤ log p.N),
    show 0 ≤ K*p.η^2*log p.N^3 by positivity]

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

def invC (K y : ℝ) : ℂ := ((K^2 : ℝ):ℂ) / rho y
def Allowed (w : Packet p K) (c : ℝ → ℂ) :=
  (∀ y ∈ w.J, ‖c y‖ ≤ 4) ∧ ∃ q : ℂ, ‖q‖ ≤ 4 ∧
    ∀ y ∈ w.J, ‖c y-q‖ * K ≤ 16*log p.N^2

set_option maxHeartbeats 1250000 in
lemma ones (w : Packet p K) : Allowed w (fun _ => 1) := by
  refine ⟨fun y _ => by norm_num, 1,by norm_num,fun y _ => ?_⟩
  simp only [sub_self,norm_zero,zero_mul]
  positivity

set_option maxHeartbeats 1250000 in
lemma invC_norm {t : ℝ} (ht : 0 < t) (ht' : K^2 ≤ 4*t) : ‖invC K t‖ ≤ 4 := by
  rw [invC,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    div_le_iff₀ (ht.trans_le (rho_norm t))]
  linarith [rho_norm t]

set_option maxHeartbeats 1250000 in
lemma inverse (w : Packet p K) : Allowed w (invC K) := by
  refine ⟨fun y hy => invC_norm (w.range_y hy).1 (w.range_y hy).2.2.1,
    invC K w.a,invC_norm w.ap w.lo,fun y hy => ?_⟩
  obtain ⟨hy0,_,h₁,h₂⟩ := w.range_y hy
  have hk := w.kp
  have ha := w.ap
  have hi : invC K y-invC K w.a = invC K y*((((w.a-y:ℝ):ℂ)*I)/rho w.a) := by
    unfold invC
    have h₃ := rho_ne hy0
    have h₄ := rho_ne ha
    field_simp
    unfold rho
    push_cast
    ring
  rw [hi,norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
      Real.norm_eq_abs,abs_sub_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (invC_norm hy0 h₁) (by positivity)) hk.le).trans ?_
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (ha.trans_le (rho_norm _))]
  linarith only [mul_le_mul_of_nonneg_right h₂ hk.le,
    mul_le_mul_of_nonneg_right (w.lo.trans (mul_le_mul_of_nonneg_left
      (rho_norm w.a) (by norm_num : (0:ℝ) ≤ 4))) (sq_nonneg (log p.N))]

variable {w : Packet p K} {c : ℝ → ℂ}

set_option maxHeartbeats 1250000 in
lemma amp_size (zc : znZ) (rh : RiemannHypothesis) (hc : Allowed w c) (n : ℕ) :
    ‖amp w c n‖ ≤ 48*K*log p.N^3 := by
  refine (norm_sum_le _ _).trans (le_trans (b:=(∑ y ∈ w.J, (znM y:ℝ))*4) ?_
    (by linarith only [w.mass zc rh]))
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro y hy
  rw [norm_mul,norm_mul,Complex.norm_natCast,sn13En,mul_one]
  exact mul_le_mul_of_nonneg_left (hc.1 y hy) (by positivity)

set_option maxHeartbeats 1250000 in
lemma amp_step (zc : znZ) (rh : RiemannHypothesis) (hc : Allowed w c) {n : ℕ}
    (hn : n ∈ Ico p.a p.b) :
    ‖amp w c n-amp w c (n+1)‖ ≤ 192*K^2*log p.N^5/p.N := by
  have hp := p.pos
  have hk := w.kp
  unfold amp
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans
    (b:=(∑ y ∈ w.J, (znM y:ℝ))*(4*(K*log p.N^2*(4/p.N)))) ?_
    ((mul_le_mul_of_nonneg_right (w.mass zc rh) (by positivity)).trans_eq (by ring)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun y hy => ?_
  rw [← mul_sub,norm_mul,norm_mul,Complex.norm_natCast,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine mul_le_mul (hc.1 y hy) ((wave_diff _ _).trans ?_) (norm_nonneg _) (by norm_num)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (w.range_y hy).2.2.2 (u_diff hn) (abs_nonneg _) (by positivity)

set_option maxHeartbeats 1250000 in
lemma amp_approx (zc : znZ) (rh : RiemannHypothesis) (hc : Allowed w c) (n : ℕ) :
    ‖amp w c n‖ ≤ 192*log p.N^5+4*‖raw w n‖ := by
  obtain ⟨q,hq,hc'⟩ := hc.2
  have hk := w.kp
  let v := sn13E (-w.a*u p n)
  refine (norm_le_norm_sub_add _ (raw w n*q*v)).trans (add_le_add ?_ ?_)
  · rw [amp,raw,Finset.sum_mul,Finset.sum_mul,← sum_sub_distrib]
    apply le_of_mul_le_mul_right _ hk
    refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hk.le).trans ?_
    refine le_trans (b:=(∑ y ∈ w.J, (znM y:ℝ))*(16*log p.N^2)) ?_
      ((mul_le_mul_of_nonneg_right (w.mass zc rh) (by positivity)).trans_eq (by ring))
    rw [Finset.sum_mul,Finset.sum_mul]
    refine sum_le_sum fun y hy => ?_
    rw [show (znM y:ℂ)*c y*sn13E ((y-w.a)*u p n) -
      (znM y:ℂ)*sn13E (y*u p n)*q*v = (znM y:ℂ)*(c y-q)*(sn13E (y*u p n)*v) by
        rw [show (y-w.a)*u p n = y*u p n + -w.a*u p n by ring,exp_add]; unfold v; ring,
      norm_mul,norm_mul,norm_mul,sn13En,show ‖v‖ = 1 from sn13En _,one_mul,mul_one,
      Complex.norm_natCast,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc' y hy) (by positivity)
  · rw [norm_mul,norm_mul,show ‖v‖ = 1 from sn13En _,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

def loss (p : Band) (K : ℝ) := 1+K*p.η^2

set_option maxHeartbeats 1250000 in
lemma amp_rad (zc : znZ) (rh : RiemannHypothesis) (hc : Allowed w c) {n : ℕ}
    (hn : n ∈ p.I) :
    rad p n * ‖amp w c n‖ ≤ 3000*p.N*log p.N^5*loss p K := by
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  have hk := w.kp
  have hp := p.pos
  have hk' : K ≤ p.N := by nlinarith [w.hN,sq_sqrt hp.le,p.nlarge,w.hk,sq_nonneg (√p.N-1)]
  have hq : 1 ≤ loss p K := le_add_of_nonneg_right (by positivity)
  have hq₀ : 0 < loss p K := by linarith
  have hv : |u p n| ≤ 1 := by linarith [u_bd hn,p.he1]
  have hraw : |u p n| * ‖raw w n‖ ≤ 200*log p.N^5*loss p K :=
    (raw_cancel w zc rh hn).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : 3 ≤ 5)) (by norm_num)) hq₀.le)
  have h₁ : |u p n| * ‖amp w c n‖ ≤ 1100*log p.N^5*loss p K := by
    refine (mul_le_mul_of_nonneg_left (amp_approx zc rh hc n) (abs_nonneg _)).trans ?_
    linarith only [hraw, mul_le_mul_of_nonneg_right (hv.trans hq)
      (by positivity : 0 ≤ log p.N^5),show 0 ≤ log p.N^5*loss p K by positivity]
  have h₂ : ‖amp w c n‖ ≤ 48*p.N*log p.N^5*loss p K := by
    refine (amp_size zc rh hc n).trans ?_
    calc
      _ ≤ 48*p.N*log p.N^5 := by gcongr <;> norm_num
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hq
  refine (mul_le_mul_of_nonneg_right (rad_log hn) (norm_nonneg _)).trans ?_
  linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hp.le,
    show 0 ≤ (p.N:ℝ)*log p.N^5*loss p K by positivity]

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

def mirror (v : Packet p K) (n : ℕ) :=
  sn13E (v.a * (u p n + u p (p.N-n)))

def mix (w v : Packet p K) (n : ℕ) :=
  amp w (fun _ => 1) n * amp v (invC K) (p.N-n) * mirror v n

set_option maxHeartbeats 1250000 in
lemma mix_size (w v : Packet p K) (zc : znZ) (rh : RiemannHypothesis) (n : ℕ) :
    ‖mix w v n‖ ≤ 2304*K^2*log p.N^6 := by
  rw [mix,norm_mul,norm_mul,mirror,sn13En,mul_one]
  have hk := w.kp
  have hl : 0 < log p.N := by linarith [p.logs]
  exact (mul_le_mul (amp_size zc rh (ones w) _) (amp_size zc rh (inverse v) _)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

set_option maxHeartbeats 1250000 in
lemma prod_diff (a b c d e f : ℂ) (hf : ‖f‖ = 1) :
    ‖a*b*c-d*e*f‖ ≤ ‖a‖*‖b‖*‖c-f‖+(‖a-d‖*‖b‖+‖d‖*‖b-e‖) := by
  rw [show a*b*c-d*e*f = a*b*(c-f)+((a-d)*b+d*(b-e))*f by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,hf,mul_one]
  exact add_le_add le_rfl ((norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul]))

set_option maxHeartbeats 1250000 in
lemma mix_arith {N r s L Q : ℝ} (hn : 0 < N) (hr : 0 < r) (hs : 0 < s)
    (hq : 1 ≤ Q) :
    (3000*N*L^5*Q/r)*(3000*N*L^5*Q/r)*(K^2*(16*r/N^2))+
    ((192*K^2*L^5/N)*(3000*N*L^5*Q/r)+(3000*N*L^5*Q/s)*(192*K^2*L^5/N)) ≤
      200000000*K^2*L^10*Q^2*(r⁻¹+s⁻¹) := by
  have h1 : Q ≤ Q^2 := by nlinarith
  have h2 : 0 ≤ Q := by linarith
  calc
    _ = (144000000*Q^2*r⁻¹+576000*Q*r⁻¹+576000*Q*s⁻¹)*(K^2*L^10) := by field_simp; ring
    _ ≤ (200000000*Q^2*(r⁻¹+s⁻¹))*(K^2*L^10) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hr).le,
        mul_le_mul_of_nonneg_right h1 (inv_pos.mpr hs).le,
        show 0 ≤ Q^2*r⁻¹ by positivity,show 0 ≤ Q^2*s⁻¹ by positivity]
    _ = _ := by ring

set_option maxHeartbeats 1250000 in
lemma mix_step (w v : Packet p K) (zc : znZ) (rh : RiemannHypothesis) {n : ℕ}
    (hn : n ∈ Ico p.a p.b) :
    ‖mix w v n-mix w v (n+1)‖ ≤
      200000000*K^2*log p.N^10*loss p K^2*((rad p n)⁻¹+(rad p (n+1))⁻¹) := by
  obtain ⟨ha,hb⟩ := mem_steps (p:=p) hn
  obtain ⟨ht,he⟩ := reflect_step (p:=p) hn
  have hl : 0 < log p.N := by linarith [p.logs]
  have hp := p.pos
  have hk := w.kp
  have hq : 1 ≤ loss p K := le_add_of_nonneg_right (by positivity)
  have hq₀ : 0 < loss p K := by linarith
  have hr := rad_pos p n
  have hs := rad_pos p (n+1)
  have ha₁ := (le_div_iff₀' hr).mpr (amp_rad zc rh (ones w) ha)
  have ha₂ := (le_div_iff₀' hs).mpr (amp_rad zc rh (ones w) hb)
  have hb₁ := amp_rad zc rh (inverse v) (reflect_mem ha)
  rw [rad_mirror ha] at hb₁
  have hb₂ := (le_div_iff₀' hr).mpr hb₁
  have hd₁ := amp_step zc rh (ones w) hn
  have hd₂ := amp_step zc rh (inverse v) ht
  rw [he,norm_sub_rev] at hd₂
  have ht₁ : ‖mirror v n-mirror v (n+1)‖ ≤ K^2*(16*rad p n/(p.N:ℝ)^2) := by
    refine (wave_diff _ _).trans ?_
    rw [← mul_sub,abs_mul,abs_of_pos v.ap]
    exact mul_le_mul v.hi (mirror_log hn) (abs_nonneg _) (sq_nonneg _)
  unfold mix
  refine (prod_diff _ _ _ _ _ _ (sn13En _)).trans (le_trans ?_ (mix_arith hp hr hs hq))
  exact add_le_add (mul_le_mul (mul_le_mul ha₁ hb₂ (norm_nonneg _) (by positivity)) ht₁
    (norm_nonneg _) (by positivity)) (add_le_add (mul_le_mul hd₁ hb₂ (norm_nonneg _)
    (by positivity)) (mul_le_mul ha₂ hd₂ (norm_nonneg _) (by positivity)))

set_option maxHeartbeats 1250000 in
lemma rad_steps {j : ℕ} (hj : j ∈ p.I) :
    (∑ n ∈ Ico p.a j, ((rad p n)⁻¹+(rad p (n+1))⁻¹)) ≤ 8*log p.N := by
  have h (n : ℕ) (hn : n ∈ Ico p.a j) : n ∈ Ico p.a p.b :=
    mem_Ico.mpr ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.trans_le (mem_Icc.mp hj).2⟩
  have h' (S : Finset ℕ) (hs : S ⊆ p.I) : ∑ n ∈ S, (rad p n)⁻¹ ≤ 4*log p.N :=
    (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (inv_pos.mpr (rad_pos p i)).le)).trans (rad_sum p)
  have ht := h' ((Ico p.a j).image (fun i => i+1)) (by
    intro i hi
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hi
    exact (mem_steps (p:=p) (h m hm)).2)
  rw [sum_image (by intro i _ k _ he;exact Nat.add_right_cancel he)] at ht
  rw [sum_add_distrib]
  exact (add_le_add (h' _ (fun i hi => (mem_steps (p:=p) (h i hi)).1)) ht).trans_eq (by ring)

set_option maxHeartbeats 1250000 in
lemma mix_var (w v : Packet p K) (zc : znZ) (rh : RiemannHypothesis)
    (j : ℕ) (hj : j ∈ p.I) :
    ‖mix w v j‖ + ∑ n ∈ Ico p.a j, ‖mix w v n-mix w v (n+1)‖ ≤
      2000000000*K^2*log p.N^11*loss p K^2 := by
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  have hk := w.kp
  have hq : 1 ≤ loss p K := le_add_of_nonneg_right (by positivity)
  have he : ‖mix w v j‖ ≤ 2304*K^2*log p.N^11*loss p K^2 := by
    refine (mix_size w v zc rh j).trans (le_trans ?_
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq)))
    gcongr <;> norm_num
  have hd := mul_le_mul_of_nonneg_left (rad_steps hj)
    (by positivity : 0 ≤ 200000000*K^2*log p.N^10*loss p K^2)
  rw [Finset.mul_sum] at hd
  refine (add_le_add he ((sum_le_sum (fun n hn => mix_step w v zc rh (n:=n) (mem_Ico.mpr
    ⟨(mem_Ico.mp hn).1,(mem_Ico.mp hn).2.trans_le (mem_Icc.mp hj).2⟩))).trans hd)).trans ?_
  linarith only [show 0 ≤ K^2*log p.N^11*loss p K^2 by positivity]

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

variable {C : ℝ}

set_option maxHeartbeats 1250000 in
lemma pref_raw (zc : znZ) (rh : RiemannHypothesis) (hC : 0 < C) (hp : Prime C)
    (w : Packet p K) : Pref p (fun n => z n*raw w n) (12*K*log p.N^3*(C*√p.N*log p.N^2)) := by
  intro j hj hj'
  have he : (∑ n ∈ Icc p.a j, z n * raw w n) =
      ∑ y ∈ w.J, (znM y:ℂ) * ∑ n ∈ Icc p.a j, twist p y n := by
    unfold raw twist
    simp only [Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (w.mass zc rh) (by positivity)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun y hy => ?_
  rw [norm_mul,Complex.norm_natCast]
  have ht := w.range_y hy
  exact mul_le_mul_of_nonneg_left (hp p y (by rw [abs_of_pos ht.1]; exact ht.2.1)
    j hj hj') (by positivity)

set_option maxHeartbeats 1250000 in
lemma pref_part (zc : znZ) (rh : RiemannHypothesis) (hC : 0 < C) (hp : Prime C)
    (w : Packet p K) : Pref p (fun n => z n*part w n) (120*C*K*log p.N^5) := by
  intro j hj hj'
  have h := (pref_raw zc rh hC hp w).forward.invRoot j hj hj'
  have he : (∑ n ∈ Icc p.a j, z n * part w n) =
      -(∑ n ∈ Icc p.a j, ((1/√n:ℝ):ℂ)*((tap p n:ℂ)*(z n * raw w n))) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun n _ => ?_
    unfold part
    push_cast
    ring
  rw [he,norm_neg]
  have hq := sqrt_pos.mpr p.pos
  exact h.trans_eq (by field_simp;ring)

def edge (Γ : Finset ℝ) (v : ℝ) :=
  ∑ y ∈ Γ, (znM y:ℂ)*(wave v y/rho y)

def base (w : Packet p K) (n : ℕ) := -(√n:ℂ)*edge w.J (u p n)
def V (w : Packet p K) (n : ℕ) := (tap p n:ℂ)*base w n

set_option maxHeartbeats 1250000 in
lemma amp_factor (w : Packet p K) (c : ℝ → ℂ) (n : ℕ) :
    amp w c n * sn13E (w.a*u p n) =
      ∑ y ∈ w.J, (znM y:ℂ)*c y*sn13E (y*u p n) := by
  rw [amp,Finset.sum_mul]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc,← exp_add,show (y-w.a)*u p n + w.a*u p n = y*u p n by ring]

set_option maxHeartbeats 1250000 in
lemma fact_raw (w : Packet p K) (n : ℕ) :
    raw w n = amp w (fun _ => 1) n * sn13E (w.a*u p n) := by
  simp only [amp_factor,mul_one,raw]

set_option maxHeartbeats 1250000 in
lemma fact_edge (w : Packet p K) (n : ℕ) :
    ((K^2:ℝ):ℂ)*edge w.J (u p n) = amp w (invC K) n * sn13E (w.a*u p n) := by
  rw [amp_factor,edge,Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  unfold invC wave sn13E
  ring

set_option maxHeartbeats 1250000 in
lemma base_size (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis) {n : ℕ}
    (hn : n ∈ p.I) : ‖base w n‖ ≤ 48*K*log p.N^3*√p.N/K^2 := by
  have hk := w.kp
  have hl : 0 < log p.N := by linarith [p.logs]
  have he := congrArg norm (fact_edge w n)
  rw [norm_mul,norm_mul,sn13En,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at he
  rw [base,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
    le_div_iff₀ (by positivity),mul_comm _ (K^2),mul_left_comm (K^2),he,mul_comm]
  exact mul_le_mul (amp_size zc rh (inverse w) n) (sqrt_le_sqrt (by exact_mod_cast p.nhi hn))
    (sqrt_nonneg _) (by positivity)

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

set_option maxHeartbeats 1250000 in
lemma unit_right {H H' : ℝ → ℂ} {k : ℝ}
    (hder : ∀ t ∈ Set.uIcc k (k + 1), HasDerivAt H (H' t) t)
    (hcont : ContinuousOn H' (Set.uIcc k (k + 1))) :
    ‖H (k+1) - ∫ t in k..(k + 1), H t‖ ≤ ∫ t in k..(k + 1), ‖H' t‖ := by
  have hk : k ≤ k + 1 := by linarith
  have hHc : ContinuousOn H (Set.uIcc k (k + 1)) := fun t ht => (hder t ht).continuousAt.continuousWithinAt
  have heq : H (k+1) - ∫ t in k..(k + 1), H t = ∫ t in k..(k + 1), (H (k+1) - H t) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hHc.intervalIntegrable,
      intervalIntegral.integral_const]
    simp
  rw [heq]
  have hsub (t : ℝ) (ht : t ∈ Set.Ioc k (k + 1)) : ‖H (k+1) - H t‖ ≤ ∫ s in k..(k + 1), ‖H' s‖ := by
    have hsub' : Set.uIcc t (k+1) ⊆ Set.uIcc k (k+1) := by
      rw [Set.uIcc_of_le ht.2,Set.uIcc_of_le hk]
      exact Set.Icc_subset_Icc ht.1.le le_rfl
    have hftc : H (k+1) - H t = ∫ s in t..(k+1), H' s := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
      · intro s hs
        exact hder s (hsub' hs)
      · exact hcont.intervalIntegrable.mono_set hsub'
    rw [hftc]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.2).trans ?_
    exact intervalIntegral.integral_mono_interval ht.1.le ht.2 le_rfl
      (ae_of_all _ fun _ => norm_nonneg _) hcont.norm.intervalIntegrable
  refine (intervalIntegral.norm_integral_le_of_norm_le hk (ae_of_all _ hsub) intervalIntegrable_const).trans ?_
  rw [intervalIntegral.integral_const]
  simp

set_option maxHeartbeats 1250000 in
lemma packet_deriv (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis)
    {u : ℝ} (hu : (p.N : ℝ) / 4 ≤ u) :
    ‖f_c' w.J p.X u‖ ≤ 192*K*log p.N^3/p.N := by
  have hNp := p.pos
  have hu0 : 0 < u := by linarith
  have hsu : Real.sqrt p.N / 2 ≤ Real.sqrt u := by
    have h1 : Real.sqrt p.N / 2 = Real.sqrt (p.N / 4 : ℝ) := by
      rw [Real.sqrt_div hNp.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [h1]
    exact Real.sqrt_le_sqrt hu
  have hsu' : (Real.sqrt u)⁻¹ ≤ 2 / Real.sqrt p.N := by
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hu0)]
    calc (1 : ℝ) ≤ (Real.sqrt u / (Real.sqrt p.N / 2)) := by
          rw [le_div_iff₀ (by positivity)]; linarith
      _ = 2 / Real.sqrt p.N * Real.sqrt u := by ring
  unfold f_c'
  refine (norm_sum_le _ _).trans ?_
  have hb2 : ∀ y ∈ w.J,
      ‖(znM y : ℂ) * (((-1 / 2 : ℂ) + (y : ℂ) * Complex.I) / (u : ℂ) * fc_term p.X y u)‖ ≤
        (znM y : ℝ) * ((2 * Real.sqrt p.N / u) * (2 / Real.sqrt p.N)) := fun y hy => by
    obtain ⟨hy1, hy2, _⟩ := w.range_y hy
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, fc_term_norm hu0, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hu0]
    have hn1 : ‖(-1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ≤ 2 * Real.sqrt p.N := by
      have ht := norm_add_le (-1 / 2 : ℂ) ((y : ℂ) * Complex.I)
      have hhalf : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [hhalf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        Complex.norm_I, mul_one] at ht
      linarith [p.sqrt]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (div_le_div_of_nonneg_right hn1 hu0.le) hsu' (by positivity) (by positivity))
      (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hb2).trans ?_
  rw [← Finset.sum_mul]
  have hsn : 0 < Real.sqrt p.N := Real.sqrt_pos.mpr hNp
  have hl : 0 < log p.N := by linarith [p.logs]
  have hk := w.kp
  refine (mul_le_mul (w.mass zc rh) (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hu) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp
  <;> ring

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

-- Integrate each term using the verified primitive from N04cV2.Sec3.
set_option maxHeartbeats 1250000 in
lemma primitive {Γ : Finset ℝ} {A B X a b : ℝ} (ha : 10 ≤ A) (hX : 0 < X)
    (ha0 : 0 < a) (hab' : a ≤ b)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    (∫ v in a..b, f_c Γ X v) =
      ((√a:ℝ):ℂ)*edge Γ (log (a/X)) - ((√b:ℝ):ℂ)*edge Γ (log (b/X)) := by
  have hfc_cont (y : ℝ) : ContinuousOn (fc_term X y) (Set.uIcc a b) := by
    have hlog : ContinuousOn (fun v : ℝ => Real.log (v / X)) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab']
      exact (continuousOn_id (s := Set.Icc a b)).div_const X |>.log fun v hv =>
        div_ne_zero (ha0.trans_le hv.1).ne' hX.ne'
    refine ContinuousOn.mul ?_ (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog))))
    rw [Set.uIcc_of_le hab']
    exact ((Complex.continuous_ofReal.comp_continuousOn Real.continuous_sqrt.continuousOn).inv₀ fun v hv => by
      dsimp; exact_mod_cast (Real.sqrt_pos.mpr (ha0.trans_le hv.1)).ne').neg
  have heq : ∫ v in a..b, f_c Γ X v =
      ∑ y ∈ Γ, (znM y : ℂ) *
        (-(((Real.sqrt b : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) -
          (-(((Real.sqrt a : ℝ) : ℂ) * Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) /
            ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)))) := by
    have hsum_eq : (fun v => f_c Γ X v) = fun v => ∑ y ∈ Γ, (znM y : ℂ) * fc_term X y v := by
      ext v; exact fc_eq_sum Γ X v
    rw [hsum_eq, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hy0 : 0 < y := (by linarith : (0 : ℝ) < A).trans ((hΓ y).mp hy).1
      simpa [neg_mul, neg_div] using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -((Real.sqrt t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))
        (fun v hv => by
          rw [Set.uIcc_of_le hab'] at hv
          exact hasDerivAt_fc_anti hX (ha0.trans_le hv.1) hy0) (hfc_cont y).intervalIntegrable
    · exact fun y _ => (continuousOn_const.mul (hfc_cont y)).intervalIntegrable
  rw [heq,edge,edge,Finset.mul_sum,Finset.mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by unfold wave rho; ring


set_option maxHeartbeats 1250000 in
lemma one_step (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis)
    {i : ℕ} (hi : i ∈ Ico p.a p.b) :
    ‖f_c w.J p.X (i+1:ℕ) - (base w (i+1)-base w i)‖ ≤ 192*K*log p.N^3/p.N := by
  have ht := (mem_steps (p:=p) hi).1
  have hx : 0 < p.X := by linarith [p.x]
  have ha := p.npos ht
  have hab : (i:ℝ) ≤ (i:ℝ)+1 := by linarith
  have he : base w (i+1) - base w i = ∫ t in (i:ℝ)..(i+1:ℝ), f_c w.J p.X t := by
    rw [primitive (p.hA.trans w.hA) hx ha hab w.full,base,base,u,u,Nat.cast_add,Nat.cast_one]
    ring
  rw [he,Nat.cast_add,Nat.cast_one]
  refine (unit_right (H':=f_c' w.J p.X) (fun t h => ?_)
    (f_c_continuousOn_deriv ha hab hx).1).trans ?_
  · rw [Set.uIcc_of_le hab] at h
    exact hasDerivAt_f_c hx (ha.trans_le h.1)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=192*K*log p.N^3/p.N) ?_).trans_eq ?_
  · intro t h
    rw [Set.uIoc_of_le hab] at h
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact packet_deriv w zc rh ((p.lower ht).trans h.1.le)
  simp

def remSum (w : Packet p K) (n : ℕ) := (∑ j ∈ Icc p.a n, part w j) - V w n
def scale (p : Band) (K : ℝ) := K*log p.N^3*√p.N/K^2

set_option maxHeartbeats 1250000 in
lemma scale_pos (p : Band) (hk : 0 < K) : 0 < scale p K := by
  have hl : 0 < log p.N := by linarith [p.logs]
  have hp := p.pos
  unfold scale
  positivity

set_option maxHeartbeats 1250000 in
lemma scale_ge (w : Packet p K) : K*log p.N^3 ≤ scale p K := by
  have hl : 0 < log p.N := by linarith [p.logs]
  have hk := w.kp
  exact (le_div_iff₀ (sq_pos_of_pos hk)).mpr (mul_le_mul_of_nonneg_left w.hN (by positivity))

set_option maxHeartbeats 1250000 in
lemma V_size (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis) {n : ℕ} (hn : n ∈ p.I) :
    ‖V w n‖ ≤ 48*scale p K := by
  rw [V,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine (mul_le_of_le_one_left (norm_nonneg _) (tap_le p n)).trans
    ((base_size w zc rh hn).trans_eq ?_)
  unfold scale
  ring

set_option maxHeartbeats 1250000 in
lemma rem_init (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis) :
    ‖remSum w p.a‖ ≤ 96*scale p K := by
  have ha : p.a ∈ p.I := mem_Icc.mpr ⟨le_rfl,p.hab⟩
  have h₀ : (1:ℝ) ≤ p.a := by linarith [p.lower ha,p.nlarge]
  have hf : ‖part w p.a‖ ≤ 48*K*log p.N^3 := by
    rw [part,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (tap_le p p.a)).trans ?_
    rw [norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
      fact_raw,norm_mul,sn13En,mul_one]
    have hh : 1 ≤ √p.a := by simpa using sqrt_le_sqrt h₀
    exact (div_le_self (norm_nonneg _) hh).trans (amp_size zc rh (ones w) p.a)
  rw [remSum,Icc_self,sum_singleton]
  refine (norm_sub_le _ _).trans ?_
  linarith only [hf,V_size w zc rh ha,scale_ge w]

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

set_option maxHeartbeats 1250000 in
lemma rem_step (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis)
    {i : ℕ} (h : i ∈ Ico p.a p.b) :
    ‖remSum w (i+1) - remSum w i‖ ≤ 384*scale p K/p.N := by
  have ha := (mem_Ico.mp h).1
  have hI : Icc p.a (i+1) = insert (i+1) (Icc p.a i) := by
    ext; simp only [mem_insert,mem_Icc]; omega
  have he : remSum w (i+1) - remSum w i =
      (tap p (i+1):ℂ)*(f_c w.J p.X (i+1:ℕ) - (base w (i+1)-base w i)) +
      ((tap p i:ℂ)-(tap p (i+1):ℂ))*base w i := by
    rw [remSum,remSum,hI,sum_insert (by simp),V,V,
      show part w (i+1) = (tap p (i+1):ℂ)*f_c w.J p.X (i+1:ℕ) from rfl]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,← Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  have hp := p.pos
  refine (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (tap_le p _)).trans
    (one_step w zc rh h)) (mul_le_mul (tap_step h)
    (base_size w zc rh (mem_steps (p:=p) h).1) (norm_nonneg _) (by positivity))).trans ?_
  calc
    _ = 192*(K*log p.N^3)/p.N+192*scale p K/p.N := by unfold scale;ring
    _ ≤ 192*scale p K/p.N+192*scale p K/p.N := by
      gcongr; exact scale_ge w
    _ = _ := by ring

set_option maxHeartbeats 1250000 in
lemma last_reflect (p : Band) : p.N-p.b = p.a := by
  have h₁ := mem_Icc.mp (reflect_mem (p:=p) (n:=p.a) (mem_Icc.mpr ⟨le_rfl,p.hab⟩))
  have h₂ := mem_Icc.mp (reflect_mem (p:=p) (n:=p.b) (mem_Icc.mpr ⟨p.hab,le_rfl⟩))
  omega

set_option maxHeartbeats 1250000 in
lemma rem_var (w : Packet p K) (zc : znZ) (rh : RiemannHypothesis) :
    ‖remSum w (p.N-p.b)‖ +
      (∑ n ∈ Ico p.a p.b, ‖remSum w (p.N-n)-remSum w (p.N-(n+1))‖) ≤ 480*scale p K := by
  have hp := p.pos
  have hs := scale_pos p w.kp
  rw [last_reflect]
  refine (add_le_add (rem_init w zc rh) (sum_steps (p:=p) (j:=p.b)
    (mem_Icc.mpr ⟨p.hab,le_rfl⟩) (show 0 ≤ 384*scale p K/p.N by positivity) _ ?_)).trans_eq ?_
  · intro n hn
    obtain ⟨hi,he⟩ := reflect_step (p:=p) hn
    simpa only [he] using rem_step w zc rh hi
  field_simp
  <;> ring

set_option maxHeartbeats 1250000 in
lemma r_sum {C : ℝ} (w v : Packet p K) (zc : znZ) (rh : RiemannHypothesis)
    (hc : 0 < C) (hp : Prime C) :
    ‖∑ n ∈ p.I, z n*part w n*remSum v (p.N-n)‖ ≤ 57600*C*√p.N*log p.N^8 := by
  have hh := pref_part zc rh hc hp w
  have hk := w.kp
  have h := phaseAbel p.hab (fun n => remSum v (p.N-n)) _ hh.nn
    (fun j hj hj' => hh j hj hj')
  simp only [mul_comm (remSum v _)] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (rem_var v zc rh) hh.nn).trans_eq ?_)
  unfold scale
  field_simp
  <;> ring

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

set_option maxHeartbeats 1250000 in
lemma main_identity (w v : Packet p K) (n : ℕ) :
    ((K^2:ℝ):ℂ)*(z n*part w n*V v (p.N-n)) =
      ((1/√n:ℝ):ℂ) * ((√(p.N-n:ℕ):ℂ) * ((tap p (p.N-n):ℂ) *
        ((tap p n:ℂ)*(mix w v n*twist p (w.a-v.a) n)))) := by
  have he : mirror v n * sn13E ((w.a-v.a)*u p n) =
      sn13E (w.a*u p n) * sn13E (v.a*u p (p.N-n)) := by
    rw [mirror,← exp_add,← exp_add]
    congr 1
    ring
  have hv : ((K^2:ℝ):ℂ)*V v (p.N-n) =
      (tap p (p.N-n):ℂ)* (-(√(p.N-n:ℕ):ℂ)*
        (amp v (invC K) (p.N-n) * sn13E (v.a*u p (p.N-n)))) := by
    rw [← fact_edge,V,base]
    ring
  have hm : mix w v n*twist p (w.a-v.a) n =
      z n * (amp w (fun _ => 1) n * amp v (invC K) (p.N-n)) *
        (sn13E (w.a*u p n) * sn13E (v.a*u p (p.N-n))) := by
    rw [← he,mix,twist]
    ring
  rw [mul_left_comm _ (z n*part w n),hv,part,fact_raw,hm,Complex.ofReal_div,Complex.ofReal_one]
  ring

set_option maxHeartbeats 1250000 in
lemma v_sum {C : ℝ} (w v : Packet p K) (zc : znZ) (rh : RiemannHypothesis)
    (hp : Prime C) :
    ‖∑ n ∈ p.I, z n*part w n*V v (p.N-n)‖ ≤
      100000000000*C*√p.N*log p.N^13*loss p K^2 := by
  have ha := w.hi.trans w.hN
  have hb := v.hi.trans v.hN
  have ht : |w.a-v.a| ≤ √p.N := abs_le.mpr ⟨by linarith [w.ap],by linarith [v.ap]⟩
  have hm := (hp p (w.a-v.a) ht).weight (mix w v) (mix_var w v zc rh)
  have he := hm.forward.backward.root.invRoot p.b p.hab le_rfl
  have hk := w.kp
  have hq := sqrt_pos.mpr p.pos
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  rw [show K^2 = ‖((K^2:ℝ):ℂ)‖ by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)],
    ← norm_mul,Finset.mul_sum]
  simp only [main_identity]
  refine he.trans_eq ?_
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  field_simp
  <;> ring

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

set_option maxHeartbeats 1250000 in
lemma split_triangle (w v : Packet p K) :
    triangle p (wide p) (fun n m => z n*part w n*part v m) =
      (∑ n ∈ p.I, z n*part w n*V v (p.N-n)) +
       ∑ n ∈ p.I, z n*part w n*remSum v (p.N-n) := by
  rw [narrow,triangle,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have ha := p.nhi hn
  have hb := (mem_Icc.mp (reflect_mem hn)).2
  have he : p.I.filter (fun m => n+m ≤ p.N) = Icc p.a (p.N-n) := by
    ext; simp only [Band.I,mem_filter,mem_Icc];omega
  rw [← sum_filter,he,remSum,← mul_add,add_sub_cancel,Finset.mul_sum]

set_option maxHeartbeats 1250000 in
lemma loss_growth (w : Packet p K) (he : p.η = (p.N:ℝ)^(-1/10:ℝ)) :
    √p.N*loss p K^2 ≤ 4*(p.N:ℝ)^(3/5:ℝ) := by
  have hn := p.pos
  have hk : K ≤ (p.N:ℝ)^(1/4:ℝ) := by
    have hs := sqrt_le_sqrt w.hN
    rw [sqrt_sq w.kp.le,sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul hn.le] at hs
    norm_num at hs
    exact hs
  have hq : K*p.η^2 ≤ (p.N:ℝ)^(1/20:ℝ) := by
    refine (mul_le_mul_of_nonneg_right hk (sq_nonneg p.η)).trans_eq ?_
    rw [he,← rpow_mul_natCast hn.le,← rpow_add hn]
    norm_num
  have hl : loss p K ≤ 2*(p.N:ℝ)^(1/20:ℝ) := by
    unfold loss
    linarith only [hq,one_le_rpow (show 1 ≤ (p.N:ℝ) by linarith [p.nlarge])
      (by norm_num : (0:ℝ) ≤ 1/20)]
  have hk' := w.kp
  have hh : 0 ≤ loss p K := by unfold loss;positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh hl 2) (sqrt_nonneg _)).trans_eq ?_
  rw [mul_pow,← rpow_mul_natCast hn.le,sqrt_eq_rpow, mul_left_comm,← rpow_add hn]
  norm_num

def bound (C : ℝ) := 800000460800*C

set_option maxHeartbeats 1250000 in
lemma pair_bound {C : ℝ} (w v : Packet p K) (zc : znZ) (rh : RiemannHypothesis)
    (hc : 0 < C) (hp : Prime C) (he : p.η = (p.N:ℝ)^(-1/10:ℝ)) :
    ‖2*triangle p (wide p) (fun n m => z n*part w n*part v m)‖ ≤
      bound C*(p.N:ℝ)^(3/5:ℝ)*log p.N^13 := by
  have hk := w.kp
  have hl : 1 ≤ log p.N := by linarith [p.logs]
  have hq : 1 ≤ loss p K := le_add_of_nonneg_right (by positivity)
  rw [split_triangle,norm_mul,Complex.norm_ofNat]
  have h₁ := (norm_add_le _ _).trans (add_le_add (v_sum w v zc rh hp)
    (r_sum w v zc rh hc hp))
  refine (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have h₂ : 57600*C*√p.N*log p.N^8 ≤ 57600*C*√p.N*log p.N^13*loss p K^2 := by
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hq))
    gcongr <;> norm_num
  calc
    _ ≤ 2*(100000000000*C*√p.N*log p.N^13*loss p K^2+57600*C*√p.N*log p.N^13*loss p K^2) := by linarith only [h₂]
    _ = (200000115200*C*log p.N^13)*(√p.N*loss p K^2) := by ring
    _ ≤ (200000115200*C*log p.N^13)*(4*(p.N:ℝ)^(3/5:ℝ)) :=
      mul_le_mul_of_nonneg_left (loss_growth w he) (by positivity)
    _ = _ := by unfold bound; ring

end
end BZ01

namespace BZ01
noncomputable section
open Real Finset Filter MeasureTheory ND5 TriangleLogSavingN04cV2
open Complex (I)
variable {p : Band} {K : ℝ}

set_option maxHeartbeats 1250000 in
lemma grid_small {N : ℕ} (hl : 1 ≤ log N) (h : log N^24 ≤ √N) :
    log N^2 ≤ √((N:ℝ)^(1/4:ℝ)) := by
  have h₁ := (pow_le_pow_right₀ hl (by decide : 8 ≤ 24)).trans h
  have h₂ := sqrt_le_sqrt (sqrt_le_sqrt h₁)
  rw [show log N^8 = ((log N^2)^2)^2 by ring,sqrt_sq (sq_nonneg _),
    sqrt_sq (sq_nonneg _)] at h₂
  have he : √(√N) = (N:ℝ)^(1/4:ℝ) := by
    rw [sqrt_eq_rpow,sqrt_eq_rpow,← rpow_mul (by positivity : (0:ℝ) ≤ N)]
    norm_num
  rwa [he] at h₂

variable {W : ℕ} {t : ℕ → ℝ}

set_option maxHeartbeats 1250000 in
lemma grid_hi (g : Grid p.A p.B (log p.N^2) W t) {i : ℕ} (hi : i ≤ W) :
    t i ≤ p.B := (rising g hi le_rfl).trans_eq g.last

def packetAt (g : Grid p.A p.B (log p.N^2) W t) (i : ℕ) (hi : i < W)
    (T : ℝ) (hu : T ≤ p.B) (h₁ : t i ≤ T) (h₂ : T ≤ 4*t i) : Packet p (√T) :=
  let ha := p.hA.trans (left_le g hi.le)
  let ht : 0 ≤ T := by linarith
  { a := t i
    b := t (i+1)
    hk := by simpa using sqrt_le_sqrt (show 1 ≤ T by linarith)
    hN := by rw [sq_sqrt ht];exact hu.trans p.hB
    hA := left_le g hi.le
    hB := grid_hi (p:=p) g hi
    hab := (g.step i hi).1.le
    lo := by rw [sq_sqrt ht]; exact h₂
    hi := by rw [sq_sqrt ht]; exact h₁
    width := by
      have h := (g.step i hi).2.le.trans (min_le_right _ _)
      linarith only [h,mul_le_mul_of_nonneg_right (sqrt_le_sqrt h₁) (sq_nonneg (log p.N))] }

end
end BZ01

open Filter Real Finset MeasureTheory ND5 BZ01 TriangleLogSavingN04cV2
set_option maxHeartbeats 2200000 in

theorem Conjectures.TriangleLogSaving.Bz01 : (RiemannHypothesis →
let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
let takeBlock : ℝ → ℕ → ℝ → Finset ℝ → Prop := fun A cap B Γ =>
  full (Set.Ioc A B) Γ ∧ B ∈ Γ ∧ (∑ y ∈ Γ, mult y) ≤ cap ∧
  ∃ d : ℝ, B < d ∧ 0 < mult d ∧ (∀ y : ℝ, B < y → y < d → mult y = 0) ∧
    cap < (∑ y ∈ Γ, mult y) + mult d
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let X := (N:ℝ)/2
let L := Real.log X
let A := (N:ℝ)^(1/4:ℝ)
let x₀ := X*(1-(N:ℝ)^(-1/10:ℝ))
let cap := ⌊Real.sqrt x₀/4⌋₊
∃ (B : ℝ) (Γ : Finset ℝ), takeBlock A cap B Γ ∧
∃ (W : ℕ) (t : ℕ → ℝ), 0 < W ∧ t 0 = A ∧ t W = B ∧
 (∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) ∧
let J := fun i : ℕ => Γ.filter fun y => t i < y ∧ y ≤ t (i+1)
let Z := fun (i : ℕ) (u : ℝ) => ∑ y ∈ J i, (mult y:ℂ)*e (y*Real.log u)
let f := fun (i a : ℕ) => -Z i ((a:ℝ)/X)/(Real.sqrt a:ℂ)
let sinc : ℝ → ℝ := fun u => if u = 0 then 1 else Real.sin u/u
let φ := fun (i a : ℕ) => (sinc (Real.pi*Real.log ((a:ℝ)/X)/L):ℂ)*f i a
let I := (Finset.Icc 1 N).filter (fun a : ℕ => x₀ ≤ (a:ℝ))
let T : (ℕ → ℕ → ℂ) → ℂ := fun h =>
  ∑ a ∈ I, ∑ b ∈ I, if a+b ≤ N then h a b else 0
let z : ℕ → ℂ := fun a => ((ArithmeticFunction.vonMangoldt a - 1:ℝ):ℂ)
let E := fun i j : ℕ => 2*T (fun a b => z a * φ i a * φ j b)
let H : ℕ := ⌊(N:ℝ)^(1/10:ℝ)⌋₊
let P := Finset.range W ×ˢ Finset.range W
(∑ ij ∈ P.filter (fun ij => Nat.dist ij.1 ij.2 ≤ H), ‖E ij.1 ij.2‖) ≤
 ε*(N:ℝ)*(Real.log N)^3) := by
  intro rh ρ mult full takeBlock e ε hε
  have zc : sn13ZnZ := Conjectures.Goldbach.ZetaZeroCountExplicit
  obtain ⟨C,hC,ht⟩ := prime_exists rh
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (ND5.large.and (close_near (show 0 < BZ01.bound C by unfold BZ01.bound;positivity) hε))
  obtain ⟨N₁,h100,hh⟩ := Conjectures.TriangleLogSaving.SN1V2 rh
  refine ⟨max N₀ N₁, le_trans h100 (le_max_right _ _), ?_⟩
  intro N hN X L A x₀ cap
  obtain ⟨⟨h200,ha12,hla,hc,hx,hl4,hlog,he1,hex,_,h24⟩,hs⟩ := hN₀ N ((le_max_left _ _).trans hN)
  obtain ⟨hun,hwin⟩ := hh N ((le_max_right _ _).trans hN)
  obtain ⟨B,⟨Γ,hg,hB,hm,hnext⟩,_⟩ := hun
  obtain ⟨⟨W,t,hw,ht0,htw,hstep⟩,_⟩ := hwin B ⟨Γ,hg,hB,hm,hnext⟩
  refine ⟨B,Γ,⟨hg,hB,hm,hnext⟩,W,t,hw,ht0,htw,hstep,?_⟩
  intro J Z f sinc φ I T z E H P
  have ha : 10 ≤ A := le_trans (by norm_num : (10:ℝ) ≤ 12) ha12
  let η := (N:ℝ)^(-1/10:ℝ)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/4 := he1
  have hX : X = (N:ℝ)/2 := rfl
  have hx' : 4 ≤ X := hx
  have hx0 : x₀ = X*(1-η) := rfl
  have hAB : A ≤ B := ((hg B).mp hB).1.1.le
  have hg' : ∀ y, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < sn13ZnM y := by
    intro y
    rw [hg y]
    exact and_assoc
  have hcap : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ √N/4 := by
    have h1 : ((∑ y ∈ Γ, sn13ZnM y : ℕ) : ℝ) ≤ cap := Nat.cast_le.mpr hm
    have h2 : (cap:ℝ) ≤ √x₀/4 := Nat.floor_le (by positivity)
    have h3 : √x₀ ≤ √N := sqrt_le_sqrt (by rw [hx0]; nlinarith only [hX,hx',he])
    linarith only [h1,h2,h3]
  have hb := sn13YnCap zc rh Γ ha hla hAB hg' hcap hc
  obtain ⟨_,hab,_,hi,ha₀,hb₀⟩ :=
    span_eq (show (N:ℝ) = 2*X by rw [hX]; ring) hx' he he' hex
  let p : Band := ⟨N,X,L,η,A,B,Γ,⌈X*(1-η)⌉₊,⌊X*(1+η)⌋₊,h200,hX,rfl,hl4,he,he',hex,
    ha,hla,hAB,hb,hg',hcap,hab,ha₀,hb₀,hi.symm⟩
  have g : Grid A B (log N^2) W t := ⟨by linarith only [ha],one_le_pow₀ hlog,
    grid_small hlog h24,ht0,htw,hstep⟩
  refine hs g hb E ?_
  intro i hi j hj h₁ h₂
  have hi' := left_le g hi.le
  have hj' := left_le g hj.le
  have hu : max (t i) (t j) ≤ B := max_le (grid_hi (p:=p) g hi.le) (grid_hi (p:=p) g hj.le)
  let w := packetAt (p:=p) g i hi (max (t i) (t j)) hu (le_max_left _ _)
    (max_le (by linarith only [hi',ha]) h₂)
  let v := packetAt (p:=p) g j hj (max (t i) (t j)) hu (le_max_right _ _)
    (max_le h₁ (by linarith only [hj',ha]))
  exact pair_bound w v zc rh hC ht rfl
