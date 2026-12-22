import Mathlib
import Conjectures.Erdos.P436.A09CutoffInverse
import Conjectures.Erdos.P436.A11Outer

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- AffineElliott.Far
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {A D α γ ε η : ℝ} {b : ℕ}

def nearby (c : Candidate) (ψ : DirichletCharacter ℂ b) (t X : ℝ) :=
  Aligned c.χ (ψ.ringHomComp (starRingEnd ℂ)) ∧ |c.t+t| ≤ 400+(2*log X)^8

theorem localize_test (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hγ : 0 < γ) (hη : 0 < η)
    (hα : 8*η ≤ α) (hε : ε+7*η ≤ γ/16) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D ε → ∀ z : ℝ, exp ((log X)^γ) ≤ z → z ≤ s.cutoff →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ∀ f B : ℕ → ℂ, CompleteDisk f → (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    (∀ p ∈ primes z, s.f p = f p) →
    264*x/(log X)^η < ‖tested ψ t x (marked s.cutoff f B)‖ → nearby c ψ t X := by
  filter_upwards [twist_witness hA hη hα,endpoint_growth,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop 1,
    separate_twists hGRH (show 1 ≤ D+A+A by linarith) hγ] with X hw h₀ hx hl hs
  intro s c had hc z hz hzy b hb hq ψ t ht x hp he f B hf hB ha hh
  obtain ⟨u,hu,hd⟩ := hw _ had.1 had.2 f B hf hB b ψ t x hp he hh
  have hu' := (hu.trans h₀).trans (self_le_rpow_of_one_le (by linarith) hA)
  have hm := difference_box hx hA hu' ht
  have h₁ := (distance_mono s.phase.1.disk c.χ c.t hzy).trans hc.2.2
  have h₂ := (distance_mono hf.disk _ _ hzy).trans hd
  have h₃ := mul_le_mul_of_nonneg_right hε (log_nonneg hl)
  have he' : 1 ≤ X := by linarith
  obtain ⟨e,k⟩ := hs z hz (hzy.trans had.2) s.f f s.phase.1 hf ha c.q b
    (hc.1.trans (rpow_le_rpow_of_exponent_le hl (by linarith)))
    (hq.trans (rpow_le_rpow_of_exponent_le hl (by linarith))) c.χ
    (ψ.ringHomComp (starRingEnd ℂ)) c.t (u-t)
    (hc.2.1.trans (rpow_le_rpow_of_exponent_le he' (by linarith)))
    (hm.trans (rpow_le_rpow_of_exponent_le he' (by linarith))) (by linarith only [h₁,h₂,h₃])
  refine ⟨e,?_⟩
  rw [abs_lt] at k
  rw [abs_le] at hu ⊢
  constructor <;> linarith

theorem far_saving (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 1 ≤ A) (hD : 1 ≤ D) (hγ : 0 < γ) (hη : 0 < η)
    (hα : 8*η ≤ α) (hε : ε+7*η ≤ γ/16) :
    ∀ᶠ X : ℝ in atTop, ∀ (s : PhaseSite) (c : Candidate), s.admissible X α →
    c.fits s X D ε → ∀ z : ℝ, exp ((log X)^γ) ≤ z → z ≤ s.cutoff →
    ∀ (b : ℕ) [NeZero b], (b:ℝ) ≤ (log X)^A → ∀ ψ : DirichletCharacter ℂ b,
    ∀ t : ℝ, |t| ≤ X^A → ∀ x : ℝ, 0 < x → |log x-log X| ≤ A*(log (log X))^2 →
    ¬nearby c ψ t X → ‖tested ψ t x (s.residual X z c.H)‖ ≤ 264*x/(log X)^η := by
  filter_upwards [localize_test hGRH hA hD hγ hη hα hε,eventually_gt_atTop 0] with X hw hx
  intro s c had hc z hz hzy b hb hq ψ t ht x hp he h
  have hh := hw s c had hc z hz hzy b hq ψ t ht x hp he
  refine tested_bound (tested_subtract s _ X z ψ t x)
    (s.amplitude_bound z c.phase hx) (le_of_not_gt (fun e => h
      (hh s.f s.B s.phase.1 s.bounded (fun _ _ => rfl) e))) ?_
  have hg := (s.model_phase z c.phase).1
  have ee : tested ψ t x (s.model z c.H) =
      tested ψ t x (marked s.cutoff (s.model z c.H) (s.model z c.H)) := by
    rw [unmarked hg.disk]
    exact sum_congr rfl fun n hn => by rw [positivePart,ite_eq_right (mem_Ioc.mp hn).1.ne']
  rw [ee]
  refine le_of_not_gt fun e => h (hh _ _ hg hg.2.1 ?_ e)
  intro p hp
  obtain ⟨pr,hz'⟩ := (primes_mem ((exp_pos _).le.trans hz)).mp hp
  exact (s.model_small c.phase pr.pos hz').symm

end
end AffineElliott
end

-- AffineElliott.DriftScales
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X A α κ V : ℝ}

def splitScale (X α : ℝ) := exp ((log X)^(α/3))

def driftScale (X α : ℝ) := (log X)^(α/120)

def fitCost (α : ℝ) := (α/1000)^2

def subtractRate (α : ℝ) := fitCost α / 100

theorem scale_pow (hl : 0 < log X) (α : ℝ) :
    (driftScale X α)^120 = (log X)^α ∧ (driftScale X α)^40 = (log X)^(α/3) ∧
    (driftScale X α)^60 = (log X)^(α/2) := by
  simp only [driftScale,← rpow_mul_natCast hl.le]
  refine ⟨?_,?_,?_⟩ <;> congr 1 <;> norm_num <;> ring

theorem drift_scales (hα : 0 < α) (hκ : 0 < κ) (hk : 6*κ ≤ α/120) :
    ∀ᶠ X : ℝ in atTop, ∀ s : PhaseSite, s.admissible X α →
      DriftRange s X (splitScale X α) κ (driftScale X α) := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually_ge_atTop 1,mertens_twice,
    (log_power_grows (show 0 < α/120 by positivity)).eventually_ge_atTop 2] with X hx hl hm hv
  intro s had
  have hl₀ := zero_lt_one.trans_le hl
  obtain ⟨h₁,h₂,_⟩ := scale_pow hl₀ α
  have hg := (exp_pos _).trans_le had.1
  have hzy : splitScale X α ≤ s.cutoff :=
    (exp_le_exp.mpr (rpow_le_rpow_of_exponent_le hl (by linarith : α/3 ≤ α))).trans had.1
  have hz : 1 ≤ splitScale X α := one_le_exp_iff.mpr (rpow_nonneg hl₀.le _)
  have hy := log_le_log (exp_pos _) had.1
  rw [log_exp,← h₁] at hy
  refine ⟨hx,hv,hz.trans hzy,hy,hy.trans (log_le_log hg had.2),hz,hzy,
    by rw [splitScale,log_exp,h₂],hκ,hm _ had.2,?_⟩
  rw [driftScale,← le_log_iff_exp_le (by positivity),log_rpow hl₀]
  exact mul_le_mul_of_nonneg_right hk (log_nonneg hl)

theorem short_modulus (hA : 1 ≤ A) (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, ∀ b : ℕ, 0 < b → (b:ℝ) ≤ (log X)^A →
      (b:ℝ) ≤ splitScale X α ∧ 1+log b ≤ driftScale X α := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,loglog_grows.eventually_ge_atTop 1,
    loglog_power 1 (show 0 < α/120 by positivity) (1+A) (by linarith)] with X hl hr he
  rw [pow_one] at he
  intro b hb hb'
  have h := log_le_log (Nat.cast_pos.mpr hb) hb'
  rw [log_rpow (zero_lt_one.trans_le hl)] at h
  have h' : 1+log b ≤ driftScale X α := by unfold driftScale; linarith
  exact ⟨(log_le_iff_le_exp (Nat.cast_pos.mpr hb)).mp ((by linarith : log b ≤ driftScale X α).trans
    (rpow_le_rpow_of_exponent_le hl (by linarith))),h'⟩

theorem polylog_budget {L : ℝ} (hl : 2000 ≤ L) :
    (3 + (400+(2*L)^8)*(2*L))*L ≤ L^11 := by
  have hl₁ : 1 ≤ L := by linarith
  have hl₀ := zero_lt_one.trans_le hl₁
  calc
    _ = 3*L + 800*L^2 + 512*L^10 := by ring
    _ ≤ 1315 * L^10 := by
      linarith [le_self_pow₀ hl₁ (show 10 ≠ 0 by decide),
        pow_le_pow_right₀ hl₁ (by decide : 2 ≤ 10)]
    _ ≤ _ := by rw [pow_succ L 10,mul_comm]; gcongr; linarith

theorem frequency_room (hA : 1 ≤ A) (hα : 0 < α) :
    ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, |log x-log X| ≤ A*(log (log X))^2 →
      |log x-log X| ≤ (driftScale X α)^60/4 ∧
      ∀ y : ℝ, 1 ≤ y → y ≤ X → ∀ t : ℝ, |t| ≤ 400+(2*log X)^8 →
        (3+|t| * log x)*log y ≤ exp ((driftScale X α)^60) := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 2000,
    loglog_power 2 (show 0 < α/2 by positivity) (4*A) (by linarith),
    loglog_power 2 (show (0:ℝ) < 1 by norm_num) A (by linarith),
    loglog_power 1 (show 0 < α/2 by positivity) 11 (by norm_num)] with X hl h₁ h₂ h₃
  have h₀ : 0 < log X := by linarith
  rw [rpow_one] at h₂
  rw [pow_one] at h₃
  intro x he
  rw [(scale_pow h₀ α).2.2]
  refine ⟨by linarith,?_⟩
  intro y hy hyX t ht
  have hlx : 0 ≤ log x := by linarith [(abs_le.mp he).1]
  have hux : log x ≤ 2 * log X := by linarith [(abs_le.mp he).2]
  have hy' := log_nonneg hy
  have hly := log_le_log (zero_lt_one.trans_le hy) hyX
  calc
    _ ≤ (3+(400+(2*log X)^8)*(2*log X))*log X := by gcongr
    _ ≤ _ := polylog_budget hl
    _ ≤ _ := by
      rw [← log_le_iff_le_exp (by positivity),log_pow]
      norm_num
      exact h₃

end
end AffineElliott
end

-- AffineElliott.SignTwist
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
open ErdosGRH
variable {q : ℕ} {χ : DirichletCharacter ℂ q}

def Evades (f : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :=
  ∀ C : ℝ, ∀ᶠ X : ℝ in atTop, ∀ t : ℝ, |t| ≤ X → C < distSq f (twist χ t) X

theorem liouville_strong (hGRH : DirichletLNonvanishingRightOfHalf) : Strong liou := by
  intro q hq χ C
  let _ : NeZero q := ⟨hq.ne'⟩
  filter_upwards [liouville_distance hGRH (A:=1) zero_le_one (α:=1) one_pos
    (by norm_num : (0:ℝ) < 1/2),eventually_ge_atTop (q:ℝ),eventually_gt_atTop 0,
    loglog_grows.eventually_gt_atTop (2*C)] with X h hq' hx hl t ht
  exact lt_of_lt_of_le (by linarith) (h X (by rw [rpow_one,exp_log hx]) le_rfl
    q (by rwa [rpow_one]) χ t (by rwa [rpow_one]))

theorem unit_phase : Phase (fun _ => 1) :=
  ⟨⟨rfl,fun _ _ => norm_one.le,fun _ _ _ _ => (one_mul _).symm⟩,fun _ _ => norm_one⟩

theorem unit_evades (hGRH : DirichletLNonvanishingRightOfHalf)
    [NeZero q] (hχ : χ ≠ 1) : Evades (fun _ => 1) χ := by
  intro C
  filter_upwards [polynomial_separation hGRH (A:=1) le_rfl (γ:=1) one_pos,
    eventually_ge_atTop (q:ℝ),eventually_ge_atTop 1,
    loglog_grows.eventually_ge_atTop (16*C)] with X hs hq' hx hl t ht
  have hx' := zero_lt_one.trans_le hx
  by_contra! h
  have hd : distSq (fun _ => 1) (twist (1 : DirichletCharacter ℂ 1) 0) X = 0 := by
    rw [level_one_distance]
    simp [distSq,arch]
  have hw := hs X (by rw [rpow_one,exp_log hx']) le_rfl _ _ unit_phase.1 unit_phase.1
    (fun _ _ => rfl) 1 q (by simpa) (by rwa [rpow_one]) 1 χ 0 t
    (by rw [abs_zero,rpow_one]; exact hx'.le) (by rwa [rpow_one]) (by linarith)
  obtain ⟨e,hh⟩ := hw.1.descend DirichletCharacter.isPrimitive_one_level_one
  exact hχ (hh.symm.trans (map_one _))

def parityPhase (e : Bool) : ℕ → ℂ := if e then liou else fun _ => 1

theorem parity_phase (e : Bool) : Phase (parityPhase e) := by
  cases e
  · exact unit_phase
  exact liou_phase

theorem parity_evades (hGRH : DirichletLNonvanishingRightOfHalf)
    [NeZero q] (e : Bool) (h : e = true ∨ χ ≠ 1) :
    Evades (parityPhase e) (χ.ringHomComp (starRingEnd ℂ)) := by
  cases e
  · exact unit_evades hGRH ((MulChar.ringHomComp_ne_one_iff (starRingEnd ℂ).injective).mpr
      (h.resolve_left (by decide)))
  exact liouville_strong hGRH q (NeZero.pos q) _

variable {X y : ℕ → ℝ} {f : ℕ → ℂ} {B : ℕ → ℕ → ℂ} {r : ℝ}

theorem scalar_scale (hX : Tendsto X atTop atTop) (hr : 0 < r) :
    Tendsto (fun i => r*X i) atTop atTop := hX.const_mul_atTop hr

theorem slow_prefix_range (hX : Tendsto X atTop atTop) (hr : 0 < r) :
    ∀ᶠ i in atTop, 0 < ⌊r*X i⌋₊ ∧ log (X i) / 2 ≤ log ⌊r*X i⌋₊ := by
  filter_upwards [(scalar_scale hX hr).eventually_ge_atTop 1,hX.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hX).eventually_ge_atTop (2-2*log r)] with i h hx hl
  obtain ⟨h₁,h₂⟩ := log_floor_lower h
  rw [log_mul hr.ne' hx.ne'] at h₂
  change 2 - 2*log r ≤ log (X i) at hl
  exact ⟨h₁,by linarith⟩

theorem slow_twist (hX : Tendsto X atTop atTop) (hy : Tendsto y atTop atTop)
    (hy' : ∀ᶠ i in atTop, y i ≤ X i) (hf : CompleteDisk f)
    (hB : ∀ i n, 0 < n → ‖B i n‖ ≤ 1)
    (hχ : Evades f (χ.ringHomComp (starRingEnd ℂ))) (hr : 0 < r) :
    negligible X (fun i => ∑ n ∈ Ioc 0 ⌊r*X i⌋₊, marked (y i) f (B i) n * χ n) := by
  intro ε hε
  obtain ⟨U,hu,he,h⟩ := ((eventually_ge_atTop (2:ℝ)).and
    ((eventually_ge_atTop (264*r/ε)).and cutoff_inverse)).exists
  have hu' : 0 < U := by linarith
  filter_upwards [hy.eventually_ge_atTop 1,hy.eventually (tendsto_log_atTop.eventually_ge_atTop (U^8)),
    hy',slow_prefix_range hX hr,hy.eventually (hχ (7*log U)),
    hy.eventually (cutoff_polylog U),hX.eventually_gt_atTop 0] with i hi hl hs hN hd hP hx
  have ht : log (y i) / U ≤ log ⌊r*X i⌋₊ :=
    (div_le_div₀ (log_nonneg (hi.trans hs)) (log_le_log (zero_lt_one.trans_le hi) hs)
      (by norm_num : (0:ℝ) < 2) hu).trans hN.2
  have hb : 264/U * ⌊r*X i⌋₊ ≤ ε * X i := by
    apply (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_pos hr hx).le) (by positivity : 0 ≤ 264/U)).trans
    rw [← mul_assoc,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hu').mpr
      (by linarith [(div_le_iff₀ hε).mp he])) hx.le
  by_contra! hh
  obtain ⟨t,ht',h'⟩ := h _ _ hi hl hN.1 ht f (B i) hf (hB i) q χ 0
    (by simpa [twist] using hb.trans_lt hh)
  rw [sub_zero] at h'
  exact (hd t (ht'.trans hP)).not_ge h'

end
end AffineElliott
end

-- AffineElliott.Deficit
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {n W N : ℕ} {y δ X : ℝ} {f B : ℕ → ℂ}

def absoluteModel (W : ℕ) (f : ℕ → ℂ) (y : ℝ) (n : ℕ) : ℂ :=
  ‖squareModel W f (smooth y n)‖

theorem absolute_complete (W : ℕ) (hf : MultiplicativeDisk f) (y : ℝ) :
    CompleteDisk (absoluteModel W f y) := by
  have h := squareModel_complete W hf
  refine ⟨by simp [absoluteModel,smooth_one,h.1],fun n hn => ?_,fun n m hn hm => ?_⟩
  · rw [absoluteModel,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact h.2.1 _ (parts_pos _ hn).1
  · rw [absoluteModel,absoluteModel,absoluteModel,smooth_mul y hn hm,
      h.2.2 _ _ (parts_pos _ hn).1 (parts_pos _ hm).1,norm_mul,Complex.ofReal_mul]

theorem deficit_distance (hf : MultiplicativeDisk f) (W : ℕ) (y t : ℝ) :
    deficit f y ≤ distSq (absoluteModel W f y) (arch t) y + lowLoss W := by
  rw [deficit,distSq]
  refine omit_low (fun p _ => by linarith [norm_nonneg (f p)]) (fun p hp => ?_) ?_
  · have h := (mem_filter.mp hp).2.pos
    exact sub_nonneg.mpr ((abs_le.mp (disk_inner ((absolute_complete W hf y).2.1 _ h)
      ((arch_phase t).1.2.1 _ h))).2)
  intro p hp he
  have pr := (mem_filter.mp hp).2
  have hm : (p:ℝ) ≤ y := by
    rcases le_total 0 y with h|h
    · exact ((primes_mem h).mp hp).2
    obtain ⟨g,_⟩ := mem_filter.mp hp
    rw [Nat.floor_of_nonpos h,mem_range] at g
    exact (not_lt_of_ge pr.one_le g).elim
  rw [absoluteModel,smooth_of_le pr.pos hm,squareModel,fromPrimes_prime _ pr,highPrime,ite_eq_left he]
  refine sub_le_sub_left ((Complex.re_le_norm _).trans ?_) _
  rw [norm_mul,Complex.norm_conj,(arch_phase t).2 _ pr.pos,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

theorem marked_domination (hf : MultiplicativeDisk f) (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1)
    (hw : (W:ℝ) ≤ y) (hn : 0 < n) :
    ‖marked y f B n‖ ≤ (absoluteModel W f y n).re + squareLoss W n := by
  rw [absoluteModel,Complex.ofReal_re,squareLoss]
  split
  next hs =>
    rw [squareModel_exact hf (parts_pos y hn).1 (hs.dvd (smooth_dvd hn y)), add_zero,marked,positivePart,ite_eq_right hn.ne',norm_mul,← high_smooth hf hn hw,norm_mul]
    apply le_trans (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hB _ (parts_pos y hn).2))
    exact mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 _ (parts_pos W hn).1)
  exact (marked_bound hf.2.1 hB y n).trans (le_add_of_nonneg_left (norm_nonneg _))

theorem marked_dominating_total (hW : 0 < W) (hf : MultiplicativeDisk f)
    (hB : ∀ n, 0 < n → ‖B n‖ ≤ 1) (hw : (W:ℝ) ≤ y) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖marked y f B n‖ ≤
      ‖∑ n ∈ Ioc 0 N, absoluteModel W f y n‖ + N/(W:ℝ) := by
  apply (sum_le_sum fun n hn => marked_domination hf hB hw (mem_Ioc.mp hn).1).trans
  rw [sum_add_distrib,← Complex.re_sum]
  exact add_le_add (Complex.re_le_norm _) (squareLoss_total hW N)

theorem deficit_prefix (hδ : 0 < δ) (hW : 0 < W) (he : 1/(W:ℝ) ≤ δ/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, X ≤ N →
    ∀ y : ℝ, (W:ℝ) ≤ y → y ≤ X → ∀ f B : ℕ → ℂ, MultiplicativeDisk f →
    (∀ n, 0 < n → ‖B n‖ ≤ 1) →
    δ*N ≤ ∑ n ∈ Ioc 0 N, ‖marked y f B n‖ → deficit f y ≤ C := by
  obtain ⟨U,hU,hu,hs⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_gt_atTop (2/δ)).and large_smooth_inverse)).exists
  have hu' := zero_lt_one.trans_le hU
  have hh : 1/U^2 < δ/2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hU (by decide : 2 ≠ 0)) hδ.le,
      (div_lt_iff₀ hδ).mp hu]
  refine ⟨4*log U + lowLoss W,add_nonneg (by have := log_nonneg hU; positivity)
    (lowLoss_nonneg W),?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually_ge_atTop (U^6)]
    with X hx hl N hn y hw hy f B hf hB hm
  have hp := hx.trans_le hn
  have h₁ := hm.trans (marked_dominating_total hW hf hB hw N)
  have h₂ : (N:ℝ)/U^2 < ‖∑ n ∈ Ioc 0 N, absoluteModel W f y n‖ := by
    have hg := mul_lt_mul_of_pos_right hh hp
    have hb := mul_le_mul_of_nonneg_right he hp.le
    rw [div_mul_eq_mul_div,one_mul] at hg hb
    linarith
  obtain ⟨t,_,ht⟩ := hs N (hl.trans (log_le_log hx hn)) _ (absolute_complete W hf y) h₂
  refine (deficit_distance hf W y t).trans (add_le_add ?_ le_rfl)
  apply le_trans _ ht.le
  exact sum_le_sum_of_subset_of_nonneg (primes_mono (hy.trans hn)) fun p h _ =>
    charge_nonneg (absolute_complete W hf y) (arch_phase t).1 (mem_filter.mp h).2

end
end AffineElliott
end

-- AffineElliott.SmallCap
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {W J n m : ℕ} {f : ℕ → ℂ}

theorem smooth_congr (hn : 0 < n) (hm : 0 < m) (hc : BelowCap W.factorial J n)
    (h : n ≡ m [MOD W.factorial^J]) : smooth W n = smooth W m := by
  apply Nat.eq_of_factorization_eq (parts_pos W hn).1.ne' (parts_pos W hm).1.ne'
  intro p
  simp only [factor_smooth,Nat.cast_le]
  split
  next hw =>
    by_cases hp : p.Prime
    · have hd := Nat.dvd_factorial hp.pos hw
      have hb := hc p (Nat.mem_primeFactors.mpr ⟨hp,hd,W.factorial_ne_zero⟩)
      rw [hp.pow_dvd_iff_le_factorization hn.ne'] at hb
      have he (l : ℕ) (hl : l ≤ J) : l ≤ n.factorization p ↔ l ≤ m.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization hn.ne',← hp.pow_dvd_iff_le_factorization hm.ne']
        exact h.dvd_iff ((pow_dvd_pow p hl).trans (pow_dvd_pow_of_dvd hd J))
      have h₁ := (he _ (le_of_not_ge hb)).mp le_rfl
      have h₂ := mt (he J le_rfl).mpr hb
      exact h₁.antisymm ((he _ (le_of_not_ge h₂)).mpr le_rfl)
    rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]
  rfl

def smallPeriod (W : ℕ) := W.factorial^(W+2)

theorem smallPeriod_pos (W : ℕ) : 0 < smallPeriod W := pow_pos W.factorial_pos _

def smallCap (W : ℕ) (f : ℕ → ℂ) := periodicLift (smallPeriod W) (fun n => f (smooth W n))

theorem smallCap_weight (W : ℕ) (hf : MultiplicativeDisk f) : Weight (smallPeriod W) (smallCap W f) :=
  lift_disk (smallPeriod_pos W) fun _ hn => hf.2.1 _ (parts_pos _ hn).1

theorem smallCap_exact (f : ℕ → ℂ) (hn : 0 < n) (hc : BelowCap W.factorial (W+2) n) :
    smallCap W f n = f (smooth W n) := by
  have h := smallPeriod_pos W
  exact congrArg f (smooth_congr hn (by omega : 0 < n % smallPeriod W + smallPeriod W)
    hc (by simp [smallPeriod,Nat.ModEq])).symm

theorem smallCap_total (hf : MultiplicativeDisk f) (hW : 0 < W) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ‖f (smooth W n) - smallCap W f n‖ ≤ 2*N / (W:ℝ) := by
  apply (cap_error W.factorial W N (fun _ hn => hf.2.1 _ (parts_pos W hn).1)
    (fun n _ => (smallCap_weight W hf).2 n) (fun _ hn hc => (smallCap_exact f hn hc).symm)).trans
  exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hW)
    (by exact_mod_cast (Nat.lt_two_pow_self (n:=W)).le)

end
end AffineElliott
end

-- AffineElliott.GeneralSite
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {X α : ℝ} {W n : ℕ}

structure GeneralSite where
  cutoff : ℝ
  f : ℕ → ℂ
  B : ℕ → ℂ
  mult : MultiplicativeDisk f
  bounded : ∀ n, 0 < n → ‖B n‖ ≤ 1

def GeneralSite.admissible (s : GeneralSite) (X α : ℝ) : Prop :=
  exp ((log X)^α) ≤ s.cutoff ∧ s.cutoff ≤ X

def GeneralSite.value (s : GeneralSite) := marked s.cutoff s.f s.B

def GeneralSite.realize (s : GeneralSite) (W : ℕ) (σ : PrimeSigns X) : PhaseSite :=
  ⟨s.cutoff,signedPhase W s.f σ,s.B,signed_phase W s.mult σ,s.bounded⟩

theorem GeneralSite.bound (s : GeneralSite) (n : ℕ) : ‖s.value n‖ ≤ 1 :=
  marked_bound s.mult.2.1 s.bounded _ _

def withCap (W : ℕ) (f : ℕ → ℂ) (F : PrimeSigns X → ℕ → ℂ) (n : ℕ) :=
  smallCap W f n * finiteAvg (fun σ => F σ n)

theorem withCap_disk {f : ℕ → ℂ} {F : PrimeSigns X → ℕ → ℂ} (hf : MultiplicativeDisk f)
    (hF : ∀ σ, ‖F σ n‖ ≤ 1) (W : ℕ) : ‖withCap W f F n‖ ≤ 1 := by
  rw [withCap,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((smallCap_weight W hf).2 _)).trans
    (finiteAvg_bound hF)

theorem GeneralSite.average (s : GeneralSite) (hn : 0 < n) (h : NoLargeSquare W n)
    (hw : (W:ℝ) ≤ s.cutoff) (hy : s.cutoff ≤ X) :
    s.f (smooth W n) * finiteAvg (fun σ : PrimeSigns X => (s.realize W σ).value n) =
      s.value n := by
  simp only [value,realize,PhaseSite.value,marked,positivePart,ite_eq_right hn.ne']
  rw [finiteAvg_mul,← mul_assoc,signed_low_mean s.mult hn hw hy h]

theorem GeneralSite.point_error (s : GeneralSite) (hn : 0 < n)
    (hw : (W:ℝ) ≤ s.cutoff) (hy : s.cutoff ≤ X) :
    ‖s.value n - withCap W s.f (fun σ : PrimeSigns X => (s.realize W σ).value) n‖ ≤
      ‖s.f (smooth W n) - smallCap W s.f n‖ + 2 * squareLoss W n := by
  have hF (σ : PrimeSigns X) := (s.realize W σ).bound n
  rw [squareLoss]
  split
  next h =>
    rw [withCap,← s.average hn h hw hy,← sub_mul,norm_mul,mul_zero,add_zero]
    exact mul_le_of_le_one_right (norm_nonneg _) (finiteAvg_bound hF)
  apply (norm_sub_le _ _).trans
  have he := withCap_disk (F:=fun σ : PrimeSigns X => (s.realize W σ).value)
    (n:=n) s.mult hF W
  linarith [s.bound n,norm_nonneg (s.f (smooth W n) - smallCap W s.f n)]

theorem GeneralSite.total_error (s : GeneralSite) (hW : 0 < W)
    (hw : (W:ℝ) ≤ s.cutoff) (hy : s.cutoff ≤ X) (N : ℕ) :
    ∑ n ∈ Ioc 0 N,
      ‖s.value n - withCap W s.f (fun σ : PrimeSigns X => (s.realize W σ).value) n‖ ≤
        4 * N / (W:ℝ) := by
  apply (sum_le_sum fun n hn => s.point_error (mem_Ioc.mp hn).1 hw hy).trans
  rw [sum_add_distrib,← mul_sum]
  exact (add_le_add (smallCap_total s.mult hW N)
    (mul_le_mul_of_nonneg_left (squareLoss_total hW N) (by norm_num : (0:ℝ) ≤ 2))).trans_eq
      (by ring)

end
end AffineElliott
end

-- AffineElliott.Splice
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {z y : ℝ} {d n : ℕ}

def splice (z : ℝ) (n d : ℕ) := smooth z n * rough z d

theorem splice_pos (z : ℝ) (hn : 0 < n) (hd : 0 < d) : 0 < splice z n d :=
  mul_pos (parts_pos z hn).1 (parts_pos z hd).2

theorem splice_parts (z : ℝ) (hn : 0 < n) (hd : 0 < d) :
    rough z (splice z n d) = rough z d ∧ smooth z (splice z n d) = smooth z n := by
  rw [splice,mul_comm]
  exact parts_pair (parts_pos z hd).2 (parts_pos z hn).1 (smooth_rough z hd)
    (by rw [smooth_smooth _ _ hn,min_self])

theorem splice_coprime (z : ℝ) (hn : 0 < n) (hd : 0 < d) :
    (smooth z n).Coprime (rough z d) := by
  obtain ⟨hg,he⟩ := splice_parts z hn hd
  exact he ▸ hg ▸ parts_coprime z (splice z n d)

theorem smooth_splice (hz : z ≤ y) (hn : 0 < n) (hd : 0 < d) :
    smooth y (splice z n d) = smooth z n * smooth y (rough z d) := by
  rw [splice,smooth_mul y (parts_pos z hn).1 (parts_pos z hd).2,smooth_smooth y z hn,
    min_eq_right hz]

theorem smooth_ratio (hz : z ≤ y) (hd : 0 < d) :
    smooth y d / smooth z d = smooth y (rough z d) := by
  have h := smooth_splice hz hd hd
  rw [splice,parts_mul _ hd] at h
  exact Nat.div_eq_of_eq_mul_right (parts_pos z hd).1 h

theorem smooth_splice_low (hz : y ≤ z) (hn : 0 < n) (hd : 0 < d) :
    smooth y (splice z n d) = smooth y n := by
  have h := congrArg (smooth y) (splice_parts z hn hd).2
  rwa [smooth_smooth _ _ (splice_pos z hn hd),smooth_smooth _ _ hn,min_eq_left hz] at h

theorem rough_nested (hz : z ≤ y) (hd : 0 < d) : rough y (rough z d) = rough y d := by
  have h := parts_mul y (parts_pos z hd).2
  apply Nat.eq_of_mul_eq_mul_left (parts_pos y hd).1
  rw [parts_mul y hd,show smooth y d = smooth z d * smooth y (rough z d) by
    simpa only [splice,parts_mul _ hd] using smooth_splice hz hd hd,mul_assoc,h,parts_mul z hd]

theorem rough_splice (hz : z ≤ y) (hn : 0 < n) (hd : 0 < d) :
    rough y (splice z n d) = rough y d := by
  rw [← rough_nested hz (splice_pos z hn hd),(splice_parts z hn hd).1,rough_nested hz hd]

theorem NoLargeSquare.splice {W : ℕ} (h : NoLargeSquare W n) (h' : NoLargeSquare W d)
    (z : ℝ) (hn : 0 < n) (hd : 0 < d) : NoLargeSquare W (AffineElliott.splice z n d) :=
  (h.dvd (smooth_dvd hn z)).mul (h'.dvd ⟨_,(parts_mul z hd).symm.trans (mul_comm _ _)⟩)
    (splice_coprime z hn hd)

theorem GeneralSite.value_splice (s : GeneralSite) (hz : z ≤ s.cutoff)
    (hn : 0 < n) (hd : 0 < d) :
    s.value (splice z n d) =
    s.f (smooth z n) * s.f (smooth s.cutoff (rough z d)) * s.B (rough s.cutoff d) := by
  rw [value,marked,positivePart,ite_eq_right (splice_pos z hn hd).ne',
    smooth_splice hz hn hd,rough_splice hz hn hd,s.mult.2.2 _ _ (parts_pos z hn).1
      (parts_pos _ (parts_pos z hd).2).1
      ((splice_coprime z hn hd).of_dvd_right (smooth_dvd (parts_pos z hd).2 _))]

end
end AffineElliott
end

-- AffineElliott.IndependentJoint
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k M W N : ℕ} {a : Fin k → ℕ} {b : Fin k → ℤ} {I : Finset ℕ}
  {w : ℕ → ℂ} {s : Fin k → GeneralSite} {X : ℝ}

def enlargedWeight (a : Fin k → ℕ) (b : Fin k → ℤ) (M W : ℕ) (w : ℕ → ℂ)
    (s : Fin k → GeneralSite) :=
  periodicProduct (M * smallPeriod W) a b w (fun j => smallCap W (s j).f)

theorem enlarged_disk (hw : Weight M w) (a : Fin k → ℕ) (b : Fin k → ℤ)
    (W : ℕ) (s : Fin k → GeneralSite) :
    Weight (M * smallPeriod W) (enlargedWeight a b M W w s) :=
  product_disk (hw.enlarge (dvd_mul_right _ _)) (fun j =>
    (smallCap_weight W (s j).mult).enlarge (dvd_mul_left _ _)) _ _

theorem joint_independent (hM : 0 < M)
    (h : ∀ n ∈ I, ∀ j, 0 < lin (a j) (b j) n)
    (s : Fin k → GeneralSite) (W : ℕ) (w : ℕ → ℂ)
    (F : Fin k → PrimeSigns X → ℕ → ℂ) :
    joint a b (fun j => withCap W (s j).f (F j)) w I =
      finiteAvg (fun σ : Fin k → PrimeSigns X =>
        joint a b (fun j => F j (σ j)) (enlargedWeight a b M W w s) I) := by
  unfold joint
  rw [finiteAvg_sum]
  refine sum_congr rfl fun n hn => ?_
  rw [mul_finiteAvg,finiteAvg_product (fun j σ => F j σ (lin (a j) (b j) n)),
    enlargedWeight,periodicProduct_eq (mul_pos hM (smallPeriod_pos W))
      (fun j => ((smallCap_weight W (s j).mult).enlarge (dvd_mul_left _ M)).1) _ (h n hn)]
  simp only [withCap,prod_mul_distrib,mul_assoc]

theorem joint_to_avg (ha : Forms a b) (hw : Weight M w) (hM : 0 < M)
    (h : ∀ n ∈ I, ∀ j, lin (a j) (b j) n ∈ Ioc 0 N) (s : Fin k → GeneralSite)
    {G : Fin k → ℕ → ℂ} {F : Fin k → PrimeSigns X → ℕ → ℂ}
    (hg : ∀ j n, 0 < n → ‖G j n‖ ≤ 1)
    (hf : ∀ j σ n, 0 < n → ‖F j σ n‖ ≤ 1)
    {R : ℝ} (he : ∀ j, ∑ n ∈ Ioc 0 N,
      ‖G j n - withCap W (s j).f (F j) n‖ ≤ R) :
    ‖joint a b G w I - finiteAvg (fun σ : Fin k → PrimeSigns X =>
      joint a b (fun j => F j (σ j)) (enlargedWeight a b M W w s) I)‖ ≤ k * R := by
  rw [← joint_independent hM (fun n hn j => (mem_Ioc.mp (h n hn j)).1)]
  apply (joint_change ha hw h hg (fun j n hn =>
    withCap_disk (F:=F j) (n:=n) (s j).mult (fun σ => hf j σ n hn) W)).trans
  exact (sum_le_sum (fun j _ => he j)).trans_eq
    (by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul])

theorem joint_single_bound (ha : Forms a b) (hw : Weight M w)
    (h : ∀ n ∈ I, ∀ j, lin (a j) (b j) n ∈ Ioc 0 N)
    (s : Fin k → GeneralSite) (j : Fin k) :
    ‖joint a b (fun i => (s i).value) w I‖ ≤ ∑ n ∈ Ioc 0 N, ‖(s j).value n‖ := by
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (lin_sum_le (u:=fun n => ‖(s j).value n‖) (ha.2.1 j)
    (fun n hn => h n hn j) (fun _ _ => norm_nonneg _))
  refine sum_le_sum fun n _ => ?_
  rw [norm_mul,← prod_erase_mul univ (fun i => (s i).value (lin (a i) (b i) n)) (mem_univ j)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (hw.2 n)).trans
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (prod_unit_bound fun i _ => (s i).bound _)

theorem form_scale_floor (ha : Forms a b) (hx : (formSize a b:ℝ) ≤ X) :
    X ≤ (⌊formSize a b * X⌋₊:ℝ) ∧ (⌊formSize a b * X⌋₊:ℝ) ≤ formSize a b * X := by
  let j : Fin k := ⟨0,ha.1⟩
  have hu : (2:ℝ) ≤ formSize a b := by
    have he := formSize_le a b j
    have hf := ha.2.1 j
    exact_mod_cast (by omega : 2 ≤ formSize a b)
  have hn : 0 ≤ X := by linarith
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hu hn,Nat.lt_floor_add_one (formSize a b*X)],
    Nat.floor_le (by positivity)⟩

end
end AffineElliott
end

-- AffineElliott.GeneralModel
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable (s : GeneralSite) {X z : ℝ} {H : ℕ → ℂ} {n d : ℕ}

def PhaseSite.general (r : PhaseSite) : GeneralSite :=
  ⟨r.cutoff,r.f,r.B,r.phase.1.disk,r.bounded⟩

def GeneralSite.model (s : GeneralSite) (z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  H n * lowPart z (ratio s.f H) n

def GeneralSite.middle (s : GeneralSite) (z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  middlePart z s.cutoff (ratio s.f H) n * observe s.cutoff (ratio s.B H) n

def GeneralSite.amplitude (s : GeneralSite) (X z : ℝ) (H : ℕ → ℂ) :=
  tmean 0 X (s.middle z H)

def GeneralSite.approx (s : GeneralSite) (X z : ℝ) (H : ℕ → ℂ) (n : ℕ) :=
  s.amplitude X z H * positivePart (s.model z H) n

def spliceTwist (z : ℝ) (H : ℕ → ℂ) (n d : ℕ) :=
  H (rough z n) * conj (H (rough z d))

def GeneralSite.spliced (s : GeneralSite) (z : ℝ) (H : ℕ → ℂ) (n d : ℕ) :=
  s.value (splice z n d) * spliceTwist z H n d

theorem GeneralSite.model_exact (z : ℝ) (hH : Phase H) (hn : 0 < n) :
    s.model z H n = s.f (smooth z n) * H (rough z n) := by
  rw [model,lowPart,← split_input hH.1.disk z hn,mul_right_comm,
    ratio_mul _ hH (parts_pos z hn).1]

theorem GeneralSite.middle_exact (hz : z ≤ s.cutoff) (hH : Phase H) (hd : 0 < d) :
    s.middle z H d = s.f (smooth s.cutoff d / smooth z d) * s.B (rough s.cutoff d) *
      conj (H (rough z d)) := by
  rw [middle,middlePart,observe,ratio,ratio,smooth_ratio hz hd,
    ← split_input hH.1.disk s.cutoff (parts_pos z hd).2,rough_nested hz hd,map_mul]
  ring

theorem GeneralSite.amplitude_exact (X : ℝ) (hz : z ≤ s.cutoff) (hH : Phase H) :
    s.amplitude X z H =
      (∑ d ∈ Ioc 0 ⌊X⌋₊, s.f (smooth s.cutoff d / smooth z d) * s.B (rough s.cutoff d) *
        conj (H (rough z d))) / X := by
  rw [amplitude,tmean_zero]
  exact congrArg (· / (X:ℂ)) (sum_congr rfl fun _ hd =>
    s.middle_exact hz hH (mem_Ioc.mp hd).1)

theorem GeneralSite.spliced_exact (hz : z ≤ s.cutoff) (hH : Phase H)
    (hn : 0 < n) (hd : 0 < d) :
    s.spliced z H n d = s.middle z H d * s.model z H n := by
  rw [spliced,spliceTwist,s.value_splice hz hn hd,s.middle_exact hz hH hd,
    s.model_exact z hH hn,smooth_ratio hz hd]
  ring

theorem GeneralSite.approx_splice (X : ℝ) (hz : z ≤ s.cutoff) (hH : Phase H) (hn : 0 < n) :
    s.approx X z H n = (∑ d ∈ Ioc 0 ⌊X⌋₊, s.spliced z H n d) / X := by
  rw [approx,positivePart,ite_eq_right hn.ne',amplitude,tmean_zero,div_mul_eq_mul_div,sum_mul]
  exact congrArg (· / (X:ℂ)) (sum_congr rfl fun _ hd =>
    (s.spliced_exact hz hH hn (mem_Ioc.mp hd).1).symm)

theorem GeneralSite.amplitude_bound (hx : 0 < X) (hz : z ≤ s.cutoff) (hH : Phase H) :
    ‖s.amplitude X z H‖ ≤ 1 := by
  apply tmean_bound 0 hx
  intro n hn
  rw [s.middle_exact hz hH hn,smooth_ratio hz hn,norm_mul,Complex.norm_conj,hH.2 _ (parts_pos z hn).2,
    mul_one,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (s.bounded _ (parts_pos _ hn).2)).trans
    (s.mult.2.1 _ (parts_pos _ (parts_pos z hn).2).1)

theorem GeneralSite.approx_bound (hx : 0 < X) (hz : z ≤ s.cutoff)
    (hH : Phase H) (hn : 0 < n) : ‖s.approx X z H n‖ ≤ 1 := by
  rw [approx,positivePart,ite_eq_right hn.ne',norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) (s.amplitude_bound hx hz hH)).trans
  rw [s.model_exact z hH hn,norm_mul,hH.2 _ (parts_pos z hn).2,mul_one]
  exact s.mult.2.1 _ (parts_pos z hn).1

theorem GeneralSite.spliced_bound (z : ℝ) (hH : Phase H) (hn : 0 < n) (hd : 0 < d) :
    ‖s.spliced z H n d‖ ≤ 1 := by
  rw [spliced,spliceTwist,norm_mul,norm_mul,Complex.norm_conj,hH.2 _ (parts_pos z hn).2,
    hH.2 _ (parts_pos z hd).2,one_mul,mul_one]
  exact s.bound _

end
end AffineElliott
end

-- AffineElliott.RankinProduct
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {k D : ℕ} {z r : ℝ} {q : Fin k → ℕ}
  {χ : (i : Fin k) → DirichletCharacter ℂ (q i)} {f : Fin k → ℕ → ℂ}

theorem rankin_product {m : Fin k → ℕ} (hm : ∀ i, 0 < m i) (hr : 0 ≤ r)
    {j : Fin k} (hj : D < m j) :
    ((∏ i, divisorCount (m i)^2) * (D:ℝ)^r) ≤
      ∑ i, smoothMoment k (r*k) (m i) := by
  let t := fun i => divisorCount (m i)^2 * (m i:ℝ)^r
  obtain ⟨l,_,hl⟩ := exists_max_image univ t ⟨j,mem_univ j⟩
  have hp (i) : 1 ≤ (m i:ℝ)^r := one_le_rpow (by exact_mod_cast hm i) hr
  have hD : (D:ℝ)^r ≤ ∏ i, (m i:ℝ)^r := by
    apply (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hj.le) hr).trans
    rw [← prod_erase_mul _ _ (mem_univ j)]
    exact le_mul_of_one_le_left (zero_le_one.trans (hp j)) (one_le_prod₀ (fun i _ => hp i))
  calc
    _ ≤ (∏ i, divisorCount (m i)^2) * ∏ i, (m i:ℝ)^r :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _ = ∏ i, t i := (prod_mul_distrib).symm
    _ ≤ ∏ _i : Fin k, t l :=
      prod_le_prod₀ (fun _ _ => by unfold t; positivity) hl
    _ = smoothMoment k (r*k) (m l) := by
      rw [prod_const,card_univ,Fintype.card_fin,smoothMoment,rpow_mul_natCast
        (Nat.cast_nonneg _),pow_mul,← mul_pow]
    _ ≤ _ := single_le_sum (fun i _ => moment_nonneg k (r*k) (m i)) (mem_univ l)

theorem cut_product {n : Fin k → ℕ} (hn : ∀ i, 0 < n i) (hr : 0 ≤ r)
    (hf : ∀ i, MatchesAbove (χ i) (f i) z) (D : ℕ) :
    ‖(∏ i, positivePart (f i) (n i)) - ∏ i, charCut (χ i) D (f i) (n i)‖ * (D:ℝ)^r ≤
      2 * ∑ i, smoothMoment k (r*k) (smooth z (n i)) := by
  have h (i : Fin k) : positivePart (f i) (n i) = f i (n i) :=
    ite_eq_right (hn i).ne'
  by_cases hs : ∀ i, smooth z (n i) ≤ D
  · simp_rw [h,fun i => charCut_exact (hf i) (hn i) (hs i),sub_self,norm_zero,zero_mul]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => moment_nonneg _ _ _)
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  let m := fun i => smooth z (n i)
  have hm (i) : 0 < m i := (parts_pos z (hn i)).1
  apply le_trans _ (mul_le_mul_of_nonneg_left (rankin_product hm hr hj)
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [← mul_assoc,two_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (by positivity)
  · exact (prod_unit_bound (fun i _ => by rw [h]; exact (hf i).1.2.1 _ (hn i))).trans
      (one_le_prod₀ fun i _ => one_le_pow₀ (divisorCount_ge (hm i)))
  · rw [norm_prod]
    exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => charCut_norm (hf i) (hn i) D)

def cutCost (a : Fin k → ℕ) (b : Fin k → ℤ) (z r : ℝ) (D : ℕ) :=
  2*k*(formSize a b:ℝ)*exp (rankinConstant k * ∑ p ∈ primes z, 1/(p:ℝ)) / (D:ℝ)^r

theorem cutCost_nonneg (a : Fin k → ℕ) (b : Fin k → ℤ) (z r : ℝ) (D : ℕ) :
    0 ≤ cutCost a b z r D := by unfold cutCost; positivity

theorem cut_joint {a : Fin k → ℕ} {b : Fin k → ℤ} {v : ℕ → ℂ} {X : ℝ} {I : Finset ℕ}
    (ha : Forms a b) (hX : (formSize a b:ℝ) ≤ X) (hi : InScale X I)
    (hv : ∀ n, ‖v n‖ ≤ 1) (hf : ∀ i, MatchesAbove (χ i) (f i) z)
    (hr : 0 ≤ r) (ht : r*k * log z ≤ 1/4) (hz : 0 ≤ z) (hD : 0 < D) :
    ‖joint a b (fun i => positivePart (f i)) v I -
      joint a b (fun i => charCut (χ i) D (f i)) v I‖ ≤ cutCost a b z r D * X := by
  let N := ⌊formSize a b * X⌋₊
  let u := fun n => smoothMoment k (r*k) (smooth z n)
  let E := exp (rankinConstant k * ∑ p ∈ primes z, 1/(p:ℝ))
  have hx := (Nat.cast_pos.mpr (formSize_pos a b)).trans_le hX
  have hn := lin_in_scale ha hX hi
  rw [joint,joint,← sum_sub_distrib,cutCost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  rw [sum_mul]
  calc
    _ ≤ ∑ n ∈ I, 2 * ∑ i, u (lin (a i) (b i) n) := by
      refine sum_le_sum fun n h => ?_
      rw [← mul_sub,norm_mul]
      exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hv n))
        (by positivity)).trans (cut_product (fun i => (mem_Ioc.mp (hn n h i)).1) hr hf D)
    _ ≤ 2 * ∑ _i : Fin k, (N:ℝ)*E := by
      rw [← mul_sum,sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by norm_num)
      exact (lin_sum_le (u:=u) (ha.2.1 i) (fun n h => hn n h i)
        (fun _ _ => moment_nonneg _ _ _)).trans (rankin_mean k (by positivity) ht hz N)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      have he := Nat.floor_le (show 0 ≤ formSize a b * X by positivity)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right he (show 0 ≤ E from (exp_pos _).le))
          (Nat.cast_nonneg k)) (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by unfold E; ring)

end
end AffineElliott
end

-- AffineElliott.StablePowers
open Finset Real Filter
open scoped Classical Topology ComplexConjugate
noncomputable section
namespace AffineElliott
noncomputable section
variable {Q q n m d : ℕ} {χ : DirichletCharacter ℂ q} {z : ℝ} {f g : ℕ → ℂ}

theorem MultiplicativeDisk.mul (hf : MultiplicativeDisk f) (hg : MultiplicativeDisk g) :
    MultiplicativeDisk (fun n => f n * g n) := by
  refine ⟨by simp [hf.1,hg.1],fun n hn => ?_,fun n m hn hm e => ?_⟩
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf.2.1 _ hn)).trans (hg.2.1 _ hn)
  dsimp only
  rw [hf.2.2 n m hn hm e,hg.2.2 n m hn hm e,mul_mul_mul_comm]

theorem MultiplicativeDisk.low (hf : MultiplicativeDisk f) (z : ℝ) :
    MultiplicativeDisk (lowPart z f) := by
  refine ⟨by simp [lowPart,smooth_one,hf.1],fun _ hn => hf.2.1 _ (parts_pos z hn).1,?_⟩
  intro n m hn hm h
  rw [lowPart,smooth_mul z hn hm]
  exact hf.2.2 _ _ (parts_pos z hn).1 (parts_pos z hm).1
    ((h.of_dvd_left (smooth_dvd hn _)).of_dvd_right (smooth_dvd hm _))

theorem MultiplicativeDisk.ratio (hf : MultiplicativeDisk f) (hg : Phase g) :
    MultiplicativeDisk (AffineElliott.ratio f g) := hf.mul hg.bar.1.disk

theorem MatchesAbove.unit [NeZero q] (hf : MatchesAbove χ f z)
    (hs : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → p ∣ Q)
    (hn : 0 < n) (hc : n.Coprime Q) : f n = χ n := by
  have hd : MultiplicativeDisk (fun d : ℕ => χ d) :=
    (show CompleteDisk (fun d : ℕ => χ d) from
      ⟨by simp,fun _ _ => χ.norm_le_one _,fun _ _ _ _ => by simp⟩).disk
  refine (mult_prime_product hf.1 hn).trans ((prod_congr rfl ?_).trans (mult_prime_product hd hn).symm)
  intro p hp
  obtain ⟨pr,hp,_⟩ := Nat.mem_primeFactors.mp hp
  have he := pr.coprime_iff_not_dvd.mp (hc.of_dvd_left hp)
  exact hf.2 p pr (lt_of_not_ge fun e => he (hs p pr e)) _

theorem MatchesAbove.stableAt [NeZero q] (hf : MatchesAbove χ f z) (hq : q ∣ Q)
    (hs : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ z → p ∣ Q) : StableAt Q f := by
  refine ⟨hf.1,fun J n hQ hn hc => ?_⟩
  let R := Q^(J+3)
  let m := n % R + R
  have hR : 0 < R := pow_pos hQ _
  have hm : 0 < m := Nat.add_pos_right _ hR
  have h : n ≡ m [MOD R] := by simp [m,Nat.ModEq]
  let d := n.gcd (Q^(J+2))
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hn
  have hd' : d ∣ Q^(J+2) := Nat.gcd_dvd_right _ _
  have he : d*Q ∣ R := Nat.mul_dvd_mul hd' (dvd_refl Q)
  have hn' : d ∣ n := Nat.gcd_dvd_left _ _
  have hm' : d ∣ m := (h.dvd_iff ((dvd_mul_right d Q).trans he)).mp hn'
  have hg : n/d ≡ m/d [MOD Q] := by
    apply Nat.ModEq.mul_left_cancel' hd.ne'
    rw [Nat.mul_div_cancel' hn',Nat.mul_div_cancel' hm']
    exact h.of_dvd he
  have h₁ := Nat.div_pos (Nat.le_of_dvd hn hn') hd
  have h₂ := Nat.div_pos (Nat.le_of_dvd hm hm') hd
  have h₃ : (n/d).Coprime Q := hc.coprime hQ hn
  have h₄ : (m/d).Coprime Q := hg.gcd_eq.symm.trans h₃
  have e := (ZMod.natCast_eq_natCast_iff _ _ q).mpr (hg.of_dvd hq)
  have ha := hf.1.2.2 _ _ hd h₁ ((h₃.pow_right (J+2)).of_dvd_right hd').symm
  have hb := hf.1.2.2 _ _ hd h₂ ((h₄.pow_right (J+2)).of_dvd_right hd').symm
  rw [Nat.mul_div_cancel' hn'] at ha
  rw [Nat.mul_div_cancel' hm'] at hb
  change f m = f n
  rw [ha,hb,hf.unit hs h₁ h₃,hf.unit hs h₂ h₄,e]

end
end AffineElliott
end
