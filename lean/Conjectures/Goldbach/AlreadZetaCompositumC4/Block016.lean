import Conjectures.Goldbach.AlreadZetaCompositumC4.Block015
import Mathlib.MeasureTheory.Function.Floor
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block007
import Conjectures.Goldbach.AlreadZetaCompositumC4.Block014
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

section FileArchCompact
/-!
Pointwise and local L¹ limits with no hypotheses on the choice of
representatives at jump points. The comparison with a second finite
cutoff is made before taking its limit.
-/
noncomputable section
open Filter Set
open MeasureTheory (volume AEStronglyMeasurable ae_all_iff ae_restrict_mem ae_restrict_of_ae)
open Goldbach.Carry.Cyc (r)
open scoped Topology Interval

namespace Goldbach.Cubic.Period.Arch.Density

variable {M : ℕ} [Fact M.Prime] {ℓ α β A B X u : ℝ}

theorem fract_pos_ae (hl : 0 < ℓ) (a : ℝ) :
    ∀ᵐ u : ℝ ∂volume, 0 < Int.fract (ℓ*u-a) := by
  have h : ∀ᵐ u : ℝ ∂volume, ∀ k : ℤ, u ≠ ((k:ℝ)+a)/ℓ :=
    ae_all_iff.mpr fun k => volume.ae_ne _
  filter_upwards [h] with u hu
  refine (Int.fract_nonneg _).lt_of_ne ?_
  intro he
  apply hu ⌊ℓ*u-a⌋
  rw [eq_div_iff hl.ne']
  unfold Int.fract at he
  linarith only [he]

theorem regular_ae (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α) :
    ∀ᵐ u : ℝ ∂volume, Regular j α β u := by
  filter_upwards [fract_pos_ae (hb.trans ha) (r j),fract_pos_ae hb (r j),
    fract_pos_ae (sub_pos.mpr ha) 0] with u h₁ h₂ h₃
  exact ⟨h₁,h₂,by simpa only [sub_zero] using h₃⟩

theorem actual_limit_ae (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α) :
    ∀ᵐ u : ℝ ∂volume, 0 < u →
      Tendsto (fun X : ℝ => actual j α β X u) atTop (𝓝 (archForm F j α β u)) := by
  filter_upwards [regular_ae j hb ha] with u hr hu
  exact actual_limit j hb ha hu hr

theorem actual_error (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hu : 0 < u) (hx : u < X) (hr : Regular j α β u) :
    0 ≤ actual j α β X u - archForm F j α β u ∧
    actual j α β X u - archForm F j α β u ≤ tailLog X u := by
  have h := (actual_limit j hb ha hu hr).const_sub (actual j α β X u)
  have h₁ (Y : ℝ) (hy : X ≤ Y) := truncated_diff gamma0 j hb ha.le hu hx hy
  exact ⟨ge_of_tendsto h ((eventually_ge_atTop X).mono fun y hy => (h₁ y hy).1),
    le_of_tendsto h ((eventually_ge_atTop X).mono fun y hy => (h₁ y hy).2)⟩

def gap (j : (ZMod M)ˣ) (α β X u : ℝ) :=
  actual j α β X u / u^2 - archForm F j α β u / u^2

theorem gap_bounds (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hu : 0 < u) (hx : u < X) (hr : Regular j α β u) :
    0 ≤ gap j α β X u ∧ gap j α β X u ≤ major X u := by
  obtain ⟨hl,hh⟩ := actual_error j hb ha hu hx hr
  rw [gap,← sub_div]
  exact ⟨div_nonneg hl (sq_nonneg _),
    (div_le_div_of_nonneg_right hh (sq_nonneg u)).trans (major_bound hu hx)⟩

theorem gap_ae (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hA : 0 < A) (hB : B ≤ X) :
    ∀ᵐ u : ℝ ∂volume, u ∈ Ioc A B →
      0 ≤ gap j α β X u ∧ gap j α β X u ≤ major X u := by
  filter_upwards [regular_ae j hb ha,volume.ae_ne X] with u hr he hu
  exact gap_bounds j hb ha (hA.trans hu.1) (lt_of_le_of_ne (hu.2.trans hB) he) hr

theorem actual_integrable (j : (ZMod M)ˣ) (α β X : ℝ) (hA : 0 < A) (hab : A ≤ B) :
    IntervalIntegrable (fun u => actual j α β X u / u^2) volume A B :=
  truncated_integrable gamma0 (r j) α β X hA hab

theorem form_measurable (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hA : 0 < A) (hab : A ≤ B) :
    AEStronglyMeasurable (fun u => archForm F j α β u / u^2) (volume.restrict (Ioc A B)) := by
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℝ)
    (f := fun X u => actual j α β X u / u^2)
    (fun X => (actual_integrable j α β X hA hab).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (actual_limit_ae j hb ha)] with u hu h
  exact (h (hA.trans hu.1)).div_const _

theorem gap_integrable (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hA : 0 < A) (hx : A ≤ X) :
    IntervalIntegrable (gap j α β X) volume A X := by
  apply (major_integrable hA hx).mono_fun'
  · rw [uIoc_of_le hx]
    exact (actual_integrable j α β X hA hx).aestronglyMeasurable.sub
      (form_measurable j hb ha hA hx)
  · rw [uIoc_of_le hx]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (gap_ae j hb ha hA (le_refl X))] with u hu h
    change ‖gap j α β X u‖ ≤ major X u
    rw [Real.norm_eq_abs,abs_of_nonneg (h hu).1]
    exact (h hu).2

theorem form_integrable (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hA : 0 < A) (hab : A ≤ B) :
    IntervalIntegrable (fun u => archForm F j α β u / u^2) volume A B := by
  have h := (actual_integrable j α β B hA hab).sub (gap_integrable j hb ha hA hab)
  simpa only [gap,sub_sub_cancel] using h

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchCompact

section FileArchIntegral
/-!
Weighted density comparison on a moving interval. Either the weight or
the right endpoint can depend on X. In particular the self-pairing has
weight D_X, and ordinary bounded compactly supported steps are allowed.
-/
noncomputable section
open Filter Set intervalIntegral
open MeasureTheory (volume ae_restrict_mem ae_restrict_of_ae)
open Goldbach.Carry.Cyc (r N D D_values)
open Goldbach.Cubic.Period.Arch.Carry (binary clipped digit_nonpos)
open scoped Topology Interval

namespace Goldbach.Cubic.Period.Arch.Density

variable {M : ℕ} [Fact M.Prime] {α β A B X L : ℝ} {w f : ℝ → ℝ}

def weighted (w f : ℝ → ℝ) (A B : ℝ) := ∫ u in A..B, w u * (f u / u^2)

theorem weighted_integrable (hw : Measurable w) (hL : ∀ u, |w u| ≤ L)
    (hf : IntervalIntegrable f volume A B) :
    IntervalIntegrable (fun u => w u * f u) volume A B := by
  refine (hf.norm.const_mul L).mono_fun' ?_ ?_
  · exact hw.aestronglyMeasurable.restrict.mul hf.aestronglyMeasurable_restrict_uIoc
  · refine Eventually.of_forall fun u => ?_
    change ‖w u * f u‖ ≤ L * ‖f u‖
    rw [norm_mul,Real.norm_eq_abs (w u)]
    exact mul_le_mul_of_nonneg_right (hL u) (norm_nonneg _)

theorem major_subinterval (hA : 0 < A) (hx : A < X) (hab : A ≤ B) (hB : B ≤ X) :
    IntervalIntegrable (major X) volume A B ∧ (∫ u in A..B, major X u) ≤ cost A X := by
  have hi := major_integrable hA hx.le
  refine ⟨hi.mono_set ?_,?_⟩
  · rw [uIcc_of_le hab,uIcc_of_le hx.le]
    exact Icc_subset_Icc le_rfl hB
  have hp : 0 ≤ᵐ[volume.restrict (Ioc A X)] major X := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (volume.ae_ne X)] with u hu hn
    exact major_nonneg (hA.trans hu.1) (hu.2.lt_of_ne hn)
  exact (integral_mono_interval le_rfl hab hB hp hi).trans (major_integral hA hx)

/-- An L¹ estimate with an explicit constant independent of the weight's jumps. -/
theorem weighted_error (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hA : 0 < A) (hx : A < X) (hab : A ≤ B) (hB : B ≤ X)
    (hw : Measurable w) (hL : ∀ u, |w u| ≤ L) :
    |weighted w (actual j α β X) A B - weighted w (archForm F j α β) A B| ≤ L * cost A X := by
  have hl : 0 ≤ L := (abs_nonneg _).trans (hL A)
  have h₁ := weighted_integrable hw hL (actual_integrable j α β X hA hab)
  have h₂ := weighted_integrable hw hL (form_integrable j hb ha hA hab)
  obtain ⟨hi,he⟩ := major_subinterval hA hx hab hB
  rw [weighted,weighted,← integral_sub h₁ h₂,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le hab ?_ (hi.const_mul L)).trans ?_
  · filter_upwards [gap_ae j hb ha hA hB] with u hu hm
    obtain ⟨hp,hg⟩ := hu hm
    change ‖w u * (actual j α β X u / u^2) - w u * (archForm F j α β u / u^2)‖ ≤ L * major X u
    rw [← mul_sub,Real.norm_eq_abs,abs_mul]
    change |w u| * |gap j α β X u| ≤ L * major X u
    rw [abs_of_nonneg hp]
    exact mul_le_mul (hL u) hg hp hl
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left he hl

theorem weighted_limit (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hA : 0 < A) {b : ℝ → ℝ} (hB : ∀ᶠ X : ℝ in atTop, A ≤ b X ∧ b X ≤ X)
    {W : ℝ → ℝ → ℝ} (hw : ∀ X, Measurable (W X)) (hL : ∀ X u, |W X u| ≤ L) :
    Tendsto (fun X : ℝ => weighted (W X) (actual j α β X) A (b X) -
      weighted (W X) (archForm F j α β) A (b X)) atTop (𝓝 0) := by
  have h := (cost_limit hA).const_mul L
  rw [mul_zero] at h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop A,hB,h.eventually (gt_mem_nhds hε)]
    with X hx he hX
  rw [Real.dist_eq,sub_zero]
  exact (weighted_error j hb ha hA hx he.1 he.2 (hw X) (hL X)).trans_lt hX

theorem fixed_limit (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hA : 0 < A) (hab : A ≤ B) (hw : Measurable w) (hL : ∀ u, |w u| ≤ L) :
    Tendsto (fun X : ℝ => weighted w (actual j α β X) A B) atTop
      (𝓝 (weighted w (archForm F j α β) A B)) := by
  have h := weighted_limit j hb ha hA (b := fun _ => B)
    ((eventually_ge_atTop B).mono fun _ hx => ⟨hab,hx⟩) (W := fun _ => w)
    (fun _ => hw) (fun _ => hL)
  simpa only [sub_add_cancel,zero_add] using h.add_const (weighted w (archForm F j α β) A B)

private theorem measurable_count (a ℓ : ℝ) : Measurable (fun u : ℝ => N a (ℓ*u)) := by
  have he : Measurable (fun u : ℝ => ℓ*u+1-a) :=
    ((measurable_const.mul measurable_id).add measurable_const).sub measurable_const
  exact (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp he.nat_floor

theorem measurable_digit (j : (ZMod M)ˣ) (α β : ℝ) : Measurable (D j α β) :=
  ((measurable_count (r j) α).sub (measurable_count (r j) β)).sub
    (measurable_count 1 (α-β))

theorem measurable_cut (j : (ZMod M)ˣ) (α β X : ℝ) : Measurable (clipped j α β X) := by
  unfold clipped
  exact Measurable.ite measurableSet_Iio (measurable_digit j α β) measurable_const

theorem digit_abs (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β ≤ α) (u : ℝ) :
    |D j α β u| ≤ 1 := by
  rcases le_total 0 u with e|e
  · rcases D_values j hb.le ha e with h|h <;> simp [h]
  simp [digit_nonpos j hb.le ha e]

theorem cut_abs (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β ≤ α) (X u : ℝ) :
    |clipped j α β X u| ≤ 1 := by
  rcases binary j hb.le ha X u with h|h <;> simp [h]

/-- D_X vanishes at X. Dropping that single endpoint in the integral is exact. -/
theorem weighted_cut (j : (ZMod M)ˣ) (α β : ℝ) (h : A ≤ X) (f : ℝ → ℝ) :
    weighted (clipped j α β X) f A X = weighted (D j α β) f A X := by
  unfold weighted
  refine integral_congr_Ioo_of_le h ?_
  intro u hu
  simp only [clipped,ite_eq_left hu.2]

theorem digit_error (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α)
    (hA : 0 < A) (hx : A < X) :
    |weighted (clipped j α β X) (actual j α β X) A X -
      weighted (D j α β) (archForm F j α β) A X| ≤ cost A X := by
  rw [weighted_cut j α β hx.le]
  simpa only [one_mul] using weighted_error j hb ha hA hx hx.le le_rfl
    (measurable_digit j α β) (digit_abs j hb ha.le)

theorem digit_limit (j : (ZMod M)ˣ) (hb : 0 < β) (ha : β < α) (hA : 0 < A) :
    Tendsto (fun X : ℝ => weighted (clipped j α β X) (actual j α β X) A X -
      weighted (D j α β) (archForm F j α β) A X) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop A,(cost_limit hA).eventually (gt_mem_nhds hε)]
    with X hx hX
  rw [Real.dist_eq,sub_zero]
  exact (digit_error j hb ha hA hx).trans_lt hX

end Goldbach.Cubic.Period.Arch.Density
end
end FileArchIntegral

section FileArchGlobal
/-!
Return from scalar density integrals to the canonical finite realization.
Summing the half-open bands over each label first makes the error budget
independent of the cardinality of the carry partition.
-/
noncomputable section
open Filter Finset intervalIntegral
open MeasureTheory (volume)
open Goldbach.Carry.Cyc (r D)
open scoped Topology Classical

namespace Goldbach.Cubic.Period.Arch.Density

open Far (readBand profile covers)

variable {G ι : Type*} {A X a b : ℝ}

theorem measurable_read (v : Band G) (g : G) : Measurable (readBand v g) := by
  have hs : MeasurableSet {u | covers v g u} := by
    by_cases he : v.tag = g
    · have h : {u | covers v g u} = Set.Ico v.lo v.hi := by
        ext u
        simp [covers,he]
      rw [h]
      exact measurableSet_Ico
    · simp [covers,he]
  exact Measurable.ite hs measurable_const measurable_const

theorem read_abs (v : Band G) (g : G) (u : ℝ) : |readBand v g u| ≤ |v.amp| := by
  unfold readBand
  split
  · exact le_rfl
  · simp

private theorem inside_integrable {f : ℝ → ℝ} (hf : IntervalIntegrable f volume A X)
    (hl : A ≤ a) (hm : a ≤ b) (hr : b ≤ X) : IntervalIntegrable f volume a b := by
  refine hf.mono_set ?_
  rw [Set.uIcc_of_le hm,Set.uIcc_of_le (hl.trans (hm.trans hr))]
  exact Set.Icc_subset_Icc hl hr

theorem read_integral (v : Band G) (g : G) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume A X) (hl : A ≤ v.lo) (hr : v.hi ≤ X) :
    (∫ u in A..X, readBand v g u * f u) =
      if v.tag = g then v.amp * ∫ u in v.lo..v.hi, f u else 0 := by
  by_cases ht : v.tag = g
  · rw [ite_eq_left ht]
    have he := weighted_integrable (measurable_read v g) (read_abs v g) hf
    have h₁ : (∫ u in A..v.lo, readBand v g u * f u) = 0 := by
      calc
        _ = ∫ _u in A..v.lo, (0:ℝ) := by
          refine integral_congr_Ioo_of_le hl fun u hu => ?_
          simp [readBand,covers,hu.2.not_ge]
        _ = 0 := by simp
    have h₂ : (∫ u in v.hi..X, readBand v g u * f u) = 0 := by
      calc
        _ = ∫ _u in v.hi..X, (0:ℝ) := by
          refine integral_congr_Ioo_of_le hr fun u hu => ?_
          simp [readBand,covers,hu.1.le.not_gt]
        _ = 0 := by simp
    rw [← integral_add_adjacent_intervals
      (inside_integrable he le_rfl hl (v.ordered.trans hr))
      (inside_integrable he hl (v.ordered.trans hr) le_rfl),h₁,zero_add,
      ← integral_add_adjacent_intervals (inside_integrable he hl v.ordered hr)
        (inside_integrable he (hl.trans v.ordered) hr le_rfl),h₂,add_zero,
      ← integral_const_mul]
    refine integral_congr_Ioo_of_le v.ordered fun u hu => ?_
    simp only [readBand,ite_eq_left (show covers v g u from ⟨ht,hu.1.le,hu.2⟩)]
  · simp [readBand,covers,ht]

/-- The sum of the actual band integrals is the sum of the integrals on
each label with weight equal to the profile, including for empty bands. -/
theorem sum_bands [Fintype G] [Fintype ι] (v : ι → Band G) (f : G → ℝ → ℝ)
    (hf : ∀ g, IntervalIntegrable (fun u => f g u / u^2) volume A X)
    (hv : ∀ i, A ≤ (v i).lo ∧ (v i).hi ≤ X) :
    (∑ i, (v i).amp * ∫ u in (v i).lo..(v i).hi, f (v i).tag u / u^2) =
      ∑ g, weighted (profile v g) (f g) A X := by
  have he (g : G) : weighted (profile v g) (f g) A X =
      ∑ i, (if (v i).tag = g then
        (v i).amp * ∫ u in (v i).lo..(v i).hi, f g u / u^2 else 0) := by
    simp only [weighted,profile,Finset.sum_mul]
    rw [integral_finsetSum (f := fun i u => readBand (v i) g u * (f g u / u^2))
      (fun i _ => weighted_integrable (measurable_read _ g) (read_abs _ g) (hf g))]
    exact sum_congr rfl fun i _ => read_integral (v i) g (hf g) (hv i).1 (hv i).2
  simp_rw [he]
  rw [Finset.sum_comm (s := univ (α := G))]
  refine sum_congr rfl fun i _ => ?_
  simp

end Goldbach.Cubic.Period.Arch.Density

namespace Goldbach.Cubic.Period.Arch.Carry.Input
open Density Far
open Goldbach.Carry.Cyc (mod_pos)

variable {G τ ι : Type*} {M : ℕ} [Fact M.Prime] (P : Input G M)

/-- Keep the single target and the residue map fixed while moving X. -/
def atCut (X : ℝ) : Input G M where
  S := P.S
  j := P.j
  X := max P.S.hi X
  setup := ⟨P.setup.large,P.S.pos,P.S.ordered,P.setup.short,le_max_left _ _⟩
  unit := P.unit
  principal := P.principal

theorem strict (h : P.S.lo < P.S.hi) : rate M P.S.hi < rate M P.S.lo :=
  one_div_lt_one_div_of_lt (mul_pos (mod_pos M) P.S.pos)
    (mul_lt_mul_of_pos_left h (mod_pos M))

variable [Group G] [Fintype G] [Fintype τ] [Nonempty τ]
variable (c : τ → G) (hc : ∀ i, c i*c i = 1)

theorem self_sum (hopp : ∀ i g, P.j (c i*g) = -P.j g) :
    2 * archGamma c hc P.bands =
      ∑ g, weighted (P.digit g)
        (actual (P.j g) (rate M P.S.lo) (rate M P.S.hi) P.X) P.S.lo P.X := by
  have he (g : G) : profile P.bands g = P.digit g := funext (P.full g)
  have hv : ∀ i, P.S.lo ≤ (P.bands i).lo ∧ (P.bands i).hi ≤ P.X := by
    intro i
    cases i with
    | inl k => exact ⟨le_rfl,P.setup.cut⟩
    | inr k => exact P.range k
  rw [P.integral_self c hc hopp]
  have h := sum_bands P.bands
    (fun g => actual (P.j g) (rate M P.S.lo) (rate M P.S.hi) P.X)
    (fun g => actual_integrable _ _ _ _ P.S.pos (P.S.ordered.trans P.setup.cut)) hv
  simp_rw [he] at h
  exact h

/-- Main expression for the full set of labels. The integration limit is
still X, as needed when adding the finite-place terms. -/
def mainSum (X : ℝ) := ∑ g,
  weighted (D (P.j g) (rate M P.S.lo) (rate M P.S.hi))
    (Goldbach.Cubic.Period.Arch.Density.archForm F (P.j g) (rate M P.S.lo) (rate M P.S.hi)) P.S.lo X

theorem self_error (hopp : ∀ i g, P.j (c i*g) = -P.j g) (hs : P.S.lo < P.S.hi) :
    |2 * archGamma c hc P.bands - P.mainSum P.X| ≤ (Fintype.card G:ℝ) * cost P.S.lo P.X := by
  rw [P.self_sum c hc hopp,mainSum,← sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_sum (s := univ) fun g _ =>
    digit_error (P.j g) (rate_pos M P.setup.top_pos) (P.strict hs)
      P.S.pos (hs.trans_le P.setup.cut)
  rw [sum_const,card_univ,nsmul_eq_mul] at h
  exact h

theorem self_limit (hopp : ∀ i g, P.j (c i*g) = -P.j g) (hs : P.S.lo < P.S.hi) :
    Tendsto (fun X : ℝ => 2 * archGamma c hc (P.atCut X).bands - P.mainSum X)
      atTop (𝓝 0) := by
  have h := (cost_limit P.S.pos).const_mul (Fintype.card G:ℝ)
  rw [mul_zero] at h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop P.S.hi,h.eventually (gt_mem_nhds hε)] with X hx he
  have eq : (P.atCut X).X = X := max_eq_right hx
  have hb := (P.atCut X).self_error c hc hopp hs
  rw [eq] at hb
  rw [Real.dist_eq,sub_zero]
  exact hb.trans_lt he

variable [Fintype ι]

/-- For a fixed signed test no dependence on X remains in the limiting integral. -/
theorem mixed_limit (hopp : ∀ i g, P.j (c i*g) = -P.j g) (hs : P.S.lo < P.S.hi)
    (w : ι → Band G) :
    Tendsto (fun X : ℝ => archGamma c hc (Sum.elim w (P.atCut X).bands) -
      archGamma c hc w - archGamma c hc (P.atCut X).bands) atTop
      (𝓝 (∑ i, (w i).amp * ∫ u in (w i).lo..(w i).hi,
        Goldbach.Cubic.Period.Arch.Density.archForm F (P.j (w i).tag) (rate M P.S.lo) (rate M P.S.hi) u / u^2)) := by
  have ht (i : ι) := fixed_limit (P.j (w i).tag) (rate_pos M P.setup.top_pos)
    (P.strict hs) (w i).pos (w i).ordered (w := fun _ => 1) (L := 1)
    measurable_const (by simp)
  have h := tendsto_finsetSum univ fun i _ => (ht i).const_mul (w i).amp
  simp only [weighted,one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop P.S.hi] with X hx
  rw [(P.atCut X).integral_exact c hc hopp,show (P.atCut X).X = X from max_eq_right hx]
  rfl

end Goldbach.Cubic.Period.Arch.Carry.Input
end
end FileArchGlobal

section FileArchMass
/-!
The two masses of a labelled family in the original frequency variable.
First prove a moment identity on each label for every natural power.
A band has positive left endpoint, so the singular integrand on the
unused interval next to zero is identically zero. The cutoff X itself
is immaterial for the integral, even when a threshold lands at X.
-/
noncomputable section
open Finset
open MeasureTheory (volume IntegrableOn ae_restrict_mem ae_restrict_of_ae)
open scoped Classical
open Goldbach.Carry.Cyc (D)

namespace Goldbach.Cubic.Period.Arch.Mass
open Far (profile covers readBand)
open Density (read_integral weighted_integrable measurable_read read_abs reciprocal)

variable {G ι : Type*} {X : ℝ}

/-- Same order of arguments and measure as CYIntegral.moment. -/
def moment (X : ℝ) (q : ℕ) (f : ℝ → ℝ) :=
  ∫ u in Set.Ioc 0 X, f u / u^q

def bandMoment (q : ℕ) (v : Band G) :=
  v.amp * ∫ u in v.lo..v.hi, (1:ℝ) / u^q

theorem bandMoment_one (v : Band G) : bandMoment 1 v = v.width := by
  simp only [bandMoment,pow_one,integral_one_div_of_pos v.pos (v.pos.trans_le v.ordered),
    Band.width]

theorem bandMoment_two (v : Band G) : bandMoment 2 v = v.depth := by
  have h := (reciprocal (fun _ => 1) v.pos v.ordered intervalIntegrable_const).2
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h
  exact congrArg (fun z => v.amp * z) h

theorem read_moment (q : ℕ) (v : Band G) (g : G) (h : v.hi ≤ X) :
    IntegrableOn (fun u => readBand v g u / u^q) (Set.Ioc 0 X) volume ∧
    moment X q (readBand v g) = if v.tag = g then bandMoment q v else 0 := by
  have hl := v.ordered.trans h
  have hp := v.pos.trans_le hl
  have hf : IntervalIntegrable (fun x : ℝ => (1:ℝ)/x^q) volume v.lo X := by
    refine intervalIntegral.intervalIntegrable_one_div (f := fun x : ℝ => x^q)
      ?_ (continuousOn_id.pow q)
    rw [Set.uIcc_of_le hl]
    exact fun x hx => pow_ne_zero q (v.pos.trans_le hx.1).ne'
  have hh : IntervalIntegrable (fun u => readBand v g u / u^q) volume v.lo X := by
    simpa only [mul_one_div] using weighted_integrable (measurable_read v g) (read_abs v g) hf
  have he : Set.EqOn (fun u => readBand v g u / u^q) (fun _ => 0) (Set.Ioo 0 v.lo) := by
    intro u hu
    simp [readBand,covers,hu.2.not_ge]
  have hz : IntervalIntegrable (fun u => readBand v g u / u^q) volume 0 v.lo := by
    refine (intervalIntegrable_const (c := (0:ℝ))).congr_uIoo ?_
    rw [Set.uIoo_of_le v.pos.le]
    exact he.symm
  refine ⟨(hz.trans hh).1,?_⟩
  rw [moment,← intervalIntegral.integral_of_le hp.le,
    ← intervalIntegral.integral_add_adjacent_intervals hz hh,
    intervalIntegral.integral_congr_Ioo_of_le v.pos.le he]
  simpa only [intervalIntegral.integral_zero,zero_add,bandMoment,mul_one_div] using
    read_integral v g hf le_rfl h

variable [Fintype ι]

/-- No disjointness, support gap or sign assumption on the family. -/
theorem profile_moment (v : ι → Band G) (h : ∀ i, (v i).hi ≤ X) (q : ℕ) (g : G) :
    IntegrableOn (fun u => profile v g u / u^q) (Set.Ioc 0 X) volume ∧
    moment X q (profile v g) =
      ∑ i, if (v i).tag = g then bandMoment q (v i) else 0 := by
  let f (i : ι) (u : ℝ) := readBand (v i) g u / u^q
  have hi (i : ι) (_ : i ∈ univ) : IntegrableOn (f i) (Set.Ioc 0 X) volume :=
    (read_moment q (v i) g (h i)).1
  have he : (fun u => profile v g u / u^q) = fun u => ∑ i, f i u := by
    funext u
    rw [profile,Finset.sum_div]
  constructor
  · rw [he]
    exact MeasureTheory.integrable_finsetSum univ (f := f) hi
  · rw [moment,he,MeasureTheory.integral_finsetSum univ (f := f) hi]
    exact sum_congr rfl fun i _ => (read_moment q (v i) g (h i)).2

theorem label_width (v : ι → Band G) (h : ∀ i, (v i).hi ≤ X) (g : G) :
    (∫ u in Set.Ioc 0 X, profile v g u / u) =
      ∑ i, if (v i).tag = g then (v i).width else 0 := by
  simpa only [moment,pow_one,bandMoment_one] using (profile_moment v h 1 g).2

theorem label_depth (v : ι → Band G) (h : ∀ i, (v i).hi ≤ X) (g : G) :
    (∫ u in Set.Ioc 0 X, profile v g u / u^2) =
      ∑ i, if (v i).tag = g then (v i).depth else 0 := by
  simpa only [moment,bandMoment_two] using (profile_moment v h 2 g).2

variable [Fintype G]

theorem family_moment (v : ι → Band G) (h : ∀ i, (v i).hi ≤ X) (q : ℕ) :
    (∑ i, bandMoment q (v i)) = ∑ g, moment X q (profile v g) := by
  simp_rw [show ∀ g, moment X q (profile v g) =
    ∑ i, if (v i).tag = g then bandMoment q (v i) else 0 from
      fun g => (profile_moment v h q g).2]
  rw [Finset.sum_comm (s := univ (α := G))]
  simp

theorem family_width (v : ι → Band G) (h : ∀ i, (v i).hi ≤ X) :
    Family.width v = ∑ g, ∫ u in Set.Ioc 0 X, profile v g u / u := by
  simpa only [Family.width,moment,pow_one,bandMoment_one] using family_moment v h 1

theorem family_depth (v : ι → Band G) (h : ∀ i, (v i).hi ≤ X) :
    Family.depth v = ∑ g, ∫ u in Set.Ioc 0 X, profile v g u / u^2 := by
  simpa only [Family.depth,moment,bandMoment_two] using family_moment v h 2

/-- Move the label average under the integral before replacing the profile.
Only the open interval matters, whereas all moment statements use Ioc. -/
theorem mean_moment (v : ι → Band G) (h : ∀ i, (v i).hi ≤ X) (q : ℕ)
    {f : ℝ → ℝ} (he : ∀ u ∈ Set.Ioo 0 X, (∑ g, profile v g u) / (Fintype.card G:ℝ) = f u) :
    (∑ i, bandMoment q (v i)) / (Fintype.card G:ℝ) = moment X q f := by
  have hi (g : G) (_ : g ∈ univ) := (profile_moment v h q g).1
  rw [family_moment v h q]
  unfold moment
  rw [← MeasureTheory.integral_finsetSum univ
    (f := fun g u => profile v g u / u^q) hi,← MeasureTheory.integral_div]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne X)] with u hu hne
  rw [← Finset.sum_div,div_right_comm,he u ⟨hu.1,hu.2.lt_of_ne hne⟩]

end Goldbach.Cubic.Period.Arch.Mass

namespace Goldbach.Cubic.Period.Arch.Carry.Input
open Far (profile)

variable {G : Type*} {M : ℕ} [Fact M.Prime] [Fintype G] (P : Input G M)

theorem bands_upper (i : Unit ⊕ P.table.Index) : (P.bands i).hi ≤ P.X := by
  cases i with
  | inl k => exact P.setup.cut
  | inr k => exact (P.range k).2

/-- The assumed uniformity is used only once, after summing the profiles. -/
theorem moment_avg
    (hj : ∀ f : (ZMod M)ˣ → ℝ, (∑ g, f (P.j g)) / (Fintype.card G:ℝ) = Goldbach.Carry.Cyc.avg f) (q : ℕ) :
    (∑ i, Mass.bandMoment q (P.bands i)) / (Fintype.card G:ℝ) =
      Mass.moment P.X q (fun u =>
        Goldbach.Carry.Cyc.avg (fun i : (ZMod M)ˣ => D i (rate M P.S.lo) (rate M P.S.hi) u)) := by
  refine Mass.mean_moment P.bands P.bands_upper q ?_
  intro u hu
  have he (g : G) : profile P.bands g u =
      D (P.j g) (rate M P.S.lo) (rate M P.S.hi) u := by
    rw [bands,P.full,digit,clipped,ite_eq_left hu.2]
  simp_rw [he]
  exact hj (fun i => D i (rate M P.S.lo) (rate M P.S.hi) u)

/-- Keep the powers 1 and 2 unreduced for a definitional bridge to Bbar and Rbar. -/
theorem masses
    (hj : ∀ f : (ZMod M)ˣ → ℝ, (∑ g, f (P.j g)) / (Fintype.card G:ℝ) =
      Goldbach.Carry.Cyc.avg f) :
    let f := fun u => Goldbach.Carry.Cyc.avg
      (fun i : (ZMod M)ˣ => D i (rate M P.S.lo) (rate M P.S.hi) u)
    Family.width P.bands / (Fintype.card G:ℝ) = Mass.moment P.X 1 f ∧
    Family.depth P.bands / (Fintype.card G:ℝ) = Mass.moment P.X 2 f := by
  dsimp only
  constructor
  · simpa only [Family.width,Mass.bandMoment_one] using P.moment_avg hj 1
  · simpa only [Family.depth,Mass.bandMoment_two] using P.moment_avg hj 2

theorem width_avg
    (hj : ∀ f : (ZMod M)ˣ → ℝ, (∑ g, f (P.j g)) / (Fintype.card G:ℝ) = Goldbach.Carry.Cyc.avg f) :
    Family.width P.bands / (Fintype.card G:ℝ) =
      ∫ u in Set.Ioc 0 P.X,
        ((∑ i : (ZMod M)ˣ, D i (rate M P.S.lo) (rate M P.S.hi) u) / ((M:ℝ)-1)) / u := by
  simpa only [Family.width,Mass.bandMoment_one,Mass.moment,pow_one,Goldbach.Carry.Cyc.avg] using P.moment_avg hj 1

theorem depth_avg
    (hj : ∀ f : (ZMod M)ˣ → ℝ, (∑ g, f (P.j g)) / (Fintype.card G:ℝ) = Goldbach.Carry.Cyc.avg f) :
    Family.depth P.bands / (Fintype.card G:ℝ) =
      ∫ u in Set.Ioc 0 P.X,
        ((∑ i : (ZMod M)ˣ, D i (rate M P.S.lo) (rate M P.S.hi) u) / ((M:ℝ)-1)) / u^2 := by
  simpa only [Family.depth,Mass.bandMoment_two,Mass.moment,Goldbach.Carry.Cyc.avg] using P.moment_avg hj 2

end Goldbach.Cubic.Period.Arch.Carry.Input
end
end FileArchMass

section FileRieszTable
/-!
SPDX-License-Identifier: Apache-2.0

# 将整行的极化积分压回每个实际频带

在全实轴换元时先计算每一个方向。只有在有限测试的支撑上才拆和。
没有先把跨频项作对称化，也没有要求两个方向的矩阵相同。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Fiber
open Goldbach.Cubic.Period (Band)
open Goldbach.Cubic.Period.Arch.Far (profile readBand covers)
open MeasureTheory Finset
open scoped Classical ArithmeticFunction.vonMangoldt

variable {G ι κ : Type*} [Fintype G] [Fintype ι] [Fintype κ]
variable {M : ℕ} [Fact M.Prime] {j : G → (ZMod M)ˣ} {α β X : ℝ}
variable {n : ℕ} {Q : ℝ → Kernel G}

def vector (v : ι → Band G) (u : ℝ) (g : G) := profile v g u

def singleTerm (v : Band G) (f : G → ℝ → ℝ) :=
  (Set.Ico v.lo v.hi).indicator (fun u => v.amp * (f v.tag u / u^2))

theorem vector_eval (v : ι → Band G) (f : G → ℝ → ℝ) (u : ℝ) :
    (∑ g, vector v u g * f g u) / u^2 = ∑ i, singleTerm (v i) f u := by
  simp only [vector,profile,Finset.sum_mul,Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (v i).tag]
  · by_cases hu : u ∈ Set.Ico (v i).lo (v i).hi
    · rw [singleTerm,Set.indicator_of_mem hu,readBand,
        ite_eq_left (show covers (v i) (v i).tag u from ⟨rfl,hu⟩),mul_div_assoc]
    · have hn : ¬ covers (v i) (v i).tag u := fun h => hu h.2
      rw [singleTerm,Set.indicator_of_notMem hu,readBand,ite_eq_right hn,zero_mul,zero_div]
  · intro g _ h
    rw [readBand,ite_eq_right (show ¬covers (v i) g u from fun e => h e.1.symm),
      zero_mul,zero_div]
  · simp

theorem vector_sum (v : ι → Band G) (f : G → ℝ → ℝ)
    (hi : ∀ i, IntervalIntegrable (fun u => f (v i).tag u / u^2) volume (v i).lo (v i).hi) :
    (∫ u : ℝ, (∑ g, vector v u g * f g u) / u^2) =
      ∑ i, (v i).amp * ∫ u in (v i).lo..(v i).hi, f (v i).tag u / u^2 := by
  have hh (i : ι) : Integrable (singleTerm (v i) f) := by
    rw [singleTerm,integrable_indicator_iff measurableSet_Ico,
      integrableOn_congr_set_ae Ico_ae_eq_Ioc]
    exact (hi i).1.const_mul _
  simp_rw [vector_eval]
  rw [integral_finsetSum _ fun i _ => hh i]
  refine sum_congr rfl fun i _ => ?_
  rw [singleTerm,integral_indicator measurableSet_Ico,setIntegral_congr_set Ico_ae_eq_Ioc,
    intervalIntegral.integral_of_le (v i).ordered,integral_const_mul]

theorem data (hb : 0 ≤ β) (ha : β ≤ α) (v : Band G) :
    Raw.Data (fun _ => 1) α β v.lo v.hi :=
  ⟨hb,ha,v.pos,v.ordered,measurable_const,fun _ _ => by norm_num⟩

def rowTerm (j : G → (ZMod M)ˣ) (α β X : ℝ) (n : ℕ) (v : Band G) :=
  Λ n * Raw.entry (fun _ => 1) v.lo v.hi (Raw.lower (j v.tag) α β X n)

def colTerm (j : G → (ZMod M)ˣ) (α β X : ℝ) (n : ℕ) (v : Band G) :=
  Λ n / n * Raw.entry (fun _ => 1) v.lo v.hi (Raw.upper (j v.tag) α β X n)

def eqTerm (j : G → (ZMod M)ˣ) (α β X : ℝ) (v : Band G) :=
  Raw.entry (fun _ => 1) v.lo v.hi (Raw.same (j v.tag) α β X)

theorem lower (h : ∀ u, Reads j n (Q u)) (hb : 0 ≤ β) (ha : β ≤ α)
    (X : ℝ) (v : ι → Band G) :
    contact n Q (vector v) (digits j α β X) =
      ∑ i, (v i).amp * rowTerm j α β X n (v i) := by
  rw [low_contact h]
  let f (g : G) (u : ℝ) := lowTerm (j g) α β u X n
  have hi (i : ι) : IntervalIntegrable (fun u => f (v i).tag u / u^2)
      volume (v i).lo (v i).hi := by
    simpa only [f,lowTerm,Raw.lower,one_mul,mul_div_assoc] using
      (((data hb ha (v i)).lower_int (j (v i).tag) X n).const_mul (Λ n))
  rw [vector_sum v f hi]
  simp only [f,rowTerm,lowTerm,Raw.entry,Raw.lower,one_mul,mul_div_assoc,
    intervalIntegral.integral_const_mul]

theorem upper (hn : 0 < n) (h : ∀ u, Reads j n (Q u)) (hb : 0 ≤ β) (ha : β ≤ α)
    (X : ℝ) (v : ι → Band G) :
    contact n Q (digits j α β X) (vector v) =
      ∑ i, (v i).amp * colTerm j α β X n (v i) := by
  rw [high_contact hn h]
  let f (g : G) (u : ℝ) := highTerm (j g) α β u X n
  have hi (i : ι) : IntervalIntegrable (fun u => f (v i).tag u / u^2)
      volume (v i).lo (v i).hi := by
    simpa only [f,highTerm,Raw.upper,one_mul,mul_div_assoc] using
      (((data hb ha (v i)).upper_int (j (v i).tag) X n).const_mul (Λ n / n))
  rw [vector_sum v f hi]
  simp only [f,colTerm,highTerm,Raw.entry,Raw.upper,one_mul,mul_div_assoc,
    intervalIntegral.integral_const_mul]

theorem diagonal (h : ∀ u, Same j (Q u)) (hb : 0 ≤ β) (ha : β ≤ α)
    (X : ℝ) (v : ι → Band G) :
    equal Q (digits j α β X) (vector v) =
      ∑ i, (v i).amp * eqTerm j α β X (v i) := by
  rw [same_contact h]
  let f (g : G) := Raw.same (j g) α β X
  have hi (i : ι) : IntervalIntegrable (fun u => f (v i).tag u / u^2)
      volume (v i).lo (v i).hi := by
    simpa only [one_mul] using (data hb ha (v i)).same_int (j (v i).tag) X
  refine (vector_sum v f hi).trans ?_
  simp only [f,eqTerm,Raw.entry,one_mul]

/-- Every coefficient may change at a slot boundary. Only its two projections are fixed. -/
structure Table (G : Type*) where
  terms : Finset ℕ
  diag : ℝ → Kernel G
  off : ℕ → ℝ → Kernel G

namespace Table

variable (s : Table G)

structure Aligned (s : Table G) (j : G → (ZMod M)ˣ) : Prop where
  pos : ∀ n ∈ s.terms, 0 < n
  fixed : ∀ u, Same j (s.diag u)
  move : ∀ n ∈ s.terms, ∀ u, Reads j n (s.off n u)


def polar (u : κ → Band G) (v : ι → Band G) :=
  Goldbach.Cubic.Period.Family.width u / Fintype.card G * Goldbach.Cubic.Period.Family.depth v +
  Goldbach.Cubic.Period.Family.depth u / Fintype.card G * Goldbach.Cubic.Period.Family.width v +
  (equal s.diag (vector u) (vector v) -
    (∑ n ∈ s.terms, contact n (s.off n) (vector v) (vector u)) -
    (∑ n ∈ s.terms, contact n (s.off n) (vector u) (vector v)))

def price (j : G → (ZMod M)ˣ) (α β X : ℝ) (v : Band G) :=
  Bbar M α β X * v.depth + Rbar M α β X * v.width +
  (v.amp * eqTerm j α β X v -
    (∑ n ∈ s.terms, v.amp * rowTerm j α β X n v) -
    (∑ n ∈ s.terms, v.amp * colTerm j α β X n v))

theorem one_band (hb : 0 ≤ β) (ha : β ≤ α) (v : Band G)
    (h₁ : Raw.Covers ⌊(M:ℝ)*(α*v.hi)⌋₊ s.terms)
    (h₂ : Raw.Covers ⌊X/v.lo⌋₊ s.terms) :
    s.price j α β X v = v.amp * ∫ t in v.lo..v.hi, rawPart (j v.tag) α β t X / t^2 := by
  have hp := (data hb ha v).raw_on (j v.tag) h₁ h₂
  simp only [one_mul] at hp
  have hw := Goldbach.Cubic.Period.Arch.Mass.bandMoment_one v
  have hd := Goldbach.Cubic.Period.Arch.Mass.bandMoment_two v
  simp only [Goldbach.Cubic.Period.Arch.Mass.bandMoment,pow_one] at hw hd
  rw [price,hp,← hw,← hd]
  simp only [rowTerm,colTerm,eqTerm,Raw.entry,one_mul,← Finset.mul_sum]
  ring

theorem polar_sum (hs : s.Aligned j) (hb : 0 ≤ β) (ha : β ≤ α)
    (u : κ → Band G) (v : ι → Band G)
    (hd : vector u = digits j α β X)
    (hB : Goldbach.Cubic.Period.Family.width u / (Fintype.card G : ℝ) = Bbar M α β X)
    (hR : Goldbach.Cubic.Period.Family.depth u / (Fintype.card G : ℝ) = Rbar M α β X) :
    s.polar u v = ∑ i, s.price j α β X (v i) := by
  rw [polar,hB,hR,hd,diagonal hs.fixed hb ha]
  have hL : (∑ n ∈ s.terms, contact n (s.off n) (vector v) (digits j α β X)) =
      ∑ i, ∑ n ∈ s.terms, (v i).amp * rowTerm j α β X n (v i) := by
    rw [sum_comm]
    exact sum_congr rfl fun n hn => lower (hs.move n hn) hb ha X v
  have hH : (∑ n ∈ s.terms, contact n (s.off n) (digits j α β X) (vector v)) =
      ∑ i, ∑ n ∈ s.terms, (v i).amp * colTerm j α β X n (v i) := by
    rw [sum_comm]
    exact sum_congr rfl fun n hn => upper (hs.pos n hn) (hs.move n hn) hb ha X v
  rw [hL,hH]
  simp only [Goldbach.Cubic.Period.Family.width,Goldbach.Cubic.Period.Family.depth,
    price,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]

theorem exact_sum (hs : s.Aligned j) (hb : 0 ≤ β) (ha : β ≤ α)
    (u : κ → Band G) (v : ι → Band G)
    (hd : vector u = digits j α β X)
    (hB : Goldbach.Cubic.Period.Family.width u / (Fintype.card G : ℝ) = Bbar M α β X)
    (hR : Goldbach.Cubic.Period.Family.depth u / (Fintype.card G : ℝ) = Rbar M α β X)
    (h₁ : ∀ i, Raw.Covers ⌊(M:ℝ)*(α*(v i).hi)⌋₊ s.terms)
    (h₂ : ∀ i, Raw.Covers ⌊X/(v i).lo⌋₊ s.terms) :
    s.polar u v = ∑ i, (v i).amp * ∫ t in (v i).lo..(v i).hi, rawPart (j (v i).tag) α β t X / t^2 := by
  rw [s.polar_sum hs hb ha u v hd hB hR]
  exact sum_congr rfl fun i _ => s.one_band hb ha (v i) (h₁ i) (h₂ i)

end Table

end Goldbach.Carry.Cyc.Fiber
end
end FileRieszTable

section FileCPWeight
/-!
# 有界区间原函数与平方倒数权

把 1/u² 表为 2v⁻³ 在 v≥u 的积分。对 (a,X] × (a,∞) 先证乘积可积，
再用 Fubini。反向积分中的原函数上端是 min X v，无需 X 为正。
-/
noncomputable section
namespace Goldbach.Carry.Cyc.Pairing
open Real MeasureTheory Filter Set
open scoped Topology Classical

structure Control (q : ℝ → ℝ → ℝ) (C : ℝ) : Prop where
  int : ∀ (X a b : ℝ), 0 < a → a ≤ b → IntervalIntegrable (q X) volume a b
  bound : ∀ (X a b : ℝ), 0 < a → a ≤ b → |∫ t in a..b, q X t| ≤ C
  lim : ∀ (a b : ℝ), 0 < a → a ≤ b →
    Tendsto (fun X => ∫ t in a..b, q X t) atTop (𝓝 0)

def half (q : ℝ → ℝ → ℝ) (a X : ℝ) := ∫ u in Ioc a X, q X u / u^2

def kernel (v : ℝ) := 2 * v ^ (-3:ℝ)

theorem kernel_int {a : ℝ} (ha : 0 < a) : IntegrableOn kernel (Ioi a) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) ha).const_mul 2

theorem kernel_mass {a : ℝ} (ha : 0 < a) : (∫ v in Ioi a, kernel v) = 1/a^2 := by
  unfold kernel
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) ha,
    show (-3:ℝ)+1 = -2 by norm_num, Real.rpow_neg ha.le,Real.rpow_two]
  ring

private def tri (f : ℝ → ℝ) (u v : ℝ) := if u ≤ v then f u * kernel v else 0

private def capped (f : ℝ → ℝ) (a X v : ℝ) :=
  (∫ u in Ioc a (min X v), f u) * kernel v

private theorem tri_int {f : ℝ → ℝ} {a X : ℝ} (ha : 0 < a)
    (hf : IntegrableOn f (Ioc a X)) :
    Integrable (Function.uncurry (tri f))
      ((volume.restrict (Ioc a X)).prod (volume.restrict (Ioi a))) := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} := measurableSet_le measurable_fst measurable_snd
  have hk : Integrable kernel (volume.restrict (Ioi a)) := kernel_int ha
  have hu : Integrable f (volume.restrict (Ioc a X)) := hf
  have he : Function.uncurry (tri f) =
      {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (fun p => f p.1 * kernel p.2) := by
    ext p
    simp [Function.uncurry,tri,Set.indicator]
  rw [he]
  exact (hu.mul_prod hk).indicator hs

private theorem tri_left (f : ℝ → ℝ) {a u : ℝ} (ha : 0 < a) (hu : a < u) :
    (∫ v in Ioi a, tri f u v) = f u / u^2 := by
  have he : tri f u = (Ici u).indicator (fun v => f u * kernel v) := by
    ext v
    simp [tri, Set.indicator]
  have hs : Ici u ⊆ Ioi a := fun _ hv => hu.trans_le hv
  rw [he,setIntegral_indicator measurableSet_Ici,inter_eq_right.mpr hs,
    integral_const_mul,integral_Ici_eq_integral_Ioi,kernel_mass (ha.trans hu),mul_one_div]

private theorem tri_right (f : ℝ → ℝ) (a X v : ℝ) :
    (∫ u in Ioc a X, tri f u v) = capped f a X v := by
  have he : (fun u => tri f u v) = (Iic v).indicator (fun u => f u * kernel v) := by
    ext u
    simp [tri, Set.indicator]
  rw [he,setIntegral_indicator measurableSet_Iic,Ioc_inter_Iic,integral_mul_const]
  rfl

variable {q : ℝ → ℝ → ℝ} {C a X : ℝ}

theorem Control.nonneg (h : Control q C) : 0 ≤ C := by
  simpa using h.bound 0 1 1 one_pos le_rfl

theorem Control.on_Ioc (h : Control q C) (ha : 0 < a) (X b : ℝ) :
    IntegrableOn (q X) (Ioc a b) := by
  rcases le_total a b with hab | hab
  · exact (h.int X a b ha hab).1
  · rw [Ioc_eq_empty hab.not_gt]
    exact integrableOn_empty

theorem Control.on_Ioc_bound (h : Control q C) (ha : 0 < a) (X b : ℝ) :
    |∫ u in Ioc a b, q X u| ≤ C := by
  rcases le_total a b with hab | hab
  · rw [← intervalIntegral.integral_of_le hab]
    exact h.bound X a b ha hab
  · simpa [Ioc_eq_empty hab.not_gt] using h.nonneg

theorem Control.half_int (h : Control q C) (ha : 0 < a) (X : ℝ) :
    IntegrableOn (fun u => q X u / u^2) (Ioc a X) := by
  have hi := (tri_int ha (h.on_Ioc ha X X)).integral_prod_left
  exact IntegrableOn.congr_fun hi (fun u hu => tri_left (q X) ha hu.1) measurableSet_Ioc

private theorem Control.capped_int (h : Control q C) (ha : 0 < a) (X : ℝ) :
    IntegrableOn (capped (q X) a X) (Ioi a) := by
  have hi := (tri_int ha (h.on_Ioc ha X X)).integral_prod_right
  exact IntegrableOn.congr_fun hi (fun v _ => tri_right (q X) a X v) measurableSet_Ioi

private theorem Control.swap (h : Control q C) (ha : 0 < a) (X : ℝ) :
    half q a X = ∫ v in Ioi a, capped (q X) a X v := by
  calc
    _ = ∫ u in Ioc a X, ∫ v in Ioi a, tri (q X) u v :=
      setIntegral_congr_fun measurableSet_Ioc fun u hu => (tri_left (q X) ha hu.1).symm
    _ = ∫ v in Ioi a, ∫ u in Ioc a X, tri (q X) u v :=
      integral_integral_swap (f := tri (q X)) (tri_int ha (h.on_Ioc ha X X))
    _ = _ := setIntegral_congr_fun measurableSet_Ioi fun v _ => tri_right (q X) a X v

private theorem Control.capped_bound (h : Control q C) (ha : 0 < a) (X : ℝ) :
    ∀ᵐ v ∂volume.restrict (Ioi a), ‖capped (q X) a X v‖ ≤ C * kernel v := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
  have hp := ha.trans (mem_Ioi.mp hv)
  have hk : 0 ≤ kernel v := by unfold kernel; positivity
  rw [Real.norm_eq_abs,capped,abs_mul,abs_of_nonneg hk]
  exact mul_le_mul_of_nonneg_right (h.on_Ioc_bound ha X _) hk

theorem Control.half_bound (h : Control q C) (ha : 0 < a) (X : ℝ) :
    |half q a X| ≤ C / a^2 := by
  rw [h.swap ha X,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((kernel_int ha).const_mul C) (h.capped_bound ha X)).trans ?_
  rw [integral_const_mul,kernel_mass ha,mul_one_div]

theorem Control.half_limit (h : Control q C) (ha : 0 < a) :
    Tendsto (half q a) atTop (𝓝 0) := by
  have hl : ∀ᵐ v ∂volume.restrict (Ioi a),
      Tendsto (fun X => capped (q X) a X v) atTop (𝓝 (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' := (mem_Ioi.mp hv).le
    have ht := (h.lim a v ha hv').mul_const (kernel v)
    rw [zero_mul] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop v] with X hX
    rw [capped,min_eq_right hX,intervalIntegral.integral_of_le hv']
  have ht := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi a)) (F := fun X => capped (q X) a X) (f := fun _ => (0:ℝ))
    (fun v => C * kernel v)
    (Eventually.of_forall fun X => (h.capped_int ha X).aestronglyMeasurable)
    (Eventually.of_forall (h.capped_bound ha)) ((kernel_int ha).const_mul C) hl
  rw [integral_zero] at ht
  exact ht.congr' (Eventually.of_forall fun X => (h.swap ha X).symm)

theorem Control.weighted_int (h : Control q C) (ha : 0 < a) (hx : a ≤ X) :
    IntervalIntegrable (fun u => q X u / u^2) volume a X :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr (h.half_int ha X)

theorem Control.weighted_bound (h : Control q C) (ha : 0 < a) (hx : a ≤ X) :
    |∫ u in a..X, q X u / u^2| ≤ C/a^2 := by
  rw [intervalIntegral.integral_of_le hx]
  exact h.half_bound ha X

theorem Control.weighted_limit (h : Control q C) (ha : 0 < a) :
    Tendsto (fun X => ∫ u in a..X, q X u / u^2) atTop (𝓝 0) := by
  refine (h.half_limit ha).congr' ?_
  filter_upwards [eventually_ge_atTop a] with X hX
  rw [intervalIntegral.integral_of_le hX,half]

end Goldbach.Carry.Cyc.Pairing
end
end FileCPWeight

section FileRieszHyperbola
/-!
SPDX-License-Identifier: Apache-2.0

# 冯芒戈尔特卷积的定长双曲线分割

先固定整数 m，再在 B = mN 的区域中按 k ≤ m 与 d ≤ N 分割。
只在 d ≤ N 处取整，故总误差不超过 ψ(N)。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Mertens
open Finset Real
open scoped Classical ArithmeticFunction.vonMangoldt

theorem psi_one (x : ℝ) : Chebyshev.psi x = ∑ d ∈ Icc 1 ⌊x⌋₊, Λ d := by
  have h : Icc 0 ⌊x⌋₊ = insert 0 (Icc 1 ⌊x⌋₊) := by
    ext d
    simp only [mem_insert,mem_Icc]
    omega
  rw [Chebyshev.psi_eq_sum_Icc,h,sum_insert (by simp)]
  simp

theorem psi_nat (N : ℕ) : Chebyshev.psi N = ∑ d ∈ Icc 1 N, Λ d := by
  rw [psi_one,Nat.floor_natCast]

theorem slice (B k : ℕ) (hk : 0 < k) :
    Chebyshev.psi ((B:ℝ)/k) =
      ∑ d ∈ Icc 1 B, if k ≤ B / d then Λ d else 0 := by
  rw [psi_one,Nat.floor_div_natCast,Nat.floor_natCast,← sum_filter]
  have h : (Icc 1 B).filter (fun d => k ≤ B / d) = Icc 1 (B / k) := by
    ext d
    rw [mem_filter,mem_Icc,mem_Icc]
    by_cases hd : 0 < d
    · rw [Nat.le_div_iff_mul_le hd,Nat.le_div_iff_mul_le hk,mul_comm k d]
      have hd' : d*k ≤ B → d ≤ B := fun ht => (Nat.le_mul_of_pos_right d hk).trans ht
      omega
    · omega
  rw [h]

def strip (m B : ℕ) := ∑ k ∈ Icc 1 m, Chebyshev.psi ((B:ℝ)/k)

theorem rectangle (m B : ℕ) :
    strip m B = ∑ d ∈ Icc 1 B, Λ d * (min m (B/d) : ℕ) := by
  unfold strip
  rw [sum_congr (rfl : Icc 1 m = Icc 1 m)
    (fun k hk => slice B k (mem_Icc.mp hk).1),sum_comm]
  apply sum_congr rfl
  intro d _
  have h : (Icc 1 m).filter (fun k => k ≤ B / d) = Icc 1 (min m (B/d)) := by
    ext k
    simp only [mem_filter,mem_Icc,le_min_iff]
    tauto
  rw [← sum_filter,h,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_comm]

def head (m N : ℕ) := ∑ d ∈ Icc 1 N, Λ d * ((m*N/d : ℕ):ℝ)

/-- 按两种截断重复计入的小矩形正好贡献 m ψ(N)。 -/
theorem hyperbola (m N : ℕ) (hm : 0 < m) :
    head m N + strip m (m*N) =
      log (Nat.factorial (m*N)) + m * Chebyshev.psi N := by
  have hb := Nat.le_mul_of_pos_left N hm
  have pad (g : ℕ → ℝ) :
      ∑ d ∈ Icc 1 N, g d = ∑ d ∈ Icc 1 (m*N), if d ≤ N then g d else 0 := by
    have h : (Icc 1 (m*N)).filter (fun d => d ≤ N) = Icc 1 N := by
      ext d
      simp only [mem_filter,mem_Icc]
      omega
    rw [← sum_filter,h]
  rw [head,rectangle,← Goldbach.Arithmetic.Carry.weighted_floor (le_refl (m*N)),
    psi_nat,Finset.mul_sum,pad,pad,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd' : 0 < d := (mem_Icc.mp hd).1
  by_cases h : d ≤ N
  · have hl := (Nat.le_div_iff_mul_le hd').mpr (Nat.mul_le_mul_left m h)
    rw [ite_eq_left h,ite_eq_left h,min_eq_left hl,mul_comm (m:ℝ) (Λ d)]
  · have hl := (Nat.div_lt_iff_lt_mul hd').mpr (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge h) hm)
    rw [ite_eq_right h,ite_eq_right h,min_eq_right hl.le,zero_add,add_zero]

/-- 对单一截断以前的所有项使用同一个单侧舍入界。 -/
theorem round (m N : ℕ) :
    head m N ≤ ((m*N:ℕ):ℝ) * A N ∧
    ((m*N:ℕ):ℝ) * A N ≤ head m N + Chebyshev.psi N := by
  rw [head,A,Nat.floor_natCast,Finset.mul_sum,psi_nat,← Finset.sum_add_distrib]
  have hp (d : ℕ) :
      Λ d * ((m*N/d:ℕ):ℝ) ≤ ((m*N:ℕ):ℝ) * (Λ d / d) ∧
      ((m*N:ℕ):ℝ) * (Λ d / d) ≤ Λ d * ((m*N/d:ℕ):ℝ) + Λ d := by
    have hl := Nat.floor_le (by positivity : 0 ≤ ((m*N:ℕ):ℝ)/d)
    have hu := (Nat.lt_floor_add_one (((m*N:ℕ):ℝ)/d)).le
    rw [Nat.floor_div_natCast,Nat.floor_natCast] at hl hu
    have hn : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    rw [show ((m*N:ℕ):ℝ) * (Λ d / d) = Λ d * (((m*N:ℕ):ℝ)/d) by ring]
    exact ⟨mul_le_mul_of_nonneg_left hl hn,
      (mul_le_mul_of_nonneg_left hu hn).trans_eq (by ring)⟩
  exact ⟨sum_le_sum fun d _ => (hp d).1,sum_le_sum fun d _ => (hp d).2⟩

end Goldbach.Carry.Cyc.Mertens
end
end FileRieszHyperbola

section FileRieszMertens
/-!
SPDX-License-Identifier: Apache-2.0

# 对数权素数幂和的常数项

固定分割整数 m 后，只需在有限多个比例上用定性的素数定理。
最后令 m 增大。结果是所有实截断的极限，不需要再平均截断参数。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Mertens
open Filter Finset Real
open scoped Classical Topology ArithmeticFunction.vonMangoldt

def lower (m N : ℕ) := head m N / ((m*N:ℕ):ℝ) - log N

theorem sandwich (m N : ℕ) (hm : 0 < m) (hn : 0 < N) :
    lower m N ≤ A N - log N ∧
    A N - log N ≤ lower m N + (Chebyshev.psi N / N) / m := by
  have hp : 0 < ((m*N:ℕ):ℝ) := by positivity
  obtain ⟨hu,hv⟩ := round m N
  have hl := (div_le_iff₀ hp).mpr (hu.trans_eq (mul_comm _ _))
  have hr := (le_div_iff₀ hp).mpr ((mul_comm _ _).trans_le hv)
  rw [add_div,show Chebyshev.psi N / ((m*N:ℕ):ℝ) = Chebyshev.psi N / N / m by
    rw [Nat.cast_mul,div_mul_eq_div_div_swap]] at hr
  unfold lower
  constructor <;> linarith only [hl,hr]

theorem lower_eq (m N : ℕ) (hm : 0 < m) (hn : 0 < N) :
    lower m N =
      (log (Nat.factorial (m*N)) / ((m*N:ℕ):ℝ) - log ((m*N:ℕ):ℝ)) + log m -
      strip m (m*N) / ((m*N:ℕ):ℝ) + Chebyshev.psi N / N := by
  have hh := eq_sub_of_add_eq (hyperbola m N hm)
  have h₁ : (m:ℝ) ≠ 0 := by positivity
  have h₂ : (N:ℝ) ≠ 0 := by positivity
  rw [lower,hh,sub_div,add_div,Nat.cast_mul,log_mul h₁ h₂,mul_div_mul_left _ _ h₁]
  ring

theorem factorial :
    Tendsto (fun n : ℕ => log (Nat.factorial n) / n - log n) atTop (𝓝 (-1)) := by
  have hc := tendsto_natCast_atTop_atTop (R := ℝ)
  have hs := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop hc
  have hl : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hc
  have h := (hs.add (((hc.const_div_atTop (log 2)).add hl).const_mul (1/2:ℝ))).sub_const 1
  simp only [zero_add,mul_zero,add_zero,zero_sub] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (n:ℝ) ≠ 0 := by positivity
  change log (Stirling.stirlingSeq n) / n + 1/2 * (log 2 / n + log n / n) - 1 = _
  rw [Stirling.log_stirlingSeq_formula,log_mul (by norm_num) hp,log_div hp (exp_pos _).ne',
    log_exp]
  field_simp
  ring

theorem row_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun B : ℕ => Chebyshev.psi ((B:ℝ)/k) / B) atTop (𝓝 ((k:ℝ)⁻¹)) := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have h := (Chebyshev.tendsto_psi_div_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const hp)).mul_const (k:ℝ)⁻¹
  rw [one_mul] at h
  refine h.congr' (Eventually.of_forall fun B => ?_)
  change Chebyshev.psi ((B:ℝ)/k) / ((B:ℝ)/k) * (k:ℝ)⁻¹ = _
  rw [div_div_eq_mul_div,div_mul_eq_mul_div,mul_inv_cancel_right₀ hp.ne']

theorem strip_limit (m : ℕ) :
    Tendsto (fun B : ℕ => strip m B / B) atTop (𝓝 (harmonic m:ℝ)) := by
  have h := tendsto_finsetSum (Icc 1 m) fun k hk => row_limit k (mem_Icc.mp hk).1
  rw [harmonic_eq_sum_Icc]
  simpa only [strip,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,Finset.sum_div] using h

theorem psi_limit :
    Tendsto (fun N : ℕ => Chebyshev.psi N / N) atTop (𝓝 1) :=
  Chebyshev.tendsto_psi_div_atTop.comp tendsto_natCast_atTop_atTop

theorem lower_limit (m : ℕ) (hm : 0 < m) :
    Tendsto (lower m) atTop (𝓝 (log m - harmonic m)) := by
  have htop : Tendsto (fun N : ℕ => m*N) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_mul_of_pos_left N hm) tendsto_id
  have ht := (((factorial.comp htop).add_const (log m)).sub ((strip_limit m).comp htop)).add
    psi_limit
  rw [show -1 + log m - harmonic m + 1 = log m - harmonic m by ring] at ht
  exact ht.congr' ((eventually_gt_atTop (0:ℕ)).mono fun N hn => (lower_eq m N hm hn).symm)

theorem natural :
    Tendsto (fun N : ℕ => A N - log N) atTop (𝓝 (-eulerMascheroniConstant)) := by
  have h₁ : Tendsto (fun m : ℕ => log m - harmonic m) atTop (𝓝 (-eulerMascheroniConstant)) := by
    simpa only [neg_sub] using tendsto_harmonic_sub_log.neg
  have h₂ := h₁.add ((tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop 1)
  rw [add_zero] at h₂
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    obtain ⟨m,hm,hb'⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (h₁.eventually (lt_mem_nhds hb))).exists
    filter_upwards [eventually_gt_atTop (0:ℕ),(lower_limit m hm).eventually (lt_mem_nhds hb')]
      with N hn h
    exact lt_of_lt_of_le h (sandwich m N hm hn).1
  · intro b hb
    obtain ⟨m,hm,hb'⟩ := ((eventually_gt_atTop (0:ℕ)).and
      (h₂.eventually (gt_mem_nhds hb))).exists
    have hu := (lower_limit m hm).add (psi_limit.div_const (m:ℝ))
    filter_upwards [eventually_gt_atTop (0:ℕ),hu.eventually (gt_mem_nhds hb')] with N hn h
    exact lt_of_le_of_lt (sandwich m N hm hn).2 h

/-- 对任意趋于无穷的实截断，常数项为欧拉常数的负值。 -/
theorem real_limit :
    Tendsto (fun R : ℝ => A R - log R) atTop (𝓝 (-eulerMascheroniConstant)) := by
  have h := (natural.comp (tendsto_nat_floor_atTop (α := ℝ))).add
    ((tendsto_nat_floor_div_atTop (R := ℝ)).log one_ne_zero)
  rw [log_one,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have h₁ : (0:ℝ) < x := zero_lt_one.trans_le hx
  have h₂ : (0:ℝ) < ⌊x⌋₊ := Nat.cast_pos.mpr (Nat.floor_pos.mpr hx)
  change A ⌊x⌋₊ - log ⌊x⌋₊ + log ((⌊x⌋₊:ℝ)/x) = _
  rw [log_div h₂.ne' h₁.ne']
  have h₃ : A (⌊x⌋₊:ℝ) = A x := by rw [A,A,Nat.floor_natCast]
  rw [h₃]
  ring

def error (R : ℝ) := A R - log R + eulerMascheroniConstant

theorem vanish : Tendsto error atTop (𝓝 0) := by
  have h := real_limit.add_const eulerMascheroniConstant
  rw [neg_add_cancel] at h
  exact h

theorem bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, 1 ≤ x → |error x| ≤ B := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (vanish.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  let T := max 1 N
  refine ⟨1 + |A T| + |log T| + |eulerMascheroniConstant|,by positivity,?_⟩
  intro x hx
  by_cases h : N ≤ x
  · have he := hN x h
    rw [Real.dist_eq,sub_zero] at he
    linarith [abs_nonneg (A T),abs_nonneg (log T),abs_nonneg eulerMascheroniConstant]
  have hxt : x ≤ T := (not_le.mp h).le.trans (le_max_right _ _)
  have h₀ : 0 ≤ A x :=
    Finset.sum_nonneg fun n _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have h₁ : A x ≤ A T :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl (Nat.floor_mono hxt))
      (fun _ _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
  have h₂ := log_le_log (zero_lt_one.trans_le hx) hxt
  unfold error
  rw [abs_le]
  constructor <;> linarith only [h₀,h₁,h₂,log_nonneg hx,le_abs_self (A T),le_abs_self (log T),
    neg_le_abs eulerMascheroniConstant,le_abs_self eulerMascheroniConstant]

end Goldbach.Carry.Cyc.Mertens
end
end FileRieszMertens

section FileRieszConstant
/-!
SPDX-License-Identifier: Apache-2.0

# 常数残项按倒数密度积分

对每个截断直接估计。测试允许为进位函数本身，不需要其支撑紧。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Mertens
open MeasureTheory Filter Finset Real
open scoped Topology Classical ArithmeticFunction.vonMangoldt

def leftover (X u : ℝ) := if u < X then -error (X/u) / 2 else 0

theorem meas : Measurable error := by
  have h : Measurable A :=
    (measurable_of_countable (fun m : ℕ => ∑ n ∈ Icc 1 m, Λ n / n)).comp
      (Nat.measurable_floor (R := ℝ))
  exact (h.sub Real.measurable_log).add_const _

theorem meas_leftover (X : ℝ) : Measurable (leftover X) := by
  unfold leftover
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const)
    ((meas.comp (measurable_const.div measurable_id)).neg.div_const 2) measurable_const

theorem pointwise {u : ℝ} (hu : 0 < u) :
    Tendsto (fun X => leftover X u) atTop (𝓝 0) := by
  have h := ((vanish.comp (tendsto_id.atTop_div_const hu)).neg).div_const (2:ℝ)
  rw [neg_zero,zero_div] at h
  refine h.congr' ((eventually_gt_atTop u).mono fun X hx => ?_)
  exact (ite_eq_left hx).symm

theorem majorant {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Integrable ((Set.Ioi c).indicator (fun u : ℝ => B / u^2)) := by
  rw [integrable_indicator_iff measurableSet_Ioi]
  have h := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hc).const_mul B
  refine Integrable.congr h ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := hc.trans hx
  change B * x ^ (-(2:ℝ)) = B / x^2
  rw [Real.rpow_neg hp.le,Real.rpow_two,div_eq_mul_inv]

/-- 测试在零点附近为零，在正半轴有界即可。 -/
theorem against (w : ℝ → ℝ) (hw : Measurable w)
    {B c : ℝ} (hB : 0 ≤ B) (hc : 0 < c)
    (h₀ : ∀ u, 0 < u → u ≤ c → w u = 0)
    (h₁ : ∀ u, 0 < u → |w u| ≤ B) :
    Tendsto (fun X => ∫ u in Set.Ioi (0:ℝ), w u * leftover X u / u^2) atTop (𝓝 0) := by
  obtain ⟨C,hC,hh⟩ := bounded
  let g := (Set.Ioi c).indicator (fun u : ℝ => B*C / u^2)
  let f := fun X u => w u * leftover X u / u^2
  have hm (X : ℝ) : Measurable (f X) :=
    (hw.mul (meas_leftover X)).div (measurable_id.pow_const 2)
  have hd (X u : ℝ) (hu : 0 < u) : ‖f X u‖ ≤ g u := by
    have he : |leftover X u| ≤ C := by
      unfold leftover
      split
      · rename_i hx
        have h := hh (X/u) ((one_le_div hu).mpr hx.le)
        rw [abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith
      · rwa [abs_zero]
    unfold f g
    by_cases ht : c < u
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioi c from ht),Real.norm_eq_abs,
        abs_div,abs_of_nonneg (sq_nonneg u),abs_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul (h₁ u hu) he (abs_nonneg _) hB) (sq_nonneg u)
    · simp [h₀ u hu (le_of_not_gt ht),Set.indicator,ht]
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0:ℝ))) (l := (atTop:Filter ℝ)) (F := f)
    (f := fun _ => (0:ℝ)) g
    (Eventually.of_forall fun X => (hm X).aestronglyMeasurable)
    (Eventually.of_forall fun X => (ae_restrict_mem measurableSet_Ioi).mono fun u hu => hd X u hu)
    (majorant hc (B*C)).integrableOn
    ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
      have h := ((pointwise hu).const_mul (w u)).div_const (u^2)
      rw [mul_zero,zero_div] at h
      exact h)
  rw [integral_zero] at h
  exact h

theorem meas_digit {M : ℕ} [Fact M.Prime] (j : (ZMod M)ˣ) (α β : ℝ) :
    Measurable (D j α β) := by
  have hh (a b : ℝ) : Measurable (fun u : ℝ => N a (b*u)) := by
    have h : Measurable (fun u : ℝ => b*u+1-a) := by fun_prop
    exact (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp h.nat_floor
  exact ((hh (r j) α).sub (hh (r j) β)).sub (hh 1 (α-β))

theorem digit {M : ℕ} [Fact M.Prime] (j : (ZMod M)ˣ) {α β : ℝ}
    (hb : 0 ≤ β) (h : β < α) :
    Tendsto (fun X => ∫ u in Set.Ioi (0:ℝ), D j α β u * leftover X u / u^2)
      atTop (𝓝 0) := by
  have ha := hb.trans_lt h
  have hp := div_pos (r_pos j) ha
  refine against _ (meas_digit j α β) zero_le_one (half_pos hp) ?_ ?_
  · intro u hu hle
    apply D_small j hb h.le hu.le
    rw [mul_comm]
    exact (lt_div_iff₀ ha).mp (hle.trans_lt (half_lt_self hp))
  · intro u hu
    rcases D_values j hb h.le hu.le with hz|hz <;> simp [hz]

end Goldbach.Carry.Cyc.Mertens
end
end FileRieszConstant

section FileRieszCot
/-!
SPDX-License-Identifier: Apache-2.0

# 余切权的有限频率矩

先把相邻两项相减。乘上余切后只剩两个正弦，偶指标的正弦积分为零。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Kummer
open Real MeasureTheory Set

def mesh (n : ℕ) (x : ℝ) : ℝ := (1 - cos (2 * n * x)) * (cos x / sin x)

def wave (n : ℕ) (x : ℝ) : ℝ := sin (2 * n * x)

theorem sin_inside {x : ℝ} (hx : 0 < x) (he : x ≤ π / 2) : 0 < sin x :=
  sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])

theorem jump (y x : ℝ) (h : sin x ≠ 0) :
    (cos y - cos (y + 2 * x)) * (cos x / sin x) = sin y + sin (y + 2 * x) := by
  have aux (z : ℝ) :
      (cos (z - x) - cos (z + x)) * (cos x / sin x) = sin (z - x) + sin (z + x) := by
    rw [cos_sub, cos_add, sin_sub, sin_add]
    field_simp
    <;> ring
  simpa only [add_sub_cancel_right, show y + x + x = y + 2 * x by ring] using aux (y + x)

@[simp] theorem mesh_zero (x : ℝ) : mesh 0 x = 0 := by simp [mesh]

theorem mesh_step (n : ℕ) {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) :
    mesh (n + 1) x = mesh n x + wave n x + wave (n + 1) x := by
  rcases hx.1.eq_or_lt with e | h
  · subst x
    simp [mesh, wave]
  · unfold mesh wave
    rw [Nat.cast_add, Nat.cast_one, show 2 * ((n : ℝ) + 1) * x = 2 * n * x + 2 * x by ring]
    linear_combination jump (2 * n * x) x (sin_inside h hx.2).ne'

theorem wave_cont (n : ℕ) : Continuous (wave n) :=
  continuous_sin.comp (continuous_const.mul continuous_id')

theorem mesh_cont (n : ℕ) : ContinuousOn (mesh n) (Icc 0 (π / 2)) := by
  induction n with
  | zero => simpa only [show mesh 0 = fun _ => 0 from funext mesh_zero] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 (π / 2)))
  | succ n ih =>
    exact ((ih.add (wave_cont n).continuousOn).add (wave_cont (n+1)).continuousOn).congr
      (fun _ hx => mesh_step n hx)

theorem mesh_int (n : ℕ) : IntervalIntegrable (mesh n) volume 0 (π / 2) :=
  (mesh_cont n).intervalIntegrable_of_Icc pi_div_two_pos.le

theorem integral_wave (n : ℕ) :
    (∫ x in (0 : ℝ)..π / 2, wave n x) = (1 - (-1 : ℝ) ^ n) / (2 * n) := by
  by_cases h : n = 0
  · simp [h, wave]
  · unfold wave
    rw [intervalIntegral.integral_comp_mul_left sin (by positivity : (2 : ℝ) * n ≠ 0),
      mul_zero, show (2 : ℝ) * n * (π / 2) = n * π by ring, integral_sin, cos_zero,
      cos_nat_mul_pi, smul_eq_mul, div_eq_inv_mul]

theorem wave_even (n : ℕ) : (∫ x in (0 : ℝ)..π / 2, wave (2 * n) x) = 0 := by
  rw [integral_wave, pow_mul]
  norm_num

theorem wave_odd (n : ℕ) :
    (∫ x in (0 : ℝ)..π / 2, wave (2 * n + 1) x) = 1 / (2 * (n : ℝ) + 1) := by
  rw [integral_wave, pow_succ, pow_mul]
  norm_num
  <;> field_simp
  <;> ring

theorem integral_step (n : ℕ) :
    (∫ x in (0 : ℝ)..π / 2, mesh (n+1) x) =
    (∫ x in (0 : ℝ)..π / 2, mesh n x) +
      (∫ x in (0 : ℝ)..π / 2, wave n x) + (∫ x in (0 : ℝ)..π / 2, wave (n+1) x) := by
  have h := (wave_cont n).intervalIntegrable 0 (π / 2) (μ := volume)
  have h' := (wave_cont (n+1)).intervalIntegrable 0 (π / 2) (μ := volume)
  rw [← intervalIntegral.integral_add (mesh_int n) h,
    ← intervalIntegral.integral_add ((mesh_int n).add h) h']
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le pi_div_two_pos.le]
  exact fun _ hx => mesh_step n hx

theorem integral_mesh (n : ℕ) :
    (∫ x in (0 : ℝ)..π / 2, mesh (2 * n) x) =
    2 * (harmonic (2 * n) : ℝ) - harmonic n := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    have h : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [h, integral_step, integral_step, ih, wave_even, wave_odd, ← h, wave_even,
        h, harmonic_succ, harmonic_succ (2 * n), harmonic_succ n]
    push_cast
    field_simp
    <;> ring

end Goldbach.Carry.Cyc.Kummer
end
end FileRieszCot

section FileRieszGap
/-!
SPDX-License-Identifier: Apache-2.0

# 余切与倒数的连续差项

在原点由正弦夹住差值，在开区间用负对数求原函数。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Kummer
open Real MeasureTheory Set Filter
open scoped Topology

def gap (x : ℝ) : ℝ := x⁻¹ - cos x / sin x

@[simp] theorem gap_zero : gap 0 = 0 := by simp [gap]

theorem pos_sinc {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) : 0 < sinc x :=
  sinc_pos (by rw [abs_of_nonneg hx.1]; linarith [hx.2, pi_pos])

theorem gap_bounds {x : ℝ} (hx : x ∈ Icc 0 (π / 2)) :
    0 ≤ gap x ∧ gap x ≤ sin x := by
  rcases hx.1.eq_or_lt with e | h
  · subst x
    simp
  have hs := sin_inside h hx.2
  have hc : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hx.2⟩
  have hg : gap x = (sinc x - cos x) / sin x := by
    rw [gap, sinc_of_ne_zero h.ne', sub_div, div_right_comm, div_self hs.ne', one_div]
  have lower : cos x ≤ sinc x := by
    rcases hx.2.eq_or_lt with e | he
    · subst x
      rw [cos_pi_div_two]
      exact (pos_sinc hx).le
    · exact cos_le_sinc (by rwa [abs_of_pos h])
  rw [hg]
  refine ⟨div_nonneg (sub_nonneg.mpr lower) hs.le, (div_le_iff₀ hs).mpr ?_⟩
  nlinarith [sinc_le_one x, sin_sq_add_cos_sq x, mul_nonneg hc (sub_nonneg.mpr (cos_le_one x))]

theorem gap_cont : ContinuousOn gap (Icc 0 (π / 2)) := by
  intro x hx
  rcases hx.1.eq_or_lt with e | h
  · subst x
    rw [ContinuousWithinAt, gap_zero]
    have hs := continuous_sin.continuousWithinAt
      (x := (0 : ℝ)) (s := Icc 0 (π / 2))
    rw [ContinuousWithinAt, sin_zero] at hs
    have he : ∀ᶠ t in 𝓝[Icc 0 (π / 2)] (0 : ℝ), t ∈ Icc 0 (π / 2) := self_mem_nhdsWithin
    exact squeeze_zero' (he.mono fun _ ht => (gap_bounds ht).1)
      (he.mono fun _ ht => (gap_bounds ht).2) hs
  · exact ((continuousAt_id.inv₀ h.ne').sub
      (continuous_cos.continuousAt.div continuous_sin.continuousAt
        (sin_inside h hx.2).ne')).continuousWithinAt

theorem gap_int : IntervalIntegrable gap volume 0 (π / 2) :=
  gap_cont.intervalIntegrable_of_Icc pi_div_two_pos.le

theorem gap_primitive {x : ℝ} (hx : x ∈ Ioo 0 (π / 2)) :
    HasDerivAt (fun t => -log (sinc t)) (gap x) x := by
  have hs := sin_inside hx.1 hx.2.le
  apply ((Real.hasDerivAt_log hx.1.ne').sub ((Real.hasDerivAt_sin x).log hs.ne')).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hx.1,
    continuous_sin.continuousAt.eventually (Ioi_mem_nhds hs)] with t ht hst
  change 0 < sin t at hst
  simp only [Pi.sub_apply, sinc_of_ne_zero ht.ne', log_div hst.ne' ht.ne']
  ring

theorem integral_gap : (∫ t in (0 : ℝ)..π / 2, gap t) = log (π / 2) := by
  have h := continuous_sinc.continuousOn.log
    (s := Icc 0 (π / 2)) (fun _ hx => (pos_sinc hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pi_div_two_pos.le h.neg
    (fun _ hx => gap_primitive hx) gap_int]
  change -log (sinc (π/2)) - -log (sinc 0) = _
  rw [sinc_of_ne_zero pi_div_two_pos.ne', sin_pi_div_two, one_div, log_inv, sinc_zero, log_one]
  ring

def rotor (n : ℕ) (t : ℝ) := gap t * cos (4 * n * t)

theorem rotor_cont (n : ℕ) : ContinuousOn (rotor n) (Icc 0 (π / 2)) :=
  gap_cont.mul (continuous_cos.comp (continuous_const.mul continuous_id')).continuousOn

theorem rotor_int (n : ℕ) : IntervalIntegrable (rotor n) volume 0 (π / 2) :=
  (rotor_cont n).intervalIntegrable_of_Icc pi_div_two_pos.le

def diff (n : ℕ) (t : ℝ) := (1 - cos (4 * n * t)) / t

theorem closed (n : ℕ) (t : ℝ) :
    diff n t = mesh (2 * n) t + gap t - rotor n t := by
  unfold diff mesh rotor gap
  push_cast
  rw [show 2 * (2 * (n : ℝ)) * t = 4 * n * t by ring]
  simp only [div_eq_mul_inv]
  ring

theorem diff_cont (n : ℕ) : ContinuousOn (diff n) (Icc 0 (π / 2)) :=
  (((mesh_cont (2*n)).add gap_cont).sub (rotor_cont n)).congr fun t _ => closed n t

theorem integral_diff (n : ℕ) :
    (∫ t in (0 : ℝ)..π / 2, diff n t) =
    2 * (harmonic (2 * n) : ℝ) - harmonic n + log (π / 2) -
    (∫ t in (0 : ℝ)..π / 2, rotor n t) := by
  simp only [closed]
  rw [intervalIntegral.integral_sub ((mesh_int (2 * n)).add gap_int) (rotor_int n),
    intervalIntegral.integral_add (mesh_int (2 * n)) gap_int, integral_mesh, integral_gap]

end Goldbach.Carry.Cyc.Kummer
end
end FileRieszGap

section FileRieszResonance
/-!
SPDX-License-Identifier: Apache-2.0

# 整周余弦差的有限积分及常数

频率只沿正整数倍趋于无穷。连续差项的振荡部分由实线上的
Riemann–Lebesgue 引理消去，其余部分由调和数的常数项给出。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Kummer
open Real MeasureTheory Set Filter
open scoped Topology FourierTransform

def lift (f : ℝ → ℝ) (t : ℝ) : ℂ := (f t : ℂ)

def spin (f : ℝ → ℝ) (w t : ℝ) : ℂ := 𝐞 (-(t * w)) • lift f t

theorem spin_cont {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Icc a b)) (w : ℝ) :
    ContinuousOn (spin f w) (Icc a b) := by
  have h : Continuous (fun t : ℝ => 𝐞 (-(t * w))) :=
    Real.continuous_fourierChar.comp (continuous_id'.mul continuous_const).neg
  exact h.continuousOn.smul (Complex.continuous_ofReal.comp_continuousOn hf)

theorem spin_re (f : ℝ → ℝ) (w t : ℝ) :
    Complex.reCLM (spin f w t) = f t * cos (2 * π * w * t) := by
  rw [Complex.reCLM_apply, spin, Circle.smul_def, Real.fourierChar_apply, lift, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, mul_neg, cos_neg]
  rw [show 2 * π * (t * w) = 2 * π * w * t by ring, mul_comm]

theorem lift_spin (f : ℝ → ℝ) (w a b : ℝ) :
    (∫ t : ℝ, 𝐞 (-(t * w)) • (Ioc a b).indicator (lift f) t) =
      ∫ t in Ioc a b, spin f w t := by
  rw [← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Ioc a b
  · simp [ht, spin]
  · simp [ht]

theorem cosine_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    Tendsto (fun w : ℝ => ∫ t in a..b, f t * cos (2 * π * w * t)) atTop (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact ((Ioc a b).indicator (lift f))
  have h' := (Complex.reCLM.continuous.tendsto _).comp (h.mono_left atTop_le_cocompact)
  rw [map_zero] at h'
  refine h'.congr (fun w => ?_)
  rw [Function.comp_apply, lift_spin, intervalIntegral.integral_of_le hab,
    ← Complex.reCLM.integral_comp_comm ((spin_cont hf w).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self)]
  exact integral_congr_ae (Eventually.of_forall (spin_re f w))

theorem rotor_zero :
    Tendsto (fun n : ℕ => ∫ t in (0 : ℝ)..π / 2, rotor n t) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (2 : ℝ) * n / π) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_div_const pi_pos
  refine ((cosine_zero pi_div_two_pos.le gap_cont).comp h).congr (fun n => ?_)
  simp only [Function.comp_apply, rotor,
    show 2 * π * (2 * (n : ℝ) / π) = 4 * n by field_simp; ring]

theorem limit_diff :
    Tendsto (fun m : ℕ => (∫ t in (0 : ℝ)..π / 2, diff m t) - log m)
      atTop (𝓝 (eulerMascheroniConstant + log (2 * π))) := by
  have h2 : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m (by decide : 0 < 2)) tendsto_id
  have h := ((((tendsto_harmonic_sub_log.comp h2).const_mul 2).sub tendsto_harmonic_sub_log).add_const
    (2 * log 2 + log (π / 2))).sub rotor_zero
  have he : 2 * eulerMascheroniConstant - eulerMascheroniConstant +
      (2 * log 2 + log (π / 2)) - 0 = eulerMascheroniConstant + log (2 * π) := by
    rw [log_div pi_ne_zero (by norm_num), log_mul (by norm_num) pi_ne_zero]
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  simp only [Function.comp_apply, integral_diff, Nat.cast_mul, Nat.cast_ofNat,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]
  ring

theorem limit_product (k : ℕ) (hk : 0 < k) :
    Tendsto (fun n : ℕ => (∫ t in (0 : ℝ)..π / 2, diff (k * n) t) - log n)
      atTop (𝓝 (eulerMascheroniConstant + log (2 * π * k))) := by
  have h : Tendsto (fun n : ℕ => k * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
  rw [log_mul (by positivity) (by positivity), ← add_assoc]
  refine ((limit_diff.comp h).add_const (log k)).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Function.comp_apply, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  ring

/-!
SPDX-License-Identifier: Apache-2.0

# 对数与正弦的整周配对

分部积分的边界项在零点有连续延拓。只在开区间求导，
因而不需要给对数函数单独引入正的下截断。
-/

def cusp (w t : ℝ) := (1 - cos (w * t)) / t

theorem cusp_eq (w t : ℝ) : cusp w t = w * sin (w*t/2) * sinc (w*t/2) := by
  by_cases hz : w * t / 2 = 0
  · rw [hz, sin_zero, mul_zero, zero_mul, cusp, show w * t = 0 by linarith, cos_zero,
      sub_self, zero_div]
  have ht : t ≠ 0 := by intro h; simp [h] at hz
  have hw : w ≠ 0 := by intro h; simp [h] at hz
  have he : cos (w * t) = 1 - 2 * sin (w * t / 2) ^ 2 := by
    have hc := cos_two_mul' (w * t / 2)
    rw [show 2 * (w*t/2) = w*t by ring] at hc
    linarith [sin_sq_add_cos_sq (w * t / 2)]
  rw [cusp, he, sinc_of_ne_zero hz]
  field_simp
  ring

theorem cusp_cont (w : ℝ) : Continuous (cusp w) := by
  have hc : Continuous (fun t : ℝ => w*t/2) :=
    (continuous_const.mul continuous_id').div_const 2
  rw [show cusp w = fun t => w * sin (w*t/2) * sinc (w*t/2) from funext (cusp_eq w)]
  exact (continuous_const.mul (continuous_sin.comp hc)).mul (continuous_sinc.comp hc)

def boundary (w t : ℝ) := log t * (1 - cos (w*t))

theorem boundary_cont (w : ℝ) : Continuous (boundary w) := by
  have he : boundary w = fun t => (t * log t) * cusp w t := by
    funext t
    by_cases ht : t = 0
    · simp [ht, boundary]
    · rw [boundary, cusp]
      field_simp
  rw [he]
  exact continuous_mul_log.mul (cusp_cont w)

theorem boundary_deriv (w t : ℝ) (ht : 0 < t) :
    HasDerivAt (boundary w) (cusp w t + w * (log t * sin (w*t))) t := by
  have h := (Real.hasDerivAt_log ht.ne').mul
    ((((hasDerivAt_id' t).const_mul w).cos).const_sub 1)
  have he : cusp w t + w * (log t * sin (w*t)) =
      t⁻¹ * (1 - cos (w*t)) + log t * -(-sin (w*t) * (w * 1)) := by
    rw [cusp, div_eq_mul_inv]
    ring
  rw [he]
  exact h

theorem log_sin_int (w a b : ℝ) :
    IntervalIntegrable (fun t => log t * sin (w*t)) volume a b :=
  intervalIntegral.intervalIntegrable_log'.mul_continuousOn
    (continuous_sin.comp (continuous_const.mul continuous_id')).continuousOn

theorem parts (w N : ℝ) (hN : 0 ≤ N) (hw : cos (w * N) = 1) :
    (∫ t in (0 : ℝ)..N, cusp w t) + w * (∫ t in (0 : ℝ)..N, log t * sin (w*t)) = 0 := by
  have h := (cusp_cont w).intervalIntegrable 0 N (μ := volume)
  have h' := (log_sin_int w 0 N).const_mul w
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h h',
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hN (boundary_cont w).continuousOn
      (fun x hx => boundary_deriv w x hx.1) (h.add h')]
  simp [boundary, hw]

def freq (k : ℕ) : ℝ := 2 * π * k

theorem at_freq (k n : ℕ) : freq k * n = (↑(k*n) : ℝ) * (2*π) := by
  rw [freq, Nat.cast_mul]
  ring

theorem freq_pos {k : ℕ} (hk : 0 < k) : 0 < freq k := by
  unfold freq
  positivity

theorem scale (k n : ℕ) (hn : 0 < n) :
    (∫ t in (0 : ℝ)..(n : ℝ), cusp (freq k) t) =
      ∫ t in (0 : ℝ)..π / 2, diff (k*n) t := by
  let c : ℝ := 2 * n / π
  have hc : 0 < c := by unfold c; positivity
  have e : c * (π / 2) = n := by unfold c; field_simp
  have h := intervalIntegral.smul_integral_comp_mul_left (cusp (freq k))
    (a := 0) (b := π / 2) c
  rw [mul_zero, e, smul_eq_mul, ← intervalIntegral.integral_const_mul] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro t _
  have hw : freq k * (c * t) = 4 * (↑(k*n) : ℝ) * t := by
    unfold freq c
    rw [Nat.cast_mul]
    field_simp
    ring
  change c * cusp (freq k) (c * t) = diff (k*n) t
  rw [cusp, diff, hw]
  by_cases ht : t = 0
  · simp [ht]
  field_simp

theorem log_pair (k n : ℕ) (hn : 0 < n) :
    -freq k * (∫ t in (0 : ℝ)..(n : ℝ), log t * sin (freq k * t)) =
      ∫ t in (0 : ℝ)..π / 2, diff (k*n) t := by
  have h := parts (freq k) n (by positivity)
    (by rw [at_freq, cos_nat_mul_two_pi])
  rw [scale k n hn] at h
  linarith

/-!
SPDX-License-Identifier: Apache-2.0

# 有限对数乘积的正弦系数

在单位区间的右端反射，把两列对数变成一列。
再逐项平移成连续区间上的一次积分。
-/

open Real MeasureTheory Set Filter Finset
open Goldbach.Cubic.Period.Arch.Density
open scoped Topology

def saw (t : ℝ) := 1/2 - t

def sheet (N : ℕ) (t : ℝ) :=
  (logs N (1-t) - logs N t) / 2 - saw t * log N

def sine (k : ℕ) (t : ℝ) := sin (freq k * t)

def sc (k : ℕ) (f : ℝ → ℝ) := ∫ t in (0 : ℝ)..1, f t * sine k t

theorem sine_cont (k : ℕ) : Continuous (sine k) :=
  continuous_sin.comp (continuous_const.mul continuous_id')

theorem turn_sine (k : ℕ) (t : ℝ) : sine k (1-t) = -sine k t := by
  unfold sine
  rw [mul_sub, mul_one, show freq k = k * (2*π) by unfold freq; ring,
    sin_nat_mul_two_pi_sub]

theorem move_sine (k j : ℕ) (t : ℝ) : sine k (j+t) = sine k t := by
  rw [sine, mul_add, at_freq k j, add_comm, sin_add_nat_mul_two_pi, sine]

theorem saw_cont : Continuous saw := continuous_const.sub continuous_id'

theorem saw_sc (k : ℕ) (hk : 0 < k) : freq k * sc k saw = 1 := by
  have ha : ∀ x : ℝ, HasDerivAt saw (-1) x := fun x => (hasDerivAt_id' x).const_sub ((1:ℝ)/2)
  have hb (x : ℝ) :
      HasDerivAt (fun t => cos (freq k * t)) (-freq k * sine k x) x := by
    rw [show -freq k * sine k x = -sin (freq k * x) * (freq k * 1) by unfold sine; ring]
    exact ((hasDerivAt_id' x).const_mul (freq k)).cos
  have hv : IntervalIntegrable (fun t => -freq k * sine k t) volume 0 1 :=
    ((sine_cont k).intervalIntegrable _ _).const_mul _
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => ha x)
    (fun x _ => hb x) intervalIntegrable_const hv
  have hk' : freq k = k * (2*π) := by unfold freq; ring
  have hz : sin (freq k) = 0 := by
    rw [hk']
    simpa using sin_add_nat_mul_two_pi 0 k
  have hc : cos (freq k) = 1 := by rw [hk', cos_nat_mul_two_pi]
  have he : (∫ t : ℝ in 0..1, cos (freq k * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left cos (freq_pos hk).ne', mul_zero, mul_one,
      integral_cos, hz, sin_zero, sub_self, smul_zero]
  simp only [show ∀ t, saw t * (-freq k * sine k t) = -freq k * (saw t * sine k t) by
    intro t; ring] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    he, mul_one, mul_zero, hc, cos_zero] at h
  change -freq k * sc k saw = _ at h
  rw [show saw 1 = -1/2 by unfold saw; ring, show saw 0 = 1/2 by simp [saw]] at h
  linarith

theorem shift_log_int (j : ℕ) :
    IntervalIntegrable (fun t : ℝ => log (j+t)) volume 0 1 := by
  simpa only [sub_self, add_sub_cancel_left] using
    (intervalIntegral.intervalIntegrable_log' (a := j) (b := (j:ℝ)+1)).comp_add_left (j:ℝ)

theorem logs_int (N : ℕ) : IntervalIntegrable (logs N) volume 0 1 := by
  rw [show logs N = ∑ j ∈ range N, fun t : ℝ => log (j+t) by
    funext t; simp only [logs, Finset.sum_apply]]
  exact IntervalIntegrable.sum _ fun j _ => shift_log_int j

theorem reverse_int {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1) :
    IntervalIntegrable (fun t => f (1-t)) volume 0 1 := by
  simpa using hf.symm.comp_sub_left 1

theorem sheet_int (N : ℕ) : IntervalIntegrable (sheet N) volume 0 1 :=
  (((reverse_int (logs_int N)).sub (logs_int N)).div_const _).sub
    ((saw_cont.intervalIntegrable _ _).mul_const _)

theorem sc_sub (k : ℕ) {f g : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hg : IntervalIntegrable g volume 0 1) :
    sc k (fun t => f t - g t) = sc k f - sc k g := by
  simp only [sc, sub_mul]
  exact intervalIntegral.integral_sub (hf.mul_continuousOn (sine_cont k).continuousOn)
    (hg.mul_continuousOn (sine_cont k).continuousOn)

theorem sc_scale (k : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    sc k (fun t => f t * a) = sc k f * a := by
  simp only [sc, show ∀ t, f t * a * sine k t = f t * sine k t * a by
    intro t; ring]
  exact intervalIntegral.integral_mul_const _ _

theorem sc_reverse (k : ℕ) (f : ℝ → ℝ) :
    sc k (fun t => f (1-t)) = -sc k f := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => f t * sine k t) 1
  simp only [turn_sine, mul_neg, sub_self, sub_zero, intervalIntegral.integral_neg] at h
  exact neg_eq_iff_eq_neg.mp h

theorem sheet_sc (k N : ℕ) :
    sc k (sheet N) = -sc k (logs N) - sc k saw * log N := by
  rw [show sheet N = fun t => (logs N (1-t) - logs N t) / 2 - saw t * log N from rfl,
    sc_sub k (((reverse_int (logs_int N)).sub (logs_int N)).div_const 2)
      ((saw_cont.intervalIntegrable _ _).mul_const (log N))]
  simp only [div_eq_mul_inv]
  rw [sc_scale, sc_sub k (reverse_int (logs_int N)) (logs_int N), sc_reverse, sc_scale]
  ring

theorem unwrap (k N : ℕ) : sc k (logs N) =
    ∫ t in (0 : ℝ)..(N : ℝ), log t * sin (freq k * t) := by
  induction N with
  | zero => simp [sc, logs]
  | succ N ih =>
    have h := intervalIntegral.integral_comp_add_left
      (a := 0) (b := 1) (fun t => log t * sine k t) (N : ℝ)
    simp only [move_sine, add_zero] at h
    have he : logs (N+1) = fun t => logs N t + log (N+t) := by
      funext t
      simp only [logs, sum_range_succ]
    rw [Nat.cast_add, Nat.cast_one,
      ← intervalIntegral.integral_add_adjacent_intervals (log_sin_int (freq k) 0 N)
        (log_sin_int (freq k) N (N+1)), ← ih, he]
    change _ = sc k (logs N) + ∫ t in (N:ℝ)..N+1, log t * sine k t
    rw [← h]
    simp only [sc, add_mul]
    exact intervalIntegral.integral_add
      ((logs_int N).mul_continuousOn (sine_cont k).continuousOn)
      ((shift_log_int N).mul_continuousOn (sine_cont k).continuousOn)

theorem sheet_exact (k N : ℕ) (hk : 0 < k) (hN : 0 < N) :
    freq k * sc k (sheet N) = (∫ t in (0 : ℝ)..π / 2, diff (k*N) t) - log N := by
  rw [sheet_sc, mul_sub, ← mul_assoc (freq k), saw_sc k hk, one_mul, unwrap, mul_neg,
    ← neg_mul, log_pair k N hN]

theorem sheet_limit (k : ℕ) (hk : 0 < k) :
    Tendsto (fun N : ℕ => freq k * sc k (sheet N)) atTop
      (𝓝 (eulerMascheroniConstant + log (2 * π * k))) := by
  refine (limit_product k hk).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN using (sheet_exact k N hk hN).symm

end Goldbach.Carry.Cyc.Kummer
end
end FileRieszResonance

section FileRieszBernoulli
/-!
SPDX-License-Identifier: Apache-2.0

# 锯齿原函数的乘法卷积

原函数的傅里叶系数按频率平方衰减。先按行取有限和，
再按列认出周期二次 Bernoulli 多项式，从而避免逐点处理纯锯齿的级数。
-/

noncomputable section
namespace Goldbach.Carry.Cyc.Kummer
open Real Set Filter
open scoped Topology ArithmeticFunction.vonMangoldt

def trap (x : ℝ) := Int.fract x * (1 - Int.fract x) / 2
def piece (x : ℝ) (m : ℕ) :=
  (1 - cos (2 * π * m * x)) / (m : ℝ)^2

theorem piece_zero (x : ℝ) : piece x 0 = 0 := by simp [piece]

theorem piece_nonneg (x : ℝ) (m : ℕ) : 0 ≤ piece x m :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sq_nonneg _)

theorem piece_bound (x : ℝ) (m : ℕ) : piece x m ≤ 2 / (m : ℝ)^2 :=
  div_le_div_of_nonneg_right (by linarith [neg_one_le_cos (2 * π * m * x)]) (sq_nonneg _)

theorem piece_period (x : ℝ) (m : ℕ) : piece (Int.fract x) m = piece x m := by
  unfold piece Int.fract
  have h : 2 * π * m * (x - ⌊x⌋) = 2 * π * m * x - ↑((m:ℤ) * ⌊x⌋) * (2*π) := by
    push_cast
    ring
  rw [h, cos_sub_int_mul_two_pi]

theorem basis (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    HasSum (fun m : ℕ => 1 / (m:ℝ)^2 * cos (2 * π * m * x))
      (π^2 * (x^2 - x + 6⁻¹)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide) hx
  rw [show 2 * 1 = 2 from rfl] at h
  change HasSum _ ((-1:ℝ)^(1+1) * (2*π)^2 / 2 / (Nat.factorial 2 : ℝ) * bernoulliFun 2 x) at h
  rw [bernoulliFun_two, show Nat.factorial 2 = 2 from rfl, Nat.cast_ofNat,
    show (-1:ℝ)^(1+1) * (2*π)^2 / 2 / 2 = π^2 by ring] at h
  exact h

theorem piece_sum (x : ℝ) :
    HasSum (piece x) (2 * π^2 * trap x) := by
  have h := (basis 0 ⟨le_rfl, zero_le_one⟩).sub
    (basis (Int.fract x) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)
  have he : (fun m : ℕ => 1 / (m:ℝ)^2 * cos (2 * π * m * 0) -
      1 / (m:ℝ)^2 * cos (2 * π * m * Int.fract x)) = piece x := by
    funext m
    rw [← piece_period x m, piece, mul_zero, cos_zero]
    ring
  rw [he] at h
  rw [show 2 * π^2 * trap x = π^2 * ((0:ℝ)^2 - 0 + 6⁻¹) -
    π^2 * (Int.fract x ^ 2 - Int.fract x + 6⁻¹) by unfold trap; ring]
  exact h

theorem log_squares : Summable (fun n : ℕ => log n / (n:ℝ)^2) := by
  have h : Summable (fun n : ℕ => 2 * (n : ℝ) ^ ((1 / 2 : ℝ) - (↑(2:ℕ) : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (1/2:ℝ) - (↑(2:ℕ) : ℝ) < -1)).mul_left _
  refine h.of_nonneg_of_le (fun n => div_nonneg (log_natCast_nonneg n) (sq_nonneg _)) ?_
  intro n
  rw [rpow_sub_natCast' (by positivity : (0:ℝ) ≤ n) (by norm_num : (1/2:ℝ) - (↑(2:ℕ):ℝ) ≠ 0),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [log_le_rpow_div (by positivity : (0:ℝ) ≤ n) (by norm_num : (0:ℝ) < 1/2)]

theorem log_piece (x : ℝ) : Summable (fun m : ℕ => log m * piece x m) := by
  apply (log_squares.mul_left 2).of_nonneg_of_le
  · intro m
    exact mul_nonneg (log_natCast_nonneg _) (piece_nonneg x m)
  · intro m
    calc
      _ ≤ log m * (2 / (m:ℝ)^2) := mul_le_mul_of_nonneg_left (piece_bound x m) (log_natCast_nonneg m)
      _ = 2 * (log m / (m:ℝ)^2) := by ring

def divisor (x : ℝ) (k d : ℕ) := if d ∈ k.divisors then Λ d * piece x k else 0

theorem row (x : ℝ) (k : ℕ) : HasSum (divisor x k) (log k * piece x k) := by
  have h : HasSum (divisor x k) (∑ d ∈ k.divisors, divisor x k d) :=
    hasSum_sum_of_ne_finset_zero fun d hd => ite_eq_right hd
  rw [← ArithmeticFunction.vonMangoldt_sum, Finset.sum_mul]
  have e : (∑ d ∈ k.divisors, divisor x k d) = ∑ d ∈ k.divisors, Λ d * piece x k :=
    Finset.sum_congr rfl fun d hd => ite_eq_left hd
  rw [e] at h
  exact h

theorem double (x : ℝ) : Summable (Function.uncurry (divisor x)) := by
  have h : 0 ≤ Function.uncurry (divisor x) := by
    intro z
    change 0 ≤ divisor x z.1 z.2
    unfold divisor
    split
    · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (piece_nonneg _ _)
    · exact le_rfl
  apply (summable_prod_of_nonneg h).mpr
  refine ⟨fun k => (row x k).summable, ?_⟩
  change Summable (fun k : ℕ => ∑' d, divisor x k d)
  exact (log_piece x).congr fun k => (row x k).tsum_eq.symm

theorem mult (x : ℝ) (m d : ℕ) :
    piece x (d*m) = piece (d*x) m / (d:ℝ)^2 := by
  unfold piece
  rw [Nat.cast_mul, mul_pow, show 2 * π * (d * (m:ℝ)) * x = 2 * π * m * (d * x) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem column (x : ℝ) (d : ℕ) :
    (∑' k, divisor x k d) = 2 * π^2 * (Λ d / (d:ℝ)^2 * trap (d*x)) := by
  by_cases hd : d = 0
  · simp [hd, divisor]
  have hi : Function.Injective (fun m : ℕ => d * m) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd) h
  have hs : Function.support (fun k : ℕ => divisor x k d) ⊆ Set.range (fun m : ℕ => d*m) := by
    intro k hk
    change divisor x k d ≠ 0 at hk
    have h : d ∈ k.divisors := by
      by_contra hd
      exact hk (ite_eq_right hd)
    obtain ⟨m, hm⟩ := (Nat.mem_divisors.mp h).1
    exact ⟨m, hm.symm⟩
  rw [← hi.tsum_eq hs]
  have he : (fun m : ℕ => divisor x (d*m) d) =
      fun m => Λ d / (d:ℝ)^2 * piece (d*x) m := by
    funext m
    by_cases hm : m = 0
    · simp [hm, divisor, piece_zero]
    have hm' : d ∈ (d*m).divisors :=
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, mul_ne_zero hd hm⟩
    rw [divisor, ite_eq_left hm', mult]
    ring
  rw [he, tsum_mul_left, (piece_sum (d*x)).tsum_eq]
  ring

theorem primitive_series (x : ℝ) :
    (∑' k : ℕ, log k * piece x k) =
      2 * π^2 * ∑' d : ℕ, Λ d / (d:ℝ)^2 * trap (d*x) := by
  calc
    _ = ∑' k : ℕ, ∑' d, divisor x k d := tsum_congr fun k => (row x k).tsum_eq.symm
    _ = ∑' d : ℕ, ∑' k, divisor x k d := (double x).tsum_comm.symm
    _ = _ := by rw [← tsum_mul_left]; exact tsum_congr (column x)

/-!
SPDX-License-Identifier: Apache-2.0

# 先取周期原函数

对数奇点处不求导。原函数连续、两端为零，且关于半周期反射对称。
用分部积分把正弦矩转成衰减一阶的余弦矩。
-/

open Real MeasureTheory Filter Set
open scoped Topology Interval ComplexConjugate

def prim (f : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..x, f t

def cc (k : ℕ) (f : ℝ → ℝ) := ∫ t in (0 : ℝ)..1, f t * cos (freq k * t)

structure Moments (f : ℝ → ℝ) : Prop where
  int : IntervalIntegrable f volume 0 1
  cont : ContinuousOn f (Ioo 0 1)
  odd : ∀ t : ℝ, f (1-t) = -f t
  test : ∀ k : ℕ, 0 < k → freq k * sc k f = log k

namespace Moments
variable {f : ℝ → ℝ} (h : Moments f)
include h

theorem ends : prim f 1 = 0 := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) f 1
  simp only [h.odd, intervalIntegral.integral_neg, sub_self, sub_zero] at he
  unfold prim
  linarith

theorem below {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable f volume 0 x := by
  apply h.int.mono_set
  rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]
  exact Icc_subset_Icc le_rfl hx.2

theorem reflect {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    prim f (1-x) = prim f x := by
  have hr : IntervalIntegrable f volume x 1 := by
    apply h.int.mono_set
    rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc hx.1 le_rfl
  have he := intervalIntegral.integral_comp_sub_left (a := x) (b := 1) f 1
  simp only [h.odd, intervalIntegral.integral_neg, sub_self] at he
  have hd := intervalIntegral.integral_add_adjacent_intervals (h.below hx) hr
  have hz := h.ends
  unfold prim at hz ⊢
  linarith

theorem continuous : ContinuousOn (prim f) (Icc 0 1) := by
  have ha := intervalIntegral.continuousOn_primitive_interval' h.int left_mem_uIcc
  rwa [uIcc_of_le zero_le_one] at ha

theorem deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt (prim f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.below (Ioo_subset_Icc_self hx))
    ⟨Ioo 0 1, isOpen_Ioo.mem_nhds hx, h.cont.aestronglyMeasurable measurableSet_Ioo⟩
    (h.cont.continuousAt (isOpen_Ioo.mem_nhds hx))

theorem vanish (k : ℕ) : sc k (prim f) = 0 := by
  have he := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun t => prim f t * sine k t) 1
  rw [sub_self, sub_zero] at he
  have hd : (∫ t in (0:ℝ)..1, prim f (1-t) * sine k (1-t)) =
      ∫ t in (0:ℝ)..1, -(prim f t * sine k t) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    change prim f (1-t) * sine k (1-t) = -(prim f t * sine k t)
    rw [h.reflect ht, turn_sine, mul_neg]
  rw [intervalIntegral.integral_neg, he] at hd
  unfold sc
  linarith

theorem cosine (k : ℕ) (hk : 0 < k) :
    cc k (prim f) = -log k / (freq k)^2 := by
  have hs (t : ℝ) : HasDerivAt (sine k) (freq k * cos (freq k * t)) t := by
    rw [show freq k * cos (freq k * t) = cos (freq k * t) * (freq k * 1) by ring]
    exact ((hasDerivAt_id' t).const_mul _).sin
  have ht : IntervalIntegrable (fun t => freq k * cos (freq k * t)) volume 0 1 :=
    (((continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _).const_mul _)
  have hp : ContinuousOn (prim f) [[0,1]] := by
    rw [uIcc_of_le zero_le_one]
    exact h.continuous
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (sine_cont k).continuousOn hp (fun t _ => hs t)
    (fun t h' => h.deriv (by simpa using h')) ht h.int
  simp only [h.ends, show prim f 0 = 0 by simp [prim], mul_zero, sub_zero, zero_sub,
    show ∀ t, sine k t * f t = f t * sine k t by intro t; ring,
    show ∀ t, freq k * cos (freq k * t) * prim f t =
      freq k * (prim f t * cos (freq k * t)) by intro t; ring,
    intervalIntegral.integral_const_mul] at he
  change sc k f = -(freq k * cc k (prim f)) at he
  have hm := h.test k hk
  rw [he] at hm
  apply (eq_div_iff (pow_ne_zero 2 (freq_pos hk).ne')).mpr
  linarith

end Moments

theorem character (k : ℕ) (t : ℝ) :
    fourier (k:ℤ) (t : AddCircle (1:ℝ)) =
      (cos (freq k * t) : ℂ) + (sine k t : ℂ) * Complex.I := by
  rw [fourier_coe_apply, Complex.ofReal_one, div_one]
  have he : 2 * (π:ℂ) * Complex.I * (↑(k:ℤ) : ℂ) * t =
      ↑(freq k * t) * Complex.I := by
    unfold freq
    push_cast
    ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, sine]

def harmonics (f : ℝ → ℝ) (k : ℤ) := fourierCoeffOn zero_lt_one (lift f) k

theorem harmonic_integral (f : ℝ → ℝ) (k : ℤ) : harmonics f k =
    ∫ t in (0:ℝ)..1, fourier (-k) (t : AddCircle (1:ℝ)) * (f t : ℂ) := by
  unfold harmonics lift
  rw [fourierCoeffOn_eq_integral]
  simp only [div_one, sub_zero, one_smul, smul_eq_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [fourier_coe_apply, sub_zero]

theorem harmonic_eval (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (k : ℕ) :
    harmonics f k = (cc k f : ℂ) - (sc k f : ℂ) * Complex.I := by
  have hc : ContinuousOn (fun t => ((f t * cos (freq k * t) : ℝ) : ℂ)) (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn (hf.mul
      (continuous_cos.comp (continuous_const.mul continuous_id')).continuousOn)
  have hs : ContinuousOn (fun t => ((f t * sine k t : ℝ) : ℂ) * Complex.I) (Icc 0 1) :=
    (Complex.continuous_ofReal.comp_continuousOn (hf.mul (sine_cont k).continuousOn)).mul
      continuousOn_const
  rw [harmonic_integral, cc, sc, ← intervalIntegral.integral_ofReal,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_sub (hc.intervalIntegrable_of_Icc zero_le_one)
      (hs.intervalIntegrable_of_Icc zero_le_one)]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [fourier_neg, character, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_mul]
  ring

theorem harmonic_neg (f : ℝ → ℝ) (k : ℤ) : harmonics f (-k) = conj (harmonics f k) := by
  rw [harmonic_integral, harmonic_integral, ← intervalIntegral.intervalIntegral_conj]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [fourier_neg (n := -k), map_mul, Complex.conj_ofReal]

/-!
SPDX-License-Identifier: Apache-2.0

# 对数正弦矩恒等式的原函数形式

对连续的周期原函数做绝对收敛展开。在零点取差消掉未知的平均值，
正负频率成对合并，用实数上的除数卷积精确识别结果。
-/

open Real MeasureTheory Filter Set
open scoped Topology Interval ComplexConjugate ArithmeticFunction.vonMangoldt

def coeff (n : ℕ) := -log n / (freq n)^2

theorem freq_factor (n : ℕ) : coeff n = -(1/(2*π)^2) * (log n / (n:ℝ)^2) := by
  unfold coeff freq
  rw [mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem coeff_sum : Summable (fun n : ℕ => (coeff n : ℂ)) := by
  apply Complex.summable_ofReal.mpr
  exact (log_squares.mul_left (-(1/(2*π)^2))).congr fun n => (freq_factor n).symm

namespace Moments
variable {f : ℝ → ℝ} (h : Moments f)

def curve (h : Moments f) : C(AddCircle (1:ℝ), ℂ) :=
  ⟨AddCircle.liftIco 1 0 (lift (prim f)), AddCircle.liftIco_zero_continuous
    (by simp [lift, h.ends, show prim f 0 = 0 by simp [prim] ])
    (Complex.continuous_ofReal.comp_continuousOn h.continuous)⟩

theorem curve_at {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    h.curve (x : AddCircle (1:ℝ)) = ↑(prim f x) := by
  simp only [curve, ContinuousMap.coe_mk,
    AddCircle.liftIco_coe_apply (show x ∈ Ico 0 (0+1) by rwa [zero_add]), lift]

theorem curve_coefficient (n : ℤ) :
    fourierCoeff h.curve n = harmonics (prim f) n := by
  rw [curve, ContinuousMap.coe_mk, fourierCoeff_liftIco_eq]
  simpa only [zero_add] using! (show fourierCoeffOn zero_lt_one (lift (prim f)) n = harmonics (prim f) n from rfl)

theorem positive {n : ℕ} (hn : 0 < n) :
    fourierCoeff h.curve n = (coeff n : ℂ) := by
  rw [h.curve_coefficient, harmonic_eval _ h.continuous, h.vanish, h.cosine n hn,
    Complex.ofReal_zero, zero_mul, sub_zero, coeff]

theorem negative {n : ℕ} (hn : 0 < n) :
    fourierCoeff h.curve (-(n:ℤ)) = (coeff n : ℂ) := by
  rw [h.curve_coefficient, harmonic_neg, ← h.curve_coefficient, h.positive hn, Complex.conj_ofReal]

theorem absolute : Summable (fourierCoeff h.curve) := by
  apply Summable.of_nat_of_neg
  · apply coeff_sum.congr_atTop
    filter_upwards [eventually_gt_atTop 0] with m hm using (h.positive hm).symm
  · apply coeff_sum.congr_atTop
    filter_upwards [eventually_gt_atTop 0] with m hm using (h.negative hm).symm

def changeAt (x : ℝ) (i : ℤ) : ℂ :=
  fourierCoeff h.curve i • fourier i (x : AddCircle (1:ℝ)) -
  fourierCoeff h.curve i • fourier i ((0:ℝ) : AddCircle (1:ℝ))

theorem change_sum {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasSum (h.changeAt x) (prim f x : ℂ) := by
  have ht := (has_pointwise_sum_fourier_series_of_summable h.absolute
      (x : AddCircle (1:ℝ))).sub
    (has_pointwise_sum_fourier_series_of_summable h.absolute
      ((0:ℝ) : AddCircle (1:ℝ)))
  rw [h.curve_at hx, h.curve_at ⟨le_rfl, zero_lt_one⟩, show prim f 0 = 0 by simp [prim],
    Complex.ofReal_zero, sub_zero] at ht
  exact ht

theorem change_zero (x : ℝ) : h.changeAt x 0 = 0 := by
  simp only [changeAt, fourier_zero, sub_self]

theorem pair_change (x : ℝ) (m : ℕ) :
    h.changeAt x (m:ℤ) + h.changeAt x (-(m:ℤ)) =
    ((log m * piece x m / (2 * π ^ 2) : ℝ) : ℂ) := by
  rcases m.eq_zero_or_pos with e | hm
  · subst m
    simp [h.change_zero, piece_zero]
  have h0 (i : ℤ) : fourier i ((0:ℝ) : AddCircle (1:ℝ)) = 1 := by
    rw [fourier_coe_apply]
    simp
  rw [changeAt, changeAt, h.positive hm, h.negative hm, h0, h0, fourier_neg, character]
  simp only [smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, coeff,
    freq, piece, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_natCast]
  field_simp
  ring

include h

theorem series {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasSum (fun k : ℕ => log k * piece x k / (2 * π ^ 2)) (prim f x) := by
  have ht := (h.change_sum hx).nat_add_neg
  simp only [h.pair_change, h.change_zero, add_zero] at ht
  exact Complex.hasSum_ofReal.mp ht

theorem identity {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    prim f x = ∑' d : ℕ, Λ d / (d:ℝ)^2 * trap (d*x) := by
  rw [← (h.series hx).tsum_eq, tsum_div_const, primitive_series]
  exact mul_div_cancel_left₀ _ (by positivity)

end Moments
end Goldbach.Carry.Cyc.Kummer
end
end FileRieszBernoulli

section FileCYModes
/-!
# 高频截断正弦系数的算术部分

每个锯齿在第 k 频率的形式贡献为 1/(π (k/n))，限于 n 整除 k。
这里只处理这个有限和与两种级数控制，不假设周期函数已经有傅里叶展开。
-/
noncomputable section
namespace Goldbach.Carry.Cyc
open Real Finset Filter
open scoped Real Topology Classical ArithmeticFunction.vonMangoldt

def mode (R : ℝ) (k : ℕ) :=
  ∑ n ∈ Icc 1 ⌊R⌋₊, if n ∣ k then Λ n / n * (1/(π*((k/n:ℕ):ℝ))) else 0

def fullMode (k : ℕ) := log (k:ℝ) / (π*k)

theorem mode_eq (R : ℝ) {k : ℕ} (hk : 0 < k) :
    mode R k = (∑ n ∈ k.divisors.filter (fun n => n ≤ ⌊R⌋₊), Λ n) / (π*k) := by
  have he : (Icc 1 ⌊R⌋₊).filter (fun n => n ∣ k) = k.divisors.filter (fun n => n ≤ ⌊R⌋₊) := by
    ext n
    rw [mem_filter,mem_Icc,mem_filter,Nat.mem_divisors]
    exact ⟨fun h => ⟨⟨h.2,hk.ne'⟩,h.1.2⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hk,h.2⟩,h.1.1⟩⟩
  rw [mode,← sum_filter,he,sum_div]
  refine sum_congr rfl fun n hn => ?_
  have hdiv := (Nat.mem_divisors.mp (mem_filter.mp hn).1).1
  have hp : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_dvd_of_pos hdiv hk
  rw [Nat.cast_div hdiv hp.ne']
  have hk' : 0 < (k:ℝ) := by positivity
  field_simp
  <;> ring

theorem mode_le (R : ℝ) {k : ℕ} (hk : 0 < k) :
    0 ≤ mode R k ∧ mode R k ≤ fullMode k := by
  rw [mode_eq R hk,fullMode,← ArithmeticFunction.vonMangoldt_sum]
  have hp : 0 ≤ π * k := by positivity
  exact ⟨div_nonneg (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg) hp,
    div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) hp⟩

theorem mode_stable {R : ℝ} {k : ℕ} (hk : 0 < k) (hR : (k:ℝ) ≤ R) :
    mode R k = fullMode k := by
  have hh : k ≤ ⌊R⌋₊ := (Nat.le_floor_iff ((by positivity : 0 ≤ (k:ℝ)).trans hR)).mpr hR
  have he : k.divisors.filter (fun n => n ≤ ⌊R⌋₊) = k.divisors :=
    filter_eq_self.mpr fun _ hn => (Nat.le_of_dvd hk (Nat.mem_divisors.mp hn).1).trans hh
  rw [mode_eq R hk,he,ArithmeticFunction.vonMangoldt_sum,fullMode]

private theorem root_estimate {x : ℝ} (hx : 1 ≤ x) :
    (log x)^2 ≤ 16*x^((1:ℝ)/2) ∧ log x ≤ 2*x^((1:ℝ)/2) := by
  have hp : 0 < x := by linarith
  have he (a : ℝ) : a * log x ≤ x^a := by
    rw [← log_rpow hp]
    exact log_le_self (by positivity)
  have hf : log x ≤ 4*x^((1:ℝ)/4) := by linarith only [he (1/4)]
  have hg := pow_le_pow_left₀ (log_nonneg hx) hf 2
  rw [mul_pow,← rpow_mul_natCast hp.le,
    show (1:ℝ)/4*((2:ℕ):ℝ) = 1/2 by norm_num] at hg
  exact ⟨by linarith only [hg],by linarith only [he (1/2)]⟩

private theorem root_div {x : ℝ} (hx : 0 < x) :
    x^((1:ℝ)/2)/x^2 = 1/x^((3:ℝ)/2) := by
  rw [← rpow_two,← rpow_sub hx,show (1:ℝ)/2-2 = -(3/2) by norm_num,rpow_neg hx.le,one_div]

theorem summable_Lambda_sq :
    Summable (fun n : ℕ => Λ n / (n:ℝ)^2) := by
  have hp := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)
  refine Summable.of_nonneg_of_le
    (fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)) ?_ (hp.mul_left 2)
  intro n
  by_cases hn : n = 0
  · simp [hn,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
  have hx : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have ht := ArithmeticFunction.vonMangoldt_le_log.trans (root_estimate hx).2
  change Λ n / (n:ℝ)^2 ≤ 2*(1/(n:ℝ)^((3:ℝ)/2))
  rw [← root_div (by positivity : 0 < (n:ℝ)),← mul_div_assoc]
  exact div_le_div_of_nonneg_right ht (sq_nonneg _)

theorem fullMode_summable : Summable (fun k : ℕ => (fullMode k)^2) := by
  have hp := Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hp.mul_left 16)
  intro k
  by_cases hk : k = 0
  · simp [hk,fullMode,Real.zero_rpow (by norm_num : (3:ℝ)/2 ≠ 0)]
  have hx : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hk' : 0 < (k:ℝ) := by positivity
  have hm : (k:ℝ) ≤ π*k := le_mul_of_one_le_left hk'.le (by linarith [two_le_pi])
  change (fullMode k)^2 ≤ 16*(1/(k:ℝ)^((3:ℝ)/2))
  rw [fullMode,div_pow,← root_div hk',← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity : 0 < (k:ℝ)^2)
    (pow_le_pow_left₀ hk'.le hm 2)).trans
      (div_le_div_of_nonneg_right (root_estimate hx).1 (sq_nonneg _))

theorem mode_error_le (R : ℝ) (k : ℕ) :
    (mode R k - fullMode k)^2 ≤ (fullMode k)^2 := by
  by_cases hk : k = 0
  · simp [mode,fullMode,hk]
  obtain ⟨hp,hq⟩ := mode_le R (show 0 < k by omega)
  rw [sub_sq_comm]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hq) (sub_le_self _ hp) _

theorem modes_converge :
    Tendsto (fun R : ℝ => ∑' k : ℕ, (mode R k - fullMode k)^2) atTop (𝓝 0) := by
  have hlim (k : ℕ) : Tendsto (fun R : ℝ => (mode R k - fullMode k)^2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (k:ℝ)] with R hR
    by_cases hk : k = 0
    · simp [hk,mode,fullMode]
    · simp [mode_stable (show 0 < k by omega) hR]
  have hh := tendsto_tsum_of_dominated_convergence
    (f := fun (R : ℝ) (k : ℕ) => (mode R k - fullMode k)^2) (g := fun _ => (0:ℝ))
    fullMode_summable hlim (Eventually.of_forall fun R k => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact mode_error_le R k)
  simpa using hh

end Goldbach.Carry.Cyc
end
end FileCYModes
