import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Analysis.Mellin.Basic
section
open Complex MeasureTheory Set
open scoped ENNReal
theorem MeasureTheory.integrable_tsum_of_summable_integral_norm {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [Countable ι] [NormedAddCommGroup E] [CompleteSpace E] {F : ι → α → E}
    (integrable : ∀ i, Integrable (F i) μ) (summable : Summable fun i => ∫ x, ‖F i x‖ ∂μ) :
    Integrable (fun x => ∑' i, F i x) μ := by
  refine ⟨.tsum fun i => (integrable i).aestronglyMeasurable, ?_⟩
  calc ∫⁻ x, ‖∑' i, F i x‖ₑ ∂μ
      ≤ ∫⁻ x, ∑' i, ‖F i x‖ₑ ∂μ := lintegral_mono fun x => eNorm_tsum_le_tsum_eNorm
    _ = ∑' i, ∫⁻ x, ‖F i x‖ₑ ∂μ := lintegral_tsum fun i => (integrable i).aestronglyMeasurable.eNorm
    _ = ∑' i, ENNReal.ofReal (∫ x, ‖F i x‖ ∂μ) :=
        tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_eNorm (integrable i)).symm
    _ < ⊤ := summable.tsum_ofReal_lt_top
theorem MeasureTheory.Integrable.tsum_mul_comp_sub {ι : Type*} [Countable ι] {W : ℝ → ℂ}
    (hW : Integrable W) {a : ι → ℂ} (ha : Summable a) (v : ι → ℝ) :
    (Integrable fun u => ∑' i, a i * W (v i - u)) ∧
      ∫ u, ∑' i, a i * W (v i - u) = (∑' i, a i) * ∫ u, W u := by
  have integrable (i) := (hW.comp_sub_left (v i)).const_mul (a i)
  have summable : Summable fun i => ∫ u, ‖a i * W (v i - u)‖ := by
    simpa [integral_const_mul, integral_sub_left_eq_self (‖W ·‖)] using ha.norm.mul_right _
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  simp [← integral_tsum_of_summable_integral_norm integrable summable, integral_const_mul,
    integral_sub_left_eq_self, tsum_mul_right]
section Unfolding
variable {G α : Type*} [Group G] [Countable G] [MulAction G α] [MeasurableSpace α]
  [MeasurableConstSMul G α]
theorem Measurable.exists_tsum_smul_eq_one {f : α → ℝ} (hf : Measurable f)
    (summable : ∀ x, Summable fun g : G => f (g • x)) (ne : ∀ x, ∃ g : G, f (g • x) ≠ 0) :
    ∃ h : α → ℝ≥0∞, Measurable h ∧ ∀ x, ∑' g : G, h (g⁻¹ • x) = 1 := by
  let Ω (x) := ∑' g : G, ‖f (g • x)‖ₑ
  let h (x) := ‖f x‖ₑ * (Ω x)⁻¹
  have invariant (g : G) (x) : Ω (g • x) = Ω x := by
    simp [Ω, mul_smul, ← (Equiv.mulRight g).tsum_eq fun g => ‖f (g • x)‖ₑ]
  refine ⟨h, hf.eNorm.mul (Measurable.tsum (by fun_prop)).inv,
    fun x => ((Equiv.inv G).tsum_eq fun g => h (g • x)).trans ?_⟩
  simp only [h, invariant, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (by simpa using ne x)
    (tsum_eNorm_ne_top_iff_summable_norm.2 (summable x).norm)
theorem Measurable.exists_tsum_vadd_eq_one {Γ₁ A₁ : Type*} [AddGroup Γ₁]
    [Countable Γ₁] [AddAction Γ₁ A₁] [MeasurableSpace A₁] [MeasurableConstVAdd Γ₁ A₁]
    {f : A₁ → ℝ} (hf : Measurable f)
    (summable : ∀ x, Summable fun g : Γ₁ => f (g +ᵥ x)) (ne : ∀ x, ∃ g : Γ₁, f (g +ᵥ x) ≠ 0) :
    ∃ h : A₁ → ℝ≥0∞, Measurable h ∧ ∀ x, ∑' g : Γ₁, h (-g +ᵥ x) = 1 := by
  letI : Countable (Multiplicative Γ₁) := (inferInstance : Countable Γ₁)
  letI : MeasurableConstSMul (Multiplicative Γ₁) A₁ := by
    constructor
    intro g
    change Measurable (fun x : A₁ => g.toAdd +ᵥ x)
    fun_prop
  exact Measurable.exists_tsum_smul_eq_one (G := Multiplicative Γ₁) hf summable ne
variable {ι : Type*} [Countable ι] (T : ι → α ≃ᵐ α) {μ : Measure α}
  (preserving : ∀ i, MeasurePreserving (T i) μ μ) {h : α → ℝ≥0∞} (hh : Measurable h)
  (unity : ∀ x, ∑' i, h ((T i).symm x) = 1)
include preserving hh unity
theorem MeasureTheory.Measure.sum_map_withDensity :
    sum (fun i => (μ.withDensity h).map (T i)) = μ := by
  ext s hs
  have translate (i) : (μ.withDensity h).map (T i) s = ∫⁻ x in s, h ((T i).symm x) ∂μ := by
    rw [← (preserving i).setLIntegral_comp_preimage hs (by fun_prop), (T i).map_apply,
      withDensity_apply _ ((T i).measurable hs)]
    simp
  calc _ = ∑' i, ∫⁻ x in s, h ((T i).symm x) ∂μ := by simp [Measure.sum_apply _ hs, translate]
    _ = ∫⁻ x in s, ∑' i, h ((T i).symm x) ∂μ := (lintegral_tsum (by fun_prop)).symm
    _ = μ s := by simp [unity]
theorem MeasureTheory.Integrable.tsum_comp_withDensity {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : α → E} (hf : Integrable f μ) :
    Integrable (fun x => ∑' i, f (T i x)) (μ.withDensity h) ∧
      ∫ x, ∑' i, f (T i x) ∂μ.withDensity h = ∫ x, f x ∂μ := by
  set ρ := μ.withDensity h
  have tiling : .sum (fun i => ρ.map (T i)) = μ :=
    Measure.sum_map_withDensity T preserving hh unity
  rw [← tiling] at hf ⊢
  obtain ⟨integrable, summable⟩ :
      (∀ i, Integrable (fun x => f (T i x)) ρ) ∧ Summable fun i => ∫ x, ‖f (T i x)‖ ∂ρ := by
    simpa [integrable_sum_measure_iff, integrable_map_equiv, integral_map_equiv] using! hf
  refine ⟨integrable_tsum_of_summable_integral_norm integrable summable, ?_⟩
  simp [← integral_tsum_of_summable_integral_norm integrable summable, integral_sum_measure hf,
    integral_map_equiv]
end Unfolding
section Quotient
variable {Γ A : Type*} [AddCommGroup Γ] [AddCommGroup A] (p : Γ →+ A)
noncomputable def AddMonoidHom.periodize {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (g : A → E) : A ⧸ p.range → E :=
  Quotient.lift (fun a => ∑' γ, g (p γ + a)) fun a b same => by
    obtain ⟨γ, eq⟩ := QuotientAddGroup.leftRel_apply.1 same
    simp [← (Equiv.addRight γ).tsum_eq fun γ => g (p γ + a), eq, add_assoc]
theorem AddMonoidHom.periodize_mul (g : A → ℂ) (F : A ⧸ p.range → ℂ) :
    p.periodize (fun a => g a * F a) = p.periodize g * F :=
  funext <| Quotient.ind fun a => by
    simp [periodize, tsum_mul_right, (QuotientAddGroup.eq_zero_iff _).2, QuotientAddGroup.mk]
open Classical in
theorem AddMonoidHom.isBigO_periodize {B : AddSubgroup A} {H : AddSubgroup Γ}
    (finite : H.relIndex (B.comap p) ≠ 0) {f : A → ℂ} (zero : ∀ a ∉ B, f a = 0)
    {β : A ⧸ p.range → ℝ}
    (orbit : ∀ a ∈ B, ∃ T, HasSum (fun γ => if γ ∈ H then f (p γ + a) else 0) T ∧ ‖T‖ ≤ β a) :
    p.periodize f =O[⊤] β := by
  refine Asymptotics.isBigO_of_le' ⊤ (c := H.relIndex (B.comap p)) fun D => ?_
  by_cases! none : ∀ a : A, ↑a = D → a ∉ B
  ·
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective D
    have vanish : p.periodize f a = 0 :=
      (tsum_congr fun γ => zero _ (none _ (by simp))).trans tsum_zero
    rw [vanish, norm_zero]
    positivity
  obtain ⟨a, rfl, ha⟩ := none
  set U := B.comap p
  have : Fintype (U ⧸ H.addSubgroupOf U) := AddSubgroup.fintypeOfIndexNeZero finite
  choose T coset le using
    fun r : U ⧸ H.addSubgroupOf U => orbit (p r.out + a) (add_mem r.out.2 ha)
  replace coset (r) : HasSum (fun γ => if γ - r.out.1 ∈ H then f (p γ + a) else 0) (T r) :=
    (Equiv.addRight r.out.1).hasSum_iff.1 (by simpa [Function.comp_def, add_assoc] using coset r)
  have total : HasSum (fun γ => f (p γ + a)) (∑ r, T r) := by
    refine (hasSum_sum fun r _ => coset r).congr_fun fun γ => ?_
    by_cases mem : γ ∈ U
    · have mem_iff (r : U ⧸ H.addSubgroupOf U) : γ - r.out ∈ H ↔ ↑(⟨γ, mem⟩ : U) = r := by
        rw [← r.out_eq', QuotientAddGroup.eq_iff_sub_mem, r.out_eq']
        rfl
      simp [mem_iff]
    · simp [zero (p γ + a) (mt (add_mem_cancel_right ha).1 mem)]
  calc _ = ‖∑ r, T r‖ := congrArg norm total.tsum_eq
    _ ≤ ∑ _ : U ⧸ H.addSubgroupOf U, β a :=
        norm_sum_le_of_le _ fun r _ => (le r).trans_eq (congrArg β (by simp))
    _ = H.relIndex U * β a := by simp [AddSubgroup.relIndex, AddSubgroup.index]
    _ ≤ _ := by grw [← Real.le_norm_self]
variable [MeasurableSpace A] [MeasurableAdd A] [MeasurableNeg A] {H : AddSubgroup A}
open QuotientAddGroup (measurable_coe)
instance : MeasurableAdd (A ⧸ H) where
  measurable_const_add := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_const_add b))
  measurable_add_const := Quotient.ind fun b =>
    measurable_from_quotient.2 (measurable_coe.comp (measurable_add_const b))
instance : MeasurableNeg (A ⧸ H) :=
  ⟨measurable_from_quotient.2 (measurable_coe.comp measurable_neg)⟩
theorem AddMonoidHom.exists_invariant_measure_integral_periodize [Countable Γ] (μ : Measure A)
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f : A → ℝ} (hf : Measurable f)
    (summable : ∀ a, Summable fun γ => f (p γ + a)) (ne : ∀ a, ∃ γ, f (p γ + a) ≠ 0) :
    ∃ ν : Measure (A ⧸ p.range), ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧
      ∀ g : A → ℂ, Measurable g → Integrable g μ →
        Integrable (p.periodize g) ν ∧ ∫ x, p.periodize g x ∂ν = ∫ a, g a ∂μ := by
  let : AddAction Γ A := .compHom A p
  have : MeasurableConstVAdd Γ A := ⟨fun γ => measurable_const_add (p γ)⟩
  have preserving (γ) := measurePreserving_add_left μ (p γ)
  obtain ⟨h, hh, unity : ∀ a, ∑' γ, h (p (-γ) + a) = 1⟩ := hf.exists_tsum_vadd_eq_one summable ne
  let ρ := μ.withDensity h
  let ν : Measure (A ⧸ p.range) := ρ.map (↑)
  have reflect (b : A) : MeasurePreserving ((b : A ⧸ p.range) - ·) ν ν := by
    refine ⟨by fun_prop, Measure.ext_of_lintegral _ fun F hF => ?_⟩
    let g (a : A) := h a * F a
    have translates (a : A) : F a = ∑' γ, g (p (-γ) + a) := by
      simp [g, (QuotientAddGroup.eq_zero_iff _).2, ENNReal.tsum_mul_right, unity, -map_neg]
    calc ∫⁻ x, F x ∂ν.map ((b : A ⧸ p.range) - ·)
      _ = ∫⁻ a, F (b - a : A) ∂ρ := by
          rw [lintegral_map hF (by fun_prop), lintegral_map (by fun_prop) measurable_coe]
          rfl
      _ = ∫⁻ a, ∑' γ, g (b - (p γ + a)) ∂ρ := by
          simp only [translates, map_neg, neg_add_eq_sub, sub_add_eq_sub_sub_swap]
      _ = ∫⁻ a, g (b - a) ∂μ := by
          rw [lintegral_tsum (by fun_prop),
            ← Measure.sum_map_withDensity .vadd preserving hh unity, lintegral_sum_measure]
          exact tsum_congr fun γ => (lintegral_map_equiv (g <| b - ·) (.vadd γ)).symm
      _ = ∫⁻ a, g a ∂μ := lintegral_sub_left_eq_self ..
      _ = ∫⁻ x, F x ∂ν := by
          rw [lintegral_map hF measurable_coe,
            lintegral_withDensity_eq_lintegral_mul μ hh (by fun_prop)]
          rfl
  have neg : MeasurePreserving Neg.neg ν ν := by simpa using reflect 0
  have add (b : A) : ν.map ((b : A ⧸ p.range) + ·) = ν := by
    simpa [Function.comp_def] using ((reflect b).comp neg).map_eq
  refine ⟨ν, ⟨Quotient.ind add⟩, ⟨neg.map_eq⟩, fun g hg integrable => ?_⟩
  have measurable : AEStronglyMeasurable (p.periodize g) ν :=
    (measurable_from_quotient.2 (.tsum (by fun_prop))).aestronglyMeasurable
  rw [integrable_map_measure measurable (by fun_prop), integral_map (by fun_prop) measurable]
  exact integrable.tsum_comp_withDensity .vadd preserving hh unity
end Quotient
theorem mellin_comp_exp (f : ℝ → ℂ) (z : ℂ) :
    (MellinConvergent f z ↔ Integrable fun x : ℝ => f x.exp * exp (z * x)) ∧
      mellin f z = ∫ x : ℝ, f x.exp * exp (z * x) := by
  have integrand (x : ℝ) : x.exp • (x.exp : ℂ) ^ (z - 1) • f x.exp = f x.exp * exp (z * x) := by
    rw [cpow_def_of_ne_zero (by simp), ← ofReal_log x.exp_nonneg, Real.log_exp]
    simp [mul_sub, exp_sub, mul_comm z, field]
  simp only [MellinConvergent, mellin, ← integrable_comp_exp, ← integral_comp_exp, integrand,
    and_self]
variable {α : Type*} [MeasurableSpace α] {ν : Measure α} {X : α → ℝ} {φ : α → ℂ} {s : ℂ} {a b : ℝ}
theorem Complex.hasDerivAt_integral_of_norm_le {F : ℂ → α → ℂ}
    (entire : ∀ u, Differentiable ℂ (F · u)) (hF : ∀ z, AEStronglyMeasurable (F z) ν)
    {B : α → ℝ} (hB : Integrable B ν) {U : Set ℂ} (hU : U ∈ nhds s)
    (le : ∀ᵐ u ∂ν, ∀ z ∈ U, ‖F z u‖ ≤ B u) :
    Integrable (fun u => deriv (F · u) s) ν ∧
      HasDerivAt (∫ u, F · u ∂ν) (∫ u, deriv (F · u) s ∂ν) s := by
  let F' (z u) := deriv (F · u) z
  have hF' : AEStronglyMeasurable (F' s) ν :=
    aestronglyMeasurable_of_tendsto_ae _ (fun z => ((hF z).sub (hF s)).const_smul (z - s)⁻¹)
      (.of_forall fun u => (entire u s).hasDerivAt.tendsto_slope)
  obtain ⟨r, pos, inside⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have cauchy : ∀ᵐ u ∂ν, ∀ z ∈ Metric.ball s (r / 2), ‖F' z u‖ ≤ B u / (r / 2) := by
    filter_upwards [le] with u le z hz
    refine norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos pos) (entire u).diffContOnCl
      fun w (hw : dist w z = r / 2) => le w (inside ?_)
    grw [Metric.mem_closedBall, dist_triangle w z s, hw, Metric.mem_ball.1 hz, add_halves]
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s (half_pos pos))
    (.of_forall hF) (hB.mono' (hF s) (le.mono fun u le => le s (mem_of_mem_nhds hU))) hF' cauchy
    (hB.div_const _) (.of_forall fun u z _ => (entire u z).hasDerivAt)
theorem Complex.convexOn_norm_mul_exp (c : ℂ) (t : ℝ) :
    ConvexOn ℝ univ fun σ : ℝ => ‖c * exp (σ * t)‖ := by
  simpa [norm_exp] using (convexOn_exp.comp_linearMap (.mulRight ℝ t)).smul (norm_nonneg c)
theorem norm_integral_mul_exp_le {φ : α → ℝ} (nonneg : ∀ u, 0 ≤ φ u)
    (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Icc a b) :
    ‖∫ u, φ u * exp (s * X u) ∂ν‖ ≤
      max (∫ u, φ u * exp (a * X u) ∂ν).re (∫ u, φ u * exp (b * X u) ∂ν).re := by
  obtain ⟨p, q, hp, hq, one, eq⟩ := Icc_subset_segment hs
  let F (z : ℂ) (u) := ‖φ u * exp (z * X u)‖
  have convex (u) : F s u ≤ p * F a u + q * F b u := by
    simpa [F, norm_exp, ← eq] using (convexOn_norm_mul_exp (φ u) (X u)).2 trivial trivial hp hq one
  have positive (t : ℝ) : ∫ u, φ u * exp (t * X u) ∂ν = ∫ u, F t u ∂ν := by
    simp [F, ← integral_complex_ofReal, norm_exp, abs_of_nonneg, nonneg]
  have left := ha.norm.const_mul p
  have right := hb.norm.const_mul q
  grw [norm_integral_le_of_norm_le (left.add right) (.of_forall convex), integral_add' left right,
    integral_const_mul, integral_const_mul, positive, positive]
  exact Convex.combo_le_max _ _ hp hq one
variable (hX : Measurable X)
include hX
theorem aestronglyMeasurable_of_mul_exp (hφ : Integrable (fun u => φ u * exp (s * X u)) ν) :
    AEStronglyMeasurable φ ν := by
  simpa [mul_assoc, ← exp_add] using hφ.1.fun_mul (g := fun u => exp (-(s * X u))) (by fun_prop)
theorem hasDerivAt_integral_mul_exp (ha : Integrable (fun u => φ u * exp (a * X u)) ν)
    (hb : Integrable (fun u => φ u * exp (b * X u)) ν) (hs : s.re ∈ Ioo a b) :
    Integrable (fun u => X u * φ u * exp (s * X u)) ν ∧
      HasDerivAt (fun s => ∫ u, φ u * exp (s * X u) ∂ν) (∫ u, X u * φ u * exp (s * X u) ∂ν) s := by
  have measurable : AEStronglyMeasurable φ ν := aestronglyMeasurable_of_mul_exp hX ha
  let F (z : ℂ) (u) := φ u * exp (z * X u)
  have dominated (u z) (hz : z.re ∈ Icc a b) : ‖F z u‖ ≤ max ‖F a u‖ ‖F b u‖ := by
    simpa [F, norm_exp] using
      (convexOn_norm_mul_exp (φ u) (X u)).le_max_of_mem_Icc trivial trivial hz
  have derivative (u) : deriv (F · u) s = X u * φ u * exp (s * X u) := by simp [F, field]
  simpa only [derivative] using hasDerivAt_integral_of_norm_le (F := F) (by fun_prop) (by fun_prop)
    (ha.norm.sup hb.norm) (continuous_re.continuousAt (Icc_mem_nhds hs.1 hs.2))
    (.of_forall dominated)
theorem differentiable_integral_mul_exp
    (right : ∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp (s * X u)) ν)
    (left : ∀ s : ℂ, 1 < s.re → Integrable (fun u => φ u * exp ((1 - s) * X u)) ν) :
    Differentiable ℂ fun s => ∫ u, φ u * exp (s * X u) ∂ν := by
  intro s
  obtain ⟨b, large, strip⟩ : ∃ b > 1, s.re ∈ Ioo (1 - b) b := ⟨|s.re| + 2, by grind⟩
  exact (hasDerivAt_integral_mul_exp hX (by simpa using left b large) (right b large)
    strip).2.differentiableAt
end

-- Lib.Analysis.Mellin.Window
section
open MeasureTheory Set Complex
open scoped ComplexConjugate
namespace Mellin
noncomputable def correlation (f g : ℝ → ℝ) (y : ℝ) : ℝ := ∫ μ in Ioi (0 : ℝ), f (y * μ) * g μ
variable {f g : ℝ → ℝ} {q s s' y : ℝ} {z : ℂ}
theorem support_correlation_subset {B : ℝ} (hf : f.support ⊆ Ioc 1 B) (hg : g.support ⊆ Ioc 1 B) :
    (correlation f g).support ⊆ Ioc 0 B := by
  intro y ne
  obtain ⟨μ, ne⟩ := exists_ne_zero_of_integral_ne_zero ne
  obtain ⟨lower, upper⟩ : y * μ ∈ Ioc 1 B := hf (left_ne_zero_of_mul ne)
  have one_lt : 1 < μ := (hg (right_ne_zero_of_mul ne)).1
  have y_pos : 0 < y := pos_of_mul_pos_left (one_pos.trans lower) (by positivity)
  exact ⟨y_pos, by grw [← upper, ← one_lt, mul_one]⟩
theorem correlation_comp_div (hs' : 0 < s') :
    correlation (f <| · / s) (g <| · / s') y = s' * correlation f g (y / (s / s')) := by
  have arg (μ) : y / (s / s') * (μ / s') = y * μ / s := by field
  simpa [correlation, ← div_eq_mul_inv, arg] using integral_comp_mul_right_Ioi
    (fun μ => f (y / (s / s') * μ) * g μ) 0 (inv_pos.2 hs')
noncomputable def trapezoid (q μ : ℝ) : ℝ := 2 * max (min 1 (q * μ⁻¹) - max (1 / 2) μ⁻¹) 0
noncomputable def autocorrelation (q : ℝ) : ℝ → ℝ := correlation (trapezoid q) (trapezoid q)
theorem trapezoid_nonneg (q μ : ℝ) : 0 ≤ trapezoid q μ :=
  mul_nonneg (by norm_num) (le_max_right ..)
theorem trapezoid_le_one (q μ : ℝ) : trapezoid q μ ≤ 1 := by
  grw [trapezoid, min_le_left, ← le_max_left]
  norm_num
theorem autocorrelation_nonneg (q y : ℝ) : 0 ≤ autocorrelation q y :=
  integral_nonneg fun _ => mul_nonneg (trapezoid_nonneg ..) (trapezoid_nonneg ..)
theorem measurable_trapezoid (q : ℝ) : Measurable (trapezoid q) := by
  unfold trapezoid
  fun_prop
theorem measurable_autocorrelation (q : ℝ) : Measurable (autocorrelation q) := by
  have integrand : StronglyMeasurable fun p : ℝ × ℝ =>
      trapezoid q (p.1 * p.2) * trapezoid q p.2 :=
    ((measurable_trapezoid q).comp (measurable_fst.mul measurable_snd)).stronglyMeasurable.mul
      ((measurable_trapezoid q).comp measurable_snd).stronglyMeasurable
  exact integrand.integral_prod_right'.measurable
section Support
variable (hq : 0 < q)
include hq
theorem support_trapezoid_subset : (trapezoid q).support ⊆ Ioc 1 (2 * q) := by
  intro μ (ne : trapezoid q μ ≠ 0)
  have lt : max (1 / 2) μ⁻¹ < min 1 (q * μ⁻¹) := by
    contrapose! ne
    simp [trapezoid, -one_div, ne]
  have rises : μ⁻¹ < 1 := (le_max_right ..).trans_lt (lt.trans_le (min_le_left ..))
  have falls : 1 / 2 < q * μ⁻¹ := (le_max_left ..).trans_lt (lt.trans_le (min_le_right ..))
  have pos : 0 < μ := inv_pos.1 (by nlinarith)
  have upper : μ < 2 * q := by
    field_simp at falls
    exact falls
  exact ⟨(inv_lt_one₀ pos).1 rises, upper.le⟩
theorem support_autocorrelation_subset : (autocorrelation q).support ⊆ Ioc 0 (2 * q) :=
  support_correlation_subset (support_trapezoid_subset hq) (support_trapezoid_subset hq)
theorem autocorrelation_div_eq_zero {t : ℝ} (pos : 0 < t) {m : ℕ}
    (hm : m ∉ Finset.Iic ⌊2 * q * t⌋₊) : autocorrelation q (m / t) = 0 := by
  contrapose! hm
  simpa using Nat.le_floor ((div_le_iff₀ pos).1 (support_autocorrelation_subset hq hm).2)
end Support
theorem mellin_ofReal_one (f : ℝ → ℝ) : mellin (ofReal ∘ f) 1 = ∫ y in Ioi 0, f y := by
  simp [mellin, integral_complex_ofReal]
open scoped Convolution in
theorem hasMellin_correlation {a b : ℂ} (hf : HasMellin (ofReal ∘ f) z a)
    (hg : HasMellin (ofReal ∘ g) (1 - z) b) : HasMellin (ofReal ∘ correlation f g) z (a * b) := by
  let F (x : ℝ) := f x.exp * exp (z * x)
  let G (t : ℝ) := g t.exp * exp ((1 - z) * t)
  simp only [HasMellin, mellin_comp_exp] at hf hg
  obtain ⟨left : Integrable F volume, rfl⟩ := hf
  obtain ⟨right : Integrable G volume, rfl⟩ := hg
  have convolution_eq (x : ℝ) :
      correlation f g x.exp * exp (z * x) = ((G <| -·) ⋆[.mul ℝ ℂ] F) x := by
    rw [correlation, ← integral_comp_exp, ← integral_neg_eq_self, ← integral_complex_ofReal,
      ← integral_mul_const]
    congr with t
    simp [F, G, sub_eq_add_neg, Real.exp_add, mul_add, add_mul, exp_add, exp_neg, field]
  simp only [HasMellin, mellin_comp_exp, Function.comp, convolution_eq,
    integral_convolution _ right.comp_neg left, integral_neg_eq_self]
  exact ⟨right.comp_neg.integrable_convolution _ left, mul_comm ..⟩
theorem hasMellin_indicator_Ioc {a b : ℝ} (pos : 0 < a) (le : a ≤ b) (z : ℂ) :
    HasMellin (ofReal ∘ (Ioc a b).indicator 1) z (∫ t in a..b, (t : ℂ) ^ (z - 1)) := by
  let power (t : ℝ) := (t : ℂ) ^ (z - 1)
  have integrable : IntervalIntegrable power volume a b :=
    intervalIntegral.intervalIntegrable_cpow (.inr (notMem_uIcc_of_lt pos (pos.trans_le le)))
  have positive : Ioc a b ⊆ Ioi 0 := fun t ht => pos.trans ht.1
  have integrand (t) :
      power t • ofReal ((Ioc a b).indicator 1 t) = (Ioc a b).indicator power t := by
    simp [indicator, apply_ite ofReal]
  simp only [HasMellin, MellinConvergent, mellin, Function.comp, integrand, power,
    setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 positive]
  exact ⟨(integrable.1.integrable_indicator measurableSet_Ioc).integrableOn,
    (intervalIntegral.integral_of_le le).symm⟩
theorem trapezoid_eq_correlation (pos : 0 < y) :
    trapezoid q y = 2 * correlation ((Ioc 1 q).indicator 1) ((Ioc (1 / 2) 1).indicator 1) y := by
  let S := Ioc (1 / 2) 1 ∩ Ioc y⁻¹ (q * y⁻¹)
  have positive : S ⊆ Ioi 0 := fun u ⟨mem, _⟩ => one_half_pos.trans mem.1
  have window (u) : y * u ∈ Ioc 1 q ↔ u ∈ Ioc y⁻¹ (q * y⁻¹) := by simp [field, mul_comm]
  have integrand (u) : (Ioc 1 q).indicator 1 (y * u) * (Ioc (1 / 2) 1).indicator 1 u =
      S.indicator (1 : ℝ → ℝ) u := by
    simp [S, indicator, window, ite_and, -mem_Ioc]
  have length : trapezoid q y = 2 * volume.real S := by simp [trapezoid, S, Ioc_inter_Ioc]
  simp only [length, correlation, integrand]
  rw [setIntegral_indicator (by measurability), inter_eq_right.2 positive]
  simp
variable (hq : 1 < q)
include hq
theorem hasMellin_trapezoid (z : ℂ) : HasMellin (ofReal ∘ trapezoid q) z
    (2 * ((∫ t in 1..q, (t : ℂ) ^ (z - 1)) * ∫ t in (1 / 2 : ℝ)..1, (t : ℂ) ^ (-z))) := by
  have product := hasMellin_correlation (hasMellin_indicator_Ioc one_pos hq.le z)
    (hasMellin_indicator_Ioc one_half_pos one_half_lt_one.le (1 - z))
  simpa [HasMellin, mellin_comp_exp, trapezoid_eq_correlation, Real.exp_pos, mul_assoc,
    integral_const_mul, integrable_const_mul_iff] using product
theorem integrableOn_trapezoid_div (hs : 0 < s) :
    IntegrableOn (fun μ => trapezoid q (μ / s)) (Ioi 0) := by
  simp only [div_eq_mul_inv]
  rw [integrableOn_Ioi_comp_mul_right_iff _ _ (inv_pos.2 hs), zero_mul]
  simpa using! (hasMellin_trapezoid hq 1).1.re
theorem hasMellin_autocorrelation (z : ℂ) : HasMellin (ofReal ∘ autocorrelation q) z
    (mellin (ofReal ∘ trapezoid q) z * mellin (ofReal ∘ trapezoid q) (1 - z)) :=
  hasMellin_correlation ⟨(hasMellin_trapezoid hq z).1, rfl⟩ ⟨(hasMellin_trapezoid hq _).1, rfl⟩
theorem differentiable_mellin_autocorrelation :
    Differentiable ℂ (mellin (ofReal ∘ autocorrelation q)) := by
  have integrable (z) : Integrable fun x : ℝ => autocorrelation q x.exp * exp (z * x) := by
    simpa [mellin_comp_exp] using (hasMellin_autocorrelation hq z).1
  rw [funext fun z => (mellin_comp_exp (ofReal ∘ autocorrelation q) z).2]
  exact differentiable_integral_mul_exp measurable_id (fun z _ => integrable z)
    fun z _ => integrable (1 - z)
omit hq in
theorem integral_cpow_ne_zero {a b : ℝ} (pos : 0 < a) (lt : a < b) (hz : 0 < z.re) :
    ∫ t in a..b, (t : ℂ) ^ (z - 1) ≠ 0 := fun zero => by
  have power : (b : ℂ) ^ z = a ^ z := by
    simpa [integral_cpow, hz, ne_zero_of_re_pos hz, sub_eq_zero] using zero
  exact (Real.rpow_lt_rpow pos.le lt hz).ne' <| by
    rw [← norm_cpow_eq_rpow_re_of_pos (pos.trans lt), power, norm_cpow_eq_rpow_re_of_pos pos]
theorem mellin_trapezoid_zero : mellin (ofReal ∘ trapezoid q) 0 = Real.log q := by
  norm_num [(hasMellin_trapezoid hq 0).2, cpow_neg_one, ← ofReal_inv,
    intervalIntegral.integral_ofReal, integral_inv_of_pos one_pos (one_pos.trans hq)]
  ring
theorem integral_trapezoid : ∫ μ in Ioi 0, trapezoid q μ = 2 * ((q - 1) * Real.log 2) := by
  have first : ∫ t in 1..q, (t : ℂ) ^ (1 - 1 : ℂ) = q - 1 := by simp
  have second : ∫ t in (1 / 2 : ℝ)..1, (t : ℂ) ^ (-1 : ℂ) = Real.log 2 := by
    norm_num [cpow_neg_one, ← ofReal_inv, intervalIntegral.integral_ofReal]
  apply ofReal_injective
  calc _ = mellin (ofReal ∘ trapezoid q) 1 := (mellin_ofReal_one _).symm
    _ = 2 * ((q - 1) * Real.log 2) := by rw [(hasMellin_trapezoid hq 1).2, first, second]
    _ = _ := by norm_cast
theorem integral_autocorrelation :
    ∫ y in Ioi 0, autocorrelation q y = (∫ μ in Ioi 0, trapezoid q μ) * Real.log q := by
  have product := (hasMellin_autocorrelation hq 1).2
  rw [sub_self, mellin_trapezoid_zero hq, mellin_ofReal_one, mellin_ofReal_one] at product
  exact_mod_cast product
theorem mellin_trapezoid_ne_zero (hz : z.re ∈ Ioo 0 1) : mellin (ofReal ∘ trapezoid q) z ≠ 0 := by
  have second := integral_cpow_ne_zero (z := 1 - z) one_half_pos one_half_lt_one (by simp [hz.2])
  simpa [(hasMellin_trapezoid hq z).2, integral_cpow_ne_zero one_pos hq hz.1] using second
theorem mellin_autocorrelation_ne_zero (hz : z.re ∈ Ioo 0 1) :
    mellin (ofReal ∘ autocorrelation q) z ≠ 0 :=
  (hasMellin_autocorrelation hq z).2.trans_ne <| mul_ne_zero (mellin_trapezoid_ne_zero hq hz)
    (mellin_trapezoid_ne_zero hq (by simp [hz.1, hz.2]))
theorem re_mellin_autocorrelation_pos (hz : z.re = 1 / 2) :
    0 < (mellin (ofReal ∘ autocorrelation q) z).re := by
  have reflect : 1 - z = conj z := by apply Complex.ext <;> norm_num [hz]
  have conj_eq :
      mellin (ofReal ∘ trapezoid q) (conj z) = conj (mellin (ofReal ∘ trapezoid q) z) := by
    simp [mellin_comp_exp, ← integral_conj, ← exp_conj]
  simpa [(hasMellin_autocorrelation hq z).2, reflect, conj_eq, mul_conj] using
    mellin_trapezoid_ne_zero hq (z := z) (by norm_num [hz])
end Mellin
end

-- Lib.Combinatorics.SurfaceMap.Defs
section
namespace PlaneNet
variable {E V : Type}
abbrev Dart (E : Type) := E × Bool
def Dart.flip (d : Dart E) : Dart E := (d.1, !d.2)
def legDarts (A : Type) (q : ℕ) : List (Dart (Fin q ⊕ A)) := .ofFn fun i => (.inl i, false)
abbrev renameEdges {Λ A A' : Type} (f : A → A') :
    Dart (Λ ⊕ A) → Dart (Λ ⊕ A') := Prod.map (.map id f) id
abbrev dartsOf (k : Multiset (List (Dart E))) : Multiset (Dart E) := k.bind .ofList
open Classical in
structure HasBoundary {α : Type} (σ : α → α) (m o : Multiset α) : Prop where
  nodup : m.Nodup
  eq_filter : o = m.filter (σ · ∉ m)
abbrev IsCombinatorialMap (k : Multiset (List (Dart E))) (out : List (Dart E)) : Prop :=
  HasBoundary Dart.flip (dartsOf k) out
def IsAdjacent (M : V → List (Dart E)) (u v : V) : Prop := ∃ d ∈ M u, d.flip ∈ M v
def HasConnectedClusters {N : Type} (M : V → List (Dart E)) (a : V → N) : Prop :=
  ∀ u v, a u = a v → Relation.ReflTransGen (fun x y => a x = a y ∧ IsAdjacent M x y) u v
section Group
open Pointwise
variable {G : Type} [Group G]
variable (G) in
def normalSubsets : Submonoid (Set G) where
  carrier := {S | ∀ a, ∀ g ∈ S, a * g * a⁻¹ ∈ S}
  one_mem' := by simp
  mul_mem' := by
    rintro S T hS hT a _ ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, hS a s hs, _, hT a t ht, by group⟩
instance : CommMonoid (normalSubsets G) where
  mul_comm :=
    have le (S T : normalSubsets G) : S * T ≤ T * S :=
      Set.mul_subset_iff.2 fun s hs t ht => ⟨_, T.2 s t ht, s, hs, by simp⟩
    fun S T => (le S T).antisymm (le T S)
instance : IsOrderedMonoid (normalSubsets G) where
  mul_le_mul_left _ _ h _ := Set.mul_subset_mul_right h
def conjClass (g : G) : normalSubsets G :=
  ⟨conjugatesOf g, fun a _ hh => hh.trans (isConj_iff.2 ⟨a, rfl⟩)⟩
variable (G) in
def commutators : normalSubsets G := ⟨commutatorSet G, by
  rintro a _ ⟨x, y, rfl⟩
  exact ⟨_, _, (conjugate_commutatorElement ..).symm⟩⟩
end Group
def GenusLE (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) : Prop :=
  ∀ ⦃G : Type⦄ [Group G] ⦃f : Dart E → G⦄, f.Semiconj Dart.flip Inv.inv →
    conjClass (out.map f).prod ≤ (k.map fun l => conjClass (l.map f).prod).prod * commutators G ^ γ
structure IsMapOfGenus (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) :
    Prop extends toIsCombinatorialMap : IsCombinatorialMap k out where
  genusLE : GenusLE k out γ
theorem isMapOfGenus_iff (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) :
    IsMapOfGenus k out γ ↔
    (IsCombinatorialMap k out) ∧
    (GenusLE k out γ) := by
  constructor
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
abbrev IsDisc {A : Type} {q : ℕ} (k : Multiset (List (Dart (Fin q ⊕ A)))) : Prop :=
  IsMapOfGenus k (legDarts A q) 0
end PlaneNet
end

-- Lib.Combinatorics.SurfaceMap.Basic
section
open Finset
open Fintype (card)
namespace PlaneNet
variable {E E' V : Type} {M : V → List (Dart E)} {k : Multiset (List (Dart E))}
  {out : List (Dart E)} {γ : ℕ}
theorem Dart.flip_flip (d : Dart E) : d.flip.flip = d := by simp [Dart.flip]
theorem Dart.eq_or_eq_flip {d d' : Dart E} (h : d'.1 = d.1) : d' = d ∨ d' = d.flip :=
  (Bool.eq_or_eq_not d'.2 d.2).imp (Prod.ext h) (Prod.ext h)
theorem IsAdjacent.symm {u v} (h : IsAdjacent M u v) : IsAdjacent M v u :=
  h.elim fun d ⟨here, there⟩ => ⟨d.flip, there, by rwa [d.flip_flip]⟩
section Excess
variable {α β : Type} {σ : α → α} {τ : β → β} {f : α → β} {m o : Multiset α} {a : α}
open Classical in
noncomputable def excess (σ : α → α) : Multiset α →+ α → ℤ where
  toFun m a := m.count a - (m.map σ).count a
  map_zero' := by ext; simp
  map_add' m o := by ext; simp [add_sub_add_comm]
theorem excess_apply [DecidableEq α] (inv : σ.Involutive) (m a) :
    excess σ m a = m.count a - m.count (σ a) := by
  rw [← m.count_map_eq_count' _ inv.injective (σ a), inv]
  simp only [excess, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr!
theorem excess_flip [DecidableEq (Dart E)] (m) (d : Dart E) :
    excess Dart.flip m d = m.count d - m.count d.flip :=
  excess_apply Dart.flip_flip m d
theorem excess_flip_eq_zero [DecidableEq (Dart E)] {m} {d : Dart E} :
    excess Dart.flip m d = 0 ↔ m.count d.flip = m.count d := by
  rw [excess_flip]
  lia
theorem excess_eq_iff : excess σ m = excess σ o ↔ m + o.map σ = o + m.map σ := by
  classical
  simp only [funext_iff, Multiset.ext, excess, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.count_add, sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, Nat.cast_inj]
theorem excess_map_self (inv : σ.Involutive) (m) : excess σ (m.map σ) = -excess σ m := by
  simp [excess, funext_iff, inv _]
theorem excess_map_eq (comm : f.Semiconj σ τ) (h : excess σ m = excess σ o) :
    excess τ (m.map f) = excess τ (o.map f) := by
  simpa [excess_eq_iff, comm _] using (have eqStep1 := excess_eq_iff.1 h; congr(($eqStep1).map f))
theorem excess_map_eq_iff (comm : f.Semiconj σ τ) (inj : f.Injective) :
    excess τ (m.map f) = excess τ (o.map f) ↔ excess σ m = excess σ o := by
  rw [excess_eq_iff (σ := σ), ← Multiset.map_eq_map inj]
  simp [excess_eq_iff, comm _]
theorem excess_bind_congr {C : Type} {S : Multiset C} {m o : C → Multiset α}
    (h : ∀ c, excess σ (m c) = excess σ (o c)) : excess σ (S.bind m) = excess σ (S.bind o) := by
  induction S using Multiset.induction <;> simp [*]
variable (inv : σ.Involutive)
include inv
theorem mem_or_mem_of_excess_eq (h : excess σ m = excess σ o) (ha : a ∈ m) : σ a ∈ m ∨ a ∈ o := by
  classical
  have counts := congrFun h a
  simp only [excess_apply inv, ← Multiset.count_pos] at counts ha ⊢
  lia
theorem HasBoundary.excess_eq (h : HasBoundary σ m o) : excess σ m = excess σ o := by
  classical
  ext a
  simp only [h.eq_filter, excess_apply inv, Multiset.count_filter,
    Multiset.count_eq_of_nodup h.nodup, inv a]
  by_cases a ∈ m <;> by_cases σ a ∈ m <;> simp [*]
theorem HasBoundary.of_excess_eq (nodup : m.Nodup) (h : excess σ m = excess σ o)
    (reduced : ∀ a ∈ o, σ a ∉ o) : HasBoundary σ m o := by
  classical
  refine ⟨nodup, Multiset.ext.2 fun a => ?_⟩
  have counts := congrFun h a
  simp only [excess_apply inv, Multiset.count_filter, Multiset.count_eq_of_nodup nodup] at counts ⊢
  grind [reduced a, Multiset.count_eq_zero]
omit inv
theorem HasBoundary.mem_out (h : HasBoundary σ m o) (a) : a ∈ o ↔ a ∈ m ∧ σ a ∉ m := by
  simp [h.eq_filter]
theorem HasBoundary.flip_notMem (h : HasBoundary σ m o) {a} (ha : a ∈ o) : σ a ∉ m :=
  ((h.mem_out a).1 ha).2
theorem HasBoundary.le (h : HasBoundary σ m o) : o ≤ m := by
  simp [h.eq_filter]
theorem HasBoundary.nodup_boundary (h : HasBoundary σ m o) : o.Nodup :=
  Multiset.nodup_of_le h.le h.nodup
theorem HasBoundary.map (h : HasBoundary σ m o) (comm : f.Semiconj σ τ) (inj : f.Injective) :
    HasBoundary τ (m.map f) (o.map f) := by
  refine ⟨h.nodup.map inj, ?_⟩
  rw [h.eq_filter, Multiset.filter_map]
  congr 2 with a
  rw [Function.comp, ← comm, Multiset.mem_map_of_injective inj]
end Excess
section Words
open FreeGroup
variable {G : Type} [Group G] {f : Dart E → G} {l m : List (Dart E)}
theorem isReduced_of_flip_notMem (loopless : ∀ d ∈ l, d.flip ∉ l) :
    FreeGroup.IsReduced l :=
  (List.pairwise_of_forall_mem_list fun _ ha b hb edge => (Dart.eq_or_eq_flip edge).elim
    (congrArg _) fun eq => absurd (eq ▸ ha) (loopless b hb)).isChain
theorem exists_semiconj_apply_eq (odd : f.Semiconj Dart.flip Inv.inv) (d t) :
    ∃ g : Dart E → G, g.Semiconj Dart.flip Inv.inv ∧ g d = t ∧
      ∀ l : List (Dart E), d ∉ l ∧ d.flip ∉ l → l.map g = l.map f := by
  classical
  let g (a) := if a = d then t else if a = d.flip then t⁻¹ else f a
  have inverse (a) : g a.flip = (g a)⁻¹ := by grind [odd a, inv_inv, Dart.flip, Dart.flip_flip]
  exact ⟨g, inverse, by simp [g], fun l absent => List.map_congr_left (by grind)⟩
theorem prod_map_mk (l : List (Dart E)) : (l.map (mk [·])).prod = mk l := by
  induction l <;> simp [*, one_eq_mk]
theorem conjClass_le {g : G} {S : normalSubsets G} : conjClass g ≤ S ↔ g ∈ S.1 :=
  ⟨fun h => h (IsConj.refl g), fun h _ conj => (isConj_iff.1 conj).elim fun a eq => eq ▸ S.2 a g h⟩
@[simp] theorem conjClass_one : conjClass (1 : G) = 1 :=
  Subtype.ext (Set.ext fun _ => isConj_one_right)
theorem conjClass_insert_le (a r b : G) :
    conjClass (a * r * b) ≤ conjClass (a * b) * conjClass r :=
  conjClass_le.2 ⟨_, .refl _, _, isConj_iff.2 ⟨b⁻¹, rfl⟩, by group⟩
theorem conjClass_mul_comm (a b : G) : conjClass (a * b) = conjClass (b * a) :=
  Subtype.ext (isConj_iff.2 ⟨b, by group⟩).conjugatesOf_eq
theorem GenusLE.conjClass_mk_le (h : GenusLE k out γ) : conjClass (mk out) ≤
    (k.map fun l => conjClass (mk l)).prod * commutators (FreeGroup E) ^ γ := by
  simpa only [prod_map_mk] using h (f := (mk [·])) fun _ => rfl
theorem conjClass_mul_le (g h : G) : conjClass (g * h) ≤ conjClass g * conjClass h := by
  simpa using conjClass_insert_le g h 1
theorem conjClass_prod_le (l : List G) : conjClass l.prod ≤ (l.map conjClass).prod :=
  l.le_prod_of_submultiplicative conjClass conjClass_one.le conjClass_mul_le
theorem conjClass_mul_conjClass_inv_le (g : G) : conjClass g * conjClass g⁻¹ ≤ commutators G := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, rfl⟩ := isConj_iff.1 hx
  obtain ⟨b, rfl⟩ := isConj_iff.1 hy
  exact ⟨a * g * a⁻¹, b * a⁻¹, by simp only [commutatorElement_def]; group⟩
theorem GenusLE.map (h : GenusLE k out γ) {f : Dart E → Dart E'}
    (comm : f.Semiconj Dart.flip Dart.flip) : GenusLE (k.map (·.map f)) (out.map f) γ := by
  intro G _ g odd
  simpa only [List.map_map, Multiset.map_map, Function.comp_def] using h (comm.trans odd)
open Pointwise in
theorem GenusLE.prod_map_eq {G : Type} [CommGroup G] (h : GenusLE k out γ) {f : Dart E → G}
    (odd : f.Semiconj Dart.flip Inv.inv) : (out.map f).prod = ((dartsOf k).map f).prod := by
  let c : G →* normalSubsets G :=
    ⟨⟨conjClass, conjClass_one⟩, fun g h => by ext; simp [conjClass, conjugatesOf, eq_comm]⟩
  have abelian : commutators G = 1 := by
    ext g
    simp [commutators, commutatorSet, commutatorElement_def, eq_comm]
  have le : c (out.map f).prod ≤ c ((dartsOf k).map f).prod :=
    calc _ ≤ (k.map fun l => c (l.map f).prod).prod * commutators G ^ γ := h odd
      _ = c (k.map fun l => (l.map f).prod).prod := by simp [abelian, map_multiset_prod]
      _ = _ := by simp [Multiset.map_bind]
  exact (isConj_iff_eq.1 (conjClass_le.1 le)).symm
theorem GenusLE.excess_eq (h : GenusLE k out γ) :
    excess Dart.flip (dartsOf k) = excess Dart.flip out := by
  let f (d : Dart E) := Multiplicative.ofAdd (excess Dart.flip {d})
  have odd (d) : f d.flip = (f d)⁻¹ := excess_map_self Dart.flip_flip {d}
  have value (m : Multiset (Dart E)) : (m.map f).prod = .ofAdd (excess Dart.flip m) := by
    induction m using Multiset.induction <;> simp [f, *, ← Multiset.singleton_add]
  exact (value _).symm.trans ((h.prod_map_eq odd).symm.trans (value out))
end Words
def InnerDartsPairUp {Λ A : Type} (k : Multiset (List (Dart (Λ ⊕ A)))) : Prop :=
  ∀ a b, excess Dart.flip (dartsOf k) (.inr a, b) = 0
theorem GenusLE.isMapOfGenus (h : GenusLE k out γ) (once : (dartsOf k).Nodup)
    (reduced : ∀ d ∈ out, d.flip ∉ out) : IsMapOfGenus k out γ where
  toIsCombinatorialMap := .of_excess_eq Dart.flip_flip once h.excess_eq reduced
  genusLE := h
theorem isMapOfGenus_iff_nodup : IsMapOfGenus k out γ ↔
    GenusLE k out γ ∧ (dartsOf k).Nodup ∧ ∀ d ∈ out, d.flip ∉ out :=
  ⟨fun map => ⟨map.genusLE, map.nodup, fun _ leg partner =>
    map.flip_notMem leg (Multiset.mem_of_le map.le partner)⟩,
      fun ⟨h, once, reduced⟩ => h.isMapOfGenus once reduced⟩
theorem GenusLE.isDisc {A : Type} {q} {k} (planar : GenusLE k (legDarts A q) 0)
    (nodup : (dartsOf k).Nodup) : IsDisc k :=
  planar.isMapOfGenus nodup (by simp [legDarts, Dart.flip])
theorem isDisc_legDarts {A : Type} {q} : IsDisc {legDarts A q} :=
  GenusLE.isDisc (by simp [GenusLE]) (by simp [legDarts, List.nodup_ofFn, Function.Injective])
theorem IsMapOfGenus.leg_mem {A : Type} {q} {k : Multiset (List (Dart (Fin q ⊕ A)))}
    (disc : IsDisc k) (i) : (.inl i, false) ∈ dartsOf k :=
  Multiset.mem_of_le disc.le (List.mem_ofFn.2 ⟨i, rfl⟩)
theorem IsMapOfGenus.filter (map : IsMapOfGenus k out γ) {p : Dart E → Prop} [DecidablePred p]
    (closed : ∀ d, p d → p d.flip) : IsMapOfGenus (k.map (·.filter p)) (out.filter p) γ := by
  have legs (d) : d ∈ out ↔ d ∈ dartsOf k ∧ d.flip ∉ dartsOf k := map.mem_out d
  refine GenusLE.isMapOfGenus (fun G _ f odd => ?_) ?_ (by grind)
  ·
    let g (d) := if p d then f d else 1
    have value (l : List (Dart E)) : (l.map g).prod = ((l.filter p).map f).prod := by
      induction l <;> grind [one_mul]
    have inverse (d) : g d.flip = (g d)⁻¹ := by grind [odd d, inv_one, d.flip_flip]
    simpa only [value, Multiset.map_map] using! map.genusLE inverse
  · simpa [Multiset.filter_bind, Multiset.bind_map] using map.nodup.filter p
theorem dartsOf_univ [Fintype V] : dartsOf (univ.1.map M) = ∑ v, .ofList (M v) :=
  Multiset.bind_map ..
theorem eq_of_nodup_dartsOf [Fintype V] (once : (dartsOf (univ.1.map M)).Nodup) (u v d)
    (hu : d ∈ M u) (hv : d ∈ M v) : u = v := by
  rw [dartsOf_univ] at once
  exact by_contra fun ne => Multiset.disjoint_left.1
    ((Multiset.nodup_bind.1 once).2.forall (mem_univ u) (mem_univ v) ne) hu hv
theorem nodup_dartsOf_cons {l} : (dartsOf (l ::ₘ k)).Nodup ↔
    l.Nodup ∧ (dartsOf k).Nodup ∧ ∀ d ∈ l, ∀ m ∈ k, d ∉ m := by
  simp [Multiset.nodup_add, Multiset.disjoint_left, -Prod.forall, -Multiset.nodup_bind]
variable (M) in
noncomputable def vertexOf [Nonempty V] (d : Dart E) : V := Classical.epsilon (d ∈ M ·)
theorem vertexOf_eq [Fintype V] [Nonempty V] {v d} (nodup : (dartsOf (univ.1.map M)).Nodup)
    (hd : d ∈ M v) : vertexOf M d = v :=
  eq_of_nodup_dartsOf nodup _ _ d (Classical.epsilon_spec (p := (d ∈ M ·)) ⟨v, hd⟩) hd
end PlaneNet
end

-- Lib.Combinatorics.SurfaceMap.Contraction
section
open Finset
namespace PlaneNet
variable {E V G : Type} [Group G] {M : V → List (Dart E)} {k p : Multiset (List (Dart E))}
  {out l x y z : List (Dart E)} {d : Dart E} {γ : ℕ}
theorem mem_dartsOf_cons : d ∈ dartsOf (l ::ₘ k) ↔ d ∈ l ∨ d ∈ dartsOf k := by
  simp [-Multiset.mem_bind]
theorem excess_cons_cons_flip {D} : excess Dart.flip (d ::ₘ d.flip ::ₘ D) = excess Dart.flip D := by
  simp [excess_eq_iff, d.flip_flip, Multiset.cons_swap]
theorem nodup_cons_cons_flip {D} :
    (d ::ₘ d.flip ::ₘ D).Nodup ↔ D.Nodup ∧ ∀ a ∈ D, a.1 ≠ d.1 := by
  obtain ⟨e, _ | _⟩ := d <;> simp [Dart.flip] <;> grind
theorem dartsOf_loop {c} :
    dartsOf ((x ++ d :: c :: y) ::ₘ k) = d ::ₘ c ::ₘ dartsOf ((x ++ y) ::ₘ k) := by
  simp [← Multiset.coe_add, ← Multiset.cons_coe]
theorem isMapOfGenus_loop : IsMapOfGenus ((x ++ d :: d.flip :: y) ::ₘ k) out γ ↔
    IsMapOfGenus ((x ++ y) ::ₘ k) out γ ∧ ∀ a ∈ dartsOf ((x ++ y) ::ₘ k), a.1 ≠ d.1 := by
  have genus : GenusLE ((x ++ d :: d.flip :: y) ::ₘ k) out γ ↔ GenusLE ((x ++ y) ::ₘ k) out γ :=
    forall₄_congr fun G _ f odd => by simp [odd d]
  simp only [isMapOfGenus_iff_nodup, genus, dartsOf_loop, nodup_cons_cons_flip]
  tauto
theorem dartsOf_contract {c} : dartsOf ((l ++ d :: z) ::ₘ (x ++ c :: y) ::ₘ k) =
    d ::ₘ c ::ₘ dartsOf ((l ++ (y ++ x) ++ z) ::ₘ k) := by
  simp [← Multiset.coe_add, ← Multiset.cons_coe, add_assoc, add_comm, add_left_comm]
theorem isMapOfGenus_contract : IsMapOfGenus ((l ++ d :: z) ::ₘ (x ++ d.flip :: y) ::ₘ k) out γ ↔
    IsMapOfGenus ((l ++ (y ++ x) ++ z) ::ₘ k) out γ ∧
      ∀ a ∈ dartsOf ((l ++ (y ++ x) ++ z) ::ₘ k), a.1 ≠ d.1 := by
  constructor
  · intro map
    obtain ⟨genus, once, reduced⟩ := isMapOfGenus_iff_nodup.1 map
    rw [dartsOf_contract, nodup_cons_cons_flip] at once
    refine ⟨GenusLE.isMapOfGenus (fun G _ f odd => ?_) once.1 reduced, once.2⟩
    obtain ⟨g, inverse, edge, same⟩ := exists_semiconj_apply_eq odd d ((y ++ x).map f).prod
    have boundary : out.map g = out.map f :=
      same _ (by simp [← Multiset.mem_coe (l := out), map.eq_filter, d.flip_flip])
    have unchanged (w) (hw : w ∈ [l, x, y, z] ∨ w ∈ k) : w.map g = w.map f :=
      same w (by grind [mem_dartsOf_cons, Multiset.mem_bind, Multiset.mem_coe, Dart.flip])
    obtain ⟨value, one⟩ : ((l ++ d :: z).map g).prod = ((l ++ (y ++ x) ++ z).map f).prod ∧
        ((x ++ d.flip :: y).map g).prod = 1 := by
      simp [unchanged, inverse d, edge, mul_assoc]
    have others : (k.map fun w => conjClass (w.map g).prod) =
        k.map fun w => conjClass (w.map f).prod :=
      Multiset.map_congr rfl fun w hw => by rw [unchanged w (.inr hw)]
    simpa only [Multiset.map_cons, Multiset.prod_cons, boundary, value, one, others, conjClass_one,
      one_mul] using genus inverse
  · simp only [isMapOfGenus_iff_nodup, dartsOf_contract, nodup_cons_cons_flip]
    refine fun ⟨⟨genus, once, reduced⟩, absent⟩ => ⟨fun G _ f odd => ?_, ⟨once, absent⟩, reduced⟩
    have insert : conjClass ((l ++ (y ++ x) ++ z).map f).prod ≤
        conjClass ((l ++ d :: z).map f).prod * conjClass ((x ++ d.flip :: y).map f).prod := by
      simpa [odd d, conjClass_mul_comm (x.map f).prod, mul_assoc] using conjClass_insert_le
        ((l ++ [d]).map f).prod ((d.flip :: y ++ x).map f).prod (z.map f).prod
    grw [genus odd, Multiset.map_cons, Multiset.prod_cons, insert]
    simp [mul_assoc]
theorem IsMapOfGenus.eq_of_isReduced (map : IsMapOfGenus {d :: l} (d :: x) 0)
    (reduced : FreeGroup.IsReduced l) : l = x := by
  classical
  obtain ⟨genus, once, legs⟩ := isMapOfGenus_iff_nodup.1 map
  obtain ⟨g, odd, edge, kept⟩ :=
    exists_semiconj_apply_eq (f := (FreeGroup.mk [·])) (fun _ => rfl) d (FreeGroup.mk l)⁻¹
  have vertex : d ∉ l ∧ d.flip ∉ l :=
    ⟨by simp_all, fun mem => map.flip_notMem (.head x) (by simp [mem])⟩
  have rim : d ∉ x ∧ d.flip ∉ x :=
    ⟨(List.nodup_cons.1 map.nodup_boundary).1, fun mem => legs d (.head x) (.tail d mem)⟩
  have one : (FreeGroup.mk l)⁻¹ * FreeGroup.mk x = 1 := by
    simpa [edge, kept l vertex, kept x rim, prod_map_mk, conjClass_le, -FreeGroup.inv_mk] using
      genus odd
  have boundary : FreeGroup.IsReduced x := (isReduced_of_flip_notMem legs).tail
  rw [← reduced.reduce_eq, ← boundary.reduce_eq, FreeGroup.reduce.sound (inv_mul_eq_one.1 one)]
theorem exists_eq_append_cons (mem : d ∈ dartsOf k) : ∃ x y k', k = (x ++ d :: y) ::ₘ k' := by
  obtain ⟨l, hl, there⟩ := Multiset.mem_bind.1 mem
  obtain ⟨x, y, rfl⟩ := List.append_of_mem there
  exact ⟨x, y, Multiset.exists_cons_of_mem hl⟩
theorem dartsOf_rotate : dartsOf ((x ++ y) ::ₘ k) = dartsOf ((y ++ x) ::ₘ k) := by
  simp only [Multiset.cons_bind, ← Multiset.coe_add, add_comm]
theorem isMapOfGenus_rotate :
    IsMapOfGenus ((x ++ y) ::ₘ k) out γ ↔ IsMapOfGenus ((y ++ x) ::ₘ k) out γ := by
  simp only [isMapOfGenus_iff, IsCombinatorialMap, dartsOf_rotate (x := x), GenusLE, Multiset.map_cons, List.map_append,
    List.prod_append, conjClass_mul_comm]
variable (p l) in
def IsReplacedBy : Prop :=
  ∀ k out γ, IsMapOfGenus (p + k) out γ → IsMapOfGenus (l ::ₘ k) out γ
open Classical in
theorem IsMapOfGenus.filter_loops (map : IsMapOfGenus (l ::ₘ k) out γ) :
    IsMapOfGenus (l.filter (·.flip ∉ l) ::ₘ k) out γ := by
  let Open (d : Dart E) := d ∉ l ∨ d.flip ∉ l
  have closed (d) : Open d → Open d.flip := by grind [d.flip_flip]
  have vertex : l.filter Open = l.filter (·.flip ∉ l) :=
    List.filter_congr (by simp +contextual [Open])
  obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 map.nodup
  have kept {w : List (Dart E)} (all : ∀ d ∈ w, Open d) : w.filter Open = w :=
    List.filter_eq_self.2 (by simpa using all)
  have others : k.map (·.filter Open) = k.map id :=
    k.map_congr rfl fun w hw => kept fun d hd => .inl (apart d · w hw hd)
  have boundary : out.filter Open = out :=
    kept fun d leg => .inr fun mem => map.flip_notMem leg (by simpa using .inl mem)
  simpa only [Multiset.map_cons, vertex, others, boundary, k.map_id] using map.filter closed
section
variable {N : Type} [Fintype V] [DecidableEq N] {a : V → N}
theorem HasConnectedClusters.exists_merged (h : HasConnectedClusters M a) (n) :
    let p := (univ.filter (a · = n)).1.map M
    ∃ w, .ofList w = dartsOf p ∧ IsReplacedBy p w := by
  set S := univ.filter (a · = n)
  obtain empty | ⟨r, hr⟩ := S.eq_empty_or_nonempty
  · exact ⟨[], by simp [empty, IsReplacedBy, isMapOfGenus_iff, IsCombinatorialMap, GenusLE]⟩
  let Merges (K : Finset V) :=
    K ⊆ S ∧ ∃ w, .ofList w = dartsOf (K.1.map M) ∧ IsReplacedBy (K.1.map M) w
  obtain ⟨K, root, ⟨part, w, darts, merges⟩, maximal⟩ :=
    Finite.exists_le_maximal (p := Merges) (a := {r}) ⟨by simpa, M r, by simp [IsReplacedBy]⟩
  suffices union : ∀ v, a r = a v → v ∈ K by
    obtain rfl : K = S := part.antisymm fun v hv => union v (by grind)
    exact ⟨w, darts, merges⟩
  refine fun v same => (h r v same).rec (root (by simp)) ?_
  intro u v _ ⟨same, joined⟩ (hu : u ∈ K)
  have member : v ∈ S := by simpa [S, same] using part hu
  by_contra hv
  obtain ⟨d, near, far⟩ := joined
  have mem : d ∈ Multiset.ofList w := by simpa [darts] using ⟨u, hu, near⟩
  obtain ⟨l, z, rfl⟩ := List.append_of_mem mem
  obtain ⟨x, y, eq⟩ := List.append_of_mem far
  have more : Merges (cons v K hv) := by
    refine ⟨cons_subset.2 ⟨member, part⟩, l ++ (y ++ x) ++ d :: d.flip :: z, ?_,
      fun k out γ map => ?_⟩
    · simpa [← darts, eq, add_comm] using dartsOf_loop.trans (dartsOf_contract (k := 0)).symm
    · exact isMapOfGenus_loop.2 (isMapOfGenus_contract.1 (merges _ out γ (by simpa [eq] using map)))
  exact hv (maximal more (subset_cons hv) (mem_cons_self v K))
variable (p out) in
structure ContractsTo : Prop extends toIsCombinatorialMap : IsCombinatorialMap p out where
  replaces : IsReplacedBy p out
theorem HasConnectedClusters.exists_contractsTo (h : HasConnectedClusters M a)
    (once : (dartsOf (univ.1.map M)).Nodup) (n) :
    ∃ out, ContractsTo ((univ.filter (a · = n)).1.map M) out := by
  classical
  obtain ⟨w, darts, merges⟩ := h.exists_merged n
  have part : dartsOf ((univ.filter (a · = n)).1.map M) ≤ dartsOf (univ.1.map M) := by
    simpa only [Multiset.bind_map] using! sum_le_sum_of_subset (subset_univ _)
  refine ⟨w.filter (·.flip ∉ w), ⟨Multiset.nodup_of_le part once, ?_⟩,
    fun k out γ map => (merges k out γ map).filter_loops⟩
  rw [← darts, Multiset.filter_coe]
  exact congrArg _ (List.filter_congr (by simp))
end
theorem IsMapOfGenus.contract {C : Type} {S : Multiset C} {P o}
    (h : ∀ c, IsReplacedBy (P c) (o c))
    (map : IsMapOfGenus (S.bind P) out γ) : IsMapOfGenus (S.map o) out γ := by
  suffices ∀ k, IsMapOfGenus (S.bind P + k) out γ → IsMapOfGenus (S.map o + k) out γ by
    simpa [map] using this 0
  clear map
  induction S using Multiset.induction with
  | empty => exact fun _ => id
  | cons c S ih =>
    intro k map
    have first : IsMapOfGenus (o c ::ₘ (S.bind P + k)) out γ :=
      h c _ out γ (by simpa [add_assoc] using map)
    simpa using ih (o c ::ₘ k) (by simpa using first)
end PlaneNet
end

-- Lib.Combinatorics.SurfaceMap.Run
section
open Classical
namespace PlaneNet
variable {E : Type}
abbrev time (q : ℕ × ℕ) : ℕ := q.1 + q.2
variable (ν : Dart E → ℕ × ℕ)
abbrev IsClosing (d : Dart E) : Prop := ν d = (time (ν d.flip) + 1, 0)
inductive IsRun : ℕ × ℕ → List (Dart E) → ℕ × ℕ → Prop
  | nil {q} : IsRun q [] q
  | jumps {d l r} : time (ν d) < time (ν d.flip) → IsRun (ν d.flip) l r → IsRun (ν d) (d :: l) r
  | closes {d l r n} : IsClosing ν d → IsRun (ν d.flip + (0, n + 2)) l r →
      IsRun ((ν d).1, n) (d :: l) r
def IsStack : ℕ → List (Dart E) → Prop
  | f, [] => f = 0
  | f, d :: s => IsClosing ν d ∧ (ν d).1 = f ∧ IsStack (ν d.flip).1 s
def HasEntry (m : List (Dart E)) : Prop := ∃ x d y p, m = x ++ d :: y ∧
  IsRun ν (ν d.flip) (y ++ x) p ∧ ν d = p + (0, 2) ∧ p.1 ≤ time (ν d.flip)
def AgreeOn (D : Multiset (Dart E)) (ν μ : Dart E → ℕ × ℕ) : Prop :=
  ∀ a ∈ D, ∀ b, ν (a.1, b) = μ (a.1, b)
variable {ν} {q r r' : ℕ × ℕ} {ν' : Dart E → ℕ × ℕ} {l w s t : List (Dart E)} {d : Dart E} {f : ℕ}
@[simp] theorem isRun_nil : IsRun ν q [] r ↔ q = r := by grind [cases IsRun, intro IsRun]
theorem isRun_map {E' : Type} {f : Dart E' → Dart E} (comm : f.Semiconj Dart.flip Dart.flip) {l} :
    IsRun ν q (l.map f) r ↔ IsRun (ν ∘ f) q l r := by
  induction l generalizing q <;> grind [cases IsRun, intro IsRun, comm _]
theorem isRun_congr (same : AgreeOn w ν' ν) : IsRun ν' q w r ↔ IsRun ν q w r := by
  replace same (d) (mem : d ∈ w) : ν' d = ν d ∧ ν' d.flip = ν d.flip := ⟨same d mem _, same d mem _⟩
  induction w generalizing q <;> grind [cases IsRun, intro IsRun]
theorem exists_agreeOn_cons_iff {D} (absent : ∀ a ∈ D, a.1 ≠ d.1) (μ p r) : ∃ μ',
    ∀ ν, AgreeOn (d ::ₘ d.flip ::ₘ D) ν μ' ↔ ν d = p ∧ ν d.flip = r ∧ AgreeOn D ν μ := by
  refine ⟨fun a => if a.1 = d.1 then if a.2 = d.2 then p else r else μ a, fun ν => ?_⟩
  simp +contextual [AgreeOn, Dart.flip, absent, Bool.forall_bool' d.2, and_assoc, -Prod.forall,
    -Bool.forall_bool]
theorem isRun_append : IsRun ν q (l ++ w) r ↔ ∃ p, IsRun ν q l p ∧ IsRun ν p w r := by
  induction l generalizing q <;> grind [cases IsRun, intro IsRun]
theorem isRun_concat_of_isClosing (closes : IsClosing ν d) : IsRun ν q (w ++ [d]) r ↔
    ∃ p, IsRun ν q w p ∧ (ν d).1 = p.1 ∧ r = ν d.flip + (0, p.2 + 2) := by
  rw [isRun_append]
  grind [cases IsRun, intro IsRun]
theorem IsRun.of_concat (h : IsRun ν q (w ++ [d]) r) (jumps : ¬IsClosing ν d) :
    IsRun ν q w (ν d) ∧ time (ν d) < time (ν d.flip) ∧ r = ν d.flip := by
  grind [isRun_append.1 h, cases IsRun]
namespace IsRun
variable (h : IsRun ν q w r)
include h
theorem le : time q ≤ time r := by
  induction h <;> grind [Prod.fst_add, Prod.snd_add]
theorem time_le (mem : d ∈ w) : time (ν d) ≤ time r ∧ time (ν d.flip) ≤ time r := by
  induction h <;> grind [→ IsRun.le, Prod.fst_add, Prod.snd_add]
theorem isClosing_or_lt (mem : d ∈ w) :
    IsClosing ν d ∨ time q ≤ time (ν d) ∧ time (ν d) < time (ν d.flip) := by
  induction h <;> grind [Prod.fst_add, Prod.snd_add]
theorem append_iff : IsRun ν q (w ++ l) r' ↔ IsRun ν r l r' := by
  induction h <;> grind [cases IsRun, intro IsRun]
end IsRun
theorem HasEntry.exists_latest (h : HasEntry ν l) : ∃ d ∈ l, ¬IsClosing ν d ∧
    ∀ a ∈ l, time (ν a) ≤ time (ν d) ∧ time (ν a.flip) < time (ν d) := by
  obtain ⟨x, d, y, p, rfl, run, exit, -⟩ := h
  refine ⟨d, by simp, by simp [exit, Prod.ext_iff], fun a mem => ?_⟩
  have late : time p < time (ν d) := by simp [exit, time]
  obtain rfl | inside : a = d ∨ a ∈ y ++ x := by grind
  · exact ⟨le_rfl, run.le.trans_lt late⟩
  · obtain ⟨own, partner⟩ := run.time_le inside
    lia
theorem IsClosing.not_flip (h : IsClosing ν d) : ¬IsClosing ν d.flip := by grind [d.flip_flip]
namespace IsStack
variable (h : IsStack ν f s)
include h
theorem isClosing_and_le : ∀ d ∈ s, IsClosing ν d ∧ (ν d).1 ≤ f := by
  induction s generalizing f <;> grind [IsStack]
theorem notMem (opens : ¬IsClosing ν d) : d ∉ s := fun mem => opens (h.isClosing_and_le d mem).1
theorem eq_of_face_injective (h' : IsStack ν f t)
    (same : ∀ a ∈ s, ∀ b ∈ t, (ν a).1 = (ν b).1 → a = b) : s = t := by
  induction s generalizing f t <;> cases t <;> grind [IsStack]
end IsStack
theorem isStack_ofFn {n : ℕ} {a : Fin n → Dart E}
    (states : ∀ i, IsClosing ν (a i) ∧ ν (a i).flip = (n - i.succ, 0)) : IsStack ν n (.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨closing, partner⟩ := states 0
    have rest : IsStack ν n (.ofFn fun i => a i.succ) := ih fun i => by simpa using states i.succ
    rw [List.ofFn_succ]
    exact ⟨closing, by simp [show ν (a 0) = _ from closing, partner], by simpa [partner] using rest⟩
end PlaneNet
end

-- Lib.Combinatorics.SurfaceMap.Tour
section
open Classical
namespace PlaneNet
variable {E : Type} {e : ℕ} {ν : Dart (Fin (e + 1) ⊕ E) → ℕ × ℕ} {a d : Dart (Fin (e + 1) ⊕ E)}
  {w x y : List (Dart (Fin (e + 1) ⊕ E))} {k : Multiset (List (Dart (Fin (e + 1) ⊕ E)))}
  {p r : ℕ × ℕ} {t : List (Dart (Fin (e + 1) ⊕ E))}
def certifiedState (c : Dart E → ℕ × ℕ) : Dart (Fin (e + 1) ⊕ E) → ℕ × ℕ
  | (.inl i, b) => (if b then e - i else e - i + 1, 0)
  | (.inr a, b) => c (a, b)
variable (ν) in
abbrev HasLegStates : Prop := ∀ i b, ν (.inl i, b) = certifiedState (E := E) 0 (.inl i, b)
theorem HasLegStates.isStack (legs : HasLegStates ν) : IsStack ν (e + 1) (legDarts E (e + 1)) :=
  isStack_ofFn fun i => by simp [IsClosing, legs i, certifiedState, Dart.flip]
@[simp] theorem excess_legDarts_inr (a b) :
    excess Dart.flip (.ofList (legDarts E (e + 1))) (.inr a, b) = 0 := by
  simp [excess_flip, legDarts, Dart.flip, -List.ofFn_succ]
variable (ν w k r t) in
structure IsCertified : Prop where
  legs : HasLegStates ν
  run : IsRun ν (e + 1, 0) w r
  last : IsStack ν r.1 t
  entered : ∀ m ∈ k, HasEntry ν m
  pair : InnerDartsPairUp ((w ++ t) ::ₘ k)
variable (ν w k r t) in
theorem isCertified_iff :
    IsCertified ν w k r t ↔
    (HasLegStates ν) ∧
    (IsRun ν (e + 1, 0) w r) ∧
    (IsStack ν r.1 t) ∧
    (∀ m ∈ k, HasEntry ν m) ∧
    (InnerDartsPairUp ((w ++ t) ::ₘ k)) := by
  constructor
  · rintro ⟨hf0, hf1, hf2, hf3, hf4⟩
    exact ⟨hf0, hf1, hf2, hf3, hf4⟩
  · rintro ⟨hf0, hf1, hf2, hf3, hf4⟩
    exact ⟨hf0, hf1, hf2, hf3, hf4⟩
namespace IsCertified
section
variable (h : IsCertified ν w k r t)
include h
theorem leg_or_flip_mem (mem : a ∈ dartsOf ((w ++ t) ::ₘ k)) (partner : ¬IsClosing ν a.flip) :
    a ∈ legDarts E (e + 1) ∨ a.flip ∈ w ∨ a.flip ∈ dartsOf k := by
  obtain ⟨i | a, b⟩ := a
  ·
    cases b
    · exact .inl (List.mem_ofFn.2 ⟨i, rfl⟩)
    · exact absurd (List.mem_ofFn.2 ⟨i, rfl⟩) (h.legs.isStack.notMem partner)
  ·
    rw [← Multiset.count_pos, ← excess_flip_eq_zero.1 (h.pair a b), Multiset.count_pos] at mem
    exact .inr (by simpa [h.last.notMem partner, -Multiset.mem_bind] using mem)
theorem exists_mem_time_le (ne : k ≠ 0) : ∃ d ∈ w, ∀ a ∈ dartsOf k,
    time (ν a) ≤ time (ν d.flip) ∧ time (ν a.flip) < time (ν d.flip) := by
  choose! entry mem own late using fun m hm => (h.entered m hm).exists_latest
  obtain ⟨m, hm, latest⟩ := k.exists_max_image (time <| ν <| entry ·) ne
  set d := entry m
  have earlier : ∀ a ∈ dartsOf k, time (ν a) ≤ time (ν d) ∧ time (ν a.flip) < time (ν d) := by
    intro a ha
    obtain ⟨l, hl, there⟩ := Multiset.mem_bind.1 ha
    grw [← latest l hl]
    exact late l hl a there
  have near : d ∈ dartsOf k := Multiset.mem_bind.2 ⟨m, hm, mem m hm⟩
  obtain leg | root | far := h.leg_or_flip_mem (mem_dartsOf_cons.2 (.inr near))
    (by grind [earlier d near, d.flip_flip])
  · exact absurd leg (h.legs.isStack.notMem (own m hm))
  · exact ⟨d.flip, root, by rwa [d.flip_flip]⟩
  · simpa [d.flip_flip] using earlier _ far
theorem time_le (mem : a ∈ dartsOf ((w ++ t) ::ₘ k)) : ∀ b, time (ν (a.1, b)) ≤ time r := by
  suffices time (ν a) ≤ time r ∧ time (ν a.flip) ≤ time r from (Bool.forall_bool' a.2).2 this
  obtain (mem | mem) | mem : (a ∈ w ∨ a ∈ t) ∨ a ∈ dartsOf k := by
    simpa [-Multiset.mem_bind] using mem
  ·
    exact h.run.time_le mem
  ·
    obtain ⟨closing : ν a = (time (ν a.flip) + 1, 0), face : (ν a).1 ≤ r.1⟩ :=
      h.last.isClosing_and_le a mem
    grind
  ·
    obtain ⟨c, root, later⟩ := h.exists_mem_time_le fun eq => by simp [eq] at mem
    grw [← (h.run.time_le root).2]
    exact (later a mem).imp_right le_of_lt
theorem edge_ne_of_time_lt (late : time r < time (ν d.flip)) :
    ∀ a ∈ dartsOf ((w ++ t) ::ₘ k), a.1 ≠ d.1 :=
  fun _ mem edge => late.not_ge (by simpa only [edge] using! h.time_le mem !d.2)
end
theorem exists_eq_cons_of_time_lt (h : IsCertified ν (w ++ x) k r t) (run : IsRun ν (e + 1, 0) w p)
    (late : time p < r.1) : ∃ a s, t = a :: s ∧ a.flip ∈ dartsOf (x ::ₘ k) := by
  obtain _ | ⟨a, s⟩ := t
  · cases late.trans_eq h.last
  obtain ⟨closing, face, -⟩ := h.last
  have inner : a ∉ legDarts E (e + 1) := fun leg => late.not_ge <|
    calc r.1 = (ν a).1 := face.symm
      _ ≤ e + 1 := (h.legs.isStack.isClosing_and_le a leg).2
      _ ≤ _ := run.le
  have root : a.flip ∉ w := fun mem => late.not_ge <|
    calc r.1 ≤ time (ν a.flip.flip) := by simp [← face, a.flip_flip]
      _ ≤ _ := (run.time_le mem).2
  have far := h.leg_or_flip_mem (a := a) (by simp) closing.not_flip
  exact ⟨a, s, rfl, by simpa [inner, root, -Multiset.mem_bind] using far⟩
variable (h : IsCertified ν (w ++ [d]) k r t)
include h
theorem exists_stack_eq_cons (opens : IsClosing ν d.flip) : ∃ s, t = d.flip :: s := by
  obtain ⟨run, -, rfl⟩ := h.run.of_concat (·.not_flip opens)
  have new : time (ν d) < (ν d.flip).1 := by grind [d.flip_flip]
  obtain ⟨b, s, rfl, far⟩ := h.exists_eq_cons_of_time_lt run new
  obtain rfl | far : b.flip = d ∨ b.flip ∈ dartsOf k := by simpa [-Multiset.mem_bind] using far
  · exact ⟨s, by rw [b.flip_flip]⟩
  have last : ν b.flip.flip = ν d.flip := by grind [h.last, IsStack, b.flip_flip]
  obtain ⟨c, root, later⟩ := h.exists_mem_time_le fun eq => by simp [eq] at far
  exact absurd ((later _ far).2.trans_le (h.run.time_le root).2) (by simp [last])
theorem flip_mem_dartsOf (jumps : ¬IsClosing ν d) (skips : ¬IsClosing ν d.flip) :
    d.flip ∈ dartsOf k := by
  obtain leg | near | far := h.leg_or_flip_mem (a := d) (by simp) skips
  · exact absurd leg (h.legs.isStack.notMem jumps)
  ·
    grind [h.run.isClosing_or_lt near, h.run.of_concat jumps, d.flip_flip]
  · exact far
end IsCertified
theorem isCertified_nil : IsCertified ν [] k r t ↔
    k = 0 ∧ t = legDarts E (e + 1) ∧ r = (e + 1, 0) ∧ HasLegStates ν := by
  refine ⟨fun h => ?_, ?_⟩
  ·
    obtain rfl : k = 0 := by_contra fun ne => by simpa using h.exists_mem_time_le ne
    obtain rfl := isRun_nil.1 h.run
    have legs : t ⊆ legDarts E (e + 1) := fun a mem => by
      simpa using h.leg_or_flip_mem (a := a) (by simpa) (h.last.isClosing_and_le a mem).1.not_flip
    have faces : ∀ a ∈ legDarts E (e + 1), ∀ b ∈ legDarts E (e + 1), (ν a).1 = (ν b).1 → a = b := by
      simp only [legDarts, List.forall_mem_ofFn_iff, h.legs _, certifiedState]
      grind
    exact ⟨rfl, h.last.eq_of_face_injective h.legs.isStack fun a mem => faces a (legs mem), rfl,
      h.legs⟩
  · rintro ⟨rfl, rfl, rfl, legs⟩
    exact ⟨legs, .nil, legs.isStack, by simp, by simp [InnerDartsPairUp]⟩
theorem isCertified_closes : IsCertified ν (w ++ [d]) k r t ∧ IsClosing ν d ↔
    ∃ p, IsCertified ν w k p (d :: t) ∧ r = ν d.flip + (0, p.2 + 2) := by
  simp only [isCertified_iff, IsStack, ← w.append_cons]
  constructor
  · rintro ⟨⟨legs, whole, last, others⟩, closes⟩
    obtain ⟨p, run, face, rfl⟩ := (isRun_concat_of_isClosing closes).1 whole
    exact ⟨p, ⟨legs, run, ⟨closes, face, last⟩, others⟩, rfl⟩
  · rintro ⟨p, ⟨legs, run, ⟨closes, face, last⟩, others⟩, rfl⟩
    exact ⟨⟨legs, (isRun_concat_of_isClosing closes).2 ⟨p, run, face, rfl⟩, last, others⟩, closes⟩
theorem isCertified_opens : IsCertified ν (w ++ [d]) k r (d.flip :: t) ↔
    IsCertified ν w k (ν d) t ∧ ν d.flip = (time (ν d) + 1, 0) ∧ r = ν d.flip := by
  simp only [isCertified_iff, IsStack, ← w.append_cons, InnerDartsPairUp, dartsOf_loop,
    excess_cons_cons_flip, IsClosing, d.flip_flip]
  constructor
  · rintro ⟨legs, whole, ⟨new, -, last⟩, others⟩
    obtain ⟨run, -, rfl⟩ := whole.of_concat (by grind)
    exact ⟨⟨legs, run, last, others⟩, new, rfl⟩
  · rintro ⟨⟨legs, run, last, others⟩, new, rfl⟩
    exact ⟨legs, run.append_iff.2 (.jumps (by simp [new, time]) .nil), ⟨new, rfl, last⟩, others⟩
theorem isCertified_enters : IsCertified ν (w ++ [d]) ((x ++ d.flip :: y) ::ₘ k) r t ∧
    ¬IsClosing ν d ∧ ¬IsClosing ν d.flip ↔ ∃ p, IsCertified ν (w ++ (y ++ x)) k p t ∧
      IsRun ν (e + 1, 0) w (ν d) ∧ ν d.flip = p + (0, 2) ∧ p.1 ≤ time (ν d) ∧ r = ν d.flip := by
  have pairs : InnerDartsPairUp ((w ++ [d] ++ t) ::ₘ (x ++ d.flip :: y) ::ₘ k) ↔
      InnerDartsPairUp ((w ++ (y ++ x) ++ t) ::ₘ k) := by
    simp only [InnerDartsPairUp, ← w.append_cons, dartsOf_contract, excess_cons_cons_flip]
  constructor
  · rintro ⟨h, jumps, skips⟩
    obtain ⟨run, early, rfl⟩ := h.run.of_concat jumps
    obtain ⟨⟨x', c, y', p, eq, inside, exit, old⟩, entered⟩ := Multiset.forall_mem_cons.1 h.entered
    have other : d.flip ∉ y' ++ x' := fun mem => by grind [inside.isClosing_or_lt mem, d.flip_flip]
    rw [List.mem_append, not_or] at other
    obtain ⟨rfl, rfl, rfl⟩ := (List.append_cons_inj_of_notMem other.2 other.1).1 eq.symm
    rw [d.flip_flip] at inside old
    have last : IsStack ν p.1 t := by simpa [exit] using h.last
    exact ⟨p, ⟨h.legs, run.append_iff.2 inside, last, entered, pairs.1 h.pair⟩, run, exit, old, rfl⟩
  · rintro ⟨p, h, run, exit, old, rfl⟩
    have inside : IsRun ν (ν d) (y ++ x) p := run.append_iff.1 h.run
    have entry : HasEntry ν (x ++ d.flip :: y) := ⟨x, _, y, p, rfl, by simp [d.flip_flip, *]⟩
    have late : time (ν d) + 2 ≤ time (ν d.flip) := by
      simpa [exit, time, ← add_assoc] using inside.le
    exact ⟨⟨h.legs, run.append_iff.2 (.jumps (by lia) .nil), by simpa [exit] using h.last,
      Multiset.forall_mem_cons.2 ⟨entry, h.entered⟩, pairs.2 h.pair⟩, by grind [d.flip_flip]⟩
theorem IsCertified.isDisc_and_notMem (h : IsCertified ν w k r t) :
    IsDisc ((w ++ t) ::ₘ k) ∧ ∀ a ∈ t, a.flip ∉ dartsOf k := by
  induction k using Multiset.strongInductionOn generalizing w r t with | _ k fewer
  induction w using List.reverseRecOn generalizing r t with
  | nil =>
    obtain ⟨rfl, rfl, -⟩ := isCertified_nil.1 h
    exact ⟨isDisc_legDarts, by simp⟩
  | append_singleton w d ih => ?_
  rw [← List.append_cons]
  by_cases closes : IsClosing ν d
  ·
    obtain ⟨p, before, -⟩ := isCertified_closes.1 ⟨h, closes⟩
    exact (ih before).imp_right fun apart a mem => apart a (.tail _ mem)
  obtain ⟨run, early, -⟩ := h.run.of_concat closes
  by_cases opens : IsClosing ν d.flip
  ·
    obtain ⟨s, rfl⟩ := h.exists_stack_eq_cons opens
    obtain ⟨before, -⟩ := isCertified_opens.1 h
    obtain ⟨planar, apart⟩ := ih before
    have absent := before.edge_ne_of_time_lt early
    exact ⟨isMapOfGenus_loop.2 ⟨planar, absent⟩, List.forall_mem_cons.2
      ⟨fun far => absent _ (mem_dartsOf_cons.2 (.inr far)) rfl, apart⟩⟩
  obtain ⟨x, y, k, rfl⟩ := exists_eq_append_cons (h.flip_mem_dartsOf closes opens)
  obtain ⟨p, before, -, exit, old, -⟩ := isCertified_enters.1 ⟨h, closes, opens⟩
  obtain ⟨planar, apart⟩ := fewer k (k.lt_cons_self _) before
  have absent := before.edge_ne_of_time_lt (d := d) (by simp [exit, time])
  refine ⟨isMapOfGenus_contract.2 ⟨planar, absent⟩, fun a mem => ?_⟩
  obtain ⟨closing, face⟩ := before.last.isClosing_and_le a mem
  have opened : time (ν a.flip) < time (ν d) := by grind
  have outside : a.flip ∉ y ++ x := fun far => opened.not_ge
    (((run.append_iff.1 before.run).isClosing_or_lt far).resolve_left closing.not_flip).1
  grind [apart a mem, mem_dartsOf_cons]
theorem IsCertified.not_isClosing (h : IsCertified ν (w ++ [d]) k r t)
    (far : d.flip ∈ dartsOf k) : ¬IsClosing ν d ∧ ¬IsClosing ν d.flip := by
  refine ⟨fun closes => ?_, fun opens => ?_⟩
  · obtain ⟨p, before, -⟩ := isCertified_closes.1 ⟨h, closes⟩
    exact before.isDisc_and_notMem.2 d (.head _) far
  · obtain ⟨s, rfl⟩ := h.exists_stack_eq_cons opens
    obtain ⟨m, hm, there⟩ := Multiset.mem_bind.1 far
    exact (nodup_dartsOf_cons.1 h.isDisc_and_notMem.1.nodup).2.2 _ (by simp) m hm there
variable (w k t) in
def HasUniqueCertificate : Prop :=
  ∃ μ p, time p = (dartsOf (w ::ₘ k)).card + e + 1 ∧
    ∀ ν r, IsCertified ν w k r t ↔ r = p ∧ AgreeOn (dartsOf ((w ++ t) ::ₘ k)) ν μ
namespace HasUniqueCertificate
theorem nil : HasUniqueCertificate [] 0 (legDarts E (e + 1)) :=
  ⟨certifiedState 0, (e + 1, 0), by simp, by
    simp [isCertified_nil, AgreeOn, legDarts, HasLegStates, -List.ofFn_succ]⟩
theorem concat_of_closes (h : HasUniqueCertificate w k (d :: t)) (near : d.flip ∉ dartsOf k)
    (top : ¬∃ s, t = d.flip :: s) : HasUniqueCertificate (w ++ [d]) k t := by
  obtain ⟨μ, p, size, unique⟩ := h
  obtain ⟨closing, face, -⟩ := ((unique μ p).2 (by simp [AgreeOn])).last
  let p' := μ d.flip + (0, p.2 + 2)
  have tick : time p' = time p + 1 := by grind [Prod.fst_add, Prod.snd_add]
  refine ⟨μ, p', by simp +arith [tick, size], fun ν r => ?_⟩
  have closes (h : IsCertified ν (w ++ [d]) k r t) : IsClosing ν d :=
    by_contra fun jumps => near (h.flip_mem_dartsOf jumps (mt h.exists_stack_eq_cons top))
  rw [← List.append_cons]
  calc IsCertified ν (w ++ [d]) k r t
    _ ↔ ∃ p, IsCertified ν w k p (d :: t) ∧ r = ν d.flip + (0, p.2 + 2) := by
        rw [← isCertified_closes, and_iff_left_of_imp closes]
    _ ↔ r = ν d.flip + (0, p.2 + 2) ∧ AgreeOn (dartsOf ((w ++ d :: t) ::ₘ k)) ν μ := by
        simp only [unique, and_assoc, exists_eq_left, and_comm]
    _ ↔ _ := and_congr_left fun same => by rw [show ν d.flip = μ d.flip from same d (by simp) _]
theorem concat_of_opens (h : HasUniqueCertificate w k t)
    (absent : ∀ a ∈ dartsOf ((w ++ t) ::ₘ k), a.1 ≠ d.1) :
    HasUniqueCertificate (w ++ [d]) k (d.flip :: t) := by
  obtain ⟨μ, p, size, unique⟩ := h
  obtain ⟨μ', agree⟩ := exists_agreeOn_cons_iff absent μ p (time p + 1, 0)
  refine ⟨μ', (time p + 1, 0), by simp +arith [size], fun ν r => ?_⟩
  rw [← List.append_cons, dartsOf_loop, agree]
  calc
    _ ↔ (ν d = p ∧ AgreeOn _ ν μ) ∧ ν d.flip = (time (ν d) + 1, 0) ∧ r = ν d.flip := by
        rw [isCertified_opens, unique]
    _ ↔ _ := by grind
theorem concat_of_enters (h : HasUniqueCertificate (w ++ (y ++ x)) k t)
    (absent : ∀ a ∈ dartsOf ((w ++ (y ++ x) ++ t) ::ₘ k), a.1 ≠ d.1)
    (fresh : ∀ a ∈ t, a.flip ∉ dartsOf ((x ++ d.flip :: y) ::ₘ k)) :
    HasUniqueCertificate (w ++ [d]) ((x ++ d.flip :: y) ::ₘ k) t := by
  obtain ⟨μ, p, size, unique⟩ := h
  have certified := (unique μ p).2 (by simp [AgreeOn])
  obtain ⟨o, run, -⟩ := isRun_append.1 certified.run
  have old : p.1 ≤ time o := not_lt.1 fun late => by
    obtain ⟨a, s, rfl, far⟩ := certified.exists_eq_cons_of_time_lt run late
    grind [fresh a, mem_dartsOf_cons]
  have tick : time (p + (0, 2)) = time p + 2 := (add_assoc ..).symm
  obtain ⟨μ', agree⟩ := exists_agreeOn_cons_iff absent μ o (p + (0, 2))
  refine ⟨μ', p + (0, 2), by simp +arith [tick, size], fun ν r => ?_⟩
  rw [← List.append_cons, dartsOf_contract, agree]
  set D := dartsOf ((w ++ (y ++ x) ++ t) ::ₘ k)
  show _ ↔ r = p + (0, 2) ∧ ν d = o ∧ ν d.flip = p + (0, 2) ∧ AgreeOn D ν μ
  have reaches (same : AgreeOn D ν μ) : IsRun ν (e + 1, 0) w (ν d) ↔ o = ν d := by
    rw [isRun_congr fun a (mem : a ∈ w) => same a (by simp [D, mem]), ← w.append_nil,
      run.append_iff, isRun_nil]
  constructor
  ·
    intro h
    obtain ⟨p', before, start, exit, -, rfl⟩ := isCertified_enters.1 ⟨h, h.not_isClosing (by simp)⟩
    obtain ⟨rfl, same⟩ : p' = p ∧ AgreeOn D ν μ := (unique ..).1 before
    exact ⟨exit, ((reaches same).1 start).symm, exit, same⟩
  ·
    rintro ⟨rfl, rfl, exit, same⟩
    have before : IsCertified ν (w ++ (y ++ x)) k p t := (unique ..).2 ⟨rfl, same⟩
    exact (isCertified_enters.2 ⟨p, before, (reaches same).2 rfl, exit, old, exit.symm⟩).1
theorem exists_time_le (h : HasUniqueCertificate w k t) :
    ∃ c p, (∀ d, time (c d) ≤ (dartsOf (w ::ₘ k)).card + e + 1) ∧ ∀ ν r, IsCertified ν w k r t ↔
      r = p ∧ AgreeOn (dartsOf ((w ++ t) ::ₘ k)) ν (certifiedState c) := by
  obtain ⟨μ, p, size, unique⟩ := h
  have certified := (unique μ p).2 (by simp [AgreeOn])
  let c := fun (a, b) => if time (μ (.inr a, b)) ≤ time p then μ (.inr a, b) else (0, 0)
  have small (d) : time (c d) ≤ time p := by grind
  have kept : AgreeOn (dartsOf ((w ++ t) ::ₘ k)) (certifiedState c) μ := by
    rintro ⟨i | a, _⟩ mem b
    · exact (certified.legs i b).symm
    · exact ite_eq_left (certified.time_le mem b)
  refine ⟨c, p, size ▸ small, fun ν r => (unique ν r).trans (and_congr_right' ?_)⟩
  exact forall₂_congr fun a mem => by simp only [kept a mem]
end HasUniqueCertificate
theorem IsMapOfGenus.hasUniqueCertificate (planar : IsDisc (((.inl 0, false) :: w ++ t) ::ₘ k))
    (reduced : FreeGroup.IsReduced t) (fresh : ∀ a ∈ t, a.flip ∉ dartsOf k)
    (connected : ∀ S ≤ k, InnerDartsPairUp S → S = 0) :
    HasUniqueCertificate ((.inl 0, false) :: w) k t := by
  induction k using Multiset.strongInductionOn generalizing w t with | _ k fewer
  induction w using List.reverseRecOn generalizing t with
  | nil =>
    obtain rfl : k = 0 := connected k le_rfl fun a b => by
      have total := congrFun planar.genusLE.excess_eq (.inr a, b)
      rw [excess_legDarts_inr, excess_flip] at total
      simp only [excess_flip, Multiset.cons_bind, Multiset.count_add, Multiset.coe_count] at total ⊢
      grind [fresh (.inr a, b), fresh (.inr a, !b), Dart.flip, Multiset.count_eq_zero,
        List.count_eq_zero]
    have legs : (.inl 0, false) :: t = legDarts E (e + 1) := by
      simp only [IsDisc, legDarts, List.ofFn_succ] at planar ⊢
      rw [planar.eq_of_isReduced (l := t) reduced]
    have start : HasUniqueCertificate [] 0 ((.inl 0, false) :: t) := legs ▸ .nil
    exact start.concat_of_closes (by simp) fun ⟨s, eq⟩ =>
      planar.flip_notMem (a := (.inl 0, false)) (by simp [legDarts]) (by simp [eq])
  | append_singleton w d ih => ?_
  rw [← List.cons_append, ← List.append_cons] at planar
  by_cases far : d.flip ∈ dartsOf k
  ·
    obtain ⟨x, y, k, rfl⟩ := exists_eq_append_cons far
    obtain ⟨smaller, absent⟩ := isMapOfGenus_contract.1 planar
    have before : HasUniqueCertificate ((.inl 0, false) :: w ++ (y ++ x)) k t :=
      fewer k (k.lt_cons_self _) smaller reduced
        (fun a mem near => fresh a mem (mem_dartsOf_cons.2 (.inr near)))
        fun S le => connected S (le.trans (k.le_cons_self _))
    exact before.concat_of_enters absent fresh
  by_cases top : ∃ s, t = d.flip :: s
  ·
    obtain ⟨s, rfl⟩ := top
    obtain ⟨smaller, absent⟩ := isMapOfGenus_loop.1 planar
    exact (ih smaller reduced.tail (List.forall_mem_cons.1 fresh).2).concat_of_opens absent
  ·
    have longer : FreeGroup.IsReduced (d :: t) := reduced.cons fun b hb edge => by
      obtain rfl | rfl := Dart.eq_or_eq_flip edge.symm
      exacts [rfl, absurd (List.head?_eq_some_iff.1 hb) top]
    exact (ih planar longer (List.forall_mem_cons.2 ⟨far, fresh⟩)).concat_of_closes far top
end PlaneNet
end

-- New.Seed.PlaneGraphs.Discs
section
open Finset Classical
open Fintype (card)
namespace PlaneNet
variable {E H A : Type} {e : ℕ}
theorem card_dartsOf_le {M : H → List (Dart E)} (deg : ∀ h, (M h).length ≤ 4) (m : Multiset H) :
    (dartsOf (m.map M)).card ≤ 4 * m.card := by
  simpa [mul_comm] using! Multiset.sum_le_card_nsmul (m.map (M · |>.length)) 4 (by simp [deg])
theorem nodup_of_nodup_dartsOf {M : H → List (Dart E)} (ne : ∀ h, M h ≠ []) {m : Multiset H}
    (once : (dartsOf (m.map M)).Nodup) : m.Nodup := by
  refine Multiset.nodup_iff_ne_cons_cons.2 fun s rest twice => ?_
  have mem := List.head_mem (ne s)
  rw [twice, Multiset.map_cons] at once
  obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 once
  exact apart _ mem _ (by simp) mem
variable {k : Multiset (List (Dart (Fin (e + 1) ⊕ A)))}
variable (k) in
structure ClosesInside : Prop where
  inner : InnerDartsPairUp k
  leg : excess Dart.flip (dartsOf k) (.inl 0, false) ≤ 1
  ne_zero : k ≠ 0
variable (k) in
theorem closesInside_iff :
    ClosesInside k ↔
    (InnerDartsPairUp k) ∧
    (excess Dart.flip (dartsOf k) (.inl 0, false) ≤ 1) ∧
    (k ≠ 0) := by
  constructor
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
theorem closesInside_of_eq_one (inner : InnerDartsPairUp k)
    (once : excess Dart.flip (dartsOf k) (.inl 0, false) = 1) : ClosesInside k :=
  ⟨inner, once.le, fun empty => by simp [empty] at once⟩
def FormsDiscs (M : H → List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  ∀ m : Multiset H, ClosesInside (m.map M) → IsDisc (m.map M)
theorem FormsDiscs.eq_zero {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) {S}
    (members : ∀ l ∈ S, l ∈ Set.range M) (inner : InnerDartsPairUp S)
    (rootless : (.inl 0, false) ∉ dartsOf S) : S = 0 := by
  have leg : excess Dart.flip (dartsOf S) (.inl 0, false) ≤ 1 := by
    rw [excess_flip, Multiset.count_eq_zero.2 rootless]
    lia
  have : CanLift _ H M (· ∈ Set.range M) := ⟨fun _ => id⟩
  lift S to Multiset H using members
  exact by_contra fun ne => rootless ((h S ⟨inner, leg, ne⟩).leg_mem 0)
theorem FormsDiscs.ne_nil {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) (v) :
    M v ≠ [] := fun empty => by
  simpa [InnerDartsPairUp, empty] using h.eq_zero (S := {M v}) (by simp)
theorem FormsDiscs.comp {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) {H' : Type} {M'}
    (g : H' → H) (eq : ∀ h, M' h = M (g h)) : FormsDiscs M' := by
  obtain rfl := funext eq
  exact fun m => by simpa using h (m.map g)
theorem formsDiscs_legDarts : FormsDiscs fun _ : Unit => legDarts Empty (e + 1) := by
  rintro m ⟨-, once, ne⟩
  have count : excess Dart.flip (dartsOf (m.map fun _ => legDarts Empty (e + 1))) (.inl 0, false) =
      m.card := by
    simp [Multiset.bind, Multiset.join, excess_flip, legDarts, Dart.flip, List.ofFn_succ]
  have some : 0 < m.card := Multiset.card_pos.2 (mt Multiset.map_eq_zero.2 ne)
  have one : m.card = 1 := by lia
  simpa [one] using isDisc_legDarts
end PlaneNet
end

-- New.Seed.PlaneGraphs.PlanarityCertificate
section
open Finset Classical
namespace PlaneNet
variable {A V : Type} {e : ℕ} {c : Dart A → ℕ × ℕ}
variable (c) in
def PassesPlanarityTest (l : List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  (.inl 0, true) ∉ l ∧
    if (.inl 0, false) ∈ l then
      ∃ x y n, l = x ++ (.inl 0, false) :: y ∧
        IsRun (certifiedState c) (e + 1, 0) ((.inl 0, false) :: (y ++ x)) (0, n)
    else HasEntry (certifiedState c) l
variable {M : V → List (Dart (Fin (e + 1) ⊕ A))}
  {k : Multiset (List (Dart (Fin (e + 1) ⊕ A)))}
  {l x y : List (Dart (Fin (e + 1) ⊕ A))} {K : Multiset V}
theorem passes_map {A' : Type} {w : A → A'} {c : Dart A' → ℕ × ℕ} :
    PassesPlanarityTest c (l.map (renameEdges w)) ↔ PassesPlanarityTest (c ∘ Prod.map w id) l := by
  let f := renameEdges (Λ := Fin (e + 1)) w
  have states : certifiedState (c ∘ Prod.map w id) = certifiedState c ∘ f := by
    ext1 ⟨_ | _, _⟩ <;> rfl
  have comm : f.Semiconj Dart.flip Dart.flip := fun _ => rfl
  have leg (d b) : f d = (.inl 0, b) ↔ d = (.inl 0, b) := by obtain ⟨_ | _, _⟩ := d <;> simp [f]
  have entry : HasEntry (certifiedState c) (l.map f) ↔ HasEntry (certifiedState c ∘ f) l := by
    simp [HasEntry, List.map_eq_append_iff, List.map_eq_cons_iff, ← isRun_map comm, comm _,
      -Prod.exists]
  change PassesPlanarityTest c (l.map f) ↔ _
  simp [PassesPlanarityTest, entry, states, ← isRun_map comm, List.map_eq_append_iff,
    List.map_eq_cons_iff, leg, (leg _ _).2 rfl, -Prod.exists]
theorem forall_passes_iff (closes : ClosesInside (l ::ₘ k)) (root : l = x ++ (.inl 0, false) :: y)
    (outer : (.inl 0, true) ∉ dartsOf (l ::ₘ k)) :
    (∀ m ∈ l ::ₘ k, PassesPlanarityTest c m) ↔
      ∃ n, IsCertified (certifiedState c) ((.inl 0, false) :: (y ++ x)) k (0, n) [] := by
  have once : (dartsOf (l ::ₘ k)).count (.inl 0, false) ≤ 1 := by
    grind [closes.leg, excess_flip, Dart.flip, Multiset.count_eq_zero]
  subst root
  obtain ⟨before, after, alone⟩ :
      (.inl 0, false) ∉ x ∧ (.inl 0, false) ∉ y ∧ (.inl 0, false) ∉ dartsOf k := by
    simpa +arith [List.count_eq_zero, and_assoc, -Multiset.mem_bind] using once
  have others (m) (hm : m ∈ k) : PassesPlanarityTest c m ↔ HasEntry (certifiedState c) m := by
    simp_all [PassesPlanarityTest]
  have root : PassesPlanarityTest c (x ++ (.inl 0, false) :: y) ↔
      ∃ n, IsRun (certifiedState c) (e + 1, 0) ((.inl 0, false) :: (y ++ x)) (0, n) := by
    simp_all [PassesPlanarityTest, List.append_cons_inj_of_notMem before after]
  rw [Multiset.forall_mem_cons, forall₂_congr others, root]
  have inner : InnerDartsPairUp (((.inl 0, false) :: (y ++ x) ++ []) ::ₘ k) := by
    simpa only [InnerDartsPairUp, dartsOf_rotate (x := x), List.append_nil] using! closes.inner
  exact ⟨fun ⟨⟨n, run⟩, entered⟩ => ⟨n, fun _ _ => rfl, run, rfl, entered, inner⟩,
    fun ⟨n, h⟩ => ⟨⟨n, h.run⟩, h.entered⟩⟩
theorem formsDiscs_of_passes (passes : ∀ v, PassesPlanarityTest c (M v)) : FormsDiscs M := by
  intro K closes
  replace passes : ∀ m ∈ K.map M, PassesPlanarityTest c m := by simp [passes]
  have root : (.inl 0, false) ∈ dartsOf (K.map M) := by
    by_contra none
    have entered : ∀ m ∈ K.map M, HasEntry (certifiedState c) m := by
      grind [PassesPlanarityTest, Multiset.mem_bind, Multiset.mem_coe]
    have legs : HasLegStates (e := e) (certifiedState c) := fun _ _ => rfl
    have empty : IsCertified (certifiedState c) [] (K.map M) (e + 1, 0) (legDarts A (e + 1)) :=
      ⟨legs, .nil, legs.isStack, entered, by simpa [InnerDartsPairUp] using closes.inner⟩
    exact closes.ne_zero (isCertified_nil.1 empty).1
  have outer : (.inl 0, true) ∉ dartsOf (K.map M) := by
    simpa using fun v hv => (passes _ (K.mem_map_of_mem M hv)).1
  obtain ⟨x, y, k, eq⟩ := exists_eq_append_cons root
  rw [eq] at closes passes outer ⊢
  obtain ⟨n, certified⟩ := (forall_passes_iff closes rfl outer).1 passes
  exact isMapOfGenus_rotate.2 (by simpa using certified.isDisc_and_notMem.1)
theorem FormsDiscs.exists_passes_iff (h : FormsDiscs M) (closes : ClosesInside (K.map M)) :
    ∃ c₀ : Dart A → ℕ × ℕ, (∀ d, time (c₀ d) ≤ (dartsOf (K.map M)).card + e + 1) ∧
      ∀ c, (∀ m ∈ K.map M, PassesPlanarityTest c m) ↔
        AgreeOn (dartsOf (K.map M)) (certifiedState c) (certifiedState c₀) := by
  have disc := h K closes
  obtain ⟨x, y, k, eq⟩ := exists_eq_append_cons (disc.leg_mem 0)
  have connected (S) (part : S ≤ k) (inner : InnerDartsPairUp S) : S = 0 := by
    obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 (eq ▸ disc.nodup)
    have member {l} (mem : l ∈ S) : l ∈ K.map M := by simp [eq, Multiset.mem_of_le part mem]
    have rootless : (.inl 0, false) ∉ dartsOf S := by
      simpa using fun l mem => apart _ (by simp) l (Multiset.mem_of_le part mem)
    exact h.eq_zero (by grind [Multiset.mem_map]) inner rootless
  have outer : (.inl 0, true) ∉ dartsOf (K.map M) :=
    disc.flip_notMem (a := (.inl 0, false)) (by simp [legDarts])
  rw [eq] at closes disc outer ⊢
  have walk : HasUniqueCertificate ((.inl 0, false) :: (y ++ x)) k [] :=
    IsMapOfGenus.hasUniqueCertificate (by simpa using isMapOfGenus_rotate.1 disc) .nil (by simp)
      connected
  obtain ⟨c₀, ⟨f, n⟩, small, unique⟩ := walk.exists_time_le
  obtain rfl : f = 0 := ((unique _ _).2 ⟨rfl, fun _ _ _ => rfl⟩).last
  rw [dartsOf_rotate]
  refine ⟨c₀, small, fun c => ?_⟩
  rw [forall_passes_iff closes rfl outer]
  simp [unique, -Multiset.cons_bind]
end PlaneNet
end

-- New.Seed.PlaneGraphs.Substitution
section
abbrev sourceTypeUp1015.{u} {α : Sort u} (_ : α) : Sort u := α
open Finset Classical
open Fintype (card)
theorem Multiset.count_sigma {α : Type} {β : α → Type} [DecidableEq (Sigma β)] [DecidableEq α]
    {a : α} [DecidableEq (β a)] (s : Multiset α) (t : ∀ a, Multiset (β a)) (b : β a) :
    (s.sigma t).count ⟨a, b⟩ = s.count a * (t a).count b := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a' s ih =>
    obtain rfl | ne := eq_or_ne a a'
    · simp [ih, count_map_eq_count' _ _ sigma_mk_injective, add_mul, add_comm]
    · simp [ih, ne, ne.symm]
namespace PlaneNet
variable {E I : Type} {n q : ℕ}
section
variable (port : Fin q → Dart E) (name : I → E)
def graft : Dart (Fin q ⊕ I) → Dart E
  | (.inl i, b) => (port i).map id (· ^^ b)
  | (.inr a, b) => (name a, b)
theorem semiconj_graft : (graft port name).Semiconj Dart.flip Dart.flip := by
  rintro ⟨_ | _, _⟩ <;> simp [graft, Dart.flip, Prod.map]
@[simp] theorem map_graft_legDarts : (legDarts I q).map (graft port name) = .ofFn port := by
  simp [legDarts, graft, Function.comp_def, Prod.map]
@[simp] theorem fst_graft (d) : (graft port name d).1 = d.1.elim (port · |>.1) name := by
  obtain ⟨_ | _, _⟩ := d <;> rfl
end
theorem GenusLE.bind {C : Type} {S : Multiset C} {o : C → List (Dart E)} {P out γ}
    (h : GenusLE (S.map o) out γ) (parts : ∀ c, GenusLE (P c) (o c) 0) :
    GenusLE (S.bind P) out γ := by
  intro G _ f odd
  grw [h odd, Multiset.map_map, Multiset.map_bind, Multiset.prod_bind]
  gcongr ?_ * _
  exact Multiset.prod_map_le_prod_map _ _ fun c _ => by simpa using parts c odd
variable (q) in
structure PlaneGraph where
  Edge : Type
  Vertex : Type
  [fintypeEdge : Fintype Edge]
  [fintypeVertex : Fintype Vertex]
  [nonempty : Nonempty Vertex]
  darts : Vertex → List (Dart (Fin q ⊕ Edge))
  dartsOf_eq :
    dartsOf (univ.1.map darts) = .ofList (legDarts Edge q) + ∑ b, univ.1.map (.inr ·, b)
  connected (v w) : Relation.ReflTransGen
    (fun v w => ∃ a b, (.inr a, b) ∈ darts v ∧ (.inr a, !b) ∈ darts w) v w
  planar : GenusLE (univ.1.map darts) (legDarts Edge q) 0
  length_le (v) : (darts v).length ≤ 4
instance srcUp10151 : sourceTypeUp1015 (@PlaneGraph.fintypeEdge) := @PlaneGraph.fintypeEdge
instance srcUp10152 : sourceTypeUp1015 (@PlaneGraph.fintypeVertex) := @PlaneGraph.fintypeVertex
instance srcUp10153 : sourceTypeUp1015 (@PlaneGraph.nonempty) := @PlaneGraph.nonempty
namespace PlaneGraph
variable (Γ : PlaneGraph q)
theorem exists_mem (a) : ∃ v, (a, false) ∈ Γ.darts v := by
  have all := congr((a, false) ∈ $Γ.dartsOf_eq)
  cases a <;> simpa [legDarts] using all
theorem card_edge_le : card Γ.Edge ≤ 2 * card Γ.Vertex := by
  have darts := calc q + 2 * card Γ.Edge
    _ = (dartsOf (univ.1.map Γ.darts)).card := by simp [Γ.dartsOf_eq, legDarts, two_mul]
    _ ≤ 4 * card Γ.Vertex := card_dartsOf_le Γ.length_le _
  lia
theorem sum_map_graft (port : Fin q → Dart E) (name : Γ.Edge → E) :
    ∑ v, Multiset.ofList ((Γ.darts v).map (graft port name)) =
      .ofList (.ofFn port) + ∑ b, univ.1.map (name ·, b) := by
  simpa [Multiset.map_bind, Multiset.bind_map, graft, Function.comp_def] using!
    congr(Multiset.map (graft port name) $Γ.dartsOf_eq)
end PlaneGraph
variable {C A : Type} {e : ℕ} {M : C → List (Dart (Fin (e + 1) ⊕ A))}
  (Γ : ∀ c, PlaneGraph (M c).length)
abbrev oldDart {Λ B : Type} : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B) := renameEdges .inl
theorem injective_oldDart {Λ B : Type} : (oldDart : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B)).Injective :=
  (Function.injective_id.sumMap Sum.inl_injective).prodMap Function.injective_id
abbrev placeDart (c : C) :=
  graft (E := Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) (oldDart ∘ (M c).get) (.inr <| .inr ⟨c, ·⟩)
abbrev substitute (p : Σ c, (Γ c).Vertex) := ((Γ p.1).darts p.2).map (placeDart Γ p.1)
abbrev copies (k : Multiset C) : Multiset (Σ c, (Γ c).Vertex) := k.sigma fun _ => univ.1
variable {Γ} {m : Multiset (Σ c, (Γ c).Vertex)} {k : Multiset C}
theorem dartsOf_copies : dartsOf ((copies Γ k).map (substitute Γ)) =
    (dartsOf (k.map M)).map oldDart + ∑ b, (k.sigma fun _ => univ.1).map (.inr <| .inr ·, b) := by
  have graph (c) : dartsOf (univ.1.map fun v => substitute Γ ⟨c, v⟩) =
      .ofList ((M c).map oldDart) + ∑ b, univ.1.map fun a => (.inr (.inr ⟨c, a⟩), b) := by
    simp only [dartsOf_univ, substitute, PlaneGraph.sum_map_graft, ← List.map_ofFn, List.ofFn_get]
  calc _ = k.bind fun c => dartsOf (univ.1.map fun v => substitute Γ ⟨c, v⟩) := by
        simp [Multiset.sigma, Multiset.map_bind, Multiset.bind_assoc]
    _ = _ := by
        simp [graph, Multiset.sigma, Multiset.map_bind, Multiset.bind_map (m := k)]
theorem count_oldDart_copies (d) :
    (dartsOf ((copies Γ k).map (substitute Γ))).count (oldDart d) =
      (dartsOf (k.map M)).count d := by
  rw [dartsOf_copies, Multiset.count_add, Multiset.count_map_eq_count' _ _ injective_oldDart, add_eq_left, Multiset.count_eq_zero]
  obtain ⟨_ | _, _⟩ := d <;> simp [Prod.ext_iff]
variable [Fintype C]
theorem count_new_dartsOf {c v a b} (mem : (.inr a, b) ∈ (Γ c).darts v) :
    (dartsOf (m.map (substitute Γ))).count (.inr (.inr ⟨c, a⟩), b) = m.count ⟨c, v⟩ := by
  let times (p) := (Multiset.ofList (substitute Γ p)).count (.inr (.inr ⟨c, a⟩), b)
  have once : ∑ p, times p = 1 := by
    rw [← Multiset.count_sum', ← dartsOf_univ, show univ.1 = copies Γ univ.1 from rfl,
      dartsOf_copies]
    cases b <;> simp [Multiset.count_map, Prod.ext_iff, Multiset.filter_eq, Multiset.count_sigma]
  have here : times ⟨c, v⟩ ≠ 0 :=
    Multiset.count_ne_zero.2 (List.mem_map_of_mem (f := placeDart Γ c) mem)
  have only (p) : times p ≠ 0 → ⟨c, v⟩ = p ∧ times ⟨c, v⟩ = 1 :=
    sum_le_one_iff.1 once.le _ p (mem_univ _) (mem_univ _) here
  calc _ = (m.map times).sum := by rw [dartsOf, Multiset.bind_map, Multiset.count_bind]
    _ = m.count ⟨c, v⟩ • times ⟨c, v⟩ := Multiset.sum_map_eq_nsmul_single _ (by grind)
    _ = _ := by simp [(only _ here).2]
theorem exists_eq_copies (closes : ClosesInside (m.map (substitute Γ))) : ∃ k, m = copies Γ k := by
  let times (c) := m.count ⟨c, Classical.arbitrary _⟩
  have same (c v) : m.count ⟨c, v⟩ = times c := by
    refine ((Γ c).connected (Classical.arbitrary _) v).rec rfl fun _ ⟨a, b, hv, hw⟩ eq => ?_
    rw [← eq, ← count_new_dartsOf hv, ← count_new_dartsOf hw]
    exact excess_flip_eq_zero.1 (closes.inner _ b)
  refine ⟨∑ c, times c • {c}, Multiset.ext.2 fun ⟨c, v⟩ => ?_⟩
  simp [Multiset.count_sigma, Multiset.count_sum', Multiset.count_singleton, same]
variable (Γ) (h : FormsDiscs M)
include h
omit [Fintype C] in
theorem FormsDiscs.isDisc_copies (closes : ClosesInside ((copies Γ k).map (substitute Γ))) :
    IsDisc (k.map M) := by
  obtain ⟨inner, once, ne⟩ := closes
  refine h k ⟨fun a b => ?_, ?_, fun empty => ne (by simp_all)⟩
  · simpa only [excess_flip, ← count_oldDart_copies (Γ := Γ)] using! inner (.inl a) b
  · simpa only [excess_flip, ← count_oldDart_copies (Γ := Γ)] using! once
protected theorem FormsDiscs.substitute : FormsDiscs (substitute Γ) := by
  intro m closes
  obtain ⟨k, rfl⟩ := exists_eq_copies closes
  have disc := h.isDisc_copies Γ closes
  have once : k.Nodup := nodup_of_nodup_dartsOf h.ne_nil disc.nodup
  have edges : (k.sigma fun c => (univ (α := (Γ c).Edge)).1).Nodup :=
    once.sigma fun _ => univ.nodup
  have nodup : (dartsOf ((copies Γ k).map (substitute Γ))).Nodup := by
    simp [dartsOf_copies, Multiset.nodup_add, disc.nodup.map injective_oldDart,
      Multiset.nodup_map_iff_inj_on edges, Multiset.disjoint_map_map, Prod.ext_iff]
  have renamed :
      GenusLE (k.map (M · |>.map oldDart)) (legDarts (A ⊕ Σ c, (Γ c).Edge) (e + 1)) 0 := by
    simpa [legDarts, Function.comp_def] using disc.genusLE.map (f := oldDart) fun _ => rfl
  have rim (c) : GenusLE (univ.1.map fun v => substitute Γ ⟨c, v⟩) ((M c).map oldDart) 0 := by
    simpa only [map_graft_legDarts, ← List.map_ofFn, List.ofFn_get, Multiset.map_map] using!
      (Γ c).planar.map (f := placeDart Γ c) (semiconj_graft _ _)
  refine GenusLE.isDisc ?_ nodup
  simpa only [Multiset.sigma, Multiset.map_bind, Multiset.map_map] using! renamed.bind rim
theorem FormsDiscs.card_le_of_substitute [Fintype A] (few : ∀ c, card (Γ c).Vertex ≤ n)
    (closes : ClosesInside (m.map (PlaneNet.substitute Γ))) :
    m.card ≤ n * card (Dart (Fin (e + 1) ⊕ A)) := by
  obtain ⟨k, rfl⟩ := exists_eq_copies closes
  have graph (c) : card (Γ c).Vertex ≤ n * (M c).length :=
    (few c).trans (Nat.le_mul_of_pos_right _ (List.length_pos_iff.2 (h.ne_nil _)))
  calc _ = (k.map fun c => card (Γ c).Vertex).sum := by simp
    _ ≤ (k.map fun c => n * (M c).length).sum := Multiset.sum_map_le_sum_map _ _ fun c _ => graph c
    _ ≤ _ := by
        grw [← card_le_univ ⟨_, (h.isDisc_copies Γ closes).nodup⟩]
        simp [Multiset.sum_map_mul_left, Function.comp_def]
end PlaneNet
end

-- New.Seed.Uncrossing.PlanarContraction
section
open Finset Classical
namespace PlaneNet
variable {D : Type} [Fintype D] {𝓥 : Set ℤ} {n q i j j' k : ℕ} {F G : List D → ℤ}
noncomputable def PlaneGraph.signature {R : Type} [CommRing R] (Γ : PlaneGraph q)
    (T : Γ.Vertex → List D → R) (x : Fin q → D) : R :=
  ∑ η : Γ.Edge → D, ∏ v, T v ((Γ.darts v).map (·.1.elim x η))
theorem PlaneGraph.signature_smul {R : Type} [CommRing R] (Γ : PlaneGraph q)
    (T : Γ.Vertex → List D → ℤ) (c : Γ.Vertex → R) (x) :
    Γ.signature (fun v l => T v l • c v) x = Γ.signature T x • ∏ v, c v := by
  simp [signature, prod_smul, sum_smul, -zsmul_eq_mul]
variable (𝓥 n q) in
def IsPlanarContraction (F : (Fin q → D) → ℤ) : Prop :=
  ∃ (Γ : PlaneGraph q) (T : Γ.Vertex → List D → ℤ),
    Fintype.card Γ.Vertex ≤ n ∧ (∀ v l, T v l ∈ 𝓥) ∧ F = Γ.signature T
namespace PlaneGraph
variable {I : Type}
abbrev joinDart : Dart (Fin (i + j + k) ⊕ I) → Dart (Fin (i + j' + k) ⊕ Fin j ⊕ I) :=
  graft (Fin.append
    (Fin.append (.inl <| .castAdd k <| .castAdd j' ·, false) (.inr <| .inl ·, false))
    (.inl <| .natAdd _ ·, false)) (.inr <| .inr ·)
abbrev addVertex (Γ : PlaneGraph (i + j + k)) (hj : j ≠ 0 ∧ j + j' ≤ 4) :
    PlaneGraph (i + j' + k) where
  Edge := Fin j ⊕ Γ.Edge
  Vertex := Option Γ.Vertex
  darts := Option.elim'
    ((List.ofFn fun a : Fin j => (.inr (.inl a), true)).reverse ++
      List.ofFn fun a : Fin j' => (.inl (.castAdd k (.natAdd i a)), false))
    fun v => (Γ.darts v).map joinDart
  dartsOf_eq := by
    rw [dartsOf_univ, Fintype.sum_option, ← univ_disjSum_univ]
    simp only [Option.elim', Γ.sum_map_graft, List.ofFn_fin_append]
    simp only [legDarts, List.ofFn_add, ← Multiset.coe_add]
    simp [Multiset.disjSum, Function.comp_def, Fin.castAdd, -univ_disjSum_univ, -Multiset.coe_add]
    abel
  connected v w := by
    let a : Fin j := ⟨0, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, (.inl (.castAdd k (.natAdd i a)), false) ∈ Γ.darts u :=
      Γ.exists_mem _
    have edge : (.inr (.inl a), false) ∈ (Γ.darts u).map (joinDart (j' := j')) :=
      List.mem_map.2 ⟨_, hu, by simp [graft]⟩
    suffices old : ∀ v' w', Relation.ReflTransGen _ (some v') (some w') from .trans (b := some u)
      (v.rec (.single ⟨_, true, by simp, edge⟩) (old · u))
      (w.rec (.single ⟨_, false, edge, by simp⟩) (old u))
    refine fun v' w' => .lift some (fun _ _ ⟨c, side, hv, hw⟩ => ?_) v' w' (Γ.connected v' w')
    exact ⟨.inr c, side, List.mem_map_of_mem hv, List.mem_map_of_mem hw⟩
  planar G _ f odd := by
    let word {r} (d : Fin r → _) := ((List.ofFn (d ·, false)).map f).prod
    let x := word (.inl <| .castAdd k <| .castAdd j' ·)
    let m := word (.inl <| .castAdd k <| .natAdd i ·)
    let y := word (.inl <| .natAdd _ ·)
    let w := word (.inr <| .inl ·)
    have old : conjClass (x * w * y) ≤ ∏ v, conjClass ((Γ.darts v).map (f ∘ joinDart)).prod := by
      simpa [List.ofFn_fin_append, ← mul_assoc, -List.map_ofFn] using!
        Γ.planar.map (f := joinDart) (semiconj_graft _ _) odd
    calc _ = conjClass (x * w * (w⁻¹ * m) * y) := by
          simp [legDarts, List.ofFn_add, mul_assoc, -List.map_ofFn]
          rfl
      _ ≤ _ := by
          grw [conjClass_insert_le, old, mul_comm]
          simp [w, m, word, List.prod_inv_reverse, ← odd.eq, Dart.flip, Function.comp_def]
  length_le := by simp [Option.forall, Γ.length_le, hj]
end PlaneGraph
namespace IsPlanarContraction
theorem mono {F : (Fin q → D) → ℤ} (h : IsPlanarContraction 𝓥 n q F) (le : n ≤ k) :
    IsPlanarContraction 𝓥 k q F :=
  h.imp fun _ => .imp fun _ => .imp_left (·.trans le)
theorem const_mul {F : (Fin q → D) → ℤ} (h : IsPlanarContraction .univ n q F) (μ : ℤ) :
    IsPlanarContraction .univ n q (μ * F ·) := by
  obtain ⟨Γ, T, few, -, rfl⟩ := h
  obtain ⟨u⟩ := Γ.nonempty
  refine ⟨Γ, fun v l => T v l • if v = u then μ else 1, few, by simp, funext fun x => ?_⟩
  rw [Γ.signature_smul]
  simp [mul_comm]
theorem single (short : q ≤ 4) (mem : ∀ l, F l ∈ 𝓥) :
    IsPlanarContraction 𝓥 1 q (F ∘ .ofFn) := by
  let Γ : PlaneGraph q :=
    { Edge := Empty, Vertex := Unit, darts _ := legDarts _ q
      dartsOf_eq := by simp
      connected _ _ := .refl
      planar := by simp [GenusLE]
      length_le := by simpa [legDarts] }
  exact ⟨Γ, fun _ => F, by simp [Γ], fun _ => mem,
    by simp [Γ, funext_iff, PlaneGraph.signature, legDarts, Function.comp_def]⟩
theorem step {T : List D → List D → ℤ} (h : IsPlanarContraction 𝓥 n (i + j + k) (F ∘ .ofFn))
    (hj : j ≠ 0 ∧ j + j' ≤ 4) (hT : ∀ m l, T m l ∈ 𝓥)
    (eq : ∀ x m z, x.length = i → m.length = j' → z.length = k →
      G (x ++ m ++ z) = ∑ l : Fin j → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z)) :
    IsPlanarContraction 𝓥 (n + 1) (i + j' + k) (G ∘ .ofFn) := by
  obtain ⟨Γ, T₀, few, mem, value⟩ := h
  replace value (y) : F (.ofFn y) = Γ.signature T₀ y := congrFun value y
  let Γ' : PlaneGraph (i + j' + k) := Γ.addVertex hj
  let T' : Γ'.Vertex → List D → ℤ := Option.elim' (fun s => T (s.drop j) (s.take j).reverse) T₀
  refine ⟨Γ', T', by simpa [Γ'], Option.rec (fun _ => hT _ _) mem, funext fun y => ?_⟩
  obtain ⟨x, m, z, rfl⟩ : ∃ x m z, y = Fin.append (Fin.append x m) z :=
    ⟨_, _, _, by rw [Fin.append_castAdd_natAdd, Fin.append_castAdd_natAdd]⟩
  let letter (l : Fin j → D) (η : Γ.Edge → D) (d : Dart (_ ⊕ Fin j ⊕ Γ.Edge)) : D :=
    d.1.elim (Fin.append (Fin.append x m) z) (Sum.elim l η)
  have seen (l η) : ∀ d,
      letter l η (PlaneGraph.joinDart d) = d.1.elim (Fin.append (Fin.append x l) z) η := by
    simp [letter, Fin.forall_fin_add]
  calc G (.ofFn _) = ∑ l, T (.ofFn m) (.ofFn l) * F (.ofFn (Fin.append (Fin.append x l) z)) := by
        simp only [List.ofFn_fin_append]
        exact eq _ _ _ List.length_ofFn List.length_ofFn List.length_ofFn
    _ = ∑ l, ∑ η, ∏ v, T' v ((Γ'.darts v).map (letter l η)) := by
        simp only [value, PlaneGraph.signature, mul_sum, Γ', T', Fintype.prod_option, Option.elim',
          List.map_map, Function.comp_def, seen]
        simp [letter, Function.comp_def, -List.ofFn_succ]
    _ = Γ'.signature T' _ := by
        rw [← Fintype.sum_prod_type']
        exact sum_bijective _ (Equiv.sumArrowEquivProdArrow ..).symm.bijective (by simp)
          fun _ _ => rfl
end IsPlanarContraction
end PlaneNet
end
