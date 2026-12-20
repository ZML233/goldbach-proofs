import Conjectures.TriangleLogSaving.B05bV2.Series

/-! The Mellin integral of the density. -/

noncomputable section
namespace TLSJoin
open Real Finset MeasureTheory Set Filter Topology

def chi (s : ℂ) (x : ℝ) := (x:ℂ)^(-s)
def amplitude (s : ℂ) := (x₀:ℂ)^((1/2:ℂ)-s)
def mellinMode (s : ℂ) (y : ℝ) := (x₀:ℂ)^(rho y-s) / (s-rho y)
def mellin (s : ℂ) := ∫ x in Ici (2:ℝ), (f x:ℂ)*chi s x

theorem amplitude_eq (s : ℂ) (y : ℝ) :
    amplitude s * wave (y*cutoff) = (x₀:ℂ)^(rho y - s) := by
  have h := Complex.ofReal_ne_zero.mpr x₀_pos.ne'
  rw [amplitude,Complex.cpow_def_of_ne_zero h,Complex.cpow_def_of_ne_zero h,
    ← Complex.ofReal_log x₀_pos.le,log_x₀,wave,← Complex.exp_add,rho]
  congr 1
  push_cast
  ring

theorem mellinMode_eq (s : ℂ) (y : ℝ) :
    mellinMode s y = amplitude s * twist s cutoff y := by
  rw [mellinMode,← amplitude_eq,twist,weight,div_eq_mul_inv,mul_assoc]

theorem mellinMode_decays (s : ℂ) : decays (mellinMode s) := by
  refine ⟨2*|s.im|+1,‖amplitude s‖*2,by positivity,?_⟩
  intro y hy
  rw [mellinMode_eq,norm_mul,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (twist_small (by linarith [abs_nonneg s.im])
    (by linarith)) (norm_nonneg _)

theorem chi_int {s : ℂ} (hs : 1 < s.re) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (chi s) (Ici a) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_Ioi_cpow_of_lt (by rwa [Complex.neg_re, neg_lt_neg_iff]) ha

theorem chi_integral {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ici (2:ℝ), chi s x) = (2:ℂ)^(1-s) / (s-1) := by
  unfold chi
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_cpow_of_lt (by rwa [Complex.neg_re,neg_lt_neg_iff]) (by norm_num),
    Complex.ofReal_ofNat,show -s+1 = 1-s by ring,neg_div,← div_neg,neg_sub]

theorem chi_mode {s : ℂ} (hs : 1 < s.re) (y : ℝ) :
    IntegrableOn (fun x => mode y x * chi s x) (Ici x₀) ∧
    (∫ x in Ici x₀, mode y x * chi s x) = mellinMode s y := by
  have hr : (rho y - 1 + -s).re < -1 := by
    rw [Complex.add_re,Complex.sub_re,Complex.neg_re,rho_re,Complex.one_re]
    linarith
  have he : EqOn (fun x : ℝ => mode y x * chi s x)
      (fun x : ℝ => (x:ℂ)^(rho y - 1 + -s)) (Ici x₀) := by
    intro x hx
    exact (Complex.cpow_add _ _
      (Complex.ofReal_ne_zero.mpr (x₀_pos.trans_le hx).ne')).symm
  constructor
  · have hi := integrableOn_Ioi_cpow_of_lt hr x₀_pos
    rw [← integrableOn_Ici_iff_integrableOn_Ioi] at hi
    exact hi.congr_fun he.symm measurableSet_Ici
  · rw [setIntegral_congr_fun measurableSet_Ici he,integral_Ici_eq_integral_Ioi,
      integral_Ioi_cpow_of_lt hr x₀_pos,show rho y-1 + -s+1 = rho y - s by ring,
      neg_div,← div_neg,neg_sub,mellinMode]

theorem osc_mellin {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ici x₀, (osc W x:ℂ)*chi s x) = amplitude s * series s cutoff := by
  have ht : ∀ᵐ x ∂volume.restrict (Ici x₀), x₀ ≤ x := ae_restrict_mem measurableSet_Ici
  have hh := finite_limit (chi s) (mellinMode s) ht (chi_int hs x₀_pos)
    (fun y => (chi_mode hs y).1) (fun y => (chi_mode hs y).2) (mellinMode_decays s)
  apply tendsto_nhds_unique hh
  simp_rw [mellinMode_eq,← Finset.mul_sum]
  exact (prefix_series s (by linarith [cutoff_ge] : 1 ≤ cutoff)).const_mul _

theorem chi_f_int {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x => (f x:ℂ)*chi s x) (Ici (2:ℝ)) := by
  have hi := chi_int hs (by norm_num : (0:ℝ)<2)
  refine (hi.norm.const_mul (2:ℝ)).mono'
    ((Complex.measurable_ofReal.comp f_meas).aestronglyMeasurable.mul
      hi.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (f_abs _) (norm_nonneg _)

theorem mellin_eq {s : ℂ} (hs : 1 < s.re) :
    mellin s = (2:ℂ)^(1-s) / (s-1) - amplitude s * series s cutoff := by
  let m : ℝ → ℂ := fun x => (osc W x:ℂ) * chi s x
  have he : EqOn (fun x => (f x:ℂ)*chi s x)
      (fun x => chi s x - (Ici x₀).indicator m x) (Ici (2:ℝ)) := by
    intro x hx
    by_cases h : x₀ ≤ x
    · dsimp only
      rw [f_eq h,indicator_of_mem (show x ∈ Ici x₀ from h),
        Complex.ofReal_sub,Complex.ofReal_one, sub_mul,one_mul]
    · dsimp only
      rw [f_one hx (lt_of_not_ge h),indicator_of_notMem (show x ∉ Ici x₀ from h),
        Complex.ofReal_one,one_mul,sub_zero]
  have hi : IntegrableOn ((Ici x₀).indicator m) (Ici 2) := by
    have hχ := chi_int hs (by norm_num : (0:ℝ)<2)
    refine (hχ.sub (chi_f_int hs)).congr_fun ?_ measurableSet_Ici
    intro x hx
    have hf := he hx
    dsimp only at hf ⊢
    rw [Pi.sub_apply,hf,sub_sub_cancel]
  unfold mellin
  rw [setIntegral_congr_fun measurableSet_Ici he,integral_sub (chi_int hs (by norm_num)) hi,
    chi_integral hs,setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_self_of_subset_right (Set.Ici_subset_Ici.mpr x₀_ge)]
  unfold m
  rw [osc_mellin hs]

end TLSJoin
