import Conjectures.Erdos.P114.M0463
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Interval Classical
namespace EHP.Certificates.QuinticQuarter
def sineBin (i : ℕ) : Set ℝ := Ioc (Real.sin (edge i)) (Real.sin (edge (i+1)))
theorem bin_disjoint {i j : ℕ} (hi : i < 64) (hj : j < 64) (hne : i ≠ j) :
    Disjoint (sineBin i) (sineBin j) := by
  have step {a b : ℕ} (hab : a < b) (hb : b < 64) :
      Real.sin (edge (a+1)) ≤ Real.sin (edge b) := by
    apply Real.monotoneOn_sin _ _ (edge_mono hab)
    · have e := edge_quadrant (a+1) (Nat.le_trans hab hb.le)
      exact ⟨by linarith only [e.1,Real.pi_pos],e.2⟩
    · have e := edge_quadrant b hb.le
      exact ⟨by linarith only [e.1,Real.pi_pos],e.2⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact Ioc_disjoint_Ioc_of_le (step h hj)
  · exact (Ioc_disjoint_Ioc_of_le (step h hi)).symm
private def binProbe (i : ℕ) (v : ℝ) : ℝ := if |Real.sin v| ∈ sineBin i then 1 else 0
private theorem probe_int (i : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (a b : ℝ) :
    IntervalIntegrable (fun t => binProbe i (g t)) volume a b := by
  have hset : MeasurableSet {t | |Real.sin (g t)| ∈ sineBin i} :=
    measurableSet_Ioc.preimage ((Real.continuous_sin.comp hg).abs.measurable)
  apply (intervalIntegrable_const (c := (1:ℝ))).mono_fun'
    (Measurable.ite hset measurable_const measurable_const).aestronglyMeasurable
  apply Eventually.of_forall
  intro t
  by_cases h : |Real.sin (g t)| ∈ sineBin i <;> simp [h]
private theorem probe_quadrant (i : ℕ) (hi : i < 64) :
    (∫ t in (0:ℝ)..(Real.pi/2), binProbe i t) = Real.pi/128 := by
  let J := Ioc (edge i) (edge (i+1))
  have hp : 0 ≤ Real.pi/2 := by positivity
  have hlow := edge_quadrant i hi.le
  have hupp := edge_quadrant (i+1) hi
  have hsub : J ⊆ Ioc (0:ℝ) (Real.pi/2) := fun t h => ⟨hlow.1.trans_lt h.1,h.2.trans hupp.2⟩
  have hsin (t : ℝ) (h : t ∈ Icc (0:ℝ) (Real.pi/2)) :
      |Real.sin t| ∈ sineBin i ↔ t ∈ J := by
    have inRange {x : ℝ} (hx : x ∈ Icc (0:ℝ) (Real.pi/2)) :
        x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := ⟨(neg_nonpos.mpr hp).trans hx.1,hx.2⟩
    rw [abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨h.1,by linarith only [h.2,Real.pi_pos]⟩)]
    exact and_congr (Real.strictMonoOn_sin.lt_iff_lt (inRange hlow) (inRange h))
      (Real.strictMonoOn_sin.le_iff_le (inRange h) (inRange hupp))
  have he : EqOn (binProbe i) (J.indicator (fun _ => (1:ℝ))) (uIcc 0 (Real.pi/2)) := by
    intro t ht
    rw [uIcc_of_le hp] at ht
    simp only [binProbe,Set.indicator_apply,hsin t ht]
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_of_le hp,
    setIntegral_indicator (show MeasurableSet J from measurableSet_Ioc),inter_eq_right.mpr hsub,
    setIntegral_const,Real.volume_real_Ioc_of_le (edge_mono (Nat.le_succ i)),smul_eq_mul,mul_one]
  simp only [edge,Nat.cast_add_one]
  ring
theorem bin_lintegral (i : ℕ) (hi : i < 64) (δ : ℝ) :
    (∫⁻ θ in Icc (0:ℝ) (Real.pi/2),
      if |Real.sin (2*θ+δ)| ∈ sineBin i then (1:ℝ≥0∞) else 0) = ENNReal.ofReal (Real.pi/128) := by
  let F := binProbe i
  have hp : Function.Periodic F Real.pi := by intro t; simp [F,binProbe,Real.sin_add_pi]
  have hsym (t : ℝ) : F (Real.pi-t)=F t := by simp [F,binProbe,Real.sin_pi_sub]
  have hiF (a b : ℝ) : IntervalIntegrable F volume a b := probe_int i continuous_id a b
  have hshift := hp.intervalIntegral_add_eq δ 0
  simp only [zero_add] at hshift
  have href := intervalIntegral.integral_comp_sub_left (a:=0) (b:=Real.pi/2) F Real.pi
  simp only [hsym,show Real.pi-Real.pi/2=Real.pi/2 by ring,sub_zero] at href
  have hq : (∫ θ in (0:ℝ)..(Real.pi/2), F θ) = Real.pi/128 := probe_quadrant i hi
  have hmain : (∫ θ in (0:ℝ)..(Real.pi/2), F (2*θ+δ)) = Real.pi/128 := by
    rw [intervalIntegral.integral_comp_mul_add F (by norm_num : (2:ℝ)≠0),
      mul_zero,zero_add,show 2*(Real.pi/2)+δ=δ+Real.pi by ring,hshift,
      ←intervalIntegral.integral_add_adjacent_intervals (hiF 0 (Real.pi/2)) (hiF (Real.pi/2) Real.pi),
      ←href,hq,smul_eq_mul]
    ring
  have hH := probe_int i (by fun_prop : Continuous (fun θ : ℝ => 2*θ+δ)) 0 (Real.pi/2)
  have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le (μ:=volume)
    (by positivity : 0 ≤ Real.pi/2)).mp hH
  have hnon (θ : ℝ) : 0 ≤ F (2*θ+δ) := by unfold F binProbe; split <;> norm_num
  have hconvert := ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hnon)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by positivity : 0≤Real.pi/2)] at hconvert
  change ENNReal.ofReal (∫ θ in (0:ℝ)..(Real.pi/2), F (2*θ+δ)) = _ at hconvert
  rw [hmain] at hconvert
  rw [hconvert]
  apply lintegral_congr
  intro θ
  by_cases h : |Real.sin (2*θ+δ)| ∈ sineBin i <;> simp [binProbe,h]
end EHP.Certificates.QuinticQuarter
