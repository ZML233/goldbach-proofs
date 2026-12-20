import Conjectures.Erdos.P114.M0550
import Conjectures.Erdos.P114.M0478
noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace EHP
open Certificates.QuinticQuarter (edge sineBin)
theorem quintic_radius_in_closed_bin (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    ∃ i < 64, r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1))) := by
  let t := Real.arcsin r
  have ht₀ : 0 ≤ t := Real.arcsin_nonneg.mpr hr.1
  have ht₁ : t ≤ Real.pi/2 := Real.arcsin_le_pi_div_two _
  have ht : Real.sin t = r := Real.sin_arcsin (by linarith only [hr.1]) hr.2
  obtain ⟨i,hi,hl,hu⟩ := exists_closed_strip_cell 64 (by decide) (Real.pi/128) t ht₀
    (by norm_num only [Nat.cast_ofNat]; linarith only [ht₁])
  have hl₀ := (Certificates.QuinticQuarter.edge_quadrant i hi.le).1
  have hu₁ := (Certificates.QuinticQuarter.edge_quadrant (i+1) hi).2
  refine ⟨i,hi,?_⟩
  rw [←ht]
  exact ⟨Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hl₀,Real.pi_pos]) ht₁ hl,
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ht₀,Real.pi_pos]) hu₁ hu⟩
theorem quintic_radial_weights_lower (α β f : ℝ) (U : ℝ → ℝ≥0∞)
    (v : ℕ → ℝ≥0∞) (offset : ℝ≥0∞) (hU : Measurable U)
    (hrow : ∀ t ∈ Icc (0:ℝ) (Real.pi/2), ∀ i < 64, ∀ r ∈ Icc (0:ℝ) 1,
      r ∈ Icc (Real.sin (edge i)) (Real.sin (edge (i+1))) →
      U t + v i ≤ quinticPairedWidth α f t r + offset) :
    (∫⁻ t in Icc (0:ℝ) (Real.pi/2), U t) +
      (∑ i ∈ Finset.range 64, v i) * ENNReal.ofReal (Real.pi/128) ≤
    quinticPhaseArea α β f 1 + offset * ENNReal.ofReal (Real.pi/2) := by
  let J := Icc (0:ℝ) (Real.pi/2)
  let r (t : ℝ) := |Real.sin (2*t+(α+β))|
  let hit (i : ℕ) (t : ℝ) : ℝ≥0∞ := if r t ∈ sineBin i then 1 else 0
  have hr (t : ℝ) : r t ∈ Icc (0:ℝ) 1 := ⟨abs_nonneg _,Real.abs_sin_le_one _⟩
  have hhit (i : ℕ) : Measurable (hit i) := by
    have hc : Continuous r := by dsimp [r]; fun_prop
    exact Measurable.ite (measurableSet_Ioc.preimage hc.measurable) measurable_const measurable_const
  have hpoint (t : ℝ) (ht : t ∈ J) :
      U t + ∑ i ∈ Finset.range 64, v i * hit i t ≤ quinticPairedWidth α f t (r t) + offset := by
    by_cases h : ∃ i ∈ Finset.range 64, r t ∈ sineBin i
    · obtain ⟨i,hi,hm⟩ := h
      have hi' := Finset.mem_range.mp hi
      rw [Finset.sum_eq_single i, show hit i t=1 from ite_eq_left hm, mul_one]
      · exact hrow t ht i hi' _ (hr t) (Ioc_subset_Icc_self hm)
      · intro j hj hji
        have hno : r t ∉ sineBin j := fun hmem => Set.disjoint_left.mp
          (Certificates.QuinticQuarter.bin_disjoint (Finset.mem_range.mp hj) hi' hji) hmem hm
        rw [show hit j t=0 from ite_eq_right hno,mul_zero]
      · exact fun hn => (hn hi).elim
    · have hz (i : ℕ) (hi : i ∈ Finset.range 64) : v i * hit i t = 0 := by
        rw [show hit i t=0 from ite_eq_right (fun hc => h ⟨i,hi,hc⟩),mul_zero]
      rw [Finset.sum_eq_zero hz,add_zero]
      obtain ⟨i,hi,hm⟩ := quintic_radius_in_closed_bin (r t) (hr t)
      exact (le_self_add).trans (hrow t ht i hi _ (hr t) hm)
  let μ : Measure ℝ := volume.restrict J
  have hv (i : ℕ) (hi : i ∈ Finset.range 64) :
      (∫⁻ t, v i * hit i t ∂μ) = v i * ENNReal.ofReal (Real.pi/128) := by
    rw [lintegral_const_mul _ (hhit i)]
    exact congrArg (v i * ·) (Certificates.QuinticQuarter.bin_lintegral i
      (Finset.mem_range.mp hi) (α+β))
  have H : (∫⁻ t, U t + ∑ i ∈ Finset.range 64, v i * hit i t ∂μ) ≤
      ∫⁻ t, quinticPairedWidth α f t (r t) + offset ∂μ :=
    setLIntegral_mono' measurableSet_Icc hpoint
  rw [lintegral_add_left hU, lintegral_finsetSum (μ:=μ) (f:=fun i t => v i * hit i t)
    (Finset.range 64) (fun i _ => measurable_const.mul (hhit i)),Finset.sum_congr rfl hv,
    ← Finset.sum_mul,lintegral_add_right _ measurable_const,lintegral_const] at H
  have hμ : μ univ = ENNReal.ofReal (Real.pi/2) := by
    rw [Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
  rw [hμ] at H
  simpa only [quintic_phase_area_eq_paired_width] using H
end EHP
