import Conjectures.Erdos.P114.M0268
noncomputable section
open Polynomial MeasureTheory Filter Metric
open scoped Topology ENNReal NNReal
namespace EHP
def affineLineTruncation (p : ℂ[X]) (w₀ u : ℂ) (R : ℝ) : Set ℂ :=
  p.eval ⁻¹' ((fun t : ℝ => w₀ + u * (t : ℂ)) ''
    Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree))
theorem normalize_affine_line (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ q : ℂ[X], q.Monic ∧ q.natDegree = p.natDegree ∧
      ∀ R : ℝ, μH[1] (inverseLineTruncation q R) = μH[1] (affineLineTruncation p w₀ u R) := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp (by rw [hu]; norm_num)
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq u hn
  have hvnorm : ‖v‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg v) hn.ne').mp (by rw [← norm_pow, hv, hu])
  have hv0 : v ≠ 0 := norm_pos_iff.mp (by rw [hvnorm]; norm_num)
  let q : ℂ[X] := C u⁻¹ * ((p - C w₀).comp (C v * X))
  have hdeg : q.natDegree = p.natDegree := by
    simp [q, natDegree_C_mul (inv_ne_zero hu0), natDegree_comp,
      natDegree_C_mul_X v hv0, natDegree_sub_C]
  have hmon : q.Monic := by
    have hl : (p - C w₀).leadingCoeff = p.leadingCoeff :=
      leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X v hv0]; decide),
      hl, hp.leadingCoeff, leadingCoeff_C_mul_X,
      natDegree_sub_C, one_mul, hv, inv_mul_cancel₀ hu0]
  refine ⟨q, hmon, hdeg, ?_⟩
  intro R
  have heq : inverseLineTruncation q R =
      (fun z : ℂ => v * z) ⁻¹' affineLineTruncation p w₀ u R := by
    ext z
    change q.eval z ∈ Complex.ofReal '' Set.Icc (-(R ^ q.natDegree)) (R ^ q.natDegree) ↔ _
    rw [hdeg]
    change (∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), (t : ℂ) = q.eval z) ↔
      ∃ t ∈ Set.Icc (-(R ^ p.natDegree)) (R ^ p.natDegree), w₀ + u * (t : ℂ) = p.eval (v * z)
    have hqeval : q.eval z = u⁻¹ * (p.eval (v * z) - w₀) := by simp [q, eval_comp]
    constructor
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [he, hqeval, ← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
      ring
    · rintro ⟨t, ht, he⟩
      refine ⟨t, ht, ?_⟩
      rw [hqeval, ← he]
      simp [inv_mul_cancel₀ hu0, ← mul_assoc]
  have hi : Isometry (fun z : ℂ => v * z) := by
    apply isometry_iff_dist_eq.mpr
    intro z w
    simp only [dist_eq_norm, ← mul_sub, norm_mul, hvnorm, one_mul]
  have hs : Function.Surjective (fun z : ℂ => v * z) := mul_left_surjective₀ hv0
  rw [heq, hi.hausdorffMeasure_preimage (Or.inr hs)]
  simp [hs.range_eq]
theorem exists_affine_line_deficit_limit (p : ℂ[X]) (hp : p.Monic) (hn : 0 < p.natDegree)
    (w₀ u : ℂ) (hu : ‖u‖ = 1) :
    ∃ D : ℝ, Tendsto
      (fun R : ℝ => 2 * p.natDegree * R -
        (μH[1] (affineLineTruncation p w₀ u R)).toReal) atTop (𝓝 D) := by
  obtain ⟨q, hq, hdeg, heq⟩ := normalize_affine_line p hp hn w₀ u hu
  obtain ⟨D, hD⟩ := exists_line_deficit_limit q hq (by simpa [hdeg] using hn)
  exact ⟨D, by simpa only [hdeg, heq] using hD⟩
end EHP
