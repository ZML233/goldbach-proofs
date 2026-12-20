import Conjectures.Erdos.P114.M2790
noncomputable section
open Polynomial MeasureTheory Set
open scoped ENNReal Classical
namespace EHP
def missingSlicePair (p : ℂ[X]) (θ h : ℝ) : ℝ≥0∞ :=
  if polynomialAngularCount p 0 θ h ≤ (p.natDegree-2 : ℕ) then 1 else 0
theorem missingSlicePair_of_nonsplit (p : ℂ[X]) (θ h : ℝ)
    (bad : ∃ d, d+2≤p.natDegree ∧
      ¬(realHasseSlice p d (Complex.exp ((θ:ℂ)*Complex.I)) h).Splits) :
    missingSlicePair p θ h = 1 :=
  ite_eq_left (intersection_le_of_bad_hasse_height p θ h bad)
private theorem pair_measurable (p : ℂ[X]) :
    Measurable (fun z : ℝ×ℝ => missingSlicePair p z.1 z.2) := by
  have hc : Measurable (fun z : ℝ×ℝ => polynomialAngularCount p 0 z.1 z.2) := by
    simpa only [Function.comp_def] using! (measurable_polynomialAngularCount p).comp
      (show Measurable (fun z : ℝ×ℝ => ((0:ℝ),z.1,z.2)) by fun_prop)
  exact Measurable.ite (measurableSet_le hc measurable_const) measurable_const measurable_const
theorem lintegral_paired_sectors (F : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (fun z : ℝ×ℝ => F z.1 z.2)) (m : ℕ) (hm : 0<m) :
    let T := Real.pi/m
    (∫⁻ t in Icc (0:ℝ) T, ∫⁻ h in Ioi (0:ℝ), ∑ i ∈ Finset.range m,
      (F (t+(i:ℝ)*T) h + F (t+(i:ℝ)*T) (-h))) =
    ∫⁻ θ in Icc (0:ℝ) Real.pi, ∫⁻ h : ℝ, F θ h := by
  let T := Real.pi/(m:ℝ)
  let W (θ : ℝ) := ∫⁻ h : ℝ, F θ h
  have hW : Measurable W := hf.lintegral_prod_right
  have hF (θ : ℝ) : Measurable (F θ) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hT : 0 < T := div_pos Real.pi_pos (by exact_mod_cast hm)
  have hsize : (m:ℝ)*T=Real.pi := by dsimp [T]; field_simp
  change _ = ∫⁻ θ in Icc (0:ℝ) Real.pi, W θ
  conv_rhs => rw [←hsize,lintegral_Icc_integer_multiple W T hT.le]
  rw [←lintegral_finsetSum (μ:=volume.restrict (Icc (0:ℝ) T))
    (f:=fun i t=>W (t+(i:ℝ)*T)) (Finset.range m)
    (fun i _=>hW.comp (measurable_id.add measurable_const))]
  apply lintegral_congr
  intro t
  rw [lintegral_finsetSum (μ:=volume.restrict (Ioi (0:ℝ)))
    (f:=fun i h=>F (t+(i:ℝ)*T) h+F (t+(i:ℝ)*T) (-h)) (Finset.range m)
    (fun i _=>(hF _).add ((hF _).comp measurable_neg))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_add_left (hF _),lintegral_Ioi_add_comp_neg]
theorem lineDeficit_ge_paired_sector (p : ℂ[X]) (hp : p.Monic)
    (hn : 2≤p.natDegree) (hc : IsCentered p) (m : ℕ) (hm : 0<m)
    (B : ℝ → ℝ → ℝ≥0∞)
    (bound : ∀ t ∈ Icc (0:ℝ) (Real.pi/m), ∀ h ∈ Ioi (0:ℝ),
      B t h ≤ ∑ i ∈ Finset.range m, (missingSlicePair p (t+(i:ℝ)*(Real.pi/m)) h +
        missingSlicePair p (t+(i:ℝ)*(Real.pi/m)) (-h))) :
    (∫⁻ t in Icc (0:ℝ) (Real.pi/m), ∫⁻ h in Ioi (0:ℝ), B t h) ≤
      ENNReal.ofReal (lineDeficit p) := by
  have total := lineDeficit_ge_intersection_bound p hp (by omega) hc (missingSlicePair p) (by
    filter_upwards with θ
    intro h
    rw [←polynomialAngularCount_zero_eq]
    unfold missingSlicePair
    split_ifs with H
    · simpa only [mul_one] using two_le_missing_of_count_bound _ hn _ H
    · simp)
  refine le_trans ?_ total
  rw [←lintegral_paired_sectors (missingSlicePair p) (pair_measurable p) m hm]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  exact setLIntegral_mono' measurableSet_Ioi (bound t ht)
end EHP
