import Mathlib

open Function Set Filter MeasureTheory MeasureTheory.Measure TopologicalSpace Metric
open ENNReal (ofReal)
open scoped ENNReal NNReal Topology Pointwise
namespace PadicScale

variable {p : ℕ} [Fact p.Prime] [MeasureSpace ℚ_[p]] [BorelSpace ℚ_[p]]
  [IsAddHaarMeasure (volume : Measure ℚ_[p])]

lemma ball_part :
    volume (closedBall (0 : ℚ_[p]) 1) = p * volume (ball (0 : ℚ_[p]) 1) := by
  let B (i : Fin p) := ball (i.val : ℚ_[p]) 1
  have hx (x : ℚ_[p]) (i : Fin p) (h : x ∈ B i) : ‖x‖ ≤ 1 := by
    have h1 : ‖x - (i.val : ℚ_[p])‖ < 1 := by simpa [B,mem_ball,dist_eq_norm] using h
    have h2 : ‖(i.val : ℚ_[p])‖ ≤ 1 := by simpa using (Padic.norm_int_le_one (p:=p) i.val)
    simpa using (Padic.nonarchimedean (x - (i.val : ℚ_[p])) (i.val : ℚ_[p])).trans
      (max_le h1.le h2)
  have hz (x : ℚ_[p]) (h : ‖x‖ ≤ 1) (i : Fin p) (hi : x ∈ B i) :
      PadicInt.zmodRepr (⟨x,h⟩ : ℤ_[p]) = i.val := by
    apply PadicInt.zmodRepr_unique _ _ i.isLt
    rw [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]
    change ‖x - (i.val : ℚ_[p])‖ < 1
    simpa only [B,mem_ball,dist_eq_norm] using hi
  have hU : closedBall (0 : ℚ_[p]) 1 = ⋃ i, B i := by
    ext x
    rw [mem_closedBall, dist_zero_right,mem_iUnion]
    constructor
    · intro h
      let y : ℤ_[p] := ⟨x,h⟩
      refine ⟨⟨y.zmodRepr,y.zmodRepr_lt_p⟩,?_⟩
      have h' := y.norm_sub_zmodRepr_lt_one
      rw [← PadicInt.norm_coe,PadicInt.coe_sub,PadicInt.coe_natCast] at h'
      simpa only [B,mem_ball,dist_eq_norm,y] using h'
    · rintro ⟨i,hi⟩
      exact hx x i hi
  have hd : Pairwise (Disjoint on B) := by
    intro i j hne
    exact Set.disjoint_left.mpr fun {x} hi hj => hne (Fin.ext
      ((hz x (hx x i hi) i hi).symm.trans (hz x (hx x i hi) j hj)))
  have he (i : Fin p) : volume (B i) = volume (ball (0 : ℚ_[p]) 1) := by
    have h : B i = (· + (-(i.val : ℚ_[p]))) ⁻¹' ball (0 : ℚ_[p]) 1 := by
      ext x
      simp [B, mem_ball, dist_eq_norm,sub_eq_add_neg]
    rw [h,measure_preimage_add_right]
  rw [hU, measure_iUnion hd (fun _ => measurableSet_ball)]
  simp [he, tsum_fintype]

lemma char_norm (u : ℚ_[p]ˣ) : (distribHaarChar ℚ_[p] u : ℝ) = ‖(u : ℚ_[p])‖ := by
  let B := closedBall (0 : ℚ_[p]) 1
  have h0 : 0 < (volume B).toReal := ENNReal.toReal_pos
    (measure_closedBall_pos volume _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  have hs (v : ℚ_[p]ˣ) : v • B = closedBall (0 : ℚ_[p]) ‖(v : ℚ_[p])‖ := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [B,mem_closedBall,dist_zero_right,Units.smul_def,Units.val_inv_eq_inv_val,
      smul_eq_mul,norm_mul,norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr v.ne_zero), mul_one]
  have h (v : ℚ_[p]ˣ) :
      (distribHaarChar ℚ_[p] v : ℝ) * (volume B).toReal =
      (volume (closedBall (0 : ℚ_[p]) ‖(v : ℚ_[p])‖)).toReal := by
    have hh := congrArg ENNReal.toReal (distribHaarChar_mul volume v B)
    simpa only [hs,ENNReal.toReal_mul,ENNReal.coe_toReal] using hh
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let P : ℚ_[p]ˣ := Units.mk0 p (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hP : (distribHaarChar ℚ_[p] P : ℝ) = ‖(P : ℚ_[p])‖ := by
    apply mul_right_cancel₀ h0.ne'
    rw [h]
    have hb : closedBall (0 : ℚ_[p]) ‖(P : ℚ_[p])‖ = ball (0 : ℚ_[p]) 1 := by
      ext x
      simpa [P,mem_ball,mem_closedBall] using
        (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).symm
    rw [hb,show ‖(P : ℚ_[p])‖ = (p:ℝ)⁻¹ from Padic.norm_p,eq_inv_mul_iff_mul_eq₀ hp.ne']
    unfold B
    rw [ball_part,ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hz (k : ℤ) : (distribHaarChar ℚ_[p] (P^k) : ℝ) = ‖((P^k : ℚ_[p]ˣ) : ℚ_[p])‖ := by
    rw [Units.val_zpow_eq_zpow_val,norm_zpow]
    cases k with
    | ofNat n => simp [hP]
    | negSucc n =>
      have hh := congrArg (fun z : ℝ≥0 => (z : ℝ))
        ((distribHaarChar ℚ_[p] : ℚ_[p]ˣ →* ℝ≥0).map_mul
          (P ^ (Int.negSucc n)) (P ^ (n+1)))
      rw [zpow_negSucc,inv_mul_cancel,map_one,map_pow] at hh
      rw [zpow_negSucc,zpow_negSucc]
      apply eq_inv_of_mul_eq_one_left
      simpa only [NNReal.coe_one,NNReal.coe_mul,NNReal.coe_pow,hP] using hh.symm
  let k := (u : ℚ_[p]).valuation
  have hu : ‖(u : ℚ_[p])‖ = ‖((P^k : ℚ_[p]ˣ) : ℚ_[p])‖ := by
    rw [Units.val_zpow_eq_zpow_val,show (P : ℚ_[p]) = p from rfl,
      Padic.norm_p_zpow,Padic.norm_eq_zpow_neg_valuation u.ne_zero]
  apply mul_right_cancel₀ h0.ne'
  rw [h u,hu,← h (P^k),hz]

lemma scalar {a : ℚ_[p]} (ha : a ≠ 0) (s : Set ℚ_[p]) :
    volume ((a * ·) ⁻¹' s) = ENNReal.ofReal ‖a⁻¹‖ * volume s := by
  let u := Units.mk0 a ha
  have he : (a * ·) ⁻¹' s = u⁻¹ • s := by
    ext x
    rw [Set.mem_inv_smul_set_iff]
    rfl
  rw [he, ← distribHaarChar_mul]
  have hn : (distribHaarChar ℚ_[p] u⁻¹ : ℝ) = ‖a⁻¹‖ := char_norm _
  rw [← hn, ENNReal.ofReal_coe_nnreal]

-- The matrix reduction adapts Mathlib.MeasureTheory.Measure.Lebesgue.Basic
-- (Apache 2.0, Johannes Hölzl and Sébastien Gouëzel) to the p-adic scalar formula.
open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma diagonal_rule {d : ι → ℚ_[p]} (hd : (Matrix.diagonal d).det ≠ 0) :
    ENNReal.ofReal ‖(Matrix.diagonal d).det‖ •
      Measure.map (toLin' (diagonal d)) volume = volume := by
  have hd' (j : ι) : d j ≠ 0 := by
    rw [det_diagonal] at hd
    exact Finset.prod_ne_zero_iff.mp hd j (Finset.mem_univ _)
  refine (Measure.pi_eq fun s hs => ?_).symm
  have he : toLin' (diagonal d) ⁻¹' univ.pi s =
      univ.pi (fun i => (d i * ·) ⁻¹' s i) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, diagonal_toLin',
      LinearMap.pi_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_proj]
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply
    (LinearMap.continuous_on_pi _).measurable (MeasurableSet.univ_pi hs),
    he, volume_pi_pi, det_diagonal, norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [scalar (hd' i) (s i), ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul,
    mul_inv_cancel₀ (hd' i), norm_one, ENNReal.ofReal_one, one_mul]

lemma shear_rule (t : TransvectionStruct ι ℚ_[p]) :
    Measure.map (toLin' t.toMatrix) volume = volume := by
  have hm := (LinearMap.continuous_on_pi (toLin' t.toMatrix)).measurable
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hS : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
  simp_rw [← pi_pi, ← lintegral_indicator_one hS]
  rw [lintegral_map (measurable_one.indicator hS) hm, volume_pi]
  apply lintegral_eq_of_lmarginal_eq {t.i} ((measurable_one.indicator hS).comp hm)
    (measurable_one.indicator hS)
  simp_rw [lmarginal_singleton]
  ext x
  obtain ⟨i,j,hij,a⟩ := t
  simp [transvection, single_mulVec, hij.symm, ← Function.update_add,
    lintegral_add_right_eq_self fun z => indicator (univ.pi s) 1 (Function.update x i z)]

lemma matrix_rule {M : Matrix ι ι ℚ_[p]} (hm : M.det ≠ 0) :
    Measure.map (toLin' M) volume = ENNReal.ofReal ‖M.det⁻¹‖ • volume := by
  apply diagonal_transvection_induction_of_det_ne_zero _ M hm
  · intro d hd
    conv_rhs => rw [← diagonal_rule hd]
    rw [smul_smul, ← ENNReal.ofReal_mul (norm_nonneg _), ← norm_mul,
      inv_mul_cancel₀ hd,norm_one, ENNReal.ofReal_one,one_smul]
  · intro t
    rw [shear_rule, Matrix.TransvectionStruct.det,inv_one,norm_one, ENNReal.ofReal_one,one_smul]
  · intro A B _ _ ha hb
    have ma := (LinearMap.continuous_on_pi (toLin' A)).measurable
    have mb := (LinearMap.continuous_on_pi (toLin' B)).measurable
    rw [toLin'_mul, LinearMap.coe_comp, ← Measure.map_map ma mb,
      hb, Measure.map_smul _ ma.aemeasurable, ha, smul_smul,
      det_mul,mul_comm A.det B.det,mul_inv,norm_mul, ENNReal.ofReal_mul (norm_nonneg _)]

end PadicScale


theorem Conjectures.Bsd.ClosurePadicHaarScale : (by classical exact ∀ (p : ℕ) [Fact p.Prime] [MeasureTheory.MeasureSpace ℚ_[p]] [BorelSpace ℚ_[p]] [MeasureTheory.Measure.IsAddHaarMeasure (MeasureTheory.volume : MeasureTheory.Measure ℚ_[p])] (ι : Type*) [Finite ι] (f : (ι → ℚ_[p]) →ₗ[ℚ_[p]] (ι → ℚ_[p])), LinearMap.det f ≠ 0 → ∀ (μ : MeasureTheory.Measure (ι → ℚ_[p])) [MeasureTheory.Measure.IsAddHaarMeasure μ], MeasureTheory.Measure.map f μ = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • μ) := by
  classical
  intro p _ _ _ _ ι _ f hf μ _
  let _ := Fintype.ofFinite ι
  have hm : Measure.map f volume = ENNReal.ofReal ‖(LinearMap.det f)⁻¹‖ • volume := by
    have hd : (LinearMap.toMatrix' f).det ≠ 0 := by rwa [LinearMap.det_toMatrix']
    simpa only [Matrix.toLin'_toMatrix', LinearMap.det_toMatrix'] using PadicScale.matrix_rule hd
  have hu := Measure.isAddLeftInvariant_eq_smul_of_regular μ (volume : Measure (ι → ℚ_[p]))
  rw [hu, Measure.map_smul _ (LinearMap.continuous_on_pi f).measurable.aemeasurable,
    hm,smul_comm]
