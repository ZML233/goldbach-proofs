import Conjectures.Erdos.P114.M0383
import Conjectures.Erdos.P114.M0213
import Conjectures.Erdos.P114.M0042
section
noncomputable section
open Polynomial Complex Set Metric Filter
open scoped Topology BigOperators ENNReal NNReal
namespace EHP
theorem exterior_root_fiber_bijective (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (f : ℂ → ℂ) (hinj : InjOn f {w : ℂ | 1 < ‖w‖})
    (hpower : ∀ w, 1 < ‖w‖ → p.eval (f w) = w ^ p.natDegree)
    (w : ℂ) (hw : 1 < ‖w‖) :
    ∃ e : ZMod p.natDegree ≃ (p.eval ⁻¹' {w ^ p.natDegree}),
      ∀ ν, (e ν).1 = f (w * ZMod.stdAddChar ν) := by
  classical
  have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have hnorm (ν : ZMod p.natDegree) : ‖w * ZMod.stdAddChar ν‖ = ‖w‖ := by
    rw [norm_mul, AddChar.norm_apply, mul_one]
  have hpow (ν : ZMod p.natDegree) :
      (ZMod.stdAddChar ν : ℂ) ^ p.natDegree = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    simp [nsmul_eq_mul]
  let b : ZMod p.natDegree → (p.eval ⁻¹' {w ^ p.natDegree}) := fun ν =>
    ⟨f (w * ZMod.stdAddChar ν), by
      change p.eval (f (w * ZMod.stdAddChar ν)) = w ^ p.natDegree
      rw [hpower _ (by rwa [hnorm]), mul_pow, hpow, mul_one]⟩
  have hb : Function.Injective b := by
    intro ν μ he
    have hv := congrArg Subtype.val he
    change f (w * ZMod.stdAddChar ν) = f (w * ZMod.stdAddChar μ) at hv
    exact ZMod.injective_stdAddChar (mul_left_cancel₀ hw0
      (hinj (by change 1 < ‖w * ZMod.stdAddChar ν‖; rwa [hnorm])
        (by change 1 < ‖w * ZMod.stdAddChar μ‖; rwa [hnorm]) hv))
  have hreg : w ^ p.natDegree ∉ criticalValues p := by
    rintro ⟨ζ, hζ, he⟩
    change p.eval ζ = w ^ p.natDegree at he
    have H := hcv ζ hζ
    rw [he, norm_pow] at H
    exact (one_lt_pow₀ hw hn.ne').not_ge H
  let : Fintype (p.eval ⁻¹' {w ^ p.natDegree}) := (fiber_finite p hn _).fintype
  have hcard : Fintype.card (ZMod p.natDegree) =
      Fintype.card (p.eval ⁻¹' {w ^ p.natDegree}) := by
    rw [ZMod.card, Set.fintypeCard_eq_ncard]
    exact (regular_fiber_ncard p hn _ hreg).symm
  let e := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card b).mpr ⟨hb, hcard⟩)
  exact ⟨e, fun _ => rfl⟩
theorem exterior_inverse_speed_root_sum (p : ℂ[X]) (hn : 0 < p.natDegree)
    [NeZero p.natDegree]
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1)
    (g H : ℂ → ℂ) (hg0 : g 0 = 1)
    (hga : AnalyticOnNhd ℂ g (ball (0 : ℂ) 1))
    (hg : ∀ t ∈ ball (0 : ℂ) 1, bivariateEval (homogenizedPolynomial p) t (g t) = 1)
    (hH : ∀ t ∈ ball (0 : ℂ) 1, H t ^ 2 = exteriorJacobian g t)
    (hp : p.Monic) (w : ℂ) (hw : 1 < ‖w‖) :
    inverseSpeed p (w ^ p.natDegree) = ENNReal.ofReal
      ((∑ ν : ZMod p.natDegree, ‖H ((w * ZMod.stdAddChar ν)⁻¹)‖ ^ 2) /
        ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1))) := by
  classical
  let f := inverseFromMultiplier g
  have hpower := inverseFromMultiplier_power p g hg
  obtain ⟨e, he⟩ := exterior_root_fiber_bijective p hn hcv f
    (inverseFromMultiplier_injOn p hp hn hcv g hg0 hga hg) hpower w hw
  have hd (s : ℂ) (hs : 1 < ‖s‖) :
      p.derivative.eval (f s) * exteriorJacobian g s⁻¹ =
        (p.natDegree : ℂ) * s ^ (p.natDegree - 1) := by
    have hc := (p.hasDerivAt (f s)).comp s (inverseFromMultiplier_hasDerivAt g hga s hs)
    have hpw : (fun u => p.eval (f u)) =ᶠ[𝓝 s] (fun u : ℂ => u ^ p.natDegree) := by
      filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_norm).mem_nhds hs] with u hu
      exact hpower u hu
    simpa only [Function.comp_def, mul_one, id_eq] using
      hc.unique (((hasDerivAt_id s).pow p.natDegree).congr_of_eventuallyEq hpw)
  have hterm (ν : ZMod p.natDegree) :
      (‖p.derivative.eval (f (w * ZMod.stdAddChar ν))‖₊ : ℝ≥0∞)⁻¹ =
        ENNReal.ofReal (‖H ((w * ZMod.stdAddChar ν)⁻¹)‖ ^ 2 /
          ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1))) := by
    let s : ℂ := w * ZMod.stdAddChar ν
    have hsn : ‖s‖ = ‖w‖ := by simp only [s, norm_mul, AddChar.norm_apply, mul_one]
    have hs : 1 < ‖s‖ := by rwa [hsn]
    have ht : s⁻¹ ∈ ball (0 : ℂ) 1 := by
      simp only [mem_ball, dist_zero_right, norm_inv]
      exact (inv_lt_one₀ (zero_lt_one.trans hs)).mpr hs
    have heq := congrArg norm (hd s hs)
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, ← hH _ ht, norm_pow, hsn] at heq
    have hden : 0 < (p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1) := by positivity
    have hdz : 0 < ‖p.derivative.eval (f s)‖ := by
      have Hpos : 0 < ‖p.derivative.eval (f s)‖ * ‖H s⁻¹‖ ^ 2 := by rwa [heq]
      exact (mul_pos_iff.mp Hpos).resolve_right (by
        intro hh
        exact (norm_nonneg _).not_gt hh.1) |>.1
    have hv : ‖p.derivative.eval (f s)‖⁻¹ =
        ‖H s⁻¹‖ ^ 2 / ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1)) := by
      apply (eq_div_iff hden.ne').mpr
      rw [← heq]
      field_simp
    rw [← ENNReal.ofReal_coe_nnreal]
    change (ENNReal.ofReal ‖p.derivative.eval (f s)‖)⁻¹ =
      ENNReal.ofReal (‖H s⁻¹‖ ^ 2 /
        ((p.natDegree : ℝ) * ‖w‖ ^ (p.natDegree - 1)))
    rw [← ENNReal.ofReal_inv_of_pos hdz, hv]
  rw [inverseSpeed, ← e.tsum_eq]
  simp only [he, hterm, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_div]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set
open scoped ENNReal NNReal BigOperators
namespace EHP
theorem inverseSpeed_eq_indicator_sum (p : ℂ[X]) (w : ℂ) :
    inverseSpeed p w = ∑' z : ℂ,
      if p.eval z = w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0 := by
  classical
  unfold inverseSpeed
  simpa only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff] using
    (tsum_subtype (p.eval ⁻¹' {w}) (fun z : ℂ => (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹))
theorem inverseSpeed_square (p : ℂ[X]) (w : ℂ) (hw : w ≠ 0) :
    inverseSpeed (p^2) (w^2) =
      (ENNReal.ofReal (2*‖w‖))⁻¹ * (inverseSpeed p w + inverseSpeed p (-w)) := by
  classical
  have hneq : w ≠ -w := by
    intro h
    have hz : (2 : ℂ)*w = 0 := by linear_combination h
    exact hw ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  have hterm (z : ℂ) :
      (if (p^2).eval z = w^2 then (‖(p^2).derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0) =
        (ENNReal.ofReal (2*‖w‖))⁻¹ *
          ((if p.eval z = w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0) +
           (if p.eval z = -w then (‖p.derivative.eval z‖₊ : ℝ≥0∞)⁻¹ else 0)) := by
    have hder : (‖(p^2).derivative.eval z‖₊ : ℝ≥0∞) =
        ENNReal.ofReal (2*‖p.eval z‖) * (‖p.derivative.eval z‖₊ : ℝ≥0∞) := by
      simp only [derivative_sq, eval_mul, eval_C, nnNorm_mul, ENNReal.coe_mul]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
      simp only [coe_nnNorm, norm_ofNat]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases hpos : p.eval z = w
    · have hneg : p.eval z ≠ -w := fun h => hneq (hpos.symm.trans h)
      simp only [eval_pow, hpos, ite_true, hneq, ite_false, add_zero]
      rw [hder, hpos, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
        (Or.inl ENNReal.ofReal_ne_top)]
    · by_cases hneg : p.eval z = -w
      · have hpow : (p^2).eval z = w^2 := by simp [hneg]
        simp only [hpow, ite_true, hneg, hneq.symm, ite_false, zero_add]
        rw [hder, hneg, norm_neg, ENNReal.mul_inv (Or.inr ENNReal.coe_ne_top)
          (Or.inl ENNReal.ofReal_ne_top)]
      · have hpow : (p^2).eval z ≠ w^2 := by
          intro he
          have he' : (p.eval z)^2 = w^2 := by simpa only [eval_pow] using he
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with hh | hh
          · exact hpos hh
          · exact hneg hh
        simp only [hpow, hpos, hneg, ite_false, zero_add, mul_zero]
  simp only [inverseSpeed_eq_indicator_sum, hterm, ENNReal.tsum_mul_left, tsum_add]
theorem square_critical_values_bound (p : ℂ[X])
    (hcv : ∀ ζ, IsCriticalPoint p ζ → ‖p.eval ζ‖ ≤ 1) :
    ∀ ζ, IsCriticalPoint (p^2) ζ → ‖(p^2).eval ζ‖ ≤ 1 := by
  intro ζ hζ
  change (p^2).derivative.eval ζ = 0 at hζ
  simp only [derivative_sq, eval_mul, eval_C, mul_eq_zero] at hζ
  rcases hζ with (h | h) | h
  · norm_num at h
  · simp [h]
  · rw [eval_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hcv ζ h)
theorem homogenized_square_eq (p : ℂ[X]) (t y : ℂ) :
    bivariateEval (homogenizedPolynomial (p^2)) t y =
      (bivariateEval (homogenizedPolynomial p) t y)^2 := by
  rw [homogenizedPolynomial_eval, homogenizedPolynomial_eval, pow_scaleRoots_of_isReduced, eval_pow]
end EHP
end
end
