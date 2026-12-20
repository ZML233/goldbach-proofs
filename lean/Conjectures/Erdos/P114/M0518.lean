import Conjectures.Erdos.P114.M0469
import Conjectures.Erdos.P114.M0138
import Conjectures.Erdos.P114.M0356
import Conjectures.Erdos.P114.M0454
import Conjectures.Erdos.P114.M0143
import Conjectures.Erdos.P114.M0337
section
noncomputable section
open Polynomial Complex MeasureTheory Set Metric
open scoped ENNReal NNReal Pointwise ComplexConjugate
namespace EHP
theorem power_circleThroughZero_length (n : ℕ) (hn : 0 < n)
    (a : ℂ) (ha : ‖a‖ = 1) (t : ℝ) (ht : 0 < t) :
    μH[1] ((fun z : ℂ => z ^ n) ⁻¹' circleThroughZero a t) =
      ENNReal.ofReal (t ^ (-(n : ℝ)⁻¹)) * length (model n) := by
  let r : ℝ := t ^ ((n : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos ht _
  have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hrpow : r ^ n = t := Real.rpow_inv_natCast_pow ht.le hn.ne'
  have hrc : (r : ℂ) ^ n = (t : ℂ) := by exact_mod_cast hrpow
  let b : ℂ := I * conj a
  have hb : ‖b‖ = 1 := by simp only [b, norm_mul, norm_I, norm_conj, ha, one_mul]
  let q : ℂ[X] := X ^ n - C b
  have hq : length q = length (model n) := by
    simpa only [extremalPolynomial, map_zero, sub_zero, q] using length_extremalPolynomial n hn 0 b hb
  have he : (fun z : ℂ => z ^ n) ⁻¹' circleThroughZero a t =
      (r : ℂ)⁻¹ • lemniscate q := by
    change _ = (fun z : ℂ => (r : ℂ)⁻¹ * z) '' lemniscate q
    ext z
    simp only [mem_preimage]
    constructor
    · intro hz
      refine ⟨(r : ℂ) * z, ?_, by simp only [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]⟩
      change ‖q.eval ((r : ℂ) * z)‖ = 1
      simp only [q, eval_sub, eval_pow, eval_X, eval_C, mul_pow, hrc]
      exact (circleThroughZero_norm_equivalence a (z ^ n) ha t ht.ne').mp hz
    · rintro ⟨w, hw, rfl⟩
      apply (circleThroughZero_norm_equivalence a _ ha t ht.ne').mpr
      change ‖q.eval w‖ = 1 at hw
      simp only [q, eval_sub, eval_pow, eval_X, eval_C] at hw
      rw [mul_pow, inv_pow, hrc, ← mul_assoc,
        mul_inv_cancel₀ (ofReal_ne_zero.mpr ht.ne'), one_mul]
      exact hw
  rw [he, Measure.hausdorffMeasure_smul₀ zero_le_one (inv_ne_zero hr0)]
  simp only [NNReal.rpow_one]
  change (‖(r : ℂ)⁻¹‖₊ : ℝ≥0∞) * length q = _
  rw [hq]
  congr 1
  have hnrm : ‖(r : ℂ)⁻¹‖ = t ^ (-(n : ℝ)⁻¹) := by
    rw [norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hr, Real.rpow_neg ht.le]
  rw [← coe_nnNorm] at hnrm
  rw [← hnrm, ENNReal.ofReal_coe_nnreal]
end EHP
end
end
section
noncomputable section
open Polynomial Complex Set Metric MeasureTheory
open scoped ENNReal NNReal ComplexConjugate
namespace EHP
def mobiusTranslatedDirection (β v : ℂ) : ℂ :=
  I * (β - ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * conj (mobius β v))
theorem mobiusTranslatedDirection_conj (β v : ℂ) :
    I * conj (mobiusTranslatedDirection β v) =
      conj β - ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v := by
  simp only [mobiusTranslatedDirection, map_mul, map_sub, conj_I, conj_ofReal, conj_conj]
  linear_combination -(conj β - ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v) * I_sq
theorem mobiusTranslatedDirection_norm (β v : ℂ) (hβ : ‖β‖ < 1) (hv : ‖v‖ = 1) :
    ‖mobiusTranslatedDirection β v‖ = 1 := by
  have H := (moving_circle_norm_equation β (mobius β v) hβ).mp
    (show mobius β v ∈ mobius β '' sphere (0 : ℂ) 1 from
      ⟨v, by simpa only [mem_sphere, dist_zero_right] using hv, rfl⟩)
  change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v - conj β‖ = 1 at H
  have he : ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v - conj β =
      -(I * conj (mobiusTranslatedDirection β v)) := by
    rw [mobiusTranslatedDirection_conj]
    ring
  rw [he, norm_neg, norm_mul, norm_I, norm_conj, one_mul] at H
  exact H
theorem mem_translated_mobius_circle (β v w : ℂ) (hβ : ‖β‖ < 1) (hv : ‖v‖ = 1) :
    w ∈ circleThroughZero (mobiusTranslatedDirection β v) (1 - ‖β‖ ^ 2) ↔
      w + mobius β v ∈ mobius β '' sphere (0 : ℂ) 1 := by
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  rw [circleThroughZero_norm_equivalence _ w (mobiusTranslatedDirection_norm β v hβ hv)
    _ ht.ne', moving_circle_norm_equation β _ hβ, mobiusTranslatedDirection_conj]
  change ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * w - (conj β -
    ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v)‖ = 1 ↔
      ‖((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * (w + mobius β v) - conj β‖ = 1
  have he : ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * w -
      (conj β - ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * mobius β v) =
      ((1 - ‖β‖ ^ 2 : ℝ) : ℂ) * (w + mobius β v) - conj β := by ring
  rw [he]
theorem inverse_translated_mobius_circle (p : ℂ[X]) (β v : ℂ)
    (hβ : ‖β‖ < 1) (hv : ‖v‖ = 1) :
    (p - C (mobius β v)).eval ⁻¹'
      circleThroughZero (mobiusTranslatedDirection β v) (1 - ‖β‖ ^ 2) =
        p.eval ⁻¹' (mobius β '' sphere (0 : ℂ) 1) := by
  ext z
  simp only [mem_preimage, mem_translated_mobius_circle β v _ hβ hv,
    eval_sub, eval_C, sub_add_cancel]
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem centered_sub_C (p : ℂ[X]) (hn : 2 ≤ p.natDegree) (hc : IsCentered p) (c : ℂ) :
    IsCentered (p - C c) := by
  simp only [IsCentered, natDegree_sub_C, coeff_sub, coeff_C,
    ite_eq_right (show p.natDegree - 1 ≠ 0 by omega), sub_zero]
  exact hc
theorem tendsto_mobiusTranslatedDirection (β : ℕ → ℂ) (ξ v : ℂ)
    (hβ : Tendsto β atTop (𝓝 ξ)) (hξ : ‖ξ‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    Tendsto (fun k => mobiusTranslatedDirection (β k) v) atTop (𝓝 (I * ξ)) := by
  have hc := (mobius_parameter_hasDerivAt hpole).continuousAt.tendsto.comp hβ
  have ht : Tendsto (fun k => 1 - ‖β k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hξ, one_pow, sub_self] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hβ.norm.pow 2))
  have htc := (Complex.continuous_ofReal.tendsto 0).comp ht
  have hconj := (Complex.continuous_conj.tendsto (mobius ξ v)).comp hc
  have H := (hβ.sub (htc.mul hconj)).const_mul I
  simpa only [ofReal_zero, zero_mul, sub_zero, Function.comp_def, mobiusTranslatedDirection] using H
theorem normalized_mobius_length_difference_identity (p : ℂ[X]) (hn : 0 < p.natDegree)
    (β v : ℂ) (hβ : ‖β‖ < 1) (hv : ‖v‖ = 1) :
    (μH[1] ((fun z : ℂ => z ^ p.natDegree) ⁻¹'
      circleThroughZero (mobiusTranslatedDirection β v) (1 - ‖β‖ ^ 2))).toReal -
      (μH[1] ((p - C (mobius β v)).eval ⁻¹'
        circleThroughZero (mobiusTranslatedDirection β v) (1 - ‖β‖ ^ 2))).toReal =
    (1 - ‖β‖ ^ 2) ^ (-(p.natDegree : ℝ)⁻¹) *
      ((length (model p.natDegree)).toReal -
        (length (circleNormalizedPolynomial p β (circleNormalizationScale p.natDegree β))).toReal) := by
  have ht : 0 < 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  have Hmodel := power_circleThroughZero_length p.natDegree hn
    (mobiusTranslatedDirection β v) (mobiusTranslatedDirection_norm β v hβ hv) _ ht
  obtain ⟨hs, hpow⟩ := circleNormalizationScale_spec p.natDegree hn β hβ
  have Hnorm := congrArg ENNReal.toReal
    (circleNormalizedPolynomial_length p β hβ _ hs hpow)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs.le] at Hnorm
  rw [Hmodel, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    inverse_translated_mobius_circle p β v hβ hv, Hnorm]
  rw [Real.rpow_neg ht.le]
  change _ = (circleNormalizationScale p.natDegree β)⁻¹ * _
  rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
  rfl
theorem tendsto_normalized_mobius_length_difference_seq
    (P : ℕ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hP : ∀ k, (P k).Monic) (hd : ∀ k, (P k).natDegree = p.natDegree)
    (hcenter : ∀ k, IsCentered (P k))
    (hc : ∀ j, Tendsto (fun k => (P k).coeff j) atTop (𝓝 (p.coeff j)))
    (β : ℕ → ℂ) (ξ : ℂ) (hβ : ∀ k, ‖β k‖ < 1) (hξ : ‖ξ‖ = 1)
    (hβlim : Tendsto β atTop (𝓝 ξ))
    (v : ℂ) (hv : ‖v‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    Tendsto (fun k => (1 - ‖β k‖ ^ 2) ^ (-(p.natDegree : ℝ)⁻¹) *
      ((length (model p.natDegree)).toReal -
        (length (circleNormalizedPolynomial (P k) (β k)
          (circleNormalizationScale p.natDegree (β k)))).toReal)) atTop
      (𝓝 (affineLineDeficit p (mobius ξ v) (conj (I * ξ)))) := by
  have hnp : 0 < p.natDegree := by omega
  have hnP (k : ℕ) : 0 < (P k).natDegree := by rw [hd k]; exact hnp
  let G : ℕ → ℂ[X] := fun k => P k - C (mobius (β k) v)
  let g : ℂ[X] := p - C (mobius ξ v)
  have hg : g.Monic := monic_sub_C_of_positive_degree p hp hnp _
  have hgd : g.natDegree = p.natDegree := natDegree_sub_C
  have hG (k : ℕ) : (G k).Monic := monic_sub_C_of_positive_degree (P k) (hP k) (hnP k) _
  have hGd (k : ℕ) : (G k).natDegree = g.natDegree := by simp only [G, g, natDegree_sub_C, hd k]
  have hGcenter (k : ℕ) : IsCentered (G k) :=
    centered_sub_C (P k) (by rwa [hd k]) (hcenter k) _
  have hcv := (mobius_parameter_hasDerivAt hpole).continuousAt.tendsto.comp hβlim
  have hGc (j : ℕ) : Tendsto (fun k => (G k).coeff j) atTop (𝓝 (g.coeff j)) := by
    by_cases hj : j = 0
    · subst j
      simpa only [G, g, coeff_sub, coeff_C_zero, Function.comp_def] using (hc 0).sub hcv
    · simpa only [G, g, coeff_sub, coeff_C, ite_eq_right hj, sub_zero] using hc j
  have hA (k : ℕ) := mobiusTranslatedDirection_norm (β k) v (hβ k) hv
  have ha : ‖I * ξ‖ = 1 := by rw [norm_mul, norm_I, hξ, one_mul]
  have haT := tendsto_mobiusTranslatedDirection β ξ v hβlim hξ hpole
  have ht (k : ℕ) : 0 < 1 - ‖β k‖ ^ 2 := by nlinarith [norm_nonneg (β k), hβ k]
  have htlim : Tendsto (fun k => 1 - ‖β k‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa only [hξ, one_pow, sub_self] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub (hβlim.norm.pow 2))
  have H := tendsto_circle_inverse_model_difference G g hg (by rwa [hgd]) hG hGd hGcenter hGc
    (fun k => mobiusTranslatedDirection (β k) v) (I * ξ) hA ha haT
    (fun k => 1 - ‖β k‖ ^ 2) (fun k => (ht k).ne') htlim
  have hD : affineLineDeficit g 0 (conj (I * ξ)) =
      affineLineDeficit p (mobius ξ v) (conj (I * ξ)) := by
    have Hd := affineLineDeficit_add_C g (mobius ξ v) 0 (conj (I * ξ))
    simpa only [g, sub_add_cancel, zero_add] using Hd.symm
  rw [hD] at H
  apply H.congr'
  apply Eventually.of_forall
  intro k
  dsimp only [Function.comp_def]
  have He := normalized_mobius_length_difference_identity (P k) (hnP k) (β k) v (hβ k) hv
  simpa only [hd k, hgd, G] using He
theorem tendsto_normalized_mobius_length_difference
    (F : ℂ → ℂ[X]) (p : ℂ[X]) (hp : p.Monic) (hn : 2 ≤ p.natDegree)
    (hF : ∀ β ∈ ball (0 : ℂ) 1,
      (F β).Monic ∧ (F β).natDegree = p.natDegree ∧ IsCentered (F β))
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hc : ∀ j, Tendsto (fun β => (F β).coeff j) (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (p.coeff j)))
    (v : ℂ) (hv : ‖v‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    Tendsto (fun β => (1 - ‖β‖ ^ 2) ^ (-(p.natDegree : ℝ)⁻¹) *
      ((length (model p.natDegree)).toReal -
        (length (circleNormalizedPolynomial (F β) β
          (circleNormalizationScale p.natDegree β))).toReal))
      (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (affineLineDeficit p (mobius ξ v) (conj (I * ξ)))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro β hβ
  have he := hβ.eventually self_mem_nhdsWithin
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have hm (k : ℕ) : β (k + N) ∈ ball (0 : ℂ) 1 := hN (k + N) (by omega)
  have hshift := hβ.comp (tendsto_add_atTop_nat N)
  have H := tendsto_normalized_mobius_length_difference_seq
    (fun k => F (β (k + N))) p hp hn
    (fun k => (hF _ (hm k)).1) (fun k => (hF _ (hm k)).2.1)
    (fun k => (hF _ (hm k)).2.2) (fun j => (hc j).comp hshift)
    (fun k => β (k + N)) ξ
    (fun k => by simpa only [mem_ball, dist_zero_right] using hm k) hξ
    (hshift.mono_right nhdsWithin_le_nhds) v hv hpole
  exact (tendsto_add_atTop_iff_nat N).mp H
end EHP
end
end
section
noncomputable section
open Metric Set
namespace EHP
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [ProperSpace E]
theorem holomorphic_ode_extends_at_boundary (V : E → E)
    (hV : AnalyticOnNhd ℂ V univ) (f : ℂ → E) (U : Set ℂ)
    (hU : IsOpen U) (hconv : Convex ℝ U) (ξ : ℂ) (hξ : ξ ∈ closure U)
    (hf : ∀ z ∈ U, HasDerivAt f (V (f z)) z)
    (ε B : ℝ) (hε : 0 < ε)
    (hbound : ∀ z ∈ U ∩ ball ξ ε, ‖f z‖ ≤ B) :
    ∃ W : Set ℂ, ∃ g : ℂ → E, IsOpen W ∧ ξ ∈ W ∧
      EqOn g f (U ∩ W) ∧ ∀ z ∈ W, HasDerivAt g (V (g z)) z := by
  obtain ⟨δ, hδ, hex⟩ := exists_uniform_holomorphic_ode_radius V hV (max B 0) (le_max_right _ _)
  obtain ⟨c, hcU, hdist⟩ := Metric.mem_closure_iff.mp hξ (min ε δ) (lt_min hε hδ)
  have hcε : c ∈ ball ξ ε := by
    rw [mem_ball, dist_comm]
    exact hdist.trans_le (min_le_left _ _)
  obtain ⟨G, hG0, hG⟩ := hex (f c) ((hbound c ⟨hcU, hcε⟩).trans (le_max_left _ _))
  let g : ℂ → E := fun z => G (z - c)
  have hg (z : ℂ) (hz : z ∈ ball c δ) : HasDerivAt g (V (g z)) z := by
    have hz' : z - c ∈ ball (0 : ℂ) δ := by simpa only [mem_ball, dist_eq_norm, sub_zero] using hz
    simpa only [g, Function.comp_def, one_smul] using!
      (hG (z - c) hz').scomp z ((hasDerivAt_id z).sub_const c)
  refine ⟨ball c δ, g, isOpen_ball, hdist.trans_le (min_le_right _ _), ?_, hg⟩
  apply holomorphic_ode_unique_at V hV g f (U ∩ ball c δ)
    (hU.inter isOpen_ball) (hconv.inter (convex_ball c δ)).isPreconnected
    c ⟨hcU, mem_ball_self hδ⟩
    (fun z hz => hg z hz.2) (fun z hz => hf z hz.1)
  simpa only [g, sub_self] using hG0
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology BigOperators
namespace EHP
theorem finite_mobius_values_locally_bounded (S : Finset ℂ) (v : ℂ → ℂ) (ξ : ℂ)
    (hpole : ∀ ζ ∈ S, 1 - ξ * v ζ ≠ 0) :
    ∃ M : ℝ, ∀ᶠ β in 𝓝 ξ, ∀ ζ ∈ S, ‖mobius β (v ζ)‖ ≤ M := by
  let M : ℝ := ∑ ζ ∈ S, (‖mobius ξ (v ζ)‖ + 1)
  refine ⟨M, (eventually_all_finset S).mpr ?_⟩
  intro ζ hζ
  have hc := (mobius_parameter_hasDerivAt (hpole ζ hζ)).continuousAt.norm
  have H := hc.eventually_lt_const (by linarith : ‖mobius ξ (v ζ)‖ < ‖mobius ξ (v ζ)‖ + 1)
  filter_upwards [H] with β hβ
  exact hβ.le.trans (Finset.single_le_sum (f := fun η => ‖mobius ξ (v η)‖ + 1)
    (fun η _ => by positivity) hζ)
theorem mobius_polynomial_coefficients_extend (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ W : Set ℂ, ∃ a : ℂ → Fin n → ℂ, IsOpen W ∧ ξ ∈ W ∧
      EqOn a (fun β => Polynomial.toFn n (F β)) (ball (0 : ℂ) 1 ∩ W) ∧
      AnalyticOnNhd ℂ a W ∧
      ∀ β ∈ W, HasDerivAt a (targetVectorField n (X ^ 2) (a β)) β := by
  classical
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
  let S := (F 0).derivative.roots.toFinset
  have hroot (ζ : ℂ) : ζ ∈ S ↔ IsCriticalPoint (F 0) ζ := by
    simp only [S, Multiset.mem_toFinset, mem_roots hne, IsRoot, IsCriticalPoint]
  obtain ⟨M, hM⟩ := finite_mobius_values_locally_bounded S (F 0).eval ξ
    (fun ζ hζ => hpole ζ ((hroot ζ).mp hζ))
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.mp hM
  obtain ⟨B, hB⟩ := exists_norm_bound_of_critical_values n hn M
  let a₀ : ℂ → Fin n → ℂ := fun β => Polynomial.toFn n (F β)
  have hrecon (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) : monicFromCoefficients n (a₀ β) = F β :=
    monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1
  have hode (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1) :
      HasDerivAt a₀ (targetVectorField n (X ^ 2) (a₀ β)) β := by
    apply hasDerivAt_pi.mpr
    intro j
    simpa only [targetVectorField, targetRemainder, pow_comp, X_comp,
      hrecon β hβ, deformationRemainder] using! hder j β hβ
  have hbound (β : ℂ) (hβ : β ∈ ball (0 : ℂ) 1 ∩ ball ξ ε) : ‖a₀ β‖ ≤ B := by
    apply hB
    change IsCentered (monicFromCoefficients n (a₀ β)) ∧ _
    rw [hrecon β hβ.1]
    refine ⟨(hF β hβ.1).2.2, ?_⟩
    intro ζ hζ
    obtain ⟨η, hη, heq⟩ := critical_value_of_mobius_flow n hn F (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected h0
      (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
      (fun t ht η hη => mobius_denominator_ne_zero (by simpa using ht)
        (hcv η ((mem_roots hne).mp hη))) β hβ.1 ζ hζ
    rw [heq]
    exact hεM hβ.2 η ((hroot η).mpr hη)
  have hclosure : ξ ∈ closure (ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl]
  obtain ⟨W, a, hW, hξW, heq, ha⟩ := holomorphic_ode_extends_at_boundary
    (targetVectorField n (X ^ 2)) (analytic_targetVectorField n (by omega) (X ^ 2))
    a₀ (ball (0 : ℂ) 1) isOpen_ball (convex_ball (0 : ℂ) 1) ξ hclosure hode ε B hε hbound
  refine ⟨W, a, hW, hξW, heq, ?_, ha⟩
  exact (show DifferentiableOn ℂ a W from
    fun β hβ => (ha β hβ).differentiableAt.differentiableWithinAt).analyticOnNhd hW
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem exists_mobius_boundary_polynomial (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (Polynomial.toFn n p)) := by
  obtain ⟨W, a, hW, hξW, heq, han, _⟩ :=
    mobius_polynomial_coefficients_extend n hn F hF hder hcv ξ hξ hpole
  have hevent : (fun β => Polynomial.toFn n (F β)) =ᶠ[𝓝[ball (0 : ℂ) 1] ξ] a := by
    filter_upwards [show W ∈ 𝓝[ball (0 : ℂ) 1] ξ from nhdsWithin_le_nhds (hW.mem_nhds hξW),
      self_mem_nhdsWithin] with β hβW hβ
    exact (heq ⟨hβ, hβW⟩).symm
  have hlim : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (a ξ)) :=
    ((han ξ hξW).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hevent.symm
  have : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
  have htop : a ξ ⟨n - 1, by omega⟩ = 0 := by
    apply tendsto_nhds_unique ((continuous_apply ⟨n - 1, by omega⟩).tendsto (a ξ) |>.comp hlim)
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with β hβ
    change 0 = (F β).coeff (n - 1)
    have H := (hF β hβ).2.2
    simpa only [IsCentered, (hF β hβ).2.1] using H.symm
  refine ⟨monicFromCoefficients n (a ξ), monicFromCoefficients_monic n _,
    monicFromCoefficients_natDegree n _, (monicFromCoefficients_centered n (by omega) _).mpr htop, ?_⟩
  simpa only [toFn_monicFromCoefficients] using hlim
end EHP
end
end
section
noncomputable section
open Polynomial Metric Set Filter
open scoped Topology
namespace EHP
theorem boundary_critical_resultant (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ ≤ 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0)
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n)
    (hlim : Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (Polynomial.toFn n p))) (w : ℂ) :
    criticalResultant n p w =
      ((F 0).derivative.roots.map (fun ζ => mobius ξ ((F 0).eval ζ) - w)).prod := by
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hne : (F 0).derivative ≠ 0 := derivative_ne_zero.mpr (by rw [(hF 0 h0).2.1]; omega)
  have hnb : NeBot (𝓝[ball (0 : ℂ) 1] ξ) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_ball (0 : ℂ) one_ne_zero]
    simp only [mem_closedBall, dist_zero_right, hξ, le_refl])
  have hrecon := monicFromCoefficients_toFn_of_degree p n hp hd
  have hl₀ := ((analytic_criticalResultant n w) (Polynomial.toFn n p)
    (mem_univ _)).continuousAt.tendsto.comp hlim
  simp only [hrecon] at hl₀
  have hl : Tendsto (fun β => criticalResultant n (F β) w)
      (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 (criticalResultant n p w)) := by
    apply hl₀.congr'
    filter_upwards [self_mem_nhdsWithin] with β hβ
    simp only [Function.comp_apply,
      monicFromCoefficients_toFn_of_degree (F β) n (hF β hβ).1 (hF β hβ).2.1]
  have hr : Tendsto
      (fun β => ((F 0).derivative.roots.map (fun ζ => mobius β ((F 0).eval ζ) - w)).prod)
      (𝓝[ball (0 : ℂ) 1] ξ)
      (𝓝 (((F 0).derivative.roots.map (fun ζ => mobius ξ ((F 0).eval ζ) - w)).prod)) := by
    apply tendsto_multiset_prod
    intro ζ hζ
    exact ((mobius_parameter_hasDerivAt (hpole ζ ((mem_roots hne).mp hζ))).continuousAt.sub
      continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique (hl.congr' ?_) hr
  filter_upwards [self_mem_nhdsWithin] with β hβ
  exact mobius_flow_critical_resultant n hn F (ball (0 : ℂ) 1) isOpen_ball
    (convex_ball (0 : ℂ) 1).isPreconnected h0
    (fun t ht => ⟨(hF t ht).1, (hF t ht).2.1⟩) (hF 0 h0).2.2 hder
    (fun t ht ζ hζ => mobius_denominator_ne_zero (by simpa using ht)
      (hcv ζ ((mem_roots hne).mp hζ))) w β hβ
theorem mobius_unit_value_on_limiting_line (ξ v : ℂ) (hξ : ‖ξ‖ = 1)
    (hv : ‖v‖ = 1) (hpole : 1 - ξ * v ≠ 0) :
    (ξ * mobius ξ v).re = -(1 / 2 : ℝ) := by
  have hcancel : mobius ξ v * (1 - ξ * v) = v := div_mul_cancel₀ v hpole
  have he : mobius ξ v = v * (1 + ξ * mobius ξ v) := by
    linear_combination hcancel
  have hnorm : ‖mobius ξ v‖ = ‖1 + ξ * mobius ξ v‖ := by
    calc
      ‖mobius ξ v‖ = ‖v * (1 + ξ * mobius ξ v)‖ := congrArg norm he
      _ = ‖1 + ξ * mobius ξ v‖ := by rw [norm_mul, hv, one_mul]
  have H := (norm_eq_norm_one_add_iff ξ (mobius ξ v)).mp hnorm
  rw [hξ] at H
  nlinarith
theorem exists_mobius_boundary_polynomial_on_line (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (Polynomial.toFn n p)) ∧
      ∀ ζ, IsCriticalPoint p ζ → (ξ * p.eval ζ).re = -(1 / 2 : ℝ) := by
  obtain ⟨p, hp, hd, hc, hlim⟩ := exists_mobius_boundary_polynomial n hn F hF hder
    (fun ζ hζ => (hcv ζ hζ).le) ξ hξ hpole
  refine ⟨p, hp, hd, hc, hlim, ?_⟩
  intro ζ hζ
  have H := boundary_critical_resultant n hn F hF hder (fun η hη => (hcv η hη).le)
    ξ hξ hpole p hp hd hlim (p.eval ζ)
  rw [criticalResultant_eq_zero_of_critical n hn p hp hd ζ hζ] at H
  obtain ⟨η, hη, he⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp H.symm)
  have h0 : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hη' : IsCriticalPoint (F 0) η := (mem_roots (derivative_ne_zero.mpr
    (by rw [(hF 0 h0).2.1]; omega))).mp hη
  rw [← sub_eq_zero.mp he]
  exact mobius_unit_value_on_limiting_line ξ ((F 0).eval η) hξ (hcv η hη') (hpole η hη')
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set Metric
open scoped Topology ENNReal NNReal ComplexConjugate
namespace EHP
theorem tendsto_coefficients_of_toFn (n : ℕ) (F : ℂ → ℂ[X])
    (p : ℂ[X]) (hp : p.Monic) (hd : p.natDegree = n) (l : Filter ℂ)
    (hF : ∀ᶠ β in l, (F β).Monic ∧ (F β).natDegree = n)
    (hlim : Tendsto (fun β => Polynomial.toFn n (F β)) l (𝓝 (Polynomial.toFn n p)))
    (j : ℕ) : Tendsto (fun β => (F β).coeff j) l (𝓝 (p.coeff j)) := by
  have H := ((continuous_monicFromCoefficients_coeff n j).tendsto
    (Polynomial.toFn n p)).comp hlim
  rw [monicFromCoefficients_toFn_of_degree p n hp hd] at H
  apply H.congr'
  filter_upwards [hF] with β hβ
  simp only [Function.comp_apply,
    monicFromCoefficients_toFn_of_degree (F β) n hβ.1 hβ.2]
theorem unit_mul_conj (ξ : ℂ) (hξ : ‖ξ‖ = 1) : ξ * conj ξ = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hξ]
  norm_num
theorem mobius_antipodal_value (ξ : ℂ) (hξ : ‖ξ‖ = 1) :
    mobius ξ (-conj ξ) = -conj ξ / 2 := by
  have he : 1 - ξ * (-conj ξ) = 2 := by
    rw [mul_neg, unit_mul_conj ξ hξ]
    norm_num
  simp only [mobius, he]
theorem limiting_line_parametrization (ξ : ℂ) (hξ : ‖ξ‖ = 1) :
    range (fun t : ℝ => -conj ξ / 2 + conj (I * ξ) * (t : ℂ)) =
      {w : ℂ | (ξ * w).re = -(1 / 2 : ℝ)} := by
  have hmul := unit_mul_conj ξ hξ
  have hne : ξ ≠ 0 := by intro h; simp only [h, norm_zero] at hξ; norm_num at hξ
  have hu : ξ * conj (I * ξ) = -I := by
    rw [map_mul, conj_I]
    calc
      ξ * (-I * conj ξ) = -I * (ξ * conj ξ) := by ring
      _ = -I := by rw [hmul, mul_one]
  have hc : ξ * (-conj ξ / 2) = -(1 / 2 : ℂ) := by
    rw [← mul_div_assoc, mul_neg, hmul, neg_div]
  have he (t : ℝ) : ξ * (-conj ξ / 2 + conj (I * ξ) * (t : ℂ)) =
      -(1 / 2 : ℂ) - I * (t : ℂ) := by
    rw [mul_add, ← mul_assoc, hc, hu]
    ring
  ext w
  constructor
  · rintro ⟨t, rfl⟩
    change (ξ * (-conj ξ / 2 + conj (I * ξ) * (t : ℂ))).re = _
    rw [he]
    norm_num
  · intro hw
    refine ⟨-(ξ * w).im, ?_⟩
    apply mul_left_cancel₀ hne
    rw [he]
    apply Complex.ext
    · simpa using hw.symm
    · simp
theorem exists_mobius_boundary_length_limit (n : ℕ) (hn : 2 ≤ n)
    (F : ℂ → ℂ[X])
    (hF : ∀ β ∈ ball (0 : ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ IsCentered (F β))
    (hder : ∀ j β, β ∈ ball (0 : ℂ) 1 → HasDerivAt (fun t => (F t).coeff j)
      ((deformationRemainder (F β)).coeff j) β)
    (hcv : ∀ ζ, IsCriticalPoint (F 0) ζ → ‖(F 0).eval ζ‖ = 1)
    (ξ : ℂ) (hξ : ‖ξ‖ = 1)
    (hpole : ∀ ζ, IsCriticalPoint (F 0) ζ → 1 - ξ * (F 0).eval ζ ≠ 0) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = n ∧ IsCentered p ∧
      Tendsto (fun β => Polynomial.toFn n (F β)) (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (Polynomial.toFn n p)) ∧
      (∀ ζ, IsCriticalPoint p ζ → (ξ * p.eval ζ).re = -(1 / 2 : ℝ)) ∧
      Tendsto (fun β => (1 - ‖β‖ ^ 2) ^ (-(n : ℝ)⁻¹) *
        ((length (model n)).toReal -
          (length (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β))).toReal))
        (𝓝[ball (0 : ℂ) 1] ξ)
        (𝓝 (affineLineDeficit p (-conj ξ / 2) (conj (I * ξ)))) := by
  obtain ⟨p, hp, hd, hcenter, hc, hline⟩ :=
    exists_mobius_boundary_polynomial_on_line n hn F hF hder hcv ξ hξ hpole
  refine ⟨p, hp, hd, hcenter, hc, hline, ?_⟩
  have hcoeff := tendsto_coefficients_of_toFn n F p hp hd (𝓝[ball (0 : ℂ) 1] ξ)
    (by filter_upwards [self_mem_nhdsWithin] with β hβ; exact ⟨(hF β hβ).1, (hF β hβ).2.1⟩) hc
  have hv : ‖-conj ξ‖ = 1 := by simpa only [norm_neg, norm_conj] using hξ
  have hvpole : 1 - ξ * (-conj ξ) ≠ 0 := by
    rw [mul_neg, unit_mul_conj ξ hξ]
    norm_num
  have H := tendsto_normalized_mobius_length_difference F p hp (by rwa [hd])
    (fun β hβ => ⟨(hF β hβ).1, (hF β hβ).2.1.trans hd.symm, (hF β hβ).2.2⟩)
    ξ hξ hcoeff (-conj ξ) hv hvpole
  simpa only [hd, mobius_antipodal_value ξ hξ] using H
theorem radial_normalized_mobius_length_limit (n : ℕ) (F : ℂ → ℂ[X])
    (ξ : ℂ) (hξ : ‖ξ‖ = 1) (D : ℝ)
    (hlim : Tendsto (fun β => (1 - ‖β‖ ^ 2) ^ (-(n : ℝ)⁻¹) *
      ((length (model n)).toReal -
        (length (circleNormalizedPolynomial (F β) β (circleNormalizationScale n β))).toReal))
      (𝓝[ball (0 : ℂ) 1] ξ) (𝓝 D)) :
    Tendsto (fun r : ℝ => (1 - r ^ 2) ^ (-(n : ℝ)⁻¹) *
      ((length (model n)).toReal -
        (length (circleNormalizedPolynomial (F ((r : ℂ) * ξ)) ((r : ℂ) * ξ)
          (circleNormalizationScale n ((r : ℂ) * ξ)))).toReal))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 D) := by
  have hcont : Tendsto (fun r : ℝ => (r : ℂ) * ξ) (𝓝 1) (𝓝 ξ) := by
    simpa only [ofReal_one, one_mul] using (Complex.continuous_ofReal.tendsto 1).mul_const ξ
  have ht : Tendsto (fun r : ℝ => (r : ℂ) * ξ) (𝓝[Ioo (0 : ℝ) 1] 1)
      (𝓝[ball (0 : ℂ) 1] ξ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hcont.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [mem_ball, dist_zero_right, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hr.1, hξ, mul_one] using hr.2
  apply (hlim.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply, norm_mul, norm_real, Real.norm_eq_abs,
    abs_of_pos hr.1, hξ, mul_one]
end EHP
end
end
