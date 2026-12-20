import Conjectures.Erdos.P114.M0388
import Conjectures.Erdos.P114.M0311
import Conjectures.Erdos.P114.M0346
import Conjectures.Erdos.P114.M0473
import Conjectures.Erdos.P114.M0490
import Conjectures.Erdos.P114.M0474
import Conjectures.Erdos.P114.M0418
import Conjectures.Erdos.P114.M0336
import Conjectures.Erdos.P114.M0609
import Mathlib.MeasureTheory.Integral.DominatedConvergence
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics
open scoped Topology ENNReal NNReal
namespace EHP
theorem centered_projection_deficit_spec_of_direction (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hcenter : IsCentered p) (θ : ℝ)
    (hcount : ∀ h : ℝ, curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h ≤ p.natDegree)
    (hθ : ∀ u ∈ nthRootsFinset (2*p.natDegree) (1:ℂ), normalProjection θ u≠0)
    (D : ℝ)
    (hD : Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ*R-
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 D)) :
    0 ≤ D ∧ ENNReal.ofReal D = ∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h := by
  classical
  obtain ⟨f, R₀, hR₀, hinj, hall, hcover, hO, hO'⟩ :=
    exists_centered_exterior_cover p hp hn hcenter
  let U := nthRootsFinset (2 * p.natDegree) (1 : ℂ)
  have hn2 : 0 < 2 * p.natDegree := by omega
  have hunit (u : ℂ) (hu : u ∈ U) : ‖u‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hu) hn2.ne'
  have hcard : U.card = 2 * p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2 * p.natDegree) hn2.ne').card_nthRootsFinset
  let ε : ℂ → ℝ := fun u => if 0 < normalProjection θ u then 1 else -1
  have heps (u : ℂ) : ε u = 1 ∨ ε u = -1 := by
    dsimp [ε]
    split_ifs <;> simp
  have hsign (u : ℂ) : ε u * normalProjection θ u = |normalProjection θ u| := by
    dsimp [ε]
    split_ifs with hpos
    · simp [abs_of_pos hpos]
    · simp [abs_of_nonpos (le_of_not_gt hpos)]
  have hepspos (u : ℂ) (hu : u ∈ U) : 0 < ε u * normalProjection θ u := by
    rw [hsign]
    exact abs_pos.mpr (hθ u hu)
  have hepsne (u : ℂ) (hu : u ∈ U) : ε u ≠ 0 := by
    intro hz
    have hh := hepspos u hu
    simp [hz] at hh
  have hevent : ∀ᶠ a : ℝ in atTop, ∀ u ∈ U,
      StrictMonoOn (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) (Set.Ici a) ∧
      (fun r : ℝ => ε u * normalProjection θ (f (u * (r : ℂ)))) '' Set.Ioi a =
        Set.Ioi (ε u * normalProjection θ (f (u * (a : ℂ)))) := by
    apply (eventually_all_finset U).mpr
    intro u hu
    obtain ⟨R, hR, hRbase, hh⟩ := projected_ray_eventually_halfline f R₀
      (fun w hw => (hall w hw).1) hO hO' u (hunit u hu) θ (ε u) (hepspos u hu)
    filter_upwards [eventually_ge_atTop R] with a ha
    exact hh a ha
  have hbound : ∀ᶠ b : ℝ in atTop,
      (projectionLength (inverseLineTruncation p b) θ ≤
        ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) ∧
      (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h) =
      ENNReal.ofReal ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) := by
    filter_upwards [hevent, eventually_ge_atTop R₀] with b hb hbR
    have hbp : 0 < b := hR₀.trans_le hbR
    have hinjb : Set.InjOn f {w | b ≤ ‖w‖} := hinj.mono (fun w hw => hbR.trans hw)
    have hpowerb : ∀ w, b ≤ ‖w‖ → p.eval (f w) = w ^ p.natDegree :=
      fun w hw => (hall w (hbR.trans hw)).2
    have hcompact : IsCompact (inverseLineTruncation p b) :=
      (p.isProperMap_eval (natDegree_pos_iff_degree_pos.mp hn)).isCompact_preimage
        (isCompact_Icc.image Complex.continuous_ofReal)
    have hmeas := polynomial_projection_count_aemeasurable p hn _ hcompact.measurableSet
      (fun z hz => ((mem_inverseLineTruncation p b z).mp hz).1) θ
    have heq (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h =
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h :=
      (inverse_real_intersection_decomposition p hn f b θ hbp hinjb hpowerb ε
        hepsne (fun u hu => (hb u hu).1) (fun u hu => (hb u hu).2) h).symm
    have hcount' (h : ℝ) : curveIntersectionCount (inverseLineTruncation p b) θ h +
        ∑ u ∈ U, halflineCount (ε u) (normalProjection θ (f (u * (b : ℂ)))) h ≤ p.natDegree := by
      rw [heq]
      exact hcount h
    refine ⟨projectionLength_le_signed_endpoints U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount', ?_⟩
    have hh := missing_intersections_integral U p.natDegree hcard _ hcompact θ hmeas
      ε (fun u => normalProjection θ (f (u * (b : ℂ)))) (fun u _ => heps u) hcount'
    simpa only [heq] using hh
  have herror : Tendsto (fun b : ℝ => modelProjectionSlope p.natDegree θ * b -
      ∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) atTop (𝓝 0) := by
    have hterm (u : ℂ) (hu : u ∈ U) : Tendsto
        (fun b : ℝ => ε u * (b * normalProjection θ u - normalProjection θ (f (u * (b : ℂ)))))
        atTop (𝓝 0) := by
      have ht := (projected_ray_position_error_tendsto_zero f hO u (hunit u hu) θ).neg.const_mul (ε u)
      simpa only [neg_sub, neg_zero, mul_zero] using ht
    have ht := tendsto_finsetSum U hterm
    simp only [Finset.sum_const_zero] at ht
    apply ht.congr'
    apply Filter.Eventually.of_forall
    intro b
    dsimp only [modelProjectionSlope]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u hu
    rw [← hsign u]
    ring
  have hnonneg : 0 ≤ D := by
    apply le_of_tendsto_of_tendsto herror hD
    filter_upwards [hbound] with b hb
    exact sub_le_sub_left hb.1 _
  refine ⟨hnonneg, ?_⟩
  have hrealend : Tendsto (fun b : ℝ =>
      (∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ) atTop (𝓝 (D)) := by
    have ht := hD.sub herror
    rw [sub_zero] at ht
    apply ht.congr'
    exact Filter.Eventually.of_forall (fun _ => by ring)
  have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hrealend
  have hconst : Tendsto (fun b : ℝ => ENNReal.ofReal
      ((∑ u ∈ U, ε u * normalProjection θ (f (u * (b : ℂ)))) -
        projectionLength (inverseLineTruncation p b) θ)) atTop
      (𝓝 (∫⁻ h : ℝ, (p.natDegree : ℝ≥0∞) -
        curveIntersectionCount {z : ℂ | (p.eval z).im = 0} θ h)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hbound] with b hb
    exact hb.2
  exact tendsto_nhds_unique hof hconst
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem polynomial_intersection_bound_of_sin (p : ℂ[X]) (hp : p.Monic)
    (θ : ℝ) (hθ : Real.sin ((p.natDegree:ℝ)*θ)≠0) (h : ℝ) :
    curveIntersectionCount {z : ℂ | (p.eval z).im=0} θ h ≤ p.natDegree := by
  have he : (Complex.exp ((θ:ℂ)*Complex.I)^p.natDegree).im=
      Real.sin ((p.natDegree:ℝ)*θ) := by
    rw [← Complex.exp_nat_mul]
    simpa [Complex.ofReal_mul,mul_assoc] using
      Complex.exp_ofReal_mul_I_im ((p.natDegree:ℝ)*θ)
  obtain ⟨hf,hc⟩ := realSlice_ncard_le_of_direction p hp (Complex.exp_ne_zero _)
    (by rwa [he]) h
  rw [polynomial_intersection_count_eq,← hf.cast_ncard_eq]
  exact_mod_cast hc
theorem sampled_direction_injective (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    Function.Injective (fun θ : ℝ => θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) := by
  have hm0 : (0:ℝ)<m := by exact_mod_cast hm
  intro x y h
  have he : ((m:ℝ)+(k:ℝ))*(x-y)=0 := by
    have hh := congrArg (fun t : ℝ => t*(m:ℝ)) h
    field_simp at hh
    nlinarith
  have hmk : (m:ℝ)+(k:ℝ)≠0 := ne_of_gt (by positivity)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hmk)
theorem ae_sampled_directions (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    ∀ᵐ θ : ℝ,
      Real.sin ((m:ℝ)*(θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))≠0 ∧
      ∀ u ∈ nthRootsFinset (2*m) (1:ℂ),
        normalProjection (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) u≠0 := by
  have hinj := sampled_direction_injective m k hm ψ
  have hs : ∀ᵐ θ : ℝ, Real.sin ((m:ℝ)*(θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))≠0 := by
    rw [ae_iff]
    simpa only [not_not,mem_preimage,mem_ofPred_eq] using!
      ((countable_zero_slice_directions m hm).preimage hinj).measure_zero volume
  have hu : ∀ᵐ θ : ℝ, ∀ u ∈ nthRootsFinset (2*m) (1:ℂ),
      normalProjection (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)) u≠0 := by
    apply (eventually_all_finset _).mpr
    intro u hum
    have hn2 : 0 < 2*m := by omega
    have hunorm : ‖u‖=1 := Complex.norm_eq_one_of_pow_eq_one
      ((mem_nthRootsFinset hn2 1).mp hum) hn2.ne'
    have hun : u≠0 := by intro hz; simp [hz] at hunorm
    rw [ae_iff]
    simpa only [not_not,mem_preimage,mem_ofPred_eq] using!
      ((countable_zero_projection_directions u hun).preimage hinj).measure_zero volume
  exact hs.and hu
end EHP
end
end
section
noncomputable section
open Polynomial MeasureTheory Filter Metric Asymptotics Set
open scoped Topology ENNReal NNReal
namespace EHP
theorem projection_renormalized_limit_rate (p : ℂ[X]) (hn : 0 < p.natDegree)
    (f : ℂ → ℂ) (C T θ D : ℝ) (hC : 0 ≤ C) (hT : 0 < T)
    (hinj : InjOn f {w | T ≤ ‖w‖})
    (han : ∀ w : ℂ, T ≤ ‖w‖ → AnalyticAt ℂ f w)
    (hpower : ∀ w : ℂ, T ≤ ‖w‖ → p.eval (f w)=w^p.natDegree)
    (hb : ∀ w : ℂ, T ≤ ‖w‖ → ‖deriv f w-1‖ ≤ C/‖w‖^2)
    (hD : Tendsto (fun R : ℝ => modelProjectionSlope p.natDegree θ*R-
      projectionLength (inverseLineTruncation p R) θ) atTop (𝓝 D)) :
    |modelProjectionSlope p.natDegree θ*T-projectionLength (inverseLineTruncation p T) θ-D| ≤
      2*(p.natDegree:ℝ)*C/T := by
  classical
  let U := nthRootsFinset (2*p.natDegree) (1:ℂ)
  have hn2 : 0 < 2*p.natDegree := by omega
  have hcard : U.card=2*p.natDegree :=
    (Complex.isPrimitiveRoot_exp (2*p.natDegree) hn2.ne').card_nthRootsFinset
  have hu (u : ℂ) (hum : u ∈ U) : ‖u‖=1 :=
    Complex.norm_eq_one_of_pow_eq_one ((mem_nthRootsFinset hn2 1).mp hum) hn2.ne'
  have htail (u : ℂ) (hum : u ∈ U) :=
    uniform_ray_derivative_tail f C T hC hb u (hu u hum) T hT le_rfl
  have hgi (u : ℂ) (hum : u ∈ U) :
      IntegrableOn (fun r : ℝ => ‖deriv f (u*(r:ℂ))-1‖) (Ici T) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr (htail u hum).1
  have hei (u : ℂ) (hum : u ∈ U) : IntegrableOn
      (fun r : ℝ => |normalProjection θ (u*deriv f (u*(r:ℂ)))|-|normalProjection θ u|)
      (Ici T) := by
    have hm : Measurable (fun r : ℝ =>
        |normalProjection θ (u*deriv f (u*(r:ℂ)))|-|normalProjection θ u|) := by
      unfold normalProjection
      fun_prop
    apply (hgi u hum).mono' hm.aestronglyMeasurable
    exact Eventually.of_forall (fun r => by
      simpa only [Real.norm_eq_abs] using
        (projected_speed_error_bound θ u (deriv f (u*(r:ℂ))) (hu u hum)))
  have hbound (b : ℝ) (hTb : T ≤ b) :
      |(modelProjectionSlope p.natDegree θ*T-projectionLength (inverseLineTruncation p T) θ)-
        (modelProjectionSlope p.natDegree θ*b-projectionLength (inverseLineTruncation p b) θ)| ≤
        2*(p.natDegree:ℝ)*C/T := by
    have he := inverse_line_projection_renormalized_identity p hn f T b θ hT hTb hinj han hpower
    rw [he,sub_sub_cancel]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _u ∈ U, C/T := by
        apply Finset.sum_le_sum
        intro u hum
        have h := interval_integral_bound_by_tail T b hTb (hei u hum) (hgi u hum)
          (fun r _ => projected_speed_error_bound θ u (deriv f (u*(r:ℂ))) (hu u hum))
        rw [integral_Ici_eq_integral_Ioi] at h
        exact h.trans (htail u hum).2
      _ = _ := by simp only [Finset.sum_const,hcard,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]; ring
  apply le_of_tendsto ((tendsto_const_nhds.sub hD).abs)
  filter_upwards [eventually_ge_atTop T] with b hbT
  exact hbound b hbT
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
theorem exists_rotated_projection_uniform_rate (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ a θ T : ℝ, R ≤ T →
      Real.sin ((p.natDegree:ℝ)*(θ-a))≠0 →
      (∀ u ∈ nthRootsFinset (2*p.natDegree) (1:ℂ), normalProjection (θ-a) u≠0) →
      (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
        polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h)<⊤ ∧
      |modelProjectionSlope p.natDegree (θ-a)*T-
        projectionLength (targetDiskLineSlice p ((p.natDegree:ℝ)*a) T) θ-
        (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
          polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h).toReal| ≤ C/T := by
  obtain ⟨f,R₀,hR₀,hinj,hall,_,hO,hO'⟩ := exists_centered_exterior_cover p hp hn hc
  obtain ⟨C,R₁,hC,hR₁,hb⟩ := exterior_uniform_position_derivative f hO hO'
  let R := max R₀ R₁
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  have hnr : (0:ℝ)<p.natDegree := by exact_mod_cast hn
  refine ⟨2*(p.natDegree:ℝ)*C,R,by positivity,hR,?_⟩
  intro a θ T hRT hs hdir
  let v := Complex.exp ((a:ℂ)*Complex.I)
  let q := rotatedMonic p a
  let g := rotatedExteriorInverse f v
  have hv : ‖v‖=1 := Complex.norm_exp_ofReal_mul_I a
  have hv0 : v≠0 := Complex.exp_ne_zero _
  have hqdeg : q.natDegree=p.natDegree := rotatedMonic_natDegree p a
  have hqn : 0 < q.natDegree := by rwa [hqdeg]
  have hqm : q.Monic := rotatedMonic_monic p hp a
  have hqc : IsCentered q := rotatedMonic_centered p hc a
  have hT : 0 < T := hR.trans_le hRT
  have h0T : R₀ ≤ T := (le_max_left _ _).trans hRT
  have h1T : R₁ ≤ T := (le_max_right _ _).trans hRT
  have hfinj : InjOn f {w | T ≤ ‖w‖} := hinj.mono (fun w hw => h0T.trans hw)
  have hginj : InjOn g {w | T ≤ ‖w‖} := rotatedExteriorInverse_injective f v hv T hfinj
  have hgan (w : ℂ) (hw : T ≤ ‖w‖) : AnalyticAt ℂ g w := by
    apply rotatedExteriorInverse_analytic
    apply (hall _ ?_).1
    rw [norm_mul,hv,one_mul]
    exact h0T.trans hw
  have hgp (w : ℂ) (hw : T ≤ ‖w‖) : q.eval (g w)=w^q.natDegree := by
    rw [hqdeg]
    apply rotatedExteriorInverse_power p f v w hv0
    apply (hall _ ?_).2
    rw [norm_mul,hv,one_mul]
    exact h0T.trans hw
  have hgb (w : ℂ) (hw : T ≤ ‖w‖) : ‖deriv g w-1‖≤C/‖w‖^2 := by
    apply rotatedExteriorInverse_derivative_bound f C T
      (fun w hw => (hall w (h0T.trans hw)).1)
      (fun w hw => (hb w (h1T.trans hw)).2) v hv w hw
  obtain ⟨D,hD⟩ := exists_centered_projection_deficit_limits q hqm hqn hqc
  have hcount : ∀ h : ℝ, curveIntersectionCount {z : ℂ | (q.eval z).im=0} (θ-a) h≤q.natDegree :=
    fun h => polynomial_intersection_bound_of_sin q hqm (θ-a) (by simpa [hqdeg] using hs) h
  have hspec := centered_projection_deficit_spec_of_direction q hqm hqn hqc (θ-a)
    hcount (by simpa only [hqdeg] using hdir) (D (θ-a)) (hD (θ-a))
  have he : (∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-
      polynomialAngularCount p ((p.natDegree:ℝ)*a) θ h).toReal=D (θ-a) := by
    have hh := hspec.2
    dsimp only [q] at hh
    simp only [rotatedMonic_natDegree,rotatedMonic_intersection_count] at hh
    rw [← hh,ENNReal.toReal_ofReal hspec.1]
  have hr := projection_renormalized_limit_rate q hqn g C T (θ-a) (D (θ-a))
    hC.le hT hginj hgan hgp hgb (hD (θ-a))
  dsimp only [q] at hr
  refine ⟨?_,?_⟩
  · have hh := hspec.2
    dsimp only [q] at hh
    simp only [rotatedMonic_natDegree,rotatedMonic_intersection_count] at hh
    rw [← hh]
    exact ENNReal.ofReal_lt_top
  · simpa only [he,rotatedMonic_natDegree,rotatedMonic_truncated_projection] using! hr
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
def sampledProjectionDeficit (p : ℂ[X]) (k : ℕ) (ψ θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ h : ℝ, (p.natDegree:ℝ≥0∞)-polynomialAngularCount p (ψ-(k:ℝ)*θ) θ h
theorem measurable_sampledProjectionDeficit (p : ℂ[X]) (k : ℕ) (ψ : ℝ) :
    Measurable (sampledProjectionDeficit p k ψ) := by
  have hm : Measurable (fun v : ℝ × ℝ =>
      polynomialAngularCount p (ψ-(k:ℝ)*v.1) v.1 v.2) := by
    simpa only [Function.comp_def] using! (measurable_polynomialAngularCount p).comp
      (show Measurable (fun v : ℝ × ℝ => (ψ-(k:ℝ)*v.1,v)) by fun_prop)
  exact (measurable_const.sub hm).lintegral_prod_right
theorem sampled_projection_uniform_rate (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (k : ℕ) (ψ : ℝ) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ᵐ θ : ℝ,
      sampledProjectionDeficit p k ψ θ<⊤ ∧ ∀ T : ℝ, R ≤ T →
        |modelProjectionSlope p.natDegree (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))*T-
          projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ-
          (sampledProjectionDeficit p k ψ θ).toReal|≤C/T := by
  obtain ⟨C,R,hC,hR,hr⟩ := exists_rotated_projection_uniform_rate p hp hn hc
  refine ⟨C,R,hC,hR,?_⟩
  filter_upwards [ae_sampled_directions p.natDegree k hn ψ] with θ hθ
  have hm : (p.natDegree:ℝ)≠0 := by exact_mod_cast hn.ne'
  have he : (p.natDegree:ℝ)*((ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))=ψ-(k:ℝ)*θ := by field_simp
  have hh (T : ℝ) (hT : R≤T) := hr ((ψ-(k:ℝ)*θ)/(p.natDegree:ℝ)) θ T hT hθ.1 hθ.2
  simp only [he] at hh
  exact ⟨(hh R le_rfl).1,fun T hT => (hh T hT).2⟩
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Set
open scoped Topology
namespace EHP
theorem continuous_modelProjectionSlope (m : ℕ) : Continuous (modelProjectionSlope m) := by
  unfold modelProjectionSlope normalProjection
  fun_prop
theorem modelProjectionSlope_periodic (m : ℕ) (hm : 0 < m) :
    Function.Periodic (modelProjectionSlope m) (Real.pi/(m:ℝ)) := by
  classical
  let a := Real.pi/(m:ℝ)
  let v := Complex.exp ((a:ℂ)*Complex.I)
  let U := nthRootsFinset (2*m) (1:ℂ)
  have hm0 : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have hn : 0 < 2*m := by omega
  have hv0 : v≠0 := Complex.exp_ne_zero _
  have hv : v^(2*m)=1 := by
    dsimp [v,a]
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 1
    congr 1
    push_cast
    field_simp
  intro θ
  have hperm : (∑ u ∈ U, |normalProjection (θ+a) (v*u)|)=
      ∑ u ∈ U, |normalProjection (θ+a) u| := by
    apply Finset.sum_bij (fun u _ => v*u)
    · intro u hu
      apply (mem_nthRootsFinset hn 1).mpr
      rw [mul_pow,hv,(mem_nthRootsFinset hn 1).mp hu,one_mul]
    · intro u hu w hw he
      exact mul_left_cancel₀ hv0 he
    · intro w hw
      refine ⟨v⁻¹*w,?_,by simp [hv0]⟩
      apply (mem_nthRootsFinset hn 1).mpr
      rw [mul_pow,inv_pow,hv,inv_one,one_mul]
      exact (mem_nthRootsFinset hn 1).mp hw
    · intro u hu
      rfl
  change (∑ u ∈ U, |normalProjection (θ+a) u|)=∑ u ∈ U, |normalProjection θ u|
  rw [← hperm]
  apply Finset.sum_congr rfl
  intro u hu
  exact congrArg abs (normalProjection_rotation θ a u)
theorem integral_modelProjectionSlope_period (m : ℕ) (hm : 0 < m) :
    (∫ θ in (0:ℝ)..Real.pi/(m:ℝ), modelProjectionSlope m θ)=4 := by
  have hmR : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  have hi (a b : ℝ) : IntervalIntegrable (modelProjectionSlope m) volume a b :=
    (continuous_modelProjectionSlope m).intervalIntegrable a b
  have h := (modelProjectionSlope_periodic m hm).intervalIntegral_add_zsmul_eq (m:ℤ) 0 hi
  simp only [zero_add,zsmul_eq_mul,Int.cast_natCast,mul_div_cancel₀ _ hmR] at h
  have ht := integral_modelProjectionSlope m hm
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le] at ht
  rw [ht] at h
  exact (mul_left_cancel₀ hmR (by nlinarith : (m:ℝ)*
    (∫ θ in (0:ℝ)..Real.pi/(m:ℝ), modelProjectionSlope m θ)=(m:ℝ)*4))
theorem integral_modelProjectionSlope_sampled (m k : ℕ) (hm : 0 < m) (ψ : ℝ) :
    (∫ θ in Icc (0:ℝ) Real.pi,
      modelProjectionSlope m (θ-(ψ-(k:ℝ)*θ)/(m:ℝ)))=4*m := by
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hnR : (0:ℝ)<m+k := by positivity
  let c : ℝ := ((m:ℝ)+(k:ℝ))/(m:ℝ)
  let d : ℝ := -ψ/(m:ℝ)
  have hc : c≠0 := ne_of_gt (div_pos hnR hmR)
  have harg (θ : ℝ) : θ-(ψ-(k:ℝ)*θ)/(m:ℝ)=c*θ+d := by
    dsimp [c,d]
    field_simp
    ring
  have hi (a b : ℝ) : IntervalIntegrable (modelProjectionSlope m) volume a b :=
    (continuous_modelProjectionSlope m).intervalIntegrable a b
  have hp := modelProjectionSlope_periodic m hm
  have hmul := hp.intervalIntegral_add_zsmul_eq ((m+k):ℤ) d hi
  have hbase := hp.intervalIntegral_add_eq d 0
  rw [zero_add,integral_modelProjectionSlope_period m hm] at hbase
  rw [hbase] at hmul
  simp only [zsmul_eq_mul,Int.cast_add,Int.cast_natCast] at hmul
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le Real.pi_pos.le]
  simp_rw [harg]
  rw [intervalIntegral.integral_comp_mul_add _ hc d,mul_zero,zero_add]
  rw [show c*Real.pi+d=d+((m:ℝ)+(k:ℝ))*(Real.pi/(m:ℝ)) by dsimp [c]; ring,hmul]
  simp only [smul_eq_mul]
  dsimp [c]
  field_simp
end EHP
end
end
section
noncomputable section
open Polynomial Complex MeasureTheory Filter Set
open scoped Topology ENNReal
namespace EHP
set_option maxHeartbeats 800000 in
theorem sampled_target_truncation_limit (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (hc : IsCentered p) (k : ℕ) (hk : 0 < k) (ψ : ℝ) :
    sampledLineDeficit p k ψ<⊤ ∧
      Tendsto (fun T : ℝ => 2*(p.natDegree:ℝ)*T-
        (1/2:ℝ)*(∫ z in {z : ℂ | ‖p.eval z‖≤T^p.natDegree},
          ‖p.derivative.eval z/p.eval z‖*
            sampledSine k (ψ-(p.eval z).arg+(k:ℝ)*(p.derivative.eval z/p.eval z).arg)))
        atTop (𝓝 (sampledLineDeficit p k ψ).toReal) := by
  let μ := volume.restrict (Icc (0:ℝ) Real.pi)
  let M := sampledProjectionDeficit p k ψ
  let D : ℝ → ℝ := fun θ => (M θ).toReal
  let A : ℝ → ℝ := fun θ => modelProjectionSlope p.natDegree
    (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))
  let J : ℝ → ℝ → ℝ := fun T θ =>
    projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ
  let G : ℝ → ℝ → ℝ := fun T θ => A θ*T-J T θ
  obtain ⟨C,R,hC,hR,hgood⟩ := sampled_projection_uniform_rate p hp hn hc k ψ
  have hgoodμ : ∀ᵐ θ : ℝ ∂μ, M θ<⊤ ∧ ∀ T : ℝ, R≤T → |G T θ-D θ|≤C/T :=
    hgood.filter_mono (ae_mono Measure.restrict_le_self)
  let B : ℝ := 2*(p.natDegree:ℝ)*R+C/R
  let K : ℝ := B+C/R
  have hM : Measurable M := measurable_sampledProjectionDeficit p k ψ
  have hD : Measurable D := hM.ennreal_toReal
  have hA : Continuous A := (continuous_modelProjectionSlope p.natDegree).comp (by fun_prop)
  have hAi : Integrable A μ := hA.continuousOn.integrableOn_Icc
  have hG (T : ℝ) : Measurable (G T) :=
    (hA.measurable.mul_const T).sub (measurable_sampled_truncated_projection p k ψ T)
  have hDnon (θ : ℝ) : 0≤D θ := ENNReal.toReal_nonneg
  have hDb : ∀ᵐ θ : ℝ ∂μ, D θ≤B := by
    filter_upwards [hgoodμ] with θ hθ
    have hb := hθ.2 R le_rfl
    have hs := mul_le_mul_of_nonneg_right
      (modelProjectionSlope_le p.natDegree hn (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ))) hR.le
    have hj := projectionLength_nonneg (targetDiskLineSlice p (ψ-(k:ℝ)*θ) R) θ
    have hh := (abs_le.mp hb).1
    dsimp only [G,J,A] at hh
    dsimp only [B]
    linarith
  have hDi : Integrable D μ := (integrable_const B).mono' hD.aestronglyMeasurable (by
    filter_upwards [hDb] with θ hθ
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hDnon θ)] using hθ)
  have hMf : (∫⁻ θ, M θ ∂μ)<⊤ := by
    have hb : ∀ᵐ θ ∂μ, M θ≤ENNReal.ofReal B := by
      filter_upwards [hgoodμ,hDb] with θ hθ hb
      rw [← ENNReal.ofReal_toReal hθ.1.ne]
      exact ENNReal.ofReal_le_ofReal hb
    apply (lintegral_mono_ae hb).trans_lt
    rw [lintegral_const]
    finiteness
  have hGb (T : ℝ) (hT : R≤T) : ∀ᵐ θ ∂μ, ‖G T θ‖≤K := by
    filter_upwards [hgoodμ,hDb] with θ hθ hb
    have hrate := abs_le.mp (hθ.2 T hT)
    have hdiv := div_le_div_of_nonneg_left hC.le hR hT
    have hnon := hDnon θ
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    dsimp only [K]
    constructor <;> linarith
  have hGi (T : ℝ) (hT : R≤T) : Integrable (G T) μ :=
    (integrable_const K).mono' (hG T).aestronglyMeasurable (hGb T hT)
  have hzero : Tendsto (fun T : ℝ => C/T) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.const_mul C : Tendsto (fun T : ℝ => C*T⁻¹) atTop (𝓝 (C*0)))
  have hlimθ : ∀ᵐ θ ∂μ, Tendsto (fun T : ℝ => G T θ) atTop (𝓝 (D θ)) := by
    filter_upwards [hgoodμ] with θ hθ
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun T => norm_nonneg (G T θ-D θ))) _ hzero
    filter_upwards [eventually_ge_atTop R] with T hT
    simpa only [Real.norm_eq_abs] using hθ.2 T hT
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ => K)
    (Eventually.of_forall (fun T => (hG T).aestronglyMeasurable))
    (by filter_upwards [eventually_ge_atTop R] with T hT; exact hGb T hT)
    (integrable_const K : Integrable (fun _ : ℝ => K) μ) hlimθ
  have hDint : (∫ θ, D θ ∂μ)=(∫⁻ θ, M θ ∂μ).toReal :=
    integral_toReal hM.aemeasurable (hgoodμ.mono (fun _ h => h.1))
  have hval : (∫ θ, D θ ∂μ)/2=(sampledLineDeficit p k ψ).toReal := by
    rw [hDint]
    change (∫⁻ θ, M θ ∂μ).toReal/2=((2:ℝ≥0∞)⁻¹*(∫⁻ θ, M θ ∂μ)).toReal
    rw [ENNReal.toReal_mul,ENNReal.toReal_inv]
    norm_num
    ring
  constructor
  · change (2:ℝ≥0∞)⁻¹*(∫⁻ θ, M θ ∂μ)<⊤
    exact ENNReal.mul_lt_top (by norm_num) hMf
  · have hh := hlim.div_const 2
    rw [hval] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop R] with T hT
    have hJi : Integrable (J T) μ := by
      convert (hAi.mul_const T).sub (hGi T hT) using 1
      ext θ
      simp only [Pi.sub_apply,G]
      ring
    change (∫ θ in Icc (0:ℝ) Real.pi, (A θ*T-J T θ))/2=_
    rw [integral_sub (hAi.mul_const T) hJi,integral_mul_const]
    change ((∫ θ in Icc (0:ℝ) Real.pi,
      modelProjectionSlope p.natDegree (θ-(ψ-(k:ℝ)*θ)/(p.natDegree:ℝ)))*T-
        (∫ θ in Icc (0:ℝ) Real.pi,
          projectionLength (targetDiskLineSlice p (ψ-(k:ℝ)*θ) T) θ))/2=_
    rw [integral_modelProjectionSlope_sampled p.natDegree k hn ψ,
      integral_sampled_truncated_projection p hn k hk ψ T]
    ring
end EHP
end
end
