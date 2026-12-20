import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part056
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part057
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part058
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part060

noncomputable section WrapFile1564
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_nonnormal_boundary_approach {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ openHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ openHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      let H := fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) (z + h • ν) -
        fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) z
      ‖H - inner ℝ (H ν) ν • rankOne ℝ ν ν‖ ≤ M * h ^ γ := by
  obtain ⟨a, ha, ha1, hexp⟩ := log_equation_chart_tangent_expansion (n := n + 1) hlamp hLp
  obtain ⟨A, hA, hexp⟩ := hexp P G B hP hG hB V hV.le
  obtain ⟨σ, b, D, hσ, hσ1, hb, hb1, hD, hint⟩ :=
    log_equation_chart_interior_oscillation hr hB hG hν hU hGU hc hlam hL hL₁ hL₂ hV hrG hG1 hG2 hG3
  let γ := a * b / (1 + b)
  have hγ : 0 < γ := div_pos (mul_pos ha hb) (by linarith)
  have hγ1 : γ < 1 := by
    apply (div_lt_iff₀ (by linarith : 0 < 1 + b)).2
    have hm := mul_lt_mul_of_pos_right ha1 hb
    nlinarith
  let A' := A * (4 : ℝ) ^ a
  let M := 8 * (8 * A' / σ ^ (1 + a) + D)
  have hA' : 0 < A' := mul_pos hA (Real.rpow_pos_of_pos (by norm_num) _)
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨γ, M, hγ, hγ1, hM, ?_⟩
  intro ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hAop hAA hloP hhiP hF hF1 hzero z hz hzν h hh hh8
  have hψ3 : ContDiff ℝ 3 ψ := hψ.of_le (by norm_num)
  have heqg (x) (hx : x ∈ openHalfBall ν) :
      (fun y => OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) =ᶠ[𝓝 (G x)] F := by
    have hxc : x ∈ closedHalfBall ν := ⟨hx.1.le, hx.2.le⟩
    have hrx : r (G x) < 0 := by rw [hrG x hxc]; nlinarith [mul_pos hc hx.2]
    have hopen : IsOpen (U ∩ {y | r y < 0}) := hU.inter (isOpen_lt hr.continuous continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hGU x hxc, hrx⟩] with y hy
    exact heq y hy
  have hex := hexp ν hν hinv ψ F hψ3 hψ1 hψ2 hAop hAA hloP hhiP hF hF1 heqg hzero
  have hi := hint ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2
  have hw : ContDiff ℝ 3 (fun y => ψ (G y) - B (G y)) := (hψ3.comp hG).sub (hB.comp hG)
  let x := z + h • ν
  have hheight : inner ℝ ν x = h := by
    have hvv : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    dsimp [x]
    rw [inner_add_right, hzν, real_inner_smul_right, hvv]
    ring
  have hxnorm : ‖x‖ ≤ 1 / 4 := by
    have ht := norm_add_le z (h • ν)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh] at ht
    exact ht.trans (by linarith)
  have hrem := flat_hessian_approach_remainder hw hν (by linarith) hzν
    (fun y hy hyv => sub_eq_zero.mpr (hzero y (by linarith) hyv))
    hh (by linarith) hσ hσ1 hA'.le hD.le ha hb
    (fun e he hνe y hy hyν => by
      have he' := hex e he hνe z (by linarith) hzν (4 * h) (by positivity) (by linarith) y
        (by linarith) hyν
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hh.le] at he'
      exact he'.trans_eq (by dsimp [A']; ring))
    (fun y hy => by
      have hy' : y ∈ closedBall x (σ * inner ℝ ν x / 2) := by simpa only [hheight] using hy
      simpa only [hheight] using hi x hxnorm (by rwa [hheight]) y hy')
  dsimp only
  convert hrem using 1 ; dsimp [γ, M] ; ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1564

noncomputable section WrapFile1565
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_hessian_approach_from_remainder {n : ℕ} [Nonempty (Fin n)]
    {u B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ} {G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4}
    (hu : ContDiff ℝ 2 u) (hB : ContDiff ℝ 2 B) (hG : ContDiff ℝ 3 G)
    {v z z' : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4} {V lam α M K D h : ℝ}
    (hv : ‖v‖ = 1) (hV : 0 < V) (hlam : 0 < lam) (hα : α ≤ 1)
    (_ : 0 ≤ M) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hz : z ∈ closedHalfBall v) (hz' : z' ∈ closedHalfBall v)
    (hh : 0 < h) (hh1 : h ≤ 1) (hdist : ‖z - z'‖ ≤ h)
    (hu1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ u (G y)‖ ≤ V)
    (hu2 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ (gradient u) (G y)‖ ≤ V)
    (hG1 : ∀ y ∈ closedHalfBall v, ‖fderiv ℝ G y‖ ≤ V)
    (hG2 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 2 G y‖ ≤ V)
    (hG3 : ∀ y ∈ closedHalfBall v, ‖iteratedFDeriv ℝ 3 G y‖ ≤ V)
    (Q : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (hQ : ‖Q‖ ≤ V)
    (hJQ : (fderiv ℝ G z).comp Q = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hQJ : Q.comp (fderiv ℝ G z) = ContinuousLinearMap.id ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4))
    (hrem : ∃ t : ℝ,
      ‖(fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z') -
          t • rankOne ℝ v v‖ ≤ M * h ^ α)
    (hBack : ‖fderiv ℝ (gradient (fun y => B (G y))) z -
      fderiv ℝ (gradient (fun y => B (G y))) z'‖ ≤ K * ‖z - z'‖)
    (hpos : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))).PosDef)
    (hpos' : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))).PosDef)
    (hlo : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z)) w))
    (hlo' : ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')) w))
    (hA : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))‖ ≤ V)
    (hA' : ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z'))‖ ≤ V)
    (hlog : |Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z))) -
      Real.log (OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u (G z')))| ≤ D * ‖z - z'‖) :
    let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (M + K)
    ‖fderiv ℝ (gradient u) (G z) - fderiv ℝ (gradient u) (G z')‖ ≤
      (V ^ 2 * ((D + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) * V * R) / (lam / V ^ 2)) + R) *
        h ^ α := by
  have hdist_s : ‖z - z'‖ ≤ h ^ α :=
    hdist.trans (Real.self_le_rpow_of_le_one hh.le hh1 hα)
  have hbackground := hBack.trans (mul_le_mul_of_nonneg_left hdist_s hK)
  obtain ⟨t, ht⟩ := hrem
  have hpu : ContDiff ℝ 2 (fun y => u (G y)) := hu.comp (hG.of_le (by norm_num))
  have hpB : ContDiff ℝ 2 (fun y => B (G y)) := hB.comp (hG.of_le (by norm_num))
  have hid : (fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v =
      ((fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z -
        fderiv ℝ (gradient (fun y => u (G y) - B (G y))) z') - t • rankOne ℝ v v) +
      (fderiv ℝ (gradient (fun y => B (G y))) z - fderiv ℝ (gradient (fun y => B (G y))) z') := by
    rw [hessianOperator_sub hpu hpB, hessianOperator_sub hpu hpB]
    abel
  have ht' : ‖(fderiv ℝ (gradient (fun y => u (G y))) z -
      fderiv ℝ (gradient (fun y => u (G y))) z') - t • rankOne ℝ v v‖ ≤ (M + K) * h ^ α := by
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add ht hbackground).trans_eq (by ring))
  have herr := chart_hessian_change_error_bound hu hG (convex_closedHalfBall v) hV.le
    hu1 hu2 hG1 hG2 hG3 hz hz' Q hQ hJQ
  have herr' := herr.trans (mul_le_mul_of_nonneg_left hdist_s (by positivity : 0 ≤ 3 * V ^ 5 + V ^ 4))
  have hlog' := hlog.trans (mul_le_mul_of_nonneg_left hdist_s hD)
  have hb := log_hessian_chart_recovery hu hu (G z') (G z) v Q (fderiv ℝ G z)
    (fderiv ℝ (gradient (fun y => u (G y))) z - fderiv ℝ (gradient (fun y => u (G y))) z')
    hlam hV.le hV hv hQJ hQ (hG1 z hz) hpos' hpos hlo' hlo hA' hA herr' ht' hlog'
  dsimp only
  convert hb using 1 ; ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1565

noncomputable section WrapFile1566
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_full_boundary_approach {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ V)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ z, ‖z‖ ≤ 1 / 8 → inner ℝ ν z = 0 →
      ∀ h : ℝ, 0 < h → h ≤ 1 / 8 →
      ‖fderiv ℝ (gradient ψ) (G (z + h • ν)) - fderiv ℝ (gradient ψ) (G z)‖ ≤ M * h ^ γ := by
  obtain ⟨γ, M, hγ, hγ1, hM, hnon⟩ := log_equation_nonnormal_boundary_approach
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hV hlamp hLp hrG hinv hG1 hG2 hG3
  have hS : IsCompact (closedHalfBall ν) := by
    have he : closedHalfBall ν = closedBall 0 1 ∩ {x | 0 ≤ inner ℝ ν x} := by
      ext x; simp [closedHalfBall, mem_closedBall, dist_zero_right]
    rw [he]
    exact (isCompact_closedBall 0 1).inter_right
      (isClosed_le (continuous_const : Continuous fun _ => (_ : ℝ)) (continuous_const.inner continuous_id))
  obtain ⟨K, hK, hback⟩ := exists_compact_hessian_lipschitz
    (B := fun y => B (G y)) (hB.comp hG) hS (convex_closedHalfBall ν)
  let R := 3 * V ^ 5 + V ^ 4 + V ^ 2 * (M + K)
  let C := V ^ 2 * ((V ^ 2 + Module.finrank ℝ (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) * V * R) /
    (lam / V ^ 2)) + R
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨γ, C, hγ, hγ1, hC, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hAA hloP hhiP hF hFne hF1 hzero z hz hzν h hh hh8
  have hψ2c : ContDiff ℝ 2 ψ := hψ.of_le (by norm_num)
  have hrem := hnon ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hAop hAA hloP hhiP
    (fun y hy => hF y ⟨hy.1.le, hy.2.le⟩)
    (fun y hy => hF1 y ⟨hy.1.le, hy.2.le⟩) hzero z hz hzν h hh hh8
  let x := z + h • ν
  have hheight : inner ℝ ν x = h := by
    have hvv : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν]; norm_num
    dsimp [x]
    rw [inner_add_right, hzν, real_inner_smul_right, hvv]
    ring
  have hxnorm : ‖x‖ ≤ 1 / 4 := by
    have ht := norm_add_le z (h • ν)
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh] at ht
    exact ht.trans (by linarith)
  have hxc : x ∈ closedHalfBall ν := ⟨by linarith, by rw [hheight]; exact hh.le⟩
  have hzc : z ∈ closedHalfBall ν := ⟨by linarith, hzν.ge⟩
  have hxopen : x ∈ openHalfBall ν := ⟨by linarith, by rwa [hheight]⟩
  have hdist : ‖x - z‖ = h := by
    dsimp [x]
    rw [add_sub_cancel_left, norm_smul, hν, mul_one, Real.norm_eq_abs, abs_of_pos hh]
  have hpde (y) (hy : y ∈ openHalfBall ν) :
      OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G y)) = F (G y) := by
    have hyc : y ∈ closedHalfBall ν := ⟨hy.1.le, hy.2.le⟩
    apply heq (G y) ⟨hGU y hyc, ?_⟩
    change r (G y) < 0
    rw [hrG y hyc]
    nlinarith [mul_pos hc hy.2]
  have heqz := moore_equation_chart_boundary hψ2c hFc hG.continuous hν (by linarith) hzν hpde
  have hlogxz : |Real.log (OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) -
      Real.log (OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z)))| ≤ V ^ 2 * ‖x - z‖ := by
    rw [hpde x hxopen, heqz]
    have ht := log_density_chart_lipschitz (convex_closedHalfBall ν) hF
      (fun y _ => hG.differentiable (by norm_num) y) hFne hV.le hV.le hF1 hG1 hxc hzc
    convert ht using 1 ; ring
  have hinverses := chart_jacobians_inverse (hP.differentiable (by norm_num) (G x))
    (hG.differentiable (by norm_num) x) (hinv x hxc)
  have hrank : ∃ t : ℝ,
      ‖(fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) x -
        fderiv ℝ (gradient (fun y => ψ (G y) - B (G y))) z) -
          t • rankOne ℝ ν ν‖ ≤ M * h ^ γ := by
    exact ⟨_, hrem⟩
  exact chart_hessian_approach_from_remainder hψ2c (hB.of_le (by norm_num)) hG
    hν hV hlam hγ1.le hM.le hK.le (sq_nonneg V) hxc hzc hh (by linarith) hdist.le
    hψ1 hψ2 hG1 hG2 hG3 (fderiv ℝ P (G x)) (hP1 x hxc)
    hinverses.2 hinverses.1 hrank (hback x hxc z hzc) (hposS x hxc) (hposS z hzc)
    (hloS x hxc) (hloS z hzc) (hAop x hxc) (hAop z hzc) hlogxz

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1566

noncomputable section WrapFile1571
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_closed_chart_holder {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V lamp Lp : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hlamp : 0 < lamp) (hLp : 0 < Lp)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ V)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ V)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ V)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ V) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖pullbackEllipticOperator (fderiv ℝ P (G x))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lamp * ‖w‖ ^ 2 ≤ inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w)) →
      (∀ x ∈ closedHalfBall ν, ∀ w, inner ℝ w
        (pullbackEllipticOperator (fderiv ℝ P (G x))
          (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))) w) ≤ Lp * ‖w‖ ^ 2) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y →
        ‖fderiv ℝ (gradient ψ) (G x) - fderiv ℝ (gradient ψ) (G y)‖ ≤
          M * ‖x - y‖ ^ γ := by
  obtain ⟨a, A, ha, ha1, hA, happ⟩ := log_equation_full_boundary_approach
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hV hlamp hLp hrG hinv hP1 hG1 hG2 hG3
  obtain ⟨κ, b, Cint, hκ, hκ1, hb, hb1, hCint, hint⟩ :=
    log_equation_chart_physical_interior_oscillation
      hr hB hG hν hU hGU hc hlam hL hL₁ hL₂ hV hrG hG1 hG2 hG3
  obtain ⟨d, Ctrace, hd, hd1, hCtrace, htrace⟩ :=
    log_equation_boundary_chart_holder hlamp hLp hlam hV P G B hP hG hB
  obtain ⟨γ, D, hγ, hγ1, hD, hglue⟩ :=
    exists_flat_boundary_holder_constant
      (Y := OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 →L[ℝ] OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)
      hν ha hb hb1 hd hκ hA.le hCint.le hCtrace.le hV.le
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hAA hloP hhiP hF hFne hF1 hzero
  have heqg (x) (hx : x ∈ openHalfBall ν) :
      (fun y => OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ y)) =ᶠ[𝓝 (G x)] F := by
    have hxc : x ∈ closedHalfBall ν := ⟨hx.1.le, hx.2.le⟩
    have hrx : r (G x) < 0 := by rw [hrG x hxc]; nlinarith [mul_pos hc hx.2]
    have hopen : IsOpen (U ∩ {y | r y < 0}) := hU.inter (isOpen_lt hr.continuous continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hGU x hxc, hrx⟩] with y hy
    exact heq y hy
  exact hglue (fun x => fderiv ℝ (gradient ψ) (G x)) hψ2
    (happ ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS
      hAop hAA hloP hhiP hF hFne hF1 hzero)
    (htrace ν hν hinv hP1 hG1 hG2 hG3 ψ F (hψ.of_le (by norm_num)) hFc
      hψ1 hψ2 hposS hAop hAA hloS hloP hhiP hF hFne hF1 heqg hzero)
    (hint ψ F hψ hpos heq hell hnorm hlog hlog₂ hψ1 hψ2)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1571

noncomputable section WrapFile1572
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter Metric InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem log_equation_closed_fixed_chart_holder {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    {P G : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4}
    (hr : ContDiff ℝ 1 r) (hB : ContDiff ℝ 3 B) (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P)
    {ν : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4} (hν : ‖ν‖ = 1)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U)
    (hGU : ∀ x ∈ closedHalfBall ν, G x ∈ U)
    {c lam L L₁ L₂ V C0 : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hL : lam ≤ L)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 < V) (hC0 : 0 < C0)
    (hrG : ∀ x ∈ closedHalfBall ν, r (G x) = -c * inner ℝ ν x)
    (hinv : ∀ x ∈ closedHalfBall ν, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hP1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ P (G x)‖ ≤ C0)
    (hG1 : ∀ x ∈ closedHalfBall ν, ‖fderiv ℝ G x‖ ≤ C0)
    (hG2 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 2 G x‖ ≤ C0)
    (hG3 : ∀ x ∈ closedHalfBall ν, ‖iteratedFDeriv ℝ 3 G x‖ ≤ C0) :
    ∃ γ M : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < M ∧
      ∀ (ψ F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 ψ → Continuous F →
      (∀ x ∈ U ∩ {y | r y < 0}, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x)).PosDef) →
      (∀ x ∈ U ∩ {y | r y < 0}, OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) = F x) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        lam * ‖v‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ∧
        OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ x) v ≤ L * ‖v‖ ^ 2) →
      (∀ x ∈ U ∩ {y | r y < 0}, ‖fderiv ℝ (fderiv ℝ ψ) x‖ ≤ V) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ y ∈ U ∩ {y | r y < 0},
        |Real.log (F x) - Real.log (F y)| ≤ L₁ * dist x y) →
      (∀ x ∈ U ∩ {y | r y < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ ↦ Real.log (F (x + t • v)))) 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ ψ (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ (gradient ψ) (G x)‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))).PosDef) →
      (∀ x ∈ closedHalfBall ν, ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x)) w)) →
      (∀ x ∈ closedHalfBall ν, ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G x))‖ ≤ V) →
      (∀ x ∈ closedHalfBall ν, DifferentiableAt ℝ F (G x)) →
      (∀ x ∈ closedHalfBall ν, F (G x) ≠ 0) →
      (∀ x ∈ closedHalfBall ν, ‖fderiv ℝ F (G x)‖ / |F (G x)| ≤ V) →
      (∀ x, ‖x‖ ≤ 2 → inner ℝ ν x = 0 → ψ (G x) = B (G x)) →
      ∀ x y, ‖x‖ ≤ 1 / 8 → ‖y‖ ≤ 1 / 8 → 0 ≤ inner ℝ ν x →
        0 ≤ inner ℝ ν y →
        ‖fderiv ℝ (gradient ψ) (G x) - fderiv ℝ (gradient ψ) (G y)‖ ≤
          M * ‖x - y‖ ^ γ := by
  let W := V + C0 + C0 ^ 2 * V + 1
  have hW : 0 < W := by dsimp [W]; positivity
  have hCV : 0 ≤ C0 ^ 2 * V := mul_nonneg (sq_nonneg C0) hV.le
  have hVW : V ≤ W := by dsimp [W]; linarith
  have hCW : C0 ≤ W := by dsimp [W]; linarith
  have hC2W : C0 ^ 2 * V ≤ W := by dsimp [W]; linarith
  obtain ⟨γ, D, hγ, hγ1, hD, hholder⟩ := log_equation_closed_chart_holder
    hr hB hG hP hν hU hGU hc hlam hL hL₁ hL₂ hW
    (div_pos hlam (sq_pos_of_pos hC0)) (mul_pos hV (sq_pos_of_pos hC0))
    hrG hinv (fun x hx => (hP1 x hx).trans hCW)
    (fun x hx => (hG1 x hx).trans hCW)
    (fun x hx => (hG2 x hx).trans hCW)
    (fun x hx => (hG3 x hx).trans hCW)
  refine ⟨γ, D, hγ, hγ1, hD, ?_⟩
  intro ψ F hψ hFc hpos heq hell hnorm hlog hlog₂ hψ1 hψ2 hposS hloS hAop hF hFne hF1 hzero
  have hupper (z) (hz : z ∈ closedHalfBall ν) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) :
      inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z)) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z))).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hAop z hz) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hb (z) (hz : z ∈ closedHalfBall ν) := pullbackEllipticOperator_bounds_of_inverse
    (fderiv ℝ P (G z)) (fderiv ℝ G z) (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z)))
    hC0 hlam.le hV.le
    (chart_jacobians_inverse (hP.differentiable (by norm_num) (G z))
      (hG.differentiable (by norm_num) z) (hinv z hz)).1
    (hP1 z hz) (hG1 z hz) (hloS z hz) (hupper z hz)
  have hAA (z) (hz : z ∈ closedHalfBall ν) :
      ‖pullbackEllipticOperator (fderiv ℝ P (G z))
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots ψ (G z)))‖ ≤ W := by
    apply (pullbackEllipticOperator_norm_bound _ _).trans
    apply le_trans _ hC2W
    exact mul_le_mul (by nlinarith [norm_nonneg (fderiv ℝ P (G z)), hP1 z hz])
      (hAop z hz) (norm_nonneg _) (sq_nonneg C0)
  exact hholder ψ F hψ hFc hpos heq hell
    (fun x hx => (hnorm x hx).trans hVW) hlog hlog₂
    (fun x hx => (hψ1 x hx).trans hVW) (fun x hx => (hψ2 x hx).trans hVW) hposS hloS
    (fun x hx => (hAop x hx).trans hVW) hAA (fun x hx w => (hb x hx w).1)
    (fun x hx w => (hb x hx w).2) hF hFne (fun x hx => (hF1 x hx).trans hVW) hzero

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1572

noncomputable section WrapFile1573
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set Filter InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closed_hessian_holder_near_regular_level {n : ℕ}
    {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ} (hr : ContDiff ℝ 3 r) (hB : ContDiff ℝ 3 B)
    (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) (hrx : r x = 0) (hreg : fderiv ℝ r x ≠ 0)
    {U : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U) (hxU : x ∈ U)
    {lam V L₁ L₂ : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hLV : lam ≤ V)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) :
    ∃ ρ α C : ℝ, 0 < ρ ∧ 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ), ContDiff ℝ 4 u → Continuous f →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ u y‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ (gradient u) y‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)).PosDef) →
      (∀ y ∈ U, r y ≤ 0 → ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)‖ ≤ V) →
      (∀ y ∈ U, r y ≤ 0 → ∀ w, lam * ‖w‖ ^ 2 ≤ inner ℝ w
        (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) w)) →
      (∀ y ∈ U, r y ≤ 0 → DifferentiableAt ℝ f y) →
      (∀ y ∈ U, r y ≤ 0 → f y ≠ 0) →
      (∀ y ∈ U, r y ≤ 0 → ‖fderiv ℝ f y‖ / |f y| ≤ V) →
      (∀ y ∈ U, r y < 0 → OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) = f y) →
      (∀ y ∈ U ∩ {z | r z < 0}, ∀ z ∈ U ∩ {z | r z < 0},
        |Real.log (f y) - Real.log (f z)| ≤ L₁ * dist y z) →
      (∀ y ∈ U ∩ {z | r z < 0}, ∀ v,
        -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => Real.log (f (y + t • v)))) 0) →
      (∀ y ∈ U, r y = 0 → u y = B y) →
      ∀ y ∈ Metric.closedBall x ρ, r y ≤ 0 →
      ∀ y' ∈ Metric.closedBall x ρ, r y' ≤ 0 →
        ‖fderiv ℝ (gradient u) y - fderiv ℝ (gradient u) y'‖ ≤ C * ‖y - y'‖ ^ α := by
  obtain ⟨v, c, C0, G, P, hv, hc, hC0, hG, hP, hG0, hchart⟩ :=
    exists_bounded_normalized_chart hr x hreg hU hxU
  have hC0p : 0 < C0 := lt_of_lt_of_le zero_lt_one hC0
  have hmem (z) (hz : z ∈ closedHalfBall v) : z ∈ Metric.closedBall (0 : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) 2 := by
    have hh : ‖z‖ ≤ 2 := by linarith [hz.1]
    simpa using hh
  have hinv (z) (hz : z ∈ closedHalfBall v) := (hchart z (hmem z hz)).2.1
  have hrG (z) (hz : z ∈ closedHalfBall v) : r (G z) = -c * inner ℝ v z := by
    simpa only [hrx, sub_zero] using (hchart z (hmem z hz)).2.2.1
  obtain ⟨α, Cb, hα, hα1, hCb, hholder⟩ := log_equation_closed_fixed_chart_holder
    (hr.of_le (by norm_num)) hB hG hP hv hU
    (fun z hz => (hchart z (hmem z hz)).1)
    hc hlam hLV hL₁ hL₂ hV hC0p hrG hinv
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.2.2)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.1)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.1)
    (fun z hz => (hchart z (hmem z hz)).2.2.2.2.2.1)
  obtain ⟨ρ, Lp, hρ, hLp, hcover, hLip⟩ := exists_chart_coverage hP hG hG0
    ((hchart 0 (by simp)).2.1)
  refine ⟨ρ, α, Cb * Lp ^ α, hρ, hα, hα1, mul_pos hCb (Real.rpow_pos_of_pos hLp _), ?_⟩
  intro u f hu hf hDu hD2u hpos hA hlo hdf hfne hf1 heq hlog hlog₂ hzero
  have hactive (z) (hz : z ∈ closedHalfBall v) : G z ∈ U ∧ r (G z) ≤ 0 := by
    have hh := hchart z (hmem z hz)
    refine ⟨hh.1, ?_⟩
    have hl := hh.2.2.1
    rw [hrx, sub_zero] at hl
    rw [hl]
    nlinarith [hz.2]
  have hgz (z) (hz : ‖z‖ ≤ 2) (hvz : inner ℝ v z = 0) : u (G z) = B (G z) := by
    have hh := hchart z (by simpa using hz)
    apply hzero (G z) hh.1
    have hl := hh.2.2.1
    simpa [hrx, hvz] using hl
  have hupper (y) (hy : y ∈ U) (hry : r y ≤ 0) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) :
      inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y) w) ≤ V * ‖w‖ ^ 2 := by
    apply (real_inner_le_norm _ _).trans
    have hh := (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u y)).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA y hy hry) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  have hest := hholder u f hu hf
    (fun y hy => hpos y hy.1 hy.2.le)
    (fun y hy => heq y hy.1 hy.2)
    (fun y hy w => by
      rw [← OAI.Analysis.PDE.Dirichlet.logRealOperator_symbol]
      exact ⟨hlo y hy.1 hy.2.le w, hupper y hy.1 hy.2.le w⟩)
    (fun y hy => by
      simpa only [norm_fderiv_gradient (hu.of_le (by norm_num))] using hD2u y hy.1 hy.2.le)
    hlog hlog₂
    (fun z hz => hDu _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hD2u _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hpos _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hlo _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hA _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hdf _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hfne _ (hactive z hz).1 (hactive z hz).2)
    (fun z hz => hf1 _ (hactive z hz).1 (hactive z hz).2) hgz
  intro y hy hry y' hy' hry'
  have hcy := hcover y hy
  have hcy' := hcover y' hy'
  have hflat (a) (ha : a ∈ Metric.closedBall x ρ) (hra : r a ≤ 0) : 0 ≤ inner ℝ v (P a) := by
    have hca := hcover a ha
    have hh := (hchart (P a) (by have := hca.2; simpa using (show ‖P a‖ ≤ 2 by linarith))).2.2.1
    rw [hca.1, hrx, sub_zero] at hh
    nlinarith
  have hh := hest (P y) (P y') hcy.2 hcy'.2 (hflat y hy hry) (hflat y' hy' hry')
  rw [hcy.1, hcy'.1] at hh
  calc
    _ ≤ Cb * ‖P y - P y'‖ ^ α := hh
    _ ≤ Cb * (Lp * ‖y - y'‖) ^ α := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) (hLip y hy y' hy') hα.le) hCb.le
    _ = (Cb * Lp ^ α) * ‖y - y'‖ ^ α := by rw [Real.mul_rpow hLp.le (norm_nonneg _)]; ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1573

noncomputable section WrapFile1576
noncomputable section
namespace OAI.Analysis.PDE.Elliptic

open Set InnerProductSpace OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.Quaternion OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem closed_hessian_holder_on_compact {n : ℕ}
    {P : Type*} {r B : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ}
    (hr : ContDiff ℝ 3 r) (hB : ContDiff ℝ 3 B)
    {U K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4)} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hKr : ∀ x ∈ K, r x ≤ 0)
    (hreg : ∀ x ∈ K, r x = 0 → fderiv ℝ r x ≠ 0)
    {lam V L₁ L₂ : ℝ} (hlam : 0 < lam) (hV : 0 < V) (hLV : lam ≤ V)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    (u f : P → OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4 → ℝ)
    (hu : ∀ p, ContDiff ℝ 4 (u p)) (hf : ∀ p, Continuous (f p))
    (hDu : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (u p) y‖ ≤ V)
    (hD2u : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (gradient (u p)) y‖ ≤ V)
    (hpos : ∀ p y, y ∈ U → r y ≤ 0 →
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y)).PosDef)
    (hA : ∀ p y, y ∈ U → r y ≤ 0 →
      ‖OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y)‖ ≤ V)
    (hlo : ∀ p y, y ∈ U → r y ≤ 0 → ∀ w,
      lam * ‖w‖ ^ 2 ≤ inner ℝ w (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y) w))
    (hdf : ∀ p y, y ∈ U → r y ≤ 0 → DifferentiableAt ℝ (f p) y)
    (hfne : ∀ p y, y ∈ U → r y ≤ 0 → f p y ≠ 0)
    (hf1 : ∀ p y, y ∈ U → r y ≤ 0 → ‖fderiv ℝ (f p) y‖ / |f p y| ≤ V)
    (heq : ∀ p y, y ∈ U → r y < 0 →
      OAI.OLinearAlgebra.Moore.mooreDet (n + 1) (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y) = f p y)
    (hlog : ∀ p y, y ∈ U ∩ {z | r z < 0} → ∀ z, z ∈ U ∩ {z | r z < 0} →
      |Real.log (f p y) - Real.log (f p z)| ≤ L₁ * dist y z)
    (hlog₂ : ∀ p y, y ∈ U ∩ {z | r z < 0} → ∀ v,
      -L₂ * ‖v‖ ^ 2 ≤ deriv (deriv (fun t : ℝ => Real.log (f p (y + t • v)))) 0)
    (hzero : ∀ p y, y ∈ U → r y = 0 → u p y = B y) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ p y, y ∈ K → ∀ z, z ∈ K →
        ‖fderiv ℝ (gradient (u p)) y - fderiv ℝ (gradient (u p)) z‖ ≤
          C * ‖y - z‖ ^ α := by
  have hell (p) (y) (hy : y ∈ U ∩ {z | r z < 0}) (w : OAI.Analysis.PDE.Dirichlet.CoordinateSpace (n + 1) 4) :
      lam * ‖w‖ ^ 2 ≤ OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y) w ∧
      OAI.Analysis.PDE.Dirichlet.logPrincipalSymbol (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y) w ≤ V * ‖w‖ ^ 2 := by
    rw [← OAI.Analysis.PDE.Dirichlet.logRealOperator_symbol]
    refine ⟨hlo p y hy.1 hy.2.le w, ?_⟩
    apply (real_inner_le_norm _ _).trans
    have hh := (OAI.Analysis.PDE.Dirichlet.logRealOperator (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots (u p) y)).le_opNorm w
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hA p y hy.1 hy.2.le) (norm_nonneg w))
    nlinarith [mul_le_mul_of_nonneg_left hh' (norm_nonneg w)]
  obtain ⟨α, C, hα, hα1, hC, hh⟩ := compact_family_holder_of_local hK
    (fun p y => fderiv ℝ (gradient (u p)) y) hV.le
    (fun p y hy => hD2u p y (hKU hy) (hKr y hy)) (by
      intro x hx
      by_cases hrx : r x = 0
      · obtain ⟨ρ, α, C, hρ, hα, hα1, hC, hh⟩ :=
          closed_hessian_holder_near_regular_level hr hB x hrx (hreg x hx hrx)
            hU (hKU hx) hlam hV hLV hL₁ hL₂
        refine ⟨ρ, α, C, hρ, hα, hα1, hC, ?_⟩
        intro p y hy hxy z hz hxz
        simpa only [dist_eq_norm] using hh (u p) (f p) (hu p) (hf p)
          (hDu p) (hD2u p) (hpos p) (hA p) (hlo p) (hdf p) (hfne p) (hf1 p)
          (heq p) (hlog p) (hlog₂ p) (hzero p) y hxy (hKr y hy) z hxz (hKr z hz)
      · have hrx' : r x < 0 := lt_of_le_of_ne (hKr x hx) hrx
        obtain ⟨ρ, α, C, hρ, hα, hα1, hC, hh⟩ :=
          interior_hessian_holder_near_point
            (hU.inter (isOpen_lt hr.continuous continuous_const)) x ⟨hKU hx, hrx'⟩
            hlam hLV hL₁ hL₂ hV.le
        refine ⟨ρ, α, C, hρ, hα, hα1, hC, ?_⟩
        intro p y hy hxy z hz hxz
        exact hh (u p) (f p) (hu p)
          (fun y hy => hpos p y hy.1 hy.2.le)
          (fun y hy => heq p y hy.1 hy.2)
          (hell p) (fun y hy => hD2u p y hy.1 hy.2.le)
          (hlog p) (hlog₂ p) y hxy z hxz)
  exact ⟨α, C, hα, hα1, hC, fun p y hy z hz => by
    simpa only [dist_eq_norm] using hh p y hy z hz⟩

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1576

noncomputable section WrapFile1351
noncomputable section
open Set Metric Filter
open scoped Topology Matrix.Norms.Elementwise ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore OAI.Analysis.PDE.Green

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_directional_hessian_holder {n : ℕ} (hn : 3 ≤ n * 4) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 2 f) (v x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in 𝓝 x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) y‖ ≤ C * ‖x - y‖ ^ α := by
  let A := fun x => OAI.Analysis.PDE.Dirichlet.mooreRealMatrix (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)
  have hA : ContDiff ℝ 1 A :=
    (OAI.Analysis.PDE.Dirichlet.contDiff_mooreRealMatrix n 1).comp (OAI.Analysis.PDE.Green.contDiff_quaternionHessian_one OAI.Analysis.Calculus.Quaternion.fourSlots hu)
  have hw : ContDiff ℝ 2 (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v
  have hd : ContDiff ℝ 1 (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hf (by norm_num) v
  have hAP : ∀ᶠ x in 𝓝 x₀, (A x).PosDef := by
    filter_upwards [hPD] with x hx
    exact OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_posDef _ hx
  have heq : (fun x => OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)) =ᶠ[𝓝 x₀] f := hPDE
  have hEq : ∀ᶠ x in 𝓝 x₀,
      OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator A (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x = OAI.Analysis.PDE.Dirichlet.directionalDerivative f v x := by
    filter_upwards [heq.eventuallyEq_nhds] with x hx
    rw [OAI.Analysis.PDE.Dirichlet.mooreRealMatrix_linearization_at _ hw.contDiffAt]
    exact OAI.Analysis.PDE.Dirichlet.mooreLinearization_directional_eq hu v ((hf.differentiable (by norm_num)) x) hx
  exact indexed_C1_coefficient_schauder finProdFinEquiv hn hα hα1 A
    (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) x₀ hA.contDiffAt hw hd.contDiffAt hAP hEq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_directional_hessian_holder_local {n : ℕ} (hn : 3 ≤ n * 4) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (v x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (hu : ContDiffAt ℝ 3 u x₀) (hf : ContDiffAt ℝ 2 f x₀)
    (hPDE : ∀ᶠ x in 𝓝 x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in 𝓝 x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) y‖ ≤ C * ‖x - y‖ ^ α := by
  obtain ⟨g, hg, hgu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨d, hd, hdf⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have hHg : ∀ᶠ x in 𝓝 x₀, OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x = OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    filter_upwards [hgu.eventuallyEq_nhds] with x hx
    exact OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hx
  have hp : ∀ᶠ x in 𝓝 x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) = d x := by
    filter_upwards [hHg, hdf, hPDE] with x hx hy hz
    rw [hx, hz, hy]
  have hpos : ∀ᶠ x in 𝓝 x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef := by
    filter_upwards [hHg, hPD] with x hx hy
    rwa [hx]
  obtain ⟨r, hr, C, hC, hh⟩ := moore_directional_hessian_holder hn hα hα1 g d hg hd v x₀ hp hpos
  have hdir : OAI.Analysis.PDE.Dirichlet.directionalDerivative g v =ᶠ[𝓝 x₀] OAI.Analysis.PDE.Dirichlet.directionalDerivative u v := by
    filter_upwards [hgu.fderiv (𝕜 := ℝ)] with x hx
    exact congrArg (fun L => L v) hx
  obtain ⟨s, hs, hsame⟩ := Metric.eventually_nhds_iff.mp ((hdir.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  refine ⟨min r s, lt_min hr hs, C, hC, ?_⟩
  intro x hx y hy
  have hx' : x ∈ ball x₀ s := ball_subset_ball (min_le_right r s) hx
  have hy' : y ∈ ball x₀ s := ball_subset_ball (min_le_right r s) hy
  rw [← hsame hx', ← hsame hy']
  exact hh x (ball_subset_ball (min_le_left r s) hx) y (ball_subset_ball (min_le_left r s) hy)

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1351

noncomputable section WrapFile1352
noncomputable section
open Set Metric
open scoped Topology ComplexOrder
namespace OAI.Analysis.PDE.Nonlinear

open OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance componentFirstGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance componentFirstSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance componentSecondGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance componentSecondSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance componentThirdGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance componentThirdSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem clm_norm_le_sum_basis {I E F : Type*} [Fintype I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : OrthonormalBasis I ℝ E) (L : E →L[ℝ] F) :
    ‖L‖ ≤ ∑ i, ‖L (b i)‖ := by
  classical
  apply L.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  have he : L x = ∑ i, inner ℝ (b i) x • L (b i) := by
    conv_lhs => rw [← b.sum_repr' x]
    simp only [map_sum, map_smul]
  rw [he]
  calc
    _ ≤ ∑ i, ‖inner ℝ (b i) x • L (b i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖x‖ * ‖L (b i)‖ := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [b.norm_eq_one, one_mul] using norm_inner_le_norm (b i) x
    _ = _ := by rw [← Finset.mul_sum]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem locally_holder_of_basis_components {I E F X : Type*} [Fintype I] [Nonempty I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X]
    (b : OrthonormalBasis I ℝ E) (f : X → E →L[ℝ] F) (x₀ : X) (α : ℝ)
    (h : ∀ i, ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖f x (b i) - f y (b i)‖ ≤ C * ‖x - y‖ ^ α) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖f x - f y‖ ≤ C * ‖x - y‖ ^ α := by
  classical
  choose r hr C hC hh using h
  let s := Finset.univ.inf' Finset.univ_nonempty r
  have hs : 0 < s := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun i _ => hr i)
  have hsr (i) : s ≤ r i := Finset.inf'_le r (Finset.mem_univ i)
  refine ⟨s, hs, (∑ i, C i) + 1, ?_, ?_⟩
  · have : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
    linarith only [this]
  · intro x hx y hy
    calc
      _ ≤ ∑ i, ‖(f x - f y) (b i)‖ := clm_norm_le_sum_basis b (f x - f y)
      _ ≤ ∑ i, C i * ‖x - y‖ ^ α := by
        apply Finset.sum_le_sum
        intro i hi
        exact hh i x (ball_subset_ball (hsr i) hx) y (ball_subset_ball (hsr i) hy)
      _ = (∑ i, C i) * ‖x - y‖ ^ α := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_derivative_directional_hessian {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : E → ℝ) (hu : ContDiff ℝ 3 u) (x v : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x := by
  ext i j
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u j) i =
      fun y => fderiv ℝ (fderiv ℝ u) y i j := by
    funext y
    exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) i j y
  have ht := OAI.Analysis.PDE.Dirichlet.directionalDerivative_triple_comm hu v i j x
  rw [he, OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v)] at ht
  change fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y i j) x v = _ at ht
  rwa [OAI.Analysis.Calculus.Quaternion.fderiv_second_apply hu.contDiffAt v i j] at ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_third_derivative_holder {n : ℕ} (hn : 3 ≤ n * 4) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (hu : ContDiff ℝ 3 u) (hf : ContDiff ℝ 2 f) (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4)
    (hPDE : ∀ᶠ x in nhds x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in nhds x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        C * ‖x - y‖ ^ α := by
  have hn0 : 0 < n := by omega
  let : NeZero n := ⟨by omega⟩
  apply locally_holder_of_basis_components (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ)
    (fun x => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) x₀ α
  intro i
  obtain ⟨r, hr, C, hC, hh⟩ := moore_directional_hessian_holder hn hα hα1 u f hu hf
    (EuclideanSpace.basisFun (Fin n × Fin 4) ℝ i) x₀ hPDE hPD
  refine ⟨r, hr, C, hC, ?_⟩
  intro x hx y hy
  simpa only [third_derivative_directional_hessian u hu] using hh x hx y hy

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem moore_third_derivative_holder_local {n : ℕ} (hn : 3 ≤ n * 4) {α : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (u f : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4 → ℝ)
    (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 4) (hu : ContDiffAt ℝ 3 u x₀) (hf : ContDiffAt ℝ 2 f x₀)
    (hPDE : ∀ᶠ x in nhds x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x) = f x)
    (hPD : ∀ᶠ x in nhds x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x)).PosDef) :
    ∃ r > 0, ∃ C > 0, ∀ x ∈ ball x₀ r, ∀ y ∈ ball x₀ r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        C * ‖x - y‖ ^ α := by
  obtain ⟨g, hg, hgu⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hu
  obtain ⟨d, hd, hdf⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  have hHg : ∀ᶠ x in nhds x₀, OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x = OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots u x := by
    filter_upwards [hgu.eventuallyEq_nhds] with x hx
    exact OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ OAI.Analysis.Calculus.Quaternion.fourSlots hx
  have hp : ∀ᶠ x in nhds x₀, OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x) = d x := by
    filter_upwards [hHg, hdf, hPDE] with x hx hy hz
    rw [hx, hz, hy]
  have hpos : ∀ᶠ x in nhds x₀, (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.fourSlots g x)).PosDef := by
    filter_upwards [hHg, hPD] with x hx hy
    rwa [hx]
  obtain ⟨r, hr, C, hC, hh⟩ := moore_third_derivative_holder hn hα hα1 g d hg hd x₀ hp hpos
  obtain ⟨s, hs, hsame⟩ := Metric.eventually_nhds_iff.mp
    (((hgu.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  refine ⟨min r s, lt_min hr hs, C, hC, ?_⟩
  intro x hx y hy
  rw [← hsame (ball_subset_ball (min_le_right r s) hx),
    ← hsame (ball_subset_ball (min_le_right r s) hy)]
  exact hh x (ball_subset_ball (min_le_left r s) hx) y (ball_subset_ball (min_le_left r s) hy)

end OAI.Analysis.PDE.Nonlinear
end
end WrapFile1352

noncomputable section WrapFile1353
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryThirdTensorFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryThirdTensorFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryThirdTensorSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance boundaryThirdTensorSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem trilinear_norm_le_of_coordinate_bound
    (T : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ)
    {M : ℝ}
    (h : ∀ i j k, |T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      (EuclideanSpace.single k 1)| ≤ M) :
    ‖T‖ ≤ (Fintype.card I : ℝ)^3 * M := by
  calc
    ‖T‖ ≤ ∑ i, ‖T (EuclideanSpace.single i 1)‖ := by
      simpa only [EuclideanSpace.basisFun_apply] using
        OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ) T
    _ ≤ ∑ _i : I, ∑ _j : I, ∑ _k : I, M := by
      apply Finset.sum_le_sum
      intro i _
      have h₁ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ) (T (EuclideanSpace.single i 1))
      simp only [EuclideanSpace.basisFun_apply] at h₁
      apply h₁.trans
      apply Finset.sum_le_sum
      intro j _
      have h₂ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis (EuclideanSpace.basisFun I ℝ)
        (T (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      simp only [EuclideanSpace.basisFun_apply] at h₂
      apply h₂.trans
      apply Finset.sum_le_sum
      intro k _
      simpa only [EuclideanSpace.basisFun_apply, Real.norm_eq_abs] using h i j k
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_difference_le_of_tangential_and_normal
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (k : I) (x y : EuclideanSpace ℝ I) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (htan : ∀ i, i ≠ k →
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤ M)
    (hnormal : |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) y
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ N) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
      (Fintype.card I : ℝ)^3 * (M+N) := by
  have hentry (i) (hi : i ≠ k) (a b : I) :
      |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M := by
    let D := fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x -
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y
    have hD := (D (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
    have hD' := D.le_opNorm (EuclideanSpace.single a 1)
    have he : ‖D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ ‖D‖ := by
      simpa using hD.trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    exact (show _ ≤ ‖D‖ from he).trans (htan i hi)
  apply trilinear_norm_le_of_coordinate_bound
  intro i a b
  simp only [sub_apply, OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu]
  by_cases hi : i = k
  · subst i
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · subst b
        exact hnormal.trans (le_add_of_nonneg_left hM)
      · rw [hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) x |>.symm,
          hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) y |>.symm]
        exact (hentry b hb k k).trans (le_add_of_nonneg_right hN)
    · rw [hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) x,
        hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) y]
      exact (hentry a ha b k).trans (le_add_of_nonneg_right hN)
  · exact (hentry i hi a b).trans (le_add_of_nonneg_right hN)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_norm_le_of_tangential_and_normal
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u)
    (k : I) (x : EuclideanSpace ℝ I) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (htan : ∀ i, i ≠ k →
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x‖ ≤ M)
    (hnormal : |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
          (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ N) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  have hentry (i) (hi : i ≠ k) (a b : I) :
      |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
          (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)| ≤ M := by
    let D := fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x
    have hD := (D (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
    have hD' := D.le_opNorm (EuclideanSpace.single a 1)
    have he : ‖D (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ ‖D‖ := by
      simpa using hD.trans (mul_le_mul_of_nonneg_right hD' (norm_nonneg _))
    exact (show _ ≤ ‖D‖ from he).trans (htan i hi)
  apply trilinear_norm_le_of_coordinate_bound
  intro i a b
  simp only [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu]
  by_cases hi : i = k
  · subst i
    by_cases ha : a = k
    · subst a
      by_cases hb : b = k
      · subst b
        exact hnormal.trans (le_add_of_nonneg_left hM)
      · rw [hessian_directional_cycle hu (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)
            (EuclideanSpace.single b 1) x |>.symm]
        exact (hentry b hb k k).trans (le_add_of_nonneg_right hN)
    · rw [hessian_directional_cycle hu (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
          (EuclideanSpace.single k 1) x]
      exact (hentry a ha b k).trans (le_add_of_nonneg_right hN)
  · exact (hentry i hi a b).trans (le_add_of_nonneg_right hN)

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1353

noncomputable section WrapFile1430
noncomputable section
open Set
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSchauderFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSchauderFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSchauderSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdSchauderSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_holder_of_tangent_and_equation
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∀ x y : S,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        (Fintype.card I : ℝ)^3 * (M+N) * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
  classical
  dsimp only
  let T (p : I × I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
    holderEvaluate (holderEvaluate (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hT (p) (hp : p ≠ (k,k)) (x : S) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (T p) x = tangentThirdEntry u k p.1 p.2 x := by
    have hi := tangentThirdEntry_uses_tangent k p.1 p.2 hp
    simp only [T, value_holderEvaluate, hB _ hi, tangentThirdEntry]
    split_ifs <;> rfl
  have hTn (p) (hp : p ≠ (k,k)) : ‖T p‖ ≤ M := by
    apply (holderEvaluate_norm_le _ (by simp)).trans
    apply (holderEvaluate_norm_le _ (by simp)).trans
    exact hBn _ (tangentThirdEntry_uses_tangent k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := exists_pure_normal_third_holder hα hu k a A T R hA hT hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hTn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  intro x y
  have ht (i) (hi : i ≠ k) :
      ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x -
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤
        M * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hB i hi x, ← hB i hi y]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le (B i) x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right (hBn i hi) (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hn : |fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) x
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1) -
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1))) y
        (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤
      N * ‖(x : EuclideanSpace ℝ I)-y‖^α := by
    rw [← hH x, ← hH y, ← Real.norm_eq_abs]
    exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le H x y).trans (by
      simpa only [Subtype.dist_eq, dist_eq_norm] using
        mul_le_mul_of_nonneg_right hHn' (Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) α))
  have hh := third_difference_le_of_tangential_and_normal hu k x y
    (mul_nonneg hM (Real.rpow_nonneg (norm_nonneg _) _))
    (mul_nonneg hN (Real.rpow_nonneg (norm_nonneg _) _)) ht hn
  convert hh using 1 ; ring

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1430

noncomputable section WrapFile1431
noncomputable section
open Set
open scoped BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetFirstGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetFirstSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetSecondGroup : NormedAddCommGroup
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetSecondSpace : NormedSpace ℝ
    (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_third_holder_of_tangent_and_equation
    {S : Set (EuclideanSpace ℝ I)} {α : ℝ} (hα : 0 ≤ α)
    {u : EuclideanSpace ℝ I → ℝ} (hu : ContDiff ℝ 3 u) (k : I)
    (a : EuclideanSpace ℝ I → Matrix I I ℝ)
    (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α)
    (hA : ∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2)
    (hB : ∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x)
    {M μ : ℝ} (hM : 0 ≤ M) (hμ : 0 < μ)
    (hBn : ∀ i, i ≠ k → ‖B i‖ ≤ M) (hpos : ∀ x : S, μ ≤ a x k k)
    (heq : ∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
      (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) :
    let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
      (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
    ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
        (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
      (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
      ‖T‖ ≤ (Fintype.card I : ℝ)^3 * (M+N) := by
  classical
  dsimp only
  let P (p : I × I) : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α :=
    holderEvaluate (holderEvaluate (B (if p.1 = k then p.2 else p.1))
      (EuclideanSpace.single (if p.1 = k then k else p.2) 1)) (EuclideanSpace.single k 1)
  have hP (p) (hp : p ≠ (k,k)) (x : S) :
      OAI.Analysis.Normed.Function.Holder.HolderMap.value (P p) x = tangentThirdEntry u k p.1 p.2 x := by
    have hi := tangentThirdEntry_uses_tangent k p.1 p.2 hp
    simp only [P, value_holderEvaluate, hB _ hi, tangentThirdEntry]
    split_ifs <;> rfl
  have hPn (p) (hp : p ≠ (k,k)) : ‖P p‖ ≤ M := by
    apply (holderEvaluate_norm_le _ (by simp)).trans
    apply (holderEvaluate_norm_le _ (by simp)).trans
    exact hBn _ (tangentThirdEntry_uses_tangent k p.1 p.2 hp)
  obtain ⟨H, hH, hHn⟩ := exists_pure_normal_third_holder hα hu k a A P R hA hP hμ hpos heq
  let N := 2 * (μ⁻¹ + (μ*μ)⁻¹ * ‖A (k,k)‖) *
    (‖R‖ + ∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2 * ‖A p‖ * M)
  have hHn' : ‖H‖ ≤ N := by
    apply hHn.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left (hPn p (Finset.mem_erase.mp hp).1) (by positivity)
  have hN : 0 ≤ N := (norm_nonneg H).trans hHn'
  let C := (Fintype.card I : ℝ)^3 * (M+N)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb (x : S) : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C := by
    apply third_norm_le_of_tangential_and_normal hu k x hM hN
    · intro i hi
      rw [← hB i hi x]
      exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans (hBn i hi)
    · rw [← hH x, ← Real.norm_eq_abs]
      exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le _ _).trans hHn'
  have hh (x y : S) :
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
        C * dist x y ^ α := by
    simpa only [Subtype.dist_eq, dist_eq_norm, C, N] using
      third_holder_of_tangent_and_equation hα hu k a A R B hA hB hM hμ hBn hpos heq x y
  have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) := by
    have hd₁ : ContDiff ℝ 2 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    have hd : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ u)) :=
      hd₁.fderiv_right (by norm_num)
    exact (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
  let T : S →ᵇ (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ]
      EuclideanSpace ℝ I →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hb
  refine ⟨OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα T hh, fun _ => rfl, ?_⟩
  exact (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα T hC hh).trans
    (max_le (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hC hb) le_rfl)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_uniform_third_holder
    {α : ℝ} (hα : 0 ≤ α)
    {μ N : ℝ} (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ I))
      (u : EuclideanSpace ℝ I → ℝ), ContDiff ℝ 3 u → ∀ k : I,
      ∀ (a : EuclideanSpace ℝ I → Matrix I I ℝ)
        (A : I × I → OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α) (R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
        (B : I → OAI.Analysis.Normed.Function.Holder.HolderMap S (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α),
      (∀ p (x : S), OAI.Analysis.Normed.Function.Holder.HolderMap.value (A p) x = a x p.1 p.2) →
      (∀ p, ‖A p‖ ≤ N) →
      (∀ i, i ≠ k → ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
        fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x) →
      ∀ M Q, 0 ≤ M → 0 ≤ Q → (∀ i, i ≠ k → ‖B i‖ ≤ M) → ‖R‖ ≤ Q →
      (∀ x : S, μ ≤ a x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator a
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
          (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(M+Q) := by
  classical
  let d : ℝ := Fintype.card I
  let P := 2*(μ⁻¹+(μ*μ)⁻¹*N)
  let C := 1+d^3*(1+P*(1+2*d^2*N))
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S u hu k a A R B hA hAn hB M Q hM hQ hBn hRn hpos heq
  obtain ⟨T, hT, hTn⟩ := exists_third_holder_of_tangent_and_equation
    hα hu k a A R B hA hB hM hμ hBn hpos heq
  refine ⟨T, hT, hTn.trans ?_⟩
  have hs : (∑ p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*‖A p‖*M) ≤
      d^2*(2*N*M) := by
    calc
      _ ≤ ∑ _p ∈ (Finset.univ : Finset (I × I)).erase (k,k), 2*N*M := by
        apply Finset.sum_le_sum
        intro p hp
        gcongr
        exact hAn p
      _ ≤ ∑ _p : I × I, 2*N*M :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun _ _ _ => by positivity)
      _ = d^2*(2*N*M) := by simp [d, pow_two]
  have hp : 2*(μ⁻¹+(μ*μ)⁻¹*‖A (k,k)‖) ≤ P := by
    dsimp only [P]
    gcongr
    exact hAn (k,k)
  calc
    _ ≤ d^3*(M+P*(Q+d^2*(2*N*M))) := by
      change d^3 * _ ≤ _
      gcongr
    _ ≤ C*(M+Q) := by
      dsimp only [C]
      nlinarith [mul_nonneg (pow_nonneg hd 3) hQ,
        mul_nonneg (pow_nonneg hd 3) (mul_nonneg hP hM),
        mul_nonneg (pow_nonneg hd 3)
          (mul_nonneg hP (mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*d^2) hN) hQ))]

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1431

noncomputable section WrapFile1516
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorTensorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorTensorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorTensorSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorTensorSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorTensorThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance interiorTensorThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_norm_le_of_directional_hessians
    (b : OrthonormalBasis I ℝ E) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    (x : E) (M : ℝ)
    (h : ∀ i, ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i))) x‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (b i)‖ :=
      OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis b _
    _ ≤ ∑ _i : I, M := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu] using h i
    _ = _ := by simp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem third_difference_le_of_directional_hessians
    (b : OrthonormalBasis I ℝ E) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    (x y : E) (M : ℝ)
    (h : ∀ i, ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i))) x-
      fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (b i))) y‖ ≤ M) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y‖ ≤
      (Fintype.card I : ℝ)*M := by
  calc
    _ ≤ ∑ i, ‖(fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x-
        fderiv ℝ (fderiv ℝ (fderiv ℝ u)) y) (b i)‖ := OAI.Analysis.PDE.Nonlinear.clm_norm_le_sum_basis b _
    _ ≤ ∑ _i : I, M := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sub_apply, OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu] using h i
    _ = _ := by simp

end OAI.Analysis.PDE.Schauder
end
end WrapFile1516

noncomputable section WrapFile1517
noncomputable section
open Set
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.PDE.Nonlinear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdJetThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_fderiv_directional_le (u : E → ℝ) (hu : ContDiff ℝ 2 u) (v x : E) :
    ‖fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x‖ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖*‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  change ‖OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) z x‖ ≤ _
  rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice hu]
  calc
    _ ≤ ‖fderiv ℝ (fderiv ℝ u) x z‖*‖v‖ := (fderiv ℝ (fderiv ℝ u) x z).le_opNorm v
    _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖*‖z‖)*‖v‖ :=
      mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ u) x).le_opNorm z) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_directional_C2Holder {Ω K : Set E} (hΩ : IsOpen Ω) (hΩK : Ω ⊆ K)
    {α Q : ℝ} (hα : 0 ≤ α) (hQ : 0 ≤ Q) (u : E → ℝ) (hu : ContDiff ℝ 3 u)
    (T : OAI.Analysis.Normed.Function.Holder.HolderMap K (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (hT : ∀ x : K, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x)
    (h₁ : ∀ x ∈ K, ‖fderiv ℝ u x‖ ≤ Q)
    (h₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ Q)
    (v : E) (hv : ‖v‖ ≤ 1) :
    ∃ U : OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α, ‖U‖ ≤ Q+‖T‖ ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.value U x = OAI.Analysis.PDE.Dirichlet.directionalDerivative u v x) ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.firstDerivative U x = fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) x) ∧
      (∀ x : K, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative U x = fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v)) x) := by
  let w := OAI.Analysis.PDE.Dirichlet.directionalDerivative u v
  have hw : ContDiff ℝ 2 w := OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (by norm_num) v
  have hw₀ : ∀ x ∈ K, ‖w x‖ ≤ Q := by
    intro x hx
    exact ((fderiv ℝ u x).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa only [mul_one] using h₁ x hx))
  have hw₁ : ∀ x ∈ K, ‖fderiv ℝ w x‖ ≤ Q := by
    intro x hx
    exact (norm_fderiv_directional_le u (hu.of_le (by norm_num)) v x).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans (by simpa only [mul_one] using h₂ x hx))
  have hw₂ : ∀ x ∈ K, ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ ‖T‖ := by
    intro x hx
    rw [← OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu, ← hT ⟨x, hx⟩]
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x,hx⟩).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
        (by simpa only [mul_one] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le T ⟨x,hx⟩))
  have hwh : ∀ x ∈ K, ∀ y ∈ K,
      ‖fderiv ℝ (fderiv ℝ w) x-fderiv ℝ (fderiv ℝ w) y‖ ≤ ‖T‖*(dist x y)^α := by
    intro x hx y hy
    rw [← OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu, ← OAI.Analysis.PDE.Nonlinear.third_derivative_directional_hessian u hu,
      ← hT ⟨x,hx⟩, ← hT ⟨y,hy⟩, ← sub_apply]
    exact ((OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨x,hx⟩-OAI.Analysis.Normed.Function.Holder.HolderMap.value T ⟨y,hy⟩).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans
        (by simpa only [mul_one, Subtype.dist_eq] using OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le T ⟨x,hx⟩ ⟨y,hy⟩))
  let U := OAI.Analysis.Normed.Function.Holder.C2Holder.ofContDiff hΩ hΩK hα w hw hw₀ hw₁ hw₂ hwh
  refine ⟨U, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  apply OAI.Analysis.Normed.Function.Holder.C2Holder.norm_le_of_bounds hα (add_nonneg hQ (norm_nonneg _))
  · intro x
    exact (hw₀ x x.property).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro x
    exact (hw₁ x x.property).trans (le_add_of_nonneg_right (norm_nonneg _))
  · intro x
    exact (hw₂ x x.property).trans (le_add_of_nonneg_left hQ)
  · intro x y
    exact (hwh x x.property y y.property).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hQ) (Real.rpow_nonneg dist_nonneg _))

end OAI.Analysis.PDE.Schauder
end
end WrapFile1517

noncomputable section WrapFile1433
noncomputable section
open Set
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Schauder OAI.Analysis.PDE.Dirichlet

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdRecoveryFirstGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdRecoveryFirstSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdRecoverySecondGroup {m : ℕ} : NormedAddCommGroup
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance thirdRecoverySecondSpace {m : ℕ} : NormedSpace ℝ
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem matrix_entry_holder_norm_le {X : Type*} [MetricSpace X] {m : ℕ} {α : ℝ}
    (hα : 0 ≤ α) (A : OAI.Analysis.Normed.Function.Holder.HolderMap X (Matrix (Fin m) (Fin m) ℝ) α) (i j : Fin m) :
    ‖OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM i j) A‖ ≤ ‖A‖ := by
  apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα (norm_nonneg A)
  · intro x
    change ‖OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i j‖ ≤ ‖A‖
    exact ((norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x i) j).trans
      (norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x) i)).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_value_le A x)
  · intro x y
    change ‖(OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i j‖ ≤ _
    exact ((norm_le_pi_norm ((OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i) j).trans
      (norm_le_pi_norm (OAI.Analysis.Normed.Function.Holder.HolderMap.value A x-OAI.Analysis.Normed.Function.Holder.HolderMap.value A y) i)).trans
        (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_sub_le A x y)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_local_third_holder {m : ℕ} {α μ N : ℝ}
    (hα : 0 ≤ α) (hμ : 0 < μ) (hN : 0 ≤ N) :
    ∃ C > 0, ∀ (S : Set (EuclideanSpace ℝ (Fin m)))
      (u : EuclideanSpace ℝ (Fin m) → ℝ), ContDiff ℝ 3 u → ∀ k : Fin m,
      ∀ A : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) (Matrix (Fin m) (Fin m) ℝ) α,
      ‖A‖ ≤ N → ∀ R : OAI.Analysis.Normed.Function.Holder.HolderMap (EuclideanSpace ℝ (Fin m)) ℝ α,
      ∀ J Q, 0 ≤ J → 0 ≤ Q → ‖R‖ ≤ Q →
      (∀ i, i ≠ k → ∀ x : S,
        ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x‖ ≤ J) →
      (∀ i, i ≠ k → ∀ x y : S,
        ‖fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) x-
          fderiv ℝ (fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1))) y‖ ≤
            J*dist x y^α) →
      (∀ x : S, μ ≤ OAI.Analysis.Normed.Function.Holder.HolderMap.value A x k k) →
      (∀ x : S, OAI.Analysis.PDE.Dirichlet.indexedNondivergenceOperator (OAI.Analysis.Normed.Function.Holder.HolderMap.value A)
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single k 1)) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) →
      ∃ T : OAI.Analysis.Normed.Function.Holder.HolderMap S
          (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ]
            EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) α,
        (∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value T x = fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x) ∧
        ‖T‖ ≤ C*(J+Q) := by
  classical
  obtain ⟨C, hC, hthird⟩ := exists_uniform_third_holder (I := Fin m) hα hμ hN
  refine ⟨C, hC, ?_⟩
  intro S u hu k A hAn R J Q hJ hQ hRn hbn hbh hdiag he
  let E := EuclideanSpace ℝ (Fin m)
  let w (i : Fin m) := OAI.Analysis.PDE.Dirichlet.directionalDerivative u (EuclideanSpace.single i 1)
  let B (i : Fin m) : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] ℝ) α := by
    by_cases hi : i = k
    · exact 0
    · have hw : ContDiff ℝ 2 (w i) :=
        OAI.Analysis.PDE.Dirichlet.contDiff_directionalDerivative hu (m := 2) (by norm_num) _
      have hd : ContDiff ℝ 1 (fderiv ℝ (w i)) := hw.fderiv_right (by norm_num)
      have hc : Continuous (fun x : S => fderiv ℝ (fderiv ℝ (w i)) x) :=
        (hd.continuous_fderiv one_ne_zero).comp continuous_subtype_val
      let v : S →ᵇ (E →L[ℝ] E →L[ℝ] ℝ) :=
        BoundedContinuousFunction.ofNormedAddCommGroup _ hc J (hbn i hi)
      have hh : ∀ x y : S, ‖v x-v y‖ ≤ J*dist x y^α := hbh i hi
      exact OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα v hh
  have hB (i) (hi : i ≠ k) (x : S) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (B i) x =
      fderiv ℝ (fderiv ℝ (w i)) x := by simp only [B, dite_eq_right hi]; rfl
  have hBn (i) (hi : i ≠ k) : ‖B i‖ ≤ J := by
    apply OAI.Analysis.Normed.Function.Holder.HolderMap.norm_le_of_bounds hα hJ
    · intro x
      rw [hB i hi]
      exact hbn i hi x
    · intro x y
      rw [hB i hi, hB i hi]
      exact hbh i hi x y
  let Ar := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (Subtype.val : S → E) isometry_subtype_coe A
  let Ac (p : Fin m × Fin m) := OAI.Analysis.Normed.Function.Holder.HolderMap.mapCLM (OAI.Analysis.PDE.Schauder.matrixEntryCLM p.1 p.2) Ar
  have hAc (p) : ‖Ac p‖ ≤ N := (matrix_entry_holder_norm_le hα Ar p.1 p.2).trans
    ((OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα (Subtype.val : S → E) isometry_subtype_coe A).trans hAn)
  let Rr := OAI.Analysis.PDE.Schauder.holderIsometricPullback hα (Subtype.val : S → E) isometry_subtype_coe R
  have hRr : ‖Rr‖ ≤ Q := (OAI.Analysis.PDE.Schauder.norm_holderIsometricPullback_le hα
    (Subtype.val : S → E) isometry_subtype_coe R).trans hRn
  exact hthird S u hu k (OAI.Analysis.Normed.Function.Holder.HolderMap.value A) Ac Rr B (fun _ _ => rfl) hAc hB
    J Q hJ hQ hBn hRr hdiag he

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1433

noncomputable section WrapFile1438
noncomputable section
namespace OAI.Analysis.PDE.Schauder

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_scaled_affine_forcing_le {α r N : ℝ} (hα : 0 ≤ α)
    (hr : 0 ≤ r) (hrone : r ≤ 1) (_ : 0 ≤ N)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap E ℝ α) (x₀ : E) (T : E →L[ℝ] E) (hT : ‖T‖ ≤ N) :
    ‖(r^2) • holderLinearAffinePullback hα F x₀ T‖ ≤ (1 + N^α) * ‖F‖ := by
  have hpull := OAI.Analysis.PDE.Nonlinear.norm_holderLinearAffinePullback_le hα F x₀ T
  have hr2 : |r^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  rw [norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ((1 + N^α) * ‖F‖) := by
      apply mul_le_mul hr2 _ (norm_nonneg _) (by positivity)
      exact hpull.trans (by gcongr)
    _ = _ := one_mul _

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem norm_scaled_affine_drift_le {α r N J Nb : ℝ} (hα : 0 ≤ α)
    (hN : 0 ≤ N) (hJ : 0 ≤ J) (_ : 0 ≤ Nb)
    (b : OAI.Analysis.Normed.Function.Holder.HolderMap E E α) (hb : ‖b‖ ≤ Nb) (x₀ : E) (T : E ≃L[ℝ] E)
    (hT : ‖T.toContinuousLinearMap‖ ≤ N) (hTi : ‖T.symm.toContinuousLinearMap‖ ≤ J) :
    ‖affineDriftHolder hα b x₀ T (r^2)‖ ≤ r^2 * J * (1 + N^α) * Nb := by
  apply (norm_affineDriftHolder_le hα b x₀ T (r^2)).trans
  rw [abs_of_nonneg (sq_nonneg r)]
  gcongr

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem schauder_pullback_constant_bound {K Q D ε H M F F' : ℝ}
    (hK : 0 ≤ K) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (hH : 0 ≤ H) (hM : 0 ≤ M) (hF : 0 ≤ F) (hF' : F' ≤ Q*F) :
    K * ((ε/(K+1))*H + D*(F'+M)) ≤ ε*H + ((K+1)*D*(Q+1))*(F+M) := by
  have hKe : K * (ε/(K+1)) ≤ ε := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith
  have hforcing : K*D*(F'+M) ≤ ((K+1)*D*(Q+1))*(F+M) := by
    calc
      _ ≤ K*D*(Q*F+M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (K+1)*D*(Q*F+M) := by gcongr; linarith
      _ ≤ (K+1)*D*((Q+1)*(F+M)) := by
        gcongr
        nlinarith
      _ = _ := by ring
  nlinarith [mul_le_mul_of_nonneg_right hKe hH]

end OAI.Analysis.PDE.Schauder
end
end WrapFile1438
