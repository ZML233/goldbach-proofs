import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part044
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part046
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part047
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part049
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part050
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part051
import Conjectures.MathEncyclopedia.KakeyaAllDimensions.Part052

noncomputable section WrapFile0768
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Filter Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped Topology Matrix ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slots_hessian_gap {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hr : ContDiff ℝ 2 r)
    {ε : ℝ} (hε : 0 < ε) {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hrpos : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x - OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x)).PosDef := by
  let F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
  have hF : ContDiff ℝ 2 F := (hf.add (hg.const_smul (-1 : ℝ))).add (hr.const_smul ε)
  have hN := OAI.OLinearAlgebra.Moore.complexify_hessianMap_posSemidef e (OAI.Analysis.PDE.Dirichlet.realHessian_neg_posSemidef_of_localMax hF hmax)
  have hn : OAI.Analysis.Calculus.Quaternion.hessianMap e (-OAI.Analysis.PDE.Dirichlet.realHessian F x) = -OAI.Analysis.PDE.Dirichlet.quaternionHessian e F x := by
    rw [← neg_one_smul ℝ (OAI.Analysis.PDE.Dirichlet.realHessian F x), OAI.Analysis.Calculus.Quaternion.hessianMap_smul]
    simp only [OAI.Analysis.PDE.Dirichlet.quaternionHessian, neg_one_smul]
  rw [hn] at hN
  have hHF : OAI.Analysis.PDE.Dirichlet.quaternionHessian e F x =
      OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x + (-1 : ℝ) • OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x +
        ε • OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x := by
    dsimp only [F]
    rw [OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e (hf.add (hg.const_smul (-1 : ℝ))) hr,
      OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul e hf hg]
  have hgap : OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x - OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x =
      -OAI.Analysis.PDE.Dirichlet.quaternionHessian e F x + ε • OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x := by
    rw [hHF]
    module
  rw [hgap, OAI.OLinearAlgebra.Moore.complexify_add, OAI.OLinearAlgebra.Moore.complexify_real_smul]
  exact Matrix.PosDef.posSemidef_add hN (hrpos.smul hε)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slots_hessian_gap_at {n s : ℕ} (e : Fin s → Quaternion ℝ)
    {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ} {x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hr : ContDiffAt ℝ 2 r x)
    {ε : ℝ} (hε : 0 < ε)
    (hrpos : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x)).PosDef)
    (hmax : IsLocalMax (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) x) :
    (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x - OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x)).PosDef := by
  obtain ⟨f', hf', hfeq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hf
  obtain ⟨g', hg', hgeq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hg
  obtain ⟨r', hr', hreq⟩ := OAI.Analysis.PDE.Dirichlet.exists_contDiff_extension_near_point hr
  have heq : (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) =ᶠ[𝓝 x]
      (fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y) := by
    filter_upwards [hfeq, hgeq, hreq] with y hfy hgy hry
    rw [hfy, hgy, hry]
  have hm : IsLocalMax (fun y ↦ (f' y + (-1 : ℝ) • g' y) + ε • r' y) x := by
    have heqx := heq.self_of_nhds
    dsimp only at heqx
    filter_upwards [hmax, heq] with y hy heqy
    rw [heqy, heqx]
    exact hy
  have hR : (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r' x)).PosDef := by
    rwa [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hreq]
  have hh := slots_hessian_gap e hf' hg' hr' hε hR hm
  simpa only [OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hgeq, OAI.Analysis.PDE.Dirichlet.quaternionHessian_congr_germ e hfeq] using hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slots_dirichlet_comparison_representatives {n s : ℕ} (hn : 1 ≤ n)
    (e : Fin s → Quaternion ℝ) {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    {K : Set (OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)} (p : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s)
    (hK : IsCompact K) (hKD : K ⊆ {x | r x ≤ 0})
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hrep : ∀ x, r x ≤ 0 → p x ∈ K)
    (hrp : ∀ x, r x ≤ 0 → r (p x) = r x)
    (hfp : ∀ x, r x ≤ 0 → f (p x) = f x)
    (hgp : ∀ x, r x ≤ 0 → g (p x) = g x)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x)).PosDef)
    (hdet : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g x) ≤ OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  intro x hx
  have heps (ε : ℝ) (hε : 0 < ε) : f x - g x + ε * r x ≤ 0 := by
    let F : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ := fun y ↦ (f y + (-1 : ℝ) • g y) + ε • r y
    have hF : ContinuousOn F {x | r x ≤ 0} :=
      (hfc.add (hgc.const_smul (-1 : ℝ))).add (hr.continuous.continuousOn.const_smul ε)
    have hFp : ∀ z, r z ≤ 0 → F (p z) = F z := by
      intro z hz
      simp only [F, hfp z hz, hgp z hz, hrp z hz]
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn ⟨p x, hrep x hx⟩ (hF.mono hKD)
    by_cases hyz : r y = 0
    · have hxy : F (p x) ≤ F y := hmax (hrep x hx)
      rw [hFp x hx] at hxy
      have hby := hbd y hyz
      dsimp only [F, smul_eq_mul] at hxy
      rw [hyz] at hxy
      linarith
    · have hyneg : r y < 0 := lt_of_le_of_ne (hKD hy) hyz
      have hlocal := OAI.Analysis.PDE.Dirichlet.localMax_of_compact_representatives p hr.continuous hrep hFp hyneg hmax
      have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
      have hgap := slots_hessian_gap_at e
        (hf.contDiffAt (hΩ.mem_nhds hyneg)) (hg.contDiffAt (hΩ.mem_nhds hyneg))
        hr.contDiffAt hε (hrpos y hyneg) hlocal
      have hne : OAI.Analysis.PDE.Dirichlet.quaternionHessian e g y ≠ OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y := by
        intro heq
        have hd := hgap.diag_pos (i := ((⟨0, by omega⟩ : Fin n), (0 : Fin 2)))
        have hrr := (Complex.pos_iff.mp hd).1
        simp [heq, OAI.OLinearAlgebra.Moore.complexify, OAI.OLinearAlgebra.Moore.quaternionMatrix] at hrr
      have hlt := OAI.OLinearAlgebra.Moore.mooreDet_lt_of_posSemidef_difference
        (OAI.Analysis.PDE.Dirichlet.quaternionHessian e f y) (OAI.Analysis.PDE.Dirichlet.quaternionHessian e g y)
        (hfpos y hyneg) hgap.posSemidef hne
      exact False.elim (not_lt_of_ge (hdet y hyneg) hlt)
  have ht : Tendsto (fun ε : ℝ ↦ f x - g x + ε * r x) (𝓝[>] 0) (𝓝 (f x - g x)) := by
    have hc : Continuous (fun ε : ℝ ↦ f x - g x + ε * r x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : f x - g x ≤ 0 := le_of_tendsto ht
    (Filter.Eventually.mono self_mem_nhdsWithin (fun ε hε ↦ heps ε hε))
  exact sub_nonpos.mp hle

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem slots_dirichlet_comparison_lattice {n s : ℕ} (hn : 1 ≤ n)
    (slots : Fin s → Quaternion ℝ)
    {P V ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {C : Set V} (hC : IsCompact C) {f g r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n s → ℝ}
    (hf : ContDiffOn ℝ 2 f {x | r x < 0}) (hg : ContDiffOn ℝ 2 g {x | r x < 0})
    (hr : ContDiff ℝ 2 r)
    (hfc : ContinuousOn f {x | r x ≤ 0}) (hgc : ContinuousOn g {x | r x ≤ 0})
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ C)
    (hrper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r) (hfper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b f)
    (hgper : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b g)
    (hrpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots r x)).PosDef)
    (hfpos : ∀ x, r x < 0 → (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x)).PosDef)
    (hdet : ∀ x, r x < 0 → OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots g x) ≤
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian slots f x))
    (hbd : ∀ x, r x = 0 → f x ≤ g x) : ∀ x, r x ≤ 0 → f x ≤ g x := by
  exact slots_dirichlet_comparison_representatives hn slots (OAI.Analysis.PDE.Dirichlet.latticeRepresentative e b)
    (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hC hr.continuous) Set.inter_subset_right hf hg hr hfc hgc
    (fun x hx => OAI.Analysis.PDE.Dirichlet.latticeRepresentative_mem_sublevelCell e b hrper hbounded hx)
    (fun x _ => hrper.representative x) (fun x _ => hfper.representative x)
    (fun x _ => hgper.representative x) hrpos hfpos hdet hbd

end OAI.Analysis.PDE.Concentration
end
end WrapFile0768

noncomputable section WrapFile0790
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set Matrix OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.OLinearAlgebra.Moore
open scoped MatrixOrder ComplexOrder

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_three_norm_sq {n : ℕ} (x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y‖ ^ 2) x =
      (6 : ℝ) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  have he (α : Fin 3) : OAI.Analysis.Calculus.Quaternion.threeSlots α * star (OAI.Analysis.Calculus.Quaternion.threeSlots α) = 1 := by
    fin_cases α <;> ext <;> norm_num [OAI.Analysis.Calculus.Quaternion.threeSlots, Quaternion.re_mul]
  unfold OAI.Analysis.PDE.Dirichlet.quaternionHessian
  rw [OAI.Analysis.PDE.Dirichlet.realHessian_norm_sq, OAI.Analysis.Calculus.Quaternion.hessianMap_smul, OAI.Analysis.PDE.Dirichlet.hessianMap_one OAI.Analysis.Calculus.Quaternion.threeSlots he]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem quaternionHessian_three_ball {n : ℕ} (x₀ x : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) (h : ℝ) :
    OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => ‖y - x₀‖ ^ 2 - h ^ 2) x =
      (6 : ℝ) • (1 : Matrix (Fin n) (Fin n) (Quaternion ℝ)) := by
  have ht : (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y - x₀‖ ^ 2) =
      (fun y => ‖-x₀ + y‖ ^ 2) := by ext y; rw [sub_eq_add_neg, add_comm]
  have hc : ContDiff ℝ 2 (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have he : (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y - x₀‖ ^ 2 - h ^ 2) =
      (fun y => ‖y - x₀‖ ^ 2 + (-1 : ℝ) • h ^ 2) := by ext y; simp only [smul_eq_mul]; ring
  rw [he, OAI.Analysis.PDE.Dirichlet.quaternionHessian_add_smul OAI.Analysis.Calculus.Quaternion.threeSlots hc contDiff_const,
    OAI.Analysis.PDE.Dirichlet.quaternionHessian_const, smul_zero, add_zero, ht]
  exact (OAI.Analysis.PDE.Dirichlet.quaternionHessian_translation OAI.Analysis.Calculus.Quaternion.threeSlots (fun y : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 => ‖y‖ ^ 2)
    (-x₀) x).trans (quaternionHessian_three_norm_sq _)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem ball_barrier_comparison {n : ℕ} (hn : 1 ≤ n)
    (x₀ : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3) (h α : ℝ) (hh : 0 < h)
    {B u : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 → ℝ}
    (hB : ContDiffOn ℝ 2 B (Metric.ball x₀ h))
    (hu : ContDiffOn ℝ 2 u (Metric.ball x₀ h))
    (hBc : ContinuousOn B (Metric.closedBall x₀ h))
    (huc : ContinuousOn u (Metric.closedBall x₀ h))
    (hpos : ∀ x ∈ Metric.ball x₀ h,
      (OAI.OLinearAlgebra.Moore.complexify (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x)).PosDef)
    (hdet : ∀ x ∈ Metric.ball x₀ h,
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots
        (fun y => B y + α * (‖y - x₀‖ ^ 2 - h ^ 2)) x) ≤
      OAI.OLinearAlgebra.Moore.mooreDet n (OAI.Analysis.PDE.Dirichlet.quaternionHessian OAI.Analysis.Calculus.Quaternion.threeSlots (fun y => B y + u y) x))
    (hbd : ∀ x, ‖x - x₀‖ = h → u x ≤ 0) :
    ∀ x ∈ Metric.closedBall x₀ h, u x ≤ α * (‖x - x₀‖ ^ 2 - h ^ 2) := by
  let r : OAI.Analysis.PDE.Dirichlet.CoordinateSpace n 3 → ℝ := fun x => ‖x - x₀‖ ^ 2 - h ^ 2
  have hr : ContDiff ℝ 2 r :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hb : {x | r x < 0} = Metric.ball x₀ h := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_eq_norm, r, sub_lt_zero]
    exact sq_lt_sq₀ (norm_nonneg _) hh.le
  have hcb : {x | r x ≤ 0} = Metric.closedBall x₀ h := by
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, r, sub_nonpos]
    exact sq_le_sq₀ (norm_nonneg _) hh.le
  have hcomp := slots_dirichlet_comparison_representatives hn OAI.Analysis.Calculus.Quaternion.threeSlots
    (r := r) (f := fun y => B y + u y) (g := fun y => B y + α * r y)
    (K := Metric.closedBall x₀ h) id (isCompact_closedBall x₀ h)
    (by rw [hcb]) (by rw [hb]; exact hB.add hu)
    (by rw [hb]; exact hB.add (contDiffOn_const.mul hr.contDiffOn)) hr
    (by rw [hcb]; exact hBc.add huc)
    (by rw [hcb]; exact hBc.add (continuousOn_const.mul hr.continuous.continuousOn))
    (by intro x hx; exact hcb ▸ hx) (by intros; rfl) (by intros; rfl) (by intros; rfl)
    (by
      intro x hx
      rw [quaternionHessian_three_ball]
      rw [OAI.OLinearAlgebra.Moore.complexify_real_smul, OAI.OLinearAlgebra.Moore.complexify_one]
      exact (Matrix.PosDef.one).smul (by norm_num))
    (by
      intro x hx
      have hx' : x ∈ {x | r x < 0} := hx
      rw [hb] at hx'
      exact hpos x hx')
    (by
      intro x hx
      have hx' : x ∈ {x | r x < 0} := hx
      rw [hb] at hx'
      exact hdet x hx')
    (by
      intro x hx
      have he : ‖x - x₀‖ = h := (sq_eq_sq₀ (norm_nonneg _) hh.le).mp (sub_eq_zero.mp hx)
      have hu0 := hbd x he
      dsimp only [r] at hx ⊢
      rw [hx, mul_zero]
      linarith)
  intro x hx
  have hx' : x ∈ {x | r x ≤ 0} := hcb.symm ▸ hx
  have hi := hcomp x hx'
  exact (add_le_add_iff_left (B x)).mp hi

end OAI.Analysis.PDE.Concentration
end
end WrapFile0790

noncomputable section WrapFile0785
noncomputable section
namespace OAI.Analysis.PDE.Concentration

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def normalizedPhysicalFiber (d : ℕ) : Set (ℂ × (Option (Fin d) → ℂ)) :=
  (fun p : ℂ × (Option (Fin d) → ℂ) => (p.1, OAI.Analysis.Calculus.Current.physicalFiberInverse 1 p.1 p.2)) ''
    OAI.Analysis.Calculus.Current.normalizedInverseParameters d

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem isCompact_normalizedPhysicalFiber (d : ℕ) : IsCompact (normalizedPhysicalFiber d) := by
  apply (OAI.Analysis.Calculus.Current.isCompact_normalizedInverseParameters d).image_of_continuousOn
  intro p hp
  exact (continuousAt_fst.prodMk
    (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint 1 p.1 p.2
      (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hp.2)).restrict_scalars ℝ).continuousAt)).continuousWithinAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalizedPhysicalFiber_subset (d : ℕ) :
    normalizedPhysicalFiber d ⊆ OAI.Analysis.PDE.Green.physicalJointRegularDomain d := by
  rintro p ⟨q, hq, rfl⟩
  change OAI.Analysis.Calculus.Current.physicalEmbedding q.1 (OAI.Analysis.Calculus.Current.physicalFiberInverse 1 q.1 q.2) none ≠ 0
  rw [OAI.Analysis.Calculus.Current.physicalEmbedding_inverse]
  exact OAI.Analysis.Calculus.Current.fiberInverse_Y_ne_zero _ _ _
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator 1 q.1 (by norm_num) hq.1.1 hq.2)
    (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hq.2)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffOn_physicalCoordinates_joint (d : ℕ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberCoordinates 1 p.1 p.2)
      (OAI.Analysis.PDE.Green.physicalJointRegularDomain d) := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none =>
    simpa only [OAI.Analysis.Calculus.Current.physicalFiberCoordinates, Complex.ofReal_one, div_one, Function.comp_def] using
      ((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hp).of_le (by simp)).comp p (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt
  | some i =>
    exact ((OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hp i).of_le (by simp)).comp p (OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem normalized_physical_coordinates_lipschitz (d : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (τ : ℂ) (u q : Option (Fin d) → ℂ),
      1 ≤ ‖τ‖ → ‖τ‖ ≤ 4 → u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d →
      ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u‖ ≤ δ →
      OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 ∧
        ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates 1 τ q - u‖ ≤ C * ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u‖ := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := compact_uniform_local_lipschitz
    (isCompact_normalizedPhysicalFiber d) (OAI.Analysis.PDE.Green.isOpen_physicalJointRegularDomain d)
    (normalizedPhysicalFiber_subset d) (contDiffOn_physicalCoordinates_joint d)
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro τ u q ht ht' hu hq
  have he : ‖(τ, q) - (τ, OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u)‖ = ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u‖ := by
    simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
  have hpair : (τ, OAI.Analysis.Calculus.Current.physicalFiberInverse 1 τ u) ∈ normalizedPhysicalFiber d :=
    ⟨(τ, u), ⟨⟨ht, ht'⟩, hu⟩, rfl⟩
  have hh := hb _ hpair (τ, q) (he.symm ▸ hq)
  dsimp only at hh
  rw [OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse 1 τ u (by norm_num)
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator 1 τ (by norm_num) ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu), he] at hh
  exact hh

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalEmbedding_smul {d : ℕ} (a : ℝ) (τ : ℂ) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.Calculus.Current.physicalEmbedding (a • τ) (a • q) = a • OAI.Analysis.Calculus.Current.physicalEmbedding τ q := by
  have he : OAI.Analysis.Calculus.Current.physicalTimeOffset (d := d) (a • τ) = a • OAI.Analysis.Calculus.Current.physicalTimeOffset τ := by
    ext i
    cases i with
    | none => simp [OAI.Analysis.Calculus.Current.physicalTimeOffset]; ring
    | some i => cases i <;> simp [OAI.Analysis.Calculus.Current.physicalTimeOffset] ; ring
  simp only [OAI.Analysis.Calculus.Current.physicalEmbedding, map_smul, he, smul_add]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberCoordinates_smul {d : ℕ} (a : ℝ) (ha : a ≠ 0)
    (τ : ℂ) (q : Option (Fin d) → ℂ) :
    OAI.Analysis.Calculus.Current.physicalFiberCoordinates a (a • τ) (a • q) = OAI.Analysis.Calculus.Current.physicalFiberCoordinates 1 τ q := by
  ext i
  cases i with
  | none =>
    change OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding (a • τ) (a • q)) / (a : ℂ) = OAI.Analysis.Calculus.Current.phi (OAI.Analysis.Calculus.Current.physicalEmbedding τ q) / 1
    rw [physicalEmbedding_smul, OAI.Analysis.Calculus.Current.phi_smul_real a ha]
    simp only [Complex.real_smul, div_one]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast ha : (a : ℂ) ≠ 0)
  | some i =>
    simp only [OAI.Analysis.Calculus.Current.physicalFiberCoordinates, physicalEmbedding_smul, OAI.Analysis.Calculus.Current.ratio_smul_real a ha]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physical_coordinates_lipschitz (d : ℕ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (a : ℝ) (τ : ℂ) (u q : Option (Fin d) → ℂ),
      0 < a → a ≤ ‖τ‖ → ‖τ‖ ≤ 4 * a → u ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d →
      ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u‖ ≤ a * δ →
      OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0 ∧
        ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q - u‖ ≤ (C / a) * ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u‖ := by
  obtain ⟨δ, C, hδ, hC, hb⟩ := normalized_physical_coordinates_lipschitz d
  refine ⟨δ, C, hδ, hC, ?_⟩
  intro a τ u q ha ht ht' hu hq
  have hτ : ‖a⁻¹ • τ‖ = ‖τ‖ / a := by
    simp [Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv, mul_comm]
  have ht1 : 1 ≤ ‖a⁻¹ • τ‖ := by rw [hτ]; exact (le_div_iff₀ ha).mpr (by simpa using ht)
  have ht4 : ‖a⁻¹ • τ‖ ≤ 4 := by rw [hτ]; exact (div_le_iff₀ ha).mpr (by nlinarith)
  have hq0 := OAI.Analysis.Calculus.Current.physicalFiberInverse_scale a (a⁻¹ • τ) u
  rw [smul_inv_smul₀ ha.ne'] at hq0
  have he : ‖a⁻¹ • q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 (a⁻¹ • τ) u‖ =
      ‖q - OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u‖ / a := by
    have hv : a⁻¹ • q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 (a⁻¹ • τ) u =
        a⁻¹ • (q - OAI.Analysis.Calculus.Current.physicalFiberInverse a τ u) := by
      rw [hq0, smul_sub, inv_smul_smul₀ ha.ne']
    rw [hv]
    simp [norm_smul, Real.norm_eq_abs, abs_of_pos ha, div_eq_mul_inv, mul_comm]
  have hin : ‖a⁻¹ • q - OAI.Analysis.Calculus.Current.physicalFiberInverse 1 (a⁻¹ • τ) u‖ ≤ δ := by
    rw [he]
    exact (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hq)
  have hh := hb (a⁻¹ • τ) u (a⁻¹ • q) ht1 ht4 hu hin
  have hcoords := physicalFiberCoordinates_smul a ha.ne' (a⁻¹ • τ) (a⁻¹ • q)
  rw [smul_inv_smul₀ ha.ne', smul_inv_smul₀ ha.ne'] at hcoords
  have hemp := physicalEmbedding_smul a (a⁻¹ • τ) (a⁻¹ • q)
  rw [smul_inv_smul₀ ha.ne', smul_inv_smul₀ ha.ne'] at hemp
  constructor
  · rw [hemp, Pi.smul_apply]
    exact smul_ne_zero ha.ne' hh.1
  · rw [← hcoords, he] at hh
    convert hh.2 using 1 ; ring

end OAI.Analysis.PDE.Concentration
end
end WrapFile0785

noncomputable section WrapFile0854
noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set OAI.Analysis.Calculus.Current OAI.Analysis.PDE.Green
open scoped ContDiff

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def physicalFiberTransport {d : ℕ} (a : ℝ) (τ₀ τ : ℂ) (q : Option (Fin d) → ℂ) :
    Option (Fin d) → ℂ := OAI.Analysis.Calculus.Current.physicalFiberInverse a τ (OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ₀ q)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberCoordinates_mem_parameter_ball {d : ℕ} (a : ℝ) (τ : ℂ)
    {q : Option (Fin d) → ℂ} (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q ∈ OAI.Analysis.Calculus.Current.fiberParameterBall d := by
  have he := OAI.Analysis.PDE.Green.physical_defining_coordinates a τ q
  change (∑ i, ‖OAI.Analysis.Calculus.Current.physicalFiberCoordinates a τ q i‖ ^ 2) ≤ (1 / 100 : ℝ)
  linarith

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberTransport_defining {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0) :
    OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ (physicalFiberTransport a τ₀ τ q) =
      OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hq
  exact (OAI.Analysis.Calculus.Current.physical_inverse_defining a τ _ ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).trans
    (OAI.Analysis.PDE.Green.physical_defining_coordinates a τ₀ q).symm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberTransport_self {d : ℕ} (a : ℝ) (τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    physicalFiberTransport a τ τ q = q := by
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (hq.trans (by norm_num))
  exact OAI.Analysis.Calculus.Current.physicalCoordinates_left_inverse a τ q ha.ne' hr.1 hr.2

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberTransport_inverse {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0) :
    physicalFiberTransport a τ τ₀ (physicalFiberTransport a τ₀ τ q) = q := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hq
  unfold physicalFiberTransport
  rw [OAI.Analysis.Calculus.Current.physicalCoordinates_right_inverse a τ _ ha.ne'
    (OAI.Analysis.Calculus.Current.fiberParameterBall_numerator a τ ha ht hu) (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)]
  exact physicalFiberTransport_self a τ₀ ha ht₀ hq

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem physicalFiberTransport_bijOn_closed {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) (ht : a ≤ ‖τ‖) :
    BijOn (physicalFiberTransport (d := d) a τ₀ τ)
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0}
      {q | OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0} := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ _ ≤ 0
    rwa [physicalFiberTransport_defining a τ₀ τ ha ht hq]
  · intro q hq r hr he
    have hi := congrArg (physicalFiberTransport a τ τ₀) he
    simpa only [physicalFiberTransport_inverse a τ₀ τ ha ht₀ ht hq,
      physicalFiberTransport_inverse a τ₀ τ ha ht₀ ht hr] using hi
  · intro q hq
    refine ⟨physicalFiberTransport a τ τ₀ q, ?_, physicalFiberTransport_inverse a τ τ₀ ha ht ht₀ hq⟩
    change OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ _ ≤ 0
    rwa [physicalFiberTransport_defining a τ τ₀ ha ht₀ hq]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalCoordinates_joint {d : ℕ} (a : ℝ) (τ : ℂ)
    (q : Option (Fin d) → ℂ) (hY : OAI.Analysis.Calculus.Current.physicalEmbedding τ q none ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => OAI.Analysis.Calculus.Current.physicalFiberCoordinates a p.1 p.2)
      (τ, q) := by
  apply contDiffAt_pi.mpr
  intro i
  cases i with
  | none =>
    have hcomp := ((OAI.Analysis.Calculus.Current.contDiffAt_phi_real _ hY).of_le (m := ∞) (by simp)).comp (τ, q)
      ((OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt (x := (τ, q)))
    exact hcomp.div_const _
  | some i =>
    have hcomp := ((OAI.Analysis.Calculus.Current.contDiffAt_ratio _ hY i).of_le (m := ∞) (by simp)).comp (τ, q)
      ((OAI.Analysis.PDE.Green.contDiff_physicalEmbedding_joint d ∞).contDiffAt (x := (τ, q)))
    exact hcomp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFiberTransport_joint {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht₀ : a ≤ ‖τ₀‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ₀ q ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a τ₀ p.1 p.2)
      (τ, q) := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ₀ hq
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ₀ ha ht₀ (hq.trans (by norm_num))
  have hc := (contDiffAt_physicalCoordinates_joint a τ₀ q hr.1).comp (τ, q)
    (contDiffAt_const.prodMk contDiffAt_snd)
  have hcomp := (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse_joint a τ _ (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).restrict_scalars ℝ).of_le (m := ∞) (by simp)).comp
    (τ, q) (contDiffAt_fst.prodMk hc)
  exact hcomp

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiffAt_physicalFiberTransport_reverse_joint {d : ℕ} (a : ℝ) (τ₀ τ : ℂ)
    (ha : 0 < a) (ht : a ≤ ‖τ‖) {q : Option (Fin d) → ℂ}
    (hq : OAI.Analysis.Calculus.Current.physicalFiberDefining (1 / 10) a τ q ≤ 0) :
    ContDiffAt ℝ ∞ (fun p : ℂ × (Option (Fin d) → ℂ) => physicalFiberTransport a p.1 τ₀ p.2)
      (τ, q) := by
  have hu := physicalFiberCoordinates_mem_parameter_ball a τ hq
  have hr := OAI.Analysis.Calculus.Current.physical_fiber_collar_subset_regular a τ ha ht (hq.trans (by norm_num))
  have hcomp := (((OAI.Analysis.Calculus.Current.contDiffAt_physicalFiberInverse a τ₀ _ (OAI.Analysis.Calculus.Current.fiberParameterBall_denominator hu)).restrict_scalars ℝ).of_le (m := ∞) (by simp)).comp
    (τ, q) (contDiffAt_physicalCoordinates_joint a τ q hr.1)
  exact hcomp

end OAI.Analysis.Fourier.WavePackets
end
end WrapFile0854

noncomputable section WrapFile1648
noncomputable section
open Set Metric
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientLocalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientLocalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientLocalSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientLocalSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chart_first_jet_holder_bound
    {Ω K S : Set E} (hΩK : Ω ⊆ K) (hS : IsOpen S) (hconv : Convex ℝ S)
    (hcompact : IsCompact (closure S)) {G P : E → E}
    (hG : ContDiff ℝ 1 G) (hP : ContDiff ℝ 1 P)
    (hGK : MapsTo G (closure S) K) (hGΩ : MapsTo G S Ω)
    {a : E} {ρ α : ℝ} (hρ : ρ ≤ 1/2) (hα1 : α ≤ 1)
    (hPK : MapsTo P (closedBall a ρ ∩ K) (closure S))
    (hleft : ∀ x ∈ closedBall a ρ ∩ K, G (P x) = x) :
    ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, x ∈ K → ∀ y ∈ closedBall a ρ, y ∈ K →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨L₀,hL₀⟩ := hcompact.exists_bound_of_continuousOn (hG.continuous_fderiv one_ne_zero).continuousOn
  let L := max 1 L₀
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hDG (x) (hx : x ∈ closure S) : ‖fderiv ℝ G x‖ ≤ L :=
    (hL₀ x hx).trans (le_max_right _ _)
  obtain ⟨M,hM,_,hLip⟩ := OAI.Analysis.PDE.Dirichlet.smooth_jet_compact_holder_bound P hP (isCompact_closedBall a ρ)
    (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  refine ⟨L*M, mul_pos hL hM, ?_⟩
  intro U x hx hxK y hy hyK
  have hxP := hPK ⟨hx,hxK⟩
  have hyP := hPK ⟨hy,hyK⟩
  have hh := U.chart_first_lipschitz hS hconv hG hGK hGΩ hL.le hDG hxP hyP
  have hfirst :
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        L*‖U‖*‖P x-P y‖ := by
    rw [boundedZeroExtension_apply _ hxK, boundedZeroExtension_apply _ hyK]
    simpa only [hleft x ⟨hx,hxK⟩, hleft y ⟨hy,hyK⟩] using hh
  have hp : ‖P x-P y‖ ≤ M*dist x y := by
    simpa only [Real.rpow_one] using hLip x hx y hy
  have hdist : dist x y ≤ 1 := by
    have hxy := dist_triangle x a y
    have hxa : dist x a ≤ ρ := hx
    have hay : dist a y ≤ ρ := by simpa only [mem_closedBall, dist_comm] using hy
    linarith
  have hrpow : dist x y ≤ dist x y^α := Real.self_le_rpow_of_le_one dist_nonneg hdist hα1
  calc
    _ ≤ L*‖U‖*(M*dist x y) := hfirst.trans (mul_le_mul_of_nonneg_left hp (by positivity))
    _ ≤ L*‖U‖*(M*(dist x y^α)) := by gcongr
    _ = _ := by ring

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1648

noncomputable section WrapFile1649
noncomputable section
open Set Metric
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientInteriorFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientInteriorFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem interior_first_jet_holder_bound
    {Ω K : Set E} (hΩK : Ω ⊆ K) (hΩ : IsOpen Ω)
    {a : E} (ha : a ∈ Ω) {α : ℝ} (hα1 : α ≤ 1) :
    ∃ ρ > 0, ∃ C > 0, ∀ U : C2Holder (F := ℝ) hΩK α,
      ∀ x ∈ closedBall a ρ, x ∈ K → ∀ y ∈ closedBall a ρ, y ∈ K →
      ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
        C*‖U‖*dist x y^α := by
  obtain ⟨r,hr,hrΩ⟩ := Metric.isOpen_iff.mp hΩ a ha
  let ρ := min (r/4) (1/4)
  have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρr : ρ ≤ r/4 := min_le_left _ _
  have hρ1 : ρ ≤ 1/4 := min_le_right _ _
  have hclosure : closure (ball a (2*ρ)) = closedBall a (2*ρ) :=
    closure_ball a (by positivity)
  have hsmall : closedBall a (2*ρ) ⊆ Ω := by
    intro x hx
    apply hrΩ
    have hx' : dist x a ≤ 2*ρ := hx
    change dist x a < r
    linarith
  have hGK : MapsTo (id : E → E) (closure (ball a (2*ρ))) K := by
    rw [hclosure]
    exact fun x hx => hΩK (hsmall hx)
  obtain ⟨C,hC,hbound⟩ := C2Holder.chart_first_jet_holder_bound hΩK isOpen_ball (convex_ball a (2*ρ))
    (by rw [hclosure]; exact isCompact_closedBall _ _)
    (G := id) (P := id) contDiff_id contDiff_id hGK
    (fun x hx => hsmall (ball_subset_closedBall hx))
    (a := a) (ρ := ρ) (by linarith) hα1
    (by intro x hx; rw [hclosure]; exact closedBall_subset_closedBall (by linarith) hx.1)
    (by intro x hx; rfl)
  exact ⟨ρ,hρ,C,hC,hbound⟩

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1649

noncomputable section WrapFile1647
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientGlobalFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientGlobalFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_lattice_gradient_holder_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α) :
    ∃ C > 0, ∀ U : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b,
      ∀ x y : {x | r x ≤ 0},
        ‖C2Holder.firstDerivative U.val x-C2Holder.firstDerivative U.val y‖ ≤ C*‖U‖*dist x y^α := by
  let Z := C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
  let g : Z → E → (E →L[ℝ] ℝ) := fun U => boundedZeroExtension (C2Holder.firstDerivative U.val)
  have hnorm (U : Z) (x : E) (hx : r x ≤ 0) : ‖g U x‖ ≤ ‖U‖ := by
    change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x‖ ≤ ‖U‖
    rw [boundedZeroExtension_apply (C2Holder.firstDerivative U.val) (show x ∈ {x | r x ≤ 0} from hx)]
    exact ((C2Holder.firstDerivative U.val).norm_coe_le_norm ⟨x,hx⟩).trans (C2Holder.norm_firstDerivative_le U.val)
  have hperiod (U : Z) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (g U) := by
    apply C2Holder.latticePeriodic_firstDerivative (isOpen_lt hr continuous_const) hKΩ
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) < 0) = (r x < 0)
      rw [hrp x l]
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) ≤ 0) = (r x ≤ 0)
      rw [hrp x l]
    · exact U.property.2
  let S := cthickening 1 (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ a ∈ S, ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (U : Z) x, x ∈ S → dist x a ≤ ρ →
        ‖g U x‖ ≤ C*‖U‖ ∧ ∀ y, y ∈ S → dist y a ≤ ρ →
          ‖g U x-g U y‖ ≤ C*‖U‖*dist x y^α := by
    intro a ha
    obtain ⟨ρ,hρ,C,hC,hbound⟩ := hlocal a ha.2
    refine ⟨ρ,max 1 C,hρ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro U x hx hxa
    constructor
    · exact (hnorm U x hx.2).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · intro y hy hya
      exact (hbound U.val x hxa hx.2 y hya hy.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))
  obtain ⟨C,hC,_,hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local hS g
    (fun U : Z => ‖U‖) (fun U => norm_nonneg U) hα hloc
  refine ⟨C+2,by linarith,?_⟩
  intro U x y
  have hhglobal := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => g U) (fun _ => hperiod U) hα.le
    (mul_nonneg hC.le (norm_nonneg U)) (norm_nonneg U)
    (fun _ => hnorm U) (fun _ x hx y hy => hh U x hx y hy)
  have hb := hhglobal () x x.property y y.property
  change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x-
    boundedZeroExtension (C2Holder.firstDerivative U.val) y‖ ≤ (C*‖U‖+2*‖U‖)*dist (x : E) y^α at hb
  rw [boundedZeroExtension_apply _ x.property, boundedZeroExtension_apply _ y.property] at hb
  simpa only [Subtype.dist_eq, add_mul, mul_assoc,
    one_mul] using hb

omit [ProperSpace E] [Fintype ι] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lattice_gradient_holder_clm_of_bound
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P)
    {Ω D : Set E} (hΩD : Ω ⊆ D) {α C : ℝ} (hα : 0 ≤ α) (hC : 0 < C)
    (hbound : ∀ U : C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b,
      ∀ x y : D,
      ‖C2Holder.firstDerivative U.val x-C2Holder.firstDerivative U.val y‖ ≤ C*‖U‖*dist x y^α) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b →L[ℝ]
        HolderMap D (E →L[ℝ] ℝ) α,
      ∀ U, OAI.Analysis.Normed.Function.Holder.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  let Z := C2Holder.LatticeDirichletSpace (hΩK := hΩD) (α := α) e b
  let T (U : Z) : HolderMap D (E →L[ℝ] ℝ) α :=
    OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα (C2Holder.firstDerivative U.val) (hbound U)
  have hT (U : Z) : OAI.Analysis.Normed.Function.Holder.HolderMap.value (T U) = C2Holder.firstDerivative U.val := rfl
  let L₀ : Z →ₗ[ℝ] HolderMap D (E →L[ℝ] ℝ) α := {
    toFun := T
    map_add' := by
      intro U W
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      rfl
    map_smul' := by
      intro c U
      apply OAI.Analysis.Normed.Function.Holder.HolderMap.value_injective
      rfl }
  have hn (U : Z) : ‖L₀ U‖ ≤ max 1 C*‖U‖ := by
    have ht := OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα (C2Holder.firstDerivative U.val)
      (mul_nonneg hC.le (norm_nonneg U)) (hbound U)
    refine ht.trans (max_le ?_ ?_)
    · exact (C2Holder.norm_firstDerivative_le U.val).trans
        (le_mul_of_one_le_left (norm_nonneg U) (le_max_left _ _))
    · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg U)
  exact ⟨L₀.mkContinuous (max 1 C) hn,hT⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_lattice_gradient_holder_clm_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U‖*dist x y^α) :
    ∃ L : C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b →L[ℝ]
        HolderMap {x | r x ≤ 0} (E →L[ℝ] ℝ) α,
      ∀ U, OAI.Analysis.Normed.Function.Holder.HolderMap.value (L U) = C2Holder.firstDerivative U.val := by
  obtain ⟨C,hC,hbound⟩ := C2Holder.uniform_lattice_gradient_holder_of_local e b hK hr
    hrp hbounded hΩK hKΩ hα hlocal
  exact C2Holder.exists_lattice_gradient_holder_clm_of_bound e b hΩK hα.le hC hbound

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1647

noncomputable section WrapFile1646
noncomputable section
open Set Metric Module
open scoped BoundedContinuousFunction
namespace OAI.Analysis.Normed.Function.Holder.C2Holder

open OAI.Analysis.PDE.Dirichlet

variable {E P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientPeriodicFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance gradientPeriodicFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem uniform_periodic_gradient_holder_of_local
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (hΩK : {x | r x < 0} ⊆ {x | r x ≤ 0})
    (hKΩ : {x | r x ≤ 0} ⊆ closure {x | r x < 0})
    {α : ℝ} (hα : 0 < α)
    (hlocal : ∀ a, r a ≤ 0 → ∃ ρ > 0, ∃ C > 0,
      ∀ U : C2Holder (F := ℝ) hΩK α,
        ∀ x ∈ closedBall a ρ, r x ≤ 0 → ∀ y ∈ closedBall a ρ, r y ≤ 0 →
        ‖boundedZeroExtension (C2Holder.firstDerivative U) x-boundedZeroExtension (C2Holder.firstDerivative U) y‖ ≤
          C*‖U.val‖*dist x y^α) :
    ∃ C > 0, ∀ U : {U : C2Holder (F := ℝ) hΩK α //
      OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value U))},
      ∀ x y : {x | r x ≤ 0},
        ‖C2Holder.firstDerivative U.val x-C2Holder.firstDerivative U.val y‖ ≤ C*‖U.val‖*dist x y^α := by
  let Z := {U : C2Holder (F := ℝ) hΩK α //
    OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (boundedZeroExtension (C2Holder.value U))}
  let g : Z → E → (E →L[ℝ] ℝ) := fun U => boundedZeroExtension (C2Holder.firstDerivative U.val)
  have hnorm (U : Z) (x : E) (hx : r x ≤ 0) : ‖g U x‖ ≤ ‖U.val‖ := by
    change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x‖ ≤ ‖U.val‖
    rw [boundedZeroExtension_apply (C2Holder.firstDerivative U.val) (show x ∈ {x | r x ≤ 0} from hx)]
    exact ((C2Holder.firstDerivative U.val).norm_coe_le_norm ⟨x,hx⟩).trans (C2Holder.norm_firstDerivative_le U.val)
  have hperiod (U : Z) : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e b (g U) := by
    apply C2Holder.latticePeriodic_firstDerivative (isOpen_lt hr continuous_const) hKΩ
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) < 0) = (r x < 0)
      rw [hrp x l]
    · intro x l
      change (r (e.symm ((e x).1+(l : P),(e x).2)) ≤ 0) = (r x ≤ 0)
      rw [hrp x l]
    · exact U.property
  let S := cthickening 1 (OAI.Analysis.PDE.Dirichlet.latticeSublevelCell e b K r) ∩ {x | r x ≤ 0}
  have hS : IsCompact S :=
    (OAI.Analysis.PDE.Dirichlet.isCompact_latticeSublevelCell e b hK hr).cthickening.inter_right
      (isClosed_le hr continuous_const)
  have hloc : ∀ a ∈ S, ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧
      ∀ (U : Z) x, x ∈ S → dist x a ≤ ρ →
        ‖g U x‖ ≤ C*‖U.val‖ ∧ ∀ y, y ∈ S → dist y a ≤ ρ →
          ‖g U x-g U y‖ ≤ C*‖U.val‖*dist x y^α := by
    intro a ha
    obtain ⟨ρ,hρ,C,hC,hbound⟩ := hlocal a ha.2
    refine ⟨ρ,max 1 C,hρ,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
    intro U x hx hxa
    constructor
    · exact (hnorm U x hx.2).trans (le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _))
    · intro y hy hya
      exact (hbound U.val x hxa hx.2 y hya hy.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)) (by positivity))
  obtain ⟨C,hC,_,hh⟩ := OAI.Analysis.PDE.Elliptic.compact_family_fixed_holder_of_local hS g
    (fun U : Z => ‖U.val‖) (fun U => norm_nonneg U.val) hα hloc
  refine ⟨C+2,by linarith,?_⟩
  intro U x y
  have hhglobal := OAI.Analysis.PDE.Dirichlet.lattice_holder_of_thickened_cell e b hrp hbounded
    (fun _ : Unit => g U) (fun _ => hperiod U) hα.le
    (mul_nonneg hC.le (norm_nonneg U.val)) (norm_nonneg U.val)
    (fun _ => hnorm U) (fun _ x hx y hy => hh U x hx y hy)
  have hb := hhglobal () x x.property y y.property
  change ‖boundedZeroExtension (C2Holder.firstDerivative U.val) x-
    boundedZeroExtension (C2Holder.firstDerivative U.val) y‖ ≤ (C*‖U.val‖+2*‖U.val‖)*dist (x : E) y^α at hb
  rw [boundedZeroExtension_apply _ x.property, boundedZeroExtension_apply _ y.property] at hb
  simpa only [Subtype.dist_eq, add_mul, mul_assoc,
    one_mul] using hb

end OAI.Analysis.Normed.Function.Holder.C2Holder
end
end WrapFile1646

noncomputable section WrapFile1882
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem contDiff_chartTangentField_infty {G P : E → E}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P) (v : E) :
    ContDiff ℝ ∞ (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) := by
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  exact (hDG.comp hP).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem chartTangentField_tangent_of_linear_level
    {G P : E → E} {r : E → ℝ} (hG : Differentiable ℝ G) (hr : Differentiable ℝ r)
    {U W : Set E} (hW : IsOpen W) (hmap : MapsTo P U W)
    (hinv : ∀ x ∈ U, G (P x) = x)
    (ℓ : E →L[ℝ] ℝ) (c : ℝ) (hlevel : ∀ z ∈ W, r (G z) = c + ℓ z)
    (v : E) (hv : ℓ v = 0) :
    ∀ x ∈ U, fderiv ℝ r x (OAI.Analysis.PDE.Elliptic.chartTangentField G P v x) = 0 := by
  intro x hx
  have hlocal : (fun z ↦ r (G z)) =ᶠ[𝓝 (P x)] (fun z ↦ c + ℓ z) := by
    filter_upwards [hW.mem_nhds (hmap hx)] with z hz
    exact hlevel z hz
  have hleft : HasFDerivAt (fun z ↦ r (G z))
      ((fderiv ℝ r (G (P x))).comp (fderiv ℝ G (P x))) (P x) :=
    (hr (G (P x))).hasFDerivAt.comp (P x) (hG (P x)).hasFDerivAt
  have hright : HasFDerivAt (fun z ↦ c + ℓ z) ℓ (P x) := by
    exact ℓ.hasFDerivAt.const_add c
  have hd : (fderiv ℝ r (G (P x))).comp (fderiv ℝ G (P x)) = ℓ :=
    hleft.fderiv.symm.trans (hlocal.fderiv_eq.trans hright.fderiv)
  have he := congrArg (fun A : E →L[ℝ] ℝ ↦ A v) hd
  simpa only [ContinuousLinearMap.comp_apply, hinv x hx, OAI.Analysis.PDE.Elliptic.chartTangentField, hv] using he

variable {m : ℕ} {P₀ V₀ ι : Type*}
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_chart_tangent
    (e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀)
    (k : Fin m) {r : EuclideanSpace ℝ (Fin m) → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {G P : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : EuclideanSpace ℝ (Fin m)} (hG0 : G 0 = a)
    (hinv : (fun z ↦ P (G z)) =ᶠ[𝓝 (0 : EuclideanSpace ℝ (Fin m))] id)
    (c : ℝ) (hlevel : ∀ z ∈ closedBall 0 2, r (G z) - r a = -c * z k)
    (v : EuclideanSpace ℝ (Fin m)) (hv : v k = 0) :
    ∃ T : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m),
      ContDiff ℝ ∞ T ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat T ∧
      (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) ∧
      ∃ O : Set (EuclideanSpace ℝ (Fin m)), IsOpen O ∧ a ∈ O ∧
        EqOn T (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) O := by
  obtain ⟨hPa, R, hR, U, hU, haU, hRU, hGP, hPU⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by simp)) (hG.of_le (by simp))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  have ht := chartTangentField_tangent_of_linear_level
    (hG.differentiable (by simp)) (hr.differentiable (by simp)) isOpen_ball hPU hGP
    ((-c) • EuclideanSpace.proj k) (r a) (by
      intro z hz
      have hz2 : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin m)) 2 :=
        ball_subset_closedBall ((ball_subset_ball (show (1 : ℝ) ≤ 2 by norm_num)) hz)
      have he := hlevel z hz2
      change r (G z) = r a + -c * z k
      linarith) v (by simp [hv])
  obtain ⟨T, hT, hTp, hTtan, O, hO, haO, hOU, heq⟩ :=
    exists_latticePeriodic_tangent_extension e lat r hrp hU haU
      (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) (contDiff_chartTangentField_infty hG hP v)
      (fun x hx _ ↦ ht x hx)
  exact ⟨T, hT, hTp, hTtan, O, hO, haO, heq⟩

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1882

noncomputable section WrapFile1883
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Elliptic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem twice_fieldDerivative_eq_chart_second
    {G P : E → E} {u : E → ℝ} {T S : E → E}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (v w z : E) (hinv : (fun y ↦ P (G y)) =ᶠ[𝓝 z] id)
    (hT : T =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P v)
    (hS : S =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P w) :
    OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S (G z) =
      fderiv ℝ (fderiv ℝ (fun y ↦ u (G y))) z w v := by
  have he : OAI.Analysis.PDE.Elliptic.fieldDerivative u T =ᶠ[𝓝 (G z)]
      OAI.Analysis.PDE.Elliptic.fieldDerivative u (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) := by
    filter_upwards [hT] with y hy
    simp only [OAI.Analysis.PDE.Elliptic.fieldDerivative, hy]
  change fderiv ℝ (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) (G z) (S (G z)) = _
  rw [he.fderiv_eq, hS.eq_of_nhds]
  simpa only [OAI.Analysis.PDE.Elliptic.chartFieldNormal, OAI.Analysis.PDE.Elliptic.chartTangentField, hinv.eq_of_nhds, id_eq] using
    OAI.Analysis.PDE.Elliptic.chart_field_normal_eq hG hP hu v w z hinv

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem twice_fieldDerivative_chart_germ
    {G P : E → E} {u : E → ℝ} {T S : E → E}
    (hG : ContDiff ℝ 3 G) (hP : ContDiff ℝ 3 P) (hu : ContDiff ℝ 3 u)
    (v w z : E) (hinv : (fun y ↦ P (G y)) =ᶠ[𝓝 z] id)
    (hT : T =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P v)
    (hS : S =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P w) :
    (fun y ↦ OAI.Analysis.PDE.Elliptic.fieldDerivative (OAI.Analysis.PDE.Elliptic.fieldDerivative u T) S (G y)) =ᶠ[𝓝 z]
      (fun y ↦ fderiv ℝ (fderiv ℝ (fun x ↦ u (G x))) y w v) := by
  have hTn := (hG.continuous.tendsto z).eventually hT.eventuallyEq_nhds
  have hSn := (hG.continuous.tendsto z).eventually hS.eventuallyEq_nhds
  filter_upwards [hinv.eventuallyEq_nhds, hTn, hSn] with y hy hTy hSy
  exact twice_fieldDerivative_eq_chart_second hG hP hu v w y hy hTy hSy

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1883

noncomputable section WrapFile1884
noncomputable section
open Set Filter
open scoped Topology
namespace OAI.Analysis.PDE.Elliptic

open OAI.Analysis.Normed.Function.Holder OAI.Analysis.PDE.Dirichlet OAI.Analysis.Calculus.SmoothExtension

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSource1Group : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSource1Space : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSource2Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSource2Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSource3Group : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthSource3Space : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem double_directional_fderiv {u : E → ℝ} (hu : ContDiff ℝ 3 u)
    (v w x h : E) :
    fderiv ℝ (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w) x h =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x h w v := by
  have he : OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative u v) w =
      fun y => fderiv ℝ (fderiv ℝ u) y w v := by
    funext y
    exact OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice (hu.of_le (by norm_num)) w v y
  rw [he]
  have hd : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ u)) x :=
    ((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right
      (m := 1) (by norm_num)).differentiable (by norm_num) x
  have h1 := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
  have h2 := h1.clm_apply (hasFDerivAt_const v x)
  rw [h2.fderiv]
  simp

variable {X : Type*} [MetricSpace X] {α : ℝ}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
def holderDoubleDirectionalDrift (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) (v w : E) : OAI.Analysis.Normed.Function.Holder.HolderMap X ℝ α :=
  holderEvaluate (holderEvaluate (OAI.Analysis.Normed.Function.Holder.HolderMap.action hα D V) w) v

omit [FiniteDimensional ℝ E] in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem holderDoubleDirectionalDrift_norm_le (hα : 0 ≤ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap X (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap X E α) {v w : E} (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖holderDoubleDirectionalDrift hα D V v w‖ ≤ 2*‖D‖*‖V‖ := by
  exact (holderEvaluate_norm_le _ hv).trans
    ((holderEvaluate_norm_le _ hw).trans (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_action_le hα D V))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_double_chart_source
    (A : E → E →L[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 2 G)
    (hP : ContDiff ℝ 1 P) {q f : E → ℝ} (hq : ContDiff ℝ 2 q)
    (hf : ContDiff ℝ 3 f) {S : Set E} (hα : 0 ≤ α)
    (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (heq : ∀ x ∈ S, (q ∘ G) =ᶠ[𝓝 x]
      OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) w)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α)
    (hF : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x = ellipticTrace A q (G x))
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, ellipticTrace
        (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative f v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) ∧
      ‖R‖ ≤ ‖F‖ + 2*‖D‖*‖V‖ := by
  refine ⟨F + holderDoubleDirectionalDrift hα D V v w, ?_, ?_⟩
  · intro x
    have hg := heq x x.property
    rw [← ellipticTrace_congr_germ _ hg]
    have ht := ellipticTrace_inverse_chart_with_drift A
      (hP.differentiable (by norm_num) (G x)) hG.contDiffAt hq.contDiffAt
      (hinv x x.property)
    change ellipticTrace _ (fun y => q (G y)) x = _
    rw [ht]
    change ellipticTrace A q (G x) + fderiv ℝ (q ∘ G) x
      (inverseChartDrift A G P x) = _
    rw [hg.fderiv_eq, double_directional_fderiv hf]
    change _ = OAI.Analysis.Normed.Function.Holder.HolderMap.value F x + OAI.Analysis.Normed.Function.Holder.HolderMap.value D x (OAI.Analysis.Normed.Function.Holder.HolderMap.value V x) w v
    rw [hF,hD,hV]
  · exact (norm_add_le _ _).trans (add_le_add le_rfl
      (holderDoubleDirectionalDrift_norm_le hα D V hv hw))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_double_field_chart_source
    (A : E → E →L[ℝ] E) {G P : E → E} (hG : ContDiff ℝ 4 G)
    (hP : ContDiff ℝ 3 P) {u : E → ℝ} (hu : ContDiff ℝ 4 u)
    {T W : E → E} (hT : ContDiff ℝ 3 T) (hW : ContDiff ℝ 2 W)
    {S : Set E} (hα : 0 ≤ α) (v w : E) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (hinv : ∀ x ∈ S, (fun y => P (G y)) =ᶠ[𝓝 x] id)
    (hTg : ∀ x ∈ S, T =ᶠ[𝓝 (G x)] chartTangentField G P v)
    (hWg : ∀ x ∈ S, W =ᶠ[𝓝 (G x)] chartTangentField G P w)
    (F : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α)
    (D : OAI.Analysis.Normed.Function.Holder.HolderMap S (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α)
    (V : OAI.Analysis.Normed.Function.Holder.HolderMap S E α)
    (hF : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value F x =
      ellipticTrace A (fieldDerivative (fieldDerivative u T) W) (G x))
    (hD : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value D x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ (u ∘ G))) x)
    (hV : ∀ x : S, OAI.Analysis.Normed.Function.Holder.HolderMap.value V x = inverseChartDrift A G P x) :
    ∃ R : OAI.Analysis.Normed.Function.Holder.HolderMap S ℝ α,
      (∀ x : S, ellipticTrace
        (fun y => pullbackEllipticOperator (fderiv ℝ P (G y)) (A (G y)))
        (OAI.Analysis.PDE.Dirichlet.directionalDerivative (OAI.Analysis.PDE.Dirichlet.directionalDerivative (u ∘ G) v) w) x = OAI.Analysis.Normed.Function.Holder.HolderMap.value R x) ∧
      ‖R‖ ≤ ‖F‖ + 2*‖D‖*‖V‖ := by
  have hq : ContDiff ℝ 2 (fieldDerivative (fieldDerivative u T) W) :=
    contDiff_fieldDerivative (contDiff_fieldDerivative hu hT (by norm_num)) hW (by norm_num)
  apply exists_double_chart_source A (hG.of_le (by norm_num)) (hP.of_le (by norm_num))
    hq ((hu.comp hG).of_le (by norm_num)) hα v w hv hw hinv ?_ F D V hF hD hV
  intro x hx
  have he := OAI.Analysis.Calculus.SmoothExtension.twice_fieldDerivative_chart_germ (hG.of_le (by norm_num)) hP
    (hu.of_le (by norm_num)) v w x (hinv x hx) (hTg x hx) (hWg x hx)
  filter_upwards [he] with y hy
  change fieldDerivative (fieldDerivative u T) W (G y) = _
  rw [OAI.Analysis.PDE.Dirichlet.directionalDerivative_twice ((hu.comp hG).of_le (by norm_num))]
  exact hy

end OAI.Analysis.PDE.Elliptic
end
end WrapFile1884

noncomputable section WrapFile1893
noncomputable section
open Set Filter Metric Module
open scoped Topology ContDiff
namespace OAI.Analysis.Calculus.SmoothExtension

open OAI.Analysis.PDE.Elliptic OAI.Analysis.PDE.Dirichlet

variable {E I P₀ V₀ ι : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I]
  [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [Fintype ι]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_field_extension
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀)
    (a : E) (f : E → E) (hf : ContDiff ℝ ∞ f) :
    ∃ T : E → E, ContDiff ℝ ∞ T ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat T ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T f O := by
  obtain ⟨T,hT,hTp,_,O,hO,haO,_,heq⟩ :=
    exists_latticePeriodic_tangent_extension e lat (fun _ => (-1 : ℝ))
      (fun _ _ => rfl) isOpen_univ (mem_univ a) f hf (by
        intro x hx hz
        norm_num at hz)
  exact ⟨T,hT,hTp,O,hO,haO,heq⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_linear_level_tangent
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a) (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z)
    (v : E) (hv : ℓ v = 0) :
    ∃ T : E → E, ContDiff ℝ ∞ T ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat T ∧
      (∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) O := by
  obtain ⟨_,R,hR,U,hU,haU,hRU,hGP,hPU⟩ :=
    OAI.Analysis.PDE.Elliptic.exists_inverse_chart_neighborhood (hP.of_le (by simp)) (hG.of_le (by simp))
      hG0 hinv (show (0 : ℝ) < 1 by norm_num)
  have ht := chartTangentField_tangent_of_linear_level
    (hG.differentiable (by simp)) (hr.differentiable (by simp)) isOpen_ball hPU hGP
    ℓ (r a) (by
      intro z hz
      have hz2 : z ∈ closedBall (0 : E) 2 :=
        ball_subset_closedBall ((ball_subset_ball (show (1 : ℝ) ≤ 2 by norm_num)) hz)
      have he := hlevel z hz2
      linarith) v hv
  obtain ⟨T,hT,hTp,hTtan,O,hO,haO,_,heq⟩ :=
    exists_latticePeriodic_tangent_extension e lat r hrp hU haU
      (OAI.Analysis.PDE.Elliptic.chartTangentField G P v) (contDiff_chartTangentField_infty hG hP v)
      (fun x hx _ => ht x hx)
  exact ⟨T,hT,hTp,hTtan,O,hO,haO,heq⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_latticePeriodic_chart_frame
    (e : E ≃L[ℝ] P₀ × V₀) (lat : Basis ι ℝ P₀) {r : E → ℝ}
    (hr : ContDiff ℝ ∞ r) (hrp : OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat r)
    {G P : E → E} (hG : ContDiff ℝ ∞ G) (hP : ContDiff ℝ ∞ P)
    {a : E} (hG0 : G 0 = a) (hinv : (fun z => P (G z)) =ᶠ[𝓝 (0 : E)] id)
    (ℓ : E →L[ℝ] ℝ) (hlevel : ∀ z ∈ closedBall 0 2, r (G z)-r a = ℓ z)
    (k : I) (v : I → E) (hv : ∀ i, i ≠ k → ℓ (v i) = 0) :
    ∃ δ > 0, δ < 1 ∧ ∃ T : I → E → E,
      (∀ i, ContDiff ℝ ∞ (T i)) ∧ (∀ i, OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat (T i)) ∧
      (∀ i, i ≠ k → ∀ x, r x = 0 → fderiv ℝ r x (T i x) = 0) ∧
      (∀ i z, z ∈ closedBall 0 δ →
        T i =ᶠ[𝓝 (G z)] OAI.Analysis.PDE.Elliptic.chartTangentField G P (v i)) := by
  classical
  have hex (i : I) : ∃ T : E → E, ContDiff ℝ ∞ T ∧ OAI.Analysis.PDE.Dirichlet.LatticePeriodic e lat T ∧
      (i ≠ k → ∀ x, r x = 0 → fderiv ℝ r x (T x) = 0) ∧
      ∃ O : Set E, IsOpen O ∧ a ∈ O ∧ EqOn T (OAI.Analysis.PDE.Elliptic.chartTangentField G P (v i)) O := by
    by_cases hik : i = k
    · obtain ⟨T,hT,hTp,O,hO,haO,heq⟩ := exists_latticePeriodic_field_extension e lat a
        (OAI.Analysis.PDE.Elliptic.chartTangentField G P (v i)) (contDiff_chartTangentField_infty hG hP (v i))
      exact ⟨T,hT,hTp,fun h => (h hik).elim,O,hO,haO,heq⟩
    · obtain ⟨T,hT,hTp,hTtan,O,hO,haO,heq⟩ :=
        exists_latticePeriodic_linear_level_tangent e lat hr hrp hG hP hG0 hinv
          ℓ hlevel (v i) (hv i hik)
      exact ⟨T,hT,hTp,fun _ => hTtan,O,hO,haO,heq⟩
  choose T hT hTp hTtan O hO haO hTO using hex
  let W := G ⁻¹' (⋂ i, O i)
  have hW : IsOpen W := (isOpen_iInter_of_finite hO).preimage hG.continuous
  have h0W : (0 : E) ∈ W := by
    change G 0 ∈ ⋂ i, O i
    rw [hG0]
    exact mem_iInter.mpr haO
  obtain ⟨ε,hε,hεW⟩ := Metric.isOpen_iff.mp hW 0 h0W
  let δ := min (ε/2) (1/2)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨δ,hδ,hδ1,T,hT,hTp,hTtan,?_⟩
  intro i z hz
  have hzW : z ∈ W := hεW (lt_of_le_of_lt hz hδε)
  have hzi : G z ∈ O i := mem_iInter.mp hzW i
  filter_upwards [(hO i).mem_nhds hzi] with y hy
  exact hTO i hy

end OAI.Analysis.Calculus.SmoothExtension
end
end WrapFile1893

noncomputable section WrapFile1639
open Set Metric Filter
open scoped Topology
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCompactFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCompactFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCompactSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCompactSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCompactThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCompactThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCompactFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fourthCompactFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_fourth_jet_locally_uniform_limit_on_closed_domain
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 4 (u k))
    {α C M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (h₄ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x‖ ≤ M₄)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) y‖ ≤ C*dist x y^α) :
    ∃ (v : {x | r x ≤ 0} → ℝ)
      (G : {x | r x ≤ 0} → E →L[ℝ] ℝ)
      (H : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] ℝ)
      (T : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)
      (Q : {x | r x ≤ 0} → E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ),
      Continuous v ∧ Continuous G ∧ Continuous H ∧ Continuous T ∧ Continuous Q ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => u (φ k) x) v atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (u (φ k)) x) G atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (u (φ k))) x) H atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))) x) T atTop ∧
        TendstoLocallyUniformly (fun k (x : {x | r x ≤ 0}) =>
          fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k))))) x) Q atTop ∧
        (∀ x, ‖Q x‖ ≤ M₄) ∧ (∀ x y, ‖Q x-Q y‖ ≤ C*dist x y^α) := by
  let D := {x | r x ≤ 0}
  let : LocallyCompactSpace D := (isClosed_le hr.continuous continuous_const).locallyCompactSpace
  have hD₁ (k) : ContDiff ℝ 3 (fderiv ℝ (u k)) := (hu k).fderiv_right (by norm_num)
  have hD₂ (k) : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (u k))) := (hD₁ k).fderiv_right (by norm_num)
  have hD₃ (k) : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) :=
    (hD₂ k).fderiv_right (by norm_num)
  have hD₄ (k) : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))))) :=
    (hD₃ k).fderiv_right (by norm_num)
  have he₀ := equicontinuous_regular_sublevel hr hreg u
    (fun k => (hu k).of_le (by norm_num)) hM₁ h₁
  have he₁ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (u k))
    (fun k => (hD₁ k).of_le (by norm_num)) hM₂ h₂
  have he₂ := equicontinuous_regular_sublevel hr hreg (fun k => fderiv ℝ (fderiv ℝ (u k)))
    (fun k => (hD₂ k).of_le (by norm_num)) hM₃ h₃
  have he₃ := equicontinuous_regular_sublevel hr hreg
    (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) hD₃ hM₄ h₄
  have he₄ : Equicontinuous (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x) :=
    equicontinuous_of_uniform_holder
      (u := fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x) hα
      (fun k (x : D) (y : D) => hholder k x x.property y y.property)
  obtain ⟨vG, HT, Q, hvG, hHT, hQ, φ, hφ, hvGlim, hHTlim, hQlim⟩ :=
    exists_three_locally_uniform_limits
      (fun k (x : D) => (u k x, fderiv ℝ (u k) x))
      (fun k (x : D) => (fderiv ℝ (fderiv ℝ (u k)) x, fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x))
      (fun k (x : D) => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x)
      (fun k => ((hu k).continuous.comp continuous_subtype_val).prodMk
        ((hD₁ k).continuous.comp continuous_subtype_val))
      (fun k => ((hD₂ k).continuous.comp continuous_subtype_val).prodMk
        ((hD₃ k).continuous.comp continuous_subtype_val))
      (fun k => (hD₄ k).continuous.comp continuous_subtype_val)
      (fun k x => max_le_max (h₀ k x x.property) (h₁ k x x.property))
      (fun k x => max_le_max (h₂ k x x.property) (h₃ k x x.property))
      (fun k x => h₄ k x x.property)
      (equicontinuous_pair he₀ he₁) (equicontinuous_pair he₂ he₃) he₄
  have hQpoint (x : D) : Tendsto
      (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k))))) x) atTop (𝓝 (Q x)) := by
    have h := (locally_uniform_limit_zeroExtend hQlim).tendsto_at x.property
    simpa only [zeroExtend_apply Q x.property] using h
  refine ⟨fun x => (vG x).1, fun x => (vG x).2,
    fun x => (HT x).1, fun x => (HT x).2, Q,
    hvG.fst, hvG.snd, hHT.fst, hHT.snd, hQ, φ, hφ,
    uniformContinuous_fst.comp_tendstoLocallyUniformly hvGlim,
    uniformContinuous_snd.comp_tendstoLocallyUniformly hvGlim,
    uniformContinuous_fst.comp_tendstoLocallyUniformly hHTlim,
    uniformContinuous_snd.comp_tendstoLocallyUniformly hHTlim, hQlim, ?_, ?_⟩
  · intro x
    exact le_of_tendsto ((hQpoint x).norm)
      (Eventually.of_forall (fun k => h₄ (φ k) x x.property))
  · intro x y
    exact le_of_tendsto (((hQpoint x).sub (hQpoint y)).norm)
      (Eventually.of_forall (fun k => hholder (φ k) x x.property y y.property))

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1639

noncomputable section WrapFile1641
open Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthFirstGroup : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthFirstSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthFourthGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance closedFourthFourthSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_closed_fourth_derivative_of_uniform_bound
    {r : E → ℝ} (hr : ContDiff ℝ 3 r)
    (hreg : ∀ x, r x = 0 → fderiv ℝ r x ≠ 0)
    (u : ℕ → E → ℝ) (hu : ∀ k, ContDiff ℝ 4 (u k))
    (v : E → ℝ)
    (hv : ∀ x, r x < 0 → Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    {α C M₀ M₁ M₂ M₃ M₄ : ℝ} (hα : 0 < α)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hM₄ : 0 ≤ M₄)
    (h₀ : ∀ k x, r x ≤ 0 → ‖u k x‖ ≤ M₀)
    (h₁ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (u k) x‖ ≤ M₁)
    (h₂ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (u k)) x‖ ≤ M₂)
    (h₃ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (u k))) x‖ ≤ M₃)
    (h₄ : ∀ k x, r x ≤ 0 → ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x‖ ≤ M₄)
    (hholder : ∀ k x, r x ≤ 0 → ∀ y, r y ≤ 0 →
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) x -
        fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u k)))) y‖ ≤ C*dist x y^α) :
    ContDiffOn ℝ 4 v {x | r x < 0} ∧
      ∃ Q : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) α,
        ‖Q‖ ≤ max M₄ C ∧ ∀ x (hx : r x < 0),
          OAI.Analysis.Normed.Function.Holder.HolderMap.value Q ⟨x, hx.le⟩ = fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ v))) x := by
  obtain ⟨_, G, H, T, Q, _, _, _, _, hQ, φ, hφ, _, hGlim, hHlim, hTlim, hQlim, hQn, hQh⟩ :=
    exists_fourth_jet_locally_uniform_limit_on_closed_domain hr hreg u hu hα
      hM₁ hM₂ hM₃ hM₄ h₀ h₁ h₂ h₃ h₄ hholder
  have hΩ : IsOpen {x | r x < 0} := isOpen_lt hr.continuous continuous_const
  have hΩD : {x | r x < 0} ⊆ {x | r x ≤ 0} := by
    intro x hx
    change r x < 0 at hx
    change r x ≤ 0
    exact hx.le
  have hGΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (u (φ k)))
      (zeroExtend G) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hGlim).mono hΩD
  have hHΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (u (φ k))))
      (zeroExtend H) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hHlim).mono hΩD
  have hTΩ : TendstoLocallyUniformlyOn (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k)))))
      (zeroExtend T) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hTlim).mono hΩD
  have hQΩ : TendstoLocallyUniformlyOn
      (fun k => fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (u (φ k))))))
      (zeroExtend Q) atTop {x | r x < 0} :=
    (locally_uniform_limit_zeroExtend hQlim).mono hΩD
  have hvφ : ∀ x ∈ {x | r x < 0}, Tendsto (fun k => u (φ k) x) atTop (𝓝 (v x)) :=
    fun x hx => (hv x hx).comp hφ.tendsto_atTop
  have hd := fourth_fderiv_of_locally_uniform_limit hΩ (fun k => hu (φ k)) hvφ hGΩ hHΩ hTΩ hQΩ
  refine ⟨contDiffOn_four_of_locally_uniform_derivatives hΩ (fun k => hu (φ k))
    hvφ hGΩ hHΩ hTΩ hQΩ, ?_⟩
  let M := max M₄ C
  have hM : 0 ≤ M := hM₄.trans (le_max_left _ _)
  let Q₀ : {x | r x ≤ 0} →ᵇ (E →L[ℝ] E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) :=
    BoundedContinuousFunction.ofNormedAddCommGroup Q hQ M₄ hQn
  have hh : ∀ x y, ‖Q₀ x-Q₀ y‖ ≤ M*dist x y^α := by
    intro x y
    exact (hQh x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg dist_nonneg _))
  let W := OAI.Analysis.Normed.Function.Holder.HolderMap.ofBounded hα.le Q₀ hh
  have hWn : ‖W‖ ≤ M := by
    apply (OAI.Analysis.Normed.Function.Holder.HolderMap.norm_ofBounded_le hα.le Q₀ hM hh).trans
    apply max_le _ le_rfl
    exact (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hQ hM₄ hQn).trans
      (le_max_left _ _)
  refine ⟨W, hWn, ?_⟩
  intro x hx
  change Q ⟨x, hx.le⟩ = _
  exact (zeroExtend_apply Q hx.le).symm.trans (hd x hx).symm

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1641

noncomputable section WrapFile1848
noncomputable section
open Set Module
namespace OAI.Analysis.PDE.Dirichlet

open OAI.Analysis.Normed.Function.Holder

variable {E F P V ι : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldDataFirstGroup : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldDataFirstSpace : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldDataSecondGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldDataSecondSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldDataThirdGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
local instance fieldDataThirdSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) := inferInstance

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem exists_periodic_field_four_jets
    (e : E ≃L[ℝ] P × V) (b : Basis ι ℝ P) {K : Set V} (hK : IsCompact K)
    {r : E → ℝ} (hr : Continuous r) (hrp : LatticePeriodic e b r)
    (hbounded : ∀ x, r x ≤ 0 → (e x).2 ∈ K)
    (f : E → F) (hf : ContDiff ℝ 4 f) (hfp : LatticePeriodic e b f)
    {α : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ R > 0,
      ∃ (V0 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} F α)
        (V1 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] F) α)
        (V2 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] F) α)
        (V3 : OAI.Analysis.Normed.Function.Holder.HolderMap {x | r x ≤ 0} (E →L[ℝ] E →L[ℝ] E →L[ℝ] F) α),
        ‖V0‖ ≤ R ∧ ‖V1‖ ≤ R ∧ ‖V2‖ ≤ R ∧ ‖V3‖ ≤ R ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V0 x = f x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V1 x = fderiv ℝ f x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V2 x = fderiv ℝ (fderiv ℝ f) x) ∧
        (∀ x, OAI.Analysis.Normed.Function.Holder.HolderMap.value V3 x = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) := by
  have h1 : ContDiff ℝ 3 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ f)) := h1.fderiv_right (by norm_num)
  have h3 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ f))) := h2.fderiv_right (by norm_num)
  obtain ⟨V0,hV0⟩ := exists_periodic_holder_field e b hK hr hrp hbounded f
    (hf.of_le (by norm_num)) hfp hα hα1
  obtain ⟨V1,hV1⟩ := exists_periodic_holder_field e b hK hr hrp hbounded _
    (h1.of_le (by norm_num)) hfp.fderiv hα hα1
  obtain ⟨V2,hV2⟩ := exists_periodic_holder_field e b hK hr hrp hbounded _
    (h2.of_le (by norm_num)) hfp.fderiv.fderiv hα hα1
  obtain ⟨V3,hV3⟩ := exists_periodic_holder_field e b hK hr hrp hbounded _ h3
    hfp.fderiv.fderiv.fderiv hα hα1
  refine ⟨1+‖V0‖+‖V1‖+‖V2‖+‖V3‖,by positivity,V0,V1,V2,V3,?_,?_,?_,?_,hV0,hV1,hV2,hV3⟩
  all_goals linarith [norm_nonneg V0,norm_nonneg V1,norm_nonneg V2,norm_nonneg V3]

end OAI.Analysis.PDE.Dirichlet
end
end WrapFile1848

noncomputable section WrapFile0200
open OAI.Analysis.Fourier.Wave

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.BochnerRiesz

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_eq_frequencyHalfWave {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R)
    (f : Space n → ℂ) : OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave (fun ξ : Space n ↦ (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) R⁻¹ 0 f := by
  funext x
  unfold OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave
  congr 1
  funext ξ
  simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
    div_one, Complex.real_smul]
  rw [div_eq_mul_inv, mul_comm ‖ξ‖ R⁻¹]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_unit_schwartzDilate {n : ℕ} (δ : ℝ) {R : ℝ} (hR : 0 < R)
    (f : SchwartzMap (Space n) ℂ) :
    OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 (schwartzDilate R⁻¹ (inv_ne_zero hR.ne') f) =
      fun x ↦ OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f (R⁻¹ • x) := by
  rw [bochnerRiesz_eq_frequencyHalfWave δ (show (0 : ℝ) < 1 by norm_num),
    bochnerRiesz_eq_frequencyHalfWave δ hR]
  funext x
  change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave _ (1 : ℝ)⁻¹ 0 (fun y ↦ f (R⁻¹ • y)) x = _
  rw [frequencyHalfWave_zero_dilate _ _ _ (inv_pos.mpr hR)]
  simp only [inv_one, one_mul]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_uniform_radius_of_unit {n : ℕ} {δ : ℝ} {p : ℝ≥0∞} {C : ℝ}
    (hunit : ∀ f : SchwartzMap (Space n) ℂ,
      eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ 1 f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume)
    {R : ℝ} (hR : 0 < R) (f : SchwartzMap (Space n) ℂ) :
    eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have H := hunit (schwartzDilate R⁻¹ (inv_ne_zero hR.ne') f)
  rw [bochnerRiesz_unit_schwartzDilate δ hR f,
    eLpNorm_dilate_enormed _ _ (inv_pos.mpr hR),
    eLpNorm_schwartzDilate f p (inv_pos.mpr hR)] at H
  let D : ℝ≥0∞ := ENNReal.ofReal (((R⁻¹) ^ n)⁻¹) ^ (1 / p.toReal)
  have hD0 : D ≠ 0 := by dsimp [D]; positivity
  have hDt : D ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg
    · positivity
    · exact ENNReal.ofReal_ne_top
  change D * _ ≤ ENNReal.ofReal C * (D * _) at H
  have H' := mul_le_mul' (le_refl D⁻¹) H
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hD0 hDt, one_mul,
    show D⁻¹ * ENNReal.ofReal C * D = ENNReal.ofReal C from by
      rw [mul_right_comm, ENNReal.inv_mul_cancel hD0 hDt, one_mul]] using H'

end OAI.Analysis.Fourier.BochnerRiesz
end
end WrapFile0200

noncomputable section WrapFile0201
open OAI.Analysis.Fourier.Wave

open MeasureTheory Metric Set Filter
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Radial

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem hasCompactSupport_complex_bochnerRieszSymbol_unit {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (fun ξ : Space n => (OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ : ℂ)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Space n) 1)
  intro x hx
  have h : 1 < ‖x‖ := by simpa only [mem_closedBall, dist_zero_right, not_le] using hx
  simp only [bochnerRieszSymbol_unit_zero hδ h.le, Complex.ofReal_zero]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_complexConvolution_top_le {n : ℕ} {k f : Space n → ℂ}
    (hk : AEStronglyMeasurable k volume) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (OAI.Analysis.Fourier.WavePackets.complexConvolution k f volume) ∞ volume ≤
      eLpNorm k 1 volume * eLpNorm f ∞ volume := by
  have hm := OAI.Analysis.Fourier.WavePackets.aestronglyMeasurable_complexConvolution hk hf
  rw [eLpNorm_exponent_top hm]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  apply Eventually.of_forall
  intro x
  have hbound : ∀ᵐ y ∂(volume : Measure (Space n)),
      ‖f (x - y)‖ₑ ≤ eLpNorm f ∞ volume := by
    have H := ((volume : Measure (Space n)).measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (enorm_ae_le_eLpNormEssSup f volume)
    simpa only [eLpNorm_exponent_top hf] using H
  rw [eLpNorm_one_eq_lintegral_enorm hk]
  calc
    _ ≤ ∫⁻ y, ‖k y * f (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ y, ‖k y‖ₑ * eLpNorm f ∞ volume := by
      apply lintegral_mono_ae
      filter_upwards [hbound] with y hy
      rw [enorm_mul]
      exact mul_le_mul' le_rfl hy
    _ = _ := lintegral_mul_const'' _ hk.enorm

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_frequencyHalfWave_zero_top_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) ∞ volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f ∞ volume := by
  have hi : Integrable φ := hφ.integrable_of_hasCompactSupport hc
  have hscaled : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have he : OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => φ (h • ξ))) f volume := by
    funext x
    exact OAI.Analysis.Fourier.BochnerRiesz.frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [he, ← OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_angularInverse_dilate_one hi hh]
  exact eLpNorm_complexConvolution_top_le
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hscaled).aestronglyMeasurable hf.aestronglyMeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem aestronglyMeasurable_frequencyHalfWave_zero {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) :
    AEStronglyMeasurable (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) volume := by
  have hi : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hc.comp_smul hh.ne')
  have he : OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f = OAI.Analysis.Fourier.WavePackets.complexConvolution
      (OAI.Analysis.Fourier.LocalSmoothing.angularInverse (fun ξ => φ (h • ξ))) f volume := by
    funext x
    exact OAI.Analysis.Fourier.BochnerRiesz.frequencyHalfWave_zero_eq_convolution hφ hc hh hf x
  rw [he]
  exact OAI.Analysis.Fourier.WavePackets.aestronglyMeasurable_complexConvolution
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_angularInverse hi).aestronglyMeasurable hf.aestronglyMeasurable

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_frequencyHalfWave_zero_all_le {n : ℕ} {φ : Space n → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    {f : Space n → ℂ} (hf : Integrable f) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h 0 f) p volume ≤
      eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume * eLpNorm f p volume := by
  by_cases ht : p = ∞
  · subst p
    exact eLpNorm_frequencyHalfWave_zero_top_le hφ hc hh hf
  · exact OAI.Analysis.Fourier.BochnerRiesz.eLpNorm_frequencyHalfWave_zero_le hφ hc hh hf hp ht

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem bochnerRiesz_high_order_all_exponents {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : ((n : ℝ) - 1) / 2 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ≥0∞, 1 ≤ p → ∀ R : ℝ, 0 < R →
      ∀ f : SchwartzMap (Space n) ℂ,
        MemLp (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ∧
        eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤
          ENNReal.ofReal C * eLpNorm f p volume := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < δ := by linarith
  let φ : Space n → ℂ := fun ξ => OAI.Analysis.Fourier.BochnerRiesz.bochnerRieszSymbol δ 1 ξ
  have hφ : Continuous φ := Complex.continuous_ofReal.comp
    (OAI.Analysis.Fourier.BochnerRiesz.continuous_bochnerRieszSymbol hd.le 1)
  have hc : HasCompactSupport φ := hasCompactSupport_complex_bochnerRieszSymbol_unit hd
  let A := eLpNorm (OAI.Analysis.Fourier.LocalSmoothing.angularInverse φ) 1 volume
  have hA : A ≠ ∞ := (memLp_one_iff_integrable.mpr (integrable_bochnerRieszKernel hn hδ)).eLpNorm_ne_top
  have hb : A ≤ ENNReal.ofReal (A.toReal + 1) := by
    calc
      A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
      _ ≤ ENNReal.ofReal (A.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨A.toReal + 1, by positivity, fun p hp R hR f => ?_⟩
  have he := OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz_eq_frequencyHalfWave δ hR f
  have H : eLpNorm (OAI.Analysis.Fourier.BochnerRiesz.bochnerRiesz δ R f) p volume ≤ A * eLpNorm f p volume := by
    rw [he]
    exact eLpNorm_frequencyHalfWave_zero_all_le hφ hc (inv_pos.mpr hR) f.integrable hp
  have H' := H.trans (mul_le_mul' hb le_rfl)
  exact ⟨H'.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top), H'⟩

end OAI.Analysis.Fourier.Radial
end
end WrapFile0201

noncomputable section WrapFile0180
open OAI.Analysis.Fourier.Wave

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_fun_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun z : X × Y ↦ f z.1) (ENNReal.ofReal p) (μ.prod ν) =
      eLpNorm f (ENNReal.ofReal p) μ * ν univ ^ (1 / p) := by
  have hm : AEStronglyMeasurable (fun z : X × Y ↦ f z.1) (μ.prod ν) :=
    (hf.comp measurable_fst).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top
    hm,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const]
  rw [lintegral_mul_const'' _ (by fun_prop), ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_radial_annulus_le {n : ℕ} (hn : 1 ≤ n)
    {f : Space n → ℂ} (hf : Measurable f) {p : ℝ} (hp : 0 < p)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    eLpNorm (fun z : Space n × ℝ ↦ f (z.2 • z.1)) (ENNReal.ofReal p)
      ((OAI.Analysis.Fourier.Restriction.sphereMeasure n).prod (volume.restrict (Icc a b))) ≤
    ((ENNReal.ofReal (a ^ (n - 1)))⁻¹) ^ (1 / p) * eLpNorm f (ENNReal.ofReal p) volume := by
  have hm : Measurable (fun z : Space n × ℝ ↦ f (z.2 • z.1)) := by fun_prop
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hm.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by positivity) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le,
    lintegral_prod _ (by fun_prop)]
  have H := lintegral_radial_annulus_le hn (hf.enorm.pow_const p) ha b
  have H' := ENNReal.rpow_le_rpow H (one_div_nonneg.mpr hp.le)
  simpa only [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le)] using H'

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0180

noncomputable section WrapFile0182
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace OAI.Analysis.Fourier.Restriction

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem eLpNorm_le_norm_pair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {F G H : X → ℂ} (hF : AEStronglyMeasurable F μ)
    (hG : AEStronglyMeasurable G μ) (hH : AEStronglyMeasurable H μ)
    {p W E : ℝ} (hp : 1 ≤ p) (hW : 0 ≤ W) (hE : 0 ≤ E)
    (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ W * (‖G x‖ + ‖H x‖) + E) :
    eLpNorm F (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal W * (eLpNorm G (ENNReal.ofReal p) μ + eLpNorm H (ENNReal.ofReal p) μ) +
      ENNReal.ofReal E * μ univ ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let N : X → ℝ := fun x ↦ ‖G x‖ + ‖H x‖
  have hN : AEStronglyMeasurable N μ := hG.norm.add hH.norm
  have hnorm : eLpNorm N (ENNReal.ofReal p) μ ≤
      eLpNorm G (ENNReal.ofReal p) μ + eLpNorm H (ENNReal.ofReal p) μ := by
    calc
      _ ≤ eLpNorm (fun x ↦ ‖G x‖) (ENNReal.ofReal p) μ +
          eLpNorm (fun x ↦ ‖H x‖) (ENNReal.ofReal p) μ := eLpNorm_add_le hp1
      _ = _ := by rw [eLpNorm_norm G hG, eLpNorm_norm H hH]
  have hconst : eLpNorm (fun _ : X ↦ E) (ENNReal.ofReal p) μ =
      ENNReal.ofReal E * μ univ ^ (1 / p) := by
    rw [eLpNorm_const' _ (by positivity) ENNReal.ofReal_ne_top,
      Real.enorm_eq_ofReal hE, ENNReal.toReal_ofReal hp0.le]
  calc
    _ ≤ eLpNorm (fun x ↦ W * N x + E) (ENNReal.ofReal p) μ :=
      eLpNorm_mono_ae_real hF hbound
    _ ≤ eLpNorm (W • N) (ENNReal.ofReal p) μ + eLpNorm (fun _ : X ↦ E) (ENNReal.ofReal p) μ :=
      eLpNorm_add_le hp1
    _ = ENNReal.ofReal W * eLpNorm N (ENNReal.ofReal p) μ +
        ENNReal.ofReal E * μ univ ^ (1 / p) := by
      rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hW, hconst]
    _ ≤ _ := by gcongr

end OAI.Analysis.Fourier.Restriction
end
end WrapFile0182
