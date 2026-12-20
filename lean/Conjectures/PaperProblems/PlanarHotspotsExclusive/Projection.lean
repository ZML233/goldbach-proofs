import Conjectures.PaperProblems.PlanarHotspotsExclusive.Area
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Cutoff
import Conjectures.PaperProblems.PlanarHotspotsExclusive.Hodge

/- SPDX-License-Identifier: Apache-2.0
Projecting onto the closure of the adjoint range.
-/
noncomputable section
open MeasureTheory Complex Set Filter Metric
open scoped ContDiff Topology ComplexConjugate InnerProductSpace
namespace PlanarHotspotsExclusiveProof

lemma projection_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (S : Submodule ℂ E) (X : E) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ Y ∈ S, ‖inner ℂ Y X‖ ^ 2 ≤ b * ‖Y‖ ^ 2) :
    ∃ Z : E, (∀ Y ∈ S, inner ℂ Y Z = 0) ∧ ‖X-Z‖ ^ 2 ≤ b := by
  let K := S.topologicalClosure
  let : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  let P := K.starProjection X
  have hp : P ∈ K := by
    rw [show P = (K.orthogonalProjectionOnto X : E) from K.starProjection_apply X]
    exact (K.orthogonalProjectionOnto X).property
  have ho := (K.mem_orthogonal (X-P)).mp (K.sub_starProjection_mem_orthogonal X)
  refine ⟨X-P,fun Y hy => ho Y (S.le_topologicalClosure hy),?_⟩
  rw [sub_sub_cancel]
  have hcl : P ∈ closure (S : Set E) := by rw [← S.topologicalClosure_coe]; exact hp
  have hbound : ‖inner ℂ P X‖ ^ 2 ≤ b * ‖P‖ ^ 2 :=
    closure_minimal (t:={Y : E | ‖inner ℂ Y X‖ ^ 2 ≤ b * ‖Y‖ ^ 2})
      (fun _ hy => h _ hy) (isClosed_le (by fun_prop) (by fun_prop)) hcl
  have he := ho P hp
  rw [inner_sub_right,sub_eq_zero,inner_self_eq_norm_sq_to_K] at he
  rw [he,norm_pow,RCLike.norm_ofReal,abs_norm] at hbound
  rcases (sq_nonneg ‖P‖).eq_or_lt with hz | hz
  · exact hz.symm.le.trans hb
  rw [pow_two (‖P‖ ^ 2)] at hbound
  exact le_of_mul_le_mul_right hbound hz

namespace Chart

variable {D : Domain} (c : Chart D) {φ ψ : ℂ → ℂ} {x : ℂ}

lemma B_add (hφ : Test D.U φ) (hψ : Test D.U ψ) :
    l2 D.m (c.B (fun y => φ y + ψ y)) = l2 D.m (c.B φ) + l2 D.m (c.B ψ) := by
  have he : c.B (fun y => φ y + ψ y) = fun y => c.B φ y + c.B ψ y := by
    funext y
    unfold B
    rw [db_add (hφ.sm.differentiable (by simp) y) (hψ.sm.differentiable (by simp) y)]
    ring
  rw [he,l2_add (c.B_test hφ).lp (c.B_test hψ).lp]

lemma B_smul (hφ : Test D.U φ) (a : ℂ) :
    l2 D.m (c.B (fun y => a * φ y)) = a • l2 D.m (c.B φ) := by
  have he : c.B (fun y => a * φ y) = fun y => a • c.B φ y := by
    funext y
    unfold B
    rw [db_const_mul a (hφ.sm.differentiable (by simp) y),smul_eq_mul]
    ring
  rw [he,l2_smul (c.B_test hφ).lp]

def rangeB : Submodule ℂ D.Fields := by
  refine { carrier := {Y | ∃ φ, Test D.U φ ∧ Y = l2 D.m (c.B φ)},
           zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · rintro _ _ ⟨φ,hφ,rfl⟩ ⟨ψ,hψ,rfl⟩
    exact ⟨_,hφ.add hψ,(c.B_add hφ hψ).symm⟩
  · have h := (Test.zero D.U).ofReal
    exact ⟨_,h.mul_const_left 0,by rw [c.B_smul h,zero_smul]⟩
  · rintro a _ ⟨φ,hφ,rfl⟩
    exact ⟨_,hφ.mul_const_left a,(c.B_smul hφ a).symm⟩

lemma adjoint (hφ : Test D.U φ) (hx : x ∈ D.U) :
    dz (fun y => c.e y * c.e y * conj (φ y)) x = c.e x * conj (c.B φ x) := by
  have hd := hφ.sm.differentiable (by simp) x
  have he := c.at_e hx
  have h₂ : DifferentiableAt ℝ (fun y => c.e y * c.e y) x := he.mul he
  rw [dz_mul h₂ (diff_conj hd),dz_mul he he,c.dz_e hx,dz_conj hd]
  simp only [B,map_sub,map_mul,c.e_conj,map_ofNat,starRingEnd_self_apply]
  ring

lemma adjoint_test (hψ : Test D.U ψ) :
    ∃ φ, Test D.U φ ∧ ∀ x ∈ D.U, c.e x * conj (c.B φ x) = dz ψ x := by
  let φ := fun y => (c.e y * c.e y)⁻¹ * conj (ψ y)
  have hf : Test D.U φ := hψ.conjTest.mul D.op ((c.e_sm.mul c.e_sm).inv
    (fun _ hy => mul_ne_zero (c.e_ne hy) (c.e_ne hy)))
  refine ⟨φ,hf,?_⟩
  intro x hx
  rw [← c.adjoint hf hx]
  apply dz_eq
  filter_upwards [D.nhds hx] with y hy
  simp only [φ,map_mul,map_inv₀,c.e_conj,starRingEnd_self_apply]
  rw [← mul_assoc,mul_inv_cancel₀ (mul_ne_zero (c.e_ne hy) (c.e_ne hy)),one_mul]

lemma perp_B {Z : D.Fields} (hz : ∀ Y ∈ c.rangeB, inner ℂ Y Z = 0) :
    WeakAnti D.U (fun x => Z x / c.e x) := by
  intro ψ hψ
  obtain ⟨φ,hφ,he⟩ := c.adjoint_test hψ
  have hh := hz _ (show l2 D.m (c.B φ) ∈ c.rangeB from ⟨φ,hφ,rfl⟩)
  nth_rw 1 [← l2_rep Z] at hh
  rw [l2_complex (Lp.memLp Z) (c.B_test hφ).lp] at hh
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [D.ae] with x hx
  rw [← he x hx,← mul_assoc,div_mul_cancel₀ _ (c.e_ne hx)]

lemma div_local {Z : ℂ → ℂ} (hz : MemLp Z 2 D.m) :
    LocallyIntegrableOn (fun x => Z x / c.e x) D.U := by
  let := D.fin
  intro x hx
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (D.nhds hx)
  have hi : IntegrableOn Z (closedBall x r) :=
    (show IntegrableOn Z D.U volume from hz.integrable (by norm_num)).mono_set hs
  have hc := (c.e_sm.continuousOn.mono hs).inv₀ (fun _ hy => c.e_ne (hs hy))
  refine ⟨closedBall x r,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),?_⟩
  simp only [div_eq_mul_inv]
  exact hi.mul_continuousOn hc (isCompact_closedBall _ _)

lemma perp_analytic {Z : D.Fields} (hz : ∀ Y ∈ c.rangeB, inner ℂ Y Z = 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D.U ∧
      (fun x => c.e x * conj (f x)) =ᵐ[D.m] Z := by
  obtain ⟨f,hf,he⟩ := (c.perp_B hz).analytic D.op (c.div_local (Lp.memLp Z))
  refine ⟨f,hf,?_⟩
  filter_upwards [D.ae,he] with x hx heq
  rw [heq,mul_div_cancel₀ _ (c.e_ne hx)]

end Chart
end PlanarHotspotsExclusiveProof
end

/- SPDX-License-Identifier: Apache-2.0
Adjoint estimate with the conformal weight. The differential inequality uses
the two-multiplier method of Deng, Jiang and Yang, arXiv 2612.20931, section 3.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Chart
variable {D : Domain} (c : Chart D) {A T φ : ℂ → ℂ} {x : ℂ}

def W (X : ℂ → ℂ) (x : ℂ) := c.e x * X x

lemma W_lp {X : ℂ → ℂ} (hX : MemLp X 2 D.m) : MemLp (c.W X) 2 D.m :=
  c.e_top.fun_mul hX

lemma W_near {X : ℂ → ℂ} (hX : BoundedNear D.p X) : BoundedNear D.p (c.W X) :=
  (D.near c.e_sm.continuousOn).mul hX

lemma W_sm {X : ℂ → ℂ} (hX : ContDiffOn ℝ ∞ X D.V) : ContDiffOn ℝ ∞ (c.W X) D.V :=
  (c.e_sm.mono D.vu).mul hX

lemma W_pair_point (ha : ContDiffOn ℝ ∞ A D.V)
    (he : ∀ z ∈ D.V, dz A z = (-(D.mu:ℂ) / 4) * T z)
    (hp : Test D.U φ) (hx : x ∈ D.V) :
    dz (fun y => c.e y * c.e y * conj (φ y) * A y) x =
      c.W A x * conj (c.B φ x) - ((D.mu:ℂ) / 4) * (c.W T x * conj (c.W φ x)) := by
  have hs := c.e_sm.mul c.e_sm
  have hs' := hs.mul (sm_conj (hp.sm.contDiffOn (s:=D.U)))
  rw [dz_mul (diff_at D.op hs' hx.1) (diff_at D.vo ha hx),c.adjoint hp hx.1,he _ hx]
  simp only [W,map_mul,c.e_conj]
  ring

lemma W_pair (ha : ContDiffOn ℝ ∞ A D.V) (ha' : MemLp (c.W A) 2 D.m)
    (hn : BoundedNear D.p A) (ht : MemLp (c.W T) 2 D.m)
    (he : ∀ z ∈ D.V, dz A z = (-(D.mu:ℂ) / 4) * T z)
    (hp : Test D.U φ) :
    inner ℂ (l2 D.m (c.B φ)) (l2 D.m (c.W A)) =
      ((D.mu:ℂ) / 4) * inner ℂ (l2 D.m (c.W φ)) (l2 D.m (c.W T)) := by
  let Z := fun y => c.e y * c.e y * conj (φ y) * A y
  let X := fun y => c.W A y * conj (φ y)
  have hz : ContDiffOn ℝ ∞ Z D.V :=
    ((((c.e_sm.mul c.e_sm).mono D.vu).mul hp.conjTest.sm.contDiffOn).mul ha)
  have hx : MemLp X 2 D.m := ha'.fun_mul
    (D.lp hp.conjTest.sm.continuous.continuousOn (q:=⊤))
  have hxn : BoundedNear D.p X := (c.W_near hn).mul (near_of_cont hp.conjTest.sm.continuous.continuousAt)
  have hi : Integrable (fun x => c.W A x * conj (c.B φ x)) D.m :=
    ha'.integrable_mul (lp_conj (c.B_test hp).lp)
  have hj : Integrable (fun x => c.W T x * conj (c.W φ x)) D.m :=
    ht.integrable_mul (lp_conj (c.W_lp hp.lp))
  have hed : dz Z =ᵐ[D.m] fun x =>
      c.W A x * conj (c.B φ x) - ((D.mu:ℂ) / 4) * (c.W T x * conj (c.W φ x)) :=
    D.vae.mono fun _ h => c.W_pair_point ha he hp h
  have hd : Integrable (dz Z) D.m := (hi.sub (hj.const_mul _)).congr hed.symm
  have h := c.stokes hz hd hx hxn (by intro y _; unfold Z X W; ring)
  rw [integral_congr_ae hed,integral_sub hi (hj.const_mul _),integral_const_mul,
    sub_eq_zero] at h
  rw [l2_complex ha' (c.B_test hp).lp,l2_complex ht (c.W_lp hp.lp)]
  exact h

lemma W_test_bound {σ : ℝ} (hs : 0 < σ)
    (hσ : ∀ x ∈ D.U, D.mu * c.d x ^ 2 ≤ 4 * σ * ‖deriv c.w x‖ ^ 2)
    (hp : Test D.U φ) :
    D.mu * sq D.m (c.W φ) ≤ 2 * σ * sq D.m (c.B φ) := by
  have hi := c.W_lp hp.lp
  have hj := c.J_lp hp.lp
  calc
    _ ≤ 4 * σ * sq D.m (c.J φ) := by
      unfold sq
      rw [← integral_const_mul,← integral_const_mul]
      apply integral_mono_ae ((int_sq hi).const_mul _) ((int_sq hj).const_mul _)
      filter_upwards [D.ae] with x hx
      simp only [W,J,norm_mul,c.e_norm hx,mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hσ x hx) (sq_nonneg _)
    _ = 2 * σ * (2 * sq D.m (c.J φ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (c.B_bound hp) (by positivity)

lemma W_dual_bound {σ : ℝ} (hs : 0 < σ)
    (hσ : ∀ x ∈ D.U, D.mu * c.d x ^ 2 ≤ 4 * σ * ‖deriv c.w x‖ ^ 2)
    (ha : ContDiffOn ℝ ∞ A D.V) (ha' : MemLp (c.W A) 2 D.m)
    (hn : BoundedNear D.p A) (ht : MemLp (c.W T) 2 D.m)
    (he : ∀ z ∈ D.V, dz A z = (-(D.mu:ℂ) / 4) * T z)
    (Y : D.Fields) (hy : Y ∈ c.rangeB) :
    ‖inner ℂ Y (l2 D.m (c.W A))‖^2 ≤ (σ * D.mu / 8 * sq D.m (c.W T)) * ‖Y‖^2 := by
  obtain ⟨φ,hp,rfl⟩ := hy
  have hc := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜:=ℂ) (l2 D.m (c.W φ)) (l2 D.m (c.W T))) 2
  rw [mul_pow,l2_norm (c.W_lp hp.lp),l2_norm ht] at hc
  rw [c.W_pair ha ha' hn ht he hp,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,
    Real.norm_of_nonneg D.mu_pos.le,mul_pow,l2_norm (c.B_test hp).lp]
  refine (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans ?_
  have h := mul_le_mul_of_nonneg_right (c.W_test_bound hs hσ hp)
    (mul_nonneg D.mu_pos.le (sq_nonneg' D.m (c.W T)))
  nlinarith only [h]

end PlanarHotspotsExclusiveProof.Chart
end

/- SPDX-License-Identifier: Apache-2.0
Approximation of the antiholomorphic projection by contraction.
-/
noncomputable section
open MeasureTheory Complex Set Filter
open scoped ContDiff Topology ComplexConjugate
namespace PlanarHotspotsExclusiveProof.Chart

variable {D : Domain} (c : Chart D) {A T : ℂ → ℂ}

lemma project (ha : ContDiffOn ℝ ∞ A D.V) (ha' : MemLp (c.W A) 2 D.m)
    (hn : BoundedNear D.p A) (ht : MemLp (c.W T) 2 D.m) (hp : 0 < sq D.m (c.W T))
    (he : ∀ z ∈ D.V, dz A z = (-(D.mu:ℂ) / 4) * T z) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D.U ∧
      MemLp (c.W (fun x => conj (f x))) 2 D.m ∧
      ‖l2 D.m (c.W A) - l2 D.m (c.W (fun x => conj (f x)))‖^2 <
        D.mu / 8 * sq D.m (c.W T) := by
  obtain ⟨σ,hs,hs',hσ⟩ := c.conformal_bound D.mu_pos D.mu_area
  have hμ := D.mu_pos
  obtain ⟨Z,hz,hb⟩ := projection_bound c.rangeB (l2 D.m (c.W A))
    (b:=σ * D.mu / 8 * sq D.m (c.W T)) (by positivity)
    (c.W_dual_bound hs hσ ha ha' hn ht he)
  obtain ⟨f,hf,hef⟩ := c.perp_analytic hz
  have hm : MemLp (c.W (fun x => conj (f x))) 2 D.m := (Lp.memLp Z).ae_eq hef.symm
  have hZ : l2 D.m (c.W (fun x => conj (f x))) = Z := Lp.ext ((l2_coe hm).trans hef)
  refine ⟨f,hf,hm,?_⟩
  rw [hZ]
  apply hb.trans_lt
  gcongr
  exact mul_lt_of_lt_one_left hμ hs'

lemma strict_approx {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f D.U)
    (hm : MemLp (c.W (fun x => conj (f x))) 2 D.m)
    (ha : MemLp (c.W A) 2 D.m) {b : ℝ}
    (hb : ‖l2 D.m (c.W A) - l2 D.m (c.W (fun x => conj (f x)))‖^2 < b) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D.U ∧ ContinuousOn g (closure D.U) ∧
      sq D.m (c.W (fun x => A x - conj (g x))) < b := by
  have hc : ContinuousOn (fun x => conj (f x)) D.U :=
    conjCLE.continuous.comp_continuousOn hf.continuousOn
  have hl : Tendsto (fun t => l2 D.m (c.W (fun x => conj (f (D.shrink t x)))))
      (𝓝[<] (1:ℝ)) (𝓝 (l2 D.m (c.W (fun x => conj (f x))))) := by
    unfold W e at hm ⊢
    exact c.shrink_weight (f := fun y => conj (f y)) hc hm
  have hh := (((tendsto_const_nhds (x:=l2 D.m (c.W A))).sub hl).norm.pow 2).eventually_lt_const hb
  obtain ⟨t,ht,ht'⟩ := (eventually_shrink.and hh).exists
  have hs := D.cont_shrink ht hf.continuousOn
  have hd : DifferentiableOn ℂ (f ∘ D.shrink t) D.U :=
    hf.comp (D.shrink_diff _).differentiableOn fun _ hx =>
      D.shrink_mem (Ioo_subset_Icc_self ht) hx
  have hi : MemLp (c.W (fun x => conj (f (D.shrink t x)))) 2 D.m :=
    c.W_lp (D.lp (D.cont_shrink ht hc))
  refine ⟨_,hd,hs,?_⟩
  have he : c.W (fun x => A x - conj ((f ∘ D.shrink t) x)) =
      fun x => c.W A x - c.W (fun z => conj (f (D.shrink t z))) x := by
    funext x
    simp only [W,Function.comp_apply,mul_sub]
  rw [he,← l2_norm (f:=fun x => c.W A x - c.W (fun z => conj (f (D.shrink t z))) x)
    (ha.sub hi),l2_sub ha hi]
  exact ht'

theorem approximate (ha : ContDiffOn ℝ ∞ A D.V) (ha' : MemLp (c.W A) 2 D.m)
    (hn : BoundedNear D.p A) (ht : MemLp (c.W T) 2 D.m) (hp : 0 < sq D.m (c.W T))
    (he : ∀ z ∈ D.V, dz A z = (-(D.mu:ℂ) / 4) * T z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g D.U ∧ ContinuousOn g (closure D.U) ∧
      sq D.m (c.W (fun x => A x - conj (g x))) < D.mu / 8 * sq D.m (c.W T) := by
  obtain ⟨f,hf,hm,hb⟩ := c.project ha ha' hn ht hp he
  exact c.strict_approx hf hm ha' hb

end PlanarHotspotsExclusiveProof.Chart
end
