import Mathlib
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A028StepDrop
import Conjectures.Erdos.SmoothTriplesExactSquareRootDensity.A029StepDrop

/-
SPDX-License-Identifier: Apache-2.0
Adapted for 4.36 and regrouped from the formalization of Brice Pouly's
affine correlation theorem by OpenAI Codex, Apache-2.0,
https://github.com/Vulkin-prog/affine-elliott-lean at 0ab1014590b5.
Includes work of Vlado Vojdanovski and Codex on ordinary Chowla correlations,
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d,
and the 4.36 Goldbach port, Apache-2.0. See upstream NOTICE and LICENSE.
-/

-- Chowla.OrbitNet.Metric
/-! # Passing from the quotient metric to the polynomial coordinates -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace ArrayChowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L)

theorem translated_bound (Γ : Subgroup G.realification.Group)
    (hΓ : IsClosed (Γ : Set G.realification.Group)) (F : G.realification.Group ⧸ Γ → ℂ)
    {K : ℝ≥0} (hF : let := quotientMetricSpace (e.baseChange ℝ) Γ hΓ; LipschitzWith K F)
    (a b : G.realification.Group) :
    ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ (K:ℝ)*relativeSize G e a b := by
  let := rightMetricSpace (hnil := G.realification.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
  let := quotientMetricSpace (e.baseChange ℝ) Γ hΓ
  have hmk := quotientMetricSpace_lipschitz_mk (e.baseChange ℝ) Γ hΓ
  have hl : LipschitzWith K (fun x : G.realification.Group => F (QuotientGroup.mk x)) := by
    simpa only [mul_one, Function.comp_def] using hF.comp hmk
  rw [← dist_eq_norm]
  exact (hl.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left
    (dist_le_coordinateL2Norm_mul_inv (e.baseChange ℝ) a b) K.coe_nonneg)

variable (Λ : Subgroup G.Group)

theorem metric_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (hout : bchSubgroupCoordinates e Λ ⊆ denominatorGrid l)
    (F : G.realification.Group ⧸ (Λ.map NilpotentLieBCHGroup.realificationHom) → ℂ) {K : ℝ≥0}
    (hF : let := realificationQuotientMetricSpace e Λ l hl hout; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) x t) - F (point G.realification (Λ.map NilpotentLieBCHGroup.realificationHom) y t)‖ ≤ η :=
  grid_labels G e Λ hl hin F K.coe_nonneg
    (translated_bound G e (Λ.map NilpotentLieBCHGroup.realificationHom) (realification_subgroup_closed_discrete e Λ l hl hout).1 F hF)

end ArrayChowla.OrbitNet
end
end

-- Chowla.OrbitNet.Native
/-! # Entropy of the univariate orbits on a fixed rational nilmanifold -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct NNReal

namespace ArrayChowla.OrbitNet

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- One Lipschitz observable on the fixed space gives a family over all
polynomial orbits, with a logarithmic bound on the number of bits needed
to specify any initial segment up to uniform error η. -/
theorem orbit_labels (D : RationalFilteredNilmanifold L s d)
    (F : D.Space → ℂ) {K : ℝ≥0} (hF : let := D.metricSpace; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit D.filtration.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point D.filtration.realification D.realLattice x t) -
              F (point D.filtration.realification D.realLattice y t)‖ ≤ η :=
  metric_labels D.filtration D.basis D.lattice D.grid_pos D.inner_grid D.outer_grid F hF

end ArrayChowla.OrbitNet
end
end

-- Chowla.StepDrop.Quotient
/-! # Produce the next biased test by projection through the top layer -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

universe u

theorem quotient_branch (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type u} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M] {d e : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
      (D : RationalFilteredNilmanifold L (s+1) d) (E : RationalFilteredNilmanifold M (s+1) e)
      (T : D.Niltest wt) (U : E.Niltest wt) (p H : ℝ),
      0 ≤ p → 0 < H → U.ComplexityLE p →
      ∀ (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap),
      Function.Injective (realificationLieHom φ) → MatrixBound E D φ.toLinearMap p →
      TopInvariant D T E.filtration φ →
      ∀ (a r : D.RealGroup) (X Z : PolyGroup D.filtration.realification)
        (Y : PolyGroup E.filtration.realification),
      (∀ x, U.observable (QuotientGroup.mk x) =
        T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r))) →
      traj E U = Y →
      X * push E.filtration D.filtration φ hφ Y * Z = traj D T →
      Outer D H p X Z →
      Hit (ArrayChowla.Freeze.sample D T.observable (push E.filtration D.filtration φ hφ Y) a r) H p →
      Nonempty (Branch D T H ((p+C)^C)) := by
  obtain ⟨b,hb,hdes⟩ := descent.{u,u} s
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + 3)^11 + Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ d e _ _ _ _ _ _ _ _ D E T U p H hp hH hU
    φ hφ hinj hm hinv a r X Z Y hobs hy hx ho hh
  obtain ⟨f,Q,hQF,hQL,hQ,hπ,w,hw⟩ := top_model E hp hU.1
  obtain ⟨τ,hadd,hsmul,ht2,_⟩ :=
    exists_realification_topology_of_grid Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
  let π := topProjection E.filtration
  have hf : Filtered E.filtration Q.filtration π.toLinearMap := by
    rw [hQF]
    exact topProjection_filtered E.filtration
  have hcover : Q.lattice ≤ E.lattice.map (NilpotentLieBCHGroup.mapOfSteps π) := by
    rw [hQL]
    exact le_rfl
  have hkernel : ∀ z ∈ (groupMap Q E.filtration π).ker, ∀ x,
      U.observable (QuotientGroup.mk (z*x)) = U.observable (QuotientGroup.mk x) := by
    intro z hz
    apply frozen_invariant D E T U φ hφ hinv a r hobs
    apply (realification_mkQ_eq_zero_iff (E.filtration.layerIdeal (s+1)).toSubmodule z.coord).mp
    exact congrArg (fun x : Q.RealGroup => x.coord) (MonoidHom.mem_ker.mp hz)
  let v := (p+3)^11
  have hpv : p ≤ v := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hv := hp.trans hpv
  obtain ⟨S,hS,ht,hob⟩ := hdes E Q π hf (lieQuotientMap_surjective _) hcover U v hv
    (hU.mono hpv) hQ hπ hkernel
  have hcost' : (v+b)^b ≤ (p+C)^C := by
    simpa [v,Polynomial.eval₂_pow] using hcost p hp
  have hv' := (growth hb hv).trans hcost'
  have hp' := hpv.trans hv'
  have hse (x : E.RealGroup) :
      S.observable (QuotientGroup.mk (groupMap Q E.filtration π x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * r)) :=
    (hob x).trans (hobs x)
  rw [hy] at ht
  obtain ⟨i,t,n,hi,htp,ht',hn,hn',hbias⟩ := hh.mono hH hp'
  have hsig : Bias Q S i t n ((p+C)^C) := by
    unfold Bias
    have hval (j : ℕ) : S.eval (fun _ => (i:ℤ) + (t:ℤ)*j) =
        ArrayChowla.Freeze.sample D T.observable
          (push E.filtration D.filtration φ hφ Y) a r (i+t*j) := by
      simpa only [Nat.cast_add,Nat.cast_mul] using
        sample_descends D E Q φ π hφ hf T S a r Y ht hse (i+t*j)
    simp only [hval]
    exact hbias
  exact ⟨{
    M := M, e := e, E := E, cost := hU.1.mono E hp'
    f := f, Q := Q, top := hQF, w := w, adapted := hw
    φ := φ, filtered := hφ, inj := hinj, embedding := hm.mono E D hp'
    projection := hπ.mono E Q hv'
    S := S, complexity := hS.mono hcost'
    a := i, q := t, n := n, shift := by simpa using hi
    pos := htp, stride := ht', lower := hn, upper := hn', bias := hsig
    left := a, right := r, obs := hse
    Y := Y, curve := ht, X := X, Z := Z
    outer := ho.mono D hH hp', exactness := hx
  }⟩

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Model
/-! # Choosing a lattice on the refiltered subgroup

The right rational translation need not normalize the original lattice.
A finite-index change on the source suffices. The filtration is
unchanged, hence the middle polynomial still pushes forward exactly. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace ArrayChowla.StepDrop

universe u

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d : ℕ} {D : RationalFilteredNilmanifold L (s+1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

theorem Branch.weaken (B : Branch D T H p) {r : ℝ} (hH : 0 < H) (hpr : p ≤ r) :
    Nonempty (Branch D T H r) := by
  have he := Real.exp_le_exp.mpr hpr
  have hneg := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have hM := mul_le_mul_of_nonneg_right he hH.le
  exact ⟨{
    M := B.M, e := B.e, E := B.E, cost := B.cost.mono B.E hpr
    f := B.f, Q := B.Q, top := B.top, w := B.w, adapted := B.adapted
    φ := B.φ, filtered := B.filtered, inj := B.inj
    embedding := B.embedding.mono B.E D hpr
    projection := B.projection.mono B.E B.Q hpr
    S := B.S, complexity := B.complexity.mono hpr
    a := B.a, q := B.q, n := B.n, shift := B.shift.trans hM
    pos := B.pos, stride := B.stride.trans he
    lower := (mul_le_mul_of_nonneg_right hneg hH.le).trans B.lower
    upper := B.upper.trans hM, bias := hneg.trans B.bias
    left := B.left, right := B.right, obs := B.obs
    Y := B.Y, curve := B.curve, X := B.X, Z := B.Z
    outer := B.outer.mono D hH hpr, exactness := B.exactness
  }⟩

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem change_source {F G : NilpotentLieFiltration M (s+1)} (h : F = G)
    (φ : M →ₗ⁅ℚ⁆ L) (hF : Filtered F D.filtration φ.toLinearMap)
    (hG : Filtered G D.filtration φ.toLinearMap) (Y : PolyGroup G.realification) :
    ∃ Y' : PolyGroup F.realification, push F D.filtration φ hF Y' = push G D.filtration φ hG Y := by
  subst F
  exact ⟨Y,rfl⟩

theorem model_branch (s : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s+1) d) (T : D.Niltest wt) (p H r : ℝ)
      (B : Refilter D T H p), 0 ≤ r → p ≤ r → 0 < H → T.ComplexityLE r →
      Prepared B r → Nonempty (Branch D T H ((r+A)^A)) := by
  obtain ⟨a,ha,hcover⟩ := ArrayChowla.Freeze.exists_cover.{u,u} (s+1)
  obtain ⟨b,_,hmaps⟩ := ArrayChowla.Freeze.exists_maps.{u,u} (s+1) 1
  obtain ⟨c,_,hbranch⟩ := quotient_branch.{u} s
  let V : Polynomial ℕ := (Polynomial.X + Polynomial.C a)^a
  obtain ⟨A,hA,hcost⟩ := exists_natPolynomial_eval_budget
    ((V + (V+Polynomial.C b)^b + Polynomial.C c)^c)
  refine ⟨A,hA,?_⟩
  intro L _ _ d _ _ _ _ D T p H r B hr hpr hH hT P
  obtain ⟨m,hm,hm',hg⟩ := P.right
  obtain ⟨E,hEF,hEb,hE,hcomp⟩ := hcover B.E D B.φ r hr (B.cost.mono B.E hpr)
    hT.1 (fun i j => (B.embedding j i).trans hpr) m hm hm'
  obtain ⟨τ,hadd,hsmul,ht2,_⟩ :=
    exists_realification_topology_of_grid E.basis E.lattice E.grid E.grid_pos E.outer_grid
  let v := (r+a)^a
  let l := (v+b)^b
  let q := v+l
  have hrv : r ≤ v := growth ha hr
  have hv := hr.trans hrv
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hvq : v ≤ q := le_add_of_nonneg_right hl
  have hrq := hrv.trans hvq
  have hφ : Filtered E.filtration D.filtration B.φ.toLinearMap := by
    rw [hEF]
    exact B.filtered
  have hinv : TopInvariant D T E.filtration B.φ := by
    rw [hEF]
    exact B.invariant
  have hM : MatrixBound E D B.φ.toLinearMap v := by
    intro i j
    rw [hEb]
    exact (B.embedding i j).trans (hpr.trans hrv)
  have hleft : ArrayChowla.Freeze.Bounded D P.a (Real.exp ((v+((1:ℕ):ℝ))^1)) :=
    fun i => (P.left i).trans (Real.exp_le_exp.mpr (by rw [pow_one,Nat.cast_one];linarith))
  obtain ⟨f,hf,hval⟩ := hmaps E D B.φ v hv hE.1 (hT.1.mono D hrv)
    (fun i j => hM j i) m hcomp P.a P.b hleft hg
  obtain ⟨Y,hY⟩ := change_source (D := D) hEF B.φ hφ B.filtered B.Y
  obtain ⟨U,hU,htraj,hobs⟩ := frozen_test D E T Y B.φ hl (hT.mono hrv) hE P.a P.b f hf hval
  have he : B.X * push E.filtration D.filtration B.φ hφ Y * B.last = traj D T := by
    rw [hY]
    exact B.identity
  have hh : Hit (ArrayChowla.Freeze.sample D T.observable
      (push E.filtration D.filtration B.φ hφ Y) P.a P.b) H q := by
    rw [hY]
    exact P.hits.mono hH hrq
  obtain ⟨out⟩ := hbranch D E T U q H (hr.trans hrq) hH hU B.φ hφ B.inj
    (hM.mono E D hvq) hinv P.a P.b B.X B.last Y hobs htraj he
    (P.outer.mono D hH hrq) hh
  apply out.weaken hH
  simpa [q,l,v,V,Polynomial.eval₂_pow] using hcost r hr

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Assemble
/-! # Assembly of the one-step statement and fixed-degree induction -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace ArrayChowla.StepDrop

universe u

theorem single {s a b : ℕ} (ha : 2 ≤ a) (hvert : Vertical.{u} a)
    (hb : 2 ≤ b) (hfactor : ArrayChowla.AdaptiveStep.Refiltration.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ Single.{u} s C := by
  obtain ⟨k,hk,hselect⟩ := select ha hvert hb hfactor
  obtain ⟨l,hl,hprepare⟩ := prepare.{u} s
  obtain ⟨m,hm,hmodel⟩ := model_branch.{u} s
  let R : Polynomial ℕ := (Polynomial.X+Polynomial.C k)^k
  let V : Polynomial ℕ := (R+Polynomial.C l)^l
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget ((V+Polynomial.C m)^m)
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hn' hB
  let r := (p+k)^k
  let v := (r+l)^l
  have hp' : 0 ≤ p := by linarith
  have hpr : p ≤ r := growth hk hp'
  have hr := hp'.trans hpr
  have hrv : r ≤ v := growth hl hr
  have hv := hr.trans hrv
  have hcost' : (v+m)^m ≤ (p+C)^C := by
    simpa [v,r,V,R,Polynomial.eval₂_pow] using hcost p hp'
  have hvC := (growth hm hv).trans hcost'
  have hHv := (Real.exp_le_exp.mpr hvC).trans hH
  have hHr := (Real.exp_le_exp.mpr hrv).trans hHv
  have hH' := (Real.exp_pos _).trans_le hH
  obtain ⟨U,hpres,hU,hsig,⟨B⟩⟩ := hselect D w hw T n p H hp hT hHr hn hB
  have hlo := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpr)) hH'.le).trans hn
  have hhi := hn'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  obtain ⟨P⟩ := hprepare D w hw U n r H B (hp.trans hpr) hU hHv hlo hhi hsig
  obtain ⟨G⟩ := hmodel D U r H v B hv hrv hH' (hU.mono hrv) P
  exact ⟨U,hpres,G.weaken hH' hcost'⟩

theorem criterion_of_inputs (hvert : ∃ a : ℕ, 2 ≤ a ∧ Vertical.{u} a)
    (hfactor : ∀ n, ∃ b : ℕ, 2 ≤ b ∧ ArrayChowla.AdaptiveStep.Refiltration.{u} n b) (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  obtain ⟨a,ha,hv⟩ := hvert
  refine criterion_of_single (fun n => ?_) s
  obtain ⟨b,hb,hf⟩ := hfactor n
  exact single ha hv hb hf

end ArrayChowla.StepDrop
end
end

-- Chowla.StepDrop.Native
/-! # A biased polynomial orbit factors through a rational subgroup

The middle polynomial has all logarithmic coefficients in a rational
Lie subalgebra of controlled height. No element of its realification
that is central in the ambient group can act on the observable with
a nontrivial scalar multiplier.

The proof descends the degree after freezing the two outer factors.
At each descent the new observable is a pullback identity on the whole
intermediate group. The return uses a filtered rational linear section
for both outer factors and solves the group identity for the middle.
Consequently the induction depth is independent of the dimension.
-/

noncomputable section

namespace ArrayChowla.StepDrop

universe u

theorem criterion (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C :=
  criterion_of_inputs ArrayChowla.Vertical.top_frequency ArrayChowla.AdaptiveStep.refilter s

end ArrayChowla.StepDrop
end
