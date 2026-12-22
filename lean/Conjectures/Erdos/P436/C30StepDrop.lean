import Mathlib
import Conjectures.Erdos.P436.C12Bipartition
import Conjectures.Erdos.P436.C18AdaptiveStep

-- SPDX-License-Identifier: Apache-2.0
/- Erdős 436 (ii). Regrouped for v4.36.0, with changes to instances, proofs and names.
Adapted from Brice Pouly, affine correlations, hexagon:2612.02133v2.
https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785
The Chowla components derive from Vlado Vojdanovski and Codex,
https://github.com/Vlado-V/ordinary-chowla/tree/eb022d3b81880c295389e55757edebb56e03eb8d
including the Goldbach port, Conjectures.Goldbach.ChowlaLiouvilleAllOrders,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/cc0323672b6c821bdddce95702b9b6b2208d4e3c
Progression and lattice arguments by OpenAI and collaborators from
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1
All these sources are licensed under Apache-2.0. -/

-- Chowla.Bipartition.Identity
/-! # Group calculation for the horizontal normalization -/

noncomputable section
noncomputable section

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*} [Fintype ι]

theorem sub_left (B : Bracket ι) (a b c : ι → ℝ) :
    B.apply (a-b) c = B.apply a c - B.apply b c := by
  simp only [Bracket.apply,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_mul]

theorem sub_right (B : Bracket ι) (a b c : ι → ℝ) :
    B.apply a (b-c) = B.apply a b - B.apply a c := by
  simp only [Bracket.apply,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

/-- The right factor changes by Rx and Ry. The left factor only
undergoes the homogeneous dilation (u,g) ↦ (au,a²g). -/
theorem normalized_central (B : Bracket ι) (a : ℝ)
    {x y u c Rx Ry : ι → ℝ} {z w D g : ℝ}
    (h : x = u+y+c)
    (hz : z-w = D + g + B.apply u y + B.apply (u+y) c) :
    (a^2*z - B.apply (a • x) Rx) - (a^2*w - B.apply (a • y) Ry) =
      (a^2*D + B.apply Ry (a • c) - B.apply Ry Rx - B.apply (a • c) Rx) +
      a^2*g + B.apply (a • u) (a • y - Ry) +
      B.apply (a • u + (a • y - Ry)) (a • c + Ry - Rx) := by
  rw [h]
  simp only [sub_right,sub_left,Bracket.add_right,Bracket.add_left,Bracket.smul_left,
    Bracket.smul_right,Bracket.self] at hz ⊢
  linear_combination a^2 * hz

open Polynomial

variable {B : Bracket ι} {d b₀ b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K m r : ℝ}

theorem RawEdge.normalize (e : RawEdge B d b₀ vx vy zx zy p q c D K m r)
    (hb₀ : 0 < b₀) (hb : 0 < b) (hd : b₀ ∣ b) (_hK : 0 ≤ K)
    (Rx Ry : ℕ → ι → ℤ) (C : ι → ℤ)
    (hc : ∀ t : ℝ, (b:ℝ) • rightVector d b₀ c t + rightVector d 1 Ry (p*t) -
      rightVector d 1 Rx (q*t) = fun i => (C i:ℝ)) :
    ∃ D', Nonempty (PolynomialEdge B (2*d)
      (normalVector d b vx Rx) (normalVector d b vy Ry)
      (normalCenter B d b vx zx Rx) (normalCenter B d b vy zy Ry)
      p q C D' ((b:ℝ)^2*K) m r) := by
  refine ⟨clearedCenter B d b b₀ p q c D Rx Ry,
    ⟨fun i => Polynomial.C (b:ℝ) * e.e i, Polynomial.C ((b:ℝ)^2) * e.g,
      ?_,?_,?_,?_,?_,?_⟩⟩
  · intro i
    exact (natDegree_C_mul_le _ _).trans ((e.edeg i).trans (by omega))
  · exact (natDegree_C_mul_le _ _).trans (e.gdeg.trans (by omega))
  · intro t ht i
    rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (le_self_pow₀ (by exact_mod_cast hb : (1:ℝ) ≤ b)
      (by decide : 2 ≠ 0)) (e.esmall t ht i) (abs_nonneg _) (sq_nonneg _)
  · intro t ht
    rw [eval_mul,eval_C,abs_mul,abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (e.gsmall t ht) (sq_nonneg _)
  · intro t
    rw [normalVector_eval,normalVector_eval,e.horizontal,← hc]
    simp only [eval_mul,eval_C,smul_add]
    have hs : (fun i => (b:ℝ) * (e.e i).eval t) =
        (b:ℝ) • (fun i => (e.e i).eval t) := rfl
    rw [hs]
    abel
  · intro t
    rw [normalCenter_eval,normalCenter_eval,normalVector_eval,← hc,
      clearedCenter_eval hb₀ hd]
    simp only [eval_mul,eval_C]
    exact normalized_central B (b:ℝ) (e.horizontal t) (e.central t)

end Chowla.Lift.Poly
end
end

-- Chowla.StepDrop.Branch
/-! # Data of one drop in filtration length

A vertical component of the input observable is passed to a quotient
of a refiltered subgroup. The identities retain the full observable
on that subgroup and the exact group polynomial. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def Preserves (T U : D.Niltest wt) : Prop :=
  U.orbit = T.orbit ∧ ∀ (z : D.RealGroup) (c : ℂ),
    (∀ x, T.observable (z • x) = c * T.observable x) →
     ∀ x, U.observable (z • x) = c * U.observable x

theorem Preserves.transfer {T U : D.Niltest wt} (h : Preserves D T U)
    {H p : ℝ} (hU : Conclusion D U H p) : Conclusion D T H p := by
  obtain ⟨K,hK,hz,hg⟩ := hU
  refine ⟨K,hK,fun z hzm hc c hu => hz z hzm hc c (h.2 z c hu),?_⟩
  have he : traj D U = traj D T :=
    congrArg (D.filtration.realification.polynomialOrbitCoordinates wt) h.1
  rwa [he] at hg

structure Branch (T : D.Niltest wt) (H p : ℝ) where
  M : Type u
  [ring : LieRing M]
  [alg : LieAlgebra ℚ M]
  e : ℕ
  E : RationalFilteredNilmanifold M (s+1) e
  cost : E.GeometryComplexityLE p
  f : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [add : IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [smul : ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [hausdorff : T2Space (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  Q : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s+1)) s f
  top : Q.filtration = E.filtration.quotientTop
  w : Fin f → ℕ
  adapted : ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i})
  φ : M →ₗ⁅ℚ⁆ L
  filtered : Filtered E.filtration D.filtration φ.toLinearMap
  inj : Function.Injective (realificationLieHom φ)
  embedding : MatrixBound E D φ.toLinearMap p
  projection : MatrixBound E Q (topProjection E.filtration).toLinearMap p
  S : Q.Niltest wt
  complexity : S.ComplexityLE p
  a : ℤ
  q : ℕ
  n : ℕ
  shift : |(a:ℝ)| ≤ Real.exp p*H
  pos : 0 < q
  stride : (q:ℝ) ≤ Real.exp p
  lower : Real.exp (-p)*H ≤ n
  upper : (n:ℝ) ≤ Real.exp p*H
  bias : Bias Q S a q n p
  left : D.RealGroup
  right : D.RealGroup
  obs : ∀ x : E.RealGroup,
    S.observable (QuotientGroup.mk (groupMap Q E.filtration (topProjection E.filtration) x)) =
    T.observable (QuotientGroup.mk (left * groupMap D E.filtration φ x * right))
  Y : PolyGroup E.filtration.realification
  curve : traj Q S = push E.filtration Q.filtration (topProjection E.filtration)
    (by rw [top]; exact topProjection_filtered E.filtration) Y
  X : PolyGroup D.filtration.realification
  Z : PolyGroup D.filtration.realification
  outer : Outer D H p X Z
  exactness : X * push E.filtration D.filtration φ filtered Y * Z = traj D T

def Single (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
    Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H →
    Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
    ∃ U : D.Niltest wt, Preserves D T U ∧ Nonempty (Branch D U H ((p+C)^C))

instance instBranchRing {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    LieRing B.M := B.ring

instance instBranchAlg {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    LieAlgebra ℚ B.M := B.alg

instance instBranchTopology {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    TopologicalSpace (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.topology

instance instBranchAdd {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.add

instance instBranchSmul {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.smul

instance instBranchHausdorff {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    T2Space (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.hausdorff

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Select
/-! # Selection of a vertical component without losing the central obstructions -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L (s+1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

theorem Refilter.weaken (B : Refilter D T H p) {r : ℝ} (hH : 0 < H) (hpr : p ≤ r) :
    Nonempty (Refilter D T H r) := by
  exact ⟨{
    M := B.M, e := B.e, E := B.E, cost := B.cost.mono B.E hpr
    φ := B.φ, filtered := B.filtered, inj := B.inj
    embedding := B.embedding.mono B.E D hpr, invariant := B.invariant
    Y := B.Y, X := B.X, Z := B.Z, κ := B.κ, lattice := B.lattice
    outer := B.outer.mono D hH hpr, exactness := B.exactness
  }⟩

/-- Precise vertical extraction statement used at the top of each stage. -/
def Vertical (C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (T : D.Niltest wt) {p : ℝ},
    0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
    Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
    ∃ (U : D.Niltest wt) (η : L →ₗ[ℚ] ℚ),
      U.orbit = T.orbit ∧ U.ComplexityLE ((p+C)^C) ∧
      (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p+C)^C) ∧
      (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
        U.observable (z • x) =
          CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
            U.observable x) ∧
      (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
        ∀ x, U.observable (z • x) = c*U.observable x) ∧
      Real.exp (-((p+C)^C)) ≤ ‖𝔼 x ∈ S, U.eval x‖

theorem select {a b : ℕ} (ha : 2 ≤ a) (hvert : Vertical.{u} a)
    (hb : 2 ≤ b) (hfactor : Chowla.AdaptiveStep.Refiltration.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
      (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
      ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
      1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
      Real.exp (-p)*H ≤ n →
      Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
      ∃ U : D.Niltest wt, Preserves D T U ∧ U.ComplexityLE ((p+C)^C) ∧
        Real.exp (-((p+C)^C)) ≤ ‖𝔼 i ∈ Finset.range n, U.eval (fun _ => i)‖ ∧
        Nonempty (Refilter D U H ((p+C)^C)) := by
  obtain ⟨C,hC,hcost⟩ := compose a b
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hB
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  have hn' : 0 < n := by
    exact_mod_cast (mul_pos (Real.exp_pos _) hH').trans_le hn
  rw [← box_mean n T.eval] at hB
  obtain ⟨U,η,hU,hc,hη,ht,hpres,hbias⟩ := hvert D T hp' hT (box n) (box_nonempty hn') hB
  have hpr := growth ha hp'
  have hr := hp'.trans hpr
  have hcost' := hcost p hp'
  have hrC := (growth hb hr).trans hcost'
  have hn0 := (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hpr)) hH'.le).trans hn
  obtain ⟨B⟩ := hfactor D w hw U η n ((p+a)^a) H (hp.trans hpr) hc hη ht
    ((Real.exp_le_exp.mpr hcost').trans hH) hn0 hbias
  rw [box_mean] at hbias
  exact ⟨U,⟨hU,hpres⟩,hc.mono hrC,(Real.exp_le_exp.mpr (neg_le_neg hrC)).trans hbias,
    B.weaken hH' hcost'⟩

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Quotient
/-! # Produce the next biased test by projection through the top layer -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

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
      Hit (Chowla.Freeze.sample D T.observable (push E.filtration D.filtration φ hφ Y) a r) H p →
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
        Chowla.Freeze.sample D T.observable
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

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Prepare
/-! # Absorbing the terminal lattice constant and freezing the two outer factors -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  {D : RationalFilteredNilmanifold L (s+1) d}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {T : D.Niltest wt} {H p : ℝ}

abbrev Refilter.middle (B : Refilter D T H p) : PolyGroup D.filtration.realification :=
  push B.E.filtration D.filtration B.φ B.filtered B.Y

abbrev Refilter.last (B : Refilter D T H p) : PolyGroup D.filtration.realification :=
  B.Z * D.filtration.realification.adaptedConstantGroupHom wt B.κ

theorem Refilter.identity (B : Refilter D T H p) :
    B.X * B.middle * B.last = traj D T := by
  unfold Refilter.last
  rw [← mul_assoc]
  exact B.exactness

theorem Refilter.absorb (B : Refilter D T H p) {c : ℕ} (hc : ProductLaw.{u} (s+1) c)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (hp : 0 ≤ p) (hH : 0 < H) (hD : D.GeometryComplexityLE p) :
    Outer D H ((p+c)^c) B.X B.last := by
  have hl := outer_lattice D hD hH B.κ B.lattice
  have hx : Outer D H p B.X (D.filtration.realification.adaptedConstantGroupHom wt B.κ) :=
    ⟨B.outer.1,hl.2⟩
  have hz : Outer D H p 1 B.Z := ⟨hl.1,B.outer.2⟩
  simpa only [mul_one] using hc D w hw hp hH hD hx hz

structure Prepared (B : Refilter D T H p) (r : ℝ) where
  a : D.RealGroup
  b : D.RealGroup
  left : Chowla.Freeze.Bounded D a (Real.exp r)
  right : Chowla.Freeze.Rational D b (Real.exp r)
  outer : Outer D H r B.X B.last
  hits : Hit (Chowla.Freeze.sample D T.observable B.middle a b) H r

theorem prepare (s : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
      (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
      ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ) (B : Refilter D T H p),
      1 ≤ p → T.ComplexityLE p → Real.exp ((p+A)^A) ≤ H →
      Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H →
      Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
      Nonempty (Prepared B ((p+A)^A)) := by
  obtain ⟨c,hc,hmul⟩ := product_law.{u} (s+1)
  obtain ⟨b,hb,hfreeze⟩ := Chowla.Freeze.exists_freezing.{u} (s+1)
  obtain ⟨A,hA,hcost⟩ := compose c b
  refine ⟨A,hA,?_⟩
  intro L _ _ d _ _ _ _ D w hw T n p H B hp hT hH hn hn' hB
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  let r := (p+c)^c
  have hpr : p ≤ r := growth hc hp'
  have hr := hp'.trans hpr
  have hcost' := hcost p hp'
  have hrb := growth hb hr
  have hpr' := Real.exp_le_exp.mpr (neg_le_neg hpr)
  have ho := B.absorb hmul w hw hp' hH' hT.1
  obtain ⟨m,hm,hm',hz⟩ := ho.2
  have hhi := hn'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  have hlow := (mul_le_mul_of_nonneg_right hpr' hH'.le).trans hn
  have hF := hfreeze D T B.X B.middle B.last H n r m (hp.trans hpr)
    ((Real.exp_le_exp.mpr hcost').trans hH) hlow hhi (hT.mono hpr) B.identity ho.1 hz hm hm'
    (hpr'.trans hB)
  obtain ⟨a,z,ha,⟨q,hq,hq',hz'⟩,hh⟩ := freeze_hit D T B.middle
    (hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hrb) hH'.le)) hF
  have hex := Real.exp_le_exp.mpr hcost'
  exact ⟨⟨a,z,fun i => (ha i).trans hex,⟨q,hq,hq'.trans hex,hz'⟩,
    ho.mono D hH' (hrb.trans hcost'),hh.mono hH' hcost'⟩⟩

end Chowla.StepDrop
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

namespace Chowla.StepDrop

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
  obtain ⟨a,ha,hcover⟩ := Chowla.Freeze.exists_cover.{u,u} (s+1)
  obtain ⟨b,_,hmaps⟩ := Chowla.Freeze.exists_maps.{u,u} (s+1) 1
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
  have hleft : Chowla.Freeze.Bounded D P.a (Real.exp ((v+((1:ℕ):ℝ))^1)) :=
    fun i => (P.left i).trans (Real.exp_le_exp.mpr (by rw [pow_one,Nat.cast_one];linarith))
  obtain ⟨f,hf,hval⟩ := hmaps E D B.φ v hv hE.1 (hT.1.mono D hrv)
    (fun i j => hM j i) m hcomp P.a P.b hleft hg
  obtain ⟨Y,hY⟩ := change_source (D := D) hEF B.φ hφ B.filtered B.Y
  obtain ⟨U,hU,htraj,hobs⟩ := frozen_test D E T Y B.φ hl (hT.mono hrv) hE P.a P.b f hf hval
  have he : B.X * push E.filtration D.filtration B.φ hφ Y * B.last = traj D T := by
    rw [hY]
    exact B.identity
  have hh : Hit (Chowla.Freeze.sample D T.observable
      (push E.filtration D.filtration B.φ hφ Y) P.a P.b) H q := by
    rw [hY]
    exact P.hits.mono hH hrq
  obtain ⟨out⟩ := hbranch D E T U q H (hr.trans hrq) hH hU B.φ hφ B.inj
    (hM.mono E D hvq) hinv P.a P.b B.X B.last Y hobs htraj he
    (P.outer.mono D hH hrq) hh
  apply out.weaken hH
  simpa [q,l,v,V,Polynomial.eval₂_pow] using hcost r hr

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Close
/-! # Closing the subgroup criterion across one diagram -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

def closeCost (C : ℕ) (p : ℝ) : ℝ :=
  let q := (p+3)^5
  ((q+2)^4+2)^4 + (((q+3)^4+3)^4+C)^C

theorem close_budget (C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p → closeCost C p ≤ (p+A)^A := by
  let q : Polynomial ℕ := (Polynomial.X+3)^5
  obtain ⟨A,hA,h⟩ := exists_natPolynomial_eval_budget
    (((q+2)^4+2)^4 + (((q+3)^4+3)^4+Polynomial.C C)^C)
  exact ⟨A,hA,fun p hp => by simpa [closeCost,q,Polynomial.eval₂_pow] using h p hp⟩

universe u

variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e f : ℕ} (D : RationalFilteredNilmanifold L (s+1) d)
  (E : RationalFilteredNilmanifold M (s+1) e)
  (Q : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s+1)) s f)

theorem proj_filtered (hQ : Q.filtration = E.filtration.quotientTop) :
    Filtered E.filtration Q.filtration (topProjection E.filtration).toLinearMap := by
  rw [hQ]
  exact topProjection_filtered E.filtration

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [T2Space (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]


theorem close_diagram {C : ℕ} (hc : ProductLaw.{u} (s+1) C)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hQ : Q.GeometryComplexityLE p) (hQF : Q.filtration = E.filtration.quotientTop)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hi : Function.Injective (realificationLieHom φ)) (hhi : MatrixBound E D φ.toLinearMap p)
    (hπ : MatrixBound E Q (topProjection E.filtration).toLinearMap p)
    (T : D.Niltest wt) (S : Q.Niltest wt)
    (a b : D.RealGroup) (hobs : ∀ x : E.RealGroup,
       S.observable (QuotientGroup.mk (groupMap Q E.filtration (topProjection E.filtration) x)) =
       T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * b)))
    (y : PolyGroup E.filtration.realification)
    (hy : traj Q S = push E.filtration Q.filtration (topProjection E.filtration)
        (proj_filtered E Q hQF) y)
    (X Z : PolyGroup D.filtration.realification) (ho : Outer D H p X Z)
    (htraj : X * push E.filtration D.filtration φ hφ y * Z = traj D T)
    (hrec : Conclusion Q S H p) :
    Conclusion D T H (closeCost C p) := by
  let π := topProjection E.filtration
  obtain ⟨B,hB,hb⟩ := exists_section E Q π.toLinearMap (lieQuotientMap_surjective _) hp hQ.1 hπ
  have hbf : Filtered Q.filtration E.filtration B := by
    rw [hQF]
    exact topSection_filtered E.filtration B hB
  let r := (p+3)^5
  let u := (r+3)^4
  let v := (u+3)^4
  have hpr : p ≤ r := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hr := hp.trans hpr
  have hru : r ≤ u := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hpu := hpr.trans hru
  have hu := hp.trans hpu
  have huv : u ≤ v := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hpv := hpu.trans huv
  have hv := hp.trans hpv
  obtain ⟨K,hK,hz,hg⟩ := hrec
  refine ⟨through φ π K,?_,?_,?_⟩
  · have hsmall := Small.through D E Q hr (hE.1.trans hpr) (hQ.1.trans hpr)
      φ π B (hhi.mono E D hpr) hb hB (fun j => (E.layerBasis (Fin.last s).castSucc j : M))
      (top_span E) (fun i j => (hE.2.2.2 (Fin.last s).castSucc i j).trans hpr) K (hK.mono Q hpr)
    exact hsmall.mono D (le_add_of_nonneg_right (show 0 ≤ (v+C)^C by positivity))
  · exact avoids_through D E.filtration Q φ π hi (real_surjective π B hB) T S a b hobs K hz
  · rw [hy] at hg
    have hpre := split_preimage E Q π (proj_filtered E Q hQF) B hbf hB hr hH
      (hE.1.trans hpr) (hQ.1.trans hpr) hb y K (hg.mono Q hH hpr)
    have him := split_image E D φ hφ hu hH (hE.1.trans hpu) (hD.1.trans hpu)
      (hhi.mono E D hpu) _ _ hpre
    have hclose := split_outer D hc w hw hv hH (hD.mono D hpv) (ho.mono D hH hpv) him
    rw [htraj] at hclose
    exact hclose.mono D hH (le_add_of_nonneg_left (show 0 ≤ ((r+2)^4+2)^4 by positivity))

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Induction
/-! # Fixed-degree induction

All cost bounds are uniform in the dimension. Each invocation consumes
one filtration level. It never iterates according to the dimension of
a subgroup. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem Branch.close {b C : ℕ} (hb : 2 ≤ b) (ih : Criterion.{u} s b)
    (hm : ProductLaw.{u} (s+1) C) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {T : D.Niltest wt} {H p : ℝ}
    (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p) (hH : Real.exp ((p+b)^b) ≤ H)
    (B : Branch D T H p) : Conclusion D T H (closeCost C ((p+b)^b)) := by
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  have hg := growth hb hp'
  have hrec := ih B.Q B.w B.adapted B.S B.a B.q B.n p H hp B.complexity hH
    B.shift B.pos B.stride B.lower B.upper B.bias
  exact close_diagram D B.E B.Q hm w hw (hp'.trans hg) hH'
    (hD.mono D hg) (B.cost.mono B.E hg) (B.complexity.1.mono B.Q hg) B.top B.φ B.filtered
    B.inj (B.embedding.mono B.E D hg) (B.projection.mono B.E B.Q hg) T B.S
    B.left B.right B.obs B.Y B.curve B.X B.Z (B.outer.mono D hH' hg) B.exactness hrec

theorem step_budget (a b C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p →
      ((p+a)^a+b)^b ≤ (p+A)^A ∧ closeCost C (((p+a)^a+b)^b) ≤ (p+A)^A := by
  obtain ⟨D,hD,hclose⟩ := close_budget C
  let P : Polynomial ℕ := ((Polynomial.X + Polynomial.C a)^a + Polynomial.C b)^b
  obtain ⟨A,hA,h⟩ := exists_natPolynomial_eval_budget ((P+Polynomial.C D)^D)
  refine ⟨A,hA,?_⟩
  intro p hp
  let r := ((p+a)^a+b)^b
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcost : (r+D)^D ≤ (p+A)^A := by
    simpa [r,P,Polynomial.eval₂_pow] using h p hp
  exact ⟨(growth hD hr).trans hcost,(hclose r hr).trans hcost⟩

theorem step {a b : ℕ} (ha : 2 ≤ a) (hstep : Single.{u} s a)
    (hb : 2 ≤ b) (ih : Criterion.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} (s+1) C := by
  obtain ⟨C,_,hm⟩ := product_law.{u} (s+1)
  obtain ⟨A,hA,hcost⟩ := step_budget a b C
  apply of_centered hA
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hn' hB
  have hp' : 0 ≤ p := by linarith
  have hg := growth ha hp'
  obtain ⟨h₂,h₃⟩ := hcost p hp'
  have hH₂ := (Real.exp_le_exp.mpr h₂).trans hH
  have hH₁ := (Real.exp_le_exp.mpr (growth hb (hp'.trans hg))).trans hH₂
  obtain ⟨U,hU,⟨B⟩⟩ := hstep D w hw T n p H hp hT hH₁ hn hn' hB
  have hU' := B.close D hb ih hm w hw (hp.trans hg) (hT.1.mono D hg) hH₂
  exact (hU.transfer D hU').mono D ((Real.exp_pos _).trans_le hH) h₃

theorem criterion_of_single
    (h : ∀ n, ∃ C : ℕ, 2 ≤ C ∧ Single.{u} n C) (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  induction s with
  | zero => exact ⟨2,le_rfl,zero⟩
  | succ n ih =>
    obtain ⟨a,ha,hs⟩ := h n
    obtain ⟨b,hb,hi⟩ := ih
    exact step ha hs hb hi

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Assemble
/-! # Assembly of the one-step statement and fixed-degree induction -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

theorem single {s a b : ℕ} (ha : 2 ≤ a) (hvert : Vertical.{u} a)
    (hb : 2 ≤ b) (hfactor : Chowla.AdaptiveStep.Refiltration.{u} s b) :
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
    (hfactor : ∀ n, ∃ b : ℕ, 2 ≤ b ∧ Chowla.AdaptiveStep.Refiltration.{u} n b) (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  obtain ⟨a,ha,hv⟩ := hvert
  refine criterion_of_single (fun n => ?_) s
  obtain ⟨b,hb,hf⟩ := hfactor n
  exact single ha hv hb hf

end Chowla.StepDrop
end
end

-- Chowla.Subdirect.Polynomial
/-! # Polynomial algebra on the two-step quotient -/

noncomputable section

noncomputable section

open Polynomial Finset
open Chowla.PrimeTwist.Spectrum Chowla.Lift.Poly
namespace Chowla.Subdirect

variable {R ι : Type*} [CommRing R] [Fintype ι] {d : ℕ}

/-- A polynomial in the shifted cofactor variable. -/
def shifted (d : ℕ) (b : ℕ) (v : ℕ → R) : R[X] :=
  ∑ j ∈ range (d+1), C (v j) * (X - C (b:R))^j

theorem shifted_degree (d b : ℕ) (v : ℕ → R) :
    (shifted d b v).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans ((natDegree_pow_le_of_le i
      (natDegree_X_sub_C_le (b:R))).trans ?_)
  simpa using Nat.le_of_lt_succ (mem_range.mp hi)

theorem shifted_eval (d b : ℕ) (v : ℕ → R) (ρ : R →+* ℝ) (t : ℝ) :
    (shifted d b v).eval₂ ρ t = coeffEval d (fun n => ρ (v n)) (t-b) := by
  simp only [shifted, coeffEval, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow,
    eval₂_sub, eval₂_X]
  simp only [map_natCast]

def cross (B : Bracket ι) (x y : ι → R[X]) : R[X] :=
  ∑ j, (∑ i, C (B.M i j : R) * x i) * y j

theorem cross_degree (B : Bracket ι) (x y : ι → R[X])
    (hx : ∀ i, (x i).natDegree ≤ d) (hy : ∀ i, (y i).natDegree ≤ d) :
    (cross B x y).natDegree ≤ 2*d := by
  rw [two_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hx i))
      (hy j))

theorem cross_eval (B : Bracket ι) (x y : ι → R[X]) (ρ : R →+* ℝ) (t : ℝ) :
    (cross B x y).eval₂ ρ t =
      B.apply (fun i => (x i).eval₂ ρ t) (fun i => (y i).eval₂ ρ t) := by
  simp only [cross, Bracket.apply, eval₂_finsetSum, eval₂_mul, eval₂_C]
  simp only [map_intCast]

theorem right_eval_eq {P : ℤ[X]} (hP : P.natDegree ≤ d) (t : ℝ) :
    rightEval d P.coeff t = P.eval₂ (Int.castRingHom ℝ) t :=
  (eval₂_eq_sum_range' (Int.castRingHom ℝ) (Nat.lt_succ_of_le hP) t).symm

/-- Two real errors on the left and two rational errors on the right
    are combined in opposite orders. -/
theorem central_identity (B : Bracket ι) (l l' u r r' : ι → ℝ)
    (a b c f g : ℝ) :
    (a+c+B.apply l u+f+B.apply (l+u) r) -
      (b+c+B.apply l' u+g+B.apply (l'+u) r') =
      (f-g-B.apply r' r) + (a-b-B.apply l l') +
      B.apply (l-l') (l'+u+r') + B.apply ((l-l')+(l'+u+r')) (r-r') := by
  have hl (x y z : ι → ℝ) : B.apply (x-y) z = B.apply x z - B.apply y z := by
    simp only [Bracket.apply,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_mul]
  have hr (x y z : ι → ℝ) : B.apply x (y-z) = B.apply x y - B.apply x z := by
    simp only [Bracket.apply,Pi.sub_apply,mul_sub,sum_sub_distrib]
  simp only [hl,hr,B.add_right,B.add_left,B.self]
  ring

theorem continuous_coeffEval (d : ℕ) (x : ℕ → ℝ) :
    Continuous (coeffEval d x) := by
  unfold coeffEval
  fun_prop

theorem continuous_bracket (B : Bracket ι) {x y : ℝ → ι → ℝ}
    (hx : ∀ i, Continuous (fun t => x t i)) (hy : ∀ i, Continuous (fun t => y t i)) :
    Continuous (fun t => B.apply (x t) (y t)) := by
  unfold Bracket.apply
  exact continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun i _ => continuous_const.mul (hx i)).mul (hy j)

/-- Polynomial horizontal and scalar coordinates in a two-step model. -/
structure Factors (ι R : Type*) [CommRing R] (d : ℕ) where
  u : ι → R[X]
  z : R[X]
  hu : ∀ i, (u i).natDegree ≤ d
  hz : z.natDegree ≤ d

namespace Factors

variable (B : Bracket ι) (X Y : Factors ι ℝ d)

/-- The real factor on the left of a comparison is first times inverse second. -/
def smooth : Factors ι ℝ (2*d) where
  u i := X.u i - Y.u i
  z := X.z - Y.z - cross B X.u Y.u
  hu i := (natDegree_sub_le _ _).trans ((max_le (X.hu i) (Y.hu i)).trans (by omega))
  hz := (natDegree_sub_le _ _).trans (max_le
    (((natDegree_sub_le _ _).trans (max_le X.hz Y.hz)).trans (by omega))
    (cross_degree B _ _ X.hu Y.hu))

def v (t : ℝ) : ι → ℝ := fun i => (X.u i).eval t
def w (t : ℝ) : ℝ := X.z.eval t

theorem smooth_v (t : ℝ) : (smooth B X Y).v t = X.v t - Y.v t := by
  funext i
  exact eval_sub _ _ _

theorem smooth_w (t : ℝ) :
    (smooth B X Y).w t = X.w t - Y.w t - B.apply (X.v t) (Y.v t) := by
  simp only [w,smooth,Polynomial.eval_sub]
  rw [show (cross B X.u Y.u).eval t = _ from
    cross_eval B X.u Y.u (RingHom.id ℝ) t]
  rfl

def SmallAt (t K : ℝ) : Prop := (∀ i, |X.v t i| ≤ K) ∧ |X.w t| ≤ K

theorem smooth_small {t K D : ℝ} (hB : B.Bounded D) (hK : 0 ≤ K)
    (hx : X.SmallAt t K) (hy : Y.SmallAt t K) :
    (smooth B X Y).SmallAt t (2*K + (Fintype.card ι:ℝ)^2 * D * K^2) := by
  have hd := hB.nonneg
  constructor
  · intro i
    rw [smooth_v,Pi.sub_apply]
    exact (abs_sub _ _).trans ((add_le_add (hx.1 i) (hy.1 i)).trans
      (by rw [two_mul]; exact le_add_of_nonneg_right (by positivity)))
  · rw [smooth_w]
    exact (abs_sub _ _).trans (add_le_add
      ((abs_sub _ _).trans ((add_le_add hx.2 hy.2).trans_eq (two_mul _).symm))
      (hB.eval hK hx.1 hy.1))

variable (P Q : Factors ι ℤ d) (m : ℕ)

/-- The rational factor on the right is inverse second times first. -/
def rational : Factors ι ℤ (2*d) where
  u i := C (m:ℤ) * (P.u i - Q.u i)
  z := C (m:ℤ) * (P.z - Q.z) - cross B Q.u P.u
  hu i := (natDegree_C_mul_le _ _).trans
    (((natDegree_sub_le _ _).trans (max_le (P.hu i) (Q.hu i))).trans (by omega))
  hz := (natDegree_sub_le _ _).trans (max_le
    ((natDegree_C_mul_le _ _).trans (((natDegree_sub_le _ _).trans
      (max_le P.hz Q.hz)).trans (by omega))) (cross_degree B _ _ Q.hu P.hu))

def rv (t : ℝ) : ι → ℝ := fun i => (P.u i).eval₂ (Int.castRingHom ℝ) t / m
def rwz (t : ℝ) : ℝ := P.z.eval₂ (Int.castRingHom ℝ) t / m

omit [Fintype ι] in
theorem rv_eq (t : ℝ) :
    P.rv m t = rightVector d m (fun n i => (P.u i).coeff n) t := by
  funext i
  simp only [rv, rightVector, right_eval_eq (P.hu i)]

omit [Fintype ι] in
theorem rwz_eq (t : ℝ) :
    P.rwz m t = rightEval d P.z.coeff t / m := by
  rw [rwz,right_eval_eq P.hz]

theorem rational_v (hm : 0 < m) (t : ℝ) :
    (rational B P Q m).rv (m^2) t = P.rv m t - Q.rv m t := by
  funext i
  simp only [rv, rational, eval₂_mul, eval₂_sub, eval₂_C, Int.coe_castRingHom,
    Int.cast_natCast, Pi.sub_apply, Nat.cast_pow]
  field_simp

theorem rational_w (hm : 0 < m) (t : ℝ) :
    (rational B P Q m).rwz (m^2) t =
      P.rwz m t - Q.rwz m t - B.apply (Q.rv m t) (P.rv m t) := by
  let u (A : Factors ι ℤ d) : ι → ℝ := fun i => (A.u i).eval₂ (Int.castRingHom ℝ) t
  have h (A : Factors ι ℤ d) : A.rv m t = (m:ℝ)⁻¹ • u A := by
    funext i
    simp [rv, u, div_eq_mul_inv, mul_comm]
  rw [h P,h Q,B.smul_left,B.smul_right]
  simp only [rwz,rational,eval₂_sub,eval₂_mul,eval₂_C,Int.coe_castRingHom,
    Int.cast_natCast,Nat.cast_pow,cross_eval]
  unfold u
  field_simp

end Factors

variable {m p q : ℕ} {B : Bracket ι}
  {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ} {K M R₀ : ℝ}

/-- The two projected orbits share the middle coordinates at all rational
    parameters. Continuity then suffices for a comparison at every real time. -/
def Matches (B : Bracket ι) (d m : ℕ) (vx vy : ℕ → ι → ℝ)
    (zx zy : ℕ → ℝ) (p q : ℕ) (X Y : Factors ι ℝ d) (P Q : Factors ι ℤ d) : Prop :=
  ∀ t : ℚ, ∃ (u : ι → ℝ) (a : ℝ),
    vectorEval (2*d) vx (q * (t:ℝ)) = X.v t + u + P.rv m t ∧
    vectorEval (2*d) vy (p * (t:ℝ)) = Y.v t + u + Q.rv m t ∧
    coeffEval (2*d) zx (q * (t:ℝ)) = X.w t + a + B.apply (X.v t) u + P.rwz m t +
      B.apply (X.v t + u) (P.rv m t) ∧
    coeffEval (2*d) zy (p * (t:ℝ)) = Y.w t + a + B.apply (Y.v t) u + Q.rwz m t +
      B.apply (Y.v t + u) (Q.rv m t)

theorem coeff_cont (n d : ℕ) (x : ℕ → ℝ) :
    Continuous (fun t : ℝ => coeffEval d x (n*t)) :=
  (continuous_coeffEval d x).comp (continuous_const.mul continuous_id)

omit [Fintype ι] in
theorem vector_cont (n d : ℕ) (x : ℕ → ι → ℝ) :
    Continuous (fun t : ℝ => vectorEval d x (n*t)) :=
  continuous_pi (fun i => coeff_cont n d (fun j => x j i))

omit [Fintype ι] in
theorem v_cont (X : Factors ι ℝ d) : Continuous X.v :=
  continuous_pi (fun i => (X.u i).continuous)

omit [Fintype ι] in
theorem rv_cont (P : Factors ι ℤ d) (m : ℕ) : Continuous (P.rv m) :=
  continuous_pi (fun i => ((P.u i).continuous_eval₂ (Int.castRingHom ℝ)).div_const _)

omit [Fintype ι] in
theorem rwz_cont (P : Factors ι ℤ d) (m : ℕ) : Continuous (P.rwz m) :=
  (P.z.continuous_eval₂ (Int.castRingHom ℝ)).div_const _

theorem bracket_cont {x y : ℝ → ι → ℝ} (B : Bracket ι) (hx : Continuous x)
    (hy : Continuous y) : Continuous (fun t => B.apply (x t) (y t)) :=
  continuous_bracket B (fun i => (continuous_apply i).comp hx)
    (fun i => (continuous_apply i).comp hy)

theorem Matches.raw {X Y : Factors ι ℝ d} {P Q : Factors ι ℤ d}
    (h : Matches B d m vx vy zx zy p q X Y P Q) (hm : 0 < m)
    (hS : ∀ t : ℝ, |t-M| ≤ R₀ → (Factors.smooth B X Y).SmallAt t K) :
    ∃ c D, Nonempty (RawEdge B (2*d) (m^2) vx vy zx zy p q c D K M R₀) := by
  let U := Factors.smooth B X Y
  let V := Factors.rational B P Q m
  have hr : ∀ t : ℚ, vectorEval (2*d) vx (q*(t:ℝ)) =
      U.v t + vectorEval (2*d) vy (p*(t:ℝ)) + V.rv (m^2) t := by
    intro t
    obtain ⟨u,a,hx,hy,_,_⟩ := h t
    rw [hx,hy,show U.v t = _ from Factors.smooth_v B X Y _,
      show V.rv _ t = _ from Factors.rational_v B P Q m hm _]
    abel
  have hz : ∀ t : ℚ, coeffEval (2*d) zx (q*(t:ℝ)) - coeffEval (2*d) zy (p*(t:ℝ)) =
      V.rwz (m^2) t + U.w t + B.apply (U.v t) (vectorEval (2*d) vy (p*(t:ℝ))) +
      B.apply (U.v t + vectorEval (2*d) vy (p*(t:ℝ))) (V.rv (m^2) t) := by
    intro t
    obtain ⟨u,a,_,hy,hz,hw⟩ := h t
    rw [hz,hw,hy,show U.v t = _ from Factors.smooth_v B X Y _,
      show U.w t = _ from Factors.smooth_w B X Y _,
      show V.rv _ t = _ from Factors.rational_v B P Q m hm _,
      show V.rwz _ t = _ from Factors.rational_w B P Q m hm _]
    exact central_identity B _ _ _ _ _ _ _ _ _ _
  have hv := vector_cont p (2*d) vy
  have hu := v_cont U
  have h₁ := Rat.denseRange_cast.equalizer (vector_cont q (2*d) vx)
    ((hu.add hv).add (rv_cont V (m^2))) (funext hr)
  have h₂ := Rat.denseRange_cast.equalizer
    ((coeff_cont q (2*d) zx).sub (coeff_cont p (2*d) zy))
    ((((rwz_cont V (m^2)).add U.z.continuous).add (bracket_cont B hu hv)).add
      (bracket_cont B (hu.add hv) (rv_cont V (m^2)))) (funext hz)
  refine ⟨fun n i => (V.u i).coeff n,V.z.coeff,⟨U.u,U.z,U.hu,U.hz,
    fun t ht => (hS t ht).1,fun t ht => (hS t ht).2,?_,?_⟩⟩
  · intro t
    rw [← V.rv_eq]
    exact congrFun h₁ t
  · intro t
    rw [← V.rv_eq,← V.rwz_eq]
    exact congrFun h₂ t

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Quotient
/-! # A two-step quotient with an integral alternating form

The section, determinant clearing and factor of two use logarithmic
coordinates. In the group law the central cross term is exactly the
integral alternating form.
-/

noncomputable section

noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3 Chowla.PrimeTwist.Spectrum

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

def array (ij : Fin F.k × Fin F.k) : ℚ := F.coeff ij.1 ij.2

def den : ℕ := arrayDenominator F.array

theorem den_pos : 0 < F.den := arrayDenominator_pos _

def entry (i j : Fin F.k) : ℤ := clearedArray F.array (i,j)

theorem entry_cast (i j : Fin F.k) :
    (F.entry i j : ℚ) = (F.den : ℚ) * F.coeff i j :=
  clearedArray_cast F.array (i,j)

def bracket : Chowla.PrimeTwist.Spectrum.Bracket (Fin F.k) where
  M := F.entry
  skew := by
    intro i j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, F.entry_cast, F.entry_cast, F.coeff_skew i j, mul_neg]
  nonzero := by
    obtain ⟨i,j,h⟩ := F.coeff_nonzero
    refine ⟨i,j,?_⟩
    have h₀ : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
    intro he
    exact mul_ne_zero h₀ h ((F.entry_cast i j).symm.trans (by rw [he,Int.cast_zero]))

def scalar : L →ₗ[ℚ] ℚ := (2 * (F.den : ℚ)) • F.vertical

def quotient : L →ₗ[ℚ] (Fin F.k → ℚ) × ℚ := F.horizontal.prod F.scalar

theorem scalar_apply (x : L) : F.scalar x = 2 * (F.den : ℚ) * F.vertical x := rfl

theorem scalar_bracket (x y : L) :
    F.scalar ⁅x,y⁆ =
      2 * ∑ j, (∑ i, (F.bracket.M i j : ℚ) * F.horizontal x i) * F.horizontal y j := by
  rw [F.scalar_apply, F.coeff_formula]
  simp only [bracket, F.entry_cast, mul_assoc, ← Finset.mul_sum]

theorem scalar_layer {x : L} (hx : x ∈ layer L 2) : F.scalar x = 0 := by
  rw [F.scalar_apply, F.vertical_on_layer hx, mul_zero]

theorem quotient_kills_third : (layer L 2).toSubmodule ≤ LinearMap.ker F.quotient := by
  intro x hx
  have hu := antitone_lowerCentralSeries ℚ L L (by decide : 1 ≤ 2) hx
  have hh : F.horizontal x = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact hu
  exact Prod.ext hh (F.scalar_layer hx)

theorem quotient_surjective : Function.Surjective F.quotient := by
  rintro ⟨x,t⟩
  let z := F.b F.central
  have hz : F.horizontal z = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact F.vertical_mem
  have hd : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
  let r : ℚ := t / (2 * F.den)
  refine ⟨F.lift x + r • z, Prod.ext ?_ ?_⟩
  · change F.horizontal (F.lift x + r • z) = x
    rw [map_add, F.horizontal_lift, map_smul, hz, smul_zero, add_zero]
  · change F.scalar (F.lift x + r • z) = t
    rw [F.scalar_apply, map_add, F.vertical_lift, map_smul, zero_add, smul_eq_mul]
    unfold z r
    rw [F.vertical_self, mul_one, mul_div_cancel₀ _ (by positivity : (2:ℚ) * F.den ≠ 0)]

end Frame
end Chowla.Subdirect
end
end

-- Chowla.Subdirect.Projection
/-! # Log-height of the two-step projection -/

noncomputable section

noncomputable section

open scoped Classical
open Module OAI.Erdos3 Real

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {p : ℝ}

lemma array_budget {k T : ℕ} (hp : 0 ≤ p) (hk : (k : ℝ) ≤ p)
    (hT : (T : ℝ) ≤ exp ((p+2)^99)) :
    ((T ^ Fintype.card (Fin k × Fin k) : ℕ) : ℝ) ≤ exp ((p+2)^101) := by
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg T) hT (k*k)).trans
  rw [← exp_nat_mul, exp_le_exp, Nat.cast_mul, show 101 = 2+99 by decide, pow_add, pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_self_le_mul_self (Nat.cast_nonneg k) (by linarith)) (by positivity)

lemma scalar_budget {d D : ℕ} (hp : 0 ≤ p)
    (hd : (d : ℝ) ≤ exp ((p+2)^101)) (hD : (D : ℝ) ≤ exp ((p+2)^45)) :
    ((2*d*D : ℕ) : ℝ) ≤ exp ((p+2)^103) := by
  have h₂ : ((2 : ℕ) : ℝ) ≤ exp ((p+2)^101) := by
    apply le_trans _ (add_one_le_exp _)
    have hp' := poly_ge hp (show 1 ≤ 101 by decide)
    norm_num
    linarith
  exact cost_product hp (cost_product hp h₂ hd) (hD.trans (exp_le_exp.mpr
    (pow_le_pow_right₀ (by linarith) (by decide : 45 ≤ 102))))

/-- The splitting, alternating matrix, and projection all have a single
    bound determined solely by dimension and input structure constants. -/
structure Frame.Bounds (F : Frame L m) (e : Basis (Fin m) ℚ L) (p : ℝ) : Prop where
  basis : ∀ i j, rationalLogHeight (e.repr (F.b i) j) ≤ (p+2)^8
  inverse : ∀ i j, rationalLogHeight (F.b.repr (e i) j) ≤ (p+2)^45
  horizontal : ∀ i j, rationalLogHeight (F.horizontal (e i) j) ≤ (p+2)^45
  scalar : ∀ i, rationalLogHeight (F.scalar (e i)) ≤ (p+2)^103
  denominator : (F.den : ℝ) ≤ exp ((p+2)^101)
  bracket : F.bracket.Bounded (exp ((p+2)^101))

theorem two_step (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0)
    (hp : 0 ≤ p) (hm : (m : ℝ) ≤ p)
    (hc : ∀ i j k, rationalLogHeight (lieStructureConstants e i j k) ≤ p) :
    ∃ F : Frame L m, F.Bounds e p := by
  let H := ⌊exp p⌋₊
  let J := lieCoordinateHeight m H 2
  let D := rationalSolveHeight m J
  let T := rationalLieStructureHeight m (max J D)
  have h₀ : (m : ℝ) ≤ (p+2)^8 := by linarith [poly_ge hp (show 1 ≤ 8 by decide)]
  have hJ : (J:ℝ) ≤ exp ((p+2)^8) :=
    lieCoordinateHeight_le_exp m H 2 hp hm (Nat.floor_le (exp_pos p).le)
  have hD : (D:ℝ) ≤ exp ((p+2)^45) :=
    (rationalSolveHeight_le_budget _ _ (by positivity) h₀ hJ).trans
      (exp_le_exp.mpr (poly_iterate hp (show 1 ≤ 8 by decide) 5))
  have hT : (T:ℝ) ≤ exp ((p+2)^99) :=
    (rationalLieStructureHeight_inverse_budget _ _ _ (by positivity) h₀ h₀ hJ).trans
      (exp_le_exp.mpr (poly_iterate hp (show 1 ≤ 8 by decide) 11))
  have hc' := fun i j k => (height_floor_exp _ _).mpr (hc i j k)
  obtain ⟨F,hb⟩ := frame_exists hnil hna hc'
  have hJ₀ : 1 ≤ J := lieCoordinateHeight_pos _ _ _
  have hi := inverse_basis_entries_height e F.b hJ₀ hb
  have ht := basis_change_structure_height e F.b hJ₀ hb
    (fun i j k => (hc' i j k).mono (input_le_layer_cost m H 2))
  rw [Fintype.card_fin] at hi ht
  have ha : ∀ i, RationalHeightLE (F.array i) T :=
    fun i => ht (F.index i.1) (F.index i.2) F.central
  have hk : (F.k : ℝ) ≤ p := (Nat.cast_le.mpr F.hk.le).trans hm
  have hA := array_budget hp hk hT
  have hd : (F.den : ℝ) ≤ exp ((p+2)^101) :=
    (Nat.cast_le.mpr (arrayDenominator_le F.array (fun i => (ha i).2))).trans hA
  refine ⟨F,⟨fun i j => logHeight_le (hb i j) hJ,fun i j => logHeight_le (hi i j) hD,
    fun i j => logHeight_le (hi i (F.index j)) hD,?_,hd,?_⟩⟩
  · intro i
    have hu : RationalHeightLE ((2 * F.den : ℕ) : ℚ) (2 * F.den) := by
      have hn (n : ℕ) (hn : 0 < n) : RationalHeightLE (n : ℚ) n := by
        simpa [RationalHeightLE] using (show 1 ≤ n from hn)
      exact hn _ (Nat.mul_pos (by decide) F.den_pos)
    push_cast at hu
    exact logHeight_le (hu.mul (hi i F.central)) (scalar_budget hp hd hD)
  · intro i j
    have hM : (((F.bracket.M i j).natAbs : ℕ) : ℝ) ≤ exp ((p+2)^101) :=
      (Nat.cast_le.mpr (clearedArray_natAbs_le F.array ha (i,j))).trans hA
    simpa using hM

end Chowla.Subdirect
end
end

-- Chowla.Subdirect.RealQuotient
/-! # Real BCH laws in horizontal and scalar coordinates -/

noncomputable section

noncomputable section

open scoped TensorProduct
open OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

theorem lieBCH_quadratic_mod (hs : 2 ≤ s) (x y : L) :
    lieBCH s x y - (x+y+(1/2:ℚ) • ⁅x,y⁆) ∈ layer L 2 := by
  let I := layer L 2
  have h₂ : LieModule.lowerCentralSeries ℚ (L ⧸ I) (L ⧸ I) 2 = ⊥ := by
    rw [← LieIdeal.lowerCentralSeries_map_eq 2 (lieQuotientMap_surjective I),
      LieIdeal.map_eq_bot_iff]
    exact fun z hz => (lieQuotientMap_eq_zero I z).mpr hz
  apply (lieQuotientMap_eq_zero I _).mp
  rw [map_sub, map_lieBCH, lieBCH_eq_quadratic_of_step_two hs h₂,
    map_add, map_add, map_smul, LieHom.map_lie, sub_self]

theorem linearMap_quadratic {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : L →ₗ[ℚ] V) (hf : ∀ x y z : L, f ⁅x,⁅y,z⁆⁆ = 0)
    (hs : 2 ≤ s) (x y : L) :
    f (lieBCH s x y) = f x + f y + (1/2 : ℚ) • f ⁅x,y⁆ := by
  have h : (layer L 2).toSubmodule ≤ LinearMap.ker f := by
    refine layer_le (n := 1) ?_
    intro a b hb
    have hu : comm L ≤ LinearMap.ker (f.comp (LieAlgebra.ad ℚ L a)) :=
      comm_le (fun y z => hf a y z)
    exact hu hb
  have he := LinearMap.mem_ker.mp (h (lieBCH_quadratic_mod hs x y))
  rwa [map_sub, sub_eq_zero, map_add, map_add, map_smul] at he

end Chowla.Subdirect

namespace Chowla.Subdirect.Frame

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m : ℕ} (F : Frame L m)

def realHorizontal : (ℝ ⊗[ℚ] L) →ₗ[ℝ] (Fin F.k → ℝ) :=
  LinearMap.pi fun i => realForm ((LinearMap.proj i).comp F.horizontal)

def realScalar : (ℝ ⊗[ℚ] L) →ₗ[ℝ] ℝ := realForm F.scalar

@[simp] theorem realHorizontal_tmul (r : ℝ) (x : L) :
    F.realHorizontal (r ⊗ₜ[ℚ] x) = r • fun i => (F.horizontal x i : ℝ) := by
  funext i
  exact realForm_tmul _ _ _

@[simp] theorem realScalar_tmul (r : ℝ) (x : L) :
    F.realScalar (r ⊗ₜ[ℚ] x) = r * F.scalar x :=
  realForm_tmul _ _ _

theorem realHorizontal_bracket (x y : ℝ ⊗[ℚ] L) : F.realHorizontal ⁅x,y⁆ = 0 := by
  funext i
  exact realForm_lie (χ := (LinearMap.proj i).comp F.horizontal)
    (fun a b => congrFun (F.horizontal_bracket a b) i) x y

theorem realScalar_bracket (x y : ℝ ⊗[ℚ] L) :
    F.realScalar ⁅x,y⁆ =
      2 * F.bracket.apply (F.realHorizontal x) (F.realHorizontal y) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    induction y using TensorProduct.inductionOn with
    | tmul t y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, F.realScalar_tmul, F.scalar_bracket,
        F.realHorizontal_tmul, F.realHorizontal_tmul,
        F.bracket.smul_left, F.bracket.smul_right]
      unfold Chowla.PrimeTwist.Spectrum.Bracket.apply
      push_cast
      ring
    | add x y hx hy =>
      rw [lie_add, map_add, map_add, F.bracket.add_right, hx, hy, mul_add]
  | add x y hx hy =>
    rw [add_lie, map_add, map_add, F.bracket.add_left, hx, hy, mul_add]

theorem realHorizontal_BCH (hs : 1 ≤ s) (x y : ℝ ⊗[ℚ] L) :
    F.realHorizontal (lieBCH s x y) = F.realHorizontal x + F.realHorizontal y :=
  linearMap_lieBCH_eq_add (F.realHorizontal.restrictScalars ℚ)
    F.realHorizontal_bracket hs x y

theorem realScalar_BCH (hs : 2 ≤ s) (x y : ℝ ⊗[ℚ] L) :
    F.realScalar (lieBCH s x y) = F.realScalar x + F.realScalar y +
      F.bracket.apply (F.realHorizontal x) (F.realHorizontal y) := by
  have hz (a b c : ℝ ⊗[ℚ] L) : F.realScalar ⁅a,⁅b,c⁆⁆ = 0 := by
    rw [F.realScalar_bracket, F.realHorizontal_bracket]
    simp [Chowla.PrimeTwist.Spectrum.Bracket.apply]
  refine (linearMap_quadratic (F.realScalar.restrictScalars ℚ) hz hs x y).trans ?_
  simp only [LinearMap.restrictScalars_apply, F.realScalar_bracket, Rat.smul_def]
  push_cast
  ring

/-- The real quotient remains onto the entire product. -/
theorem real_surjective : Function.Surjective (F.realHorizontal.prod F.realScalar) := by
  classical
  rintro ⟨x,t⟩
  choose u hu using F.quotient_surjective
  let v (i : Fin F.k) := u (Pi.single i 1,0)
  let z := u (0,1)
  have hv (i) : F.horizontal (v i) = Pi.single i 1 :=
    congrArg Prod.fst (hu (Pi.single i 1,0))
  have hw (i) : F.scalar (v i) = 0 := congrArg Prod.snd (hu (Pi.single i 1,0))
  have hz : F.horizontal z = 0 := congrArg Prod.fst (hu (0,1))
  have ht : F.scalar z = 1 := congrArg Prod.snd (hu (0,1))
  refine ⟨(∑ i, x i ⊗ₜ[ℚ] v i) + t ⊗ₜ[ℚ] z, Prod.ext ?_ ?_⟩
  · change F.realHorizontal _ = x
    funext j
    simp [map_sum,hv,hz,Finset.sum_apply,Pi.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  · change F.realScalar _ = t
    simp [map_sum,hw,ht]

end Chowla.Subdirect.Frame
end
end
