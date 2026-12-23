import Conjectures.Erdos.MerelAllDimensions.M118
import Conjectures.Erdos.MerelAllDimensions.M121

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean, Alpöge et al., revision
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Selected sections, changed scopes and replaced size automation.
-/

-- Lib.Hermitian.Siegel.Tower
section
open Matrix ProfiniteInt HermitianDatum SiegelSpace

noncomputable section

namespace Siegel

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]

theorem exists_eq_conjMatrix_of_isMarking {σ : ℂ ≃+* ℂ} {τ τ' : SiegelSpace ι} {v}
    (marking : IsMarking σ τ τ' v) :
    ∃ u : GL _ ProfiniteInt, u.1 = conjMatrix v ∧ ∀ (N) [NeZero N], v.map (reduce N) = 1 →
      u.map FiniteAdele.ofProfinite ∈ (datum ι).adelicCongruenceSubgroup N :=
  ⟨(isUnit_conjMatrix marking.isUnit marking.similitude).unit, rfl, fun _ _ level =>
    ⟨(isEndomorphism_conjMatrix marking.isUnit marking.similitude).map _,
      FiniteAdele.map_ofProfinite_mem_congruenceSubgroup_iff.2
        (conjMatrix_map_eq_one marking.isUnit level)⟩⟩

variable (large : largeThetaLevel (Fintype.card ι) ∣ M)

structure IsTowerMarking (σ : ℂ ≃+* ℂ) (y y' : Fin (spDim ι) → ℝ)
    (v : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt) (u : GL (Fin (spDim ι)) FiniteAdele) : Prop where
  
  map_thetaRootOfUnity : σ (thetaRootOfUnity M) = thetaRootOfUnity M
  
  isConjugate : (model large).toQuasiProjectiveModel.IsConjugate σ y y'
  
  isMarking : IsMarking σ (periodMatrix y) (periodMatrix y') v
  
  level : v.map (reduce (2 * M)) = 1
  
  eq_conjMatrix : u.val = (conjMatrix v).map FiniteAdele.ofProfinite

theorem exists_model_isTowerMarking {σ : ℂ ≃+* ℂ}
    (fixes : σ (thetaRootOfUnity M) = thetaRootOfUnity M) (N : ℕ) [NeZero N] :
    ∃ (Q : (datum ι).Model) (f : _ → Q.κ → ℂ) (a : (datum ι).adelicCongruenceSubgroup (2 * M)),
      Q.Γ ≤ (model large).Γ ⊓ (datum ι).congruenceSubgroup N ∧
      (∀ i, (datum ι).IsHolomorphic (f · i)) ∧
      ∀ x ∈ (datum ι).domain, ∃ x' u, (∃ v, IsTowerMarking large σ x x' v u.1) ∧
        (u / a).1 ∈ FiniteAdele.congruenceSubgroup _ N ∧ Proportional (σ ∘ f x) (Q.θ x') := by
  -- Take the theta nulls of level `L = M² N`. Their stabiliser lies in `Γ(2 L) ≤ Γ(2 M²)`, which
  -- fixes the theta nulls of level `M`.
  let L := M ^ 2 * N
  have deep : largeThetaLevel (Fintype.card ι) ∣ L := large.trans ⟨M * N, by ring⟩
  have fixes_nulls : thetaNullStabilizer ι L ≤ thetaNullStabilizer ι M := fun γ ⟨congr, _⟩ =>
    congruenceSubgroup_le_thetaNullStabilizer
      (MonoidHom.congruenceSubgroup_anti (show 2 * M ^ 2 ∣ 2 * L from ⟨N, by ring⟩) congr)
  have group_le : (model deep).Γ ≤ (model large).Γ ⊓ (datum ι).congruenceSubgroup N :=
    le_inf (Subgroup.map_mono fixes_nulls)
      (map_thetaNullStabilizer_le_congruenceSubgroup (show N ∣ 2 * L from ⟨2 * M ^ 2, by ring⟩))
  -- Every point `x` has a marking `v x ≡ diag(1, k)` modulo `2 L²`, where the cyclotomic
  -- character `k` of `σ` is `1` modulo `2 M²`.
  choose τ' v marking congr using fun x =>
    exists_isMarking_reduce_eq σ (periodMatrix (ι := ι) x) (2 * L ^ 2)
  have k_eq : reduce (2 * M ^ 2) (cyclotomic σ) = 1 :=
    (reduce_cyclotomic_eq_one_iff isPrimitiveRoot_thetaRootOfUnity).2 fixes
  have trivial (x) : (v x).map (reduce (2 * M ^ 2)) = 1 := by
    have dvd : 2 * M ^ 2 ∣ 2 * L ^ 2 := ⟨(M * N) ^ 2, by ring⟩
    simp [map_reduce_eq_of_dvd dvd (congr x), fromBlocks_map, map_smul', k_eq]
  have level (x) : (v x).map (reduce (2 * M)) = 1 :=
    map_reduce_eq_one_of_dvd ⟨M, by ring⟩ (trivial x)
  -- Conjugation by `v x` on `𝔰𝔭` is an invertible matrix `u x`, whose adelic image has level `2 M`.
  choose u induces mem using fun x => exists_eq_conjMatrix_of_isMarking (marking x)
  let U (x) : (datum ι).adelicCongruenceSubgroup (2 * M) := ⟨_, mem x (2 * M) (level x)⟩
  -- So all markings are congruent to the marking `v x₀` of the base point, and they carry the
  -- value of `θ` at `(v x₀)⁻¹ c / L` to the theta null at `c`.
  let x₀ := (datum ι).base
  replace congr (x) : (v x).map (reduce (2 * L ^ 2)) = (v x₀).map (reduce (2 * L ^ 2)) :=
    (congr x).trans (congr x₀).symm
  choose l image using fun c : ThetaChar ι L =>
    exists_mulVecModEq_of_isUnit (marking x₀).isUnit (2 * L ^ 2) fun s => (c s).val
  let f (x) (c) := (periodMatrix x).theta (l c · / L) 0
  refine ⟨model deep, f, U x₀, group_le, fun c => (theta_periodMatrix_mem_growthLE _).1,
    fun x hx => ?_⟩
  have nulls : Proportional (σ ∘ (model large).θ x) ((model large).θ (periodPoint (τ' x))) := by
    simpa [model] using ((marking x).proportional_thetaNull (trivial x)).symm
  have deep_nulls : Proportional (σ ∘ f x) ((model deep).θ (periodPoint (τ' x))) := by
    obtain ⟨κ, κ_ne, law⟩ := (marking x).exists_isConjugateFunction_theta_of_reduce_eq_one
      (map_reduce_eq_one_of_dvd (dvd_mul_right ..) (level x))
    have value (c) : σ (f x c) = κ * (τ' x).thetaNull L c :=
      have carries : MulVecModEq (2 * L ^ 2) (v x) (l c) fun s => (c s).val := by
        rw [MulVecModEq, congr x, image c]
      law L carries
    exact .symm ⟨κ, κ_ne, funext fun c => by simp [model, value]⟩
  have close : (u x).map (reduce N) = (u x₀).map (reduce N) := Units.ext <| by
    have dvd : N ∣ 2 * L ^ 2 := ⟨2 * M ^ 2 * L, by ring⟩
    simp [induces, conjMatrix_map (marking _).isUnit, map_reduce_eq_of_dvd dvd (congr x)]
  refine ⟨periodPoint (τ' x), U x, ⟨v x, ?_⟩, ?_, deep_nulls⟩
  · exact
      { map_thetaRootOfUnity := fixes
        isConjugate := ⟨hx, periodPoint_mem_domain _, nulls⟩
        isMarking := by simpa using marking x
        level := level x
        eq_conjMatrix := congrArg (fun A ↦ Matrix.map A FiniteAdele.ofProfinite) (induces x) }
  · rw [Subgroup.coe_div, ← map_div, FiniteAdele.map_ofProfinite_mem_congruenceSubgroup_iff]
    exact congrArg Units.val ((map_div (GeneralLinearGroup.map (reduce N)) ..).trans
      (div_eq_one.2 close))

def tower : (datum ι).CongruenceTower where
  baseModel := model large
  boundary := cuspSupports ι M
  M := ⟨2 * M, NeZero.pos _⟩
  ζ := thetaRootOfUnity M
  Marking σ y y' u := ∃ v, IsTowerMarking large σ y y' v u
  isBoundary := isBoundary_cuspSupports large
  isFaithful := isFaithful_datum
  four_dvd := (four_dvd_of_largeThetaLevel_dvd large).mul_left 2
  le_congruenceSubgroup_M := map_thetaNullStabilizer_le_congruenceSubgroup dvd_rfl
  isIntegral_ζ := (isPrimitiveRoot_thetaRootOfUnity (M := M)).isIntegral (NeZero.pos _)
  mem_of_marking := fun ⟨_, h⟩ => ⟨h.isConjugate.left_mem, h.isConjugate.right_mem⟩
  map_ζ_of_marking := fun ⟨_, h⟩ => h.map_thetaRootOfUnity
  proportional_of_marking := fun ⟨_, h⟩ => h.isConjugate.comp_coords
  marking_refl := by
    -- The matrix on torsion points is `γ` itself.
    rintro y hy _ ⟨γ, hγ, rfl⟩ u eq
    obtain ⟨τ, rfl⟩ := range_periodPoint.ge hy
    have cast := conjMatrix_map (SymplecticGroup.isUnit γ) (Int.castRingHom ProfiniteInt)
    rw [symplecticAut_smul_periodPoint]
    exact ⟨γ.1.map (↑),
      { map_thetaRootOfUnity := rfl
        isConjugate := ⟨hy, periodPoint_mem_domain _,
          by simpa [model] using τ.proportional_thetaNull_smul hγ⟩
        isMarking := by simpa using τ.isMarking_one_smul γ
        level := map_reduce_thetaNullStabilizer hγ
        eq_conjMatrix := by
          simpa [eq, coe_symplecticAut, Function.comp_def] using
            congr(($cast).map FiniteAdele.ofProfinite) }⟩
  eq_one_of_marking := by
    rintro y _ ⟨v, h⟩
    have one : v = 1 :=
      h.isMarking.eq_of_reduce_eq (periodMatrix y).isMarking_one
        (three_le_two_mul_of_largeThetaLevel_dvd large) (by simpa using h.level)
    exact Subtype.ext (Units.ext (by simp [h.eq_conjMatrix, one]))
  marking_trans := fun ⟨v, h⟩ ⟨v', h'⟩ => ⟨v' * v,
    { map_thetaRootOfUnity := by simp [h.map_thetaRootOfUnity, h'.map_thetaRootOfUnity]
      isConjugate := h.isConjugate.trans h'.isConjugate
      isMarking := h.isMarking.trans h'.isMarking
      level := by simp [h.level, h'.level]
      eq_conjMatrix := by
        simpa [conjMatrix_mul h.isMarking.isUnit h.isMarking.similitude] using!
          congrArg₂ (· * ·) h'.eq_conjMatrix h.eq_conjMatrix }⟩
  exists_model _ fixes N _ := exists_model_isTowerMarking large fixes N

end Siegel
end
end
