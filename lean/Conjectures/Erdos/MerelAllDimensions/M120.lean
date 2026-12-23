import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M117
import Conjectures.Erdos.MerelAllDimensions.M118
import Conjectures.Erdos.MerelAllDimensions.M119

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Abelian.Period.Endomorphisms
section
open Matrix Module NumberField ProfiniteInt
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {σ : GrowthScale} {s : ℕ}
theorem CanonicalHeightLE.block_mulVec {κ : Type} [Fintype κ] [DecidableEq κ] {x t}
    (hx : τ.CanonicalHeightLE x t) (hτ : τ.HasAlgebraicModuli) {p n}
    (hp : (τ.power κ).IsProjection p n) (k l : κ) :
    τ.CanonicalHeightLE (((symplecticComap (ι × _) fun i ↦ (i, k)) * (p * (SiegelSpace.symplecticAdjoint ((symplecticComap (ι × _) fun i ↦ (i, l)))))).map (↑) *ᵥ x) (n * n * t) := by
  have power : (τ.power κ).HasAlgebraicModuli :=
    @Subgroup.finiteIndex_of_le _ _ _ _ hτ (τ.levelStabilizer_le_power 1)
  let i := (SiegelSpace.symplecticAdjoint ((symplecticComap (ι × _) fun i ↦ (i, l))))
  have one : τ.IsProjection ((SiegelSpace.symplecticAdjoint i) * i) 1 := by
    simpa [i, symplecticAdjoint_symplecticAdjoint, (τ.isPolarizedQuotient_summand l).mul_adjoint]
      using τ.isProjection_one
  have square : (τ.power κ).IsProjection ((SiegelSpace.symplecticAdjoint p) * p) (n * n) := by
    simpa only [hp.adjoint, hp.mul_self] using hp.nsmul hp.pos
  have included : (τ.power κ).CanonicalHeightLE (i.map (↑) *ᵥ x) t := by
    simpa using hx.mulVec (τ.isPolarizedQuotient_summand l).hom.symplecticAdjoint one hτ
  have projected : (τ.power κ).CanonicalHeightLE (p.map (↑) *ᵥ i.map (↑) *ᵥ x) (n * n * t) :=
    mod_cast included.mulVec hp.hom square power
  simpa [map_mul_intCast] using
    projected.mulVec (τ.isPolarizedQuotient_summand k).hom
      (τ.isPolarizedQuotient_summand k).isProjection power
theorem mul_symplecticAdjoint_summand {κ μ : Type} [Fintype κ] [DecidableEq κ]
    (X : Matrix μ (ι × κ ⊕ ι × κ) ℤ) (l) : X * (SiegelSpace.symplecticAdjoint ((symplecticComap (ι × _) fun i ↦ (i, l)))) = X.submatrix id (powerSummand l) := by
  rw [symplecticAdjoint_symplecticComap, symplecticComap, transpose_submatrix, transpose_one]
  exact mul_submatrix_one (.refl _) _ X
variable (ι) in
theorem exists_trace_row : ∃ ℓ : Matrix Unit (ι × (ι ⊕ ι) ⊕ ι × (ι ⊕ ι)) ℤ,
    (∀ k q, |(ℓ k q : ℝ)| ≤ 1) ∧ ∀ l : ι ⊕ ι, ℓ * (SiegelSpace.symplecticAdjoint ((symplecticComap (ι × _) fun i ↦ (i, l)))) = single () l 1 := by
  classical
  let ℓ : Matrix Unit (ι × (ι ⊕ ι) ⊕ ι × (ι ⊕ ι)) ℤ :=
    of fun _ q ↦ if ∃ l, q = powerSummand l l then 1 else 0
  refine ⟨ℓ, fun k q ↦ by simp [ℓ, apply_ite (|·| ≤ (1 : ℝ))], fun l ↦ ?_⟩
  have entry (j) : ℓ () (powerSummand l j) = if l = j then 1 else 0 := by
    cases j <;> simp [ℓ, eq_comm]
  ext _ j
  simpa [mul_symplecticAdjoint_summand, single] using entry j
theorem period_lemma_trace (card_le : Fintype.card (ι × (ι ⊕ ι)) ≤ σ.dim s)
    (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s)
    (entry_le : ∀ i j, |τ.complexStructure i j| ≤ σ s)
    (index : (τ.levelStabilizer 32).index ∈ Set.Icc 1 (σ s)) :
    ∃ e : ι ⊕ ι → ι ⊕ ι → Matrix _ _ ℤ,
      (∀ k l, e k l ∈ τ.endomorphismRing) ∧
      (∀ k l a j, (e k l a j).natAbs ≤ σ (s + 35)) ∧
      (∀ k l x, τ.CanonicalHeightLE x (σ s) →
        τ.CanonicalHeightLE ((e k l).map (↑) *ᵥ x) (σ (s + 35))) ∧
      (∀ w : _ → ℝ, (∀ k l, (e k l).map (↑) *ᵥ w = 0) → w = 0) ∧
      ∀ φ ∈ τ.endomorphismRing, ∀ k l, e k l * φ = ∑ i, φ l i • e k i := by
  have algebraic : τ.HasAlgebraicModuli := hasAlgebraicModuli_of_finiteIndex le_rfl index.1
  let P := τ.power (ι ⊕ ι)
  have rank_le : Fintype.card (ι ⊕ ι) ≤ σ.dim s :=
    card_le.trans' (by simp [mul_add, add_le_add, Nat.le_mul_self])
  have null_le : absLogHeight (P.thetaNull 4) ≤ σ (s + 2) := by
    grw [funext (τ.thetaNull_power 4), absLogHeight_prod_le (algebraic.hasRatiosIn 4), height_le]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  have power_le (i j) : |P.complexStructure i j| ≤ σ s := by
    rw [complexStructure_power]
    exact tensorOne_apply_induction (p := (|·| ≤ (σ s : ℝ))) (by simp) entry_le i j
  let c (l : ι ⊕ ι) := (SiegelSpace.symplecticAdjoint ((symplecticComap (ι × _) fun i ↦ (i, l))))
  have hom (l) : IsComplexTorusHom _ _ (c l) :=
    (τ.isPolarizedQuotient_summand l).hom.symplecticAdjoint
  obtain ⟨ℓ, ℓ_le, ℓ_eq : ∀ l, ℓ * c l = single () l 1⟩ := exists_trace_row ι
  obtain ⟨p, n, n_le : n ≤ σ (s + 2 + 25), hp, fixes : ℓ * p = n • ℓ,
      largest : ∀ f, IsComplexTorusHom _ _ f → ℓ * f = 0 → p * f = 0⟩ :=
    period_lemma (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) null_le (by (focus (with_reducible intro _); (with_reducible intro _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (fun k q ↦ (ℓ_le k q).trans (σ.one_le_cast _))
      (τ.levelStabilizer_le_power 32) ⟨index.1, by (focus have := (index.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩
  have p_le : ∀ i j, (p i j).natAbs ≤ σ (s + 35) :=
    hp.natAbs_le_of_abs_complexStructure_le (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus (with_reducible intro _); (with_reducible intro _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  let e (k l : ι ⊕ ι) := (symplecticComap (ι × _) fun i ↦ (i, k)) * (p * c l)
  have block (k l) : e k l = p.submatrix (powerSummand k) (powerSummand l) := by
    simp only [e, c, mul_symplecticAdjoint_summand]
    exact one_submatrix_mul _ (.refl _) _
  refine ⟨e, fun k l ↦ (τ.isPolarizedQuotient_summand k).hom.mul (hp.hom.mul (hom l)),
    by simp [block, p_le], fun k l x hx ↦ ?_,
    fun w blocks ↦ funext fun l ↦ ?_, fun φ hφ k l ↦ ?_⟩
  ·
    exact (hx.block_mulVec algebraic hp k l).trans_le (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  ·
    have zero : (p * c l).map (↑) *ᵥ w = 0 := funext_powerSummand fun k ↦ by
      simpa only [e, map_mul_intCast, ← mulVec_mulVec, symplecticComap_mulVec] using! blocks k l
    have trace : ℓ * (p * c l) = n • single () l 1 := by rw [← ℓ.mul_assoc, fixes, ℓ.smul_mul, ℓ_eq]
    refine (mul_eq_zero_iff_left (Nat.cast_pos.2 hp.pos).ne').1 ?_
    calc n * w l = ((ℓ * (p * c l)).map (↑) *ᵥ w) () := by simp [trace, mulVec, dotProduct, single]
      _ = 0 := by rw [map_mul_intCast, ← mulVec_mulVec, zero, mulVec_zero, Pi.zero_apply]
  ·
    let f := c l * φ - ∑ i, φ l i • c i
    have traceless : ℓ * f = 0 :=
      calc ℓ * f = single () l (1 : ℤ) * φ - ∑ i, φ l i • single () i 1 := by
            simp only [f, ℓ.mul_sub, ℓ.mul_sum, ℓ.mul_smul, ← ℓ.mul_assoc, ℓ_eq]
        _ = 0 := Matrix.ext fun _ _ ↦ by simp [Matrix.sum_apply, single_apply, -Fintype.sum_sum_type, -zsmul_eq_mul]
    have zero : p * f = 0 := largest f (((hom l).mul hφ).sub (.sum_smul hom _)) traceless
    rw [p.mul_sub, sub_eq_zero] at zero
    calc e k l * φ = (symplecticComap (ι × _) fun i ↦ (i, k)) * (p * (c l * φ)) := by simp only [e, Matrix.mul_assoc]
      _ = (symplecticComap (ι × _) fun i ↦ (i, k)) * (p * ∑ i, φ l i • c i) := by rw [zero]
      _ = ∑ i, φ l i • e k i := by simp only [e, Matrix.mul_sum, Matrix.mul_smul]
theorem endomorphism_estimate (reduced : τ.IsReduced)
    (hσ : σ.DimAbsorbs (2 ^ ·)) (card_le : Fintype.card ι ≤ σ.dim s)
    (index : (τ.levelStabilizer 32).index ∈ Set.Icc 1 (σ s))
    (height_le : absLogHeight (τ.thetaNull 4) ≤ σ s) :
      ∃ N ≤ σ (s + 70), HasTraceDenominator τ.endomorphismRing N := by
  let J := τ.complexStructure
  have entry_le : ∀ i j, |J i j| ≤ σ (s + 20) :=
    reduced.abs_complexStructure_le_of_height_le card_le index height_le
  obtain ⟨e, e_mem, e_le, -, separates, equations⟩ :=
    period_lemma_trace (s := s + 25) (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus (with_reducible intro _); (with_reducible intro _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) ⟨index.1, by (focus have := (index.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩
  have converse (φ) (eq : ∀ k l, e k l * φ = ∑ i, φ l i • e k i) : φ ∈ τ.endomorphismRing := by
    have kills (w k l) : (e k l).map (↑) *ᵥ (J * φ.map (↑) - φ.map (↑) * J) *ᵥ w = 0 := by
      have product := IsComplexTorusHom.sum_smul (e_mem k) (φ l)
      rw [← eq, IsComplexTorusHom, map_mul_intCast, ← Matrix.mul_assoc, e_mem k l] at product
      simp [J, Matrix.mul_sub, ← Matrix.mul_assoc, product]
    exact sub_eq_zero.1 <| ext_iff_mulVec.2 fun w ↦ by simpa using separates _ (kills w)
  let r (a : (ι ⊕ ι) × (ι ⊕ ι)) := of (e a.1 · a.2)
  have commutant : Subring.centralizer (.range r) = τ.endomorphismRing := by
    ext φ
    refine Iff.trans ?_ ⟨converse φ, equations φ⟩
    rw [Subring.mem_centralizer_iff, Set.forall_mem_range, Prod.forall]
    refine forall_congr' fun k ↦ ?_
    simpa [r, ← Matrix.ext_iff, Matrix.mul_apply, Matrix.sum_apply, -Sum.forall, -Fintype.sum_sum_type, -zsmul_eq_mul] using forall_comm
  have adjoint_mem (z) (hz : z ∈ τ.endomorphismRing) : (SiegelSpace.symplecticAdjoint z) ∈ τ.endomorphismRing :=
    IsComplexTorusHom.symplecticAdjoint hz
  have regular :=
    eq_zero_of_forall_trace_mul_eq_zero adjoint_mem mul_mul_mem_spanOver_endomorphismRing
  have r_le (a l j) : (r a l j).natAbs ≤ σ (s + 60) := e_le a.1 l a.2 j
  rw [← commutant] at regular ⊢
  exact exists_hasTraceDenominator_centralizer (s := s + 60) (a := 1) (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    (Set.forall_mem_range.2 (by simp [r_le])) regular
end SiegelSpace
end

-- New.Vojta.TangentVectors.Box
alias Up1078_funext_iff := funext_iff
section
open MvPolynomial NumberField AdelicNorm Real Fintype Matrix Function
noncomputable section
namespace LogTangent
variable {F ι κ : Type} [Field F] [NumberField F] {r : ℕ} {q : ℕ+}
section Orders
variable {z : κ → F} {w : Place F}
open Classical in
variable (q z) in
def coordinateOrder (w : Place F) (l : κ) : ℝ :=
  if z l = 0 then |log (w.abs q)| else -log (w.abs (z l))
theorem exp_neg_coordinateOrder {l} (ne : z l ≠ 0) :
    exp (-coordinateOrder q z w l) = w.abs (z l) := by
  simp [coordinateOrder, ne, exp_log]
theorem abs_le_exp_neg_coordinateOrder (l) : w.abs (z l) ≤ exp (-coordinateOrder q z w l) := by
  by_cases zero : z l = 0 <;> simp [zero, exp_neg_coordinateOrder, exp_nonneg]
theorem coordinateOrder_mem (l) : coordinateOrder q z w l ∈ w.valueGroup := by
  simp [coordinateOrder, ite_mem]
theorem coordinateOrder_nonneg {l} (integral : w.abs (z l) ≤ 1) : 0 ≤ coordinateOrder q z w l := by
  simp [coordinateOrder, ite_nonneg, log_nonpos, integral]
theorem hasFiniteSupport_coordinateOrder (l) :
    HasFiniteSupport (coordinateOrder q z · l) := by
  unfold coordinateOrder
  split_ifs
  · simpa only [HasFiniteSupport, Function.support, ne_eq, abs_eq_zero] using
      Place.hasFiniteSupport_log_abs (q : F)
  · exact (Place.hasFiniteSupport_log_abs (z l)).neg
variable [Fintype κ] (r q z)
abbrev localSize : Place F → ℝ := torusLocalHeight (Option.elim · (q : F) z)
def polarPlaces : Set (Place F) :=
  {w | (∃ v, w = .finite v) ∧ w.abs q = 1 ∧ localSize q z w ∈ Set.Ioo 0 (r * w.valueGroupStep)}
abbrev poleSize : Place F → ℝ := (polarPlaces r q z).indicator Place.valueGroupStep
def localLogCovolume (w : Place F) : ℝ := ∑ l, coordinateOrder q z w l - poleSize r q z w
variable {r q z}
theorem abs_coordinateOrder_le (l) : |coordinateOrder q z w l| ≤ localSize q z w := by
  unfold coordinateOrder
  split_ifs
  · exact (abs_abs _).trans_le (abs_log_le_torusLocalHeight _ w none)
  · exact (abs_neg _).trans_le (abs_log_le_torusLocalHeight _ w (some l))
theorem localSize_mem : localSize q z w ∈ w.valueGroup := sum_mem (by simp)
theorem finite_polarPlaces : (polarPlaces r q z).Finite :=
  (hasFiniteSupport_torusLocalHeight _).subset fun _ ⟨_, _, pos, _⟩ ↦ pos.ne'
theorem poleSize_mem_Icc : poleSize r q z w ∈ Set.Icc 0 (localSize q z w) :=
  ⟨Set.indicator_apply_nonneg fun _ ↦ w.valueGroupStep_nonneg, Set.indicator_apply_le'
    (fun ⟨_, _, pos, _⟩ ↦ w.valueGroupStep_le localSize_mem pos) fun _ ↦ torusLocalHeight_nonneg ..⟩
theorem poleSize_le_valueGroupStep : poleSize r q z w ≤ w.valueGroupStep :=
  Set.indicator_le_self' (fun w _ ↦ w.valueGroupStep_nonneg) w
theorem hasFiniteSupport_poleSize : (poleSize r q z).HasFiniteSupport :=
  finite_polarPlaces.subset Set.support_indicator_subset
theorem hasFiniteSupport_localLogCovolume :
    (localLogCovolume r q z).HasFiniteSupport := by
  unfold localLogCovolume
  exact (HasFiniteSupport.sum (f := fun l w => coordinateOrder q z w l)
    (fun l => hasFiniteSupport_coordinateOrder l) Finset.univ).sub hasFiniteSupport_poleSize
theorem exists_ord_dvd_factorial {v} (polar : .finite v ∈ polarPlaces r q z) :
    ∃ l, v.ord (z l) ∣ (r.factorial : ℤ) := by
  obtain ⟨-, unit, pos, lt⟩ := polar
  obtain ⟨l, ne⟩ : ∃ l, v.ord (z l) ≠ 0 := by
    contrapose! pos with zero
    simp [torusLocalHeight, unit, Place.log_abs_finite v (z _), zero]
  have ord_lt : (v.ord (z l)).natAbs < r := Place.natAbs_ord_lt_of_abs_log_lt (w := .finite v)
    ((abs_log_le_torusLocalHeight _ _ (some l)).trans_lt lt)
  exact ⟨l, Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 ne) ord_lt.le)⟩
end Orders
variable [Fintype ι] [DecidableEq ι] (f : ι → MvPolynomial ι (𝓞 F)) (x : ι → F)
variable (r q) in
def poleDirection : Place F → ι ⊕ ι → F :=
  (polarPlaces r q (Sum.elim (0 : ι → F) x)).indicator fun w l ↦ w.ord ((Sum.elim (0 : ι → F) x) l) * (Sum.elim (0 : ι → F) x) l
omit [DecidableEq ι] in
variable (r q) in
theorem finite_range_poleDirection : (Set.range (poleDirection r q x)).Finite :=
  Filter.Eventually.finite_range (finite_polarPlaces.subset Set.support_indicator_subset)
def boxForms (sheared : Bool) (d : ι ⊕ ι → F) : Matrix (Unit ⊕ ι ⊕ ι) (Unit ⊕ ι ⊕ ι) F :=
  fromBlocks 1 0 (-replicateCol Unit d)
    (fromBlocks 1 (-(Derivation.jacobian pderiv (centre f sheared ∘ .inl)).map (aeval x)) 0 1)
variable (r q) in
def tangentBox : AdelicNorm F (Unit ⊕ ι ⊕ ι → F) (Unit ⊕ ι ⊕ ι) where
  forms w := toLin' (boxForms f x (sheared := w.abs q < 1) (poleDirection r q x w))
  side w := Sum.elim (fun _ ↦ poleSize r q (Sum.elim (0 : ι → F) x) w + w.arch * (4 * ∑ l, absLogHeight₁ (x l))) (-coordinateOrder q (Sum.elim (0 : ι → F) x) w ·)
  injective w := mulVec_injective_iff_isUnit.2 (by simp [isUnit_iff_isUnit_det, boxForms])
  finite_range := by
    refine (Set.finite_univ.image2 (fun sheared d ↦ toLin' (boxForms f x sheared d))
      (finite_range_poleDirection r q x)).subset ?_
    rintro _ ⟨w, rfl⟩
    exact Set.mem_image2_of_mem (Set.mem_univ _) (Set.mem_range_self w)
  hasFiniteSupport_side := .pi fun o ↦ by
    cases o with
    | inl _ =>
      exact (hasFiniteSupport_poleSize (r := r) (q := q) (z := Sum.elim (0 : ι → F) x)).add
        (Place.hasFiniteSupport_arch.mul_left (fun _ => 4 * ∑ l, absLogHeight₁ (x l)))
    | inr l =>
      exact (hasFiniteSupport_coordinateOrder (q := q) (z := Sum.elim (0 : ι → F) x) l).neg
  side_mem w := Sum.rec (by simp [add_mem, Set.indicator, ite_mem])
    fun l ↦ neg_mem (coordinateOrder_mem l)
variable {f x} {w : Place F} {δ : Unit ⊕ ι ⊕ ι → F} {t : ℝ}
theorem tangentBox_forms_inr (l) : (AdelicNorm.forms (tangentBox r q f x) w δ (Sum.inr l)) =
    δ (.inr l) - derivAlong x (δ ∘ Sum.inr ∘ Sum.inr) (centre f (w.abs q < 1) l) - (Sum.elim (0 : ι → F) x) l * ((Set.indicator (polarPlaces r q (Sum.elim (0 : ι → F) x)) (fun _ ↦ δ (Sum.inl ())) w) * w.ord ((Sum.elim (0 : ι → F) x) l)) := by
  have forms_eq (sheared d) : (boxForms f x sheared d *ᵥ δ) (.inr l) =
      δ (.inr l) - derivAlong x (δ ∘ Sum.inr ∘ Sum.inr) (centre f sheared l) - d l * δ (.inl ()) := by
    rw [boxForms, fromBlocks_mulVec, fromBlocks_mulVec]
    cases l <;> simp [derivAlong_apply, mulVec, dotProduct, mul_comm, sub_eq_add_neg, add_comm]
  have last : poleDirection r q x w l * δ (.inl ()) = (Sum.elim (0 : ι → F) x) l * ((Set.indicator (polarPlaces r q (Sum.elim (0 : ι → F) x)) (fun _ ↦ δ (Sum.inl ())) w) * w.ord ((Sum.elim (0 : ι → F) x) l)) := by
    by_cases polar : w ∈ polarPlaces r q (Sum.elim (0 : ι → F) x) <;> simp [poleDirection, polar, mul_rotate, mul_assoc]
  rw [← last]
  exact forms_eq ..
omit [DecidableEq ι] in
private theorem box_sum_support (x : ι → F) (u : ℝ) :
    HasFiniteSupport (fun w : Place F ↦ 2 * torusLocalHeight x w + (w.arch : ℝ) * u) :=
  ((hasFiniteSupport_torusLocalHeight x).mul_right (fun _ => 2)).add
    (Place.hasFiniteSupport_arch.mul_left (fun _ => u))
omit [DecidableEq ι] in
theorem placeAverage_two_mul_add_le :
    placeAverage (fun w ↦ 2 * torusLocalHeight x w + w.arch * t) ≤ (4 * ∑ l, absLogHeight₁ (x l)) + t := by
  rw [placeAverage_add (f := fun w => 2 * torusLocalHeight x w) (g := fun w : Place F => w.arch * t)
       ((hasFiniteSupport_torusLocalHeight x).mul_right (fun _ => 2))
       (Place.hasFiniteSupport_arch.mul_left (fun _ => t)), placeAverage_const_mul, placeAverage_arch_mul]
  linarith [(isEffectiveOfDegreeLE_torusLocalHeight x).placeAverage_le]
variable (short : (tangentBox r q f x).IsShort t δ)
include short
theorem abs_forms_le (w : Place F) (l) :
    w.abs (AdelicNorm.forms (tangentBox r q f x) w δ (Sum.inr l)) ≤ exp (w.arch * t) * exp (-coordinateOrder q (Sum.elim (0 : ι → F) x) w l) := by
  simpa [← exp_add, add_comm] using! (isShort_iff _).1 short w (.inr l)
theorem abs_inl_le (w : Place F) : w.abs (δ (.inl ())) ≤
    exp (poleSize r q (Sum.elim (0 : ι → F) x) w + w.arch * ((4 * ∑ l, absLogHeight₁ (x l)) + t)) := by
  simpa [tangentBox, boxForms, fromBlocks_mulVec, mul_add, add_assoc] using
    (isShort_iff _).1 short w (.inl ())
theorem abs_indicator_le (w : Place F) :
    w.abs (Set.indicator (polarPlaces r q (Sum.elim (0 : ι → F) x)) (fun _ ↦ δ (Sum.inl ())) w) ≤ exp (poleSize r q (Sum.elim (0 : ι → F) x) w) * exp (w.arch * t) := by
  by_cases polar : w ∈ polarPlaces r q (Sum.elim (0 : ι → F) x)
  · obtain ⟨v, rfl⟩ := polar.1
    simpa [polar] using abs_inl_le short (.finite v)
  · simp [polar, exp_nonneg]
theorem abs_div_sub_le (w : Place F) (l) :
    w.abs (δ (.inr l) / (Sum.elim (0 : ι → F) x) l - (Set.indicator (polarPlaces r q (Sum.elim (0 : ι → F) x)) (fun _ ↦ δ (Sum.inl ())) w) * w.ord ((Sum.elim (0 : ι → F) x) l)) ≤ exp (w.arch * t) := by
  by_cases zero : (Sum.elim (0 : ι → F) x) l = 0
  · simp [zero, exp_nonneg]
  have form_eq : (AdelicNorm.forms (tangentBox r q f x) w δ (Sum.inr l)) = δ (.inr l) - (Sum.elim (0 : ι → F) x) l * ((Set.indicator (polarPlaces r q (Sum.elim (0 : ι → F) x)) (fun _ ↦ δ (Sum.inl ())) w) * w.ord ((Sum.elim (0 : ι → F) x) l)) := by
    cases l <;> simp_all [tangentBox_forms_inr]
  calc _ = w.abs (AdelicNorm.forms (tangentBox r q f x) w δ (Sum.inr l)) / w.abs ((Sum.elim (0 : ι → F) x) l) := by rw [div_sub' zero, map_div₀, form_eq]
    _ ≤ exp (w.arch * t) * w.abs ((Sum.elim (0 : ι → F) x) l) / w.abs ((Sum.elim (0 : ι → F) x) l) := by
        grw [abs_forms_le short, exp_neg_coordinateOrder zero]
    _ = _ := by simp [zero]
theorem isShort_comp_inr : IsShort x t (δ ∘ Sum.inr ∘ Sum.inr) := fun w ↦ by
  refine logTangentNorm_le_iff.2 ⟨(Set.indicator (polarPlaces r q (Sum.elim (0 : ι → F) x)) (fun _ ↦ δ (Sum.inl ())) w), ?_, (abs_div_sub_le short w <| .inr ·)⟩
  grw [abs_indicator_le short, poleSize_le_valueGroupStep]
variable (coprime : ∀ l, IsPrimeTo (x l) q)
include coprime
theorem abs_vector_le_one_of_above (above : w.abs q < 1) (l) : w.abs (δ (.inr l)) ≤ 1 := by
  obtain v | v := w
  · simp at above
  let O := (v.valuation F).integer
  have mem {a : F} : (Place.finite v).abs a ≤ 1 ↔ a ∈ O := Place.abs_finite_le_one_iff v
  let D (l) := derivAlong x (δ ∘ Sum.inr ∘ Sum.inr) (centre f true l)
  have split (l) : δ (.inr l) = (AdelicNorm.forms (tangentBox r q f x) (.finite v) δ (Sum.inr l)) + D l := by
    simp [D, tangentBox_forms_inr, polarPlaces, above, above.ne]
  have point_le (l) : (Place.finite v).abs ((Sum.elim (0 : ι → F) x) l) ≤ 1 := by
    cases l <;> simp [(coprime _).abs_le_one above]
  have form_mem (l) : (AdelicNorm.forms (tangentBox r q f x) (.finite v) δ (Sum.inr l)) ∈ O := by
    grw [← mem, abs_forms_le short, ← coordinateOrder_nonneg (point_le l)]
    simp
  have vector_mem (j) : (δ ∘ Sum.inr ∘ Sum.inr) j ∈ O := by simpa [split, D] using form_mem (.inr j)
  have centre_mem : D l ∈ O := by
    simp only [D, derivAlong_apply]
    exact sum_mem fun j _ ↦ mul_mem (vector_mem j)
      (eval₂_mem (fun _ _ ↦ v.valuation_le_one _) fun j ↦ mem.1 (point_le (.inr j)))
  rw [mem, split]
  exact add_mem (form_mem l) centre_mem
theorem abs_le_of_eq_zero {l} (zero : (Sum.elim (0 : ι → F) x) l = 0) (w : Place F) :
    w.abs (δ (.inr l)) ≤ exp (w.arch * (t - log q)) := by
  by_cases above : w.abs q < 1
  ·
    simpa [arch_eq_zero_of_above above] using abs_vector_le_one_of_above short coprime above l
  have le_order : w.arch * log q ≤ coordinateOrder q (Sum.elim (0 : ι → F) x) w l := by
    cases w <;> simp [coordinateOrder, zero, le_abs_self]
  calc w.abs (δ (.inr l)) = w.abs (AdelicNorm.forms (tangentBox r q f x) w δ (Sum.inr l)) := by simp [tangentBox_forms_inr, above, zero, centre]
    _ ≤ exp (w.arch * t) * exp (-coordinateOrder q (Sum.elim (0 : ι → F) x) w l) := abs_forms_le short w l
    _ ≤ _ := by grw [← le_order, ← exp_add, mul_sub, sub_eq_add_neg]
theorem abs_le_exp_torusLocalHeight (w : Place F) (l) :
    w.abs (δ (.inr l)) ≤ exp (2 * torusLocalHeight x w + w.arch * t) := by
  obtain zero | ne := eq_or_ne ((Sum.elim (0 : ι → F) x) l) 0
  · grw [abs_le_of_eq_zero short coprime zero, ← torusLocalHeight_nonneg, ← log_natCast_nonneg]
    simp
  obtain _ | l := l
  · simp at ne
  have point_le : w.abs (x l) ≤ exp (torusLocalHeight x w) :=
    le_exp_of_log_le (le_of_abs_le (abs_log_le_torusLocalHeight x w l))
  calc _ = w.abs (x l) * w.abs (((δ ∘ Sum.inr ∘ Sum.inr) / x) l) := by simp [mul_div_cancel₀, show x l ≠ 0 from ne]
    _ ≤ exp (torusLocalHeight x w) * (exp (torusLocalHeight x w) * exp (w.arch * t)) := by
        grw [point_le, abs_le_exp_torusLocalHeight_mul (x := x), isShort_comp_inr short w]
    _ = _ := by simp [two_mul, exp_add, mul_assoc]
theorem neg_le_of_isShort (ne_zero : δ ∘ .inr ≠ 0) : -(4 * ∑ l, absLogHeight₁ (x l)) ≤ t := by
  obtain ⟨l, ne⟩ := ne_iff.1 ne_zero
  have nonneg := placeAverage_nonneg_of_abs_le ne (abs_le_exp_torusLocalHeight short coprime · l)
    (box_sum_support x t)
  linarith [nonneg.trans placeAverage_two_mul_add_le]
theorem neg_add_le_of_isShort (ne_zero : δ ≠ 0) : -((4 * ∑ l, absLogHeight₁ (x l)) + log r.factorial) ≤ t := by
  by_cases! zero : ∃ l, δ (.inr l) ≠ 0
  · linarith [neg_le_of_isShort short coprime (ne_iff.2 zero), log_natCast_nonneg r.factorial]
  have le (w : Place F) :
      w.abs (δ (.inl ()) * r.factorial) ≤ exp (w.arch * ((4 * ∑ l, absLogHeight₁ (x l)) + t + log r.factorial)) := by
    by_cases polar : w ∈ polarPlaces r q (Sum.elim (0 : ι → F) x)
    ·
      obtain ⟨v, rfl⟩ := polar.1
      obtain ⟨l, c, eq⟩ := exists_ord_dvd_factorial polar
      have integral : (Place.finite v).abs (δ (.inl ()) * v.ord ((Sum.elim (0 : ι → F) x) l)) ≤ 1 := by
        simpa [zero, polar] using! abs_div_sub_le short (.finite v) l
      grw [← Int.cast_natCast, eq, Int.cast_mul, ← mul_assoc, map_mul, integral,
        AbsoluteValue.intCast_le_pow_arch]
      simp
    grw [map_mul, abs_inl_le short, w.abs.natCast_le_pow_arch]
    cases w <;> simp [polar, exp_add, exp_log, r.factorial_pos]
  have ne : δ (.inl ()) * r.factorial ≠ 0 := by
    simpa [r.factorial_ne_zero, Up1078_funext_iff, zero, Unique.exists_iff] using ne_zero
  have nonneg : 0 ≤ (4 * ∑ l, absLogHeight₁ (x l)) + t + log r.factorial := by
    simpa using placeAverage_nonneg_of_abs_le ne le
      (Place.hasFiniteSupport_arch.mul_left (fun _ => (4 * ∑ l, absLogHeight₁ (x l)) + t + log r.factorial))
  linarith
theorem absLogHeight₁_le_of_isShort (ht : 0 ≤ t) (o) : absLogHeight₁ (δ o) ≤ 2 * (4 * ∑ l, absLogHeight₁ (x l)) + t := by
  have nonneg := sum_absLogHeight₁_nonneg x
  have local_nonneg (w) : 0 ≤ torusLocalHeight x w := torusLocalHeight_nonneg ..
  have pole_le (w) : poleSize r q (Sum.elim (0 : ι → F) x) w ≤ torusLocalHeight x w := by
    by_cases polar : w ∈ polarPlaces r q (Sum.elim (0 : ι → F) x)
    · exact poleSize_mem_Icc.2.trans (by simp [torusLocalHeight, polar.2.1])
    · simpa [polar] using local_nonneg w
  have le (w : Place F) : w.abs (δ o) ≤ exp (2 * torusLocalHeight x w + w.arch * ((4 * ∑ l, absLogHeight₁ (x l)) + t)) := by
    obtain _ | l := o
    · grw [abs_inl_le short w, pole_le]
      gcongr
      linarith [local_nonneg w]
    · grw [abs_le_exp_torusLocalHeight short coprime w l, ← nonneg]
      simp
  calc _ ≤ placeAverage fun w ↦ 2 * torusLocalHeight x w + w.arch * ((4 * ∑ l, absLogHeight₁ (x l)) + t) :=
        absLogHeight₁_le_placeAverage (fun w ↦ by positivity [local_nonneg w]) le
          (box_sum_support x _)
    _ ≤ (4 * ∑ l, absLogHeight₁ (x l)) + ((4 * ∑ l, absLogHeight₁ (x l)) + t) := placeAverage_two_mul_add_le
    _ = 2 * (4 * ∑ l, absLogHeight₁ (x l)) + t := by ring
variable (lt : t < log q)
include lt
theorem eq_zero {l} (zero : (Sum.elim (0 : ι → F) x) l = 0) : δ (.inr l) = 0 := by_contra fun ne ↦ lt.not_ge <| by
  simpa using placeAverage_nonneg_of_abs_le ne (abs_le_of_eq_zero short coprime zero)
    (Place.hasFiniteSupport_arch.mul_left (fun _ => t - log q))
theorem isTangentModulo_of_isShort : IsTangentModulo f x q (δ ∘ Sum.inr ∘ Sum.inr) := fun w above i ↦ by
  have prime : w.arch = 0 := arch_eq_zero_of_above above
  have form_eq : (AdelicNorm.forms (tangentBox r q f x) w δ (Sum.inr (.inl i))) = -derivAlong x (δ ∘ Sum.inr ∘ Sum.inr) (f i) := by
    simp [tangentBox_forms_inr, above, centre, eq_zero short coprime lt (l := .inl i) rfl]
  have order_eq : coordinateOrder q (Sum.elim (0 : ι → F) x) w (.inl i) = -log (w.abs q) := by
    simp [coordinateOrder, w.abs_log_abs_natCast, prime]
  simpa [form_eq, order_eq, prime, exp_log] using abs_forms_le short w (.inl i)
omit short lt in
variable (r f) in
theorem exists_frame_sum_le : ∃ (Y : Matrix (Unit ⊕ ι ⊕ ι) (ι ⊕ ι) F) (t : ι ⊕ ι → ℝ),
    Y.toRows₂.det ≠ 0 ∧ (∀ k, (tangentBox r q f x).IsShort (t k) (Y.col k)) ∧
      ∑ k, t k ≤ placeAverage (localLogCovolume r q (Sum.elim (0 : ι → F) x)) +
        (r ^ 2 + (card (ι ⊕ ι) + 2) ^ 2) * logDegreeRootDiscr F := by
  have local_eq (w : Place F) : log (w.abs ((tangentBox r q f x).forms w).det) -
      ∑ o, (tangentBox r q f x).side w o = localLogCovolume r q (Sum.elim (0 : ι → F) x) w - w.arch * (4 * ∑ l, absLogHeight₁ (x l)) := by
    simp [tangentBox, boxForms, localLogCovolume]
    ring
  have volume : (tangentBox r q f x).height ⊤ = placeAverage (localLogCovolume r q (Sum.elim (0 : ι → F) x)) - (4 * ∑ l, absLogHeight₁ (x l)) := by
    rw [AdelicNorm.height_top_eq, funext local_eq,
      placeAverage_sub (g := fun w : Place F => (w.arch : ℝ) * (4 * ∑ l, absLogHeight₁ (x l)))
        hasFiniteSupport_localLogCovolume
        (Place.hasFiniteSupport_arch.mul_left (fun _ => 4 * ∑ l, absLogHeight₁ (x l))),
      placeAverage_arch_mul]
  obtain ⟨y, t, short, sum_le⟩ :=
    (tangentBox r q f x).exists_basis_isShort_sum_le_height (ι := Unit ⊕ ι ⊕ ι) (by simp)
  have independent : LinearIndependent F fun l o ↦ y o (.inr l) :=
    ((linearIndependent_col_iff_row (A := of y)).2 y.linearIndependent).comp _ Sum.inr_injective
  obtain ⟨p, det_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1 independent
  refine ⟨of fun o k ↦ y (p k) o, fun k ↦ t (p k), det_ne, fun k ↦ short (p k), ?_⟩
  have injective : p.Injective :=
    (linearIndependent_cols_of_det_ne_zero det_ne).injective.of_comp (f := fun o l ↦ y o (.inr l))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ p Sum.inr_injective injective
  have sum_eq : ∑ o, t o = t (σ (.inl ())) + ∑ k, t (p k) := by
    simp [← Equiv.sum_comp σ t, hσ]
  have omitted : -((4 * ∑ l, absLogHeight₁ (x l)) + log r.factorial) ≤ t (σ (.inl ())) :=
    neg_add_le_of_isShort (short _) coprime (y.ne_zero _)
  have card_eq : (card (Unit ⊕ ι ⊕ ι) : ℝ) = card (ι ⊕ ι) + 1 := by simp [add_comm]
  rw [card_eq] at sum_le
  linarith [log_factorial_le_sq r,
    le_mul_of_one_le_right (sq_nonneg (r : ℝ)) (one_le_logDegreeRootDiscr F)]
end LogTangent
end
end

-- New.Vojta.TangentVectors.Hypersurface
section
open MvPolynomial WittJet NumberField Real Fintype Size
open WittVector (ghostComponent_eq_pow)
open scoped Matrix
noncomputable section
namespace WittVanishing
variable {A F σ ι δ : Type} [CommRing A] [Field F] [NumberField F] {n b k k' a w D e : ℕ}
  {H g : ℝ}
def Atlas.VanishingChain.HasIntegralPolynomial {𝒜 : Atlas A ι δ} (𝒯 : 𝒜.VanishingChain n (b + 1) k)
    (i : σ → ι) (D : ℕ) : Prop :=
  ∃ P : MvPolynomial σ (AlgebraicClosure (ZMod 𝒯.p)), P ≠ 0 ∧ P.coeff 0 = 0 ∧ P.totalDegree ≤ D ∧
    ∀ V ∈ 𝒯.T b, aeval (fun l ↦ (𝒯.x (.inl (i l))).coeff 0) P ∈ V.v.ball (AlgebraicClosure (ZMod 𝒯.p)) 0
variable [DecidableEq σ] (𝒜 : Atlas A ι δ) (i : σ → ι) (M : Finset (σ →₀ ℕ)) (τ : ℝ)
abbrev hyperplaneAtlas : Atlas A (ι ⊕ M × M) (Option δ) where
  J := Option 𝒜.J
  den
    | some j => rename .inl (𝒜.den j)
    | none => (Matrix.of fun b j ↦ X (.inr (b, j))).det
  chartFamily
    | some j =>
      let ρ := 𝒜.chartFamily j
      { ρ with
        coord c l := rename (Sum.map .inl some) (ρ.coord c l)
        multiplier c := rename (Sum.map .inl some) (ρ.multiplier c) }
    | none =>
      let t (l : σ) : (ι ⊕ M × M) ⊕ Option δ := .inl (.inl (i l))
      let entry (b j : M) : (ι ⊕ M × M) ⊕ Option δ := .inl (.inr (b, j))
      let Y (c : Option M) := rename t (monomial (c.elim 0 Subtype.val) 1)
      let z (b : M) (c : Option M) := c.elim 0 fun j ↦ X (entry b j)
      { ChartIndex := Option M
        CoordIndex := M × Option M
        coord c := fun (b, j) ↦ Y c * z b j - Y j * z b c
        coordWeight _ := τ
        multiplier := Y
        γ := τ }
variable {𝒜 i M τ}
def Atlas.VanishingChain.restrict (𝒯 : (hyperplaneAtlas 𝒜 i M τ).VanishingChain n b k')
    (hk : k ≤ k') : 𝒜.VanishingChain n b k :=
  𝒯.pullback (g := some) (fun _ ↦ rfl) fun j a G hG clears ↦ by
    have clears' (V) (hV : V ∈ 𝒯.T a) :
        ((hyperplaneAtlas 𝒜 i M τ).chartFamily j).ClearsPoles n k' 𝒯.σ 𝒯.x V.v G := by
      simp only [ChartFamily.ClearsPoles, eval₂_rename]
      exact fun c α hα β hβ le ↦ Valuation.ball_mono (by gcongr) (clears V hV c α hα β hβ le)
    obtain ⟨decays, vanishes⟩ := 𝒯.cleared j a G (valuesDegreeLE_mono hk hG) clears'
    exact ⟨fun V hV ↦ Valuation.ball_mono (by gcongr) (decays V hV), vanishes⟩
variable (hM : ∀ a, a ∈ M ↔ a ≠ 0 ∧ a.degree ≤ D)
include hM
omit [DecidableEq σ] in
theorem degree_elim_le (c : Option M) : (c.elim 0 (↑) : σ →₀ ℕ).degree ≤ D := by
  cases c <;> simp [(hM _).1]
theorem not_hasIntegralPolynomial_hyperplaneAtlas (hn : 0 < n) (hk : 0 < k)
    (𝒯 : (hyperplaneAtlas 𝒜 i M τ).VanishingChain n (b + 1) k) :
    ¬ 𝒯.HasIntegralPolynomial (.inl ∘ i) D := by
  rintro ⟨h, h_ne_zero, coeff_zero, degree_le, integral⟩
  have support_subset : h.support ⊆ M := fun a ha ↦
    (hM a).2 ⟨by grind, (le_totalDegree ha).trans degree_le⟩
  let ρ := (hyperplaneAtlas 𝒜 i M τ).chartFamily none
  let value (P) := WittVector.constantCoeff (𝒯.value P)
  let w : Matrix M M _ := .of fun b j ↦ 𝒯.x (.inl (.inr (b, j)))
  let z := WittVector.constantCoeff.mapMatrix w
  let t (l) := WittVector.constantCoeff (𝒯.x (.inl (.inl (i l))))
  let R (j : M) := h.coeff j
  let G (r) := ∑ j, R j • z r j
  have expand : h = ∑ j : M, monomial j.1 (R j) := by
    rw [Finset.sum_coe_sort M fun j ↦ monomial j (h.coeff j),
      ← Finset.sum_subset support_subset (by simp +contextual), ← as_sum]
  let Y (c) := value (ρ.multiplier c)
  have form_eq : aeval t h = ∑ j : M, R j • Y j := by
    rw [expand, map_sum]
    simp [Y, value, t, ρ, eval₂_rename, eval₂_monomial, aeval_monomial, Finsupp.prod,
      Algebra.smul_def, -WittVector.constantCoeff_apply]
  let q := 𝒯.p ^ (n - 1)
  have clears (r g) (hg : g ∈ 𝒯.T b) : ρ.ClearsPoles n k 𝒯.σ 𝒯.x g.v (G r ^ q) := by
    intro c α _ s hs hz
    let minor (j) := value (ρ.coord c (r, j))
    have minor_eq (j : M) : Y c * z r j = minor j - Y j * minor none := by
      simp [minor, Y, value, z, w, ρ, -WittVector.constantCoeff_apply]
    have minor_mem (j) : minor j ∈ g.v.ball _ (α * τ + k * s) :=
      ((hz (r, j)).mono (by grw [← hk.nat_succ_le]; simp [ρ])).coeff_zero_mem hn
    have mul_sum_eq : Y c * G r = ∑ j : M, R j • minor j - aeval t h * minor none := by
      simp only [G, form_eq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        minor_eq, smul_sub, Finset.sum_sub_distrib]
    have mul_mem : Y c * G r ∈ g.v.ball (AlgebraicClosure (ZMod 𝒯.p)) (α * τ + k * s) := by
      rw [mul_sum_eq]
      exact sub_mem (Submodule.sum_smul_mem _ _ fun j _ ↦ minor_mem j)
        (by simpa using! Valuation.mul_mem_ball (integral g hg) (minor_mem none))
    rw [ghostComponent_eq_pow, ← mul_pow, mul_comm (_ + _)]
    exact mod_cast Valuation.pow_mem_ball mul_mem q
  have G_mem (r) : G r ∈ valuesWeightLE n 𝒯.x 1 := Submodule.sum_smul_mem _ _ fun j _ ↦
    (isIsobaricBelow_valuesWeightLE _ _ _).coeff_zero_mem hn
  have pow_mem (r) : G r ^ q ∈ valuesDegreeLE n k 𝒯.x := valuesDegreeLE_mono hk <| by
    simpa [valuesDegreeLE] using SetLike.pow_mem_graded q (G_mem r)
  have zero (r) : 𝒯.π (G r) ^ q = 0 :=
    map_pow 𝒯.π .. ▸ (𝒯.cleared none b _ (pow_mem r) (clears r)).2 b.lt_succ_self
  have orthogonal : 𝒯.π.mapMatrix z *ᵥ R = 0 := funext fun r ↦ by
    simpa [G, Matrix.mulVec, dotProduct, mul_comm] using eq_zero_of_pow_eq_zero (zero r)
  have unit : IsUnit w := w.isUnit_iff_isUnit_det.2 <|
    .of_mul_eq_one _ (by simpa only [eval₂_det_X] using! 𝒯.isPoint none)
  have invertible : IsUnit (𝒯.π.mapMatrix z) := (unit.map _).map _
  have coeff_eq : R = 0 := invertible.smul_eq_zero.1 orthogonal
  exact h_ne_zero (expand.trans (by simp [coeff_eq]))
omit hM in
theorem width_hyperplaneAtlas_le [Fintype ι] [Fintype δ] :
    (hyperplaneAtlas 𝒜 i M τ).width ≤ 𝒜.width + (M.card + 2) ^ 3 := by
  set m := M.card
  calc _ = 𝒜.width + (m ^ 2 + 2 + (m + 1) * (m * (m + 1) + 2)) := by
        simp [Atlas.width, m]
        ring
    _ ≤ _ := by lia
theorem sizeLE_hyperplaneAtlas {C} (size : 𝒜.SizeLE e C) (he : (M.card + D + 2) ^ 2 ≤ e) :
    (hyperplaneAtlas 𝒜 i M τ).SizeLE e C := by
  let ρ := (hyperplaneAtlas 𝒜 i M τ).chartFamily none
  have monomial_mem (c) : ρ.multiplier c ∈ smallPolysOver D C _ :=
    rename_mem_smallPolysOver (zero_add D ▸
      monomial_mem_smallPolysOver_add one_mem_smallPolyValues (degree_elim_le hM c)) _
  have entry_mem (c : Option M) (l : M → (ι ⊕ M × M) ⊕ Option δ) :
      c.elim 0 (X <| l ·) ∈ smallPolysOver 1 C _ :=
    c.rec zero_mem_smallPolyValues fun _ ↦ X_mem_smallPolysOver _
  have minor_size_lt : D + 1 < e := by lia
  have minor_mem (c j) : ρ.coord c j ∈ smallPolysOver e C _ :=
    sub_mem_smallPolyValues_of_lt (mul_mem_smallPolyValues_add (monomial_mem _) (entry_mem ..))
      (mul_mem_smallPolyValues_add (monomial_mem _) (entry_mem ..)) (by omega)
  have det_size_le : card M * (1 + card M) ≤ e := by
    rw [card_coe]
    lia
  exact
    { den
        | some j => rename_mem_smallPolysOver (size.den j) _
        | none => det_mem_smallPolyValues_of_le (fun _ _ ↦ X_mem_smallPolysOver _) det_size_le
      coord
        | some j, c, l => rename_mem_smallPolysOver (size.coord j c l) _
        | none, c, l => minor_mem c l
      mult
        | some j, c => rename_mem_smallPolysOver (size.mult j c) _
        | none, c => smallPolysOver_mono (by omega) subset_rfl (monomial_mem c) }
variable [Fintype σ] {𝒜 : Atlas (𝓞 F) ι δ} {x : ι ⊕ δ → F}
theorem exists_hasLargeMultipliers_hyperplaneAtlas (large : 𝒜.HasLargeMultipliers (.top F) H g x)
    (no_relation : ¬ HasBoundedHeightRelation D (2 * g) (x ∘ .inl ∘ i))
    (le_g : (M.card + 2) ^ 2 * logDegreeRootDiscr F ≤ g) (g_le : g ≤ H) (he : card σ * D < e) :
    ∃ τ y, (hyperplaneAtlas 𝒜 i M τ).HasLargeMultipliers (.top F) (e * H) g y := by
  set t := x ∘ .inl ∘ i
  let Y (c : Option M) : F := eval t (monomial (c.elim 0 (↑)) 1)
  have one : Y none = 1 := map_one (eval t)
  have independent : ¬ ∃ c ≠ 0, absLogHeight c ≤ 2 * g ∧ c ⬝ᵥ Y = 0 :=
    fun ⟨c, ne, le, relation⟩ ↦ no_relation <| hasBoundedHeightRelation_of_dotProduct_eq_zero
      (Option.injective_iff.2 ⟨Subtype.val_injective, by simp [hM]⟩) (degree_elim_le hM) ne le
      relation
  set τ := absLogHeight Y - g
  obtain ⟨z, minor_le⟩ : ∃ z : Module.Basis M F (M → F), ∀ r (w : Place F) (c j : Option M),
      w.abs (Y c * j.elim 0 (z r) - Y j * c.elim 0 (z r)) ≤ exp (w.arch * τ) :=
    exists_basis_abs_minor_le one (by simpa using le_g) independent
  have g_nonneg : 0 ≤ g := le_trans (by positivity [one_le_logDegreeRootDiscr F]) le_g
  have H_nonneg := g_nonneg.trans g_le
  have Y_height_le := calc absLogHeight Y
    _ ≤ ∑ l, D * absLogHeight₁ (x (.inl (i l))) := by
        simpa [Y, eval_monomial, Finsupp.prod_fintype] using!
          absLogHeight_prod_pow_le t fun c l ↦ (Finsupp.le_degree l _).trans (degree_elim_le hM c)
    _ ≤ e * H := by
        grw [large.height_le, ← he]
        simp [mul_assoc]
  have le_mul : H ≤ e * H := le_mul_of_one_le_left H_nonneg (mod_cast he.pos)
  replace large := large.mono le_mul le_rfl
  have size_le : |τ| ≤ e * H := abs_sub_le_of_nonneg_of_le (absLogHeight_nonneg Y) Y_height_le
    g_nonneg (g_le.trans le_mul)
  have z_height_le (r j) : absLogHeight₁ (z r j) ≤ e * H :=
    (absLogHeight₁_le_abs_of_abs_le fun w ↦ by simpa [one] using minor_le r w none j).trans size_le
  let y : (ι ⊕ M × M) ⊕ Option δ → F := Sum.elim (Sum.elim (x ∘ .inl) (Function.uncurry z))
    (Option.elim · (Matrix.of z).det⁻¹ (x ∘ .inr))
  have x_eq : y ∘ Sum.map .inl some = x := by ext (l | j) <;> rfl
  have det_ne_zero : (Matrix.of z).det ≠ 0 := z.linearIndependent.det_ne_zero
  have isPoint : (hyperplaneAtlas 𝒜 i M τ).IsPoint (algebraMap _ F) y
    | some j => by simpa [eval₂_rename] using! large.isPoint j
    | none => by
      rw [eval₂_det_X]
      exact mul_inv_cancel₀ det_ne_zero
  let ρ := (hyperplaneAtlas 𝒜 i M τ).chartFamily none
  have value (c) : aeval y (ρ.multiplier c) = Y c := by
    simp [ρ, y, t, Y, aeval_rename, aeval_monomial, eval_monomial]
  have coord_le (c r j) (w : Place F) : w.abs (aeval y (ρ.coord c (r, j))) ≤ exp (w.arch * τ) := by
    convert minor_le r w c j
    cases c <;> cases j <;> simp [ρ, ← value, y]
  obtain ⟨chart, ne_zero, mean⟩ : ∃ chart : Place F → Option M,
      (∀ w, Y (chart w) ≠ 0) ∧ absLogHeight Y = placeAverage fun w ↦ log (w.abs (Y (chart w))) :=
    exists_absLogHeight_eq_placeAverage Y ⟨none, by simp [one]⟩
  simp only [← value] at ne_zero mean
  exact ⟨τ, y,
    { isPoint
      height_le
        | .inl l => large.height_le l
        | .inr (r, j) => z_height_le r j
      abs_coordWeight_le
        | some j => large.abs_coordWeight_le j
        | none => fun _ ↦ size_le
      abs_γ_le
        | some j => large.abs_γ_le j
        | none => size_le
      exists_chart
        | some j => by simpa only [aeval_rename, x_eq] using large.exists_chart j
        | none => ⟨chart, fun w (r, j) ↦ OrderWithModulus.isNear_top (coord_le _ r j w),
            ne_zero, (sub_add_cancel ..).le.trans_eq mean⟩ }⟩
omit hM [DecidableEq σ] in
theorem Atlas.hasBoundedHeightRelation [Fintype ι] [Fintype δ] {Λ : ℝ}
    (relation : ∀ 𝒯 : 𝒜.VanishingChain n (b + 1) k, k < 𝒯.p → 𝒯.HasIntegralPolynomial i D)
    (large : 𝒜.HasLargeMultipliers (.top F) (e * g) (a * g) x)
    (size : 𝒜.SizeLE e ((OrderWithModulus.top F).logHouseBall Λ)) (room : 𝒜.width + a ≤ w)
    (degree_le : k ≤ e ^ 2) (range : InVanishingRange (.top F) w (b + 1) n e Λ (e ^ 2 * g))
    (hD : 0 < D) (ha : ((D + 1) ^ (card σ + 2)) ^ 3 ≤ a) :
    HasBoundedHeightRelation D (2 * (a * g)) (x ∘ .inl ∘ i) := by
  classical
  by_contra no_relation
  obtain ⟨M, card_le, hM⟩ := Finsupp.exists_finset_degree_le_card_le_pow σ D
  have sum_le : card σ + M.card + D + 2 ≤ (D + 1) ^ card σ * (D + 1) ^ 2 := by
    have lt : card σ < (D + 1) ^ card σ := Nat.lt_pow_self (by omega)
    nlinarith [Nat.mul_le_mul_left ((D + 1) ^ card σ) (Nat.mul_pos hD hD)]
  have cube_le : (card σ + M.card + D + 2) ^ 3 ≤ a := by grw [sum_le, ← pow_add, ha]
  have a_le : a ≤ e := (le_of_add_le_right room).trans range.width_mem.2
  have e_pos := range.size_pos
  have surplus_eq : e ^ 2 * g / e ^ 2 = g := mul_div_cancel_left₀ g (by positivity)
  have field_le : logDegreeRootDiscr F ≤ g / 2 := by
    simpa [surplus_eq] using range.logDegreeRootDiscr_le
  have g_nonneg : 0 ≤ g := by linarith [one_le_logDegreeRootDiscr F]
  have square_le : (M.card + 2 : ℝ) ^ 2 ≤ a := mod_cast by lia
  have le_surplus : (M.card + 2) ^ 2 * logDegreeRootDiscr F ≤ a * g := by
    grw [field_le, half_le_self g_nonneg, square_le]
  have added_le : (M.card + 2) ^ 3 ≤ a := by lia
  have added_size_le : (M.card + D + 2) ^ 2 ≤ e := by lia
  have degree_lt : card σ * D < e := by lia
  obtain ⟨τ, y, gains⟩ : ∃ τ y,
      (hyperplaneAtlas 𝒜 i M τ).HasLargeMultipliers (.top F) (e * (e * g)) (a * g) y :=
    exists_hasLargeMultipliers_hyperplaneAtlas hM large no_relation le_surplus (by grw [a_le])
      degree_lt
  have surplus_le : e ^ 2 * g / e ^ 2 ≤ a * g :=
    surplus_eq.trans_le (le_mul_of_one_le_left g_nonneg (mod_cast by lia))
  have width_le : (hyperplaneAtlas 𝒜 i M τ).width ≤ w := by
    grw [width_hyperplaneAtlas_le, added_le, room]
  obtain ⟨𝒯, hp⟩ : ∃ 𝒯 : (hyperplaneAtlas 𝒜 i M τ).VanishingChain n (b + 1) (e ^ 2), k < 𝒯.p :=
    exists_vanishingChain range width_le (sizeLE_hyperplaneAtlas hM size added_size_le)
      (gains.mono (le_of_eq (by ring)) surplus_le) k
  obtain ⟨P, ne_zero, coeff_zero, P_degree, integral⟩ := relation (𝒯.restrict degree_le) hp
  exact not_hasIntegralPolynomial_hyperplaneAtlas hM range.depth_pos (by positivity) 𝒯
    ⟨P, ne_zero, coeff_zero, P_degree, Set.forall_mem_image.1 integral⟩
end WittVanishing
end
end

-- New.Shimura.GaloisOrbit.Families.GaloisDegeneration
section
open Matrix Set Filter Size AffineBranch
noncomputable section
def Submonoid.spanMod {ι : Type} [Fintype ι] [DecidableEq ι] (G : Submonoid (Matrix ι ι ℤ))
    (n : ℤ) : Subalgebra ℤ (Matrix ι ι ℤ) where
  carrier := {z | ∀ χ : Matrix ι ι ℤ →ₗ[ℤ] ℤ, (∀ g ∈ G, n ∣ χ g) → n ∣ χ z}
  mul_mem' {_ w} hz hw χ dvd := hz (χ ∘ₗ .mulRight ℤ w) fun g hg ↦
    hw (χ ∘ₗ .mulLeft ℤ g) fun _ hg' ↦ dvd _ (mul_mem hg hg'); add_mem' hz hw χ dvd := by simpa using (hz χ dvd).add (hw χ dvd)
  algebraMap_mem' k χ dvd := by
    rw [Algebra.algebraMap_eq_smul_one, map_zsmul]
    exact (dvd 1 G.one_mem).mul_left k
namespace UniformizedModel
open PairChart FamilyThroughPair Degeneration
variable {Pt ι : Type} [TopologicalSpace Pt] [Fintype ι] [DecidableEq ι] {M : UniformizedModel Pt}
  {y : Pt} {x : Bool → Pt} {b d X Z N N' r s t : ℕ} {σ : GrowthScale}
  {C : M.PairChart x} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
namespace PairChart.FamilyThroughPair.Degeneration.HasSmallMonodromy
variable {L : M.LevelLattice ι} {𝔡 : R.Degeneration}
theorem exists_adjoin_eq (h : 𝔡.HasSmallMonodromy L N) :
    ∃ a ∈ L.frames, ∃ S : Set (Matrix ι ι ℤ),
      (∀ z ∈ S, ∀ i j, ((a * z * a⁻¹.1) i j).natAbs ≤ N) ∧
        Algebra.adjoin ℚ ((·.map (↑)) '' S) = 𝔡.monodromyAlgebra (L.ρ ℚ) := by
  obtain ⟨a, a_mem, D, ⟨pos, -⟩, spans⟩ := h
  let S := 𝔡.smallMatrices N L.φ a
  have mem {S} {z : Matrix ι ι ℤ} (hz : z ∈ Submodule.span ℤ S) :
      z.map (↑) ∈ Algebra.adjoin ℚ ((·.map ((↑) : ℤ → ℚ)) '' S) :=
    Algebra.span_le_adjoin ℚ _ <| Submodule.span_subset_span ℤ ℚ _ <|
      Submodule.apply_mem_span_image_of_mem_span (Algebra.linearMap ℤ ℚ).mapMatrix hz
  refine ⟨a, a_mem, S, fun _ ↦ And.right, le_antisymm ?_ ?_⟩
  ·
    refine Algebra.adjoin_le (forall_mem_image.2 fun z hz ↦ ?_)
    simpa only [← range_comp'] using! mem hz.1
  ·
    refine Algebra.adjoin_le (range_subset_iff.2 fun i ↦ ?_)
    have multiple : D • L.φ (𝔡.monodromyQuotient i) ∈ Submodule.span ℤ S :=
      spans _ 1 one_ne_zero (by simpa using! Submodule.subset_span (mem_range_self i))
    replace multiple := mem multiple
    rwa [map_intCast_nsmul_eq_smul, ← Subalgebra.mem_toSubmodule,
      Submodule.smul_mem_iff _ (by positivity)] at multiple
theorem exists_spanSizeLE (h : 𝔡.HasSmallMonodromy L (σ s)) {θ : ι → Matrix ι ι ℤ}
    (hθ : ∀ k i j, (θ k i j).natAbs ≤ σ s) (card : Fintype.card (ι × ι) ≤ σ.dim s)
    {ad : (ι → ℚ) →ₗ[ℚ] Matrix ι ι ℚ}
    (ad_eq : ∀ z, ad z = ∑ k, z k • (θ k).map (↑))
    (mul_ad : ∀ a ∈ L.frames, ∀ z, a.1.map (↑) * ad z = ad (a • z) * a.1.map (↑)) :
    ∃ a ∈ L.frames, (a • (𝔡.monodromyAlgebra (L.ρ ℚ)).toSubmodule.comap ad).SpanSizeLE
      (σ (s + 12)) := by
  obtain ⟨a, mem, S, small, adjoin_eq⟩ := h.exists_adjoin_eq
  let 𝔄 := 𝔡.monodromyAlgebra (L.ρ ℚ)
  let g := GeneralLinearGroup.map (Int.castRingHom ℚ) a
  let e := MulSemiringAction.toAlgEquiv ℚ (Matrix ι ι ℚ) (ConjAct.toConjAct g)
  let S' := (a * · * a⁻¹.1) '' S
  let 𝔄' := Algebra.adjoin ℚ ((·.map ((↑) : ℤ → ℚ)) '' S')
  have framed : 𝔄' = 𝔄.map e.toAlgHom := by
    simp only [𝔄, 𝔄', ← adjoin_eq, AlgHom.map_adjoin, S', image_image, map_mul_intCast]
    rfl
  have image : a • 𝔄.toSubmodule.comap ad = 𝔄'.toSubmodule.comap ad := by
    ext z
    obtain ⟨z, rfl⟩ := MulAction.surjective a z
    have conj : e (ad z) = ad (a • z) := g.mul_inv_eq_iff_eq_mul.2 (mul_ad a mem z)
    calc _ ↔ ad z ∈ 𝔄 := (MulAction.injective a).mem_set_image (a := z)
      _ ↔ e (ad z) ∈ 𝔄' := framed ▸ e.injective.mem_set_image.symm
      _ ↔ _ := conj ▸ .rfl
  have rank_le : Fintype.card ι ≤ σ.dim s := (Nat.le_mul_self _).trans (by simpa using card)
  let W := 𝔄'.toSubmodule.map (vecEquiv ι ℚ).toLinearMap
  have W_small : W.SpanSizeLE (σ (s + 4)) :=
    (spanSizeLE_adjoin (forall_mem_image.2 small) rank_le).mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  let A : Matrix (ι × ι) ι ℤ := of fun i k => θ k i.2 i.1
  have A_le (i k) : (A i k).natAbs ≤ σ (s + 4) := (hθ k i.2 i.1).trans (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  have A_eq (z) : A.map (↑) *ᵥ z = vecEquiv ι ℚ (ad z) := by
    ext
    simp [A, ad_eq, vec, mulVec, dotProduct, mul_comm]
  have vectors : 𝔄'.toSubmodule.comap ad = W.comap (A.map (↑)).mulVecLin := by
    ext
    simp [W, A_eq, -vecEquiv_apply]
  refine ⟨a, mem, ?_⟩
  rw [image, vectors]
  exact W_small.comap (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) A_le
end PairChart.FamilyThroughPair.Degeneration.HasSmallMonodromy
namespace LevelLattice
variable (L : M.LevelLattice ι)
variable (y) in
def galoisSpan : Set (Matrix ι ι ℤ) := {z | ∀ ψ : Matrix ι ι ℤ →ₗ[ℤ] ℤ,
  (∀ (r : ℕ) [NeZero r] ⦃τ g⦄, L.IsConjugateMod r τ y (g⁻¹ • y) → (r : ℤ) ∣ ψ (L.φ g)) → ψ z = 0}
variable {L} in
theorem eq_of_mem_galoisSpan {z} (mem : z ∈ L.galoisSpan y) {F G : Module.End ℤ (Matrix ι ι ℤ)}
    (congruent : ∀ (r : ℕ) [NeZero r] ⦃τ g⦄, L.IsConjugateMod r τ y (g⁻¹ • y) →
      (F (L.φ g)).map ((↑) : ℤ → ZMod r) = (G (L.φ g)).map (↑)) : F z = G z :=
  Matrix.ext fun i j ↦ sub_eq_zero.1 <| mem (entryLinearMap ℤ ℤ i j ∘ₗ (F - G))
    fun r _ _ _ level ↦
      (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (have eqStep1 := congruent r level; congr(($eqStep1) i j)).symm
variable {L} in
theorem mulVec_mem_of_mem_galoisSpan {z} (mem : z ∈ L.galoisSpan y) {U : Submodule ℚ (ι → ℚ)} {x}
    (near : ∀ (r : ℕ) [NeZero r] ⦃τ g⦄, L.IsConjugateMod r τ y (g⁻¹ • y) →
      ∃ e, (↑) ∘ (L.φ g *ᵥ x + r • e) ∈ U) : (↑) ∘ (z *ᵥ x) ∈ U := by
  by_contra notMem
  obtain ⟨c, ne, orthogonal⟩ := Submodule.exists_int_dotProduct_ne_zero notMem
  have cast_eq (v) : (↑) ∘ c ⬝ᵥ (↑) ∘ v = ((c ⬝ᵥ v : ℤ) : ℚ) := by simp [dotProduct]
  let ψ : Matrix ι ι ℤ →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ c ∘ₗ (mulVecBilin ℤ ℤ).flip x
  have vanishes : c ⬝ᵥ z *ᵥ x = 0 := mem ψ fun r _ τ g level ↦ by
    obtain ⟨e, image⟩ := near r level
    have zero : c ⬝ᵥ (L.φ g *ᵥ x + r • e) = 0 := by
      rw [← Int.cast_eq_zero (α := ℚ), ← cast_eq, orthogonal _ image]
    exact ⟨-(c ⬝ᵥ e), by simpa [ψ, add_eq_zero_iff_eq_neg, -nsmul_eq_mul] using zero⟩
  simp [cast_eq, vanishes] at ne
variable (y N) in
inductive HasGaloisDegeneration : Prop
  | intro {x : Bool → Pt} {C : M.PairChart x} {d X Z : ℕ}
      {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
      (𝔡 : R.Degeneration) (start : x false = y) (small : 𝔡.HasSmallMonodromy L N)
      (spans : ∀ i, L.φ (𝔡.monodromyQuotient i) ∈ L.galoisSpan y) : HasGaloisDegeneration
variable {L} in
theorem HasGaloisDegeneration.mono (link : L.HasGaloisDegeneration y N) (hN : N ≤ N') :
    L.HasGaloisDegeneration y N' :=
  have ⟨𝔡, start, small, spans⟩ := link
  ⟨𝔡, start, small.mono hN, spans⟩
theorem monodromyQuotient_mem_galoisSpan {𝔡 : R.Degeneration} (small : 𝔡.HasSmallMonodromy L (σ s))
    (card : Fintype.card (ι × ι) ≤ σ.dim s) {m : ℕ} (large : σ (s + 20) < 2 ^ m) {Λ : ℕ → M.Cover}
    (level : ∀ j ⦃τ z z'⦄, (Λ j).IsConjugate τ z z' → L.IsConjugateMod (2 ^ j) τ z z')
    (often : ∃ᶠ j in atTop, ¬ IsSparse (σ s) (𝔡.ActsAsGaloisConjugation (Λ m) (Λ j))) (i) :
    L.φ (𝔡.monodromyQuotient i) ∈ L.galoisSpan (x false) := by
  intro ψ dvd
  let c (i) := L.φ (𝔡.monodromyQuotient i)
  let q : ℤ := 2 ^ m
  let z := ψ (q ^ Fintype.card ι • c i)
  suffices z = 0 by simpa [z, q, c, -zsmul_eq_mul] using this
  obtain ⟨j, often, lt : |z| < 2 ^ j⟩ := (often.and_eventually
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop |z|)).exists
  let n : ℤ := 2 ^ j
  let G := ((Λ j).galoisGroup (x false)).toSubmonoid.map L.φ
  let A := G.spanMod n
  let y' := 𝔡.partner R.basePoint
  obtain ⟨h, coset⟩ := (Λ j).exists_mul_mem_galoisGroup (x false) y'
  have group (g) (mem : g ∈ (Λ m).group) : (L.φ g).map ((↑) : ℤ → ZMod (2 ^ m)) = 1 :=
    L.map_eq_one fun z ↦ level _ (Cover.isConjugate_refl_smul mem z)
  have members (i) : q • L.φ h * c i ∈ A := fun χ hχ ↦ by
    let χ' := Algebra.linearMap ℤ ℤ_[2] ∘ₗ χ ∘ₗ .mulLeft ℤ (L.φ h)
    have acting (τ g) (conjugate : (Λ j).IsConjugate τ (x false) (g⁻¹ • y')) :
        2 ^ j ∣ χ' (L.φ g) :=
      (PadicInt.pow_p_dvd_int_iff ..).2 (hχ _ ⟨h * g, coset τ g conjugate, map_mul ..⟩)
    have inherited : 2 ^ j ∣ 2 ^ m * χ' (c i) :=
      small.dvd_of_not_isSparse card large group acting often i
    refine (PadicInt.pow_p_dvd_int_iff (p := 2) ..).1 ?_
    simpa [χ', q, -zsmul_eq_mul] using inherited
  have first : q • L.φ h ∈ A := by
    simpa [c, monodromyQuotient, ← map_mul, -zsmul_eq_mul] using members (0, 1)
  have multiple : (q • L.φ h).det • c i ∈ A.toSubmodule :=
    det_smul_mem (fun _ ↦ A.mul_mem first) (members i)
  have unit : IsUnit (L.φ h).det := (isUnit_iff_isUnit_det _).1 ((Group.isUnit h).map L.φ)
  rw [det_smul, mul_comm, mul_smul, Submodule.smul_mem_iff_of_isUnit _ unit] at multiple
  have divides : ∀ g ∈ G, n ∣ ψ g :=
    forall_mem_image.2 fun g ⟨τ, self⟩ ↦ mod_cast dvd _ (level j self)
  have n_dvd : n ∣ z := multiple ψ divides
  exact Int.eq_zero_of_abs_lt_dvd n_dvd lt
variable (b) in
structure SizeLE : Prop extends M.HasEquationsOfSize b where
  rank_le : Fintype.card ι ≤ b
  exists_isLatticeMetric (σ : GrowthScale) (s) : b ≤ σ.dim s →
    ∃ H, L.IsLatticeMetric H (σ s) (σ (s + 250))
  hasLevelCovers : M.HasLevelCovers L.IsConjugateMod b
variable {L} in
theorem SizeLE.exists_card_gluingBranches_mul_le (size : L.SizeLE b) (hd : d ≤ σ.dim r)
    (hX : X ≤ σ r) (ht : r + 23 + 5000 * b ^ 2 ≤ t)
    (unlinked : ¬ L.HasGaloisDegeneration (x false) (σ t)) {w : Fin d → ℕ}
    (hw : ∀ i, w i ≤ σ r) :
    ∃ (Λ Λ' : M.Cover) (le : ∀ 𝔮 : R.GenericMember, 𝔮.functionField Λ ≤ 𝔮.functionField Λ'),
      Λ.size ≤ σ (t + 50) ∧ (Λ'.N : ℕ) ≤ 2 ^ (b + b) ∧ ∀ 𝔮 (e) [NeZero e],
        (gluingBranches (le 𝔮) e w).card * σ (r + 13) ≤
          Module.finrank 𝓜.baseField (𝔮.functionField Λ) := by
  choose Λ Λ_size N_le level using size.hasLevelCovers
  obtain ⟨m, large, pow_le : 2 ^ m ≤ σ (t + 21)⟩ := σ.exists_lt_two_pow_le (t + 20)
  have le_sq : b ≤ b ^ 2 := Nat.le_self_pow two_ne_zero b
  have b_le : b ≤ σ.dim t := σ.le_dim_of_le_add_two (by omega)
  have power_le : (2 * 2 ^ m) ^ b ≤ σ (t + 50) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have sq_pos : 0 < b ^ 2 := pow_pos size.pos 2
  have card : Fintype.card (ι × ι) < 2 * b ^ 2 := by
    linarith [Fintype.card_prod ι ι, Nat.mul_le_mul size.rank_le size.rank_le]
  let u := r + 21 + 68 * (2 * b ^ 2)
  obtain ⟨H, metric : L.IsLatticeMetric H (σ (u + 10)) (σ (u + 260))⟩ :=
    size.exists_isLatticeMetric σ (u + 10) (σ.le_dim_of_le_add_two (by omega))
  have room : u + 260 + 50 * (2 * b ^ 2) ≤ t := by omega
  have card_le : Fintype.card (ι × ι) ≤ σ.dim t := σ.le_dim_of_le_add_two (by omega)
  have rare (𝔡 : R.Degeneration) (low : 𝔡.ExhaustionLE (σ (r + 21))) :
      ∀ᶠ j in atTop, IsSparse (σ t) (𝔡.ActsAsGaloisConjugation (Λ m) (Λ j)) := by
    by_contra! often
    have small : 𝔡.HasSmallMonodromy L (σ t) :=
      low.hasSmallMonodromy metric (hX := by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (hd := by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) card (ht := le_rfl)
        (hr := le_self_add) room
    have spans (i) : L.φ (𝔡.monodromyQuotient i) ∈ L.galoisSpan (x false) :=
      L.monodromyQuotient_mem_galoisSpan small card_le large level often i
    exact unlinked ⟨𝔡, rfl, small, spans⟩
  obtain ⟨j, few⟩ := R.exists_card_gluingBranches_mul_le hw hX rare
  have modulus_le : ((Λ m).N : ℕ) * (Λ j).N ≤ 2 ^ (b + b) := by grw [N_le, N_le, pow_add]
  refine ⟨_, _, (·.functionField_le_fiberProduct (Λ m) (Λ j)), (Λ_size m).trans power_le,
    modulus_le, fun 𝔮 e _ ↦ ?_⟩
  set n := (gluingBranches (𝔮.functionField_le_fiberProduct (Λ m) (Λ j)) e w).card
  set D := Module.finrank 𝓜.baseField (𝔮.functionField (Λ m))
  refine Nat.le_of_mul_le_mul_left ?_ (σ.one_le (r + 13))
  calc σ (r + 13) * (n * σ (r + 13)) ≤ n * σ t := by
        grw [mul_left_comm, σ.mul_self_le, σ.mono (by omega : r + 13 + 1 ≤ t)]
    _ ≤ (X + 1) * X * D := few 𝔮 e
    _ ≤ σ (r + 13) * D := Nat.mul_le_mul_right D (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
end LevelLattice
end UniformizedModel
end
end

-- Lib.Hermitian.Siegel.Holomorphic
section
open Matrix HermitianDatum Complex Topology
open scoped Matrix.Norms.Operator
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
open SiegelSpace in
theorem HermitianDatum.IsPolarizedRep.isHolomorphic_entry {n : ℕ} {D : HermitianDatum n} {ρ}
    {B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (h : D.IsPolarizedRep ρ B) {τ : (Fin n → ℝ) → SiegelSpace ι}
    (eq : ∀ y ∈ D.domain, (τ y).complexStructure = (-2 : ℝ) • ρ y) (a b : ι) :
    D.IsHolomorphic fun y => (τ y).val a b := by
  refine .of_differentiableOn fun {_ β _} _ hβ z hz => DifferentiableAt.differentiableWithinAt ?_
  have analytic := hβ.analyticOnNhd z hz
  let L := LinearMap.mulRight ℝ (fromBlocks 0 0 1 0) ∘ₗ ((-2 : ℝ) • ρ)
  let Q (v) := L (β v) + fromBlocks 0 0 0 1
  let N (v) := (τ (β v)).realPeriodMatrix
  have Q_eq {v} (mem : β v ∈ D.domain) : Q v = (N v)⁻¹ := by
    simp [Q, L, N, inv_realPeriodMatrix, eq _ mem]
  have inverse : (fun v => (Q v)⁻¹) =ᶠ[𝓝 z] N :=
    (hβ.eventually_mem z hz).mono fun v mem => by simp [Q_eq mem, N]
  have unit : IsUnit (Q z) := by simp [Q_eq (hβ.mapsTo hz), N, isUnit_of_invertible]
  have hQ : AnalyticAt ℝ Q z := (L.analyticAt_comp analytic).add analyticAt_const
  have dL (w) : fderiv ℝ Q z w = L (fderiv ℝ β z w) := by
    refine Eq.trans ?_ (L.fderiv_comp_apply analytic w)
    exact DFunLike.congr_fun (fderiv_add_const _) w
  have dQ (w) : fderiv ℝ Q z (I • w) = (τ (β z)).complexStructure * fderiv ℝ Q z w := by
    simp [dL, L, h.map_fderiv_I_smul hβ hz, eq _ (hβ.mapsTo hz), mul_assoc]
  have hN : AnalyticAt ℝ N z := (hQ.matrix_inv unit).congr inverse
  have dN (w) : fderiv ℝ N z (I • w) = -J ι ℝ * fderiv ℝ N z w := by
    simp only [← inverse.fderiv_eq (𝕜 := ℝ), fderiv_matrix_inv hQ unit, inverse.eq_of_nhds]
    simp [dQ, N, ← mul_assoc, realPeriodMatrix_mul_complexStructure]
  have conjugate (w) :
      fderiv ℝ N z w (.inr a) (.inl b) = fderiv ℝ N z (I • w) (.inl a) (.inl b) := by
    simp [dN, J, Matrix.mul_apply, Matrix.one_apply]
  have entry (s) := (entryLinearMap ℝ ℝ s (.inl b)).toContinuousLinearMap.hasFDerivAt.comp z
    hN.differentiableAt.hasFDerivAt
  have holomorphic :
      DifferentiableAt ℂ (fun v => N v (.inl a) (.inl b) - I * N v (.inr a) (.inl b)) z :=
    (entry (.inl a)).differentiableAt_sub_I_mul (entry (.inr a)) conjugate
  have τ_eq (v) : (τ (β v)).val a b = I * (N v (.inl a) (.inl b) - I * N v (.inr a) (.inl b)) := by
    simp [N, realPeriodMatrix, imPart, Complex.ext_iff]
  simpa only [Function.comp_def, τ_eq] using holomorphic.const_mul I
namespace Siegel
open SiegelSpace
theorem mul_toMatrix_periodPoint (τ : SiegelSpace ι) :
    (2 : ℝ) • -J ι ℝ * toMatrix (periodPoint τ) = τ.polarizationForm := by
  simp [toMatrix_periodPoint, polarizationForm]
theorem isPolarizedRep_toMatrix : (datum ι).IsPolarizedRep toMatrix ((2 : ℝ) • -J ι ℝ) where
  map_lie := toMatrix_lie
  skew x := by simp [mem_sp_iff.1 (toMatrix_mem_sp x)]
  mul_self := by
    simpa only [← range_periodPoint, Set.forall_mem_range] using toMatrix_periodPoint_mul_self
  posDef := by
    simpa only [← range_periodPoint, Set.forall_mem_range, mul_toMatrix_periodPoint] using
      posDef_polarizationForm
theorem analyticAt_periodPoint (τ : SiegelSpace ι) :
    AnalyticAt ℝ (periodPoint ∘ coord.invFun) τ.coord := by
  let N (c : Sym2 ι → ℂ) := fromBlocks ((ofSym2 c).map im) 0 ((ofSym2 c).map re) (1 : Matrix ι ι ℝ)
  have part (l : ℂ →L[ℝ] ℝ) (s) : AnalyticAt ℝ (fun c ↦ l (c s)) τ.coord :=
    (l ∘L .proj (φ := fun _ ↦ ℂ) s).analyticAt _
  have hN : AnalyticAt ℝ N τ.coord := by
    simpa [analyticAt_matrix_iff, N, analyticAt_const] using
      And.intro (part imCLM s(·, ·)) (part reCLM s(·, ·))
  have conj : AnalyticAt ℝ (fun c ↦ -(2⁻¹ : ℝ) • ((N c)⁻¹ * (-J ι ℝ * N c))) τ.coord := by
    have := hN.matrix_inv (isUnit_of_invertible τ.realPeriodMatrix)
    fun_prop
  refine (ofMatrix.analyticAt_comp conj).congr ?_
  filter_upwards [isOpen_range_coord.mem_nhds ⟨τ, rfl⟩]
  rintro _ ⟨τ', rfl⟩
  have N_eq : N τ'.coord = τ'.realPeriodMatrix := rfl
  simp only [N_eq, ← realPeriodMatrix_mul_complexStructure]
  simp [periodPoint]
theorem complexStructure_periodMatrix {y : Fin (spDim ι) → ℝ} (hy : y ∈ (datum ι).domain) :
    (periodMatrix y).complexStructure = (-2 : ℝ) • toMatrix y := by
  conv_rhs => rw [← periodPoint_periodMatrix hy, toMatrix_periodPoint, smul_smul]
  norm_num
theorem isHolomorphic_periodMatrix (a b : ι) :
    (datum ι).IsHolomorphic fun y => (periodMatrix y).val a b :=
  isPolarizedRep_toMatrix.isHolomorphic_entry (fun _ => complexStructure_periodMatrix) a b
theorem isHolomorphic_coord_periodMatrix : ChartedSet.IsHolomorphic (datum ι).domain
    (datum ι).harishChandraCoord fun y => (periodMatrix y).coord :=
  ⟨fun hβ => .pi <| Sym2.ind fun a b => (isHolomorphic_periodMatrix a b).analyticOnNhd_comp hβ⟩
end Siegel
end
end
