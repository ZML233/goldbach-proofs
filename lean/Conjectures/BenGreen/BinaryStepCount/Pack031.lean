import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Topology.Algebra.Ring.Real
import Conjectures.BenGreen.BinaryStepCount.Pack021
import Conjectures.BenGreen.BinaryStepCount.Pack029

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/CovarianceWickPolynomial.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*}

 
noncomputable def covarianceWick (K : J → J → ℝ) (x : J → ℝ) : List J → ℝ
  | [] => 1
  | a :: L => x a * covarianceWick K x L -
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val)
termination_by L => L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

@[simp] theorem covarianceWick_nil (K : J → J → ℝ) (x : J → ℝ) :
    covarianceWick K x [] = 1 := by rw [covarianceWick]

theorem covarianceWick_cons (K : J → J → ℝ) (x : J → ℝ) (a : J) (L : List J) :
    covarianceWick K x (a :: L) = x a * covarianceWick K x L -
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val) := by
  rw [covarianceWick]

 
theorem coordinate_mul_covarianceWick (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (L : List J) :
    x a * covarianceWick K x L = covarianceWick K x (a :: L) +
      ∑ j : Fin L.length, K a (L.get j) * covarianceWick K x (L.eraseIdx j.val) := by
  rw [covarianceWick_cons]
  ring

end Green17.SymmetricChaos
end

-- Green17/WickMonomialExpansion.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J : Type*}

abbrev WickLinearCombination (J : Type*) := List (ℝ × List J)

noncomputable def wickLinearEval (K : J → J → ℝ) (x : J → ℝ)
    (terms : WickLinearCombination J) : ℝ :=
  (terms.map (fun t => t.1 * covarianceWick K x t.2)).sum

theorem wickLinearEval_append (K : J → J → ℝ) (x : J → ℝ)
    (L R : WickLinearCombination J) :
    wickLinearEval K x (L++R) = wickLinearEval K x L + wickLinearEval K x R := by
  simp [wickLinearEval]

noncomputable def wickMultiplicationTerms (K : J → J → ℝ) (a : J)
    (t : ℝ × List J) : WickLinearCombination J :=
  (t.1,a::t.2) :: List.ofFn (fun i : Fin t.2.length =>
    (t.1 * K a (t.2.get i), t.2.eraseIdx i.val))

theorem wickMultiplicationTerms_eval (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (t : ℝ × List J) :
    wickLinearEval K x (wickMultiplicationTerms K a t) =
      x a * (t.1 * covarianceWick K x t.2) := by
  rcases t with ⟨c,L⟩
  unfold wickLinearEval wickMultiplicationTerms
  simp only [List.map_cons, List.sum_cons, List.map_ofFn, List.sum_ofFn]
  rw [mul_left_comm (x a), coordinate_mul_covarianceWick, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    change (c * K a (L.get i)) * covarianceWick K x (L.eraseIdx i.val) = _
    exact mul_assoc _ _ _)

theorem wickMultiplyLinear_eval (K : J → J → ℝ) (x : J → ℝ)
    (a : J) (L : WickLinearCombination J) :
    wickLinearEval K x (L.flatMap (wickMultiplicationTerms K a)) =
      x a * wickLinearEval K x L := by
  induction L with
  | nil => simp [wickLinearEval]
  | cons t L ih =>
    rw [List.flatMap_cons, wickLinearEval_append, wickMultiplicationTerms_eval, ih]
    change _ = x a * (t.1 * covarianceWick K x t.2 + wickLinearEval K x L)
    rw [mul_add]

 
noncomputable def monomialWickExpansion (K : J → J → ℝ) : List J → WickLinearCombination J
  | [] => [(1, [])]
  | a::L => (monomialWickExpansion K L).flatMap (wickMultiplicationTerms K a)

theorem monomialWickExpansion_eval (K : J → J → ℝ) (x : J → ℝ) (L : List J) :
    wickLinearEval K x (monomialWickExpansion K L) = (L.map x).prod := by
  induction L with
  | nil => simp [monomialWickExpansion, wickLinearEval]
  | cons a L ih =>
    rw [monomialWickExpansion, wickMultiplyLinear_eval, ih, List.map_cons, List.prod_cons]

end Green17.SymmetricChaos
end

-- Green17/WickListOccurrences.lean
section
namespace Green17.SymmetricChaos

variable {J : Type*}

def wkErasePosition (L : List J) (j : Fin L.length)
    (k : Fin (L.eraseIdx j.val).length) : {i : Fin L.length // i ≠ j} :=
  let n := if k.val < j.val then k.val else k.val + 1
  have hlen : (L.eraseIdx j.val).length = L.length-1 := by
    rw [List.length_eraseIdx, ite_eq_left j.isLt]
  ⟨⟨n, by dsimp [n]; split <;> omega⟩, by
    intro h
    have he := congrArg Fin.val h
    dsimp [n] at he
    split at he <;> omega⟩

noncomputable def wkErasePositionEquiv (L : List J) (j : Fin L.length) :
    Fin (L.eraseIdx j.val).length ≃ {i : Fin L.length // i ≠ j} :=
  Equiv.ofBijective (wkErasePosition L j) ⟨by
    intro k l h
    have he : (if k.val < j.val then k.val else k.val+1) =
        (if l.val < j.val then l.val else l.val+1) :=
      congrArg (fun x : {i : Fin L.length // i ≠ j} => x.val.val) h
    apply Fin.ext
    split at he <;> split at he <;> omega, by
    intro i
    have hneq : i.val.val ≠ j.val := fun h => i.property (Fin.ext h)
    have hlen : (L.eraseIdx j.val).length = L.length - 1 := by
      rw [List.length_eraseIdx, ite_eq_left j.isLt]
    let k := if i.val.val < j.val then i.val.val else i.val.val-1
    have hk : k < (L.eraseIdx j.val).length := by
      rw [hlen]
      dsimp [k]
      have h := i.val.isLt
      split <;> omega
    refine ⟨⟨k,hk⟩, Subtype.ext (Fin.ext ?_)⟩
    change (if k < j.val then k else k+1) = i.val.val
    by_cases h : i.val.val < j.val
    · simp only [k, if_pos h]
    · have h' : ¬ i.val.val-1 < j.val := by omega
      simp only [k, if_neg h, if_neg h']
      omega⟩

theorem wkErasePosition_get (L : List J) (j : Fin L.length)
    (k : Fin (L.eraseIdx j.val).length) :
    (L.eraseIdx j.val).get k = L.get (wkErasePositionEquiv L j k).val := by
  change (L.eraseIdx j.val)[k.val] = L[(wkErasePosition L j k).val.val]
  by_cases h : k.val < j.val
  · rw [List.getElem_eraseIdx_of_lt k.isLt h]
    have hval : (wkErasePosition L j k).val.val = k.val := if_pos h
    exact congrArg (fun i : Fin L.length => L.get i) (Fin.ext hval.symm)
  · rw [List.getElem_eraseIdx_of_ge k.isLt (Nat.le_of_not_gt h)]
    have hval : (wkErasePosition L j k).val.val = k.val+1 := if_neg h
    exact congrArg (fun i : Fin L.length => L.get i) (Fin.ext hval.symm)

end Green17.SymmetricChaos
end

-- Green17/WickPolynomialContinuity.lean
section
namespace Green17.SymmetricChaos

variable {J E : Type*} [TopologicalSpace E]

theorem continuous_covarianceWick_comp (K : J → J → ℝ) (z : E → J → ℝ)
    (hz : ∀ j, Continuous fun x => z x j) (L : List J) :
    Continuous fun x => covarianceWick K (z x) L := by
  match L with
  | [] => simpa only [covarianceWick_nil] using (continuous_const : Continuous (fun _ : E => (1:ℝ)))
  | a::L =>
    simp only [covarianceWick_cons]
    exact ((hz a).mul (continuous_covarianceWick_comp K z hz L)).sub
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        (continuous_covarianceWick_comp K z hz (L.eraseIdx j.val)))
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

theorem continuous_wickLinearEval_comp (K : J → J → ℝ) (z : E → J → ℝ)
    (hz : ∀ j, Continuous fun x => z x j) (L : WickLinearCombination J) :
    Continuous fun x => wickLinearEval K (z x) L := by
  induction L with
  | nil => simpa [wickLinearEval] using (continuous_const : Continuous (fun _ : E => (0:ℝ)))
  | cons t L ih =>
    change Continuous (fun x => t.1 * covarianceWick K (z x) t.2 + wickLinearEval K (z x) L)
    exact (continuous_const.mul (continuous_covarianceWick_comp K z hz t.2)).add ih

end Green17.SymmetricChaos
end

-- Green17/UniformGradedProduct.lean
section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gradedProduct_eval_mul_ae {D E : ℕ}
    {A : (i : Fin D) → (Fin i.val → ι) → ℝ}
    {B : (j : Fin E) → (Fin j.val → ι) → ℝ}
    (ha : ∀ i, Symmetric (A i)) (hb : ∀ j, Symmetric (B j)) :
    (gradedProduct A B : (ι → ℝ) → ℝ) =ᵐ[std ι]
      fun x => (gradedChaos A : (ι → ℝ) → ℝ) x * (gradedChaos B : (ι → ℝ) → ℝ) x := by
  filter_upwards [gradedProduct_ae ha hb, gradedChaos_coefficients_ae A, gradedChaos_coefficients_ae B]
    with x hp hA hB
  rw [hp,hA,hB]

section Varying
variable {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem UniformlyGraded.exists_mul {F G : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hG : UniformlyGraded ιs G) :
    ∃ H : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs H ∧
      ∀ i, (H i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
        fun x => (F i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x := by
  obtain ⟨D,A,hS,hA⟩ := hF
  obtain ⟨E,B,hT,hB⟩ := hG
  refine ⟨fun i => gradedProduct (A i) (B i), ⟨D+E,
    fun i => gradedMultiplyArrays (A i) (B i), fun i => gradedMultiplyArrays_symmetric (A i) (B i),
    fun i => gradedMultiplyArrays_eval (A i) (B i)⟩, fun i => ?_⟩
  rw [← hA i, ← hB i]
  exact gradedProduct_eval_mul_ae (hS i) (hT i)

 
theorem UniformlyGraded.tendsto_mul_error {F F' G H H' : ∀ i : I, (ιs i → ℝ) →₂[std (ιs i)] ℝ}
    (hF : UniformlyGraded ιs F) (hF' : UniformlyGraded ιs F') (hG : UniformlyGraded ιs G)
    {l : Filter I}
    (h : Tendsto (fun i => ‖F i-F' i‖) l (𝓝 0))
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ᶠ i in l, ‖G i‖ ≤ C)
    (hH : ∀ i, (H i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (F i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x)
    (hH' : ∀ i, (H' i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (F' i : (ιs i → ℝ) → ℝ) x * (G i : (ιs i → ℝ) → ℝ) x) :
    Tendsto (fun i => ‖H i-H' i‖) l (𝓝 0) := by
  obtain ⟨D,A,_,hA⟩ := hF
  obtain ⟨D',A',_,hA'⟩ := hF'
  obtain ⟨E,B,hS,hEB⟩ := hG
  let P := fun i => gradePad (E := max D D') (A i)
  let P' := fun i => gradePad (E := max D D') (A' i)
  have hp (i : I) : gradedChaos (P i) = F i :=
    (gradePad_eval (le_max_left _ _) (A i)).trans (hA i)
  have hp' (i : I) : gradedChaos (P' i) = F' i :=
    (gradePad_eval (le_max_right _ _) (A' i)).trans (hA' i)
  have hP (i : I) : H i = gradedProduct (P i) (B i) := by
    apply Lp.ext
    refine (hH i).trans ?_
    rw [← hp i, ← hEB i]
    exact (gradedProduct_eval_mul_ae (gradePad_symm (A i)) (hS i)).symm
  have hP' (i : I) : H' i = gradedProduct (P' i) (B i) := by
    apply Lp.ext
    refine (hH' i).trans ?_
    rw [← hp' i, ← hEB i]
    exact (gradedProduct_eval_mul_ae (gradePad_symm (A' i)) (hS i)).symm
  simp_rw [hP,hP']
  exact tendsto_gradedProduct_sub_left P P' B
    (fun i => gradePad_symm (A i)) (fun i => gradePad_symm (A' i)) hS
    (by simpa only [hp,hp'] using h) hC (by simpa only [hEB] using hB)

end Varying

end Green17.SymmetricChaos
end

-- Green17/CanonicalWickOperations.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {ι J : Type*} {d e q : ℕ} [Fintype J]

def wickFreshDegrees (d : ℕ) (D : J → ℕ) : Unit ⊕ J → ℕ :=
  Sum.elim (fun _ => d) D

def wickFreshArrays (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    (j : Unit ⊕ J) → (Fin (wickFreshDegrees d D j) → ι) → ℝ
  | .inl _ => A
  | .inr j => B j

noncomputable def wickFreshEnumeration (tag : Fin e → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) :
    (j : Unit ⊕ J) → Fin (wickFreshDegrees d D j) ≃
      {x : Fin (d+e) // freshTag tag x = j}
  | .inl () => freshFiber tag
  | .inr j => (enum j).trans (retainedFiber tag j)

theorem wickFreshFactors_eq (tag : Fin e → J) (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    freshFactors tag A (fun j z => B j (z ∘ enum j)) =
      fun j z => wickFreshArrays A D B j (z ∘ wickFreshEnumeration tag D enum j) := by
  funext j z
  rcases j with ⟨⟩ | j
  · rfl
  · rfl

theorem chaosL2_append_eq_canonicalFresh [Fintype ι] [DecidableEq ι]
    (tag : Fin e → J) (A : (Fin d → ι) → ℝ) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (B : ∀ j, (Fin (D j) → ι) → ℝ) :
    chaosL2 (appendTensor A (literalTensorOfArrays tag D enum B)) =
      canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays A D B) := by
  unfold literalTensorOfArrays
  rw [appendTensor_eq_labeledFresh, wickFreshFactors_eq]
  exact chaosL2_literalTensor_eq_canonical (freshTag tag) (wickFreshDegrees d D)
    (wickFreshEnumeration tag D enum) (wickFreshArrays A D B)

variable [DecidableEq J]

noncomputable def wickResidualEnumeration (tag : Fin (q+d) → J)
    (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (j : EqualGrade tag)
    (k : {k // k ≠ j.val}) : Fin (D k.val) ≃ {v // residualTag tag j v = k} :=
  (enum k.val).trans (residualFiber tag j k)

theorem chaosL2_free_eq_canonicalResidual [Fintype ι] [DecidableEq ι]
    (tag : Fin (q+d) → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (B : ∀ j, (Fin (D j) → ι) → ℝ) (j : EqualGrade tag) :
    chaosL2 (freeFactor tag (fun k z => B k (z ∘ enum k)) j) =
      canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
        (fun k => B k.val) := by
  have hf : freeFactor tag (fun k z => B k (z ∘ enum k)) j =
      literalTensorOfArrays (residualTag tag j) (fun k => D k.val)
        (wickResidualEnumeration tag D enum j) (fun k => B k.val) := by
    funext v
    rw [freeFactor_eq_labeledResidual]
    rfl
  rw [hf, chaosL2_literalTensor_eq_canonical]

theorem oldDegree_eq_matched (tag : Fin (q+d) → J) (D : J → ℕ)
    (enum : ∀ j, Fin (D j) ≃ {x // tag x = j}) (j : EqualGrade tag) :
    D j.val = d := by
  simpa only [Fintype.card_fin, j.property] using Fintype.card_congr (enum j.val)

theorem norm_canonicalWickL2_le [Fintype ι] [DecidableEq ι] (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (C : J → ℝ)
    (hC : ∀ j, wordNorm (A j) ≤ C j) :
    ‖canonicalWickL2 D A‖ ≤ Real.sqrt ((WickTotalSlots D).factorial : ℝ) * ∏ j, C j := by
  apply (norm_chaosL2_le _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  change arrayNorm (literalTensorOfArrays (canonicalWickTag D) D (canonicalWickFiber D) A) ≤ _
  unfold literalTensorOfArrays
  rw [arrayNorm_labeledTensor]
  apply Finset.prod_le_prod₀
  · exact fun j _ => Real.sqrt_nonneg _
  · intro j _
    rw [arrayNorm_relabel (canonicalWickFiber D j)]
    exact hC j

end Green17.SymmetricChaos
end

-- Green17/CanonicalWickRelabel.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J K ι : Type*} [Fintype J] [Fintype K] [Fintype ι] [DecidableEq ι]

 
theorem canonicalWickL2_equiv (e : J ≃ K) (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    canonicalWickL2 D A = canonicalWickL2 (fun k => D (e.symm k)) (fun k => A (e.symm k)) := by
  let tag := canonicalWickTag D
  let t : Fin (WickTotalSlots D) → K := fun x => e (tag x)
  let f (k : K) : {x // tag x = e.symm k} ≃ {x // t x = k} :=
    (Equiv.refl _).subtypeEquiv (fun x => by
      change tag x = e.symm k ↔ e (tag x) = k
      exact ⟨fun h => by rw [h,e.apply_symm_apply], fun h => e.injective (h.trans (e.apply_symm_apply k).symm)⟩)
  let enum (k : K) : Fin (D (e.symm k)) ≃ {x // t x=k} :=
    (canonicalWickFiber D (e.symm k)).trans (f k)
  have h : canonicalWickArray D A =
      literalTensorOfArrays t (fun k => D (e.symm k)) enum (fun k => A (e.symm k)) := by
    funext z
    unfold canonicalWickArray literalTensorOfArrays labeledTensor
    apply Fintype.prod_equiv e
    intro j
    have hk : e.symm (e j) = j := e.symm_apply_apply j
    change A j (fun p => z (canonicalWickFiber D j p).val) =
      A (e.symm (e j)) (fun p => z (canonicalWickFiber D (e.symm (e j)) p).val)
    rw [hk]
  unfold canonicalWickL2 at ⊢
  rw [h]
  exact chaosL2_literalTensor_eq_canonical t _ enum _

end Green17.SymmetricChaos
end

-- Green17/ExactLinearWickStep.lean
section
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {J ι : Type*} [Fintype J] [DecidableEq J] {q : ℕ}

theorem all_linear_unmatched_empty (tag : Fin (q+1) → J)
    (hcard : ∀ j, Fintype.card {x // tag x = j} = 1) :
    unmatchedPerms (reloc tag) = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro σ hσ
  let t := finSumFinEquiv (Sum.inr (0 : Fin 1) : Fin q ⊕ Fin 1)
  let u := σ.symm t
  let j : EqualGrade tag := ⟨tag u, hcard (tag u)⟩
  have hu : suffixSlot (q := q) (r := 1) (σ u) := by
    change suffixSlot (σ (σ.symm t))
    rw [Equiv.apply_symm_apply]
    exact suffixSlot_inr _
  have hj : WholeCut (reloc tag j) σ := by
    intro x
    rw [← reloc_iff tag j x]
    constructor
    · intro h
      haveI : Subsingleton {y // tag y = j.val} :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard j.val])
      have he : (⟨x,h⟩ : {y // tag y = j.val}) = ⟨u,rfl⟩ := Subsingleton.elim _ _
      have hxu : x = u := congrArg Subtype.val he
      subst x
      exact hu
    · intro h
      haveI : Subsingleton {y : Fin (q+1) // suffixSlot (q := q) (r := 1) y} :=
        Fintype.card_le_one_iff_subsingleton.mp (by
          have he := Fintype.card_congr (suffixEquiv (q := q) (r := 1))
          rw [Fintype.card_fin] at he
          omega)
      have he : (⟨σ x,h⟩ : {y : Fin (q+1) // suffixSlot y}) = ⟨σ u,hu⟩ :=
        Subsingleton.elim _ _
      have hxu := σ.injective (congrArg Subtype.val he)
      rw [hxu]
  exact (Finset.mem_filter.mp hσ).2 ⟨j,hj⟩

theorem symmetric_degree_one (A : (Fin 1 → ι) → ℝ) : Symmetric A := by
  intro u σ
  apply congrArg A
  funext i
  exact congrArg u (Subsingleton.elim _ _)

 
theorem linear_wick_step_exact [Fintype ι] [DecidableEq ι]
    (tag : Fin (q+1) → J) (hcard : ∀ j, Fintype.card {x // tag x = j} = 1)
    (A : (Fin 1 → ι) → ℝ) (F : ∀ j, ({x // tag x = j} → ι) → ℝ) :
    (∑ r : Fin (min 1 (q+1)+1), productTermL2 A (symmetrize (labeledTensor tag F)) r) =
      chaosL2 (appendTensor A (labeledTensor tag F)) +
        wholeContributionL2 A (freeFactor tag F) (matchedFactor tag F) := by
  classical
  have huniv : (Finset.univ : Finset (Fin (min 1 (q+1)+1))) = {0, fullLeftOrder q 1} := by
    ext r
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    have h : r.val ≤ 1 := (Nat.lt_succ_iff.mp r.isLt).trans (min_le_left _ _)
    rcases (show r.val = 0 ∨ r.val = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have h0 : (0 : Fin (min 1 (q+1)+1)) ∉ ({fullLeftOrder q 1} : Finset _) := by
    intro h
    have hh := congrArg Fin.val (Finset.mem_singleton.mp h)
    simp [fullLeftOrder] at hh
  have h := productTerm_fullLeft_decompose (symmetric_degree_one A) (labeledTensor tag F)
    (reloc tag) (freeFactor tag F) (matchedFactor tag F) (fun h σ => reloc_disjoint (by decide) tag h σ)
    (fun j z => labeledTensor_reloc tag F j z)
  have hz : unmatchedContributionL2 A (labeledTensor tag F) (reloc tag) = 0 := by
    simp [unmatchedContributionL2, all_linear_unmatched_empty tag hcard]
  rw [hz, zero_add] at h
  conv_lhs => rw [huniv, Finset.sum_insert h0, Finset.sum_singleton, productTerm_zero]
  rw [h, chaosL2_appendTensor_symmetrize_right]

end Green17.SymmetricChaos
end

-- Green17/CanonicalPrimitiveStep.lean
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {I J : Type*} [Fintype J] [DecidableEq J]
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

def transportGradeFamilies {d e : ℕ} (h : d=e)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)) :
    HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e) :=
  h ▸ A

theorem transportGradeFamilies_value {d e : ℕ} (h : d=e)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d)) (i : I) :
    ((transportGradeFamilies ιs h A).val i).val.ofLp =
      transportArray h (A.val i).val.ofLp := by
  subst e
  rfl

noncomputable def primitiveCovarianceEval {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) (i : I) : ℝ :=
  (d.factorial : ℝ) * ∑ w, (A.val i).val.ofLp w * (transportArray h (B.val i).val.ofLp) w

noncomputable def primitiveCovarianceLimit (U : Ultrafilter I) {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) : ℝ :=
  (d.factorial : ℝ) * ⟪HilbertUltra.familyClass _ U A,
    HilbertUltra.familyClass _ U (transportGradeFamilies ιs h B)⟫_ℝ

theorem primitiveCovarianceEval_tendsto (U : Ultrafilter I) {d e : ℕ} (h : e=d)
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) e)) :
    Tendsto (primitiveCovarianceEval ιs h A B) (U : Filter I)
      (𝓝 (primitiveCovarianceLimit ιs U h A B)) := by
  subst e
  exact tendsto_primitiveCovariance ιs U A B

 
theorem canonical_primitive_wick_step
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let a := fun i => (A.val i).val.ofLp
    let b := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d (q+d)+1), productTermL2 (a i)
          (symmetrize (literalTensorOfArrays tag D enum (b i))) r) -
        (canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays (a i) D (b i)) +
          ∑ j : EqualGrade tag, primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j)
            A (B j.val) i • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
              (fun k => b i k.val))‖) (U : Filter I) (𝓝 0) := by
  dsimp only
  have h := primitive_wick_step ιs U hd tag D enum A hA B hB
  convert h using 1
  funext i
  have hf : (fun j z => ((B j).val i).val.ofLp (z ∘ enum j)) =
      literalPrimitiveFactor ιs tag D enum B i := rfl
  rw [← chaosL2_append_eq_canonicalFresh tag _ D enum]
  have hwhole :
      wholeContributionL2 (A.val i).val.ofLp
        (freeFactor tag (literalPrimitiveFactor ιs tag D enum B i))
        (matchedFactor tag (literalPrimitiveFactor ιs tag D enum B i)) =
      ∑ j : EqualGrade tag, primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j)
        A (B j.val) i • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
          (fun k => ((B k.val).val i).val.ofLp) := by
    unfold wholeContributionL2
    apply Finset.sum_congr rfl
    intro j _
    rw [matchedFactor_literalPrimitive ιs tag D enum B i j (oldDegree_eq_matched tag D enum j)]
    rw [← hf, chaosL2_free_eq_canonicalResidual tag D enum]
    rfl
  rw [hwhole]
  rfl

end Green17.SymmetricChaos
end

-- Green17/CanonicalWickList.lean
section
open MeasureTheory
open scoped BigOperators
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J K ι : Type*} [Fintype ι] [DecidableEq ι]

theorem canonicalWickL2_degrees_congr [Fintype J] {D E : J → ℕ}
    (h : ∀ j, D j = E j) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (B : ∀ j, (Fin (E j) → ι) → ℝ) (hB : ∀ j, transportArray (h j) (A j) = B j) :
    canonicalWickL2 D A = canonicalWickL2 E B := by
  have heq : D=E := funext h
  subst E
  have hAB : A=B := funext (fun j => hB j)
  rw [hAB]

theorem canonicalWickL2_equiv_to [Fintype J] [Fintype K] (e : J ≃ K) (D : K → ℕ)
    (A : ∀ k, (Fin (D k) → ι) → ℝ) :
    canonicalWickL2 (fun j => D (e j)) (fun j => A (e j)) = canonicalWickL2 D A :=
  (canonicalWickL2_equiv e.symm D A).symm

def wickConsPositionEquiv {a : J} (L : List J) :
    Unit ⊕ Fin L.length ≃ Fin (a::L).length where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) (fun j => .inr j)
  left_inv x := by rcases x with ⟨⟩ | i <;> simp
  right_inv x := by refine Fin.cases ?_ (fun j => ?_) x <;> simp

noncomputable def canonicalListWickL2 (D : J → ℕ)
    (A : ∀ j, (Fin (D j) → ι) → ℝ) (L : List J) : (ι → ℝ) →₂[std ι] ℝ :=
  canonicalWickL2 (fun i : Fin L.length => D (L.get i)) (fun i => A (L.get i))

theorem canonicalListWick_cons (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (a : J) (L : List J) :
    canonicalWickL2 (wickFreshDegrees (D a) (fun i : Fin L.length => D (L.get i)))
      (wickFreshArrays (A a) _ (fun i => A (L.get i))) =
      canonicalListWickL2 D A (a::L) := by
  let e := wickConsPositionEquiv (a := a) L
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to e]
  apply canonicalWickL2_degrees_congr
  · rintro (⟨⟩|k) <;> rfl
  · rintro (⟨⟩|k) <;> rfl

theorem transportArray_label {D : J → ℕ} (A : ∀ j, (Fin (D j) → ι) → ℝ)
    {a b : J} (h : a=b) :
    transportArray (congrArg D h) (A a) = A b := by subst b; rfl

theorem canonicalListWick_erase (D : J → ℕ) (A : ∀ j, (Fin (D j) → ι) → ℝ)
    (L : List J) (j : Fin L.length) :
    canonicalWickL2 (fun k : {k : Fin L.length // k ≠ j} => D (L.get k.val))
      (fun k => A (L.get k.val)) =
      canonicalListWickL2 D A (L.eraseIdx j.val) := by
  let e := wkErasePositionEquiv L j
  unfold canonicalListWickL2
  rw [← canonicalWickL2_equiv_to e.symm]
  have hl (k : {k : Fin L.length // k ≠ j}) :
      L.get k.val = (L.eraseIdx j.val).get (e.symm k) := by
    have h := (wkErasePosition_get L j (e.symm k)).symm
    rw [show wkErasePositionEquiv L j (e.symm k) = k from e.apply_symm_apply k] at h
    exact h
  exact canonicalWickL2_degrees_congr (fun k => congrArg D (hl k)) _ _
    (fun k => transportArray_label A (hl k))

end Green17.SymmetricChaos
end

-- Green17/CanonicalPrimitiveLimitStep.lean
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {I J : Type*} [Fintype J] [DecidableEq J]
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

 
theorem canonical_primitive_wick_step_limit
    (U : Ultrafilter I) {q d : ℕ} (hd : 0 < d)
    (tag : Fin (q+d) → J) (D : J → ℕ) (enum : ∀ j, Fin (D j) ≃ {x // tag x = j})
    (A : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) d))
    (hA : HilbertUltra.familyClass _ U A ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U d))ᗮ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ) :
    let a := fun i => (A.val i).val.ofLp
    let b := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i =>
      ‖(∑ r : Fin (min d (q+d)+1), productTermL2 (a i)
          (symmetrize (literalTensorOfArrays tag D enum (b i))) r) -
        (canonicalWickL2 (wickFreshDegrees d D) (wickFreshArrays (a i) D (b i)) +
          ∑ j : EqualGrade tag, primitiveCovarianceLimit ιs U (oldDegree_eq_matched tag D enum j)
            A (B j.val) • canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
              (fun k => b i k.val))‖) (U : Filter I) (𝓝 0) := by
  dsimp only
  let c : EqualGrade tag → I → ℝ := fun j =>
    primitiveCovarianceEval ιs (oldDegree_eq_matched tag D enum j) A (B j.val)
  let L : EqualGrade tag → ℝ := fun j =>
    primitiveCovarianceLimit ιs U (oldDegree_eq_matched tag D enum j) A (B j.val)
  let R (i : I) (j : EqualGrade tag) :=
    canonicalWickL2 (fun k : {k // k ≠ j.val} => D k.val)
      (fun k => ((B k.val).val i).val.ofLp)
  choose C hC using (fun j => (B j).property)
  have hR (j : EqualGrade tag) :
      ∃ K : ℝ, ∀ i, ‖R i j‖ ≤ K := by
    refine ⟨Real.sqrt ((WickTotalSlots (fun k : {k // k ≠ j.val} => D k.val)).factorial : ℝ) *
      ∏ k : {k // k ≠ j.val}, C k.val, fun i => ?_⟩
    apply norm_canonicalWickL2_le
    intro k
    rw [wordNorm_eq_toLp_norm]
    exact hC k.val i
  have hsmall (j : EqualGrade tag) : Tendsto
      (fun i => ‖(c j i - L j) • R i j‖) (U : Filter I) (𝓝 0) := by
    obtain ⟨K,hK⟩ := hR j
    have hcv : Tendsto (c j) (U : Filter I) (𝓝 (L j)) :=
      primitiveCovarianceEval_tendsto ιs U (oldDegree_eq_matched tag D enum j) A (B j.val)
    have hu : Tendsto (fun i => ‖c j i - L j‖ * K) (U : Filter I) (𝓝 0) := by
      simpa only [sub_self, norm_zero, zero_mul] using ((hcv.sub_const (L j)).norm).mul_const K
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (Filter.Eventually.of_forall fun i => ?_) hu
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hK i) (norm_nonneg _)
  have hs : Tendsto (fun i => ∑ j, ‖(c j i - L j) • R i j‖) (U : Filter I) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hsmall j)
  have h := canonical_primitive_wick_step ιs U hd tag D enum A hA B hB
  have hh := h.add hs
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using hh)
  exact Filter.Eventually.of_forall fun i => by
    let X := ∑ r : Fin (min d (q+d)+1), productTermL2 (A.val i).val.ofLp
      (symmetrize (literalTensorOfArrays tag D enum (fun j => ((B j).val i).val.ofLp))) r
    let T := canonicalWickL2 (wickFreshDegrees d D)
      (wickFreshArrays (A.val i).val.ofLp D (fun j => ((B j).val i).val.ofLp))
    change ‖X - (T + ∑ j, L j • R i j)‖ ≤
      ‖X - (T + ∑ j, c j i • R i j)‖ + ∑ j, ‖(c j i - L j) • R i j‖
    have he : X - (T + ∑ j, L j • R i j) =
        (X - (T + ∑ j, c j i • R i j)) + ∑ j, (c j i - L j) • R i j := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)

end Green17.SymmetricChaos
end

-- Green17/PrimitiveListStep.lean
section
open Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos

variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

noncomputable def primitiveListCovariance (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a b : J) : ℝ :=
  if h : D b = D a then primitiveCovarianceLimit ιs U h (B a) (B b) else 0

theorem slot_degree_le_total (D : J → ℕ) (L : List J) {e : ℕ}
    (tag : Fin e → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) (j : Fin L.length) :
    D (L.get j) ≤ e := by
  have h := Fintype.card_le_of_injective (fun x => (enum j x).val)
    (fun _ _ h => (enum j).injective (Subtype.ext h))
  simpa only [Fintype.card_fin] using h

theorem primitiveListMatchedSum (U : Ultrafilter I) (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) {q : ℕ} (tag : Fin (q+D a) → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) (i : I) :
    (∑ j : EqualGrade tag, primitiveCovarianceLimit ιs U
        (oldDegree_eq_matched tag (fun k => D (L.get k)) enum j) (B a) (B (L.get j.val)) •
        canonicalWickL2 (fun k : {k : Fin L.length // k ≠ j.val} => D (L.get k.val))
          (fun k => ((B (L.get k.val)).val i).val.ofLp)) =
      ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
        canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (L.eraseIdx j.val) := by
  classical
  let V := fun j : Fin L.length =>
    primitiveListCovariance ιs U D B a (L.get j) •
      canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (L.eraseIdx j.val)
  have hf (j : Fin L.length) : Fintype.card {x // tag x = j} = D (L.get j) := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr (enum j)).symm
  calc
    _ = ∑ j : EqualGrade tag, V j.val := by
      apply Finset.sum_congr rfl
      intro j _
      rw [canonicalListWick_erase D (fun b => ((B b).val i).val.ofLp) L j.val]
      unfold V primitiveListCovariance
      rw [dite_eq_left (oldDegree_eq_matched tag (fun k => D (L.get k)) enum j)]
    _ = ∑ j, if Fintype.card {x // tag x = j} = D a then V j else 0 := by
      have h := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin L.length)))
        (p := fun j => Fintype.card {x // tag x = j} = D a) V
      simpa only [Finset.subtype_univ, Finset.sum_filter] using h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change (if _ then V j else 0) = V j
      by_cases hj : D (L.get j) = D a
      · rw [hf, ite_eq_left hj]
      · rw [hf, ite_eq_right hj]
        change 0 = primitiveListCovariance ιs U D B a (L.get j) • _
        unfold primitiveListCovariance
        rw [dite_eq_right hj, zero_smul]

 
theorem primitiveList_wick_step_layout
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (a : J) (L : List J) {e : ℕ} (tag : Fin e → Fin L.length)
    (enum : ∀ j, Fin (D (L.get j)) ≃ {x // tag x = j}) :
    let f := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i => ‖(∑ r : Fin (min (D a) e+1), productTermL2 (f i a)
      (symmetrize (literalTensorOfArrays tag (fun j => D (L.get j)) enum
        (fun j => f i (L.get j)))) r) -
      (canonicalListWickL2 D (f i) (a::L) +
        ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
          canonicalListWickL2 D (f i) (L.eraseIdx j.val))‖) (U : Filter I) (𝓝 0) := by
  classical
  dsimp only
  by_cases hs : e < D a
  · let T := fun i => literalTensorOfArrays tag (fun j => D (L.get j)) enum
      (fun j => ((B (L.get j)).val i).val.ofLp)
    choose C hC using (fun j : Fin L.length => (B (L.get j)).property)
    have hT : ∀ᶠ i in (U : Filter I), wordNorm (T i) ≤ ∏ j, C j := by
      filter_upwards with i
      change arrayNorm (T i) ≤ _
      unfold T literalTensorOfArrays
      rw [arrayNorm_labeledTensor]
      apply Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _)
      intro j _
      change arrayNorm (fun z => ((B (L.get j)).val i).val.ofLp (z ∘ enum j)) ≤ C j
      rw [arrayNorm_relabel (enum j)]
      change wordNorm ((B (L.get j)).val i).val.ofLp ≤ C j
      rw [wordNorm_eq_toLp_norm]
      exact hC j i
    have h := primitive_wick_step_shorter ιs U hs (B a) (hB a) T _ hT
    convert h using 1
    funext i
    have hc (j : Fin L.length) : primitiveListCovariance ιs U D B a (L.get j) = 0 := by
      have hh := slot_degree_le_total D L tag enum j
      unfold primitiveListCovariance
      rw [dite_eq_right (by omega)]
    simp only [hc, zero_smul, Finset.sum_const_zero, add_zero]
    unfold T
    rw [chaosL2_append_eq_canonicalFresh tag _ (fun j => D (L.get j)) enum,
      canonicalListWick_cons D (fun b => ((B b).val i).val.ofLp) a L]
  · obtain ⟨q,hq⟩ : ∃ q, e=q+D a := ⟨e-D a,by omega⟩
    subst e
    have h := canonical_primitive_wick_step_limit ιs U (hD a) tag (fun j => D (L.get j)) enum
      (B a) (hB a) (fun j => B (L.get j)) (fun j => hB (L.get j))
    convert h using 1
    funext i
    rw [primitiveListMatchedSum ιs U D B a L tag enum i]
    rw [canonicalListWick_cons D (fun b => ((B b).val i).val.ofLp) a L]

end Green17.SymmetricChaos
end

-- Green17/PrimitiveListProducts.lean
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem canonicalListWick_nil_ae (D : J → ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ∀ j, (Fin (D j) → ι) → ℝ) :
    (canonicalListWickL2 D A [] : (ι → ℝ) → ℝ) =ᵐ[std ι] fun _ => 1 := by
  let E : Fin (List.length ([] : List J)) → ℕ := fun i => D (([] : List J).get i)
  letI : IsEmpty (Σ j : Fin (List.length ([] : List J)), Fin (E j)) := ⟨fun j => Fin.elim0 j.1⟩
  have he : WickTotalSlots E = 0 := Fintype.card_eq_zero
  have hword : canonicalWickArray E (fun i => A (([] : List J).get i)) =
      fun _ => (1:ℝ) := by
    funext w
    simp [canonicalWickArray,literalTensorOfArrays,labeledTensor]
  have ha : (fun _ : Fin (WickTotalSlots E) → ι => (1:ℝ)) =
      transportArray he.symm (fun _ : Fin 0 → ι => (1:ℝ)) := by
    funext w
    rw [transportArray_apply_word]
  change (chaosL2 (canonicalWickArray E (fun i => A (([] : List J).get i))) : (ι → ℝ) → ℝ)
    =ᵐ[std ι] fun _ => 1
  rw [hword,ha,chaosL2_transport_array]
  exact chaosL2_zero_const 1

noncomputable def primitiveListProduct (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) (i : I) : (ιs i → ℝ) →₂[std (ιs i)] ℝ :=
  let E := fun j : Fin L.length => D (L.get j)
  let P := canonicalWickArray E (fun j => ((B (L.get j)).val i).val.ofLp)
  ∑ r : Fin (min (D a) (WickTotalSlots E) + 1),
    productTermL2 ((B a).val i).val.ofLp (symmetrize P) r

theorem primitiveListProduct_ae (D : J → ℕ)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (a : J) (L : List J) (i : I) :
    (primitiveListProduct ιs D B a L i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)]
      fun x => (canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L : (ιs i → ℝ) → ℝ) x *
        (chaosL2 ((B a).val i).val.ofLp : (ιs i → ℝ) → ℝ) x := by
  let E := fun j : Fin L.length => D (L.get j)
  let P := canonicalWickArray E (fun j => ((B (L.get j)).val i).val.ofLp)
  have h := productL2_ae ((B a).val i).property (symmetric_symmetrize P)
  refine h.trans ?_
  filter_upwards [chaosL2_coefficients_ae ((B a).val i).val.ofLp,
    chaosL2_coefficients_ae P] with x ha hp
  change chaos ((B a).val i).val.ofLp x * chaos (symmetrize P) x =
    (chaosL2 P : (ιs i → ℝ) → ℝ) x * (chaosL2 ((B a).val i).val.ofLp : (ιs i → ℝ) → ℝ) x
  rw [ha,hp,chaos_symmetrize,mul_comm]

theorem primitiveListProduct_step (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (a : J) (L : List J) :
    let f := fun i j => ((B j).val i).val.ofLp
    Tendsto (fun i => ‖primitiveListProduct ιs D B a L i -
      (canonicalListWickL2 D (f i) (a::L) +
        ∑ j : Fin L.length, primitiveListCovariance ιs U D B a (L.get j) •
          canonicalListWickL2 D (f i) (L.eraseIdx j.val))‖) (U : Filter I) (𝓝 0) :=
  primitiveList_wick_step_layout ιs U D hD B hB a L
    (canonicalWickTag (fun j : Fin L.length => D (L.get j)))
    (canonicalWickFiber (fun j : Fin L.length => D (L.get j)))

end Green17.SymmetricChaos
end

-- Green17/PrimitiveWickApproximation.lean
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*}
variable (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

 
theorem primitiveWickPolynomial_approx
    (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    ∃ F : (i : I) → (ιs i → ℝ) →₂[std (ιs i)] ℝ,
      UniformlyGraded ιs F ∧
      (∀ i, (F i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
        covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L) ∧
      Tendsto (fun i => ‖F i - canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) L‖)
        (U : Filter I) (𝓝 0) := by
  classical
  cases L with
  | nil =>
    let W := fun i : I => canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) []
    refine ⟨W, UniformlyGraded.single ιs _, fun i => ?_, ?_⟩
    · simp only [covarianceWick_nil]
      exact canonicalListWick_nil_ae D (ιs i) _
    · simp only [W, sub_self, norm_zero]
      exact tendsto_const_nhds
  | cons a L =>
    let K (j : Fin L.length) := primitiveListCovariance ιs U D B a (L.get j)
    let W (l : List J) (i : I) := canonicalListWickL2 D (fun j => ((B j).val i).val.ofLp) l
    let Z (i : I) := chaosL2 ((B a).val i).val.ofLp
    obtain ⟨F,hF,haeF,hlimF⟩ := primitiveWickPolynomial_approx U D hD B hB L
    have hdels (j : Fin L.length) := primitiveWickPolynomial_approx U D hD B hB
      (L.eraseIdx j.val)
    choose Fs hFs haeFs hlimFs using hdels
    have hZ : UniformlyGraded ιs Z := UniformlyGraded.single ιs _
    have hW : UniformlyGraded ιs (W L) := UniformlyGraded.single ιs _
    obtain ⟨P,hP,haeP⟩ := UniformlyGraded.exists_mul ιs hF hZ
    let Y := fun i => primitiveListProduct ιs D B a L i
    have hy (i : I) : (Y i : (ιs i → ℝ) → ℝ) =ᵐ[std (ιs i)] fun x =>
      (W L i : (ιs i → ℝ) → ℝ) x * (Z i : (ιs i → ℝ) → ℝ) x :=
      primitiveListProduct_ae ιs D B a L i
    obtain ⟨C,hC⟩ := (B a).property
    have hbound : ∀ᶠ i in (U : Filter I), ‖Z i‖ ≤ Real.sqrt ((D a).factorial : ℝ)*max C 0 :=
      Filter.Eventually.of_forall fun i => (norm_chaosL2_le _).trans
        (mul_le_mul_of_nonneg_left (by
          rw [wordNorm_eq_toLp_norm]
          exact (hC i).trans (le_max_left _ _)) (Real.sqrt_nonneg _))
    have hPY := UniformlyGraded.tendsto_mul_error ιs hF hW hZ hlimF
      (by positivity) hbound haeP hy
    have hrec := primitiveListProduct_step ιs U D hD B hB a L
    let Q := fun i => P i - ∑ j : Fin L.length, K j • Fs j i
    have hQ : UniformlyGraded ιs Q := by
      apply UniformlyGraded.sub ιs hP
      apply UniformlyGraded.finsetSum ιs Finset.univ
      intro j _
      exact UniformlyGraded.smul ιs (fun _ => K j) (hFs j)
    refine ⟨Q,hQ,?_,?_⟩
    · intro i
      let vf := fun x : ιs i → ℝ => fun j => chaos ((B j).val i).val.ofLp x
      have hs (j : Fin L.length) :
          ((K j • Fs j i : (ιs i → ℝ) →₂[std (ιs i)] ℝ) : (ιs i → ℝ) → ℝ)
            =ᵐ[std (ιs i)] fun x =>
              K j * covarianceWick (primitiveListCovariance ιs U D B) (vf x) (L.eraseIdx j.val) := by
        filter_upwards [Lp.coeFn_smul (K j) (Fs j i), haeFs j i] with x hz hx
        rw [hz, Pi.smul_apply, hx]
        rfl
      have ht := (Lp.coeFn_finsetSum Finset.univ (fun j : Fin L.length => K j • Fs j i)).trans
        (eventuallyEq_sum (fun j _ => hs j))
      filter_upwards [Lp.coeFn_sub (P i) (∑ j : Fin L.length, K j • Fs j i), ht,
        haeP i, haeF i, chaosL2_coefficients_ae ((B a).val i).val.ofLp]
        with x hsub hsum hp hf hz
      change ((P i - ∑ j : Fin L.length, K j • Fs j i : (ιs i → ℝ) →₂[std (ιs i)] ℝ) :
        (ιs i → ℝ) → ℝ) x = _
      rw [hsub, Pi.sub_apply, hp, hsum, hf, hz, covarianceWick_cons,
        Finset.sum_apply, mul_comm]
    · have hsmall (j : Fin L.length) : Tendsto
          (fun i => ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖) (U : Filter I) (𝓝 0) := by
        simpa only [norm_smul, norm_sub_rev, mul_zero, W] using
          (hlimFs j).const_mul ‖K j‖
      have hsum : Tendsto (fun i => ∑ j : Fin L.length,
        ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖) (U : Filter I) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _ => hsmall j)
      have htot := (hPY.add hrec).add hsum
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa only [zero_add] using htot)
      exact Filter.Eventually.of_forall fun i => by
        let S := ∑ j : Fin L.length, K j • W (L.eraseIdx j.val) i
        let R := ∑ j : Fin L.length, K j • (W (L.eraseIdx j.val) i - Fs j i)
        let G := W (a::L) i
        have he : Q i - G = ((P i - Y i) + (Y i - (G+S))) + R := by
          dsimp only [Q,S,R]
          simp only [smul_sub, Finset.sum_sub_distrib]
          abel
        change ‖Q i - G‖ ≤ (‖P i - Y i‖ + ‖Y i - (G+S)‖) +
          ∑ j : Fin L.length, ‖K j • (W (L.eraseIdx j.val) i - Fs j i)‖
        rw [he]
        exact (norm_add_le _ _).trans <| add_le_add (norm_add_le _ _) (norm_sum_le _ _)
termination_by L.length
decreasing_by
  all_goals simp only [List.length_cons, List.length_eraseIdx]
  all_goals first | omega | (split <;> omega)

end Green17.SymmetricChaos
end

-- Green17/PrimitiveWickMoments.lean
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

theorem norm_integral_std_L2_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) →₂[std ι] ℝ) :
    ‖∫ x, (f : (ι → ℝ) → ℝ) x ∂std ι‖ ≤ ‖f‖ := by
  let one : (ι → ℝ) →₂[std ι] ℝ := constChaosL2 1
  have hOne : ‖one‖ ≤ 1 := by
    refine (norm_chaosL2_le _).trans ?_
    change Real.sqrt ((Nat.factorial 0 : ℕ) : ℝ) * wordNorm (fun _ : Fin 0 → ι => (1:ℝ)) ≤ 1
    norm_num [wordNorm]
  have hinner : ⟪one, f⟫_ℝ = ∫ x, (f : (ι → ℝ) → ℝ) x ∂std ι := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [chaosL2_zero_const (ι := ι) 1] with x hx
    change ((f : (ι → ℝ) → ℝ) x) * (one : (ι → ℝ) → ℝ) x = _
    change (one : (ι → ℝ) → ℝ) x = 1 at hx
    rw [hx,mul_one]
  rw [← hinner]
  exact (norm_inner_le_norm _ _).trans (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hOne (norm_nonneg f))

variable {I J : Type*} (ιs : I → Type*)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

theorem primitiveWick_integrable (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) (i : I) :
    Integrable (fun x : ιs i → ℝ =>
      covarianceWick (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L) (std (ιs i)) := by
  letI : IsProbabilityMeasure (std (ιs i)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi
      (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
  obtain ⟨F,_,hae,_⟩ := primitiveWickPolynomial_approx ιs U D hD B hB L
  exact ((Lp.memLp (F i)).integrable (by norm_num)).congr (hae i)

theorem primitiveWick_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      covarianceWick (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i))
      (U : Filter I) (𝓝 (if L = [] then 1 else 0)) := by
  classical
  cases L with
  | nil =>
    have h (i : I) : (∫ x : ιs i → ℝ, (1:ℝ) ∂std (ιs i)) = 1 := by
      letI : IsProbabilityMeasure (std (ιs i)) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
      simp
    simpa only [covarianceWick_nil,h,ite_true] using
      (tendsto_const_nhds : Tendsto (fun _ : I => (1:ℝ)) (U : Filter I) (𝓝 1))
  | cons j L =>
    simp only [List.cons_ne_nil, ite_false]
    obtain ⟨F,_,hae,hlim⟩ := primitiveWickPolynomial_approx ιs U D hD B hB (j::L)
    apply tendsto_zero_iff_norm_tendsto_zero.2
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    exact Filter.Eventually.of_forall fun i => by
      letI : IsProbabilityMeasure (std (ιs i)) :=
        inferInstanceAs (IsProbabilityMeasure (Measure.pi
          (fun _ : ιs i => ProbabilityTheory.gaussianReal 0 1)))
      let W := canonicalListWickL2 D (fun b => ((B b).val i).val.ofLp) (j::L)
      have hzero : (∫ x, (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) = 0 :=
        canonicalWickL2_mean_nonempty _ _ ⟨0, hD j⟩
      have hdiff :
          (∫ x, ((F i - W : (ιs i → ℝ) →₂[std (ιs i)] ℝ) : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) =
          ∫ x, (F i : (ιs i → ℝ) → ℝ) x ∂std (ιs i) := by
        calc
          _ = ∫ x, (F i : (ιs i → ℝ) → ℝ) x - (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i) :=
            integral_congr_ae (Lp.coeFn_sub (F i) W)
          _ = (∫ x, (F i : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) -
              (∫ x, (W : (ιs i → ℝ) → ℝ) x ∂std (ιs i)) :=
            integral_sub ((Lp.memLp (F i)).integrable (by norm_num))
              ((Lp.memLp W).integrable (by norm_num))
          _ = _ := by rw [hzero,sub_zero]
      rw [← integral_congr_ae (hae i), ← hdiff]
      exact norm_integral_std_L2_le _

end Green17.SymmetricChaos
end

-- Green17/PrimitiveMonomialMoments.lean
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable {I J : Type*} (ιs : I → Type*)
variable [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]

 
noncomputable def wickFormalExpectation (terms : WickLinearCombination J) : ℝ := by
  classical
  exact (terms.map (fun t => t.1 * (if t.2 = [] then 1 else 0))).sum

noncomputable def covarianceMonomialMoment (K : J → J → ℝ) (L : List J) : ℝ :=
  wickFormalExpectation (monomialWickExpansion K L)

theorem primitiveWickLinear_integrable (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (terms : WickLinearCombination J) (i : I) :
    Integrable (fun x : ιs i → ℝ =>
      wickLinearEval (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) terms) (std (ιs i)) := by
  induction terms with
  | nil =>
    change Integrable (0 : (ιs i → ℝ) → ℝ) (std (ιs i))
    exact integrable_zero (ιs i → ℝ) ℝ (std (ιs i))
  | cons t L ih =>
    change Integrable ((fun x : ιs i → ℝ => t.1 * covarianceWick (primitiveListCovariance ιs U D B)
      (fun j => chaos ((B j).val i).val.ofLp x) t.2) +
      (fun x => wickLinearEval (primitiveListCovariance ιs U D B)
      (fun j => chaos ((B j).val i).val.ofLp x) L)) (std (ιs i))
    exact ((primitiveWick_integrable ιs U D hD B hB t.2 i).const_mul t.1).add ih

theorem primitiveWickLinear_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (terms : WickLinearCombination J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      wickLinearEval (primitiveListCovariance ιs U D B)
        (fun j => chaos ((B j).val i).val.ofLp x) terms ∂std (ιs i))
      (U : Filter I) (𝓝 (wickFormalExpectation terms)) := by
  classical
  induction terms with
  | nil =>
    simp only [wickLinearEval,List.map_nil,List.sum_nil,wickFormalExpectation,integral_zero]
    exact tendsto_const_nhds
  | cons t L ih =>
    have h (i : I) : (∫ x : ιs i → ℝ,
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) (t::L) ∂std (ιs i)) =
        t.1 * (∫ x : ιs i → ℝ, covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) t.2 ∂std (ιs i)) +
        ∫ x : ιs i → ℝ, wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i) := by
      change (∫ x : ιs i → ℝ, t.1 * covarianceWick (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) t.2 +
        wickLinearEval (primitiveListCovariance ιs U D B)
          (fun j => chaos ((B j).val i).val.ofLp x) L ∂std (ιs i)) = _
      rw [integral_add ((primitiveWick_integrable ιs U D hD B hB t.2 i).const_mul t.1)
          (primitiveWickLinear_integrable ιs U D hD B hB L i), integral_const_mul]
    simp_rw [h]
    exact ((primitiveWick_mean_limit ιs U D hD B hB t.2).const_mul t.1).add ih

 
theorem primitive_monomial_mean_limit (U : Ultrafilter I) (D : J → ℕ) (hD : ∀ j, 0 < D j)
    (B : ∀ j, HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) (D j)))
    (hB : ∀ j, HilbertUltra.familyClass _ U (B j) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U (D j)))ᗮ)
    (L : List J) :
    Tendsto (fun i => ∫ x : ιs i → ℝ,
      (L.map (fun j => chaos ((B j).val i).val.ofLp x)).prod ∂std (ιs i))
      (U : Filter I) (𝓝 (covarianceMonomialMoment (primitiveListCovariance ιs U D B) L)) := by
  have h := primitiveWickLinear_mean_limit ιs U D hD B hB
    (monomialWickExpansion (primitiveListCovariance ιs U D B) L)
  simpa only [monomialWickExpansion_eval, covarianceMonomialMoment] using h

end Green17.SymmetricChaos
end

-- Green17/LinearReferenceMoments.lean
section
open MeasureTheory Filter WithLp
open scoped BigOperators Topology InnerProductSpace
namespace Green17.SymmetricChaos
open HermiteProduct

variable {J ι : Type*} [Fintype ι] [DecidableEq ι]

 
theorem degree_one_is_primitive {I : Type*} (ιs : I → Type*) [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I)
    (B : HilbertUltra.boundedFamilies (fun i => symmetricGrade (ι := ιs i) 1)) :
    HilbertUltra.familyClass _ U B ∈
      (HilbertUltra.decomposables (lowerGradeGenerators ιs U 1))ᗮ := by
  have h : lowerGradeGenerators ιs U 1 = ∅ := by
    ext x
    constructor
    · rintro ⟨p,q,hpq,hp,hq,_⟩
      omega
    · simp
  rw [h,HilbertUltra.decomposables,Submodule.span_empty]
  have hclosed : IsClosed (↑(⊥ : Submodule ℝ (GradeLimit ιs U 1)) : Set (GradeLimit ιs U 1)) := by
    simpa only [Submodule.bot_coe] using (isClosed_singleton (x := (0 : GradeLimit ιs U 1)))
  rw [hclosed.submodule_topologicalClosure_eq]
  apply (Submodule.mem_orthogonal _ _).2
  intro y hy
  have hy0 : y = 0 := by simpa using hy
  subst y
  simp

noncomputable def constantLinearPrimitive (A : (Fin 1 → ι) → ℝ) :
    HilbertUltra.boundedFamilies (fun _ : Unit => symmetricGrade (ι := ι) 1) := by
  let a : symmetricGrade (ι := ι) 1 := ⟨toLp 2 A, symmetric_degree_one A⟩
  exact ⟨fun _ => a, ‖a‖, fun _ => le_rfl⟩

 
theorem linear_reference_moment (A : J → (Fin 1 → ι) → ℝ) (L : List J) :
    (∫ x, (L.map (fun j => chaos (A j) x)).prod ∂std ι) =
      covarianceMonomialMoment (fun a b => ∑ w, A a w * A b w) L := by
  let U : Ultrafilter Unit := pure ()
  let B := fun j => constantLinearPrimitive (A j)
  have hK (a b : J) :
      primitiveListCovariance (fun _ : Unit => ι) U (fun _ => 1) B a b =
        ∑ w, A a w * A b w := by
    unfold primitiveListCovariance
    rw [dite_eq_left rfl]
    have h := primitiveCovarianceEval_tendsto (fun _ : Unit => ι) U rfl (B a) (B b)
    change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at h
    rw [Ultrafilter.coe_pure] at h
    have hh := tendsto_nhds_unique h (tendsto_pure_nhds (primitiveCovarianceEval
      (fun _ : Unit => ι) rfl (B a) (B b)) ())
    rw [hh]
    change (Nat.factorial 1 : ℝ) * (∑ w, A a w * A b w) = _
    norm_num
  have h := primitive_monomial_mean_limit (fun _ : Unit => ι) U (fun _ : J => 1)
    (by exact fun _ => Nat.one_pos) B (fun j => degree_one_is_primitive _ U (B j)) L
  change Tendsto _ ((pure () : Ultrafilter Unit) : Filter Unit) _ at h
  rw [Ultrafilter.coe_pure] at h
  have h' := tendsto_nhds_unique h (tendsto_pure_nhds
    (fun _ : Unit => ∫ x, (L.map (fun j => chaos (A j) x)).prod ∂std ι) ())
  rw [← h']
  exact congrArg (fun K => covarianceMonomialMoment K L) (funext fun a => funext (hK a))

end Green17.SymmetricChaos
end
