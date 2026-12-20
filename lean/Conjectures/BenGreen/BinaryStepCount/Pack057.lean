import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Conjectures.BenGreen.BinaryStepCount.Pack012
import Conjectures.BenGreen.BinaryStepCount.Pack013
import Conjectures.BenGreen.BinaryStepCount.Pack014
import Conjectures.BenGreen.BinaryStepCount.Pack015
import Conjectures.BenGreen.BinaryStepCount.Pack043
import Conjectures.BenGreen.BinaryStepCount.Pack055
import Conjectures.BenGreen.BinaryStepCount.Pack056

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/MaskedGram.lean
section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [Fintype B]

 
def maskRows (p : A → Bool) (M : Matrix A B ℝ) : Matrix A B ℝ :=
  fun i j => if p i then M i j else 0

theorem gram_eq_mask_add_complement (p : A → Bool) (M : Matrix A B ℝ) :
    Mᵀ * M = (maskRows p M)ᵀ * maskRows p M +
      (maskRows (fun i => !p i) M)ᵀ * maskRows (fun i => !p i) M := by
  ext x y
  simp only [Matrix.add_apply,Matrix.mul_apply,Matrix.transpose_apply,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : p i <;> simp [maskRows,h]

 
theorem gram_sub_maskGram_posSemidef (p : A → Bool) (M : Matrix A B ℝ) :
    (Mᵀ * M - (maskRows p M)ᵀ * maskRows p M).PosSemidef := by
  rw [gram_eq_mask_add_complement p M,add_sub_cancel_left]
  let N := maskRows (fun i => !p i) M
  change (Nᵀ * N).PosSemidef
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self N

end Green17.SymmetricChaos
end

-- Green17/MatrixPSDEntryLimit.lean
section
open Matrix Filter
open scoped BigOperators Topology MatrixOrder
namespace Green17.SymmetricChaos

variable {I J : Type*} [Fintype J]

 
theorem matrix_posSemidef_of_entry_tendsto {L : Filter I} [L.NeBot]
    (M : I → Matrix J J ℝ) (G : Matrix J J ℝ)
    (hM : ∀ᶠ i in L, (M i).PosSemidef)
    (h : ∀ a b, Tendsto (fun i => M i a b) L (𝓝 (G a b))) : G.PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    change star (G b a) = G a b
    rw [star_trivial]
    have he : (fun i => M i a b) =ᶠ[L] (fun i => M i b a) := by
      filter_upwards [hM] with i hi
      have hh := congrArg (fun A : Matrix J J ℝ => A a b) hi.isHermitian
      simpa only [Matrix.conjTranspose_apply,star_trivial] using hh.symm
    exact tendsto_nhds_unique (h b a) ((h a b).congr' he)
  · intro x
    have ha : Tendsto (fun i => ∑ a, ∑ b, x a * (M i a b * x b)) L
        (𝓝 (∑ a, ∑ b, x a * (G a b * x b))) :=
      tendsto_finsetSum _ (fun a _ => tendsto_finsetSum _ (fun b _ =>
        ((h a b).mul_const (x b)).const_mul (x a)))
    have hb : ∀ᶠ i in L, 0 ≤ ∑ a, ∑ b, x a * (M i a b * x b) := by
      filter_upwards [hM] with i hi
      simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hi).2 x
    simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum] using ge_of_tendsto ha hb

end Green17.SymmetricChaos
end

-- Green17/MatrixPSDFibers.lean
section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.SymmetricChaos
variable {J K : Type*} [Fintype J] [Fintype K]

 
theorem matrix_posSemidef_of_fiberBlocks (w : J → K) (M : Matrix J J ℝ)
    (hz : ∀ a b, w a ≠ w b → M a b = 0)
    (h : ∀ k, (M.submatrix (fun a : {x // w x = k} => a.val)
      (fun a : {x // w x = k} => a.val)).PosSemidef) :
    M.PosSemidef := by
  classical
  let e := Equiv.sigmaFiberEquiv w
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext a b
    rw [Matrix.conjTranspose_apply,star_trivial]
    by_cases he : w a = w b
    · exact congrArg (fun N : Matrix {x // w x = w b} {x // w x = w b} ℝ =>
        N ⟨a,he⟩ ⟨b,rfl⟩) (h (w b)).isHermitian
    · rw [hz b a (Ne.symm he),hz a b he]
  · intro x
    simp only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum]
    have ha (a : J) : (∑ b, x a * (M a b * x b)) =
        ∑ b : {b // w b = w a}, x a * (M a b.val * x b.val) := by
      have hh := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset J))
        (p := fun b => w b = w a) (fun b => x a * (M a b * x b))
      rw [Finset.subtype_univ, Finset.sum_filter] at hh
      rw [hh]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases he : w b = w a
      · rw [if_pos he]
      · rw [if_neg he,hz a b (Ne.symm he),zero_mul,mul_zero]
    calc
      _ = ∑ a, ∑ b : {b // w b = w a}, x a * (M a b.val * x b.val) := Finset.sum_congr rfl (fun a _ => ha a)
      _ = ∑ a : Σ k, {b // w b = k}, ∑ b : {b // w b = a.1}, x a.2.val * (M a.2.val b.val * x b.val) := by
        apply Fintype.sum_equiv e.symm
        intro a
        rfl
      _ = ∑ k, ∑ a : {b // w b = k}, ∑ b : {b // w b = k}, x a.val * (M a.val b.val * x b.val) :=
        Fintype.sum_sigma _
      _ ≥ 0 := by
        apply Finset.sum_nonneg
        intro k _
        have hh := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (h k)).2
          (fun a : {b // w b = k} => x a.val)
        simpa only [star_trivial,Matrix.mulVec,dotProduct,Finset.mul_sum,Matrix.submatrix_apply] using hh

end Green17.SymmetricChaos
end

-- Green17/GaussianSharedRoleCompletion.lean
section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace Green17.SymmetricChaos

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
variable {J : Type*} (j₀ : J) (r : J → ℕ → ℕ)
variable (hK : ∀ j a b, K (r j a) (r j b) = K (r j₀ a) (r j₀ b))

noncomputable abbrev sharedRoleMarginal : Measure (ℕ → ℝ) :=
  (ν.map (coordinateRelabel (r j₀)) : Measure (ℕ → ℝ))

include hν hK in
theorem roleRelabel_measurePreserving (j : J) :
    MeasurePreserving (coordinateRelabel (r j)) (ν : Measure (ℕ → ℝ)) (sharedRoleMarginal ν j₀ r) := by
  refine ⟨measurable_coordinateRelabel (r j),?_⟩
  exact congrArg ProbabilityMeasure.toMeasure (gaussianCoordinateLaws_relabel_same ν K hν _ _ (hK j))

 
theorem exists_gaussian_sharedRole_completion
    (p : ℕ → ((ℕ → ℝ) →₂[sharedRoleMarginal ν j₀ r] ℝ))
    (q : J → ((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ))
    (h : ∀ j, Tendsto (fun n => Lp.compMeasurePreserving (coordinateRelabel (r j))
      (roleRelabel_measurePreserving ν K hν j₀ r hK j) (p n)) atTop (𝓝 (q j))) :
    ∃ P : (ℕ → ℝ) →₂[sharedRoleMarginal ν j₀ r] ℝ, Tendsto p atTop (𝓝 P) ∧
      ∀ j, q j = Lp.compMeasurePreserving (coordinateRelabel (r j))
        (roleRelabel_measurePreserving ν K hν j₀ r hK j) P :=
  exists_shared_role_L2_completion j₀ (fun j => coordinateRelabel (r j))
    (roleRelabel_measurePreserving ν K hν j₀ r hK) p q h

end Green17.SymmetricChaos
end

-- Green17/GaussianCoordinateSupport.lean
section
open MeasureTheory Filter
open scoped Topology
namespace Green17.SymmetricChaos

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)

theorem gaussianCoordinateL2_mem_range (Q : Set ℕ) (n : ℕ) (hn : n ∈ Q) :
    gaussianCoordinateL2 ν K hν n ∈ Set.range (wickRestrictLp Q (ν : Measure (ℕ → ℝ))) := by
  let u (x : Q → ℝ) := x ⟨n,hn⟩
  have hm : Measurable u := measurable_pi_apply _
  let q := wickRestrict Q
  have hq : Measurable q := (continuous_wickRestrict Q).measurable
  have hu : MemLp u 2 ((ν : Measure (ℕ → ℝ)).map q) :=
    (memLp_map_measure_iff hm.aestronglyMeasurable hq.aemeasurable).2
      (gaussianCoordinate_memLp ν K hν n)
  refine ⟨hu.toLp u,Lp.ext ?_⟩
  let mp : MeasurePreserving q (ν : Measure (ℕ → ℝ)) ((ν : Measure (ℕ → ℝ)).map q) := ⟨hq,rfl⟩
  exact (Lp.coeFn_compMeasurePreserving (hu.toLp u) mp).trans
    ((mp.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp).trans
      (gaussianCoordinateL2_ae ν K hν n).symm)

theorem wickRestrictLp_range_closed (Q : Set ℕ) (μ : Measure (ℕ → ℝ)) :
    IsClosed (Set.range (wickRestrictLp Q μ)) :=
  (wickRestrictLp Q μ).isometry.isClosedEmbedding.isClosed_range

end Green17.SymmetricChaos
end

-- Green17/TernaryDiagonalMask.lean
section
open Matrix MeasureTheory
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

def ternaryDiagonalRow (a : ternaryPhaseSupport) : Bool :=
  !(ternaryPhaseSupportEquiv.symm a).2

theorem ternaryDiagonal_mask_atom (j : Fin 3) (x : Fin 3) (b : Bool) (k : Fin 2) :
    maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) (ternaryPhaseSupportEquiv (x,b)) k =
      if b then 0 else Real.sqrt (1/6 : ℝ) * ternaryNoiseScore k.succ x := by
  have h : ternaryDiagonalRow (ternaryPhaseSupportEquiv (x,b)) = !b := by
    unfold ternaryDiagonalRow
    rw [Equiv.symm_apply_apply]
  unfold maskRows
  rw [h]
  cases b
  · simp only [Bool.not_false,ite_true,Bool.false_eq_true,ite_false,ternaryRoleGaussianMatrix]
    rw [ternaryPhaseProbability_atom]
    simp [ternaryPhaseSupportEquiv,ternaryRole]
  · simp

theorem ternaryDiagonal_mask_same (j l : Fin 3) :
    maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) =
      maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix l) := by
  ext a k
  obtain ⟨⟨x,b⟩,rfl⟩ := ternaryPhaseSupportEquiv.surjective a
  rw [ternaryDiagonal_mask_atom,ternaryDiagonal_mask_atom]

theorem ternaryDiagonal_mask_gram (j : Fin 3) :
    (maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j))ᵀ *
      maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j) =
      (1/2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  classical
  ext k m
  let P := maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j)
  change (∑ a : ternaryPhaseSupport, P a k * P a m) = _
  have hp : (∑ a : ternaryPhaseSupport, P a k * P a m) =
      ∑ b : TernaryAtom, P (ternaryPhaseSupportEquiv b) k * P (ternaryPhaseSupportEquiv b) m :=
    Fintype.sum_equiv ternaryPhaseSupportEquiv.symm _ _ (fun a => by rw [Equiv.apply_symm_apply])
  rw [hp,Fintype.sum_prod_type]
  have hs : (Real.sqrt (1/6 : ℝ))^2 = 1/6 := Real.sq_sqrt (by norm_num)
  have he : (∑ x : Fin 3, ∑ b : Bool, P (ternaryPhaseSupportEquiv (x,b)) k *
      P (ternaryPhaseSupportEquiv (x,b)) m) =
        (1/2 : ℝ) * ∑ x, ternaryNoiseWeight x * (ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp only [P,Fintype.sum_bool,ternaryDiagonal_mask_atom, if_true, Bool.false_eq_true,
      if_false,zero_mul,add_zero,zero_add,ternaryNoiseWeight]
    calc
      _ = (Real.sqrt (1/6 : ℝ))^2 * (ternaryNoiseScore k.succ x * ternaryNoiseScore m.succ x) := by ring
      _ = _ := by rw [hs]; ring
  rw [he,ternaryNoiseScore_orthogonal,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : k=m
  · subst m; simp
  · have h' : k.succ ≠ m.succ := fun hh => h (Fin.succ_injective _ hh)
    simp [h,h']

end Green17.PhaseHaar
end

-- Green17/TernaryDiagonalWordMask.lean
section
open Matrix
open scoped BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def wordMask {d : ℕ} (p : B → Bool) (u : Fin d → B) : Bool :=
  decide (∀ i, p (u i) = true)

theorem wordTensor_maskRows (M : Matrix B A ℝ) (p : B → Bool) (d : ℕ) :
    wordTensor (maskRows p M) d = maskRows (wordMask p) (wordTensor M d) := by
  classical
  ext u v
  by_cases h : ∀ i, p (u i) = true
  · simp [wordTensor,maskRows,wordMask,h]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    have hh : ¬ ∀ j, p (u j) = true := fun h => hi (h i)
    simp only [wordTensor,maskRows,wordMask,decide_eq_false hh,Bool.false_eq_true,ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem ternaryRoleSite_mask_diag (j : Fin 3) :
    maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j) =
      siteBlockLift (maskRows ternaryDiagonalRow (ternaryRoleGaussianMatrix j)) := by
  ext a b
  by_cases h : a.1=b.1 <;> cases hp : ternaryDiagonalRow a.2 <;>
    simp [maskRows,ternaryRoleSite,siteBlockLift,h,hp]

theorem ternaryRoleSite_mask_same (j l : Fin 3) :
    maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j) =
      maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S l) := by
  rw [ternaryRoleSite_mask_diag,ternaryRoleSite_mask_diag,ternaryDiagonal_mask_same]

theorem ternaryRoleSite_mask_gram (j : Fin 3) :
    let P := maskRows (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2) (ternaryRoleSite S j)
    Pᵀ * P = (1/2 : ℝ) • (1 : Matrix (S × Fin 2) (S × Fin 2) ℝ) := by
  dsimp only
  rw [ternaryRoleSite_mask_diag,siteBlockLift_transpose,← siteBlockLift_mul,
    ternaryDiagonal_mask_gram,siteBlockLift_smul,siteBlockLift_one]

noncomputable def ternaryDiagWord (S : Type*) [Fintype S] [DecidableEq S]
    (j : Fin 3) (d : ℕ) :
    Matrix (Fin d → S × ternaryPhaseSupport) (Fin d → S × Fin 2) ℝ :=
  maskRows (wordMask (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2))
    (wordTensor (ternaryRoleSite S j) d)

theorem ternaryDiagWord_same (j l : Fin 3) (d : ℕ) :
    ternaryDiagWord S j d = ternaryDiagWord S l d := by
  unfold ternaryDiagWord
  rw [← wordTensor_maskRows,← wordTensor_maskRows,ternaryRoleSite_mask_same]

theorem ternaryDiagWord_gram (j : Fin 3) (d : ℕ) :
    (ternaryDiagWord S j d)ᵀ * ternaryDiagWord S j d =
      ((1/2 : ℝ)^d) • (1 : Matrix (Fin d → S × Fin 2) (Fin d → S × Fin 2) ℝ) := by
  unfold ternaryDiagWord
  rw [← wordTensor_maskRows,wordTensor_transpose,← wordTensor_mul,
    ternaryRoleSite_mask_gram,wordTensor_smul,wordTensor_one]

end Green17.PhaseHaar
end

-- Green17/TernaryCommonGramFloor.lean
section
open Matrix
open scoped BigOperators MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {S J : Type*} [Fintype S] [DecidableEq S] [Fintype J]

noncomputable def ternaryRoleColumns (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    Matrix (Fin d → S × ternaryPhaseSupport) J ℝ :=
  fun u j => (wordTensor (ternaryRoleSite S (r j)) d *ᵥ (fun a => A a j)) u

theorem ternaryRoleColumns_mask_eq (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    maskRows (wordMask (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2))
      (ternaryRoleColumns d r A) = (ternaryDiagWord S 0 d)*A := by
  classical
  ext u j
  let p := wordMask (d := d) (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2)
  have h : (ternaryDiagWord S (r j) d) = ternaryDiagWord S 0 d := ternaryDiagWord_same (r j) 0 d
  calc
    _ = ((ternaryDiagWord S (r j) d)*A) u j := by
      unfold ternaryRoleColumns ternaryDiagWord
      by_cases hu : p u
      · simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,maskRows,p,hu]
      · simp [Matrix.mul_apply,maskRows,p,hu]
    _ = _ := by rw [h]

 
theorem ternaryRoleColumns_common_floor (d : ℕ) (r : J → Fin 3)
    (A : Matrix (Fin d → S × Fin 2) J ℝ) :
    ((ternaryRoleColumns d r A)ᵀ * ternaryRoleColumns d r A -
      ((1/2 : ℝ)^d) • (Aᵀ*A)).PosSemidef := by
  let p := wordMask (d := d) (fun a : S × ternaryPhaseSupport => ternaryDiagonalRow a.2)
  have hm := gram_sub_maskGram_posSemidef p (ternaryRoleColumns d r A)
  rw [ternaryRoleColumns_mask_eq] at hm
  have hg : ((ternaryDiagWord S 0 d)*A)ᵀ * ((ternaryDiagWord S 0 d)*A) =
      ((1/2 : ℝ)^d) • (Aᵀ*A) := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,←Matrix.mul_assoc (ternaryDiagWord S 0 d)ᵀ,
      ternaryDiagWord_gram,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul]
  rwa [hg] at hm

end Green17.PhaseHaar
end

-- Green17/TernaryLimitCommonFloor.lean
section
open Matrix WithLp Filter
open scoped Topology BigOperators InnerProductSpace MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type*} [Fintype J]

 
theorem ternaryLimitGram_common_floor (U : Ultrafilter ℕ) (d : ℕ)
    (r : J → Fin 3) (a : J → GradeFamilies (fun i => S i × Fin 2) d) :
    (Matrix.of (fun j k => ⟪gradeClass _ U d (ternaryRoleImage S (r j) (a j)),
                            gradeClass _ U d (ternaryRoleImage S (r k) (a k))⟫_ℝ) -
      ((1/2 : ℝ)^d) •
        (Matrix.of (fun j k => ⟪gradeClass _ U d (a j),gradeClass _ U d (a k)⟫_ℝ))).PosSemidef := by
  let A (i : ℕ) : Matrix (Fin d → S i × Fin 2) J ℝ :=
    fun x j => ((a j).val i).val.ofLp x
  let E (i : ℕ) := ternaryRoleColumns d r (A i)
  let M (i : ℕ) := (E i)ᵀ * E i - ((1/2 : ℝ)^d) • ((A i)ᵀ * A i)
  apply matrix_posSemidef_of_entry_tendsto (L := (U : Filter ℕ)) M _ (.of_forall fun i => ternaryRoleColumns_common_floor d r (A i))
  intro j k
  have h1 := HilbertUltra.tendsto_inner_familyClass _ U
    (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))
  have h2 := HilbertUltra.tendsto_inner_familyClass _ U (a j) (a k)
  have hE (i : ℕ) : ((E i)ᵀ * E i) j k =
      ⟪(ternaryRoleImage S (r j) (a j)).val i,(ternaryRoleImage S (r k) (a k)).val i⟫_ℝ := by
    change (∑ x, E i x j * E i x k) =
      inner ℝ ((ternaryRoleImage S (r j) (a j)).val i).val ((ternaryRoleImage S (r k) (a k)).val i).val
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply]
    rfl
  have hA (i : ℕ) : ((A i)ᵀ * A i) j k = ⟪(a j).val i,(a k).val i⟫_ℝ := by
    change (∑ x, A i x j * A i x k) = inner ℝ ((a j).val i).val ((a k).val i).val
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply,A]
  have hm (i : ℕ) : M i j k =
      ⟪(ternaryRoleImage S (r j) (a j)).val i,(ternaryRoleImage S (r k) (a k)).val i⟫_ℝ -
        ((1/2 : ℝ)^d) * ⟪(a j).val i,(a k).val i⟫_ℝ := by
    change ((E i)ᵀ * E i) j k - ((1/2 : ℝ)^d) * ((A i)ᵀ * A i) j k = _
    rw [hE,hA]
  simp only [hm]
  exact h1.sub (h2.const_mul _)

end Green17.PhaseHaar
end

-- Green17/TernaryPrimitiveCommonFloor.lean
section
open Filter Matrix
open scoped BigOperators MatrixOrder InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem primitivePairCovariance_same_grade {I : Type*} (ιs : I → Type*)
    [∀ i, Fintype (ιs i)] [∀ i, DecidableEq (ιs i)]
    (U : Ultrafilter I) (d : ℕ) (a b : GradeFamilies ιs d) :
    primitivePairCovariance ιs U a b =
      (d.factorial : ℝ) * ⟪gradeClass _ U d a,gradeClass _ U d b⟫_ℝ := by
  simp only [primitivePairCovariance,dite_eq_left rfl,primitiveCovarianceLimit]
  rfl

 
theorem ternaryPrimitiveCovariance_common_floor (U : Ultrafilter ℕ) (d : ℕ)
    (r : J → Fin 3) (a : J → GradeFamilies (fun i => S i × Fin 2) d)
    (c : ℝ) (hc : c ≤ (1/2 : ℝ)^d) :
    (Matrix.of (fun j k => primitivePairCovariance _ U
      (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))) -
      c • Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))).PosSemidef := by
  let G := Matrix.of (fun j k => primitivePairCovariance _ U
    (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k)))
  let Q := Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))
  let t := (1/2 : ℝ)^d
  have h1 : (G - t • Q).PosSemidef := by
    convert (ternaryLimitGram_common_floor S U d r a).smul
      (show 0 ≤ (d.factorial : ℝ) by positivity) using 1
    ext j k
    simp only [G,Q,t,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,
      primitivePairCovariance_same_grade]
    ring
  have hQ : Q.PosSemidef :=
    primitive_covariance_posSemidef (fun i => S i × Fin 2) U (fun _ : J => d) a
  have h2 := hQ.smul (sub_nonneg.mpr hc : 0 ≤ t-c)
  have he : G - t • Q + (t-c) • Q = G-c • Q := by ext; simp; ring
  exact he ▸ h1.add h2

end Green17.PhaseHaar
end

-- Green17/TernaryMixedGradeCommonFloor.lean
section
open Filter Matrix
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem ternaryRoleImage_transport {d e : ℕ} (h : d=e)
    (j : Fin 3) (a : GradeFamilies (fun i => S i × Fin 2) d) :
    transportGradeFamilies _ h (ternaryRoleImage S j a) =
      ternaryRoleImage S j (transportGradeFamilies _ h a) := by
  subst e
  rfl

 
theorem ternaryMixedGradeCovariance_common_floor (U : Ultrafilter ℕ) (D : ℕ)
    (g : J → Fin (D+1)) (r : J → Fin 3)
    (a : ∀ j, GradeFamilies (fun i => S i × Fin 2) (g j).val) :
    (Matrix.of (fun j k => primitivePairCovariance _ U
      (ternaryRoleImage S (r j) (a j)) (ternaryRoleImage S (r k) (a k))) -
      ((1/2 : ℝ)^D) • Matrix.of (fun j k => primitivePairCovariance _ U (a j) (a k))).PosSemidef := by
  apply matrix_posSemidef_of_fiberBlocks g
  · intro j k hjk
    have he : (g k).val ≠ (g j).val := fun h => hjk ((Fin.ext h).symm)
    simp [primitivePairCovariance,he]
  · intro d
    let T := {j : J // g j = d}
    let b (j : T) := transportGradeFamilies (fun i => S i × Fin 2) (congrArg Fin.val j.property) (a j.val)
    have hq : (1/2 : ℝ)^D ≤ (1/2 : ℝ)^d.val :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h := ternaryPrimitiveCovariance_common_floor S U d.val
      (fun j : T => r j.val) b ((1/2 : ℝ)^D) hq
    convert h using 1
    ext j k
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,Matrix.of_apply,Matrix.smul_apply]
    have he1 : primitivePairCovariance (fun i => S i × Fin 2) U (a j.val) (a k.val) =
        primitivePairCovariance (fun i => S i × Fin 2) U (b j) (b k) :=
      (primitivePairCovariance_transport _ U _ _ (congrArg Fin.val j.property) (congrArg Fin.val k.property)).symm
    have he2 : primitivePairCovariance (fun i => S i × ternaryPhaseSupport) U
        (ternaryRoleImage S (r j.val) (a j.val)) (ternaryRoleImage S (r k.val) (a k.val)) =
        primitivePairCovariance (fun i => S i × ternaryPhaseSupport) U
          (ternaryRoleImage S (r j.val) (b j)) (ternaryRoleImage S (r k.val) (b k)) := by
      have he := (primitivePairCovariance_transport (fun i => S i × ternaryPhaseSupport) U
        (ternaryRoleImage S (r j.val) (a j.val)) (ternaryRoleImage S (r k.val) (a k.val))
        (congrArg Fin.val j.property) (congrArg Fin.val k.property)).symm
      rw [ternaryRoleImage_transport,ternaryRoleImage_transport] at he
      exact he
    rw [he1,he2]

end Green17.PhaseHaar
end

-- Green17/NormalizedRolePrefixBasis.lean
section
open Filter WithLp
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop) (d : ℕ)

set_option maxHeartbeats 1200000 in
include hU in

 
theorem exists_normalizedRolePrefix_basis
    (v : ℕ → GradeLimit (fun i => S i × Fin 2) U d)
    (hv : ∀ n, v n ∈ rolePrimitiveSpace S U d) (m : ℕ) :
    ∃ (n : ℕ) (A : Fin n → GradeFamilies (fun i => S i × Fin 2) d),
      (∀ j, gradeClass _ U d (A j) ∈ ternaryRolePrefix S U d v m) ∧
      (∀ j, gradeClass _ U d (A j) ∈ rolePrimitiveSpace S U d) ∧
      (∀ j k, primitivePairCovariance _ U (A j) (A k) = if j=k then 1 else 0) ∧
      ∀ x ∈ ternaryRolePrefix S U d v m, ∃ c : Fin n → ℝ,
        x = ∑ j, c j • gradeClass _ U d (A j) := by
  let P := ternaryRolePrefix S U d v m
  letI : FiniteDimensional ℝ P := sixOrbitPrefix_finite (ternaryLimitRotation S U d) v m
  let n := Module.finrank ℝ P
  let b := stdOrthonormalBasis ℝ P
  let s := Real.sqrt (d.factorial : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs2 : s^2 = (d.factorial : ℝ) := Real.sq_sqrt (by positivity)
  have hsInv : (d.factorial : ℝ) * (s⁻¹*s⁻¹) = 1 := by
    rw [← hs2]
    field_simp
  have hb (j : Fin n) :
      ∃ B : GradeFamilies (fun i => S i × Fin 2) d, gradeClass _ U d B = (b j).val :=
    HilbertUltra.familyClass_surjective (ternaryRoleGrade S d) U hU ((b j).val)
  choose B hB using hb
  let A (j : Fin n) := s⁻¹ • B j
  have hA (j : Fin n) : gradeClass _ U d (A j) = s⁻¹ • (b j).val := by
    have h := map_smul (HilbertUltra.familyClassLinear (ternaryRoleGrade S d) U) s⁻¹ (B j)
    change gradeClass _ U d (A j) = s⁻¹ • gradeClass _ U d (B j) at h
    rw [hB] at h
    exact h
  have hp (j : Fin n) : gradeClass _ U d (A j) ∈ P := by
    rw [hA]
    exact Submodule.smul_mem P _ (b j).property
  refine ⟨n,A,hp,fun j => ternaryRolePrefix_le_primitive S U hU d v hv m (hp j),?_,?_⟩
  · intro j k
    have horth : ⟪(b j).val,(b k).val⟫_ℝ = if j=k then 1 else 0 :=
      (orthonormal_iff_ite.mp b.orthonormal) j k
    rw [primitivePairCovariance_same_grade,hA,hA,
      real_inner_smul_left (b j).val (s⁻¹ • (b k).val) s⁻¹,
      real_inner_smul_right (b j).val (b k).val s⁻¹,horth]
    by_cases h : j=k
    · simp only [h,ite_true,mul_one]
      exact hsInv
    · simp [h]
  · intro x hx
    let y : P := ⟨x,hx⟩
    refine ⟨fun j => s * (b.repr y).ofLp j,?_⟩
    have hsum := congrArg Subtype.val (b.sum_repr y)
    have he : x = ∑ j, (b.repr y).ofLp j • (b j).val := by
      symm
      simpa only [Submodule.coe_sum,Submodule.coe_smul] using hsum
    rw [he]
    apply Finset.sum_congr rfl
    intro j _
    let c : ℝ := (b.repr y).ofLp j
    let z := (b j).val
    change c • z = (s*c) • gradeClass _ U d (A j)
    have hec : c = (s*c)*s⁻¹ := by field_simp
    calc
      _ = ((s*c)*s⁻¹) • z := congrArg (fun r : ℝ => r • z) hec
      _ = (s*c) • (s⁻¹ • z) := (smul_smul (s*c) s⁻¹ z).symm
      _ = _ := congrArg (fun w => (s*c) • w) (hA j).symm

end Green17.PhaseHaar
end

-- Green17/TernaryGaussianPrefixFloor.lean
section
open Matrix Filter
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable {J : Type*} [Fintype J] [DecidableEq J]

 
theorem ternaryGaussianPrefix_commonCov_sub_posSemidef
    (U : Ultrafilter ℕ) (D : ℕ) (g : J → Fin (D+1))
    (a : ∀ j, GradeFamilies (fun i => S i × Fin 2) (g j).val)
    (hA : ∀ j k, primitivePairCovariance _ U (a j) (a k) = if j=k then 1 else 0) :
    (Matrix.of (fun j k : Fin 3 × J => primitivePairCovariance _ U
      (ternaryRoleImage S j.1 (a j.2)) (ternaryRoleImage S k.1 (a k.2))) -
      Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^D)).PosSemidef := by
  have h := ternaryMixedGradeCovariance_common_floor S U D
    (fun j : Fin 3 × J => g j.2) Prod.fst (fun j => a j.2)
  have he :
      ((1/2 : ℝ)^D) • (Matrix.of (fun j k : Fin 3 × J => primitivePairCovariance _ U (a j.2) (a k.2))) =
        Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^D) := by
    ext j k
    rw [Green17.GaussianPrefix.commonCov_apply,Matrix.smul_apply,Matrix.of_apply,smul_eq_mul,hA]
  rw [he] at h
  exact h

end Green17.PhaseHaar
end

-- Green17/TernaryMixedPrefixIndependence.lean
section
open MeasureTheory Filter ProbabilityTheory
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ)

include hU
theorem ternaryRolePrefix_crossCovariance_mixed_zero (d e : ℕ) (j l : Fin 3)
    (a : GradeFamilies (fun i => S i × Fin 2) d) (b : GradeFamilies (fun i => S i × Fin 2) e)
    (ha : gradeClass _ U d a ∈ ternaryRolePrefix S U d (v d) (m d))
    (hb : gradeClass _ U e b ∈ (ternaryRolePrefix S U e (v e) (m e))ᗮ) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S l b) = 0 := by
  by_cases h : e=d
  · subst e
    exact (ternaryRolePrefix_crossCovariance_zero S U hU d (v d) (m d) j l a b ha hb).1
  · simp only [primitivePairCovariance,dite_eq_right h]

variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

 
theorem ternaryMixedRole_split_independent {P T : Type}
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    (p : P → K) (t : T → K)
    (hp : ∀ i, gradeClass _ U (D (p i)) (A (p i)) ∈
      ternaryRolePrefix S U (D (p i)) (v (D (p i))) (m (D (p i))))
    (ht : ∀ i, gradeClass _ U (D (t i)) (A (t i)) ∈
      (ternaryRolePrefix S U (D (t i)) (v (D (t i))) (m (D (t i))))ᗮ) :
    IndepFun (fun (x : ℕ → ℝ) (z : P × Fin 3) => x (ternaryMixedRoleLabel (p z.1) z.2))
      (fun (x : ℕ → ℝ) (z : T × Fin 3) => x (ternaryMixedRoleLabel (t z.1) z.2))
      (ν : Measure (ℕ → ℝ)) := by
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E := ternaryMixedRoleDegree D
  let B := ternaryMixedRoleCatalogue S D A
  let C := primitiveListCovariance β U E B
  have hps (g : Bool → ℕ) : (Matrix.of (fun a b => C (g a) (g b))).PosSemidef :=
    primitive_covariance_posSemidef β U (E ∘ g) (fun z => B (g z))
  refine gaussianCoordinateLaws_indep_prefix_tail ν C (primitiveCoordinateLaws β U E B ν hν) hps
    (fun z : P × Fin 3 => ternaryMixedRoleLabel (p z.1) z.2)
    (fun z : T × Fin 3 => ternaryMixedRoleLabel (t z.1) z.2) (fun a b => ?_)
  change primitiveListCovariance β U E B _ _ = 0
  rw [ternaryMixedRole_covariance_label S U D A]
  exact ternaryRolePrefix_crossCovariance_mixed_zero S U hU v m _ _ a.2 b.2
    (A (p a.1)) (A (t b.1)) (hp a.1) (ht b.1)

end Green17.PhaseHaar
end

-- Green17/TernaryRoleSameMarginal.lean
section
open MeasureTheory Filter ProbabilityTheory
open scoped InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)

include hU
theorem ternaryRoleImage_sameCovariance {d e : ℕ} (j : Fin 3)
    (a : GradeFamilies (fun i => S i × Fin 2) d) (b : GradeFamilies (fun i => S i × Fin 2) e) :
    primitivePairCovariance _ U (ternaryRoleImage S j a) (ternaryRoleImage S j b) =
      primitivePairCovariance _ U a b := by
  by_cases h : e=d
  · subst e
    rw [primitivePairCovariance_same_grade, primitivePairCovariance_same_grade,
      ternaryLimitRole_crossInner S U hU]
    simp [roleDamping,roleRotationPower]
  · simp only [primitivePairCovariance,dite_eq_right h]

variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

theorem ternaryMixedRole_sameRoleCovariance (k l : K) (j : Fin 3) :
    primitiveListCovariance (fun i => S i × ternaryPhaseSupport) U
      (ternaryMixedRoleDegree D) (ternaryMixedRoleCatalogue S D A)
      (ternaryMixedRoleLabel k j) (ternaryMixedRoleLabel l j) =
      primitivePairCovariance _ U (A k) (A l) := by
  rw [ternaryMixedRole_covariance_label S U D A,ternaryRoleImage_sameCovariance S U hU]

theorem ternaryMixedRole_sameMarginal
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    (f : ℕ → K) (j l : Fin 3) :
    ν.map (coordinateRelabel (fun n => ternaryMixedRoleLabel (f n) j)) =
      ν.map (coordinateRelabel (fun n => ternaryMixedRoleLabel (f n) l)) := by
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E := ternaryMixedRoleDegree D
  let B := ternaryMixedRoleCatalogue S D A
  let C := primitiveListCovariance β U E B
  apply gaussianCoordinateLaws_relabel_same ν C (primitiveCoordinateLaws β U E B ν hν)
  intro a b
  exact (ternaryMixedRole_sameRoleCovariance S U hU D A (f a) (f b) j).trans
    (ternaryMixedRole_sameRoleCovariance S U hU D A (f a) (f b) l).symm

end Green17.PhaseHaar
end

-- Green17/GaussianL2GramTransfer.lean
section
open scoped BigOperators InnerProductSpace
namespace Green17.SymmetricChaos

variable {J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

 
theorem finiteLinearCombination_norm_eq (x : J → E) (y : J → F)
    (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ) (s : Finset J) (b : J → ℝ) :
    ‖∑ j ∈ s, b j • x j‖ = ‖∑ j ∈ s, b j • y j‖ := by
  have he :
      ⟪∑ j ∈ s, b j • x j,∑ j ∈ s, b j • x j⟫_ℝ =
        ⟪∑ j ∈ s, b j • y j,∑ j ∈ s, b j • y j⟫_ℝ := by
    simp only [sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
  nlinarith [norm_nonneg (∑ j ∈ s, b j • x j),norm_nonneg (∑ j ∈ s, b j • y j)]

end Green17.SymmetricChaos
end

-- Green17/TernaryRoleLinearIdentity.lean
section
open MeasureTheory Filter ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable {K : Type} [Encodable K] (D : K → ℕ)
  (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

theorem primitivePairCovariance_homogeneousSum_zero {J : Type} [Fintype J]
    (d : ℕ) (f : J → K) (hD : ∀ j, D (f j) = d) (c : J → ℝ)
    (hz : ∑ j, c j • gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) (hD j) (A (f j))) = 0) :
    c ⬝ᵥ ((Matrix.of (fun a b => primitivePairCovariance _ U (A (f a)) (A (f b)))) *ᵥ c) = 0 := by
  let V (j : J) := transportGradeFamilies (fun i => S i × Fin 2) (hD j) (A (f j))
  let x (j : J) := gradeClass _ U d (V j)
  have hc (a b : J) : primitivePairCovariance (fun i => S i × Fin 2) U (A (f a)) (A (f b)) =
      (d.factorial : ℝ) * ⟪x a,x b⟫_ℝ := by
    rw [← primitivePairCovariance_transport _ U _ _ (hD a) (hD b)]
    exact primitivePairCovariance_same_grade _ U d (V a) (V b)
  change ∑ a, c a * ∑ b, primitivePairCovariance _ U (A (f a)) (A (f b)) * c b = 0
  simp only [hc]
  calc
    _ = (d.factorial : ℝ) * ⟪∑ a, c a • x a,∑ b, c b • x b⟫_ℝ := by
      simp only [sum_inner,inner_sum,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      rw [real_inner_smul_left (x b) (c a • x a) (c b),
        real_inner_smul_right (x b) (x a) (c a),real_inner_comm (x a) (x b)]
      ring
    _ = 0 := by rw [show ∑ j, c j • x j = 0 from hz,inner_zero_left,mul_zero]

include hU in

 
theorem ternaryMixedRole_linearIdentity_ae
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : TernaryMixedRoleMarginals S U D A ν)
    {J : Type} [Fintype J] [DecidableEq J] (j : Fin 3)
    (d : ℕ) (f : J → K) (hD : ∀ a, D (f a) = d) (c : J → ℝ)
    (hz : ∑ a, c a • gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) (hD a) (A (f a))) = 0) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∑ a, c a * x (ternaryMixedRoleLabel (f a) j) = 0 := by
  let β (i : ℕ) := S i × ternaryPhaseSupport
  let E := ternaryMixedRoleDegree D
  let B := ternaryMixedRoleCatalogue S D A
  let C := primitiveListCovariance β U E B
  let g (a : J) := ternaryMixedRoleLabel (f a) j
  apply gaussianCoordinateLaws_linear_relation ν C (primitiveCoordinateLaws β U E B ν hν) g c
  · exact primitive_covariance_posSemidef β U (E ∘ g) (fun a => B (g a))
  · have hc : (Matrix.of (fun a b => C (g a) (g b))) =
        Matrix.of (fun a b => primitivePairCovariance _ U (A (f a)) (A (f b))) := by
      ext a b
      exact ternaryMixedRole_sameRoleCovariance S U hU D A (f a) (f b) j
    rw [hc]
    exact primitivePairCovariance_homogeneousSum_zero S U D A d f hD c hz

end Green17.PhaseHaar
end

-- Green17/GaussianGramSeries.lean
section
open Filter
open scoped Topology BigOperators InnerProductSpace
namespace Green17.SymmetricChaos

variable {J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem gramSeries_finset_sum [DecidableEq J] {G : Type*} [AddCommGroup G] [Module ℝ G]
    (s : Finset J) (b : J → ℝ) (v : Unit ⊕ J → G) :
    (∑ j ∈ insert (Sum.inl ()) (s.map ⟨Sum.inr, Sum.inr_injective⟩),
        (Sum.elim (fun _ : Unit => (-1:ℝ)) b) j • v j) =
      (∑ j ∈ s, b j • v (.inr j)) - v (.inl ()) := by
  have hn : (Sum.inl () : Unit ⊕ J) ∉ s.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    simp
  rw [Finset.sum_insert hn,Finset.sum_map]
  simp only [Sum.elim_inl,neg_smul,one_smul,Function.Embedding.coeFn_mk,Sum.elim_inr]
  abel

 
theorem gramSeries_hasSum_transfer (x : Unit ⊕ J → E) (y : Unit ⊕ J → F)
    (h : ∀ i j, ⟪x i,x j⟫_ℝ = ⟪y i,y j⟫_ℝ) (b : J → ℝ)
    (hx : HasSum (fun j => b j • x (.inr j)) (x (.inl ()))) :
    HasSum (fun j => b j • y (.inr j)) (y (.inl ())) := by
  classical
  let e : J ↪ Unit ⊕ J := ⟨Sum.inr, Sum.inr_injective⟩
  let β : Unit ⊕ J → ℝ := Sum.elim (fun _ => -1) b
  have hn (s : Finset J) :
      ‖(∑ j ∈ s, b j • y (.inr j)) - y (.inl ())‖ =
      ‖(∑ j ∈ s, b j • x (.inr j)) - x (.inl ())‖ := by
    have H := finiteLinearCombination_norm_eq x y h (insert (.inl ()) (s.map e)) β
    change ‖∑ j ∈ insert (.inl ()) (s.map ⟨Sum.inr,Sum.inr_injective⟩),
        (Sum.elim (fun _ : Unit => (-1:ℝ)) b) j • x j‖ =
      ‖∑ j ∈ insert (.inl ()) (s.map ⟨Sum.inr,Sum.inr_injective⟩),
        (Sum.elim (fun _ : Unit => (-1:ℝ)) b) j • y j‖ at H
    rw [gramSeries_finset_sum s b x,gramSeries_finset_sum s b y] at H
    exact H.symm
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hx ε hε] with s hs
  rwa [dist_eq_norm, hn, ← dist_eq_norm]

end Green17.SymmetricChaos
end

-- Green17/RoleProjectionData.lean
section
open Filter
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type}
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)

 
structure RoleProjectionData where
  size : ℕ → ℕ → ℕ
  head : ∀ n d, Fin (size n d) → GradeFamilies (fun i => S i × Fin 2) d
  pend : ∀ n k, GradeFamilies (fun i => S i × Fin 2) (D k)
  coeff : ∀ n k, Fin (size n (D k)) → ℝ
  head_mem : ∀ n d j, gradeClass _ U d (head n d j) ∈ ternaryRolePrefix S U d (v d) (m n d)
  head_primitive : ∀ n d j, gradeClass _ U d (head n d j) ∈ rolePrimitiveSpace S U d
  head_normal : ∀ n d j k, primitivePairCovariance _ U (head n d j) (head n d k) = if j=k then 1 else 0
  head_span : ∀ n d z, z ∈ ternaryRolePrefix S U d (v d) (m n d) →
    ∃ c : Fin (size n d) → ℝ, z = ∑ j, c j • gradeClass _ U d (head n d j)
  pend_mem : ∀ n k, gradeClass _ U (D k) (pend n k) ∈ (ternaryRolePrefix S U (D k) (v (D k)) (m n (D k)))ᗮ
  pend_primitive : ∀ n k, gradeClass _ U (D k) (pend n k) ∈ rolePrimitiveSpace S U (D k)
  split : ∀ n k, gradeClass _ U (D k) (A k) =
    (∑ j, coeff n k j • gradeClass _ U (D k) (head n (D k) j)) + gradeClass _ U (D k) (pend n k)

include hU in
theorem exists_roleProjectionData
    (hv : ∀ d i, v d i ∈ rolePrimitiveSpace S U d)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    Nonempty (RoleProjectionData S U D A v m) := by
  classical
  have H (n d : ℕ) := exists_normalizedRolePrefix_basis S U hU d (v d) (hv d) (m n d)
  choose size H hH hpH hnH spanH using H
  have Hp (n : ℕ) (k : K) :
      ∃ (t : GradeFamilies (fun i => S i × Fin 2) (D k)) (c : Fin (size n (D k)) → ℝ),
        gradeClass _ U (D k) t ∈ (ternaryRolePrefix S U (D k) (v (D k)) (m n (D k)))ᗮ ∧
        gradeClass _ U (D k) t ∈ rolePrimitiveSpace S U (D k) ∧
        gradeClass _ U (D k) (A k) =
          (∑ j, c j • gradeClass _ U (D k) (H n (D k) j)) + gradeClass _ U (D k) t := by
    obtain ⟨p,hp,t,ht,_,htp,he⟩ := exists_ternaryPrimitivePrefix_split S U hU (D k)
      (v (D k)) (hv (D k)) (m n (D k)) (gradeClass _ U (D k) (A k)) (hA k)
    obtain ⟨a,ha⟩ := HilbertUltra.familyClass_surjective (ternaryRoleGrade S (D k)) U hU t
    change gradeClass _ U (D k) a = t at ha
    obtain ⟨c,hc⟩ := spanH n (D k) p hp
    refine ⟨a,c,?_,?_,?_⟩
    · rwa [ha]
    · rwa [ha]
    · rwa [ha,← hc]
  choose tails coeff htm htp hEq using Hp
  exact ⟨⟨size,H,tails,coeff,hH,hpH,hnH,spanH,htm,htp,hEq⟩⟩

end Green17.PhaseHaar
end

-- Green17/GaussianSeriesSupport.lean
section
open MeasureTheory Filter
open scoped Topology BigOperators InnerProductSpace
namespace Green17.SymmetricChaos

variable (ν : ProbabilityMeasure (ℕ → ℝ)) (K : ℕ → ℕ → ℝ) (hν : HasGaussianCoordinateLaws ν K)
variable (Q : Set ℕ)

theorem gaussianCoordinateSeries_mem_range {I : Type*}
    (k : I → ℕ) (a : I → ℝ) (z : (((ℕ → ℝ) →₂[(ν : Measure (ℕ → ℝ))] ℝ)))
    (hQ : ∀ j, a j ≠ 0 → k j ∈ Q)
    (hs : HasSum (fun j => a j • gaussianCoordinateL2 ν K hν (k j)) z) :
    z ∈ Set.range (wickRestrictLp Q (ν : Measure (ℕ → ℝ))) := by
  apply (wickRestrictLp_range_closed Q (ν : Measure (ℕ → ℝ))).mem_of_tendsto hs
  apply Eventually.of_forall
  intro s
  change (∑ j ∈ s, a j • gaussianCoordinateL2 ν K hν (k j)) ∈ ((LinearMap.range (LinearIsometry.toLinearMap (wickRestrictLp Q (ν : Measure (ℕ → ℝ))))))
  apply Submodule.sum_mem
  intro j hj
  by_cases h : a j = 0
  · rw [h,zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (gaussianCoordinateL2_mem_range ν K hν Q (k j) (hQ j h))

 
theorem gaussianCoordinate_residual_series_support {I : Type*} (r n : ℕ)
    (k : I → ℕ) (a : I → ℝ) (hr : r ∈ Q)
    (hQ : ∀ j, a j ≠ 0 → k j ∈ Q)
    (hs : HasSum (fun j => a j • gaussianCoordinateL2 ν K hν (k j))
      (gaussianCoordinateL2 ν K hν n - gaussianCoordinateL2 ν K hν r)) :
    gaussianCoordinateL2 ν K hν n ∈ Set.range (wickRestrictLp Q (ν : Measure (ℕ → ℝ))) := by
  have hA := gaussianCoordinateSeries_mem_range ν K hν Q k a _ hQ hs
  have hB := gaussianCoordinateL2_mem_range ν K hν Q r hr
  change _ ∈ ((LinearMap.range (LinearIsometry.toLinearMap (wickRestrictLp Q (ν : Measure (ℕ → ℝ)))))) at hA hB ⊢
  simpa only [sub_add_cancel] using Submodule.add_mem _ hA hB

end Green17.SymmetricChaos
end

-- Green17/TernaryProjectedCatalogue.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace ProbabilityTheory
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

abbrev PositiveDegree := {d : ℕ // 0 < d}

abbrev RoleProjectedHead (n : ℕ) := Σ d : PositiveDegree, Fin (R.size n d.val)

abbrev RoleProjectedLabel :=
  K ⊕ ((Σ n : ℕ, RoleProjectedHead S U D A v m R n) ⊕ (ℕ × K))

def RoleProjectedLabel.base (k : K) :
    RoleProjectedLabel S U D A v m R := .inl k

def RoleProjectedLabel.head (n : ℕ) (k : RoleProjectedHead S U D A v m R n) :
    RoleProjectedLabel S U D A v m R := .inr (.inl ⟨n,k⟩)

def RoleProjectedLabel.pend (n : ℕ) (k : K) :
    RoleProjectedLabel S U D A v m R := .inr (.inr (n,k))

def RoleProjectedLabel.degree : RoleProjectedLabel S U D A v m R → ℕ
  | .inl k => D k
  | .inr (.inl k) => k.2.1.val
  | .inr (.inr k) => D k.2

noncomputable def RoleProjectedLabel.family :
    ∀ k : RoleProjectedLabel S U D A v m R, GradeFamilies (fun i => S i × Fin 2)
      (RoleProjectedLabel.degree S U D A v m R k)
  | .inl k => A k
  | .inr (.inl ⟨n, ⟨d,j⟩⟩) => R.head n d.val j
  | .inr (.inr (n,k)) => R.pend n k

theorem RoleProjectedLabel.degree_pos (hD : ∀ k, 0 < D k)
    (k : RoleProjectedLabel S U D A v m R) :
    0 < RoleProjectedLabel.degree S U D A v m R k := by
  rcases k with k | ⟨n,⟨d,k⟩⟩ | ⟨n,k⟩
  · exact hD k
  · exact d.property
  · exact hD k

theorem RoleProjectedLabel.family_primitive
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k))
    (k : RoleProjectedLabel S U D A v m R) :
    gradeClass _ U _ (RoleProjectedLabel.family S U D A v m R k) ∈
      rolePrimitiveSpace S U (RoleProjectedLabel.degree S U D A v m R k) := by
  rcases k with k | ⟨n,⟨d,k⟩⟩ | ⟨n,k⟩
  · exact hA k
  · exact R.head_primitive n d.val k
  · exact R.pend_primitive n k

noncomputable abbrev RoleProjectedMarginals (ν : ProbabilityMeasure (ℕ → ℝ)) :=
  TernaryMixedRoleMarginals S U (RoleProjectedLabel.degree S U D A v m R)
    (RoleProjectedLabel.family S U D A v m R) ν

 
theorem exists_ternaryProjectedCatalogue_model
    (hD : ∀ k, 0 < D k)
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∃ ν : ProbabilityMeasure (ℕ → ℝ), RoleProjectedMarginals S U D A v m R ν := by
  obtain ⟨ν,_,hν⟩ := exists_ternaryMixedRole_model S U
    (RoleProjectedLabel.degree S U D A v m R) (RoleProjectedLabel.family S U D A v m R)
    (RoleProjectedLabel.degree_pos S U D A v m R hD)
    (RoleProjectedLabel.family_primitive S U D A v m R hA)
  exact ⟨ν,hν⟩

include hU in
theorem RoleProjectedCatalogue_independent (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n : ℕ) :
    IndepFun
      (fun (x : ℕ → ℝ) (z : RoleProjectedHead S U D A v m R n × Fin 3) =>
        x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n z.1) z.2))
      (fun (x : ℕ → ℝ) (z : K × Fin 3) =>
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n z.1) z.2))
      (ν : Measure (ℕ → ℝ)) :=
  ternaryMixedRole_split_independent S U hU v (m n)
    (RoleProjectedLabel.degree S U D A v m R)
    (RoleProjectedLabel.family S U D A v m R)
    ν hν (RoleProjectedLabel.head S U D A v m R n) (RoleProjectedLabel.pend S U D A v m R n)
    (fun ⟨d,j⟩ => R.head_mem n d.val j) (R.pend_mem n)

end Green17.PhaseHaar
end

-- Green17/TernaryProjectedFloor.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

theorem RoleProjectedCatalogue_head_normal {J : Type} [DecidableEq J]
    (n : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n) (i j : J) :
    primitivePairCovariance _ U (R.head n (f i).1.val (f i).2)
      (R.head n (f j).1.val (f j).2) = if i = j then 1 else 0 := by
  classical
  rcases hi : f i with ⟨⟨di,hdi⟩,ki⟩
  rcases hj : f j with ⟨⟨dj,hdj⟩,kj⟩
  by_cases h : dj=di
  · subst dj
    have he : ki=kj ↔ i=j := by
      constructor
      · intro h'
        apply f.injective
        rw [hi,hj,h']
      · rintro rfl
        cases hi.symm.trans hj
        rfl
    simpa only [he] using R.head_normal n di ki kj
  · have hn : i ≠ j := by
      rintro rfl
      exact h (congrArg (fun q => q.1.val) (hj.symm.trans hi))
    change primitivePairCovariance _ U (R.head n di ki) (R.head n dj kj) = _
    simp only [primitivePairCovariance, dite_eq_right h, ite_eq_right hn]

theorem RoleProjectedCatalogue_finiteHeadFloor {J : Type} [Fintype J] [DecidableEq J]
    (n b : ℕ) (f : J ↪ RoleProjectedHead S U D A v m R n)
    (hb : ∀ j, (f j).1.val ≤ b) :
    (Matrix.of (fun i j : Fin 3 × J =>
      primitiveListCovariance (fun t => S t × ternaryPhaseSupport) U
        (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R))
        (ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
          (RoleProjectedLabel.family S U D A v m R))
        (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f i.2)) i.1)
        (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f j.2)) j.1)) -
      Green17.GaussianPrefix.commonCov ((1/2 : ℝ)^b)).PosSemidef := by
  classical
  let g (j : J) : Fin (b+1) := ⟨(f j).1.val, Nat.lt_succ_of_le (hb j)⟩
  let a (j : J) : GradeFamilies (fun i => S i × Fin 2) (g j).val :=
    R.head n (f j).1.val (f j).2
  have ha (i j : J) : primitivePairCovariance _ U (a i) (a j) = if i=j then 1 else 0 :=
    RoleProjectedCatalogue_head_normal S U D A v m R n f i j
  convert ternaryGaussianPrefix_commonCov_sub_posSemidef S U b g a ha using 1
  congr 1
  ext i j
  simp only [Matrix.of_apply, ternaryMixedRole_covariance_label]
  rfl

end Green17.PhaseHaar
end

-- Green17/TernaryProjectedIdentities.lean
section
open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

include hU in
theorem RoleProjectedCatalogue_split_ae_at
    (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (k : K) (j : Fin 3) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A v m R k) j) =
        (∑ i : Fin (R.size n (D k)), R.coeff n k i *
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩) j)) +
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) := by
  classical
  let J := Unit ⊕ (Fin (R.size n (D k)) ⊕ Unit)
  let f : J → RoleProjectedLabel S U D A v m R :=
    Sum.elim (fun _ => RoleProjectedLabel.base S U D A v m R k)
      (Sum.elim (fun i => RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩)
        (fun _ => RoleProjectedLabel.pend S U D A v m R n k))
  let c : J → ℝ := Sum.elim (fun _ => 1) (Sum.elim (fun i => -R.coeff n k i) (fun _ => -1))
  let G := RoleProjectedLabel.degree S U D A v m R
  let B := RoleProjectedLabel.family S U D A v m R
  have hf (a : J) : G (f a) = D k := by rcases a with a | a | a <;> rfl
  have hz : ∑ i, c i • gradeClass _ U (D k)
      (transportGradeFamilies (fun n => S n × Fin 2) (hf i) (B (f i))) = 0 := by
    change (∑ i : J, _) = _
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Fintype.sum_unique, c, Sum.elim_inl, one_smul]
    change gradeClass _ U (D k) (A k) +
      ((∑ i : Fin (R.size n (D k)), (-R.coeff n k i) •
        gradeClass _ U (D k) (R.head n (D k) i)) + (-1 : ℝ) • gradeClass _ U (D k) (R.pend n k)) = 0
    simp only [neg_smul, Finset.sum_neg_distrib, neg_one_smul]
    rw [R.split n k]
    simp only [one_smul, neg_one_smul]
    abel
  have he := ternaryMixedRole_linearIdentity_ae S U hU G B ν hν j (D k) f hf c hz
  filter_upwards [he] with x hx
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hx
  simp only [J,f,c,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,one_mul,neg_mul,
    Finset.sum_neg_distrib] at hx
  linarith

include hU in

 
theorem RoleProjectedCatalogue_split_ae
    (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k j,
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A v m R k) j) =
        (∑ i : Fin (R.size n (D k)), R.coeff n k i *
          x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n ⟨⟨D k,hD k⟩,i⟩) j)) +
        x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) := by
  simp only [ae_all_iff]
  exact RoleProjectedCatalogue_split_ae_at S U hU D A v m R hD ν hν

end Green17.PhaseHaar
end

-- Green17/TernaryProjectedMarginal.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)
variable {J : Type} [Fintype J] [DecidableEq J]

include hU in

 
theorem RoleProjectedCatalogue_finiteHead_roleLaw (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A v m R ν) (n : ℕ)
    (f : J ↪ RoleProjectedHead S U D A v m R n) (j : Fin 3) :
    ((ν : Measure (ℕ → ℝ)).map (fun x => toLp 2 (fun p : J =>
      x (ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p)) j)))) =
      stdGaussian (EuclideanSpace ℝ J) := by
  let idx (p : J) := ternaryMixedRoleLabel (RoleProjectedLabel.head S U D A v m R n (f p)) j
  change (ν.map (fun x => toLp 2 (fun p : J => x (idx p))) : Measure (EuclideanSpace ℝ J)) = _
  rw [hν J idx, ← multivariateGaussian_zero_one]
  congr 1
  ext p q
  change primitiveListCovariance _ U
    (ternaryMixedRoleDegree (RoleProjectedLabel.degree S U D A v m R))
    (ternaryMixedRoleCatalogue S (RoleProjectedLabel.degree S U D A v m R)
       (RoleProjectedLabel.family S U D A v m R)) (idx p) (idx q) = _
  rw [ternaryMixedRole_sameRoleCovariance S U hU]
  simp only [Matrix.one_apply]
  exact RoleProjectedCatalogue_head_normal S U D A v m R n f p q

end Green17.PhaseHaar
end

-- Green17/FiniteProjectedWindow.lean
section
open Filter MeasureTheory ProbabilityTheory Matrix WithLp
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable {K : Type}
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

include hU in
theorem RoleProjectionData.size_zero_of_window_zero (n d : ℕ) (hm : m n d = 0) :
    R.size n d = 0 := by
  by_contra h
  let j : Fin (R.size n d) := ⟨0,Nat.pos_of_ne_zero h⟩
  have hM := R.head_mem n d j
  have he : ternaryRolePrefix S U d (v d) 0 = ⊥ := by
    unfold ternaryRolePrefix sixOrbitPrefix
    rw [Set.range_eq_empty,Submodule.span_empty]
  rw [hm,he,Submodule.mem_bot] at hM
  have H := R.head_normal n d j j
  rw [primitivePairCovariance_same_grade _ U d,hM,inner_zero_left,mul_zero,if_pos rfl] at H
  exact zero_ne_one H

abbrev RoleProjectedBoundedHead (n b : ℕ) :=
  Σ d : {d : Fin (b+1) // 0 < d.val}, Fin (R.size n d.val.val)

include hU in

 
theorem exists_projectedHead_finiteEquiv (n b : ℕ)
    (hb : ∀ d, b < d → m n d = 0) :
    ∃ e : RoleProjectedBoundedHead S U D A v m R n b ≃ RoleProjectedHead S U D A v m R n,
      ∀ j, (e j).1.val ≤ b := by
  classical
  let f (j : RoleProjectedBoundedHead S U D A v m R n b) :
      RoleProjectedHead S U D A v m R n := ⟨⟨j.1.val.val,j.1.property⟩,j.2⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨⟨a,ha⟩,ha'⟩,i⟩ ⟨⟨⟨b,hb⟩,hb'⟩,j⟩ H
    have he : a = b := congrArg (fun q => q.1.val) H
    subst b
    have hj : i=j := by simpa only [f,Sigma.mk.inj_iff,heq_eq_eq,true_and] using H
    cases hj
    rfl
  have hs : Function.Surjective f := by
    rintro ⟨⟨d,hd⟩,j⟩
    have hdb : d ≤ b := by
      by_contra! hlt
      have hsz := RoleProjectionData.size_zero_of_window_zero S U hU D A v m R n d (hb d hlt)
      exact Fin.elim0 (Fin.cast hsz j)
    exact ⟨⟨⟨⟨d,Nat.lt_succ_of_le hdb⟩,hd⟩,j⟩,rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hf,hs⟩,?_⟩
  intro j
  exact Nat.le_of_lt_succ j.1.val.isLt

end Green17.PhaseHaar
end

-- Green17/ProjectedTailVanishing.lean
section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos

variable {K : Type}
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))
variable (v : ∀ d, ℕ → GradeLimit (fun i => S i × Fin 2) U d) (m : ℕ → ℕ → ℕ)
variable (R : RoleProjectionData S U D A v m)

 
theorem RoleProjectionData.pend_zero_of_mem (n : ℕ) (k : K)
    (h : gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))) :
    gradeClass _ U (D k) (R.pend n k) = 0 := by
  let P := ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))
  let b := ∑ j : Fin (R.size n (D k)), R.coeff n k j • gradeClass _ U (D k) (R.head n (D k) j)
  have hb : b ∈ P := Submodule.sum_mem _ (fun i _ => P.smul_mem _ (R.head_mem n (D k) i))
  have he : gradeClass _ U (D k) (A k) - b = gradeClass _ U (D k) (R.pend n k) := by
    change gradeClass _ U (D k) (A k) - (∑ j : Fin (R.size n (D k)), R.coeff n k j • gradeClass _ U (D k) (R.head n (D k) j)) = _
    rw [R.split n k]
    abel
  have ht : gradeClass _ U (D k) (R.pend n k) ∈ P ⊓ Pᗮ :=
    ⟨he ▸ P.sub_mem h hb, R.pend_mem n k⟩
  rwa [P.inf_orthogonal_eq_bot, Submodule.mem_bot] at ht

variable [Encodable K]

theorem RoleProjectedCatalogue_pend_zero_ae (hU : (U : Filter ℕ) ≤ atTop)
    (ν : ProbabilityMeasure (ℕ → ℝ)) (hν : RoleProjectedMarginals S U D A v m R ν)
    (n : ℕ) (k : K) (j : Fin 3)
    (h : gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k) (v (D k)) (m n (D k))) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A v m R n k) j) = 0 := by
  have hz := RoleProjectionData.pend_zero_of_mem S U D A v m R n k h
  let G := RoleProjectedLabel.degree S U D A v m R
  let B := RoleProjectedLabel.family S U D A v m R
  let f (_ : Unit) := RoleProjectedLabel.pend S U D A v m R n k
  have hzero : ∑ a : Unit, (1 : ℝ) • gradeClass _ U (D k)
      (transportGradeFamilies (fun i => S i × Fin 2) (show G (f a) = D k from rfl) (B (f a))) = 0 := by
    simp only [Fintype.sum_unique,one_smul]
    change gradeClass _ U (D k) (R.pend n k) = 0
    exact hz
  have hl := ternaryMixedRole_linearIdentity_ae S U hU G B ν hν j (D k) f (fun _ => rfl)
    (fun _ => 1) hzero
  simpa only [Fintype.sum_unique,one_mul] using hl

end Green17.PhaseHaar
end

-- Green17/OriginalPrimitiveWindows.lean
section
open Filter MeasureTheory
open scoped BigOperators InnerProductSpace
namespace Green17.PhaseHaar
open Green17.SymmetricChaos Green17.ReducingPrefix

variable {K : Type} [Encodable K]
variable (S : ℕ → Type*) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
variable (U : Ultrafilter ℕ)
variable (D : K → ℕ) (A : ∀ k, GradeFamilies (fun i => S i × Fin 2) (D k))

 
noncomputable def originalWindowGenerators (d i : ℕ) :
    GradeLimit (fun i => S i × Fin 2) U d :=
  ((Function.partialInv (Encodable.encode : K → ℕ) i).elim 0 fun k =>
    if h : D k = d then gradeClass _ U d
      (transportGradeFamilies (fun i => S i × Fin 2) h (A k)) else 0)

theorem originalWindowGenerators_encode (k : K) :
    originalWindowGenerators S U D A (D k) (Encodable.encode k) = gradeClass _ U (D k) (A k) := by
  unfold originalWindowGenerators
  rw [Function.partialInv_left Encodable.encode_injective]
  simp only [Option.elim_some, dite_eq_left rfl]
  rfl

theorem originalWindowGenerators_primitive
    (hA : ∀ k, gradeClass _ U (D k) (A k) ∈ rolePrimitiveSpace S U (D k)) :
    ∀ d i, originalWindowGenerators S U D A d i ∈ rolePrimitiveSpace S U d := by
  intro d i
  unfold originalWindowGenerators
  cases he : Function.partialInv (Encodable.encode : K → ℕ) i with
  | none => exact (rolePrimitiveSpace S U d).zero_mem
  | some k =>
    dsimp only [Option.elim_some]
    split
    · rename_i h
      subst d
      exact hA k
    · exact (rolePrimitiveSpace S U d).zero_mem

def originalWindowSizes (n d : ℕ) : ℕ := if d ≤ n then n else 0

theorem originalWindowSizes_cutoff (n d : ℕ) (h : n < d) : originalWindowSizes n d = 0 := by
  simp [originalWindowSizes, Nat.not_le.mpr h]

theorem originalWindowSizes_mono (d : ℕ) : Monotone (originalWindowSizes · d) := by
  intro n l h
  by_cases hn : d ≤ n
  · simpa [originalWindowSizes,hn,hn.trans h] using h
  · simp [originalWindowSizes,hn]

theorem originalWindow_contains (n : ℕ) (k : K) (hd : D k ≤ n) (hk : Encodable.encode k < n) :
    gradeClass _ U (D k) (A k) ∈ ternaryRolePrefix S U (D k)
      (originalWindowGenerators S U D A (D k)) (originalWindowSizes n (D k)) := by
  unfold ternaryRolePrefix originalWindowSizes
  rw [if_pos hd,← originalWindowGenerators_encode S U D A k]
  exact sixOrbitPrefix_mem_base _ _ n ⟨Encodable.encode k,hk⟩

theorem ternaryRolePrefix_mono (d : ℕ) (w : ℕ → GradeLimit (fun i => S i × Fin 2) U d) :
    Monotone (ternaryRolePrefix S U d w) := by
  intro n l h
  unfold ternaryRolePrefix sixOrbitPrefix
  apply Submodule.span_mono
  rintro _ ⟨⟨i,j⟩,rfl⟩
  exact ⟨(Fin.castLE h i,j),rfl⟩

variable (R : RoleProjectionData S U D A (originalWindowGenerators S U D A) originalWindowSizes)

theorem originalWindow_recovers_ae (hU : (U : Filter ℕ) ≤ atTop) (hD : ∀ k, 0 < D k)
    (ν : ProbabilityMeasure (ℕ → ℝ))
    (hν : RoleProjectedMarginals S U D A (originalWindowGenerators S U D A) originalWindowSizes R ν) :
    ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ (n : ℕ) (k : K) (j : Fin 3), D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.base S U D A _ _ R k) j) =
        ∑ l, R.coeff n k l * x (ternaryMixedRoleLabel
          (RoleProjectedLabel.head S U D A _ _ R n ⟨⟨D k,hD k⟩,l⟩) j) := by
  have hzero (n : ℕ) (k : K) (j : Fin 3) : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)),
      D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A _ _ R n k) j) = 0 := by
    by_cases h : D k ≤ n ∧ Encodable.encode k < n
    · filter_upwards [RoleProjectedCatalogue_pend_zero_ae S U D A _ _ R hU ν hν n k j
        (originalWindow_contains S U D A n k h.1 h.2)] with x hx
      exact fun _ _ => hx
    · exact Filter.Eventually.of_forall fun _ a b => (h ⟨a,b⟩).elim
  have hzero' : ∀ᵐ x ∂(ν : Measure (ℕ → ℝ)), ∀ n k j, D k ≤ n → Encodable.encode k < n →
      x (ternaryMixedRoleLabel (RoleProjectedLabel.pend S U D A _ _ R n k) j) = 0 := by
    simp only [ae_all_iff]
    exact fun n k j a b => (hzero n k j).mono (fun _ hx => hx a b)
  filter_upwards [RoleProjectedCatalogue_split_ae S U hU D A _ _ R hD ν hν,hzero'] with x hx hz
  intro n k j a b
  simpa only [hz n k j a b,add_zero] using hx n k j

end Green17.PhaseHaar
end
