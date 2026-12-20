import Mathlib.Algebra.BigOperators.Fin
import Conjectures.BenGreen.BinaryStepCount.Pack017
import Conjectures.BenGreen.BinaryStepCount.Pack021
import Conjectures.BenGreen.BinaryStepCount.Pack026
import Conjectures.BenGreen.BinaryStepCount.Pack029

-- Adapted and combined from Asad-Shahab/math-results, binary-step-counting, Apache-2.0.
-- Green17/RoleTensorPower.lean
section
open Matrix WithLp
open scoped BigOperators Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos
open Green17.Flattening

variable {A B : Type*}

def wordTensor (M : Matrix B A ℝ) (d : ℕ) :
    Matrix (Fin d → B) (Fin d → A) ℝ :=
  fun u v => ∏ j, M (u j) (v j)

@[simp] theorem wordTensor_transpose (M : Matrix B A ℝ) (d : ℕ) :
    (wordTensor M d).transpose = wordTensor M.transpose d := rfl

theorem wordTensor_perm (M : Matrix B A ℝ) {d : ℕ}
    (u : Fin d → B) (v : Fin d → A) (τ : Equiv.Perm (Fin d)) :
    wordTensor M d (u ∘ τ) (v ∘ τ) = wordTensor M d u v := by
  unfold wordTensor
  exact Fintype.prod_equiv τ (fun j => M ((u ∘ τ) j) ((v ∘ τ) j))
    (fun j => M (u j) (v j)) (fun _ => rfl)

theorem wordTensor_append (M : Matrix B A ℝ) (p q : ℕ)
    (u : (Fin p → B) × (Fin q → B)) (v : (Fin p → A) × (Fin q → A)) :
    wordTensor M (p+q) (appendWordEquiv u) (appendWordEquiv v) =
      wordTensor M p u.1 v.1 * wordTensor M q u.2 v.2 := by
  unfold wordTensor
  rw [Fin.prod_univ_add]
  simp [appendWordEquiv,appendWord,← finSumFinEquiv_apply_left,← finSumFinEquiv_apply_right]

theorem wordTensor_block (M : Matrix B A ℝ) (p q : ℕ) :
    wordTensor M (p+q) =
      reindexMatrix appendWordEquiv.symm appendWordEquiv.symm
        (kroneckerReal (wordTensor M p) (wordTensor M q)) := by
  ext u v
  obtain ⟨u,rfl⟩ := appendWordEquiv.surjective u
  obtain ⟨v,rfl⟩ := appendWordEquiv.surjective v
  simpa [reindexMatrix,kroneckerReal] using wordTensor_append M p q u v

variable [Fintype A] [Fintype B] [DecidableEq A]

theorem wordTensor_symmetry (M : Matrix B A ℝ) {d : ℕ}
    {a : (Fin d → A) → ℝ} (ha : Symmetric a) : Symmetric (wordTensor M d *ᵥ a) := by
  intro u τ
  simp only [Matrix.mulVec,dotProduct]
  apply (Fintype.sum_equiv (wordPerm τ).symm _ _ ?_)
  intro w
  let v := (wordPerm τ).symm w
  have hv : v ∘ τ = w := (wordPerm τ).apply_symm_apply w
  rw [show w = v ∘ τ from hv.symm,wordTensor_perm,ha]
  simp only [show v ∘ τ = wordPerm τ v from rfl, Equiv.symm_apply_apply]

theorem opNorm_wordTensor_le (M : Matrix B A ℝ) (d : ℕ) :
    ‖wordTensor M d‖ ≤ ‖M‖^d := by
  induction d with
  | zero =>
    rw [pow_zero]
    apply opNorm_le_of_sq_bound _ zero_le_one
    let : Unique (Fin 0 → A) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 => A)
    let : Unique (Fin 0 → B) := Pi.uniqueOfIsEmpty (fun _ : Fin 0 => B)
    intro x
    simp [wordTensor,Matrix.mulVec,dotProduct,Fintype.sum_unique]
  | succ d ih =>
    rw [wordTensor_block,pow_succ]
    have h1 : ‖wordTensor M 1‖ = ‖M‖ := by
      let a : (Fin 1 → B) ≃ B := Equiv.funUnique (Fin 1) B
      let b : (Fin 1 → A) ≃ A := Equiv.funUnique (Fin 1) A
      have h : wordTensor M 1 = reindexMatrix a b M := by
        ext x y
        simp [wordTensor,reindexMatrix,a,b,Fin.prod_univ_one]
      rw [h,opNorm_reindex]
    exact (opNorm_reindex_le _ _ _).trans <|
      (opNorm_kroneckerReal_le _ _).trans (by rw [h1]; gcongr)

end Green17.SymmetricChaos
end

-- Green17/RoleTensorFlatten.lean
section
open Filter Matrix
open scoped BigOperators Topology Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

 
theorem flatten_wordTensor_mulVec (M : Matrix B A ℝ) {p r : ℕ}
    (a : (Fin (p+r) → A) → ℝ) :
    flatten (p := p) (r := r) (wordTensor M (p+r) *ᵥ a) =
      wordTensor M p * flatten (p := p) (r := r) a * (wordTensor M r)ᵀ := by
  ext u v
  change (wordTensor M (p+r) *ᵥ a) (appendWord u v) = _
  simp only [Matrix.mulVec, dotProduct]
  rw [← (Fintype.sum_equiv appendWordEquiv
    (fun yz : (Fin p → A) × (Fin r → A) =>
      wordTensor M (p+r) (appendWord u v) (appendWordEquiv yz) * a (appendWordEquiv yz))
    (fun z => wordTensor M (p+r) (appendWord u v) z * a z) (fun _ => rfl))]
  rw [Fintype.sum_prod_type]
  change (∑ y : Fin p → A, ∑ z : Fin r → A,
      wordTensor M (p+r) (appendWordEquiv (u,v)) (appendWordEquiv (y,z)) *
        a (appendWordEquiv (y,z))) = _
  simp_rw [wordTensor_append]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  change wordTensor M p u y * wordTensor M r v z * a (appendWord y z) =
    wordTensor M p u y * a (appendWord y z) * wordTensor M r v z
  ring

theorem norm_flatten_wordTensor_mulVec (M : Matrix B A ℝ) {p r : ℕ}
    (a : (Fin (p+r) → A) → ℝ) :
    ‖flatten (p := p) (r := r) (wordTensor M (p+r) *ᵥ a)‖ ≤
      ‖M‖^p * ‖flatten (p := p) (r := r) a‖ * ‖Mᵀ‖^r := by
  rw [flatten_wordTensor_mulVec M, wordTensor_transpose]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  apply mul_le_mul
  · exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_wordTensor_le M p) (norm_nonneg _))
  · exact opNorm_wordTensor_le Mᵀ r
  · exact norm_nonneg _
  · positivity

 
theorem tendsto_flatten_wordTensor_mulVec
    {S : Type*} {l : Filter S} {α β : S → Type*}
    [∀ s, Fintype (α s)] [∀ s, DecidableEq (α s)]
    [∀ s, Fintype (β s)] [∀ s, DecidableEq (β s)]
    {p r : ℕ} (M : ∀ s, Matrix (β s) (α s) ℝ)
    (a : ∀ s, (Fin (p+r) → α s) → ℝ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hM : ∀ᶠ s in l, ‖M s‖ ≤ C ∧ ‖(M s)ᵀ‖ ≤ D)
    (ha : Tendsto (fun s => ‖flatten (p := p) (r := r) (a s)‖) l (𝓝 0)) :
    Tendsto (fun s => ‖flatten (p := p) (r := r) (wordTensor (M s) (p+r) *ᵥ a s)‖)
      l (𝓝 0) := by
  have h := ((ha.const_mul (C^p)).mul_const (D^r))
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [mul_zero, zero_mul] using h)
  filter_upwards [hM] with s hs
  apply (norm_flatten_wordTensor_mulVec (M s) (a s)).trans
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hs.1 p) (norm_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) hs.2 r) (by positivity) (by positivity)

theorem wordTensor_mul {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix C B ℝ) (N : Matrix B A ℝ) (d : ℕ) :
    wordTensor (M*N) d = wordTensor M d * wordTensor N d := by
  ext u w
  change (∏ j, ∑ v, M (u j) v * N v (w j)) =
    ∑ v : Fin d → B, wordTensor M d u v * wordTensor N d v w
  rw [Fintype.prod_sum]
  simp only [wordTensor, Finset.prod_mul_distrib]

theorem wordTensor_one (d : ℕ) :
    wordTensor (1 : Matrix A A ℝ) d = (1 : Matrix (Fin d → A) (Fin d → A) ℝ) := by
  classical
  ext u v
  simp only [wordTensor, Matrix.one_apply]
  by_cases h : u = v
  · subst v
    simp
  · obtain ⟨j,hj⟩ : ∃ j, u j ≠ v j := by
      by_contra! ht
      exact h (funext ht)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

 
theorem wordTensor_pairing {C : Type*} [Fintype C] [DecidableEq C]
    (M : Matrix C A ℝ) (N : Matrix C B ℝ) (d : ℕ)
    (a : (Fin d → A) → ℝ) (b : (Fin d → B) → ℝ) :
    (wordTensor M d *ᵥ a) ⬝ᵥ (wordTensor N d *ᵥ b) =
      a ⬝ᵥ (wordTensor (Mᵀ*N) d *ᵥ b) := by
  rw [dotProduct_comm (wordTensor M d *ᵥ a) (wordTensor N d *ᵥ b)]
  rw [← dotProduct_transpose_mulVec (wordTensor M d) a (wordTensor N d *ᵥ b)]
  rw [wordTensor_transpose, mulVec_mulVec, ← wordTensor_mul]

theorem wordNorm_wordTensor_mulVec_le (M : Matrix B A ℝ) (d : ℕ)
    (a : (Fin d → A) → ℝ) :
    wordNorm (wordTensor M d *ᵥ a) ≤ ‖M‖^d * wordNorm a := by
  have h := Green17.Flattening.sum_mulVec_sq_le (wordTensor M d) a
  refine (Real.sqrt_le_sqrt h).trans ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_right (opNorm_wordTensor_le M d) (Real.sqrt_nonneg _)

theorem wordNorm_wordTensor_mulVec_isometry (M : Matrix B A ℝ) (d : ℕ)
    (a : (Fin d → A) → ℝ) (hM : Mᵀ*M = 1) :
    wordNorm (wordTensor M d *ᵥ a) = wordNorm a := by
  have h := wordTensor_pairing M M d a a
  rw [hM, wordTensor_one, Matrix.one_mulVec] at h
  unfold wordNorm
  apply congrArg Real.sqrt
  simpa only [dotProduct, ← pow_two] using h

end Green17.SymmetricChaos
end

-- Green17/RoleTensorTopProduct.lean
section
open Matrix
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem wordTensor_appendWord (M : Matrix B A ℝ) {p q : ℕ}
    (u : Fin p → B) (v : Fin q → B) (a : Fin p → A) (b : Fin q → A) :
    wordTensor M (p+q) (appendWord u v) (appendWord a b) =
      wordTensor M p u a * wordTensor M q v b := by
  simp [wordTensor, Fin.prod_univ_add, appendWord, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]

theorem wordTensor_mulVec_appendTensor (M : Matrix B A ℝ) {p q : ℕ}
    (a : (Fin p → A) → ℝ) (b : (Fin q → A) → ℝ) :
    wordTensor M (p+q) *ᵥ appendTensor a b =
      appendTensor (wordTensor M p *ᵥ a)
        (wordTensor M q *ᵥ b) := by
  funext w
  obtain ⟨⟨u,v⟩,rfl⟩ := appendWordEquiv.surjective w
  change (wordTensor M (p+q) *ᵥ appendTensor a b) (appendWord u v) =
    appendTensor (wordTensor M p *ᵥ a) (wordTensor M q *ᵥ b) (appendWord u v)
  rw [appendTensor_appendWord]
  simp only [Matrix.mulVec,dotProduct]
  rw [Finset.sum_mul_sum]
  rw [← Fintype.sum_prod_type (fun z : (Fin p → A) × (Fin q → A) =>
    wordTensor M p u z.1 * a z.1 * (wordTensor M q v z.2 * b z.2))]
  apply Fintype.sum_equiv (appendWordEquiv (ι := A) (d := p) (e := q)).symm
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (appendWordEquiv (ι := A) (d := p) (e := q)).surjective z
  rw [Equiv.symm_apply_apply]
  change wordTensor M (p+q) (appendWord u v) (appendWord x y) *
      appendTensor a b (appendWord x y) = _
  rw [wordTensor_appendWord,appendTensor_appendWord]
  ring

end Green17.SymmetricChaos
end

-- Green17/RoleTensorSymmetrize.lean
section
open Matrix WithLp
open scoped BigOperators
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem wordTensor_mulVec_symmetrize (M : Matrix B A ℝ) {d : ℕ}
    (a : (Fin d → A) → ℝ) :
    wordTensor M d *ᵥ symmetrize a = symmetrize (wordTensor M d *ᵥ a) := by
  funext u
  change (∑ v, wordTensor M d u v * symmetrize a v) = _
  unfold symmetrize
  calc
    _ = (d.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin d), ∑ v : Fin d → A,
        wordTensor M d u v * a (v ∘ σ) := by
      calc
        _ = ∑ v : Fin d → A, ∑ σ : Equiv.Perm (Fin d),
            (d.factorial : ℝ)⁻¹ * (wordTensor M d u v * a (v ∘ σ)) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun σ _ => ?_))
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      change (∑ v, wordTensor M d u v * a (v ∘ σ)) =
        ∑ v, wordTensor M d (u ∘ σ) v * a v
      calc
        _ = ∑ v, wordTensor M d (u ∘ σ) (v ∘ σ) * a (v ∘ σ) := by
          simp only [wordTensor_perm]
        _ = _ := sum_wordPerm (fun v => wordTensor M d (u ∘ σ) v * a v) σ

noncomputable def roleTensorGrade (M : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) : symmetricGrade (ι := B) d :=
  ⟨toLp 2 (wordTensor M d *ᵥ a.val.ofLp),wordTensor_symmetry M a.property⟩

theorem roleTensorGrade_concat (M : Matrix B A ℝ) {p q : ℕ}
    (a : symmetricGrade (ι := A) p) (b : symmetricGrade (ι := A) q) :
    roleTensorGrade M (concatGrade a b) =
      concatGrade (roleTensorGrade M a) (roleTensorGrade M b) := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  change wordTensor M (p+q) *ᵥ symmetrize (appendTensor a.val.ofLp b.val.ofLp) =
    symmetrize (appendTensor (wordTensor M p *ᵥ a.val.ofLp) (wordTensor M q *ᵥ b.val.ofLp))
  rw [wordTensor_mulVec_symmetrize,wordTensor_mulVec_appendTensor]

end Green17.SymmetricChaos
end

-- Green17/RolePrimitiveTransport.lean
section
open Matrix WithLp Filter
open scoped Topology BigOperators InnerProductSpace Matrix.Norms.L2Operator
namespace Green17.SymmetricChaos

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem roleTensorGrade_adjoint (M : Matrix B A ℝ) {d : ℕ}
    (a : symmetricGrade (ι := A) d) (b : symmetricGrade (ι := B) d) :
    ⟪b, roleTensorGrade M a⟫_ℝ = ⟪roleTensorGrade Mᵀ b,a⟫_ℝ := by
  change inner ℝ b.val (toLp 2 (wordTensor M d *ᵥ a.val.ofLp)) =
    inner ℝ (toLp 2 (wordTensor Mᵀ d *ᵥ b.val.ofLp)) a.val
  simp only [PiLp.inner_apply,Real.inner_apply]
  change b.val.ofLp ⬝ᵥ (wordTensor M d *ᵥ a.val.ofLp) =
    (wordTensor Mᵀ d *ᵥ b.val.ofLp) ⬝ᵥ a.val.ofLp
  rw [← wordTensor_transpose, dotProduct_comm ((wordTensor M d)ᵀ *ᵥ b.val.ofLp)]
  exact (dotProduct_transpose_mulVec (wordTensor M d) a.val.ofLp b.val.ofLp).symm

theorem norm_roleTensorGrade_le (M : Matrix B A ℝ) {d : ℕ} (a : symmetricGrade (ι := A) d) :
    ‖roleTensorGrade M a‖ ≤ ‖M‖^d * ‖a‖ := by
  change ‖toLp 2 (wordTensor M d *ᵥ a.val.ofLp)‖ ≤ ‖M‖^d * ‖a.val‖
  rw [← wordNorm_eq_toLp_norm]
  refine (wordNorm_wordTensor_mulVec_le M d _).trans_eq ?_
  rw [wordNorm_eq_toLp_norm]

variable {I : Type*} (α β : I → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

noncomputable def roleTensorFamilies (M : ∀ i, Matrix (β i) (α i) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) {d : ℕ} (a : GradeFamilies α d) : GradeFamilies β d :=
  ⟨fun i => roleTensorGrade (M i) (a.val i),by
    obtain ⟨R,hR⟩ := a.property
    refine ⟨C^d * max R 0,fun i => (norm_roleTensorGrade_le _ _).trans ?_⟩
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM i) d)
      ((hR i).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)⟩

theorem roleTensorFamilies_concat (M : ∀ i, Matrix (β i) (α i) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) {p q : ℕ}
    (a : GradeFamilies α p) (b : GradeFamilies α q) :
    roleTensorFamilies α β M hC hM (concatFamilies α a b) =
      concatFamilies β (roleTensorFamilies α β M hC hM a) (roleTensorFamilies α β M hC hM b) := by
  apply Subtype.ext
  exact funext fun i => roleTensorGrade_concat (M i) (a.val i) (b.val i)

 
theorem roleTensorFamilies_primitive (U : Ultrafilter I)
    (M : ∀ i, Matrix (β i) (α i) ℝ) {C D : ℝ}
    (hC : 0 ≤ C) (hM : ∀ i, ‖M i‖ ≤ C) (hD : 0 ≤ D) (hMT : ∀ i, ‖(M i)ᵀ‖ ≤ D)
    {d : ℕ} (a : GradeFamilies α d)
    (ha : gradeClass α U d a ∈ (HilbertUltra.decomposables (lowerGradeGenerators α U d))ᗮ) :
    gradeClass β U d (roleTensorFamilies α β M hC hM a) ∈
      (HilbertUltra.decomposables (lowerGradeGenerators β U d))ᗮ := by
  rw [HilbertUltra.decomposables,Submodule.orthogonal_closure,Submodule.mem_orthogonal]
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,q,he,hp,hq,b,c,rfl⟩ := hz
    subst d
    let T := fun i => (M i)ᵀ
    let X := roleTensorFamilies α β M hC hM a
    let Y := concatFamilies β b c
    let Y' := roleTensorFamilies β α T hD hMT Y
    have hy : gradeClass α U (p+q) Y' ∈ lowerGradeGenerators α U (p+q) := by
      unfold Y' Y
      rw [roleTensorFamilies_concat]
      exact ⟨p,q,rfl,hp,hq,_,_,rfl⟩
    have h0 := HilbertUltra.primitive_inner_generator_zero _ ha hy
    have h1 := HilbertUltra.tendsto_inner_familyClass _ U Y X
    have h2 := HilbertUltra.tendsto_inner_familyClass _ U Y' a
    have heq (i : I) : ⟪Y.val i,X.val i⟫_ℝ = ⟪Y'.val i,a.val i⟫_ℝ :=
      roleTensorGrade_adjoint (M i) (a.val i) (Y.val i)
    simp_rw [heq] at h1
    exact (tendsto_nhds_unique h1 h2).trans h0
  | zero => exact inner_zero_left _
  | add x y _ _ hx hy => rw [inner_add_left,hx,hy,add_zero]
  | smul c x _ hx => rw [real_inner_smul_left,hx,mul_zero]

end Green17.SymmetricChaos
end
