import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M000

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.LinearAlgebra.Determinant.AlternatingMap
section
open Set Matrix Module
variable {R M N ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [Fintype ι] [DecidableEq ι] (f : M [⋀^ι]→ₗ[R] N)
theorem AlternatingMap.apply_eq_det_smul (e : Basis ι R M) (θ : ι → M) : f θ = e.det θ • f e := by
  suffices f = e.det.smulRight (f e) from congr($this θ)
  refine e.ext_alternating fun i hi ↦ ?_
  lift i to Equiv.Perm ι using hi.bijective_of_finite
  simp [← Function.comp_def e i, map_perm, e.det_self]
theorem AlternatingMap.map_sum_smul_eq_det_smul (A : Matrix ι ι R) (v : ι → M) :
    f (fun i => ∑ j, A i j • v j) = A.det • f v := by
  simpa [Pi.basisFun_det] using!
    (f.compLinearMap (Fintype.linearCombination R v)).apply_eq_det_smul (Pi.basisFun R ι) A
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
theorem Matrix.det_mul_eq_sum {κ : Type*} [Fintype κ] (A : Matrix ι κ R) (B : Matrix κ ι R) :
    (A * B).det = ∑ J : ι → κ, (∏ l, B (J l) l) * (A.submatrix id J).det := by
  simp [det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib,
    Finset.sum_comm (α := Equiv.Perm ι), mul_comm, mul_assoc]
open Submodule in
theorem AlternatingMap.exists_eq_sum_smul {m : ℕ} {Ψ : V [⋀^Fin m]→ₗ[K] K} (ne : Ψ ≠ 0)
    (lt : m < finrank K V) : ∃ E ≠ (0 : V [⋀^Fin (m + 1)]→ₗ[K] V),
      ∀ θ, E θ = ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) • Ψ (j.removeNth θ) • θ j := by
  let E := alternatizeUncurryFin
    { toFun := Ψ.smulRight (M₂ := V)
      map_add' _ _ := ext fun _ ↦ smul_add ..
      map_smul' _ _ := ext fun _ ↦ smul_comm .. }
  refine ⟨E, fun zero ↦ ne (ext fun x ↦ ?_), fun _ ↦ alternatizeUncurryFin_apply ..⟩
  obtain ⟨y, hy⟩ : ∃ y, y ∉ span K (range x) := by
    by_contra! spans
    simpa [lt.not_ge] using finrank_le_of_span_eq_top (eq_top_iff'.2 spans)
  let π := (span K (range x)).mkQ
  have kills (j) : π (x j) = 0 := by simp [π, mem_span_of_mem]
  have value : Ψ x • π y = 0 := by
    simpa [E, alternatizeUncurryFin_apply, Fin.sum_univ_succ, kills] using
      congr(π ($zero (Fin.cons y x)))
  simpa [π, hy] using value
theorem LinearIndependent.ιMulti_ne_zero {p : ℕ} {v : Fin p → V} (hv : LinearIndependent K v) :
    exteriorPower.ιMulti K p v ≠ 0 := by
  simpa [exteriorPower.ιMulti_family] using
    (exteriorPower.ιMulti_family_linearIndependent_field p hv).ne_zero
      (powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin p)).toOrderEmbedding)
theorem exteriorPower.isTorsionFree_of_projective [Module.Finite R M] [Projective R M] {n : ℕ} :
    IsTorsionFree R (⋀[R]^n M) := by
  obtain ⟨m, f, g, -, -, retract⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  exact (exteriorPower.map_injective (n := n) f retract).moduleIsTorsionFree _
    (LinearMap.map_smul _)
end

-- Lib.LinearAlgebra.Determinant.Pivoting
section
variable {ι : Type*}
theorem Submodule.exists_ne_zero_apply_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {n : ℕ} {U : Fin n → Submodule K V}
    (large : ∀ i, n ≤ Module.finrank K (U i) + i) (π : V → Module.Dual K V) :
    ∃ u : Fin n → V, ∀ i, u i ≠ 0 ∧ u i ∈ U i ∧ ∀ j > i, π (u j) (u i) = 0 := by
  induction n with
  | zero => exact ⟨0, nofun⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (U := Fin.tail U) fun i ↦ Nat.le_of_succ_le_succ (large i.succ)
    let forms : U 0 →ₗ[K] Fin n → K := .pi fun j ↦ (π (u j)).domRestrict (U 0)
    have fewer : Module.finrank K (Fin n → K) < Module.finrank K (U 0) := by simpa using large 0
    obtain ⟨x, zero : forms x = 0, ne⟩ :=
      (Submodule.ne_bot_iff _).1 (forms.ker_ne_bot_of_finrank_lt fewer)
    refine ⟨Fin.cons x u, Fin.cases ?_ ?_⟩
    · simpa [Fin.forall_fin_succ, ne, forms, funext_iff] using zero
    · simpa [Fin.forall_fin_succ, Fin.tail] using hu
theorem Matrix.BlockTriangular.det_congr {R α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder α] {A B : Matrix ι ι R} {b : ι → α} (hB : B.BlockTriangular b)
    (eq : ∀ i j, b j ≤ b i → A i j = B i j) : A.det = B.det := by
  have hA : A.BlockTriangular b := fun i j lt => (eq i j lt.le).trans (hB lt)
  have blocks (a : α) : A.toSquareBlock b a = B.toSquareBlock b a :=
    Matrix.ext fun i j => eq i j (j.2.trans i.2.symm).le
  simp only [hA.det, hB.det, blocks]
theorem Matrix.det_eq_prod_diag_of_triangular {R α : Type*} [CommRing R] [PartialOrder α]
    [Fintype ι] [DecidableEq ι] {t : Matrix ι ι R} (level : ι → α)
    (triangular : ∀ i j, t i j ≠ 0 → i = j ∨ level j < level i) : t.det = ∏ i, t i i := by
  rw [← det_diagonal]
  refine (blockTriangular_diagonal (b := OrderDual.toDual ∘ toLinearExtension ∘ level) _).det_congr
    fun i j le => ?_
  have : ¬ level j < level i := fun lt =>
    (toLinearExtension.monotone.strictMono_of_injective Function.injective_id lt).not_ge le
  grind [diagonal_apply]
end

-- Lib.LinearAlgebra.Rank.Basic
section
open Module Function
namespace Module.Basis
variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis ι K V) {s t : Set V}
include e
theorem exists_subset_range_subset (hs : LinearIndepOn K id s) (subset : s ⊆ t)
    (spans : ⊤ ≤ Submodule.span K t) : ∃ b : Basis ι K V, s ⊆ .range b ∧ .range b ⊆ t := by
  let b := extendLe hs subset spans
  use b.reindex (b.indexEquiv e)
  rw [range_reindex]
  exact ⟨subset_extendLe .., extendLe_subset ..⟩
theorem exists_forall_mem_of_span_eq_top (spans : Submodule.span K s = ⊤) :
    ∃ b : Basis ι K V, ∀ i, b i ∈ s := by
  simpa [Set.range_subset_iff] using
    e.exists_subset_range_subset (linearIndepOn_empty ..) s.empty_subset spans.ge
end Module.Basis
open Set in
theorem Submodule.exists_span_image_le {K V τ : Type*} [Field K] [Fintype τ] {A : Set V}
    {a : V} (ha : a ∈ A)
    (ψ : V → τ → K) : ∃ v : τ → V, (∀ b, v b ∈ A) ∧ span K (ψ '' A) ≤ span K (range (ψ ∘ v)) := by
  obtain ⟨κ, b, -, spans, independent⟩ := exists_linearIndependent' K fun x : A ↦ ψ x
  obtain ⟨e⟩ : Nonempty (κ ↪ τ) :=
    Cardinal.lift_mk_le'.1 (by simpa using independent.cardinal_lift_le_rank)
  obtain ⟨v, rfl : v ∘ e = b⟩ := e.injective.surjective_comp_right' (fun _ ↦ ⟨a, ha⟩) b
  rw [image_eq_range, ← spans]
  exact ⟨(v ·), fun t ↦ (v t).2, span_mono (range_comp_subset_range e fun t ↦ ψ (v t))⟩
def Submodule.IsSpannedBy {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (M : Submodule K V)
    (p : V → Prop) : Prop :=
  M ≤ span K {x ∈ M | p x}
namespace Submodule.IsSpannedBy
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {M : Submodule K V} {p p' : V → Prop}
theorem span_eq (h : M.IsSpannedBy p) : span K {x ∈ M | p x} = M :=
  le_antisymm (span_le.2 (Set.sep_subset ..)) h
theorem exists_basis [Module.Finite K V] (h : M.IsSpannedBy p) : ∃ b : Fin (Module.finrank K M) → V,
    (∀ i, p (b i)) ∧ Submodule.span K (Set.range b) = M ∧ LinearIndependent K b := by
  obtain ⟨b, mem, basis⟩ := h.span_eq ▸ exists_fun_fin_finrank_span_eq K {x ∈ M | p x}
  exact ⟨b, fun i ↦ (mem i).2, basis⟩
theorem mono (h : M.IsSpannedBy p) (imp : ∀ x, p x → p' x) : M.IsSpannedBy p' :=
  h.trans (span_mono fun x ↦ .imp_right (imp x))
protected theorem sup {N : Submodule K V} (h : M.IsSpannedBy p) (h' : N.IsSpannedBy p) :
    (M ⊔ N).IsSpannedBy p :=
  sup_le (h.trans (span_mono fun _ ↦ .imp_left mem_sup_left))
    (h'.trans (span_mono fun _ ↦ .imp_left mem_sup_right))
protected theorem span {S : Set V} (hS : ∀ x ∈ S, p x) : (span K S).IsSpannedBy p :=
  span_mono fun x hx ↦ ⟨subset_span hx, hS x hx⟩
protected theorem map (h : M.IsSpannedBy p) (f : V →ₗ[K] W) {q : W → Prop}
    (imp : ∀ x, p x → q (f x)) : (M.map f).IsSpannedBy q :=
  map_le_iff_le_comap.2 <| h.trans <| span_le.2 fun x hx ↦
    subset_span ⟨mem_map_of_mem hx.1, imp x hx.2⟩
end Submodule.IsSpannedBy
theorem MultilinearMap.map_mem_of_mem_span {R κ M N : Type*} [CommRing R] [Fintype κ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : (κ → M) →ₘₗ[R] N) {G : κ → Set M} {W : Submodule R N}
    (hG : ∀ x, (∀ k, x k ∈ G k) → f x ∈ W) {y : κ → M}
    (hy : ∀ k, y k ∈ Submodule.span R (G k)) : f y ∈ W := by
  classical
  choose n c g eq using fun k ↦ Submodule.mem_span_set'.1 (hy k)
  rw [← funext eq, f.map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [f.map_smul_univ]
  exact W.smul_mem _ (hG _ fun k ↦ (g k (r k)).2)
namespace Submodule
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
theorem finrank_map_add_finrank_inf_ker (W : Submodule K V) [Module.Finite K W] (f : V →ₗ[K] V') :
    finrank K (W.map f) + finrank K ↥(W ⊓ LinearMap.ker f) = finrank K W := by
  simpa [← finrank_eq_rank, ← Nat.cast_add] using f.lift_rank_map_add_rank_inf_ker W
theorem finrank_map_of_forall_eq_zero {W : Submodule K V} {f : V →ₗ[K] V'}
    (separates : ∀ x ∈ W, f x = 0 → x = 0) : finrank K (W.map f) = finrank K W := by
  rw [← f.range_domRestrict, LinearMap.finrank_range_of_inj]
  simpa [injective_iff_map_eq_zero]
theorem rank_map_le_of_ker {K V U W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] {E : Submodule K V}
    {f : V →ₗ[K] U} {g : V →ₗ[K] W} (zero : ∀ x ∈ E, g x = 0 → f x = 0) :
    Module.rank K (E.map f) ≤ Module.rank K (E.map g) := by
  have le : (g.domRestrict E).ker ≤ (f.domRestrict E).ker := fun x ↦ zero x x.2
  rw [← f.range_domRestrict, ← g.range_domRestrict, ← (LinearMap.quotKerEquivRange _).rank_eq,
    ← (LinearMap.quotKerEquivRange _).rank_eq]
  exact (factor le).rank_le_of_surjective (factor_surjective le)
end Submodule
section
namespace Matrix
end Matrix
open Matrix
section ColumnSpace
variable {R m r : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype m] [Fintype r]
theorem Matrix.exists_range_mulVecLin_eq_of_finrank_le {L : Submodule R (m → R)}
    (le : Module.finrank R L ≤ Fintype.card r) : ∃ C : Matrix m r R, C.mulVecLin.range = L := by
  classical
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le le
  let e : (r → R) ≃ₗ[R] L × (Fin k → R) := .ofFinrankEq _ _ (by simp [eq])
  refine ⟨(L.subtype ∘ₗ .fst R L _ ∘ₗ e.toLinearMap).toMatrix', ?_⟩
  simp [← toLin'_apply', LinearMap.range_comp, Submodule.map_top]
theorem Matrix.exists_range_mulVecLin_eq (L : Submodule R (m → R)) :
    ∃ C : Matrix m m R, C.mulVecLin.range = L :=
  exists_range_mulVecLin_eq_of_finrank_le (by simpa using L.finrank_le)
end ColumnSpace
section Complement
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {G : Matrix ι ι R}
  {U : Submodule R (ι → R)} {a : ι → R}
variable (G U) in
def Matrix.perp : Submodule R (ι → R) := G.toBilin'.orthogonal U
theorem Matrix.mem_perp : a ∈ G.perp U ↔ ∀ x ∈ U, x ⬝ᵥ G *ᵥ a = 0 := by
  simp [perp, toBilin'_apply']
theorem Matrix.mem_perp_span {S : Set (ι → R)} : a ∈ G.perp (.span R S) ↔ ∀ x ∈ S, x ⬝ᵥ G *ᵥ a = 0 :=
  Submodule.mem_orthogonalBilin_span.trans (by simp [toBilin'_apply'])
theorem Matrix.mem_perp_range {κ : Type*} [Fintype κ] {B : Matrix ι κ R} :
    a ∈ G.perp B.mulVecLin.range ↔ (Bᵀ * G) *ᵥ a = 0 := by
  rw [range_mulVecLin, mem_perp_span, Set.forall_mem_range, ← mulVec_mulVec, funext_iff]
  rfl
theorem Matrix.perp_perp {K : Type*} [Field K] {G : Matrix ι ι K} (unit : IsUnit G) (symm : G.IsSymm)
    (W : Submodule K (ι → K)) : G.perp (G.perp W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
      ((isUnit_iff_isUnit_det _).1 unit).ne_zero) (isSymm_toBilin'_iff_isSymm.2 symm).isRefl W
end Complement
variable {α ι K : Type*} [Fintype ι] [Field K]
section Maximal
variable [DecidableEq ι]
theorem LinearIndependent.det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {v : ι → ι → R}
    (hv : LinearIndependent R v) : (of v).det ≠ 0 :=
  nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row hv)
theorem Matrix.exists_det_ne_zero_of_span_eq_top {g : α → ι → K}
    (span_eq : Submodule.span K (Set.range g) = ⊤) : ∃ p : ι → α, (of fun i ↦ g (p i)).det ≠ 0 := by
  obtain ⟨e, mem⟩ := (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top span_eq
  choose p eq using mem
  use p
  simpa only [eq] using! e.linearIndependent.det_ne_zero
theorem linearIndependent_iff_exists_det_ne_zero {v : ι → α → K} :
    LinearIndependent K v ↔ ∃ r : ι → α, (of fun i j ↦ v i (r j)).det ≠ 0 := by
  refine ⟨fun independent ↦ ?_, fun ⟨r, det_ne⟩ ↦
    (linearIndependent_rows_of_det_ne_zero det_ne).of_comp (LinearMap.funLeft K K r)⟩
  obtain ⟨r, det_ne⟩ :=
    exists_det_ne_zero_of_span_eq_top (span_flip_eq_top_iff_linearIndependent.2 independent)
  exact ⟨r, by rwa [← det_transpose]⟩
theorem Matrix.exists_forall_mem_det_ne_zero_of_mem_span {R : Type*} [CommRing R] {A : Matrix α ι R}
    {S : ι → Set α} {M : Matrix ι ι R} (ne : M.det ≠ 0)
    (mem : ∀ i, M i ∈ Submodule.span R (A '' S i)) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  contrapose! ne
  refine detRowAlternating.toMultilinearMap.map_mem_of_mem_span (W := ⊥) (fun C hC ↦ ?_) mem
  choose p hp eq using hC
  exact funext eq ▸ ne p hp
theorem Matrix.exists_forall_mem_det_ne_zero {A : Matrix α ι K} {S : ι → Set α} {M : Matrix ι ι K}
    (ne : M.det ≠ 0) (implied : ∀ i x, (∀ a ∈ S i, A a ⬝ᵥ x = 0) → M i ⬝ᵥ x = 0) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  refine exists_forall_mem_det_ne_zero_of_mem_span ne fun i ↦ ?_
  rw [← perp_perp isUnit_one isSymm_one (.span ..), mem_perp]
  simp only [mem_perp_span, one_mulVec]
  exact fun x hx ↦ dotProduct_comm x _ ▸ implied i x fun a ha ↦ hx _ ⟨a, ha, rfl⟩
variable {R C : Type*} [CommRing R] [Preorder C] {A : Matrix α ι R} {cost : α → C} {r : ι → α}
  (best : MinimalFor (fun r ↦ (A.submatrix r id).det ≠ 0) (cost ∘ ·) r)
include best
theorem Matrix.det_eq_of_sub_mem_span_cheaper {B : Matrix ι ι R}
    (hB : ∀ i, B i - A (r i) ∈ Submodule.span R (A '' {a | cost a < cost (r i)})) :
    B.det = (A.submatrix r id).det := by
  let M (i) := A (r i)
  let E (i) := B i - M i
  have expand : B.det = ∑ t : Finset ι, det (t.piecewise E M) := by
    rw [← sub_add_cancel B M]
    exact detRowAlternating.toMultilinearMap.map_add_univ E M
  have mixed (t : Finset ι) (ht : t ≠ ∅) : det (t.piecewise E M) = 0 := by
    by_contra ne
    let S (i) := {a | cost a ≤ cost (r i) ∧ (i ∈ t → cost a < cost (r i))}
    have mem (i) : t.piecewise E M i ∈ Submodule.span R (A '' S i) := by
      by_cases hi : i ∈ t
      · simpa [S, hi, and_iff_right_of_imp le_of_lt] using hB i
      · exact Submodule.subset_span ⟨r i, by simp [S, hi, M]⟩
    obtain ⟨p, hp, minor_ne⟩ := exists_forall_mem_det_ne_zero_of_mem_span ne mem
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 ht
    have cheaper : cost ∘ p < cost ∘ r := Pi.lt_def.2 ⟨fun i ↦ (hp i).1, j, (hp j).2 hj⟩
    exact best.not_prop_of_lt cheaper minor_ne
  rw [expand, Fintype.sum_eq_single ∅ mixed, Finset.piecewise_empty]
  rfl
theorem Matrix.smul_notMem_span_cheaper [IsDomain R] {c : R} (hc : c ≠ 0) (j : ι) :
    c • A (r j) ∉ Submodule.span R (A '' {a | cost a < cost (r j)}) := fun mem ↦ by
  let M := A.submatrix r id
  have row (i) : M i = A (r i) := rfl
  have same : (M.updateRow j ((c + 1) • M j)).det = M.det :=
    det_eq_of_sub_mem_span_cheaper best fun i ↦ by
      by_cases i = j <;> simp [*, add_smul]
  simp [det_updateRow_smul, add_mul, hc, M, best.prop] at same
end Maximal
theorem Matrix.exists_det_ne_zero_of_le_finrank {s : Set (α → K)} {r : ℕ}
    [FiniteDimensional K (Submodule.span K s)] (le : r ≤ Module.finrank K (Submodule.span K s)) :
    ∃ c : Fin r → α → K, (∀ j, c j ∈ s) ∧ ∃ row : Fin r →
      α, (of fun i j ↦ c j (row i)).det ≠ 0 := by
  obtain ⟨b, mem, -, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq K s
  obtain ⟨row, det_ne⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 (independent.comp _ (Fin.castLE_injective le))
  exact ⟨_, fun _ ↦ mem _, row, (det_transpose _).symm.trans_ne det_ne⟩
theorem Matrix.le_rank_iff_exists_submatrix_det_ne_zero {A : Matrix α ι K} {r : ℕ} :
    r ≤ A.rank ↔ ∃ (row : Fin r → α) (col : Fin r → ι), (A.submatrix row col).det ≠ 0 := by
  refine ⟨fun le ↦ ?_, fun ⟨row, col, h⟩ ↦ by
    simpa [rank_of_det_ne_zero h] using rank_submatrix_le A row col⟩
  have := FiniteDimensional.span_of_finite K (Set.finite_range A.col)
  obtain ⟨c, mem, row, det_ne⟩ :=
    exists_det_ne_zero_of_le_finrank (le.trans_eq A.rank_eq_finrank_span_cols)
  choose col eq using mem
  obtain rfl : A.col ∘ col = c := funext eq
  exact ⟨row, col, det_ne⟩
end
end

-- Lib.LinearAlgebra.Determinant.BestBasis
section
open Module Set Submodule
variable {K V F Γ ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Module.Basis
variable [Fintype ι] [DecidableEq ι]
section Ring
variable {R : Type*} [CommRing R] [Module R V] (e : Basis ι R V)
theorem det_smul_eq_sum (θ : ι → V) (x : V) :
    e.det θ • x = ∑ l, e.det (Function.update θ l x) • θ l := by
  refine e.ext_elem fun i ↦ ?_
  simpa [det_apply, toMatrix_update, Matrix.mulVec, dotProduct, Matrix.cramer_apply, toMatrix_apply,
    mul_comm] using congrFun ((e.toMatrix θ).mulVec_cramer (e.repr x)).symm i
theorem det_update (b : Basis ι R V) (i : ι) (x : V) :
    e.det (Function.update b i x) = e.det b * b.repr x i := by
  simpa [Finsupp.single_apply] using (have eqStep1 := e.det_smul_eq_sum b x; congr(b.repr ($eqStep1) i)).symm
theorem exists_coe_eq {x : ι → V} (unit : IsUnit (e.det x)) : ∃ b : Basis ι R V, ⇑b = x :=
  have ⟨independent, spans⟩ := e.is_basis_iff_det.2 unit
  ⟨.mk independent spans.ge, Basis.coe_mk ..⟩
end Ring
end Module.Basis
namespace Matrix
variable {R : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] (A : Matrix κ ι R) (I : κ → ι)
def maximalMinor : R := (A.submatrix id I).det
theorem adjugate_submatrix_mul_apply_eq_maximalMinor (j : κ) (c : ι) :
    ((A.submatrix id I).adjugate * A) j c = A.maximalMinor (Function.update I j c) := by
  have columns :
      A.submatrix id (Function.update I j c) = (A.submatrix id I).updateCol j (A · c) :=
    funext fun i ↦ Function.comp_update (A i) I j c
  rw [maximalMinor, columns, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl
theorem inv_submatrix_mul_apply (A : Matrix κ ι K) (j : κ) (c : ι) :
    ((A.submatrix id I)⁻¹ * A) j c =
      A.maximalMinor (Function.update I j c) / A.maximalMinor I := by
  show _ = _ / (A.submatrix id I).det
  simp [inv_def, ← adjugate_submatrix_mul_apply_eq_maximalMinor, inv_mul_eq_div]
end Matrix
theorem Module.Basis.exists_echelon_of_maximalMinor_ne_zero [Fintype κ] [DecidableEq κ]
    (e : Basis κ K V) (φ : V →ₗ[K] ι → K) {A : Matrix κ ι K} {p : κ → ι}
    (ne : A.maximalMinor p ≠ 0) (rows : ∀ j, φ (e j) = A j) :
    ∃ b : Basis κ K V, (∀ j l, φ (b j) (p l) = if j = l then 1 else 0) ∧
      ∀ j i, φ (b j) i = ((A.submatrix id p)⁻¹ * A) j i := by
  set B := A.submatrix id p
  obtain ⟨b, hb⟩ := e.exists_coe_eq (x := fun j ↦ ∑ l, B⁻¹ j l • e l) <| by
    simpa [e.det.map_sum_smul_eq_det_smul, e.det_self] using! ne
  have entry (j i) : φ (b j) i = (B⁻¹ * A) j i := by simp [hb, rows, Matrix.mul_apply]
  exact ⟨b, fun j l ↦ (entry ..).trans (have eqStep1 := B.nonsing_inv_mul ne.isUnit; congr(($eqStep1) j l)), entry⟩
variable [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ] [ZeroLEOneClass Γ]
  [FunLike F K Γ] [MonoidWithZeroHomClass F K Γ] (v : F) [Fintype κ] [DecidableEq κ] [Finite ι]
theorem Matrix.exists_abs_inv_mul_le_one {A : Matrix κ ι K} (hA : LinearIndependent K A.row) :
    ∃ p : κ → ι, (A.submatrix id p).det ≠ 0 ∧ ∀ j i, v (((A.submatrix id p)⁻¹ * A) j i) ≤ 1 := by
  obtain ⟨p₀, ne : A.maximalMinor p₀ ≠ 0⟩ := linearIndependent_iff_exists_det_ne_zero.1 hA
  have : Nonempty (κ → ι) := ⟨p₀⟩
  obtain ⟨p, largest⟩ := Finite.exists_max fun p ↦ v (A.maximalMinor p / A.maximalMinor p₀)
  have pos : 0 < v (A.maximalMinor p / A.maximalMinor p₀) := (largest p₀).trans_lt' (by simp [ne])
  refine ⟨p, fun zero : A.maximalMinor p = 0 ↦ by simp [zero] at pos, fun j i ↦ ?_⟩
  rw [inv_submatrix_mul_apply, ← div_div_div_cancel_right₀ ne, map_div₀, div_eq_inv_mul,
    inv_mul_le_one₀ pos]
  exact largest _
theorem Module.Basis.exists_echelon_le_one (e : Basis κ K V) {φ : V →ₗ[K] ι → K}
    (hφ : Function.Injective φ) : ∃ (b : Basis κ K V) (p : κ → ι),
      (∀ j i, v (φ (b j) i) ≤ 1) ∧ ∀ j l, φ (b j) (p l) = if j = l then 1 else 0 := by
  obtain ⟨p, det_ne, small⟩ := (Matrix.of (φ ∘ e)).exists_abs_inv_mul_le_one v
    (e.linearIndependent.map' φ (LinearMap.ker_eq_bot.2 hφ))
  obtain ⟨b, dual, entry⟩ := e.exists_echelon_of_maximalMinor_ne_zero φ det_ne fun _ ↦ rfl
  exact ⟨b, p, by simpa only [entry] using small, dual⟩
end

-- Lib.LinearAlgebra.Integral.IntegerMatrix
section
namespace Matrix
instance instIsTorsionFree {m n R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (Matrix m n M) :=
  inferInstanceAs (Module.IsTorsionFree R (m → n → M))
variable {l m n : Type} [Fintype m]
theorem intCast_comp_mulVec {ι κ R : Type*} [Fintype ι] [Ring R] (A : Matrix κ ι ℤ) (a : ι → ℤ) :
    ((↑) ∘ (A *ᵥ a) : κ → R) = A.map (↑) *ᵥ ((↑) ∘ a) :=
  funext ((Int.castRingHom R).map_mulVec A a)
theorem map_intCast_adjugate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι ℤ) : A.adjugate.map ((↑) : ℤ → R) = (A.map (↑)).adjugate :=
  (Int.castRingHom R).map_adjugate A
theorem map_zmod_eq_iff {ι κ : Type*} {Y Z : Matrix ι κ ℤ} {N : ℕ} :
    Y.map ((↑) : ℤ → ZMod N) = Z.map (↑) ↔ ∃ A, Z - Y = N • A := by
  simp only [← ext_iff, map_apply, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_def, Classical.skolem]
  rfl
theorem map_zmod_eq_one_iff {l : Type*} [DecidableEq l] {T : Matrix l l ℤ} {N : ℕ} :
    T.map ((↑) : ℤ → ZMod N) = 1 ↔ ∃ A, T = 1 + N • A := by
  simp only [← sub_eq_iff_eq_add', ← map_zmod_eq_iff]
  simp [eq_comm]
theorem eq_zero_of_forall_exists_eq_nsmul {ι κ : Type*} {A : Matrix ι κ ℤ}
    (divisible : ∀ d : ℕ, ∃ N > d, ∃ Y, A = N • Y) : A = 0 := by
  ext i k
  obtain ⟨N, lt, Y, eq⟩ := divisible (A i k).natAbs
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨Y i k, congrFun₂ eq i k⟩ lt
theorem mul_left_cancel_of_mulVec_injective {R : Type*} [Semiring R] {A : Matrix l m R}
    (injective : Function.Injective A.mulVec) {X Y : Matrix m n R} (mul_eq : A * X = A * Y) :
    X = Y :=
  ext_col fun j ↦ injective (funext fun i ↦ congrFun₂ mul_eq i j)
theorem isUnit_map_intCast [DecidableEq m] (K : Type) [Field K] [CharZero K] {G : Matrix m m ℤ}
    (det : G.det ≠ 0) : IsUnit (G.map (Int.cast : ℤ → K)) := by
  rwa [isUnit_iff_isUnit_det, ← Int.cast_det, isUnit_iff_ne_zero, Int.cast_ne_zero]
theorem bijective_mulVec_map_intCast [DecidableEq m] {ψ : Matrix m m ℤ} (det_ne : ψ.det ≠ 0) :
    Function.Bijective (ψ.map (Int.cast : ℤ → ℝ)).mulVec :=
  have unit := isUnit_map_intCast ℝ det_ne
  ⟨mulVec_injective_of_isUnit unit, mulVec_surjective_iff_isUnit.mpr unit⟩
theorem natAbs_det_nsmul [DecidableEq m] (k : ℕ) (B : Matrix m m ℤ) :
    (k • B).det.natAbs = k ^ Fintype.card m * B.det.natAbs := by
  rw [← natCast_zsmul, det_smul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
theorem natCard_quotient_range_mulVecLin [DecidableEq m] {B : Matrix m m ℤ} (det_ne : B.det ≠ 0) :
    Nat.card ((m → ℤ) ⧸ B.mulVecLin.range) = B.det.natAbs := by
  rw [← LinearMap.det_toLin' B]
  exact (B.mulVecLin.range.natAbs_det_equiv
    (LinearEquiv.ofInjective _ (mulVec_injective_of_det_ne_zero det_ne))).symm
variable [Fintype l]
theorem exists_mul_eq_smul_one_of_injective [DecidableEq m] {A : Matrix l m ℤ}
    (injective : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ (k : ℕ) (_ : NeZero k) (B : Matrix m l ℤ), B * A = k • 1 := by
  have posDef : ((Aᵀ * A).map (Int.cast : ℤ → ℝ)).PosDef := by
    simpa [map_mul_intCast, transpose_map] using PosDef.conjTranspose_mul_self _ injective
  have det_pos : 0 < (Aᵀ * A).det := by
    simpa only [← Int.cast_det, Int.cast_pos] using posDef.det_pos
  refine ⟨(Aᵀ * A).det.natAbs, ⟨by positivity⟩, (Aᵀ * A).adjugate * Aᵀ, ?_⟩
  rw [Matrix.mul_assoc, adjugate_mul, ← natCast_zsmul, Int.natAbs_of_nonneg det_pos.le]
end Matrix
theorem Int.exists_dotProduct_eq_zero_norm_le {μ : Type} [Fintype μ] [Nonempty μ] {d : ℕ}
    {M : Fin d → μ → ℤ} (half : 2 * d ≤ Fintype.card μ) {U : ℝ} (hU : 1 ≤ U)
    (hM : ∀ j, ‖M j‖ ≤ U) :
    ∃ c ≠ 0, (∀ j, M j ⬝ᵥ c = 0) ∧ ‖c‖ ≤ Fintype.card μ * U := by
  set n := Fintype.card μ
  have hn : (1 : ℝ) ≤ n := mod_cast Fintype.card_pos
  obtain rfl | pos := d.eq_zero_or_pos
  · exact ⟨1, one_ne_zero, by simp, by simpa using by bound⟩
  obtain ⟨c, ne, zero, le⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le (.of M) (by simpa using by omega) (by simpa)
  have d_le : (d : ℝ) ≤ n - d := le_sub_iff_add_le.2 (mod_cast by omega)
  refine ⟨c, ne, congrFun zero, ?_⟩
  calc ‖c‖ ≤ (n * max 1 ‖M‖) ^ (d / (n - d) : ℝ) := by simpa using! le
    _ ≤ n * max 1 ‖M‖ := Real.rpow_le_self_of_one_le (by bound)
        (div_le_one_of_le₀ d_le (d.cast_nonneg.trans d_le))
    _ ≤ n * U := by grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 hM, max_eq_right hU]
end

-- Lib.LinearAlgebra.Aeval
section
open Polynomial
theorem Module.End.apply_aeval {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {f : End R V} {g : End R W} {T : V →ₗ[R] W}
    (eq : ∀ v, T (f v) = g (T v)) (p : R[X]) (v : V) : T (aeval f p v) = aeval g p (T v) :=
  (LinearMap.ofAEval f ((AEval'.of g).toLinearMap ∘ₗ T)
    fun x ↦ by simp [AEval'.X_smul_of, eq]).map_smul p (AEval'.of f v)
section
namespace Matrix
end Matrix
open Matrix
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
section Semiring
variable {R S : Type*} [CommSemiring R] [CommSemiring S]
theorem Matrix.map_aeval {A : Matrix ι ι R} (φ : R →+* S) (p : R[X]) :
    (aeval A p).map φ = aeval (A.map φ) (p.map φ) :=
  map_aeval_eq_aeval_map (ψ := φ.mapMatrix)
    (RingHom.ext fun c => by simp [algebraMap_eq_diagonal, Pi.algebraMap_def]) p A
theorem Matrix.aeval_mulVecLin (A : Matrix ι ι R) (p : R[X]) :
    aeval A.mulVecLin p = (aeval A p).mulVecLin :=
  aeval_algHom_apply toLinAlgEquiv' A p
variable {A : Matrix ι ι S} {B : Matrix κ κ S} {X : Matrix ι κ S}
theorem Matrix.pow_mul_eq_mul_pow_of_mul_eq_mul (intertwines : A * X = X * B) (m : ℕ) :
    A ^ m * X = X * B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_assoc, intertwines, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
variable [Algebra R S]
theorem Matrix.aeval_intertwine (intertwines : A * X = X * B) (p : Polynomial R) :
    aeval A p * X = X * aeval B p := by
  simp only [aeval_eq_sum_range, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    pow_mul_eq_mul_pow_of_mul_eq_mul intertwines]
end Semiring
variable {K L : Type*} [Field K] [Field L] {A : Matrix ι ι K} (φ : K →+* L)
theorem Algebra.lie_mem_adjoin {R B ι : Type*} [CommRing R] [Ring B] [Algebra R B]
    {g a' : ι → B} {a z : B} (conj : ∀ i, a' i * g i = g i * a)
    (sub_mem : ∀ i, a' i - a ∈ Algebra.adjoin R (Set.range g))
    (mem : z ∈ Algebra.adjoin R (Set.range g)) : ⁅a, z⁆ ∈ Algebra.adjoin R (Set.range g) := by
  induction mem using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simpa [Ring.lie_def, sub_mul, conj] using
      neg_mem (mul_mem (sub_mem i) (Algebra.subset_adjoin ⟨i, rfl⟩))
  | algebraMap c => simp [Ring.lie_def, Algebra.commutes]
  | add x y _ _ hx hy =>
    simpa [Ring.lie_def, mul_add, add_mul, add_sub_add_comm] using add_mem hx hy
  | mul x y x_mem y_mem hx hy =>
    simpa [Ring.lie_def, mul_sub, sub_mul, mul_assoc] using add_mem (mul_mem hx y_mem) (mul_mem x_mem hy)
section
variable {R : Type*} [CommRing R] {A X : Matrix ι ι R} {W : Submodule R (ι → R)}
theorem Matrix.mulVec_mem_of_mem_adjoin {S} (mem : A ∈ Algebra.adjoin R S)
    (stable : ∀ X ∈ S, ∀ w ∈ W, X *ᵥ w ∈ W) : ∀ w ∈ W, A *ᵥ w ∈ W := by
  induction mem using Algebra.adjoin_induction with
  | mem x hx => exact stable x hx
  | algebraMap c => simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using fun w => W.smul_mem c
  | add x y _ _ hx hy => exact fun w hw => add_mulVec x y w ▸ add_mem (hx w hw) (hy w hw)
  | mul x y _ _ hx hy => exact fun w hw => mulVec_mulVec w x y ▸ hx _ (hy w hw)
theorem Matrix.mulVec_mem_of_mem_adjoin_singleton (mem : A ∈ Algebra.adjoin R {X})
    (stable : ∀ w ∈ W, X *ᵥ w ∈ W) : ∀ w ∈ W, A *ᵥ w ∈ W :=
  mulVec_mem_of_mem_adjoin mem (by simpa)
end
theorem Matrix.map_mem_adjoin {S : Set (Matrix ι ι K)} (mem : A ∈ Algebra.adjoin K S) :
    A.map φ ∈ Algebra.adjoin L ((·.map φ) '' S) := by
  let := φ.toAlgebra
  rw [← Algebra.adjoin_adjoin_of_tower K]
  exact Algebra.subset_adjoin (((Algebra.ofId K L).mapMatrix.map_adjoin S).le ⟨A, mem, rfl⟩)
theorem Matrix.aeval_mulVec_eq_eval_smul {S : Type*} [CommRing S] {A : Matrix ι ι S} {v : ι → S} {a : S}
    (eigen : A *ᵥ v = a • v) (p : S[X]) : aeval A p *ᵥ v = p.eval a • v := by
  simpa [aeval_mulVecLin] using Module.End.aeval_apply_of_mem_apply_eq_smul (f := A.mulVecLin) eigen
theorem Matrix.mem_spectrum_iff_exists_mulVec_eq {a : K} :
    a ∈ spectrum K A ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = a • v := by
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp [and_comm]
theorem SemiconjBy.trace_eq {R : Type*} [CommRing R] {g A B : Matrix ι ι R}
    (eq : SemiconjBy g A B) (unit : IsUnit g) : B.trace = A.trace := by
  rw [← trace_conj unit A, eq, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 unit)]
theorem IsIdempotentElem.trace_eq_rank (idem : IsIdempotentElem A) : A.trace = A.rank := by
  rw [← trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ (idem.map toLinAlgEquiv')).trace
end
end

-- Lib.LinearAlgebra.MatrixOnTuples
section
universe u
namespace Sum
variable {α β γ : Type*} {p : (α ⊕ β → γ) → Prop}
theorem exists_fun_iff_exists_elim : (∃ z, p z) ↔ ∃ x y, p (Sum.elim x y) := exists_sum p
theorem forall_fun_iff_forall_elim : (∀ z, p z) ↔ ∀ x y, p (Sum.elim x y) := forall_sum
theorem elim_eq_zero_iff [Zero γ] {x : α → γ} {y : β → γ} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← elim_zero_zero, elim_eq_iff]
end Sum
namespace Matrix
variable {R : Type} [CommRing R] {ι κ μ ν : Type}
def onTuples {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] :
    Matrix κ ι R →ₗ[R] (ι → W) →ₗ[R] (κ → W) :=
  .mk₂ R (fun t x k => ∑ i, t k i • x i)
    (by simp [funext_iff, add_smul, Finset.sum_add_distrib])
    (by simp [funext_iff, mul_smul, Finset.smul_sum])
    (by simp [funext_iff, Finset.sum_add_distrib])
    (fun c => by simp [funext_iff, Finset.smul_sum, smul_comm c])
open Classical in
noncomputable def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R :=
  of fun k i => if i = f k then 1 else 0
variable {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] [Fintype κ]
theorem onTuples_apply (t : Matrix μ ι R) (x : ι → W) (k : μ) :
    t.onTuples x k = ∑ i, t k i • x i := rfl
@[local simp] alias auxUp05291 := onTuples_apply
@[local simp] alias auxUp05292 := Matrix.one_apply
theorem onTuples_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    (s * t).onTuples x = s.onTuples (t.onTuples x) := by
  ext m
  simpa [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm
@[simp] theorem onTuples_one [DecidableEq ι] (x : ι → W) :
    (1 : Matrix ι ι R).onTuples x = x := by
  simp [funext_iff]
theorem onTuples_comp {W' : Type u} [AddCommGroup W'] [Module R W'] (f : W →ₗ[R] W')
    (t : Matrix μ ι R) (x : ι → W) : t.onTuples (f ∘ x) = f ∘ t.onTuples x := by
  simp [funext_iff]
theorem onTuples_fromCols (s : Matrix μ ι R) (t : Matrix μ κ R) (x : ι ⊕ κ → W) :
    (fromCols s t).onTuples x = s.onTuples (x ∘ Sum.inl) + t.onTuples (x ∘ Sum.inr) := by
  simp [funext_iff]
theorem onTuples_fromRows (s : Matrix μ ι R) (t : Matrix ν ι R) (x : ι → W) :
    (fromRows s t).onTuples x = Sum.elim (s.onTuples x) (t.onTuples x) := by
  simp [funext_iff]
theorem onTuples_eq_sum_onTuples_submatrix {τ : κ → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι)
    (t : Matrix μ ι R) (x : ι → W) :
    t.onTuples x = ∑ j, (t.submatrix id (e ∘ .mk j)).onTuples (x ∘ e ∘ .mk j) := by
  simp [funext_iff, ← e.sum_comp, Fintype.sum_sigma]
open scoped Classical
@[simp] theorem onTuples_selectionMatrix (f : μ → ι) (x : ι → W) :
    (selectionMatrix R f).onTuples x = x ∘ f := by
  simp [funext_iff, selectionMatrix]
theorem selectionMatrix_mul (f : μ → ι) (t : Matrix ι ν R) :
    selectionMatrix R f * t = t.submatrix f id := by
  simp [← ext_iff, selectionMatrix, Matrix.mul_apply]
theorem selectionMatrix_map {S : Type} [CommRing S] (φ : R →+* S) (f : μ → ν) :
    (selectionMatrix R f).map φ = selectionMatrix S f := by
  simp [← ext_iff, selectionMatrix]
end Matrix
end

-- Lib.LinearAlgebra.Denominator.FractionField
section
open Matrix
noncomputable section
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {ι κ : Type}
abbrev Matrix.mapAlgebraMap (K : Type) [CommRing K] [Algebra O K] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι K :=
  t.map (algebraMap O K)
variable [Fintype ι] [Fintype κ]
theorem Matrix.exists_mapAlgebraMap_eq_smul [IsFractionRing O K] (A : Matrix κ ι K) :
    ∃ (c : K) (t : Matrix κ ι O), IsUnit c ∧ t.mapAlgebraMap K = c • A := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    fun x : κ × ι => A x.1 x.2
  choose t ht using hc
  exact ⟨algebraMap O K c, of fun k i => t (k, i), IsLocalization.map_units K c,
    Matrix.ext fun k i => (ht (k, i)).trans (Algebra.smul_def _ _)⟩
end
end

-- Lib.LinearAlgebra.BlockMatrix.Diagonal
section
namespace Matrix
variable {ι κ R : Type*} {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} [Fintype ι] [Fintype κ]
theorem PosSemidef.fromBlocks_zero (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (hA.isHermitian.fromBlocks (by simp) hB.isHermitian) fun v ↦ by
    simpa [fromBlocks_mulVec, dotProduct] using add_nonneg (hA.dotProduct_mulVec_nonneg (v ∘ .inl)) (hB.dotProduct_mulVec_nonneg (v ∘ .inr))
theorem PosDef.fromBlocks_zero (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  classical
  simp [(hA.posSemidef.fromBlocks_zero hB.posSemidef).posDef_iff_isUnit, isUnit_fromBlocks_zero₂₁,
    hA.isUnit, hB.isUnit]
variable [DecidableEq ι]
theorem blockDiagonal_mulVec_apply [Semiring R] (A : ι → Matrix κ κ R) (x : κ × ι → R) (a : κ)
    (j : ι) : (blockDiagonal A *ᵥ x) (a, j) = (A j *ᵥ fun b ↦ x (b, j)) a := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]
theorem PosSemidef.blockDiagonal {A : ι → Matrix κ κ ℝ} (hA : ∀ j, (A j).PosSemidef) :
    (blockDiagonal A).PosSemidef := by
  have symm : (Matrix.blockDiagonal A).IsHermitian := by
    simp only [IsHermitian, blockDiagonal_conjTranspose, (hA _).isHermitian.eq]
  refine .of_dotProduct_mulVec_nonneg symm fun x ↦ ?_
  simp only [dotProduct, Fintype.sum_prod_type_right, blockDiagonal_mulVec_apply]
  exact Finset.sum_nonneg fun j _ ↦ (hA j).dotProduct_mulVec_nonneg fun b ↦ x (b, j)
end Matrix
end

-- Lib.LinearAlgebra.PositiveForm.Basic
section
open Filter Topology
open scoped ComplexOrder MatrixOrder
namespace Matrix
variable {m n R : Type*} [Fintype m] [Fintype n]
theorem dotProduct_transpose_mul_mul_mulVec [CommSemiring R] (Q : Matrix m m R)
    (A B : Matrix m n R) (u v : n → R) : u ⬝ᵥ (Aᵀ * Q * B) *ᵥ v = A *ᵥ u ⬝ᵥ Q *ᵥ B *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem mulVec_dotProduct_of_adjoint [CommSemiring R] {Q A A' : Matrix n n R}
    (adjoint : Aᵀ * Q = Q * A') (u v : n → R) : A *ᵥ u ⬝ᵥ Q *ᵥ v = u ⬝ᵥ Q *ᵥ A' *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, adjoint, mulVec_mulVec]
theorem IsSymm.sub_dotProduct_mulVec_sub [CommRing R] {S : Matrix n n R} (hS : S.IsSymm)
    (u v : n → R) :
    (u - v) ⬝ᵥ S *ᵥ (u - v) = u ⬝ᵥ S *ᵥ u - 2 * (v ⬝ᵥ S *ᵥ u) + v ⬝ᵥ S *ᵥ v := by
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub,
    hS.dotProduct_mulVec_comm (x := u) (y := v)]
  ring
theorem PosDef.map_ofReal [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    (Y.map Complex.ofReal).PosDef := by
  refine (PosSemidef.posDef_iff_isUnit ?_).2 (hY.isUnit.map Complex.ofRealHom.mapMatrix)
  obtain ⟨U, rfl : Y = Uᴴ * U⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hY.posSemidef.nonneg
  convert posSemidef_conjTranspose_mul_self (U.map Complex.ofReal)
  ext i j
  simp [Matrix.mul_apply]
section OrderedRing
variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]
theorem PosSemidef.dotProduct_mulVec_sq_le {Q : Matrix n n R} (hQ : Q.PosSemidef) (u v : n → R) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  classical
  have symm : Q.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hQ.isHermitian)
  simpa only [toBilin'_apply'] using Q.toBilin'.apply_sq_le_of_symm
    (fun w ↦ by simpa [toBilin'_apply'] using hQ.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v
theorem PosSemidef.abs_apply_le {H : Matrix n n R} (hH : H.PosSemidef) {b : R}
    (diag_le : ∀ i, H i i ≤ b) (i j : n) : |H i j| ≤ b := by
  classical
  have schwarz : H i j ^ 2 ≤ H i i * H j j := by
    simpa using hH.dotProduct_mulVec_sq_le (Pi.single i 1) (Pi.single j 1)
  have nonneg := hH.diag_nonneg.trans (diag_le i)
  refine abs_le_of_sq_le_sq ?_ nonneg
  grw [schwarz, diag_le i, diag_le j, sq]
  exact hH.diag_nonneg
end OrderedRing
theorem PosSemidef.add_dotProduct_mulVec_add_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (u v : n → ℝ) : (u + v) ⬝ᵥ Q *ᵥ (u + v) ≤ 2 * (u ⬝ᵥ Q *ᵥ u + v ⬝ᵥ Q *ᵥ v) := by
  have nonneg := hQ.dotProduct_mulVec_nonneg (u - v)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct] at nonneg ⊢
  linarith
section Inverse
variable [DecidableEq n] {Q : Matrix n n ℝ}
theorem PosDef.mulVec_inv_mulVec (hQ : Q.PosDef) (v : n → ℝ) : Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]
theorem PosDef.dotProduct_sq_le_inv_mul (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [hQ.mulVec_inv_mulVec, dotProduct_comm _ v, mul_comm]
    using hQ.posSemidef.dotProduct_mulVec_sq_le x (Q⁻¹ *ᵥ v)
theorem PosDef.sq_apply_le_inv_diag_mul_dotProduct_mulVec (hQ : Q.PosDef) (x : n → ℝ) (i : n) :
    x i ^ 2 ≤ Q⁻¹ i i * (x ⬝ᵥ Q *ᵥ x) := by
  simpa using hQ.dotProduct_sq_le_inv_mul (Pi.single i 1) x
theorem PosDef.isCompact_setOf_dotProduct_le (hQ : Q.PosDef) (b : ℝ) :
    IsCompact {v | v ⬝ᵥ Q *ᵥ v ≤ b} := by
  refine (isCompact_univ_pi fun i ↦ isCompact_closedBall (0 : ℝ) √(Q⁻¹ i i * b)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun v hv i _ ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact Real.abs_le_sqrt
    ((hQ.sq_apply_le_inv_diag_mul_dotProduct_mulVec v i).trans
      (mul_le_mul_of_nonneg_left hv hQ.inv.diag_pos.le))
theorem PosDef.dotProduct_mulVec_le_trace_mul {N : Matrix n n ℝ} (hQ : Q.PosDef) (hN : N.PosSemidef)
    (x : n → ℝ) : x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [sq]
        rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by grw [hQ.dotProduct_sq_le_inv_mul (B _) x]
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
        rw [← Finset.sum_mul, ← Matrix.mul_assoc, trace_mul_comm]
        rfl
theorem PosDef.form_mulVec_le_trace_mul (hQ : Q.PosDef) {R : Matrix m m ℝ} (hR : R.PosSemidef)
    {a : Matrix m n ℝ} {b : Matrix n m ℝ} (adjoint : aᵀ * R = Q * b) (x : n → ℝ) :
    (a *ᵥ x) ⬝ᵥ R *ᵥ (a *ᵥ x) ≤ (a * b).trace * (x ⬝ᵥ Q *ᵥ x) := by
  have := hQ.isUnit.invertible
  have trace_eq : (a * b).trace = (Q⁻¹ * (aᵀ * R * a)).trace := by
    rw [adjoint, Matrix.mul_assoc, inv_mul_cancel_left_of_invertible, trace_mul_comm]
  rw [trace_eq, ← dotProduct_transpose_mul_mul_mulVec]
  exact hQ.dotProduct_mulVec_le_trace_mul (hR.conjTranspose_mul_mul_same a) x
theorem PosDef.trace_mul_adjoint_pos {a b : Matrix n n ℝ} (hQ : Q.PosDef) (adjoint : aᵀ * Q = Q * b)
    (ne : a ≠ 0) : 0 < (a * b).trace := by
  obtain ⟨x, moves⟩ : ∃ x, a *ᵥ x ≠ 0 := by simpa [ext_iff_mulVec] using ne
  have pos : 0 < (a * b).trace * (x ⬝ᵥ Q *ᵥ x) :=
    (hQ.dotProduct_mulVec_pos moves).trans_le (hQ.form_mulVec_le_trace_mul hQ.posSemidef adjoint x)
  exact pos_of_mul_pos_left pos (hQ.posSemidef.dotProduct_mulVec_nonneg x)
theorem PosDef.dotProduct_inv_mulVec_le_mul {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (le : ∀ v, v ⬝ᵥ A *ᵥ v ≤ c * (v ⬝ᵥ B *ᵥ v)) (e : n → ℝ) :
    e ⬝ᵥ B⁻¹ *ᵥ e ≤ c * (e ⬝ᵥ A⁻¹ *ᵥ e) := by
  have nonneg : 0 ≤ e ⬝ᵥ A⁻¹ *ᵥ e := hA.inv.posSemidef.dotProduct_mulVec_nonneg e
  have schwarz : (e ⬝ᵥ B⁻¹ *ᵥ e) ^ 2 ≤ (e ⬝ᵥ A⁻¹ *ᵥ e) * (c * (e ⬝ᵥ B⁻¹ *ᵥ e)) := by
    grw [hA.dotProduct_sq_le_inv_mul e, le, hB.mulVec_inv_mulVec, dotProduct_comm _ e]
  nlinarith [mul_nonneg hc nonneg]
end Inverse
theorem PosDef.exists_pos_mul_dotProduct_self_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  obtain ⟨c, pos, small⟩ := exists_pos_mul_lt one_pos Q⁻¹.trace
  refine ⟨c, pos, fun v ↦ ?_⟩
  have le : v ⬝ᵥ v ≤ Q⁻¹.trace * (v ⬝ᵥ Q *ᵥ v) := by
    simpa using hQ.dotProduct_mulVec_le_trace_mul .one v
  grw [le, ← mul_assoc, mul_comm c, small, one_mul]
  exact hQ.posSemidef.dotProduct_mulVec_nonneg v
theorem eventually_pos_on {X : Type*} [TopologicalSpace X] {A : X → Matrix n n ℝ} {x : X}
    {V : Submodule ℝ (n → ℝ)} (continuous : Continuous A)
    (pos : ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A x *ᵥ v) :
    ∀ᶠ z in 𝓝 x, ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A z *ᵥ v := by
  have form : Continuous fun p : X × (n → ℝ) ↦ p.2 ⬝ᵥ A p.1 *ᵥ p.2 := by fun_prop
  have compact := (isCompact_sphere 0 1).inter_right V.isClosed_of_finiteDimensional
  have near : ∀ᶠ z in 𝓝 x, ∀ v ∈ Metric.sphere 0 1 ∩ V, 0 < v ⬝ᵥ A z *ᵥ v :=
    compact.eventually_forall_of_forall_eventually fun v hv ↦
      (form.tendsto (x, v)).eventually_const_lt
        (pos v hv.2 (Metric.ne_of_mem_sphere hv.1 one_ne_zero))
  filter_upwards [near] with z pos v hv ne
  simpa [mulVec_smul, ne] using pos (‖v‖⁻¹ • v) ⟨by simp [norm_smul, ne], V.smul_mem _ hv⟩
theorem PosDef.eventually_le_two_mul {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∀ᶠ Q' in 𝓝 Q, ∀ v, v ⬝ᵥ Q *ᵥ v ≤ 2 * (v ⬝ᵥ Q' *ᵥ v) := by
  have near : ∀ᶠ Q' in 𝓝 Q, ∀ v ∈ (⊤ : Submodule ℝ _), v ≠ 0 → 0 < v ⬝ᵥ ((2 : ℝ) • Q' - Q) *ᵥ v :=
    eventually_pos_on (by fun_prop) fun v _ ne ↦ by
      simpa [two_smul] using hQ.dotProduct_mulVec_pos ne
  filter_upwards [near] with Q' pos v
  obtain rfl | ne := eq_or_ne v 0
  · simp
  · simpa [sub_mulVec, smul_mulVec] using (pos v trivial ne).le
theorem PosDef.eventually_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.PosDef := by
  filter_upwards [eventually_pos_on (V := ⊤) continuous_id fun v _ ↦ hA.dotProduct_mulVec_pos]
    with B pos hB using .of_dotProduct_mulVec_pos hB (pos · trivial)
theorem pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {A : X → Matrix n n ℝ} {C : Set X}
    {V : Submodule ℝ (n → ℝ)} (connected : IsPreconnected C) (continuous : Continuous A)
    (symm : ∀ z ∈ C, ∀ u ∈ V, ∀ v ∈ V, u ⬝ᵥ A z *ᵥ v = v ⬝ᵥ A z *ᵥ u)
    (regular : ∀ z ∈ C, ∀ v ∈ V, (∀ u ∈ V, u ⬝ᵥ A z *ᵥ v = 0) → v = 0) {x y : X} (hx : x ∈ C)
    (hy : y ∈ C) (pos : ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A x *ᵥ v) :
    ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A y *ᵥ v := by
  let P := {z | ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A z *ᵥ v}
  have isOpen : IsOpen P := isOpen_iff_eventually.2 fun z ↦ eventually_pos_on continuous
  refine connected.subset_of_closure_inter_subset isOpen ⟨x, hx, pos⟩ ?_ hy
  rintro z ⟨limit, hz⟩ v hv ne
  have nonneg (u) (hu : u ∈ V) : 0 ≤ u ⬝ᵥ A z *ᵥ u := by
    obtain rfl | ne := eq_or_ne u 0
    · simp
    · exact continuousWithinAt_const.closure_le limit (by fun_prop) fun _ pos ↦ (pos u hu ne).le
  refine (nonneg v hv).lt_of_ne' fun null ↦ ne (regular z hz v hv fun u hu ↦ ?_)
  have schwarz : (u ⬝ᵥ A z *ᵥ v) ^ 2 ≤ (u ⬝ᵥ A z *ᵥ u) * (v ⬝ᵥ A z *ᵥ v) := by
    classical
    simpa [toBilin'_apply'] using ((A z).toBilin'.restrict V).apply_sq_le_of_symm
      (by simpa [toBilin'_apply']) ⟨by simpa [toBilin'_apply'] using symm z hz⟩ ⟨u, hu⟩ ⟨v, hv⟩
  simpa [null] using schwarz
end Matrix
end

-- Lib.LinearAlgebra.BlockMatrix.DirectSum
alias Up0508_map_one := map_one
section
open Matrix
noncomputable section
namespace Fin
variable {m n : ℕ} {α β : Type*}
theorem forall_append {Q : (Fin (m + n) → α) → Prop} : (∀ p, Q p) ↔ ∀ x x', Q (append x x') :=
  forall_fin_add_pi
theorem exists_eq_append (x : Fin (m + n) → α) :
    ∃ (y : Fin m → α) (z : Fin n → α), x = append y z :=
  ⟨_, _, append_castAdd_natAdd.symm⟩
theorem comp_append (f : α → β) (x : Fin m → α) (y : Fin n → α) :
    f ∘ append x y = append (f ∘ x) (f ∘ y) := by
  simp [funext_iff, forall_fin_add]
variable {x x' : Fin m → α} {y y' : Fin n → α}
theorem append_eq_zero_iff [Zero α] : append x y = 0 ↔ x = 0 ∧ y = 0 := by
  simp [funext_iff, forall_fin_add]
theorem append_sub_append [Sub α] : append x y - append x' y' = append (x - x') (y - y') := by
  simp [funext_iff, forall_fin_add]
theorem append_inj : append x y = append x' y' ↔ x = x' ∧ y = y' := by
  simp [funext_iff, forall_fin_add]
end Fin
namespace Matrix
section Rows
variable {ι : Type} [Fintype ι] [DecidableEq ι] {R ι' : Type*} (f : ι' → ι) (v : ι → R)
theorem one_submatrix_mulVec [Semiring R] : (1 : Matrix ι ι R).submatrix f id *ᵥ v = v ∘ f :=
  funext fun i => congrFun (one_mulVec v) (f i)
theorem map_intCast_submatrix_one_mulVec [Ring R] :
    ((1 : Matrix ι ι ℤ).submatrix f id).map (↑) *ᵥ v = v ∘ f := by
  simp [← submatrix_map, one_submatrix_mulVec]
theorem map_submatrix_one_mulVec [DivisionRing R] :
    ((1 : Matrix ι ι ℚ).submatrix f id).map (↑) *ᵥ v = v ∘ f := by
  simp [← submatrix_map, one_submatrix_mulVec]
end Rows
variable {R S : Type} [CommRing R] [CommRing S]
section Index
variable {ι ι' κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
  [DecidableEq κ] {e : ι ⊕ ι' ≃ κ}
variable (e) in
def directSum : Matrix ι ι R × Matrix ι' ι' R →ₐ[R] Matrix κ κ R :=
  .comp (reindexAlgEquiv R R e) <| .ofLinearMap
    { toFun g := fromBlocks g.1 0 0 g.2
      map_add' := by simp [fromBlocks_add]
      map_smul' := by simp [fromBlocks_smul] }
    fromBlocks_one (by simp [fromBlocks_multiply])
variable (A B : Matrix ι ι R) (A' B' : Matrix ι' ι' R)
theorem directSum_apply : directSum e (A, A') = reindex e e (fromBlocks A 0 0 A') := rfl
theorem directSum_inj : directSum e (A, A') = directSum e (B, B') ↔ A = B ∧ A' = B' := by
  simp only [directSum_apply, EmbeddingLike.apply_eq_iff_eq, fromBlocks_inj, true_and]
variable {A A'} in
theorem map_directSum {f : R → S} (zero : f 0 = 0) :
    (directSum e (A, A')).map f = directSum e (A.map f, A'.map f) := by
  simp [directSum_apply, ← submatrix_map, fromBlocks_map, zero]
theorem transpose_directSum : (directSum e (A, A'))ᵀ = directSum e (Aᵀ, A'ᵀ) := by
  simp [directSum_apply, fromBlocks_transpose]
variable {A A'} in
theorem map_directSum_eq_one {f : R → S} (left : A.map f = 1) (right : A'.map f = 1)
    (zero : f 0 = 0 := by simp) : (directSum e (A, A')).map f = 1 := by
  rw [map_directSum zero, left, right, Prod.mk_one_one, Up0508_map_one]
end Index
section Power
variable {ι I κ : Type} [Fintype ι] [DecidableEq ι] [Fintype I] [DecidableEq I] [Fintype κ]
  [DecidableEq κ] {e : ι × I ≃ κ}
variable (e) in
def tensorOne : Matrix ι ι R →ₐ[R] Matrix κ κ R :=
  (reindexAlgEquiv R R ((Equiv.prodComm ..).trans e)).toAlgHom.comp <|
    (kroneckerAlgEquiv I ι R).toAlgHom.comp Algebra.TensorProduct.includeRight
variable (A : Matrix ι ι R)
theorem tensorOne_apply : tensorOne e A = reindex e e (blockDiagonal fun _ ↦ A) :=
  congrArg (reindex _ _) (one_kronecker A)
theorem transpose_tensorOne : (tensorOne e A)ᵀ = tensorOne e Aᵀ := by
  simp [tensorOne_apply]
variable {A}
theorem tensorOne_apply_induction {p : R → Prop} (zero : p 0) (entry : ∀ i j, p (A i j)) (a b) :
    p (tensorOne e A a b) := by
  simp [tensorOne_apply, blockDiagonal_apply, apply_ite p, zero, entry]
theorem map_tensorOne {f : R → S} (zero : f 0 = 0) :
    (tensorOne e A).map f = tensorOne e (A.map f) := by
  simp [tensorOne_apply, ← submatrix_map, blockDiagonal_map, zero]
theorem map_tensorOne_eq_one {f : R → S} (map_eq : A.map f = 1) (zero : f 0 = 0 := by simp) :
    (tensorOne e A).map f = 1 := by
  rw [map_tensorOne zero, map_eq, Up0508_map_one]
end Power
variable {n n' : ℕ} (A : Matrix (Fin n) (Fin n) R) (A' : Matrix (Fin n') (Fin n') R)
  (x : Fin n → R) (x' : Fin n' → R)
theorem reindex_fromBlocks_mulVec_append (C : Matrix (Fin n) (Fin n') R)
    (C' : Matrix (Fin n') (Fin n) R) :
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks A C C' A') *ᵥ Fin.append x x' =
      Fin.append (A *ᵥ x + C *ᵥ x') (C' *ᵥ x + A' *ᵥ x') := by
  ext i
  cases i using Fin.addCases <;> simp [mulVec, dotProduct, Fin.sum_univ_add]
theorem directSum_mulVec_append :
    directSum finSumFinEquiv (A, A') *ᵥ Fin.append x x' =
      Fin.append (A *ᵥ x) (A' *ᵥ x') := by
  simp only [directSum_apply, reindex_fromBlocks_mulVec_append, zero_mulVec, add_zero, zero_add]
def GeneralLinearGroup.directSum : GL (Fin n) R × GL (Fin n') R →* GL (Fin (n + n')) R :=
  (Units.map (Matrix.directSum finSumFinEquiv).toMonoidHom).comp
    MulEquiv.prodUnits.symm.toMonoidHom
@[simp] theorem GeneralLinearGroup.coe_directSum (g : GL (Fin n) R × GL (Fin n') R) :
    (GeneralLinearGroup.directSum g).1 = Matrix.directSum finSumFinEquiv (g.1.1, g.2.1) := rfl
end Matrix
end
end

-- Lib.LinearAlgebra.Rank.Sylvester
section
open Matrix
section Labels
variable {R T : Type} [CommRing R] {ι κ μ : Type} [Preorder T]
def Matrix.RespectsLabels (θ : Matrix κ ι R) (a : ι → T) (b : κ → T) : Prop :=
  ∀ k i, θ k i ≠ 0 → a i ≤ b k
theorem Matrix.RespectsLabels.one [DecidableEq ι] {a b : ι → T} (le : a ≤ b := by exact le_rfl) :
    (1 : Matrix ι ι R).RespectsLabels a b :=
  fun _ i ne => not_imp_comm.1 one_apply_ne ne ▸ le i
theorem Matrix.RespectsLabels.const {θ : Matrix κ ι R} {a : T} :
    θ.RespectsLabels (fun _ => a) fun _ => a := fun _ _ _ => le_rfl
theorem Matrix.RespectsLabels.mul [Fintype κ] {θ' : Matrix μ κ R} {θ : Matrix κ ι R}
    {a : ι → T} {b c} (h' : θ'.RespectsLabels b c) (h : θ.RespectsLabels a b) :
    (θ' * θ).RespectsLabels a c := fun m i ne => by
  obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact (h k i (right_ne_zero_of_mul ne)).trans (h' m k (left_ne_zero_of_mul ne))
end Labels
structure SylvesterRank (O Λ : Type) [CommRing O] [Preorder Λ] where
  rank : ∀ {κ ι : Type} [Fintype κ] [Fintype ι], (κ → Λ) → (ι → Λ) → Matrix κ ι O → ℝ
  rank_mul_mul_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {b : κ → Λ}
    {b' : κ' → Λ} {a : ι → Λ} {a' : ι' → Λ} (m : Matrix κ ι O) {p : Matrix κ' κ O}
    {q : Matrix ι ι' O}, pᵀ.RespectsLabels b' b → q.RespectsLabels a' a →
    rank b' a' (p * m * q) ≤ rank b a m
  rank_sum_le : ∀ {κ ι J : Type} [Fintype κ] [Fintype ι] [Fintype J] (b : κ → Λ) (a : ι → Λ)
    (m : J → Matrix κ ι O), rank b a (∑ j, m j) ≤ ∑ j, rank b a (m j)
  sum_le_rank : ∀ {κ ι : Type} [Fintype κ] [Fintype ι] {n : ℕ} (b : κ → Λ) (a : ι → Λ)
    (m : Matrix κ ι O) (c : κ → Fin n) (c' : ι → Fin n), m.RespectsLabels c' c →
    ∑ j, rank b a (of fun k i => if c k = j ∧ c' i = j then m k i else 0) ≤ rank b a m
namespace SylvesterRank
variable {O Λ κ ι κ' ι' : Type} [CommRing O] [Preorder Λ] (N : SylvesterRank O Λ)
  [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι']
theorem rank_add_le (b : κ → Λ) (a : ι → Λ) (m m' : Matrix κ ι O) :
    N.rank b a (m + m') ≤ N.rank b a m + N.rank b a m' := by
  simpa using N.rank_sum_le b a ![m, m']
theorem rank_mul_right_le (b : κ → Λ) (a : ι → Λ) (a' : ι' → Λ) (m : Matrix κ ι O)
    (q : Matrix ι ι' O) (hq : q.RespectsLabels a' a) : N.rank b a' (m * q) ≤ N.rank b a m := by
  classical
  simpa using N.rank_mul_mul_le m (b := b) (b' := b) (p := 1) (by simpa using .one) hq
theorem rank_submatrix_le (b : κ → Λ) (a : ι → Λ) (m : Matrix κ ι O) (g : κ' → κ) (f : ι' → ι)
    {b' a'} (rows : ∀ k, b' k ≤ b (g k) := by simp) (columns : ∀ i, a' i ≤ a (f i) := by simp) :
    N.rank b' a' (m.submatrix g f) ≤ N.rank b a m := by
  classical
  have factor : m.submatrix g f =
      (1 : Matrix κ κ O).submatrix g id * m * (1 : Matrix ι ι O).submatrix id f := by
    simp [← ext_iff, Matrix.mul_apply, Matrix.one_apply]
  rw [factor]
  apply N.rank_mul_mul_le <;> simp [Matrix.one_apply, RespectsLabels] <;> grind
section Blocks
variable (b : κ → Λ) (b' : κ' → Λ) (a : ι → Λ) (a' : ι' → Λ) (m : Matrix κ ι O)
theorem le_rank_triangular (m' : Matrix κ' ι' O) (u : Matrix κ ι' O) :
    N.rank b a m + N.rank b' a' m' ≤ N.rank (Sum.elim b b') (Sum.elim a a')
      (fromBlocks m u 0 m') := by
  grw [← N.sum_le_rank (n := 2) _ _ (fromBlocks m u 0 m') (Sum.elim 1 0) (Sum.elim 1 0)
    (by simp [RespectsLabels]), Fin.sum_univ_two, add_comm]
  exact add_le_add (.trans_eq' (N.rank_submatrix_le _ _ _ Sum.inr Sum.inr) rfl)
    (.trans_eq' (N.rank_submatrix_le _ _ _ Sum.inl Sum.inl) rfl)
theorem rank_fromBlocks_zero_zero (m' : Matrix κ' ι' O) :
    N.rank (Sum.elim b b') (Sum.elim a a') (fromBlocks m 0 0 m') =
      N.rank b a m + N.rank b' a' m' := by
  refine le_antisymm ?_ (N.le_rank_triangular ..)
  classical
  have sum_eq : fromBlocks m 0 0 m' =
      fromRows (1 : Matrix κ κ O) 0 * m * fromCols (1 : Matrix ι ι O) 0 +
        fromRows 0 (1 : Matrix κ' κ' O) * m' * fromCols 0 (1 : Matrix ι' ι' O) := by
    simp [← Matrix.ext_iff]
  grw [sum_eq, N.rank_add_le]
  gcongr <;> apply N.rank_mul_mul_le <;> simp +contextual [Matrix.one_apply, RespectsLabels]
theorem add_le_rank_fromBlocks_add (m' : Matrix κ' ι' O) (u) (w : Matrix κ' ι O) :
    N.rank b a m + N.rank b' a' m' ≤
      N.rank (Sum.elim b b') (Sum.elim a a') (fromBlocks m u w m') + N.rank b' a w := by
  classical
  have sum_eq : fromBlocks m u 0 m' = fromBlocks m u w m' +
      fromRows 0 (-1 : Matrix κ' κ' O) * w * fromCols (1 : Matrix ι ι O) 0 := by
    simp [← Matrix.ext_iff]
  grw [N.le_rank_triangular _ _ _ _ _ _ u, sum_eq, N.rank_add_le]
  gcongr
  apply N.rank_mul_mul_le <;> simp +contextual [Matrix.one_apply, RespectsLabels]
theorem add_rank_fromCols_le (c : κ' → Λ) (m' w) :
    N.rank b c w + N.rank b (Sum.elim a a') (fromCols m m') ≤
      N.rank b (Sum.elim a c) (fromCols m w) + N.rank b (Sum.elim a' c) (fromCols m' w) := by
  classical
  let P : Matrix (κ ⊕ κ) (κ ⊕ κ) O := fromBlocks 1 0 1 1
  let Q : Matrix ((ι ⊕ κ') ⊕ ι' ⊕ κ') (κ' ⊕ ι ⊕ ι') O :=
    fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (fromRows 0 (-1)) (fromBlocks 0 1 0 0)
  have factor : fromBlocks w (fromCols m 0) 0 (fromCols m m') =
      P * fromBlocks (fromCols m w) 0 0 (fromCols m' w) * Q := by
    simp [P, Q, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks,
      ← Matrix.ext_iff]
  grw [N.le_rank_triangular, factor, ← N.rank_fromBlocks_zero_zero]
  apply N.rank_mul_mul_le <;> simp +contextual [P, Q, Matrix.one_apply, RespectsLabels]
end Blocks
theorem rank_one [DecidableEq ι] (b a : ι → Λ) : N.rank b a (1 : Matrix ι ι O) =
    ∑ i, N.rank (fun _ : Unit => b i) (fun _ : Unit => a i) 1 := by
  apply le_antisymm
  ·
    have sum_eq : (1 : Matrix ι ι O) =
        ∑ i, single i () (1 : O) * (1 : Matrix Unit Unit O) * single () i (1 : O) := by
      simp [sum_single_one]
    grw [sum_eq, N.rank_sum_le]
    gcongr with i
    apply N.rank_mul_mul_le <;> simp +contextual [RespectsLabels, single_apply]
  ·
    let e := Fintype.equivFin ι
    grw [← N.sum_le_rank b a 1 e e .one, ← e.sum_comp]
    gcongr with i
    have entry_eq : (1 : Matrix Unit Unit O) = submatrix (of fun k l =>
        if e k = e i ∧ e l = e i then (1 : Matrix ι ι O) k l else 0) (fun _ => i) fun _ => i := by
      ext
      simp
    rw [entry_eq]
    exact N.rank_submatrix_le b a _ _ _
end SylvesterRank
end

-- Lib.LinearAlgebra.Integral.SubringGL
section
open Matrix
section
variable {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι] {R : Subring A}
  {g : GL ι A}
namespace Matrix
theorem isUnit_of_map (f : B →+* A) [IsLocalHom f] {M : Matrix ι ι B}
    (unit : IsUnit (M.map f)) : IsUnit M := by
  rwa [isUnit_iff_isUnit_det, ← isUnit_map_iff f, f.map_det, ← isUnit_iff_isUnit_det]
theorem GeneralLinearGroup.exists_map_eq_of_isUnit_det {f : B →+* A}
    (mem : ∀ i j, g i j ∈ Set.range f) (unit : ∀ d, f d = g.1.det → IsUnit d) :
    ∃ g₀ : GL ι B, g₀.map f = g := by
  choose M eq using mem
  have image : f.mapMatrix (of M) = g.1 := Matrix.ext eq
  exact ⟨.mk'' (of M) (unit _ (by rw [f.map_det, image])), Units.ext image⟩
theorem GeneralLinearGroup.exists_map_eq_of_forall_mem_range (f : B →+* A)
    [IsLocalHom f] (hg : ∀ i j, g i j ∈ Set.range f) : ∃ g₀ : GL ι B, g₀.map f = g :=
  g.exists_map_eq_of_isUnit_det hg fun d eq ↦ .of_map f d (eq.symm.subst (isUnits_det_units g))
theorem map_nonsing_inv {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (M : Matrix ι ι K) : M⁻¹.map f = (M.map f)⁻¹ := by
  rw [inv_def, inv_def, ← f.mapMatrix_apply M, ← f.map_det, ← f.map_adjugate]
  ext i j
  simp
theorem isUnit_of_transpose_mul_mul_eq [IsDomain A] {E M : Matrix ι ι A}
    (det_ne : E.det ≠ 0) (invariant : Mᵀ * E * M = E) : IsUnit M := by
  have det_eq : M.det * E.det * M.det = E.det := by simpa using congrArg det invariant
  have det_mul_self : M.det * M.det = 1 := mul_right_cancel₀ det_ne (by linear_combination det_eq)
  exact (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ det_mul_self)
theorem det_smul_mem {W : Submodule A (Matrix ι ι A)} {X z : Matrix ι ι A}
    (keeps : ∀ w ∈ W, X * w ∈ W) (mem : X * z ∈ W) : X.det • z ∈ W := by
  have cayleyHamilton : X.charpoly.divX.aeval X * X = -X.charpoly.coeff 0 • 1 := by
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.aeval_self_charpoly, add_eq_zero_iff_eq_neg] using
      (have eqStep1 := X.charpoly.divX_mul_X_add; congr(Polynomial.aeval X ($eqStep1)))
  have multiple := Polynomial.aeval_apply_smul_mem_of_le_comap' mem X.charpoly.divX X keeps
  rw [smul_eq_mul, ← mul_assoc, cayleyHamilton, smul_one_mul, neg_smul, neg_mem_iff] at multiple
  rw [X.det_eq_sign_charpoly_coeff, mul_smul]
  exact W.smul_mem _ multiple
theorem GeneralLinearGroup.inv_mem_adjoin (g : GL ι A) :
    g⁻¹.1 ∈ Algebra.adjoin A {g.1} :=
  ((Algebra.adjoin A {g.1}).toSubmodule.smul_mem_iff_of_isUnit (Matrix.isUnits_det_units g)).1 <|
    Matrix.det_smul_mem (fun _ ↦ Subalgebra.mul_mem _ (Algebra.self_mem_adjoin_singleton A _))
      (by simp)
theorem mul_apply_eq_zero {κ μ ν : Type*} [Fintype μ] {M : Matrix κ μ A}
    {N : Matrix μ ν A} {i : κ} {j : ν} (h : ∀ k, M i k = 0 ∨ N k j = 0) : (M * N) i j = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by rcases h k with h | h <;> simp [h]
theorem mul_apply_mem {σ κ μ ν : Type*} [SetLike σ A] [SubsemiringClass σ A] {T : σ}
    [Fintype μ] {M : Matrix κ μ A} {N : Matrix μ ν A} (hM : ∀ i k, M i k ∈ T)
    (hN : ∀ k j, N k j ∈ T) (i : κ) (j : ν) : (M * N) i j ∈ T :=
  sum_mem (t := Finset.univ) fun k _ ↦ mul_mem (hM i k) (hN k j)
def GeneralLinearGroup.netSubgroup (J : Ideal A) (Z : ι → ι → Prop)
    (irrefl : ∀ i, ¬Z i i) (cotrans : ∀ i j k, Z i j → Z i k ∨ Z k j) : Subgroup (GL ι A) :=
  let S : Subalgebra A (Matrix ι ι A) :=
    { carrier := {M | ∀ i j, Z i j → M i j ∈ J}
      mul_mem' hM hN i j hij := J.sum_mem (t := .univ) fun k _ ↦ (cotrans i j k hij).elim
        (J.mul_mem_right _ <| hM i k ·) (J.mul_mem_left _ <| hN k j ·), add_mem' hM hN i j hij := J.add_mem (hM i j hij) (hN i j hij)
      algebraMap_mem' a i j hij := by simp [algebraMap_matrix_apply, show i ≠ j by grind] }
  { S.toSubmonoid.comap (Units.coeHom _) with
    inv_mem' {g} hg := Algebra.adjoin_singleton_le (S := S) hg g.inv_mem_adjoin }
end Matrix
namespace Subring
variable (ι) in
def generalLinear (R : Subring A) : Subgroup (GL ι A) where
  carrier := {g | (∀ i j, g i j ∈ R) ∧ ∀ i j, g⁻¹ i j ∈ R}
  __ := (R.matrix (n := ι)).toSubmonoid.units
theorem mem_generalLinear_range_iff {f : B →+* A} (injective : Function.Injective f) :
    g ∈ f.range.generalLinear ι ↔ ∃ g₀ : GL ι B, g₀.map f = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨g₀, eq⟩ ↦ eq ▸ ⟨fun i j ↦ ⟨_, rfl⟩, fun i j ↦ ⟨_, rfl⟩⟩⟩
  obtain ⟨d', eq' : f d' = g⁻¹.1.det⟩ := det_mem_of_forall_mem hg.2
  refine g.exists_map_eq_of_isUnit_det hg.1 fun d eq ↦ .of_mul_eq_one d' (injective ?_)
  simp [eq, eq', ← det_mul, -coe_units_inv]
theorem map_subtype_mem_generalLinear (g₀ : GL ι R) :
    GeneralLinearGroup.map R.subtype g₀ ∈ R.generalLinear ι :=
  ⟨fun i j ↦ (g₀ i j).2, fun i j ↦ (g₀⁻¹ i j).2⟩
theorem mem_generalLinear_iff_exists_map :
    g ∈ R.generalLinear ι ↔ ∃ g₀ : GL ι R, GeneralLinearGroup.map R.subtype g₀ = g := by
  rw [← mem_generalLinear_range_iff R.subtype_injective, range_subtype]
theorem map_mem_generalLinear (hg : g ∈ R.generalLinear ι) (φ : A →+* B) {R' : Subring B}
    (hφ : ∀ a ∈ R, φ a ∈ R') : GeneralLinearGroup.map φ g ∈ R'.generalLinear ι :=
  ⟨fun i j => hφ _ (hg.1 i j), fun i j => hφ _ (hg.2 i j)⟩
end Subring
end
namespace Matrix.GeneralLinearGroup
variable {n p N N' : ℕ} {A F : Type} [CommRing A] [CommRing F] [Algebra A F] {g g' : GL (Fin n) F}
variable (p A N g) in
def IsIntegralUpToPow : Prop :=
  p ^ N • g.1 ∈ (algebraMap A F).range.matrix ∧ p ^ N • g⁻¹.1 ∈ (algebraMap A F).range.matrix
theorem IsIntegralUpToPow.inv (hg : g.IsIntegralUpToPow p N A) :
    g⁻¹.IsIntegralUpToPow p N A := hg.symm
theorem IsIntegralUpToPow.mul (hg : g.IsIntegralUpToPow p N A) (hg' : g'.IsIntegralUpToPow p N' A) :
    (g * g').IsIntegralUpToPow p (N + N') A :=
  ⟨by simpa [pow_add, mul_smul, -nsmul_eq_mul, smul_comm (p ^ N')] using mul_mem hg.1 hg'.1,
    by simpa [pow_add, mul_smul, -nsmul_eq_mul, -coe_units_inv] using mul_mem hg'.2 hg.2⟩
theorem IsIntegralUpToPow.map {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
    (hg : g.IsIntegralUpToPow p N A) (f : F →+* E)
    (mem : ∀ a, f (algebraMap A F a) ∈ (algebraMap R E).range := by simp) :
    (g.map f).IsIntegralUpToPow p N R := by
  refine hg.imp ?_ ?_ <;>
    exact fun integral i j ↦ (integral i j).elim fun a eq ↦ by
      simpa [eq, -coe_units_inv] using! mem a
end Matrix.GeneralLinearGroup
theorem RingHom.comp_mulVec {R K ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] (f : R →+* K)
    (M : Matrix κ ι R) (v : ι → R) : f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) :=
  funext (f.map_mulVec M v)
end

-- Lib.LinearAlgebra.Subspace.Coordinates
section
open Module
variable {k F M ι : Type*} [Field k] [Field F] [Algebra k F] [AddCommGroup M] [Module k M]
  [Module F M] [IsScalarTower k F M] [Fintype ι] {V : Submodule k F} [FiniteDimensional k V]
  {W : Submodule k M}
theorem LinearIndependent.card_mul_finrank_le {b : ι → M} (hb : LinearIndependent F b)
    [FiniteDimensional k W] (mem : ∀ c ∈ V, ∀ i, c • b i ∈ W) :
    Fintype.card ι * finrank k V ≤ finrank k W := by
  let φ : (ι → V) →ₗ[k] W :=
    ((Fintype.linearCombination F b).restrictScalars k ∘ₗ V.subtype.compLeft ι).codRestrict W
      fun c ↦ sum_mem fun i _ ↦ mem _ (c i).2 i
  have injective : Function.Injective φ := fun _ _ eq ↦ Subtype.val_injective.comp_left
    (hb.fintypeLinearCombination_injective (congrArg Subtype.val eq))
  simpa [finrank_pi_fintype] using φ.finrank_le_finrank_of_injective injective
theorem Module.Basis.finrank_le_card_mul (b : Basis ι F M)
    (mem : ∀ a ∈ W, ∀ i, b.repr a i ∈ V) :
    finrank k W ≤ Fintype.card ι * finrank k V := by
  let φ : W →ₗ[k] ι → V :=
    .pi fun i ↦ ((b.coord i).restrictScalars k ∘ₗ W.subtype).codRestrict V fun a ↦ mem a a.2 i
  have injective : Function.Injective φ := fun _ _ eq ↦
    Subtype.ext (b.ext_elem fun i ↦ congr(($eq i).1))
  simpa [finrank_pi_fintype] using φ.finrank_le_finrank_of_injective injective
end

-- Definitions.Shimura.LieLattice
section
open Matrix
instance Matrix.intAction {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] :
    DistribMulAction (GL ι ℤ) (ι → K) :=
  .compHom _ (GeneralLinearGroup.map (Int.castRingHom K))
def Subgroup.translates {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (Γ : Subgroup (GL ι ℤ))
    (W : Set (ι → K)) : Set (ι → K) :=
  {y | ∃ γ ∈ Γ, ∃ x ∈ W, y = γ • x}
namespace Submodule
variable {K ι : Type*} [Field K]
def piBaseChange (L : Type*) [CommRing L] [Algebra K L] (V : Submodule K (ι → K)) :
    Submodule L (ι → L) :=
  span L ((algebraMap K L ∘ ·) '' V)
noncomputable abbrev realSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℝ (ι → ℝ) :=
  U.piBaseChange ℝ
noncomputable abbrev complexSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℂ (ι → ℂ) :=
  U.piBaseChange ℂ
end Submodule
noncomputable section
class LieLattice (n : ℕ) where
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  alt : ∀ i j k, c i k j = - c j k i
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k
namespace LieLattice
variable {n : ℕ} (L : LieLattice n)
def ad (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R :=
  Fintype.linearCombination R fun i ↦ (L.c i).map (↑)
def killing (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)
def cartanInvolution (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (2 : ℝ) • L.ad ℝ y ^ 2
def hodgeForm (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(L.killing ℝ * L.cartanInvolution y)
def periodPoints : Set (Fin n → ℝ) :=
  {y | L.ad ℝ y ^ 3 = - L.ad ℝ y ∧ (L.hodgeForm y).PosDef}
def IsHom {n n' : ℕ} (L : LieLattice n) (L' : LieLattice n') {R : Type} [CommRing R]
    (α : Matrix (Fin n') (Fin n) R) : Prop :=
  ∀ x, α * L.ad R x = L'.ad R (α *ᵥ x) * α
abbrev IsEndomorphism {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := L.IsHom L g
theorem IsHom.mul {L : LieLattice n} {m k : ℕ} {L' : LieLattice m} {L'' : LieLattice k}
    {R : Type} [CommRing R] {ρ : Matrix (Fin k) (Fin m) R} {φ : Matrix (Fin m) (Fin n) R}
    (hρ : L'.IsHom L'' ρ) (hφ : L.IsHom L' φ) : L.IsHom L'' (ρ * φ) := fun x => by
  rw [Matrix.mul_assoc, hφ, ← Matrix.mul_assoc, hρ, Matrix.mul_assoc, mulVec_mulVec]
theorem IsHom.of_mul_eq_one {L : LieLattice n} {R : Type} [CommRing R] {L' : LieLattice n}
    {g g' : Matrix (Fin n) (Fin n) R} (hg : L.IsHom L' g) (inv : g * g' = 1) : L'.IsHom L g' :=
  fun x => by
    simpa [inv, mul_assoc, ← mul_assoc g' g, mul_eq_one_comm.1 inv] using
      (have eqStep1 := hg (g' *ᵥ x); congr(g' * ($eqStep1) * g')).symm
def autGroup (R : Type) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | L.IsEndomorphism g.1}
  mul_mem' hg hh := IsHom.mul hg hh
  one_mem' x := by simp
  inv_mem' {g} hg := IsHom.of_mul_eq_one hg g.mul_inv
def IsRationalSubalgebra (U : Submodule ℚ (Fin n → ℚ)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, L.ad ℚ x *ᵥ y ∈ U
structure SizeLE (g : ℕ) : Prop where
  dim_le : n ≤ g
  natAbs_le : ∀ i j k, (L.c i j k).natAbs ≤ g
end LieLattice
end
end

-- Definitions.Shimura.OptimalSubvariety
section
namespace Zariski
variable {A : Type} (C : Set A → Prop)
def IsSubvariety (W : Set A) : Prop :=
  C W ∧ W.Nonempty ∧ ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def chainLengths (W : Set A) : Set ℕ :=
  {m | ∃ c : Fin (m + 1) → Set A, StrictMono c ∧ ∀ i, IsSubvariety C (c i) ∧ c i ⊆ W}
noncomputable def dim (W : Set A) : ℕ := sSup (chainLengths C W)
def IsComponent (W Z : Set A) : Prop := Maximal (fun Y => IsSubvariety C Y ∧ Y ⊆ Z) W
variable (Special : Set A → Prop)
noncomputable def defect (W : Set A) : ℤ :=
  (sInf {m | ∃ S, Special S ∧ W ⊆ S ∧ dim C S = m} : ℕ) - (dim C W : ℤ)
def IsOptimal (V W : Set A) : Prop :=
  IsSubvariety C W ∧ W ⊆ V ∧
    ∀ W', IsSubvariety C W' → W ⊂ W' → W' ⊆ V → defect C Special W < defect C Special W'
def IsAtypical (S V W : Set A) : Prop :=
  ∃ T, Special T ∧ T ⊆ S ∧ IsComponent C W (V ∩ T) ∧ dim C V + dim C T < dim C W + dim C S
def IsMaximalSpecial (V Q : Set A) : Prop := Maximal (fun S => Special S ∧ S ⊆ V) Q
def IsSpecialClosure (W S : Set A) : Prop := IsLeast {S | Special S ∧ W ⊆ S} S
end Zariski
end

-- Definitions.Variety.GeneralType
section
abbrev ValuationSubring.IsOver {K : Type*} [Field K] (O : ValuationSubring K) (k : Type*)
    [CommSemiring k] [Algebra k K] : Prop :=
  ∀ a : k, algebraMap k K a ∈ O
namespace FunctionField
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℕ}
variable (k) in
structure IsDivisorial (O : ValuationSubring K) : Prop where
  ne_top : O ≠ ⊤
  exists_curve : ∃ F : IntermediateField k K, O.IsOver F ∧ Algebra.trdeg F K ≤ 1
variable (k) in
noncomputable def topWedge (z : Fin n → K) : ⋀[K]^n Ω[K⁄k] :=
  exteriorPower.ιMulti K n fun i ↦ KaehlerDifferential.D k K (z i)
variable (k) in
def RegularOn (R : Set K) (ω : ⋀[K]^n Ω[K⁄k]) : Prop :=
  ∃ (t : ℕ) (a : Fin t → K) (f : Fin t → Fin n → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • topWedge k (f j)
variable (k K n m) in
abbrev PluriForm : Type _ := TensorPower K m (⋀[K]^n Ω[K⁄k])
def IsRegularOn (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e ↦ topWedge k (z a e) : PluriForm k K n m)
variable (k K) in
def IsGeneralType : Prop :=
  Algebra.EssFiniteType k K ∧ ∃ (n m : ℕ) (z : Fin n → K) (ω : PluriForm k K n m),
    IsTranscendenceBasis k z ∧ ω ≠ 0 ∧ ∀ O : ValuationSubring K, IsDivisorial k O →
      IsRegularOn O ω ∧ ∀ i, IsRegularOn O (z i • ω)
def IsRegularCoefficient (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → O.IsOver k →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j ↦ D i (u j)).det ^ m
end FunctionField
end

-- Definitions.Variety.RationalFunction
section
open CategoryTheory
noncomputable section
namespace AlgebraicGeometry.Scheme
def constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom
variable {X : Scheme.{0}} [IsIntegral X]
def localRing (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range
def VanishesAt (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f
def IsUnitAt (x : X) (f : X.functionField) : Prop := f ≠ 0 ∧ f ∈ localRing x ∧ f⁻¹ ∈ localRing x
def HasValue {L : Type} [Field L] (p : Spec (.of L) ⟶ X) (f : X.functionField) (z : L) : Prop :=
  ∃ a, algebraMap _ X.functionField a = f ∧ Scheme.stalkClosedPointTo p a = z
end AlgebraicGeometry.Scheme
end
end

-- Definitions.Variety.DisjointCompositum
section
structure Field.IsDisjointCompositum {k F K L : Type*} [Field k] [Field F] [Field K] [Field L]
    [Algebra k K] [Algebra F L] (a : k →+* F) (φ : K →+* L) : Prop where
  comp_eq : φ.comp (algebraMap k K) = (algebraMap F L).comp a
  linearIndependent_fin (n) (x : Fin n → K) : LinearIndependent k x → LinearIndependent F (φ ∘ x)
  adjoin_eq_top : IntermediateField.adjoin F (Set.range φ) = ⊤
end

-- Lib.Polynomial.Multivariate.Descent
section
abbrev sourceTypeUp0641.{u} {α : Sort u} (_ : α) : Sort u := α
namespace MvPolynomial
section
variable {R S σ : Type*} [CommRing R] [CommRing S] [Algebra R S] (N : Submonoid R)
  [IsLocalization N S]
noncomputable local instance srcUp06411 : sourceTypeUp0641 (@algebraMvPolynomial) := @algebraMvPolynomial
theorem exists_map_eq_smul (P : MvPolynomial σ S) :
    ∃ n ∈ N, ∃ Q : MvPolynomial σ R, Q.map (algebraMap R S) = n • P := by
  obtain ⟨⟨Q, _, n, hn, rfl⟩, eq⟩ := IsLocalization.surj (N.map (C (σ := σ))) P
  exact ⟨n, hn, Q, by simpa [mul_comm, Algebra.smul_def] using eq.symm⟩
theorem exists_C_mul_mem {J : Ideal (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (mem : f.map (algebraMap R S) ∈ J.map (map (algebraMap R S))) : ∃ n ∈ N, C n * f ∈ J := by
  simpa using
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (N.map C) (MvPolynomial σ S) J f).1 mem
end
variable (k : Type*) {L M σ : Type*} [Field k] [CommRing L] [CommRing M] [Algebra k L] [Algebra k M]
  [Algebra L M] [IsScalarTower k L M] {f : MvPolynomial σ L} {x : σ → M}
theorem exists_aeval_ne_zero_of_linearIndependent {B S ι : Type*} [CommRing B] [CommRing S]
    [Algebra k B] [Algebra k S] [Algebra B S] [IsScalarTower k B S] (φ : L →ₐ[k] S)
    {e : Module.Basis ι k L} (independent : LinearIndependent B (φ ∘ e)) (ne : aeval x f ≠ 0) :
    ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧ aeval x g ≠ 0 ∧
      ∀ y : σ → B, f.eval₂ φ (algebraMap B S ∘ y) = 0 → aeval y g = 0 := by
  obtain ⟨t, rfl⟩ := (algebraTensorAlgEquiv k L).surjective f
  obtain ⟨g, rfl⟩ := t.eq_repr_basis_left e
  obtain ⟨i, hi, term_ne⟩ : ∃ i ∈ g.support, aeval x (g i) ≠ 0 := by
    by_contra! zero
    simp +contextual [Finsupp.sum, aeval_map_algebraMap, zero, -Finsupp.mem_support_iff] at ne
  refine ⟨g i, fun m ↦ ?_, term_ne, fun y zero ↦ ?_⟩
  ·
    have trivial : ∑ j ∈ g.support, (g j).coeff m • e j = 0 → (g i).coeff m = 0 :=
      (linearIndependent_iff'.1 e.linearIndependent _ _ · i hi)
    simpa [Finsupp.sum, coeff_map, Algebra.smul_def, mul_comm, not_imp_not] using trivial
  ·
    have relation : ∑ j ∈ g.support, aeval y (g j) • φ (e j) = 0 := by
      simpa [Finsupp.sum, ← aeval_def, aeval_algebraMap_apply, Algebra.smul_def,
        mul_comm] using zero
    exact linearIndependent_iff'.1 independent _ _ relation i hi
theorem exists_aeval_ne_zero_forall_eval_imp (ne : aeval x f ≠ 0) :
    ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧ aeval x g ≠ 0 ∧
      ∀ y : σ → k, eval (algebraMap k L ∘ y) f = 0 → aeval y g = 0 :=
  exists_aeval_ne_zero_of_linearIndependent k (.id k L)
    (Module.Basis.ofVectorSpace k L).linearIndependent ne
theorem exists_eval_eq_dual (π : Module.Dual k L) : ∃ g : MvPolynomial σ k, g.support ⊆ f.support ∧
    ∀ y : σ → k, eval y g = π (eval (algebraMap k L ∘ y) f) := by
  classical
  refine ⟨∑ m ∈ f.support, monomial m (π (f.coeff m)), fun m => ?_, fun y => ?_⟩
  · simp +contextual [coeff_monomial]
  · simp [eval_eq _ f, eval_monomial, Finsupp.prod, ← map_pow, ← map_prod, mul_comm,
      ← Algebra.smul_def]
end MvPolynomial
end

-- Lib.Polynomial.Divisibility.FractionField
section
section
namespace Polynomial
end Polynomial
open Polynomial
variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S]
theorem Polynomial.exists_mul_add_mul_eq_C_of_isCoprime {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {a b : R[X]}
    (coprime : IsCoprime (a.map (algebraMap R K)) (b.map (algebraMap R K))) :
    ∃ r ≠ 0, ∃ u v : R[X], u * a + v * b = C r := by
  let := algebra R K
  have := isLocalization (nonZeroDivisors R) K
  have one : algebraMap R[X] K[X] 1 ∈ (Ideal.span {a, b}).map (algebraMap R[X] K[X]) := by
    simpa [Ideal.map_span, Set.image_pair, Ideal.mem_span_pair] using! coprime
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors R).map C)] at one
  simpa [Ideal.mem_span_pair] using one
theorem Irreducible.exists_mul_add_mul_eq_C [UniqueFactorizationMonoid R] {p q : R[X]}
    (hp : Irreducible p) (pos : 0 < p.natDegree) (not_dvd : ¬p ∣ q) :
    ∃ r ≠ 0, ∃ u v : R[X], u * p + v * q = C r := by
  have primitive : p.IsPrimitive := hp.isPrimitive pos.ne'
  have irreducible : Irreducible (p.map (algebraMap R (FractionRing R))) :=
    primitive.irreducible_iff_irreducible_map_fraction_map.1 hp
  exact exists_mul_add_mul_eq_C_of_isCoprime
    (irreducible.coprime_iff_not_dvd.2 (mt primitive.dvd_of_fraction_map_dvd_fraction_map not_dvd))
theorem Irreducible.eval₂_eq_zero_iff_dvd [UniqueFactorizationMonoid R] {φ : R →+* S}
    {p : R[X]} {y : S} (hp : Irreducible p) (injective : Function.Injective φ)
    (root : p.eval₂ φ y = 0) (q : R[X]) : q.eval₂ φ y = 0 ↔ p ∣ q := by
  refine ⟨fun hq ↦ by_contra fun not_dvd ↦ ?_,
    fun dvd ↦ eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ y dvd root⟩
  rw [injective_iff_map_eq_zero] at injective
  obtain ⟨r, ne, u, v, bezout⟩ :=
    hp.exists_mul_add_mul_eq_C (natDegree_pos_of_eval₂_root hp.ne_zero φ root injective) not_dvd
  exact ne (injective r (by simpa [root, hq] using congr(eval₂ φ y $bezout).symm))
theorem Polynomial.exists_isPrimitive_eq_C_mul {P : ℚ[X]} (ne : P ≠ 0) : ∃ f : ℤ[X], f.IsPrimitive ∧
    f.natDegree = P.natDegree ∧ ∃ c ≠ 0, P = C c * f.map (algebraMap ℤ ℚ) := by
  obtain ⟨b, hb, clear⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) P
  set Q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) P
  have eq : P = C (Q.content / b : ℚ) * Q.primPart.map (algebraMap ℤ ℚ) := by
    ext i
    rw [Q.eq_C_content_mul_primPart] at clear
    simpa [field, mul_comm, nonZeroDivisors.ne_zero hb] using congr(($clear).coeff i).symm
  have c_ne := C_ne_zero.1 (left_ne_zero_of_mul (eq.symm.trans_ne ne))
  refine ⟨_, Q.isPrimitive_primPart, ?_, _, c_ne, eq⟩
  rw [eq, natDegree_C_mul c_ne, natDegree_map_eq_of_injective (RingHom.injective_int _)]
end
end

-- Lib.Polynomial.Homogeneous.Basic
section
section WeightedSMul
variable {σ M : Type*} [CommMonoid M] {w : σ → ℕ} {x : σ → M}
def weightedSMul (w : σ → ℕ) (t : M) (x : σ → M) (i : σ) : M := t ^ w i * x i
@[simp] theorem weightedSMul_one : weightedSMul w 1 x = x :=
  funext fun _ ↦ by simp [weightedSMul]
@[simp] theorem weightedSMul_weight_one (t : M) : weightedSMul 1 t x = t • x :=
  funext fun _ ↦ by simp [weightedSMul]
@[simp] theorem weightedSMul_weightedSMul (s t : M) :
    weightedSMul w s (weightedSMul w t x) = weightedSMul w (s * t) x :=
  funext fun _ ↦ by simp [weightedSMul, mul_pow, mul_assoc]
theorem weightedSMul_sumElim {τ : Type*} (w' : τ → ℕ) (t : M) (x' : τ → M) :
    weightedSMul (Sum.elim w w') t (Sum.elim x x') =
      Sum.elim (weightedSMul w t x) (weightedSMul w' t x') :=
  funext (by simp [weightedSMul])
end WeightedSMul
namespace MvPolynomial
variable {σ τ ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  {w : σ → ℕ} {d : ℕ} {P : MvPolynomial σ R}
theorem finrank_homogeneousSubmodule {K : Type*} [CommRing K] [Nontrivial K] {n e : ℕ}
    (card_eq : Fintype.card ι = n + 1) :
    Module.finrank K (homogeneousSubmodule ι K e) = (e + n).choose n := by
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  calc _ = Nat.card {d : ι →₀ ℕ | d.degree = e} :=
        Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
    _ = Nat.card (Sym ι e) := Nat.card_congr (Sym.equivNatSum ι e).symm
    _ = (n + e).choose e := by simp [Sym.card_sym_eq_choose, card_eq, add_right_comm n 1]
    _ = (e + n).choose n := by rw [add_comm, Nat.choose_symm_add]
theorem IsWeightedHomogeneous.aeval_weightedSMul (hP : P.IsWeightedHomogeneous w d) (t : A)
    (y : σ → A) : aeval (weightedSMul w t y) P = t ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_pow,
    weightedSMul, ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring
theorem IsHomogeneous.aeval_smul_eq_pow_mul (hP : P.IsHomogeneous d) (t : A) (x : σ → A) :
    MvPolynomial.aeval (t • x) P = t ^ d * MvPolynomial.aeval x P := by
  simpa using IsWeightedHomogeneous.aeval_weightedSMul hP t x
theorem IsHomogeneous.aeval_div {K : Type*} [Field K] [Algebra R K] (hP : P.IsHomogeneous d)
    (x : σ → K) (t : K) :
    MvPolynomial.aeval (fun i => x i / t) P = MvPolynomial.aeval x P / t ^ d := by
  simpa only [Pi.smul_def, smul_eq_mul, inv_pow, div_eq_inv_mul] using
    hP.aeval_smul_eq_pow_mul t⁻¹ x
theorem IsWeightedHomogeneous.aeval_monomial_eq (hP : P.IsWeightedHomogeneous w d) (x : σ → A) :
    aeval (fun i => Polynomial.monomial (w i) (x i)) P = Polynomial.monomial d (aeval x P) := by
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm (Polynomial.C _)]
  exact (hP.aeval_weightedSMul ..).trans (congrArg _ (aeval_algebraMap_apply (Polynomial A) x P))
theorem coeff_aeval_monomial (w : σ → ℕ) (x : σ → A) (P : MvPolynomial σ R) (e : ℕ) :
    (aeval (fun i => Polynomial.monomial (w i) (x i)) P).coeff e =
      aeval x (weightedHomogeneousComponent w e P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have form := isWeightedHomogeneous_monomial w m a rfl
    rw [form.aeval_monomial_eq, Polynomial.coeff_monomial, weightedHomogeneousComponent_of_mem form]
    split_ifs <;> simp_all
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
theorem eval_aeval_monomial {x : σ → A} {t : A} :
    (aeval (fun i => Polynomial.monomial (w i) (x i)) P).eval t = aeval (weightedSMul w t x) P := by
  simpa [mul_comm (x _)] using! comp_aeval_apply
    (f := fun i => Polynomial.monomial (w i) (x i)) ((Polynomial.aeval t).restrictScalars R) P
section Domain
variable {K : Type*} [CommRing K] [IsDomain K] [Infinite K] [Algebra R K] {x : σ → K}
theorem aeval_weightedSMul_eq_zero_iff : (∀ t ≠ 0, aeval (weightedSMul w t x) P = 0) ↔
    ∀ e, aeval x (weightedHomogeneousComponent w e P) = 0 := by
  simp only [← eval_aeval_monomial, ← coeff_aeval_monomial]
  generalize aeval (fun i => Polynomial.monomial (w i) (x i)) P = Q
  refine ⟨fun roots ↦ ?_, fun coeffs ↦ ?_⟩
  · obtain rfl : Q = 0 := Q.eq_zero_of_infinite_isRoot
      ((Set.finite_singleton 0).infinite_compl.mono fun t ↦ roots t)
    simp
  · obtain rfl : Q = 0 := by
      ext
      simp [coeffs]
    simp
theorem eval_homogeneousComponent_eq_zero_of_smul {f : MvPolynomial σ K} {y : σ → K}
    (vanish : ∀ t : K, t ≠ 0 → eval (t • y) f = 0) (e : ℕ) :
    eval y (homogeneousComponent e f) = 0 :=
  (aeval_weightedSMul_eq_zero_iff (w := 1)).1 (by simpa using vanish) e
end Domain
section Determinant
variable {S : Type*} [CommRing S] [DecidableEq ι] {m : ι → ℕ} {N : Matrix ι ι (MvPolynomial σ S)}
theorem isHomogeneous_det_of_rows (hN : ∀ i j, (N i j).IsHomogeneous (m i)) :
    N.det.IsHomogeneous (∑ i, m i) := by
  simpa using Matrix.det_mem_graded_sum_add_sum (homogeneousSubmodule σ S) (r := m) (c := 0) hN
theorem isHomogeneous_pow_apply (hN : ∀ i j, (N i j).IsHomogeneous 1) (k : ℕ) (i j) :
    ((N ^ k) i j).IsHomogeneous k := by
  induction k generalizing j with
  | zero => by_cases eq : i = j <;> simp [eq, isHomogeneous_one, isHomogeneous_zero]
  | succ k ih => exact pow_succ N k ▸ .sum _ _ _ fun l _ ↦ (ih l).mul (hN l j)
end Determinant
end MvPolynomial
end

-- Lib.Polynomial.Norm.RootBound
section
open Finset
section
namespace Polynomial
end Polynomial
open Polynomial
variable {K : Type*} [NormedField K] {p : K[X]} {a x : K} {ε : ℝ}
theorem Polynomial.norm_le_sum_norm_coeff {A : Type*} [CommRing A] {q : A[X]} (χ : A →+* K)
    (one_le : 1 ≤ ‖χ q.leadingCoeff‖) (root : q.eval₂ χ a = 0) :
    ‖a‖ ≤ ∑ i ∈ range (q.natDegree + 1), ‖χ (q.coeff i)‖ := by
  have ne : χ q.leadingCoeff ≠ 0 := norm_pos_iff.1 (one_pos.trans_le one_le)
  have cauchy : ‖a‖₊ < (range q.natDegree).sup (‖χ <| q.coeff ·‖₊) / ‖χ q.leadingCoeff‖₊ + 1 := by
    have leading := leadingCoeff_map_of_leadingCoeff_ne_zero χ ne
    simpa [cauchyBound, natDegree_map_of_leadingCoeff_ne_zero χ ne, leading] using
      IsRoot.norm_lt_cauchyBound (leadingCoeff_ne_zero.1 (leading.trans_ne ne))
        ((eval_map ..).trans root)
  replace one_le : 1 ≤ ‖χ q.leadingCoeff‖₊ := one_le
  grw [div_le_self zero_le one_le, Finset.sup_le fun _ ↦ single_le_sum_of_canonicallyOrdered,
    one_le] at cauchy
  simpa [sum_range_succ, ← NNReal.coe_le_coe] using cauchy.le
variable (K) in
theorem RingHom.IsIntegralElem.exists_norm_le {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} {b : B} (hb : f.IsIntegralElem b) : ∃ (n : ℕ) (c : ℕ → A),
      ∀ χ : B →+* K, ‖χ b‖ ≤ ∑ i ∈ Finset.range n, ‖χ (f (c i))‖ := by
  obtain ⟨P, monic, root⟩ := hb
  refine ⟨P.natDegree + 1, P.coeff, fun χ ↦ ?_⟩
  have value : P.eval₂ (χ.comp f) (χ b) = 0 := by rw [← hom_eval₂, root, map_zero]
  exact norm_le_sum_norm_coeff _ (by simp [monic.leadingCoeff]) value
theorem Polynomial.Monic.exists_norm_pow_le_of_isRoot {p : ℂ[X]} {y : ℂ} (hp : p.Monic) (hy : p.IsRoot y) :
    ∃ j < p.natDegree, ‖y‖ ^ (p.natDegree - j) ≤ 2 ^ (p.natDegree - j) * ‖p.coeff j‖ := by
  obtain rfl | ne := eq_or_ne y 0
  · have pos : 0 < p.natDegree :=
      natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hp.ne_zero hy)
    exact ⟨0, pos, by simp [pos.ne']⟩
  let q := p.scaleRoots (2 / y)
  have root : q.IsRoot 2 := by simpa [ne, hy.eq_zero] using p.scaleRoots_eval_mul y (2 / y)
  have cauchy : 2 < (range p.natDegree).sup (‖q.coeff ·‖₊) + 1 := by
    simpa [cauchyBound, q, hp.leadingCoeff] using
      root.norm_lt_cauchyBound (scaleRoots_ne_zero hp.ne_zero _)
  obtain ⟨j, lt, large⟩ : ∃ j < p.natDegree, 1 < ‖q.coeff j‖₊ := by
    simpa [← one_add_one_eq_two, Finset.lt_sup_iff] using cauchy
  refine ⟨j, lt, ?_⟩
  rw [mul_comm]
  simpa [q, ← NNReal.coe_le_coe, div_pow, ← mul_div_assoc, le_div_iff₀, ne] using large.le
theorem Polynomial.Monic.exists_isRoot_norm_sub_lt [IsAlgClosed K] (monic : p.Monic) (hε : 0 ≤ ε)
    (small : ‖p.eval x‖ < ε ^ p.natDegree) : ∃ r, p.IsRoot r ∧ ‖x - r‖ < ε := by
  contrapose! small with far
  have splits := IsAlgClosed.splits p
  calc ε ^ p.natDegree = (p.roots.map fun _ ↦ ε).prod := by simp [splits.natDegree_eq_card_roots]
    _ ≤ (p.roots.map (‖x - ·‖)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hε) fun r hr ↦ far r (isRoot_of_mem_roots hr)
    _ = ‖p.eval x‖ := by
        rw [splits.eval_eq_prod_roots_of_monic monic]
        exact Multiset.prod_hom' _ (normHom (α := K)) _
end
end

-- Lib.Polynomial.ProjectiveLine.StandardNodes
section
open OnePoint
namespace ParabolicBundle
variable (A : Type) [CommRing A]
def zeroOneInfty [Nontrivial A] : Fin 3 ↪ OnePoint A :=
  ⟨![(0 : A), (1 : A), ∞], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩
theorem coe_zeroOneInfty [Nontrivial A] :
    ⇑(zeroOneInfty A) = ![((0 : A) : OnePoint A), (1 : A), ∞] := rfl
variable {A}
theorem map_zeroOneInfty [Nontrivial A] {B : Type} [CommRing B] [Nontrivial B] (f : A →+* B)
    (v : Fin 3) : (zeroOneInfty A v).map f = zeroOneInfty B v := by
  fin_cases v <;> simp [coe_zeroOneInfty]
variable [CharZero A]
abbrev harmonicNode : Fin 3 → ℤ := ![0, 1, -1]
variable (A) in
def fourMarkedPoints : Option (Fin 3) ↪ OnePoint A :=
  .optionMap ⟨fun i => harmonicNode i, Int.cast_injective.comp (by decide)⟩
theorem fourMarkedPoints_apply (v) :
    fourMarkedPoints A v = v.elim ∞ fun i => ↑(harmonicNode i : A) := by
  cases v <;> rfl
theorem map_fourMarkedPoints {B : Type} [CommRing B] [CharZero B] (f : A →+* B) (v) :
    (fourMarkedPoints A v).map f = fourMarkedPoints B v := by
  cases v <;> simp [fourMarkedPoints_apply]
theorem coe_notMem_range_fourMarkedPoints {I : A} (sq_eq : I ^ 2 = -1) :
    (I : OnePoint A) ∉ Set.range (fourMarkedPoints A) := by
  rintro ⟨v, eq⟩
  fin_cases v <;> cases eq <;> norm_num at sq_eq
section FourthRoots
variable {I : A} (sq_eq : I ^ 2 = -1)
def fourthRoots : Option (Fin 3) ↪ A :=
  ⟨(·.elim 1 ![-1, -I, I]), fun v w => by fin_cases v <;> fin_cases w <;> simp <;> grind⟩
theorem fourthRoots_apply (v) : fourthRoots sq_eq v = v.elim 1 ![-1, -I, I] := rfl
theorem fourthRoots_pow_four (v) : fourthRoots sq_eq v ^ 4 = 1 := by
  fin_cases v <;> simp [fourthRoots_apply] <;> grind
end FourthRoots
theorem exists_smul_fourthRoots {K : Type} [Field K] [CharZero K] [DecidableEq K] {I : K}
    (sq_eq : I ^ 2 = -1) : ∃ γ : GL (Fin 2) K,
      (∀ v, γ • (fourthRoots sq_eq v : OnePoint K) = fourMarkedPoints K v) ∧
        γ • ((0 : K) : OnePoint K) = I := by
  let γ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![I, I; -1, 1] (by simp; grind)
  have action (w : K) : γ • OnePoint.some w = if w = 1 then ∞ else ↑(I * (1 + w) / (1 - w)) := by
    simp [γ, smul_some_eq_ite, neg_add_eq_zero, mul_add, sub_eq_add_neg, add_comm]
  refine ⟨γ, fun v => ?_, by simp [action]⟩
  fin_cases v <;> simp [fourthRoots_apply, fourMarkedPoints_apply, action] <;> grind
variable (A) in
def negMarkedPoints (N : ℕ) : Option (Fin N) ↪ OnePoint A :=
  .optionMap ⟨fun i => -((i : ℕ) + 1), fun _ _ => by simp [Fin.ext_iff]⟩
theorem negMarkedPoints_apply {N : ℕ} (v) :
    negMarkedPoints A N v = v.elim ∞ fun i => ↑(-((i : ℕ) + 1) : A) := by
  cases v <;> rfl
theorem map_negMarkedPoints {B : Type} [CommRing B] [CharZero B] (f : A →+* B) {N : ℕ} (v) :
    (negMarkedPoints A N v).map f = negMarkedPoints B N v := by
  cases v <;> simp [negMarkedPoints_apply]
end ParabolicBundle
end

-- Lib.Polynomial.Derivative.Directional
section
section
namespace MvPolynomial
end MvPolynomial
open MvPolynomial
variable {σ τ R A : Type*} [Fintype σ] [CommRing R] [CommRing A] [Algebra R A]
noncomputable def MvPolynomial.derivAlong (x : σ → A) : (σ → A) →ₗ[A] MvPolynomial σ R →ₗ[R] A :=
  Fintype.linearCombination A fun l ↦ (aeval x).toLinearMap ∘ₗ (pderiv l).toLinearMap
variable (x v : σ → A) (P Q : MvPolynomial σ R)
theorem MvPolynomial.derivAlong_apply : derivAlong x v P = ∑ l, v l * aeval x (pderiv l P) := by
  simp [derivAlong, Fintype.linearCombination_apply]
@[simp] theorem MvPolynomial.derivAlong_C (r : R) : derivAlong x v (C r : MvPolynomial σ R) = 0 := by
  simp [derivAlong_apply]
@[simp] theorem MvPolynomial.derivAlong_one : derivAlong x v (1 : MvPolynomial σ R) = 0 := by
  simp [derivAlong_apply]
@[simp] theorem MvPolynomial.derivAlong_X (l : σ) : derivAlong x v (X l : MvPolynomial σ R) = v l := by
  classical
  simp [derivAlong_apply, Pi.single_apply, apply_ite]
theorem MvPolynomial.derivAlong_mul :
    derivAlong x v (P * Q) = derivAlong x v P * aeval x Q + aeval x P * derivAlong x v Q := by
  simp only [derivAlong_apply, pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (aeval x P)]
theorem MvPolynomial.derivAlong_rename [Fintype τ] (f : τ → σ) (P : MvPolynomial τ R) :
    derivAlong x v (rename f P) = derivAlong (x ∘ f) (v ∘ f) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P t hP => simp [derivAlong_mul, hP, aeval_rename]
theorem Derivation.apply_aeval_eq_derivAlong (D : Derivation R A A) (x : σ → A)
    (P : MvPolynomial σ R) : D (aeval x P) = derivAlong x (D ∘ x) P := by
  simp [D.map_aeval_eq_sum_pderiv, derivAlong_apply, mul_comm]
theorem MvPolynomial.hasFDerivAt_aeval {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Algebra R 𝕜]
    (P : MvPolynomial σ R) (x : σ → 𝕜) :
    HasFDerivAt (aeval · P) ((derivAlong x).flip P).toContinuousLinearMap x := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using (hasFDerivAt_const _ x).congr_fderiv (by ext; simp)
  | add P Q hP hQ => simpa using hP.fun_add hQ
  | mul_X P i hP =>
    simpa using (hP.fun_mul (hasFDerivAt_apply i x)).congr_fderiv
      (by ext; simp [derivAlong_mul, add_comm, mul_comm])
end
end

-- Lib.Field.LinearDisjointness.RegularExtension
section
open Polynomial
open scoped TensorProduct
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
namespace FunctionField
instance : IsIntegrallyClosedIn (algebraicClosure k K) K :=
  inferInstanceAs (IsIntegrallyClosedIn (integralClosure k K) K)
end FunctionField
instance IsAlgClosed.isIntegrallyClosedIn {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    [IsAlgClosed k] : IsIntegrallyClosedIn k A :=
  isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k A).injective, fun {x} hx ↦
    minpoly.mem_range_of_degree_eq_one k x
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))⟩
theorem Algebra.TensorProduct.isIntegrallyClosedIn_of_isDomain (k' : Type*) [Field k']
    [Algebra k k'] [IsAlgClosed k'] [IsDomain (k' ⊗[k] K)] : IsIntegrallyClosedIn k K := by
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap k K).injective, fun {a} ha ↦ ?_⟩
  let j : K →ₐ[k] k' ⊗[k] K := includeRight
  have integral : IsIntegral k' (j a) := (ha.map j).tower_top
  obtain ⟨c, eq : c ⊗ₜ 1 = j a⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral integral
  obtain ⟨l, constant⟩ : j a ∈ (⊥ : Subalgebra k _) :=
    (Subalgebra.LinearDisjoint.include_range k k' K).inf_eq_bot.le ⟨⟨c, eq⟩, a, rfl⟩
  exact ⟨l, j.injective ((j.commutes l).trans constant)⟩
theorem transcendental_iff_linearIndependent_pow {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {t : A} : Transcendental R t ↔ LinearIndependent R fun n : ℕ ↦ t ^ n := by
  have powers := linearIndependent_powers_iff_aeval (Algebra.lmul R A t) 1
  simp only [← map_pow, aeval_algHom_apply] at powers
  simpa [transcendental_iff] using powers.symm
end

-- Lib.Field.MonicRoots
section
open Polynomial NumberField
theorem Polynomial.Monic.exists_eval₂_eq_zero_quotient {R Ω : Type} [CommRing R]
    [Field Ω] [IsAlgClosed Ω] {I : Ideal (𝓞 Ω)} {P : R[X]} (monic : P.Monic) (ne : P.degree ≠ 0)
    (q : R →+* 𝓞 Ω ⧸ I) : ∃ a, P.eval₂ q a = 0 := by
  nontriviality 𝓞 Ω ⧸ I
  obtain ⟨Q, lifts, degree_eq, Q_monic⟩ : ∃ Q : (𝓞 Ω)[X],
      Q.map (Ideal.Quotient.mk I) = P.map q ∧ Q.degree = (P.map q).degree ∧ Q.Monic :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective Ideal.Quotient.mk_surjective _)
      (monic.map q)
  obtain ⟨z, root⟩ : ∃ z : Ω, aeval z Q = 0 :=
    IsAlgClosed.exists_aeval_eq_zero Ω Q (by rwa [degree_eq, monic.degree_map])
  have integral : IsIntegral (𝓞 Ω) z := ⟨Q, Q_monic, root⟩
  obtain ⟨a, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 Ω)).1 integral
  have isRoot : Q.IsRoot a := by simpa [aeval_algebraMap_apply] using root
  exact ⟨Ideal.Quotient.mk I a, by rw [← eval_map, ← lifts, isRoot.map]⟩
theorem RingHom.exists_extension_quotient_ringOfIntegers {O k Ω : Type} [CommRing O] [Field k]
    [Field Ω] [IsAlgClosed Ω] {I : Ideal (𝓞 Ω)} (over_int : Algebra.IsIntegral ℤ k) {v : O →+* k}
    {f : O →+* 𝓞 Ω ⧸ I} (ker_le : ker v ≤ ker f) : ∃ g : k →+* 𝓞 Ω ⧸ I, g.comp v = f := by
  set A := 𝓞 Ω ⧸ I
  let graphs := {G : Subring (k × A) | ∀ a, (0, a) ∈ G → a = 0}
  have trace {E : Type} [CommRing E] {φ : E →+* k} {ψ : E →+* A} (le : ker φ ≤ ker ψ) :
      (φ.prod ψ).range ∈ graphs := by
    rintro a ⟨c, eq⟩
    obtain ⟨zero, rfl⟩ := Prod.mk.inj eq
    exact le zero
  obtain ⟨G, above, hG⟩ : ∃ G, (v.prod f).range ≤ G ∧ Maximal (· ∈ graphs) G := by
    refine zorn_le_nonempty₀ graphs ?_ _ (trace ker_le)
    refine fun C subset chain G₀ mem₀ ↦ ⟨sSup C, fun a ha ↦ ?_, fun _ ↦ le_sSup⟩
    obtain ⟨G, mem, ha⟩ := (Subring.mem_sSup_of_directedOn ⟨G₀, mem₀⟩ chain.directedOn).1 ha
    exact subset mem a ha
  let p := (fst k A).domRestrict G
  let q := (snd k A).domRestrict G
  have injective : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, a⟩, mem⟩ (rfl : x = 0)
    simp [hG.prop a mem]
  let := p.toAlgebra
  have : Algebra.IsIntegral G k := .tower_top ℤ
  let : Field G := (isField_of_isIntegral_of_isField injective (Field.toIsField k)).toField
  have surjective : Function.Surjective p := fun x ↦ by
    have integral := Algebra.IsIntegral.isIntegral (R := G) x
    obtain ⟨a, root⟩ : ∃ a, (minpoly G x).eval₂ q a = 0 :=
      (minpoly.monic integral).exists_eval₂_eq_zero_quotient (minpoly.degree_pos integral).ne' q
    let G' := ((eval₂RingHom p x).prod (eval₂RingHom q a)).range
    have graph : G' ∈ graphs := trace fun F hF ↦
      eval₂_eq_zero_of_dvd_of_eval₂_eq_zero q a (minpoly.dvd G x hF) root
    have le : G ≤ G' := fun y hy ↦ ⟨C ⟨y, hy⟩, by simp [p, q]⟩
    have mem : (x, a) ∈ G := hG.le_of_ge graph le ⟨X, by simp⟩
    exact ⟨⟨(x, a), mem⟩, rfl⟩
  let e : G ≃+* k := .ofBijective p ⟨injective, surjective⟩
  refine ⟨q.comp e.symm, ext fun c ↦ ?_⟩
  exact congrArg q (e.symm_apply_apply ⟨(v c, f c), above ⟨c, rfl⟩⟩)
end

-- Lib.Growth.Logarithm
section
theorem Nat.pow_le_two_pow_mul (x k : ℕ) : x ^ k ≤ 2 ^ (x * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
theorem Real.exp_le_two_pow {x : ℝ} {n : ℕ} (le : 2 * x ≤ n) : exp x ≤ 2 ^ n :=
  have half_le : 1 / 2 ≤ log 2 := by linarith [log_two_gt_d9]
  calc exp x ≤ exp (n * (1 / 2)) := exp_le_exp.2 (by linarith)
    _ ≤ exp (n * log 2) := by grw [half_le]
    _ = 2 ^ n := by rw [exp_nat_mul, exp_log two_pos]
theorem Real.pow_le_exp_mul {c : ℝ} (hc : 0 ≤ c) (m : ℕ) : c ^ m ≤ exp (m * c) :=
  (pow_le_pow_left₀ hc (by linarith [add_one_le_exp c]) m).trans_eq (exp_nat_mul ..).symm
theorem Real.log_two_le_one : log 2 ≤ 1 := by linarith [log_two_lt_d9]
theorem Real.log_natCast_le_log_natCast {a b : ℕ} (le : a ≤ b) : log a ≤ log b := by
  obtain rfl | pos := a.eq_zero_or_pos
  · simpa using log_natCast_nonneg b
  · gcongr
theorem Nat.add_one_pow_le_pow_self_mul_two_pow (n k : ℕ) :
    (n + 1) ^ k ≤ k ^ k * 2 ^ n := by
  obtain rfl | pos := k.eq_zero_or_pos
  · simpa using Nat.one_le_two_pow
  calc (n + 1) ^ k ≤ (k * (n / k + 1)) ^ k := Nat.pow_le_pow_left (Nat.lt_mul_div_succ n pos) k
    _ ≤ (k * 2 ^ (n / k)) ^ k := by
      gcongr
      exact Nat.lt_two_pow_self
    _ = k ^ k * 2 ^ (n / k * k) := by ring
    _ ≤ k ^ k * 2 ^ n :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (n.div_mul_le_self k))
theorem Nat.sq_le_two_pow_succ : ∀ n : ℕ, n ^ 2 ≤ 2 ^ (n + 1)
  | 0 => by simp
  | n + 1 => (n.add_one_pow_le_pow_self_mul_two_pow 2).trans_eq (by ring)
theorem Nat.le_of_le_mul_log_pow {M B d : ℕ} (le : M ≤ (B * (Nat.log 2 M + 1)) ^ d) :
    M ≤ (2 * d * B) ^ (2 * d) := by
  rcases M.eq_zero_or_pos with rfl | M_pos
  · exact Nat.zero_le _
  refine Nat.le_of_mul_le_mul_right ?_ M_pos
  calc M * M ≤ (B * (Nat.log 2 M + 1)) ^ d * (B * (Nat.log 2 M + 1)) ^ d := Nat.mul_le_mul le le
    _ = B ^ (2 * d) * (Nat.log 2 M + 1) ^ (2 * d) := by rw [← pow_add, ← two_mul, mul_pow]
    _ ≤ B ^ (2 * d) * ((2 * d) ^ (2 * d) * M) := by
      grw [Nat.add_one_pow_le_pow_self_mul_two_pow, Nat.pow_log_le_self 2 M_pos.ne']
    _ = (2 * d * B) ^ (2 * d) * M := by ring
theorem Real.mul_log_le_div_add {x c a : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (ha : 0 < a) :
    c * log x ≤ x / a + a * c ^ 2 :=
  calc c * log x = 2 * c * log √x := by linear_combination -2 * c * log_sqrt hx
    _ ≤ 2 * c * √x := by grw [log_le_self (sqrt_nonneg x)]
    _ ≤ a * c ^ 2 + a⁻¹ * √x ^ 2 := two_mul_le_add_mul_sq ha
    _ = x / a + a * c ^ 2 := by rw [sq_sqrt hx, inv_mul_eq_div, add_comm]
end

-- Definitions.Size.Polynomial
section
open MvPolynomial
namespace Size
variable {R ι : Type*} [CommRing R]
def PolySizeLE (g : ℕ) (P : MvPolynomial ι ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def HasRelationOfSize (g : ℕ) (t : ι → R) : Prop :=
  ∃ H : MvPolynomial ι ℤ, H ≠ 0 ∧ PolySizeLE g H ∧ aeval t H = 0
def IsAlgebraicOfSize (g : ℕ) (y : ι → R) (x : R) : Prop :=
  HasRelationOfSize g fun o : Option ι ↦ o.elim x y
end Size
end

-- Definitions.Size.Tower
section
namespace Growth
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ tower k x
end Growth
end

-- Definitions.NumberField.Radical
section
open Module Real NumberField IsDedekindDomain
variable {K : Type*} [Field K] [NumberField K]
noncomputable def IsDedekindDomain.HeightOneSpectrum.logNorm (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  log (Ideal.absNorm v.asIdeal)
namespace NumberField
noncomputable def truncatedCount (S : Set (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ᶠ v ∈ S, v.logNorm) / finrank ℚ K
noncomputable def logRadical (x : K) : ℝ :=
  truncatedCount {v : HeightOneSpectrum (𝓞 K) | v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1}
end NumberField
end

-- Definitions.NumberField.CMNumbers
section
def Complex.cmNumbers : IntermediateField ℚ ℂ where
  carrier := {a | ∀ σ : ℂ ≃+* ℂ, σ (star a) = star (σ a)}
  mul_mem' := (by simp +contextual); add_mem' := by simp +contextual
  inv_mem' := by simp +contextual
  algebraMap_mem' := by simp
end

-- Lib.Combinatorics.Setoid
section
namespace Setoid
variable {α β : Type*} {ι : Sort*}
theorem iInf_iff {Y : ι → Setoid α} {a b : α} : (⨅ i, Y i) a b ↔ ∀ i, Y i a b := by
  rw [← sInf_range, sInf_iff, Set.forall_mem_range]
theorem comap_iInf (f : α → β) (Y : ι → Setoid β) : (⨅ i, Y i).comap f = ⨅ i, (Y i).comap f :=
  gc_map_comap.u_iInf
abbrev refineFibers (c : α → β) (Y : β → Setoid α) : Setoid α where
  r s t := c s = c t ∧ Y (c s) s t
  iseqv := ⟨fun _ => ⟨rfl, (Y _).refl' _⟩, fun ⟨eq, h⟩ => ⟨eq.symm, eq ▸ (Y _).symm' h⟩,
    fun ⟨eq, h⟩ ⟨eq', h'⟩ => ⟨eq.trans eq', (Y _).trans' h (eq ▸ h')⟩⟩
end Setoid
end

-- Lib.LinearAlgebra.Congruence.UltrametricMatrix
section
namespace Matrix
open scoped Norms.Elementwise
variable {Λ ι κ μ : Type*} [NormedRing Λ] [Fintype ι] [Fintype κ] [Fintype μ]
variable [IsUltrametricDist Λ]
theorem norm_mul_le_mul (A : Matrix ι κ Λ) (B : Matrix κ μ Λ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (norm_le_iff (by positivity)).2 fun _ _ ↦
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun _ _ ↦
      norm_mul_le_of_le A.norm_apply_le_norm B.norm_apply_le_norm
theorem norm_mulVec_le_mul (A : Matrix ι κ Λ) (x : κ → Λ) : ‖A *ᵥ x‖ ≤ ‖A‖ * ‖x‖ := by
  simpa [← replicateCol_mulVec] using norm_mul_le_mul A (replicateCol Unit x)
namespace Norms.Elementwise
scoped instance isUltrametricDist : IsUltrametricDist (Matrix ι κ Λ) :=
  inferInstanceAs (IsUltrametricDist (ι → κ → Λ))
variable [DecidableEq ι]
noncomputable scoped instance normedRing : NormedRing (Matrix ι ι Λ) where
  __ := Matrix.instRing
  __ := (Matrix.normedAddCommGroup (m := ι) (n := ι) (α := Λ)).toMetricSpace.replaceUniformity
    (U := Matrix.instUniformSpace ..) rfl
  norm := Matrix.normedAddCommGroup.norm
  dist_eq := Matrix.normedAddCommGroup.dist_eq
  norm_mul_le := norm_mul_le_mul
noncomputable scoped instance normedAlgebra {K : Type*} [NormedField K] [NormedAlgebra K Λ] :
    NormedAlgebra K (Matrix ι ι Λ) where
  norm_smul_le := Matrix.normedSpace.norm_smul_le
end Norms.Elementwise
end Matrix
end

-- Lib.Topology.Ultralimit
section
open Filter Topology
theorem Ultrafilter.tendsto_limUnder_of_norm_le {I F : Type*} [SeminormedAddGroup F] [ProperSpace F]
    (𝒰 : Ultrafilter I) {u : I → F} {M : ℝ} (bounded : ∀ᶠ i in 𝒰, ‖u i‖ ≤ M) :
    Tendsto u 𝒰 (𝓝 (limUnder 𝒰 u)) :=
  have ⟨a, _, ha⟩ := (isCompact_closedBall 0 M).ultrafilter_le_nhds' (𝒰.map u)
    (bounded.mono fun _ ↦ mem_closedBall_zero_iff.2)
  tendsto_nhds_limUnder ⟨a, ha⟩
end
