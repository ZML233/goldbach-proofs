import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M001
import Conjectures.Erdos.MerelAllDimensions.M002

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.LinearAlgebra.Subspace.EchelonBasis
section
open Module Set Submodule
theorem Module.Basis.exists_range_coord_subset {K V ι κ : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] (e : Basis ι K V) {ℓ : κ → Dual K V}
    (separates : ∀ x, (∀ i, ℓ i x = 0) → x = 0) {s} (hs : LinearIndepOn K id s)
    (subset : s ⊆ range ℓ) : ∃ b : Basis ι K V, s ⊆ range b.coord ∧ range b.coord ⊆ range ℓ := by
  classical
  have := e.finiteDimensional_of_finite
  have spans : span K (range ℓ) = ⊤ :=
    span_eq_top_of_ne_zero fun x ne ↦ by simpa using mt (separates x) ne
  obtain ⟨f, hf⟩ := e.dualBasis.exists_subset_range_subset hs subset spans.ge
  let b := f.dualBasis.map (evalEquiv K V).symm
  have coord : b.coord = f := by ext; simp [b]
  exact ⟨b, by rwa [coord]⟩
section Echelon
variable {L ι M : Type*} [Field L] [AddCommGroup M] [Module L M] (V : Submodule L (ι → L))
theorem Submodule.finrank_le_card [Fintype ι] : finrank L V ≤ Fintype.card ι := by
  simpa using V.finrank_le
structure Submodule.EchelonBasis where
  row : Fin (finrank L V) → ι → L
  pivot : Fin (finrank L V) → ι
  span_eq : span L (range row) = V
  row_pivot : ∀ s s', row s (pivot s') = if s = s' then 1 else 0
variable {V} in
theorem Submodule.EchelonBasis.ext  {x y : V.EchelonBasis}
    (hp0 : x.row = y.row) (hp1 : x.pivot = y.pivot) : x = y := by
  cases x
  cases y
  cases hp0
  cases hp1
  rfl
namespace Submodule.EchelonBasis
variable {V} (E : V.EchelonBasis)
theorem le_iff {W : Submodule L (ι → L)} : V ≤ W ↔ ∀ s, E.row s ∈ W := by
  simpa only [E.span_eq, range_subset_iff] using! span_le (s := range E.row) (p := W)
theorem mem (s) : E.row s ∈ V := E.le_iff.1 le_rfl s
theorem sum_smul_mem (c : _ → L) : ∑ s, c s • E.row s ∈ V := V.sum_smul_mem _ fun s _ ↦ E.mem s
theorem eq_sum (v) (hv : v ∈ V) : v = ∑ s, v (E.pivot s) • E.row s := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun L).1 (E.span_eq.ge hv)
  simp [E.row_pivot]
theorem eq_zero_of_pivot {v : ι → L} (hv : v ∈ V) (zero : ∀ s, v (E.pivot s) = 0) : v = 0 :=
  (E.eq_sum v hv).trans (by simp [zero])
theorem linearIndependent : LinearIndependent L E.row :=
  Fintype.linearIndependent_iff.2 fun c hc s ↦ by simpa [E.row_pivot] using congrFun hc (E.pivot s)
theorem eq_sum_smul {f : ι → M} (mem : ∀ φ : Dual L M, φ ∘ f ∈ V) (i : ι) :
    f i = ∑ s, E.row s i • f (E.pivot s) :=
  eval_apply_injective L <| LinearMap.ext fun φ ↦ by
    simpa [mul_comm] using congrFun (E.eq_sum _ (mem φ)) i
end Submodule.EchelonBasis
theorem Submodule.nonempty_echelonBasis [FiniteDimensional L V] : Nonempty V.EchelonBasis := by
  let b := finBasis L V
  obtain ⟨π, ne : (Matrix.of (b · : _ → ι → L)).maximalMinor π ≠ 0⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 (b.linearIndependent.map' _ V.ker_subtype)
  obtain ⟨e, pivot, -⟩ := b.exists_echelon_of_maximalMinor_ne_zero V.subtype ne fun _ ↦ rfl
  exact ⟨(e ·), π, (span_range_subtype_eq_top_iff V fun s ↦ (e s).2).1 e.span_eq, pivot⟩
section Small
variable [Finite ι] {F Γ : Type*} [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ]
  [ZeroLEOneClass Γ] [FunLike F L Γ] [MonoidWithZeroHomClass F L Γ] (v : F)
theorem Submodule.exists_echelonBasis_entry_le_weight_div {x : ι → L} (pos : ∀ i, 0 < v (x i)) :
    ∃ E : V.EchelonBasis, ∀ s i, v (E.row s i) ≤ v (x i) / v (x (E.pivot s)) := by
  have ne (i) : x i ≠ 0 := (map_ne_zero v).1 (pos i).ne'
  let φ : V →ₗ[L] ι → L := .mulLeft L x⁻¹ ∘ₗ V.subtype
  have injective : Function.Injective φ := fun _ _ eq ↦ by
    ext i
    simpa [φ, ne] using congrFun eq i
  obtain ⟨b, π, small : ∀ s i, v ((x i)⁻¹ * (b s).1 i) ≤ 1,
      pivot : ∀ s t, (x (π t))⁻¹ * (b s).1 (π t) = _⟩ :=
    (finBasis L V).exists_echelon_le_one v injective
  let e := b.isUnitSMul fun s ↦ (ne (π s)).isUnit.inv
  have entry (s i) : (e s).1 i = (x (π s))⁻¹ * (b s).1 i := by simp [e, b.isUnitSMul_apply]
  have span_eq := (span_range_subtype_eq_top_iff V fun s ↦ (e s).2).1 e.span_eq
  refine ⟨⟨(e ·), π, span_eq, fun s t ↦ ?_⟩, fun s i ↦ ?_⟩
  · by_cases same : s = t <;> simpa [entry, ne, same] using pivot s t
  · simpa [entry, div_eq_inv_mul, inv_mul_le_one₀, pos] using small s i
theorem Module.exists_linearIndependent_coeff_le_one (a : ι → M) :
    ∃ (m : ℕ) (c : Fin m → ι → L) (p : Fin m → ι),
      LinearIndependent L (a ∘ p) ∧ ∀ i, (∀ j, v (c j i) ≤ 1) ∧ a i = ∑ j, c j i • a (p j) := by
  let row : Dual L M →ₗ[L] ι → L := .pi fun i ↦ Dual.eval L M (a i)
  obtain ⟨E, small⟩ :=
    row.range.exists_echelonBasis_entry_le_weight_div v (x := 1) (by simp)
  choose φ row_eq using E.mem
  have dual (j l) : φ j (a (E.pivot l)) = if j = l then 1 else 0 :=
    (congrFun (row_eq j) _).trans (E.row_pivot j l)
  have independent : LinearIndependent L (a ∘ E.pivot) :=
    .of_pairwise_dual_eq_zero_one _ φ (fun _ _ ne ↦ by simp [dual, ne]) (by simp [dual])
  exact ⟨_, E.row, E.pivot, independent,
    fun i ↦ ⟨by simpa using (small · i), E.eq_sum_smul (fun φ ↦ ⟨φ, rfl⟩) i⟩⟩
end Small
theorem ValuationSubring.exists_echelonBasis_integral (O : ValuationSubring L) [Finite ι] :
    ∃ E : V.EchelonBasis, ∀ s i, E.row s i ∈ O := by
  simpa [O.valuation_le_one_iff] using
    V.exists_echelonBasis_entry_le_weight_div O.valuation (x := 1) (by simp)
open Matrix in
theorem ValuationSubring.exists_integral_projection_along (O : ValuationSubring L) [Fintype ι] :
    ∃ Q : Matrix ι ι L, (∀ i j, Q i j ∈ O) ∧ (∀ x, x - Q *ᵥ x ∈ V) ∧ ∀ x ∈ V, Q *ᵥ x = 0 := by
  classical
  obtain ⟨E, integral⟩ := O.exists_echelonBasis_integral V
  let Q := 1 - ∑ s, vecMulVec (E.row s) (Pi.single (E.pivot s) 1)
  have value (x) : Q *ᵥ x = x - ∑ s, x (E.pivot s) • E.row s := by
    simp [Q, sub_mulVec, sum_mulVec, vecMulVec_mulVec]
  have entries : Q ∈ O.toSubring.matrix := sub_mem (Subring.one_mem _) <| sum_mem fun s _ i j ↦
    O.mul_mem _ _ (integral s i) (by simp [Pi.single_apply, ite_mem])
  refine ⟨Q, entries, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [value, sub_sub_cancel]
    exact E.sum_smul_mem _
  · rw [value, ← E.eq_sum x hx, sub_self]
namespace Submodule
variable {V}
theorem EchelonBasis.pivot_injective : Function.Injective (pivot (V := V)) := by
  intro E E' same
  exact EchelonBasis.ext
    (funext fun a ↦ by simpa [same, E'.row_pivot] using (E.eq_sum _ (E'.mem a)).symm) same
noncomputable instance [Fintype ι] : Fintype (EchelonBasis V) :=
  .ofInjective _ EchelonBasis.pivot_injective
def EchelonBasis.equation (E : EchelonBasis V) (l : ι) : Option (Fin (finrank L V)) → L :=
  (·.elim 1 (-E.row · l))
theorem EchelonBasis.equation_dotProduct (E : EchelonBasis V) (l : ι) {x : ι → L} (hx : x ∈ V) :
    E.equation l ⬝ᵥ x ∘ (·.elim l E.pivot) = 0 := by
  simpa [equation, dotProduct, add_neg_eq_zero, mul_comm] using
    congrFun (E.eq_sum x hx) l
variable (V)
theorem exists_add_eq_equation [Finite ι] (v : AbsoluteValue L ℝ) (ξ : ι → L) :
    ∃ E : EchelonBasis V, (∀ l o, v (E.equation l o) ≤ 1) ∧
      ∃ ζ ∈ V, ∀ l, (ξ + ζ) l = E.equation l ⬝ᵥ ξ ∘ (·.elim l E.pivot) := by
  obtain ⟨E, small⟩ : ∃ E : EchelonBasis V, ∀ b l, v (E.row b l) ≤ 1 := by
    simpa using V.exists_echelonBasis_entry_le_weight_div v (x := 1) (by simp)
  let η := ∑ b, ξ (E.pivot b) • E.row b
  refine ⟨E, fun l ↦ ?_, -η, neg_mem (E.sum_smul_mem _), fun l ↦ ?_⟩
  ·
    rintro (_ | b) <;> simp [EchelonBasis.equation, small]
  ·
    simp [η, EchelonBasis.equation, dotProduct, mul_comm]
def echelonPoint : EchelonBasis V × Fin (finrank L V) × ι → L := fun (b, a, i) ↦ b.row a i
end Submodule
end Echelon
end

-- Lib.LinearAlgebra.BaseChange.Basic
section
open Matrix Module
variable {K L ι κ : Type*} [Field K]
section Components
variable [CommRing L] [Algebra K L] [Fintype ι]
theorem Matrix.comp_map_mulVec (A : Matrix κ ι K) (φ : L →ₗ[K] K) (w : ι → L) :
    φ ∘ (A.map (algebraMap K L) *ᵥ w) = A *ᵥ φ ∘ w := by
  simp [funext_iff, mulVec, dotProduct, ← Algebra.smul_def]
theorem Matrix.exists_map_eq_of_mulVec_comp {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {A : Matrix κ ι S} (maps : ∀ a, ∃ c, f ∘ c = A *ᵥ f ∘ a) :
    ∃ B : Matrix κ ι R, B.map f = A := by
  classical
  choose column eq using fun j ↦ maps (Pi.single j 1)
  exact ⟨(of column)ᵀ, ext fun i j ↦ by
    simpa [mulVec, dotProduct, Pi.single_apply, apply_ite f] using congrFun (eq j) i⟩
end Components
def RingHom.compLeftₛₗ {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (κ : Type*) :
    (κ → R) →ₛₗ[f] κ → S :=
  { f.toAddMonoidHom.compLeft κ with map_smul' c x := funext fun i ↦ map_mul f c (x i) }
section
namespace Submodule
end Submodule
open Submodule
theorem Submodule.comp_mem_span_image {R S κ : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {s : Set (κ → R)} {x : κ → R} (hx : x ∈ span R s) : f ∘ x ∈ span S ((f ∘ ·) '' s) :=
  image_span_subset_span (f.compLeftₛₗ κ) s ⟨x, hx, rfl⟩
section CommRing
variable [CommRing L] [Algebra K L] {V W : Submodule K (ι → K)} {w : ι → L} {A B : Matrix κ ι K}
theorem Submodule.piBaseChange_le {W : Submodule L (ι → L)} :
    V.piBaseChange L ≤ W ↔ ∀ v ∈ V, algebraMap K L ∘ v ∈ W :=
  span_le.trans Set.image_subset_iff
theorem Submodule.gc_piBaseChange : GaloisConnection (piBaseChange L : Submodule K (ι → K) → _)
    fun W ↦ (W.restrictScalars K).comap ((Algebra.linearMap K L).compLeft ι) :=
  fun _ _ ↦ piBaseChange_le
theorem Submodule.piBaseChange_mono (le : V ≤ W) : V.piBaseChange L ≤ W.piBaseChange L :=
  gc_piBaseChange.monotone_l le
@[simp] theorem Submodule.piBaseChange_bot : (⊥ : Submodule K (ι → K)).piBaseChange L = ⊥ :=
  gc_piBaseChange.l_bot
theorem Submodule.piBaseChange_sup : (V ⊔ W).piBaseChange L = V.piBaseChange L ⊔ W.piBaseChange L :=
  gc_piBaseChange.l_sup
theorem Submodule.piBaseChange_span (S : Set (ι → K)) :
    (span K S).piBaseChange L = span L ((algebraMap K L ∘ ·) '' S) :=
  le_antisymm (piBaseChange_le.2 fun _ ↦ comp_mem_span_image _)
    (span_mono (Set.image_mono subset_span))
theorem Submodule.piBaseChange_piBaseChange {F : Type*} [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] (V : Submodule K (ι → K)) :
    (V.piBaseChange F).piBaseChange L = V.piBaseChange L := by
  rw [piBaseChange.eq_1 F, piBaseChange_span, Set.image_image]
  simp [piBaseChange, Function.comp_def, ← IsScalarTower.algebraMap_apply]
variable (L V A) in
theorem Submodule.piBaseChange_map [Fintype ι] :
    (V.map A.mulVecLin).piBaseChange L =
      (V.piBaseChange L).map (A.map (algebraMap K L)).mulVecLin := by
  simp only [piBaseChange, map_span, map_coe, Set.image_image, mulVecLin_apply]
  congr 2 with v i
  exact (algebraMap K L).map_mulVec A v i
theorem Submodule.map_mulVec_mem_piBaseChange [Fintype ι] {W : Submodule K (κ → K)}
    (mapsTo : ∀ v ∈ V, A *ᵥ v ∈ W) (hw : w ∈ V.piBaseChange L) :
    A.map (algebraMap K L) *ᵥ w ∈ W.piBaseChange L :=
  piBaseChange_mono (map_le_iff_le_comap.2 mapsTo)
    ((V.piBaseChange_map L A).ge (mem_map_of_mem hw))
theorem Submodule.map_mulVec_eq_of_mem_piBaseChange [Fintype ι] (eq : ∀ v ∈ V, A *ᵥ v = B *ᵥ v)
    (hw : w ∈ V.piBaseChange L) : A.map (algebraMap K L) *ᵥ w = B.map (algebraMap K L) *ᵥ w := by
  simpa [Matrix.map_sub, sub_mulVec, sub_eq_zero] using
    map_mulVec_mem_piBaseChange (A := A - B) (W := ⊥) (by simpa [sub_mulVec, sub_eq_zero]) hw
theorem Submodule.comp_mem_of_mem_piBaseChange (hw : w ∈ V.piBaseChange L) (φ : L →ₗ[K] K) : φ ∘ w ∈ V := by
  obtain ⟨s, hs, c, rfl⟩ := (mem_span_image_iff_exists_fun L).1 hw
  convert V.sum_mem (t := .univ) fun (v : s) _ ↦ V.smul_mem (φ (c v)) (hs v.2)
  ext i
  simp [mul_comm (c _), mul_comm (φ _), ← Algebra.smul_def]
theorem Submodule.algebraMap_comp_mem_piBaseChange_iff [Nontrivial L] {v : ι → K} :
    algebraMap K L ∘ v ∈ V.piBaseChange L ↔ v ∈ V := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ subset_span ⟨v, hv, rfl⟩⟩
  obtain ⟨φ, one⟩ := Projective.exists_dual_eq_one K (one_ne_zero' L)
  simpa [Function.comp_def, Algebra.algebraMap_eq_smul_one, one] using
    comp_mem_of_mem_piBaseChange hv φ
theorem Submodule.piBaseChange_le_piBaseChange_iff [Nontrivial L] :
    V.piBaseChange L ≤ W.piBaseChange L ↔ V ≤ W := by
  simp only [piBaseChange_le, algebraMap_comp_mem_piBaseChange_iff]
  rfl
section Finite
variable [Finite ι]
theorem Submodule.mem_piBaseChange_iff_forall_comp_mem :
    w ∈ V.piBaseChange L ↔ ∀ φ : L →ₗ[K] K, φ ∘ w ∈ V := by
  refine ⟨comp_mem_of_mem_piBaseChange, fun components ↦ ?_⟩
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  have expansion : w = ∑ s, w (E.pivot s) • algebraMap K L ∘ E.row s :=
    funext fun i ↦ by simpa [Algebra.smul_def, mul_comm] using E.eq_sum_smul components i
  rw [expansion]
  exact sum_smul_mem _ _ fun s _ ↦ subset_span ⟨_, E.mem s, rfl⟩
@[simp] theorem Submodule.piBaseChange_top : (⊤ : Submodule K (ι → K)).piBaseChange L = ⊤ := by
  ext w
  simp [mem_piBaseChange_iff_forall_comp_mem]
theorem Submodule.piBaseChange_inf :
    (V ⊓ W).piBaseChange L = V.piBaseChange L ⊓ W.piBaseChange L := by
  ext w
  simp only [mem_inf, mem_piBaseChange_iff_forall_comp_mem, forall_and]
theorem Submodule.existsUnique_sub_mem_piBaseChange (disjoint : Disjoint V W)
    (hw : w ∈ (V ⊔ W).piBaseChange L) : ∃! z, z - w ∈ V.piBaseChange L ∧ z ∈ W.piBaseChange L := by
  obtain ⟨v, hv, z, hz, rfl⟩ := mem_sup.1 (piBaseChange_sup.le hw)
  refine ⟨z, ⟨by simpa using hv, hz⟩, fun z' ⟨in_V, in_W⟩ ↦ ?_⟩
  have mem : z' - z ∈ (V ⊓ W).piBaseChange L := piBaseChange_inf.ge
    ⟨by simpa [sub_add_eq_sub_sub_swap] using add_mem in_V hv, sub_mem in_W hz⟩
  simpa [disjoint.eq_bot, sub_eq_zero] using mem
theorem Submodule.piBaseChange_iInf {α : Sort*} (V : α → Submodule K (ι → K)) :
    (⨅ a, V a).piBaseChange L = ⨅ a, (V a).piBaseChange L := by
  ext w
  simp only [mem_iInf, mem_piBaseChange_iff_forall_comp_mem]
  exact forall_comm
theorem Submodule.mem_piBaseChange_sInf {S : Set (Submodule K (ι → K))} :
    w ∈ (sInf S).piBaseChange L ↔ ∀ V ∈ S, w ∈ V.piBaseChange L := by
  simp only [sInf_eq_iInf, piBaseChange_iInf, mem_iInf]
end Finite
variable [Fintype ι]
theorem Submodule.mem_piBaseChange_comap_iff [Finite κ] {W : Submodule K (κ → K)} :
    w ∈ (W.comap A.mulVecLin).piBaseChange L ↔ A.map (algebraMap K L) *ᵥ w ∈ W.piBaseChange L := by
  simp [mem_piBaseChange_iff_forall_comp_mem, A.comp_map_mulVec]
variable (L A) in
theorem Submodule.piBaseChange_ker :
    A.mulVecLin.ker.piBaseChange L = (A.map (algebraMap K L)).mulVecLin.ker := by
  ext w
  simp only [mem_piBaseChange_iff_forall_comp_mem, LinearMap.mem_ker, mulVecLin_apply,
    ← comp_map_mulVec, funext_iff]
  exact forall_comm.trans (forall_congr' fun _ ↦ forall_dual_apply_eq_zero_iff K _)
variable (L A) in
theorem Submodule.piBaseChange_range :
    A.mulVecLin.range.piBaseChange L = (A.map (algebraMap K L)).mulVecLin.range := by
  rw [← map_top, piBaseChange_map, piBaseChange_top, map_top]
theorem Matrix.perp_piBaseChange [DecidableEq ι] (G : Matrix ι ι K) :
    (G.map (algebraMap K L)).perp (V.piBaseChange L) = (G.perp V).piBaseChange L := by
  obtain ⟨B, rfl⟩ := exists_range_mulVecLin_eq V
  have kernel : G.perp B.mulVecLin.range = (Bᵀ * G).mulVecLin.ker := Submodule.ext fun _ ↦ mem_perp_range
  ext a
  rw [kernel, piBaseChange_ker, piBaseChange_range, mem_perp_range, Matrix.map_mul]
  rfl
theorem Submodule.mem_piBaseChange_iff_forall_sum_smul_eq_zero : w ∈ V.piBaseChange L ↔
    ∀ lam : ι → K, (∀ v ∈ V, ∑ i, lam i * v i = 0) → ∑ i, lam i • w i = 0 := by
  classical
  conv_lhs => rw [← perp_perp isUnit_one isSymm_one V, ← perp_piBaseChange, piBaseChange]
  simp [mem_perp_span, mem_perp (U := V), dotProduct, Algebra.smul_def, mul_comm]
end CommRing
section Field
variable [Field L] [Algebra K L]
theorem Submodule.finrank_piBaseChange [Finite ι] (V : Submodule K (ι → K)) :
    finrank L (V.piBaseChange L) = finrank K V := by
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  conv_lhs => rw [← E.span_eq, piBaseChange_span, ← Set.range_comp', finrank_span_eq_card
    (linearIndependent_algebraMap_comp_iff.2 E.linearIndependent), Fintype.card_fin]
theorem Submodule.le_of_stable_of_forall_algebraMap_comp_mem {α : Type*} [Finite ι] (D : α → L →+ L)
    (constants : ∀ c, (∀ a, D a c = D a 1 * c) → c ∈ Set.range (algebraMap K L))
    {V W : Submodule L (ι → L)} (stable : ∀ a, ∀ v ∈ V, D a ∘ v ∈ V)
    (rational : ∀ c, algebraMap K L ∘ c ∈ V → algebraMap K L ∘ c ∈ W) : V ≤ W := by
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  choose c hc using fun s i ↦ constants (E.row s i) fun a ↦ by
    have eigen : D a ∘ E.row s = D a 1 • E.row s := by
      simpa [E.row_pivot, apply_ite (D a)] using E.eq_sum _ (stable a _ (E.mem s))
    exact congrFun eigen i
  exact E.le_iff.2 fun s ↦ by simpa [Function.comp_def, hc, E.mem] using rational (c s)
end Field
variable {U : Submodule ℚ (ι → ℚ)}
theorem Submodule.ringHom_comp_mem_piBaseChange_iff [CharZero K] {E : Type*} [Field E] [CharZero E]
    (φ : K →+* E) {x : ι → K} : φ ∘ x ∈ U.piBaseChange E ↔ x ∈ U.piBaseChange K := by
  let := φ.toAlgebra
  rw [← piBaseChange_piBaseChange (F := K)]
  exact algebraMap_comp_mem_piBaseChange_iff
theorem Submodule.ringEquiv_comp_mem_complexSpan {a : ι → ℂ} (ha : a ∈ U.complexSpan) (φ : ℂ ≃+* ℂ) :
    φ ∘ a ∈ U.complexSpan :=
  (ringHom_comp_mem_piBaseChange_iff φ.toRingHom).2 ha
end
end

-- Lib.LinearAlgebra.BaseChange.RealSpan
section
open Matrix
namespace Submodule
variable {ι κ : Type*} {U : Submodule ℚ (ι → ℚ)}
theorem mem_piBaseChange_iff_re_im_mem_realSpan {z : ι → ℂ} :
    z ∈ U.complexSpan ↔ Complex.re ∘ z ∈ U.realSpan ∧ Complex.im ∘ z ∈ U.realSpan := by
  rw [complexSpan, ← piBaseChange_piBaseChange (F := ℝ)]
  refine ⟨fun hz ↦ ⟨comp_mem_of_mem_piBaseChange hz Complex.reLm,
    comp_mem_of_mem_piBaseChange hz Complex.imLm⟩, fun ⟨re_mem, im_mem⟩ ↦ ?_⟩
  convert add_mem (algebraMap_comp_mem_piBaseChange_iff.2 re_mem)
    (smul_mem _ Complex.I (algebraMap_comp_mem_piBaseChange_iff.2 im_mem))
  ext i
  simp [mul_comm Complex.I]
theorem re_comp_mem_realSpan {w : ι → ℂ} (hw : w ∈ U.complexSpan) :
    Complex.re ∘ w ∈ U.realSpan :=
  (mem_piBaseChange_iff_re_im_mem_realSpan.1 hw).1
theorem ofReal_mem_piBaseChange_iff {a : ι → ℝ} :
    Complex.ofReal ∘ a ∈ U.complexSpan ↔ a ∈ U.realSpan :=
  ringHom_comp_mem_piBaseChange_iff Complex.ofRealHom
variable (U) in
theorem realSpan_subset_closure :
    (U.realSpan : Set (ι → ℝ)) ⊆ closure ((fun a => (↑) ∘ a) '' (U : Set (ι → ℚ))) := by
  intro x hx
  obtain ⟨s, hs, c, rfl⟩ := (mem_span_image_iff_exists_fun ℝ).1 hx
  refine map_mem_closure (f := fun c : s → ℝ => ∑ v, c v • algebraMap ℚ ℝ ∘ v.1) (by fun_prop)
    (DenseRange.piMap (fun _ => Rat.denseRange_cast) c) ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨∑ v, q v • v.1, U.sum_smul_mem _ fun v _ => hs v.2, funext fun i => by simp⟩
variable [Fintype ι]
theorem map_ofReal_mulVec_mem_piBaseChange {A : Matrix ι ι ℝ}
    (stable : ∀ x ∈ U.realSpan, A *ᵥ x ∈ U.realSpan) {z : ι → ℂ} (hz : z ∈ U.complexSpan) :
    A.map Complex.ofReal *ᵥ z ∈ U.complexSpan := by
  rw [complexSpan, ← piBaseChange_piBaseChange (F := ℝ)] at hz ⊢
  exact map_mulVec_mem_piBaseChange stable hz
theorem realSpan_map (A : Matrix κ ι ℚ) :
    (U.map A.mulVecLin).realSpan = U.realSpan.map (A.map ((↑) : ℚ → ℝ)).mulVecLin :=
  piBaseChange_map ℝ U A
theorem realSpan_comap [Fintype κ] (A : Matrix κ ι ℚ) (W : Submodule ℚ (κ → ℚ)) :
    (W.comap A.mulVecLin).realSpan = W.realSpan.comap (A.map ((↑) : ℚ → ℝ)).mulVecLin :=
  ext fun _ ↦ mem_piBaseChange_comap_iff
end Submodule
theorem nsmul_surjective {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) [NeZero n] :
    Function.Surjective (n • · : V → V) := by
  simpa only [Nat.cast_smul_eq_nsmul] using MulAction.surjective₀ (α := V) (NeZero.ne (n : ℝ))
namespace Matrix
variable {ι κ : Type*}
theorem map_intCast_map_ratCast {K : Type*} [DivisionRing K] (A : Matrix κ ι ℤ) :
    (A.map ((↑) : ℤ → ℚ)).map ((↑) : ℚ → K) = A.map (↑) := by
  ext
  simp
theorem map_ratCast_map {K L F : Type*} [Field K] [Field L] [FunLike F K L]
    [RingHomClass F K L] (f : F) (A : Matrix κ ι ℚ) : (A.map ((↑) : ℚ → K)).map f = A.map (↑) := by
  ext
  simp
variable [Fintype ι]
theorem ratCast_comp_mulVec {K : Type*} [Field K] [CharZero K] (A : Matrix κ ι ℚ) (a : ι → ℚ) :
    ((↑) ∘ (A *ᵥ a) : κ → K) = A.map (↑) *ᵥ ((↑) ∘ a) :=
  funext ((Rat.castHom K).map_mulVec A a)
theorem map_ofReal_mul {μ : Type*} (A : Matrix κ ι ℝ) (B : Matrix ι μ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem re_comp_map_ofReal_mulVec (A : Matrix κ ι ℝ) (z : ι → ℂ) :
    Complex.re ∘ (A.map Complex.ofReal).mulVec z = A.mulVec (Complex.re ∘ z) :=
  A.comp_map_mulVec Complex.reLm z
theorem im_comp_map_ofReal_mulVec (A : Matrix κ ι ℝ) (z : ι → ℂ) :
    Complex.im ∘ (A.map Complex.ofReal).mulVec z = A.mulVec (Complex.im ∘ z) :=
  A.comp_map_mulVec Complex.imLm z
theorem ofReal_comp_mulVec (A : Matrix κ ι ℝ) (v : ι → ℝ) :
    Complex.ofReal ∘ A.mulVec v = (A.map Complex.ofReal).mulVec (Complex.ofReal ∘ v) :=
  funext (Complex.ofRealHom.map_mulVec A v)
theorem ofReal_comp_intCast_mulVec (A : Matrix κ ι ℤ) (v : ι → ℝ) :
    Complex.ofReal ∘ (A.map (↑) *ᵥ v) = A.map (↑) *ᵥ Complex.ofReal ∘ v :=
  ofReal_comp_mulVec ..
theorem ofReal_comp_ratCast_mulVec (A : Matrix κ ι ℚ) (v : ι → ℝ) :
    Complex.ofReal ∘ (A.map (↑) *ᵥ v) = A.map (↑) *ᵥ Complex.ofReal ∘ v :=
  ofReal_comp_mulVec ..
end Matrix
open Complex Module in
theorem Submodule.two_mul_finrank_eq_of_mem_iff_re {ι : Type*} {E : Submodule ℂ (ι → ℂ)}
    {V : Submodule ℝ (ι → ℝ)} {J : (ι → ℝ) → ι → ℝ}
    (graph : ∀ z, z ∈ E ↔ re ∘ z ∈ V ∧ im ∘ z = J (re ∘ z)) : 2 * finrank ℂ E = finrank ℝ V := by
  let realPart : E ≃ₗ[ℝ] V :=
    { toFun z := ⟨re ∘ z, ((graph z).1 z.2).1⟩
      invFun x := ⟨fun i ↦ ⟨x.1 i, J x i⟩, (graph _).2 ⟨x.2, rfl⟩⟩
      left_inv z := by simp [← ((graph z).1 z.2).2]
      map_add' _ _ := rfl
      map_smul' c z := by ext; simp }
  rw [← realPart.finrank_eq, ← finrank_real_complex, finrank_mul_finrank]
end

-- Lib.LinearAlgebra.BaseChange.MatrixSpan
section
noncomputable section
namespace Matrix
variable {ι : Type}
def vecEquiv (ι R : Type) [CommSemiring R] : Matrix ι ι R ≃ₗ[R] (ι × ι → R) :=
  .ofBijective ⟨⟨vec, vec_add⟩, vec_smul⟩ vec_bijective
@[simp]
theorem vecEquiv_apply {ι R : Type} [CommSemiring R] (a : Matrix ι ι R) : vecEquiv ι R a = vec a :=
  rfl
def spanOver (k : Type) [CommSemiring k] (R : Type) [CommSemiring R] [Algebra k R]
    (S : Set (Matrix ι ι k)) : Submodule R (Matrix ι ι R) :=
  Submodule.span R ((·.map (algebraMap k R)) '' S)
section Extension
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
theorem mem_spanOver_iff_vec_mem {U : Submodule K (Matrix ι ι K)} {x : Matrix ι ι R} :
    x ∈ spanOver K R U ↔ x.vec ∈ (U.map (vecEquiv ι K).toLinearMap).piBaseChange R := by
  rw [spanOver, ← Submodule.apply_mem_span_image_iff_mem_span (vecEquiv ι R).injective]
  simp only [Submodule.piBaseChange, Submodule.map_coe, Set.image_image]
  rfl
theorem map_algebraMap_mem_spanOver_iff [Nontrivial R] {U : Submodule K (Matrix ι ι K)}
    {a : Matrix ι ι K} : a.map (algebraMap K R) ∈ spanOver K R U ↔ a ∈ U :=
  mem_spanOver_iff_vec_mem.trans <| Submodule.algebraMap_comp_mem_piBaseChange_iff.trans
    (vecEquiv ι K).injective.mem_set_image
variable [Fintype ι]
theorem mem_spanOver_iff {U : Submodule K (Matrix ι ι K)} {x : Matrix ι ι R} :
    x ∈ spanOver K R U ↔ ∀ φ : R →ₗ[K] K, x.map φ ∈ U := by
  rw [mem_spanOver_iff_vec_mem, Submodule.mem_piBaseChange_iff_forall_comp_mem]
  exact forall_congr' fun φ ↦ (vecEquiv ι K).injective.mem_set_image (a := x.map φ)
theorem mem_spanOver_iff_forall_map_mem {S α : Type} [CommRing S] [Algebra K S]
    {U : Submodule K (Matrix ι ι K)} (x : Matrix ι ι R) (f : α → R →ₐ[K] S)
    (separates : ∀ r, (∀ a, f a r = 0) → r = 0) :
    x ∈ spanOver K R U ↔ ∀ a, x.map (f a) ∈ spanOver K S U := by
  have value (a) (l : ι × ι → K) : ∑ k, l k • (x.map (f a)).vec k = f a (∑ k, l k • x.vec k) := by
    simp [vec]
  simp only [mem_spanOver_iff_vec_mem, Submodule.mem_piBaseChange_iff_forall_sum_smul_eq_zero,
    value]
  exact ⟨fun zero a l hl ↦ by rw [zero l hl, map_zero], fun zero l hl ↦ separates _ (zero · l hl)⟩
variable [DecidableEq ι]
theorem spanOver_adjoin (S : Set (Matrix ι ι K)) :
    spanOver K R (Algebra.adjoin K S) =
      (Algebra.adjoin R ((·.map (algebraMap K R)) '' S)).toSubmodule := by
  let μ : Matrix ι ι K →ₐ[K] Matrix ι ι R := (Algebra.ofId K R).mapMatrix
  let A := (Algebra.adjoin K S).map μ
  calc Submodule.span R A = (Algebra.adjoin R A).toSubmodule :=
        (Algebra.adjoin_coe_eq_span R A).symm
    _ = (Algebra.adjoin R (μ '' S)).toSubmodule := by
        simp only [A, μ.map_adjoin, Algebra.adjoin_adjoin_of_tower]
variable (R) in
theorem mem_adjoin_of_map_mem [Nontrivial R] {S : Set (Matrix ι ι K)} {a : Matrix ι ι K}
    (ha : a.map (algebraMap K R) ∈ Algebra.adjoin R ((·.map (algebraMap K R)) '' S)) :
    a ∈ Algebra.adjoin K S :=
  (map_algebraMap_mem_spanOver_iff (U := (Algebra.adjoin K S).toSubmodule)).1
    ((spanOver_adjoin S).ge ha)
end Extension
theorem map_num_eq_den_smul_map {κ κ' A : Type} [Fintype κ] [Fintype κ'] [Ring A] (π : ℚ →+* A)
    (f : Matrix κ κ' ℚ) : f.num.map ((↑) : ℤ → A) = f.den • f.map π := by
  ext p q
  have entry : (f.num p q : ℚ) = f.den * f p q := by
    rw [← f.num_div_den p q, mul_div_cancel₀ _ (mod_cast f.den_ne_zero)]
  simpa using congrArg π entry
end Matrix
end
end

-- Lib.LinearAlgebra.Denominator.Basic
section
namespace Rat
variable {x : ℚ} {N : ℕ}
theorem den_dvd_iff_exists_intCast_eq : x.den ∣ N ↔ ∃ z : ℤ, z = N * x := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c * x.num, by simp [mul_comm _ (c : ℚ), mul_assoc]⟩
  · rintro ⟨z, hz⟩
    have eq : N * x.num = x.den * z := by
      qify
      grind [x.mul_den_eq_num]
    exact_mod_cast x.isCoprime_num_den.symm.dvd_of_dvd_mul_right ⟨z, eq⟩
end Rat
variable {ι κ μ : Type*}
theorem Submodule.exists_intCast_eq_nsmul [Finite ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : ι → ℤ, (↑) ∘ a = m • x := by
  obtain ⟨⟨d, hd⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) x
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hd)
  choose a ha using integral
  exact ⟨m, Int.natCast_pos.mp hd, a, funext fun i ↦ by simpa using ha i⟩
theorem IsClosed.mem_of_forall_div_mem [Finite κ] {S : Set (κ → ℝ)} (closed : IsClosed S)
    (mem : ∀ (d : ℕ) [NeZero d] (a : κ → ℤ), (a · / (d : ℝ)) ∈ S) (x) : x ∈ S := by
  refine closure_minimal ?_ closed (DenseRange.piMap (fun _ => Rat.denseRange_cast) x)
  rintro _ ⟨q, rfl⟩
  obtain ⟨d, pos, a, eq⟩ := Submodule.exists_intCast_eq_nsmul q
  have point (s) : (a s / d : ℝ) = q s := by
    simpa [div_eq_iff, pos.ne', mul_comm] using congr((($eq s : ℚ) : ℝ))
  simpa only [point] using! @mem d ⟨pos.ne'⟩ a
open Matrix in
theorem Submodule.exists_int_dotProduct_ne_zero [Fintype ι] {W : Submodule ℚ (ι → ℚ)} {x : ι → ℚ}
    (hx : x ∉ W) : ∃ c : ι → ℤ, (↑) ∘ c ⬝ᵥ x ≠ 0 ∧ ∀ z ∈ W, (↑) ∘ c ⬝ᵥ z = 0 := by
  classical
  obtain ⟨f, ne_zero, le⟩ := exists_le_ker_of_notMem hx
  obtain ⟨a, rfl⟩ := (dotProductEquiv ℚ ι).surjective f
  obtain ⟨m, pos, c, hc⟩ := exists_intCast_eq_nsmul a
  have multiple (z : ι → ℚ) : (↑) ∘ c ⬝ᵥ z = 0 ↔ a ⬝ᵥ z = 0 := by
    rw [hc, smul_dotProduct, smul_eq_zero_iff_right pos.ne']
  exact ⟨c, (multiple x).not.2 ne_zero, fun z hz ↦ (multiple z).2 (le hz)⟩
namespace Matrix
variable {α : Matrix ι κ ℚ} {β : Matrix κ μ ℚ} {N : ℕ}
theorem map_intCast_eq_smul_map {A : Matrix ι κ ℤ} (eq : A.map (↑) = (N : ℚ) • α) {K : Type*}
    [DivisionRing K] [CharZero K] : A.map ((↑) : ℤ → K) = (N : K) • α.map (↑) :=
  ext fun i j => by simpa using congr(($eq i j : K))
theorem map_one_add_nsmul {R : Type*} [DecidableEq ι] [Ring R] (N : ℕ) (A : Matrix ι ι ℤ) :
    (1 + N • A).map ((↑) : ℤ → R) = 1 + (N : R) • A.map (↑) := by
  ext i j
  simp [Matrix.one_apply]
abbrev GeneralLinearGroup.toRat {ι : Type} [Fintype ι] [DecidableEq ι] : GL ι ℤ →* GL ι ℚ :=
  map (Int.castRingHom ℚ)
variable [Fintype ι] [Fintype κ] [Fintype μ]
theorem den_pos (α : Matrix ι κ ℚ) : 0 < α.den := α.den_ne_zero.bot_lt
theorem den_dvd_iff_exists_map_intCast_eq_smul : α.den ∣ N ↔ ∃ A :
    Matrix ι κ ℤ, A.map (↑) = (N : ℚ) • α := by
  simp only [den_dvd_iff, Rat.den_dvd_iff_exists_intCast_eq, Classical.skolem]
  exact exists_congr fun _ ↦ ext_iff
theorem exists_mul_mul_eq_add_smul [DecidableEq κ] {L : ℕ} (hα : α.den ∣ N) (hβ : β.den ∣ N)
    {u : Matrix κ κ ℤ} (congr : u.map ((↑) : ℤ → ZMod (L * N ^ 2)) = 1) :
    ∃ B : Matrix ι μ ℤ, ∀ (K : Type) [Field K] [CharZero K],
      α.map ((↑) : ℚ → K) * u.map ((↑) : ℤ → K) * β.map ((↑) : ℚ → K) =
        (α * β).map (↑) + (L : K) • B.map (↑) := by
  obtain ⟨α', hα'⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hα
  obtain ⟨β', hβ'⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hβ
  obtain ⟨A, rfl⟩ := map_zmod_eq_one_iff.1 congr
  refine ⟨α' * A * β', fun K _ _ ↦ ?_⟩
  simp only [map_one_add_nsmul, map_mul_intCast, map_mul_ratCast, map_intCast_eq_smul_map hα',
    map_intCast_eq_smul_map hβ', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul]
  module
end Matrix
end

-- Lib.LinearAlgebra.Subspace.Avoidance
alias Up0552_funext := funext
section
open Set
section Grid
open MvPolynomial
variable {R ι κ : Type*} [CommRing R] [IsDomain R] {N : ℕ}
theorem MvPolynomial.exists_eval_add_natCast_ne_zero [Finite κ] {P : MvPolynomial κ R} (ne : P ≠ 0)
    (deg : P.totalDegree ≤ N) (inj : InjOn (Nat.cast : ℕ → R) (Iic N)) (x : κ → R) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ N) ∧ eval (fun j ↦ x j + n j) P ≠ 0 := by
  classical
  contrapose! ne with vanish
  refine eq_zero_of_eval_zero_at_prod_finset P (fun j ↦ (Finset.Iic N).image fun n : ℕ ↦ x j + n)
    (fun j ↦ ?_) fun y hy ↦ ?_
  · rw [Finset.card_image_of_injOn (by simpa [InjOn] using inj), Nat.card_Iic]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P j).trans deg)
  · choose n n_le eq using fun j ↦ Finset.mem_image.1 (hy j)
    exact Up0552_funext eq ▸ vanish n fun j ↦ Finset.mem_Iic.1 (n_le j)
theorem Finset.exists_nat_sum_mul_ne_zero [CharZero R] [Fintype κ] (I : Finset ι) (w : ι → κ → R)
    (ne : ∀ i ∈ I, ∃ j, w i j ≠ 0) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ I.card) ∧ ∀ i ∈ I, ∑ j, n j * w i j ≠ 0 := by
  classical
  let form (i : ι) : MvPolynomial κ R := ∑ j, X j * C (w i j)
  have form_ne (i) (hi : i ∈ I) : form i ≠ 0 := fun zero ↦ by
    obtain ⟨j, hj⟩ := ne i hi
    exact hj (by simpa [form, Pi.single_apply] using congr(eval (Pi.single j 1) $zero))
  have linear (i) (_ : i ∈ I) : (form i).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans (by simp)
  have degree_le : (∏ i ∈ I, form i).totalDegree ≤ I.card := by
    grw [totalDegree_finsetProd, Finset.sum_le_card_nsmul _ _ _ linear, smul_eq_mul, mul_one]
  simpa [form, Finset.prod_eq_zero_iff] using exists_eval_add_natCast_ne_zero
    (Finset.prod_ne_zero_iff.2 form_ne) degree_le Nat.cast_injective.injOn 0
theorem Module.Dual.exists_forall_apply_ne_zero {M : Type*} [AddCommGroup M] [Module R M]
    [CharZero R] [Finite ι] (f : ι → Module.Dual R M) (ne : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  have := Fintype.ofFinite ι
  choose x hx using ne
  obtain ⟨n, -, hn⟩ :=
    Finset.univ.exists_nat_sum_mul_ne_zero (fun i j ↦ f i (x j)) fun i _ ↦ ⟨i, hx i⟩
  exact ⟨∑ j, n j • x j, by simpa using hn⟩
end Grid
section Infinite
variable {R M N : Type*} [Field R] [Infinite R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]
theorem Set.Finite.exists_injOn_apply {α : Type*} {S : Set α} (hS : S.Finite) {g : α → M →ₗ[R] N}
    (distinct : S.InjOn g) : ∃ x : M, S.InjOn (g · x) := by
  have := hS.offDiag.to_subtype
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p : S.offDiag ↦ (g p.val.fst).eqLocus (g p.val.snd))
    fun ⟨_, ha, hb, ne⟩ top ↦ ne (distinct ha hb (LinearMap.eqLocus_eq_top.1 top))
  exact ⟨x, fun a ha b hb eq ↦ by_contra fun ne ↦ hx ⟨(a, b), ha, hb, ne⟩ eq⟩
variable (R) in
theorem Set.Finite.exists_injOn_sum_smul {ι : Type*} [Fintype ι] {S : Set (ι → N)} (hS : S.Finite) :
    ∃ u : ι → R, S.InjOn fun x ↦ ∑ i, u i • x i := by
  classical
  exact hS.exists_injOn_apply (g := Fintype.linearCombination R) fun x _ y _ eq ↦
    funext fun i ↦ by simpa using congr($eq (Pi.single i 1))
end Infinite
theorem Set.Finite.exists_dual_injOn_intCast {V : Type*} [AddCommGroup V] [Module ℚ V] {S : Set V}
    (hS : S.Finite) : ∃ k : Module.Dual ℚ V, InjOn k S ∧ ∀ x ∈ S, ∃ m : ℤ, m = k x := by
  have := hS.to_subtype
  obtain ⟨f, injOn : InjOn f S⟩ := hS.exists_injOn_apply (Module.eval_apply_injective ℚ).injOn
  obtain ⟨d, pos, m, eq⟩ := Submodule.exists_intCast_eq_nsmul fun x : S ↦ f x
  exact ⟨d • f, (nsmul_right_injective pos.ne').comp_injOn injOn,
    fun x hx ↦ ⟨_, congrFun eq ⟨x, hx⟩⟩⟩
end

-- Lib.LinearAlgebra.Rank.Factorization
section
namespace Matrix
variable {R K m n r : Type*} [CommRing R] [Field K] [Fintype n] [Fintype r] {d : ℕ}
omit [Fintype n] in
theorem exists_eq_mul_iff_forall_col_mem {M : Matrix m r R} {N : Matrix m n R} :
    (∃ A : Matrix r n R, N = M * A) ↔ ∀ j, N.col j ∈ M.mulVecLin.range := by
  constructor
  · rintro ⟨A, rfl⟩ j
    exact ⟨A.col j, rfl⟩
  · intro mem
    choose v hv using mem
    exact ⟨(of v)ᵀ, ext fun i j ↦ (congrFun (hv j) i).symm⟩
theorem exists_mul_eq_of_range_mulVecLin_le {M : Matrix m r R} {N : Matrix m n R}
    (le : N.mulVecLin.range ≤ M.mulVecLin.range) :
    ∃ A : Matrix r n R, M * A = N := by
  classical
  simpa only [eq_comm] using exists_eq_mul_iff_forall_col_mem.2 fun j ↦
    le ⟨Pi.single j 1, N.mulVec_single_one j⟩
variable [Fintype m] [IsDomain R] [IsPrincipalIdealRing R]
theorem det_ne_zero_of_dvd_intCast [DecidableEq m] {C : Matrix m m ℤ} {a : ℤ} (ne : a ≠ 0)
    (dvd : C ∣ a) : C.det ≠ 0 :=
  ne_zero_of_dvd_ne_zero (by simp [← diagonal_intCast, ne]) (map_dvd detMonoidHom dvd)
theorem exists_mul_eq_of_rank_le {M : Matrix m n R} (hM : M.rank ≤ d) :
    ∃ (C : Matrix m (Fin d) R) (D : Matrix (Fin d) n R), C * D = M :=
  (exists_range_mulVecLin_eq_of_finrank_le (by simpa)).imp fun _ eq ↦
    exists_mul_eq_of_range_mulVecLin_le eq.ge
theorem pow_dvd_det_of_add_rank_le [DecidableEq n] {p k : ℕ} [Fact p.Prime] [CharP K p]
    {M : Matrix n n ℤ} (le : (M.map ((↑) : ℤ → K)).rank + k ≤ Fintype.card n) :
    (p : ℤ) ^ k ∣ M.det := by
  let r := (M.map ((↑) : ℤ → ZMod p)).rank
  have rank_le : r ≤ (M.map ((↑) : ℤ → K)).rank := by
    have minor := le_rank_iff_exists_submatrix_det_ne_zero.1 (le_refl r)
    rw [le_rank_iff_exists_submatrix_det_ne_zero]
    simpa only [submatrix_map, ← Int.cast_det, Ne, CharP.intCast_eq_zero_iff _ p] using minor
  obtain ⟨C, D, factor : C * D = M.map (↑)⟩ := exists_mul_eq_of_rank_le (le_refl r)
  let lift : ZMod p → ℤ := ZMod.cast
  have congruent (i j) : (M - C.map lift * D.map lift) i j ∈ Ideal.span {(p : ℤ)} := by
    rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [lift, Matrix.mul_apply, sub_eq_zero] using congr($factor i j).symm
  calc (p : ℤ) ^ k ∣ p ^ (Fintype.card n - r) := pow_dvd_pow _ (by omega)
    _ ∣ M.det := by
        simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
          det_mem_pow_of_sub_mul_mem congruent
variable [DecidableEq r]
theorem exists_eq_mul_iff_of_leftInverse {C : Matrix (Fin d) m K} {F B : Matrix m (Fin d) K}
    (inverse : C * F = 1) :
    (∃ u : Matrix (Fin d) (Fin d) K, u.det ≠ 0 ∧ B = F * u) ↔ F * (C * B) = B ∧ B.rank = d := by
  have full : B.rank = d ↔ ∃ A : Matrix (Fin d) m K, A * B = 1 := by
    simpa using vecMul_surjective_iff_rank_eq_card.symm.trans
      (vecMul_surjective_iff_exists_left_inverse (A := B))
  rw [full]
  refine ⟨?_, fun ⟨fixed, A, left⟩ ↦ ⟨C * B, ?_, fixed.symm⟩⟩
  ·
    rintro ⟨u, hu, rfl⟩
    have cancel : C * (F * u) = u := by simp [← C.mul_assoc, inverse]
    exact ⟨by rw [cancel], u⁻¹ * C, by simp [Matrix.mul_assoc, cancel, hu]⟩
  ·
    exact det_ne_zero_of_left_inverse (B := A * F) (by rw [Matrix.mul_assoc, fixed, left])
theorem mul_eq_smul_one_of_card_le_rank {C : Matrix m r K} {D : Matrix r m K} {a : K}
    (idem : C * D * (C * D) = a • (C * D)) (le : Fintype.card r ≤ (C * D).rank) :
      D * C = a • 1 := by
  obtain ⟨A, left : A * C = 1⟩ := vecMul_surjective_iff_exists_left_inverse.1 <|
    vecMul_surjective_iff_rank_eq_card.2 <|
      C.rank_le_card_width.antisymm (le.trans (rank_mul_le_left C D))
  obtain ⟨B, right : D * B = 1⟩ := mulVec_surjective_iff_exists_right_inverse.1 <|
    mulVec_surjective_iff_rank_eq_card.2 <|
      D.rank_le_card_height.antisymm (le.trans (rank_mul_le_right C D))
  simpa [Matrix.mul_assoc, right, ← A.mul_assoc, left] using congr(A * $idem * B)
end Matrix
end

-- Lib.LinearAlgebra.Determinant.Cramer
section
open Module Function
theorem Submodule.exists_apply_ne_zero_of_mem_span {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {s : Set M} {x : M} (hx : x ∈ span R s)
    (f : M →ₗ[R] N) (ne_zero : f x ≠ 0) : ∃ y ∈ s, f y ≠ 0 := by
  contrapose! ne_zero
  exact (span_le (p := f.ker)).2 ne_zero hx
namespace Matrix
variable {m n R : Type*} [CommRing R]
open scoped Matrix.Module in
theorem mem_of_sum_smul_mem [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module R V]
    {N : Submodule R V} {M : Matrix n n R} (unit : IsUnit M.det) {v : n → V}
    (mem : ∀ i, ∑ k, M i k • v k ∈ N) (j) : v j ∈ N := by
  have image : (M⁻¹ • M • v) j ∈ N := sum_mem fun i _ ↦ N.smul_mem _ (mem i)
  rwa [smul_smul, nonsing_inv_mul M unit, one_smul] at image
theorem isSpannedBy_adjugate_col {K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) {T : Set (n → K)} (rows : ∀ i, A i ∈ T) (units : ∀ i, Pi.single i 1 ∈ T) :
    A.mulVecLin.ker.IsSpannedBy
      fun v ↦ ∃ G : Matrix n n K, (∀ i, G i ∈ T) ∧ ∃ j, v = G.adjugate.col j := by
  intro x solves
  obtain ⟨s, among, spans, independent⟩ := exists_linearIndependent K (Set.range A.row)
  let e := Pi.basisFun K n
  obtain ⟨b, extended : s ⊆ Set.range b, mem : Set.range b ⊆ T⟩ :=
    e.exists_subset_range_subset independent (among.trans (Set.range_subset_iff.2 rows))
      (e.span_eq.ge.trans (Submodule.span_mono (by simpa [e, Set.range_subset_iff])))
  let G := of b
  have det_ne : G.det ≠ 0 := b.linearIndependent.det_ne_zero
  have solves_iff {v} : A *ᵥ v = 0 ↔ ∀ y ∈ s, y ⬝ᵥ v = 0 := funext_iff.trans <| by
    simpa [mem_perp_span] using! congr(v ∈ perp 1 $spans).symm.to_iff
  have expand := calc G.det • x
    _ = G.adjugate *ᵥ G *ᵥ x := by simp [adjugate_mul, smul_mulVec]
    _ = ∑ j, (b j ⬝ᵥ x) • G.adjugate.col j := by
      simpa only [op_smul_eq_smul] using! G.adjugate.mulVec_eq_sum _
  rw [← Submodule.smul_mem_iff _ det_ne, expand]
  refine sum_mem fun j _ ↦ ?_
  by_cases inside : b j ∈ s
  ·
    simp [solves_iff.1 solves _ inside]
  have solution : A *ᵥ G.adjugate.col j = 0 := solves_iff.2 fun y hy ↦ by
    obtain ⟨l, rfl⟩ := extended hy
    have other : l ≠ j := ne_of_apply_ne b (ne_of_mem_of_not_mem hy inside)
    simpa [other] using! congr($G.mul_adjugate l j)
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨solution, G, fun i ↦ mem ⟨i, rfl⟩, j, rfl⟩)
theorem exists_det_succAbove_eq {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → Fin n → K}
    {t : Fin (n + 1) → K} {o} (ho : t o ≠ 0) (relation : ∑ l, t l • r l = 0) :
    ∃ W, ∀ l : Fin (n + 1), (-1) ^ l.1 * (of (r ∘ l.succAbove)).det = t l * W := by
  let B := of fun i ↦ vecCons (if i = o then (t o)⁻¹ else 0) (r i)
  have image : t ᵥ* B = Pi.single 0 1 := by
    refine funext (Fin.cases ?_ fun j ↦ ?_)
    · simp [B, vecMul, dotProduct, ho]
    · simpa [B, vecMul, dotProduct] using congrFun relation j
  have cramer : B.adjugate.row 0 = B.det • t := by
    simpa [mul_adjugate, vecMul_smul] using congr($image.symm ᵥ* B.adjugate)
  refine ⟨B.det, fun l ↦ ?_⟩
  simpa [adjugate_fin_succ_eq_det_submatrix, mul_comm (t l)] using! congrFun cramer l
end Matrix
end

-- Lib.LinearAlgebra.Small.Relations
section
open Set Submodule
variable {k A M ι : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]
  {n : ℕ} {U U' : Set k} {V V' : Set A} (b : Module.Basis ι k M) (Φ : M →ₗ[k] A) {x : M}
variable (n U V) in
structure HasSmallLinearRelations : Prop where
  zero_mem : 0 ∈ U
  spans : ∀ m ≤ n, ∀ v : Fin m → A, (∀ i, v i ∈ V) →
    (Fintype.linearCombination k v).ker.IsSpannedBy fun c ↦ ∀ i, c i ∈ U
variable (k n V) in
def definingConstants : Set k :=
  {a | ∃ m ≤ n, ∃ (v : Fin m → A) (c : Fin m → k), (∀ i, v i ∈ V) ∧ LinearIndependent k v ∧
    ∑ i, c i • v i ∈ V ∧ a ∈ range c}
theorem exists_sum_smul_eq_of_definingConstants_subset (subset : definingConstants k n V ⊆ U)
    (zero : 0 ∈ U) [Fintype ι] (card : Fintype.card ι ≤ n) {v : ι → A} (hv : ∀ i, v i ∈ V) {w : A}
    (hw : w ∈ V) (mem : w ∈ span k (range v)) :
    ∃ c : ι → k, (∀ i, c i ∈ U) ∧ ∑ i, c i • v i = w := by
  have := Module.Finite.span_of_finite k (finite_range v)
  obtain ⟨_, among, spans, free⟩ := exists_fun_fin_finrank_span_eq k (range v)
  obtain ⟨j, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 among)
  obtain ⟨d, rfl⟩ := (mem_span_range_iff_exists_fun k).1 (spans.ge mem)
  have constant (a) : d a ∈ U :=
    subset ⟨_, (finrank_range_le_card v).trans card, _, d, fun a ↦ hv _, free, hw, a, rfl⟩
  have injective : j.Injective := free.injective.of_comp
  refine ⟨j.extend d 0, fun i ↦ by simp [Function.extend, dite_mem, constant, zero], .symm ?_⟩
  exact Fintype.sum_of_injective j injective _ _
    (fun i hi ↦ by simp [Function.extend_apply' _ _ _ hi]) (by simp [injective.extend_apply])
theorem linearCombination_comp [Fintype ι] (v : ι → M) :
    Fintype.linearCombination k (Φ ∘ v) = Φ ∘ₗ Fintype.linearCombination k v := by
  ext
  simp [Fintype.linearCombination_apply]
namespace HasSmallLinearRelations
variable (rel : HasSmallLinearRelations n U V)
include rel
theorem mono (hU : U ⊆ U') (hV : V' ⊆ V) : HasSmallLinearRelations n U' V' :=
  ⟨hU rel.zero_mem, fun m hm v hv ↦
    (rel.spans m hm v (hV <| hv ·)).mono fun _ small i ↦ hU (small i)⟩
theorem of_mapsTo {W : Set M} (injective : Function.Injective Φ) (maps : MapsTo Φ W V) :
    HasSmallLinearRelations n U W :=
  ⟨rel.zero_mem, fun m hm v hv ↦ by
    simpa [linearCombination_comp, LinearMap.ker_comp, Φ.ker_eq_bot.2 injective] using
      rel.spans m hm (Φ ∘ v) (maps <| hv ·)⟩
theorem image {Ψ : A →ₗ[k] M} (injective : Function.Injective Ψ) :
    HasSmallLinearRelations n U (Ψ '' V) :=
  ⟨rel.zero_mem, fun m hm v hv ↦ by
    choose w mem eq using hv
    obtain rfl : Ψ ∘ w = v := funext eq
    simpa [linearCombination_comp, LinearMap.ker_comp, Ψ.ker_eq_bot.2 injective] using
      rel.spans m hm w mem⟩
theorem mem_span_small_ker_of_map_eq_zero (card : (b.repr x).support.card ≤ n)
    (small : ∀ i ∈ (b.repr x).support, Φ (b i) ∈ V) (zero : Φ x = 0) :
    x ∈ span k {y | (∀ i, b.repr y i ∈ U) ∧ (b.repr y).support ⊆ (b.repr x).support ∧ Φ y = 0} := by
  classical
  set I := (b.repr x).support
  let e := I.equivFin.symm
  let f := Fintype.linearCombination k fun j ↦ b (e j)
  have coordinate (c i) : b.repr (f c) i = if hi : i ∈ I then c (e.symm ⟨i, hi⟩) else 0 := by
    split_ifs with hi <;> simp [f, Fintype.linearCombination_apply, ← e.symm.sum_comp,
      Finsupp.single_apply, Subtype.coe_eq_iff, hi]
  have x_eq : f (b.repr x <| e ·) = x := b.ext_elem fun i ↦ by simp +contextual [coordinate, I]
  have relation : (b.repr x <| e ·) ∈ (Φ ∘ₗ f).ker := by simpa [x_eq]
  have spanned : (Φ ∘ₗ f).ker.IsSpannedBy fun c ↦ ∀ j, c j ∈ U :=
    linearCombination_comp Φ (b <| e ·) ▸ rel.spans _ card _ fun j ↦ small _ (e j).2
  refine span_mono ?_ (x_eq ▸ apply_mem_span_image_of_mem_span f (spanned relation))
  rintro _ ⟨c, ⟨relation, c_mem⟩, rfl⟩
  exact ⟨fun i ↦ by grind [rel.zero_mem], fun i ↦ by grind, relation⟩
variable [Fintype ι] {v : ι → A}
theorem isSpannedBy_ker (card : Fintype.card ι ≤ n) (hv : ∀ i, v i ∈ V) :
    (Fintype.linearCombination k v).ker.IsSpannedBy fun c ↦ ∀ i, c i ∈ U := fun _ hx ↦ by
  refine span_mono ?_ <| rel.mem_span_small_ker_of_map_eq_zero (Pi.basisFun k ι)
    (Fintype.linearCombination k v) ((Finset.card_le_univ _).trans card)
    (fun i _ ↦ by classical simpa using hv i) hx
  exact fun _ ⟨small, _, relation⟩ ↦ ⟨relation, small⟩
theorem exists_apply_ne_zero (card : Fintype.card ι ≤ n) (hv : ∀ i, v i ∈ V) {x : ι → k}
    (zero : ∑ i, x i • v i = 0) (i₀ : ι) (ne : x i₀ ≠ 0) :
    ∃ c : ι → k, c i₀ ≠ 0 ∧ (∀ i, c i ∈ U) ∧ ∑ i, c i • v i = 0 :=
  (exists_apply_ne_zero_of_mem_span (rel.isSpannedBy_ker card hv zero) (.proj i₀) ne).imp
    fun _ ⟨⟨zero, small⟩, ne⟩ ↦ ⟨ne, small, zero⟩
theorem exists_mul_mem (card : Fintype.card ι < n) (hv : ∀ i, v i ∈ V)
    (free : LinearIndependent k v) {c : ι → k} (hc : -∑ i, c i • v i ∈ V) :
    ∃ q ∈ U, q ≠ 0 ∧ ∀ i, q * c i ∈ U := by
  let u : Option ι → A := (·.elim (-∑ i, c i • v i) v)
  have relation : ∑ o, o.elim 1 c • u o = 0 := by simp [u]
  obtain ⟨e, ne : e none ≠ 0, small, zero⟩ :=
    rel.exists_apply_ne_zero (by simpa) (Option.rec hc hv) relation none one_ne_zero
  have same : ∑ i, (e none * c i) • v i = ∑ i, e (some i) • v i := by
    simpa [u, Finset.smul_sum, mul_smul, neg_add_eq_zero] using zero
  have multiple : ∀ i, e none * c i = e (some i) := Fintype.linearIndependent_iffₛ.1 free _ _ same
  exact ⟨e none, small _, ne, fun i ↦ multiple i ▸ small _⟩
end HasSmallLinearRelations
end

-- Lib.LinearAlgebra.Integral.Projection
section
open Matrix
variable {ι : Type*}
namespace Submodule
variable [Fintype ι]
theorem exists_projection_of_isDedekindDomain (R : Type*) {K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (U : Submodule K (ι → K)) : ∃ p : Matrix ι ι R,
      (∀ x, p.map (algebraMap R K) *ᵥ x ∈ U) ∧ ∀ x ∈ U, p.map (algebraMap R K) *ᵥ x = x := by
  classical
  let c := (Algebra.linearMap R K).compLeft ι
  let g := U.mkQ.restrictScalars R ∘ₗ c
  let f := g.rangeRestrict
  have : Module.IsTorsionFree R ((ι → K) ⧸ U) := .trans_faithfulSMul R K _
  have := Module.finitePresentation_of_finite R g.range
  have : Module.Projective R g.range := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective g.range_rangeRestrict
  let p := .id - s ∘ₗ f
  have value (a) : p.toMatrix'.map (algebraMap R K) *ᵥ c a = c (p a) :=
    funext fun i ↦ ((algebraMap R K).map_mulVec ..).symm.trans (by simp [c])
  have mem_iff (a) : c a ∈ U ↔ f a = 0 := by simp [f, g, Subtype.ext_iff]
  refine ⟨p.toMatrix', forall_and.1 fun x ↦ ?_⟩
  obtain ⟨u, a, rfl⟩ : ∃ (u : Kˣ) (a : ι → R), u • c a = x := by
    obtain ⟨b, integral⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
    choose a ha using integral
    exact ⟨(IsLocalization.map_units K b).unit⁻¹, a,
      funext (by simp [c, ha, Units.smul_def, Algebra.smul_def])⟩
  rw [mulVec_smul, value, U.smul_mem_iff', U.smul_mem_iff', mem_iff, mem_iff]
  exact ⟨by simpa [p, sub_eq_zero] using congr($hs (f a)).symm, fun zero ↦ by simp [p, zero]⟩
end Submodule
end

-- Lib.LinearAlgebra.Integral.Action
section
namespace Matrix
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
noncomputable instance ratAction : DistribMulAction (GL ι ℚ) (ι → ℝ) :=
  .compHom _ (GeneralLinearGroup.map (Rat.castHom ℝ))
instance : MulAction (GL ι ℤ) (ι → K) := intAction.toMulAction
instance : SMul (GL ι ℤ) (ι → K) := intAction.toSMul
noncomputable instance : MulAction (GL ι ℚ) (ι → ℝ) := ratAction.toMulAction
noncomputable instance : SMul (GL ι ℚ) (ι → ℝ) := ratAction.toSMul
instance : MulAction (GL ι ℤ) (Set (ι → K)) := Set.mulActionSet
instance : SMul (GL ι ℤ) (Set (ι → K)) := Set.smulSet
noncomputable instance : MulAction (GL ι ℚ) (Set (ι → ℝ)) := Set.mulActionSet
noncomputable instance : SMul (GL ι ℚ) (Set (ι → ℝ)) := Set.smulSet
instance : SMulCommClass (GL ι ℤ) K (ι → K) := ⟨fun _ c y ↦ mulVec_smul _ c y⟩
instance : MulAction (GL ι ℤ) (Submodule K (ι → K)) :=
  Submodule.pointwiseDistribMulAction.toMulAction
theorem int_smul_def {γ : GL ι ℤ} {y : ι → K} : γ • y = γ.1.map (↑) *ᵥ y := rfl
theorem int_smul_eq_map {γ : GL ι ℤ} {U : Submodule K (ι → K)} :
    γ • U = U.map (γ.1.map (↑)).mulVecLin := rfl
theorem rat_smul_def {α : GL ι ℚ} {y : ι → ℝ} : α • y = α.1.map (↑) *ᵥ y := rfl
@[simp] theorem toRat_smul (γ : GL ι ℤ) (y : ι → ℝ) : γ.toRat • y = γ • y := by
  simp [int_smul_def, rat_smul_def, Function.comp_def]
@[simp] theorem toRat_smul_set (γ : GL ι ℤ) (S : Set (ι → ℝ)) : γ.toRat • S = γ • S :=
  Set.image_congr' (toRat_smul γ)
end Matrix
end

-- Lib.LinearAlgebra.Nilpotent.MatrixExponential
section
open NormedSpace Finset
open scoped Nat
namespace NormedSpace
variable (𝕜 : Type*) {𝔸 : Type*} [Field 𝕜] [CharZero 𝕜] [Ring 𝔸] [Algebra 𝕜 𝔸]
  [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]
theorem hasSum_exp_of_isUnit {A : 𝔸} (unit : IsUnit (exp A)) :
    HasSum (fun k : ℕ ↦ (k ! : 𝕜)⁻¹ • A ^ k) (exp A) := by
  rw [exp_eq_tsum 𝕜] at unit ⊢
  nontriviality 𝔸 using Subsingleton.eq_zero (α := 𝔸)
  exact Summable.hasSum (by_contra fun diverges ↦
    unit.ne_zero (tsum_eq_zero_of_not_summable diverges))
theorem exp_units_conj_of_t2Space [Algebra ℚ 𝔸] [T2Space 𝔸] (P : 𝔸ˣ) (A : 𝔸) :
    exp (P * A * P⁻¹.1) = P * exp A * P⁻¹.1 := by
  rw [exp_eq_tsum_rat]
  refine .trans ?_ (tsum_const_smul' (ConjAct.toConjAct P))
  simp [ConjAct.units_smul_def, Units.conj_pow]
theorem exp_eq_sum_of_pow_eq_zero {A : 𝔸} {m : ℕ} (zero : A ^ m = 0) :
    exp A = ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k := by
  rw [exp_eq_tsum 𝕜]
  exact tsum_eq_sum fun k hk ↦ by rw [pow_eq_zero_of_le (by simpa using hk) zero, smul_zero]
end NormedSpace
namespace Matrix
variable {𝕜 ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
section Convergent
variable [NontriviallyNormedField 𝕜] [CharZero 𝕜] {A : Matrix ι ι 𝕜} {v : ι → 𝕜}
  {W : Submodule 𝕜 (ι → 𝕜)} (unit : IsUnit (exp A))
include unit
theorem hasSum_exp_mulVec (v : ι → 𝕜) :
    HasSum (fun k : ℕ ↦ (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v) (exp A *ᵥ v) := by
  simpa [mulVec.addMonoidHomLeft, Function.comp_def, smul_mulVec] using
    (hasSum_exp_of_isUnit 𝕜 unit).map (mulVec.addMonoidHomLeft v)
      (continuous_id.matrix_mulVec continuous_const)
theorem exp_mulVec_eq_smul_of_isUnit {c : 𝕜} (unit' : IsUnit (exp c)) (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v := by
  have powers (k : ℕ) : A ^ k *ᵥ v = c ^ k • v := by
    simpa using aeval_mulVec_eq_eval_smul eigen (.X ^ k)
  refine (hasSum_exp_mulVec unit v).unique ?_
  simpa [powers, smul_smul] using (hasSum_exp_of_isUnit 𝕜 unit').smul_const v
variable [CompleteSpace 𝕜]
theorem exp_mulVec_sub_sum_mem (stable : ∀ w ∈ W, A *ᵥ w ∈ W) {m : ℕ} (mem : A ^ m *ᵥ v ∈ W) :
    exp A *ᵥ v - ∑ k ∈ range m, (k ! : 𝕜)⁻¹ • A ^ k *ᵥ v ∈ W := by
  have tail (k : ℕ) : A ^ (k + m) *ᵥ v ∈ W := by
    simpa [pow_add, ← toLin'_pow] using
      Module.End.pow_apply_mem_of_forall_mem (f' := toLin' A) k stable _ mem
  rw [← ((hasSum_nat_add_iff' m).2 (hasSum_exp_mulVec unit v)).tsum_eq]
  exact tsum_mem W.isClosed_of_finiteDimensional fun k ↦ W.smul_mem _ (tail k)
theorem exp_mulVec_sub_self_mem_of_mulVec_mem (stable : ∀ w ∈ W, A *ᵥ w ∈ W) (hv : A *ᵥ v ∈ W) :
    exp A *ᵥ v - v ∈ W := by
  simpa using exp_mulVec_sub_sum_mem unit stable (m := 1) (by simpa using hv)
end Convergent
variable [RCLike 𝕜] {A : Matrix ι ι 𝕜}
theorem mul_exp_eq_exp_mul {B : Matrix κ κ 𝕜} {X : Matrix κ ι 𝕜} (intertwines : X * A = B * X) :
    X * exp A = exp B * X := by
  have left := (hasSum_exp_of_isUnit 𝕜 (isUnit_exp A)).map (addMonoidHomMulLeft X)
    (continuous_const.matrix_mul continuous_id)
  have right := (hasSum_exp_of_isUnit 𝕜 (isUnit_exp B)).map (addMonoidHomMulRight X)
    (continuous_id.matrix_mul continuous_const)
  exact left.unique
    (right.congr_fun fun k ↦ by simp [pow_mul_eq_mul_pow_of_mul_eq_mul intertwines.symm])
theorem exp_mulVec_eq_smul {v : ι → 𝕜} {c : 𝕜} (eigen : A *ᵥ v = c • v) :
    exp A *ᵥ v = exp c • v :=
  exp_mulVec_eq_smul_of_isUnit (isUnit_exp A) (NormedSpace.isUnit_exp c) eigen
open scoped Norms.Operator in
theorem exp_mul_map_eq_map_exp_mulVec_mul (f : (ι → 𝕜) →ₗ[𝕜] Matrix κ κ 𝕜) {B : Matrix κ κ 𝕜}
    (intertwines : ∀ w, f (A *ᵥ w) = B * f w - f w * B) (v : ι → 𝕜) :
    exp B * f v = f (exp A *ᵥ v) * exp B := by
  let u (t : 𝕜) := exp (t • A) *ᵥ v
  have velocity (t : 𝕜) : HasDerivAt (fun t ↦ f (u t)) (B * f (u t) - f (u t) * B) t := by
    let g : Matrix ι ι 𝕜 →ₗ[𝕜] Matrix κ κ 𝕜 := f ∘ₗ (mulVecBilin 𝕜 𝕜).flip v
    rw [← intertwines, mulVec_mulVec]
    exact g.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
  have constant (t : 𝕜) : HasDerivAt (fun t ↦ exp ((1 - t) • B) * f (u t) * exp (t • B)) 0 t :=
    ((((hasDerivAt_exp_smul_const B (1 - t)).comp_const_sub 1 t).fun_mul (velocity t)).fun_mul
      (hasDerivAt_exp_smul_const' B t)).congr_deriv (by noncomm_ring)
  simpa [u] using is_const_of_deriv_eq_zero (fun t ↦ (constant t).differentiableAt)
    (fun t ↦ (constant t).deriv) 0 1
end Matrix
end

-- Lib.LinearAlgebra.PositiveForm.Determinant
section
open scoped ComplexOrder MatrixOrder
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
theorem PosSemidef.norm_det_le_exp_trace_sub_card {N : Matrix n n ℂ} (hN : N.PosSemidef) :
    ‖N.det‖ ≤ Real.exp (N.trace.re - Fintype.card n) :=
  calc ‖N.det‖ = ∏ i, |hN.isHermitian.eigenvalues i| := by
        simp [hN.isHermitian.det_eq_prod_eigenvalues]
    _ ≤ ∏ i, Real.exp (hN.isHermitian.eigenvalues i - 1) := by
        gcongr with i
        linarith [abs_of_nonneg (hN.eigenvalues_nonneg i),
          Real.add_one_le_exp (hN.isHermitian.eigenvalues i - 1)]
    _ = _ := by simp [← Real.exp_sum, hN.isHermitian.trace_eq_sum_eigenvalues]
theorem IsHermitian.dotProduct_mulVec_le_of_spectrum_le {F : Matrix n n ℝ} (hF : F.IsHermitian)
    {C : ℝ} (le : ∀ a ∈ spectrum ℝ F, a ≤ C) (v : n → ℝ) : v ⬝ᵥ F *ᵥ v ≤ C * (v ⬝ᵥ v) := by
  simpa [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec] using
    (le_iff.1 (le_algebraMap_of_spectrum_le le hF)).dotProduct_mulVec_nonneg v
theorem PosSemidef.dotProduct_mulVec_le_pow_mul_det {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {c : ℝ}
    (one_le : 1 ≤ c) (le : ∀ v, v ⬝ᵥ v ≤ c * (v ⬝ᵥ Q *ᵥ v)) (v : n → ℝ) :
    v ⬝ᵥ Q *ᵥ v ≤ c ^ Fintype.card n * |Q.det| * (v ⬝ᵥ v) := by
  set μ := hQ.1.eigenvalues
  have large (j) : 1 ≤ c * μ j := by
    have unit : ⇑(hQ.1.eigenvectorBasis j) ⬝ᵥ hQ.1.eigenvectorBasis j = 1 :=
      (EuclideanSpace.inner_eq_star_dotProduct ..).symm.trans (hQ.1.eigenvectorBasis.inner_eq_one j)
    simpa [hQ.1.mulVec_eigenvectorBasis, unit] using le (hQ.1.eigenvectorBasis j)
  refine hQ.1.dotProduct_mulVec_le_of_spectrum_le ?_ v
  rw [hQ.1.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩
  calc μ i ≤ c * μ i := le_mul_of_one_le_left (hQ.eigenvalues_nonneg i) one_le
    _ ≤ ∏ j, c * μ j := by
        simpa using Finset.prod_mono_set_of_one_le₀ large (Finset.subset_univ {i})
    _ = c ^ Fintype.card n * Q.det := by
        simp [hQ.1.det_eq_prod_eigenvalues, Finset.prod_mul_distrib, μ]
    _ ≤ _ := by grw [← le_abs_self Q.det]
end Matrix
end

-- Lib.LinearAlgebra.PositiveForm.IntegralVectors
section
theorem Int.abs_cast_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  exact_mod_cast Int.natCast_natAbs m ▸ Int.natAbs_le_self_sq m
namespace Matrix
variable {ι κ : Type*} [Fintype ι] {Y : Matrix ι ι ℝ}
theorem one_le_intCast_dotProduct_self {r : ι → ℤ} (ne : r ≠ 0) :
    1 ≤ (Int.cast ∘ r : ι → ℝ) ⬝ᵥ Int.cast ∘ r := by
  have one_le : 1 ≤ r ⬝ᵥ r := dotProduct_self_star_pos_iff.2 ne
  simpa [dotProduct] using Int.cast_mono (R := ℝ) one_le
theorem PosDef.exists_pos_le_dotProduct_intCast (hY : Y.PosDef) :
    ∃ c > (0 : ℝ), ∀ r : ι → ℤ, r ≠ 0 → c ≤ (Int.cast ∘ r) ⬝ᵥ Y *ᵥ (Int.cast ∘ r) := by
  obtain ⟨c, hc, le⟩ := hY.exists_pos_mul_dotProduct_self_le
  exact ⟨c, hc, fun r hr =>
    (le_mul_of_one_le_right hc.le (one_le_intCast_dotProduct_self hr)).trans (le _)⟩
theorem PosDef.finite_setOf_int_dotProduct_mulVec_le (hY : Y.PosDef) (b : ℝ) :
    {r : ι → ℤ | (Int.cast ∘ r) ⬝ᵥ Y *ᵥ (Int.cast ∘ r) ≤ b}.Finite := by
  classical
  have closed := Topology.IsClosedEmbedding.piMap fun _ : ι ↦ Int.isClosedEmbedding_coe_real
  exact (closed.isCompact_preimage (hY.isCompact_setOf_dotProduct_le b)).finite_of_discrete
theorem PosDef.finite_setOf_int_form_mulVec_le [Fintype κ] (hY : Y.PosDef) (X : Matrix κ κ ℝ)
    (c : ℝ) : {e : Matrix ι κ ℤ |
      ∀ v, (e.map (↑) *ᵥ v) ⬝ᵥ Y *ᵥ (e.map (↑) *ᵥ v) ≤ c * (v ⬝ᵥ X *ᵥ v)}.Finite := by
  classical
  have columns := Set.Finite.pi' fun j ↦ hY.finite_setOf_int_dotProduct_mulVec_le (c * X j j)
  refine (columns.preimage transpose_injective.injOn).subset fun e bounded j ↦ ?_
  simpa using! bounded (Pi.single j 1)
def gramCols (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ) : Matrix κ κ ℝ :=
  (P.map ((↑) : ℤ → ℝ))ᵀ * Q * P.map ((↑) : ℤ → ℝ)
theorem gramCols_apply (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ) (i j : κ) :
    Q.gramCols P i j = (Int.cast ∘ P.col i) ⬝ᵥ Q *ᵥ (Int.cast ∘ P.col j) := by
  rw [gramCols, Matrix.mul_assoc]
  rfl
theorem gramCols_one [DecidableEq ι] (Q : Matrix ι ι ℝ) : Q.gramCols (1 : Matrix ι ι ℤ) = Q := by
  simp [gramCols]
theorem gramCols_mul [Fintype κ] {μ : Type*} (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ)
    (P' : Matrix κ μ ℤ) : Q.gramCols (P * P') = (Q.gramCols P).gramCols P' := by
  simp only [gramCols, map_mul_intCast, transpose_mul, Matrix.mul_assoc]
theorem PosDef.gramCols [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (P : GL ι ℤ) :
    (Q.gramCols P.1).PosDef := by
  have unit : IsUnit (P.1.map ((↑) : ℤ → ℝ)) := P.isUnit.map (Int.castRingHom ℝ).mapMatrix
  exact hQ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit unit)
theorem det_gramCols [DecidableEq ι] (Y : Matrix ι ι ℝ) (U : GL ι ℤ) :
    (Y.gramCols U.val).det = Y.det := by
  rw [gramCols, det_mul, det_mul, det_transpose, ← Int.cast_det]
  rcases Int.isUnit_iff.1 (isUnits_det_units U) with det_eq | det_eq <;> simp [det_eq]
theorem PosDef.eq_one_of_isometry [DecidableEq ι] (hY : Y.PosDef) {T : Matrix ι ι ℝ}
    (isometry : Tᵀ * Y * T = Y) {W : Matrix ι ι ℤ} {c : ℝ} (two_lt : 2 < c)
    (eq : T = 1 + c • W.map (↑)) : T = 1 := by
  let B (x y : ι → ℤ) : ℝ := Int.cast ∘ x ⬝ᵥ Y *ᵥ Int.cast ∘ y
  have expand (x y) : c * B (W *ᵥ x) (W *ᵥ y) + B (W *ᵥ x) y + B x (W *ᵥ y) = 0 := by
    have keeps := dotProduct_transpose_mul_mul_mulVec Y T T (Int.cast ∘ x) (Int.cast ∘ y)
    rw [isometry, eq] at keeps
    simp [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ← intCast_comp_mulVec] at keeps
    exact mul_left_cancel₀ (by positivity : c ≠ 0) (by linear_combination -keeps)
  suffices ∀ v, W *ᵥ v = 0 by simp [eq, show W = 0 from ext_iff_mulVec.2 (by simpa)]
  by_contra! moved
  have : Northcott fun v ↦ B v v := ⟨hY.finite_setOf_int_dotProduct_mulVec_le⟩
  obtain ⟨v, w_ne, least⟩ :=
    Northcott.exists_min_image (fun v ↦ B v v) {v | W *ᵥ v ≠ 0} moved
  set w := W *ᵥ v
  have pos : 0 < B w w := hY.dotProduct_mulVec_pos fun zero ↦
    w_ne (funext fun i ↦ Int.cast_eq_zero.1 (congrFun zero i))
  have nonneg : 0 ≤ B v v + B w v + (B v w + B w w) := by
    simp only [B, ← mulVec_add, ← dotProduct_add, ← add_dotProduct]
    exact hY.posSemidef.dotProduct_mulVec_nonneg _
  have shorter : B w w < B v v := by nlinarith [expand v v]
  have killed : W *ᵥ w = 0 := by_contra fun ne ↦ shorter.not_ge (least w ne)
  exact pos.ne' (by simpa [killed, B] using expand w v)
theorem PosDef.eq_one_of_isometry_of_map_eq_one [DecidableEq ι] (hY : Y.PosDef) {T : Matrix ι ι ℤ}
    {M : ℕ} (hM : 3 ≤ M) (congruent : T.map ((↑) : ℤ → ZMod M) = 1) (isometry : Y.gramCols T = Y) :
    T = 1 := by
  obtain ⟨W, rfl⟩ := map_zmod_eq_one_iff.1 congruent
  have one := hY.eq_one_of_isometry isometry (c := M) (mod_cast hM) (map_one_add_nsmul ..)
  exact map_injective Int.cast_injective (one.trans (by simp))
end Matrix
end

-- Lib.LinearAlgebra.Spectrum.Diagonalizable
alias Up0547_map_mul := map_mul
section
open Polynomial Module.End
theorem Module.End.ker_aeval_prod_X_sub_C {K V τ : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) {μ : τ → K} (injective : μ.Injective) (s : Finset τ) :
    (aeval f (∏ t ∈ s, (X - C (μ t)))).ker = ⨆ t ∈ s, f.eigenspace (μ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_eq_id]
  | insert t s notMem ih =>
    have coprime : IsCoprime (X - C (μ t)) (∏ t ∈ s, (X - C (μ t))) := .prod_right fun _ mem ↦
      pairwise_coprime_X_sub_C injective (ne_of_mem_of_not_mem mem notMem).symm
    rw [Finset.prod_insert notMem, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ coprime, ih,
      Finset.iSup_insert]
    simp [eigenspace_def, Algebra.algebraMap_eq_smul_one]
section
namespace Matrix
end Matrix
open Matrix
variable {K ι τ : Type*} [Field K] [Fintype ι] [DecidableEq ι] {T M M' : Matrix ι ι K} {S : Set K}
  {f : K → K} {a : K} {v : ι → K}
def Matrix.IsDiagonalizable (T : Matrix ι ι K) (S : Set K := .univ) : Prop :=
  ⨆ a ∈ S, eigenspace T.mulVecLin a = ⊤
omit [DecidableEq ι] in
theorem Matrix.mem_of_mem_biSup_eigenspace (mem : v ∈ ⨆ b ∈ S, eigenspace T.mulVecLin b) (ne : v ≠ 0)
    (eigen : T *ᵥ v = a • v) : a ∈ S := by
  contrapose ne with notMem
  exact ((eigenspaces_iSupIndep T.mulVecLin).disjoint_biSup notMem).le_bot
    ⟨mem_eigenspace_iff.2 eigen, mem⟩
theorem Matrix.IsDiagonalizable.spectrum_subset (hT : T.IsDiagonalizable S) : spectrum K T ⊆ S := by
  intro a ha
  obtain ⟨v, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  exact mem_of_mem_biSup_eigenspace (hT.ge trivial) ne eigen
theorem Matrix.IsDiagonalizable.eq_top (hT : T.IsDiagonalizable S) {W : Submodule K (ι → K)}
    (mem : ∀ a ∈ spectrum K T, ∀ v, T *ᵥ v = a • v → v ∈ W) : W = ⊤ := by
  refine top_unique (hT.ge.trans (iSup₂_le fun a _ v hv ↦ ?_))
  obtain rfl | ne := eq_or_ne v 0
  · exact W.zero_mem
  have eigen : T *ᵥ v = a • v := mem_eigenspace_iff.1 hv
  exact mem a (mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, eigen⟩) v eigen
theorem Matrix.IsDiagonalizable.ext (hT : T.IsDiagonalizable S)
    (agree : ∀ a ∈ spectrum K T, ∀ v, T *ᵥ v = a • v → M *ᵥ v = M' *ᵥ v) : M = M' :=
  toLin'.injective (LinearMap.eqLocus_eq_top.1 (hT.eq_top agree))
omit [DecidableEq ι] in
theorem Module.End.IsSemisimple.isDiagonalizable [IsAlgClosed K]
    (semisimple : IsSemisimple T.mulVecLin) : T.IsDiagonalizable :=
  iSup_univ.trans semisimple.iSup_eigenspace_eq_top
theorem Matrix.IsDiagonalizable.isSemisimple (hT : T.IsDiagonalizable S) : IsSemisimple T.mulVecLin := by
  let p := Lagrange.nodal T.finite_spectrum.toFinset id
  have kills : aeval T p = 0 := hT.ext fun a ha v hv ↦ by
    have root : p.eval a = 0 := Lagrange.eval_nodal_at_node (v := id) (by simpa)
    simp [aeval_mulVec_eq_eval_smul hv, root]
  exact isSemisimple_of_squarefree_aeval_eq_zero (p := p)
    (separable_prod_X_sub_C_iff'.2 (Set.injOn_id _)).squarefree (by simp [aeval_mulVecLin, kills])
theorem Matrix.isDiagonalizable_iff_aeval_eq_zero [CharZero K] {a b : ℤ} :
    T.IsDiagonalizable ((↑) '' Set.Icc a b) ↔
      aeval T (∏ j ∈ Finset.Icc a b, (X - C j : ℤ[X])) = 0 := by
  have ker_eq : (aeval T (∏ j ∈ Finset.Icc a b, (X - C j : ℤ[X]))).mulVecLin.ker =
      ⨆ j ∈ Set.Icc a b, eigenspace T.mulVecLin (j : K) := by
    simpa [← aeval_map_algebraMap K T, Polynomial.map_prod, aeval_mulVecLin] using
      ker_aeval_prod_X_sub_C T.mulVecLin Int.cast_injective (Finset.Icc a b)
  rw [IsDiagonalizable, iSup_image, ← ker_eq, LinearMap.ker_eq_top]
  exact toLin'.map_eq_zero_iff
theorem Matrix.isDiagonalizable_iff_pow_three [CharZero K] :
    T.IsDiagonalizable ((↑) '' Set.Icc (-1 : ℤ) 1) ↔ T ^ 3 = T := by
  have prod_eq : ∏ j ∈ Finset.Icc (-1 : ℤ) 1, (X - C j : ℤ[X]) = X ^ 3 - X := by
    simp [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} from rfl]
    ring
  rw [isDiagonalizable_iff_aeval_eq_zero, prod_eq]
  simp [sub_eq_zero]
def Matrix.conjDiagonal (P : GL ι K) : (ι → K) →ₐ[K] Matrix ι ι K :=
  (MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct P)).comp (diagonalAlgHom K)
theorem Matrix.conjDiagonal_apply (P : GL ι K) (d : ι → K) :
    conjDiagonal P d = P.1 * diagonal d * P⁻¹.1 := rfl
theorem Matrix.conjDiagonal_mulVec_mulVec (P : GL ι K) (d x : ι → K) :
    conjDiagonal P d *ᵥ P.1 *ᵥ x = P.1 *ᵥ (d * x) := by
  rw [mulVec_mulVec, conjDiagonal_apply, Units.inv_mul_cancel_right, ← mulVec_mulVec]
  exact congrArg _ (funext (mulVec_diagonal d x))
theorem Matrix.conjDiagonal_injective (P : GL ι K) : Function.Injective (conjDiagonal P) :=
  (MulAction.injective (ConjAct.toConjAct P)).comp diagonal_injective
@[simp] theorem Matrix.trace_conjDiagonal (P : GL ι K) (d : ι → K) :
    (conjDiagonal P d).trace = ∑ i, d i := by
  rw [conjDiagonal_apply, trace_units_conj, trace_diagonal]
@[simp] theorem Matrix.spectrum_conjDiagonal (P : GL ι K) (d : ι → K) :
    spectrum K (conjDiagonal P d) = Set.range d := by
  rw [conjDiagonal_apply, spectrum.units_conjugate, spectrum_diagonal]
theorem Matrix.conjDiagonal_mulVec_col (P : GL ι K) (d : ι → K) (i : ι) :
    conjDiagonal P d *ᵥ P.1.col i = d i • P.1.col i := by
  simpa [← Pi.single_mul_right] using conjDiagonal_mulVec_mulVec P d (Pi.single i 1)
theorem Matrix.mul_eq_mul_conjDiagonal_iff {κ} [Fintype κ] {T : Matrix κ κ K} {B : Matrix κ ι K} {P d} :
    T * B = B * conjDiagonal P d ↔ ∀ j, T *ᵥ B *ᵥ P.1.col j = d j • B *ᵥ P.1.col j := by
  simp_rw [← mulVec_smul, ← conjDiagonal_mulVec_col, mulVec_mulVec]
  exact ⟨fun eq j ↦ congr($eq *ᵥ _), (mul_left_injective_of_inv _ _ P.mul_inv <| ext_col ·)⟩
theorem Matrix.eq_conjDiagonal {P : GL ι K} {d : ι → K} (eigen : ∀ i, T *ᵥ P.1.col i = d i • P.1.col i) :
    T = conjDiagonal P d :=
  P.mul_left_inj.1 (ext_col fun i ↦ (eigen i).trans (conjDiagonal_mulVec_col P d i).symm)
theorem Matrix.isDiagonalizable_conjDiagonal (P : GL ι K) (d : ι → K) (S : Set K := .univ)
    (mem : ∀ i, d i ∈ S := by simp) : (conjDiagonal P d).IsDiagonalizable S := by
  have spans : P.1.mulVecLin.range = ⊤ :=
    LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 P.isUnit)
  rw [IsDiagonalizable, eq_top_iff, ← spans, range_mulVecLin, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact le_biSup (eigenspace _) (mem i) (mem_eigenspace_iff.2 (conjDiagonal_mulVec_col P d i))
theorem Matrix.exists_forall_eq_conjDiagonal_of_commute {A : τ → Matrix ι ι K}
    (hA : ∀ t, (A t).IsDiagonalizable S) (commute : ∀ t t', Commute (A t) (A t')) :
    ∃ (P : GL ι K) (d : τ → ι → K), ∀ t, A t = conjDiagonal P (d t) := by
  have eq (t) := (hA t).isSemisimple.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace
  have spans : ⨆ χ : τ → K, ⨅ t, eigenspace (A t).mulVecLin (χ t) = ⊤ := by
    simpa only [eq] using
      iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (fun t ↦ (A t).mulVecLin) (fun t t' _ ↦ (commute t t').map toLinAlgEquiv')
      (by simpa only [eq] using! fun t ↦ top_unique ((hA t).ge.trans (iSup₂_le_iSup _ _)))
  obtain ⟨b, joint⟩ :
      ∃ b : Module.Basis ι K (ι → K), ∀ i, ∃ χ : τ → K, ∀ t, A t *ᵥ b i = χ t • b i := by
    rw [Submodule.iSup_eq_span] at spans
    simpa using (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top spans
  choose χ eigen using joint
  have unit : IsUnit (of b)ᵀ := linearIndependent_col_iff_isUnit.1 b.linearIndependent
  exact ⟨unit.unit, fun t i ↦ χ i t, fun t ↦ eq_conjDiagonal (eigen · t)⟩
theorem Matrix.IsDiagonalizable.exists_eq_conjDiagonal (hT : T.IsDiagonalizable S) :
    ∃ (P : GL ι K) (d : ι → K), T = conjDiagonal P d := by
  obtain ⟨P, d, eq⟩ :=
    exists_forall_eq_conjDiagonal_of_commute (fun _ : Unit => hT) fun _ _ => .refl T
  exact ⟨P, d (), eq ()⟩
open scoped Classical in
noncomputable def Matrix.applyFun (T : Matrix ι ι K) (f : K → K) : Matrix ι ι K :=
  aeval T (Lagrange.interpolate T.finite_spectrum.toFinset id f)
theorem Matrix.applyFun_mem_adjoin (T : Matrix ι ι K) (f : K → K) : T.applyFun f ∈ Algebra.adjoin K {T} :=
  aeval_mem_adjoin_singleton K T
theorem Matrix.applyFun_mulVec_of_mulVec_eq_smul (hv : T *ᵥ v = a • v) (f : K → K) :
    T.applyFun f *ᵥ v = f a • v := by
  classical
  obtain rfl | ne := eq_or_ne v 0
  · simp
  rw [applyFun, aeval_mulVec_eq_eval_smul hv]
  exact congrArg (fun x : K => x • v) (Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
    (T.finite_spectrum.mem_toFinset.2 (mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, hv⟩)))
theorem Matrix.applyFun_mulVec_mem_of_invariant {U : Submodule K (ι → K)} (hU : ∀ x ∈ U, T *ᵥ x ∈ U)
    (f : K → K) (hv : v ∈ U) : T.applyFun f *ᵥ v ∈ U :=
  mulVec_mem_of_mem_adjoin_singleton (T.applyFun_mem_adjoin f) hU v hv
theorem Matrix.applyFun_conjDiagonal (P : GL ι K) (d : ι → K) (f : K → K) :
    (conjDiagonal P d).applyFun f = conjDiagonal P (f ∘ d) :=
  eq_conjDiagonal fun i ↦ applyFun_mulVec_of_mulVec_eq_smul (conjDiagonal_mulVec_col P d i) f
theorem Matrix.conjDiagonal_mem_adjoin (P : GL ι K) {d e : ι → K} (determines : e.FactorsThrough d) :
    conjDiagonal P e ∈ Algebra.adjoin K {conjDiagonal P d} := by
  obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff _).1 determines
  exact applyFun_conjDiagonal P d f ▸ applyFun_mem_adjoin _ f
noncomputable def Matrix.eigenProj (T : Matrix ι ι K) (a : K) : Matrix ι ι K :=
  T.applyFun (Set.indicator {a} 1)
theorem Matrix.eigenProj_mulVec_of_mulVec_eq [DecidableEq K] (hv : T *ᵥ v = a • v) (b : K) :
    T.eigenProj b *ᵥ v = if a = b then v else 0 := by
  simp [eigenProj, applyFun_mulVec_of_mulVec_eq_smul hv, Pi.single_apply]
theorem Matrix.eigenProj_conjDiagonal_mul {P : GL ι K} {d d' ν : ι → K} {a a' c : K}
    (both : ∀ s, ν s = c ↔ d s = a ∧ d' s = a') :
    (conjDiagonal P d).eigenProj a * (conjDiagonal P d').eigenProj a' =
      (conjDiagonal P ν).eigenProj c := by
  classical
  simp only [eigenProj, applyFun_conjDiagonal, ← map_mul]
  exact congrArg _ (funext fun s ↦ by simp [Pi.single_apply, both, ← ite_and, and_comm])
namespace Matrix.IsDiagonalizable
variable (hT : T.IsDiagonalizable S)
include hT
theorem mulVec_eigenProj_mulVec (a : K) (v : ι → K) :
    T *ᵥ T.eigenProj a *ᵥ v = a • T.eigenProj a *ᵥ v := by
  classical
  suffices eq : T * T.eigenProj a = a • T.eigenProj a by rw [mulVec_mulVec, eq, smul_mulVec]
  refine hT.ext fun b _ v hv ↦ ?_
  rw [← mulVec_mulVec, smul_mulVec, eigenProj_mulVec_of_mulVec_eq hv]
  obtain rfl | ne := eq_or_ne b a <;> simp [*]
theorem sum_eigenProj_mulVec (v : ι → K) :
    ∑ a ∈ T.finite_spectrum.toFinset, T.eigenProj a *ᵥ v = v := by
  classical
  suffices eq : ∑ a ∈ T.finite_spectrum.toFinset, T.eigenProj a = 1 by
    rw [← sum_mulVec, eq, one_mulVec]
  exact hT.ext fun a ha v hv ↦ by simp [sum_mulVec, eigenProj_mulVec_of_mulVec_eq hv, ha]
theorem eigenProj_mulVec_mulVec (injective : f.Injective)
    (maps : ∀ a v, T *ᵥ v = a • v → T *ᵥ M *ᵥ v = f a • M *ᵥ v) (a : K) (v : ι → K) :
    T.eigenProj (f a) *ᵥ M *ᵥ v = M *ᵥ T.eigenProj a *ᵥ v := by
  classical
  suffices eq : T.eigenProj (f a) * M = M * T.eigenProj a by simp only [mulVec_mulVec, eq]
  refine hT.ext fun b _ v hv ↦ ?_
  simp only [← mulVec_mulVec, eigenProj_mulVec_of_mulVec_eq hv,
    eigenProj_mulVec_of_mulVec_eq (maps b v hv), injective.eq_iff, apply_ite (M *ᵥ ·), mulVec_zero]
theorem eq_zero_of_forall_trace_mul_applyFun [CharZero K]
    (orthogonal : ∀ φ : K →ₗ[ℚ] ℚ, (T * T.applyFun (φ ·)).trace = 0) : T = 0 := by
  obtain ⟨P, d, rfl⟩ := hT.exists_eq_conjDiagonal
  suffices d = 0 by simp [this]
  refine funext fun i ↦ (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ ↦ ?_
  have trace_eq : ∑ i, φ (d i) • d i = 0 := by
    have eq := orthogonal φ
    rw [applyFun_conjDiagonal, ← Up0547_map_mul, trace_conjDiagonal] at eq
    simpa [Rat.smul_def, mul_comm] using eq
  have sum_sq : ∑ i, φ (d i) * φ (d i) = 0 := by simpa using congrArg φ trace_eq
  exact (Finset.sum_mul_self_eq_zero_iff ..).1 sum_sq i (by simp)
theorem mem_adjoin_of_commute [IsAlgClosed K] (commute : Commute T M)
    (determines : ∀ μ : K, {a : K | ∃ v ≠ 0, T *ᵥ v = a • v ∧ M *ᵥ v = μ • v}.Subsingleton) :
    T ∈ Algebra.adjoin K {M} := by
  let V (a) := eigenspace T.mulVecLin a
  have maps (a) : Set.MapsTo M.mulVecLin (V a) (V a) :=
    mapsTo_genEigenspace_of_comm (commute.map toLinAlgEquiv') a 1
  let R (a) : Module.End K (V a) := M.mulVecLin.restrict (maps a)
  let p (a) := minpoly K (R a)
  have root {a μ : K} (zero : aeval μ (p a) = 0) : ∃ v ≠ 0, T *ᵥ v = a • v ∧ M *ᵥ v = μ • v := by
    obtain ⟨v, eigen⟩ := (hasEigenvalue_of_isRoot (by simpa using zero)).exists_hasEigenvector
    exact ⟨v, by simpa using eigen.2, mem_eigenspace_iff.1 v.2, congr($eigen.apply_eq_smul)⟩
  have coprime {a b} (ne : a ≠ b) : IsCoprime (Ideal.span {p a}) (Ideal.span {p b}) := by
    rw [Ideal.isCoprime_span_singleton_iff, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    by_contra! ⟨μ, zero, zero'⟩
    exact ne (determines μ (root zero) (root zero'))
  obtain ⟨q, congruent⟩ : ∃ q, ∀ a : spectrum K T, q - C a.1 ∈ Ideal.span {p a} :=
    Ideal.exists_forall_sub_mem_ideal (fun _ _ ne ↦ coprime (Subtype.coe_ne_coe.2 ne)) _
  suffices eq : T = aeval M q from eq ▸ aeval_mem_adjoin_singleton K M
  refine hT.ext fun a ha v eigen ↦ ?_
  have scalar : aeval (R a) q = algebraMap K _ a := by
    simpa [p, Ideal.mem_span_singleton, minpoly.dvd_iff, sub_eq_zero] using congruent ⟨a, ha⟩
  simpa [scalar, eigen, aeval_mulVecLin] using apply_aeval (T := (V a).subtype) (f := R a)
    (g := M.mulVecLin) (fun _ ↦ rfl) q ⟨v, mem_eigenspace_iff.2 eigen⟩
end Matrix.IsDiagonalizable
end
end

-- Lib.Field.Automorphism.Galois
section
alias portFixingSubgroup := fixingSubgroup
alias portMemFixingSubgroup := mem_fixingSubgroup_iff
open IntermediateField Module MulAction Polynomial
theorem Normal.exists_algEquiv_comp_eq (k : Type*) {E L : Type*} [Field k] [Field E] [Field L]
    [Algebra k E] [Normal k E] (ι ι' : E →+* L)
    (agree : ι'.comp (algebraMap k E) = ι.comp (algebraMap k E)) :
    ∃ τ : E ≃ₐ[k] E, ∀ x, ι (τ x) = ι' x := by
  algebraize [ι, ι.comp (algebraMap k E)]
  let φ : E →ₐ[k] L := ⟨ι', RingHom.congr_fun agree⟩
  exact ⟨φ.restrictNormal' E, φ.restrictNormal_commutes E⟩
theorem LinearIndependent.of_forall_relation_stable {K L M α ι : Type*} [Field K] [Field L]
    [Algebra K L] [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M] (D : α → L →+ L)
    (constants : ∀ c, (∀ a, D a c = D a 1 * c) → c ∈ Set.range (algebraMap K L)) {u : ι → M}
    (stable : ∀ a (s : Finset ι) (v : s → L), ∑ i, v i • u i = 0 → ∑ i, D a (v i) • u i = 0)
    (hu : LinearIndependent K u) : LinearIndependent L u := by
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ ?_
  have le_bot : (Fintype.linearCombination L fun i : s ↦ u i).ker ≤ ⊥ :=
    Submodule.le_of_stable_of_forall_algebraMap_comp_mem D constants (stable · s) fun v hv ↦ by
      have relation : ∑ i, v i • u i = 0 := by simpa [Fintype.linearCombination_apply] using hv
      simp [funext_iff, Fintype.linearIndependent_iff.1
        (hu.comp _ Subtype.val_injective) v relation]
  exact Fintype.linearIndependent_iff.2 fun v hv ↦ congrFun (le_bot hv)
variable {k F : Type*} [Field k] [Field F] [Algebra k F]
section Artin
variable {G ι : Type*} [Group G] [MulSemiringAction G F]
instance : Algebra.IsInvariant (FixedPoints.subfield G F) F G :=
  ⟨fun x fixed ↦ ⟨⟨x, fixed⟩, rfl⟩⟩
variable [Algebra.IsInvariant k F G]
theorem FixedPoints.linearIndependent_smul_pi {μ : Type*} {a : ι → μ → F}
    (independent : LinearIndependent k a) :
    LinearIndependent F fun i (p : G × μ) ↦ p.1 • a i p.2 := by
  have over_k : LinearIndependent k fun i (p : G × μ) ↦ p.1 • a i p.2 :=
    .of_comp (LinearMap.funLeft k F (Prod.mk 1)) (by simpa [Function.comp_def, LinearMap.funLeft])
  refine over_k.of_forall_relation_stable (DistribSMul.toAddMonoidHom F : G → F →+ F)
    (fun c fixed ↦ Algebra.IsInvariant.isInvariant c (by simpa using fixed))
    fun h s v relation ↦ funext fun p ↦ ?_
  simpa [Finset.smul_sum, smul_smul] using congr(h • $relation (h⁻¹ * p.1, p.2))
theorem FixedPoints.linearIndependent_smul {a : ι → F} (independent : LinearIndependent k a) :
    LinearIndependent F fun i (g : G) ↦ g • a i :=
  .of_comp (.funLeft F F Prod.fst)
    (linearIndependent_smul_pi (a := fun i (_ : Unit) ↦ a i) (.of_comp (.proj ()) independent))
namespace IntermediateField
variable [SMulCommClass G k F]
variable (G) in
theorem finrank_eq_index_fixingSubgroup (E : IntermediateField k F) :
    finrank k E = (portFixingSubgroup G (E : Set F)).index := by
  let O := orbit G ((↑) : E → F)
  have stabilizer_eq : portFixingSubgroup G (E : Set F) = stabilizer G ((↑) : E → F) :=
    Subgroup.ext fun _ ↦ funext_iff.symm
  have embeddings : O ⊆ Set.range ((↑) : (E →ₐ[k] F) → _) :=
    Set.range_subset_iff.2 fun g ↦ ⟨(MulSemiringAction.toAlgHom k F g).comp E.val, rfl⟩
  rw [stabilizer_eq, index_stabilizer]
  obtain finite | infinite := O.finite_or_infinite
  · have := finite.fintype
    have artin : Module.rank k E ≤ O.ncard := rank_le fun s independent ↦ by
      have functions : LinearIndependent F fun (a : s) (φ : O) ↦ φ.1 a :=
        .of_comp (LinearMap.funLeft F F (Set.rangeFactorization _))
          (FixedPoints.linearIndependent_smul (LinearIndependent.algebraMap_comp_iff.2 independent))
      simpa using functions.fintype_card_le_finrank
    have : Module.Finite k E := rank_lt_aleph0_iff.1 (artin.trans_lt Cardinal.natCast_lt_aleph0)
    refine (finrank_le_of_rank_le artin).antisymm ?_
    grw [Set.ncard_le_ncard embeddings, Set.ncard_range_of_injective DFunLike.coe_injective,
      card_algHom_le_finrank]
  · rw [infinite.ncard]
    exact finrank_of_not_finite fun _ ↦ infinite ((Set.finite_range _).subset embeddings)
theorem finrank_fixedPoints_dvd_index (H : Subgroup G) :
    finrank k (FixedPoints.intermediateField H : IntermediateField k F) ∣ H.index := by
  rw [finrank_eq_index_fixingSubgroup G]
  exact Subgroup.index_dvd_of_le fun h mem x ↦ x.2 ⟨h, mem⟩
theorem finrank_fixedPoints_le_index (H : Subgroup G) [H.FiniteIndex] :
    finrank k (FixedPoints.intermediateField H : IntermediateField k F) ≤ H.index :=
  Nat.le_of_dvd H.index_ne_zero_of_finite.bot_lt (finrank_fixedPoints_dvd_index H)
instance finiteDimensional_fixedPoints (H : Subgroup G) [H.FiniteIndex] :
    FiniteDimensional k (FixedPoints.intermediateField H : IntermediateField k F) :=
  .of_finrank_pos <|
    Nat.pos_of_dvd_of_pos (finrank_fixedPoints_dvd_index H) H.index_ne_zero_of_finite.bot_lt
variable (k G) in
theorem finrank_adjoin_eq_ncard_orbit (x : ι → F) :
    finrank k (adjoin k (Set.range x)) = (orbit G x).ncard := by
  rw [finrank_eq_index_fixingSubgroup G, ← index_stabilizer]
  congr 1
  ext g
  simp [portFixingSubgroup, portMemFixingSubgroup, forall_mem_adjoin_smul_eq_self_iff, funext_iff]
variable (k) in
theorem finrank_adjoin_le_card_of_forall_smul_mem {x : ι → F} {S : Finset (ι → F)}
    (mem : ∀ g : G, g • x ∈ S) :
    FiniteDimensional k (adjoin k (Set.range x)) ∧ finrank k (adjoin k (Set.range x)) ≤ S.card := by
  have subset : orbit G x ⊆ S := Set.range_subset_iff.2 mem
  refine ⟨.of_finrank_pos ?_, ?_⟩ <;> rw [finrank_adjoin_eq_ncard_orbit k G]
  · exact (Set.ncard_pos (S.finite_toSet.subset subset)).2 (nonempty_orbit x)
  · simpa using Set.ncard_le_ncard subset
end IntermediateField
end Artin
theorem AlgEquiv.finiteIndex_of_isOpen [Algebra.IsInvariant k F Gal(F/k)] {H : Subgroup Gal(F/k)}
    (isOpen : IsOpen (H : Set Gal(F/k))) : H.FiniteIndex := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff k F _).1 (isOpen.mem_nhds H.one_mem)
  have : E.fixingSubgroup.FiniteIndex :=
    ⟨(finrank_pos.trans_eq (E.finrank_eq_index_fixingSubgroup Gal(F/k))).ne'⟩
  exact Subgroup.finiteIndex_of_le le
theorem IntermediateField.fixingSubgroup_fixedField_of_isOpen [CharZero k] {H : Subgroup Gal(F/k)}
    (isOpen : IsOpen (H : Set Gal(F/k))) : (fixedField H).fixingSubgroup = H := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff k F _).1 (isOpen.mem_nhds H.one_mem)
  obtain ⟨a, generates : k⟮a⟯ = ⊤⟩ := Field.exists_primitive_element k E
  have integral : IsIntegral k a.1 := isIntegral_iff.1 (.of_finite k a)
  rw [← lift_top k E, ← generates, lift_adjoin_simple] at le
  refine ((le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl).antisymm' fun σ hσ ↦ ?_
  obtain ⟨h, eq : σ a = h.1 a⟩ := RingHom.exists_apply_eq_apply_smul (f := .id F) (f' := σ)
    (fun c fixed ↦ hσ ⟨c, fixed⟩) (integral.isAlgebraic.finite_orbit H)
  have fixes : ∀ x ∈ k⟮a.1⟯, (h.1⁻¹ * σ) • x = x :=
    (forall_mem_adjoin_smul_eq_self_iff k _).2 (by simpa using h.1.symm_apply_eq.2 eq)
  have quotient_mem : h.1⁻¹ * σ ∈ H := le fun x ↦ fixes x x.2
  simpa using H.mul_mem h.2 quotient_mem
end

-- Lib.Field.Adjoin
section
open IntermediateField Set
instance IntermediateField.isScalarTower_of_isScalarTower {k E L : Type*} [Field k] [Field E]
    [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    (C : IntermediateField E L) : IsScalarTower k C L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
theorem AlgHom.exists_comp_eq_of_forall_mem_range {R A B C : Type*} [CommRing R] [Ring A] [Ring B]
    [Ring C] [Algebra R A] [Algebra R B] [Algebra R C] {j : B →ₐ[R] C}
    (injective : Function.Injective j) (f : A →ₐ[R] C) (mem : ∀ a, f a ∈ j.range) :
    ∃ g : A →ₐ[R] B, ∀ a, j (g a) = f a :=
  let e := AlgEquiv.ofInjective j injective
  ⟨e.symm.toAlgHom.comp (f.codRestrict j.range mem),
    fun _ ↦ congrArg Subtype.val (e.apply_symm_apply _)⟩
theorem RingHom.exists_comp_eq_of_forall_mem_range {A B C : Type*} [Ring A] [Ring B] [Ring C]
    {j : B →+* C} (injective : Function.Injective j) (f : A →+* C) (mem : ∀ a, ∃ b, j b = f a) :
    ∃ g : A →+* B, ∀ a, j (g a) = f a :=
  have ⟨g, hg⟩ := j.toIntAlgHom.exists_comp_eq_of_forall_mem_range injective f.toIntAlgHom mem
  ⟨g, hg⟩
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
theorem IntermediateField.adjoin_eq_top_iff_image_val {E : IntermediateField k K} {S : Set E} :
    adjoin k S = ⊤ ↔ adjoin k (Subtype.val '' S) = E := by
  rw [← lift_inj, lift_adjoin, lift_top]
variable (k) in
theorem IntermediateField.adjoin_preimage_val_eq_top (S : Set K) :
    adjoin k (Subtype.val ⁻¹' S : Set (adjoin k S)) = ⊤ := by
  rw [adjoin_eq_top_iff_image_val, image_preimage_eq_of_subset (by simp)]
theorem Algebra.EssFiniteType.of_adjoin_eq_top {S : Set K} (finite : S.Finite)
    (top : IntermediateField.adjoin k S = ⊤) : EssFiniteType k K :=
  fg_top_iff.1 (top ▸ fg_adjoin_of_finite finite)
variable (k) in
theorem IntermediateField.adjoin_range_coord_eq_top {τ : Type*} (x : τ → K) :
    adjoin k (range fun i ↦
      (⟨x i, subset_adjoin k _ (mem_range_self i)⟩ : adjoin k (range x))) = ⊤ := by
  rw [adjoin_eq_top_iff_image_val, ← range_comp]
  rfl
variable (k) in
theorem IntermediateField.adjoin_gen_eq_top (s : K) : k⟮AdjoinSimple.gen k s⟯ = ⊤ := by
  simp [adjoin_eq_top_iff_image_val]
theorem Module.Basis.adjoin_range_eq_top {ι : Type*} (b : Basis ι k K) : adjoin k (range b) = ⊤ :=
  top_unique fun a _ ↦ algebra_adjoin_le_adjoin k _ (Algebra.span_le_adjoin k _ (b.mem_span a))
theorem IntermediateField.map_mem_of_adjoin_eq_top {L : Type*} [Field L] {s : Set K}
    (top : adjoin k s = ⊤) (f : K →+* L) {S : Subfield L}
    (constants : ∀ c, f (algebraMap k K c) ∈ S) (generators : ∀ a ∈ s, f a ∈ S) (a : K) : f a ∈ S :=
  adjoin_le_subfield k s (K := S.comap f) (range_subset_iff.mpr constants) generators
    (top.ge mem_top)
theorem IntermediateField.algHom_ext_of_adjoin_eq_top {L : Type*} [Field L] [Algebra k L]
    {s : Set K} (top : adjoin k s = ⊤) {f g : K →ₐ[k] L} (agree : ∀ a ∈ s, f a = g a) : f = g :=
  AlgHom.ext <| map_mem_of_adjoin_eq_top top (.id K) (S := f.toRingHom.eqLocusField g) (by simp)
    agree
theorem IntermediateField.adjoin_simple_inv (f : K) : k⟮f⁻¹⟯ = k⟮f⟯ :=
  eq_of_forall_ge_iff fun F ↦ by simp only [adjoin_simple_le_iff, inv_mem_iff]
theorem IntermediateField.adjoin_simple_sub_algebraMap (f : K) (a : k) :
    k⟮f - algebraMap k K a⟯ = k⟮f⟯ := by
  rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]
theorem IntermediateField.isAlgebraic_of_le {E F : IntermediateField k K} (le : E ≤ F)
    [Algebra.IsAlgebraic E K] : Algebra.IsAlgebraic F K :=
  ⟨fun a ↦ IsAlgebraic.tower_top_of_subalgebra_le (A := E.toSubalgebra) (B := F.toSubalgebra) le
    (Algebra.IsAlgebraic.isAlgebraic (R := E) a)⟩
section Degree
open Module
theorem IntermediateField.natDegree_minpoly_le_finrank {E : IntermediateField k K}
    [FiniteDimensional k E] {a : K} (ha : a ∈ E) : (minpoly k a).natDegree ≤ finrank k E := by
  simpa only [minpoly_eq] using minpoly.natDegree_le (A := k) (⟨a, ha⟩ : E)
variable (k) in
theorem NumberField.exists_intermediateField_subset [NumberField k] [Algebra.IsAlgebraic k K]
    {B : Set K} (finite : B.Finite) : ∃ E : IntermediateField k K, NumberField E ∧ B ⊆ E := by
  have := finite.to_subtype
  exact ⟨adjoin k B, .of_module_finite k _, subset_adjoin k B⟩
theorem IntermediateField.isAlgebraic_of_finiteDimensional (E : IntermediateField k K)
    [FiniteDimensional k E] {a : K} (ha : a ∈ E) : IsAlgebraic k a :=
  (isAlgebraic_iff (x := ⟨a, ha⟩)).1 (.of_finite ..)
theorem IntermediateField.finrank_iSup_le_pow {ι : Type*} [Fintype ι]
    {F : ι → IntermediateField k K} {n : ℕ} (degree : ∀ i, finrank k (F i) ≤ n) :
    finrank k ↥(⨆ i, F i) ≤ n ^ Fintype.card ι := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact IntermediateField.finrank_bot.le
  | cons i s hi ih => grw [Finset.sup_cons, Finset.card_cons, pow_succ', finrank_sup_le, ih, degree]
theorem IntermediateField.finrank_normalClosure_le (L : Type*) [Field L] [Algebra k L]
    [FiniteDimensional k K] : finrank k (normalClosure k K L) ≤ finrank k K ^ finrank k K := by
  have conjugate (f : K →ₐ[k] L) : finrank k f.fieldRange ≤ finrank k K :=
    f.toLinearMap.finrank_range_le
  grw [normalClosure_def, finrank_iSup_le_pow conjugate, Fintype.card_eq_nat_card,
    card_algHom_le_finrank]
  exact finrank_pos
variable (k) in
theorem IntermediateField.finrank_adjoin_range_le_mul_pow_self {F ι : Type*} [Field F] [Algebra F K]
    [IsGalois F K] [Algebra k F] [IsScalarTower k F K] [FiniteDimensional k F] [Fintype ι]
    {b : ι → K} (stable : ∀ (γ : Gal(K/F)) i, γ (b i) ∈ range b) :
    finrank k (adjoin k (range b)) ≤ finrank k F * Fintype.card ι ^ Fintype.card ι := by
  classical
  have mem (γ : Gal(K/F)) : γ • b ∈ Fintype.piFinset fun _ ↦ Finset.univ.image b := by
    simpa using stable γ
  obtain ⟨finite, relative_le⟩ := finrank_adjoin_le_card_of_forall_smul_mem F mem
  set E := adjoin F (range b)
  have : FiniteDimensional k (E.restrictScalars k) := .trans k F E
  calc finrank k (adjoin k (range b)) ≤ finrank k (E.restrictScalars k) :=
        finrank_le_of_le_right (adjoin_le_iff.2 (subset_adjoin F _))
    _ = finrank k F * finrank F E := (finrank_mul_finrank k F E).symm
    _ ≤ _ := by
        grw [relative_le, Fintype.card_piFinset, Finset.prod_const, Finset.card_image_le,
          Finset.card_univ]
theorem IntermediateField.exists_primitive_element_coeff_le_finrank {ι : Type*} [CharZero k]
    [Fintype ι] {x : ι → K} {L : IntermediateField k K} [FiniteDimensional k L]
    (generates : adjoin k (range x) = L) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ finrank k L) ∧ k⟮∑ i, c i * x i⟯ = L := by
  classical
  subst generates
  set L := adjoin k (range x)
  let y (i) : L := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  let Ω := AlgebraicClosure k
  let φ : L →ₐ[k] Ω := IsAlgClosed.lift
  have few : (Finset.univ.erase φ).card ≤ finrank k L := by
    grw [Finset.card_erase_le, Finset.card_univ, AlgHom.card]
  have differ (ψ) (hψ : ψ ∈ Finset.univ.erase φ) : ∃ i, φ (y i) - ψ (y i) ≠ 0 := by
    by_contra! agree
    exact Finset.ne_of_mem_erase hψ <| adjoin_algHom_ext k fun _ ⟨i, eq⟩ ↦
      eq ▸ (sub_eq_zero.1 (agree i)).symm
  obtain ⟨c, le, avoids⟩ := Finset.exists_nat_sum_mul_ne_zero _ _ differ
  have separates (ψ : L →ₐ[k] Ω) (agree : φ (∑ i, c i * y i) = ψ (∑ i, c i * y i)) : φ = ψ := by
    by_contra ne
    exact avoids ψ (by simpa using Ne.symm ne) (by simpa [mul_sub, sub_eq_zero] using agree)
  have primitive : k⟮∑ i, c i * y i⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval k Ω
    (fun _ ↦ IsAlgClosed.splits _) _ φ).2 separates
  exact ⟨c, fun i ↦ (le i).trans few,
    by simpa [y] using adjoin_eq_top_iff_image_val.1 primitive⟩
end Degree
section FractionRing
variable {O : Type*} [CommRing O] [Algebra O k] [IsFractionRing O k] [Algebra O K]
  [IsScalarTower O k K] {S : Set K}
variable (O) in
theorem IsFractionRing.of_adjoin_eq_top {A : Type*} [CommRing A] [Algebra O A] [Algebra A K]
    [IsScalarTower O A K] [FaithfulSMul A K] (top : adjoin k S = ⊤)
    (subset : S ⊆ range (algebraMap A K)) : IsFractionRing A K := by
  let E := Subfield.closure ((algebraMap A K).range : Set K)
  have base (a : O) : algebraMap O K a ∈ E :=
    Subfield.subset_closure ⟨_, (IsScalarTower.algebraMap_apply ..).symm⟩
  have constants (c : k) : algebraMap k K c ∈ E := by
    obtain ⟨a, b, -, rfl⟩ := div_surjective (A := O) c
    simpa [← IsScalarTower.algebraMap_apply] using div_mem (base a) (base b)
  have mem (z) : z ∈ E :=
    map_mem_of_adjoin_eq_top top (.id K) constants (subset.trans Subfield.subset_closure) z
  exact .of_field A K
    (by simpa [E, Subfield.mem_closure_iff, -RingHom.coe_range, eq_comm] using mem)
theorem Subalgebra.isFractionRing_of_adjoin_eq_top {R : Subalgebra O K} (top : adjoin k S = ⊤)
    (subset : S ⊆ R) : IsFractionRing R K :=
  .of_adjoin_eq_top O top fun a ha ↦ ⟨⟨a, subset ha⟩, rfl⟩
local instance : Algebra (Algebra.adjoin O S) (adjoin k S) :=
  (Subalgebra.inclusion (T := (adjoin k S).toSubalgebra.restrictScalars O)
    (Algebra.adjoin_le (subset_adjoin k S))).toAlgebra
local instance : IsScalarTower (Algebra.adjoin O S) (adjoin k S) K := .of_algebraMap_eq' rfl
local instance : IsFractionRing (Algebra.adjoin O S) (adjoin k S) :=
  have : IsScalarTower O (Algebra.adjoin O S) (adjoin k S) := .of_algebraMap_eq' rfl
  have := FaithfulSMul.tower_bot (Algebra.adjoin O S) (adjoin k S) K
  .of_adjoin_eq_top O (adjoin_preimage_val_eq_top k S)
    fun a ha ↦ ⟨⟨a, Algebra.subset_adjoin ha⟩, rfl⟩
theorem IsIntegrallyClosed.mem_adjoin_of_isIntegral
    (normal : IsIntegrallyClosed (Algebra.adjoin O S)) {y : K} (mem : y ∈ adjoin k S)
    (integral : IsIntegral (Algebra.adjoin O S) y) : y ∈ Algebra.adjoin O S := by
  lift y to adjoin k S using mem
  obtain ⟨a, rfl⟩ := algebraMap_eq_of_integral ((isIntegral_algebraMap_iff (x := y)).1 integral)
  exact a.2
theorem AlgebraicIndependent.exists_aeval_eq_of_isIntegral {ι : Type*} {x : ι → K} {a : K}
    [IsIntegrallyClosed (MvPolynomial ι O)] (independent : AlgebraicIndependent k x)
    (integral : IsIntegral (Algebra.adjoin O (range x)) a) (mem : a ∈ adjoin k (range x)) :
    ∃ P : MvPolynomial ι O, MvPolynomial.aeval x P = a := by
  have normal : IsIntegrallyClosed (Algebra.adjoin O (range x)) := .of_equiv
    (independent.restrictScalars (IsFractionRing.injective O k)).aevalEquiv.toRingEquiv
  exact (Algebra.adjoin_range_eq_range_aeval O x).le (normal.mem_adjoin_of_isIntegral mem integral)
variable (k) in
theorem Algebra.finiteType_integralClosure_adjoin [IsNoetherianRing O] [Finite S]
    [IsIntegrallyClosed (adjoin O S)] [FiniteDimensional (IntermediateField.adjoin k S) K]
    [Algebra.IsSeparable (IntermediateField.adjoin k S) K] :
    FiniteType O (integralClosure (adjoin O S) K) := by
  let A := adjoin O S
  have := FiniteType.isNoetherianRing O A
  have := IsScalarTower.subalgebra' A K K (integralClosure A K)
  have finite : Module.Finite A (integralClosure A K) :=
    IsIntegralClosure.finite A (IntermediateField.adjoin k S) K _
  exact .trans (S := A) inferInstance finite.finiteType
open MvPolynomial in
theorem IntermediateField.exists_aeval_ne_zero_eq_div {ι : Type*} {x : ι → K} {a : K}
    (ha : a ∈ adjoin k (range x)) :
    ∃ p q : MvPolynomial ι k, aeval x q ≠ 0 ∧ a = aeval x p / aeval x q := by
  obtain ⟨p, q, eq⟩ := (mem_adjoin_range_iff k x a).1 ha
  by_cases zero : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [eq, zero]⟩
  · exact ⟨p, q, zero, eq⟩
open scoped algebraAdjoinAdjoin in
theorem IntermediateField.exists_mul_mem_algebraAdjoin {T : Set (adjoin k S)} (finite : T.Finite) :
    ∃ θ ∈ Algebra.adjoin k S, θ ≠ 0 ∧ ∀ s ∈ T, θ * s ∈ Algebra.adjoin k S := by
  obtain ⟨⟨θ, ne⟩, cleared⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Algebra.adjoin k S)) finite.toFinset
  refine ⟨θ, θ.2, by simpa using ne, fun s hs ↦ ?_⟩
  obtain ⟨b, eq⟩ := cleared s (finite.mem_toFinset.2 hs)
  exact mem_of_eq_of_mem congr(($eq.symm : K)) b.2
end FractionRing
section Compositum
variable {F L : Type*} [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L] {j : K →ₐ[k] L}
theorem IntermediateField.adjoin_image_adjoin (j : K →ₐ[k] L) (S : Set K) :
    adjoin F (j '' adjoin k S) = adjoin F (j '' S) := by
  rw [← coe_map, adjoin_map, adjoin_adjoin_right]
theorem Submodule.span_image_span (j : K →ₐ[k] L) (S : Set K) :
    span F (j '' span k S) = span F (j '' S) := by
  rw [← j.coe_toLinearMap, ← map_coe, map_span, span_span_of_tower]
theorem IntermediateField.adjoin_image_of_adjoin_eq_top (j : K →ₐ[k] L) {S : Set K}
    (top : adjoin k S = ⊤) : adjoin F (j '' S) = adjoin F (range j) := by
  rw [← adjoin_image_adjoin, top, coe_top, image_univ]
theorem IntermediateField.adjoin_range_comp_of_adjoin_eq_top {ι : Type*} (j : K →ₐ[k] L) {x : ι → K}
    (hx : adjoin k (range x) = ⊤) : adjoin F (range (j ∘ x)) = adjoin F (range j) := by
  rw [range_comp, adjoin_image_of_adjoin_eq_top j hx]
theorem Algebra.EssFiniteType.of_adjoin_range_eq_top (fg : EssFiniteType k K)
    (top : IntermediateField.adjoin F (range j) = ⊤) : EssFiniteType F L :=
  have ⟨T, hT⟩ := fg_top k K
  .of_adjoin_eq_top (T.finite_toSet.image j) ((adjoin_image_of_adjoin_eq_top j hT).trans top)
theorem IntermediateField.exists_algHom_of_adjoin_range_eq {E : IntermediateField F L}
    (hE : adjoin F (range j) = E) :
    ∃ j' : K →ₐ[k] E, adjoin F (range j') = ⊤ ∧ ∀ a, (j' a : L) = j a := by
  refine ⟨j.codRestrict (E.toSubalgebra.restrictScalars k) fun a ↦
    hE.le (subset_adjoin F _ ⟨a, rfl⟩), ?_, fun _ ↦ rfl⟩
  rw [adjoin_eq_top_iff_image_val, ← range_comp]
  exact hE
end Compositum
theorem IntermediateField.adjoin_image_union_eq_top {L : Type*} [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] {S : Set K} {T : Set L} (hS : adjoin k S = ⊤)
    (hT : adjoin K T = ⊤) : adjoin k (algebraMap K L '' S ∪ T) = ⊤ := by
  have base : adjoin k (algebraMap K L '' S) = adjoin k (range (algebraMap K L)) :=
    adjoin_image_of_adjoin_eq_top (IsScalarTower.toAlgHom k K L) hS
  rw [adjoin_union, base, ← adjoin_union]
  exact top_unique fun _ _ ↦ Subfield.closure_mono subset_union_right (hT.ge mem_top)
theorem IntermediateField.adjoin_range_algebraMap_comm {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Algebra K L] (gen : adjoin F (range (algebraMap K L)) = ⊤) :
    adjoin K (range (algebraMap F L)) = ⊤ :=
  toSubfield_injective <| by simpa [adjoin_toSubfield, union_comm] using congr(($gen).toSubfield)
theorem IsAlgebraic.of_mem {A σ : Type*} [CommRing A] [Nontrivial A] [SetLike σ A]
    [SubringClass σ A] {S : σ} {a : A} (ha : a ∈ S) : IsAlgebraic S a :=
  isAlgebraic_algebraMap (⟨a, ha⟩ : S)
theorem IsAlgebraic.of_isAlgebraic_adjoin {R F A : Type*} [CommRing R] [CommRing F] [IsDomain F]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra F A] {a : A} {Y : Set A}
    (ha : IsAlgebraic (Algebra.adjoin R Y) a) (hR : ∀ r : R, IsAlgebraic F (algebraMap R A r))
    (hY : ∀ y ∈ Y, IsAlgebraic F y) : IsAlgebraic F a := by
  let E := Subalgebra.algebraicClosure F A
  let E' : Subalgebra R A := { E with algebraMap_mem' := hR }
  have over_E : IsAlgebraic E a := ha.tower_top_of_subalgebra_le (B := E') (Algebra.adjoin_le hY)
  exact over_E.restrictScalars F
section Field
variable {s : Set K} {a : K}
variable (k) in
theorem IntermediateField.isAlgebraic_adjoin_of_mem (ha : a ∈ s) : IsAlgebraic (adjoin k s) a :=
  .of_mem (subset_adjoin k s ha)
theorem IsAlgebraic.of_intermediateField_adjoin {E : Type*} [CommRing E] [IsDomain E] [Algebra k E]
    [Algebra E K] [IsScalarTower k E K] (ha : IsAlgebraic (adjoin k s) a)
    (hs : ∀ b ∈ s, IsAlgebraic E b) : IsAlgebraic E a :=
  (isAlgebraic_adjoin_iff.1 ha).of_isAlgebraic_adjoin
    (fun c ↦ (isAlgebraic_algebraMap c).extendScalars (algebraMap k E).injective) hs
theorem Algebra.isAlgebraic_adjoin_of_adjoin_eq_top (top : IntermediateField.adjoin k s = ⊤) :
    Algebra.IsAlgebraic (adjoin k s) K :=
  isAlgebraic_adjoin_iff_top.1 ⟨fun _ ↦ .of_mem (top.ge mem_top)⟩
theorem Subalgebra.isAlgebraic_of_adjoin_eq_top (B : Subalgebra k K)
    (gen : IntermediateField.adjoin k s = ⊤) (alg : ∀ a ∈ s, IsAlgebraic B a) :
    Algebra.IsAlgebraic B K :=
  ⟨fun _ ↦ (IsAlgebraic.of_mem (gen.ge mem_top)).of_intermediateField_adjoin alg⟩
end Field
theorem IsAlgebraic.algHom_of_forall_mem {L F K B : Type*} [Field L] [Field F] [Algebra L F]
    [CommRing K] [CommRing B] [Nontrivial B] [Algebra L K] [Algebra L B] [Algebra K B]
    [IsScalarTower L K B] {s : Set F} {a : F} (ha : IsAlgebraic (Algebra.adjoin L s) a)
    (χ : F →ₐ[L] B) (S : Subalgebra K B) (mem : ∀ b ∈ s, χ b ∈ S) : IsAlgebraic S (χ a) :=
  have le : Algebra.adjoin L s ≤ (S.restrictScalars L).comap χ := Algebra.adjoin_le mem
  ha.ringHom_of_comp_eq (χ.toRingHom.restrict _ S le) χ.toRingHom
    (fun _ _ eq ↦ Subtype.ext (χ.injective congr($eq))) rfl
theorem IsAlgebraic.adjoin_restrictScalars (R : Type*) {K S : Type*} [CommRing R] [CommRing K]
    [CommRing S] [IsDomain S] [Algebra R K] [Algebra K S] [Algebra R S] [IsScalarTower R K S]
    [FaithfulSMul R S] [Algebra.IsAlgebraic R K] {s : Set S} {x : S}
    (hx : IsAlgebraic (Algebra.adjoin K s) x) : IsAlgebraic (Algebra.adjoin R s) x := by
  refine hx.of_isAlgebraic_adjoin (fun a ↦ ?_) fun _ hy ↦ .of_mem (Algebra.subset_adjoin hy)
  have over_R : IsAlgebraic R (algebraMap K S a) := (Algebra.IsAlgebraic.isAlgebraic a).algebraMap
  have := FaithfulSMul.tower_bot R (Algebra.adjoin R s) S
  exact over_R.extendScalars (FaithfulSMul.algebraMap_injective R _)
end

-- Lib.Field.FiniteExtension.TraceDual
section
theorem Module.Basis.sum_apply_mul_apply_traceDual {L Ω ι : Type*} [Field L] [NumberField L]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [DecidableEq (L →+* Ω)] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ L) (σ τ : L →+* Ω) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  let A : Matrix ι (L →ₐ[ℚ] Ω) Ω := .of fun i τ ↦ τ (b.traceDual i)
  let B : Matrix (L →ₐ[ℚ] Ω) ι Ω := .of fun σ i ↦ σ (b i)
  have traces : A * B = 1 := Matrix.ext fun i j ↦ by
    simp [A, B, Matrix.mul_apply, ← map_mul, ← trace_eq_sum_embeddings, b.trace_traceDual_mul,
      Matrix.one_apply, eq_comm]
  have square : Fintype.card ι = Fintype.card (L →ₐ[ℚ] Ω) := by
    rw [AlgHom.card, finrank_eq_card_basis b]
  have inverse : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ square).1 traces
  simpa [A, B, Matrix.mul_apply, Matrix.one_apply, DFunLike.ext_iff] using
    congr($inverse σ.toRatAlgHom τ.toRatAlgHom)
end

-- Lib.LinearAlgebra.Congruence.Minkowski
section
theorem Int.eq_of_bounded_of_increments_eq {y : ℕ → ℤ} {d : ℤ} (step : ∀ n, y (n + 1) - y n = d)
    {b : ℕ} (le : ∀ n, (y n).natAbs ≤ b) (n : ℕ) : y n = y 0 := by
  have progression (n : ℕ) : y n - y 0 = n * d := by
    simp [← Finset.sum_range_sub y n, step]
  have zero : y (2 * b + 1) - y 0 = 0 := by
    refine eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, progression _⟩ ?_
    grw [natAbs_sub_le, le, le]
    omega
  rw [progression, mul_eq_zero_iff_left (by omega)] at zero
  simpa [zero, sub_eq_zero] using progression n
namespace Matrix
variable {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ] [CommRing R] {M : ℕ}
theorem eq_of_finite_orbit [Fintype ι] [Fintype κ] [Module.IsTorsionFree ℤ R] (hM : 3 ≤ M)
    (reduce : R →+* ZMod M) {A : Matrix ι ι R} {B : Matrix κ κ R} (hA : A.map reduce = 1)
    (hB : B.map reduce = 1) {X : ℕ → Matrix ι κ ℤ} (finite : (Set.range X).Finite)
    (orbit : ∀ n, A * (X n).map ((↑) : ℤ → R) = (X (n + 1)).map ((↑) : ℤ → R) * B) (n : ℕ) :
    X n = X 0 := by
  ext i j
  obtain ⟨b, bound⟩ := (finite.image fun Y ↦ (Y i j).natAbs).bddAbove
  replace bound (n) : (X n i j).natAbs ≤ b := bound ⟨_, ⟨n, rfl⟩, rfl⟩
  clear finite
  induction b generalizing X n with
  | zero => grind
  | succ b ih =>
  have congruent (n) : ∃ D, X (n + 1) - X n = (M : ℤ) • D := map_zmod_eq_iff.1 <| by
    simpa [Matrix.map_mul, hA, hB, Function.comp_def] using (have eqStep1 := orbit n; congr((($eqStep1)).map reduce))
  choose D step using congruent
  let e : Matrix ι κ ℤ →+ Matrix ι κ R := (Int.castAddHom R).mapMatrix
  replace orbit (n) : A * e (X n) = e (X (n + 1)) * B := orbit n
  have multiple (n) : (M : ℤ) • (A * e (D n)) = (M : ℤ) • (e (D (n + 1)) * B) := by
    simp only [← Matrix.mul_smul A, ← Matrix.smul_mul _ _ B, ← map_zsmul, ← step, map_sub,
      Matrix.mul_sub, Matrix.sub_mul, orbit]
  replace step (n) : X (n + 1) i j - X n i j = M * D n i j := (have eqStep1 := step n; congr(($eqStep1) i j))
  have smaller (n) : (D n i j).natAbs ≤ b := by
    have third : 3 * (D n i j).natAbs ≤ (X (n + 1) i j - X n i j).natAbs := by
      grw [step, Int.natAbs_mul, Int.natAbs_natCast, hM]
    grind [bound n, bound (n + 1)]
  have constant (n) : D n i j = D 0 i j :=
    ih (fun n ↦ smul_right_injective _ (by omega) (multiple n)) n smaller
  exact Int.eq_of_bounded_of_increments_eq (fun n ↦ by rw [step, constant]) bound n
end Matrix
end

-- Definitions.Curve.Basic
section
abbrev sourceTypeUp0002.{u} {α : Sort u} (_ : α) : Sort u := α
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain
noncomputable section
def Curve.formsOn (k : Type*) {K : Type*} [Field k] [Field K] [Algebra k K] (A : Set K) :
    Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}
structure SmoothCurve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]
namespace SmoothCurve
instance srcUp00021 : sourceTypeUp0002 (@smooth) := @smooth
instance srcUp00022 : sourceTypeUp0002 (@proper) := @proper
instance srcUp00023 : sourceTypeUp0002 (@integral) := @integral
variable {F : Type} [Field F] (C : SmoothCurve F)
instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
abbrev field : Type := C.X.functionField
instance : Algebra F C.field := (Scheme.constants C.hom).toAlgebra
def forms : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, Curve.formsOn F (Scheme.localRing x)
def genus : ℕ := finrank F C.forms
def Point : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}
def Point.centre {C : SmoothCurve F} (x : C.Point) : C.X := x.1 (IsLocalRing.closedPoint F)
variable {C} in
def IsBaseChange {E : Type} [Field E] [Algebra F E] {C' : SmoothCurve E} (p : C'.X ⟶ C.X) : Prop :=
  IsPullback p C'.hom C.hom (Spec.map (CommRingCat.ofHom (algebraMap F E)))
def HasGoodReduction (O : ValuationSubring F) : Prop :=
  ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
    Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))
def IsGoodOutside {F : Type} [Field F] [NumberField F] (C : SmoothCurve F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) : Prop :=
  ∀ l ∉ S, C.HasGoodReduction (l.valuation F).valuationSubring
end SmoothCurve
end
end

-- Lib.Polynomial.Derivative.Jacobian
alias Up0634_funext_iff := funext_iff
section
namespace MvPolynomial
variable {R F ι κ : Type*} [CommRing R] [Field F] [Algebra R F] [Fintype ι]
noncomputable def zariskiTangentSpace (S : Set (MvPolynomial ι R)) (x : ι → F) :
    Submodule F (ι → F) where
  carrier := {u | ∀ P ∈ S, aeval x P = 0 → derivAlong x u P = 0}; add_mem' := by simp +contextual
  zero_mem' := by simp
  smul_mem' := by simp +contextual
theorem zariskiTangentSpace_range {ρ : κ → MvPolynomial ι R} {x : ι → F}
    (zero : ∀ i, aeval x (ρ i) = 0) : zariskiTangentSpace (.range ρ) x =
      ((Derivation.jacobian pderiv ρ).map (aeval x)).mulVecLin.ker := by
  ext u
  simp [zariskiTangentSpace, zero, Up0634_funext_iff, Matrix.mulVec, dotProduct, derivAlong_apply,
    mul_comm]
end MvPolynomial
end
