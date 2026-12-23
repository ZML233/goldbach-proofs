import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M069

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.LinearAlgebra.Small.Span
section
open Matrix
namespace Submodule
variable {ι κ : Type*}
instance [Finite ι] : Countable (Submodule ℚ (ι → ℚ)) :=
  Function.Surjective.countable (f := fun t : Finset (ι → ℚ) ↦ .span ℚ t) IsNoetherian.noetherian
def SpanSizeLE {K : Type*} [Field K] (U : Submodule K (ι → K)) (X : ℕ) : Prop :=
  U.IsSpannedBy fun x ↦ ∃ a : ι → ℤ, x = (↑) ∘ a ∧ ∀ i, (a i).natAbs ≤ X
variable {U V : Submodule ℚ (ι → ℚ)} {X Y : ℕ} {σ : GrowthScale} {s : ℕ}
theorem spanSizeLE_span_singleton {a : ι → ℤ} (small : ∀ i, (a i).natAbs ≤ X) :
    (ℚ ∙ ((↑) ∘ a : ι → ℚ)).SpanSizeLE X :=
  IsSpannedBy.span fun _ eq ↦ ⟨a, eq, small⟩
theorem spanSizeLE_span_of_nsmul {S : Set (ι → ℚ)}
    (small : ∀ x ∈ S, ∃ d > 0, ∃ a : ι → ℤ, (↑) ∘ a = d • x ∧ ∀ i, (a i).natAbs ≤ X) :
    (span ℚ S).SpanSizeLE X := by
  refine span_le.2 fun x hx ↦ ?_
  obtain ⟨d, pos, a, eq, a_le⟩ := small x hx
  rw [SetLike.mem_coe, ← smul_mem_iff _ (s := (d : ℚ)) (by positivity), Nat.cast_smul_eq_nsmul]
  exact subset_span ⟨nsmul_mem (subset_span hx) d, a, eq.symm, a_le⟩
theorem SpanSizeLE.exists_eq_span (hU : U.SpanSizeLE X) :
    ∃ S : Set (ι → ℤ), (∀ a ∈ S, ∀ i, (a i).natAbs ≤ X) ∧
      U = span ℚ ((fun a => ((↑) ∘ a : ι → ℚ)) '' S) := by
  refine ⟨{a | (↑) ∘ a ∈ U ∧ ∀ i, (a i).natAbs ≤ X}, fun _ ↦ And.right, le_antisymm ?_ ?_⟩
  · refine hU.trans (span_mono ?_)
    rintro _ ⟨mem, a, rfl, small⟩
    exact ⟨a, ⟨mem, small⟩, rfl⟩
  · exact span_le.2 (Set.forall_mem_image.2 fun _ ↦ And.left)
theorem SpanSizeLE.mono (hU : U.SpanSizeLE X) (le : X ≤ Y) : U.SpanSizeLE Y :=
  IsSpannedBy.mono hU fun _ ⟨a, eq, small⟩ ↦ ⟨a, eq, fun i ↦ (small i).trans le⟩
theorem SpanSizeLE.sup (hU : U.SpanSizeLE X) (hV : V.SpanSizeLE X) :
    (U ⊔ V).SpanSizeLE X :=
  IsSpannedBy.sup hU hV
theorem spanSizeLE_bot : (⊥ : Submodule ℚ (ι → ℚ)).SpanSizeLE X := bot_le
theorem SpanSizeLE.map_of_forall (hU : U.SpanSizeLE X) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
    (small : ∀ a : ι → ℤ, (∀ i, (a i).natAbs ≤ X) →
      ∃ c : κ → ℤ, f ((↑) ∘ a) = (↑) ∘ c ∧ ∀ k, (c k).natAbs ≤ Y) :
    (U.map f).SpanSizeLE Y :=
  IsSpannedBy.map hU f fun _ ⟨a, eq, ha⟩ ↦ eq ▸ small a ha
theorem SpanSizeLE.map_funLeft (hU : U.SpanSizeLE X) (e : κ → ι) :
    (U.map (LinearMap.funLeft ℚ ℚ e)).SpanSizeLE X :=
  hU.map_of_forall _ fun a small ↦ ⟨a ∘ e, rfl, fun k ↦ small (e k)⟩
theorem SpanSizeLE.sum {μ : Type*} {V : Submodule ℚ (κ → ℚ)} (hU : U.SpanSizeLE X)
    (hV : V.SpanSizeLE X) (e : ι ⊕ κ ≃ μ := by exact .refl _) :
    (U.comap (.funLeft ℚ ℚ (e ∘ .inl)) ⊓ V.comap (.funLeft ℚ ℚ (e ∘ .inr))).SpanSizeLE X := by
  let f := (LinearEquiv.funCongrLeft ℚ ℚ e ≪≫ₗ .sumArrowLequivProdArrow ..).symm.toLinearMap
  have left : (U.map (f ∘ₗ .inl ..)).SpanSizeLE X := hU.map_of_forall _ fun a small ↦
    ⟨Sum.elim a 0 ∘ e.symm, by simp [f, funext_iff, e.surjective.forall, small]⟩
  have right : (V.map (f ∘ₗ .inr ..)).SpanSizeLE X := hV.map_of_forall _ fun a small ↦
    ⟨Sum.elim 0 a ∘ e.symm, by simp [f, funext_iff, e.surjective.forall, small]⟩
  have sup_eq := calc U.map (f ∘ₗ .inl ..) ⊔ V.map (f ∘ₗ .inr ..)
    _ = (U.prod V).map f := by rw [LinearMap.prod_eq_sup_map, map_sup, map_comp, map_comp]
    _ = U.comap (.funLeft ℚ ℚ (e ∘ .inl)) ⊓ V.comap (.funLeft ℚ ℚ (e ∘ .inr)) :=
      map_equiv_eq_comap_symm ..
  exact sup_eq ▸ left.sup right
theorem SpanSizeLE.map₂ (hU : U.SpanSizeLE X) (f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) →ₗ[ℚ] κ → ℚ)
    (small : ∀ a b : ι → ℤ, (∀ i, (a i).natAbs ≤ X) → (∀ j, (b j).natAbs ≤ X) →
      ∃ c : κ → ℤ, f ((↑) ∘ a) ((↑) ∘ b) = (↑) ∘ c ∧ ∀ k, (c k).natAbs ≤ Y) :
    (Submodule.map₂ f U U).SpanSizeLE Y := by
  obtain ⟨S, S_small, rfl⟩ := hU.exists_eq_span
  rw [map₂_span_span, Set.image2_image_left, Set.image2_image_right]
  exact IsSpannedBy.span <| Set.forall_mem_image2.2 fun a ha b hb ↦
    small a b (S_small a ha) (S_small b hb)
variable [Fintype ι]
theorem spanSizeLE_pi_bot (T : Set ι) (one_le : 1 ≤ X := by (first | assumption | exact GrowthScale.one_le _ _ | omega)) :
    (pi T fun _ ↦ (⊥ : Submodule ℚ ℚ)).SpanSizeLE X := by
  convert_to (Pi.spanSubset ℚ Tᶜ).SpanSizeLE X
  · simp [Submodule.ext_iff, Pi.mem_spanSubset_iff]
  classical
  refine IsSpannedBy.span (Set.forall_mem_image.2 fun i _ ↦ ⟨Pi.single i 1, ?_⟩)
  simp [funext_iff, Pi.single_apply, apply_ite (Int.natAbs · ≤ X), one_le]
theorem spanSizeLE_top (one_le : 1 ≤ X := by (first | assumption | exact GrowthScale.one_le _ _ | omega)) :
    (⊤ : Submodule ℚ (ι → ℚ)).SpanSizeLE X := by
  simpa using spanSizeLE_pi_bot ∅ one_le
theorem SpanSizeLE.map (hU : U.SpanSizeLE (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    {A : Matrix κ ι ℤ} (small : ∀ i j, (A i j).natAbs ≤ σ s) :
    (U.map (A.map ((↑) : ℤ → ℚ)).mulVecLin).SpanSizeLE (σ (s + 2)) :=
  hU.map_of_forall _ fun a a_small ↦ ⟨A *ᵥ a, (A.intCast_comp_mulVec a).symm, fun i ↦ by (focus open Size in ((with_reducible apply natAbs_le_iff_norm_le.2); simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))⟩
theorem eventually_spanSizeLE (U : Submodule ℚ (ι → ℚ)) (σ : GrowthScale) :
    ∀ᶠ s in .atTop, U.SpanSizeLE (σ s) := by
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian U
  choose d pos a eq using exists_intCast_eq_nsmul (ι := ι)
  have small : ∀ᶠ s in .atTop, ∀ x ∈ S, ∀ i, (a x i).natAbs ≤ σ s := by
    simp only [Filter.eventually_all_finset, Filter.eventually_all]
    exact fun _ _ _ ↦ σ.strictMono.tendsto_atTop.eventually_ge_atTop _
  exact small.mono fun _ le ↦ spanSizeLE_span_of_nsmul fun x hx ↦ ⟨_, pos x, _, eq x, le x hx⟩
theorem IsSpannedBy.exists_matrix_range_eq {K : Type*} [Field K] {U : Submodule K (ι → K)}
    {p : (ι → K) → Prop} (hU : U.IsSpannedBy fun x ↦ (∃ a : ι → ℤ, (↑) ∘ a = x) ∧ p x) :
    ∃ r ≤ Fintype.card ι, ∃ B : Matrix ι (Fin r) ℤ, (∀ j, p ((↑) ∘ B.col j)) ∧
      (B.map (↑)).mulVecLin.range = U ∧ (B.map ((↑) : ℤ → K)).mulVec.Injective := by
  obtain ⟨v, hv, spans, independent⟩ := hU.exists_basis
  choose integral property using hv
  choose a eq using integral
  obtain rfl := funext eq
  exact ⟨_, by simpa using independent.fintype_card_le_finrank, (of a)ᵀ, property,
    (range_mulVecLin _).trans spans, mulVec_injective_iff.2 independent⟩
theorem SpanSizeLE.exists_matrix_range_mulVecLin_eq (hU : U.SpanSizeLE X) :
    ∃ r ≤ Fintype.card ι, ∃ B : Matrix ι (Fin r) ℤ, (∀ i j, (B i j).natAbs ≤ X) ∧
      (B.map (↑)).mulVecLin.range = U ∧ (B.map ((↑) : ℤ → ℚ)).mulVec.Injective := by
  have spanned : U.IsSpannedBy fun x ↦ (∃ a : ι → ℤ, (↑) ∘ a = x) ∧ ∀ i, (x i).num.natAbs ≤ X :=
    IsSpannedBy.mono hU fun _ ⟨a, eq, small⟩ ↦ ⟨⟨a, eq.symm⟩, by simpa [eq]⟩
  simpa [forall_comm (α := ι)] using spanned.exists_matrix_range_eq
theorem SpanSizeLE.exists_range_eq (hU : U.SpanSizeLE X) :
    ∃ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ X) ∧ (A.map (↑)).mulVecLin.range = U := by
  let S := {a : ι → ℤ | (↑) ∘ a ∈ U ∧ ∀ i, (a i).natAbs ≤ X}
  obtain ⟨A, mem, spans⟩ := exists_span_image_le (show 0 ∈ S by simp [S]) fun a ↦ ((↑) ∘ a : ι → ℚ)
  refine ⟨(of A)ᵀ, fun i j ↦ (mem j).2 i, (range_mulVecLin _).trans (span_eq_of_le U ?_ ?_)⟩
  · exact Set.range_subset_iff.2 fun i ↦ (mem i).1
  · exact hU.trans ((span_mono (by grind)).trans spans)
theorem SpanSizeLE.exists_ker_eq_perp [DecidableEq ι] (hU : U.SpanSizeLE X) :
    ∃ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ X) ∧ (A.map (↑)).mulVecLin.ker = perp 1 U := by
  obtain ⟨A, small, rfl⟩ := hU.exists_range_eq
  refine ⟨Aᵀ, fun i j ↦ small j i, ext fun x ↦ ?_⟩
  simp [mem_perp_range, transpose_map, mulVec_transpose]
theorem encard_spanSizeLE_le (card : Fintype.card ι ≤ σ.dim s) :
    {U : Submodule ℚ (ι → ℚ) | U.SpanSizeLE (σ s)}.encard ≤ σ (s + 4) := by
  obtain ⟨T, card_le, mem⟩ := exists_finset_card_le_forall_mem_of_natAbs_le card
  let range (A : Matrix ι ι ℤ) : Submodule ℚ (ι → ℚ) := (A.map (↑)).mulVecLin.range
  calc _ ≤ (range '' T).encard := Set.encard_le_encard fun U hU =>
        (SpanSizeLE.exists_range_eq hU).imp fun A ↦ .imp_left (mem A)
    _ ≤ (T : Set (Matrix ι ι ℤ)).encard := Set.encard_image_le _ _
    _ ≤ σ (s + 4) := by simpa using card_le
theorem spanSizeLE_of_mem_iff_mulVec_eq_zero {K : Type*} [Field K] {U : Submodule K (ι → K)}
    {A : Matrix κ ι ℤ} (card : Fintype.card ι ≤ σ.dim s) (small : ∀ k i, (A k i).natAbs ≤ σ s)
    (mem_iff : ∀ x, x ∈ U ↔ A.map (↑) *ᵥ x = 0) : U.SpanSizeLE (σ (s + 3)) := by
  classical
  let φ := Int.castRingHom K
  let T := (φ ∘ ·) '' {a : ι → ℤ | ∀ i, (a i).natAbs ≤ σ s}
  have units (i) : Pi.single i 1 ∈ T :=
    ⟨Pi.single i 1, by grind [σ.one_le s], funext (by simp [Pi.single_apply])⟩
  obtain rfl : U = (A.map φ).mulVecLin.ker := ext mem_iff
  refine ((A.map φ).isSpannedBy_adjugate_col (T := T) (fun k ↦ ⟨A k, small k, rfl⟩) units).mono ?_
  rintro _ ⟨G₀, rows, j, rfl⟩
  choose G G_le eq using rows
  obtain rfl : φ.mapMatrix (of G) = G₀ := funext eq
  rw [← φ.map_adjugate]
  exact ⟨(of G).adjugate.col j, rfl, fun i ↦ (σ.natAbs_adjugate_le card G_le i j).trans (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))⟩
theorem SpanSizeLE.perp_one [DecidableEq ι] (hU : U.SpanSizeLE (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : (perp 1 U).SpanSizeLE (σ (s + 3)) :=
  have ⟨_, small, eq⟩ := hU.exists_ker_eq_perp
  eq ▸ spanSizeLE_of_mem_iff_mulVec_eq_zero card small fun _ ↦ .rfl
theorem SpanSizeLE.exists_ker_eq (hU : U.SpanSizeLE (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : ∃ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ σ (s + 3)) ∧
      LinearMap.ker (A.map ((↑) : ℤ → ℚ)).mulVecLin = U := by
  classical
  simpa only [perp_perp isUnit_one isSymm_one] using (hU.perp_one card).exists_ker_eq_perp
theorem spanSizeLE_sInf {S : Set (Submodule ℚ (ι → ℚ))}
    (small : ∀ U ∈ S, U.SpanSizeLE (σ s)) (card : Fintype.card ι ≤ σ.dim s) :
    (sInf S).SpanSizeLE (σ (s + 6)) := by
  choose A A_le ker using fun U : S ↦ (small U U.2).exists_ker_eq card
  refine spanSizeLE_of_mem_iff_mulVec_eq_zero (A := of fun p : S × ι ↦ A p.1 p.2) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    (fun _ _ ↦ A_le ..) fun x ↦ ?_
  simp [sInf_eq_iInf', ← ker, funext_iff, mulVec]
theorem SpanSizeLE.inf (hU : U.SpanSizeLE (σ s)) (hV : V.SpanSizeLE (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : (U ⊓ V).SpanSizeLE (σ (s + 6)) := by
  simpa using spanSizeLE_sInf (S := {U, V}) (by simp [hU, hV]) card
variable [Fintype κ] {W : Submodule ℚ (κ → ℚ)}
theorem SpanSizeLE.iInf_comap (hW : W.SpanSizeLE (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (card' : Fintype.card κ ≤ σ.dim s) {τ : Type*} {A : τ → Matrix κ ι ℤ}
    (small : ∀ t i j, (A t i j).natAbs ≤ σ s) :
    (⨅ t, W.comap ((A t).map (↑)).mulVecLin).SpanSizeLE (σ (s + 8)) := by
  obtain ⟨B, B_le, rfl⟩ := hW.exists_ker_eq card'
  refine spanSizeLE_of_mem_iff_mulVec_eq_zero (A := of fun p : τ × κ ↦ (B * A p.1) p.2)
    (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (fun _ _ ↦ by (focus open Size in ((with_reducible apply natAbs_le_iff_norm_le.2); simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))) fun z ↦ ?_
  calc _ ↔ ∀ t, (B * A t).map (↑) *ᵥ z = 0 := by simp [map_mul_intCast]
    _ ↔ _ := by simp [funext_iff, mulVec]
theorem SpanSizeLE.comap (hW : W.SpanSizeLE (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (card' : Fintype.card κ ≤ σ.dim s) {A : Matrix κ ι ℤ}
    (small : ∀ i j, (A i j).natAbs ≤ σ s) :
    (W.comap (A.map ((↑) : ℤ → ℚ)).mulVecLin).SpanSizeLE (σ (s + 8)) := by
  simpa using hW.iInf_comap card card' fun _ : Unit ↦ small
theorem SpanSizeLE.of_mem_iff_forall_mulVec_mem (hW : W.SpanSizeLE (σ s))
    (card : Fintype.card ι ≤ σ.dim s) (card' : Fintype.card κ ≤ σ.dim s)
    {μ : Type*} {T : Submodule ℚ (μ → ℚ)} (hT : T.SpanSizeLE X)
    (m : (μ → ℚ) →ₗ[ℚ] Matrix κ ι ℚ) {A : (μ → ℤ) → Matrix κ ι ℤ}
    (integral : ∀ a : μ → ℤ, (A a).map Int.cast = m (Int.cast ∘ a))
    (small : ∀ a, (∀ i, (a i).natAbs ≤ X) → ∀ i j, (A a i j).natAbs ≤ σ s)
    (mem_iff : ∀ z, z ∈ U ↔ ∀ a ∈ T, m a *ᵥ z ∈ W) : U.SpanSizeLE (σ (s + 8)) := by
  obtain ⟨S, S_small, rfl⟩ := hT.exists_eq_span
  convert hW.iInf_comap card card' fun a : S ↦ small a (S_small a a.2)
  ext z
  calc z ∈ U ↔ span ℚ _ ≤ W.comap ((mulVecBilin ℚ ℚ).flip z ∘ₗ m) := mem_iff z
    _ ↔ _ := by simp [span_le, Set.subset_def, integral]
end Submodule
end

-- Lib.GeometryOfNumbers.SmallKernel
section
open Matrix
theorem Real.exists_forall_abs_mul_sub_round_le {ι : Type*} [Fintype ι] (ξ : ι → ℝ) {N : ℕ}
    (hN : 0 < N) :
    ∃ q ∈ Set.Icc 1 (N ^ Fintype.card ι), ∀ i, |q * ξ i - round (q * ξ i)| ≤ 1 / N := by
  let e := (Fintype.equivFin ι).symm
  obtain ⟨j, q, pos, le, near⟩ := exists_pi_nat_abs_mul_sub_lt (ξ ∘ e) hN
  exact ⟨q, ⟨pos, le⟩, e.surjective.forall.2 fun i ↦ (round_le _ (j i)).trans (near i).le⟩
theorem Finset.exists_forall_mul_natAbs_sub_le {ι : Type*} (s : Finset ι) (a : ι → ℤ) {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) : ∃ q ∈ Set.Icc 1 (K ^ s.card), ∃ c : ι → ℤ,
      ∀ i ∈ s, K * (N * c i - q * a i).natAbs ≤ N := by
  obtain ⟨q, mem, close⟩ := Real.exists_forall_abs_mul_sub_round_le (fun i : s ↦ a i / N) hK
  let c (i) := round (q * (a i / N : ℝ))
  refine ⟨q, by simpa using mem, c, fun i hi ↦ ?_⟩
  have eq : (N * c i - q * a i : ℝ) = N * (c i - q * (a i / N)) := by field
  rify
  grw [eq, abs_mul, abs_sub_comm, close ⟨i, hi⟩]
  simp [field]
theorem Finset.freiman_rectification {V : Type*} [AddCommGroup V] [Module ℚ V] (R : Finset V) :
    ∃ k : V → ℤ, (∀ a ∈ R, |k a| ≤ 8 ^ R.card) ∧ Set.InjOn k R ∧
      ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R → k (a + b) = k a + k b := by
  obtain ⟨f, f_injOn, integer⟩ := R.finite_toSet.exists_dual_injOn_intCast
  choose! k k_eq using integer
  have injOn : Set.InjOn k R :=
    fun a ha b hb eq ↦ f_injOn ha hb (by rw [← k_eq a ha, eq, k_eq b hb])
  have additive : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R → k (a + b) = k a + k b :=
    fun a ha b hb mem ↦ Int.cast_injective (α := ℚ) (by simp [k_eq, ha, hb, mem])
  obtain ⟨L, le⟩ : ∃ L, ∀ a ∈ R, (k a).natAbs ≤ L :=
    ⟨_, fun a ↦ le_sup (f := fun a ↦ (k a).natAbs)⟩
  clear k_eq
  induction L using Nat.strong_induction_on generalizing k with | _ L lower =>
  obtain small | large := le_or_gt L (8 ^ R.card)
  · exact ⟨k, fun a ha ↦ by simpa using Int.ofNat_le.2 ((le a ha).trans small), injOn, additive⟩
  have L_pos : 0 < L := large.bot_lt
  obtain ⟨p, prime, lt, p_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * L) (by omega)
  obtain ⟨q, ⟨q_pos, q_le⟩, c, close⟩ :=
    R.exists_forall_mul_natAbs_sub_le k prime.pos (K := 8) (by simp)
  let r (a) := p * c a - q * k a
  have r_le : ∀ a ∈ R, 8 * (r a).natAbs ≤ p := close
  have eq_of_dvd {x y : ℤ} (dvd : ↑p ∣ x - y) (lt : x.natAbs + y.natAbs < p) : x = y :=
    sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega))
  refine lower (L / 2) (by omega) r (fun a ha b hb eq ↦ ?_) (fun a ha b hb mem ↦ ?_)
    fun a ha ↦ by grind
  · have dvd : ↑p ∣ q * (k a - k b) := ⟨c a - c b, by linear_combination -eq⟩
    obtain dvd | dvd := (Nat.prime_iff_prime_int.1 prime).dvd_or_dvd dvd
    · linarith [Nat.le_of_dvd q_pos (mod_cast dvd)]
    · exact injOn ha hb (eq_of_dvd dvd (by linarith [le a ha, le b hb]))
  · refine eq_of_dvd ⟨c (a + b) - c a - c b, by linear_combination -q * additive a ha b hb mem⟩ ?_
    linarith [Int.natAbs_add_le (r a) (r b), r_le a ha, r_le b hb, r_le _ mem]
variable {κ K : Type} [Fintype κ] [RCLike K] {U : Submodule ℚ (κ → ℚ)} {x : κ → K}
  {σ : GrowthScale} {s : ℕ}
theorem AddSubgroup.sum_smul_eq_zero_of_small_relations {X : Type} [AddCommGroup X]
    [IsAddTorsionFree X] (Λ : AddSubgroup (κ → ℤ)) {w : κ → X} (card_le : Fintype.card κ ≤ σ.dim s)
    (isolated : ∀ (c d : κ → ℤ) (N : ℕ), 0 < N → N • c - d ∈ Λ →
      (∀ i, (|d i| : ℝ) ≤ N / σ s) → ∃ e ∈ Set.Icc 1 (σ s), e • c ∈ Λ)
    (zero : ∀ c ∈ Λ, (∀ i, (c i).natAbs ≤ σ (s + 4)) → ∑ i, c i • w i = 0)
    {a : κ → ℤ} (ha : a ∈ Λ) : ∑ i, a i • w i = 0 := by
  let f := Fintype.linearCombination ℤ w
  obtain ⟨N, le⟩ := Finite.exists_le fun i ↦ (a i).natAbs
  induction N using Nat.strong_induction_on generalizing a with | _ N lower =>
  obtain rfl | pos := N.eq_zero_or_pos
  · exact zero a ha fun i ↦ (le i).trans (Nat.zero_le _)
  obtain ⟨q, ⟨q_pos, q_le⟩, c, close⟩ :=
    Finset.univ.exists_forall_mul_natAbs_sub_le a pos (Nat.mul_pos two_pos (σ.one_le s))
  let d := N • c - q • a
  have d_le (i) : 2 * σ s * (d i).natAbs ≤ N := close i (Finset.mem_univ i)
  have c_le (i) : (c i).natAbs ≤ q + 1 := Nat.le_of_mul_le_mul_left (hc := pos) <|
    calc N * (c i).natAbs ≤ (d i).natAbs + q * (a i).natAbs := by
          simpa [d, Int.natAbs_mul] using Int.natAbs_add_le (d i) (q * a i)
      _ ≤ N * (q + 1) := by nlinarith only [d_le i, Nat.mul_le_mul_left q (le i), σ.one_le s]
  have near (i) : (|d i| : ℝ) ≤ N / σ s := by
    rw [le_div_iff₀' (σ.cast_pos s), ← Int.cast_abs, ← Nat.cast_natAbs]
    exact mod_cast by grind [d_le i]
  obtain ⟨e, ⟨e_pos, e_le⟩, mem⟩ := isolated c d N pos (by simpa [d] using nsmul_mem ha q) near
  have small : f (e • c) = 0 := zero _ mem fun i ↦ by
    grw [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, c_le, q_le, Finset.card_univ]
    (focus open Size in ((with_reducible apply GrowthScale.mul_le); (with_reducible apply natAbs_le_iff_norm_le.2); simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  have d_eq : e • d = N • e • c - (e * q) • a := by module
  have shorter : f (e • d) = 0 :=
    lower (N / 2) (by omega) (d_eq ▸ sub_mem (nsmul_mem mem N) (nsmul_mem ha _)) fun i ↦ by
      grw [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast, e_le]
      grind [d_le i]
  rwa [d_eq, map_sub, map_nsmul, small, smul_zero, zero_sub, neg_eq_zero, map_nsmul,
    nsmul_eq_zero_iff_right (by positivity)] at shorter
namespace Submodule
variable (U x) in
structure IsTorsionCosetThrough (c : ℕ) : Prop where
  spanSizeLE : U.SpanSizeLE c
  exists_smul_sub_mem : ∃ t ∈ Set.Icc 1 c, ∃ b : κ → ℤ, (t : K) • x - (↑) ∘ b ∈ U.piBaseChange K
theorem isTorsionCosetThrough_ker {ι : Type} {A : Matrix ι κ ℤ} (card_le : Fintype.card κ ≤ σ.dim s)
    (small : ∀ a i, (A a i).natAbs ≤ σ s) (integral : ∀ a, ∃ l : ℤ, l = (↑) ∘ A a ⬝ᵥ x) :
    (A.map ((↑) : ℤ → ℚ)).mulVecLin.ker.IsTorsionCosetThrough x (σ (s + 8)) := by
  set U := (A.map ((↑) : ℤ → ℚ)).mulVecLin.ker
  have U_small : U.SpanSizeLE (σ (s + 3)) :=
    spanSizeLE_of_mem_iff_mulVec_eq_zero card_le small fun _ ↦ .rfl
  have mem_iff (v) : v ∈ U.piBaseChange K ↔ ∀ a, (↑) ∘ A a ⬝ᵥ v = 0 := by
    simp [U, piBaseChange_ker, Function.comp_def, funext_iff, mulVec]
  obtain ⟨q, ⟨pos, q_le⟩, close⟩ :=
    Real.exists_forall_abs_mul_sub_round_le (fun i ↦ RCLike.re (x i)) (σ.one_le (s + 2))
  let b (i) : ℤ := round (q * RCLike.re (x i))
  refine ⟨U_small.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))), q, ⟨pos, q_le.trans (by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩, b, (mem_iff _).2 fun a ↦ ?_⟩
  obtain ⟨l, l_eq⟩ := integral a
  obtain ⟨n, value⟩ : ∃ n : ℤ, (↑) ∘ A a ⬝ᵥ ((q : K) • x - (↑) ∘ b : κ → K) = n :=
    ⟨q * l - A a ⬝ᵥ b, by simp [l_eq, dotProduct, mul_sub, Finset.mul_sum, mul_left_comm]⟩
  have tiny := calc |(n : ℝ)|
    _ = |(↑) ∘ A a ⬝ᵥ fun i ↦ q * RCLike.re (x i) - b i| := by
      simpa [dotProduct] using congr(|RCLike.re $value|).symm
    _ ≤ Fintype.card κ * (σ s * (1 / σ (s + 2))) :=
      abs_dotProduct_le_card_mul (fun i ↦ Int.natAbs_le_iff_abs_cast_le.1 (small a i)) close
    _ < 1 := by
      rw [← mul_assoc, mul_one_div, div_lt_one (σ.cast_pos _)]
      exact mod_cast by (focus (with_reducible apply GrowthScale.lt_size_succ_of_le_size); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))
  rw [value, Int.cast_eq_zero]
  exact Int.abs_lt_one_iff.1 (mod_cast tiny)
theorem SpanSizeLE.exists_abs_add_le (hU : U.SpanSizeLE (σ s))
    (card_le : Fintype.card κ ≤ σ.dim s) {x : κ → ℝ} (mem : x ∈ U.realSpan) :
    ∃ b : κ → ℤ, (↑) ∘ b ∈ U ∧ ∀ j, |b j + x j| ≤ σ (s + 2) := by
  obtain ⟨B, small, rfl⟩ := hU.exists_range_eq
  obtain ⟨t, rfl⟩ := (piBaseChange_range ..).le mem
  refine ⟨B *ᵥ fun k ↦ -⌊t k⌋, ⟨_, (B.intCast_comp_mulVec _).symm⟩, fun j ↦ ?_⟩
  calc _ = |∑ k, B j k * Int.fract (t k)| := by
        simp [mulVec, dotProduct, ← Int.self_sub_floor, mul_sub, neg_add_eq_sub]
    _ ≤ σ (s + 2) := by
      have fract_le (k) : |Int.fract (t k)| ≤ σ s := by
        grw [Int.abs_fract, Int.fract_lt_one, ← σ.one_le_cast]
      (focus open Size in ((try unfold smallPolysOver at *); simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
end Submodule
end

-- Lib.LinearAlgebra.Small.Algebra
section
open Set Submodule
open scoped Pointwise
theorem Algebra.adjoin_eq_span_pow {K A : Type} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (S : Set A) :
    (adjoin K S).toSubmodule = span K (insert 1 S ^ Module.finrank K A) := by
  have mono : Monotone fun k : ℕ ↦ span K (insert 1 S ^ k) :=
    fun _ _ le ↦ span_mono (pow_subset_pow_right (mem_insert ..) le)
  obtain ⟨k, k_le, pause : span K (insert 1 S ^ (k + 1)) ≤ span K (insert 1 S ^ k)⟩ :=
    exists_succ_le_of_monotone mono
  rw [pow_succ', ← span_mul_span] at pause
  rw [adjoin_eq_span]
  refine le_antisymm (span_le.2 fun x hx ↦ mono k_le ?_)
    (span_mono (Submonoid.pow_subset (insert_subset (one_mem _) Submonoid.subset_closure)))
  induction hx using Submonoid.closure_induction_left with
  | one => exact mono k.zero_le (subset_span rfl)
  | mul_left t ht x _ ih => exact pause (mul_mem_mul (subset_span (mem_insert_of_mem _ ht)) ih)
theorem Matrix.spanSizeLE_adjoin {ι : Type} [Fintype ι] [DecidableEq ι] {σ : GrowthScale} {s}
    {S : Set (Matrix ι ι ℤ)} (hS : ∀ z ∈ S, ∀ i j, (z i j).natAbs ≤ σ s)
    (card : Fintype.card ι ≤ σ.dim s) :
    ((Algebra.adjoin ℚ ((·.map (↑)) '' S)).toSubmodule.map
      (vecEquiv ι ℚ).toLinearMap).SpanSizeLE (σ (s + 3)) := by
  let c := (Int.castRingHom ℚ).mapMatrix (m := ι)
  have spans : (Algebra.adjoin ℚ ((·.map (↑)) '' S)).toSubmodule =
      span ℚ (c '' insert 1 S ^ (Fintype.card ι * Fintype.card ι)) := by
    rw [Algebra.adjoin_eq_span_pow, image_pow, image_insert_eq, map_one]
    simp [Module.finrank_matrix, c]
  replace hS : ∀ z ∈ insert 1 S, ∀ i j, (z i j).natAbs ≤ σ s :=
    forall_mem_insert.2 ⟨fun i j ↦ (natAbs_one_apply_le i j).trans (σ.one_le s), hS⟩
  have product_le (k : ℕ) : ∀ z ∈ insert 1 S ^ k, ∀ i j,
      (z i j).natAbs ≤ (Fintype.card ι * σ s) ^ k := by
    induction k with
    | zero => simpa using natAbs_one_apply_le
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact forall_mem_image2.2 fun t ht z hz ↦ natAbs_mul_apply_le (hS t ht) (ih z hz)
  rw [spans, map_span, image_image]
  refine IsSpannedBy.span <| forall_mem_image.2 fun z hz ↦
    ⟨z.vec, rfl, fun i ↦ (product_le _ z hz ..).trans ?_⟩
  rw [pow_mul]
  (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
end
