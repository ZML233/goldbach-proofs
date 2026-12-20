import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Difference
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularReal

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- DependentRank.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l : ℕ} {E : Type} [Field E] [CharZero E]

def ExpRelations (g : Fin l → Fin n) (z : Coordinates n l → E) : Prop :=
  (∀ i, z (.inr i) ≠ 0) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → Fin l) (c : ι → ℤ),
    (∑ i, c i • z (.inl (g (b i)))) = 0 → (∏ i, z (.inr (b i)) ^ c i) = 1

omit [CharZero E] in
theorem expRelations_of_addChar (e : AddChar E E)
    (g : Fin l → Fin n) (z : Coordinates n l → E)
    (he : ∀ i, z (.inr i) = e (z (.inl (g i)))) : ExpRelations g z := by
  classical
  refine ⟨fun i ↦ (he i).symm ▸ (e.val_isUnit _).ne_zero, ?_⟩
  intro ι _ b c h
  have hprod (s : Finset ι) : (∏ i ∈ s, z (.inr (b i)) ^ c i) =
      e (∑ i ∈ s, c i • z (.inl (g (b i)))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, e.map_add_eq_mul,
        e.map_zsmul_eq_zpow, he]
  rw [hprod, h, e.map_zero_eq_one]

section Dlog
variable {ι : Type} {V : Type} [AddCommGroup V] [Module E V] [Module ℚ V]
  (D : Derivation ℚ E V)

theorem dlog_prod (s : Finset ι) (y : ι → E) (hy : ∀ i, y i ≠ 0) :
    (∏ i ∈ s, y i)⁻¹ • D (∏ i ∈ s, y i) = ∑ i ∈ s, (y i)⁻¹ • D (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hu : (∏ i ∈ s, y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hy i)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ← ih, D.leibniz, smul_add,
      smul_smul, smul_smul, show (y a * ∏ i ∈ s, y i)⁻¹ * y a = (∏ i ∈ s, y i)⁻¹ by
        field_simp [hy a],
      show (y a * ∏ i ∈ s, y i)⁻¹ * (∏ i ∈ s, y i) = (y a)⁻¹ by
        field_simp [hy a], add_comm]

theorem dlog_zpow (y : E) (hy : y ≠ 0) (c : ℤ) :
    (y ^ c)⁻¹ • D (y ^ c) = c • (y⁻¹ • D y) := by
  rw [D.leibniz_zpow, smul_comm, smul_smul, zpow_sub₀ hy, zpow_one,
    div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hy), one_mul]

theorem integer_relation_of_independent_defects [Fintype ι] (x y : ι → E)
    (hy : ∀ i, y i ≠ 0) (hv : LinearIndependent E (fun i ↦ D (y i) - y i • D (x i)))
    (c : ι → ℤ) (hx : ∑ i, c i • x i = 0) (hprod : ∏ i, y i ^ c i = 1) :
    ∀ i, c i = 0 := by
  have hs := dlog_prod D Finset.univ (fun i ↦ y i ^ c i) (fun i ↦ zpow_ne_zero _ (hy i))
  simp only [hprod, Derivation.map_one_eq_zero, smul_zero, dlog_zpow D _ (hy _)] at hs
  have ht := congrArg D hx
  simp only [map_sum, map_zsmul, map_zero] at ht
  have hh := Fintype.linearIndependent_iff.mp hv (fun i ↦ (c i : E) * (y i)⁻¹)
  have hh' : ∀ i, (c i : E) * (y i)⁻¹ = 0 := by
    apply hh
    simp only [mul_smul, smul_sub, inv_smul_smul₀ (hy _), Int.cast_smul_eq_zsmul,
      Finset.sum_sub_distrib, ht, ← hs, sub_zero]
  intro i
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (hh' i)).resolve_right (inv_ne_zero (hy i)))

end Dlog

theorem trdeg_le_of_regular_span (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → E) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P z).det ≠ 0) (he : ExpRelations g z)
    {κ : Type} [Fintype κ] (u : κ → E)
    (hspan : ∀ i, z (.inl (g i)) ∈ Submodule.span ℚ (Set.range u)) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range z)) ≤ Fintype.card κ := by
  classical
  let F := IntermediateField.adjoin ℚ (Set.range z)
  let w : Coordinates n l → F := fun i ↦ ⟨z i, IntermediateField.subset_adjoin ℚ _
    (Set.mem_range_self i)⟩
  have hw (k : Fin n) : aeval w (P k) = 0 := by
    apply F.val.injective
    change F.val (aeval w (P k)) = F.val 0
    exact (comp_aeval_apply w F.val (P k)).trans ((hz k).trans (map_zero F.val).symm)
  have hwreg : (expJac g P w).det ≠ 0 := by
    intro h
    apply hreg
    change (expJac g P (F.val ∘ w)).det = 0
    exact (map_expJac_det F.val g P w).symm.trans
      ((congrArg F.val h).trans (map_zero F.val))
  have hwgen : IntermediateField.adjoin ℚ (Set.range w) = ⊤ := by
    apply top_unique
    rintro ⟨x, hx⟩ hmem
    clear hmem
    change x ∈ IntermediateField.adjoin ℚ (Set.range z) at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
    | algebraMap r => exact IntermediateField.algebraMap_mem _ r
    | add x y _ _ ihx ihy => exact add_mem ihx ihy
    | mul x y _ _ ihx ihy => exact mul_mem ihx ihy
    | inv x _ ih => exact inv_mem ih
  let : Algebra.EssFiniteType ℚ F := IntermediateField.essFiniteType_iff.mpr
    (IntermediateField.fg_adjoin_of_finite (Set.finite_range z))
  let D := KaehlerDifferential.D ℚ F
  let v (i : Fin l) := D (w (.inr i)) - w (.inr i) • D (w (.inl (g i)))
  obtain ⟨ι,b,hb,hsp,hli⟩ := exists_linearIndependent' F v
  let : Finite ι := Finite.of_injective b hb
  let := Fintype.ofFinite ι
  let x (i : ι) := w (.inl (g (b i)))
  let y (i : ι) := w (.inr (b i))
  have hi : LinearIndependent ℚ (fun i ↦ z (.inl (g (b i)))) := by
    rw [← LinearIndependent.iff_fractionRing ℤ ℚ, Fintype.linearIndependent_iff]
    intro c hc
    have hy (i) : y i ≠ 0 := by
      intro h
      exact he.1 (b i) ((congrArg F.val h).trans (map_zero F.val))
    apply integer_relation_of_independent_defects D x y hy hli c
    · apply F.val.injective
      rw [map_sum, map_zero]
      simp only [map_zsmul]
      exact hc
    · apply F.val.injective
      rw [map_prod, map_one]
      simp only [map_zpow₀]
      exact he.2 ι b c hc
  have hc := linearIndependent_le_span' _ hi (Set.range u)
    (by rintro _ ⟨i,rfl⟩; exact hspan (b i))
  rw [← Cardinal.mk_fintype] at hc
  rw [← Support.DifferentialDimension.kaehler_rank_eq_trdeg ℚ F, ← rank_top F Ω[F⁄ℚ],
    ← span_defects g P w hw hwreg hwgen, ← hsp]
  exact (rank_span_le _).trans (Cardinal.mk_range_le.trans
    (hc.trans (Cardinal.mk_range_le.trans_eq (Cardinal.mk_fintype κ))))

end TarskiLift
end
end

-- LinearConstraints.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial
variable {n l : ℕ}

def row (g : Fin l → Fin n) (a : Coordinates n l → ℝ)
    (q : MvPolynomial (Coordinates n l) ℚ) : Fin n → ℝ :=
  fun j ↦ aeval a (pderiv (.inl j) q) +
    ∑ i, if g i = j then aeval a (pderiv (.inr i) q) * a (.inr i) else 0

theorem complete_rows (g : Fin l → Fin n) (P : Equations n l) (a : Coordinates n l → ℝ)
    (ha : ∀ k, aeval a (P k) = 0) (hreg : (expJac g P a).det ≠ 0)
    {ι : Type} [Finite ι] (R : ι → MvPolynomial (Coordinates n l) ℚ)
    (hR : ∀ i, aeval a (R i) = 0) (hL : LinearIndependent ℝ (row g a ∘ R)) :
    ∃ Q : Equations n l, (∀ k, aeval a (Q k) = 0) ∧ (expJac g Q a).det ≠ 0 ∧
      Set.range R ⊆ Set.range Q := by
  classical
  have hsi : LinearIndepOn ℝ (row g a) (Set.range R) :=
    (linearIndepOn_range_iff hL.injective.of_comp (row g a)).mpr hL
  let t := Set.range R ∪ Set.range P
  have hst : Set.range R ⊆ t := Set.subset_union_left
  let s := hsi.extend hst
  have hs : s ⊆ t := hsi.extend_subset hst
  have hsli : LinearIndependent ℝ (row g a ∘ (Subtype.val : s → _)) :=
    hsi.linearIndepOn_extend hst
  have hsp : Submodule.span ℝ (Set.range (row g a ∘ (Subtype.val : s → _))) = ⊤ := by
    have hP : LinearIndependent ℝ (row g a ∘ P) :=
      Matrix.linearIndependent_rows_of_det_ne_zero hreg
    rw [Set.range_comp, Subtype.range_coe, hsi.span_image_extend_eq_span_image hst]
    apply top_unique
    rw [← hP.span_eq_top_of_card_eq_finrank' (by simp)]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨P i, Or.inr (Set.mem_range_self i), rfl⟩
  have hsfin : s.Finite := ((Set.finite_range R).union (Set.finite_range P)).subset hs
  let := hsfin.fintype
  have hcard : Fintype.card s = n := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk hsli hsp.ge)]
    simp
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let Q : Equations n l := fun i ↦ (e i).val
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro i
    rcases hs (e i).property with ⟨j,hj⟩|⟨j,hj⟩
    · exact (congrArg (aeval a) hj.symm).trans (hR j)
    · exact (congrArg (aeval a) hj.symm).trans (ha j)
  · have h : LinearIndependent ℝ (expJac g Q a).row := hsli.comp e e.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp h)).ne_zero
  · intro q hq
    obtain ⟨i,hi⟩ := e.surjective ⟨q,hsi.subset_extend hst hq⟩
    exact ⟨i,congrArg Subtype.val hi⟩

theorem constrain_arguments (g : Fin l → Fin n) (hg : Function.Injective g)
    (P : Equations n l) (a : Coordinates n l → ℝ)
    (ha : ∀ k, aeval a (P k) = 0) (hreg : (expJac g P a).det ≠ 0)
    {κ : Type} [Fintype κ] (b : κ → Fin l)
    (hspan : ∀ i, a (.inl (g i)) ∈ Submodule.span ℚ
      (Set.range fun j ↦ a (.inl (g (b j))))) :
    ∃ Q : Equations n l, (∀ k, aeval a (Q k) = 0) ∧ (expJac g Q a).det ≠ 0 ∧
      ∀ (K : Type) [Field K] [CharZero K] (z : Coordinates n l → K),
        (∀ k, aeval z (Q k) = 0) →
        ∀ i, z (.inl (g i)) ∈ Submodule.span ℚ (Set.range fun j ↦ z (.inl (g (b j)))) := by
  classical
  let I := {i : Fin l // i ∉ Set.range b}
  choose c hc using fun i : I ↦ (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hspan i)
  let R : I → MvPolynomial (Coordinates n l) ℚ := fun i ↦
    X (.inl (g i)) - ∑ j, C (c i j) * X (.inl (g (b j)))
  have ev {K : Type} [Field K] [CharZero K] (z : Coordinates n l → K) (i : I) :
      aeval z (R i) = 0 ↔ (∑ j, c i j • z (.inl (g (b j)))) = z (.inl (g i)) := by
    unfold R
    rw [map_sub, sub_eq_zero, eq_comm]
    simp [map_sum, Rat.smul_def]
  have hR : ∀ i, aeval a (R i) = 0 := fun i ↦ (ev a i).mpr (hc i)
  have hrow (i k : I) : row g a (R i) (g k) = if i = k then 1 else 0 := by
    have hne (j : κ) : b j ≠ k := fun hj ↦ k.property ⟨j,hj⟩
    simp [row, R, map_sum, Pi.single_apply, hg.eq_iff, hne,
      Subtype.val_inj]
  have hli : LinearIndependent ℝ (row g a ∘ R) := by
    rw [Fintype.linearIndependent_iff]
    intro d hd i
    have h := congrFun hd (g i)
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, hrow, Pi.zero_apply] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hji
      simp [hji]
    · simp
  obtain ⟨Q,hQ,hr,hs⟩ := complete_rows g P a ha hreg R hR hli
  refine ⟨Q,hQ,hr,?_⟩
  intro K _ _ z hz i
  by_cases hi : i ∈ Set.range b
  · obtain ⟨j,rfl⟩ := hi
    exact Submodule.subset_span (Set.mem_range_self j)
  · let k : I := ⟨i,hi⟩
    obtain ⟨j,hj⟩ := hs (Set.mem_range_self k)
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨c k, (ev z k).mp ?_⟩
    rw [← hj, hz]

end TarskiLift
end
end

-- DependentLift.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem ArchimedeanClass
variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

theorem schanuel_subfamily (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (z : Coordinates n l → ℝ)
    (hexp : ∀ i, z (.inr i) = Real.exp (z (.inl (g i))))
    {κ : Type} [Fintype κ] (b : κ → Fin l)
    (hli : LinearIndependent ℚ (fun j ↦ z (.inl (g (b j))))) :
    (Fintype.card κ : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) := by
  let e := (Fintype.equivFin κ).symm
  let x : Fin (Fintype.card κ) → ℝ := fun i ↦ z (.inl (g (b (e i))))
  have hsub : Set.range x ∪ Set.range (Real.exp ∘ x) ⊆ Set.range z := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl (g (b (e i))), rfl⟩
    · exact ⟨.inr (b (e i)), hexp _⟩
  have h := IntermediateField.adjoin.mono ℚ _ _ hsub
  rw [trdeg_adjoin_eq]
  exact (sc _ x (hli.comp e e.injective)).trans (trdeg_le_of_injective
    (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h))

theorem boundedField_of_same_rank (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (P : Equations n l) (z : Coordinates n l → K)
    (hf : ∀ i, 0 ≤ mk (z i)) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P (stdPart ∘ z)).det ≠ 0)
    (hexp : ∀ i, stdPart (z (.inr i)) = Real.exp (stdPart (z (.inl (g i)))))
    (he : ExpRelations g z) {κ : Type} [Fintype κ] (b : κ → Fin l)
    (hli : LinearIndependent ℚ (fun j ↦ stdPart (z (.inl (g (b j))))))
    (hspan : ∀ i, z (.inl (g i)) ∈ Submodule.span ℚ
      (Set.range fun j ↦ z (.inl (g (b j))))) :
    BoundedField z := by
  let w : Coordinates n l → boundedAlgebra K := fun i ↦ ⟨z i, hf i⟩
  let S := Algebra.adjoin ℚ (Set.range w)
  let f := (residue K).comp S.val
  have hupper : Algebra.trdeg ℚ S ≤ Fintype.card κ := by
    have hrw : (expJac g P w).det ≠ 0 := by
      intro h
      exact hreg ((map_expJac_det (residue K) g P w).symm.trans
        ((congrArg (residue K) h).trans (map_zero _)))
    let j := (boundedAlgebra K).val
    have hr : (expJac g P z).det ≠ 0 := by
      intro h
      exact hrw (Subtype.ext ((map_expJac_det j g P w).trans h))
    have hinj : Function.Injective (j.comp S.val).rangeRestrict := by
      intro a b h
      have hk : Function.Injective (j.comp S.val) :=
        (show Function.Injective j from Subtype.val_injective).comp Subtype.val_injective
      have hv := congrArg (fun x : (j.comp S.val).range ↦ x.val) h
      exact hk hv
    apply (trdeg_le_of_injective _ hinj).trans
    rw [AlgHom.range_comp, Subalgebra.range_val, show S = Algebra.adjoin ℚ (Set.range w) from rfl,
      ← Algebra.adjoin_image, ← Set.range_comp, trdeg_adjoin_eq]
    exact trdeg_le_of_regular_span g P z hz hr he (fun i ↦ z (.inl (g (b i)))) hspan
  have hlower : (Fintype.card κ : Cardinal) ≤ Algebra.trdeg ℚ f.range := by
    unfold f S
    rw [AlgHom.range_comp, Subalgebra.range_val, ← Algebra.adjoin_image, ← Set.range_comp]
    exact schanuel_subfamily sc g (stdPart ∘ z) hexp b hli
  have hinj : Function.Injective f := by
    by_contra h
    have hni : ¬ Function.Injective f.rangeRestrict :=
      fun hi ↦ h (fun _ _ heq ↦ hi (Subtype.ext heq))
    exact (not_lt_of_ge (hupper.trans hlower))
      (Support.TranscendenceDrop.trdeg_lt_of_surjective_not_injective
        f.rangeRestrict f.rangeRestrict_surjective hni
          (hupper.trans_lt Cardinal.natCast_lt_aleph0))
  rw [boundedField_iff z hf]
  intro q hq
  have hw : aeval w q ∈ S := by
    unfold S
    rw [← aeval_range]
    exact ⟨q,rfl⟩
  have hh : f ⟨aeval w q, hw⟩ = f 0 :=
    (comp_aeval_apply w (residue K) q).trans (hq.trans (map_zero f).symm)
  exact (comp_aeval_apply w (boundedAlgebra K).val q).symm.trans
    (congrArg (fun x : S ↦ (x.val : K)) (hinj hh))

theorem existsUnique_lift (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (hg : Function.Injective g)
    (P : Equations n l) (a : Coordinates n l → ℝ) (G : (Coordinates n l → K) → Prop)
    (ha : ∀ k, aeval a (P k) = 0) (hreg : (expJac g P a).det ≠ 0)
    (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i))))
    (he : ∀ z, G z → ExpRelations g z)
    (hlift : ∀ Q : Equations n l, (∀ k, aeval a (Q k) = 0) → (expJac g Q a).det ≠ 0 →
      ∃! z, G z ∧ stdPart ∘ z = a ∧ (∀ i, 0 ≤ mk (z i)) ∧ ∀ k, aeval z (Q k) = 0) :
    ∃! z, G z ∧ stdPart ∘ z = a ∧ BoundedField z := by
  let x (i : Fin l) := a (.inl (g i))
  obtain ⟨κ,b,hb,hsp,hli⟩ := exists_linearIndependent' ℚ x
  let : Finite κ := Finite.of_injective b hb
  let := Fintype.ofFinite κ
  have hspan (i) : x i ∈ Submodule.span ℚ (Set.range (x ∘ b)) := by
    rw [hsp]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨Q,hQ,hr,hS⟩ := constrain_arguments g hg P a ha hreg b hspan
  obtain ⟨z, ⟨hG, hst, hf, hz⟩, hu⟩ := hlift Q hQ hr
  subst a
  refine ⟨z, ⟨hG, rfl, boundedField_of_same_rank sc g Q z hf hz hr hexp (he z hG) b hli
    (hS K z hz)⟩, ?_⟩
  rintro y ⟨hy, hres, hb⟩
  refine hu y ⟨hy, hres, hb.coord, fun k ↦ ?_⟩
  apply (boundedField_iff y hb.coord).mp hb
  rw [hres, hQ]

end TarskiLift
end
end
