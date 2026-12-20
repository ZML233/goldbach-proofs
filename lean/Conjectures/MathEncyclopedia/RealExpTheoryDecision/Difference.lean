import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Growth
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Reduction
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.RegularReal

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- IndependentLift.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem
variable {n l : ℕ}

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem trdeg_adjoin_eq {E : Type} [Field E] [Algebra ℚ E] (s : Set E) :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ s) = Algebra.trdeg ℚ (IntermediateField.adjoin ℚ s) := by
  let : FaithfulSMul ℚ ↥(Algebra.adjoin ℚ s) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (RingHom.injective _)
  let : IsScalarTower ℚ (Algebra.adjoin ℚ s) (IntermediateField.adjoin ℚ s) :=
    IsScalarTower.of_algebraMap_eq fun q => by simp
  have h := trdeg_add_eq (A := ↥(IntermediateField.adjoin ℚ s)) ℚ ↥(Algebra.adjoin ℚ s)
  rwa [trdeg_eq_zero (R := ↥(Algebra.adjoin ℚ s)) (A := ↥(IntermediateField.adjoin ℚ s)), add_zero] at h

theorem trdeg_ge_of_schanuel (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (z : Coordinates n l → ℝ)
    (hexp : ∀ i, z (.inr i) = Real.exp (z (.inl (g i))))
    (hli : LinearIndependent ℚ (fun i ↦ z (.inl (g i)))) :
    (l : Cardinal) ≤ Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) := by
  let x : Fin l → ℝ := fun i ↦ z (.inl (g i))
  have hsub : Set.range x ∪ Set.range (Real.exp ∘ x) ⊆ Set.range z := by
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨.inl (g i), rfl⟩
    · exact ⟨.inr i, hexp i⟩
  have h := IntermediateField.adjoin.mono ℚ _ _ hsub
  rw [trdeg_adjoin_eq]
  exact (sc l x hli).trans (trdeg_le_of_injective (IntermediateField.inclusion h)
    (IntermediateField.inclusion_injective h))

section Specialization
variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A]

omit [IsDomain A] in
theorem trdeg_le_of_regular_embedding {E : Type} [Field E] [CharZero E]
    (f : A →ₐ[ℚ] E) (hf : Function.Injective f) (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → A) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P z).det ≠ 0) :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) ≤ l := by
  have hw (k : Fin n) : aeval (f ∘ z) (P k) = 0 :=
    (comp_aeval_apply z f (P k)).symm.trans ((congrArg f (hz k)).trans (map_zero f))
  have hr : (expJac g P (f ∘ z)).det ≠ 0 := by
    intro h
    exact hreg (hf ((map_expJac_det f g P z).trans (h.trans (map_zero f).symm)))
  let F := Algebra.adjoin ℚ (Set.range z)
  have hk : Function.Injective (f.comp F.val) := hf.comp Subtype.val_injective
  have inj : Function.Injective (f.comp F.val).rangeRestrict := by
    intro a b h
    exact hk (congrArg Subtype.val h)
  apply (trdeg_le_of_injective _ inj).trans
  rw [AlgHom.range_comp, Subalgebra.range_val, show F = Algebra.adjoin ℚ (Set.range z) from rfl,
    ← Algebra.adjoin_image, ← Set.range_comp, trdeg_adjoin_eq]
  exact trdeg_le_of_regular g P (f ∘ z) hw hr

theorem trdeg_le_of_regular_domain (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → A) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P z).det ≠ 0) :
    Algebra.trdeg ℚ (Algebra.adjoin ℚ (Set.range z)) ≤ l := by
  let : FaithfulSMul ℚ A :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (RingHom.injective _)
  let : CharZero A := Algebra.charZero_of_charZero ℚ A
  let : FaithfulSMul A (FractionRing A) :=
    (faithfulSMul_iff_algebraMap_injective ..).mpr (IsFractionRing.injective A _)
  let : CharZero (FractionRing A) := Algebra.charZero_of_charZero A _
  let : Algebra ℚ (FractionRing A) := DivisionRing.toRatAlgebra
  exact trdeg_le_of_regular_embedding (algebraMap A (FractionRing A)).toRatAlgHom
    (IsFractionRing.injective A _) g P z hz hreg

theorem injective_regular_lift (sc : RealSchanuelConjecture)
    (ρ : A →ₐ[ℚ] ℝ) (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → A) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P (ρ ∘ z)).det ≠ 0)
    (hexp : ∀ i, ρ (z (.inr i)) = Real.exp (ρ (z (.inl (g i)))))
    (hli : LinearIndependent ℚ (fun i ↦ ρ (z (.inl (g i))))) :
    Function.Injective (ρ.comp (Algebra.adjoin ℚ (Set.range z)).val) := by
  let S := Algebra.adjoin ℚ (Set.range z)
  let f := ρ.comp S.val
  have hr : (expJac g P z).det ≠ 0 := by
    intro h
    exact hreg ((map_expJac_det ρ g P z).symm.trans ((congrArg ρ h).trans (map_zero ρ)))
  have hupper : Algebra.trdeg ℚ S ≤ l := trdeg_le_of_regular_domain g P z hz hr
  have hlower : (l : Cardinal) ≤ Algebra.trdeg ℚ f.range := by
    unfold f S
    rw [AlgHom.range_comp, Subalgebra.range_val, ← Algebra.adjoin_image, ← Set.range_comp]
    exact trdeg_ge_of_schanuel sc g (ρ ∘ z) hexp hli
  by_contra h
  have hni : ¬ Function.Injective f.rangeRestrict := by
    intro hin
    exact h (fun _ _ heq ↦ hin (Subtype.ext heq))
  exact (not_lt_of_ge (hupper.trans hlower))
    (Support.TranscendenceDrop.trdeg_lt_of_surjective_not_injective
      f.rangeRestrict f.rangeRestrict_surjective hni
        (hupper.trans_lt Cardinal.natCast_lt_aleph0))

theorem regular_lift_relations (sc : RealSchanuelConjecture)
    (ρ : A →ₐ[ℚ] ℝ) (g : Fin l → Fin n) (P : Equations n l)
    (z : Coordinates n l → A) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P (ρ ∘ z)).det ≠ 0)
    (hexp : ∀ i, ρ (z (.inr i)) = Real.exp (ρ (z (.inl (g i)))))
    (hli : LinearIndependent ℚ (fun i ↦ ρ (z (.inl (g i)))))
    (q : MvPolynomial (Coordinates n l) ℚ) :
    aeval (ρ ∘ z) q = 0 ↔ aeval z q = 0 := by
  change aeval (fun j ↦ ρ (z j)) q = 0 ↔ _
  rw [← comp_aeval_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  have hq : aeval z q ∈ Algebra.adjoin ℚ (Set.range z) := by
    rw [← aeval_range]
    exact ⟨q, rfl⟩
  have hk := injective_regular_lift sc ρ g P z hz hreg hexp hli
  exact congrArg Subtype.val (hk (a₁ := ⟨aeval z q, hq⟩) (a₂ := 0)
    (h.trans (map_zero ρ).symm))

end Specialization

end TarskiLift
end
end

-- StandardLift.lean
section
noncomputable section
namespace TarskiLift
open MvPolynomial TarskiExponentialFunctionProblem ArchimedeanClass

variable {n l : ℕ} {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]

def boundedAlgebra (K : Type) [Field K] [LinearOrder K] [IsOrderedRing K] :
    Subalgebra ℚ K := {
  carrier := {x | 0 ≤ mk x}, add_mem' {x y} (hx : 0 ≤ mk x) (hy : 0 ≤ mk y) := (le_min hx hy).trans (min_le_mk_add x y)
  mul_mem' {x y} (hx : 0 ≤ mk x) (hy : 0 ≤ mk y) := add_nonneg hx hy
  algebraMap_mem' q := mk_ratCast_nonneg q }

def residue (K : Type) [Field K] [LinearOrder K] [IsOrderedRing K] :
    boundedAlgebra K →ₐ[ℚ] ℝ where
  toFun x := stdPart x.val
  map_one' := stdPart_one
  map_mul' x y := stdPart_mul x.property y.property
  map_zero' := stdPart_zero
  map_add' x y := stdPart_add x.property y.property
  commutes' q := stdPart_ratCast q

def BoundedField {ι : Type} (z : ι → K) : Prop :=
  ∀ x ∈ IntermediateField.adjoin ℚ (Set.range z), 0 ≤ mk x

theorem BoundedField.coord {ι : Type} {z : ι → K} (h : BoundedField z) (i : ι) :
    0 ≤ mk (z i) :=
  h _ (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))

theorem stdPart_aeval {ι : Type} (z : ι → K) (hf : ∀ i, 0 ≤ mk (z i))
    (q : MvPolynomial ι ℚ) :
    stdPart (aeval z q) = aeval (stdPart ∘ z) q := by
  let w : ι → boundedAlgebra K := fun i ↦ ⟨z i, hf i⟩
  have he : (aeval z q) = (boundedAlgebra K).val (aeval w q) :=
    (comp_aeval_apply w (boundedAlgebra K).val q).symm
  rw [he]
  exact comp_aeval_apply w (residue K) q

theorem boundedField_iff {ι : Type} (z : ι → K) (hf : ∀ i, 0 ≤ mk (z i)) :
    BoundedField z ↔ ∀ q : MvPolynomial ι ℚ, aeval (stdPart ∘ z) q = 0 → aeval z q = 0 := by
  constructor
  · intro h q hq
    rw [← stdPart_aeval z hf q] at hq
    have ha : aeval z q ∈ Algebra.adjoin ℚ (Set.range z) := by
      rw [← aeval_range]
      exact ⟨q,rfl⟩
    have hb : aeval z q ∈ IntermediateField.adjoin ℚ (Set.range z) :=
      IntermediateField.algebra_adjoin_le_adjoin _ _ ha
    by_contra hn
    have hm := stdPart_mul (h _ hb) (h _ (inv_mem hb))
    rw [mul_inv_cancel₀ hn, stdPart_one, hq, zero_mul] at hm
    exact one_ne_zero hm
  · intro h x hx
    have halg : Algebra.adjoin ℚ (Set.range z) ≤ boundedAlgebra K := by
      apply Algebra.adjoin_le
      rintro _ ⟨i,rfl⟩
      exact hf i
    obtain ⟨a,ha,b,hb,rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    by_cases hzero : b = 0
    · simp [hzero]
    have hstd : stdPart b ≠ 0 := by
      intro hh
      rw [← aeval_range] at hb
      obtain ⟨q,rfl⟩ := hb
      change stdPart (aeval z q) = 0 at hh
      rw [stdPart_aeval z hf] at hh
      exact hzero (h q hh)
    have hmk : mk b = 0 := not_not.mp (stdPart_eq_zero.not.mp hstd)
    rw [div_eq_mul_inv, mk_mul, mk_inv, hmk, neg_zero, add_zero]
    exact halg ha

theorem boundedField_of_regular_lift (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (P : Equations n l) (z : Coordinates n l → K)
    (hf : ∀ i, 0 ≤ mk (z i)) (hz : ∀ k, aeval z (P k) = 0)
    (hreg : (expJac g P (stdPart ∘ z)).det ≠ 0)
    (hexp : ∀ i, stdPart (z (.inr i)) = Real.exp (stdPart (z (.inl (g i)))))
    (hli : LinearIndependent ℚ (fun i ↦ stdPart (z (.inl (g i))))) :
    BoundedField z := by
  let w : Coordinates n l → boundedAlgebra K := fun i ↦ ⟨z i, hf i⟩
  have he (q : MvPolynomial (Coordinates n l) ℚ) :
      (boundedAlgebra K).val (aeval w q) = aeval z q :=
    comp_aeval_apply w (boundedAlgebra K).val q
  have hw (k : Fin n) : aeval w (P k) = 0 :=
    Subtype.ext ((he (P k)).trans (hz k))
  rw [boundedField_iff z hf]
  intro q hq
  have h := (regular_lift_relations sc (residue K) g P w hw hreg hexp hli q).mp hq
  rw [← he, h, map_zero]

theorem existsUnique_independent_lift (sc : RealSchanuelConjecture)
    (g : Fin l → Fin n) (P : Equations n l) (a : Coordinates n l → ℝ)
    (G : (Coordinates n l → K) → Prop)
    (hreg : (expJac g P a).det ≠ 0)
    (hexp : ∀ i, a (.inr i) = Real.exp (a (.inl (g i))))
    (hli : LinearIndependent ℚ (fun i ↦ a (.inl (g i))))
    (hlift : ∃! z, G z ∧ stdPart ∘ z = a ∧ (∀ i, 0 ≤ mk (z i)) ∧
      ∀ k, aeval z (P k) = 0) :
    ∃! z, G z ∧ stdPart ∘ z = a ∧ BoundedField z := by
  obtain ⟨z, ⟨hG, ha, hf, hz⟩, hu⟩ := hlift
  subst a
  refine ⟨z, ⟨hG, rfl, boundedField_of_regular_lift sc g P z hf hz hreg hexp hli⟩, ?_⟩
  rintro y ⟨hy, he, hb⟩
  refine hu y ⟨hy, he, hb.coord, fun k ↦ ?_⟩
  apply (boundedField_iff y hb.coord).mp hb
  rw [he, ← stdPart_aeval z hf, hz, stdPart_zero]

end TarskiLift
end
end

-- Difference.lean
section
noncomputable section
open ArchimedeanClass MvPolynomial
namespace TarskiLift
variable {K : Type} [Field K] [LinearOrder K] [IsOrderedRing K]
  {ι : Type} [Fintype ι] {F : K → K} {n l : ℕ}

theorem fd_poly (z w : ι → K) (d : K) (hz : ∀ i, 0 ≤ mk (z i))
    (hw : ∀ i, 0 ≤ mk (w i)) (he : stdPart ∘ w = stdPart ∘ z)
    (hd : ∀ i, 0 ≤ mk ((z i - w i) / d)) (p : MvPolynomial ι ℚ) :
    0 ≤ mk ((aeval z p - aeval w p) / d) ∧
    stdPart ((aeval z p - aeval w p) / d) =
      ∑ i, aeval (stdPart ∘ z) (pderiv i p) * stdPart ((z i - w i) / d) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm, add_div]
    refine ⟨(le_min hp.1 hq.1).trans (min_le_mk_add _ _), ?_⟩
    simp only [stdPart_add hp.1 hq.1, hp.2, hq.2, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hf : 0 ≤ mk (aeval w p) := by
      let v : ι → boundedAlgebra K := fun i ↦ ⟨w i,hw i⟩
      rw [← show (boundedAlgebra K).val (aeval v p) = aeval w p from
        comp_aeval_apply v (boundedAlgebra K).val p]
      exact (aeval v p).property
    rw [map_mul, map_mul, aeval_X, aeval_X, show
        (aeval z p * z j - aeval w p * w j) / d =
        (aeval z p - aeval w p) / d * z j + aeval w p * ((z j - w j) / d) by ring]
    have h₁ : 0 ≤ mk ((aeval z p - aeval w p) / d * z j) := add_nonneg hp.1 (hz j)
    have h₂ : 0 ≤ mk (aeval w p * ((z j - w j) / d)) := add_nonneg hf (hd j)
    refine ⟨(le_min h₁ h₂).trans (min_le_mk_add _ _), ?_⟩
    rw [stdPart_add h₁ h₂, stdPart_mul hp.1 (hz j), stdPart_mul hf (hd j), hp.2,
      stdPart_aeval w hw, he]
    simp only [pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, aeval_X,
      Function.comp_apply, Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      ring
    · rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [pderiv_X_of_ne (Ne.symm hi)]
      · simp

theorem exp_lower (h : TarskiDC.ExpLaws F) (x y : K) :
    F y * (x - y) ≤ F x - F y := by
  have hx := mul_le_mul_of_nonneg_left (h.tangent (x-y)) (h.pos y).le
  rw [← h.add, add_sub_cancel] at hx
  linarith

theorem fd_exp (h : TarskiDC.ExpLaws F) {x y d : K} (hd : 0 < d)
    (hx : 0 ≤ mk (F x)) (hy : 0 ≤ mk (F y)) (he : stdPart (F y) = stdPart (F x))
    (hxy : 0 ≤ mk ((x-y)/d)) (hF : 0 ≤ mk ((F x - F y)/d)) :
    stdPart ((F x - F y)/d) = stdPart (F x) * stdPart ((x-y)/d) := by
  have h₁ : F y * ((x-y)/d) ≤ (F x - F y)/d := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (exp_lower h _ _) hd.le
  have h₂ : (F x - F y)/d ≤ F x * ((x-y)/d) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [exp_lower h y x]) hd.le
  have hl := stdPart_monotoneOn (show 0 ≤ mk (F y * ((x-y)/d)) from add_nonneg hy hxy) hF h₁
  have hu := stdPart_monotoneOn hF (show 0 ≤ mk (F x * ((x-y)/d)) from add_nonneg hx hxy) h₂
  rw [stdPart_mul hy hxy, he] at hl
  rw [stdPart_mul hx hxy] at hu
  exact le_antisymm hu hl

theorem unique_regular (h : TarskiDC.ExpLaws F) (g : Fin l → Fin n) (P : Equations n l)
    (z w : Coordinates n l → K) (hz : ∀ i, 0 ≤ mk (z i)) (hw : ∀ i, 0 ≤ mk (w i))
    (he : stdPart ∘ w = stdPart ∘ z)
    (ez : ∀ i, z (.inr i) = F (z (.inl (g i))))
    (ew : ∀ i, w (.inr i) = F (w (.inl (g i))))
    (pz : ∀ i, aeval z (P i) = 0) (pw : ∀ i, aeval w (P i) = 0)
    (hr : (expJac g P (stdPart ∘ z)).det ≠ 0) : z = w := by
  classical
  by_contra hne
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |z i - w i|)
    ⟨k,Finset.mem_univ _⟩
  let d := |z j - w j|
  have hd : 0 < d := (abs_pos.mpr (sub_ne_zero.mpr hk)).trans_le (hj k (Finset.mem_univ _))
  have hf (i) : 0 ≤ mk ((z i - w i) / d) := by
    have hb : |(z i - w i) / d| ≤ 1 := by
      rw [abs_div, abs_of_pos hd, div_le_one hd]
      exact hj i (Finset.mem_univ _)
    exact (le_min (show 0 ≤ mk (-1:K) by simp) (show 0 ≤ mk (1:K) by simp)).trans
      (min_le_mk_of_le_of_le (abs_le.mp hb).1 (abs_le.mp hb).2)
  let v := fun i ↦ stdPart ((z i - w i) / d)
  have hv : ∀ i, v i = 0 := by
    apply kernel_expJac g P (stdPart ∘ z) hr
    · intro i
      have hs := congrFun he (.inr i)
      have hl := hz (.inr i)
      have ht := hw (.inr i)
      have hm := hf (.inr i)
      simp only [v, smul_eq_mul, Function.comp_apply, ez, ew] at hs hl ht hm ⊢
      exact fd_exp h hd hl ht hs (hf _) hm
    · intro i
      have hh := (fd_poly z w d hz hw he hf (P i)).2
      rw [pz, pw, sub_zero, zero_div, stdPart_zero] at hh
      exact hh.symm
  have hvj := hv j
  have hn : z j - w j ≠ 0 := abs_pos.mp hd
  rcases lt_or_gt_of_ne hn with hs | hs
  · unfold v d at hvj
    rw [abs_of_neg hs, div_neg_eq_neg_div, div_self hn, stdPart_neg, stdPart_one] at hvj
    exact (by norm_num : (-1:ℝ) ≠ 0) hvj
  · simp [v, d, abs_of_pos hs, div_self hn] at hvj

end TarskiLift
end
end
