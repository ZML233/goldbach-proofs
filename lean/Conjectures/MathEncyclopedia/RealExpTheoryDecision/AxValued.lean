import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Ax
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxAlgebraic
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxAuto
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxDescent
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxTaylor

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- AxKaehler.lean
section
noncomputable section

universe u

namespace TarskiAxSupport.Fields

open IntermediateField Set KaehlerDifferential Module

variable {F : Type*} {E : Type u} [Field F] [Field E] {ι : Type*}

section Dual

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {x : ι → V}

theorem exists_linearMap (h : LinearIndependent F x) (y : ι → W) :
    ∃ f : V →ₗ[F] W, ∀ i, f (x i) = y i := by
  obtain ⟨f, hf⟩ := ((Basis.span h).constr F y).exists_extend
  refine ⟨f, fun i => ?_⟩
  have e := (DFunLike.congr_fun hf (Basis.span h i)).trans ((Basis.span h).constr_basis F y i)
  rw [Basis.span_apply] at e
  exact e

theorem li_iff_dual :
    LinearIndependent F x ↔ ∀ y : ι → F, ∃ f : V →ₗ[F] F, ∀ i, f (x i) = y i := by
  classical
  refine ⟨exists_linearMap, fun h => ?_⟩
  choose f hf using fun i => h (fun j => if i = j then 1 else 0)
  exact .of_pairwise_dual_eq_zero_one x f (fun i j hij => (hf i j).trans (ite_eq_right hij))
    (fun i => (hf i i).trans (ite_eq_left rfl))

end Dual

variable [Algebra F E]
  {s t : Set E} {x : E} {a : ι → E} {K L M : IntermediateField F E}

def dSpan (F : Type*) [Field F] [Algebra F E] (s : Set E) : Submodule E Ω[E⁄F] :=
  Submodule.span E (D F E '' s)

theorem dSpan_mono (h : s ⊆ t) : dSpan F s ≤ dSpan F t :=
  Submodule.span_mono (image_mono h)

theorem dSpan_le {S : Submodule E Ω[E⁄F]} : dSpan F s ≤ S ↔ ∀ x ∈ s, D F E x ∈ S := by
  rw [dSpan, Submodule.span_le, image_subset_iff]; rfl

theorem D_mem_dSpan (hx : x ∈ s) : D F E x ∈ dSpan F s :=
  dSpan_le.mp le_rfl x hx

section

variable (F s t a)

@[simp] theorem dSpan_empty : dSpan F (∅ : Set E) = ⊥ := by simp [dSpan]
@[simp] theorem dSpan_univ : dSpan F (univ : Set E) = ⊤ := by
  simp [dSpan, span_range_derivation]

theorem dSpan_range : dSpan F (range a) = Submodule.span E (range (D F E ∘ a)) := by
  rw [dSpan, range_comp]

theorem dSpan_union : dSpan F (s ∪ t) = dSpan F s ⊔ dSpan F t := by
  simp [dSpan, image_union, Submodule.span_union]

end

theorem le_ker_lift {V : Type*} [AddCommGroup V] [Module F V] [Module E V]
    [IsScalarTower F E V] {d : Derivation F E V} :
    dSpan F s ≤ LinearMap.ker d.liftKaehlerDifferential ↔ ∀ x ∈ s, d x = 0 := by
  simp only [dSpan_le, LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]

variable [CharZero E]

open FieldDerivation in
theorem ai_iff_li_differential :
    AlgebraicIndependent F a ↔ LinearIndependent E (D F E ∘ a) := by
  rw [algebraicIndependent_iff_deriv, li_iff_dual]
  refine forall_congr' fun y => ⟨fun ⟨d, h⟩ => ?_, fun ⟨f, h⟩ => ?_⟩
  · exact ⟨d.liftKaehlerDifferential,
      fun i => (d.liftKaehlerDifferential_comp_D (a i)).trans (h i)⟩
  exact ⟨f.compDer (D F E), h⟩

open FieldDerivation in
theorem mem_dSpan : D F E x ∈ dSpan F s ↔ x ∈ (adjoin F s).acl := by
  rw [mem_acl]
  constructor
  · intro hx
    refine isAlgebraic_iff_deriv_zero.mpr fun d => ?_
    have h : ∀ y ∈ s, (d.restrictScalars F) y = 0 := fun y hy =>
      d.map_algebraMap ⟨y, subset_adjoin F s hy⟩
    have := le_ker_lift.mpr h hx
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this
  · intro hx
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp fun f hf => ?_
    exact deriv_zero_of_isAlgebraic_adjoin (D := f.compDer (D F E)) hx
      (fun _ hy => (Submodule.mem_dualAnnihilator _).mp hf _ (D_mem_dSpan hy))

theorem D_eq_zero : D F E x = 0 ↔ IsAlgebraic F x := by
  rw [← Submodule.mem_bot E, ← dSpan_empty, mem_dSpan, adjoin_empty, acl_bot,
    mem_algebraicClosure_iff]

theorem mem_dSpan_field : D F E x ∈ dSpan F (K : Set E) ↔ x ∈ K.acl := by
  rw [mem_dSpan, adjoin_self]

theorem dSpan_le_iff : dSpan F s ≤ dSpan F t ↔ s ⊆ (adjoin F t).acl := by
  rw [dSpan_le]
  simp only [mem_dSpan]
  rfl

theorem dSpan_field_le : dSpan F (K : Set E) ≤ dSpan F (L : Set E) ↔ K ≤ L.acl := by
  rw [dSpan_le_iff, adjoin_self]; rfl

section

variable (F s K L)

@[simp] theorem dSpan_adjoin : dSpan F (adjoin F s : Set E) = dSpan F s :=
  le_antisymm (dSpan_le_iff.mpr (le_acl _)) (dSpan_mono (subset_adjoin ..))

theorem dSpan_sup :
    dSpan F (↑(K ⊔ L)) = dSpan F (K : Set E) ⊔ dSpan F (L : Set E) := by
  rw [← dSpan_union, ← dSpan_adjoin F (_ ∪ _), adjoin_union, adjoin_self, adjoin_self]

theorem dSpan_adjoinSet :
    dSpan F (K.adjoinSet s : Set E) = dSpan F (K : Set E) ⊔ dSpan F s := by
  rw [adjoinSet_eq, dSpan_sup, dSpan_adjoin]

@[simp] theorem dSpan_acl : dSpan F (K.acl : Set E) = dSpan F (K : Set E) :=
  le_antisymm (dSpan_field_le.mpr le_rfl) (dSpan_mono K.le_acl)

end

theorem dSpan_eq_top : dSpan F s = ⊤ ↔ (adjoin F s).acl = ⊤ := by
  rw [eq_top_iff, eq_top_iff, ← dSpan_univ, dSpan_le_iff]
  rfl

theorem tb_iff_li_span :
    IsTranscendenceBasis F a ↔ LinearIndependent E (D F E ∘ a) ∧
      Submodule.span E (range (D F E ∘ a)) = ⊤ := by
  rw [tb_iff, ai_iff_li_differential, ← dSpan_range, dSpan_eq_top]

def kaehlerBasis (ha : IsTranscendenceBasis F a) : Basis ι E Ω[E⁄F] :=
  Basis.mk (tb_iff_li_span.mp ha).1 (tb_iff_li_span.mp ha).2.ge

@[simp] theorem kaehlerBasis_apply (ha : IsTranscendenceBasis F a) (i : ι) :
    kaehlerBasis ha i = D F E (a i) :=
  Basis.mk_apply ..

variable (F E) in
theorem rank_kaehler : Module.rank E Ω[E⁄F] = Algebra.trdeg F E := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis F E
  rw [← ht.cardinalMk_eq_trdeg]
  exact Cardinal.lift_injective (kaehlerBasis ht).mk_eq_rank.symm

end TarskiAxSupport.Fields
end
end

-- AxRank.lean
section
namespace TarskiAx
open KaehlerDifferential

variable {ι τ C K : Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K]

theorem trdeg_of_separate
    (x y : ι → K) (t : τ → K)
    (hy : ∀ i, y i ≠ 0)
    (hlin : ∀ m : ι → ℤ, (∃ c : C, ∑ i, (m i : K) * x i = algebraMap C K c) → m = 0)
    (hconst : ∀ (z : K) (c : ι → K),
      (∀ d : Derivation C K K, d z = ∑ i, c i * ((y i)⁻¹ * d (y i) - d (x i))) →
      ∃ a : C, algebraMap C K a = z)
    (hsep : ∀ (g : τ → K) (c : ι → K),
      (∀ d : Derivation C K K, ∑ j, g j * d (t j) =
        ∑ i, c i * ((y i)⁻¹ * d (y i) - d (x i))) → ∀ j, g j = 0) :
    (↑(Fintype.card ι + Fintype.card τ) : Cardinal) ≤ Algebra.trdeg C K := by
  let ω := fun i => (y i)⁻¹ • D C K (y i) - D C K (x i)
  let S := Submodule.span K (Set.range ω)
  let J := {f : Ω[K⁄C] →ₗ[K] K // ∀ i, f (ω i) = 0}
  let e : J → Derivation C K K := fun f => linearMapEquivDerivation C K f.val
  have he (f : J) (i : ι) : e f (y i) = y i * e f (x i) := by
    change f.val (D C K (y i)) = y i * f.val (D C K (x i))
    have h := f.property i
    simp only [ω, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
    rw [← h, mul_inv_cancel_left₀ (hy i)]
  have hc (z : K) (hz : ∀ f, e f z = 0) : ∃ a : C, algebraMap C K a = z := by
    have hm : D C K z ∈ S := by
      by_contra h
      obtain ⟨f,hne,hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
      apply hne
      apply hz (Subtype.mk f ?_)
      intro i
      rw [← Submodule.mem_bot K, ← hf]
      exact ⟨ω i, Submodule.subset_span ⟨i, rfl⟩, rfl⟩
    obtain ⟨c, h⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hm
    apply hconst z c
    intro d
    simpa only [ω, map_sum, map_smul, map_sub, smul_eq_mul,
      Derivation.liftKaehlerDifferential_comp_D] using congrArg d.liftKaehlerDifferential h.symm
  have hω : LinearIndependent K ω := independent e hc x y hy he hlin
  have hli : LinearIndependent K (Sum.elim ω (fun j => D C K (t j))) := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    rw [Fintype.sum_sum_type] at ha
    simp only [Sum.elim_inl, Sum.elim_inr] at ha
    have ht : ∀ j, a (.inr j) = 0 := by
      apply hsep (fun j => a (.inr j)) (fun i => -a (.inl i))
      intro d
      simpa only [ω, map_sum, map_smul, map_sub, smul_eq_mul,
        Derivation.liftKaehlerDifferential_comp_D, map_neg, neg_mul, Finset.sum_neg_distrib]
        using congrArg d.liftKaehlerDifferential (eq_neg_of_add_eq_zero_right ha)
    simp only [ht, zero_smul, Finset.sum_const_zero, add_zero] at ha
    rintro (i|j)
    · exact Fintype.linearIndependent_iff.mp hω (fun i => a (.inl i)) ha i
    · exact ht j
  rw [← TarskiAxSupport.Fields.rank_kaehler, ← Fintype.card_sum, ← Cardinal.mk_fintype]
  exact hli.cardinal_le_rank

end TarskiAx
end

-- AxApprox.lean
section
namespace TarskiAx
noncomputable section

variable {ι τ C K Γ : Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation K Γ}

omit [CharZero C] [CharZero K] in
theorem no_integral_constant (H : Scale C v) {x : ι → K}
    (hx : ∀ i, v (x i) < 1)
    (hlin : ∀ m : ι → ℤ, (∑ i, m i • x i) = 0 → m = 0)
    (m : ι → ℤ) (hm : ∃ c : C, ∑ i, (m i : K) * x i = algebraMap C K c) : m = 0 := by
  obtain ⟨c,hc⟩ := hm
  apply hlin
  simp only [zsmul_eq_mul, hc]
  suffices c = 0 by rw [this, map_zero]
  by_contra hn
  have h : v (∑ i, (m i : K) * x i) < 1 := by
    apply v.map_sum_lt one_ne_zero
    intro i _
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right (H.int_le (m i)) (show 0 ≤ v (x i) from zero_le)) (hx i)
  rw [hc, H.unit _ hn] at h
  exact h.false

omit [CharZero K] in
private theorem detect_columns (H : Scale C v)
    (t : τ → K) (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0)
    (g : τ → K)
    (h : ∀ (χ : Weight v) (δ : Γ), 0 < δ → ∃ d : Derivation C K K,
      (∀ j, Good χ d (t j)) ∧ v (∑ j, g j * d (t j)) < δ)
    (j : τ) : g j = 0 := by
  classical
  by_contra hn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => v (g i * t i)) ⟨j, Finset.mem_univ _⟩
  have hp : 0 < v (g i * t i) :=
    (vpos v (mul_ne_zero hn (ht j))).trans_le (hi j (Finset.mem_univ j))
  obtain ⟨χ,hχ,hχ'⟩ := coordinate_weight H t ht hind i
  obtain ⟨d,hd,hd'⟩ := h χ _ hp
  have he : v (d (t i)) = v (t i) := by
    apply v.map_eq_of_sub_lt
    simpa only [hχ, one_mul] using hd i (ht i)
  have hgi : v (g i * d (t i)) = v (g i * t i) := by rw [map_mul,he,← map_mul]
  have hsum : v (∑ j, g j * d (t j)) = v (g i * d (t i)) := by
    apply v.map_sum_eq_of_lt (Finset.mem_univ i)
    intro k hk
    have hki : k ≠ i := by simpa using hk
    have he' : v (d (t k)) < v (t k) := by
      simpa only [hχ' k hki, zero_mul, sub_zero] using hd k (ht k)
    rw [hgi]
    rcases eq_or_ne (g k) 0 with hk|hk
    · rw [hk,zero_mul,map_zero]; exact hp
    apply lt_of_lt_of_le _ (hi k (Finset.mem_univ k))
    rw [map_mul,map_mul]
    exact mul_lt_mul_of_pos_left he' (vpos v hk)
  exact hd'.ne (hsum.trans hgi)

theorem rank_of_approx (H : Scale C v) (hE : ∀ χ : Weight v, Approx C χ)
    (x y : ι → K) (t : τ → K)
    (hx : ∀ i, v (x i) < 1)
    (hy : ∀ i, v (y i) = 1)
    (htaylor : ∀ i (n : ℕ), v (y i - ∑ k ∈ Finset.range (n+1),
      x i ^ k / (k.factorial : K)) ≤ v (x i) ^ (n+1))
    (hlin : ∀ m : ι → ℤ, (∑ i, m i • x i) = 0 → m = 0)
    (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0) :
    (↑(Fintype.card ι + Fintype.card τ) : Cardinal) ≤ Algebra.trdeg C K := by
  classical
  apply trdeg_of_separate x y t (fun i => vne v ((hy i).trans_ne one_ne_zero))
    (no_integral_constant H hx hlin)
  · intro z c hz
    have h (a : C) (ha : v (z - algebraMap C K a) ≠ 1) : algebraMap C K a = z := by
      let w := z - algebraMap C K a
      by_contra hn
      have hw : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
      obtain ⟨χ,hχ⟩ := detecting_weight H w hw ha
      obtain ⟨d,hd,hb⟩ := small_disc H (hE χ) x y hx hy htaylor c (vpos v hw) {w}
      have he : v (d w) = v w := by
        apply v.map_eq_of_sub_lt
        simpa only [hχ,one_mul] using hd w (by simp) hw
      rw [show d w = d z by simp [w], hz] at he
      exact hb.ne he
    by_cases hu : v z = 1
    · obtain ⟨a,ha⟩ := H.residue z hu.le
      exact ⟨a, h a ha.ne⟩
    exact ⟨0, h 0 (by simpa)⟩
  · intro g c hg
    apply detect_columns H t ht hind g
    intro χ δ hδ
    obtain ⟨d,hd,hb⟩ := small_disc H (hE χ) x y hx hy htaylor c hδ (Finset.univ.image t)
    exact ⟨d, fun j => hd _ (by simp), by rw [hg]; exact hb⟩

end
end TarskiAx
end

-- AxValued.lean
section
namespace TarskiAx
variable {ι τ C K Γ : Type} [Fintype ι] [Fintype τ] [Field K] [CharZero K]
  [Field C] [CharZero C] [Algebra C K] [LinearOrderedCommGroupWithZero Γ]

theorem rank_one [IsAlgClosed K] (v : Valuation K Γ) (hsurj : Function.Surjective v)
    (hunit : ∀ a : C, a ≠ 0 → v (algebraMap C K a) = 1)
    (hres : ∀ z : K, v z ≤ 1 → ∃ a : C, v (z - algebraMap C K a) < 1)
    (harch : ∀ z w : K, 1 < v z → ∃ n : ℕ, v w < v z ^ n)
    (x y : ι → K) (t : τ → K)
    (hx : ∀ i, v (x i) < 1)
    (hy : ∀ i, v (y i) = 1)
    (htaylor : ∀ i (n : ℕ), v (y i - ∑ k ∈ Finset.range (n+1),
      x i ^ k / (k.factorial : K)) ≤ v (x i) ^ (n+1))
    (hlin : ∀ m : ι → ℤ, (∑ i, m i • x i) = 0 → m = 0)
    (ht : ∀ j, t j ≠ 0)
    (hind : ∀ m : τ → ℤ, (∏ j, v (t j) ^ m j) = 1 → m = 0) :
    (↑(Fintype.card ι + Fintype.card τ) : Cardinal) ≤ Algebra.trdeg C K := by
  have H := scale_of_surj hsurj hunit hres harch
  exact rank_of_approx H (approximate_euler H) x y t hx hy htaylor hlin ht hind

end TarskiAx
end
