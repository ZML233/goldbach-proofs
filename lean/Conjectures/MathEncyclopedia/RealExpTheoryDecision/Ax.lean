import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxAuto
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxDescent
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxEuler
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.AxPuiseux

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- AxResidue.lean
section
noncomputable section

namespace TarskiAxSupport.Schanuel.Ax

open LaurentSeries

variable {k : Type} [Field k]

section Euler

open HahnSeries

private lemma coeff_dlog (s : k⸨X⸩) : (euler s / s).coeff 0 = (s.order : k) := by
  by_cases hs : s = 0
  · simp [hs]
  have eq : s.order + (s⁻¹).order = 0 := by
    rw [← order_mul hs (inv_ne_zero hs), mul_inv_cancel₀ hs, order_one]
  have a := hasOrder_order s
  have b := hasOrder_order (s⁻¹)
  rw [div_eq_mul_inv, ← eq, a.euler.coeff_mul_add b, coeff_euler,
      mul_assoc, ← a.coeff_mul_add b, mul_inv_cancel₀ hs, eq]
  simp

private def eulerDer : Derivation k k⸨X⸩ k⸨X⸩ :=
  Derivation.mk' euler (by
    intro a b
    rw [smul_eq_mul, smul_eq_mul, euler_mul, mul_comm (euler a), add_comm])

private lemma transc [CharZero k] : Transcendental k (single (1 : ℤ) (1 : k)) := by
  intro h
  have res := coeff_dlog (single (1 : ℤ) (1 : k))
  rw [show euler _ = 0 from FieldDerivation.deriv_zero_of_isAlgebraic eulerDer h,
    order_single one_ne_zero] at res
  simp at res

end Euler

variable {F E L : Type} [Field F] [Field E] [Field L]

private lemma extend [Algebra F E] [Algebra.IsAlgebraic F E] [IsAlgClosed L]
    (φ : F →+* L) :
    ∃ g : E →+* L, ∀ a, g (algebraMap F E a) = φ a :=
  letI := φ.toAlgebra
  let g : E →ₐ[F] L := IsAlgClosed.lift
  ⟨g.toRingHom, g.commutes⟩

section Expand

open HahnSeries

variable [CharZero k] [IsAlgClosed k]
  [Algebra k⸨X⸩ E] [Algebra.IsAlgebraic k⸨X⸩ E] [IsAlgClosed E]

private lemma expand_in (s : Set E) (hs : s.Finite) :
    ∃ (g : E →+* E) (e : ℕ+),
      (∀ x, g (algebraMap k⸨X⸩ E x) = algebraMap k⸨X⸩ E (expand e x)) ∧
      ∀ a ∈ s, ∃ x, algebraMap k⸨X⸩ E x = g a := by
  let L := IntermediateField.adjoin k⸨X⸩ s
  have := hs.to_subtype
  have : FiniteDimensional k⸨X⸩ L :=
    IntermediateField.finiteDimensional_adjoin fun a _ => Algebra.IsIntegral.isIntegral _
  obtain ⟨e, φ, hφ⟩ := MumfordTate.Puiseux.exists_expand_lift k L
  obtain ⟨g, hg⟩ := extend (E := E) ((algebraMap k⸨X⸩ E).comp φ)
  refine ⟨g, e, fun x => ?_, fun a ha => ?_⟩
  · rw [IsScalarTower.algebraMap_apply k⸨X⸩ L E x, hg, RingHom.comp_apply]
    exact congrArg _ (DFunLike.congr_fun hφ x)
  · exact ⟨_, (hg ⟨a, IntermediateField.subset_adjoin _ _ ha⟩).symm⟩

private lemma move [Algebra L F] (u : F →+* k)
    {x : F} (hx : Transcendental L x) (s : Set F) (hs : s.Finite) :
    ∃ (f : F →+* E) (e : ℕ+),
      (∀ a : L, f (algebraMap L F a) =
        algebraMap k⸨X⸩ E (C (u (algebraMap L F a)))) ∧
      f x = algebraMap k⸨X⸩ E (single (e : ℤ) 1) ∧
      ∀ a ∈ s, ∃ t, algebraMap k⸨X⸩ E t = f a := by
  let := (u.comp (algebraMap L F)).toAlgebra
  let j := algebraMap k⸨X⸩ E
  let := (j.comp (algebraMap L k⸨X⸩)).toAlgebra
  have : IsScalarTower L k⸨X⸩ E := .of_algebraMap_eq fun _ => rfl
  let ι : F →ₐ[L] E := { j.comp (C.comp u) with commutes' := fun _ => rfl }
  have h1 : Transcendental L (ι x) :=
    fun h => hx ((isAlgebraic_algHom_iff ι ι.injective).mp h)
  have h2 : Transcendental L (j (single 1 1)) :=
    fun h => (transc.restrictScalars (algebraMap L k).injective)
      ((isAlgebraic_algebraMap_iff j.injective).mp h)
  obtain ⟨σ, hσ⟩ := Fields.exists_auto_transcendental h1 h2
  let h := σ.toAlgHom.comp ι
  obtain ⟨g, e, hg, hgs⟩ := expand_in (k := k) (h '' s) (hs.image h)
  refine ⟨g.comp h.toRingHom, e, fun a => ?_, ?_, fun a ha => hgs _ ⟨a, ha, rfl⟩⟩
  · change g (h _) = _
    rw [h.commutes]
    exact (hg (C (u (algebraMap L F a)))).trans (congrArg _ (expand_C _ _))
  · change g (σ (ι x)) = _
    rw [hσ, show j = algebraMap _ _ from rfl, hg, expand_single, mul_one]

end Expand

section Projection

variable {ι : Type} [CharZero F] [CharZero E]

section

variable [Algebra F E]

lemma project (y z : ι → F) (D : Derivation ℚ E E) (p : E →ₗ[F] F) :
    ∃ D' : Derivation ℚ F F,
      (∀ a, D' a = p (D (algebraMap F E a))) ∧
      ∀ i, p (disc ((algebraMap F E) ∘ y) ((algebraMap F E) ∘ z) D i) = disc y z D' i := by
  let d := p.restrictScalars ℚ ∘ₗ D.toLinearMap ∘ₗ (Algebra.linearMap F E).restrictScalars ℚ
  let D' := Derivation.mk' d (by
    intro a b
    change p (D (algebraMap F E _)) = _
    rw [map_mul, Derivation.leibniz, map_add, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul, map_smul, map_smul]
    rfl)
  refine ⟨D', fun _ => rfl, fun i => ?_⟩
  rw [disc_apply, Function.comp_apply, Function.comp_apply, map_sub, div_eq_inv_mul,
    ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul, ← div_eq_inv_mul]
  rfl
end

private lemma project_dot [Fintype ι] (L : IntermediateField ℚ F)
    (y z c : ι → F) (f : F →+* E) (D : Derivation ℚ E E)
    (h : ∀ d : Derivation ℚ F F, (∀ x ∈ L, d x = 0) → c ⬝ᵥ disc y z d = 0)
    (hD : ∀ x ∈ L, D (f x) = 0) :
    (f ∘ c) ⬝ᵥ disc (f ∘ y) (f ∘ z) D = 0 := by
  let := f.toAlgebra
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro p
  obtain ⟨d, hd, hd'⟩ := project y z D p
  change p (((algebraMap F E) ∘ c) ⬝ᵥ
    disc ((algebraMap F E) ∘ y) ((algebraMap F E) ∘ z) D) = 0
  simp_rw [dotProduct, map_sum, Function.comp_apply, ← Algebra.smul_def, map_smul, hd']
  apply h d
  intro x hx
  rw [hd, show D (algebraMap F E x) = 0 from hD x hx, map_zero]
end Projection

variable [CharZero F] [CharZero E]

lemma prolong (d : Derivation ℚ F F) (f : F →+* E) :
    ∃ D : Derivation ℚ E E, ∀ x, D (f x) = f (d x) := by
  let := f.toAlgebra
  obtain ⟨D, h, -⟩ := FieldDerivation.extend_derivation (E := E) algebraicIndependent_empty d 0
  exact ⟨D, h⟩

variable {ι : Type} [Fintype ι]

open HahnSeries

section Residue
variable [CharZero k]

private lemma laurent_relation [Algebra k⸨X⸩ E] (L : IntermediateField ℚ F)
    (y z c : ι → F) (f : F →+* E) (u : F →+* k)
    (hf : ∀ a ∈ L, f a = algebraMap k⸨X⸩ E (C (u a)))
    (Y Z : ι → k⸨X⸩)
    (hY : ∀ i, algebraMap k⸨X⸩ E (Y i) = f (y i))
    (hZ : ∀ i, algebraMap k⸨X⸩ E (Z i) = f (z i))
    (hc : ∀ i, c i ∈ L)
    (hw : ∀ d : Derivation ℚ F F, (∀ a ∈ L, d a = 0) → c ⬝ᵥ disc y z d = 0) :
    c ⬝ᵥ (fun i => ((Y i).order : F)) = 0 := by
  obtain ⟨D, hD⟩ := prolong (eulerDer.restrictScalars ℚ) (algebraMap k⸨X⸩ E)
  change ∀ t, D _ = algebraMap _ _ (euler t) at hD
  have h : ∑ i, C (u (c i)) * (euler (Z i) - euler (Y i) / Y i) = 0 := by
    apply (algebraMap k⸨X⸩ E).injective
    have hc' i := (hf _ (hc i)).symm
    simp_rw [map_zero, map_sum, map_mul, hc', map_sub, map_div₀, ← hD, hY, hZ]
    exact project_dot L y z c f D hw fun a ha => by rw [hf a ha, hD, euler_C, map_zero]
  have r := congrArg (fun t => t.coeff 0) h
  apply u.injective
  simpa [coeff_sum, coeff_dlog, dotProduct] using r

theorem residue
    (L : IntermediateField ℚ F)
    (y z : ι → F) (i : ι) (hi : Transcendental L (y i)) :
    ∃ m : ι → ℤ, m i ≠ 0 ∧ (∀ j, y j = 1 → m j = 0) ∧
      ∀ c : ι → F, (∀ j, c j ∈ L) →
      (∀ d : Derivation ℚ F F, (∀ a ∈ L, d a = 0) → c ⬝ᵥ disc y z d = 0) →
      c ⬝ᵥ (fun j => (m j : F)) = 0 := by
  let k := AlgebraicClosure F
  let u := algebraMap F k
  let E := AlgebraicClosure k⸨X⸩
  obtain ⟨f, e, hf, hi, hm⟩ := move (E := E) u hi _
    ((Set.finite_range y).union (Set.finite_range z))
  choose Y hY using fun j => hm (y j) (.inl ⟨j, rfl⟩)
  choose Z hZ using fun j => hm (z j) (.inr ⟨j, rfl⟩)
  have hyi := (algebraMap k⸨X⸩ E).injective ((hY i).trans hi)
  refine ⟨fun j => (Y j).order, ?_, fun j hj => ?_, fun c =>
    laurent_relation L y z c f u (fun a ha => hf ⟨a, ha⟩) Y Z hY hZ⟩
  all_goals dsimp only
  · rw [hyi, order_single one_ne_zero]
    positivity
  · have h : Y j = 1 := (algebraMap k⸨X⸩ E).injective (by rw [hY, hj, map_one, map_one])
    rw [h, order_one]

end Residue

end TarskiAxSupport.Schanuel.Ax
end
end

-- AxIntegral.lean
section
open TarskiAxSupport.Schanuel
namespace TarskiAx

variable {ι K : Type} [Field K] [CharZero K] [Fintype ι]

theorem integerRow (c : ι → K) (hc : c ≠ 0) :
    ∃ n : ι → ℤ, n ≠ 0 ∧
      ∀ m : ι → ℤ, c ⬝ᵥ (fun i => (m i : K)) = 0 →
        (fun i => (n i : K)) ⬝ᵥ (fun i => (m i : K)) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hc
  have hh : ¬ ∀ p : Module.Dual ℚ K, p (c i) = 0 :=
    fun h => hi ((Module.forall_dual_apply_eq_zero_iff ℚ _).mp h)
  obtain ⟨p,hp⟩ := not_forall.mp hh
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ)
    (fun j => p (c j))
  have hq (j) : ∃ n : ℤ, (n : ℚ) = ((a : ℤ) : ℚ) * p (c j) := by
    obtain ⟨n, hn⟩ := ha j
    refine ⟨n, ?_⟩
    change (n : ℚ) = (a : ℤ) • p (c j) at hn
    rwa [zsmul_eq_mul] at hn
  choose n hn using hq
  refine ⟨n, ?_, ?_⟩
  · have hpos : 0 < (a : ℤ) := a.2
    intro hzero
    have hne : (n i : ℚ) ≠ 0 := by
      rw [hn]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hpos.ne') hp
    exact hne (by simp [hzero])
  · intro m hm
    have hr : ∑ j, p (c j) * (m j : ℚ) = 0 := by
      have hh := congrArg p hm
      simp only [dotProduct, map_sum, map_zero] at hh
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hh
      rw [mul_comm, ← zsmul_eq_mul, mul_comm, ← zsmul_eq_mul, map_zsmul]
    have hz : ∑ j, n j * m j = 0 := by
      apply Int.cast_injective (α := ℚ)
      simp only [Int.cast_sum, Int.cast_mul, hn, mul_assoc, ← Finset.mul_sum, hr, mul_zero,
        Int.cast_zero]
    simpa only [dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_zero] using
      congrArg (Int.cast : ℤ → K) hz

omit [Fintype ι] in

theorem log_prod (D : Derivation ℚ K K) (y : ι → K) (hy : ∀ i, y i ≠ 0)
    (n : ι → ℤ) (s : Finset ι) :
    D (∏ i ∈ s, y i ^ n i) / (∏ i ∈ s, y i ^ n i) =
      ∑ i ∈ s, (n i : K) * (D (y i) / y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h1 : ∏ j ∈ s, y j ^ n j ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy j)
    have h2 : y i ^ n i ≠ 0 := zpow_ne_zero _ (hy i)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ← ih, D.leibniz, smul_eq_mul,
      smul_eq_mul, D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ (hy i), zpow_one]
    have h3 := hy i
    field_simp
    ring

theorem disc_prod (E : Derivation ℚ K K) (x y : ι → K) (hy : ∀ i, y i ≠ 0)
    (n : ι → ℤ) :
    E (∑ i, (n i : K) * x i) - E (∏ i, y i ^ n i) / (∏ i, y i ^ n i) =
      (fun i => (n i : K)) ⬝ᵥ disc y x E := by
  rw [map_sum, log_prod E y hy n]
  simp only [dotProduct, disc_apply, mul_sub, Finset.sum_sub_distrib, E.leibniz,
    E.map_intCast, mul_zero, add_zero, smul_eq_mul]

theorem integralTest (L : IntermediateField ℚ K) (x y : ι → K)
    (hy : ∀ i, y i ≠ 0) (n : ι → ℤ)
    (hn : Transcendental L (∏ i, y i ^ n i)) :
    ∃ m : ι → ℤ, (fun i => (n i : K)) ⬝ᵥ (fun i => (m i : K)) ≠ 0 ∧
      ∀ c : ι → K, (∀ i, c i ∈ L) → Annihilates L x y c →
        c ⬝ᵥ (fun i => (m i : K)) = 0 := by
  let Y : Option ι → K := fun a => a.elim (∏ i, y i ^ n i) y
  let X : Option ι → K := fun a => a.elim (∑ i, (n i : K) * x i) x
  obtain ⟨u,hu,_,h⟩ := Ax.residue L Y X none hn
  refine ⟨fun i => u (some i), ?_, ?_⟩
  · let b : Option ι → K := fun a => a.elim (-1) (fun i => (n i : K))
    have hv : ∀ a, b a ∈ L := by
      rintro (_ | i)
      · exact L.neg_mem L.one_mem
      · exact L.intCast_mem (n i)
    have ht := h b hv (by
      intro E _
      rw [dotProduct, Fintype.sum_option]
      change (-1) * (E (∑ i, (n i : K) * x i) -
          E (∏ i, y i ^ n i) / (∏ i, y i ^ n i)) +
        ((fun i => (n i : K)) ⬝ᵥ disc y x E) = 0
      rw [disc_prod E x y hy n, neg_one_mul, neg_add_cancel])
    rw [dotProduct, Fintype.sum_option] at ht
    change (-1) * (u none : K) + ((fun i => (n i : K)) ⬝ᵥ
      (fun i => (u (some i) : K))) = 0 at ht
    intro hz
    rw [hz, add_zero, neg_one_mul, neg_eq_zero] at ht
    exact hu (Int.cast_eq_zero.mp ht)
  · intro c hc hr
    let b : Option ι → K := fun a => a.elim 0 c
    have hv : ∀ a, b a ∈ L := by
      rintro (_ | i)
      · exact L.zero_mem
      · exact hc i
    have ht := h b hv (by
      intro E hE
      rw [dotProduct, Fintype.sum_option]
      change 0 * _ + c ⬝ᵥ disc y x E = 0
      rw [zero_mul, zero_add, hr E hE])
    rw [dotProduct, Fintype.sum_option] at ht
    change 0 * _ + c ⬝ᵥ (fun i => (u (some i) : K)) = 0 at ht
    rwa [zero_mul, zero_add] at ht

end TarskiAx
end

-- Ax.lean
section
namespace TarskiAx
open TarskiAxSupport TarskiAxSupport.Schanuel

variable {ι J C K : Type} [Fintype ι] [Field K] [CharZero K]

private theorem product_transcendental (L : IntermediateField ℚ K)
    (D : J → Derivation ℚ K K) (hc : ∀ a, a ∈ L ↔ ∀ j, D j a = 0)
    (x y : ι → K) (hy : ∀ i, y i ≠ 0) (hd : ∀ j, disc y x (D j) = 0)
    (n : ι → ℤ) (hn : (∑ i, (n i : K) * x i) ∉ L) :
    Transcendental L (∏ i, y i ^ n i) := by
  intro h
  apply hn
  apply (hc _).mpr
  intro j
  have hz : D j (∏ i, y i ^ n i) = 0 :=
    FieldDerivation.deriv_zero_of_isAlgebraic_adjoin
      (s := (L : Set K)) (by rwa [IntermediateField.adjoin_self]) (fun a ha => (hc a).mp ha j)
  have ht := disc_prod (D j) x y hy n
  rw [hz, zero_div, sub_zero, hd, dotProduct_zero] at ht
  exact ht

private theorem no_relation (L : IntermediateField ℚ K)
    (D : J → Derivation ℚ K K) (hc : ∀ a, a ∈ L ↔ ∀ j, D j a = 0)
    (x y : ι → K) (hy : ∀ i, y i ≠ 0) (hd : ∀ j, disc y x (D j) = 0)
    (hlin : ∀ n : ι → ℤ, (∑ i, (n i : K) * x i) ∈ L → n = 0)
    (c : ι → K) (h : Annihilates L x y c) : c = 0 := by
  by_contra hne
  obtain ⟨b, hb, hbL, hr⟩ := descend D hc hd h hne
  obtain ⟨n, hn, hn'⟩ := integerRow b hb
  have ht := product_transcendental L D hc x y hy hd n (fun h => hn (hlin n h))
  obtain ⟨m, hm, hm'⟩ := integralTest L x y hy n ht
  exact hm (hn' m (hm' b hbL hr))

variable [Field C] [CharZero C] [Algebra C K]

omit [CharZero C] in
private theorem lift_test (E : Derivation ℚ K K) (hE : ∀ a : C, E (algebraMap C K a) = 0) :
    ∃ E' : Derivation C K K, ∀ z, E' z = E z := by
  let E' : Derivation C K K :=
    { toFun := E
      map_add' := map_add E
      map_smul' := by
        intro a z
        simp only [RingHom.id_apply, Algebra.smul_def, E.leibniz, hE, Algebra.algebraMap_self,
          mul_zero, add_zero]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  exact ⟨E', fun _ => rfl⟩

theorem independent (D : J → Derivation C K K)
    (hc : ∀ a : K, (∀ j, D j a = 0) → ∃ c : C, algebraMap C K c = a)
    (x y : ι → K) (hy : ∀ i, y i ≠ 0)
    (he : ∀ j i, D j (y i) = y i * D j (x i))
    (hlin : ∀ m : ι → ℤ, (∃ c : C, ∑ i, (m i : K) * x i = algebraMap C K c) → m = 0) :
    LinearIndependent K (fun i => (y i)⁻¹ • KaehlerDifferential.D C K (y i) -
      KaehlerDifferential.D C K (x i)) := by
  let L := (IsScalarTower.toAlgHom ℚ C K).fieldRange
  let δ : J → Derivation ℚ K K := fun j => (D j).restrictScalars ℚ
  have hl (a : K) : a ∈ L ↔ ∃ c : C, algebraMap C K c = a := AlgHom.mem_fieldRange
  have hc' (a : K) : a ∈ L ↔ ∀ j, δ j a = 0 := by
    rw [hl]
    refine ⟨?_, hc a⟩
    rintro ⟨c,rfl⟩ j
    exact (D j).map_algebraMap c
  have hd (j : J) : disc y x (δ j) = 0 := by
    funext i
    change D j (x i) - D j (y i) / y i = 0
    rw [he, mul_div_cancel_left₀ _ (hy i), sub_self]
  have hlin' (m : ι → ℤ) (h : (∑ i, (m i : K) * x i) ∈ L) : m = 0 := by
    obtain ⟨c, h'⟩ := (hl _).mp h
    exact hlin m ⟨c,h'.symm⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c h i
  suffices c = 0 from congrFun this i
  apply no_relation L δ hc' x y hy hd hlin' c
  intro E hE
  obtain ⟨E', hE'⟩ := lift_test E (fun a : C => hE _ ((hl _).mpr ⟨a,rfl⟩))
  have hp := congrArg E'.liftKaehlerDifferential h
  simp only [map_sum, map_smul, map_sub, Derivation.liftKaehlerDifferential_comp_D,
    hE', smul_eq_mul, map_zero] at hp
  rw [← neg_eq_zero]
  simpa only [dotProduct, disc_apply, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub,
    div_eq_inv_mul] using hp

end TarskiAx
end
