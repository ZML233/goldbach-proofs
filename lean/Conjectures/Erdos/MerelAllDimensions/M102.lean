import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M060
import Conjectures.Erdos.MerelAllDimensions.M068
import Conjectures.Erdos.MerelAllDimensions.M090

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Definable.Correspond.Basic
section
open MvPolynomial Set
namespace Size
variable {K K' : Type*} [Field K] [Field K'] (σ : GrowthScale) (G : Set (K × K')) (t : ℕ)
def SameFraction (x : K) (x' : K') : Prop :=
  SameSmallRelationsAt σ G t → (x, x') ∈ smallFractions (σ t) G
def Agree (p p' : Prop) : Prop := SameSmallRelationsAt σ G t → (p ↔ p')
variable {σ G t} {H : Set (K × K')} {u : ℕ} {x y : K} {x' y' : K'} {ι : Type*} [Fintype ι]
theorem SameSmallRelationsAt.transfer {p p' : Prop} (h : SameSmallRelationsAt σ G t) (hp : p)
    (agree : Agree σ G t p p') : p' :=
  (agree h).1 hp
namespace SameFraction
theorem mono (h : SameFraction σ G t x x') (sub : G ⊆ H) (le : t ≤ u) : SameFraction σ H u x x' :=
  fun alike => smallFractions_mono (σ.mono le) sub (h (alike.mono sub le))
theorem of_le (h : SameFraction σ G t x x') (le : t ≤ u) : SameFraction σ G u x x' :=
  h.mono Subset.rfl le
theorem of_mem_smallPolyValues (mem : (x, x') ∈ smallPolyValues (σ t) G) :
    SameFraction σ G t x x' :=
  fun _ => mem_smallFractions_of_mem_smallPolyValues mem
theorem of_mem (mem : (x, x') ∈ G) : SameFraction σ G t x x' :=
  of_mem_smallPolyValues (mem_smallPolyValues_of_mem mem)
theorem exists_mem_smallPolyValues_eq_div (hx : SameFraction σ G t x x')
    (h : SameSmallRelationsAt σ G t) : ∃ p ∈ smallPolyValues (σ t) G,
      ∃ q ∈ smallPolyValues (σ t) G, x = p.1 / q.1 ∧ x' = p.2 / q.2 := by
  obtain ⟨p, hp, q, hq, eq⟩ := h.sameSmallRelations.smallFractions_eq_div.le (hx h)
  exact ⟨p, hp, q, hq, Prod.ext_iff.1 eq.symm⟩
theorem swap (h : SameFraction σ G t x x') : SameFraction σ (Prod.swap ⁻¹' G) t x' x := fun alike =>
  map_mem_smallFractions (RingEquiv.prodComm : K × K' ≃+* K' × K).toRingHom (fun _ => id)
    (h alike.swap)
theorem map {L L' : Type*} [Field L] [Field L'] {H : Set (L × L')} (h : SameFraction σ G t x x')
    {φ : K →+* L} {ψ : K' →+* L'} (sub : Prod.map φ ψ '' G ⊆ H) :
    SameFraction σ H t (φ x) (ψ x') := fun alike =>
  map_mem_smallFractions (φ.prodMap ψ) (image_subset_iff.1 sub)
    (h ((SameSmallRelationsAt.image_prodMap_iff φ ψ).1 (alike.mono sub le_rfl)))
theorem zero : SameFraction σ G t (0 : K) 0 := of_mem_smallPolyValues zero_mem_smallPolyValues
theorem one : SameFraction σ G t (1 : K) 1 := of_mem_smallPolyValues one_mem_smallPolyValues
theorem natCast {m : ℕ} (le : m ≤ σ t) : SameFraction σ G t (m : K) m :=
  of_mem_smallPolyValues (natCast_mem_smallPolyValues le)
theorem intCast {m : ℤ} (le : m.natAbs ≤ σ t) : SameFraction σ G t (m : K) m :=
  of_mem_smallPolyValues (intCast_mem_smallPolyValues (GrowthScale.le_two_pow_of_le le))
theorem agree_eq_zero (hx : SameFraction σ G t x x') : Agree σ G t (x = 0) (x' = 0) :=
  fun h => h.sameSmallRelations.eq_zero_iff_of_mem_smallFractions (hx h)
theorem inv (hx : SameFraction σ G t x x') : SameFraction σ G t x⁻¹ x'⁻¹ :=
  fun h => h.sameSmallRelations.inv_mem_smallFractions (hx h)
theorem neg (hx : SameFraction σ G t x x') : SameFraction σ G t (-x) (-x') :=
  fun h => neg_mem_smallFractions (hx h)
protected theorem ite {c : Prop} [Decidable c] (hx : SameFraction σ G t x x')
    (hy : SameFraction σ G t y y') :
    SameFraction σ G t (if c then x else y) (if c then x' else y') := by
  split_ifs <;> assumption
theorem add (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    SameFraction σ G (t + 2) (x + y) (x' + y') := fun h =>
  smallFractions_mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) subset_rfl
    (add_mem_smallFractions (hx (h.of_le le_self_add)) (hy (h.of_le le_self_add)))
theorem sub (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    SameFraction σ G (t + 2) (x - y) (x' - y') := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg
theorem mul (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    SameFraction σ G (t + 1) (x * y) (x' * y') := fun h =>
  smallFractions_mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) subset_rfl
    (mul_mem_smallFractions (hx (h.of_le le_self_add)) (hy (h.of_le le_self_add)))
theorem div (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    SameFraction σ G (t + 1) (x / y) (x' / y') := by
  simpa only [div_eq_mul_inv] using hx.mul hy.inv
theorem pow {m : ℕ} (hx : SameFraction σ G t x x') (le : m ≤ σ t) :
    SameFraction σ G (t + 1) (x ^ m) (x' ^ m) := fun h =>
  smallFractions_mono (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) subset_rfl
    (pow_mem_smallFractions (hx (h.of_le le_self_add)) m)
theorem of_mem_smallPolyValues_sameFraction
    (mem : (x, x') ∈ smallPolyValues (σ t) {z | SameFraction σ G u z.1 z.2})
    (le : u ≤ t := by omega) : SameFraction σ G (t + 3) x x' := by
  intro h
  obtain ⟨T, subset, few : T.card ≤ σ t * 2 ^ σ t, over_T⟩ :=
    IsSignedMonomialSum.exists_card_le (φ := id) (V := ∅) (by simpa using! mem)
  obtain ⟨d, small, unit, clears⟩ := exists_mapsTo_mul_smallPolyValues (z := id)
    (fun z hz => (subset hz).of_le le (h.of_le le_self_add)) (σ t)
  have fraction : (x, x') ∈ smallFractions (σ t * (T.card * σ t + 1)) G :=
    ⟨d * (x, x'), clears (by simpa using! over_T), d, small, unit, rfl⟩
  refine smallFractions_mono ?_ subset_rfl fraction
  calc σ t * (T.card * σ t + 1) ≤ σ t * (σ t * 2 ^ σ t * σ t + σ t * 2 ^ σ t) := by
        gcongr
        exact one_le_mul (σ.one_le t) Nat.one_le_two_pow
    _ = σ t * σ t * (σ t + 1) * 2 ^ σ t := by ring
    _ ≤ σ (t + 3) := by (focus have := (h.absorbs); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
variable {β : Type*} {I : Finset β} {f : β → K} {f' : β → K'}
theorem sum (card : I.card ≤ σ t) (hf : ∀ i, SameFraction σ G t (f i) (f' i)) :
    SameFraction σ G (t + 4) (∑ i ∈ I, f i) (∑ i ∈ I, f' i) := by
  refine of_mem_smallPolyValues_sameFraction ?_ t.le_succ
  rw [prod_mk_sum]
  exact sum_mem_smallPolyValues (by (focus apply GrowthScale.le_two_pow_of_le; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) fun i _ => mem_smallPolyValues_of_mem (hf i)
theorem prod (card : I.card ≤ σ t) (hf : ∀ i, SameFraction σ G t (f i) (f' i)) :
    SameFraction σ G (t + 4) (∏ i ∈ I, f i) (∏ i ∈ I, f' i) := by
  refine of_mem_smallPolyValues_sameFraction ?_ t.le_succ
  rw [prod_mk_prod]
  exact prod_mem_smallPolyValues (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) fun i _ => mem_smallPolyValues_of_mem (hf i)
theorem det [DecidableEq ι] {A : Matrix ι ι K} {A' : Matrix ι ι K'} (card : Fintype.card ι ≤ σ t)
    (hA : ∀ i j, SameFraction σ G t (A i j) (A' i j)) :
    SameFraction σ G (t + 5) A.det A'.det := by
  let M : Matrix ι ι (K × K') := .of fun i j => (A i j, A' i j)
  have det_eq : M.det = (A.det, A'.det) := Matrix.det_prodRingEquiv_symm (A, A')
  refine of_mem_smallPolyValues_sameFraction ?_ le_self_add
  rw [← det_eq]
  exact det_mem_smallPolyValues card fun i j => mem_smallPolyValues_of_mem (hA i j)
end SameFraction
theorem PreservesIntegrality.valuation_le {O O'} (h : PreservesIntegrality σ u O O' G)
    (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y')
    (le : O.valuation x ≤ O.valuation y) (lt : t < u := by omega) :
    O'.valuation x' ≤ O'.valuation y' := by
  have alike : SameSmallRelationsAt σ G t := h.of_le lt.le
  have quotient : x' / y' ∈ O' := h.mem _ ((hx.div hy).of_le lt h.1) (O.div_mem_of_valuation_le le)
  have zero (eq : y' = 0) : x' = 0 :=
    (hx.agree_eq_zero alike).1 (by simpa [(hy.agree_eq_zero alike).2 eq] using le)
  exact (O'.valuation_le_iff ..).2 ⟨⟨x' / y', quotient⟩, div_mul_cancel_of_imp zero⟩
theorem PreservesIntegrality.one_le_valuation {O O'} (h : PreservesIntegrality σ u O O' G)
    (hx : SameFraction σ G t x x') (le : 1 ≤ O.valuation x) (lt : t < u := by omega) :
    1 ≤ O'.valuation x' := by
  simpa using h.valuation_le .one hx (by simpa)
theorem PreservesIntegrality.exists_partners [IsAlgClosed K] [IsAlgClosed K'] {O O'}
    (h : PreservesIntegrality σ (t + 11) O O' G) (z : ι → K) (card : Fintype.card ι ≤ σ t) :
    ∃ H ⊇ G, PreservesIntegrality σ t O O' H ∧
      ∃ z' : ι → K', ∀ i, SameFraction σ H 0 (z i) (z' i) :=
  have ⟨z', keeps⟩ := h.exists_union_pairs card z
  ⟨G ∪ pairs z z', subset_union_left, keeps, z', fun i => .of_mem (.inr ⟨i, rfl⟩)⟩
namespace Agree
variable {p p' q q' : Prop}
theorem refl (p : Prop) : Agree σ G t p p := fun _ => Iff.rfl
theorem eq (hx : SameFraction σ G t x x') (hy : SameFraction σ G t y y') :
    Agree σ G (t + 2) (x = y) (x' = y') := by
  simpa only [sub_eq_zero] using (hx.sub hy).agree_eq_zero
protected theorem not (hp : Agree σ G t p p') : Agree σ G t (¬ p) (¬ p') :=
  fun alike => (hp alike).not
protected theorem and (hp : Agree σ G t p p') (hq : Agree σ G t q q') :
    Agree σ G t (p ∧ q) (p' ∧ q') := fun alike => (hp alike).and (hq alike)
protected theorem iff (hp : Agree σ G t p p') (hq : Agree σ G t q q') :
    Agree σ G t (p ↔ q) (p' ↔ q') := fun alike => iff_congr (hp alike) (hq alike)
protected theorem imp (hp : Agree σ G t p p') (hq : p → p' → Agree σ G t q q') :
    Agree σ G t (p → q) (p' → q') :=
  fun alike => imp_congr_ctx (hp alike) fun h' => hq ((hp alike).2 h') h' alike
theorem forall_congr {β : Sort*} {p p' : β → Prop} (h : ∀ b, Agree σ G t (p b) (p' b)) :
    Agree σ G t (∀ b, p b) (∀ b, p' b) := fun alike => forall_congr' fun b => h b alike
variable [IsAlgClosed K] [IsAlgClosed K']
theorem exists_vector {p : (ι → K) → Prop} {p' : (ι → K') → Prop} (card : Fintype.card ι ≤ σ u)
    (h : ∀ H, G ⊆ H → ∀ z z', (∀ i, SameFraction σ H 0 (z i) (z' i)) → Agree σ H u (p z) (p' z')) :
    Agree σ G (u + 11) (∃ z, p z) (∃ z, p' z) := by
  intro alike
  have agree (z z') : Agree σ (G ∪ pairs z z') u (p z) (p' z') :=
    h _ subset_union_left z z' fun i => .of_mem (.inr ⟨i, rfl⟩)
  exact ⟨fun ⟨z, hz⟩ => (alike.exists_union_pairs card z).imp fun z' both => (agree z z' both).1 hz,
    fun ⟨z', hz'⟩ => (alike.exists_union_pairs_left card z').imp fun z both =>
      (agree z z' both).2 hz'⟩
theorem forall_vector {p : (ι → K) → Prop} {p' : (ι → K') → Prop} (card : Fintype.card ι ≤ σ u)
    (h : ∀ H, G ⊆ H → ∀ z z', (∀ i, SameFraction σ H 0 (z i) (z' i)) → Agree σ H u (p z) (p' z')) :
    Agree σ G (u + 11) (∀ z, p z) (∀ z, p' z) := by
  simpa using (exists_vector card fun H sub z z' hz => (h H sub z z' hz).not).not
theorem exists_scalar {p : K → Prop} {p' : K' → Prop}
    (h : ∀ H, G ⊆ H → ∀ a a', SameFraction σ H 0 a a' → Agree σ H u (p a) (p' a')) :
    Agree σ G (u + 11) (∃ a, p a) (∃ a, p' a) := by
  rw [(Equiv.funUnique Unit K).surjective.exists, (Equiv.funUnique Unit K').surjective.exists]
  exact exists_vector (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)) fun H sub z z' hz => h H sub _ _ (hz ())
end Agree
namespace IsConstructibleOfSize
variable {κ : Type*} {S : Set K} {G : Set (K × K)} {g : ℕ} {A : Set (κ → K)}
theorem of_agree [Finite κ] (hσ : σ.Absorbs id) (finite : S.Finite)
    (h : ∀ G, (∀ c ∈ S, SameFraction σ G 0 c c) → ∀ z z' : κ → K,
      (∀ i, SameFraction σ G 0 (z i) (z' i)) → Agree σ G t (z ∈ A) (z' ∈ A)) :
    IsConstructibleOfSize (σ t) S A := by
  intro z z' alike
  let G := graphOn id S ∪ pairs z z'
  have same : SameSmallRelationsAt σ G t := ⟨hσ, (finite.image _).union (finite_range _), alike⟩
  have agree : Agree σ G t (z ∈ A) (z' ∈ A) :=
    h G (fun c hc => .of_mem (.inl ⟨c, hc, rfl⟩)) z z' fun i => .of_mem (.inr ⟨i, rfl⟩)
  exact (agree same).1
theorem agree_mem (hA : IsConstructibleOfSize g S A) (le : g ≤ σ t)
    (hS : ∀ c ∈ S, SameFraction σ G t c c)
    {z z' : κ → K} (hz : ∀ i, SameFraction σ G t (z i) (z' i)) :
    Agree σ G (t + 3) (z ∈ A) (z' ∈ A) := by
  intro h
  have sub : graphOn id S ∪ pairs z z' ⊆ {a | SameFraction σ G t a.1 a.2} :=
    union_subset (image_subset_iff.2 hS) (range_subset_iff.2 hz)
  have alike : SameSmallRelations g (graphOn id S ∪ pairs z z') := fun a ha =>
    have same : SameFraction σ G (t + 3) a.1 a.2 :=
      .of_mem_smallPolyValues_sameFraction (smallPolyValues_mono le sub ha)
    same.agree_eq_zero h
  exact hA.mem_iff_of_sameSmallRelations alike
end IsConstructibleOfSize
theorem SameFraction.inv_apply {m} {A : Matrix (Fin m) (Fin m) K} {A' : Matrix (Fin m) (Fin m) K'}
    (le : m ≤ σ t) (same : ∀ i j, SameFraction σ G t (A i j) (A' i j)) (i j) :
    SameFraction σ G (t + 13) (A⁻¹ i j) (A'⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply]
  have cm : Fintype.card (Fin m) ≤ σ (t + 7) := by
    rw [Fintype.card_fin]
    exact le.trans (σ.mono (Nat.le_add_right _ _))
  try simp only [smul_eq_mul]
  refine SameFraction.mul (SameFraction.inv (SameFraction.det cm ?_)) (SameFraction.det cm ?_)
  · exact fun x y => (same x y).of_le (Nat.le_add_right _ _)
  · intro x y
    simp only [Matrix.updateRow_apply, Pi.single_apply]
    repeat' first
      | apply SameFraction.ite
      | exact SameFraction.zero
      | exact SameFraction.one
      | exact (same _ _).of_le (Nat.le_add_right _ _)
end Size
end

-- Lib.Elimination.Derivation.SmallRelations
section
open MvPolynomial Module Size FunctionField
variable {F F' ι τ : Type} [Field F] [Field F'] [Fintype ι] [Fintype τ] {σ : GrowthScale}
  {s : ℕ} {x : ι → F} {u : τ → ι → F}
open IntermediateField in
theorem Derivation.exists_comp_eq_of_mem_relationTangent [CharZero F] {S : Set F}
    {k : IntermediateField ℚ F} (hk : adjoin ℚ S = k) (y : ι → F) :
    ∃ g > 0, ∃ C : Finset F, ↑C ⊆ S ∧
      ∀ v ∈ relationTangentSpace g y C, ∃ δ : Derivation k F F, δ ∘ y = v := by
  subst hk
  obtain ⟨T, -, independent, algebraic⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := adjoin ℚ S) y
  let e : T → ι := (↑)
  let σ := GrowthScale.slowest
  have over_union (l) : IsAlgebraic (adjoin ℚ (S ∪ .range (y ∘ e))) (y l) := by
    rw [← adjoin_adjoin_left]
    exact algebraic l
  obtain ⟨s, small⟩ : ∃ s, ∀ l, y l ∈ smallPolyRoots (σ s) (S ∪ .range (y ∘ e)) :=
    (Filter.eventually_all.2 fun l ↦
      σ.strictMono.tendsto_atTop.eventually (eventually_mem_smallPolyRoots (over_union l))).exists
  rw [← S.image_id] at small
  obtain ⟨C, constants, -, root⟩ := exists_finset_forall_mem_smallPolyRoots small
  rw [Set.image_id] at root
  refine ⟨σ (s + 2), σ.one_le _, C, constants, fun v hv ↦ ?_⟩
  obtain ⟨δ, agree : ∀ t, δ (y (e t)) = v (e t)⟩ :=
    Derivation.exists_apply_eq_of_algebraicIndependent independent (v ∘ e)
  have tangent : δ ∘ y ∈ relationTangentSpace (σ (s + 2)) y C := δ.comp_mem_relationTangentSpace
    (fun c hc ↦ ⟨⟨c, subset_adjoin ℚ S (constants hc)⟩, rfl⟩) y
  exact ⟨δ, injOn_funLeft_relationTangentSpace root tangent hv (funext agree)⟩
theorem Size.SameSmallRelationsAt.relationTangentSpace_le_span [IsAlgClosed F] [IsAlgClosed F']
    {S : Set (F × F')} (same : SameSmallRelationsAt σ S (s + 25))
    (spans : relationTangentSpace (σ s) x ≤ .span F (Set.range u))
    (card_τ : Fintype.card τ ≤ σ s) (card : Fintype.card ι ≤ σ s)
    {x' : ι → F'} (hx : ∀ i, (x i, x' i) ∈ S)
    {u' : τ → ι → F'} (hu : ∀ a i, (u a i, u' a i) ∈ S) :
    relationTangentSpace (σ s) x' ≤ .span F' (Set.range u') := by
  intro w' tangent'
  obtain ⟨w, back : SameSmallRelationsAt σ (S ∪ pairs w w') (s + 14)⟩ :=
    same.exists_union_pairs_left (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) w'
  have hw (i) : (w i, w' i) ∈ pairs w w' := ⟨i, rfl⟩
  have tangent : w ∈ relationTangentSpace (σ s) x := by
    rw [mem_relationTangentSpace] at tangent' ⊢
    intro ρ size root
    have root' : aeval x' ρ = 0 := ((same.of_le le_self_add).sameSmallRelations _
      (size.aeval_mem_smallPolyValues_pairs hx)).1 root
    exact ((back.of_le
      (by omega)).sameSmallRelations.derivAlong_eq_zero_iff card size (.inl <| hx ·)
      (.inr <| hw ·)).2 (tangent' ρ size root')
  obtain ⟨c, sum⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (spans tangent)
  obtain ⟨c', -, -, forth : SameSmallRelations (σ (s + 3)) (S ∪ pairs w w' ∪ pairs c c')⟩ :=
    back.exists_union_pairs (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) c
  have hc (a) : (c a, c' a) ∈ pairs c c' := ⟨a, rfl⟩
  have entry (i) : ∑ a, c' a * u' a i = w' i := by
    simpa [← sum, Prod.fst_sum, Prod.snd_sum, sub_eq_zero] using
      forth (∑ a, (c a, c' a) * (u a i, u' a i) - (w i, w' i)) (by (focus open Size in ((with_reducible apply sub_mem_smallPolyValues); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; refine mem_smallPolyValues_of_mem ?_; simp [*]; refine mem_smallPolyValues_of_mem ?_; simp [*])))
  exact (Submodule.mem_span_range_iff_exists_fun F').2 ⟨c', funext (by simpa using entry)⟩
end

-- Lib.Elimination.Derivation.Jacobian
section
open Set Size FunctionField
namespace IsTranscendenceBasis
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {σ : GrowthScale} {s : ℕ}
  {S : Set K}
theorem apply_mem_smallPolyRoots {τ : ι → K}
    (hτ : IsTranscendenceBasis k τ) {f : K} (hf : f ∈ smallPolyRoots (σ s) S) (i : ι)
    (hS : S ⊆ range (algebraMap k K) ∪ range τ := by simp) :
    partials k τ i f ∈ smallPolyRoots (σ (s + 30)) S := by
  classical
  have := Algebra.charZero_of_charZero k K
  refine mem_smallPolyRoots_of_le (derivation_mem_smallPolyRoots _ hf fun a ha ↦ ?_) (by omega)
  obtain ⟨c, rfl⟩ | ⟨j, rfl⟩ := hS ha
  · simp [zero_mem_smallPolyValues]
  · rw [hτ.1.partials_apply]
    split_ifs <;> (first | (solve | (focus open Size in ((try unfold smallPolysOver at *); (with_reducible exact one_mem_smallPolyValues)))) | (solve | (focus open Size in ((try unfold smallPolysOver at *); (with_reducible exact zero_mem_smallPolyValues)))))
theorem partials_mem_smallPolyRoots [Fintype ι] {τ z : ι → K}
    (hz : IsTranscendenceBasis k z) {S : Set k}
    (free : AlgebraicIndependent k τ) (few : Fintype.card ι ≤ σ.dim s)
    (small : ∀ l, z l ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range τ)) {f : K}
    (hf : f ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range τ)) (l : ι) :
    partials k z l f ∈ smallPolyRoots (σ (s + 50)) (algebraMap k K '' S ∪ range τ) := by
  have over_z : f ∈ smallPolyRoots (σ (s + 10)) (algebraMap k K '' S ∪ range z) :=
    mem_smallPolyRoots_of_isAlgebraic_adjoin free few small hf (hz.isAlgebraic_field.1 f)
  have derivative :
      partials k z l f ∈ smallPolyRoots (σ (s + 40)) (algebraMap k K '' S ∪ range z) :=
    hz.apply_mem_smallPolyRoots over_z l (by grw [image_subset_range])
  exact mem_smallPolyRoots_trans (s := s + 40) (finite_range z) (by (focus (with_reducible refine (Set.ncard_range_le_card _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) derivative (by (focus open Size in ((with_reducible refine Set.range_subset_iff.2 ?_); (with_reducible intro _); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
theorem jets_subset_smallPolyRoots [Fintype ι] {τ z : ι → K} (hz : IsTranscendenceBasis k z)
    (free : AlgebraicIndependent k τ) (few : Fintype.card ι ≤ σ.dim s)
    (small : ∀ l, z l ∈ smallPolyRoots (σ s) (range τ)) {f : K}
    (hf : f ∈ smallPolyRoots (σ s) (range τ))
    (m : ℕ) : Derivation.jets (partials k z) {f} m ⊆ smallPolyRoots (σ (s + 50 * m)) (range τ) := by
  intro a ha
  induction ha with
  | base m eq => exact eq ▸ mem_smallPolyRoots_of_le hf le_self_add
  | @deriv m _ l _ ih =>
    have card : Fintype.card ι ≤ σ.dim (s + 50 * m) := σ.le_dim_of_level_le few le_self_add
    simpa [mul_add_one, ← add_assoc] using
      hz.partials_mem_smallPolyRoots (S := ∅) free card (by (focus open Size in ((with_reducible intro _); (with_reducible apply mem_smallPolyRoots_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))) (by simpa) l
theorem logJacobian_mem_smallPolyRoots {n : ℕ} {τ u : Fin n → K}
    (hτ : IsTranscendenceBasis k τ) (dim : n ^ 2 ≤ σ.dim s) (hu : ∀ i, u i ∈ smallPolyRoots (σ s) S)
    (hS : S ⊆ range (algebraMap k K) ∪ range τ := by simp) :
    logJacobian (partials k τ) u ∈ smallPolyRoots (σ (s + 55)) S := by
  have entry_mem (i j : Fin n) : partials k τ j (u i) / u i ∈ smallPolyRoots (σ (s + 42)) S := by
    (focus have := (hτ.apply_mem_smallPolyRoots (hu i) j hS); open Size in ((try unfold smallPolysOver at *); (with_reducible apply div_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact det_mem_smallPolyRoots
    (GrowthScale.le_dim_of_level_le (by simpa using dim) le_self_add) entry_mem
end IsTranscendenceBasis
theorem FunctionField.Specialization.map_logJacobian {k F F' τ : Type} [Field k] [CharZero k]
    [Field F] [Field F'] [Algebra k F] [Fintype τ] [DecidableEq τ] {σ : GrowthScale} {s : ℕ}
    (z : Specialization F F') {t v : τ → F} (ht : IsTranscendenceBasis k t)
    (small : ∀ i, v i ∈ smallPolyRoots (σ s) (range t))
    (tame : z.IsGenericUpTo (σ (s + 40)) (range t)) :
    z (logJacobian (partials k t) v) =
      (Matrix.of fun i j ↦ z (partials k t j (v i)) / z (v i)).det := by
  have mem (i) : v i ∈ z.domain := tame (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have inv_mem (i) : (v i)⁻¹ ∈ z.domain := tame (by (focus open Size in ((with_reducible apply inv_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have deriv_mem (i j) : partials k t j (v i) ∈ z.domain :=
    tame (by (focus have := (ht.apply_mem_smallPolyRoots (small i) j); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  rw [logJacobian, z.map_det]
  · congr 1 with i j
    exact z.map_div (deriv_mem i j) (mem i) (inv_mem i)
  · intro i j
    simpa [div_eq_mul_inv] using mul_mem (deriv_mem i j) (inv_mem i)
theorem IsTranscendenceBasis.apply_eq_sum_of_mem_relationTangentSpace {k K F ι κ : Type}
    [Field k] [CharZero k] [Field K] [Algebra k K] [Field F] [Fintype ι] [Fintype κ]
    {τ : κ → K} (hτ : IsTranscendenceBasis k τ) {x : ι → K}
    {e : κ → ι} (basis : x ∘ e = τ) {S : Set K} {σ : GrowthScale} {s : ℕ}
    {z : Specialization K F} (tame : z.IsGenericUpTo (σ (s + 40)) (S ∪ range τ)) {u : ι → F}
    (tangent : u ∈ relationTangentSpace (σ (s + 2)) (z ∘ x) (z '' S)) {a : ι}
    (small : x a ∈ smallPolyRoots (σ s) (S ∪ range τ))
    (constants : S ⊆ range (algebraMap k K) := by simp) :
    u a = ∑ j, u (e j) * z (partials k τ j (x a)) := by
  subst basis
  classical
  have := Algebra.charZero_of_charZero k K
  let o (i : Option κ) : ι := i.elim a e
  have generic : z.IsGenericUpTo (σ (s + 4)) (S ∪ range (x ∘ o)) := by
    rw [Option.range_eq, union_insert, ← union_singleton]
    exact tame.union (finite_singleton _) (by (focus (with_reducible refine (Set.ncard_singleton _).trans_le ?_); exact GrowthScale.le_dim_of_le_add_two (by omega)))
      (singleton_subset_iff.2 (mem_smallPolyRoots_of_le small le_self_add))
  let A := z.domain
  lift S to Set A using subset_union_left.trans generic.subset
  let y (i) : A := ⟨x (o i), generic.subset (.inr ⟨i, rfl⟩)⟩
  have root : y none ∈ smallPolyRoots (σ s) (S ∪ range (y ∘ some)) := by
    rwa [← map_mem_smallPolyRoots_iff A.subtype_injective, image_union, ← range_comp]
  obtain ⟨c, -, formula : ∀ {L : Type} [Field L] (φ : A →+* L),
      ∀ v ∈ relationTangentSpace (σ (s + 2)) (φ ∘ y) (φ '' S),
        v none = ∑ l, φ (c l) * v (some l)⟩ := exists_forall_eq_dotProduct root
    (A.isUnit_of_smallPolyRoots_subset (by rwa [image_union, ← range_comp]))
  have coefficient (j) : partials k (x ∘ e) j (x a) = c j := by
    let D := partials k (x ∘ e) j
    have dual (l) : D (x (e l)) = if j = l then 1 else 0 := hτ.1.partials_apply j l
    have chain : D (x a) = ∑ l, c l * D (x (e l)) :=
      formula A.subtype _ (D.comp_mem_relationTangentSpace constants _)
    simpa [dual] using chain
  rw [image_image] at tangent
  have chain : u a = ∑ l, z (c l) * u (e l) :=
    formula z.toRingHom _ (comp_mem_relationTangentSpace tangent o)
  simpa [coefficient, mul_comm] using chain
end

-- Lib.Elimination.Coordinates.Small
section
section
namespace FunctionField
end FunctionField
open FunctionField
open Set Size
variable {k K : Type} [Field k] {𝔠 : Finset k} [Field K] [Algebra k K] {ν : Type} [Finite ν]
instance {g : ℕ} {B : Set K} [Finite B] : Finite (smallPolyRoots g B) :=
  (finite_smallPolyRoots (toFinite B)).to_subtype
section
namespace FunctionField.AffineModel
end FunctionField.AffineModel
open FunctionField.AffineModel
variable (X : AffineModel k K ν 𝔠) (σ : GrowthScale) (s : ℕ)
abbrev FunctionField.AffineModel.smallFunctions : Set K :=
  smallPolyRoots (σ s) (algebraMap k K '' 𝔠 ∪ range X.parameters)
structure FunctionField.AffineModel.IsSmallModel : Prop where
  dim_le : Nat.card ν + 𝔠.card ≤ σ.dim s
  x_mem : ∀ b, X.x b ∈ X.smallFunctions σ s
variable {X σ s} {t : ℕ} {a : K} {u : Fin X.n → K} {κ : Type}
variable (X) in
theorem FunctionField.AffineModel.finite_smallFunctions : (X.smallFunctions σ s).Finite := finite_smallPolyRoots (toFinite _)
theorem FunctionField.AffineModel.smallFunctions_mono (le : s ≤ t) :
    X.smallFunctions σ s ⊆ X.smallFunctions σ t := fun _ ha => mem_smallPolyRoots_of_le ha le
theorem FunctionField.AffineModel.union_range_subset_smallFunctions {v : κ → K} (hv : ∀ j, v j ∈ X.smallFunctions σ s) :
    algebraMap k K '' 𝔠 ∪ range v ⊆ X.smallFunctions σ s :=
  union_subset (fun _ ha ↦ mem_smallPolyRoots_of_mem (.inl ha)) (range_subset_iff.2 hv)
theorem FunctionField.AffineModel.IsSmallModel.mono (h : X.IsSmallModel σ s) (le : s ≤ t) : X.IsSmallModel σ t :=
  ⟨GrowthScale.le_dim_of_level_le h.dim_le le, fun b => smallFunctions_mono le (h.x_mem b)⟩
theorem Size.IsSmallFamily.exists_isSmallModel [Fintype ν] {x : ν → K}
    {S : Set k} (h : IsSmallFamily σ s S (range x)) (hσ : σ.Absorbs id)
    (top : IntermediateField.adjoin k (range x) = ⊤) (card : Fintype.card ν ≤ σ s) :
    ∃ (𝔠 : Finset k) (X : AffineModel k K ν 𝔠), X.x = x ∧ X.IsSmallModel σ (s + 70) := by
  obtain ⟨A, -, A_le, family⟩ := h.exists_finset_constants_card_le hσ
  obtain ⟨X, rfl⟩ := exists_x_eq top A
  have few : Nat.card ν + A.card ≤ σ.dim (s + 70) := by
    rw [Nat.card_eq_fintype_card]
    (focus (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)
  have root (b) : X.x b ∈ X.smallFunctions σ (s + 70) :=
    family.mem_smallPolyRoots_of_isAlgebraic (range_comp_subset_range ..) (mem_range_self b)
      (X.basis.isAlgebraic_field.isAlgebraic _)
  exact ⟨A, X, rfl, few, root⟩
section OfSmallRoots
variable {n : ℕ} {z : Fin n → K} (hz : IsTranscendenceBasis k z)
  (top : IntermediateField.adjoin k (smallPolyRoots (σ s) (algebraMap k K '' 𝔠 ∪ range z)) = ⊤)
def FunctionField.AffineModel.ofSmallRoots : AffineModel k K (smallPolyRoots (σ s) (algebraMap k K '' 𝔠 ∪ range z)) 𝔠 where
  n := n
  x := (↑)
  basisIndex i := ⟨z i, mem_smallPolyRoots_of_mem (.inr ⟨i, rfl⟩)⟩
  adjoin_x := by rwa [Subtype.range_coe]
  basis := hz
theorem FunctionField.AffineModel.isSmallModel_ofSmallRoots (hσ : σ.Absorbs id) (few : 𝔠.card + n ≤ σ.dim s) :
    (ofSmallRoots hz top).IsSmallModel σ (s + 10) where
  dim_le := by
    have count : (smallPolyRoots (σ s) (algebraMap k K '' 𝔠 ∪ range z)).ncard ≤ σ.dim (s + 7) :=
      (isSmallFamily_smallPolyRoots hσ hz.1 (by simpa using few)).ncard_le
    rw [Nat.card_coe_set_eq]
    (focus have := (le_of_add_le_left few); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  x_mem a := mem_smallPolyRoots_of_le a.2 le_self_add
end OfSmallRoots
theorem FunctionField.AffineModel.IsSmallModel.of_size_le {τ : GrowthScale} (h : X.IsSmallModel σ s) (le : σ s ≤ t) :
    X.IsSmallModel τ t where
  dim_le := τ.le_dim_of_le_add_two (by grw [h.dim_le, σ.dim_le_size, le, ← le_self_add])
  x_mem b := smallPolyRoots_mono (le.trans τ.strictMono.le_apply) Subset.rfl (h.x_mem b)
theorem FunctionField.AffineModel.IsSmallModel.card_le [Fintype ν] (h : X.IsSmallModel σ s) : Fintype.card ν ≤ σ.dim s := by
  simpa using le_of_add_le_left h.dim_le
theorem FunctionField.AffineModel.IsSmallModel.card_fin_le (h : X.IsSmallModel σ s) : Fintype.card (Fin X.n) ≤ σ.dim s := by
  grw [Fintype.card_fin, X.n_le_card, ← h.dim_le, ← le_self_add]
theorem FunctionField.AffineModel.IsSmallModel.n_le (h : X.IsSmallModel σ s) : X.n ≤ σ s := by
  simpa using h.card_fin_le.trans (σ.dim_le_size s)
theorem FunctionField.AffineModel.IsSmallModel.card_le_of_algebraicIndependent [Fintype κ] (h : X.IsSmallModel σ s)
    {τ : κ → K} (hτ : AlgebraicIndependent k τ) : Fintype.card κ ≤ σ s :=
  le_trans (by simpa [X.basis.trdeg_eq_fintypeCard] using hτ.cardinalMk_le_trdeg) h.n_le
theorem FunctionField.AffineModel.IsSmallModel.mem_smallPolyRoots_of_isAlgebraic (h : X.IsSmallModel σ s)
    (ha : a ∈ X.smallFunctions σ s) [Finite κ] {u : κ → K} (hu : ∀ j, u j ∈ X.smallFunctions σ s)
    (algebraic : IsAlgebraic (IntermediateField.adjoin k (range u)) a) :
    a ∈ smallPolyRoots (σ (s + 10)) (algebraMap k K '' 𝔠 ∪ range u) :=
  mem_smallPolyRoots_of_isAlgebraic_adjoin X.basis.1 h.card_fin_le hu ha algebraic
theorem FunctionField.AffineModel.IsSmallModel.exists_algebraicIndependent_subset {X : AffineModel k K ν}
    (h : X.IsSmallModel σ s) {S : Set K} (hS : S ⊆ X.smallFunctions σ s) :
    ∃ (p : ℕ) (τ : Fin p → K), AlgebraicIndependent k τ ∧ range τ ⊆ S ∧
      S ⊆ smallPolyRoots (σ (s + 10)) (range τ) := by
  obtain ⟨p, τ, free, subset, algebraic⟩ := X.fg.exists_algebraicIndependent_subset S
  have small (i) : τ i ∈ X.smallFunctions σ s := hS (subset ⟨i, rfl⟩)
  refine ⟨p, τ, free, subset, fun a ha ↦ ?_⟩
  simpa using h.mem_smallPolyRoots_of_isAlgebraic (hS ha) small (algebraic a ha)
theorem FunctionField.AffineModel.IsSmallModel.ncard_le (hσ : σ.Absorbs id) (h : X.IsSmallModel σ s) {Y : Set K}
    (hY : Y ⊆ X.smallFunctions σ t) (le : s ≤ t := by omega) : Y.ncard ≤ σ (t + 6) := by
  have few : (algebraMap k K '' 𝔠 ∪ range X.parameters).ncard ≤ σ.dim t := by
    grw [ncard_union_le, ncard_image_le, ncard_coe_finset, ncard_range_le_card, Fintype.card_fin,
      X.n_le_card, add_comm, (h.mono le).dim_le]
  exact (ncard_le_of_subset_smallPolyRoots hσ (toFinite _) few hY).2
theorem FunctionField.AffineModel.IsSmallModel.isSmallFamily (hσ : σ.Absorbs id) (h : X.IsSmallModel σ s) {Y : Set K}
    (hY : Y ⊆ X.smallFunctions σ t) (le : s ≤ t := by omega) :
    IsSmallFamily σ (t + 7) (𝔠 : Set k) Y :=
  .of_algebraicIndependent X.basis.1 (by (focus have := (h.card_fin_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (X.finite_smallFunctions.subset hY)
    (by (focus have := (h.ncard_le hσ hY); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (by (focus open Size in ((with_reducible apply subset_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
theorem FunctionField.AffineModel.IsSmallModel.jacobian_mem_smallFunctions [CharZero k] (hσ : σ.Absorbs id)
    (hX : X.IsSmallModel σ s) (hu : ∀ i, u i ∈ X.smallFunctions σ s) :
    jacobian X.D u ∈ X.smallFunctions σ (s + 43) :=
  det_mem_smallPolyRoots (s := s + 30) (by simpa using by (focus have := (hX.n_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))) fun i j ↦
    X.basis.apply_mem_smallPolyRoots (hu i) j
theorem FunctionField.AffineModel.valuation_le_of_inter_subset {O V : ValuationSubring K}
    (subset : X.smallFunctions σ t ∩ O ⊆ V)
    {b : K} (ha : a ∈ X.smallFunctions σ s) (hb : b ∈ X.smallFunctions σ s)
    (le : O.valuation a ≤ O.valuation b)
    (hs : s + 10 ≤ t := by omega) : V.valuation a ≤ V.valuation b := by
  obtain rfl | ne := eq_or_ne b 0
  · simpa using le
  rw [ValuationSubring.valuation_le_iff_div_mem _ ne] at le ⊢
  exact subset ⟨smallFunctions_mono hs (div_mem_smallPolyRoots ha hb), le⟩
end
end
end

-- New.Lift.DigitPoint.Frobenius
section
open NumberField Function Discrete CatZeroCone ModP Filter Module LatticeBox
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FiltrationCone
namespace SplittingHoms
variable {F R κ : Type} [Field F] [NumberField F] [CommRing R] (Φ : SplittingHoms F R κ)
  (𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
structure IsFrobenius (φ : Equiv.Perm κ) : Prop where
  exists_injOn : ∀ k₀, ∃ r, Set.InjOn 𝔭.toResidue (Set.range (Φ r)) ∧
    ∀ k, Φ r k = Φ r k₀ → k = k₀
  toResidue_hom : ∀ s x, 𝔭.toResidue (Φ x (φ s)) = 𝔭.toResidue (Φ x s) ^ 𝔭.p
variable {Φ 𝔭} in
theorem IsFrobenius.toResidue_hom_pow {φ} (h : Φ.IsFrobenius 𝔭 φ) (k : ℕ) (s : κ) (v : R) :
    𝔭.toResidue (Φ v ((φ ^ k) s)) = 𝔭.toResidue (Φ v s) ^ 𝔭.p ^ k := by
  have step : Semiconj (𝔭.toResidue <| Φ v ·) φ (· ^ 𝔭.p) := (h.toResidue_hom · v)
  simpa using! step.iterate_right k s
end SplittingHoms
variable {F κ : Type} [Field F] [NumberField F]
theorem isFrobenius_intCoordinates [Finite κ] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (SplittingHoms.intCoordinates F κ).IsFrobenius v 1 where
  exists_injOn k₀ := by
    classical
    have value (k) : SplittingHoms.intCoordinates F κ (Pi.single k₀ 1) k =
        if k = k₀ then 1 else 0 := by simp [SplittingHoms.intCoordinates, Pi.single_apply]
    refine ⟨Pi.single k₀ 1, ?_, by simp [value]⟩
    rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩
    by_cases k = k₀ <;> by_cases k' = k₀ <;> simp [*]
  toResidue_hom k x := by simp [SplittingHoms.intCoordinates, ← frobenius_def]
open IsDedekindDomain.HeightOneSpectrum in
theorem eventually_isFrobenius (ω : Basis Gal(F/ℚ) ℤ (𝓞 F)) :
    ∀ᶠ v in cofinite, ∀ (κ : Type) [Fintype κ] {c}, ActsAsPow c v.p v →
      (SplittingHoms.conjugates ω κ).IsFrobenius v (.prodCongr (.refl κ) (.mulLeft c)) := by
  classical
  obtain ⟨u, alone⟩ := SplittingHoms.exists_forall_smul_single_eq F
  let S := insert 0 (Set.range fun τ : Gal(F/ℚ) => τ • u)
  have finite : S.Finite := (Set.finite_range _).insert 0
  have apart : ∀ᶠ v in cofinite, S.InjOn (toResidue v) := by
    simp only [Set.InjOn, finite.eventually_all, eventually_eq_of_toResidue_eq, implies_true]
  filter_upwards [apart] with v apart κ _ c hc
  refine { exists_injOn := fun k₀ => ?_, toResidue_hom := ?_ }
  ·
    let r : κ → 𝓞 F := Pi.single k₀.1 u
    have values (k : κ × Gal(F/ℚ)) : k.2 • r k.1 ∈ S := by
      by_cases eq : k.1 = k₀.1 <;> simp [S, r, eq]
    exact ⟨r, apart.mono (Set.range_subset_iff.2 values), alone k₀⟩
  ·
    rintro ⟨i, τ⟩ x
    show v.toResidue ((c * τ) • x i) = v.toResidue (τ • x i) ^ v.p
    rw [← map_pow, ← RingHom.sub_mem_ker_iff, v.ker_toResidue, mul_smul]
    exact hc (τ • x i)
end FiltrationCone
end
end
