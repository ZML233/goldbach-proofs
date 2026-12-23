import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M003
import Conjectures.Erdos.MerelAllDimensions.M005

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Circuit.Code
section
abbrev sourceTypeUp0126.{u} {α : Sort u} (_ : α) : Sort u := α
open Finset
open Fintype (card)
theorem Multiset.map_finsetSum {α β J : Type} (f : α → β) (m : J → Multiset α) (s : Finset J) :
    (∑ j ∈ s, m j).map f = ∑ j ∈ s, (m j).map f :=
  map_sum (mapAddMonoidHom f) ..
namespace Circuit
variable {α β J K : Type} [Fintype J] [Fintype K] {n Q : ℕ}
section Items
variable (x : J → Option α)
def items : Multiset α := univ.1.filterMap x
@[simp] theorem mem_items {a} : a ∈ items x ↔ ∃ j, x j = some a := by
  simp [items]
theorem sum_map_items {M : Type} [AddCommMonoid M] (f : α → M) :
    ((items x).map f).sum = ∑ j, (x j).elim 0 f := by
  rw [items, Multiset.filterMap_eq_bind, Multiset.map_bind, Multiset.sum_bind]
  refine sum_congr rfl fun j _ => ?_
  cases x j <;> simp
theorem items_eq_sum : items x = ∑ j, (x j).elim 0 ({·}) := by
  rw [← sum_map_items, Multiset.sum_map_singleton]
theorem card_items_le : (items x).card ≤ card J := by
  grw [items, ← coe_toList, Multiset.filterMap_coe, Multiset.coe_card, List.length_filterMap_le]
  simp
theorem singleton_eq_items (a : α) : {a} = items fun _ : Fin 1 => some a := by
  simp [items_eq_sum]
theorem map_univ_eq_items (f : J → α) : univ.1.map f = items fun j => some (f j) :=
  (congrFun (Multiset.filterMap_eq_map f) _).symm
theorem sum_items [AddCommMonoid α] : (items x).sum = ∑ j, (x j).elim 0 id := by
  rw [← sum_map_items, Multiset.map_id]
theorem map_items (f : α → β) : (items x).map f = items fun j => (x j).map f :=
  Multiset.map_filterMap ..
theorem filter_items (r : α → Prop) {_ : DecidablePred r} :
    (items x).filter r = items fun j => (x j).elim none fun a => if r a then some a else none := by
  rw [items, items, Multiset.filter_filterMap]
  congr with j : 1
  cases x j <;> simp [Option.filter]
theorem items_add_items (y : K → Option α) : items x + items y = items (Sum.elim x y) := by
  simp [items_eq_sum]
theorem nsmul_items (n : ℕ) : n • items x = items fun p : Fin n × J => x p.2 := by
  simp [items_eq_sum, Fintype.sum_prod_type]
theorem optionElim_items (o : Option β) (y : β → K → Option α) :
    o.elim (items x) (items <| y ·) =
      items (Sum.elim (fun j => o.elim (x j) fun _ => none) fun k => o.elim none (y · k)) := by
  cases o <;> simp [items_eq_sum]
theorem bind_items (f : α → K → Option β) :
    (items x).bind (items <| f ·) = items fun p : J × K => (x p.1).elim none (f · p.2) := by
  rw [Multiset.bind, Multiset.join, sum_map_items, items_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  cases h : x j <;> simp [h, items_eq_sum]
end Items
theorem items_places {l : List α} (le : l.length ≤ Q) : items (places Q l) = l := by
  induction l generalizing Q with
  | nil => simp [items_eq_sum]
  | cons a l ih =>
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    rw [← Multiset.cons_coe, ← ih (Nat.le_of_succ_le_succ le)]
    simp [items_eq_sum, Fin.sum_univ_succ, places]
theorem ShortList.coe_eq_items (l : ShortList α Q) : l.1 = items fun i : Fin Q => l.1[i.1]? :=
  (items_places l.length_le).symm
theorem ShortList.pairwise_iff (l : ShortList α Q) {r : α → α → Prop} :
    l.1.Pairwise r ↔ ∀ p q : Fin Q, p < q → ∀ u ∈ l.1[p.1]?, ∀ v ∈ l.1[q.1]?, r u v := by
  simp +contextual [List.pairwise_iff_getElem, Fin.forall_iff, List.getElem?_eq_some_iff]
  grind [l.length_le]
theorem exists_places_eq {y : Fin Q → Option α}
    (last : ∀ p q, q ≤ p → (y p).isSome → (y q).isSome) :
    ∃ l : ShortList α Q, places Q l.1 = y := by
  let n := #{j | (y j).isSome}
  have filled {j : Fin Q} : j < n ↔ (y j).isSome := Fin.lt_card_filter_univ_iff_apply_of_imp _ last
  have le : n ≤ Q := by simpa using card_le_univ {j | (y j).isSome}
  refine ⟨⟨.ofFn fun i => (y (i.castLE le)).get (filled.1 i.2), by simpa⟩, funext fun j => ?_⟩
  simp +contextual [List.getElem?_ofFn, filled]
def IsCheckedOnPairs {ι Y D : Type} (var : ι → Y → D) : Prop :=
  ∀ η : ι → D, (∀ u v, ∃ y, η u = var u y ∧ η v = var v y) →
    ∃ y, ∀ u, η u = var u y
class HasCode (α : Type) where
  BitIndex : Type
  [fintypeBitIndex : Fintype BitIndex]
  [nonempty : Nonempty α]
  code : α → BitIndex → Bool
  code_injective : code.Injective
  isCheckedOnPairs_code : IsCheckedOnPairs fun p a => code a p
instance srcUp01261 : sourceTypeUp0126 (@HasCode.fintypeBitIndex) := @HasCode.fintypeBitIndex
instance (priority := low) srcUp01262 : sourceTypeUp0126 (@HasCode.nonempty) := @HasCode.nonempty
export HasCode (BitIndex code code_injective isCheckedOnPairs_code)
def size (α : Type) [HasCode α] : ℕ := card (BitIndex α)
abbrev HasCode.comap [HasCode β] [Nonempty α] (f : α → β) (injective : f.Injective)
    (onto : ∀ b, (∀ p q, ∃ a, code b p = code (f a) p ∧ code b q = code (f a) q) → ∃ a, f a = b) :
    HasCode α where
  BitIndex := BitIndex β
  code := code ∘ f
  code_injective := code_injective.comp injective
  isCheckedOnPairs_code u pairs := by
    obtain ⟨b, hb⟩ := isCheckedOnPairs_code u fun p q => (pairs p q).imp' f fun _ => id
    obtain ⟨a, rfl⟩ := onto b (by simpa [hb] using pairs)
    exact ⟨a, hb⟩
instance : HasCode Bool where
  BitIndex := Unit
  code w _ := w
  code_injective _ _ eq := congrFun eq ()
  isCheckedOnPairs_code u _ := ⟨u (), fun _ => rfl⟩
noncomputable instance : HasCode Prop :=
  .comap _ Equiv.propEquivBool.injective fun b _ => Equiv.surjective _ b
variable [HasCode α] [HasCode β]
instance : HasCode (α × β) where
  BitIndex := BitIndex α ⊕ BitIndex β
  code x := Sum.elim (code x.1) (code x.2)
  code_injective := by simp [Function.Injective, Sum.elim_eq_iff, code_injective.eq_iff]
  isCheckedOnPairs_code u pairs := by
    obtain ⟨a, ha⟩ : ∃ a, ∀ p, u (.inl p) = code a p :=
      isCheckedOnPairs_code _ fun p q => (pairs (.inl p) (.inl q)).imp' Prod.fst fun _ => id
    obtain ⟨b, hb⟩ : ∃ b, ∀ p, u (.inr p) = code b p :=
      isCheckedOnPairs_code _ fun p q => (pairs (.inr p) (.inr q)).imp' Prod.snd fun _ => id
    exact ⟨(a, b), Sum.rec ha hb⟩
instance : HasCode (J → α) where
  BitIndex := J × BitIndex α
  code x p := code (x p.1) p.2
  code_injective _ _ eq := funext fun j => code_injective (funext (congrFun eq ⟨j, ·⟩))
  isCheckedOnPairs_code u pairs := by
    have part (j) : ∃ a, ∀ p, u (j, p) = code a p :=
      isCheckedOnPairs_code _ fun p q => (pairs (j, p) (j, q)).elim fun x bits => ⟨x j, bits⟩
    choose x hx using part
    exact ⟨x, fun p => hx p.1 p.2⟩
@[simp] theorem card_bitIndex : card (BitIndex α) = size α := rfl
@[simp] theorem size_bool : size Bool = 1 := rfl
@[simp] theorem size_prop : size Prop = 1 := rfl
@[simp] theorem size_prod : size (α × β) = size α + size β := Fintype.card_sum
@[simp] theorem size_pi : size (J → α) = card J * size α := Fintype.card_prod ..
noncomputable instance (priority := low) : Fintype α :=
  @Fintype.ofFinite α (.of_injective code code_injective)
noncomputable instance : HasCode (Option α) :=
  .comap (fun o => (o.isSome, o.getD (Classical.arbitrary α)))
    (by rintro (_ | _) (_ | _) <;> simp) <| by
    rintro ⟨_ | _, a⟩ pairs
    ·
      refine ⟨none, Prod.ext rfl (code_injective (funext fun p => ?_))⟩
      obtain ⟨_ | _, ⟨⟩, bit⟩ := pairs (.inl ()) (.inr p)
      exact bit.symm
    · exact ⟨a, rfl⟩
noncomputable instance : HasCode (α ⊕ β) :=
  .comap (fun x => (x.getLeft?, x.getRight?)) (by rintro (_ | _) (_ | _) <;> simp) <| by
    rintro ⟨a, b⟩ pairs
    obtain ⟨e, left : a.isSome = e.getLeft?.isSome, right : b.isSome = e.getRight?.isSome⟩ :=
      pairs (.inl (.inl ())) (.inr (.inl ()))
    cases a <;> cases b <;> cases e <;> simp_all
instance : HasCode (Fin (2 ^ n)) where
  BitIndex := Fin n
  code a i := a.1.testBit i
  code_injective a b eq := by
    simpa [Nat.ofBits_testBit, Nat.mod_eq_of_lt, Fin.val_inj] using congrArg Nat.ofBits eq
  isCheckedOnPairs_code u _ := ⟨Fin.ofBits u, by simp⟩
instance {α : Type} : Nonempty (ShortList α Q) := ⟨[], by simp⟩
noncomputable instance : HasCode (ShortList α Q) :=
  .comap _ places_injective fun y pairs => exists_places_eq fun i j _ => by
    obtain ⟨l, hi, hj⟩ : ∃ l : ShortList α Q,
        (y i).isSome = l.1[i.1]?.isSome ∧ (y j).isSome = l.1[j.1]?.isSome :=
      pairs (i, .inl ()) (j, .inl ())
    simp only [hi, hj, isSome_getElem?]
    omega
abbrev Bits (n : ℕ) := Fin n → Bool
variable (n) in
noncomputable def paddedCode (a : α) : Bits n := fun i =>
  if h : i < size α then code a ((Fintype.equivFinOfCardEq card_bitIndex).symm ⟨i, h⟩) else false
theorem paddedCode_injective (fits : size α ≤ n) : (paddedCode n : α → _).Injective :=
  fun a b eq => code_injective <| funext fun p => by
    simpa [paddedCode] using congrFun eq ((Fintype.equivFinOfCardEq card_bitIndex p).castLE fits)
variable (α) in
noncomputable abbrev codeOrder : LinearOrder α :=
  .lift' (fun a => Fin.ofBits (paddedCode (size α) a)) fun _ _ eq =>
    paddedCode_injective le_rfl (funext fun i => by simpa using congr(($eq).1.testBit i))
instance (priority := low) : IsStrictTotalOrder α (codeOrder α).lt :=
  letI := codeOrder α
  inferInstance
@[simp] theorem size_option : size (Option α) = 1 + size α := size_prod (α := Bool)
@[simp] theorem size_sum : size (α ⊕ β) = size (Option α) + size (Option β) := size_prod
@[simp] theorem size_fin_two_pow : size (Fin (2 ^ n)) = n := Fintype.card_fin n
@[simp] theorem size_shortList : size (ShortList α Q) = Q * size (Option α) :=
  size_pi.trans (by rw [Fintype.card_fin])
end Circuit
end

-- Lib.Field.Transcendence.Basis
alias Up0336_funext := funext
section
open IntermediateField MvPolynomial Set
variable {k L σ τ ι : Type*} [Field k] [Field L] [Algebra k L]
theorem AlgebraicIndependent.of_forall_isAlgebraic {R E : Type*} [CommRing R] [IsDomain R]
    [Algebra R L] [Field E] [Algebra E L] {x : ι → L} (hx : AlgebraicIndependent R x)
    (algebraic : ∀ a, IsAlgebraic R (algebraMap E L a)) : AlgebraicIndependent E x :=
  let φ : E →+* Subalgebra.algebraicClosure R L := (algebraMap E L).codRestrict _ algebraic
  .of_ringHom_of_comp_eq φ (RingHom.id L) hx.subalgebraAlgebraicClosure φ.injective rfl
theorem IntermediateField.isTranscendenceBasis_of_isAlgebraic {E : IntermediateField k L}
    {x : σ → E} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ E, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x := by
  refine (AlgebraicIndependent.of_comp E.val independent).isTranscendenceBasis_iff_isAlgebraic.2
    ⟨fun a ↦ isAlgebraic_adjoin_iff.1 ?_⟩
  have in_L : IsAlgebraic ((adjoin k (range x)).map E.val) (a : L) := by
    rw [adjoin_map, ← range_comp]
    exact algebraic a a.2
  exact (isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ E.val) E.val E.val.injective rfl).1 in_L
theorem IntermediateField.isTranscendenceBasis_of_forall_isAlgebraic {s : Set L}
    {x : σ → adjoin k s} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ s, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x :=
  isTranscendenceBasis_of_isAlgebraic independent fun _ ha ↦
    (IsAlgebraic.of_mem ha).of_intermediateField_adjoin algebraic
theorem MvPolynomial.algebraicIndependent_X_algebraicClosure (σ K : Type*) [Field K] :
    AlgebraicIndependent K
      (algebraMap (MvPolynomial σ K) (AlgebraicClosure (FractionRing (MvPolynomial σ K))) ∘ X) :=
  let F := FractionRing (MvPolynomial σ K)
  (algebraicIndependent_X σ K).map' (f := IsScalarTower.toAlgHom _ _ (AlgebraicClosure F))
    ((algebraMap F (AlgebraicClosure F)).injective.comp (IsFractionRing.injective _ F))
theorem exists_isAlgClosed_algebraicIndependent.{u, v} (σ : Type u) (K : Type v) [Field K] :
    ∃ (Ω : Type (max u v)) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (t : σ → Ω),
      AlgebraicIndependent K t :=
  ⟨_, _, _, inferInstance, _, MvPolynomial.algebraicIndependent_X_algebraicClosure σ K⟩
theorem algebraicIndependent_iff_linearIndependent_monomials {R A ι : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {x : ι → A} :
    AlgebraicIndependent R x ↔
      LinearIndependent R fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n := by
  have monomials : (fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n) =
      (aeval x).toLinearMap ∘ basisMonomials ι R := by
    ext m
    simp [aeval_monomial]
  rw [monomials]
  exact ⟨fun hx => (basisMonomials ι R).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hx),
    LinearMap.injective_of_linearIndependent (basisMonomials ι R).span_eq⟩
theorem LinearIndependent.mul_of_forall_mem {A : Type*} [CommRing A] [Algebra k A] {a : σ → A}
    (ha : LinearIndependent k a) {S : Subalgebra k A} {b : ι → A} (hb : LinearIndependent S b)
    (mem : ∀ i, a i ∈ S) : LinearIndependent k fun p : σ × ι ↦ a p.1 * b p.2 := by
  lift a to σ → S using mem
  exact (linearIndependent_smul (.of_comp S.val.toLinearMap ha) hb :)
section Tower
variable {W : Type*} [Field W] [Algebra k W] [Algebra W L] [IsScalarTower k W L]
theorem Algebra.EssFiniteType.trans (base : EssFiniteType k W) (fibre : EssFiniteType W L) :
    EssFiniteType k L :=
  .comp k W L
theorem Algebra.EssFiniteType.tower_top (fg : EssFiniteType k L) : EssFiniteType W L :=
  .of_comp k W L
end Tower
theorem IsTranscendenceBasis.finiteDimensional_adjoin [Algebra.EssFiniteType k L] {z : σ → L}
    (hz : IsTranscendenceBasis k z) : FiniteDimensional (adjoin k (range z)) L :=
  have := hz.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range z)) L
  Algebra.finite_of_essFiniteType_of_isAlgebraic
open Algebra.TensorProduct in
open scoped TensorProduct in
instance [Algebra.EssFiniteType k L] : WellFoundedGT (IntermediateField k L) := by
  let d := includeLeftSubRight k L
  have := Algebra.EssFiniteType.isNoetherianRing L (L ⊗[k] L)
  refine StrictMono.wellFoundedGT (f := fun E ↦ Ideal.span (d '' E))
    (strictMono_of_le_iff_le fun E F ↦ ⟨fun le ↦ Ideal.span_mono (image_mono le), fun le ↦ ?_⟩)
  let π := mapOfCompatibleSMul F k k L L
  have : Module.Free F L := .of_divisionRing F L
  have zero_iff (a) : d a ∈ RingHom.ker π ↔ a ∈ F :=
    (Algebra.IsEffective.of_faithfullyFlat F L a).trans (by simp)
  have le_iff (S) : Ideal.span (d '' S) ≤ RingHom.ker π ↔ S ⊆ F := by
    simp only [Ideal.span_le, subset_def, forall_mem_image, SetLike.mem_coe, zero_iff]
  exact (le_iff E).1 (le.trans ((le_iff F).2 subset_rfl))
theorem Algebra.EssFiniteType.of_algHom {W : Type*} [Field W] [Algebra k W]
    (fg : EssFiniteType k L) (j : W →ₐ[k] L) : EssFiniteType k W := by
  obtain ⟨T, eq⟩ := Finset.exists_sup_eq_iSup fun a : W ↦ k⟮j a⟯
  have same : IntermediateField.adjoin k (j '' T) = .adjoin k (j '' univ) := by
    simpa only [← biSup_adjoin_simple (j '' _), iSup_image, iSup_univ, T.sup_eq_iSup] using! eq
  refine .of_adjoin_eq_top T.finite_toSet (map_injective j ?_)
  rwa [← IntermediateField.adjoin_univ, adjoin_map, adjoin_map]
theorem Algebra.EssFiniteType.tower_bot (fg : EssFiniteType k L) (W : Type*) [Field W] [Algebra k W]
    [Algebra W L] [IsScalarTower k W L] : EssFiniteType k W :=
  fg.of_algHom (IsScalarTower.toAlgHom k W L)
theorem IsTranscendenceBasis.injective_of_algebraicIndependent_comp {K A B ι : Type*} [Field K]
    [CommRing A] [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] {t : ι → A}
    (ht : IsTranscendenceBasis K t) {φ : A →ₐ[K] B} (hφ : AlgebraicIndependent K (φ ∘ t)) :
    Function.Injective φ := by
  let P := Algebra.adjoin K (range t)
  algebraize [φ.toRingHom, (φ.comp P.val).toRingHom]
  have := ht.isAlgebraic
  have comp_eq : algebraMap P B ∘ ht.1.aevalEquiv = aeval (φ ∘ t) :=
    Up0336_funext fun c ↦ comp_aeval_apply t φ c
  exact Algebra.IsAlgebraic.injective_tower_top A
    (.of_comp_right (comp_eq ▸ hφ) ht.1.aevalEquiv.surjective)
theorem AlgHom.injective_of_algebraicIndependent {K A B ι : Type*} [Field K] [CommRing A]
    [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] [Fintype ι] (φ : A →ₐ[K] B) {y : ι → B}
    (hy : AlgebraicIndependent K y) (mem : ∀ i, y i ∈ Set.range φ)
    (le : Algebra.trdeg K A ≤ Fintype.card ι) : Function.Injective φ := by
  obtain ⟨t, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 mem)
  have basis : IsTranscendenceBasis K t :=
    (hy.of_comp φ).isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using le)
  exact basis.injective_of_algebraicIndependent_comp hy
theorem IsTranscendenceBasis.isAlgebraic_apply {L F ι : Type*} [Field L] [Field F] [Algebra L F]
    {x : ι → F} {K B : Type*} [CommRing K] [CommRing B] [IsDomain B]
    [Algebra L K] [Algebra L B] [Algebra K B] [IsScalarTower L K B]
    (hx : IsTranscendenceBasis L x) (χ : F →ₐ[L] B) (S : Subalgebra K B) (mem : ∀ i, χ (x i) ∈ S)
    (f : F) : IsAlgebraic S (χ f) :=
  (hx.isAlgebraic.isAlgebraic f).algHom_of_forall_mem χ S (forall_mem_range.2 mem)
theorem IsTranscendenceBasis.of_sumElim {E : Type*} [Field E] [Algebra k E] [Algebra E L]
    [IsScalarTower k E L] {t : σ → E} {y : τ → L} (top : adjoin k (range t) = ⊤)
    (basis : IsTranscendenceBasis k (Sum.elim (algebraMap E L ∘ t) y)) :
    IsTranscendenceBasis k t ∧ IsTranscendenceBasis E y := by
  let ι := IsScalarTower.toAlgHom k E L
  have swapped : AlgebraicIndependent k (Sum.elim y (ι ∘ t)) := by
    simpa [ι] using basis.1.comp _ (Equiv.sumComm τ σ).injective
  obtain ⟨base, fibre⟩ := AlgebraicIndependent.sumElim_iff.1 swapped
  have ht : IsTranscendenceBasis k t := (base.of_comp ι).isTranscendenceBasis_iff_isAlgebraic.2
    (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top)
  have free : AlgebraicIndependent E y := fibre.of_forall_isAlgebraic
    (ht.isAlgebraic_apply ι _ fun l ↦ Algebra.subset_adjoin ⟨l, rfl⟩)
  have mem : ∀ l, Sum.elim (ι ∘ t) y l ∈ Algebra.adjoin E (range y) :=
    Sum.rec (fun l ↦ algebraMap_mem _ (t l)) fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩
  exact ⟨ht, free.isTranscendenceBasis_iff_isAlgebraic.2 ⟨basis.isAlgebraic_apply (.id k L) _ mem⟩⟩
theorem IsTranscendenceBasis.adjoin_of_sumElim {t : σ → L} {y : τ → L}
    (basis : IsTranscendenceBasis k (Sum.elim t y)) :
    IsTranscendenceBasis k (fun l ↦ (⟨t l, subset_adjoin k _ ⟨l, rfl⟩⟩ : adjoin k (range t))) ∧
      IsTranscendenceBasis (adjoin k (range t)) y :=
  basis.of_sumElim (adjoin_range_coord_eq_top k t)
end

-- Lib.Combinatorics.Fermion
section
open Finset Real Function
open Fintype (equivFin)
open scoped Matrix
noncomputable section
namespace Fermion
section Modes
variable {I : Type} [Fintype I] [DecidableEq I] {h : I → Bool} {μ ν : I} {b : Bool}
  {R : Type*} [CommRing R]
def sign (h : I → Bool) (μ : I) : ℤ := ∏ ν with equivFin I ν < equivFin I μ, if h ν then -1 else 1
variable (R) in
def ladderOperator (μ : I) (b : Bool) : Matrix (I → Bool) (I → Bool) R :=
  .of fun g h => if h μ ≠ b ∧ g = update h μ b then sign h μ else 0
theorem sign_update (ne : h ν ≠ b) (μ : I) :
    sign (update h ν b) μ = (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ := by
  have factor (i) : (if update h ν b i then -1 else 1 : ℤ) =
      (if i = ν then -1 else 1) * if h i then -1 else 1 := by grind
  simp only [sign, factor, prod_mul_distrib, prod_ite_eq', mem_filter_univ]
theorem ladderOperator_mul_apply (μ ν : I) (b b' : Bool) (g h : I → Bool) :
    (ladderOperator R μ b * ladderOperator R ν b') g h =
      if h ν ≠ b' ∧ update h ν b' μ ≠ b ∧ g = update (update h ν b') μ b then
        (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ * sign h ν else 0 := by
  by_cases state : h ν = b' <;>
    simp [Matrix.mul_apply, ladderOperator, ite_and, sign_update, state]
theorem ladderOperator_anticomm (μ ν : I) (b b' : Bool) :
    ladderOperator R μ b * ladderOperator R ν b' + ladderOperator R ν b' * ladderOperator R μ b =
      if μ = ν ∧ b ≠ b' then 1 else 0 := by
  ext g h
  rw [Matrix.add_apply]
  obtain rfl | ne := eq_or_ne μ ν
  · rw [ladderOperator_mul_apply, ladderOperator_mul_apply]
    obtain rfl | differ := eq_or_ne b b'
    ·
      simp
    have square : sign h μ * sign h μ = 1 := prod_mul_distrib.symm.trans (prod_eq_one (by grind))
    have state : h μ = b ∨ h μ = b' := by grind [cases Bool]
    obtain rfl | rfl := state <;> simp [differ, differ.symm, square, Matrix.one_apply]
  ·
    have cancel : (ladderOperator R μ b * ladderOperator R ν b') g h =
        -(ladderOperator R ν b' * ladderOperator R μ b) g h := by
      simp only [ladderOperator_mul_apply, update_of_ne ne, update_of_ne ne.symm, update_comm ne]
      obtain lt | lt := ((equivFin I).injective.ne ne).lt_or_gt <;>
        simp [lt, lt.not_gt, neg_ite, and_left_comm, mul_comm]
    simp [cancel, ne]
theorem star_ladderOperator [StarRing R] (μ : I) :
    star (ladderOperator R μ true) = ladderOperator R μ false := by
  ext g h
  by_cases filled : g μ = false ∧ h = update g μ true
  · simp [ladderOperator, filled, sign_update, update_eq_self_iff.2]
  · have : ¬ (h μ = true ∧ g = update h μ false) := fun emptied =>
      filled (by simp [emptied, update_eq_self_iff.2])
    simp [ladderOperator, *]
end Modes
variable {M N : ℕ}
abbrev State (M : ℕ) : Type := Fin (2 * M + 1) × Fin 2 → Bool
def energy (h : State M) : ℕ :=
  ∑ μ with h μ ≠ decide (μ.1 < M), (μ.1 - M : ℤ).natAbs
variable (M) in
def annihilateLetter (x : Fin 2) : Matrix (State M) (State M) ℤ :=
  ∑ k, ladderOperator ℤ (k, x) false
def createDifference (j : Fin (2 * M)) (y : Fin 2) : Matrix (State M) (State M) ℤ :=
  ladderOperator ℤ (j.succ, y) true - ladderOperator ℤ (j.castSucc, y) true
theorem annihilateLetter_mul_ladderOperator (x y : Fin 2) (k : Fin (2 * M + 1)) :
    annihilateLetter M x * ladderOperator ℤ (k, y) true =
      (if x = y then 1 else 0) - ladderOperator ℤ (k, y) true * annihilateLetter M x := by
  simp [annihilateLetter, eq_sub_iff_add_eq, sum_mul, mul_sum, ← sum_add_distrib,
    ladderOperator_anticomm, ite_and]
theorem annihilateLetter_mul_createDifference (x y : Fin 2) (j : Fin (2 * M)) :
    annihilateLetter M x * createDifference j y = createDifference j y * -annihilateLetter M x := by
  simp only [createDifference, mul_sub, annihilateLetter_mul_ladderOperator]
  noncomm_ring
theorem energy_add_eq_of_ladderOperator_ne_zero {μ} {g h : State M}
    (ne : ladderOperator ℤ μ true g h ≠ 0) : energy g + M = energy h + μ.1 := by
  obtain ⟨was_empty, rfl⟩ : h μ = false ∧ g = update h μ true := by
    simpa using (ite_ne_right_iff.1 ne).1
  simp only [energy, sum_filter, ← add_sum_erase _ _ (mem_univ μ)]
  rw [sum_congr rfl fun ν hν => by rw [update_of_ne (ne_of_mem_erase hν)]]
  grind
theorem sum_annihilateLetter_mul_createDifference {g h : State M}
    (hg : energy g < M) (hh : energy h < M) (x y : Fin 2) :
    ∑ j : Fin (2 * M), (annihilateLetter M x * createDifference j y) g h =
      if h = g ∧ x = y then 1 else 0 := by
  let create (k : Fin (2 * M + 1)) := ladderOperator ℤ (k, y) true
  have telescope : ∑ j, createDifference j y = create (.last _) - create 0 := by
    simp only [createDifference, sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
    rw [add_comm, ← Fin.sum_univ_succ create, Fin.sum_univ_castSucc, add_comm]
  have highest (k) : create (.last _) g k = 0 := of_not_not fun ne => by
    have : energy g + M = energy k + 2 * M := energy_add_eq_of_ladderOperator_ne_zero ne
    omega
  have lowest (k) : create 0 k h = 0 := of_not_not fun ne => by
    have : energy k + M = energy h := energy_add_eq_of_ladderOperator_ne_zero ne
    omega
  calc _ = ((if x = y then 1 else 0) - create (.last _) * annihilateLetter M x -
          annihilateLetter M x * create 0) g h := by
        rw [← Matrix.sum_apply, ← mul_sum, telescope, mul_sub, annihilateLetter_mul_ladderOperator]
    _ = (if x = y then 1 else 0 : Matrix _ _ ℤ) g h := by simp [Matrix.mul_apply, highest, lowest]
    _ = _ := by by_cases same : x = y <;> simp [same, Matrix.one_apply, eq_comm]
theorem energy_mem_Icc_of_createDifference_ne_zero {j : Fin (2 * M)} {y : Fin 2} {g h : State M}
    (ne : createDifference j y g h ≠ 0) :
    energy g + M ∈ Set.Icc (energy h + j) (energy h + j + 1) := by
  obtain upper | lower : ladderOperator ℤ (j.succ, y) true g h ≠ 0 ∨
      ladderOperator ℤ (j.castSucc, y) true g h ≠ 0 :=
    not_and_or.1 fun zero => ne (by simp [createDifference, zero])
  · simp [energy_add_eq_of_ladderOperator_ne_zero upper, add_assoc]
  · simp [energy_add_eq_of_ladderOperator_ne_zero lower]
variable {β : ℝ}
variable (M N) in
abbrev lowEnergyStates (m : ℕ) : Finset (Fin N → State M) := {h | ∑ i, energy (h i) ≤ m}
theorem lowEnergyStates_nonempty (m : ℕ) : (lowEnergyStates M N m).Nonempty :=
  ⟨fun _ μ => μ.1 < M, by simp [energy]⟩
theorem log_card_lowEnergyStates_le (hβ : 0 < β) (m : ℕ) :
    log #(lowEnergyStates M N m) ≤ β * m + N * (2 * (1 + 2 / β)) := by
  let x := exp (-β)
  have level (c : Bool) (d : ℕ) : ∑ b, x ^ (if b ≠ c then d else 0) ≤ exp (x ^ d) := by
    cases c <;> simp [add_comm (1 : ℝ), add_one_le_exp]
  have weights : ∑ k : Fin (2 * M + 1), x ^ (k - M : ℤ).natAbs ≤ 1 + 2 / β := by
    grw [← sum_exp_neg_pow_natAbs_le hβ (univ.image fun k : Fin (2 * M + 1) => k - M),
      sum_image (by grind [Set.InjOn])]
  rw [log_le_iff_le_exp (mod_cast (lowEnergyStates_nonempty m).card_pos), exp_add,
    ← inv_mul_le_iff₀ (exp_pos _)]
  calc _ = #(lowEnergyStates M N m) • x ^ m := by simp [x, ← exp_nat_mul, exp_neg, mul_comm]
    _ ≤ ∑ h : Fin N → State M, x ^ ∑ i, energy (h i) :=
        (card_nsmul_le_sum _ _ _ fun h hh =>
          pow_le_pow_of_le_one (exp_nonneg _) (by simpa [x] using hβ.le) (mem_filter.1 hh).2).trans
          (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    _ = (∏ μ : Fin (2 * M + 1) × Fin 2,
          ∑ b, x ^ if b ≠ decide (μ.1 < M) then (μ.1 - M : ℤ).natAbs else 0) ^ N := by
        simp only [energy, sum_filter, ← prod_pow_eq_pow_sum, Fintype.prod_sum, Fintype.sum_pow]
    _ ≤ exp (N * (2 * (1 + 2 / β))) := by
        grw [level, ← exp_sum, ← exp_nat_mul, Fintype.sum_prod_type_right, weights, sum_const]
        simp [mul_add]
variable (M N) in
theorem exists_log_card_lowEnergyStates_le (hβ : β ∈ Set.Ioc 0 1) (D : ℕ) : ∃ m : ℕ,
    log #(lowEnergyStates M N m) ∈ Set.Icc (β * m) (N * (24 / β)) ∧
      ∀ k ≤ D, log #(lowEnergyStates M N k) - β * k ≤ log #(lowEnergyStates M N m) - β * m := by
  let e (m : ℕ) := log #(lowEnergyStates M N m) - β * m
  obtain ⟨m, -, largest⟩ := Set.exists_max_image _ e (Set.finite_Iic D) Set.nonempty_Iic
  have nonneg : 0 ≤ e m := .trans (by simpa [e] using log_natCast_nonneg _) (largest 0 D.zero_le)
  have chernoff := calc log #(lowEnergyStates M N m)
    _ ≤ β / 2 * m + N * (2 * (2 / β + 2 / (β / 2))) := by
        grw [log_card_lowEnergyStates_le (half_pos hβ.1),
          ← (one_le_div hβ.1).2 (hβ.2.trans one_le_two)]
    _ = β / 2 * m + 12 * N / β := by field
  exact ⟨m, ⟨sub_nonneg.1 nonneg, by linear_combination 2 * chernoff + nonneg⟩, largest⟩
end Fermion
end
end

-- Lib.Probability.Independent
section
open Function Filter
namespace Discrete
variable {α β γ δ σ τ : Type} {I J : Finset Site}
theorem factorsThrough_pair_left (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.fst h
theorem factorsThrough_pair_right (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z'.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.snd h
def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I
variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}
theorem uniform_pattern (I : Finset Site) : Uniform (pattern I) := ⟨I, id, isBalanced_id, rfl⟩
namespace Uniform
theorem nonempty (_ : Uniform E) : Nonempty α := ⟨E 0⟩
section
variable (h : Uniform E)
include h
theorem comp {f : α → β} (hf : IsBalanced f) : Uniform (f ∘ E) :=
  have ⟨I, _, hπ, eq⟩ := h
  ⟨I, _, hf.comp hπ, congrArg (f ∘ ·) eq⟩
theorem comp_equiv {F : Type} [EquivLike F α β] (e : F) : Uniform (e ∘ E) :=
  h.comp (.of_bijective (EquivLike.bijective e))
theorem dependsOnFinite : DependsOnFinite E :=
  h.elim fun I ⟨π, _, eq⟩ => eq ▸ (dependsOnFinite_pattern I).comp π
theorem surjective : Surjective E :=
  h.elim fun I ⟨_, hπ, eq⟩ => eq ▸ hπ.surjective.comp (pattern_surjective I)
theorem finite : Finite α := h.elim fun _ ⟨π, hπ, _⟩ => Finite.of_surjective π hπ.surjective
theorem eventually_exists_eq_comp_pattern :
    ∀ᶠ J in atTop, ∃ π, IsBalanced π ∧ E = π ∘ pattern J := by
  obtain ⟨I, π, hπ, rfl⟩ := h
  filter_upwards [eventually_ge_atTop I] with J le
  exact ⟨_, hπ.comp
    (isBalanced_restrict (α := fun n : J => Symbol n) (Set.inclusion_injective le)), rfl⟩
theorem isBalanced_of_comp {f : α → β} (hf : Uniform (f ∘ E)) : IsBalanced f := by
  obtain ⟨I, ⟨π, hπ, rfl⟩, π', hπ', eq⟩ :=
    (h.eventually_exists_eq_comp_pattern.and hf.eventually_exists_eq_comp_pattern).exists
  obtain rfl : f ∘ π = π' := (pattern_surjective I).injective_comp_right eq
  exact hπ'.of_comp hπ
theorem smul (g : LocalPerm) : Uniform (g • E) := by
  obtain ⟨I, hg, π, hπ, rfl⟩ :=
    (g⁻¹.eventually_mem_localPermsOn.and h.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  exact ⟨I, π ∘ e, hπ.comp (.of_bijective e.bijective), funext fun ω => congrArg π (he ω)⟩
end
theorem exists_smul_eq (h₁ : Uniform E₁) (h₂ : Uniform E₂) : ∃ g : LocalPerm, g • E₁ = E₂ := by
  obtain ⟨I, ⟨π₁, hπ₁, rfl⟩, π₂, hπ₂, rfl⟩ :=
    (h₁.eventually_exists_eq_comp_pattern.and h₂.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, rfl⟩ := hπ₁.exists_perm hπ₂
  obtain ⟨g, acts⟩ := exists_localPerm_pattern_eq e
  exact ⟨g⁻¹, funext fun ω => congrArg π₁ (acts ω)⟩
theorem exists_smul_eq_and {D' : SampleSpace → β} (h₁ : Uniform (pair E₁ E'))
    (h₂ : Uniform (pair E₂ D')) : ∃ g : LocalPerm, g • E₁ = E₂ ∧ g • E' = D' :=
  (h₁.exists_smul_eq h₂).imp fun _ eq => ⟨congrArg (Prod.fst ∘ ·) eq, congrArg (Prod.snd ∘ ·) eq⟩
theorem fst (h : Uniform (pair E E')) : Uniform E := h.comp isBalanced_fst
theorem snd (h : Uniform (pair E E')) : Uniform E' := h.comp isBalanced_snd
theorem swap (h : Uniform (pair E E')) : Uniform (pair E' E) :=
  h.comp (.of_bijective Prod.swap_bijective)
theorem shear [AddGroup α] (h : Uniform (pair E E')) (κ : β → α) : Uniform (pair (E + κ ∘ E') E') :=
  h.comp (.of_bijective (bijective_shear κ))
variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h
theorem subfamily {i : τ → σ} (hi : Injective i) : Uniform fun ω t => E ω (i t) :=
  h.comp (isBalanced_restrict hi)
theorem apply (i : σ) : Uniform (E · i) := h.comp (isBalanced_eval i)
theorem splitAt (i : σ) : Uniform (pair (E · i) fun ω (j : {j // j ≠ i}) => E ω j) := by
  classical exact h.comp_equiv (Equiv.piSplitAt i α)
end Uniform
variable (α) in
theorem exists_uniform_ker_eq_ker_pattern [Finite α] [Nonempty α] (I : Finset Site) :
    ∃ J, Disjoint J I ∧ ∃ E : SampleSpace → α, Uniform E ∧ Setoid.ker E = .ker (pattern J) := by
  obtain ⟨l, hl⟩ := (I.image Prod.snd).exists_notMem
  let J : Finset Site := {(⟨Nat.card α, Nat.card_pos⟩, l)}
  obtain ⟨e⟩ : Nonempty (Pattern J ≃ α) := Finite.card_eq.1 (by simp [J])
  exact ⟨J, by grind [Finset.disjoint_left], _, (uniform_pattern J).comp_equiv e,
    Setoid.ext fun _ _ => e.injective.eq_iff⟩
theorem Uniform.exists_ker_eq_ker_smul (h : Uniform E) :
    ∃ (g : LocalPerm) (I : Finset Site), Setoid.ker E = Setoid.ker (g • pattern I) := by
  obtain ⟨_, _⟩ := And.intro h.finite h.nonempty
  obtain ⟨I, -, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern α ∅
  obtain ⟨g, rfl⟩ := hW.exists_smul_eq h
  exact ⟨g, I, Setoid.ext fun _ _ => Setoid.ext_iff.1 reads _ _⟩
variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}
def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ) (f : γ → α) (f' : δ → β),
    Uniform (pair E E') ∧ Z = f ∘ E ∧ Z' = f' ∘ E'
theorem Uniform.independent (h : Uniform (pair E E')) : Independent E E' :=
  ⟨_, _, E, E', id, id, h, rfl, rfl⟩
theorem Independent.uniform_pair (h : Independent E E') (hE : Uniform E) (hE' : Uniform E') :
    Uniform (pair E E') := by
  obtain ⟨_, _, A, A', f, f', both, rfl, rfl⟩ := h
  exact both.comp ((both.fst.isBalanced_of_comp hE).prodMap (both.snd.isBalanced_of_comp hE'))
theorem Independent.comp (h : Independent Z Z') (g : α → γ) (g' : β → δ) :
    Independent (g ∘ Z) (g' ∘ Z') := by
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  exact ⟨_, _, E, E', g ∘ f, g' ∘ f', both, rfl, rfl⟩
theorem Independent.mono (h : Independent Z Z') (hY : Y.FactorsThrough Z)
    (hY' : Y'.FactorsThrough Z') : Independent Y Y' := by
  rw [← hY.extend_comp fun _ => Y 0, ← hY'.extend_comp fun _ => Y' 0]
  exact h.comp _ _
theorem independent_pattern (disjoint : Disjoint I J) : Independent (pattern I) (pattern J) :=
  Uniform.independent <| (uniform_pattern _).comp_equiv (Equiv.piFinsetUnion Symbol disjoint).symm
theorem DependsOnFinite.independent_unit (hZ : DependsOnFinite Z) : Independent Z fun _ => () :=
  hZ.elim fun I hI =>
    (independent_pattern (Finset.disjoint_empty_right I)).mono hI fun _ _ _ => rfl
variable (α) in
theorem DependsOnFinite.exists_uniform_independent [Finite α] [Nonempty α]
    (hY : DependsOnFinite Y) :
    ∃ E : SampleSpace → α, Uniform E ∧ Independent E Y :=
  have ⟨I, hI⟩ := hY
  have ⟨_, fresh, E, hE, reads⟩ := exists_uniform_ker_eq_ker_pattern α I
  ⟨E, hE, (independent_pattern fresh).mono reads.ge hI⟩
variable (α) in
theorem Uniform.exists_uniform_pair [Finite α] [Nonempty α] (h : Uniform E') :
    ∃ E : SampleSpace → α, Uniform (pair E E') :=
  have ⟨E, hE, fresh⟩ := h.dependsOnFinite.exists_uniform_independent α
  ⟨E, fresh.uniform_pair hE h⟩
namespace Independent
theorem symm : Independent Z Z' → Independent Z' Z :=
  fun ⟨_, _, _, _, _, _, both, left, right⟩ => ⟨_, _, _, _, _, _, both.swap, right, left⟩
theorem left : Independent Z Z' → DependsOnFinite Z :=
  fun ⟨_, _, _, _, f, _, both, left, _⟩ => left ▸ both.fst.dependsOnFinite.comp f
theorem right (h : Independent Z Z') : DependsOnFinite Z' := h.symm.left
theorem comp_left (h : Independent Z Z') (f : α → γ) : Independent (f ∘ Z) Z' := h.comp f id
theorem of_pair_left (h : Independent Z (pair Y Y')) : Independent Z Y := h.comp id Prod.fst
theorem of_pair_right (h : Independent Z (pair Y Y')) : Independent Z Y' := h.comp id Prod.snd
theorem exists_fixing_factorsThrough (h : Independent Z Z') (I : Finset Site) :
    ∃ g : LocalPerm, g • Z = Z ∧
      ∃ J, Disjoint I J ∧ (g • Z').FactorsThrough (pattern J) := by
  obtain ⟨_, γ, E, E', f, f', both, rfl, rfl⟩ := h
  obtain ⟨K, hK⟩ := both.fst.dependsOnFinite
  obtain ⟨_, _⟩ := And.intro both.snd.finite both.snd.nonempty
  obtain ⟨J, fresh, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern γ (I ∪ K)
  obtain ⟨hJI, hJK⟩ : Disjoint J I ∧ Disjoint J K := Finset.disjoint_union_right.1 fresh
  have target : Uniform (pair E W) :=
    ((independent_pattern hJK.symm).mono hK reads.ge).uniform_pair both.fst hW
  obtain ⟨g, fixes, rfl⟩ := both.exists_smul_eq_and target
  exact ⟨g, congrArg (f ∘ ·) fixes, J, hJI.symm, fun _ _ agree => congrArg f' (reads.ge agree)⟩
end Independent
theorem DependsOnFinite.exists_smul_smul_eq (hZ : DependsOnFinite Z) :
    ∃ g : LocalPerm, Independent (g • Z) Z ∧ g • g • Z = Z := by
  obtain ⟨I, f, rfl⟩ := hZ.exists_eq_comp_pattern
  obtain ⟨E, joint⟩ := (uniform_pattern I).exists_uniform_pair (Pattern I)
  obtain ⟨g, rfl, back⟩ := joint.swap.exists_smul_eq_and joint
  exact ⟨g, joint.independent.comp f f, congrArg (f ∘ ·) back⟩
namespace Uniform
theorem exists_eq_comp_of_independent (h : Uniform E) (hY : Independent E Y) :
    ∃ (δ : Type) (T : SampleSpace → δ) (f : δ → γ), Uniform (pair E T) ∧ Y = f ∘ T := by
  obtain ⟨_, δ, _, T, _, f, both, rfl, eq⟩ := hY
  exact ⟨δ, T, f, (both.independent.comp_left _).uniform_pair h both.snd, eq⟩
theorem add_comp_and_independent [AddGroup α] (h : Uniform E) (hY : Independent E Y) (κ : γ → α) :
    Uniform (E + κ ∘ Y) ∧ Independent (E + κ ∘ Y) Y := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have sheared : Uniform (pair (E + κ ∘ f ∘ T) T) := joint.shear (κ ∘ f)
  exact ⟨sheared.fst, sheared.independent.comp id f⟩
theorem independent_pair (h : Uniform (pair E E')) (hY : Independent (pair E E') Y) :
    Independent E (pair Y E') := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have regrouped : Uniform (pair E (pair E' T)) := joint.comp_equiv (Equiv.prodAssoc ..)
  exact regrouped.independent.comp id fun p => (f p.2, p.1)
section Tuple
variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h
theorem independent_of_notMem {s : Finset σ} {i : σ} (hi : i ∉ s) :
    Independent (E · i) fun ω (j : s) => E ω j :=
  (h.splitAt i).independent.comp id fun x (j : s) => x ⟨j, ne_of_mem_of_not_mem j.2 hi⟩
end Tuple
open QuotientAddGroup
variable [AddCommGroup α]
theorem add_of_uniform_mk {H : AddSubgroup α} {U : SampleSpace → H} {T : SampleSpace → α}
    (h : Uniform U) (hT : Independent U T) (low : Uniform (mk' H ∘ T)) :
    Uniform (T + Subtype.val ∘ U) := by
  let high (a : α) : H := ⟨-(a : α ⧸ H).out + a, QuotientAddGroup.eq.1 (out_eq' _)⟩
  have digits : Bijective fun p : H × α ⧸ H => p.2.out + p.1 :=
    bijective_iff_has_inverse.2
      ⟨fun a => (high a, a), fun p => by simp [high], fun a => by simp [high]⟩
  obtain ⟨uniform, indep⟩ := h.add_comp_and_independent hT high
  have joint : Uniform (pair (U + high ∘ T) (mk' H ∘ T)) :=
    (indep.comp id _).uniform_pair uniform low
  convert joint.comp (.of_bijective digits) using 1
  funext ω
  simp [high]
  abel
theorem exists_mk_eq {Λ Λ' : AddSubgroup α} (h : Uniform (mk' (Λ ⊓ Λ') ∘ Z)) :
    ∃ (τ : Type) (U : SampleSpace → τ), Uniform (pair U (mk' Λ' ∘ Z)) ∧
      Setoid.ker (pair (mk' (Λ ⊔ Λ') ∘ Z) U) = Setoid.ker (mk' Λ ∘ Z) := by
  let p := map Λ (Λ ⊔ Λ') (.id α) le_sup_left
  obtain ⟨τ, r, bijective⟩ : ∃ (τ : Type) (r : α ⧸ Λ → τ), Bijective fun c => (p c, r c) :=
    IsBalanced.of_surjective_addMonoidHom p (.of_comp (g := mk) mk_surjective)
  have eq_iff (x y : α) : (x : α ⧸ Λ) = y ↔ (x : α ⧸ Λ ⊔ Λ') = y ∧ r x = r y :=
    bijective.1.eq_iff.symm.trans Prod.ext_iff
  let ψ (c : α ⧸ Λ ⊓ Λ') := (r (map _ Λ (.id α) inf_le_left c), map _ Λ' (.id α) inf_le_right c)
  have ψ_eq (x : α) : ψ x = (r x, ↑x) := rfl
  have injective : Injective ψ := mk_surjective.forall₂.2 fun x y same => by
    rw [ψ_eq, ψ_eq, Prod.mk.injEq, QuotientAddGroup.eq] at same
    obtain ⟨same_r, mem : -x + y ∈ Λ'⟩ := same
    have left : (x : α ⧸ Λ) = y :=
      (eq_iff x y).2 ⟨QuotientAddGroup.eq.2 (AddSubgroup.mem_sup_right mem), same_r⟩
    exact QuotientAddGroup.eq.2 ⟨QuotientAddGroup.eq.1 left, mem⟩
  have onto : Surjective ψ := fun (u, y) => by
    obtain ⟨y, rfl⟩ := mk_surjective y
    obtain ⟨x, hx⟩ := bijective.2.comp mk_surjective (y, u)
    obtain ⟨agree : (x : α ⧸ Λ ⊔ Λ') = y, rfl⟩ := Prod.mk.inj hx
    obtain ⟨v, hv, v', hv', sum : v + v' = -x + y⟩ :=
      AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 agree)
    have right : (↑(x + v) : α ⧸ Λ') = y :=
      QuotientAddGroup.eq.2 (by simpa [add_assoc, ← sum] using hv')
    exact ⟨↑(x + v), by rw [ψ_eq, mk_add_of_mem x hv, right]⟩
  refine ⟨τ, r ∘ mk' Λ ∘ Z, h.comp (.of_bijective ⟨injective, onto⟩), Setoid.ext fun _ _ => ?_⟩
  exact Prod.ext_iff.trans (eq_iff ..).symm
end Uniform
end Discrete
end

-- Lib.Probability.Uniform
section
open Real
open scoped BigOperators
section
namespace Finset
end Finset
open Finset
variable {Ω Ω' α β : Type*} (s : Finset Ω)
open Classical in
noncomputable def Finset.fibre (X : Ω → α) (ω : Ω) : Finset Ω := {ω' ∈ s | X ω' = X ω}
open Classical in
noncomputable def Finset.prob (E : Ω → Prop) : ℝ := #{ω ∈ s | E ω} / #s
variable {s} {X : Ω → α} {Y : Ω → β} {E F : Ω → Prop}
theorem Finset.expect_nonpos_of_subset {t : Finset Ω} {f g d : Ω → ℝ} (subset : t ⊆ s)
    (inside : ∀ ω ∈ t, g ω + d ω ≤ f ω) (outside : ∀ ω ∈ s, ω ∉ t → g ω ≤ f ω)
    (le : 𝔼 ω ∈ s, f ω ≤ 𝔼 ω ∈ s, g ω) : 𝔼 ω ∈ t, d ω ≤ 0 := by
  have sum_le := calc ∑ ω ∈ t, d ω
    _ ≤ ∑ ω ∈ t, (f ω - g ω) := sum_le_sum (by simpa only [le_sub_iff_add_le'])
    _ ≤ ∑ ω ∈ s, (f ω - g ω) := sum_le_sum_of_subset_of_nonneg subset (by simpa)
    _ ≤ 0 := by grw [← card_mul_expect, expect_sub_distrib, le, sub_self, mul_zero]
  grw [expect_eq_sum_div_card, sum_le, zero_div]
theorem Finset.log_card_le_log_card {t : Finset Ω} (subset : t ⊆ s) : log #t ≤ log #s :=
  log_natCast_le_log_natCast (card_le_card subset)
@[simp] theorem Finset.mem_fibre {ω ω' : Ω} : ω' ∈ s.fibre X ω ↔ ω' ∈ s ∧ X ω' = X ω := by
  simp [fibre]
theorem Finset.fibre_subset (ω : Ω) : s.fibre X ω ⊆ s := fun _ h ↦ (mem_fibre.1 h).1
theorem Finset.fibre_nonempty {ω : Ω} (hω : ω ∈ s) : (s.fibre X ω).Nonempty := ⟨ω, by simp [hω]⟩
theorem Finset.fibre_congr {ω ω' : Ω} (h : X ω = X ω') : s.fibre X ω = s.fibre X ω' := by
  rw [fibre, fibre, h]
theorem Finset.fibre_prod (ω : Ω) : s.fibre (fun ω ↦ (X ω, Y ω)) ω = (s.fibre X ω).fibre Y ω := by
  ext
  simp [and_assoc]
theorem Finpartition.exists_split [DecidableEq Ω] (P : Finpartition s) (ω₀ : Ω) (Y : Ω → α) :
    ∃ P' : Finpartition s, ∀ ω ∈ s, ∀ ω' ∈ s,
      P'.part ω = P'.part ω' ↔ P.part ω = P.part ω' ∧ (P.part ω = P.part ω₀ → Y ω = Y ω') := by
  classical
  let label (ω : Ω) := (P.part ω, if P.part ω = P.part ω₀ then some (Y ω) else none)
  refine ⟨.ofSetSetoid (.ker label) s, fun ω hω ω' hω' ↦ ?_⟩
  rw [← Finpartition.mem_part_iff_part_eq_part _ hω hω', Finpartition.mem_part_ofSetSetoid_iff_rel,
    Setoid.ker_def]
  grind
theorem Finset.prob_nonneg : 0 ≤ s.prob E := by
  unfold prob
  positivity
theorem Finset.prob_le_one : s.prob E ≤ 1 := by
  grw [prob, card_filter_le, div_self_le_one]
theorem Finset.prob_eq_expect [DecidablePred E] : s.prob E = 𝔼 ω ∈ s, if E ω then (1 : ℝ) else 0 := by
  rw [prob, expect_eq_sum_div_card, sum_boole]
  congr!
theorem Finset.expect_comp_eq_sum {t : Finset α} (maps : ∀ ω ∈ s, X ω ∈ t) (f : α → ℝ) :
    𝔼 ω ∈ s, f (X ω) = ∑ a ∈ t, s.prob (X · = a) * f a := by
  classical
  simp only [prob_eq_expect, expect_mul, ← expect_sum_comm]
  exact expect_congr rfl (by simp +contextual [maps])
theorem Finset.expect_expect_fibre_self (Y : Ω → β) (f : Finset Ω → Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f (s.fibre Y ω) ω' = 𝔼 ω ∈ s, f (s.fibre Y ω) ω := by
  set t := s.fibre Y
  simp only [expect_eq_sum_div_card, sum_div (t _)]
  congr 1
  calc _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω) ω' / #(t ω) := sum_comm' (by grind [mem_fibre])
    _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω') ω' / #(t ω') := by
        congr! 2 with _ _ _ mem
        rw [show t _ = t _ from fibre_congr (mem_fibre.1 mem).2]
    _ = _ := sum_congr rfl fun _ mem ↦ by simp [t, mul_div_cancel₀, (fibre_nonempty mem).ne_empty]
theorem Finset.expect_expect_fibre (Y : Ω → β) (f : Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f ω' = 𝔼 ω ∈ s, f ω :=
  expect_expect_fibre_self Y fun _ ↦ f
theorem Finset.expect_prob_fibre (Y : Ω → β) (E : Finset Ω → Ω → Prop) :
    𝔼 ω ∈ s, (s.fibre Y ω).prob (E (s.fibre Y ω)) = s.prob fun ω ↦ E (s.fibre Y ω) ω := by
  classical simpa only [prob_eq_expect] using
    expect_expect_fibre_self Y fun t ω ↦ if E t ω then 1 else 0
theorem Finset.prob_mono (h : ∀ ω ∈ s, E ω → F ω) : s.prob E ≤ s.prob F := by
  classical
  simp only [prob_eq_expect]
  exact expect_le_expect (by grind)
theorem Finset.prob_congr (h : ∀ ω ∈ s, E ω ↔ F ω) : s.prob E = s.prob F :=
  (prob_mono fun ω hω ↦ (h ω hω).mp).antisymm (prob_mono fun ω hω ↦ (h ω hω).mpr)
theorem Finset.prob_eq_zero_iff : s.prob E = 0 ↔ ∀ ω ∈ s, ¬ E ω := by
  simp +contextual [prob, eq_empty_iff_forall_notMem]
theorem Finset.prob_pos {ω : Ω} (hω : ω ∈ s) (hE : E ω) : 0 < s.prob E :=
  prob_nonneg.lt_of_ne' fun zero ↦ prob_eq_zero_iff.1 zero ω hω hE
theorem Finset.prob_eq_one (hs : s.Nonempty) (h : ∀ ω ∈ s, E ω) : s.prob E = 1 := by
  classical simp [prob, filter_true_of_mem h, hs.ne_empty]
theorem Finset.prob_not (hs : s.Nonempty) : s.prob (fun ω ↦ ¬ E ω) = 1 - s.prob E := by
  classical
  rw [← expect_const hs 1, prob_eq_expect, prob_eq_expect, ← expect_sub_distrib]
  exact expect_congr rfl (by grind)
theorem Finset.prob_or_le : s.prob (fun ω ↦ E ω ∨ F ω) ≤ s.prob E + s.prob F := by
  classical
  simp only [prob_eq_expect, ← expect_add_distrib]
  exact expect_le_expect (by grind)
theorem Finset.prob_product (s : Finset Ω) (t : Finset Ω') (E : Ω → Prop) (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1 ∧ G ω.2) = s.prob E * t.prob G := by
  classical
  simp only [prob, div_mul_div_comm, ← Nat.cast_mul, ← card_product, ← filter_product]
theorem Finset.prob_product_fst {t : Finset Ω'} (ht : t.Nonempty) (E : Ω → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1) = s.prob E := by
  simpa [prob_eq_one ht] using prob_product s t E fun _ ↦ True
theorem Finset.prob_product_snd (hs : s.Nonempty) {t : Finset Ω'} (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ G ω.2) = t.prob G := by
  simpa [prob_eq_one hs] using prob_product s t (fun _ ↦ True) G
theorem Finset.prob_product_and {t : Finset Ω'} (E : Ω → Prop) (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1 ∧ G ω.2) = (s ×ˢ t).prob (E ·.1) * (s ×ˢ t).prob (G ·.2) := by
  obtain empty | nonempty := (s ×ˢ t).eq_empty_or_nonempty
  · simp [empty, prob]
  · rw [prob_product, prob_product_fst nonempty.snd, prob_product_snd nonempty.fst]
theorem Finset.mul_prob_le_expect {f : Ω → ℝ} {L : ℝ} (hf : ∀ ω ∈ s, 0 ≤ f ω)
    (hE : ∀ ω ∈ s, E ω → L ≤ f ω) : L * s.prob E ≤ 𝔼 ω ∈ s, f ω := by
  classical
  rw [prob_eq_expect, mul_expect]
  exact expect_le_expect (by grind)
theorem Finset.one_lt_mul_prob_nonneg {f : Ω → ℝ} {L u : ℝ} (hs : s.Nonempty) (hu : 1 < u) (hL : 0 ≤ L)
    (le : ∀ ω ∈ s, f ω ≤ u * L) (le_mean : L ≤ 𝔼 ω ∈ s, f ω) :
    1 < u * s.prob (0 ≤ f ·) := by
  by_cases! all : ∀ ω ∈ s, 0 ≤ f ω
  · rwa [prob_eq_one hs all, mul_one]
  obtain ⟨ω₀, hω₀, neg⟩ := all
  have lt := calc L ≤ 𝔼 ω ∈ s, f ω := le_mean
    _ < 𝔼 ω ∈ s, L * (u * if 0 ≤ f ω then 1 else 0) :=
        expect_lt_expect (fun ω hω ↦ by split_ifs <;> linarith [le ω hω])
          ⟨ω₀, hω₀, by simpa [neg.not_ge]⟩
    _ = L * (u * s.prob (0 ≤ f ·)) := by simp only [← mul_expect, prob_eq_expect]
  exact lt_of_mul_lt_mul_left (by rwa [mul_one]) hL
end
end

-- Lib.Topology.PrincipalCovering
section
open Filter Function Set Topology
variable {G Z X : Type*} [Group G] [MulAction G Z] [TopologicalSpace Z] [TopologicalSpace X]
  {q : Z → X}
namespace IsQuotientCoveringMap
theorem exists_eq_smul_of_comp_eq (hq : IsQuotientCoveringMap q G) {A : Type*} [TopologicalSpace A]
    [ConnectedSpace A] {τ τ' : A → Z} (hτ : Continuous τ) (hτ' : Continuous τ')
    (comp_eq : q ∘ τ' = q ∘ τ) : ∃ g : G, ∀ a, τ' a = g • τ a := by
  obtain ⟨a₀⟩ : Nonempty A := inferInstance
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (congrFun comp_eq a₀)
  have lifts : q ∘ τ' = q ∘ fun a ↦ g • τ a := by
    simpa only [comp_def, hq.map_smul] using comp_eq
  exact ⟨g, congrFun <| hq.isCoveringMap.eq_of_comp_eq hτ'
    ((hq.continuous_const_smul g).comp hτ) lifts a₀ hg.symm⟩
theorem exists_equivariant_lift (hq : IsQuotientCoveringMap q G) {H Y : Type*} [Group H]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y] [MulAction H Y]
    [ContinuousConstSMul H Y] (g : C(Y, X)) (invariant : ∀ (h : H) y, g (h • y) = g y) {y₀ z₀}
    (start : q z₀ = g y₀) : ∃ (F : C(Y, Z)) (ρ : H →* G), F y₀ = z₀ ∧ q ∘ F = g ∧
      ∀ h y, F (h • y) = ρ h • F y := by
  obtain ⟨F, ⟨rfl, lifts⟩, -⟩ := hq.isCoveringMap.existsUnique_continuousMap_lifts g y₀ z₀ start
  choose ρ moves using fun h : H ↦ hq.exists_eq_smul_of_comp_eq F.continuous
    (τ' := fun y ↦ F (h • y)) (by fun_prop) (funext fun y ↦ by simpa [← lifts] using invariant h y)
  have map_mul (h h') : ρ (h * h') = ρ h * ρ h' :=
    hq.isCancelSMul.right_cancel _ _ (F y₀) (by simp only [mul_smul, ← moves])
  exact ⟨F, .mk' ρ map_mul, rfl, lifts, moves⟩
end IsQuotientCoveringMap
end

-- Definitions.Shimura.Pure
section
open Matrix Complex
noncomputable section
class HermitianDatum (n : ℕ) extends LieLattice n where
  base : Fin n → ℝ
  base_mem : base ∈ toLieLattice.periodPoints
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
def domain : Set (Fin n → ℝ) := connectedComponentIn D.periodPoints D.base
def dim : ℕ := (D.ad ℝ D.base).rank / 2
open Pointwise in
def aut : Subgroup (GL (Fin n) ℤ) := D.autGroup ℤ ⊓ MulAction.stabilizer _ D.domain
def subdomain (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℝ) := {y ∈ D.domain | y ∈ U.realSpan}
protected abbrev FrameMatrix := Fin n → Fin D.dim → ℂ
protected def IsFrame (y : Fin n → ℝ) (B : D.FrameMatrix) : Prop :=
  y ∈ D.domain ∧ (D.ad ℝ y).map ofReal * of B = I • of B ∧ (of B).rank = D.dim
variable (Γ : Subgroup (GL (Fin n) ℤ))
structure IsArithmetic : Prop where
  le : Γ ≤ D.aut
  isFiniteRelIndex : Γ.IsFiniteRelIndex D.aut
protected structure IsForm (k : ℕ) (f : D.FrameMatrix → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ y, D.IsFrame y B}
  wt : ∀ y B, D.IsFrame y B → ∀ g : Matrix (Fin D.dim) (Fin D.dim) ℂ, g.det ≠ 0 →
    f (of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ y B, D.IsFrame y B → f (γ.1.map (Int.cast : ℤ → ℂ) * of B) = f B
  bdd : ∃ C : ℝ, ∀ y B, D.IsFrame y B →
    ‖f B‖ ^ 2 * ‖((of B)ᴴ * D.killing ℂ * of B).det‖ ^ k ≤ C
def IsZariskiClosed (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (D.FrameMatrix → ℂ), (∀ f ∈ T, ∃ k, D.IsForm Γ k f) ∧
    V = {y ∈ D.domain | ∀ f ∈ T, ∀ B, D.IsFrame y B → f B = 0}
def IsCutOutInWeight (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (D.FrameMatrix → ℂ), (∀ f ∈ T, ∃ k ≤ δ, D.IsForm Γ k f) ∧
    V = {y ∈ D.domain | ∀ f ∈ T, ∀ B, D.IsFrame y B → f B = 0}
protected def IsSpecial (S : Set (Fin n → ℝ)) : Prop :=
  ∃ U, D.IsRationalSubalgebra U ∧ (D.subdomain U).Nonempty ∧ S = Γ.translates (D.subdomain U)
protected abbrev IsSubvariety (V : Set (Fin n → ℝ)) : Prop :=
  Zariski.IsSubvariety (D.IsZariskiClosed Γ) V
protected abbrev IsOptimal (V W : Set (Fin n → ℝ)) : Prop :=
  Zariski.IsOptimal (D.IsZariskiClosed Γ) (D.IsSpecial Γ) V W
protected abbrev IsAtypical (S V W : Set (Fin n → ℝ)) : Prop :=
  Zariski.IsAtypical (D.IsZariskiClosed Γ) (D.IsSpecial Γ) S V W
end HermitianDatum
end
end

-- Lib.Analysis.Normed.Auerbach
section
open Module Set
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
theorem Module.exists_basis_norm_repr_le {n : ℕ} (finrank_eq : finrank 𝕜 E = n) :
    ∃ b : Basis (Fin n) 𝕜 E, (∀ i, ‖b i‖ ≤ 1) ∧ ∀ x i, ‖b.repr x i‖ ≤ ‖x‖ := by
  have := FiniteDimensional.proper_rclike 𝕜 E
  let e := finBasisOfFinrankEq 𝕜 E finrank_eq
  have continuous : Continuous (‖e.det ·‖) := e.continuous_toMatrix.matrix_det.norm
  obtain ⟨x, hx, largest⟩ := (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).exists_isMaxOn
    ⟨0, by simp⟩ continuous.continuousOn
  have pos : 0 < ‖e.det x‖ := (largest fun i _ ↦ mem_closedBall_zero_iff.2
    (norm_smul_inv_norm (𝕜 := 𝕜) (e.ne_zero i)).le).trans_lt' <| by
      simp [e.det.map_smul_univ, e.det_self, Finset.prod_pos, e.ne_zero]
  obtain ⟨b, rfl⟩ := e.exists_coe_eq (norm_pos_iff.1 pos).isUnit
  have small (i) (y) (hy : y ∈ Metric.closedBall 0 1) : ‖b.coord i y‖ ≤ 1 := by
    simpa [e.det_update, pos] using largest ((update_mem_pi_iff_of_mem hx).2 fun _ ↦ hy)
  exact ⟨b, by simpa using hx, fun y i ↦ by
    simpa using (b.coord i).bound_of_ball_bound' one_pos 1 (small i) y⟩
theorem Real.exists_forall_lt_two_mul {X : Type*} {f : X → ℝ} {s : Set X}
    (bounded : ∃ C, ∀ x ∈ s, f x ≤ C) {a} (ha : a ∈ s) (pos : 0 < f a) :
    ∃ x ∈ s, ∀ y ∈ s, f y < 2 * f x := by
  obtain ⟨M, sup⟩ := Real.exists_isLUB (.image f ⟨a, ha⟩) (bounded.imp fun _ ↦ forall_mem_image.2)
  have half_lt : M / 2 < M := half_lt_self (pos.trans_le (sup.1 ⟨a, ha, rfl⟩))
  obtain ⟨_, ⟨x, hx, rfl⟩, large : M / 2 < f x, -⟩ := sup.exists_between half_lt
  exact ⟨x, hx, fun y hy ↦ by linarith [sup.1 ⟨y, hy, rfl⟩]⟩
theorem LinearMap.exists_lagrange_basis {X V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {S : V →ₗ[𝕜] X → 𝕜} (injective : Function.Injective S)
    (bounded : ∀ f, ∃ C, ∀ x, ‖S f x‖ ≤ C) :
    ∃ (p : Fin (finrank 𝕜 V) → X) (ℓ : Basis (Fin (finrank 𝕜 V)) 𝕜 V),
      (∀ i j, S (ℓ j) (p i) = if i = j then 1 else 0) ∧ ∀ j x, ‖S (ℓ j) x‖ < 2 := by
  let e := finBasis 𝕜 V
  let A := Matrix.of (S ∘ e)
  obtain ⟨p₀, ne : A.maximalMinor p₀ ≠ 0⟩ := linearIndependent_iff_exists_det_ne_zero.1
    (e.linearIndependent.map' S (ker_eq_bot.2 injective))
  choose C le_C using fun j ↦ bounded (e j)
  obtain ⟨M, le_M⟩ := Finite.exists_le C
  have minor_le : ∃ B, ∀ p ∈ univ, ‖A.maximalMinor p‖ ≤ B := ⟨_, fun p _ ↦ Matrix.det_le
    (abv := NormedField.toAbsoluteValue 𝕜) fun i j ↦ (le_C i (p j)).trans (le_M i)⟩
  obtain ⟨p, -, half : ∀ q ∈ univ, ‖A.maximalMinor q‖ < 2 * ‖A.maximalMinor p‖⟩ :=
    Real.exists_forall_lt_two_mul minor_le (mem_univ p₀) (norm_pos_iff.2 ne)
  have pos : 0 < ‖A.maximalMinor p‖ := by linarith [half p trivial]
  obtain ⟨ℓ, dual, value⟩ :=
    e.exists_echelon_of_maximalMinor_ne_zero S (norm_pos_iff.1 pos) fun _ ↦ rfl
  refine ⟨p, ℓ, fun i j ↦ ?_, fun j x ↦ ?_⟩
  · simpa only [eq_comm (a := i)] using dual j i
  ·
    rw [value, A.inv_submatrix_mul_apply, norm_div, div_lt_iff₀ pos]
    exact half _ trivial
theorem Seminorm.exists_linearEquiv_mem_Icc {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] (p : Seminorm 𝕜 E) (definite : ∀ x, p x = 0 → x = 0) {n : ℕ}
    (finrank_eq : finrank 𝕜 E = n) :
    ∃ e : (Fin n → 𝕜) ≃ₗ[𝕜] E, ∀ v, p (e v) ∈ Icc ‖v‖ (n * ‖v‖) := by
  let : NormedAddCommGroup E := AddGroupNorm.toNormedAddCommGroup ⟨p.toAddGroupSeminorm, definite⟩
  let : NormedSpace 𝕜 E := ⟨fun c x ↦ (map_smul_eq_mul p c x).le⟩
  obtain ⟨b, norm_le, repr_le⟩ := Module.exists_basis_norm_repr_le finrank_eq
  have lower (x) : ‖b.equivFun x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (repr_le x)
  have upper (x) : ‖x‖ ≤ n * ‖b.equivFun x‖ := by
    simpa using norm_sum_le_of_le .univ fun i _ ↦ show ‖b.equivFun x i • b i‖ ≤ ‖b.equivFun x‖ by
      grw [norm_smul, norm_le_pi_norm _ i, norm_le, mul_one]
  exact ⟨b.equivFun.symm, b.equivFun.surjective.forall.2 fun x ↦ by simpa using! ⟨lower x, upper x⟩⟩
open scoped NNReal in
theorem exists_sq_norm_le_mul_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (J : E ≃L[ℝ] (E →L[ℝ] ℝ)) (c : ℝ≥0), ∀ d, ‖d‖ ^ 2 ≤ c * J d d := by
  let e := toEuclidean (E := E)
  refine ⟨e.trans ((InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv.trans
    (e.symm.arrowCongr (.refl ..))), ‖e.symm.toContinuousLinearMap‖₊ ^ 2, fun d ↦ ?_⟩
  simpa [← mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (e.symm.toContinuousLinearMap.le_opNorm (e d)) 2
end

-- Lib.Analysis.Calculus.Matrix
section
open scoped Matrix.Norms.Operator Kronecker
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {z : E}
namespace LinearMap
variable {F G W : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W] {f : E → F} {g : E → G}
theorem analyticAt_comp (L : F →ₗ[𝕜] W) (hf : AnalyticAt 𝕜 f z) :
    AnalyticAt 𝕜 (fun y => L (f y)) z :=
  (L.toContinuousLinearMap.analyticAt _).comp hf
theorem fderiv_comp_apply (L : F →ₗ[𝕜] W) (hf : AnalyticAt 𝕜 f z) (w : E) :
    fderiv 𝕜 (fun y => L (f y)) z w = L (fderiv 𝕜 f z w) :=
  (have eqStep1 := (L.toContinuousLinearMap.hasFDerivAt.comp z hf.differentiableAt.hasFDerivAt).fderiv; congr(($eqStep1) w))
theorem analyticAt_comp₂ (B : F →ₗ[𝕜] G →ₗ[𝕜] W) (hf : AnalyticAt 𝕜 f z) (hg : AnalyticAt 𝕜 g z) :
    AnalyticAt 𝕜 (fun y => B (f y) (g y)) z :=
  (B.toContinuousBilinearMap.analyticAt_bilinear _).comp₂ hf hg
theorem fderiv_comp₂_apply (B : F →ₗ[𝕜] G →ₗ[𝕜] W) (hf : AnalyticAt 𝕜 f z)
    (hg : AnalyticAt 𝕜 g z) (w : E) :
    fderiv 𝕜 (fun y => B (f y) (g y)) z w = B (fderiv 𝕜 f z w) (g z) + B (f z) (fderiv 𝕜 g z w) :=
  (have eqStep1 := B.toContinuousBilinearMap.fderiv_of_bilinear hf.differentiableAt
    hg.differentiableAt; congr(($eqStep1) w)).trans (add_comm _ _)
end LinearMap
section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F}
theorem AnalyticAt.fderiv_apply [CompleteSpace F] (hf : AnalyticAt 𝕜 f z) (w : E) :
    AnalyticAt 𝕜 (fun y => fderiv 𝕜 f y w) z :=
  ((ContinuousLinearMap.apply 𝕜 F w).analyticAt _).comp hf.fderiv
end
open Matrix
variable {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  {M : E → Matrix ι κ 𝕜} {N : E → Matrix κ μ 𝕜}
theorem analyticAt_matrix_iff_pi : AnalyticAt 𝕜 M z ↔ AnalyticAt 𝕜 (fun y i j => M y i j) z :=
  ⟨fun h => (ofLinearEquiv 𝕜).symm.analyticAt_comp h,
    fun h => (ofLinearEquiv 𝕜).analyticAt_comp h⟩
theorem analyticAt_matrix_iff : AnalyticAt 𝕜 M z ↔ ∀ i j, AnalyticAt 𝕜 (fun y => M y i j) z :=
  analyticAt_matrix_iff_pi.trans <|
    analyticAt_pi_iff.trans (forall_congr' fun _ => analyticAt_pi_iff)
theorem fderiv_matrix_add {N : E → Matrix ι κ 𝕜} (hM : AnalyticAt 𝕜 M z) (hN : AnalyticAt 𝕜 N z)
    (w : E) : fderiv 𝕜 (fun y => M y + N y) z w = fderiv 𝕜 M z w + fderiv 𝕜 N z w :=
  (have eqStep1 := fderiv_fun_add hM.differentiableAt hN.differentiableAt; congr(($eqStep1) w))
theorem AnalyticAt.matrix_mul (hM : AnalyticAt 𝕜 M z) (hN : AnalyticAt 𝕜 N z) :
    AnalyticAt 𝕜 (fun y => M y * N y) z :=
  (mulLinearMap 𝕜).analyticAt_comp₂ hM hN
theorem fderiv_matrix_mul (hM : AnalyticAt 𝕜 M z) (hN : AnalyticAt 𝕜 N z) (w : E) :
    fderiv 𝕜 (fun y => M y * N y) z w = fderiv 𝕜 M z w * N z + M z * fderiv 𝕜 N z w :=
  (mulLinearMap 𝕜).fderiv_comp₂_apply hM hN w
protected theorem AnalyticAt.mulVec {v : E → κ → 𝕜} (hM : AnalyticAt 𝕜 M z)
    (hv : AnalyticAt 𝕜 v z) :
    AnalyticAt 𝕜 (fun y => M y *ᵥ v y) z :=
  (mulVecBilin 𝕜 𝕜).analyticAt_comp₂ hM hv
theorem AnalyticAt.matrix_kronecker {N : E → Matrix μ ν 𝕜} (hM : AnalyticAt 𝕜 M z)
    (hN : AnalyticAt 𝕜 N z) : AnalyticAt 𝕜 (fun y => M y ⊗ₖ N y) z :=
  (kroneckerBilinear (R := 𝕜)).analyticAt_comp₂ hM hN
theorem fderiv_kronecker {N : E → Matrix μ ν 𝕜} (hM : AnalyticAt 𝕜 M z) (hN : AnalyticAt 𝕜 N z)
    (w : E) :
    fderiv 𝕜 (fun y => M y ⊗ₖ N y) z w = fderiv 𝕜 M z w ⊗ₖ N z + M z ⊗ₖ fderiv 𝕜 N z w :=
  (kroneckerBilinear (R := 𝕜)).fderiv_comp₂_apply hM hN w
theorem AnalyticAt.matrix_transpose (hM : AnalyticAt 𝕜 M z) : AnalyticAt 𝕜 (fun y => (M y)ᵀ) z :=
  (transposeLinearEquiv ι κ 𝕜 𝕜).analyticAt_comp hM
theorem fderiv_transpose (hM : AnalyticAt 𝕜 M z) (w : E) :
    fderiv 𝕜 (fun y => (M y)ᵀ) z w = (fderiv 𝕜 M z w)ᵀ :=
  (transposeLinearEquiv ι κ 𝕜 𝕜).fderiv_comp_apply hM w
variable {M : E → Matrix ι ι 𝕜} [DecidableEq ι]
theorem Matrix.analyticAt_det (hM : ∀ i j, AnalyticAt 𝕜 (fun y => M y i j) z) :
    AnalyticAt 𝕜 (fun y => (M y).det) z := by
  simp only [det_apply']
  fun_prop
theorem DifferentiableAt.det_fderiv_eq {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    [Algebra k 𝕜] {f : (ι → 𝕜) → ι → 𝕜} {z} (hf : DifferentiableAt 𝕜 f z) (φ : B →ₐ[k] 𝕜)
    {J : Matrix ι ι B} (entry : ∀ i j, fderiv 𝕜 (f · i) z (Pi.single j 1) = φ (J i j)) :
    (fderiv 𝕜 f z).det = φ J.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', φ.map_det]
  exact congrArg det (ext (by simp [← entry, fderiv_apply hf]))
section
variable {X K : Type*} [TopologicalSpace X] [NormedField K] {A : X → Matrix ι ι K}
theorem ContinuousAt.matrix_inv {x} (hA : ContinuousAt A x) (ne : (A x).det ≠ 0) :
    (∀ᶠ y in nhds x, (A y).det ≠ 0) ∧ ContinuousAt (A ·)⁻¹ x :=
  ⟨(continuous_id.matrix_det.continuousAt.comp hA).eventually_ne ne,
    (continuousAt_matrix_inv _ (by simpa using continuousAt_inv₀ ne)).comp hA⟩
theorem Continuous.matrix_inv (hA : Continuous A) (det_ne : ∀ x, (A x).det ≠ 0) :
    Continuous fun x => (A x)⁻¹ :=
  continuous_iff_continuousAt.2 fun x => (hA.continuousAt.matrix_inv (det_ne x)).2
end
theorem AnalyticAt.matrix_inv (hM : AnalyticAt 𝕜 M z) (unit : IsUnit (M z)) :
    AnalyticAt 𝕜 (fun y => (M y)⁻¹) z := by
  simp only [nonsing_inv_eq_ringInverse]
  exact AnalyticAt.comp (f := M) (analyticAt_inverse unit.unit) hM
theorem fderiv_matrix_inv (hM : AnalyticAt 𝕜 M z) (unit : IsUnit (M z)) (w : E) :
    fderiv 𝕜 (fun y => (M y)⁻¹) z w = -((M z)⁻¹ * fderiv 𝕜 M z w * (M z)⁻¹) := by
  have deriv := (hasFDerivAt_ringInverse unit.unit).comp z hM.differentiableAt.hasFDerivAt
  simp only [nonsing_inv_eq_ringInverse, Ring.inverse_of_isUnit unit]
  exact congr($deriv.fderiv w)
end

-- Lib.Analysis.Integral.Semicontinuous
section
open Filter Topology Set
theorem ENNReal.log_enorm_of_ne_zero {F : Type*} [NormedAddCommGroup F] {a : F}
    (ha : a ≠ 0) : ENNReal.log ‖a‖ₑ = Real.log ‖a‖ := by
  rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr ha)]
theorem ENNReal.log_enorm_le_coe_iff {F : Type*} [NormedAddCommGroup F] {a : F} {t : ℝ} :
    ENNReal.log ‖a‖ₑ ≤ t ↔ ‖a‖ ≤ t.exp := by
  rw [← EReal.exp_le_exp_iff, ENNReal.exp_log, EReal.exp_coe, ← ofReal_norm,
    ENNReal.ofReal_le_ofReal_iff t.exp_nonneg]
theorem EReal.le_coe_of_forall_pos_le_add_mul {x : EReal} {a : ℝ} (C : ℝ)
    (h : ∀ ε > 0, x ≤ (a + ε * C : ℝ)) : x ≤ a := by
  simpa using le_apply_zero h (continuous_coe_real_ereal.comp (by fun_prop))
variable {X : Type*} [TopologicalSpace X] {u : X → EReal} {φ q : X → ℝ} {K : Set X} {x : X}
theorem UpperSemicontinuousAt.add_coe (hu : UpperSemicontinuousAt u x) (hφ : ContinuousAt φ x) :
    UpperSemicontinuousAt (fun y ↦ u y + φ y) x :=
  hu.add' (continuous_coe_real_ereal.continuousAt.comp hφ).upperSemicontinuousAt
    (EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)))
theorem UpperSemicontinuousAt.eventually_lt_coe (hu : UpperSemicontinuousAt u x)
    (hφ : ContinuousAt φ x)
    (lt : u x < φ x) : ∀ᶠ y in 𝓝 x, u y < φ y := by
  obtain ⟨b, lt_b, b_lt⟩ := exists_between lt
  filter_upwards
    [hu b lt_b, (EReal.tendsto_coe.2 hφ).eventually_const_lt b_lt] with y using lt_trans
theorem IsCompact.eventually_forall_mem {α : Type*} (hK : IsCompact K) {l : Filter α}
    {P : α → X → Prop}
    (locally : ∀ y ∈ K, ∀ᶠ p in l ×ˢ 𝓝 y, P p.1 p.2) : ∀ᶠ a in l, ∀ y ∈ K, P a y :=
  (hK.mem_prod_nhdsSet_of_forall locally |> Eventually.curry).mono fun _ ↦
    Eventually.self_of_nhdsSet
variable (hK : IsCompact K) (hu : ∀ x ∈ K, UpperSemicontinuousAt u x ∧ u x ≠ ⊤)
  (hφ : ∀ x ∈ K, ContinuousAt φ x)
include hK hu hφ
theorem IsCompact.exists_forall_le_add (hx : x ∈ K) (ne : u x ≠ ⊥) :
    ∃ y ∈ K, ∃ b, u y = (b + φ y : ℝ) ∧ ∀ z ∈ K, u z ≤ (b + φ z : ℝ) := by
  have usc : UpperSemicontinuousOn (fun y ↦ u y - φ y) K :=
    fun y hy ↦ ((hu y hy).1.add_coe (hφ y hy).neg).upperSemicontinuousWithinAt K
  obtain ⟨y, hy, max⟩ := usc.exists_isMaxOn ⟨x, hx⟩ hK
  have ne_bot : u y ≠ ⊥ := fun bot ↦ ne (by simpa [bot, sub_eq_add_neg] using max hx)
  lift u y to ℝ using ⟨(hu y hy).2, ne_bot⟩ with a eq
  have above (z) (hz : z ∈ K) : u z ≤ (a - φ y + φ z : ℝ) := by
    simpa [EReal.sub_le_iff_le_add, eq] using max hz
  exact ⟨y, hy, a - φ y, by simp [eq], above⟩
theorem IsCompact.eventually_lt_add_mul_of_lt_on_zeroSet (hq : ∀ x ∈ K, ContinuousAt q x)
    (hq₀ : ∀ x, 0 ≤ q x) (hlt : ∀ x ∈ K, q x = 0 → u x < φ x) :
    ∀ᶠ A : ℝ in atTop, ∀ x ∈ K, u x < (φ x + A * q x : ℝ) := by
  refine hK.eventually_forall_mem fun x hx ↦ ?_
  obtain ⟨A₀, lt⟩ : ∃ A₀ : ℝ, u x < (φ x + A₀ * q x : ℝ) := by
    obtain zero | ne_zero := eq_or_ne (q x) 0
    · exact ⟨0, by simpa using hlt x hx zero⟩
    obtain ⟨c, hc, -⟩ := EReal.exists_between_coe_real (hu x hx).2.lt_top
    exact ⟨(c - φ x) / q x, by simpa [ne_zero, -EReal.coe_add] using hc⟩
  have near : ∀ᶠ y in 𝓝 x, u y < (φ y + A₀ * q y : ℝ) :=
    (hu x hx).1.eventually_lt_coe ((hφ x hx).add ((hq x hx).const_mul A₀)) lt
  filter_upwards [(eventually_ge_atTop A₀).prod_mk near] with (A, y) ⟨le, lt⟩
  grw [lt, le]
  exact hq₀ y
end

-- Lib.Analysis.Integral.StepApproximation
section
open MeasureTheory Set NNReal Filter Topology Metric
namespace MeasureTheory.Profile
theorem le_mul_of_superlevel {p : Profile → ℝ} (add : ∀ γ δ, p (γ + δ) ≤ p γ + p δ)
    (smul : ∀ (c : ℝ≥0) γ, p (c • γ) = c * p γ) {K : ℝ} (bounded : ∀ δ ≤ 1, p δ ≤ K)
    {γ : Profile} {C : ℕ} (le : ∀ μ, γ μ ≤ C) {x : ℝ}
    (level : ∀ t : ℝ≥0, p (indicator 1 {μ | t < γ μ} (measurableSet_lt measurable_const γ.measurable)) ≤ x) : p γ ≤ C * x := by
  have zero : p 0 = 0 := by simpa using smul 0 0
  refine le_of_frequently_mul_le_add (c := K) tendsto_natCast_atTop_atTop
    ((eventually_gt_atTop 0).frequently.mono fun N pos => ?_)
  let s := ∑ i ∈ .range (C * N), indicator 1 {μ | ((i + 1) / N : ℝ≥0) < γ μ} (measurableSet_lt measurable_const γ.measurable)
  have value (μ) : s μ = ⌈N * γ μ⌉₊ - 1 := by
    set y := ⌈N * γ μ⌉₊
    have few : y ≤ C * N := Nat.ceil_le.2 (by grw [le, Nat.cast_mul, mul_comm])
    have count : {i ∈ Finset.range (C * N) | i + 1 < y} = .range (y - 1) := by grind
    simpa [s, y, indicator_apply, div_lt_iff₀', pos, Nat.lt_ceil] using
      congr((Finset.card $count : ℝ≥0))
  let r := (N : ℝ≥0) • γ - s
  have split : (N : ℝ≥0) • γ = s + r := ext fun μ => .symm <| add_tsub_cancel_of_le <| by
    simpa [value] using (Nat.ceil_lt_add_one zero_le).le
  have rest : r ≤ 1 := fun μ => by
    simpa [r, value] using (Nat.le_ceil _).trans le_add_tsub
  calc N * p γ ≤ p s + p r := by grw [← add, ← split, smul, NNReal.coe_natCast]
    _ ≤ N * (C * x) + K := by
        grw [bounded r rest, Finset.le_sum_of_subadditive p zero.le add, level]
        simp [mul_comm C, mul_assoc]
theorem induction_on_Ioc {κ : Type} [Fintype κ] [DecidableEq κ] {P : (κ → Profile) → Prop}
    (zero : P 0) (interval : ∀ k s t, P (Pi.single k (indicator 1 (Ioc s t))))
    (add : ∀ γ δ, P γ → P δ → P (γ + δ)) (smul : ∀ (c : ℝ≥0) γ, P γ → P (c • γ))
    (limit : ∀ {γ} {δ : ℕ → κ → Profile} {C : ℝ≥0}, (∀ n, P (δ n)) →
      (∀ n, δ n ≤ C • 1) → γ ≤ C • 1 →
      (∀ᵐ μ, ∀ k, Tendsto (δ · k μ) atTop (𝓝 (γ k μ))) → P γ)
    (γ : κ → Profile) : P γ := by
  obtain ⟨C, le⟩ := exists_uniform_bound_of_finite γ
  obtain ⟨r, -, pos, fine⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let mean (k n) (z : ℤ) := min C (⨍ x in closedBall (z * r n) (r n), (γ k x : ℝ)).toNNReal
  let index (n) (μ : ℝ) := ⌈μ / r n⌉
  let cells (n : ℕ) := Finset.Icc (index n (-n)) (index n n)
  let δ (n) : κ → Profile :=
    ∑ k, ∑ z ∈ cells n, mean k n z • Pi.single k (indicator 1 (Ioc ((z - 1) * r n) (z * r n)))
  have cell {n μ} (z : ℤ) : μ ∈ Ioc ((z - 1) * r n) (z * r n) ↔ index n μ = z := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ (pos n), div_le_iff₀ (pos n), mem_Ioc]
  have value (n k μ) : δ n k μ = if index n μ ∈ cells n then mean k n (index n μ) else 0 := by
    simp [δ, Pi.single_apply, indicator_apply, cell, -mem_Ioc]
  have steps (n) : P (δ n) := Finset.sum_induction _ P add zero fun k _ =>
    Finset.sum_induction _ P add zero fun z _ => smul _ _ (interval ..)
  refine limit (C := C) steps (fun n k μ => by simp [value, apply_ite (· ≤ C), mean])
    (fun k μ => by simp [le]) (ae_all_iff.2 fun k => ?_)
  have integrable : LocallyIntegrable (γ k · : ℝ → ℝ) :=
    (memLp_top_of_bound (by have h := (γ k).measurable; fun_prop) C (.of_forall (by simp [le]))).locallyIntegrable le_top
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume integrable 1] with μ lebesgue
  have near (n) : μ ∈ closedBall (index n μ * r n) (1 * r n) := by
    grind [Real.closedBall_eq_Icc, (cell (index n μ)).2 rfl]
  have means : Tendsto (fun n => mean k n (index n μ)) atTop (𝓝 (γ k μ)) := by
    simpa [le] using tendsto_const_nhds (x := C).min
      (tendsto_real_toNNReal (lebesgue _ r fine (.of_forall near)))
  refine means.congr' ((eventually_ge_atTop ⌈|μ|⌉₊).mono fun n large => ?_)
  obtain ⟨lower, upper⟩ : -(n : ℝ) ≤ μ ∧ μ ≤ n := abs_le.1 (Nat.ceil_le.1 large)
  have mono : Monotone (index n) := Int.ceil_mono.comp (monotone_id.div_const (pos n).le)
  have mem : index n μ ∈ cells n := Finset.mem_Icc.2 ⟨mono lower, mono upper⟩
  simp [value, mem]
end MeasureTheory.Profile
end

-- Lib.Optimal.ClosedSets.Zariski
section
open Set
theorem Set.exists_equations_iff_forall_separating {A ι : Type*} {X V : Set A} {p : ι → Prop}
    {holds : ι → A → Prop} :
    (∃ 𝓕 : Set ι, (∀ F ∈ 𝓕, p F) ∧ V = {x ∈ X | ∀ F ∈ 𝓕, holds F x}) ↔
      V ⊆ X ∧ ∀ x ∈ X, x ∉ V → ∃ F, p F ∧ (∀ y ∈ V, holds F y) ∧ ¬holds F x := by
  constructor
  · rintro ⟨𝓕, mem, rfl⟩
    refine ⟨sep_subset _ _, fun x hx notMem => ?_⟩
    obtain ⟨F, hF, fails⟩ : ∃ F ∈ 𝓕, ¬holds F x := by simpa [hx] using notMem
    exact ⟨F, mem F hF, fun _ hy => hy.2 F hF, fails⟩
  ·
    rintro ⟨subset, separate⟩
    exact ⟨{F | p F ∧ ∀ y ∈ V, holds F y}, fun _ => And.left, by grind⟩
namespace Zariski
variable {A : Type} (C : Set A → Prop)
structure IsHypersurface (H : Set A) : Prop where
  isClosed : C H
  dim_le : ∀ {W Y}, IsSubvariety C W → IsComponent C Y (W ∩ H) → dim C W ≤ dim C Y + 1
structure IsUnionOf (p : Set A → Prop) (Z : Set A) : Prop where
  isClosed : C Z
  of_isComponent : ∀ Y, IsComponent C Y Z → p Y
structure IsNoetherian (X : Set A) : Prop where
  subset : ∀ W, C W → W ⊆ X
  univ : C X
  empty : C ∅
  union : ∀ Y Z, C Y → C Z → C (Y ∪ Z)
  inter : ∀ Y Z, C Y → C Z → C (Y ∩ Z)
  isWF : {W | C W}.IsWF
  bddAbove : ∀ W, BddAbove (chainLengths C W)
variable {C} {X V W Y Z : Set A} {d : Set A → ℕ}
theorem IsSubvariety.isClosed (hW : IsSubvariety C W) : C W := hW.1
theorem IsSubvariety.nonempty (hW : IsSubvariety C W) : W.Nonempty := hW.2.1
theorem IsSubvariety.subset_or_subset (hW : IsSubvariety C W) :
    ∀ Y Z, C Y → C Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z := hW.2.2
theorem IsComponent.isSubvariety (hW : IsComponent C W Z) : IsSubvariety C W := hW.prop.1
theorem IsComponent.subset (hW : IsComponent C W Z) : W ⊆ Z := hW.prop.2
theorem IsUnionOf.mono {p q : Set A → Prop} (hZ : IsUnionOf C p Z) (imp : ∀ Y, p Y → q Y) :
    IsUnionOf C q Z :=
  ⟨hZ.isClosed, fun Y hY => imp Y (hZ.of_isComponent Y hY)⟩
theorem IsComponent.union (hW : IsComponent C W Z) (hZ : C Z) (hY : C Y) (off : ¬W ⊆ Y) :
    IsComponent C W (Z ∪ Y) := by
  refine ⟨⟨hW.isSubvariety, hW.subset.trans subset_union_left⟩, fun V ⟨hV, cover⟩ hWV => ?_⟩
  have hVZ : V ⊆ Z := (hV.subset_or_subset Z Y hZ hY cover).resolve_right (mt hWV.trans off)
  exact hW.2 ⟨hV, hVZ⟩ hWV
theorem IsSubvariety.isComponent_self (hW : IsSubvariety C W) : IsComponent C W W :=
  ⟨⟨hW, subset_rfl⟩, fun _ hY _ => hY.2⟩
theorem mem_upperBounds_chainLengths {N : ℕ} (rank : StrictMonoOn d {W | IsSubvariety C W})
    (le : ∀ W ⊆ Z, IsSubvariety C W → d W ≤ N) : N ∈ upperBounds (chainLengths C Z) := by
  rintro m ⟨c, mono, hc⟩
  have increasing : StrictMono (d ∘ c) := fun i j lt => rank (hc i).1 (hc j).1 (mono lt)
  have grows : d (c 0) + m ≤ d (c (.last m)) := (LTSeries.mk m _ increasing).head_add_length_le_nat
  linarith [le _ (hc (.last m)).2 (hc _).1]
theorem dim_add_le_of_strictMonoOn {r : ℕ} (le : ∀ W, IsSubvariety C W → r ≤ d W)
    (rank : StrictMonoOn d {W | IsSubvariety C W}) (hW : IsSubvariety C W) : dim C W + r ≤ d W := by
  have bound : d W - r ∈ upperBounds (chainLengths C W) :=
    mem_upperBounds_chainLengths (d := (d · - r)) (by grind [StrictMonoOn])
      fun V hVW hV => Nat.sub_le_sub_right (rank.monotoneOn hV hW hVW) r
  exact Nat.add_le_of_le_sub (le W hW) (csSup_le' bound)
namespace IsNoetherian
variable (h : IsNoetherian C X)
include h
theorem sUnion {𝒞 : Set (Set A)} (finite : 𝒞.Finite) (closed : ∀ Y ∈ 𝒞, C Y) : C (⋃₀ 𝒞) :=
  SupClosed.sSup_mem (s := {Y | C Y}) (fun Y hY Z hZ => h.union Y Z hY hZ) finite h.empty closed
theorem exists_subset_of_subset_sUnion (hW : IsSubvariety C W) {𝒞 : Set (Set A)}
    (finite : 𝒞.Finite) (closed : ∀ Y ∈ 𝒞, C Y) (cover : W ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, W ⊆ Y := by
  have supClosed : SupClosed {Y | C Y ∧ ¬W ⊆ Y} := fun Y hY Z hZ =>
    ⟨h.union Y Z hY.1 hZ.1, fun cover => (hW.subset_or_subset Y Z hY.1 hZ.1 cover).elim hY.2 hZ.2⟩
  by_contra! not_subset
  exact (supClosed.sSup_mem finite ⟨h.empty, hW.nonempty.not_subset_empty⟩
    fun Y hY => ⟨closed Y hY, not_subset Y hY⟩).2 cover
theorem exists_minimal {p : Set A → Prop} (hW : C W ∧ p W) : ∃ V, Minimal (fun V => C V ∧ p V) V :=
  (h.isWF.mono (s := {V | C V ∧ p V}) fun _ => And.left).exists_minimal ⟨W, hW⟩
theorem isClosed_of_forall_exists (subset : W ⊆ X)
    (separates : ∀ q ∈ X, q ∉ W → ∃ H, C H ∧ W ⊆ H ∧ q ∉ H) : C W := by
  obtain ⟨Z, ⟨hZ, le⟩, minimal⟩ := h.exists_minimal (p := (W ⊆ ·)) ⟨h.univ, subset⟩
  suffices Z ⊆ W by rwa [le.antisymm this]
  refine fun q hq => by_contra fun notMem => ?_
  obtain ⟨H, hH, hWH, off⟩ := separates q (h.subset Z hZ hq) notMem
  exact off (minimal ⟨h.inter Z H hZ hH, subset_inter le hWH⟩ inter_subset_left hq).2
theorem exists_isSubvariety_of_prime (p : Set A → Prop) (empty : ¬p ∅)
    (prime : ∀ Y Z, C Y → C Z → p (Y ∪ Z) → p Y ∨ p Z) (hV : C V) (holds : p V) :
    ∃ W ⊆ V, IsSubvariety C W ∧ p W ∧ ∀ Y, C Y → p (W ∩ Y) → W ⊆ Y := by
  obtain ⟨W, ⟨hW, subset, holds⟩, minimal⟩ :=
    h.exists_minimal (p := fun W => W ⊆ V ∧ p W) ⟨hV, subset_rfl, holds⟩
  have least (Y) (hY : C Y) (part : p (W ∩ Y)) : W ⊆ Y :=
    (minimal ⟨h.inter W Y hW hY, inter_subset_left.trans subset, part⟩ inter_subset_left).trans
      inter_subset_right
  have nonempty : W.Nonempty := nonempty_iff_ne_empty.2 fun eq => empty (by rwa [← eq])
  refine ⟨W, subset, ⟨hW, nonempty, fun Y Z hY hZ cover => ?_⟩, holds, least⟩
  have parts : p (W ∩ Y ∪ W ∩ Z) := by rwa [← inter_union_distrib_left, inter_eq_left.2 cover]
  exact (prime _ _ (h.inter W Y hW hY) (h.inter W Z hW hZ) parts).imp (least Y hY) (least Z hZ)
theorem isGreatest_chainLengths (hW : IsSubvariety C W) (hWZ : W ⊆ Z) :
    IsGreatest (chainLengths C Z) (dim C Z) :=
  have point : 0 ∈ chainLengths C Z := ⟨![W], strictMono_vecEmpty, by simp [hW, hWZ]⟩
  ⟨Nat.sSup_mem ⟨0, point⟩ (h.bddAbove Z), fun _ => le_csSup (h.bddAbove Z)⟩
theorem dim_mono (hVW : V ⊆ W) : dim C V ≤ dim C W :=
  csSup_le_csSup' (h.bddAbove W)
    fun _ ⟨c, mono, hc⟩ => ⟨c, mono, fun i => ⟨(hc i).1, (hc i).2.trans hVW⟩⟩
theorem dim_lt_dim (hV : IsSubvariety C V) (hW : IsSubvariety C W) (hVW : V ⊂ W) :
    dim C V < dim C W := by
  obtain ⟨c, mono, hc⟩ := (h.isGreatest_chainLengths hV subset_rfl).1
  refine le_csSup (h.bddAbove W)
    ⟨_, Fin.strictMono_insertNth_last mono W ((hc _).2.trans_ssubset hVW), fun i => ?_⟩
  cases i using Fin.lastCases with
  | last => simpa
  | cast i => simpa using ⟨(hc i).1, (hc i).2.trans hVW.subset⟩
theorem eq_of_dim_le (hV : IsSubvariety C V) (hW : IsSubvariety C W) (hVW : V ⊆ W)
    (le : dim C W ≤ dim C V) : V = W :=
  eq_of_le_of_not_lt hVW fun lt => (h.dim_lt_dim hV hW lt).not_ge le
theorem exists_maximalFor_dim {p : Set A → Prop} (hW : p W) : ∃ Y, MaximalFor p (dim C) Y :=
  have finite : (dim C '' {Y | p Y}).Finite := (finite_le_nat (dim C .univ)).subset <|
    image_subset_iff.2 fun Y _ => h.dim_mono (subset_univ Y)
  finite.exists_maximalFor' _ _ ⟨W, hW⟩
theorem exists_maximal {p : Set A → Prop} (sub : ∀ W, p W → IsSubvariety C W) (hW : p W) :
    ∃ Y, W ⊆ Y ∧ Maximal p Y := by
  obtain ⟨Y, ⟨hY, hWY⟩, largest⟩ :=
    h.exists_maximalFor_dim (p := fun Y => p Y ∧ W ⊆ Y) ⟨hW, subset_rfl⟩
  refine ⟨Y, hWY, hY, fun Z hZ hYZ => ?_⟩
  have dim_le : dim C Z ≤ dim C Y := largest ⟨hZ, hWY.trans hYZ⟩ (h.dim_mono hYZ)
  exact (h.eq_of_dim_le (sub Y hY) (sub Z hZ) hYZ dim_le).ge
theorem exists_isComponent (hW : IsSubvariety C W) (hWZ : W ⊆ Z) :
    ∃ Y, IsComponent C Y Z ∧ W ⊆ Y := by
  obtain ⟨Y, hWY, maximal⟩ :=
    h.exists_maximal (p := fun Y => IsSubvariety C Y ∧ Y ⊆ Z) (fun _ hY => hY.1) ⟨hW, hWZ⟩
  exact ⟨Y, maximal, hWY⟩
theorem dim_le_of_forall {m : ℕ} (le : ∀ Y, IsComponent C Y Z → dim C Y ≤ m) : dim C Z ≤ m := by
  refine csSup_le' (mem_upperBounds_chainLengths (fun _ hV _ => h.dim_lt_dim hV) fun W hWZ hW => ?_)
  obtain ⟨Y, hY, hWY⟩ := h.exists_isComponent hW hWZ
  exact (h.dim_mono hWY).trans (le Y hY)
theorem exists_finite_subset_sUnion (hZ : C Z) :
    ∃ 𝒞 ⊆ {Y | IsComponent C Y Z}, 𝒞.Finite ∧ Z ⊆ ⋃₀ 𝒞 := by
  let Covered (W) := ∃ 𝒞 ⊆ {Y | IsComponent C Y Z}, 𝒞.Finite ∧ W ⊆ ⋃₀ 𝒞
  have union {V W} : Covered V → Covered W → Covered (V ∪ W) :=
    fun ⟨𝒞, _, finite, _⟩ ⟨𝒟, _, finite', _⟩ => ⟨𝒞 ∪ 𝒟, by grind, finite.union finite', by grind⟩
  by_contra fails
  obtain ⟨W, subset, hW, uncovered : ¬Covered W, -⟩ :=
    h.exists_isSubvariety_of_prime (¬Covered ·) (not_not.2 ⟨∅, by simp⟩)
      (fun _ _ _ _ => not_and_or.1 ∘ mt (And.elim union)) hZ fails
  obtain ⟨Y, hY, hWY⟩ := h.exists_isComponent hW subset
  exact uncovered ⟨{Y}, by simpa, by simpa⟩
theorem exists_isComponent_mem (hZ : C Z) {p} (hp : p ∈ Z) : ∃ Y, IsComponent C Y Z ∧ p ∈ Y :=
  have ⟨_, components, _, cover⟩ := h.exists_finite_subset_sUnion hZ
  (cover hp).imp fun _ => .imp_left (components ·)
theorem sUnion_isComponent (hZ : C Z) : ⋃₀ {Y | IsComponent C Y Z} = Z :=
  (sUnion_subset fun _ => IsComponent.subset).antisymm fun _ => h.exists_isComponent_mem hZ
theorem exists_isComponent_dim_le (hZ : C Z) (nonempty : Z.Nonempty) :
    ∃ Y, IsComponent C Y Z ∧ dim C Z ≤ dim C Y := by
  obtain ⟨V, hV, -⟩ := h.exists_isComponent_mem hZ nonempty.some_mem
  obtain ⟨Y, largest⟩ := h.exists_maximalFor_dim (p := (IsComponent C · Z)) hV
  exact ⟨Y, largest.prop, h.dim_le_of_forall fun _ => largest.le⟩
theorem exists_subset_union (hZ : C Z) (hW : IsComponent C W Z) :
    ∃ B, C B ∧ Z ⊆ W ∪ B ∧ ¬W ⊆ B := by
  obtain ⟨𝒞, components, finite, cover⟩ := h.exists_finite_subset_sUnion hZ
  have closed (Y) (hY : Y ∈ 𝒞 \ {W}) : C Y := (components hY.1).isSubvariety.isClosed
  refine ⟨⋃₀ (𝒞 \ {W}), h.sUnion finite.sdiff closed, by grind, fun subset => ?_⟩
  obtain ⟨Y, ⟨hY, ne⟩, hWY⟩ :=
    h.exists_subset_of_subset_sUnion hW.isSubvariety finite.sdiff closed subset
  exact ne (hW.eq_of_le (components hY).1 hWY).symm
end IsNoetherian
open Pointwise
variable {G : Type} [Group G] [MulAction G A] {Γ Λ : Subgroup G} {γ : G}
abbrev orbit (Γ : Subgroup G) (W : Set A) : Set A := (Γ : Set G) • W
theorem orbit_eq_setOf {H : Subgroup G} (Γ : Subgroup H) :
    orbit Γ W = {q | ∃ γ ∈ Γ.map H.subtype, ∃ p ∈ W, q = γ • p} := by
  simp [Set.ext_iff, mem_smul, eq_comm, Subgroup.smul_def]
theorem biUnion_orbit_singleton : ⋃ p ∈ W, orbit Γ {p} = orbit Γ W := by
  rw [← smul_iUnion₂, biUnion_of_singleton]
theorem subset_orbit : W ⊆ orbit Γ W := by
  simpa using smul_set_subset_smul (t := W) Γ.one_mem
theorem orbit_eq_self_iff : orbit Γ W = W ↔ ∀ γ ∈ Γ, MapsTo (γ • ·) W W :=
  subset_orbit.ge_iff_eq'.symm.trans smul_subset_iff
theorem orbit_orbit (le : Λ ≤ Γ) : orbit Γ (orbit Λ W) = orbit Γ W := by
  have mul : (Γ : Set G) * Λ = Γ :=
    ((mul_subset_mul_left le).trans_eq (coe_mul_coe Γ)).antisymm (subset_mul_left _ Λ.one_mem)
  rw [orbit, ← mul_smul, mul]
theorem mapsTo_orbit (hγ : γ ∈ Γ) : MapsTo (γ • ·) (orbit Γ W) (orbit Γ W) :=
  orbit_eq_self_iff.1 (orbit_orbit le_rfl) γ hγ
theorem mem_orbit_of_smul_mem {p} (hγ : γ ∈ Γ) (mem : γ • p ∈ W) : p ∈ orbit Γ W :=
  ⟨γ⁻¹, inv_mem hγ, _, mem, inv_smul_smul ..⟩
theorem orbit_image (hγ : γ ∈ Γ) : orbit Γ (γ • W) = orbit Γ W := by
  rw [orbit, ← singleton_smul, ← mul_smul, Subgroup.subgroup_mul_singleton hγ]
end Zariski
end

-- New.Model.Gaussian.LogVolume.Convexity
section
open Set
namespace MetricLattice
variable {L E : Type*} [Lattice L] [MetricLattice L] [AddCommGroup E] [Module ℝ E] {u : E → L}
  {p q r : E}
theorem sup_inf_sup_le_of_concaveOn_of_convexOn (concave : ConcaveOn ℝ univ fun a => val (u a))
    (convex : ConvexOn ℝ univ fun z : E × E => val (u z.1 ⊔ u z.2)) (mem : r ∈ segment ℝ p q) :
    (u p ⊔ u r) ⊓ (u r ⊔ u q) ≤ u r := by
  obtain ⟨θ, θ', hθ, hθ', sum, eq⟩ := mem
  have left : val (u p ⊔ u r) ≤ θ * val (u p) + θ' * val (u p ⊔ u q) := by
    simpa [eq, ← add_smul, sum] using convex.2 (mem_univ (p, p)) (mem_univ (p, q)) hθ hθ' sum
  have right : val (u r ⊔ u q) ≤ θ * val (u p ⊔ u q) + θ' * val (u q) := by
    simpa [eq, ← add_smul, sum] using convex.2 (mem_univ (p, q)) (mem_univ (q, q)) hθ hθ' sum
  have middle : θ * val (u p) + θ' * val (u q) ≤ val (u r) :=
    eq ▸ concave.2 (mem_univ p) (mem_univ q) hθ hθ' sum
  have join : val (u p ⊔ u q) ≤ val (u p ⊔ u r ⊔ (u r ⊔ u q)) := val_mono (by order)
  refine (eq_of_le_of_val_le (le_inf le_sup_right le_sup_left) ?_).ge
  linear_combination val_sup_add_val_inf (u p ⊔ u r) (u r ⊔ u q) + left + right + middle + join +
    val (u p ⊔ u q) * sum
variable {h : E →ₗ[ℝ] ℝ} (val_eq : ∀ a, val (u a) = h a)
include val_eq
theorem sup_inf_sup_le_of_convexOn
    (convex : ConvexOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊔ u (a 1) ⊔ (u (a 2) ⊔ u (a 3))))
    (b : E) (mem : r ∈ segment ℝ p q) : (u b ⊔ u p) ⊓ (u b ⊔ u q) ≤ u b ⊔ u r := by
  let w (a : E) := u (b - r + a) ⊔ u a
  let start := ![b - r, 0, b - r, 0]
  have affine (a) : val (w a) = val (u (b - r) ⊔ u 0) + h a := by
    simpa [w, start] using
      convex.apply_add_eq_of_le_on_line (v := fun _ => a) (by simp [val_eq]) start
  have pairs : ConvexOn ℝ univ fun z : E × E => val (w z.1 ⊔ w z.2) := by
    simpa [start, Function.comp_def] using!
      (convex.translate_right start).comp_linearMap (.pi ![.fst .., .fst .., .snd .., .snd ..])
  have between : (w p ⊔ w r) ⊓ (w r ⊔ w q) ≤ w r := sup_inf_sup_le_of_concaveOn_of_convexOn
    (by simpa only [affine] using! (concaveOn_const _ convex_univ).add (h.concaveOn convex_univ))
    pairs mem
  simp only [w, sub_add_cancel] at between
  order
theorem inf_le_inf_sup_inf_of_concaveOn
    (concave : ConcaveOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊓ u (a 1) ⊓ (u (a 2) ⊓ u (a 3))))
    (b : E) (mem : r ∈ segment ℝ p q) : u b ⊓ u r ≤ u b ⊓ u p ⊔ u b ⊓ u q :=
  sup_inf_sup_le_of_convexOn (L := Lᵒᵈ) (h := -h) (congrArg Neg.neg <| val_eq ·) concave.neg b mem
end MetricLattice
end

-- Definitions.AbelianVariety.FaltingsHeight
section
open CategoryTheory AlgebraicGeometry NumberField Module
open scoped nonZeroDivisors
noncomputable section
variable {g : ℕ}
structure TopFormModel (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) where
  ring : Subalgebra L K
  ring_fg : ring.FG
  isFractionRing : IsFractionRing ring K
  coord : Fin g → ring
  isTranscendenceBasis : IsTranscendenceBasis L fun j => (coord j : K)
  coeff : ring
  coeff_ne_zero : coeff ≠ 0
namespace TopFormModel
variable {L K : Type} [Field L] [Field K] [Algebra L K] (m : TopFormModel L K g)
def archSqNorm (s : L →+* ℂ) : ENNReal :=
  ∫⁻ z : Fin g → ℂ,
    ∑' φ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j},
    (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2
def Regular : Prop := ∀ s : L →+* ℂ, 0 < m.archSqNorm s ∧ m.archSqNorm s < ⊤
def formIn (L' K' : Type) [Field L'] [Field K'] [Algebra L' K'] [Algebra K K'] : ⋀[K']^g Ω[K'⁄L'] :=
  algebraMap K K' (m.coeff : K) •
    FunctionField.topWedge L' fun j ↦ algebraMap K K' (m.coord j : K)
def arakelovDegree [NumberField L] {L' : Type} [Field L'] [NumberField L']
    (I : FractionalIdeal (𝓞 L')⁰ L') : ℝ :=
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.archSqNorm s).toReal / 2) / finrank ℚ L)
end TopFormModel
namespace FunctionField
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K]
def IsSmoothPlace (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O
def smoothMultipliers (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O : Subalgebra (𝓞 L) K, IsSmoothPlace L O → RegularOn L O (algebraMap L K c • ω)}
end FunctionField
namespace AbelianVariety
open FunctionField
section Height
variable {K L : Type} [Field K] [Field L]
abbrev IsFunctionFieldOver (E : Type) [Field E] (A : AbelianVariety K) [Algebra L E]
    [Algebra A.functionField E] (a : K →+* L) : Prop :=
  Field.IsDisjointCompositum a (algebraMap A.functionField E)
variable [NumberField K] [NumberField L] (A : AbelianVariety K)
def faltingsHeightOver (a : K →+* L) : ℝ :=
  sInf {h | ∃ (ω : TopFormModel K A.functionField A.dim) (E : Type) (_ : Field E) (_ : Algebra L E)
    (_ : Algebra A.functionField E) (I : FractionalIdeal (𝓞 L)⁰ L), ω.Regular ∧
      IsFunctionFieldOver E A a ∧ I ≠ 0 ∧ (I : Set L) = smoothMultipliers L (ω.formIn L E) ∧
      h = ω.arakelovDegree I}
def faltingsHeight : ℝ := A.faltingsHeightOver (.id K)
def stableFaltingsHeight : ℝ :=
  sInf {h | ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : K →+* L),
    h = A.faltingsHeightOver a}
end Height
variable {L : Type} [Field L]
structure SmoothModel (A : AbelianVariety L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  quasiCompact : QuasiCompact hom
  generic : A.toOver.left ⟶ left
  isPullback : IsPullback generic A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))
namespace SmoothModel
variable {A : AbelianVariety L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : SmoothModel A R)
def IsNeron : Prop :=
  ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
    Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
      ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' →
        ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.generic
def localRing (z : 𝒩.left) : Set A.functionField :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.generic ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.generic ⁻¹ᵁ U) (𝒩.generic.app U s)}
def multipliers {g : ℕ} (ω : ⋀[A.functionField]^g Ω[A.functionField⁄L]) : Set L :=
  {c | ∀ z, RegularOn L (𝒩.localRing z) (algebraMap L A.functionField c • ω)}
end SmoothModel
end AbelianVariety
end
end

-- New.ModP.DigitProfile.Basic
section
open Set NNReal MeasureTheory
noncomputable section
section
namespace ModP
end ModP
open ModP
def ModP.DigitProfile : Type :=
  ({ carrier := {a | Antitone a}
     zero_mem' := antitone_const, add_mem' ha hb _ _ h μ := add_le_add (ha h μ) (hb h μ)
     smul_mem' γ _ ha _ _ h μ := mul_le_mul_right (ha h μ) (γ μ) } :
    Submodule Profile (ℕ → Profile))
deriving AddCommMonoid, Module Profile, Module ℝ≥0, IsScalarTower ℝ≥0 Profile
section
namespace ModP.DigitProfile
end ModP.DigitProfile
open ModP.DigitProfile
instance : FunLike DigitProfile ℕ Profile := ⟨Subtype.val, Subtype.val_injective⟩
theorem ModP.DigitProfile.ext {a b : DigitProfile} (h : ∀ i, a i = b i) : a = b := DFunLike.ext _ _ h
theorem ModP.DigitProfile.ext_iff {a b : DigitProfile} : a = b ↔ ∀ i, a i = b i :=
  ⟨by rintro rfl i; rfl, fun h => DigitProfile.ext h⟩
@[simp] theorem ModP.DigitProfile.coe_mk (f : ℕ → Profile) (hf) : DFunLike.coe (F := DigitProfile) ⟨f, hf⟩ = f := rfl
theorem ModP.DigitProfile.antitone (a : DigitProfile) : Antitone a := a.2
def ModP.DigitProfile.onAllDigits (γ : Profile) : DigitProfile := ⟨fun _ => γ, antitone_const⟩
instance : One DigitProfile := ⟨onAllDigits 1⟩
instance : Min DigitProfile :=
  ⟨fun a b => ⟨fun i => a i ⊓ b i, fun _ _ h μ => min_le_min (a.antitone h μ) (b.antitone h μ)⟩⟩
instance : PartialOrder DigitProfile :=
  .lift (fun a => (a : ℕ → Profile)) DFunLike.coe_injective
variable (a b : DigitProfile) (γ : Profile) (i : ℕ)
@[simp] theorem ModP.DigitProfile.coe_onAllDigits : ⇑(onAllDigits γ) = fun _ => γ := rfl
instance : IsZeroApply DigitProfile where
instance : IsOneApply DigitProfile where
instance : IsAddApply DigitProfile where
instance : IsSMulApply ℝ≥0 DigitProfile where
@[simp] theorem ModP.DigitProfile.inf_apply : (a ⊓ b) i = a i ⊓ b i := rfl
theorem ModP.DigitProfile.le_def {a b : DigitProfile} : a ≤ b ↔ ∀ i μ, a i μ ≤ b i μ := Iff.rfl
theorem ModP.DigitProfile.le_of_forall_ne_zero {a b : DigitProfile} (h : ∀ i μ, a i μ ≠ 0 → a i μ ≤ b i μ) : a ≤ b :=
  fun i μ => le_of_not_gt fun lt => (h i μ lt.ne_zero).not_gt lt
instance : IsOrderedCancelAddMonoid DigitProfile :=
  { add_le_add_left _ _ h _ i μ := add_le_add_left (le_def.1 h i μ) _
    le_of_add_le_add_left _ _ _ h := le_def.2 fun i μ => le_of_add_le_add_left (le_def.1 h i μ)
  }
instance : IsOrderedModule ℝ≥0 DigitProfile where
  smul_le_smul_of_nonneg_left t _ _ _ h i μ := mul_le_mul_right (le_def.1 h i μ) t
  smul_le_smul_of_nonneg_right a _ _ _ h i μ := mul_le_mul_left h (a i μ)
instance : IsBotZeroClass DigitProfile := ⟨fun _ => le_def.2 fun _ _ => zero_le⟩
instance : IsSMulApply Profile DigitProfile where
instance : SMulPosMono Profile DigitProfile :=
  ⟨fun a _ _ _ h i μ => mul_le_mul_left (h μ) (a i μ)⟩
theorem ModP.exists_le_smul_one {κ : Type*} [Finite κ] (a : κ → DigitProfile) :
    ∃ s : ℝ≥0, a ≤ s • 1 := by
  obtain ⟨s, le⟩ := Profile.exists_uniform_bound_of_finite fun k => a k 0
  exact ⟨s, fun k i μ => by simpa using ((a k).antitone i.zero_le μ).trans (le k μ)⟩
def ModP.DigitProfile.excessOver : DigitProfile :=
  ⟨fun i => a i - γ, fun _ _ h μ => tsub_le_tsub_right (a.antitone h μ) _⟩
@[simp] theorem ModP.DigitProfile.excessOver_apply : a.excessOver γ i = a i - γ := rfl
theorem ModP.DigitProfile.inf_add_excessOver : a ⊓ onAllDigits γ + a.excessOver γ = a := by
  apply DigitProfile.ext
  intro i
  apply MeasureTheory.Profile.ext
  intro μ
  simp [add_comm (min _ _), tsub_add_min]
def ModP.DigitProfile.onLowDigits (j : ℕ) (γ : Profile) : DigitProfile :=
  ⟨fun i => if i < j then γ else 0, fun _ _ _ μ => by grind [zero_le]⟩
@[simp] theorem ModP.DigitProfile.onLowDigits_apply (j : ℕ) : onLowDigits j γ i = if i < j then γ else 0 := rfl
theorem ModP.DigitProfile.onLowDigits_le_onAllDigits (j : ℕ) : onLowDigits j γ ≤ onAllDigits γ :=
  le_def.2 fun i μ => by by_cases i < j <;> simp [*]
theorem ModP.DigitProfile.monotone_onLowDigits : Monotone (onLowDigits · γ) :=
  fun _ _ _ => le_def.2 fun i μ => by grind [onLowDigits_apply, zero_le]
theorem ModP.DigitProfile.onLowDigits_smul (j : ℕ) (t : ℝ≥0) : onLowDigits j (t • γ) = t • onLowDigits j γ := by
  apply DigitProfile.ext
  intro i
  apply MeasureTheory.Profile.ext
  intro μ
  simp [apply_ite]
structure ModP.DigitProfile.Interlaced (A C : DigitProfile) : Prop where
  le : C ≤ A
  succ_le : ∀ i μ, A (i + 1) μ ≤ C i μ
theorem ModP.DigitProfile.Interlaced.smul {a c : DigitProfile} (h : Interlaced a c) (t : ℝ≥0) :
    Interlaced (t • a) (t • c) where
  le := smul_le_smul_of_nonneg_left h.le zero_le
  succ_le i μ := mul_le_mul_right (h.succ_le i μ) t
theorem ModP.DigitProfile.interlaced_add_sum_range {G : ℕ → DigitProfile} (zero : G 0 = 0)
    (step : ∀ t, Interlaced (G (t + 1)) (G t)) (n : ℕ) : letI N := ∑ t ∈ .range n, G t
    Interlaced (G n + N) N ∧ N ≤ (n : ℝ≥0) • G n := by
  refine ⟨⟨by simp, fun j μ => ?_⟩, ?_⟩
  ·
    have shifted : ∑ t ∈ .range n, G (t + 1) (j + 1) μ ≤ ∑ t ∈ .range n, G t j μ :=
      Finset.sum_le_sum fun t _ => (step t).succ_le j μ
    rw [← Finset.sum_range_succ_comm, Finset.sum_range_succ', zero, add_zero]
    simpa using shifted
  · have mono : Monotone G := monotone_nat_of_le_succ fun t => (step t).le
    simpa [Nat.cast_smul_eq_nsmul] using
      Finset.sum_le_card_nsmul (.range n) _ _ fun t mem => mono (Finset.mem_range_le mem)
theorem ModP.DigitProfile.interlaced_onLowDigits {i j : ℕ} (le : j ≤ i) (le_succ : i ≤ j + 1) :
    Interlaced (onLowDigits i γ) (onLowDigits j γ) where
  le := monotone_onLowDigits γ le
  succ_le l μ := by grind [onLowDigits_apply, zero_le]
end
end
end
end

-- Lib.LFunction.LogSeries
section
open ArithmeticFunction Asymptotics Complex Filter
section
namespace LSeries
end LSeries
open LSeries
variable {a : ℕ → ℂ} {s : ℂ}
theorem LSeries.isBigO_vonMangoldt_of_le {a : ℕ → ℝ} {c : ℝ} (nonneg : ∀ n, 0 ≤ a n)
    (le : ∀ n, a n ≤ c * Λ n) : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ :=
  .of_const_mul_right <| .of_norm_le fun n => (Complex.norm_of_nonneg (nonneg n)).trans_le (le n)
theorem LSeries.eq_zero_of_isBigO_vonMangoldt (ha : a =O[⊤] ⇑Λ) {n : ℕ} (hn : ¬ IsPrimePow n) : a n = 0 :=
  eventually_top.1 ha.eq_zero_imp n (vonMangoldt_eq_zero_iff.2 hn)
theorem Complex.norm_natCast_cpow_neg_lt_one {n : ℕ} (hn : 1 < n) (hs : 0 < s.re) :
    ‖(n : ℂ) ^ (-s)‖ < 1 :=
  (norm_natCast_cpow_of_pos hn.pos _).trans_lt <|
    Real.rpow_lt_one_of_one_lt_of_neg (mod_cast hn) (neg_neg_of_pos hs)
theorem LSeries.term_eq_mul_exp {n : ℕ} (hn : n ≠ 0) : term a s n = a n * exp (-(s * Real.log n)) := by
  rw [term_of_ne_zero hn, cpow_def_of_ne_zero (mod_cast hn), div_eq_mul_inv, ← exp_neg,
    natCast_log, mul_comm s]
theorem LSeriesSummable.of_isBigO {b : ℕ → ℂ} (hb : LSeriesSummable b s)
    (ha : a =O[atTop] b) : LSeriesSummable a s := by
  have term_eq (c : ℕ → ℂ) (n) : c n * term 1 s n = term c s n := by simp [term, div_eq_mul_inv]
  exact summable_of_isBigO_nat' hb ((ha.mul (isBigO_refl ..)).congr (term_eq a) (term_eq b))
theorem LSeriesSummable_of_isBigO_vonMangoldt (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    LSeriesSummable a s :=
  (LSeriesSummable_vonMangoldt hs).of_isBigO (isBigO_ofReal_right.2 (ha.mono le_top))
theorem LSeries.abscissaOfAbsConv_lt_re (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) : abscissaOfAbsConv a < s.re :=
  (abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    fun x => LSeriesSummable_of_isBigO_vonMangoldt (s := x) ha).trans_lt (mod_cast hs)
theorem LSeriesSummable.div_log (ha : LSeriesSummable a s) :
    LSeriesSummable (fun n => a n / Real.log n) s := by
  refine ha.of_isBigO (.of_bound' ?_)
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n one_le_log
  rw [norm_div, norm_real]
  exact div_le_self (norm_nonneg _) (one_le_log.trans (Real.le_norm_self _))
variable (a s) in
noncomputable def LSeries.ofLogDeriv : ℂ := exp (LSeries (fun n => a n / Real.log n) s)
@[simp] theorem LSeries.ofLogDeriv_ne_zero : ofLogDeriv a s ≠ 0 := exp_ne_zero _
theorem LSeries.ofLogDeriv_add {b : ℕ → ℂ} (ha : a =O[⊤] ⇑Λ) (hb : b =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    ofLogDeriv (a + b) s = ofLogDeriv a s * ofLogDeriv b s := by
  simp only [ofLogDeriv, ← exp_add, Pi.add_apply, add_div]
  exact congrArg exp <| LSeries_add (LSeriesSummable_of_isBigO_vonMangoldt ha hs).div_log
    (LSeriesSummable_of_isBigO_vonMangoldt hb hs).div_log
theorem LSeries.ofLogDeriv_sum {ι : Type*} (I : Finset ι) {b : ι → ℕ → ℂ} (hb : ∀ i, b i =O[⊤] ⇑Λ)
    (hs : 1 < s.re) : ofLogDeriv (∑ i ∈ I, b i) s = ∏ i ∈ I, ofLogDeriv (b i) s := by
  simp only [ofLogDeriv, ← exp_sum, Finset.sum_apply, Finset.sum_div]
  rw [← LSeries_sum fun i _ => (LSeriesSummable_of_isBigO_vonMangoldt (hb i) hs).div_log,
    Finset.sum_fn]
theorem LSeries.continuousWithinAt_ofLogDeriv (ha : a =O[⊤] ⇑Λ) (zero : ∀ᶠ p in atTop, p.Prime → a p = 0) :
    ContinuousWithinAt (fun x : ℝ => ofLogDeriv a x) (.Ioi 1) 1 := by
  obtain ⟨C, norm_le⟩ := isBigO_top.1 ha
  let b (n : ℕ) : ℂ := if n.Prime then 0 else Λ n
  have proper : LSeriesSummable b 1 := by
    have real : Summable fun n : ℕ => (if n.Prime then 0 else Λ n) / n := by
      simpa [vonMangoldt.residueClass, Subsingleton.elim (_ : ZMod 1) 0] using
        vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
    exact (summable_ofReal.2 real).congr (by simp [b, term_of_ne_zero', apply_ite ofReal])
  have summable : LSeriesSummable a 1 := proper.of_isBigO <| .of_bound C <| zero.mono fun n hn => by
    by_cases prime : n.Prime
    · simp [b, prime, hn prime]
    · simpa [b, prime] using norm_le n
  have series : ContinuousOn (LSeries fun n => a n / Real.log n) {s | 1 ≤ s.re} :=
    continuousOn_tsum (fun n => HasDerivAt.continuousOn fun s _ => hasDerivAt_term _ n s)
      summable.div_log.norm fun n s hs => norm_term_le_of_re_le_re _ (s := 1) hs n
  have at_one : ContinuousWithinAt (ofLogDeriv a) {s | 1 ≤ s.re} (1 : ℝ) := series.cexp _ (by simp)
  exact at_one.comp (by fun_prop) fun _ hx => hx.out.le
theorem LSeries.one_le_norm_ofLogDeriv_mul {a : ℕ → ℝ} (ha : (fun n => (a n : ℂ)) =O[⊤] ⇑Λ)
    (nonneg : ∀ n, 0 ≤ a n) {x : ℝ} (hx : 1 < x) (t : ℝ) :
    letI L := ofLogDeriv (a ·)
    1 ≤ ‖L x ^ 3 * L (x + t * I) ^ 4 * L (x + 2 * t * I)‖ := by
  let b (n : ℕ) : ℂ := a n / Real.log n
  let c (n : ℕ) : ℝ := a n / Real.log n * Real.exp (-(x * Real.log n))
  let θ (n : ℕ) := Real.log n * t
  have term_eq (j : ℝ) (n) : (term b (x + j * t * I) n).re = c n * Real.cos (j * θ n) := by
    obtain rfl | pos := n.eq_zero_or_pos
    · simp [c]
    · simp [term_eq_mul_exp pos.ne', b, c, θ, -natCast_log, exp_re, ← ofReal_div, mul_assoc,
        mul_left_comm j, mul_comm t]
  have series (j : ℝ) :
      HasSum (fun n => c n * Real.cos (j * θ n)) (LSeries b (x + j * t * I)).re :=
    funext (term_eq j) ▸ hasSum_re
      (LSeriesSummable_of_isBigO_vonMangoldt ha (by simpa)).div_log.hasSum
  have term_nonneg (n : ℕ) :
      0 ≤ 3 * c n + 4 * (c n * Real.cos (θ n)) + c n * Real.cos (2 * θ n) :=
    calc 0 ≤ c n * (2 * (1 + Real.cos (θ n)) ^ 2) := by positivity [nonneg n]
      _ = _ := by
          rw [Real.cos_two_mul]
          ring
  have total :
      0 ≤ (3 * LSeries b x + 4 * LSeries b (x + t * I) + LSeries b (x + 2 * t * I)).re :=
    HasSum.nonneg term_nonneg <| by
      simpa using (((series 0).mul_left 3).add ((series 1).mul_left 4)).add (series 2)
  simpa only [ofLogDeriv, ← exp_nat_mul, ← exp_add, norm_exp, Real.one_le_exp_iff] using! total
theorem LSeries.hasDerivAt_ofLogDeriv (ha : a =O[⊤] ⇑Λ) (hs : 1 < s.re) :
    HasDerivAt (ofLogDeriv a) (ofLogDeriv a s * -LSeries a s) s := by
  have vanishes {n : ℕ} (zero : (Real.log n : ℂ) = 0) : a n = 0 :=
    eq_zero_of_isBigO_vonMangoldt ha fun power =>
      (Real.log_pos (mod_cast power.one_lt)).ne' (mod_cast zero)
  have logMul_eq : logMul (fun n => a n / Real.log n) = a :=
    funext fun n => by rw [logMul, ← natCast_log, mul_div_cancel_of_imp' vanishes]
  have abscissa : abscissaOfAbsConv (fun n => a n / Real.log n) < s.re := by
    rw [← abscissaOfAbsConv_logMul, logMul_eq]
    exact abscissaOfAbsConv_lt_re ha hs
  have derivative := LSeries_hasDerivAt abscissa
  rw [logMul_eq] at derivative
  exact derivative.cexp
theorem LSeries.logDeriv_eq_of_eq_pow_mul_ofLogDeriv {f : ℂ → ℂ} {m : ℕ} (ha : a =O[⊤] ⇑Λ)
    (eq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) ^ m * ofLogDeriv a s) (hs : 1 < s.re) :
    logDeriv f s = m / (s - 1) - LSeries a s := by
  have derivative := hasDerivAt_ofLogDeriv ha hs
  have near : f =ᶠ[nhds s] fun s => (s - 1) ^ (m : ℤ) * ofLogDeriv a s :=
    (continuous_re.continuousAt.eventually_const_lt hs).mono eq
  rw [(logDeriv_congr_nhds near).eq_of_nhds, logDeriv_sub_zpow_mul m
    (sub_one_ne_zero_of_one_lt_re hs) derivative.differentiableAt (by simp)]
  simp [logDeriv_apply, derivative.deriv, field, sub_eq_add_neg]
end
end

-- Lib.Group.Transversal
section
namespace Subgroup
variable {G : Type*} [Group G] {Γ Λ : Subgroup G}
theorem IsComplement.eq_of_mul_inv_mem {T : Set G} (hT : IsComplement (Λ : Set G) T) {t t' : G}
    (ht : t ∈ T) (ht' : t' ∈ T) (same : t * t'⁻¹ ∈ Λ) : t = t' :=
  congrArg Subtype.val <| (isComplement_iff_existsUnique_mul_inv_mem.1 hT t).unique
    (y₁ := ⟨t, ht⟩) (y₂ := ⟨t', ht'⟩) (by simp) same
theorem IsComplement.exists_perm {T : Set G} (hT : IsComplement (Λ : Set G) T) (γ : G) :
    ∃ τ : Equiv.Perm T, ∀ t : T, t * γ * (τ t : G)⁻¹ ∈ Λ := by
  let σ : Equiv.Perm (Quotient (QuotientGroup.rightRel Λ)) :=
    Quotient.congr (.mulRight γ) <| by simp [QuotientGroup.rightRel_apply, mul_assoc]
  exact ⟨hT.rightQuotientEquiv.permCongr σ, fun t => hT.mul_inv_toRightFun_mem (t * γ)⟩
theorem exists_transversal (Λ Γ : Subgroup G) [Λ.IsFiniteRelIndex Γ] : ∃ T : Finset Γ,
    IsComplement (Λ.subgroupOf Γ : Set Γ) T ∧ 1 ∈ T ∧ T.card = Λ.relIndex Γ := by
  obtain ⟨T, complement, one_mem⟩ := (Λ.subgroupOf Γ).exists_isComplement_right 1
  lift T to Finset Γ using complement.finite_right
  exact ⟨T, complement, one_mem, by simpa using! complement.ncard_right⟩
theorem finite_image_of_mul_eq [Λ.IsFiniteRelIndex Γ] {β : Type*} {φ : G → β}
    (eq : ∀ δ ∈ Λ, ∀ γ, φ (δ * γ) = φ γ) : (φ '' Γ).Finite := by
  obtain ⟨T, hT, -⟩ := Λ.exists_transversal Γ
  refine (T.finite_toSet.image fun t : Γ => φ t).subset ?_
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨⟨δ, t⟩, same⟩ := hT.2 ⟨γ, hγ⟩
  exact ⟨t, t.2, (eq _ δ.2 t).symm.trans congr(φ $same.1)⟩
theorem exists_finset_smul_eq {X α Ω : Type*} [MulAction G X] {c : ℕ}
    (index : Λ.index ∈ Set.Icc 1 c) {A : Set α} (x : α → X) {type : α → Ω} {T : Finset Ω}
    (maps : A.MapsTo type T)
    (orbit : ∀ a ∈ A, ∀ b ∈ A, type b = type a → ∃ g : G, g • x a = x b) :
    ∃ S : Finset α, ↑S ⊆ A ∧ S.card ≤ T.card * c ∧
      ∀ a ∈ A, ∃ b ∈ S, type b = type a ∧ ∃ γ ∈ Λ, γ • x a = x b := by
  choose r hr type_r using fun ω (occurs : ω ∈ type '' A) => occurs
  choose! g hg using fun a ha => orbit a ha _ (hr _ ⟨a, ha, rfl⟩) (type_r _ ⟨a, ha, rfl⟩)
  have : Fintype (G ⧸ Λ) := fintypeOfIndexNeZero (Nat.ne_zero_of_lt index.1)
  have records : A.MapsTo (fun a => (type a, (g a : G ⧸ Λ)))
      ↑(T ×ˢ (.univ : Finset (G ⧸ Λ))) := fun a ha => by simpa using maps ha
  obtain ⟨S, subset, card_le, represents⟩ := records.exists_finset_representatives
  refine ⟨S, subset, ?_, fun a ha => ?_⟩
  · grw [card_le, ← index.2, Finset.card_product, Λ.index_eq_card, Nat.card_eq_fintype_card,
      Finset.card_univ]
  obtain ⟨b, hb, same⟩ := represents a ha
  obtain ⟨type_eq, coset⟩ := Prod.mk.inj same
  refine ⟨b, hb, type_eq, (g b)⁻¹ * g a, QuotientGroup.eq.1 coset, ?_⟩
  simp [mul_smul, inv_smul_eq_iff, hg a ha, hg b (subset hb), type_eq]
end Subgroup
end
