import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from `DRMacIver/topology-by-example`, revision
`efd557876521406d1626d8a613a3560d210baf39`, ported to version 4.36.0 for
`Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00`.
-/

open Filter Set Topology TopologicalSpace Order
open scoped Ordinal

namespace Refute336HL

noncomputable section

def OmegaOne : Type := (ω₁ : Ordinal.{0}).ToType

namespace OmegaOne

noncomputable instance : LinearOrder OmegaOne :=
  inferInstanceAs (LinearOrder (ω₁ : Ordinal.{0}).ToType)

instance : WellFoundedLT OmegaOne :=
  inferInstanceAs (WellFoundedLT (ω₁ : Ordinal.{0}).ToType)

/-- The order isomorphism between the countable ordinals `Set.Iio ω₁` and `OmegaOne`. -/
noncomputable def mk : Set.Iio (ω₁ : Ordinal.{0}) ≃o OmegaOne :=
  Ordinal.ToType.mk

/-- The countable ordinal that an element of `OmegaOne` represents. -/
noncomputable def toOrd (x : OmegaOne) : Ordinal.{0} :=
  (mk.symm x : Ordinal.{0})

theorem toOrd_lt_omega_one (x : OmegaOne) : toOrd x < ω₁ :=
  (mk.symm x).property

@[simp]
theorem toOrd_mk (o : Set.Iio (ω₁ : Ordinal.{0})) : toOrd (mk o) = o := by
  simp [toOrd]

@[simp]
theorem mk_toOrd (x : OmegaOne) : mk ⟨toOrd x, toOrd_lt_omega_one x⟩ = x :=
  mk.apply_symm_apply x

theorem toOrd_strictMono : StrictMono toOrd := fun _ _ h ↦ mk.symm.strictMono h

@[simp]
theorem toOrd_lt_toOrd {x y : OmegaOne} : toOrd x < toOrd y ↔ x < y :=
  toOrd_strictMono.lt_iff_lt

@[simp]
theorem toOrd_le_toOrd {x y : OmegaOne} : toOrd x ≤ toOrd y ↔ x ≤ y :=
  toOrd_strictMono.le_iff_le

theorem toOrd_injective : Function.Injective toOrd :=
  toOrd_strictMono.injective

noncomputable instance : OrderBot OmegaOne where
  bot := mk ⟨0, Ordinal.omega_pos 1⟩
  bot_le x := mk.le_symm_apply.1 (show (0 : Ordinal) ≤ toOrd x from zero_le)

/-- `OmegaOne` is a conditionally complete linear order, as is any well order with a least
element. -/
noncomputable instance : ConditionallyCompleteLinearOrderBot OmegaOne :=
  WellFoundedLT.conditionallyCompleteLinearOrderBot OmegaOne

noncomputable instance : SuccOrder OmegaOne :=
  SuccOrder.ofLinearWellFoundedLT OmegaOne

noncomputable instance : TopologicalSpace OmegaOne :=
  Preorder.topology OmegaOne

instance : OrderTopology OmegaOne :=
  ⟨rfl⟩

/-! ### Order-theoretic facts -/

/-- `OmegaOne` is uncountable: its cardinality is `ℵ₁`. -/
instance instUncountable : Uncountable OmegaOne := by
  rw [← Cardinal.aleph0_lt_mk_iff]
  change Cardinal.aleph0 < Cardinal.mk (ω₁ : Ordinal.{0}).ToType
  rw [Cardinal.mk_toType, Ordinal.card_omega]
  exact Cardinal.aleph0_lt_aleph_one

/-- Every initial segment `Set.Iio a` of `OmegaOne` is countable. -/
theorem countable_Iio (a : OmegaOne) : (Iio a).Countable :=
  ((Cardinal.countable_Iio_of_lt_omega_one (toOrd_lt_omega_one a)).preimage
    toOrd_injective).mono fun _ hx ↦ toOrd_lt_toOrd.2 hx

/-- Every closed initial segment `Set.Iic a` of `OmegaOne` is countable. -/
theorem countable_Iic (a : OmegaOne) : (Iic a).Countable := by
  rw [← insert_Iio]
  exact (countable_Iio a).insert a

/-- Every countable subset of `OmegaOne` is bounded above: the supremum of countably many
countable ordinals is countable. -/
theorem bddAbove_of_countable {s : Set OmegaOne} (hs : s.Countable) : BddAbove s := by
  have := hs.to_subtype
  have ho : ⨆ x : s, toOrd x < ω₁ := Ordinal.iSup_lt_omega_one fun x ↦ toOrd_lt_omega_one x
  exact ⟨mk ⟨_, ho⟩, fun x hx ↦ mk.symm_apply_le.1 <|
    Ordinal.le_iSup (fun x : s ↦ toOrd x) ⟨x, hx⟩⟩

/-- `OmegaOne` has no greatest element: otherwise it would be a closed initial segment, which is
countable. -/
instance instNoMaxOrder : NoMaxOrder OmegaOne :=
  ⟨fun a ↦ by
    by_contra! h
    exact not_countable_univ ((countable_Iic a).mono fun b _ ↦ h b)⟩

theorem exists_lt_forall_le_of_finite {μ : OmegaOne} (hμ : ⊥ < μ) {s : Set OmegaOne}
    (hs : s.Finite) (hsμ : ∀ x ∈ s, x < μ) : ∃ β < μ, ∀ x ∈ s, x ≤ β := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨⊥, hμ, by simp⟩
  · exact ⟨sSup s, hsμ _ (hne.csSup_mem hs), fun x hx ↦ le_csSup hs.bddAbove hx⟩

/-- An enumeration of the (countably many) countable ordinals below `a`, when there are any. -/
noncomputable def enumIio (a : OmegaOne) : ℕ → OmegaOne :=
  open Classical in
  if h : (Iio a).Nonempty then ((countable_Iio a).exists_eq_range h).choose else fun _ ↦ a

theorem enumIio_lt {a : OmegaOne} (h : (Iio a).Nonempty) (j : ℕ) : enumIio a j < a := by
  have := ((countable_Iio a).exists_eq_range h).choose_spec
  rw [enumIio, dite_eq_left_of_eq_true (eq_true h)]
  exact (this.symm ▸ mem_range_self j : _ ∈ Iio a)

theorem exists_enumIio_eq {a γ : OmegaOne} (h : γ < a) : ∃ j, enumIio a j = γ := by
  have hne : (Iio a).Nonempty := ⟨γ, h⟩
  have := ((countable_Iio a).exists_eq_range hne).choose_spec
  rw [enumIio, dite_eq_left_of_eq_true (eq_true hne)]
  have hγ : γ ∈ Iio a := h
  rw [this] at hγ
  exact hγ

/-- The least index `j` with `γ ≤ enumIio a j` (for `γ < a`). -/
noncomputable def enumIdx (a γ : OmegaOne) : ℕ :=
  open Classical in
  if h : γ < a then
    Nat.find (p := fun j ↦ γ ≤ enumIio a j) ((exists_enumIio_eq h).imp fun _ h ↦ h.ge)
  else 0

theorem le_enumIio_enumIdx {a γ : OmegaOne} (h : γ < a) : γ ≤ enumIio a (enumIdx a γ) := by
  classical
  rw [enumIdx, dite_eq_left_of_eq_true (eq_true h)]
  exact Nat.find_spec (p := fun j ↦ γ ≤ enumIio a j) _

theorem enumIdx_le {a γ : OmegaOne} {j : ℕ} (h : γ ≤ enumIio a j) : enumIdx a γ ≤ j := by
  classical
  rw [enumIdx]
  split_ifs with hγ
  · exact Nat.find_min' (p := fun j ↦ γ ≤ enumIio a j) _ h
  · exact Nat.zero_le j

/-- A coherent sequence of finite-to-one functions on the countable ordinals: `coherentSeq a` is a
function on the ordinals below `a` taking each value only finitely often
(`Refute336HL.OmegaOne.finite_coherentSeq_le`), and `coherentSeq a` and `coherentSeq μ`
differ at only finitely many ordinals below `μ` when `μ < a`
(`Refute336HL.OmegaOne.finite_coherentSeq_ne`). For `γ < a`, if `j` is least with
`γ ≤ enumIio a j`, its value at `γ` is the larger of `j` and the value at `γ` of the function for
`enumIio a j`. Values outside `Iio a` are irrelevant. -/
noncomputable def coherentSeq : OmegaOne → OmegaOne → ℕ :=
  wellFounded_lt.fix fun a rec γ ↦
    if h : γ < a then
      max (enumIdx a γ) (rec (enumIio a (enumIdx a γ)) (enumIio_lt ⟨γ, h⟩ _) γ)
    else 0

theorem coherentSeq_of_lt {a γ : OmegaOne} (h : γ < a) :
    coherentSeq a γ = max (enumIdx a γ) (coherentSeq (enumIio a (enumIdx a γ)) γ) := by
  rw [coherentSeq, WellFounded.fix_eq, dite_eq_left_of_eq_true (eq_true h)]

theorem coherentSeq_spec (a : OmegaOne) :
    (∀ n, {γ | γ < a ∧ coherentSeq a γ ≤ n}.Finite) ∧
      ∀ μ < a, {γ | γ < μ ∧ coherentSeq a γ ≠ coherentSeq μ γ}.Finite := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
  rcases (Iio a).eq_empty_or_nonempty with he | hne
  · have h0 : ∀ γ, ¬γ < a := fun γ hγ ↦ (he ▸ hγ : γ ∈ (∅ : Set OmegaOne))
    exact ⟨fun n ↦ by simp [h0], fun μ hμ ↦ (h0 μ hμ).elim⟩
  set c := enumIio a
  refine ⟨fun n ↦ ?_, fun μ hμ ↦ ?_⟩
  · have hfin : (⋃ j ∈ Iic n, ({c j} ∪ {γ | γ < c j ∧ coherentSeq (c j) γ ≤ n})).Finite :=
      (finite_Iic n).biUnion fun j _ ↦ (finite_singleton (c j)).union
        ((ih (c j) (enumIio_lt hne j)).1 n)
    refine hfin.subset ?_
    rintro γ ⟨hγ, hn⟩
    rw [coherentSeq_of_lt hγ, max_le_iff] at hn
    refine mem_biUnion (x := enumIdx a γ) hn.1 ?_
    rcases (le_enumIio_enumIdx hγ).lt_or_eq with hlt | heq
    · exact Or.inr ⟨hlt, hn.2⟩
    · exact Or.inl heq
  · obtain ⟨J, hJ⟩ := exists_enumIio_eq hμ
    have key : ∀ j, {γ | γ < c j ∧ γ < μ ∧ coherentSeq (c j) γ ≠ coherentSeq μ γ}.Finite := by
      intro j
      rcases lt_trichotomy (c j) μ with h | h | h
      · exact ((ih μ hμ).2 (c j) h).subset fun γ hγ ↦ ⟨hγ.1, Ne.symm hγ.2.2⟩
      · exact (finite_empty).subset fun γ (hγ : _ ∧ _ ∧ _) ↦ hγ.2.2 (h ▸ rfl)
      · exact ((ih (c j) (enumIio_lt hne j)).2 μ h).subset fun γ hγ ↦ ⟨hγ.2.1, hγ.2.2⟩
    have hfin : (⋃ j ∈ Iic J, (({c j} ∪ {γ | γ < c j ∧ coherentSeq (c j) γ < j}) ∪
        {γ | γ < c j ∧ γ < μ ∧ coherentSeq (c j) γ ≠ coherentSeq μ γ})).Finite :=
      (finite_Iic J).biUnion fun j _ ↦ ((finite_singleton (c j)).union
        (((ih (c j) (enumIio_lt hne j)).1 j).subset (t := {γ | γ < c j ∧ coherentSeq (c j) γ < j})
          fun _ hγ ↦ ⟨hγ.1, hγ.2.le⟩)).union (key j)
    refine hfin.subset ?_
    rintro γ ⟨hγμ, hne'⟩
    have hγ : γ < a := hγμ.trans hμ
    have hj : enumIdx a γ ≤ J := enumIdx_le (hJ ▸ hγμ.le)
    refine mem_biUnion (x := enumIdx a γ) hj ?_
    rw [coherentSeq_of_lt hγ] at hne'
    rcases (le_enumIio_enumIdx hγ).lt_or_eq with hlt | heq
    · by_cases hsm : coherentSeq (c (enumIdx a γ)) γ < enumIdx a γ
      · exact Or.inl (Or.inr ⟨hlt, hsm⟩)
      · rw [max_eq_right (not_lt.1 hsm)] at hne'
        exact Or.inr ⟨hlt, hγμ, hne'⟩
    · exact Or.inl (Or.inl heq)

/-- Each function of the coherent sequence takes each value only finitely often. -/
theorem finite_coherentSeq_le (a : OmegaOne) (n : ℕ) :
    {γ | γ < a ∧ coherentSeq a γ ≤ n}.Finite :=
  (coherentSeq_spec a).1 n

/-- Two functions of the coherent sequence differ at only finitely many points. -/
theorem finite_coherentSeq_ne {a μ : OmegaOne} (h : μ < a) :
    {γ | γ < μ ∧ coherentSeq a γ ≠ coherentSeq μ γ}.Finite :=
  (coherentSeq_spec a).2 μ h

/-- Below a nonzero `μ ≤ a`, `coherentSeq a` exceeds any given `n` on a final segment. -/
theorem exists_lt_forall_lt_coherentSeq {a μ : OmegaOne} (hμ : ⊥ < μ) (hμa : μ ≤ a) (n : ℕ) :
    ∃ β < μ, ∀ γ, β < γ → γ < μ → n < coherentSeq a γ := by
  obtain ⟨β, hβ, hs⟩ := exists_lt_forall_le_of_finite hμ (s := {γ | γ < μ ∧ coherentSeq a γ ≤ n})
    ((finite_coherentSeq_le a n).subset fun γ hγ ↦ ⟨hγ.1.trans_le hμa, hγ.2⟩) fun _ h ↦ h.1
  exact ⟨β, hβ, fun γ hβγ hγμ ↦ not_le.1 fun hle ↦ (hs γ ⟨hγμ, hle⟩).not_gt hβγ⟩

/-- Below a nonzero `μ < a`, `coherentSeq a` and `coherentSeq μ` agree on a final segment. -/
theorem exists_lt_forall_coherentSeq_eq {a μ : OmegaOne} (hμ : ⊥ < μ) (hμa : μ < a) :
    ∃ β < μ, ∀ γ, β < γ → γ < μ → coherentSeq a γ = coherentSeq μ γ := by
  obtain ⟨β, hβ, hs⟩ := exists_lt_forall_le_of_finite hμ (finite_coherentSeq_ne hμa)
    fun _ h ↦ h.1
  exact ⟨β, hβ, fun γ hβγ hγμ ↦ not_not.1 fun hne ↦ (hs γ ⟨hγμ, hne⟩).not_gt hβγ⟩

end OmegaOne

abbrev Ω := OmegaOne

section HLRightSep
variable {X : Type*} [TopologicalSpace X]
/-! ### Countable subfamilies -/

/-- A space is hereditarily Lindelöf if and only if every family of open sets has a countable
subfamily with the same union. -/
theorem hereditarilyLindelofSpace_iff_countable_sUnion :
    HereditarilyLindelofSpace X ↔ ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ ⋃₀ 𝒱 = ⋃₀ 𝒰 := by
  refine ⟨fun _ 𝒰 h𝒰 ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨t, htc, ht⟩ := eq_open_union_countable (fun U : 𝒰 ↦ (U : Set X)) fun U ↦ h𝒰 U U.property
    refine ⟨Subtype.val '' t, by simp, htc.image _, ?_⟩
    rw [sUnion_image, ht, sUnion_eq_iUnion]
  · refine HereditarilyLindelofSpace.of_forall_isOpen fun s _ ↦ ?_
    refine isLindelof_of_countable_subcover fun U hUo hsU ↦ ?_
    obtain ⟨𝒱, h𝒱U, h𝒱c, h𝒱⟩ := h (range U) (forall_mem_range.2 hUo)
    choose g hg using fun V : 𝒱 ↦ h𝒱U V.property
    have := h𝒱c.to_subtype
    refine ⟨range g, countable_range g, ?_⟩
    rw [biUnion_range]
    simp_rw [hg, ← sUnion_eq_iUnion, h𝒱, sUnion_range]
    exact hsU

/-- A space is hereditarily Lindelöf as soon as every family of sets of a topological basis has a
countable subfamily with the same union. -/
theorem hereditarilyLindelofSpace_of_isTopologicalBasis {B : Set (Set X)}
    (hB : IsTopologicalBasis B)
    (h : ∀ 𝒰 ⊆ B, ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ ⋃₀ 𝒱 = ⋃₀ 𝒰) : HereditarilyLindelofSpace X := by
  refine hereditarilyLindelofSpace_iff_countable_sUnion.2 fun 𝒰 h𝒰 ↦ ?_
  set 𝒲 : Set (Set X) := {b ∈ B | ∃ U ∈ 𝒰, b ⊆ U}
  have h𝒲 : ⋃₀ 𝒲 = ⋃₀ 𝒰 := by
    refine subset_antisymm (sUnion_subset fun b hb ↦ ?_) (sUnion_subset fun U hU x hx ↦ ?_)
    · obtain ⟨U, hU, hbU⟩ := hb.2
      exact hbU.trans (subset_sUnion_of_mem hU)
    · obtain ⟨b, hbB, hxb, hbU⟩ := hB.exists_subset_of_mem_open hx (h𝒰 U hU)
      exact mem_sUnion_of_mem hxb ⟨hbB, U, hU, hbU⟩
  obtain ⟨𝒱, h𝒱𝒲, h𝒱c, h𝒱⟩ := h 𝒲 fun _ hb ↦ hb.1
  choose g hg𝒰 hgb using fun b : 𝒱 ↦ (h𝒱𝒲 b.property).2
  have := h𝒱c.to_subtype
  refine ⟨range g, range_subset_iff.2 hg𝒰, countable_range g, subset_antisymm
    (sUnion_mono (range_subset_iff.2 hg𝒰)) ?_⟩
  rw [← h𝒲, ← h𝒱]
  exact sUnion_subset fun b hb ↦ (hgb ⟨b, hb⟩).trans (subset_sUnion_of_mem (mem_range_self _))

/-- If a space is not hereditarily Lindelöf, some family of sets of a given basis has no
countable subfamily with the same union. -/
theorem exists_not_countable_sUnion_of_not_hereditarilyLindelofSpace {B : Set (Set X)}
    (hB : IsTopologicalBasis B) (h : ¬HereditarilyLindelofSpace X) :
    ∃ 𝒰 ⊆ B, ∀ 𝒱 ⊆ 𝒰, 𝒱.Countable → ⋃₀ 𝒱 ≠ ⋃₀ 𝒰 := by
  by_contra! h'
  exact h (hereditarilyLindelofSpace_of_isTopologicalBasis hB h')

/-! ### Right-separated sequences -/

/-- If a space is not hereditarily Lindelöf, then for any basis `B` there are points `x α` and
basic open sets `U α ∋ x α`, indexed by `ω₁`, such that `x β ∉ U α` whenever `α < β`: an
uncountable right-separated sequence. -/
theorem exists_rightSeparated_of_not_hereditarilyLindelofSpace {B : Set (Set X)}
    (hB : IsTopologicalBasis B) (h : ¬HereditarilyLindelofSpace X) :
    ∃ (x : OmegaOne → X) (U : OmegaOne → Set X), (∀ α, U α ∈ B) ∧ (∀ α, x α ∈ U α) ∧
      ∀ α β, α < β → x β ∉ U α := by
  classical
  obtain ⟨𝒰, h𝒰B, h𝒰⟩ := exists_not_countable_sUnion_of_not_hereditarilyLindelofSpace hB h
  -- A default choice, used only to make the recursion total.
  have hp₀ : ∃ p : X × Set X, p.2 ∈ 𝒰 ∧ p.1 ∈ p.2 := by
    by_contra! hp
    refine h𝒰 ∅ (empty_subset _) countable_empty ?_
    rw [sUnion_empty, eq_comm, sUnion_eq_empty]
    exact fun U hU ↦ eq_empty_iff_forall_notMem.2 fun x hx ↦ hp (x, U) hU hx
  let F : OmegaOne → X × Set X := WellFoundedLT.fix fun α g ↦
    if hα : ∃ p : X × Set X, p.2 ∈ 𝒰 ∧ p.1 ∈ p.2 ∧ ∀ β (hβ : β < α), p.1 ∉ (g β hβ).2 then
      hα.choose else hp₀.choose
  have hF (α : OmegaOne) : F α = if hα : ∃ p : X × Set X, p.2 ∈ 𝒰 ∧ p.1 ∈ p.2 ∧
      ∀ β (_ : β < α), p.1 ∉ (F β).2 then hα.choose else hp₀.choose :=
    WellFoundedLT.fix_eq _ α
  have hmem (α : OmegaOne) : (F α).2 ∈ 𝒰 ∧ (F α).1 ∈ (F α).2 := by
    rw [hF α]
    split_ifs with hα
    · exact ⟨hα.choose_spec.1, hα.choose_spec.2.1⟩
    · exact hp₀.choose_spec
  have hex (α : OmegaOne) : ∃ p : X × Set X, p.2 ∈ 𝒰 ∧ p.1 ∈ p.2 ∧
      ∀ β (_ : β < α), p.1 ∉ (F β).2 := by
    have hsub : (fun β ↦ (F β).2) '' Iio α ⊆ 𝒰 := image_subset_iff.2 fun β _ ↦ (hmem β).1
    have hne := h𝒰 _ hsub ((OmegaOne.countable_Iio α).image _)
    obtain ⟨x, hx𝒰, hx⟩ := exists_of_ssubset ((sUnion_mono hsub).ssubset_of_ne hne)
    obtain ⟨U, hU, hxU⟩ := hx𝒰
    exact ⟨(x, U), hU, hxU, fun β hβ hxβ ↦ hx (mem_sUnion_of_mem hxβ (mem_image_of_mem _ hβ))⟩
  refine ⟨fun α ↦ (F α).1, fun α ↦ (F α).2, fun α ↦ h𝒰B (hmem α).1, fun α ↦ (hmem α).2,
    fun α β hαβ ↦ ?_⟩
  have hβ := hF β
  split_ifs at hβ with hex'
  · change (F β).1 ∉ (F α).2
    rw [hβ]
    exact hex'.choose_spec.2.2 α hαβ
  · exact absurd (hex β) hex'

/-- If a space is not hereditarily Lindelöf, there are points `x α` and open sets `U α ∋ x α`,
indexed by `ω₁`, such that `x β ∉ U α` whenever `α < β`. -/
theorem exists_rightSeparated_of_not_hereditarilyLindelofSpace' (h : ¬HereditarilyLindelofSpace X) :
    ∃ (x : OmegaOne → X) (U : OmegaOne → Set X), (∀ α, IsOpen (U α)) ∧ (∀ α, x α ∈ U α) ∧
      ∀ α β, α < β → x β ∉ U α :=
  exists_rightSeparated_of_not_hereditarilyLindelofSpace isTopologicalBasis_opens h

end HLRightSep

/-- In `Ω`, being unbounded is the same as being uncountable. -/
theorem not_bddAbove_iff_not_countable {S : Set Ω} : ¬BddAbove S ↔ ¬S.Countable := by
  refine not_congr ⟨fun ⟨b, hb⟩ ↦ (OmegaOne.countable_Iic b).mono hb,
    OmegaOne.bddAbove_of_countable⟩

/-- Removing a countable set from an unbounded set leaves an unbounded set. -/
theorem not_bddAbove_diff {S T : Set Ω} (hS : ¬BddAbove S) (hT : T.Countable) :
    ¬BddAbove (S \ T) := fun h ↦
  not_bddAbove_iff_not_countable.mp hS
    (((not_not.mp (mt not_bddAbove_iff_not_countable.mpr (not_not.mpr h))).union hT).mono
      fun ξ hξ ↦ by by_cases h : ξ ∈ T <;> simp [hξ, h])

/-- Pigeonhole for unbounded sets, for a map into a countable set. -/
theorem exists_not_bddAbove_fiber_of_mapsTo {ι : Type*} {S : Set Ω} (hS : ¬BddAbove S)
    {f : Ω → ι} {T : Set ι} (hT : T.Countable) (hf : MapsTo f S T) :
    ∃ i ∈ T, ¬BddAbove (S ∩ f ⁻¹' {i}) := by
  by_contra! h
  refine not_bddAbove_iff_not_countable.mp hS ?_
  have : S ⊆ ⋃ i ∈ T, S ∩ f ⁻¹' {i} := fun ξ hξ ↦
    mem_biUnion (hf hξ) ⟨hξ, rfl⟩
  exact (hT.biUnion fun i hi ↦ by
    by_contra hc; exact not_bddAbove_iff_not_countable.mpr hc (h i hi)).mono this

/-- Pigeonhole for unbounded sets. -/
theorem exists_not_bddAbove_fiber {ι : Type*} [Countable ι] {S : Set Ω} (hS : ¬BddAbove S)
    (f : Ω → ι) : ∃ i, ¬BddAbove (S ∩ f ⁻¹' {i}) :=
  let ⟨i, _, hi⟩ := exists_not_bddAbove_fiber_of_mapsTo hS countable_univ (mapsTo_univ f S)
  ⟨i, hi⟩

end

end Refute336HL
