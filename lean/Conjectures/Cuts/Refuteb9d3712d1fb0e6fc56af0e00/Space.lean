import Conjectures.Cuts.Refuteb9d3712d1fb0e6fc56af0e00.Coloring

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The Formal Conjectures Authors / Goldbach Research Contributors.
Released under Apache 2.0 license as described in the file LICENSE.

ZFC construction of a zero-dimensional (`T3Space`), hereditarily Lindelöf space that is
not a D-space, implementing Announcement 5.1 of Boaz Tsaban, *A solution of the D-space
Problem* (`arXiv:2609.08039v4`, Dec 15, 2026) via J. T. Moore's coloring (`mooreColor`).

Adapted from the book_problems_raid shard 2 draft.
This file builds the ambient Cantor-cube coding space `Z`, the countable clopen bases
`W β k` and clopen algebras `B β m` of `ZBelow β`, the transfinite layers `layer : Ω → Set Z`,
the space `TsabanPt` with its `T3Space` topology `τX` coarser than the `Z`-subspace topology,
truncation `truncZ`, and the proof `not_D_of_lindelof`.
-/

open Set Topology TopologicalSpace Order Filter

namespace Refute336HL

noncomputable section

/-- Bit sequences `2^ω`. -/
abbrev BitSeq := ℕ → Bool

/-- Ambient Cantor-cube type `2^ω × (2^ω × 2^ω)^{ω₁}` in `Type 0`. -/
abbrev Z : Type := BitSeq × (Ω → BitSeq × BitSeq)

/-- Canonical code for the empty set: no basic clopen set is nonempty-inside `∅`,
and every basic clopen set is inside its complement. -/
def z0 : BitSeq × BitSeq := (fun _ => false, fun _ => true)

/-- Points of `Z` whose coordinates at ordinals `≥ α` are all `z0`. -/
def ZBelow (α : Ω) : Set Z := {z | ∀ β, α ≤ β → z.2 β = z0}

theorem ZBelow_mono {α β : Ω} (h : α ≤ β) : ZBelow α ⊆ ZBelow β :=
  fun _ hz γ hγ => hz γ (h.trans hγ)

/-- Truncation of a point in `Z` to ordinals `< δ`. -/
def truncZ (δ : Ω) (z : Z) : Z :=
  (z.1, fun β => if β < δ then z.2 β else z0)

theorem truncZ_mem_ZBelow (δ : Ω) (z : Z) : truncZ δ z ∈ ZBelow δ := fun β hβ => by
  simp only [truncZ, not_lt.mpr hβ, ↓reduceIte]

theorem truncZ_eq_self {δ : Ω} {z : Z} (hz : z ∈ ZBelow δ) : truncZ δ z = z := by
  refine Prod.ext rfl (funext fun β => ?_)
  change (if β < δ then z.2 β else z0) = z.2 β
  split_ifs with h
  · rfl
  · exact (hz β (le_of_not_gt h)).symm

/-! ### Countable clopen basis and algebra on `ZBelow β` -/

/-- A cylinder description on `ZBelow β`: a finite initial segment of `z.1`, and a finite list of
`(j, p₁, p₂)` constraining `z.2 (enumIio β j)`. -/
abbrev CylDesc := List Bool × List (ℕ × List Bool × List Bool)

/-- `f : BitSeq` matches a finite Boolean initial segment `l`. -/
def matchList (f : BitSeq) (l : List Bool) : Prop :=
  ∀ i : Fin l.length, f i.1 = l[i.1]

theorem isClopen_matchList_fst (l : List Bool) :
    IsClopen {z : Z | matchList z.1 l} := by
  have h : {z : Z | matchList z.1 l} =
      ⋂ i : Fin l.length, (fun z : Z => z.1 i.1) ⁻¹' {l[i.1]} := by
    ext z; simp [matchList]
  rw [h]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {l[i.1]}).preimage ((continuous_apply i.1).comp continuous_fst)

theorem isClopen_matchList_snd1 (γ : Ω) (l : List Bool) :
    IsClopen {z : Z | matchList (z.2 γ).1 l} := by
  have h : {z : Z | matchList (z.2 γ).1 l} =
      ⋂ i : Fin l.length, (fun z : Z => (z.2 γ).1 i.1) ⁻¹' {l[i.1]} := by
    ext z; simp [matchList]
  rw [h]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {l[i.1]}).preimage
      ((continuous_apply i.1).comp (continuous_fst.comp ((continuous_apply γ).comp continuous_snd)))

theorem isClopen_matchList_snd2 (γ : Ω) (l : List Bool) :
    IsClopen {z : Z | matchList (z.2 γ).2 l} := by
  have h : {z : Z | matchList (z.2 γ).2 l} =
      ⋂ i : Fin l.length, (fun z : Z => (z.2 γ).2 i.1) ⁻¹' {l[i.1]} := by
    ext z; simp [matchList]
  rw [h]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {l[i.1]}).preimage
      ((continuous_apply i.1).comp (continuous_snd.comp ((continuous_apply γ).comp continuous_snd)))

/-- Basic clopen cylinder of `Z` associated to `(β, c)`. -/
def cylSet (β : Ω) (c : CylDesc) : Set Z :=
  {z : Z | matchList z.1 c.1 ∧
    ∀ t ∈ c.2, ⊥ < β →
      matchList (z.2 (OmegaOne.enumIio β t.1)).1 t.2.1 ∧
      matchList (z.2 (OmegaOne.enumIio β t.1)).2 t.2.2}

theorem isClopen_cylSet (β : Ω) (c : CylDesc) : IsClopen (cylSet β c) := by
  have h : cylSet β c = {z : Z | matchList z.1 c.1} ∩
      ⋂ t : {x // x ∈ c.2},
        if ⊥ < β then
          {z : Z | matchList (z.2 (OmegaOne.enumIio β t.1.1)).1 t.1.2.1} ∩
          {z : Z | matchList (z.2 (OmegaOne.enumIio β t.1.1)).2 t.1.2.2}
        else Set.univ := by
    ext z
    simp only [cylSet, mem_ofPred_eq, mem_inter_iff, mem_iInter, Subtype.forall]
    refine and_congr_right fun _ => forall₂_congr fun t ht => ?_
    by_cases hβ : ⊥ < β <;> simp [hβ]
  rw [h]
  refine (isClopen_matchList_fst c.1).inter (isClopen_iInter_of_finite fun t => ?_)
  by_cases hβ : ⊥ < β
  · simp only [hβ, ↓reduceIte]
    exact (isClopen_matchList_snd1 _ _).inter (isClopen_matchList_snd2 _ _)
  · simp only [hβ, ↓reduceIte]
    exact isClopen_univ

/-- A fixed surjection `ℕ → CylDesc`. -/
def eCyl : ℕ → CylDesc := (exists_surjective_nat CylDesc).choose

theorem eCyl_surj : Function.Surjective eCyl := (exists_surjective_nat CylDesc).choose_spec

/-- Countable clopen basis `W β k` of `ZBelow β`. -/
def W (β : Ω) (k : ℕ) : Set Z := cylSet β (eCyl k)

theorem isClopen_W (β : Ω) (k : ℕ) : IsClopen (W β k) := isClopen_cylSet β (eCyl k)

/-- A fixed surjection `ℕ → List CylDesc`. -/
def eAlg : ℕ → List CylDesc := (exists_surjective_nat (List CylDesc)).choose

theorem eAlg_surj : Function.Surjective eAlg := (exists_surjective_nat (List CylDesc)).choose_spec

/-- Finite union of basic clopen sets. -/
def algSet (β : Ω) (L : List CylDesc) : Set Z := ⋃ c ∈ L, cylSet β c

/-- Countable clopen algebra `B β m` of `ZBelow β`. -/
def B (β : Ω) (m : ℕ) : Set Z := algSet β (eAlg m)

theorem isClopen_algSet (β : Ω) (L : List CylDesc) : IsClopen (algSet β L) := by
  have h : algSet β L = ⋃ c : {x // x ∈ L}, cylSet β c.1 := by
    ext z; simp [algSet]
  rw [h]
  exact isClopen_iUnion_of_finite fun c => isClopen_cylSet β c.1

theorem isClopen_B (β : Ω) (m : ℕ) : IsClopen (B β m) := isClopen_algSet β (eAlg m)

/-- Helper: extract a matching `List Bool` for an open neighborhood in `BitSeq`. -/
private theorem exists_matchList_of_isOpen {f : BitSeq} {U : Set BitSeq}
    (hU : IsOpen U) (hf : f ∈ U) :
    ∃ l : List Bool, matchList f l ∧ {g : BitSeq | matchList g l} ⊆ U := by
  obtain ⟨s, t, ht, hsub⟩ := isOpen_pi_iff.mp hU f hf
  let n : ℕ := s.sup id + 1
  let l : List Bool := List.ofFn (fun i : Fin n => f i.1)
  refine ⟨l, fun i => by simp only [l, List.getElem_ofFn], fun g hg => hsub fun k hk => ?_⟩
  have hkn : k < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hk)
  have hgk : g k = f k := by
    have := hg ⟨k, by simpa only [l, List.length_ofFn] using hkn⟩
    simpa only [l, List.getElem_ofFn] using this
  rw [hgk]
  exact (ht k hk).2

/-- Helper: extract a pair of `List Bool` for an open neighborhood in `BitSeq × BitSeq`. -/
private theorem exists_matchList_pair_of_isOpen {p : BitSeq × BitSeq} {U : Set (BitSeq × BitSeq)}
    (hU : IsOpen U) (hp : p ∈ U) :
    ∃ l₁ l₂ : List Bool, matchList p.1 l₁ ∧ matchList p.2 l₂ ∧
      {q : BitSeq × BitSeq | matchList q.1 l₁ ∧ matchList q.2 l₂} ⊆ U := by
  obtain ⟨u, v, hu, hv, hpu, hpv, huv⟩ := isOpen_prod_iff.mp hU p.1 p.2 hp
  obtain ⟨l₁, hl₁, hsub₁⟩ := exists_matchList_of_isOpen hu hpu
  obtain ⟨l₂, hl₂, hsub₂⟩ := exists_matchList_of_isOpen hv hpv
  exact ⟨l₁, l₂, hl₁, hl₂, fun q hq => huv ⟨hsub₁ hq.1, hsub₂ hq.2⟩⟩

/-- Every open neighborhood in `Z` of a point `z ∈ ZBelow β` contains `cylSet β c ∩ ZBelow β`. -/
theorem exists_cylSet_subset {β : Ω} {z : Z} (hz : z ∈ ZBelow β) {U : Set Z}
    (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ c : CylDesc, z ∈ cylSet β c ∧ cylSet β c ∩ ZBelow β ⊆ U := by
  classical
  obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hUprod⟩ := isOpen_prod_iff.mp hU z.1 z.2 hzU
  obtain ⟨p0, hp0, hsub0⟩ := exists_matchList_of_isOpen hU₁ hz₁
  obtain ⟨F, V, hV, hsubV⟩ := isOpen_pi_iff.mp hU₂ z.2 hz₂
  let Flt : Finset Ω := F.filter (· < β)
  have hpick : ∀ γ : Flt, ∃ j : ℕ, ∃ l₁ l₂ : List Bool,
      OmegaOne.enumIio β j = γ.1 ∧
      matchList (z.2 γ.1).1 l₁ ∧ matchList (z.2 γ.1).2 l₂ ∧
      {q : BitSeq × BitSeq | matchList q.1 l₁ ∧ matchList q.2 l₂} ⊆ V γ.1 := by
    intro γ
    have hγF : γ.1 ∈ F := (Finset.mem_filter.mp γ.2).1
    have hγβ : γ.1 < β := (Finset.mem_filter.mp γ.2).2
    obtain ⟨j, hj⟩ := OmegaOne.exists_enumIio_eq hγβ
    obtain ⟨l₁, l₂, hl₁, hl₂, hsub⟩ := exists_matchList_pair_of_isOpen (hV γ.1 hγF).1 (hV γ.1 hγF).2
    exact ⟨j, l₁, l₂, hj, hl₁, hl₂, hsub⟩
  choose jj l₁ l₂ hjj hl₁ hl₂ hsubl using hpick
  let L : List (ℕ × List Bool × List Bool) :=
    Flt.attach.toList.map fun γ => (jj γ, l₁ γ, l₂ γ)
  refine ⟨(p0, L), ?_, ?_⟩
  · refine ⟨hp0, fun t ht _ => ?_⟩
    rw [List.mem_map] at ht
    obtain ⟨γ, -, rfl⟩ := ht
    rw [hjj γ]
    exact ⟨hl₁ γ, hl₂ γ⟩
  · rintro y ⟨hyc, hyB⟩
    refine hUprod ⟨hsub0 hyc.1, hsubV fun γ hγF => ?_⟩
    by_cases hγβ : γ < β
    · have hγlt : γ ∈ Flt := Finset.mem_filter.mpr ⟨hγF, hγβ⟩
      let γ' : Flt := ⟨γ, hγlt⟩
      have hmem : (jj γ', l₁ γ', l₂ γ') ∈ L :=
        List.mem_map.mpr ⟨γ', Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩
      have hβpos : ⊥ < β := bot_le.trans_lt hγβ
      have hpair := hyc.2 _ hmem hβpos
      rw [hjj γ'] at hpair
      exact hsubl γ' hpair
    · have hge : β ≤ γ := le_of_not_gt hγβ
      rw [hyB γ hge, ← hz γ hge]
      exact (hV γ hγF).2

/-- Basis property using the indexed family `W β k`. -/
theorem exists_W_subset {β : Ω} {z : Z} (hz : z ∈ ZBelow β) {U : Set Z}
    (hU : IsOpen U) (hzU : z ∈ U) :
    ∃ k : ℕ, z ∈ W β k ∧ W β k ∩ ZBelow β ⊆ U := by
  obtain ⟨c, hzc, hsub⟩ := exists_cylSet_subset hz hU hzU
  obtain ⟨k, rfl⟩ := eCyl_surj c
  exact ⟨k, hzc, hsub⟩

/-- Separation of any finite subset of `ZBelow β` by a member of the countable clopen
algebra `B β m`. -/
theorem exists_B_sep {β : Ω} (F : Finset Z) (hF : ∀ x ∈ F, x ∈ ZBelow β) (P : Z → Prop) :
    ∃ m : ℕ, ∀ x ∈ F, x ∈ B β m ↔ P x := by
  classical
  have hsep : ∀ x : F, ∃ c : CylDesc, x.1 ∈ cylSet β c ∧
      ∀ y ∈ F, y ≠ x.1 → y ∉ cylSet β c := by
    intro x
    have hU : IsOpen ((F.erase x.1 : Set Z)ᶜ) := (F.erase x.1).finite_toSet.isClosed.isOpen_compl
    have hxU : x.1 ∈ ((F.erase x.1 : Set Z)ᶜ) := by simp
    obtain ⟨c, hxc, hsub⟩ := exists_cylSet_subset (hF x.1 x.2) hU hxU
    refine ⟨c, hxc, fun y hyF hne hyc => ?_⟩
    have := hsub ⟨hyc, hF y hyF⟩
    exact this (by simp [hyF, hne])
  choose cc hcc_mem hcc_sep using hsep
  let L : List CylDesc := (F.attach.filter fun x => P x.1).toList.map cc
  obtain ⟨m, hm⟩ := eAlg_surj L
  refine ⟨m, fun x hxF => ?_⟩
  rw [B, hm, algSet]
  constructor
  · intro hx
    simp only [mem_iUnion] at hx
    obtain ⟨c, hcL, hxc⟩ := hx
    rw [List.mem_map] at hcL
    obtain ⟨y, hyL, rfl⟩ := hcL
    have hyP : P y.1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hyL)).2
    have hxy : x = y.1 := by
      by_contra hne
      exact hcc_sep y x hxF hne hxc
    exact hxy ▸ hyP
  · intro hxP
    let x' : F := ⟨x, hxF⟩
    have hxL : cc x' ∈ L :=
      List.mem_map.mpr ⟨x', Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, hxP⟩), rfl⟩
    exact mem_iUnion₂.mpr ⟨cc x', hxL, hcc_mem x'⟩

/-! ### Canonical clopen coding and transfinite layers -/

/-- Canonical code of a subset `U` of `Xβ` at layer `β`. -/
def code (Xβ : Set Z) (β : Ω) (U : Set Z) : BitSeq × BitSeq :=
  open Classical in
  (fun k => decide ((W β k ∩ Xβ).Nonempty ∧ W β k ∩ Xβ ⊆ U),
   fun k => decide (W β k ∩ Xβ ⊆ Xβ \ U))

theorem code_empty (Xβ : Set Z) (β : Ω) : code Xβ β ∅ = z0 := by
  classical
  ext k
  · simp only [code, z0, decide_eq_false_iff_not, not_and]
    intro hne hsub
    obtain ⟨x, hx⟩ := hne
    exact hsub hx
  · simp only [code, z0, sdiff_empty, decide_eq_true_eq]
    exact inter_subset_right

/-- Relative clopenness of `U ⊆ Xβ` in the `Z`-subspace topology on `Xβ`. -/
def IsRelClopen (Xβ U : Set Z) : Prop :=
  U ⊆ Xβ ∧ IsOpen ((Subtype.val : Xβ → Z) ⁻¹' U) ∧ IsClosed ((Subtype.val : Xβ → Z) ⁻¹' U)

theorem code_mem_iff {Xβ U : Set Z} {β : Ω} (hX : Xβ ⊆ ZBelow β) (hU : IsRelClopen Xβ U)
    {a : Z} (ha : a ∈ Xβ) :
    (a ∈ U ↔ ∃ k : ℕ, a ∈ W β k ∧ (code Xβ β U).1 k = true) ∧
    (a ∉ U ↔ ∃ k : ℕ, a ∈ W β k ∧ (code Xβ β U).2 k = true) := by
  classical
  constructor
  · constructor
    · intro haU
      obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp hU.2.1
      have haV : a ∈ V := by
        have : (⟨a, ha⟩ : Xβ) ∈ Subtype.val ⁻¹' V := hVU.symm ▸ haU
        exact this
      obtain ⟨k, hak, hksub⟩ := exists_W_subset (hX ha) hVo haV
      refine ⟨k, hak, ?_⟩
      simp only [code, decide_eq_true_eq]
      refine ⟨⟨a, hak, ha⟩, fun y hy => ?_⟩
      have hyV : y ∈ V := hksub ⟨hy.1, hX hy.2⟩
      have : (⟨y, hy.2⟩ : Xβ) ∈ Subtype.val ⁻¹' U := hVU ▸ hyV
      exact this
    · rintro ⟨k, hak, htk⟩
      simp only [code, decide_eq_true_eq] at htk
      exact htk.2 ⟨hak, ha⟩
  · constructor
    · intro haU
      have hOpenCompl : IsOpen ((Subtype.val : Xβ → Z) ⁻¹' (Xβ \ U)) := by
        have heq : (Subtype.val : Xβ → Z) ⁻¹' (Xβ \ U) = ((Subtype.val : Xβ → Z) ⁻¹' U)ᶜ := by
          ext ⟨y, _⟩; simp
        rw [heq]
        exact hU.2.2.isOpen_compl
      obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp hOpenCompl
      have haV : a ∈ V := by
        have : (⟨a, ha⟩ : Xβ) ∈ Subtype.val ⁻¹' V := hVU.symm ▸ ⟨ha, haU⟩
        exact this
      obtain ⟨k, hak, hksub⟩ := exists_W_subset (hX ha) hVo haV
      refine ⟨k, hak, ?_⟩
      simp only [code, decide_eq_true_eq]
      intro y hy
      have hyV : y ∈ V := hksub ⟨hy.1, hX hy.2⟩
      have : (⟨y, hy.2⟩ : Xβ) ∈ Subtype.val ⁻¹' (Xβ \ U) := hVU ▸ hyV
      exact this
    · rintro ⟨k, hak, htk⟩
      simp only [code, decide_eq_true_eq] at htk
      exact (htk ⟨hak, ha⟩).2

/-- Local finiteness of a family `(E β)_{β < α}` inside `Xlt` in the `Z`-subspace topology. -/
def IsLocallyFiniteInZ {α : Ω} (Xlt : Set Z) (E : ∀ β, β < α → Set Z) : Prop :=
  ∀ y ∈ Xlt, ∃ U : Set Z, IsOpen U ∧ y ∈ U ∧
    {p : {β : Ω // β < α} | (E p.1 p.2 ∩ U).Nonempty}.Finite

/-- One transfinite generation step: all points `z ∈ ZBelow α` built from a triple `(u, γ, E)`
with `α ≤ γ` and locally finite clopen sets `E β ⊆ prev β`. -/
def GenStep {α : Ω} (prev : ∀ β, β < α → Set Z) : Set Z :=
  let Xlt := ⋃ β, ⋃ h : β < α, prev β h
  {z : Z | ∃ (u : BitSeq) (γ : Ω) (_ : α ≤ γ) (E : ∀ β, β < α → Set Z),
    (∀ β (hβ : β < α), IsRelClopen (prev β hβ) (E β hβ)) ∧
    IsLocallyFiniteInZ Xlt E ∧
    z.1 = u ∧
    ∀ β, z.2 β =
      if hβ : β < α then
        code (prev β hβ) β ((B β (mooreColor β γ) ∩ prev β hβ) ∪ E β hβ)
      else z0}

/-- The pairwise disjoint transfinite layers `layer : Ω → Set Z`. -/
def layer : Ω → Set Z :=
  wellFounded_lt.fix fun α prev =>
    GenStep prev \ (⋃ β, ⋃ h : β < α, prev β h)

/-- Generated set at stage `α`. -/
def genLayer (α : Ω) : Set Z := GenStep (α := α) (fun β _ => layer β)

/-- Union of layers strictly below `α`. -/
def layerBelow (α : Ω) : Set Z := ⋃ β, ⋃ _ : β < α, layer β

/-- Union of layers at most `α`. -/
def layerLe (α : Ω) : Set Z := ⋃ β, ⋃ _ : β ≤ α, layer β

/-- Total underlying set `Xtot = ⋃ α, layer α ⊆ Z`. -/
def Xtot : Set Z := ⋃ α : Ω, layer α

theorem layer_eq (α : Ω) : layer α = genLayer α \ layerBelow α :=
  WellFoundedLT.fix_eq _ α

theorem layer_subset_genLayer (α : Ω) : layer α ⊆ genLayer α := by
  rw [layer_eq]; exact sdiff_subset

theorem genLayer_subset_layerLe (α : Ω) : genLayer α ⊆ layerLe α := by
  intro z hz
  by_cases hlt : z ∈ layerBelow α
  · obtain ⟨β, hβα, hβz⟩ := mem_iUnion₂.mp hlt
    exact mem_iUnion₂.mpr ⟨β, hβα.le, hβz⟩
  · exact mem_iUnion₂.mpr ⟨α, le_rfl, (layer_eq α).symm ▸ ⟨hz, hlt⟩⟩

theorem layer_disjoint {α β : Ω} (h : α ≠ β) : Disjoint (layer α) (layer β) := by
  rw [Set.disjoint_left]
  intro z hzα hzβ
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [layer_eq β] at hzβ
    exact hzβ.2 (mem_iUnion₂.mpr ⟨α, hlt, hzα⟩)
  · rw [layer_eq α] at hzα
    exact hzα.2 (mem_iUnion₂.mpr ⟨β, hgt, hzβ⟩)

theorem genLayer_subset_ZBelow (α : Ω) : genLayer α ⊆ ZBelow α := by
  rintro z ⟨_, _, _, _, _, _, _, hz2⟩ β hαβ
  rw [hz2 β, dite_eq_right_iff.mpr fun h => absurd h (not_lt.mpr hαβ)]

theorem layer_subset_ZBelow (α : Ω) : layer α ⊆ ZBelow α :=
  (layer_subset_genLayer α).trans (genLayer_subset_ZBelow α)

theorem layerBelow_subset_ZBelow (α : Ω) : layerBelow α ⊆ ZBelow α := by
  rintro z hz
  obtain ⟨β, hβα, hzβ⟩ := mem_iUnion₂.mp hz
  exact ZBelow_mono hβα.le (layer_subset_ZBelow β hzβ)

theorem layerLe_subset_ZBelow (α : Ω) : layerLe α ⊆ ZBelow (Order.succ α) := by
  rintro z hz
  obtain ⟨β, hβα, hzβ⟩ := mem_iUnion₂.mp hz
  exact ZBelow_mono (hβα.trans (Order.le_succ α)) (layer_subset_ZBelow β hzβ)

/-- Helper: `B β m ∩ layer β ∪ E` is relatively clopen in `layer β` when `E` is. -/
theorem isRelClopen_union_B {β : Ω} {m : ℕ} {E : Set Z} (hE : IsRelClopen (layer β) E) :
    IsRelClopen (layer β) ((B β m ∩ layer β) ∪ E) := by
  refine ⟨union_subset inter_subset_right hE.1, ?_, ?_⟩
  · have hopenB : IsOpen ((Subtype.val : layer β → Z) ⁻¹' (B β m ∩ layer β)) := by
      have : (Subtype.val : layer β → Z) ⁻¹' (B β m ∩ layer β) =
          (Subtype.val : layer β → Z) ⁻¹' B β m := by ext ⟨y, _⟩; simp
      rw [this]
      exact (isClopen_B β m).isOpen.preimage continuous_subtype_val
    simpa only [preimage_union] using hopenB.union hE.2.1
  · have hclosedB : IsClosed ((Subtype.val : layer β → Z) ⁻¹' (B β m ∩ layer β)) := by
      have : (Subtype.val : layer β → Z) ⁻¹' (B β m ∩ layer β) =
          (Subtype.val : layer β → Z) ⁻¹' B β m := by ext ⟨y, _⟩; simp
      rw [this]
      exact (isClopen_B β m).isClosed.preimage continuous_subtype_val
    simpa only [preimage_union] using hclosedB.union hE.2.2

/-- Every point `z ∈ Xtot` has a unique layer rank `rankZ z`. -/
def rankZ (z : Z) (hz : z ∈ Xtot) : Ω :=
  (mem_iUnion.mp hz).choose

theorem mem_layer_rankZ {z : Z} (hz : z ∈ Xtot) : z ∈ layer (rankZ z hz) :=
  (mem_iUnion.mp hz).choose_spec

theorem rankZ_eq_of_mem {z : Z} {hz : z ∈ Xtot} {α : Ω} (hα : z ∈ layer α) :
    rankZ z hz = α := by
  by_contra hne
  exact Set.disjoint_left.mp (layer_disjoint hne) (mem_layer_rankZ hz) hα

/-- Key truncation closure: if `z ∈ layer α` and `δ ≤ α`, then `truncZ δ z ∈ layerLe δ`. -/
theorem truncZ_mem_layerLe {z : Z} {α δ : Ω} (hz : z ∈ layer α) (hδα : δ ≤ α) :
    truncZ δ z ∈ layerLe δ := by
  apply genLayer_subset_layerLe δ
  obtain ⟨u, γ, hαγ, E, hEcl, hElf, hz1, hz2⟩ := layer_subset_genLayer α hz
  refine ⟨u, γ, hδα.trans hαγ, fun β hβδ => E β (hβδ.trans_le hδα),
    fun β hβδ => hEcl β (hβδ.trans_le hδα), ?_, hz1, ?_⟩
  · intro y hy
    have hyα : y ∈ layerBelow α := by
      obtain ⟨β, hβδ, hyβ⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion₂.mpr ⟨β, hβδ.trans_le hδα, hyβ⟩
    obtain ⟨U, hUo, hyU, hfin⟩ := hElf y hyα
    refine ⟨U, hUo, hyU, ?_⟩
    let emb : {β : Ω // β < δ} → {β : Ω // β < α} := fun p => ⟨p.1, p.2.trans_le hδα⟩
    have hinj : Function.Injective emb := fun p q h => Subtype.ext (congrArg (Subtype.val (p := fun β : Ω => β < α)) h)
    exact hfin.preimage hinj.injOn
  · intro β
    by_cases hβδ : β < δ
    · have hβα : β < α := hβδ.trans_le hδα
      simp only [truncZ, hβδ, ↓reduceIte, hz2 β, hβα]
    · simp only [truncZ, hβδ, ↓reduceIte, ↓reduceDIte]

/-! ### The Tsaban space `TsabanPt` and its `T3Space` topology -/

/-- A point of Tsaban's hereditarily Lindelöf non-D-space (wrapper type so its topology
is the coarser Cantor-cube topology `τX`, not the `Z`-subspace topology). -/
structure TsabanPt : Type where
  val : Z
  mem : val ∈ Xtot

theorem TsabanPt.ext_val {x y : TsabanPt} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Layer ordinal of a point `x : TsabanPt`. -/
def rank (x : TsabanPt) : Ω := rankZ x.val x.mem

theorem mem_layer_rank (x : TsabanPt) : x.val ∈ layer (rank x) := mem_layer_rankZ x.mem

theorem rank_eq_of_mem {x : TsabanPt} {α : Ω} (h : x.val ∈ layer α) : rank x = α :=
  rankZ_eq_of_mem h

/-- The membership relation `a ∈ S(x)` for `a, x : TsabanPt`. -/
def memS (a x : TsabanPt) : Prop :=
  ∃ k : ℕ, a.val ∈ W (rank a) k ∧ (x.val.2 (rank a)).1 k = true

/-- For every `x : TsabanPt` and `β : Ω`, `x.val.2 β` is `code (layer β) β U` for a
relatively clopen set `U ⊆ layer β`. -/
theorem exists_relClopen_code (x : TsabanPt) (β : Ω) :
    ∃ U : Set Z, IsRelClopen (layer β) U ∧ x.val.2 β = code (layer β) β U := by
  obtain ⟨u, γ, hαγ, E, hEcl, _, _, hx2⟩ := layer_subset_genLayer (rank x) (mem_layer_rank x)
  by_cases hβ : β < rank x
  · refine ⟨(B β (mooreColor β γ) ∩ layer β) ∪ E β hβ, isRelClopen_union_B (hEcl β hβ), ?_⟩
    rw [hx2 β, dite_eq_left hβ]
  · refine ⟨∅, ⟨empty_subset _, by simp, by simp⟩, ?_⟩
    rw [hx2 β, dite_eq_right_iff.mpr fun h => absurd h hβ, code_empty]

/-- Characterization of `¬ memS a x` via the second bit-sequence of `x.val.2 (rank a)`. -/
theorem not_memS_iff (a x : TsabanPt) :
    ¬ memS a x ↔ ∃ k : ℕ, a.val ∈ W (rank a) k ∧ (x.val.2 (rank a)).2 k = true := by
  obtain ⟨U, hU, hx2⟩ := exists_relClopen_code x (rank a)
  have hiff := code_mem_iff (layer_subset_ZBelow (rank a)) hU (mem_layer_rank a)
  rw [memS, hx2, ← hiff.1, hiff.2]

theorem not_memS_of_rank_le {a x : TsabanPt} (h : rank x ≤ rank a) : ¬ memS a x := by
  have hx0 : x.val.2 (rank a) = z0 := layer_subset_ZBelow (rank x) (mem_layer_rank x) (rank a) h
  rintro ⟨k, -, hk⟩
  rw [hx0] at hk
  simp [z0] at hk

theorem not_memS_self (a : TsabanPt) : ¬ memS a a := not_memS_of_rank_le le_rfl

/-- Unfolding `memS a x` for `rank a < rank x` using a `GenStep` witness of `x`. -/
theorem memS_iff_of_witness {x : TsabanPt} {γ : Ω}
    {E : ∀ β, β < rank x → Set Z}
    (hEcl : ∀ β (hβ : β < rank x), IsRelClopen (layer β) (E β hβ))
    (hx2 : ∀ β, x.val.2 β =
      if hβ : β < rank x then
        code (layer β) β ((B β (mooreColor β γ) ∩ layer β) ∪ E β hβ)
      else z0)
    {a : TsabanPt} (hax : rank a < rank x) :
    memS a x ↔ a.val ∈ B (rank a) (mooreColor (rank a) γ) ∨ a.val ∈ E (rank a) hax := by
  have hU := isRelClopen_union_B (m := mooreColor (rank a) γ) (hEcl (rank a) hax)
  have hiff := (code_mem_iff (layer_subset_ZBelow (rank a)) hU (mem_layer_rank a)).1
  rw [memS, hx2 (rank a), dite_eq_left hax, ← hiff]
  simp [mem_layer_rank a]

/-- Embedding of `TsabanPt` into the Cantor cube `BitSeq × (TsabanPt → Bool)`. -/
def embedX (x : TsabanPt) : BitSeq × (TsabanPt → Bool) :=
  open Classical in
  (x.val.1, fun a => decide (memS a x))

theorem embedX_injective : Function.Injective embedX := by
  classical
  intro x y hxy
  apply TsabanPt.ext_val
  refine Prod.ext (congrArg (fun p : BitSeq × (TsabanPt → Bool) => p.1) hxy) (funext fun β => ?_)
  obtain ⟨Ux, hUx, hx2⟩ := exists_relClopen_code x β
  obtain ⟨Uy, hUy, hy2⟩ := exists_relClopen_code y β
  rw [hx2, hy2]
  suffices Ux = Uy by rw [this]
  · ext z
    constructor
    · intro hz
      have hzβ : z ∈ layer β := hUx.1 hz
      let a : TsabanPt := ⟨z, mem_iUnion.mpr ⟨β, hzβ⟩⟩
      have hra : rank a = β := rank_eq_of_mem hzβ
      have h1 : memS a x := by
        rw [memS, hra, hx2]
        exact (code_mem_iff (layer_subset_ZBelow β) hUx hzβ).1.mp hz
      have h2 : memS a y := by
        have hba := congrFun (congrArg Prod.snd hxy) a
        simp only [embedX, decide_eq_decide] at hba
        exact hba.mp h1
      rw [memS, hra, hy2] at h2
      exact (code_mem_iff (layer_subset_ZBelow β) hUy hzβ).1.mpr h2
    · intro hz
      have hzβ : z ∈ layer β := hUy.1 hz
      let a : TsabanPt := ⟨z, mem_iUnion.mpr ⟨β, hzβ⟩⟩
      have hra : rank a = β := rank_eq_of_mem hzβ
      have h2 : memS a y := by
        rw [memS, hra, hy2]
        exact (code_mem_iff (layer_subset_ZBelow β) hUy hzβ).1.mp hz
      have h1 : memS a x := by
        have hba := congrFun (congrArg Prod.snd hxy) a
        simp only [embedX, decide_eq_decide] at hba
        exact hba.mpr h2
      rw [memS, hra, hx2] at h1
      exact (code_mem_iff (layer_subset_ZBelow β) hUx hzβ).1.mpr h1

/-- The `τX` topology on `TsabanPt`, induced from `embedX`. -/
instance instTopologicalSpaceTsabanPt : TopologicalSpace TsabanPt :=
  TopologicalSpace.induced embedX inferInstance

theorem isInducing_embedX : IsInducing embedX := ⟨rfl⟩

theorem isEmbedding_embedX : IsEmbedding embedX := ⟨isInducing_embedX, embedX_injective⟩

instance instT3SpaceTsabanPt : T3Space TsabanPt :=
  isEmbedding_embedX.t3Space

/-- Continuity of `TsabanPt.val` in the reverse direction: the `Z`-subspace topology on `Xtot`
is finer than `τX`. -/
theorem continuous_toTsabanPt : Continuous (fun z : Xtot => (⟨z.1, z.2⟩ : TsabanPt)) := by
  classical
  rw [isInducing_embedX.continuous_iff]
  refine Continuous.prodMk ?_ (continuous_pi fun a => ?_)
  · exact continuous_fst.comp continuous_subtype_val
  · refine continuous_discrete_rng.mpr fun b => ?_
    cases b
    · have heq : (fun z : Xtot => decide (memS a ⟨z.1, z.2⟩)) ⁻¹' {false} =
          ⋃ k : ℕ, {z : Xtot | a.val ∈ W (rank a) k ∧ (z.1.2 (rank a)).2 k = true} := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, mem_iUnion,
          mem_ofPred_eq]
        exact not_memS_iff a ⟨z.1, z.2⟩
      rw [heq]
      refine isOpen_iUnion fun k => ?_
      by_cases ha : a.val ∈ W (rank a) k
      · simp only [ha, true_and]
        have hc : Continuous (fun z : Xtot => (z.1.2 (rank a)).2 k) := by fun_prop
        exact (isOpen_discrete {true}).preimage hc
      · simp [ha]
    · have heq : (fun z : Xtot => decide (memS a ⟨z.1, z.2⟩)) ⁻¹' {true} =
          ⋃ k : ℕ, {z : Xtot | a.val ∈ W (rank a) k ∧ (z.1.2 (rank a)).1 k = true} := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_iUnion, mem_ofPred_eq]
        rfl
      rw [heq]
      refine isOpen_iUnion fun k => ?_
      by_cases ha : a.val ∈ W (rank a) k
      · simp only [ha, true_and]
        have hc : Continuous (fun z : Xtot => (z.1.2 (rank a)).1 k) := by fun_prop
        exact (isOpen_discrete {true}).preimage hc
      · simp [ha]

theorem isOpen_Z_of_isOpen_X {U : Set TsabanPt} (hU : IsOpen U) :
    IsOpen {z : Xtot | (⟨z.1, z.2⟩ : TsabanPt) ∈ U} :=
  hU.preimage continuous_toTsabanPt

/-- Every countable closed discrete subset `D` of `TsabanPt` is contained in `S(x)` for
some `x : TsabanPt`, hence `TsabanPt` is not a D-space once it is Lindelöf. -/
theorem not_D_of_lindelof (hL : LindelofSpace TsabanPt) :
    ¬ (∀ N : TsabanPt → Set TsabanPt, (∀ x, IsOpen (N x) ∧ x ∈ N x) →
        ∃ D : Set TsabanPt, IsClosed D ∧ IsDiscrete D ∧ (⋃ x ∈ D, N x) = Set.univ) := by
  classical
  intro hD
  let N : TsabanPt → Set TsabanPt := fun a => {x | ¬ memS a x}
  have hN : ∀ a, IsOpen (N a) ∧ a ∈ N a := fun a => by
    refine ⟨?_, not_memS_self a⟩
    have heq : N a = (fun x : TsabanPt => (embedX x).2 a) ⁻¹' {false} := by
      ext x; simp [N, embedX]
    rw [heq]
    exact (isOpen_discrete {false}).preimage
      ((continuous_apply a).comp (continuous_snd.comp isInducing_embedX.continuous))
  obtain ⟨D, hDc, hDd, hDcov⟩ := hD N hN
  have hDcnt : D.Countable := hDc.isLindelof.countable_of_isDiscrete hDd
  obtain ⟨α₀, hα₀⟩ := OmegaOne.bddAbove_of_countable (hDcnt.image rank)
  let α : Ω := Order.succ α₀
  have hDrank : ∀ d ∈ D, rank d < α := fun d hd =>
    (hα₀ (mem_image_of_mem rank hd)).trans_lt (Order.lt_succ α₀)
  let DZ : Set Z := TsabanPt.val '' D
  -- For every `y ∈ layerBelow α`, some `W α k` contains `y` and meets `DZ` in at most one point.
  have hDZ_sub : ∀ y ∈ layerBelow α, ∃ k : ℕ, y ∈ W α k ∧ (W α k ∩ DZ).Subsingleton := by
    intro y hy
    have hyX : y ∈ Xtot := by
      obtain ⟨β, -, hβ⟩ := mem_iUnion₂.mp hy
      exact mem_iUnion.mpr ⟨β, hβ⟩
    let p : TsabanPt := ⟨y, hyX⟩
    have hpOpen : ∃ U : Set TsabanPt, IsOpen U ∧ p ∈ U ∧ (U ∩ D).Subsingleton := by
      have hc : IsClosed (D \ {p}) := isClosed_of_subset_discrete_closed sdiff_subset hDd hDc
      refine ⟨_, hc.isOpen_compl, by simp, ?_⟩
      have hh : (D \ {p})ᶜ ∩ D ⊆ {p} := fun d hd => by
        by_contra hne
        exact hd.1 ⟨hd.2, hne⟩
      exact (subsingleton_singleton).anti hh
    obtain ⟨U, hUo, hpU, hUsub⟩ := hpOpen
    obtain ⟨V, hVo, hVU⟩ := isOpen_induced_iff.mp (isOpen_Z_of_isOpen_X hUo)
    have hyV : y ∈ V := by
      have : (⟨y, hyX⟩ : Xtot) ∈ Subtype.val ⁻¹' V := hVU.symm ▸ hpU
      exact this
    obtain ⟨k, hyk, hksub⟩ := exists_W_subset (layerBelow_subset_ZBelow α hy) hVo hyV
    refine ⟨k, hyk, ?_⟩
    rintro _ ⟨hw₁, d₁, hd₁, rfl⟩ _ ⟨hw₂, d₂, hd₂, rfl⟩
    have hd₁B : d₁.val ∈ ZBelow α := layerBelow_subset_ZBelow α
      (mem_iUnion₂.mpr ⟨rank d₁, hDrank d₁ hd₁, mem_layer_rank d₁⟩)
    have hd₂B : d₂.val ∈ ZBelow α := layerBelow_subset_ZBelow α
      (mem_iUnion₂.mpr ⟨rank d₂, hDrank d₂ hd₂, mem_layer_rank d₂⟩)
    have h1U : d₁ ∈ U := by
      have : (⟨d₁.val, d₁.mem⟩ : Xtot) ∈ Subtype.val ⁻¹' V := hksub ⟨hw₁, hd₁B⟩
      rw [hVU] at this
      exact this
    have h2U : d₂ ∈ U := by
      have : (⟨d₂.val, d₂.mem⟩ : Xtot) ∈ Subtype.val ⁻¹' V := hksub ⟨hw₂, hd₂B⟩
      rw [hVU] at this
      exact this
    exact congrArg TsabanPt.val (hUsub ⟨h1U, hd₁⟩ ⟨h2U, hd₂⟩)
  -- Disjointify the clopen cover `{W α k | (W α k ∩ DZ).Subsingleton}` of `layerBelow α`.
  let good (k : ℕ) : Prop := (W α k ∩ DZ).Subsingleton
  let P (k : ℕ) : Set Z := if good k then W α k \ ⋃ j < k, if good j then W α j else ∅ else ∅
  have hP_clopen : ∀ k, IsClopen (P k) := fun k => by
    dsimp only [P]
    split_ifs
    · refine (isClopen_W α k).diff ?_
      have heq : (⋃ j < k, if good j then W α j else ∅) =
          ⋃ j : Fin k, if good j.1 then W α j.1 else ∅ := by
        ext z; simp [Fin.exists_iff]
      rw [heq]
      exact isClopen_iUnion_of_finite fun j => by
        split_ifs
        · exact isClopen_W α j.1
        · exact isClopen_empty
    · exact isClopen_empty
  have hP_cov : ∀ y ∈ layerBelow α, ∃ k, y ∈ P k := fun y hy => by
    obtain ⟨k₀, hyk₀, hg₀⟩ := hDZ_sub y hy
    let k := Nat.find (p := fun j => good j ∧ y ∈ W α j) ⟨k₀, hg₀, hyk₀⟩
    have hk := Nat.find_spec (p := fun j => good j ∧ y ∈ W α j) ⟨k₀, hg₀, hyk₀⟩
    refine ⟨k, ?_⟩
    have hgk : good k := hk.1
    simp only [P, hgk, ↓reduceIte, Set.mem_sdiff, mem_iUnion]
    refine ⟨hk.2, fun ⟨j, hjk, hj⟩ => ?_⟩
    split_ifs at hj with hgj
    · exact Nat.find_min (p := fun j => good j ∧ y ∈ W α j) ⟨k₀, hg₀, hyk₀⟩ hjk ⟨hgj, hj⟩
    · exact hj
  have hP_disj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (P k₁) (P k₂) := fun k₁ k₂ hne => by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [P] at hy₁ hy₂
      split_ifs at hy₁ with h1
      · split_ifs at hy₂ with h2
        · exact hy₂.2 (mem_iUnion₂.mpr ⟨k₁, hlt, by simp [h1, hy₁.1]⟩)
        · exact hy₂
      · exact hy₁
    · simp only [P] at hy₁ hy₂
      split_ifs at hy₂ with h2
      · split_ifs at hy₁ with h1
        · exact hy₁.2 (mem_iUnion₂.mpr ⟨k₂, hgt, by simp [h2, hy₂.1]⟩)
        · exact hy₁
      · exact hy₂
  have hP_sub : ∀ k, (P k ∩ DZ).Subsingleton := fun k => by
    dsimp only [P]
    split_ifs with hg
    · exact hg.anti (inter_subset_inter_left _ sdiff_subset)
    · simp
  -- Define `E β` for `β < α`.
  let E (β : Ω) (_ : β < α) : Set Z :=
    ⋃ k ∈ {k : ℕ | (P k ∩ DZ ∩ layer β).Nonempty}, (P k ∩ layer β)
  have hE_clopen : ∀ β (hβ : β < α), IsRelClopen (layer β) (E β hβ) := fun β hβ => by
    refine ⟨iUnion₂_subset fun k _ => inter_subset_right, ?_, ?_⟩
    · have heq : (Subtype.val : layer β → Z) ⁻¹' E β hβ =
          ⋃ k ∈ {k : ℕ | (P k ∩ DZ ∩ layer β).Nonempty}, (Subtype.val : layer β → Z) ⁻¹' P k := by
        ext ⟨y, _⟩; simp [E]
      rw [heq]
      exact isOpen_biUnion fun k _ => (hP_clopen k).isOpen.preimage continuous_subtype_val
    · rw [← isOpen_compl_iff]
      have heq : ((Subtype.val : layer β → Z) ⁻¹' E β hβ)ᶜ =
          ⋃ k ∈ {k : ℕ | ¬ (P k ∩ DZ ∩ layer β).Nonempty}, (Subtype.val : layer β → Z) ⁻¹' P k := by
        ext ⟨y, hy⟩
        simp only [mem_compl_iff, mem_preimage, E, mem_iUnion, mem_inter_iff, hy, and_true,
          mem_ofPred_eq]
        constructor
        · intro hno
          obtain ⟨k, hyk⟩ := hP_cov y (mem_iUnion₂.mpr ⟨β, hβ, hy⟩)
          refine ⟨k, fun hne => hno ⟨k, hne, hyk⟩, hyk⟩
        · rintro ⟨k, hno, hyk⟩ ⟨k', hk', hyk'⟩
          rcases eq_or_ne k k' with rfl | hne
          · exact hno hk'
          · exact Set.disjoint_left.mp (hP_disj k k' hne) hyk hyk'
      rw [heq]
      exact isOpen_biUnion fun k _ => (hP_clopen k).isOpen.preimage continuous_subtype_val
  have hE_lf : IsLocallyFiniteInZ (layerBelow α) E := fun y hy => by
    obtain ⟨k, hyk⟩ := hP_cov y hy
    refine ⟨P k, (hP_clopen k).isOpen, hyk, ?_⟩
    refine Set.Subsingleton.finite ?_
    rintro ⟨β₁, hβ₁⟩ ⟨z₁, hz₁E, hz₁P⟩ ⟨β₂, hβ₂⟩ ⟨z₂, hz₂E, hz₂P⟩
    obtain ⟨k₁, ⟨w₁, ⟨hw₁P, hw₁D⟩, hw₁β⟩, hz₁P₁, -⟩ := mem_iUnion₂.mp hz₁E
    obtain ⟨k₂, ⟨w₂, ⟨hw₂P, hw₂D⟩, hw₂β⟩, hz₂P₂, -⟩ := mem_iUnion₂.mp hz₂E
    have hk₁ : k₁ = k := by
      by_contra hne; exact Set.disjoint_left.mp (hP_disj k₁ k hne) hz₁P₁ hz₁P
    have hk₂ : k₂ = k := by
      by_contra hne; exact Set.disjoint_left.mp (hP_disj k₂ k hne) hz₂P₂ hz₂P
    subst k₁; subst k₂
    have hw : w₁ = w₂ := hP_sub k ⟨hw₁P, hw₁D⟩ ⟨hw₂P, hw₂D⟩
    subst w₂
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (layer_disjoint hne) hw₁β hw₂β
  -- Form the point `z ∈ genLayer α ⊆ layerLe α ⊆ Xtot`.
  let z : Z :=
    (fun _ => false, fun β =>
      if hβ : β < α then
        code (layer β) β ((B β (mooreColor β α) ∩ layer β) ∪ E β hβ)
      else z0)
  have hzGen : z ∈ genLayer α :=
    ⟨fun _ => false, α, le_rfl, E, hE_clopen, hE_lf, rfl, fun _ => rfl⟩
  have hzLe : z ∈ layerLe α := genLayer_subset_layerLe α hzGen
  have hzTot : z ∈ Xtot := by
    obtain ⟨β, -, hβ⟩ := mem_iUnion₂.mp hzLe
    exact mem_iUnion.mpr ⟨β, hβ⟩
  let x : TsabanPt := ⟨z, hzTot⟩
  have hxCov : x ∈ ⋃ d ∈ D, N d := hDcov.symm ▸ mem_univ x
  obtain ⟨d, hdD, hxd⟩ := mem_iUnion₂.mp hxCov
  apply hxd
  -- Show `memS d x`!
  have hβ : rank d < α := hDrank d hdD
  have hdβ : d.val ∈ layer (rank d) := mem_layer_rank d
  have hdE : d.val ∈ E (rank d) hβ := by
    obtain ⟨k, hdk⟩ := hP_cov d.val (mem_iUnion₂.mpr ⟨rank d, hβ, hdβ⟩)
    exact mem_iUnion₂.mpr ⟨k, ⟨d.val, ⟨hdk, d, hdD, rfl⟩, hdβ⟩, hdk, hdβ⟩
  have hU := isRelClopen_union_B (m := mooreColor (rank d) α) (hE_clopen (rank d) hβ)
  have hiff := (code_mem_iff (layer_subset_ZBelow (rank d)) hU hdβ).1
  rw [memS]
  change ∃ k : ℕ, d.val ∈ W (rank d) k ∧ (z.2 (rank d)).1 k = true
  have hz2 : z.2 (rank d) =
      code (layer (rank d)) (rank d) ((B (rank d) (mooreColor (rank d) α) ∩ layer (rank d)) ∪ E (rank d) hβ) := by
    simp only [z, hβ, ↓reduceDIte]
  rw [hz2, ← hiff]
  exact Or.inr hdE

end

end Refute336HL
