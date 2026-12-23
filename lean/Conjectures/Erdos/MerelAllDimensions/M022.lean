import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M003
import Conjectures.Erdos.MerelAllDimensions.M005
import Conjectures.Erdos.MerelAllDimensions.M021

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Entropy.MethodOfTypes
section
open Real Finset Equiv MulAction
namespace Discrete
variable {α : Type*} {n : ℕ}
scoped instance : MulAction (Perm (Fin n)) (Fin n → α) := arrowAction
theorem card_image_le_of_smul [Fintype α] {β : Type*} [DecidableEq β] {τ : (Fin n → α) → β}
    (hτ : ∀ (σ : Perm (Fin n)) w, τ (σ • w) = τ w) :
    #(univ.image τ) ≤ (n + 1) ^ Fintype.card α := by
  classical
  choose w _ eq using fun b : univ.image τ ↦ mem_image.1 b.2
  let count (b a) : Fin (n + 1) := ⟨#{l | w b l = a}, Nat.lt_succ_of_le (card_finset_fin_le _)⟩
  have injective : count.Injective := fun b b' same ↦ by
    have fibres (a : α) : {l // w b l = a} ≃ {l // w b' l = a} :=
      Fintype.equivOfCardEq (by simpa [Fintype.card_subtype] using congr(($same a).val))
    let σ : Perm (Fin n) := ofFiberEquiv fibres
    have moved : σ⁻¹ • w b' = w b := funext (ofFiberEquiv_map fibres)
    rw [Subtype.ext_iff, ← eq, ← eq, ← moved, hτ]
  simpa using Fintype.card_le_of_injective count injective
abbrev rearrangements (w₀ : Fin n → α) : Set (Fin n → α) := orbit (Perm (Fin n)) w₀
namespace rearrangements
variable (w₀ : Fin n → α)
noncomputable instance [Finite α] : Fintype (rearrangements w₀) := .ofFinite _
instance : Inhabited (rearrangements w₀) := ⟨⟨w₀, mem_orbit_self w₀⟩⟩
variable {w₀} in
theorem prod_comp {M : Type*} [CommMonoid M] (w : rearrangements w₀) (f : α → M) :
    ∏ l, f (w.1 l) = ∏ l, f (w₀ l) := by
  obtain ⟨_, σ, rfl⟩ := w
  exact Equiv.prod_comp σ⁻¹ fun l ↦ f (w₀ l)
variable {w₀} in
theorem sum_comp {M : Type*} [AddCommMonoid M] (w : rearrangements w₀) (f : α → M) :
    ∑ l, f (w.1 l) = ∑ l, f (w₀ l) := by
  obtain ⟨_, σ, rfl⟩ := w
  exact Equiv.sum_comp σ⁻¹ fun l ↦ f (w₀ l)
open Classical in
theorem sum_prod_eq_card_mul [Fintype α] (a : α → ℝ) :
    ∑ w with rearrangements w = rearrangements w₀, ∏ l : Fin n, a (w l) =
      Fintype.card (rearrangements w₀) * ∏ l, a (w₀ l) :=
  calc _ = ∑ w : rearrangements w₀, ∏ l, a (w.1 l) := sum_subtype _ (by simp [orbit_eq_iff]) _
    _ = _ := by simp [prod_comp _ a]
theorem card_mul_prod_le [Fintype α] {a : α → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Fintype.card (rearrangements w₀) * ∏ l, a (w₀ l) ≤ (∑ i, a i) ^ n := by
  rw [← sum_prod_eq_card_mul, Fintype.sum_pow]
  exact sum_le_univ_sum_of_nonneg fun _ ↦ prod_nonneg fun _ _ ↦ ha _
end rearrangements
theorem sum_le_of_card_mul_prod_le [Fintype α] {a : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (n : ℕ) (w : Fin n → α), Fintype.card (rearrangements w) * ∏ l, a (w l) ≤ b ^ n) :
    ∑ i, a i ≤ b := by
  classical
  refine le_of_forall_pow_le_pow_mul_exp (c := 0) (d := Fintype.card α) hb fun (n : ℕ) _ ↦ ?_
  let types := univ.image (rearrangements : (Fin n → α) → _)
  calc (∑ i, a i) ^ n = ∑ c ∈ types, ∑ w : Fin n → α with rearrangements w = c, ∏ l, a (w l) := by
        rw [Fintype.sum_pow, sum_fiberwise_of_maps_to (by simp [types])]
    _ ≤ #(types) • b ^ n := sum_le_card_nsmul _ _ _ <| forall_mem_image.2 fun w _ ↦
        (rearrangements.sum_prod_eq_card_mul w a).trans_le (h n w)
    _ ≤ (n + 1) ^ Fintype.card α • b ^ n := by
        grw [card_image_le_of_smul orbit_smul]
    _ = _ := by simp [exp_nat_mul, exp_log n.cast_add_one_pos, mul_comm]
end Discrete
end

-- New.Seed.VertexModels.Grouping
section
open Finset Classical
section
namespace PlaneNet
end PlaneNet
open PlaneNet
variable {E D D' R : Type} [CommRing R]
theorem PlaneNet.sum_sections {S T M : Type} [Fintype S] [DecidableEq T] [AddCommMonoid M] (π : S → T)
    (K : Finset T) (f : Multiset S → M) :
    ∑ p : ∀ r : K, {s // π s = r}, f (univ.1.map (p · |>.1)) =
      ∑ L : Finset S with L.1.map π = K.1, f L.1 := by
  have inj (p : ∀ r : K, {s // π s = r}) : Function.Injective (p · |>.1) :=
    fun r r' eq => Subtype.ext (by grind)
  let range (p) : Finset S := univ.map ⟨_, inj p⟩
  have lies_over (p) : (range p).1.map π = K.1 := by
    simpa [range, (p _).2, -Multiset.attach_map_val] using K.1.attach_map_val
  have chosen (p r) : (p r).1 ∈ range p := mem_map_of_mem _ (mem_univ r)
  refine sum_nbij range (fun p _ => (mem_filter_univ _).2 (lies_over p))
    (fun p _ p' _ same => funext fun r => ?injective) (fun L hL => ?onto) fun _ _ => rfl
  case injective =>
    have injOn : Set.InjOn π (range p) := Multiset.inj_on_of_nodup_map (lies_over p ▸ K.nodup)
    exact Subtype.ext (injOn (chosen p r) (same ▸ chosen p' r) (by grind))
  case onto =>
    have image : L.1.map π = K.1 := (mem_filter.1 hL).2
    have exists_above (r : K) : ∃ s ∈ L, π s = r := Multiset.mem_map.1 (image ▸ r.2)
    choose σ mem above using exists_above
    have card_eq : #L = #K := by simpa using congr(($image).card)
    exact ⟨fun r => ⟨σ r, above r⟩, mem_univ _,
      eq_of_subset_of_card_le (forall_mem_map.2 fun r _ => mem r) (by simp [range, card_eq])⟩
section
variable {S T : Type} (part : T → Finset S) (K : Finset S)
abbrev PlaneNet.IsCoveredBy : Prop := ∀ s ∈ K, ∃ q, part q ⊆ K ∧ s ∈ part q
abbrev PlaneNet.IsPartitionedBy : Prop := ∀ s ∈ K, ∃! q, part q ⊆ K ∧ s ∈ part q
end
theorem PlaneNet.bind_filter_subset {S T : Type} [Fintype T] {part : T → Finset S} {K : Finset S}
    (once : IsPartitionedBy part K) :
    (univ.filter (part · ⊆ K)).1.bind (part · |>.1) = K.1 := by
  have apart : Set.PairwiseDisjoint (univ.filter (part · ⊆ K)) part := fun q hq q' hq' ne =>
    disjoint_left.2 fun s hs hs' => ne ((once s (by grind)).unique (by grind) (by grind))
  rw [← disjiUnion_val _ _ apart, val_inj]
  grind [ExistsUnique]
section
namespace PlaneNet.VertexModel
end PlaneNet.VertexModel
open PlaneNet.VertexModel
section
variable {Λ A : Type} [Fintype Λ] {𝒮 : VertexModel (Λ ⊕ A) D} {γ : ℕ} {x : Λ → D}
  (maps : 𝒮.FormsMaps γ)
include maps
theorem PlaneNet.VertexModel.FormsMaps.bijOn_parts {T : Type} [Fintype T]
    {part : T → Finset 𝒮.Site} {shown}
    (boundary : ∀ q, PairsUp (𝒮.lettersOf (part q).1) (shown q))
    (ne : ∀ q, (part q).Nonempty) :
    let 𝒦 := {K : Finset 𝒮.Site | 𝒮.IsConfiguration x K.1 ∧ IsCoveredBy part K}
    (∀ K ∈ 𝒦, IsPartitionedBy part K) →
      Set.BijOn (fun K => univ.filter (part · ⊆ K)) 𝒦
        {L | PairsUp (L.1.bind shown) (legLetters x)} := by
  have union (L : Finset T) : PairsUp (𝒮.lettersOf (L.1.bind (part · |>.1))) (L.1.bind shown) :=
    pairsUp_bind boundary L
  intro 𝒦 once
  have covered (L : Finset T) (hL : PairsUp (L.1.bind shown) (legLetters x)) :
      L.biUnion part ∈ 𝒦 := by
    have paired : 𝒮.IsConfiguration x _ := (union L).trans hL
    exact ⟨by rwa [biUnion_val, (maps.nodup paired).dedup], by grind⟩
  refine Set.InvOn.bijOn ⟨fun K hK => ?left, fun L hL => ?right⟩ (fun K hK => ?maps) covered
  case maps =>
    rw [Set.mem_ofPred, PairsUp, ← union, bind_filter_subset (once K hK)]
    exact hK.1
  case left =>
    ext s
    simpa using ⟨fun ⟨q, sub, hs⟩ => sub hs, hK.2 s⟩
  case right =>
    refine Finset.ext fun q => (mem_filter_univ q).trans ⟨fun sub => ?_, subset_biUnion_of_mem _⟩
    obtain ⟨s, hs⟩ := ne q
    obtain ⟨q', hq', hs'⟩ := mem_biUnion.1 (sub hs)
    rwa [(once _ (covered L hL) s (sub hs)).unique ⟨sub, hs⟩ ⟨subset_biUnion_of_mem _ hq', hs'⟩]
theorem PlaneNet.VertexModel.FormsMaps.partitionFunction_eq_of_isPartitionedBy
    {𝒬 : VertexModel (Λ ⊕ A) D} {part : 𝒬.Site → Finset 𝒮.Site}
    (boundary : ∀ q, PairsUp (𝒮.lettersOf (part q).1) (𝒬.lettersAt q))
    (ne : ∀ q, (part q).Nonempty)
    (once : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → IsPartitionedBy part K) (t : 𝒮.Site → R) :
    𝒮.partitionFunction t x = 𝒬.partitionFunction (∏ s ∈ part ·, t s) x := by
  have bij := maps.bijOn_parts boundary ne fun K hK => once K hK.1
  have covered (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : IsCoveredBy part K :=
    fun s hs => (once K hK s hs).exists
  simp only [and_iff_left_of_imp (covered _)] at bij
  refine bij.sum_filter_eq fun K hK => ?_
  rw [prod_eq_multiset_prod K, ← bind_filter_subset (once K hK), Multiset.map_bind,
    Multiset.prod_bind]
  rfl
variable {A' : Type} {𝒯 : VertexModel (Λ ⊕ A') D'} {x' : Λ → D'} (π : 𝒯.Site → 𝒮.Site)
  {f : Dart (Λ ⊕ A) × D → Dart (Λ ⊕ A') × D'}
  (injective : f.Injective) (comm : f.Semiconj flipLetter flipLetter)
  (legs : ∀ i, f ((.inl i, false), x i) = ((.inl i, false), x' i))
  (letters : ∀ u, 𝒯.lettersAt u = (𝒮.lettersAt (π u)).map f) {t : 𝒮.Site → R} {t' : 𝒯.Site → R}
include injective comm legs letters
theorem PlaneNet.VertexModel.FormsMaps.partitionFunction_eq_of_sum_fibre [DecidableEq 𝒮.Site]
    (entries : ∀ m, 𝒮.IsConfiguration x m → ∀ s ∈ m, ∑ u with π u = s, t' u = t s) :
    𝒯.partitionFunction t' x' = 𝒮.partitionFunction t x := by
  let 𝒦 := ((univ : Finset (Finset 𝒮.Site)).filter (𝒮.IsConfiguration x ·.1)).map ⟨Finset.val, Finset.val_injective⟩
  have above (L : Finset 𝒯.Site) : 𝒯.IsConfiguration x' L.1 ↔ L.1.map π ∈ 𝒦 := by
    trans 𝒮.IsConfiguration x (L.1.map π)
    · simp only [IsConfiguration, PairsUp, ← excess_map_eq_iff comm injective]
      simp [lettersOf, letters, legs, portLetters, Multiset.map_bind, Multiset.bind_map]
    · simpa [𝒦] using ⟨fun paired => ⟨⟨_, maps.nodup paired⟩, paired, rfl⟩, by grind⟩
  have expand (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) :
      ∏ s ∈ K, t s = ∑ L : Finset 𝒯.Site with L.1.map π = K.1, ∏ u ∈ L, t' u := by
    have fibre (s) (hs : s ∈ K) : t s = ∑ u : {u // π u = s}, t' u :=
      (entries _ hK s hs).symm.trans (sum_subtype _ (by simp) t')
    rw [prod_congr rfl fibre, ← prod_coe_sort K, Fintype.prod_sum]
    simpa only [Multiset.map_map] using! sum_sections π K (·.map t' |>.prod)
  simp only [partitionFunction, above, ← sum_fiberwise_eq_sum_filter, 𝒦, sum_map]
  exact sum_congr rfl fun K hK => (expand K (mem_filter.1 hK).2).symm
theorem PlaneNet.VertexModel.FormsMaps.partitionFunction_eq_of_injective (hπ : π.Injective) (same : ∀ u, t' u = t (π u))
    (dropped : ∀ m, 𝒮.IsConfiguration x m → ∀ s ∈ m, t s ≠ 0 → s ∈ Set.range π) :
    𝒯.partitionFunction t' x' = 𝒮.partitionFunction t x := by
  refine maps.partitionFunction_eq_of_sum_fibre π injective comm legs letters fun m hm s hs => ?_
  obtain zero | ne := eq_or_ne (t s) 0
  · exact (sum_eq_zero (by simp +contextual [same, zero])).trans zero.symm
  · obtain ⟨u, rfl⟩ := dropped m hm s hs ne
    simp [sum_filter, hπ.eq_iff, same]
end
variable {H : Type} [Fintype H] [Fintype D] {M : H → List (Dart E)}
variable (D M) in
noncomputable abbrev PlaneNet.VertexModel.ofShapes : VertexModel E D where
  Site := Σ h, Fin (M h).length → D
  lettersAt r := .ofFn fun i => ((M r.1).get i, r.2 i)
@[simp] theorem PlaneNet.VertexModel.darts_ofShapes (r) : (ofShapes D M).darts r = M r.1 :=
  List.map_ofFn.trans (List.ofFn_get _)
protected theorem PlaneNet.FormsDiscs.ofShapes {A : Type} {e : ℕ}
    {M : H → List (Dart (Fin (e + 1) ⊕ A))} (discs : FormsDiscs M) :
    FormsDiscs (ofShapes D M).darts :=
  discs.comp Sigma.fst darts_ofShapes
end
end
end

-- New.Seed.VertexModels.Labels
section
open Finset Circuit Classical
open Fintype (card)
namespace PlaneNet
variable {Λ A D L X : Type}
noncomputable abbrev label [Nonempty L] (w : A → L) : Λ ⊕ A → L :=
  Sum.elim (fun _ => Classical.arbitrary L) w
noncomputable abbrev labelledLegs [Nonempty L] (x : Λ → D) : Λ → D × L :=
  (x ·, Classical.arbitrary L)
namespace VertexModel
variable (𝒮 : VertexModel (Λ ⊕ A) D)
variable (X L) in
structure LabelledSite where
  site : 𝒮.Site
  siteLabel : X
  letters : ShortList (Dart (Λ ⊕ A) × D × L)
  lettersAt_eq : 𝒮.lettersAt site = letters.1.map (.map id Prod.fst)
variable {𝒮} in
theorem LabelledSite.ext  {x y : 𝒮.LabelledSite L X}
    (hp0 : x.site = y.site) (hp1 : x.siteLabel = y.siteLabel) (hp2 : x.letters = y.letters) : x = y := by
  cases x
  cases y
  cases hp0
  cases hp1
  cases hp2
  rfl
open LabelledSite
variable {𝒮} in
theorem LabelledSite.eq_of_labels_eq {u u' : 𝒮.LabelledSite L X} (site : u.site = u'.site)
    (own : u.siteLabel = u'.siteLabel)
    (edges : u.letters.map (·.2.2) = u'.letters.map (·.2.2)) : u = u' := by
  have data : 𝒮.lettersAt u.site = 𝒮.lettersAt u'.site := congrArg _ site
  rw [u.lettersAt_eq, u'.lettersAt_eq] at data
  refine LabelledSite.ext site own (Subtype.ext ?_)
  simp_all [ShortList.map, List.ext_getElem_iff, Prod.ext_iff]
section
variable [Fintype L] [Fintype X]
noncomputable instance : Fintype (𝒮.LabelledSite L X) :=
  .ofInjective (fun u => (u.site, u.siteLabel, u.letters.map (·.2.2))) fun _ _ eq =>
    eq_of_labels_eq congr($eq.1) congr($eq.2.1) congr($eq.2.2)
variable (X L) in
noncomputable abbrev labelled : VertexModel (Λ ⊕ A) (D × L) where
  Site := 𝒮.LabelledSite L X
  lettersAt u := u.letters
variable {𝒮}
theorem darts_labelled (u : (𝒮.labelled L X).Site) : darts _ u = 𝒮.darts u.site := by
  simp [darts, u.lettersAt_eq]
variable [Fintype Λ]
theorem IsConfiguration.map_site {x m} (hm : (𝒮.labelled L X).IsConfiguration x m) :
    𝒮.IsConfiguration (Prod.fst ∘ x) (m.map site) :=
  excess_bind_map_eq (.map id Prod.fst) (fun _ => rfl) (fun u => congrArg _ u.lettersAt_eq)
    (Multiset.map_map ..) hm
theorem FormsMaps.labelled {γ : ℕ} (maps : 𝒮.FormsMaps γ) : (𝒮.labelled L X).FormsMaps γ where
  ne_nil u := darts_labelled u ▸ maps.ne_nil u.site
  isMap hm := by simpa [darts_labelled] using maps.isMap hm.map_site
end
variable [Nonempty L] {𝒮} {x : Λ → D} {K : Finset 𝒮.Site}
section
variable (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4) (y : K → X) (w : A → L)
noncomputable def labelling : K ↪ 𝒮.LabelledSite L X where
  toFun v :=
    { site := v
      siteLabel := y v
      letters := .map (fun (d, a) => (d, a, label w d.1)) ⟨_, deg v⟩
      lettersAt_eq := by simp [ShortList.map, Function.comp_def] }
  inj' _ _ eq := Subtype.ext congr(($eq).site)
theorem map_site_labelling : (univ.map (labelling deg y w)).1.map site = K.1 :=
  (Multiset.map_map ..).trans K.1.attach_map_val
variable {w} in
theorem labelling_congr {w' : A → L} (same : ∀ (v : K) a b, (.inr a, b) ∈ 𝒮.darts v → w a = w' a) :
    labelling deg y w = labelling deg y w' := by
  ext1 v
  refine LabelledSite.ext rfl rfl (Subtype.ext (List.map_congr_left ?_))
  rintro ⟨⟨i | a, b⟩, _⟩ mem
  · rfl
  · simp [same v a b (List.mem_map_of_mem mem)]
end
variable [Fintype Λ] [Fintype L] [Fintype X] (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)
theorem IsConfiguration.map_labelling (hK : 𝒮.IsConfiguration x K.1) (y : K → X) (w : A → L) :
    (𝒮.labelled L X).IsConfiguration (labelledLegs x) (univ.map (labelling deg y w)).1 := by
  rw [IsConfiguration, PairsUp, lettersOf, ← Multiset.attach_bind_coe] at hK
  exact excess_bind_map_eq (fun (d, a) => (d, a, label w d.1)) (fun _ => rfl) (fun _ => rfl)
    (Multiset.map_map ..) hK
variable [Nonempty Λ] {γ : ℕ} (maps : 𝒮.FormsMaps γ)
include maps
theorem exists_map_labelling_eq {J : Finset _}
    (hJ : (𝒮.labelled L X).IsConfiguration (labelledLegs x) J.1) :
    ∃ K : Finset _, 𝒮.IsConfiguration x K.1 ∧ ∃ (y : K → X) (w : A → L),
      univ.map (labelling deg y w) = J := by
  have paired : 𝒮.IsConfiguration x (J.1.map site) := hJ.map_site
  let K : Finset 𝒮.Site := ⟨_, maps.nodup paired⟩
  choose g mem hg using fun v : K => Multiset.mem_map.1 v.2
  obtain ⟨η, inside, outside⟩ := hJ.exists_edge_data (maps.labelled.nodup_dartsOf hJ)
  let w (a) := (η (.inr a)).2
  have labels : ∀ e, label w e = (η e).2 := by simp [w, outside]
  have data (v) : ∀ c ∈ (g v).letters.1, c.2 = η c.1.1 := inside (g v) (mem v)
  have same (v) : g v = labelling deg (siteLabel ∘ g) w v :=
    eq_of_labels_eq (hg v) rfl <| by
      simp +contextual [labelling, ShortList.map, ← hg, lettersAt_eq, labels, ← data v]
  have subset : univ.map (labelling deg (siteLabel ∘ g) w) ⊆ J :=
    forall_mem_map.2 fun v _ => same v ▸ mem v
  exact ⟨K, paired, _, w, eq_of_subset_of_card_le subset (by simp [K])⟩
theorem FormsMaps.bijOn_labelling {Θ : _ → Prop} {y : ∀ K : Finset 𝒮.Site, K → X}
    {w : Finset 𝒮.Site → A → L}
    (passes : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → Θ (univ.map (labelling deg (y K) (w K))))
    (unique : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → ∀ y' w',
      Θ (univ.map (labelling deg y' w')) → labelling deg y' w' = labelling deg (y K) (w K)) :
    Set.BijOn (fun K => univ.map (labelling deg (y K) (w K))) {K | 𝒮.IsConfiguration x K.1}
      {J | (𝒮.labelled L X).IsConfiguration (labelledLegs x) J.1 ∧ Θ J} := by
  refine ⟨fun K hK => ?maps, fun K _ K' _ same => ?injective, fun J ⟨hJ, valid⟩ => ?onto⟩
  case maps => exact ⟨IsConfiguration.map_labelling deg hK .., passes K hK⟩
  case injective => simpa only [map_site_labelling, val_inj] using congr(($same).1.map site)
  case onto =>
    obtain ⟨K, hK, y', w', rfl⟩ := exists_map_labelling_eq deg maps hJ
    exact ⟨K, hK, by rw [unique K hK y' w' valid]⟩
end VertexModel
end PlaneNet
end

-- New.Seed.VertexModels.Gluing
section
open Finset Classical
namespace PlaneNet
variable {J N I : Type} [AddCommGroup J] {ρ w e γ : ℕ}
abbrev NodeBit (ρ w : ℕ) := Fin ρ ⊕ (Fin ρ × Fin w) × Bool
variable {δ : Fin ρ → J} {ε : Fin (e + 1) ≃ NodeBit ρ w} {number : Fin ρ × Fin w ⊕ I ↪ N}
variable (δ) in
def nodeDart (wire : Fin ρ × Fin w → N) (j : J) : NodeBit ρ w → Dart (J × Fin ρ ⊕ J × N)
  | .inl r => (.inl (j, r), false)
  | .inr (a, b) => (.inr (j + if b then δ a.1 else 0, wire a), b)
variable (δ) in
structure AgreesOnWires (x : J × Fin ρ → Bool) (u : J → NodeBit ρ w → Bool) : Prop where
  own (j r) : u j (.inl r) = x (j, r)
  received (j a) : u j (.inr (a, true)) = u (j + δ a.1) (.inr (a, false))
variable (δ ε number) in
def glue (j : J) : Dart (Fin (e + 1) ⊕ I) → Dart (J × Fin ρ ⊕ J × N) :=
  graft (nodeDart δ (number ∘ .inl) j ∘ ε) fun a => .inr (j, number (.inr a))
theorem semiconj_glue (j) : (glue δ ε number j).Semiconj Dart.flip Dart.flip :=
  semiconj_graft _ _
theorem eq_or_wire_of_glue_eq {j j' d d'} (same : glue δ ε number j d = glue δ ε number j' d') :
    j = j' ∧ d = d' ∨ ∃ i i' b, d = (.inl i, b) ∧ d' = (.inl i', !b) ∧ (ε i).isRight := by
  have apart (j i b j' a) : (glue δ ε number j (.inl i, b)).1 ≠ .inr (j', number (.inr a)) := by
    cases h : ε i <;> simp [glue, nodeDart, h]
  obtain ⟨⟨i | a, b⟩, i' | a', b'⟩ := d, d'
  case inl.inr => exact absurd congr($same.1) (apart _ _ _ _ _)
  case inr.inl => exact absurd congr($same.1).symm (apart _ _ _ _ _)
  case inr.inr => simp_all [glue, graft]
  let dart := nodeDart δ (number ∘ .inl)
  obtain rfl | rfl := Bool.eq_or_eq_not b' b
  ·
    have eq : dart j (ε i) = dart j' (ε i') := by simpa [glue, graft, Prod.ext_iff] using same
    have tells (c c') : dart j c = dart j' c' → j = j' ∧ c = c' := by
      obtain ⟨_ | _, _ | _⟩ := c, c' <;> grind [nodeDart, number.injective.eq_iff]
    exact .inl (by simpa using tells _ _ eq)
  ·
    have eq : dart j (ε i) = (dart j' (ε i')).flip := by
      cases b <;> simpa [glue, graft, Prod.ext_iff, Dart.flip] using same
    have wire (c c') : dart j c = (dart j' c').flip → c.isRight := by
      obtain ⟨_ | _, _ | _⟩ := c, c' <;> simp [dart, nodeDart, Dart.flip]
    exact .inr ⟨i, i', b, rfl, rfl, wire _ _ eq⟩
variable [Fintype J]
namespace VertexModel
variable {D R : Type} [CommRing R] {bit : Bool ↪ D} {𝒟 : VertexModel (Fin (e + 1) ⊕ I) D}
variable (bit) in
def HasLegDataIn (s : 𝒟.Site) : Prop :=
  ∀ i a, ((.inl i, false), a) ∈ 𝒟.lettersAt s → a ∈ Set.range bit
variable (δ ε number 𝒟) in
noncomputable abbrev glued : VertexModel (J × Fin ρ ⊕ J × N) D where
  Site := Σ _ : J, 𝒟.Site
  lettersAt s := (𝒟.lettersAt s.2).map (.map (glue δ ε number s.1) id)
theorem darts_glued (s) : (glued δ ε number 𝒟).darts s =
    (𝒟.darts s.2).map (glue δ ε number s.1) := by
  simp [darts]
variable {φ : J → Multiset 𝒟.Site}
theorem dartsOf_glued : dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts) =
    (univ.1.sigma fun j => dartsOf ((φ j).map 𝒟.darts)).map fun p => glue δ ε number p.1 p.2 := by
  simp [Multiset.sigma, Multiset.bind_map, Multiset.bind_assoc, Multiset.map_bind, darts_glued,
    Function.comp_def]
theorem nodup_dartsOf_glued (disc : ∀ j, IsDisc ((φ j).map 𝒟.darts)) :
    (dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts)).Nodup := by
  have outer (j i) : (.inl i, true) ∉ dartsOf ((φ j).map 𝒟.darts) :=
    (disc j).flip_notMem (List.mem_ofFn.2 ⟨i, rfl⟩)
  rw [dartsOf_glued]
  refine (univ.nodup.sigma fun j => (disc j).nodup).map_on fun ⟨j, d⟩ hd ⟨j', d'⟩ hd' same => ?_
  obtain ⟨rfl, rfl⟩ | ⟨i, i', b, rfl, rfl, -⟩ := eq_or_wire_of_glue_eq same
  · rfl
  ·
    cases b <;> grind [Multiset.mem_sigma]
theorem IsConfiguration.isDisc_at_node {x}
    (hφ : (glued δ ε number 𝒟).IsConfiguration x (univ.1.sigma φ))
    (input : (ε 0).isLeft) (discs : FormsDiscs 𝒟.darts) (j) :
    IsDisc ((φ j).map 𝒟.darts) := by
  obtain ⟨r, input⟩ : ∃ r, ε 0 = .inl r := Sum.isLeft_iff.1 input
  let here := dartsOf ((φ j).map 𝒟.darts)
  let all := dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts)
  have count (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      here.count d = all.count (glue δ ε number j d) := by
    have only (p : Σ _, _) : glue δ ε number j d = glue δ ε number p.1 p.2 ↔ ⟨j, d⟩ = p := by
      grind [eq_or_wire_of_glue_eq]
    simp only [all, dartsOf_glued, Multiset.count_map, only]
    simp [here, ← Multiset.count_eq_card_filter_eq, Multiset.count_sigma]
  have same (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      excess Dart.flip here d = excess Dart.flip all (glue δ ε number j d) := by
    rw [excess_flip, excess_flip, count d hd, count d.flip hd, semiconj_glue]
  refine discs _ (closesInside_of_eq_one
    (fun a b => (same _ (by simp)).trans ?_) ((same _ (by simp)).trans ?_))
  · exact hφ.excess_inr_and_inl.1 _ b
  · simpa [glue, graft, input, nodeDart] using hφ.excess_inr_and_inl.2 (j, r)
variable {x : J × Fin ρ → Bool}
theorem isConfiguration_glued {u} (agrees : AgreesOnWires δ x u)
    (hφ : ∀ j, 𝒟.IsConfiguration (bit ∘ u j ∘ ε) (φ j)) :
    (glued δ ε number 𝒟).IsConfiguration (bit ∘ x) (univ.1.sigma φ) := by
  let letter (j c) := (nodeDart δ (number ∘ .inl) j c, bit (u j c))
  have node (j) : PairsUp ((glued δ ε number 𝒟).lettersOf ((φ j).map (⟨j, ·⟩)))
      (univ.1.map fun i => letter j (ε i)) := by
    let f : _ × D → _ := Prod.map (glue δ ε number j) id
    have comm : f.Semiconj flipLetter flipLetter := fun c => Prod.ext (semiconj_glue j c.1) rfl
    have ends : (legLetters (bit ∘ u j ∘ ε)).map f = univ.1.map fun i => letter j (ε i) := by
      simp [portLetters, letter, f, glue, graft, Prod.map, -Fin.univ_val_map]
    exact excess_bind_map_eq f comm (fun _ => rfl) ends (hφ j)
  have wire (a) : ∑ j, excess flipLetter {letter j (.inr (a, true))} =
      ∑ j, -excess flipLetter {letter j (.inr (a, false))} :=
    Fintype.sum_equiv (.addRight (δ a.1)) _ _ fun j => by
      simp [← excess_map_self flipLetter_flipLetter, letter, nodeDart, agrees.received, Dart.flip]
  refine (pairsUp_bind node univ).trans ?_
  simp only [portLetters, ← Multiset.bind_singleton]
  calc excess flipLetter (∑ j, ∑ i, {letter j (ε i)})
    _ = ∑ c, ∑ j, excess flipLetter {letter j c} := by
        simp only [map_sum, ← ε.sum_comp, sum_comm (γ := J)]
    _ = ∑ r, ∑ j, excess flipLetter {letter j (.inl r)} := by
        simp [Fintype.sum_prod_type (α₂ := Bool), wire]
    _ = excess flipLetter (∑ l, {((.inl l, false), bit (x l))}) := by
        simp [Fintype.sum_prod_type_right, letter, nodeDart, agrees.own]
variable (input : (ε 0).isLeft) (discs : FormsDiscs 𝒟.darts)
include input discs
theorem formsMaps_glued {legs : List _}
    (genus : GenusLE (univ.1.map fun j => .ofFn (nodeDart δ (number ∘ .inl) j ∘ ε))
      (legs.map (.inl ·, false)) γ) :
    (glued δ ε number 𝒟).FormsMaps γ := by
  refine ⟨fun s => by simpa [darts_glued] using discs.ne_nil s.2, fun {x m} hm => ?_⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, m = univ.1.sigma φ := by
    refine ⟨fun j => ∑ s, m.count ⟨j, s⟩ • {s}, Multiset.ext.2 fun ⟨j, s⟩ => ?_⟩
    simp [Multiset.count_sigma, Multiset.count_sum', Multiset.count_singleton]
  have disc (j) : IsDisc ((φ j).map 𝒟.darts) := hm.isDisc_at_node input discs j
  refine ⟨legs.map (.inl ·, false),
    GenusLE.isMapOfGenus ?_ (nodup_dartsOf_glued disc) (by simp [Dart.flip])⟩
  rw [Multiset.sigma, Multiset.map_bind]
  refine genus.bind fun j => ?_
  simpa [Function.comp_def, darts_glued, glue] using
    (disc j).genusLE.map (semiconj_glue (δ := δ) (ε := ε) (number := number) j)
variable (legData : ∀ s : 𝒟.Site, HasLegDataIn bit s)
include legData
theorem exists_agreesOnWires
    (hφ : (glued δ ε number 𝒟).IsConfiguration (bit ∘ x) (univ.1.sigma φ)) :
    ∃ u, AgreesOnWires δ x u ∧ ∀ j, 𝒟.IsConfiguration (bit ∘ u j ∘ ε) (φ j) := by
  have disc (j) : IsDisc ((φ j).map 𝒟.darts) := hφ.isDisc_at_node input discs j
  have := Nonempty.intro ((0 : J), (ε 0).getLeft input)
  obtain ⟨η, inside, outside⟩ := hφ.exists_edge_data (nodup_dartsOf_glued disc)
  let datum (j a) := η (glue δ ε number j (a, false)).1
  have data (j) : 𝒟.HasEdgeData (.inl ·, false) (datum j ∘ .inl) (φ j) := by
    refine ⟨datum j, fun s hs c hc => ?_, fun _ => rfl⟩
    calc c.2 = η (glue δ ε number j c.1).1 :=
          inside ⟨j, s⟩ (by simpa [Multiset.mem_sigma]) _ (List.mem_map_of_mem hc)
      _ = _ := congrArg η (by simp only [glue, fst_graft])
  have paired (j) : 𝒟.IsConfiguration (datum j ∘ .inl) (φ j) :=
    ((data j).hasBoundary (disc j).toIsCombinatorialMap).excess_eq flipLetter_flipLetter
  have bits (j c) : η (nodeDart δ (number ∘ .inl) j c).1 ∈ Set.range bit := by
    obtain ⟨i, rfl⟩ := ε.surjective c
    obtain ⟨s, -, shown⟩ := (paired j).exists_mem_lettersAt_leg i
    exact legData s i _ shown
  choose u hu using bits
  have agrees : AgreesOnWires δ x u :=
    { own j r := bit.injective ((hu ..).trans (outside _))
      received j a := bit.injective (by simp [hu, nodeDart]) }
  have legs (j) : bit ∘ u j ∘ ε = datum j ∘ .inl := funext fun i => hu j (ε i)
  exact ⟨u, agrees, fun j => legs j ▸ paired j⟩
theorem partitionFunction_glued (t : 𝒟.Site → R) :
    (glued δ ε number 𝒟).partitionFunction (t ·.2) (bit ∘ x) =
      ∑ u with AgreesOnWires δ x u, ∏ j, 𝒟.partitionFunction t (bit ∘ u j ∘ ε) := by
  simp only [partitionFunction, prod_univ_sum, sum_sigma']
  refine .symm (sum_bij (fun p _ => univ.sigma p.2) ?maps ?injective ?onto ?terms) <;>
    simp only [mem_sigma, Fintype.mem_piFinset, mem_filter_univ, Sigma.forall, and_imp]
  case terms => simp [prod_sigma]
  case maps => exact fun u φ => isConfiguration_glued
  case onto =>
    intro K hK
    obtain ⟨φ, rfl⟩ : ∃ φ, univ.sigma φ = K := ⟨_, sigma_preimage_mk_of_subset K (subset_univ _)⟩
    obtain ⟨u, hu⟩ := exists_agreesOnWires input discs legData hK
    exact ⟨⟨u, φ⟩, hu, rfl⟩
  rintro u φ - hφ u' φ' - hφ' same
  obtain rfl : φ = φ' := funext fun j => Finset.ext fun s => by simpa using congr(⟨j, s⟩ ∈ $same)
  refine congrArg (Sigma.mk · φ) (funext fun j => funext (ε.surjective.forall.2 fun i => ?_))
  obtain ⟨s, hs, shown⟩ := (hφ j).exists_mem_lettersAt_leg i
  exact bit.injective (discs.formsMaps.eq_of_mem_lettersAt_leg (hφ' j) hs shown)
end VertexModel
end PlaneNet
end

-- Lib.Circuit.NextFit
section
open Finset
section
namespace Circuit
end Circuit
open Circuit
variable {T : Type} {r : T → T → Prop} {w : T → ℕ} {a c n : ℕ} {l l' s s' : List T}
variable (r w c) in
structure Circuit.IsBlock (l : List T) (next : Option T) : Prop where
  pos : ∀ u ∈ l, 0 < w u
  increasing : l.Pairwise r
  before : ∀ u ∈ l, ∀ v ∈ next, r u v
  fits : (l.map w).sum ≤ c
  full : ∀ v ∈ next, c < (l.map w).sum + w v
variable (r w c) in
theorem Circuit.isBlock_iff (l : List T) (next : Option T) :
    IsBlock r w c l next ↔
    (∀ u ∈ l, 0 < w u) ∧
    (l.Pairwise r) ∧
    (∀ u ∈ l, ∀ v ∈ next, r u v) ∧
    ((l.map w).sum ≤ c) ∧
    (∀ v ∈ next, c < (l.map w).sum + w v) := by
  constructor
  · rintro ⟨hf0, hf1, hf2, hf3, hf4⟩
    exact ⟨hf0, hf1, hf2, hf3, hf4⟩
  · rintro ⟨hf0, hf1, hf2, hf3, hf4⟩
    exact ⟨hf0, hf1, hf2, hf3, hf4⟩
theorem Circuit.exists_isBlock (c) (sorted : s.Pairwise r) (pos : ∀ u ∈ s, 0 < w u) :
    ∃ l s', l ++ s' = s ∧ IsBlock r w c l s'.head? := by
  induction s generalizing c with
  | nil => exact ⟨[], [], rfl, by simp [isBlock_iff]⟩
  | cons u s ih =>
    obtain heavy | light := lt_or_ge c (w u)
    · exact ⟨[], u :: s, rfl, by simpa [isBlock_iff]⟩
    obtain ⟨l, s', rfl, block⟩ := ih (c - w u) sorted.of_cons (by grind)
    exact ⟨u :: l, s', rfl, by grind [isBlock_iff, List.mem_of_mem_head?]⟩
theorem Circuit.IsBlock.eq (h : IsBlock r w c l s.head?) (h' : IsBlock r w c l' s'.head?)
    (eq : l ++ s = l' ++ s') : l = l' := by
  obtain ⟨extra, rfl, rfl⟩ | ⟨extra, rfl, rfl⟩ := List.append_eq_append_iff.1 eq <;>
    cases extra <;> grind [isBlock_iff]
variable (r w c) in
def Circuit.IsCut : List (List T) → Prop
  | [] => True
  | l :: L => IsBlock r w c l L.flatten.head? ∧ IsCut L
variable {L L' : List (List T)}
theorem Circuit.IsCut.isChain (h : IsCut r w c L) : L.flatten.IsChain r := by
  induction L with
  | nil => exact .nil
  | cons l L ih =>
    exact h.1.increasing.isChain.append (ih h.2)
      fun u last => h.1.before u (List.mem_of_mem_getLast? last)
theorem Circuit.IsCut.pos (h : IsCut r w c L) : ∀ u ∈ L.flatten, 0 < w u := by
  induction L with
  | nil => simp
  | cons l L ih => exact List.forall_mem_append.2 ⟨h.1.pos, ih h.2⟩
theorem Circuit.IsCut.eq (h : IsCut r w c L) (h' : IsCut r w c L') (length : L.length = L'.length)
    (eq : L.flatten = L'.flatten) : L = L' := by
  induction L generalizing L' with
  | nil => exact (List.eq_nil_of_length_eq_zero length.symm).symm
  | cons l L ih =>
    obtain ⟨l', L', rfl⟩ := List.exists_cons_of_length_eq_add_one length.symm
    obtain rfl : l = l' := h.1.eq h'.1 eq
    rw [ih h.2 h'.2 (Nat.succ_injective length) (List.append_cancel_left eq)]
theorem Circuit.isCut_iff [NeZero n] (light : ∀ u, w u ≤ c) {ω : Fin n → List T} :
    IsCut r w c (.ofFn ω) ↔ ∀ j,
      IsBlock r w c (ω j) (if j + 1 = 0 then none else (ω (j + 1)).head?) := by
  have head : ∀ {L}, IsCut r w c L → L.flatten.head? = L.head?.bind List.head?
    | [], _ | (_ :: _) :: _, _ => rfl
    | [] :: _, cut => Option.eq_none_iff_forall_not_mem.2 fun v next =>
        (light v).not_gt (by simpa using cut.1.full v next)
  have neighbours {n} (ω : Fin (n + 1) → List T) : IsCut r w c (.ofFn ω) ↔
      (∀ j : Fin n, IsBlock r w c (ω j.castSucc) (ω j.succ).head?) ∧
        IsBlock r w c (ω (.last n)) none := by
    induction n with
    | zero => simp [IsCut]
    | succ n ih =>
      rw [List.ofFn_succ, IsCut, and_congr_left fun cut => by rw [head cut], ih,
        Fin.forall_fin_succ, and_assoc, List.ofFn_succ]
      rfl
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [neighbours]
  simp [Fin.forall_fin_succ']
theorem Circuit.exists_isCut (light : ∀ u, w u ≤ a) (sorted : s.Pairwise r) (pos : ∀ u ∈ s, 0 < w u)
    (small : (s.map w).sum ≤ n * a) : ∃ ω : Fin n → ShortList T (2 * a),
      IsCut r w (2 * a) (.ofFn (ω ·)) ∧ (List.ofFn fun j => (ω j).1).flatten = s := by
  induction n generalizing s with
  | zero =>
    obtain rfl : s = [] := by cases s <;> grind
    simp [IsCut]
  | succ n ih =>
    obtain ⟨l, s, rfl, block⟩ := exists_isBlock (2 * a) sorted pos
    have short : l.length ≤ 2 * a := by
      grw [← block.fits, ← List.length_le_sum_of_one_le _ (by grind), List.length_map]
    have left : (s.map w).sum ≤ n * a := by
      obtain _ | ⟨v, s⟩ := s
      · simp
      · grind [block.full v rfl, light v]
    obtain ⟨ω, cut, rfl⟩ := ih (by grind) (by grind) left
    exact ⟨Fin.cons ⟨l, short⟩ ω, by simp [IsCut, block, cut]⟩
variable [IsStrictOrder T r]
theorem IsChain.exists_list {M : Finset T} (chain : IsChain r (M : Set T)) :
    ∃ s : List T, s.Pairwise r ∧ (s : Multiset T) = M.1 := by
  classical
  let := partialOrderOfSO r
  let := chain.linearOrder
  refine ⟨_, M.attach.sortedLT_sort.pairwise.map Subtype.val fun _ _ => id, ?_⟩
  rw [← Multiset.map_coe, sort_eq, attach_val, Multiset.attach_map_val]
open Classical in
theorem Circuit.sum_isCut [Fintype T] {A : Type} [AddCommMonoid A] (light : ∀ u, w u ≤ a)
    (f : Multiset T → A)
    (small : ∀ M : Finset T, IsChain r (SetLike.coe M) → (∀ u ∈ M, 0 < w u) →
      f M.1 ≠ 0 → ∑ u ∈ M, w u ≤ n * a) :
    ∑ ω : Fin n → ShortList T (2 * a) with IsCut r w (2 * a) (.ofFn (ω ·)), f (∑ j, (ω j).1) =
      ∑ M : Finset T with IsChain r (SetLike.coe M) ∧ ∀ u ∈ M, 0 < w u, f M.1 := by
  let list (ω : Fin n → ShortList T (2 * a)) := (List.ofFn fun j => (ω j).1).flatten
  have union (ω) : ∑ j, ((ω j).1 : Multiset T) = list ω := by
    simp [list, ← Multiset.coe_join, Multiset.join, List.sum_ofFn]
  simp only [union]
  refine sum_bij_ne_zero
    (fun ω cut _ => ⟨list ω, ((mem_filter_univ ω).1 cut).isChain.pairwise.nodup⟩)
    ?chain ?injective ?onto fun _ _ _ => rfl <;> simp only [mem_filter_univ]
  case chain => exact fun ω cut _ => ⟨cut.isChain.isChain_setOfPred_mem, cut.pos⟩
  case injective =>
    intro ω cut _ ω' cut' _ eq
    have same : list ω = list ω' :=
      cut.isChain.pairwise.eq_of_mem_iff cut'.isChain.pairwise (Finset.ext_iff.1 eq)
    exact Subtype.val_injective.comp_left (List.ofFn_injective (cut.eq cut' (by simp) same))
  case onto =>
    rintro ⟨_, nodup⟩ ⟨chain, pos⟩ ne
    have total := small _ chain pos ne
    obtain ⟨s, sorted, rfl⟩ := chain.exists_list
    obtain ⟨ω, cut, rfl⟩ := exists_isCut light sorted pos total
    exact ⟨ω, cut, ne, rfl⟩
end
end

-- Lib.Lie.ShortGrading.Basic
section
open Module
open LieAlgebra (ad)
noncomputable section
namespace Cocharacter
variable {L L' : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L'] [LieAlgebra ℂ L']
  {o μ a b Z : L} {U : Submodule ℂ L}
def IsShort (μ : L) : Prop := ∀ a : L, ⁅μ, ⁅μ, ⁅μ, a⁆⁆⁆ = ⁅μ, a⁆
def filtrationZero (μ : L) : Submodule ℂ L := LinearMap.range (ad ℂ L μ + 1)
def tangent (μ : L) : Submodule ℂ L := LinearMap.ker (ad ℂ L μ + 1)
def tangentProj (μ : L) : End ℂ L := (2⁻¹ : ℂ) • (ad ℂ L μ ^ 2 - ad ℂ L μ)
def harishChandraCoord (o μ : L) : L :=
  Ring.inverse (ad ℂ L o + 1 + tangentProj μ) (-tangentProj μ o)
theorem mem_tangent_iff : a ∈ tangent μ ↔ ⁅μ, a⁆ = -a := by
  simp [tangent, add_eq_zero_iff_eq_neg]
theorem mem_tangent_neg_iff : a ∈ tangent (-μ) ↔ ⁅μ, a⁆ = a := by
  rw [mem_tangent_iff, neg_lie, neg_inj]
theorem lie_add_mem_filtrationZero (μ a : L) : ⁅μ, a⁆ + a ∈ filtrationZero μ := ⟨a, rfl⟩
theorem self_mem_filtrationZero (μ : L) : μ ∈ filtrationZero μ := by
  simpa using lie_add_mem_filtrationZero μ μ
theorem lie_lie_of_mem_tangent (hZ : Z ∈ tangent μ) (b : L) :
    ⁅μ, ⁅Z, b⁆⁆ = ⁅Z, ⁅μ, b⁆⁆ - ⁅Z, b⁆ := by
  rw [leibniz_lie, mem_tangent_iff.1 hZ, neg_lie, neg_add_eq_sub]
theorem tangentProj_apply (μ a : L) : tangentProj μ a = (2⁻¹ : ℂ) • (⁅μ, ⁅μ, a⁆⁆ - ⁅μ, a⁆) := rfl
@[simp] theorem harishChandraCoord_self (μ : L) : harishChandraCoord μ μ = 0 := by
  simp [harishChandraCoord, tangentProj_apply]
theorem tangentProj_of_mem_tangent (ha : a ∈ tangent μ) : tangentProj μ a = a := by
  simp only [tangentProj_apply, mem_tangent_iff.1 ha, lie_neg]
  module
theorem tangentProj_mem_of_mem_normalizer (stable : μ ∈ U.normalizer) (ha : a ∈ U) :
    tangentProj μ a ∈ U :=
  U.smul_mem _ (sub_mem (stable _ (stable a ha)) (stable a ha))
theorem sub_tangentProj_mem_filtrationZero (μ a : L) : a - tangentProj μ a ∈ filtrationZero μ := by
  convert lie_add_mem_filtrationZero μ (a - (2⁻¹ : ℂ) • ⁅μ, a⁆) using 1
  rw [tangentProj_apply, lie_sub, lie_smul]
  module
section Intertwining
variable {φ : L →ₗ[ℂ] L'} {μ' : L'} (hφ : ∀ a, φ ⁅μ, a⁆ = ⁅μ', φ a⁆)
include hφ
theorem map_mem_tangent (ha : a ∈ tangent μ) : φ a ∈ tangent μ' := by
  rw [mem_tangent_iff, ← hφ, mem_tangent_iff.1 ha, map_neg]
theorem map_mem_filtrationZero (ha : a ∈ filtrationZero μ) : φ a ∈ filtrationZero μ' :=
  ha.elim fun b eq => ⟨φ b, by simp [← eq, hφ]⟩
end Intertwining
namespace IsShort
variable (hμ : IsShort μ)
include hμ
omit [LieAlgebra ℂ L] in
theorem neg : IsShort (-μ) := fun a => by simp only [neg_lie, lie_neg, neg_neg, hμ a]
theorem tangentProj_mem_tangent (a : L) : tangentProj μ a ∈ tangent μ := by
  simp [mem_tangent_iff, tangentProj_apply, hμ a]
theorem tangentProj_eq_zero_iff : tangentProj μ a = 0 ↔ a ∈ filtrationZero μ := by
  refine ⟨fun zero => by simpa [zero] using sub_tangentProj_mem_filtrationZero μ a, ?_⟩
  rintro ⟨b, rfl⟩
  simp [tangentProj_apply, hμ b, add_comm]
theorem ker_tangentProj : (tangentProj μ).ker = filtrationZero μ :=
  Submodule.ext fun _ => hμ.tangentProj_eq_zero_iff
theorem isCompl : IsCompl (tangent μ) (filtrationZero μ) := hμ.ker_tangentProj ▸
  LinearMap.IsProj.isCompl ⟨hμ.tangentProj_mem_tangent, fun _ => tangentProj_of_mem_tangent⟩
theorem map_tangentProj (stable : μ ∈ U.normalizer) : U.map (tangentProj μ) = U ⊓ tangent μ :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun a ha =>
    ⟨tangentProj_mem_of_mem_normalizer stable ha, hμ.tangentProj_mem_tangent a⟩)
    fun a ha => ⟨a, ha.1, tangentProj_of_mem_tangent ha.2⟩
theorem map_inf_tangent {φ : L →ₗ[ℂ] L'} {μ' : L'} (hφ : ∀ a ∈ U, φ ⁅μ, a⁆ = ⁅μ', φ a⁆)
    (stable : μ ∈ U.normalizer) : (U ⊓ tangent μ).map φ = U.map φ ⊓ tangent μ' := by
  apply le_antisymm
  · rintro _ ⟨a, ⟨ha, mem⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, mem_tangent_iff.2 ?_⟩
    rw [← hφ a ha, mem_tangent_iff.1 mem, map_neg]
  ·
    rintro _ ⟨⟨a, ha, rfl⟩, mem⟩
    refine ⟨tangentProj μ a, (hμ.map_tangentProj stable).le ⟨a, ha, rfl⟩, ?_⟩
    rw [← tangentProj_of_mem_tangent mem]
    simp [tangentProj_apply, hφ a ha, hφ _ (stable a ha)]
theorem finrank_map_inf_tangent_add [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] L'} {μ' : L'}
    (hφ : ∀ a ∈ U, φ ⁅μ, a⁆ = ⁅μ', φ a⁆) (stable : μ ∈ U.normalizer) :
    finrank ℂ ↥(U.map φ ⊓ tangent μ') + finrank ℂ ↥(U ⊓ φ.ker ⊓ tangent μ) =
      finrank ℂ ↥(U ⊓ tangent μ) := by
  rw [← hμ.map_inf_tangent hφ stable, inf_right_comm, Submodule.finrank_map_add_finrank_inf_ker]
theorem sup_inf_tangent {V : Submodule ℂ L} (hU : μ ∈ U.normalizer) (hV : μ ∈ V.normalizer) :
    (U ⊔ V) ⊓ tangent μ = U ⊓ tangent μ ⊔ V ⊓ tangent μ := by
  rw [← hμ.map_tangentProj hU, ← hμ.map_tangentProj hV, ← Submodule.map_sup,
    hμ.map_tangentProj (Submodule.mem_normalizer_sup hU hV)]
theorem mem_filtrationZero_iff : a ∈ filtrationZero μ ↔ ⁅μ, ⁅μ, a⁆⁆ = ⁅μ, a⁆ := by
  simp [← hμ.tangentProj_eq_zero_iff, tangentProj_apply, sub_eq_zero]
theorem lie_eq_zero_of_mem_tangent (ha : a ∈ tangent μ) (hb : b ∈ tangent μ) : ⁅a, b⁆ = 0 := by
  have eigen : ⁅μ, ⁅a, b⁆⁆ = (-2 : ℂ) • ⁅a, b⁆ := by
    rw [lie_lie_of_mem_tangent ha, mem_tangent_iff.1 hb, lie_neg]
    module
  have cube := hμ ⁅a, b⁆
  simp only [eigen, lie_smul] at cube
  linear_combination (norm := module) (-6⁻¹ : ℂ) • cube
theorem mem_filtrationZero_iff_lie_mem : a ∈ filtrationZero μ ↔ ⁅μ, a⁆ ∈ tangent (-μ) :=
  hμ.mem_filtrationZero_iff.trans mem_tangent_neg_iff.symm
theorem filtrationZero_le_normalizer : filtrationZero μ ≤ (tangent (-μ)).normalizer :=
  fun a ha Z hZ => by
    rw [mem_tangent_neg_iff, leibniz_lie, mem_tangent_neg_iff.1 hZ,
      hμ.neg.lie_eq_zero_of_mem_tangent (hμ.mem_filtrationZero_iff_lie_mem.1 ha) hZ, zero_add]
theorem isSubalgebra_filtrationZero : (filtrationZero μ).IsSubalgebra := fun a ha b hb => by
  have one {a b} (ha : a ∈ filtrationZero μ) (hb : b ∈ filtrationZero μ) :
      ⁅a, ⁅μ, b⁆⁆ ∈ tangent (-μ) :=
    hμ.filtrationZero_le_normalizer ha _ (hμ.mem_filtrationZero_iff_lie_mem.1 hb)
  rw [hμ.mem_filtrationZero_iff_lie_mem, leibniz_lie]
  exact add_mem (Submodule.lie_mem_comm.1 (one hb ha)) (one ha hb)
theorem lie_mem_filtrationZero_of_mem_tangent_neg (hZ : Z ∈ tangent (-μ)) (b : L) :
    ⁅Z, b⁆ ∈ filtrationZero μ := by
  rw [hμ.mem_filtrationZero_iff_lie_mem, leibniz_lie, mem_tangent_neg_iff.1 hZ, add_comm, ← lie_add,
    Submodule.lie_mem_comm]
  exact hμ.filtrationZero_le_normalizer (lie_add_mem_filtrationZero μ b) Z hZ
variable (hZ : Z ∈ tangent μ)
include hZ
theorem tangent_le_tangent_add : tangent μ ≤ tangent (μ + Z) := fun a ha => by
  rw [mem_tangent_iff, add_lie, mem_tangent_iff.1 ha, hμ.lie_eq_zero_of_mem_tangent hZ ha, add_zero]
theorem add_of_mem_tangent : IsShort (μ + Z) := fun b => by
  obtain ⟨ν, rfl⟩ := neg_surjective μ
  have hν : IsShort ν := neg_neg ν ▸ hμ.neg
  let a := ⁅-ν + Z, b⁆ - b
  have ha : a ∈ filtrationZero ν := by
    rw [show a = ⁅Z, b⁆ - (⁅ν, b⁆ + b) by grind [add_lie, neg_lie]]
    exact sub_mem (hν.lie_mem_filtrationZero_of_mem_tangent_neg hZ b)
      (lie_add_mem_filtrationZero ..)
  have mem : ⁅-ν + Z, a⁆ ∈ tangent (-ν) := by
    rw [add_lie, neg_lie]
    exact add_mem (neg_mem (hν.mem_filtrationZero_iff_lie_mem.1 ha))
      (Submodule.lie_mem_comm.1 (hν.filtrationZero_le_normalizer ha Z hZ))
  have eigen : ⁅-ν + Z, ⁅-ν + Z, a⁆⁆ = -⁅-ν + Z, a⁆ :=
    mem_tangent_iff.1 (hμ.tangent_le_tangent_add hZ mem)
  simpa [a, -add_lie] using eigen
theorem tangent_add : tangent (μ + Z) = tangent μ := by
  have le := hμ.tangent_le_tangent_add hZ
  refine le_antisymm ?_ le
  simpa using (hμ.add_of_mem_tangent hZ).tangent_le_tangent_add (neg_mem (le hZ))
omit hZ in
theorem tangent_neg_eq_of_sub_mem {ν} (mem : μ - ν ∈ tangent (-μ)) :
    tangent (-ν) = tangent (-μ) := by
  simpa [sub_eq_add_neg] using hμ.neg.tangent_add mem
end IsShort
structure IsTransversal (o μ : L) : Prop where
  left : IsShort o
  right : IsShort μ
  disjoint : Disjoint (tangent o) (filtrationZero μ)
  disjoint' : Disjoint (tangent μ) (filtrationZero o)
namespace IsTransversal
variable (h : IsTransversal o μ)
include h
theorem ad_add_one_add_tangentProj_eq_iff :
    (ad ℂ L o + 1 + tangentProj μ) Z = -tangentProj μ b ↔
      Z ∈ tangent o ∧ b + Z ∈ filtrationZero μ :=
  calc _ ↔ tangentProj μ (b + Z) + (⁅o, Z⁆ + Z) = 0 := by
        simp only [LinearMap.add_apply, LieAlgebra.ad_apply, one_apply_eq_self, map_add]
        grind
    _ ↔ tangentProj μ (b + Z) = 0 ∧ ⁅o, Z⁆ + Z = 0 :=
        ⟨Submodule.disjoint_iff_add_eq_zero.1 h.disjoint' (h.right.tangentProj_mem_tangent _)
          (lie_add_mem_filtrationZero o Z), by simp +contextual⟩
    _ ↔ _ := by
        rw [h.right.tangentProj_eq_zero_iff, mem_tangent_iff, add_eq_zero_iff_eq_neg, and_comm]
variable [FiniteDimensional ℂ L]
theorem isUnit_ad_add_one_add_tangentProj : IsUnit (ad ℂ L o + 1 + tangentProj μ) := by
  refine (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun Z zero => ?_)
  obtain ⟨hZ, mem⟩ := (h.ad_add_one_add_tangentProj_eq_iff (b := 0)).1 (by simpa using zero)
  exact h.disjoint.le_bot ⟨hZ, by simpa using mem⟩
theorem isCompl : IsCompl (tangent o) (filtrationZero μ) where
  disjoint := h.disjoint
  codisjoint := Submodule.codisjoint_iff_exists_add_eq.2 fun b => by
    obtain ⟨Z, solves⟩ :=
      ((End.isUnit_iff _).1 h.isUnit_ad_add_one_add_tangentProj).2 (-tangentProj μ b)
    obtain ⟨hZ, mem⟩ := h.ad_add_one_add_tangentProj_eq_iff.1 solves
    exact ⟨-Z, b + Z, neg_mem hZ, mem, by abel⟩
theorem finrank_inf_tangent_le (stable : μ ∈ U.normalizer) :
    finrank ℂ ↥(U ⊓ tangent o) ≤ finrank ℂ ↥(U ⊓ tangent μ) :=
  have maps (a) (ha : a ∈ U ⊓ tangent o) : tangentProj μ a ∈ U ⊓ tangent μ :=
    (h.right.map_tangentProj stable).le ⟨a, ha.1, rfl⟩
  LinearMap.finrank_le_finrank_of_injective <| (LinearMap.injective_restrict_iff maps).2 <|
    h.disjoint.mono inf_le_right h.right.ker_tangentProj.le
theorem harishChandraCoord_eq_iff :
    harishChandraCoord o μ = Z ↔ Z ∈ tangent o ∧ o + Z ∈ filtrationZero μ := by
  obtain ⟨u, hu⟩ := h.isUnit_ad_add_one_add_tangentProj
  rw [← h.ad_add_one_add_tangentProj_eq_iff, harishChandraCoord, ← hu, Ring.inverse_unit]
  exact (inv_smul_eq_iff (g := u)).trans eq_comm
theorem harishChandraCoord_eq_iff_sub :
    harishChandraCoord o μ = Z ↔ Z ∈ tangent o ∧ o - μ + Z ∈ filtrationZero μ := by
  rw [h.harishChandraCoord_eq_iff, sub_add_eq_add_sub,
    Submodule.sub_mem_iff_left _ (self_mem_filtrationZero μ)]
theorem harishChandraCoord_mem_tangent :
    harishChandraCoord o μ ∈ tangent o := (h.harishChandraCoord_eq_iff.1 rfl).1
theorem add_harishChandraCoord_mem_filtrationZero :
    o + harishChandraCoord o μ ∈ filtrationZero μ := (h.harishChandraCoord_eq_iff.1 rfl).2
theorem harishChandraCoord_map [FiniteDimensional ℂ L'] (φ : L →ₗ[ℂ] L') {o' μ' : L'}
    (h' : IsTransversal o' μ') (left : ∀ a, φ ⁅o, a⁆ = ⁅o', φ a⁆)
    (right : ∀ a, φ ⁅μ, a⁆ = ⁅μ', φ a⁆) (sub : φ (o - μ) = o' - μ') :
    harishChandraCoord o' μ' = φ (harishChandraCoord o μ) := by
  obtain ⟨tangent, mem⟩ := h.harishChandraCoord_eq_iff_sub.1 rfl
  rw [h'.harishChandraCoord_eq_iff_sub, ← sub, ← map_add]
  exact ⟨map_mem_tangent left tangent, map_mem_filtrationZero right mem⟩
theorem harishChandraCoord_mem_of_sub_mem (hU : U.IsSubalgebra) (left : o ∈ U.normalizer)
    (mem : μ - o ∈ U) : harishChandraCoord o μ ∈ U := by
  have right : μ ∈ U.normalizer := by simpa using add_mem (hU.le_normalizer mem) left
  have stable (b) (hb : b ∈ U) : (ad ℂ L o + 1 + tangentProj μ) b ∈ U := add_mem (add_mem (left b hb) hb) (tangentProj_mem_of_mem_normalizer right hb)
  have rhs : -tangentProj μ (o - μ) ∈ U :=
    neg_mem (tangentProj_mem_of_mem_normalizer right (sub_mem_comm_iff.1 mem))
  obtain ⟨Z, hZ, solves⟩ := (LinearMap.injOn_iff_surjOn stable).1
    ((End.isUnit_iff _).1 h.isUnit_ad_add_one_add_tangentProj).1.injOn rhs
  rwa [h.harishChandraCoord_eq_iff_sub.2 (h.ad_add_one_add_tangentProj_eq_iff.1 solves)]
theorem filtrationZero_add_harishChandraCoord :
    filtrationZero (o + harishChandraCoord o μ) = filtrationZero μ := by
  have hZ := h.harishChandraCoord_mem_tangent
  set ν := o + harishChandraCoord o μ
  have spans : Codisjoint (filtrationZero ν) (tangent o) :=
    h.left.tangent_add hZ ▸ (h.left.add_of_mem_tangent hZ).isCompl.codisjoint.symm
  rw [← le_iff_eq_of_codisjoint_of_disjoint spans h.disjoint]
  rintro _ ⟨b, rfl⟩
  obtain ⟨t, f, ht, hf, rfl⟩ := Submodule.codisjoint_iff_exists_add_eq.1 h.isCompl.codisjoint b
  rw [map_add, (h.left.tangent_add hZ).ge ht, zero_add]
  exact add_mem (h.right.isSubalgebra_filtrationZero ν
    h.add_harishChandraCoord_mem_filtrationZero f hf) hf
theorem tangentProj_add_harishChandraCoord :
    tangentProj (o + harishChandraCoord o μ) = (tangent o).projection _ h.isCompl := by
  have hZ := h.harishChandraCoord_mem_tangent
  refine LinearMap.ext_on_codisjoint h.isCompl.codisjoint (fun a ha => ?_) fun a ha => ?_
  · rw [Submodule.projection_apply_of_mem_left _ ha,
      tangentProj_of_mem_tangent ((h.left.tangent_add hZ).ge ha)]
  · rwa [Submodule.projection_apply_of_mem_right _ ha,
      (h.left.add_of_mem_tangent hZ).tangentProj_eq_zero_iff,
      h.filtrationZero_add_harishChandraCoord]
theorem add_harishChandraCoord {o' : L} (left : IsTransversal o' o) (right : IsTransversal o' μ) :
    IsTransversal o' (o + harishChandraCoord o μ) where
  left := left.left
  right := h.left.add_of_mem_tangent h.harishChandraCoord_mem_tangent
  disjoint := h.filtrationZero_add_harishChandraCoord ▸ right.disjoint
  disjoint' := h.left.tangent_add h.harishChandraCoord_mem_tangent ▸ left.disjoint'
theorem harishChandraCoord_add_harishChandraCoord {o' : L} (left : IsTransversal o' o)
    (right : IsTransversal o' μ) :
    harishChandraCoord o' (o + harishChandraCoord o μ) = harishChandraCoord o' μ := by
  rw [(h.add_harishChandraCoord left right).harishChandraCoord_eq_iff,
    h.filtrationZero_add_harishChandraCoord, ← right.harishChandraCoord_eq_iff]
end IsTransversal
variable {P : Type*} (X : Set P) (ν : P → L) (W : Submodule ℂ L) (p : P) {q : P}
structure IsStableAt : Prop where
  mem : p ∈ X
  isSubalgebra : W.IsSubalgebra
  lie_mem : ν p ∈ W.normalizer
def sliceOf : Set P := {q ∈ X | ν q - ν p ∈ W}
variable {X ν W p}
theorem slice_eq_of_mem (hq : q ∈ sliceOf X ν W p) : sliceOf X ν W q = sliceOf X ν W p :=
  Set.ext fun r => and_congr_right fun _ => by
    rw [← sub_add_sub_cancel _ (ν q) (ν p), Submodule.add_mem_iff_left _ hq.2]
theorem IsStableAt.of_mem_slice (hW : IsStableAt X ν W p) (hq : q ∈ sliceOf X ν W p) :
    IsStableAt X ν W q :=
  ⟨hq.1, hW.isSubalgebra, by simpa using add_mem (hW.isSubalgebra.le_normalizer hq.2) hW.lie_mem⟩
end Cocharacter
end
end

-- Lib.Scheme.Value
section
open CategoryTheory
open IsLocalRing (closedPoint)
universe u
noncomputable section
section
namespace AlgebraicGeometry
end AlgebraicGeometry
open AlgebraicGeometry
variable {R S : Type u} [CommRing R] [CommRing S] {Y Y' : Scheme.{u}} {P : Spec (.of R) ⟶ Y}
  {U V : Y.Opens}
theorem AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_app_injective {f : Y' ⟶ Y} {ι : Type*}
    {V : ι → Y.affineOpens} (cover : ⨆ i, (V i).1 = ⊤)
    (injective : ∀ i, Function.Injective (f.app (V i))) : IsSchemeTheoreticallyDominant f := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top V cover fun i ↦ le_bot_iff.1 ?_⟩
  exact (f.ideal_ker_le _).trans_eq ((RingHom.injective_iff_ker_eq_bot _).1 (injective i))
theorem AlgebraicGeometry.isSchemeTheoreticallyDominant_specMap {ψ : R →+* S} (hψ : Function.Injective ψ) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom ψ)) :=
  .of_app_injective (V := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top _⟩) iSup_const fun _ ↦
    (RingHom.injective_respectsIso.arrow_mk_iso_iff
      (arrowIsoΓSpecOfIsAffine (CommRingCat.ofHom ψ))).1 hψ
instance [Algebra R S] [FaithfulSMul R S] : IsSchemeTheoreticallyDominant (Spec.algebraMap R S) :=
  isSchemeTheoreticallyDominant_specMap (FaithfulSMul.algebraMap_injective R S)
instance [IsIntegral Y] : IsDominant (Y.fromSpecStalk (genericPoint Y)) :=
  have dense : Dense {genericPoint Y} := dense_iff_closure_eq.2 (genericPoint_spec Y)
  ⟨dense.mono (Set.singleton_subset_iff.2 ⟨_, Scheme.fromSpecStalk_closedPoint⟩)⟩
theorem AlgebraicGeometry.Flat.of_forall_eq_genericPoint [IsIntegral Y] {f : Y' ⟶ Y}
    (image : ∀ x, f x = genericPoint Y) : Flat f :=
  .of_stalkMap _ fun x ↦ .of_isField ((image x).symm ▸ Field.toIsField Y.functionField) _
theorem AlgebraicGeometry.IsSchemeTheoreticallyDominant.of_comp_eq {Z : Scheme.{u}} {c : Y' ⟶ Y} {a : Y' ⟶ Z}
    {e : Z ⟶ Y} (dense : IsSchemeTheoreticallyDominant c) (eq : a ≫ e = c) :
    IsSchemeTheoreticallyDominant e :=
  ⟨le_bot_iff.1 ((Scheme.Hom.le_ker_comp a e).trans_eq (eq ▸ dense.ker_eq_bot))⟩
open Limits in
theorem AlgebraicGeometry.ext_of_isSchemeTheoreticallyDominant {Z : Scheme.{u}} [Z.IsSeparated] (c : Y' ⟶ Y)
    [IsSchemeTheoreticallyDominant c] {f g : Y ⟶ Z} (eq : c ≫ f = c ≫ g) : f = g := by
  let e := equalizer.ι f g
  have : IsSchemeTheoreticallyDominant e := .of_comp_eq ‹_› (equalizer.lift_ι c eq)
  have : IsIso e := IsClosedImmersion.isIso_iff_ker_eq_bot.2 e.ker_eq_bot
  exact eq_of_epi_equalizer
theorem AlgebraicGeometry.le_preimage_specMap_comp (h : ⊤ ≤ P ⁻¹ᵁ U) (ψ : R →+* S) :
    ⊤ ≤ (Spec.map (CommRingCat.ofHom ψ) ≫ P) ⁻¹ᵁ U :=
  fun x _ ↦ h (Set.mem_univ (Spec.map (CommRingCat.ofHom ψ) x))
theorem AlgebraicGeometry.le_preimage_iff_closedPoint_mem [IsLocalRing R] : ⊤ ≤ P ⁻¹ᵁ U ↔ P (closedPoint R) ∈ U :=
  ⟨fun h ↦ h trivial, fun h ↦ (Scheme.preimage_eq_top_of_closedPoint_mem P h).ge⟩
variable (P) in
theorem AlgebraicGeometry.specMap_comp_apply_closedPoint [IsLocalRing R] [IsLocalRing S] (ψ : R →+* S)
    [IsLocalHom ψ] : (Spec.map (CommRingCat.ofHom ψ) ≫ P) (closedPoint S) = P (closedPoint R) :=
  congrArg P (IsLocalRing.comap_closedPoint ψ)
theorem AlgebraicGeometry.le_preimage_fromSpecStalk {y : Y} (hy : y ∈ U) : ⊤ ≤ Y.fromSpecStalk y ⁻¹ᵁ U :=
  (Scheme.preimage_eq_top_of_closedPoint_mem _ (by rwa [Scheme.fromSpecStalk_closedPoint])).ge
theorem AlgebraicGeometry.sectionValue_eq (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValue P U s = (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) :=
  dite_eq_left h
def AlgebraicGeometry.sectionValueHom (h : ⊤ ≤ P ⁻¹ᵁ U) : Γ(Y, U) →+* R :=
  (P.appLE U ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom.copy (sectionValue P U)
    (funext (sectionValue_eq h))
theorem AlgebraicGeometry.sectionValueHom_apply (h : ⊤ ≤ P ⁻¹ᵁ U) (s : Γ(Y, U)) :
    sectionValueHom h s = sectionValue P U s :=
  rfl
theorem AlgebraicGeometry.sectionValue_appLE (h : ⊤ ≤ P ⁻¹ᵁ V) (f : Y ⟶ Y') {W : Y'.Opens} (hW : V ≤ f ⁻¹ᵁ W)
    (s : Γ(Y', W)) : sectionValue P V (f.appLE W V hW s) = sectionValue (P ≫ f) W s := by
  rw [sectionValue_eq h, sectionValue_eq (P := P ≫ f) (h.trans (P.preimage_mono hW)),
    ← Scheme.Hom.appLE_comp_appLE P f W V ⊤ hW h, CommRingCat.comp_apply]
theorem AlgebraicGeometry.sectionValue_app (f : Y ⟶ Y') {W : Y'.Opens} (s : Γ(Y', W)) :
    sectionValue P (f ⁻¹ᵁ W) (f.app W s) = sectionValue (P ≫ f) W s :=
  rfl
theorem AlgebraicGeometry.sectionValue_specMap (ψ : R →+* S) (s : Γ(Spec (.of R), ⊤)) :
    sectionValue (Spec.map (CommRingCat.ofHom ψ)) ⊤ s = ψ ((Scheme.ΓSpecIso (.of R)).hom s) :=
  (sectionValue_eq le_top s).trans (have eqStep1 := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom ψ); congr(($eqStep1) s))
theorem AlgebraicGeometry.sectionValue_specMap_comp (h : ⊤ ≤ P ⁻¹ᵁ U) (ψ : R →+* S) (s : Γ(Y, U)) :
    sectionValue (Spec.map (CommRingCat.ofHom ψ) ≫ P) U s = ψ (sectionValue P U s) := by
  rw [← sectionValue_appLE (V := ⊤) le_top P h, sectionValue_specMap, sectionValue_eq h]
theorem AlgebraicGeometry.specMap_sectionValueHom_comp_fromSpec (hU : IsAffineOpen U) (h : ⊤ ≤ P ⁻¹ᵁ U) :
    Spec.map (CommRingCat.ofHom (sectionValueHom h)) ≫ hU.fromSpec = P := by
  rw [sectionValueHom, RingHom.copy_eq, CommRingCat.ofHom_hom, Spec.map_comp_assoc,
    hU.SpecMap_appLE_fromSpec P (isAffineOpen_top _) h, IsAffineOpen.fromSpec_top,
    Scheme.isoSpec_Spec_inv, ← Spec.map_comp_assoc]
  simp
theorem AlgebraicGeometry.eq_of_sectionValue_eq (hU : IsAffineOpen U) {Q : Spec (.of R) ⟶ Y} (hP : ⊤ ≤ P ⁻¹ᵁ U)
    (hQ : ⊤ ≤ Q ⁻¹ᵁ U) (h : ∀ s, sectionValue P U s = sectionValue Q U s) : P = Q := by
  have hom_eq : sectionValueHom hP = sectionValueHom hQ := RingHom.ext h
  rw [← specMap_sectionValueHom_comp_fromSpec hU hP, hom_eq, specMap_sectionValueHom_comp_fromSpec]
theorem AlgebraicGeometry.sectionValue_fromSpec (hU : IsAffineOpen U) (s : Γ(Y, U)) :
    sectionValue (R := Γ(Y, U)) hU.fromSpec U s = s := by
  have same := specMap_sectionValueHom_comp_fromSpec (R := Γ(Y, U)) hU hU.fromSpec_preimage_self.ge
  have identity := Spec.map_eq_id.1 ((cancel_mono_id hU.fromSpec).1 same)
  exact congr($identity s)
theorem AlgebraicGeometry.stalkClosedPointTo_germ [IsLocalRing R] (h : P (closedPoint R) ∈ U) (s : Γ(Y, U)) :
    Scheme.stalkClosedPointTo P (Y.presheaf.germ U _ h s) = sectionValue P U s := by
  rw [sectionValue_eq (le_preimage_iff_closedPoint_mem.2 h)]
  exact (have eqStep1 := Scheme.germ_stalkClosedPointTo P U h; congr(($eqStep1).hom s))
theorem AlgebraicGeometry.closedPoint_mem_basicOpen_iff [IsLocalRing R] (s : Γ(Y, U)) :
    P (closedPoint R) ∈ Y.basicOpen s ↔ IsUnit (sectionValue P U s) := by
  by_cases h : P (closedPoint R) ∈ U
  ·
    rw [Y.mem_basicOpen s _ h, ← stalkClosedPointTo_germ h]
    exact (isUnit_map_iff (Scheme.stalkClosedPointTo P).hom _).symm
  · rw [sectionValue, dite_eq_right (mt le_preimage_iff_closedPoint_mem.1 h)]
    exact iff_of_false (fun hs ↦ h (Y.basicOpen_le s hs)) not_isUnit_zero
theorem AlgebraicGeometry.sectionValue_fromSpecStalk {y : Y} (hy : y ∈ U) (s : Γ(Y, U)) :
    sectionValue (R := Y.presheaf.stalk y) (Y.fromSpecStalk y) U s = Y.presheaf.germ U y hy s := by
  have evaluation : (Y.fromSpecStalk y).appLE U ⊤ (le_preimage_fromSpecStalk hy) ≫
      (Scheme.ΓSpecIso _).hom = Y.presheaf.germ U y hy := by
    simp [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hy, ← Functor.map_comp_assoc, ← op_comp]
  exact (sectionValue_eq (R := Y.presheaf.stalk y) _ s).trans congr($evaluation s)
theorem AlgebraicGeometry.sectionValue_fromSpecStalk_comp (f : Y ⟶ Y') {y : Y} {W : Y'.Opens} (hy : y ∈ f ⁻¹ᵁ W)
    (s : Γ(Y', W)) : sectionValue (R := Y.presheaf.stalk y) (Y.fromSpecStalk y ≫ f) W s =
      Y.presheaf.germ _ y hy (f.app W s) :=
  (sectionValue_app (R := Y.presheaf.stalk y) f s).symm.trans (sectionValue_fromSpecStalk hy _)
theorem AlgebraicGeometry.Spec.map_comp_algebraMap {T : Type u} [CommRing T] [Algebra R S] [Algebra R T]
    (ρ : S →ₐ[R] T) :
    Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Spec.algebraMap R S = Spec.algebraMap R T := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ρ.toRingHom_eq_coe, ρ.comp_algebraMap]
variable (R S) in
theorem AlgebraicGeometry.Spec.algebraMap_comp (T : Type u) [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] : Spec.algebraMap S T ≫ Spec.algebraMap R S = Spec.algebraMap R T :=
  Spec.map_comp_algebraMap (IsScalarTower.toAlgHom R S T)
instance [Algebra R S] [IsFractionRing R S] : IsPreimmersion (Spec.algebraMap R S) :=
  .of_isLocalization (nonZeroDivisors R)
instance [Algebra R S] [IsFractionRing R S] : Flat (Spec.algebraMap R S) :=
  Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 (IsLocalization.flat S (nonZeroDivisors R)))
instance [Algebra R S] [Module.Finite R S] : IsFinite (Spec.algebraMap R S) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 ‹_›)
section Field
variable {K L : Type u} [Field K] [Field L] (q : Spec (.of K) ⟶ Y)
theorem AlgebraicGeometry.sectionValue_ne_zero_iff (s : Γ(Y, U)) :
    sectionValue q U s ≠ 0 ↔ q (closedPoint K) ∈ Y.basicOpen s := by
  rw [closedPoint_mem_basicOpen_iff, isUnit_iff_ne_zero]
variable {q} in
open Limits in
theorem AlgebraicGeometry.exists_algebraMap_comp_eq {r : Spec (.of L) ⟶ Y}
    (h : q (closedPoint K) = r (closedPoint L)) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω) (_ : Algebra L Ω),
      Spec.algebraMap K Ω ≫ q = Spec.algebraMap L Ω ≫ r := by
  obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback _ _ h
  let p := (pullback q r).fromSpecResidueField z
  algebraize [(Spec.preimage (p ≫ pullback.fst q r)).hom,
    (Spec.preimage (p ≫ pullback.snd q r)).hom]
  refine ⟨(pullback q r).residueField z, _, ‹_›, ‹_›, ?_⟩
  simp [Spec.algebraMap, RingHom.algebraMap_toAlgebra, pullback.condition]
end Field
theorem CategoryTheory.IsPullback.isIso_comp {X' X S T : Scheme.{u}} {i : X ⟶ Y} {s : X ⟶ S}
    {π : Y ⟶ T} {t : S ⟶ T} (fibre : IsPullback i s π t) (j : X' ⟶ X) [IsIso j] :
    IsPullback (j ≫ i) (j ≫ s) π t := by
  simpa using (IsPullback.of_horiz_isIso (fst := j) (g := 𝟙 S) ⟨by simp⟩).paste_horiz fibre
theorem AlgebraicGeometry.hom_ext_spec_rat {X : Scheme.{0}} (f g : X ⟶ Spec (.of ℚ)) : f = g :=
  ext_to_Spec (CommRingCat.hom_ext (RingHom.ext_rat ..))
theorem AlgebraicGeometry.Scheme.Hom.isSeparated_source (t : Y ⟶ Y') [AlgebraicGeometry.IsSeparated t]
    [Y'.IsSeparated] : Y.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from t]
  infer_instance
theorem AlgebraicGeometry.Scheme.Hom.isNoetherian_source (t : Y ⟶ Y') [LocallyOfFiniteType t] [QuasiCompact t]
    [IsNoetherian Y'] : IsNoetherian Y :=
  { LocallyOfFiniteType.isLocallyNoetherian t, QuasiCompact.compactSpace_of_compactSpace t with }
theorem CategoryTheory.IsPullback.preimage_range_section {X S T : Scheme.{u}} {i : X ⟶ Y}
    {f : X ⟶ T} {t : Y ⟶ S} {s : T ⟶ S} (h : IsPullback i f t s) {x : T ⟶ X} {z : S ⟶ Y}
    (hx : x ≫ f = 𝟙 _) (hz : z ≫ t = 𝟙 _) (comm : x ≫ i = s ≫ z) :
    i ⁻¹' Set.range z = Set.range x := by
  have fibre : IsPullback x s i z :=
    .of_right (by simpa only [hx, hz] using .id_horiz s) comm h.flip
  simpa using (Scheme.image_preimage_eq_of_isPullback fibre.flip .univ).symm
open Scheme Limits in
theorem AlgebraicGeometry.exists_fromSpecStalk_comp_eq {X S Z : Scheme.{u}} [IsIntegral X] [Z.IsSeparated]
    {b : X ⟶ S} {s : Z ⟶ S} [LocallyOfFiniteType s] {p : ∀ y, Spec (X.presheaf.stalk y) ⟶ Z}
    (over_base : ∀ y, p y ≫ s = X.fromSpecStalk y ≫ b) {ξ : Spec X.functionField ⟶ Z}
    (same : ∀ y, Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫ p y = ξ) :
    ∃ f : X ⟶ Z, f ≫ s = b ∧ ∀ y, X.fromSpecStalk y ≫ f = p y := by
  choose U mem g germ over_g using fun y ↦ spread_out_of_isGermInjective' b s (p y) (over_base y)
  let 𝒰 : X.OpenCover := .mkOfCovers X _ (fun y ↦ (U y).ι) fun y ↦ ⟨y, ⟨y, mem y⟩, rfl⟩
  have agree (y z) : pullback.fst (U y).ι (U z).ι ≫ g y = pullback.snd _ _ ≫ g z := by
    let η (y) := Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes y)) ≫
      (U y).fromSpecStalkOfMem y (mem y)
    let c : _ ⟶ pullback (U y).ι (U z).ι := pullback.lift (η y) (η z) (by simp [η])
    let j := pullback.fst (U y).ι (U z).ι ≫ (U y).ι
    have generic : X.fromSpecStalk (genericPoint X) = c ≫ j := by simp [c, j, η]
    have : IsDominant (c ≫ j) := generic ▸ inferInstance
    have : IsDominant c := .of_comp_of_isOpenImmersion c j
    have := isReduced_of_isOpenImmersion j
    exact ext_of_isDominant c (by simp [c, η, ← germ, same])
  let f := 𝒰.glueMorphisms g agree
  have restrict (y) : (U y).ι ≫ f = g y := 𝒰.ι_glueMorphisms g agree y
  exact ⟨f, hom_ext_of_forall _ _ fun y ↦ ⟨U y, mem y, by rw [← Category.assoc, restrict, over_g]⟩,
    fun y ↦ by simp [germ, ← restrict]⟩
variable {A : Type u} [CommRing A] {t : Y ⟶ Spec (.of A)} {e : A →+* R}
def AlgebraicGeometry.Scheme.Hom.constSection (t : Y ⟶ Spec (.of A)) (U : Y.Opens) : A →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ t.appLE ⊤ U le_top).hom
theorem AlgebraicGeometry.sectionValue_constSection (hP : P ≫ t = Spec.map (CommRingCat.ofHom e))
    (h : ⊤ ≤ P ⁻¹ᵁ U) (a : A) : sectionValue P U (t.constSection U a) = e a :=
  calc sectionValue P U (t.constSection U a)
      = sectionValue (P ≫ t) ⊤ ((Scheme.ΓSpecIso (.of A)).inv a) := sectionValue_appLE h t le_top _
    _ = e a := by rw [hP, sectionValue_specMap, Iso.inv_hom_id_apply]
variable (t)
theorem AlgebraicGeometry.IsAffineOpen.fromSpec_comp_eq_specMap_constSection (hU : IsAffineOpen U) :
    hU.fromSpec ≫ t = Spec.map (CommRingCat.ofHom (t.constSection U)) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl
theorem AlgebraicGeometry.Scheme.Hom.fromSpecStalk_comp (y : Y) : Y.fromSpecStalk y ≫ t =
    Spec.map ((Scheme.ΓSpecIso (.of A)).inv ≫ t.appTop ≫ Y.presheaf.germ ⊤ y trivial) := by
  simp [← Scheme.fromSpecStalk_toSpecΓ, ← Scheme.toSpecΓ_naturality_assoc]
theorem AlgebraicGeometry.Scheme.Hom.constSection_of_appLE {k : Type u} [Field k] (t : Y ⟶ Spec (.of k))
    {Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop} (hQ : RingHom.RespectsIso Q)
    {B : (Spec (.of k)).Opens} {le : U ≤ t ⁻¹ᵁ B} {y : Y} (hy : y ∈ U)
    (h : Q (t.appLE B U le).hom) : Q (t.constSection U) := by
  obtain rfl : B = ⊤ := top_unique fun p _ ↦ Subsingleton.elim (t y) p ▸ le hy
  exact (hQ.cancel_left_isIso (Scheme.ΓSpecIso (.of k)).inv _).2 h
end
end
end

-- Lib.Scheme.LocalRing
section
open CategoryTheory
open scoped Topology
noncomputable section
namespace AlgebraicGeometry
variable {X : Scheme.{0}} [IsIntegral X] {x y : X} {U : X.Opens} {f : X.functionField}
open Scheme (localRing VanishesAt constants)
theorem genericPoint_mem (hx : x ∈ U) : genericPoint X ∈ U :=
  (genericPoint_specializes x).mem_open U.isOpen hx
theorem algebraMap_germ (hx : x ∈ U) (a : Γ(X, U)) :
    algebraMap _ X.functionField (X.presheaf.germ U x hx a) =
      X.presheaf.germ U _ (genericPoint_mem hx) a :=
  X.presheaf.germ_stalkSpecializes_apply hx _ a
theorem germ_mem_localRing (hx : x ∈ U) (a : Γ(X, U)) :
    (X.presheaf.germ U _ (genericPoint_mem hx) a : X.functionField) ∈ localRing x :=
  ⟨_, algebraMap_germ hx a⟩
theorem mem_localRing_iff : f ∈ localRing x ↔
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (hx : x ∈ U) (a : Γ(X, U)),
      X.presheaf.germ U _ (genericPoint_mem hx) a = f := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hx, hU, a, rfl⟩ :=
      X.presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens x s
    exact ⟨U, hU, hx, a, (algebraMap_germ hx a).symm⟩
  · rintro ⟨U, -, hx, a, rfl⟩
    exact germ_mem_localRing hx a
theorem localRing_genericPoint : localRing (genericPoint X) = ⊤ := by
  refine eq_top_iff.mpr fun f _ ↦ ⟨f, ?_⟩
  simp [RingHom.algebraMap_toAlgebra]
theorem isOpen_setOf_mem_localRing (f : X.functionField) : IsOpen {x : X | f ∈ localRing x} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx ↦ ?_
  obtain ⟨U, -, hxU, a, rfl⟩ := mem_localRing_iff.1 hx
  exact ⟨U, fun y hy ↦ germ_mem_localRing hy a, U.isOpen, hxU⟩
theorem localRing_le_of_specializes (h : x ⤳ y) : localRing y ≤ localRing x :=
  fun f hf ↦ h.mem_open (isOpen_setOf_mem_localRing f) hf
def stalkEquivLocalRing (x : X) : X.presheaf.stalk x ≃+* localRing x :=
  (algebraMap _ _).equivOfRangeEq (IsFractionRing.injective _ _) rfl
theorem isUnitIn_algebraMap_iff {a : X.presheaf.stalk x} :
    IsUnitIn (localRing x) (algebraMap _ X.functionField a) ↔ IsUnit a :=
  (isUnitIn_iff_isUnit (a := stalkEquivLocalRing x a)).trans (MulEquiv.isUnit_map _)
theorem isUnitIn_germ_iff (hx : x ∈ U) (a : Γ(X, U)) :
    IsUnitIn (localRing x) (X.presheaf.germ U _ (genericPoint_mem hx) a) ↔ x ∈ X.basicOpen a := by
  rw [← algebraMap_germ hx, isUnitIn_algebraMap_iff, X.mem_basicOpen a x hx]
theorem isOpen_setOf_isUnitIn (f : X.functionField) :
    IsOpen {x : X | IsUnitIn (localRing x) f} :=
  isOpen_const.and ((isOpen_setOf_mem_localRing f).and (isOpen_setOf_mem_localRing f⁻¹))
theorem vanishesAt_iff_not_isUnitIn :
    VanishesAt x f ↔ f ∈ localRing x ∧ ¬IsUnitIn (localRing x) f := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, rfl⟩, isUnitIn_algebraMap_iff.not.2 ha⟩
  · rintro ⟨⟨a, rfl⟩, ha⟩
    exact ⟨a, isUnitIn_algebraMap_iff.not.1 ha, rfl⟩
variable {R : Type} [CommRing R] (t : X ⟶ Spec (.of R))
theorem germ_constSection (r : R) :
    X.presheaf.germ ⊤ _ (TopologicalSpace.Opens.mem_top _) (t.constSection ⊤ r) = constants t r :=
  X.presheaf.germ_res_apply (homOfLE le_top) _ trivial _
theorem constants_mem_localRing (x : X) (r : R) : constants t r ∈ localRing x :=
  germ_mem_localRing (U := ⊤) trivial _
end AlgebraicGeometry
end
end

-- Lib.Theta.Basic
section
open Complex Matrix
open scoped Real
noncomputable section
variable {ι : Type} [Fintype ι]
variable (ι) in
structure SiegelSpace where
  val : Matrix ι ι ℂ
  isSymm : val.IsSymm
  posDef_im : (val.map Complex.im).PosDef
omit [Fintype ι] in
theorem SiegelSpace.ext  {x y : SiegelSpace ι}
    (hp0 : x.val = y.val) : x = y := by
  cases x
  cases y
  cases hp0
  rfl
variable (ι) in
def Complex.imReBasis : Module.Basis (ι ⊕ ι) ℝ (ι → ℂ) := .ofEquivFun
  { toFun z := Sum.elim (im ∘ z) (re ∘ z)
    invFun x i := ⟨x (.inr i), x (.inl i)⟩
    map_add' := by simp [funext_iff]
    map_smul' := by simp [funext_iff]
    right_inv := Sum.elim_comp_inl_inr }
@[simp] theorem Complex.imReBasis_repr (z) :
    (imReBasis ι).repr z = Sum.elim (im ∘ z) (re ∘ z) := rfl
namespace LinearEquiv
variable [DecidableEq ι] {V : Type} [AddCommGroup V] [Module ℂ V] (e : (ι → ℝ) ≃ₗ[ℝ] V)
def complexStructure : Matrix ι ι ℝ :=
  (e.symm.conj ((LinearMap.lsmul ℂ V I).restrictScalars ℝ)).toMatrix'
theorem apply_complexStructure_mulVec (x : ι → ℝ) : e (e.complexStructure *ᵥ x) = I • e x := by
  simp [complexStructure]
theorem complexStructure_mul_self : e.complexStructure * e.complexStructure = -1 := by
  refine ext_iff_mulVec.2 fun x => e.injective ?_
  simp [← mulVec_mulVec, apply_complexStructure_mulVec, smul_smul, neg_mulVec]
end LinearEquiv
namespace Matrix
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {R : Type} [CommRing R] {E : Matrix κ κ ℤ}
open Classical in
def bilinForm : Matrix κ κ ℤ →+ LinearMap.BilinForm R (κ → R) :=
  toBilin'.toAddMonoidHom.comp (Int.castAddHom R).mapMatrix
theorem bilinForm_apply (x y : κ → R) : bilinForm E x y = x ⬝ᵥ E.map (↑) *ᵥ y := by
  simp [bilinForm, toBilin'_apply']
theorem bilinForm_transpose_mul_mul (φ : Matrix κ κ' ℤ) (x y : κ' → R) :
    bilinForm (φᵀ * E * φ) x y = bilinForm E (φ.map (↑) *ᵥ x) (φ.map (↑) *ᵥ y) := by
  simp only [bilinForm_apply, map_mul_intCast, transpose_map, ← mulVec_mulVec]
  rw [dotProduct_mulVec, vecMul_transpose]
theorem bilinForm_swap (skew : Eᵀ = -E) (x y : κ → R) : bilinForm E x y = -bilinForm E y x := by
  rw [bilinForm_apply, dotProduct_mulVec, ← mulVec_transpose, ← transpose_map, skew,
    dotProduct_comm, ← bilinForm_apply]
  simp
theorem bilinForm_intCast (x y : κ → ℤ) :
    bilinForm E (Int.cast ∘ x : κ → R) (Int.cast ∘ y) = (bilinForm E x y : ℤ) := by
  simp [bilinForm_apply, dotProduct, mulVec]
theorem bilinForm_neg_J [DecidableEq ι] (x y : ι ⊕ ι → R) :
    bilinForm (-J ι ℤ) x y = x ∘ .inl ⬝ᵥ y ∘ .inr - x ∘ .inr ⬝ᵥ y ∘ .inl := by
  simp [bilinForm_apply, J, dotProduct, mulVec, Matrix.one_apply, sub_eq_neg_add]
theorem bilinForm_neg_J_row [DecidableEq ι] (x : ι ⊕ ι → R) (t) :
    bilinForm (-J ι ℤ) x ((↑) ∘ (-J ι ℤ t)) = x t := by
  cases t <;> simp [bilinForm_apply, mulVec, J, dotProduct, Matrix.one_apply]
theorem pullback_mul {μ : Type} (F : Matrix κ κ R) (u : Matrix κ κ' R) (v : Matrix κ' μ R) :
    (u * v)ᵀ * F * (u * v) = vᵀ * (uᵀ * F * u) * v := by
  simp only [transpose_mul, Matrix.mul_assoc]
end Matrix
section Similitude
variable [DecidableEq ι] {R : Type} [CommRing R] {u : Matrix (ι ⊕ ι) (ι ⊕ ι) R} {k : R}
theorem Matrix.similitude_map {S : Type} [CommRing S] (f : R →+* S)
    (similitude : uᵀ * J ι R * u = k • J ι R) :
    (u.map f)ᵀ * J ι S * u.map f = f k • J ι S := by
  rw [← map_J ι f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, similitude,
    map_smul' _ _ _ (map_mul f)]
end Similitude
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
instance : TopologicalSpace (SiegelSpace ι) := .induced val inferInstance
section
variable (τ : SiegelSpace ι)
def SiegelSpace.imPart : Matrix ι ι ℝ := τ.val.map Complex.im
end
variable [DecidableEq ι] (τ : SiegelSpace ι)
def SiegelSpace.realPeriodMatrix : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := fromBlocks τ.imPart 0 (τ.val.map re) 1
instance : Invertible τ.realPeriodMatrix :=
  (isUnit_fromBlocks_zero₁₂.2 ⟨τ.posDef_im.isUnit, isUnit_one⟩).invertible
def SiegelSpace.periodMap : (ι ⊕ ι → ℝ) ≃ₗ[ℝ] (ι → ℂ) :=
  τ.realPeriodMatrix.toLinearEquiv' inferInstance ≪≫ₗ (imReBasis ι).equivFun.symm
theorem SiegelSpace.repr_periodMap (x : ι ⊕ ι → ℝ) :
    (imReBasis ι).repr (τ.periodMap x) = τ.realPeriodMatrix *ᵥ x :=
  (imReBasis ι).equivFun.apply_symm_apply _
theorem SiegelSpace.periodMap_apply (x : ι ⊕ ι → ℝ) : τ.periodMap x =
    τ.val *ᵥ ofReal ∘ x ∘ .inl + ofReal ∘ x ∘ .inr :=
  (imReBasis ι).ext_elem <| by
    simp [↓repr_periodMap, realPeriodMatrix, imPart, mulVec, dotProduct, Matrix.one_apply]
theorem SiegelSpace.bilinForm_neg_J_eq_periodMap (x y : ι ⊕ ι → ℝ) : (bilinForm (-J ι ℤ) x y : ℝ) =
    ofReal ∘ x ∘ .inl ⬝ᵥ τ.periodMap y - ofReal ∘ y ∘ .inl ⬝ᵥ τ.periodMap x := by
  rw [periodMap_apply, periodMap_apply, dotProduct_add, dotProduct_add,
    τ.isSymm.dotProduct_mulVec_comm]
  simp [↓bilinForm_neg_J, dotProduct, mul_comm (y _ : ℂ)]
theorem SiegelSpace.periodMap_single (j : ι) : τ.periodMap (Pi.single (.inr j) 1) = Pi.single j 1 :=
  funext (by simp [periodMap_apply, mulVec, dotProduct, Pi.single_apply, apply_ite ofReal])
def SiegelSpace.complexStructure : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := τ.periodMap.complexStructure
theorem SiegelSpace.periodMap_complexStructure_mulVec (x : ι ⊕ ι → ℝ) :
    τ.periodMap (τ.complexStructure *ᵥ x) = I • τ.periodMap x :=
  τ.periodMap.apply_complexStructure_mulVec x
theorem SiegelSpace.complexStructure_mul_self : τ.complexStructure * τ.complexStructure = -1 :=
  τ.periodMap.complexStructure_mul_self
variable {τ} in
theorem SiegelSpace.eq_mulVec_periodMap_of_intertwines {κ m : Type} [Fintype κ] [DecidableEq κ]
    {e : (κ → ℝ) ≃ₗ[ℝ] (m → ℂ)} {φ : Matrix κ (ι ⊕ ι) ℝ}
    (hφ : e.complexStructure * φ = φ * τ.complexStructure) (x) :
    e (φ *ᵥ x) = (of fun k j ↦ e (φ *ᵥ Pi.single (.inr j) 1) k) *ᵥ τ.periodMap x := by
  let L := τ.periodMap.arrowCongr e φ.mulVecLin
  have hL (x) : e (φ *ᵥ x) = L (τ.periodMap x) := by simp [L]
  have map_I : ∀ z, L (I • z) = I • L z := τ.periodMap.surjective.forall.2 fun x ↦ by
    simp only [← LinearEquiv.apply_complexStructure_mulVec, ← hL, mulVec_mulVec, hφ,
      complexStructure]
  let L' : (ι → ℂ) →ₗ[ℂ] m → ℂ :=
    { L with map_smul' := fun ⟨a, b⟩ z ↦ by simp [mk_eq_add_mul_I, add_smul, mul_smul, map_I] }
  simpa only [hL, periodMap_single] using! (L'.toMatrix'_mulVec _).symm
theorem SiegelSpace.realPeriodMatrix_mul_complexStructure :
    τ.realPeriodMatrix * τ.complexStructure = -J ι ℝ * τ.realPeriodMatrix :=
  ext_iff_mulVec.2 fun x ↦ by
    simp [← mulVec_mulVec, ← repr_periodMap, periodMap_complexStructure_mulVec, J, neg_mulVec,
      fromBlocks_mulVec, funext_iff]
theorem SiegelSpace.complexStructure_eq_fromBlocks {X Y : Matrix ι ι ℝ}
    (hX : τ.val.map re = X) (hY : τ.imPart = Y) :
    τ.complexStructure = fromBlocks (Y⁻¹ * X) Y⁻¹ (-(Y + X * Y⁻¹ * X)) (-(X * Y⁻¹)) := by
  have : Invertible Y := hY ▸ τ.posDef_im.isUnit.invertible
  simpa [realPeriodMatrix, hX, hY, J, ← mul_assoc, fromBlocks_multiply, fromBlocks_neg, add_comm]
    using congr(fromBlocks Y⁻¹ 0 (-(X * Y⁻¹)) (1 : Matrix ι ι ℝ) *
      $τ.realPeriodMatrix_mul_complexStructure)
theorem SiegelSpace.inv_realPeriodMatrix :
    τ.realPeriodMatrix⁻¹ = τ.complexStructure * fromBlocks 0 0 1 0 + fromBlocks 0 0 0 1 :=
  inv_eq_right_inv <| by
    rw [mul_add, ← mul_assoc, realPeriodMatrix_mul_complexStructure]
    simp [realPeriodMatrix, J, fromBlocks_multiply, fromBlocks_neg, fromBlocks_add]
def SiegelSpace.bigPeriodMatrix : Matrix ι (ι ⊕ ι) ℂ := fromCols τ.val 1
theorem SiegelSpace.periodMap_eq (x : ι ⊕ ι → ℝ) : τ.periodMap x = τ.bigPeriodMatrix *ᵥ ofReal ∘ x := by
  simp [periodMap_apply, bigPeriodMatrix, fromCols_mulVec, Function.comp_def]
theorem SiegelSpace.bigPeriodMatrix_mul_complexStructure :
    τ.bigPeriodMatrix * τ.complexStructure.map ofReal = I • τ.bigPeriodMatrix := by
  ext i j
  simpa [periodMap_eq, Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, apply_ite ofReal,
    -Fintype.sum_sum_type] using congrFun (τ.periodMap_complexStructure_mulVec (Pi.single j 1)) i
def SiegelSpace.polarizationForm : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := J ι ℝ * τ.complexStructure
theorem SiegelSpace.polarizationForm_eq_conj_fromBlocks_imPart : τ.polarizationForm =
    (fromBlocks 1 0 (τ.val.map re) 1)ᵀ * fromBlocks τ.imPart 0 0 τ.imPart⁻¹ *
      fromBlocks 1 0 (τ.val.map re) 1 := by
  simp [polarizationForm, τ.complexStructure_eq_fromBlocks rfl rfl, J, fromBlocks_transpose,
    fromBlocks_multiply, (τ.isSymm.map re).eq, add_comm]
theorem SiegelSpace.posDef_polarizationForm : τ.polarizationForm.PosDef := by
  rw [polarizationForm_eq_conj_fromBlocks_imPart]
  exact (τ.posDef_im.fromBlocks_zero τ.posDef_im.inv).conjTranspose_mul_mul_same
    (mulVec_injective_of_isUnit (isUnit_fromBlocks_zero₁₂.2 ⟨isUnit_one, isUnit_one⟩))
theorem SiegelSpace.transpose_complexStructure_mul_J :
    τ.complexStructureᵀ * J ι ℝ = -(J ι ℝ * τ.complexStructure) := by
  have symm : τ.polarizationFormᵀ = τ.polarizationForm := τ.posDef_polarizationForm.isHermitian
  simpa [polarizationForm, J_transpose, neg_eq_iff_eq_neg] using symm
theorem SiegelSpace.exists_complexStructure_eq {j : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (nonneg : (J ι ℝ * j).PosSemidef)
    (square : j * j = -1) : ∃ τ : SiegelSpace ι, τ.complexStructure = j := by
  have posDef : (J ι ℝ * j).PosDef := nonneg.posDef_iff_isUnit.2 <|
    .of_mul_eq_one (j * J ι ℝ) (by simp [mul_assoc, ← mul_assoc j, square, J_squared])
  obtain ⟨C, D, A, B, rfl⟩ : ∃ C D A B, j = fromBlocks C D A B :=
    ⟨_, _, _, _, (fromBlocks_toBlocks j).symm⟩
  replace posDef : (fromBlocks (-A) (-B) C D).PosDef := by
    simpa [J, fromBlocks_multiply] using posDef
  have hD : D.PosDef := posDef.submatrix Sum.inr_injective
  have := hD.isUnit.invertible
  obtain ⟨-, -, symm : Cᵀ = -B, -⟩ := isHermitian_fromBlocks_iff.1 posDef.isHermitian
  obtain ⟨left, right, -⟩ : C * C + D * A = -1 ∧ C * D + D * B = 0 ∧ _ := by
    simpa only [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, neg_zero,
      fromBlocks_inj] using square
  obtain rfl : A = -(D⁻¹ + D⁻¹ * C * C) := by
    simpa [mul_add, mul_assoc, sub_eq_neg_add] using (have eqStep1 := eq_sub_of_add_eq' left; congr(D⁻¹ * ($eqStep1)))
  obtain rfl : B = -(D⁻¹ * C * D) := by
    simpa [mul_assoc] using (have eqStep1 := eq_neg_of_add_eq_zero_right right; congr(D⁻¹ * ($eqStep1)))
  have symmY : D⁻¹.IsSymm := hD.inv.isHermitian
  have symmX : (D⁻¹ * C).IsSymm := by simp [Matrix.IsSymm, symmY.eq, symm]
  let τ : SiegelSpace ι :=
    { val := .of fun i k ↦ ⟨(D⁻¹ * C) i k, D⁻¹ i k⟩
      isSymm := .ext fun i k ↦ Complex.ext (symmX.apply i k) (symmY.apply i k)
      posDef_im := hD.inv }
  exact ⟨τ, by simp [τ.complexStructure_eq_fromBlocks (X := D⁻¹ * C) (Y := D⁻¹) rfl rfl, mul_assoc]⟩
theorem SiegelSpace.exists_complexStructure_mul_eq {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ}
    (mul_self : j * j = -1) {R : Matrix (ι ⊕ ι) κ ℝ} (onto : R.mulVec.Surjective)
    (nonneg : (Rᵀ * J ι ℝ * R * j).PosSemidef) :
    ∃ τ : SiegelSpace ι, τ.complexStructure * R = R * j := by
  obtain ⟨S, inverse⟩ := mulVec_surjective_iff_exists_right_inverse.1 onto
  set G := Rᵀ * J ι ℝ * R * j
  let j' := R * j * S
  have cancel : Sᵀ * G = J ι ℝ * (R * j) := by
    simp [G, ← Matrix.mul_assoc, ← transpose_mul, inverse]
  have semidef : (J ι ℝ * j').PosSemidef := by
    simpa [cancel, j', ← Matrix.mul_assoc] using nonneg.conjTranspose_mul_mul_same S
  have symm : jᵀ * Rᵀ * -J ι ℝ * R = G := by
    simpa [G, J_transpose, Matrix.mul_assoc] using nonneg.isHermitian.eq
  have fixed : G * S * R = G := by rw [← symm, Matrix.mul_assoc _ R, inverse, Matrix.mul_one]
  have hom : j' * R = R * j := mul_right_injective_of_inv (-J ι ℝ) _ (by simp [J_squared]) <|
    calc J ι ℝ * (j' * R) = Sᵀ * (G * S * R) := by simp only [j', ← Matrix.mul_assoc, cancel]
      _ = J ι ℝ * (R * j) := by rw [fixed, cancel]
  have square : j' * j' = -1 :=
    calc j' * j' = R * (j * j) * S := by simp only [j', ← Matrix.mul_assoc, hom]
      _ = -1 := by simp [mul_self, inverse]
  obtain ⟨τ, hτ : τ.complexStructure = j'⟩ := exists_complexStructure_eq semidef square
  exact ⟨τ, by rw [hτ, hom]⟩
theorem SiegelSpace.complexStructure_injective : Function.Injective (complexStructure : SiegelSpace ι → _) := by
  intro τ τ' eq
  have parts : τ.realPeriodMatrix = τ'.realPeriodMatrix :=
    inv_inj (by simp only [inv_realPeriodMatrix, eq]) (isUnit_det_of_invertible _)
  apply SiegelSpace.ext
  apply Matrix.ext
  intro a b
  exact Complex.ext congr($parts (.inr a) (.inl b)) congr($parts (.inl a) (.inl b))
theorem SymplecticGroup.isUnit {R : Type} [CommRing R] (γ : symplecticGroup ι R) :
    IsUnit γ.1 :=
  (Group.isUnit γ).map (Submonoid.subtype _)
variable {k : Type} [CommRing k] [Algebra k ℝ] (γ : symplecticGroup ι k)
theorem SiegelSpace.exists_complexStructure_mul_eq_mul : ∃ τ' : SiegelSpace ι,
    τ'.complexStructure * γ.1.map (algebraMap k ℝ) =
      γ.1.map (algebraMap k ℝ) * τ.complexStructure := by
  set G := γ.1.map (algebraMap k ℝ)
  have mem : G ∈ symplecticGroup ι ℝ := SymplecticGroup.map_mem γ.2 _
  have form : τ.polarizationForm = Gᵀ * J ι ℝ * G * τ.complexStructure := by
    rw [SymplecticGroup.mem_iff'.1 mem, polarizationForm]
  exact exists_complexStructure_mul_eq τ.complexStructure_mul_self
    (mulVec_surjective_iff_isUnit.2 (SymplecticGroup.isUnit ⟨G, mem⟩))
    (form ▸ τ.posDef_polarizationForm.posSemidef)
instance : SMul (symplecticGroup ι k) (SiegelSpace ι) :=
  ⟨fun γ τ => (τ.exists_complexStructure_mul_eq_mul γ).choose⟩
theorem SiegelSpace.complexStructure_smul_mul : (γ • τ).complexStructure * γ.1.map (algebraMap k ℝ) =
    γ.1.map (algebraMap k ℝ) * τ.complexStructure :=
  (τ.exists_complexStructure_mul_eq_mul γ).choose_spec
theorem SiegelSpace.complexStructure_smul : (γ • τ).complexStructure =
    γ.1.map (algebraMap k ℝ) * τ.complexStructure * γ⁻¹.1.map (algebraMap k ℝ) := by
  simp [← complexStructure_smul_mul, mul_assoc, ← Matrix.map_mul, ← Submonoid.coe_mul]
instance : MulAction (symplecticGroup ι k) (SiegelSpace ι) where
  one_smul _ := complexStructure_injective (by simp [complexStructure_smul])
  mul_smul _ _ _ := complexStructure_injective (by simp [complexStructure_smul, mul_assoc])
theorem SiegelSpace.polarizationForm_smul :
    (γ.1.map (algebraMap k ℝ))ᵀ * (γ • τ).polarizationForm * γ.1.map (algebraMap k ℝ) =
      τ.polarizationForm := by
  simp only [polarizationForm, mul_assoc, complexStructure_smul_mul]
  rw [← mul_assoc, ← mul_assoc, SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem γ.2 _)]
theorem SiegelSpace.polarizationForm_inv_smul (γ : symplecticGroup ι ℝ) : (γ⁻¹ • τ).polarizationForm =
    γ.1ᵀ * τ.polarizationForm * γ.1 := by
  simpa using ((γ⁻¹ • τ).polarizationForm_smul γ).symm
def SiegelSpace.tangentMap : Matrix ι ι ℂ :=
  ((γ • τ).bigPeriodMatrix * (γ.1.map (algebraMap k ℝ)).map ofReal).toCols₂
theorem SiegelSpace.periodMap_smul (x : ι ⊕ ι → ℝ) : (γ • τ).periodMap (γ.1.map (algebraMap k ℝ) *ᵥ x) =
    τ.tangentMap γ *ᵥ τ.periodMap x := by
  simpa only [periodMap_eq, mulVec_single_one] using!
    eq_mulVec_periodMap_of_intertwines (τ.complexStructure_smul_mul γ) x
theorem SiegelSpace.bigPeriodMatrix_smul : (γ • τ).bigPeriodMatrix * (γ.1.map (algebraMap k ℝ)).map ofReal =
    τ.tangentMap γ * τ.bigPeriodMatrix := by
  ext i j
  simpa [periodMap_eq, Matrix.mul_apply, mulVec, dotProduct, Pi.single_apply, apply_ite ofReal,
    -Fintype.sum_sum_type] using congrFun (τ.periodMap_smul γ (Pi.single j 1)) i
def SiegelSpace.thetaTerm (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (n : ι → ℤ) : ℂ :=
  let a : ι → ℂ := fun j => x (.inl j)
  let b : ι → ℂ := fun j => x (.inr j)
  let u : ι → ℂ := fun j => n j + a j
  exp (π * I * (u ⬝ᵥ τ.val *ᵥ u + 2 * (u ⬝ᵥ (z + b)) - a ⬝ᵥ b))
def SiegelSpace.theta (x : ι ⊕ ι → ℝ) (z : ι → ℂ) : ℂ := ∑' n, τ.thetaTerm x z n
omit [DecidableEq ι] in
theorem SiegelSpace.theta_eq_one [IsEmpty ι] (x : ι ⊕ ι → ℝ) (z : ι → ℂ) : τ.theta x z = 1 := by
  simp [theta, thetaTerm]
end
namespace Matrix.symplecticGroup
variable [DecidableEq ι]
variable (ι) in
abbrev congruenceSubgroup (N : ℕ) : Subgroup (symplecticGroup ι ℤ) :=
  (symplecticGroup ι ℤ).subtype.congruenceSubgroup N
end Matrix.symplecticGroup
variable (ι) in
abbrev ThetaChar (M : ℕ) : Type := ι ⊕ ι → ZMod M
def ThetaChar.toReal {M : ℕ} (c : ThetaChar ι M) : ι ⊕ ι → ℝ := fun s => (c s).val / M
namespace SiegelSpace
variable (τ : SiegelSpace ι) (M : ℕ)
def thetaNull (c : ThetaChar ι M) : ℂ := τ.theta c.toReal 0
end SiegelSpace
variable {M N : ℕ}
def thetaRootOfUnity (M : ℕ) : ℂ := cexp (2 * π * I / (2 * M ^ 2 : ℕ))
theorem isPrimitiveRoot_thetaRootOfUnity [NeZero M] :
    IsPrimitiveRoot (thetaRootOfUnity M) (2 * M ^ 2) :=
  Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
namespace ThetaChar
def parity (c : ThetaChar ι M) : ThetaChar ι 2 := ZMod.cast ∘ c
def raiseLevel (M : ℕ) (c : ThetaChar ι N) : ThetaChar ι M := fun s => ((c s).val * (M / N) : ℕ)
omit [Fintype ι] in
theorem toReal_raiseLevel [NeZero M] (dvd : N ∣ M) (c : ThetaChar ι N) :
    (c.raiseLevel M).toReal = c.toReal := by
  obtain ⟨k, rfl⟩ := dvd
  obtain ⟨N_ne, k_ne⟩ := mul_ne_zero_iff.1 (NeZero.ne (N * k))
  have : NeZero N := ⟨N_ne⟩
  ext s
  have lt : (c s).val * k < N * k := Nat.mul_lt_mul_of_pos_right (c s).val_lt k_ne.bot_lt
  rw [toReal, toReal, raiseLevel, k.mul_div_cancel_left N_ne.bot_lt, ZMod.val_natCast_of_lt lt]
  simp [field, -ZMod.natCast_val]
end ThetaChar
variable (ι M) in
def cuspSupports : Set (Finset (ThetaChar ι M)) :=
  {T | ∀ s, ∃ c : ThetaChar ι 4, c.parity = s ∧ c.raiseLevel M ∈ T}
theorem exists_mem_cuspSupports_iff [NeZero M] {P : ThetaChar ι M → Prop} :
    (∃ T ∈ cuspSupports ι M, ∀ c ∈ T, P c) ↔
    ∀ s, ∃ c : ThetaChar ι 4, c.parity = s ∧ P (c.raiseLevel M) := by
  classical
  exact ⟨fun ⟨T, meets, hT⟩ s => (meets s).imp fun _ => .imp_right (hT _),
    fun hP => ⟨.filter P .univ, by simpa [cuspSupports], by simp⟩⟩
end
end

-- Lib.Topology.UniversalCover
section
open CategoryTheory Filter Set Topology unitInterval Path.Homotopic
variable {Y : Type} [TopologicalSpace Y] {U : Set Y} {x y : Y}
theorem IsSimplyConnected.homotopic (hU : IsSimplyConnected U) {γ δ : Path x y} (hγ : range γ ⊆ U)
    (hδ : range δ ⊆ U) : γ.Homotopic δ := by
  have := hU.simplyConnectedSpace
  let inside {η : Path x y} (hη : range η ⊆ U) :
      Path (⟨x, hγ γ.source_mem_range⟩ : U) ⟨y, hγ γ.target_mem_range⟩ :=
    { toFun t := ⟨η t, hη (mem_range_self t)⟩, source' := by simp, target' := by simp }
  exact (SimplyConnectedSpace.paths_homotopic (inside hγ) (inside hδ)).map
    ⟨_, continuous_subtype_val⟩
variable (Y) in
theorem FundamentalGroupoid.exists_equiv_map_trans [PathConnectedSpace Y] :
    ∃ (G : Type) (_ : Group G) (loop : ∀ {x y : Y}, Path.Homotopic.Quotient x y ≃ G),
      ∀ {x y z} (c : Path.Homotopic.Quotient x y) (d : Path.Homotopic.Quotient y z),
        loop (c.trans d) = loop c * loop d := by
  obtain ⟨o⟩ : Nonempty Y := inferInstance
  let p (x) := asIso (fromPath (.mk (PathConnectedSpace.somePath x o)))
  exact ⟨mk o ⟶ mk o, inferInstance, fun {x y} ↦ (p x).homCongr (p y),
    fun {x y z} ↦ (p x).homCongr_comp (p y) (p z)⟩
theorem Path.Homotopic.exists_cocycle [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (locally : ∀ y : Y, ∃ U ∈ 𝓝 y, IsSimplyConnected U) :
    ∃ β : ∀ a x : Y, Path.Homotopic.Quotient a x,
      (∀ a, ∀ᶠ x in 𝓝 a, ∀ᶠ y in 𝓝 x, (β a x).trans (β x y) = β a y) ∧
      ∀ {x y} (γ : Path x y) (s : I), ∀ᶠ t in 𝓝 s, β (γ s) (γ t) = .mk (γ.subpath s t) := by
  choose U near simple using locally
  have (a x : Y) : Nonempty (Path a x) := PathConnectedSpace.joined a x
  choose! δ inside using fun a ↦ (simple a).isPathConnected.joinedIn a (mem_of_mem_nhds (near a))
  simp only [← range_subset_iff] at inside
  let β (a x) : Path.Homotopic.Quotient a x := .mk (δ a x)
  have short {a x} (γ : Path a x) (hγ : range γ ⊆ U a) : β a x = .mk γ :=
    Quotient.eq.2 ((simple a).homotopic (inside a x (hγ γ.target_mem_range)) hγ)
  refine ⟨β, fun a ↦ ?cocycle, fun γ s ↦ ?pieces⟩
  case cocycle =>
    filter_upwards [near a, eventually_mem_nhds_iff.2 (near a)] with x mem inner
    filter_upwards [pathComponentIn_mem_nhds (inter_mem inner (near x))] with y ⟨γ, hγ⟩
    obtain ⟨in_a, in_x⟩ := subset_inter_iff.1 (range_subset_iff.2 hγ)
    rw [short γ in_x, ← Quotient.mk_trans,
      short ((δ a x).trans γ) (by simp [Path.trans_range, in_a, inside a x mem])]
  case pieces =>
    have stays : ∀ᶠ t in 𝓝 s, uIcc s t ⊆ γ ⁻¹' U (γ s) :=
      (tendsto_const_nhds.uIcc tendsto_id).eventually <|
        eventually_smallSets_subset.2 (γ.continuous.continuousAt (near _))
    exact stays.mono fun t stays ↦ short _ (by simpa)
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E Y]
include E
theorem ChartedSpace.exists_isSimplyConnected (y : Y) : ∃ U ∈ 𝓝 y, IsSimplyConnected U := by
  let e := chartAt E y
  obtain ⟨r, pos, small⟩ := Metric.mem_nhds_iff.1 (chart_target_mem_nhds E y)
  have := Metric.contractibleSpace_ball (x := e y) pos
  have := (e.symm.homeomorphOfImageSubsetSource small rfl).symm.contractibleSpace
  refine ⟨e.symm '' Metric.ball (e y) r, ?_, .ofContractible _⟩
  simpa [e] using e.symm.image_mem_nhds (mem_chart_target E y) (Metric.ball_mem_nhds _ pos)
variable (Y) in
theorem exists_simplyConnectedSpace_isCoveringMap [ConnectedSpace Y] :
    ∃ (S : Type) (_ : TopologicalSpace S) (π : S → Y), SimplyConnectedSpace S ∧
      IsCoveringMap π ∧ π.Surjective := by
  have := ChartedSpace.locallyPathConnectedSpace E Y
  have : PathConnectedSpace Y := .of_locallyPathConnectedSpace
  obtain ⟨G, _, loop, loop_trans⟩ := FundamentalGroupoid.exists_equiv_map_trans Y
  obtain ⟨β, cocycle, short⟩ :=
    exists_cocycle (ChartedSpace.exists_isSimplyConnected (Y := Y) E)
  obtain ⟨topology, covering, transport⟩ :=
    exists_isCoveringMap_of_mul_cocycle (κ := fun a x ↦ loop (β a x))
      (by simpa only [← loop_trans, loop.injective.eq_iff] using cocycle)
  have ends {x y} {e e' : Y × G} (γ : Path x y) (Γ : Path e e')
      (lifts : ∀ t, (Γ t).1 = γ t) : e'.2 = e.2 * loop (.mk γ) := by
    have piece (s) : ∀ᶠ t in 𝓝 s, (Γ t).2 = (Γ s).2 * loop (.mk (γ.subpath s t)) := by
      filter_upwards [short γ s, (Γ.continuousAt s).eventually (transport _)] with t short moved
      rwa [← short, ← lifts, ← lifts]
    have constant : IsLocallyConstant fun t ↦ (Γ t).2 * loop (.mk (γ.subpath t 1)) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun s ↦ (piece s).mono fun t eq ↦ ?_
      rw [eq, mul_assoc, ← loop_trans]
      exact (have eqStep1 := mk_subpath_trans_mk_subpath γ s t 1; congr(_ * loop ($eqStep1)))
    calc e'.2 = (Γ 1).2 * loop (.mk (γ.subpath 1 1)) := by rw [← (piece 1).self_of_nhds, Γ.target]
      _ = (Γ 0).2 * loop (.mk (γ.subpath 0 1)) := constant.apply_eq_of_preconnectedSpace 1 0
      _ = e.2 * loop (.mk γ) := by
          obtain ⟨f, rfl, rfl⟩ := γ
          simp
  have joined (e e' : Y × G) : Joined e e' := by
    obtain ⟨γ, hγ⟩ : ∃ γ : Path e.1 e'.1, loop (.mk γ) = e.2⁻¹ * e'.2 :=
      loop.surjective.comp Quotient.mk_surjective _
    obtain ⟨Γ, lifts, start⟩ := covering.exists_path_lifts γ e γ.source
    refine ⟨Γ, start, Prod.ext ?_ ?_⟩
    · exact (congrFun lifts 1).trans γ.target
    · simpa [hγ] using ends γ ⟨Γ, start, rfl⟩ (congrFun lifts)
  refine ⟨_, topology, _, ?_, covering, Prod.fst_surjective⟩
  refine simply_connected_iff_paths_homotopic'.2 ⟨⟨inferInstance, joined⟩, fun Γ Γ' ↦ ?_⟩
  have same : loop (.mk (Γ.map covering.continuous)) = loop (.mk (Γ'.map covering.continuous)) := by
    simpa using (ends (Γ.map covering.continuous) Γ fun _ ↦ rfl).symm.trans
      (ends (Γ'.map covering.continuous) Γ' fun _ ↦ rfl)
  exact Quotient.eq.1 (covering.injective_path_homotopic_map _ _ (loop.injective same))
theorem IsOpen.exists_simplyConnectedSpace_isCoveringMapOn [T2Space Y] (hU : IsOpen U)
    (connected : IsConnected U) : ∃ (S : Type) (_ : TopologicalSpace S) (π : S → Y),
      SimplyConnectedSpace S ∧ T2Space S ∧ IsCoveringMapOn π U ∧ range π = U := by
  let V : TopologicalSpace.Opens Y := ⟨U, hU⟩
  have : ConnectedSpace V := isConnected_iff_connectedSpace.1 connected
  obtain ⟨S, _, c, simple, hc, onto⟩ := exists_simplyConnectedSpace_isCoveringMap V E
  exact ⟨S, _, Subtype.val ∘ c, simple, hc.isSeparatedMap.t2Space hc.continuous,
    .of_isCoveringMap_subtype hU (fun z ↦ (c z).2) hc, (onto.range_comp _).trans Subtype.range_val⟩
end
