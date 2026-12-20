import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.DefFixed
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.Restricted

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- Nested.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter Topology
namespace TarskiDC.Nested
open TarskiDC.Defs

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} {S : K → Set (Fin n → K)} {lo hi : Fin n → K}

abbrev Family (S : K → Set (Fin n → K)) :=
  (Set.univ : Set K).Definable L
    {v : Fin 1 ⊕ Fin n → K | v ∘ Sum.inr ∈ S (v (.inl 0))}

def narrow (S : K → Set (Fin n → K)) (s : Finset (Fin n)) (a : Fin n → K)
    (t : K) : Set (Fin n → K) :=
  {x | x ∈ S t ∧ ∀ i : ↥s, |x i - a i| ≤ t}

def cut (S : K → Set (Fin n → K)) (i : Fin n) : Set K :=
  {b | ∃ t : K, 0 < t ∧ ∀ x ∈ S t, b ≤ x i}

theorem narrow_def (ha : Agrees K) (hs : Family S)
    (s : Finset (Fin n)) (a : Fin n → K) : Family (narrow S s a) := by
  apply conj hs
  apply allIdx
  intro i
  exact absle ha (sub ha (var (Sum.inr i.val)) (const (a i))) (var (Sum.inl 0))

omit [IsOrderedRing K] in
theorem cut_def (ha : Agrees K) (hs : Family S) (i : Fin n) :
    (Set.univ : Set K).Definable₁ L (cut S i) := by
  let p (v t : Fin 1 → K) := 0 < t 0 ∧ ∀ x ∈ S (t 0), v 0 ≤ x i
  have hp : D fun v : Fin 1 → K => ∃ t, p v t := by
    apply someVec p
    apply conj
    · simpa only [D, Set.compl_ofPred, not_le, Function.comp_apply] using
        (le ha (var (Sum.inr (0 : Fin 1) : Fin 1 ⊕ Fin 1)) (const 0)).compl
    · apply allVec (fun (v : (Fin 1 ⊕ Fin 1) → K) x => x ∈ S (v (.inr 0)) →
        v (.inl 0) ≤ x i)
      apply impl
      · exact hs.preimage_comp
          (Sum.map (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1) (id : Fin n → Fin n))
      · exact le ha (var (Sum.inl (Sum.inl 0) : (Fin 1 ⊕ Fin 1) ⊕ Fin n))
          (var (Sum.inr i : (Fin 1 ⊕ Fin 1) ⊕ Fin n))
  unfold Set.Definable₁
  unfold D at hp
  convert hp using 1
  ext v
  exact ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨t, ht⟩ => ⟨t 0, ht⟩⟩

variable (ha : Agrees K) (dc : DC K) (hs : Family S)
    (hne : ∀ t : K, 0 < t → (S t).Nonempty)
    (hmono : ∀ u t : K, 0 < u → u ≤ t → S u ⊆ S t)
    (hbox : ∀ t : K, 0 < t → ∀ x ∈ S t, ∀ i, lo i ≤ x i ∧ x i ≤ hi i)

include ha dc hs hne hmono hbox

theorem tighten (s : Finset (Fin n)) :
    ∃ a : Fin n → K, ∀ t : K, 0 < t → (narrow S s a t).Nonempty := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun t ht => ?_⟩
    obtain ⟨x, hx⟩ := hne t ht
    exact ⟨x, hx, fun i => False.elim (Finset.notMem_empty i.val i.property)⟩
  | @insert i s his ih =>
    obtain ⟨a, hnear⟩ := ih
    have hlow : lo i ∈ cut (narrow S s a) i :=
      ⟨1, one_pos, fun x hx => (hbox 1 one_pos x hx.1 i).1⟩
    have hhigh : hi i ∈ upperBounds (cut (narrow S s a) i) := by
      rintro b ⟨t, ht, hb⟩
      obtain ⟨x, hx⟩ := hnear t ht
      exact (hb x hx).trans (hbox t ht x hx.1 i).2
    obtain ⟨b, hb⟩ := definable_lub ha dc (cut_def ha (narrow_def ha hs s a) i)
      ⟨_, hlow⟩ ⟨_, hhigh⟩
    refine ⟨Function.update a i b, fun t ht => ?_⟩
    have hlt : ∃ c ∈ cut (narrow S s a) i, b - t < c := by
      by_contra! h
      exact (sub_lt_self b ht).not_ge (hb.2 h)
    obtain ⟨c, ⟨r, hr, hc⟩, hbc⟩ := hlt
    let u := min r t
    have hu : 0 < u := lt_min hr ht
    have hur : u ≤ r := min_le_left _ _
    have hut : u ≤ t := min_le_right _ _
    have hsmall : ∃ x ∈ narrow S s a u, x i < b + t := by
      by_contra! h
      exact (lt_add_of_pos_right b ht).not_ge (hb.1 ⟨u, hu, h⟩)
    obtain ⟨x, hx, hxi⟩ := hsmall
    have hcx := hc x ⟨hmono u r hu hur hx.1, fun j => (hx.2 j).trans hur⟩
    refine ⟨x, hmono u t hu hut hx.1, ?_⟩
    rintro ⟨j, hj⟩
    change |x j - Function.update a i b j| ≤ t
    rcases Finset.mem_insert.mp hj with rfl | h
    · rw [Function.update_self, abs_le]
      constructor <;> linarith only [hbc, hcx, hxi]
    · rw [Function.update_of_ne (show j ≠ i from fun he => his (he ▸ h))]
      exact (hx.2 ⟨j, h⟩).trans hut

theorem cluster :
    ∃ a : Fin n → K, ∀ t : K, 0 < t → ∃ x ∈ S t, ∀ i, |x i - a i| ≤ t := by
  obtain ⟨a, h⟩ := tighten ha dc hs hne hmono hbox Finset.univ
  refine ⟨a, fun t ht => ?_⟩
  obtain ⟨x, hx⟩ := h t ht
  exact ⟨x, hx.1, fun i => hx.2 ⟨i, Finset.mem_univ i⟩⟩

theorem intersection [TopologicalSpace K] [OrderTopology K]
    (hclosed : ∀ t : K, 0 < t → IsClosed (S t)) :
    ∃ a : Fin n → K, ∀ t : K, 0 < t → a ∈ S t := by
  obtain ⟨a, h⟩ := cluster ha dc hs hne hmono hbox
  choose! x hx hxa using h
  have hlim : Tendsto x (𝓝[>] (0 : K)) (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_order.mpr
    constructor
    · intro b hb
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with t ht
      linarith only [ht.2, (abs_le.mp (hxa t ht.1 i)).1]
    · intro b hb
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hb)] with t ht
      linarith only [ht.2, (abs_le.mp (hxa t ht.1 i)).2]
  refine ⟨a, fun t ht => (hclosed t ht).mem_of_tendsto hlim ?_⟩
  filter_upwards [Ioo_mem_nhdsGT ht] with u hu
  exact hmono u t hu.1 hu.2.le (hx u hu.1)

end TarskiDC.Nested
end
end

-- Extreme.lean
section
noncomputable section
open FirstOrder FirstOrder.Language OMA.TarskiH3
namespace TarskiDC.Extreme
open TarskiDC.Defs TarskiDC.Nested

variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {n : ℕ} {S : Set (Fin n → K)} {lo hi : Fin n → K} {f : (Fin n → K) → K}

def level (S : Set (Fin n → K)) (f : (Fin n → K) → K) (r : K) :
    Set (Fin n → K) := {x | x ∈ S ∧ f x ≤ r}

omit [IsOrderedRing K] in
theorem level_def (ha : Agrees K) (hs : (Set.univ : Set K).Definable L S)
    (hf : (Set.univ : Set K).DefinableFun L f) : Family (level S f) := by
  apply conj (hs.preimage_comp (Sum.inr : Fin n → Fin 1 ⊕ Fin n))
  let F (v : Fin 1 ⊕ Fin n → K) : Fin 2 → K := ![f (v ∘ Sum.inr), v (.inl 0)]
  have hF : (Set.univ : Set K).DefinableMap L F := by
    intro i
    fin_cases i
    · exact hf.comp (g := fun v : Fin 1 ⊕ Fin n → K => v ∘ Sum.inr)
        (fun i => Set.DefinableFun.proj L (i := Sum.inr i))
    · exact Set.DefinableFun.proj L (i := Sum.inl 0)
  exact (le ha (var (0 : Fin 2)) (var (1 : Fin 2))).preimage_map hF

omit [IsOrderedRing K] in
theorem lower_def (ha : Agrees K) (hd : Family (level S f)) :
    (Set.univ : Set K).Definable₁ L (lowerBounds (f '' S)) := by
  let p (b : Fin 1 → K) (v : Fin 1 ⊕ Fin n → K) :=
    v ∘ Sum.inr ∈ level S f (v (.inl 0)) → b 0 ≤ v (.inl 0)
  have h : D fun b => ∀ v, p b v := by
    apply allVec p
    apply impl
    · exact hd.preimage_comp (Sum.inr : Fin 1 ⊕ Fin n → Fin 1 ⊕ (Fin 1 ⊕ Fin n))
    · exact le ha (var (Sum.inl 0 : Fin 1 ⊕ (Fin 1 ⊕ Fin n)))
        (var (Sum.inr (Sum.inl 0)))
  unfold Set.Definable₁
  unfold D at h
  convert h using 1
  ext b
  constructor
  · intro hb v hv
    exact (hb (Set.mem_image_of_mem f hv.1)).trans hv.2
  · rintro h _ ⟨x, hx, rfl⟩
    exact h (Sum.elim (fun _ => f x) x) ⟨hx, le_rfl⟩

def below (S : Set (Fin n → K)) (f : (Fin n → K) → K) (t : K) :
    Set (Fin n → K) := {x | ∃ r : Fin 1 → K, r 0 * t ≤ -1 ∧ x ∈ level S f (r 0)}

omit [IsOrderedRing K] in
theorem below_def (ha : Agrees K) (hd : Family (level S f)) : Family (below S f) := by
  apply someVec (fun (v : Fin 1 ⊕ Fin n → K) (r : Fin 1 → K) =>
    r 0 * v (.inl 0) ≤ -1 ∧ v ∘ Sum.inr ∈ level S f (r 0))
  apply conj
  · exact le ha (mul ha (var (Sum.inr 0 : (Fin 1 ⊕ Fin n) ⊕ Fin 1))
      (var (Sum.inl (Sum.inl 0)))) (const (-1))
  · exact hd.preimage_comp (Sum.elim (Sum.inr : Fin 1 → (Fin 1 ⊕ Fin n) ⊕ Fin 1)
      (fun i => Sum.inl (Sum.inr i)))

omit [L.Structure K] in
theorem below_eq {t : K} (ht : 0 < t) : below S f t = level S f (-1 / t) := by
  ext x
  constructor
  · rintro ⟨r, hr, hx, h⟩
    exact ⟨hx, h.trans ((le_div_iff₀ ht).mpr hr)⟩
  · intro hx
    exact ⟨fun _ => -1 / t, (le_div_iff₀ ht).mp le_rfl, hx⟩

omit [IsOrderedRing K] in
theorem shift_def (ha : Agrees K) (hd : Family (level S f)) (b : K) :
    Family (fun t => level S f (b + t)) := by
  let F (v : Fin 1 ⊕ Fin n → K) : Fin 1 ⊕ Fin n → K :=
    Sum.elim (fun _ => b + v (.inl 0)) (v ∘ Sum.inr)
  have hF : (Set.univ : Set K).DefinableMap L F := by
    rintro (i|i)
    · exact Set.TermDefinable.definable_tupleGraph _ _
        (add ha (const b) (var (Sum.inl 0 : Fin 1 ⊕ Fin n)))
    · exact Set.DefinableFun.proj L (i := Sum.inr i)
  exact hd.preimage_map hF

omit [IsOrderedRing K] in
theorem neg_def (ha : Agrees K) (hf : (Set.univ : Set K).DefinableFun L f) :
    (Set.univ : Set K).DefinableFun L (fun x => -f x) := by
  have hneg : (Set.univ : Set K).DefinableFun L (fun v : Fin 1 → K => -v 0) :=
    Set.TermDefinable.definable_tupleGraph _ _ (neg ha (var 0))
  exact hneg.comp (g := fun x (_ : Fin 1) => f x) (fun _ => hf)

variable [TopologicalSpace K] [OrderTopology K] (ha : Agrees K) (dc : DC K)
    (hbox : ∀ x ∈ S, ∀ i, lo i ≤ x i ∧ x i ≤ hi i)

include ha dc hbox in

theorem bounded_below (hd : Family (level S f)) (hc : ∀ r, IsClosed (level S f r)) :
    BddBelow (f '' S) := by
  by_contra h
  have hne (t : K) (ht : 0 < t) : (below S f t).Nonempty := by
    rw [below_eq ht]
    obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := not_bddBelow_iff.mp h (-1 / t)
    exact ⟨x, hx, hlt.le⟩
  have hm (u t : K) (hu : 0 < u) (hut : u ≤ t) : below S f u ⊆ below S f t := by
    have ht := hu.trans_le hut
    rw [below_eq hu, below_eq ht]
    have hle : -1 / u ≤ -1 / t := by
      simpa only [neg_div, one_div] using neg_le_neg ((inv_le_inv₀ ht hu).mpr hut)
    exact fun _ hx => ⟨hx.1, hx.2.trans hle⟩
  obtain ⟨x, hx⟩ := intersection ha dc (below_def ha hd) hne hm
    (fun t ht y hy => hbox y ((below_eq ht) ▸ hy : y ∈ level S f (-1 / t)).1)
    (fun t ht => by rw [below_eq ht]; exact hc _)
  have hp : 0 < |f x| + 1 := by positivity
  have hp' := inv_pos.mpr hp
  have hz := hx _ hp'
  rw [below_eq hp'] at hz
  have bad := hz.2
  rw [div_inv_eq_mul, neg_one_mul] at bad
  linarith only [bad, neg_le_abs (f x)]

include ha dc hbox in
theorem minimum_sublevels (hne : S.Nonempty) (hd : Family (level S f))
    (hc : ∀ r, IsClosed (level S f r)) :
    ∃ a ∈ S, ∀ x ∈ S, f a ≤ f x := by
  obtain ⟨b, hb⟩ := definable_lub ha dc (lower_def ha hd)
    (bounded_below ha dc hbox hd hc) (hne.image f).bddAbove_lowerBounds
  have hg := isLUB_lowerBounds.mp hb
  have hex (t : K) (ht : 0 < t) : (level S f (b + t)).Nonempty := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, hlt⟩ := hg.exists_between (lt_add_of_pos_right b ht)
    exact ⟨x, hx, hlt.le⟩
  obtain ⟨a, h⟩ := intersection ha dc (shift_def ha hd b) hex
    (fun _ _ _ hut _ hx => ⟨hx.1, hx.2.trans (add_le_add_right hut b)⟩)
    (fun _ _ y hy => hbox y hy.1) (fun _ _ => hc _)
  refine ⟨a, (h 1 one_pos).1, fun x hx => le_trans ?_ (hg.1 (Set.mem_image_of_mem f hx))⟩
  by_contra! hlt
  obtain ⟨c, hbc, hca⟩ := exists_between hlt
  linarith only [(h _ (sub_pos.mpr hbc)).2, hca]

include ha dc hbox in
theorem minimum (hne : S.Nonempty) (hs : (Set.univ : Set K).Definable L S)
    (hclosed : IsClosed S) (hf : (Set.univ : Set K).DefinableFun L f)
    (hcont : ContinuousOn f S) :
    ∃ a ∈ S, ∀ x ∈ S, f a ≤ f x :=
  minimum_sublevels ha dc hbox hne (level_def ha hs hf)
    (fun _ => hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic)

include ha dc hbox in
theorem maximum (hne : S.Nonempty) (hs : (Set.univ : Set K).Definable L S)
    (hclosed : IsClosed S) (hf : (Set.univ : Set K).DefinableFun L f)
    (hcont : ContinuousOn f S) :
    ∃ a ∈ S, ∀ x ∈ S, f x ≤ f a := by
  obtain ⟨a, hx, h⟩ := minimum ha dc hbox hne hs hclosed (neg_def ha hf) hcont.neg
  exact ⟨a, hx, fun y hy => neg_le_neg_iff.mp (h y hy)⟩

include ha dc hbox in

theorem bounded (hs : (Set.univ : Set K).Definable L S) (hclosed : IsClosed S)
    (hf : (Set.univ : Set K).DefinableFun L f) (hcont : ContinuousOn f S) :
    BddBelow (f '' S) ∧ BddAbove (f '' S) := by
  refine ⟨bounded_below ha dc hbox (level_def ha hs hf)
    (fun _ => hcont.preimage_isClosed_of_isClosed hclosed isClosed_Iic), ?_⟩
  obtain ⟨b, hb⟩ := bounded_below ha dc hbox (level_def ha hs (neg_def ha hf))
    (fun _ => hcont.neg.preimage_isClosed_of_isClosed hclosed isClosed_Iic)
  refine ⟨-b, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hbx : b ≤ -f x := hb (Set.mem_image_of_mem (fun y => -f y) hx)
  simpa only [neg_neg] using neg_le_neg hbx

end TarskiDC.Extreme
end
end
