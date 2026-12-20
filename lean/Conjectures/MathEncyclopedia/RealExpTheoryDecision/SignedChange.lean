import Mathlib
import Conjectures.MathEncyclopedia.RealExpTheoryDecision.OrderedPoly

/- SPDX-License-Identifier: Apache-2.0
Adapted from Evan Sinclair Smith's formalization with OpenAI Codex.
https://github.com/evnsnclr/tarski-exponential/tree/1c54b50c1ae46677805bd24dca0f8018a317d6cc
Changes for v4.36.0 and Goldbach include regrouping modules, imports,
visibility, API updates, and explicit proofs and instances.
See Reduction for attribution and the Apache 2.0 license link.
-/

-- SignedCut.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {M K : Type} [Field M] [LinearOrder M] [IsOrderedRing M]
    [Field K] [LinearOrder K] [IsOrderedRing K]

def CountDef (K : Type) [L.Structure K] (I : K → ℕ) : Prop :=
  ∀ k : ℕ, (Set.univ : Set K).Definable₁ L {x | k ≤ I x}

def Wide (f : M →+* K) (q : K) : Prop :=
  (∀ x, f x < q → ∃ y, f x < f y ∧ f y < q) ∧
  (∀ x, q < f x → ∃ y, q < f y ∧ f y < f x)

section topology
variable [TopologicalSpace K] [OrderTopology K]

def LocalDecrease (I : K → ℕ) (q : K) : Prop :=
  ∀ᶠ t in 𝓝 q, (t ≤ q → I q ≤ I t) ∧ (q ≤ t → I t ≤ I q)

def Jump (I : K → ℕ) (q : K) : Prop :=
  (∀ᶠ t in 𝓝[<] q, I q < I t) ∨ (∀ᶠ t in 𝓝[>] q, I t < I q)

theorem global_decrease [L.Structure K] (a : Agrees K) (dc : DC K)
    {I : K → ℕ} (hd : CountDef K I) {l r : K}
    (hloc : ∀ q ∈ Set.Icc l r, LocalDecrease I q) : AntitoneOn I (Set.Icc l r) := by
  intro x hx y hy hxy
  by_contra! ht
  let S : Set K := {u | u ∈ Set.Icc x y ∧ ¬ I y ≤ I u}
  have ds : (Set.univ : Set K).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const x) (Defs.var (0 : Fin 1)))
      (Defs.le a (Defs.var (0 : Fin 1)) (Defs.const y))) (hd (I y)).compl
  have hxs : x ∈ S := ⟨⟨le_rfl, hxy⟩, ht.not_ge⟩
  obtain ⟨s,hs⟩ := definable_lub a dc ds ⟨x,hxs⟩ ⟨y,fun _ h => h.1.2⟩
  have hxs' := hs.1 hxs
  have hsy : s ≤ y := hs.2 (fun _ h => h.1.2)
  obtain ⟨u,v,⟨hu,hv⟩,hdec⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hloc s ⟨hx.1.trans hxs', hsy.trans hy.2⟩)
  by_cases h : I y ≤ I s
  · apply hu.not_ge
    apply hs.2
    intro z hz
    by_contra! hz'
    have hzs := hs.1 hz
    exact hz.2 (h.trans ((hdec ⟨hz',hzs.trans_lt hv⟩).1 hzs))
  · have hlt : s < y := hsy.lt_of_ne (fun e => h (by rw [e]))
    obtain ⟨w,hsw,hw⟩ := exists_between (lt_min hlt hv)
    obtain ⟨hwy,hwv⟩ := lt_min_iff.mp hw
    have hi := (hdec ⟨hu.trans hsw,hwv⟩).2 hsw.le
    exact hsw.not_ge (hs.1 ⟨⟨hxs'.trans hsw.le,hwy.le⟩,fun h' => h (h'.trans hi)⟩)

theorem jump_threshold {I : K → ℕ} {l r q : K} (h : AntitoneOn I (Set.Icc l r))
    (hl : l < q) (hr : q < r) (hj : Jump I q) :
    ∃ k : ℕ, (∀ x ∈ Set.Icc l r, x < q → k ≤ I x) ∧
      (∀ x ∈ Set.Icc l r, q < x → I x < k) := by
  have hq : q ∈ Set.Icc l r := ⟨hl.le,hr.le⟩
  rcases hj with hj|hj
  · refine ⟨I q + 1,?_,fun x hx hx' => Nat.lt_succ_of_le (h hq hx hx'.le)⟩
    intro x hx hx'
    obtain ⟨t,ht,hxt⟩ := (hj.and (show ∀ᶠ t in 𝓝[<] q, x < t ∧ t < q from
      Ioo_mem_nhdsLT hx')).exists
    exact Nat.succ_le_of_lt (ht.trans_le
      (h hx ⟨hx.1.trans hxt.1.le,(hxt.2.trans hr).le⟩ hxt.1.le))
  · refine ⟨I q,fun x hx hx' => h hx hq hx'.le,?_⟩
    intro x hx hx'
    obtain ⟨t,ht,hxt⟩ := (hj.and (show ∀ᶠ t in 𝓝[>] q, q < t ∧ t < x from
      Ioo_mem_nhdsGT hx')).exists
    exact (h ⟨(hl.trans hxt.1).le,hxt.2.le.trans hx.2⟩ hx hxt.2.le).trans_lt ht

theorem descend_jump [L.Structure M] [L.Structure K]
    (a : Agrees M) (b : Agrees K) (dm : DC M) (dk : DC K)
    (f : M →+* K) (hf : StrictMono f) {J : M → ℕ} {I : K → ℕ}
    (hdm : CountDef M J) (hdk : CountDef K I) (he : ∀ x, J x = I (f x))
    {l r : M} {q : K} (hl : f l < q) (hr : q < f r) (hw : Wide f q)
    (hloc : ∀ z ∈ Set.Icc (f l) (f r), LocalDecrease I z) (hj : Jump I q) :
    ∃ x, f x = q := by
  obtain ⟨k,hlo,hhi⟩ := jump_threshold (global_decrease b dk hdk hloc) hl hr hj
  let S : Set M := {x | x ∈ Set.Icc l r ∧ k ≤ J x}
  have ds : (Set.univ : Set M).Definable₁ L S :=
    Defs.conj (Defs.conj (Defs.le a (Defs.const l) (Defs.var (0 : Fin 1)))
      (Defs.le a (Defs.var (0 : Fin 1)) (Defs.const r))) (hdm k)
  have hlr := (hl.trans hr).le
  have hlS : l ∈ S := ⟨⟨le_rfl,hf.le_iff_le.mp hlr⟩,
    by rw [he]; exact hlo _ ⟨le_rfl,hlr⟩ hl⟩
  obtain ⟨s,hs⟩ := definable_lub a dm ds ⟨l,hlS⟩ ⟨r,fun _ h => h.1.2⟩
  refine ⟨s,le_antisymm ?_ ?_⟩
  · by_contra! h
    obtain ⟨t,ht,hst⟩ := hw.2 _ h
    apply hst.not_ge
    apply hf.monotone
    apply hs.2
    intro x hx
    apply hf.le_iff_le.mp
    by_contra! htx
    have h' := hhi (f x) ⟨hf.monotone hx.1.1,hf.monotone hx.1.2⟩ (ht.trans htx)
    rw [← he] at h'
    exact h'.not_ge hx.2
  · by_contra! h
    obtain ⟨t,hst,ht⟩ := hw.1 _ h
    have hlt := (hf.monotone (hs.1 hlS)).trans hst.le
    have htr := (ht.trans hr).le
    have htS : t ∈ S := ⟨⟨hf.le_iff_le.mp hlt,hf.le_iff_le.mp htr⟩,
      by rw [he]; exact hlo _ ⟨hlt,htr⟩ ht⟩
    exact hst.not_ge (hf.monotone (hs.1 htS))

end topology
end TarskiDC.Reg.Signed
end
end

-- SignedCount.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3
variable {M K : Type} {n : ℕ}

def fiber (C : Set (Fin n → K)) (p : Fin n) (t : K) : Set (Fin n → K) :=
  {x | x ∈ C ∧ x p = t}

def sites (C : Set (Fin n → K)) (p : Fin n) (W : Bool → Set (Fin n → K)) (t : K) :
    Set ((Fin n → K) × Bool) := {z | z.1 ∈ fiber C p t ∧ z.1 ∈ W z.2}

def count (C : Set (Fin n → K)) (p : Fin n) (W : Bool → Set (Fin n → K)) (t : K) :=
  (sites C p W t).ncard

variable {C : Set (Fin n → K)} {p : Fin n} {W : Bool → Set (Fin n → K)}

theorem sites_finite {t : K} (h : (fiber C p t).Finite) :
    (sites C p W t).Finite :=
  (h.prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset fun _ hz => ⟨hz.1, trivial⟩

theorem count_eq (f : M → K) (hf : Function.Injective f)
    {D : Set (Fin n → M)} {V : Bool → Set (Fin n → M)}
    (hC : ∀ x, x ∈ D ↔ f ∘ x ∈ C) (hW : ∀ b x, x ∈ V b ↔ f ∘ x ∈ W b)
    (t : M) (hback : ∀ x ∈ fiber C p (f t), ∃ y, f ∘ y = x) :
    count D p V t = count C p W (f t) := by
  refine Set.ncard_congr (fun z _ => (f ∘ z.1, z.2)) ?_ ?_ ?_
  · rintro ⟨x,b⟩ ⟨⟨hx,hp⟩,hw⟩
    exact ⟨⟨(hC _).mp hx,congrArg f hp⟩,(hW _ _).mp hw⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ _ _ h
    obtain ⟨he,rfl⟩ := Prod.mk.inj h
    exact Prod.ext (funext fun i => hf (congrFun he i)) rfl
  · rintro ⟨x,b⟩ ⟨hx,hw⟩
    obtain ⟨y,rfl⟩ := hback x hx
    exact ⟨(y,b),⟨⟨(hC _).mpr hx.1,hf hx.2⟩,(hW _ _).mpr hw⟩,rfl⟩

theorem count_iff (t : K) (k : ℕ) (h : (fiber C p t).Finite) :
    k ≤ count C p W t ↔
      ∃ (b : Fin k → Bool) (v : Fin k × Fin n → K),
        (∀ i, ((fun j => v (i,j)), b i) ∈ sites C p W t) ∧
        Function.Injective (fun i => ((fun j => v (i,j)), b i)) := by
  classical
  let := (sites_finite (W := W) h).fintype
  change k ≤ (sites C p W t).ncard ↔ _
  have hcard : k ≤ (sites C p W t).ncard ↔ Nonempty (Fin k ↪ ↥(sites C p W t)) := by
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_fin, Set.fintypeCard_eq_ncard]
  rw [hcard]
  constructor
  · rintro ⟨e⟩
    exact ⟨fun i => (e i).val.2, fun z => (e z.1).val.1 z.2, fun i => (e i).property,
      fun i j hij => e.injective (Subtype.ext hij)⟩
  · rintro ⟨b,v,hv,hi⟩
    exact ⟨⟨fun i => ⟨_,hv i⟩,fun i j hij => hi (congrArg Subtype.val hij)⟩⟩

variable [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    {α β : Type}

omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem const_prop (P : Prop) : Defs.D fun _ : α → K => P := by
  by_cases h : P
  · simp [Defs.D, h]
  · simp [Defs.D, h]

omit [Field K] [LinearOrder K] [IsOrderedRing K] in
theorem exists_idx [Finite β] {P : (α → K) → β → Prop} (h : ∀ i, Defs.D fun v => P v i) :
    Defs.D fun v => ∃ i, P v i := by
  simp only [Defs.D, Set.ofPred_exists]
  exact Set.definable_iUnion_of_finite h

omit [IsOrderedRing K] in
theorem inj_def (a : Agrees K) {k : ℕ} (b : Fin k → Bool) (u : Fin k × Fin n → α) :
    Defs.D fun v : α → K => Function.Injective (fun i => ((fun j => v (u (i,j))), b i)) := by
  change Defs.D fun v : α → K => ∀ i j, ((fun l => v (u (i,l))),b i) =
    ((fun l => v (u (j,l))),b j) → i = j
  apply Defs.allIdx
  intro i
  apply Defs.allIdx
  intro j
  apply Defs.impl _ (const_prop (i = j))
  simp only [Prod.mk.injEq, funext_iff]
  apply Defs.conj _ (const_prop (b i = b j))
  exact Defs.allIdx fun l => defeq_term a (Defs.var _) (Defs.var _)

omit [IsOrderedRing K] in
theorem count_def (a : Agrees K) (hC : (Set.univ : Set K).Definable L C)
    (hW : ∀ b, (Set.univ : Set K).Definable L (W b)) (hfin : ∀ t, (fiber C p t).Finite) :
    CountDef K (count C p W) := by
  intro k
  unfold Set.Definable₁
  simp only [Set.mem_ofPred_eq, count_iff _ _ (hfin _)]
  apply exists_idx
  intro b
  apply Defs.someVec (fun (v : Fin 1 → K) (w : Fin k × Fin n → K) =>
    (∀ i, ((fun j => w (i,j)), b i) ∈ sites C p W (v 0)) ∧
      Function.Injective (fun i => ((fun j => w (i,j)), b i)))
  apply Defs.conj _ (inj_def a b Sum.inr)
  apply Defs.allIdx
  intro i
  let u := fun j => (Sum.inr (i,j) : Fin 1 ⊕ Fin k × Fin n)
  exact Defs.conj (Defs.conj (hC.preimage_comp u)
      (defeq_term a (Defs.var (u p)) (Defs.var (Sum.inl 0))))
    ((hW (b i)).preimage_comp u)

end TarskiDC.Reg.Signed
end
end

-- SignedCover.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n : ℕ}
    {C : Set (Fin n → K)} {p : Fin n} {q : K}

def CompactData (C : Set (Fin n → K)) : Prop :=
  (Set.univ : Set K).Definable L C ∧ IsClosed C ∧
    ∃ (l u : Fin n → K), ∀ x ∈ C, ∀ i, l i ≤ x i ∧ x i ≤ u i

theorem eventual_subset (a : Agrees K) (dc : DC K) (hc : CompactData C)
    {V : Set (Fin n → K)} (hv : (Set.univ : Set K).Definable L V)
    (ho : IsOpen V) (hcov : fiber C p q ⊆ V) : ∀ᶠ t in 𝓝 q, fiber C p t ⊆ V := by
  let S := fun u : K => {x | x ∈ C ∧ x ∉ V ∧ |x p - q| ≤ u}
  have hs : Nested.Family S := by
    let i := (Sum.inr : Fin n → Fin 1 ⊕ Fin n)
    exact Defs.conj (hc.1.preimage_comp i) (Defs.conj (hv.compl.preimage_comp i)
      (Defs.absle a (Defs.sub a (Defs.var (i p)) (Defs.const q)) (Defs.var (Sum.inl 0))))
  have hcl (u : K) : IsClosed (S u) :=
    hc.2.1.inter (ho.isClosed_compl.inter
      (isClosed_le ((continuous_apply p).sub continuous_const).abs continuous_const))
  by_cases h : ∀ u : K, 0 < u → (S u).Nonempty
  · obtain ⟨l,b,hbox⟩ := hc.2.2
    obtain ⟨x,hx⟩ := Nested.intersection a dc hs h
      (fun _ _ _ h y hy => ⟨hy.1,hy.2.1,hy.2.2.trans h⟩)
      (fun _ _ y hy => hbox y hy.1) (fun u _ => hcl u)
    have he : x p = q := by
      by_contra he'
      have hp := abs_pos.mpr (sub_ne_zero.mpr he')
      exact (half_lt_self hp).not_ge (hx _ (half_pos hp)).2.2
    exact ((hx 1 one_pos).2.1 (hcov ⟨(hx 1 one_pos).1,he⟩)).elim
  · obtain ⟨u,hh⟩ := not_forall.mp h
    have hu : 0 < u := by
      by_contra hnu
      exact hh fun hpos => (hnu hpos).elim
    have he : ¬(S u).Nonempty := fun hne => hh fun _ => hne
    filter_upwards [eventually_abs_sub_lt q hu] with t ht
    rintro x ⟨hx,hp⟩
    by_contra h'
    exact he ⟨x,hx,h',by rw [hp]; exact ht.le⟩

structure Chart (C : Set (Fin n → K)) (p : Fin n) (q : K) (x : Fin n → K) where
  path : K → Fin n → K
  radius : K
  pos : 0 < radius
  through : path q = x
  cont : ContinuousAt path q
  local_data : ∀ᶠ t in 𝓝 q, path t ∈ fiber C p t ∧
    ∀ y ∈ fiber C p t, (∀ i, |y i - x i| < radius) → path t = y

theorem charts_cover (a : Agrees K) (dc : DC K) (hc : CompactData C)
    (hfin : (fiber C p q).Finite)
    (F : ∀ z : ↥(fiber C p q), Chart C p q z.val) :
    ∀ᶠ t in 𝓝 q, Function.Injective (fun z => (F z).path t) ∧
      (∀ z, (F z).path t ∈ fiber C p t) ∧
      (∀ x ∈ fiber C p t, ∃ z, (F z).path t = x) := by
  classical
  let A := ↥(fiber C p q)
  let : Fintype A := hfin.fintype
  let V := {y : Fin n → K | ∃ z : A, ∀ i, |y i - z.val i| < (F z).radius}
  have hv : (Set.univ : Set K).Definable L V := by
    apply exists_idx
    intro z
    apply Defs.allIdx
    intro i
    simp only [abs_lt]
    have lt_def {u v : (Fin n → K) → K} (hu : Defs.Td u) (hw : Defs.Td v) :
        Defs.D fun x => u x < v x := by
      simpa only [Defs.D, Set.compl_ofPred, not_le] using (Defs.le a hw hu).compl
    have hd := Defs.sub a (Defs.var (α := Fin n) i) (Defs.const (z.val i))
    exact Defs.conj (lt_def (Defs.const _) hd) (lt_def hd (Defs.const _))
  have ho : IsOpen V := by
    simp only [V, Set.ofPred_exists, Set.ofPred_forall]
    exact isOpen_iUnion fun z => isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).sub continuous_const).abs continuous_const
  have hcov : fiber C p q ⊆ V := by
    intro x hx
    exact ⟨⟨x,hx⟩, fun i => by simpa using (F ⟨x,hx⟩).pos⟩
  have hinj : ∀ᶠ t in 𝓝 q, Function.Injective (fun z => (F z).path t) := by
    suffices hh : ∀ᶠ t in 𝓝 q, ∀ (z y : A), (F z).path t = (F y).path t → z = y by
      exact hh.mono fun _ h _ _ => h _ _
    refine eventually_all.mpr fun z => eventually_all.mpr fun y => ?_
    by_cases he : z = y
    · exact Eventually.of_forall fun _ _ => he
    have hne : (F z).path q ≠ (F y).path q := by
      rw [(F z).through,(F y).through]
      exact fun h => he (Subtype.ext h)
    exact (((F z).cont.ne_iff_eventually_ne (F y).cont).mp hne).mono fun _ h hv => (h hv).elim
  filter_upwards [hinj,eventual_subset a dc hc hv ho hcov,
    eventually_all.mpr (fun z => (F z).local_data)] with t hi hcov' ht
  refine ⟨hi, fun z => (ht z).1, fun x hx => ?_⟩
  obtain ⟨z,hz⟩ := hcov' hx
  exact ⟨z, (ht z).2 x hx hz⟩

end TarskiDC.Reg.Signed
end
end

-- SignedChange.lean
section
noncomputable section
namespace TarskiDC.Reg.Signed
open FirstOrder FirstOrder.Language OMA.TarskiH3 Filter
open scoped Topology
variable {K : Type} [L.Structure K] [Field K] [LinearOrder K] [IsOrderedRing K]
    [TopologicalSpace K] [OrderTopology K] {n : ℕ}
    {C : Set (Fin n → K)} {p : Fin n} {q : K}

def Stable (W : Bool → Set (Fin n → K)) (q : K) (x : Fin n → K) (γ : K → Fin n → K) :=
  ∀ᶠ t in 𝓝 q, (t ≤ q → ∀ b, x ∈ W b → γ t ∈ W b) ∧
    (q ≤ t → ∀ b, γ t ∈ W b → x ∈ W b)

def Falls (W : Bool → Set (Fin n → K)) (q : K) (x : Fin n → K) (γ : K → Fin n → K) :=
  (∃ b, x ∉ W b ∧ ∀ᶠ t in 𝓝[<] q, γ t ∈ W b) ∨
  (∃ b, x ∈ W b ∧ ∀ᶠ t in 𝓝[>] q, γ t ∉ W b)

def labels (F : ∀ z : ↥(fiber C p q), Chart C p q z.val) (W : Bool → Set (Fin n → K))
    (t : K) : Set (↥(fiber C p q) × Bool) := {u | (F u.1).path t ∈ W u.2}

theorem labels_count (a : Agrees K) (dc : DC K) (hc : CompactData C)
    (hfin : (fiber C p q).Finite) (F : ∀ z : ↥(fiber C p q), Chart C p q z.val)
    (W : Bool → Set (Fin n → K)) :
    ∀ᶠ t in 𝓝 q, (labels F W t).ncard = count C p W t := by
  filter_upwards [charts_cover a dc hc hfin F] with t ht
  obtain ⟨hi,hz,hs⟩ := ht
  refine Set.ncard_congr (fun u _ => ((F u.1).path t, u.2)) ?_ ?_ ?_
  · exact fun u hu => ⟨hz u.1,hu⟩
  · rintro ⟨x,b⟩ ⟨y,c⟩ _ _ he
    exact Prod.ext (hi (Prod.mk.inj he).1) (Prod.mk.inj he).2
  · rintro ⟨x,b⟩ ⟨hx,hw⟩
    obtain ⟨z,rfl⟩ := hs x hx
    exact ⟨(z,b),hw,rfl⟩

variable {F : ∀ z : ↥(fiber C p q), Chart C p q z.val} {W : Bool → Set (Fin n → K)}

omit [L.Structure K] [IsOrderedRing K] [OrderTopology K] in
theorem labels_mono (hfin : (fiber C p q).Finite)
    (h : ∀ z, Stable W q z.val (F z).path) :
    ∀ᶠ t in 𝓝 q, (t ≤ q → labels F W q ⊆ labels F W t) ∧
      (q ≤ t → labels F W t ⊆ labels F W q) := by
  let : Fintype ↥(fiber C p q) := hfin.fintype
  filter_upwards [eventually_all.mpr h] with t ht
  constructor
  · rintro hle ⟨z,b⟩ hz
    change (F z).path q ∈ W b at hz
    rw [(F z).through] at hz
    exact (ht z).1 hle b hz
  · rintro hle ⟨z,b⟩ hz
    change (F z).path q ∈ W b
    rw [(F z).through]
    exact (ht z).2 hle b hz

theorem local_decrease (a : Agrees K) (dc : DC K) (hc : CompactData C)
    (hfin : (fiber C p q).Finite) (h : ∀ z, Stable W q z.val (F z).path) :
    LocalDecrease (count C p W) q := by
  let : Fintype ↥(fiber C p q) := hfin.fintype
  have he := labels_count a dc hc hfin F W
  filter_upwards [labels_mono hfin h, he] with t ht hcount
  rw [← he.self_of_nhds, ← hcount]
  exact ⟨fun ht' => Set.ncard_le_ncard (ht.1 ht'), fun ht' => Set.ncard_le_ncard (ht.2 ht')⟩

theorem local_jump (a : Agrees K) (dc : DC K) (hc : CompactData C)
    (hfin : (fiber C p q).Finite) (h : ∀ z, Stable W q z.val (F z).path)
    (z : ↥(fiber C p q)) (hz : Falls W q z.val (F z).path) :
    Jump (count C p W) q := by
  let : Fintype ↥(fiber C p q) := hfin.fintype
  have he := labels_count a dc hc hfin F W
  have hm := (labels_mono hfin h).and he
  rcases hz with ⟨b,hb,hbb⟩|⟨b,hb,hbb⟩
  · left
    filter_upwards [hbb,hm.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h₁ h₂ h₃
    rw [← he.self_of_nhds, ← h₂.2]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨h₂.1.1 (show t < q from h₃).le, fun h' => hb ?_⟩
    have htag : (F z).path q ∈ W b := h' (show (z,b) ∈ labels F W t from h₁)
    rwa [(F z).through] at htag
  · right
    filter_upwards [hbb,hm.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t h₁ h₂ h₃
    rw [← he.self_of_nhds, ← h₂.2]
    refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
    refine ⟨h₂.1.2 (show q < t from h₃).le, fun h' => h₁ ?_⟩
    have htag : (z,b) ∈ labels F W q := by
      change (F z).path q ∈ W b
      rwa [(F z).through]
    exact h' htag

end TarskiDC.Reg.Signed
end
end
