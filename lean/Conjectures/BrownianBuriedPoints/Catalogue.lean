import Conjectures.BrownianBuriedPoints.MarkedClosure.Envelope

-- SPDX-License-Identifier: Apache-2.0
-- The measurable version and the open-set tests are from MarkedClosure.
open Set Filter Topology MeasureTheory
open scoped ENNReal
open Conjectures.BrownianBuriedPoints
open ExcursionsBrownianBase FrozenTargets MarkedClosureAux MarkedClosureAux.Panel

namespace Conjectures.BrownianBuriedPoints.CatalogueProof

-- Choose a countable union of sections of maximal measure.
-- Adding any other section can then change the union only on a null set.
lemma maximalSections {Z : Type} [MeasurableSpace Z] (ν : Measure Z)
    [IsFiniteMeasure ν] (R : Z → ℝ → Prop)
    (hR : MeasurableSet {z : Z × ℝ | R z.1 z.2}) :
    ∃ a : ℕ → ℝ, ∀ t : ℝ, ∀ᵐ z ∂ν, R z t → ∃ n, R z (a n) := by
  let U (a : ℕ → ℝ) := {z : Z | ∃ n, R z (a n)}
  have hU (a) : MeasurableSet (U a) := by
    have e : U a = ⋃ n, {z : Z | R z (a n)} := by ext z; simp [U]
    rw [e]
    exact MeasurableSet.iUnion fun n =>
      hR.preimage (measurable_id.prodMk (measurable_const (a := a n)))
  let B := Set.range fun a : ℕ → ℝ => ν (U a)
  obtain ⟨u, -, hu, hv⟩ := exists_seq_tendsto_sSup (S := B)
    (Set.range_nonempty _) (OrderTop.bddAbove _)
  choose b hb using (show ∀ i, ∃ b : ℕ → ℝ, ν (U b) = u i from hv)
  let a (n : ℕ) := b (Nat.unpair n).1 (Nat.unpair n).2
  have hmax : sSup B ≤ ν (U a) := by
    apply le_of_tendsto hu
    refine Eventually.of_forall fun i => ?_
    rw [← hb i]
    apply measure_mono
    rintro z ⟨j, hj⟩
    exact ⟨Nat.pair i j, by simpa only [a, Nat.unpair_pair] using hj⟩
  refine ⟨a, fun t => ?_⟩
  let c (n : ℕ) := if n = 0 then t else a (n - 1)
  have hsub : U a ⊆ U c := by
    rintro z ⟨i, hi⟩
    exact ⟨i+1, by simpa [c] using hi⟩
  have hle : ν (U c) ≤ ν (U a) := (le_sSup (show ν (U c) ∈ B from ⟨c, rfl⟩)).trans hmax
  have he := ae_eq_of_subset_of_measure_ge hsub hle (hU a).nullMeasurableSet
    (measure_ne_top ν _)
  filter_upwards [he] with z hz ht
  change z ∈ U a
  exact hz.mpr (show z ∈ U c from ⟨0, by simpa [c] using ht⟩)

-- A positive-measure fibre must meet the full-measure set in Fubini's theorem.
lemma sampleAtoms {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (A : Z × ℝ → Set ℂ)
    (hA : Effros A) (hc : ∀ z, IsCompact (A z)) :
    ∃ a : ℕ → ℝ, ∀ᵐ f ∂μ, ∀ S : Set ℂ,
      0 < ρ {s | A (f,s) = S} → ∃ n, A (f,a n) = S := by
  let R (z : Z × ℝ) (t : ℝ) := A z = A (z.1,t)
  have hm : MeasurableSet {z : (Z × ℝ) × ℝ | R z.1 z.2} := by
    have h₁ : Effros (fun z : (Z × ℝ) × ℝ => A z.1) := hA.pull measurable_fst
    have h₂ : Effros (fun z : (Z × ℝ) × ℝ => A (z.1.1,z.2)) :=
      hA.pull ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    simp only [R, Set.Subset.antisymm_iff, ofPred_and]
    exact (h₁.sub h₂ (fun _ => (hc _).isClosed)).inter
      (h₂.sub h₁ (fun _ => (hc _).isClosed))
  obtain ⟨a,ha⟩ := maximalSections (μ.prod ρ) R hm
  have hu : MeasurableSet {z : Z × ℝ | ∃ n, R z (a n)} := by
    simp only [ofPred_exists]
    exact MeasurableSet.iUnion fun n =>
      hm.preimage (measurable_id.prodMk (measurable_const (a := a n)))
  have himp : MeasurableSet {z : (Z × ℝ) × ℝ | R z.1 z.2 → ∃ n, R z.1 (a n)} := by
    simp only [imp_iff_not_or, ofPred_or]
    exact hm.compl.union (hu.preimage measurable_fst)
  have hf : ∀ᵐ z ∂μ.prod ρ, ∀ᵐ t ∂ρ, R z t → ∃ n, R z (a n) :=
    (Measure.ae_ae_comm (p := fun z t => R z t → ∃ n, R z (a n)) himp).mpr
      (Eventually.of_forall ha)
  refine ⟨a, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with f h
  intro S hS
  obtain ⟨s,hs,h₁⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS.ne' (ae_restrict_of_ae h)
  obtain ⟨t,ht,h₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hS.ne' (ae_restrict_of_ae h₁)
  change A (f,s) = S at hs
  change A (f,t) = S at ht
  obtain ⟨n,hn⟩ := h₂ (hs.trans ht.symm)
  exact ⟨n, Eq.trans (Eq.symm hn) hs⟩

-- Suppress all sampled values whose fibres have zero measure.
lemma enumerateAtoms {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (ρ : Measure ℝ) [IsFiniteMeasure ρ] (A : Z × ℝ → Set ℂ)
    (hA : Effros A) (hc : ∀ z, IsCompact (A z)) :
    ∃ H : ℕ → Z → Set ℂ, (∀ n z, IsCompact (H n z)) ∧ (∀ n, Effros (H n)) ∧
      ∀ᵐ f ∂μ, ∀ S : Set ℂ, S.Nonempty →
        ((∃ n, H n f = S) ↔ 0 < ρ {s | A (f,s) = S}) := by
  classical
  obtain ⟨a,ha⟩ := sampleAtoms μ ρ A hA hc
  let B (n : ℕ) (f : Z) := A (f,a n)
  have hb (n) : Effros (B n) := hA.pull (measurable_id.prodMk (measurable_const (a := a n)))
  let F (n : ℕ) := {f : Z | 0 < ρ {s | A (f,s) = B n f}}
  have hm (n) : MeasurableSet (F n) := by
    have hb' : Effros (fun z : Z × ℝ => B n z.1) := (hb n).pull measurable_fst
    have he : MeasurableSet {z : Z × ℝ | A z = B n z.1} := by
      simp only [Set.Subset.antisymm_iff, ofPred_and]
      exact (hA.sub hb' (fun _ => (hc _).isClosed)).inter (hb'.sub hA (fun _ => (hc _).isClosed))
    exact measurableSet_lt measurable_const (measurable_measure_prodMk_left (ν := ρ) he)
  let H (n : ℕ) (f : Z) := if f ∈ F n then B n f else ∅
  refine ⟨H, ?_, ?_, ?_⟩
  · intro n f
    dsimp only [H]
    split
    · exact hc _
    · exact isCompact_empty
  · intro n U hU
    have e : Hit (H n) U = F n ∩ Hit (B n) U := by
      ext f
      by_cases h : f ∈ F n <;> simp [Hit,H,h]
    rw [e]
    exact (hm n).inter (hb n U hU)
  · filter_upwards [ha] with f hf
    intro S hS
    constructor
    · rintro ⟨n,rfl⟩
      by_cases h : f ∈ F n
      · rw [show H n f = B n f from ite_eq_left h]
        exact h
      · rw [show H n f = ∅ from ite_eq_right h] at hS
        exact False.elim (not_nonempty_empty hS)
    · intro h
      obtain ⟨n,hn⟩ := hf S h
      change B n f = S at hn
      have hmem : f ∈ F n := by
        change 0 < ρ {s | A (f,s) = B n f}
        rw [hn]
        exact h
      exact ⟨n, (ite_eq_left hmem : H n f = B n f).trans hn⟩

-- Components are relatively closed, even when the ambient subset is not closed.
lemma restore {K : Set ℂ} {x : ℂ} (hx : x ∈ K) :
    closure (connectedComponentIn K x) ∩ K = connectedComponentIn K x := by
  have h : connectedComponentIn K x ⊆ closure (connectedComponentIn K x) ∩ K :=
    subset_inter subset_closure (connectedComponentIn_subset K x)
  exact Subset.antisymm
    ((isPreconnected_connectedComponentIn.subset_closure h inter_subset_left).subset_connectedComponentIn
      (h (mem_connectedComponentIn hx)) inter_subset_right) h

lemma sameComponent {K : Set ℂ} {x y : ℂ} (hx : x ∈ K) :
    closure (connectedComponentIn K y) = closure (connectedComponentIn K x) ↔
      y ∈ connectedComponentIn K x := by
  constructor
  · intro he
    by_cases hy : y ∈ K
    · rw [← restore hx, ← he]
      exact ⟨subset_closure (mem_connectedComponentIn hy),hy⟩
    · rw [connectedComponentIn_eq_empty hy, closure_empty] at he
      have h : x ∈ closure (connectedComponentIn K x) :=
        subset_closure (mem_connectedComponentIn hx)
      rw [← he] at h
      exact False.elim h
  · intro hy
    exact congrArg closure (connectedComponentIn_eq hy).symm

noncomputable def times : Measure ℝ := volume.restrict (Icc 0 1 : Set ℝ)

instance : IsFiniteMeasure times := by
  constructor
  rw [times, Measure.restrict_apply_univ]
  exact isCompact_Icc.measure_lt_top

lemma identify (f : Ω) (A : ℝ → Set ℂ)
    (ha : ∀ᵐ t ∂times, A t = closure (DComp f 1 (X f t))) (S : Set ℂ) (hs : S.Nonempty) :
    0 < times {t | A t = S} ↔
      ∃ x ∈ KSet (T f 1), S = closure (DComp f 1 x) ∧
        S ∩ KSet (T f 1) = DComp f 1 x ∧ 0 < occMass f 1 (DComp f 1 x) := by
  have mass (x) (hx : x ∈ KSet (T f 1)) :
      times {t | A t = closure (DComp f 1 x)} = occMass f 1 (DComp f 1 x) := by
    calc
      _ = times {t | X f t ∈ DComp f 1 x} := by
        apply measure_congr
        filter_upwards [ha] with t ht
        rw [ht]
        exact sameComponent hx
      _ = _ := by
        rw [times, Measure.restrict_apply' measurableSet_Icc, inter_comm]
        rfl
  constructor
  · intro h
    obtain ⟨t,ht,he⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h.ne' (ae_restrict_of_ae ha)
    change A t = S at ht
    have eq : S = closure (DComp f 1 (X f t)) := ht.symm.trans he
    have hx : X f t ∈ KSet (T f 1) := by
      by_contra hn
      rw [eq, DComp, connectedComponentIn_eq_empty hn, closure_empty] at hs
      exact not_nonempty_empty hs
    refine ⟨X f t,hx,eq,?_,?_⟩
    · rw [eq]
      exact restore hx
    · rw [← mass _ hx, ← eq]
      exact h
  · rintro ⟨x,hx,rfl,-,h⟩
    rwa [mass x hx]

lemma catalogue (μ : Measure Ω) [IsFiniteMeasure μ] :
    ∃ H : ℕ → Ω → Set ℂ, (∀ n f, IsCompact (H n f)) ∧ (∀ n, Effros (H n)) ∧
      ∀ᵐ f ∂μ, ∀ S : Set ℂ, S.Nonempty →
      ((∃ n, H n f = S) ↔ ∃ x ∈ KSet (T f 1), S = closure (DComp f 1 x) ∧
        S ∩ KSet (T f 1) = DComp f 1 x ∧ 0 < occMass f 1 (DComp f 1 x)) := by
  let g (z : Ω × ℝ) := (z.1, X z.1 z.2)
  have hg : Measurable g := by
    have h : Continuous g := by unfold g X; fun_prop
    exact h.measurable
  obtain ⟨B, hc, hb, hv⟩ := marked_version ((μ.prod times).map g)
  let A (z : Ω × ℝ) := B (g z)
  have hA : Effros A := hb.pull hg
  obtain ⟨H,hH,hm,he⟩ := enumerateAtoms μ times A hA (fun _ => hc _)
  refine ⟨H,hH,hm,?_⟩
  filter_upwards [he, Measure.ae_ae_of_ae_prod (ae_of_ae_map hg.aemeasurable hv)] with f hf ht
  intro S hs
  exact (hf S hs).trans (identify f (fun t => A (f,t)) ht S hs)

end Conjectures.BrownianBuriedPoints.CatalogueProof

theorem Conjectures.BrownianBuriedPoints.Catalogue : (by
  classical
  exact
    let F := ContinuousMap NNReal ℝ
    let Ω := F × F
    let X (f : Ω) (t : ℝ) : ℂ := (f.1 t.toNNReal : ℂ) + (f.2 t.toNNReal : ℂ) * Complex.I
    let I := Set.Icc (0:ℝ) 1
    let T (f : Ω) (u : ℝ) := X f '' Set.Icc 0 u
    let K (S : Set ℂ) := S \ {x | ∃ y : ℂ, y ∉ S ∧ x ∈ frontier (connectedComponentIn Sᶜ y)}
    let D (f : Ω) (u : ℝ) := connectedComponentIn (K (T f u))
    let E : Set Ω := {f | ¬IsTotallyDisconnected (K (T f 1))}
    let L := (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    ∀ P : MeasureTheory.Measure F, MeasureTheory.IsProbabilityMeasure P →
    ProbabilityTheory.IsBrownianReal (fun t (x : F) => x t) P →
    let μ := P.prod P
    let mass (f : Ω) (t : ℝ) (S : Set ℂ) := L {s | s ∈ Set.Icc 0 t ∧ X f s ∈ S}
    let hit (Y : Set ℂ) (U : Set ℂ) := (Y ∩ U).Nonempty
    ∃ H : ℕ → Ω → Set ℂ,
    (∀ n f, IsCompact (H n f)) ∧ (∀ n, ∀ U : Set ℂ, IsOpen U → MeasurableSet {f | hit (H n f) U}) ∧
    (∀ᶠ f in MeasureTheory.ae μ, ∀ S : Set ℂ, S.Nonempty →
    ((∃ n, H n f = S) ↔ ∃ x ∈ K (T f 1), S = closure (D f 1 x) ∧ S ∩ K (T f 1) = D f 1 x ∧ 0 < mass f 1 (D f 1 x)))) := by
  classical
  dsimp only
  intro P hP _
  have : IsProbabilityMeasure P := hP
  exact Conjectures.BrownianBuriedPoints.CatalogueProof.catalogue (P.prod P)
