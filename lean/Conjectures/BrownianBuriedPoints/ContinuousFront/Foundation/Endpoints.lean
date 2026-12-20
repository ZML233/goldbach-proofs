import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.AvoidLabels

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

variable {P : Measure F} [IsProbabilityMeasure P] {f : Ω} {q t r u : ℝ}
    {A : Set ℂ}

/-- First detection by a retrospective observation. We only need Borel measurability. -/
lemma retrospective {H : Ω → ℝ → ℝ} (hc : ∀ f, Continuous (H f))
    (hm : ∀ u, Measurable (fun f => H f u)) (hq : 0 ≤ q) :
    Measurable (alarm H 0 q) := by
  refine measurable_of_Iic fun t => ?_
  have he : alarm H 0 q ⁻¹' Iic t =
      {f | q ≤ t} ∪ scan H 0 t := by
    ext f
    have hg : Gauge 0 (fun _ => H f) :=
      ⟨fun _ => hc f,fun _ => measurable_const,fun _ _ _ _ _ => rfl⟩
    exact hg.alarm_le (f := f) hq
  rw [he]
  exact (MeasurableSet.const _).union (scan_meas hc hm _ _)

def reading (A : Set ℂ) (q : ℝ) (φ : ℝ → ℝ) (f : Ω) (s : ℝ) :=
  infDist (X f (φ s)) (reach (T f q) A)
def atEntry (A : Set ℂ) (q : ℝ) (φ : ℝ → ℝ) (f : Ω) :=
  X f (φ (alarm (reading A q φ) 0 q f))

lemma reading_cont (A : Set ℂ) (q : ℝ) {φ : ℝ → ℝ} (hφ : Continuous φ) (f : Ω) :
    Continuous (reading A q φ f) :=
  (continuous_infDist_pt _).comp ((continuous_X f).comp hφ)

lemma reading_meas (ha : IsClosed A) (hn : A.Nonempty) (hq : 0 ≤ q) (φ : ℝ → ℝ) (u : ℝ) :
    Measurable (fun f => reading A q φ f u) := by
  have hm : Measurable (fun f => resize2 q.toNNReal f) :=
    (resize_cont.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
      (resize_cont.measurable.comp (measurable_const.prodMk measurable_snd))
  have he := measurable_uncurry_of_continuous_of_measurable
    (u := fun x f => infDist x (reach (T f 1) A))
    (fun _ => continuous_infDist_pt _) (measurable_near ha hn)
  have he' := he.comp ((measurable_X_eval (φ u)).prodMk hm)
  simpa only [Function.comp_def,Function.uncurry,resize_trace,Real.coe_toNNReal _ hq,reading] using he'

lemma atEntry_meas (ha : IsClosed A) (hn : A.Nonempty) (hq : 0 ≤ q)
    {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Measurable (atEntry A q φ) :=
  path_joint.measurable.comp (measurable_id.prodMk
    (hφ.measurable.comp (retrospective (reading_cont A q hφ) (reading_meas ha hn hq φ) hq)))

def skips (A : Set ℂ) (f : Ω) := ∀ q : ℚ, 0 ≤ (q:ℝ) → ∀ p d : ℚ,
  avoidsLabel q (atEntry A q (fun s => (p:ℝ)+d*s)) f

lemma ae_skips (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (ha : IsClosed A) (hn : A.Nonempty) : ∀ᵐ f ∂P.prod P, skips A f := by
  unfold skips
  refine ae_all_iff.mpr fun q => ae_all_iff.mpr fun hq => ae_all_iff.mpr fun p =>
    ae_all_iff.mpr fun d => ?_
  exact avoidsLabel_ae hB (atEntry_meas ha hn hq (by fun_prop)) hq

lemma entry_mem (ha : IsClosed A) (hn : A.Nonempty) (hq : 0 ≤ q)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (hu : u ∈ Icc 0 q)
    (h : X f (φ u) ∈ reach (T f q) A) :
    ∃ v ∈ Icc 0 u, atEntry A q φ f = X f (φ v) ∧ X f (φ v) ∈ reach (T f q) A ∧
    ∀ s ∈ Ico 0 v, X f (φ s) ∉ reach (T f q) A := by
  let H := reading A q φ
  have hmem (v : ℝ) : H f v ≤ 0 ↔ X f (φ v) ∈ reach (T f q) A := by
    rw [(closed_reach _ ha).mem_iff_infDist_zero (reach_ne hn _)]
    exact ⟨fun h' => le_antisymm h' infDist_nonneg,fun e => e.le⟩
  let D := alarmSet H 0 q f
  have hc : IsClosed D := by
    rw [show D = {q} ∪ {s | 0 ≤ s ∧ H f s ≤ 0} from singleton_union.symm]
    exact isClosed_singleton.union (isClosed_Ici.inter
      (isClosed_le (reading_cont A q hφ f) continuous_const))
  have hb : BddBelow D :=
    ⟨0,fun t ht => ht.elim (fun e => hq.trans_eq e.symm) (fun h' => h'.1)⟩
  have hd : u ∈ D := .inr ⟨hu.1,(hmem u).mpr h⟩
  have hl : sInf D ≤ u := csInf_le hb hd
  have hh : 0 ≤ sInf D := le_csInf ⟨u,hd⟩
    (fun s hs => hs.elim (fun e => hq.trans_eq e.symm) (fun h' => h'.1))
  refine ⟨sInf D,⟨hh,hl⟩,rfl,?_,?_⟩
  · rcases hc.csInf_mem ⟨u,hd⟩ hb with he | h'
    · rw [le_antisymm hl (hu.2.trans_eq he.symm)]
      exact h
    exact (hmem _).mp h'.2
  intro s hs hs'
  exact hs.2.not_ge (csInf_le hb (show s ∈ D from .inr ⟨hs.1,(hmem _).mpr hs'⟩))

lemma skips.endpoint (hs : skips A f) (ha : IsClosed A) (hn : A.Nonempty)
    {b : ℚ} (hb : 0 ≤ (b:ℝ)) (ht : (b:ℝ) < t) (p d : ℚ)
    (φ : ℝ → ℝ) (hφ : φ = fun s => (p:ℝ)+d*s)
    (hu : u ∈ Icc (0:ℝ) b)
    (hm : MapsTo φ (Icc 0 u) (Icc (0:ℝ) b))
    (he : X f (φ u) = X f t) (hx : X f t ∈ reach (T f b) A) :
    ∃ v ∈ Icc 0 u, X f (φ v) ≠ X f t ∧ X f (φ v) ∈ reach (T f b) A ∧
      ∀ s ∈ Ico 0 v, X f (φ s) ∉ reach (T f b) A := by
  let g := stopMap2 (b:ℝ).toNNReal f
  have heq : EqOn (X g) (X f) (Icc (0:ℝ) b) := fun _ hs' =>
    X_stopMap2_of_le _ f (hs'.2.trans_eq (Real.coe_toNNReal _ hb).symm)
  have hh : T g b = T f b := heq.image_eq
  have hpre : X g (φ u) ∈ reach (T g b) A := by
    rw [hh,heq (hm ⟨hu.1,le_rfl⟩),he]; exact hx
  obtain ⟨v,hv,he',hv',hbefore⟩ := entry_mem ha hn hb
    (show Continuous φ by rw [hφ]; fun_prop) hu hpre
  rw [heq (hm hv)] at he' hv'
  rw [hh] at hv'
  refine ⟨v,hv,?_,hv',?_⟩
  · rw [← he',hφ]
    exact (hs b hb p d t ht).symm
  intro s hs' hh'
  apply hbefore s hs'
  rw [hh,heq (hm ⟨hs'.1,hs'.2.le.trans hv.2⟩)]
  exact hh'

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
