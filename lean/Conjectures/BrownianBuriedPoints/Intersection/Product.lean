import Conjectures.BrownianBuriedPoints.Intersection.Traces

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints.Splice modules
(MeasureZero, GridAccess, LocalAccess and LocalAccessMain), Apache-2.0.
-/

open Set Topology TopologicalSpace

namespace Conjectures.BrownianBuriedPoints.IntersectionAux

open MeasureTheory ProbabilityTheory SpliceAux LocalAccessMain

lemma translate_piercing (z : Sample) (hk : IsTotallyDisconnected (K (T z.2 1))) :
    ∃ D : Set ℂ, D.Countable ∧ ∀ C : Set ℂ, C ⊆ trace z → IsCompact C →
      IsPreconnected C → Disjoint C D → C.Subsingleton := by
  have ht : IsCompact (T z.2 1) := isCompact_Icc.image (continuous_X _)
  have hs : PropertyS (T z.2 1) := by
    have h := propertyS_of_two_intervals (continuous_X z.2)
      (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num)
    rwa [union_self] at h
  obtain ⟨D, hd, hp⟩ := piercing_set ht hs hk
  let u := offset z.1
  let f (a : ℂ) := a + u
  let g (a : ℂ) := a - u
  refine ⟨f '' D, hd.image _, ?_⟩
  intro C hcz hc hconn hdis
  rw [trace_eq] at hcz
  have hsub : g '' C ⊆ T z.2 1 := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, rfl⟩ := hcz ha
    simpa [g, u] using hb
  have hmiss : Disjoint (g '' C) D := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ h
    exact disjoint_left.mp hdis ha ⟨g a, h, sub_add_cancel _ _⟩
  have hgc : Continuous g := continuous_id.sub continuous_const
  have hsing := hp _ hsub (hc.image hgc) (hconn.image _ hgc.continuousOn) hmiss
  intro a ha b hb
  have he : a - u = b - u := hsing (mem_image_of_mem g ha) (mem_image_of_mem g hb)
  exact sub_left_inj.mp he

lemma event_null {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsBrownianReal (fun t (x : F) => x t) P)
    (hk : P.prod P {f | ¬ IsTotallyDisconnected (K (T f 1))} = 0) :
    ((law P).prod (law P)) event = 0 := by
  have hg : ∀ᵐ f ∂P.prod P, IsTotallyDisconnected (K (T f 1)) := ae_iff.mpr hk
  have hz : ∀ᵐ z ∂law P, IsTotallyDisconnected (K (T z.2 1)) :=
    Measure.quasiMeasurePreserving_snd.ae hg
  apply Measure.measure_prod_null_of_ae_null measurable_event
  filter_upwards [hz] with z h
  obtain ⟨D, hd, hp⟩ := translate_piercing z h
  change law P (Prod.mk z ⁻¹' event) = 0
  apply compl_mem_ae_iff.mp
  filter_upwards [ae_miss hb D hd] with w hmiss
  rintro ⟨C, hC, hc, hconn, hn⟩
  exact hn (hp C (hC.trans inter_subset_left) hc hconn.isPreconnected
    (hmiss.symm.mono_left (hC.trans inter_subset_right)))

end Conjectures.BrownianBuriedPoints.IntersectionAux
