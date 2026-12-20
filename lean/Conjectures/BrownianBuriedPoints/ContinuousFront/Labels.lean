import Conjectures.BrownianBuriedPoints.ContinuousFront.Shared
/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets and Excursions (Apache-2.0).
-/
open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def finite_exposed (f : Ω) (q : ℝ) :=
  ∀ d ∈ T f q, d ∉ KSet (T f q) → (visits f q d).Finite

def label (f : Ω) (q b u : ℝ) (i : Bool) : Set ℝ :=
  {t | q ≤ t ∧ ∃ p, (∀ s, q ≤ s → s < t → p ∉ reach (T f s) (bank b)) ∧
    approaches f q b t p u i}

def assigned (f : Ω) (q b : ℝ) (d : ℂ) := ⋃ u ∈ visits f q d, ⋃ i, label f q b u i

variable {f : Ω} {q b s t u v : ℝ} {d : ℂ} {i j : Bool} {U V : Set ℂ}

lemma side_unique {D : Finset ℂ} (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hcov : T f q \ (D : Set ℂ) ⊆ U ∪ V) (hu : along f q u i U) (hv : along f q u i V)
    (he : X f u = d) (hfin : (visits f q d).Finite) : False := by
  classical
  let L := (visits f q d \ {u}) ∪ X f ⁻¹' ((D : Set ℂ) \ {d})
  have hc : IsClosed L :=
    hfin.sdiff.isClosed.union (D.finite_toSet.sdiff.isClosed.preimage (continuous_X f))
  have hn : u ∉ L := fun h => h.elim (fun h' => h'.2 rfl) (fun h' => h'.2 he)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds hn)
  obtain ⟨a,ha,hai,haδ,hau⟩ := hu _ hδ
  obtain ⟨c,hc',hci,hcδ,hcv⟩ := hv _ hδ
  have hball : (ball u δ).OrdConnected := by rw [Real.ball_eq_Ioo]; exact ordConnected_Ioo
  have hside : (side u i).OrdConnected := by
    unfold side
    split
    · exact ordConnected_Iio
    exact ordConnected_Ioi
  have hsub' : X f '' uIcc a c ⊆ T f q \ (D : Set ℂ) := by
    rintro _ ⟨r,hr,rfl⟩
    have hi := uIcc_subset_Icc ha hc' hr
    have hne : r ≠ u := by
      have hx := hside.uIcc_subset hai hci hr
      intro e
      cases i <;> simp [side,e] at hx
    have hnot := hsub (hball.uIcc_subset haδ hcδ hr)
    refine ⟨⟨r,hi,rfl⟩,fun hD => ?_⟩
    rcases eq_or_ne (X f r) d with e | e
    · exact hnot (.inl ⟨⟨hi,e⟩,hne⟩)
    exact hnot (.inr ⟨hD,e⟩)
  have hpc : IsPreconnected (X f '' uIcc a c) := isPreconnected_uIcc.image (X f) (continuous_X f).continuousOn
  exact disjoint_left.mp hd (hpc.subset_left_of_subset_union hU hV hd (hsub'.trans hcov)
    ⟨_,mem_image_of_mem _ left_mem_uIcc,hau⟩ (mem_image_of_mem _ right_mem_uIcc)) hcv

lemma label_subsingleton (hq : 0 ≤ q) (he : X f u = d) (hf : (visits f q d).Finite) :
    (label f q b u i).Subsingleton := by
  have aux (s t : ℝ) (hs : s ∈ label f q b u i) (ht : t ∈ label f q b u i) (hst : s < t) :
      False := by
    obtain ⟨hqs,_,_,h₁⟩ := hs
    obtain ⟨_,_,hp,h₂⟩ := ht
    obtain ⟨_,_,_,hU,hV,hd,hcov,hu,hv⟩ :=
      separate_visits (hq.trans hqs) hqs (hp s hqs hst) h₁ h₂
    exact side_unique hU hV hd hcov hu hv he hf
  exact fun a ha c hc => le_antisymm (not_lt.mp (aux c a hc ha)) (not_lt.mp (aux a c ha hc))

lemma assigned_countable (hq : 0 ≤ q) (hf : finite_exposed f q) (b : ℝ) (d : ℂ) :
    (assigned f q b d).Countable := by
  by_cases hfin : (visits f q d).Finite
  · exact hfin.countable.biUnion fun u hu => countable_iUnion fun _ =>
      (label_subsingleton hq (show X f u = d from hu.2) hfin).countable
  suffices (assigned f q b d).Subsingleton from this.countable
  have aux (s t : ℝ) (hs : s ∈ assigned f q b d) (ht : t ∈ assigned f q b d) (hst : s < t) :
      False := by
    obtain ⟨u,hu,h₁⟩ := mem_iUnion₂.mp hs
    obtain ⟨v,hv,h₂⟩ := mem_iUnion₂.mp ht
    obtain ⟨_,hqs,_,_,he⟩ := mem_iUnion.mp h₁
    obtain ⟨_,_,_,hp,hl⟩ := mem_iUnion.mp h₂
    obtain ⟨_,_,_,hU,hV,hd,hcov,hu',hv'⟩ :=
      separate_visits (hq.trans hqs) hqs (hp s hqs hst) he hl
    exact hfin (hf d ⟨u,hu.1,hu.2⟩ (two_sides_exposed hq hU hV hd hcov
      (along_closure hu' hu.2) (along_closure hv' hv.2)))
  exact fun a ha c hc => le_antisymm (not_lt.mp (aux c a hc ha)) (not_lt.mp (aux a c ha hc))

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
