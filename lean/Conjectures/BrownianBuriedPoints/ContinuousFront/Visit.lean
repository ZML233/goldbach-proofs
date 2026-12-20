import Conjectures.BrownianBuriedPoints.ContinuousFront.PersistentLink

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets and Excursions (Apache-2.0).
-/
open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase
noncomputable section

def visits (f : Ω) (q : ℝ) (d : ℂ) := Icc (0:ℝ) q ∩ X f ⁻¹' {d}

def side (u : ℝ) (i : Bool) := if i then Iio u else Ioi u

def approaches (f : Ω) (q b t : ℝ) (p : ℂ) (u : ℝ) (i : Bool) :=
  ∀ F : Finset ℂ, ∀ r > 0, ∀ δ > 0, ∃ v ∈ Icc 0 q, v ∈ side u i ∧ v ∈ ball u δ ∧
    X f v ∈ links (T f q) (T f t) (bank b) p F r

variable {f : Ω} {q b t : ℝ} {p d : ℂ}

lemma locate_visit (h : ∀ F : Finset ℂ, ∀ r > 0,
    d ∈ closure (links (T f q) (T f t) (bank b) p F r)) :
    ∃ u ∈ visits f q d, ∃ i : Bool, approaches f q b t p u i := by
  classical
  let J := Finset ℂ × Ioi (0:ℝ)
  let j₀ : J := (∅,⟨1,mem_Ioi.mpr zero_lt_one⟩)
  have : Nonempty J := ⟨j₀⟩
  let M (j : J) := links (T f q) (T f t) (bank b) p j.1 j.2.val
  let G (j : J) := closure (Icc (0:ℝ) q ∩ X f ⁻¹' M j)
  have hsub (j : J) : G j ⊆ Icc 0 q := closure_minimal inter_subset_left isClosed_Icc
  have hk (j : J) : IsCompact (G j) := isCompact_Icc.of_isClosed_subset isClosed_closure (hsub j)
  have hdir : Directed (· ⊇ ·) G := by
    intro i j
    let r : Ioi (0:ℝ) := ⟨min i.2.val j.2.val,lt_min (mem_Ioi.mp i.2.property)
      (mem_Ioi.mp j.2.property)⟩
    refine ⟨(i.1 ∪ j.1,r), ?_, ?_⟩
    · exact closure_mono (inter_subset_inter Subset.rfl
        (preimage_mono (links_mono Finset.subset_union_left (min_le_left _ _))))
    · exact closure_mono (inter_subset_inter Subset.rfl
        (preimage_mono (links_mono Finset.subset_union_right (min_le_right _ _))))
  have hn (j : J) : (G j ∩ X f ⁻¹' {d}).Nonempty := by
    have him : M j ⊆ X f '' G j := by
      intro z hz
      obtain ⟨v,hv,he⟩ := links_sub hz
      exact ⟨v,subset_closure ⟨hv,show X f v ∈ M j from he.symm ▸ hz⟩,he⟩
    obtain ⟨v,hv,he⟩ := closure_minimal him ((hk j).image (continuous_X f)).isClosed
      (h j.1 j.2.val j.2.property)
    exact ⟨v,hv,he⟩
  obtain ⟨u,hu,he⟩ := meet_closed hdir hk (fun _ => isClosed_closure)
    (isClosed_singleton.preimage (continuous_X f)) hn
  refine ⟨u,⟨hsub j₀ (mem_iInter.mp hu j₀),he⟩,?_⟩
  by_cases hl : approaches f q b t p u true
  · exact ⟨true,hl⟩
  unfold approaches at hl
  push Not at hl
  obtain ⟨E,s,hs,η,hη,hno⟩ := hl
  refine ⟨false,?_⟩
  intro F r hr δ hδ
  let j : J := (insert d (E ∪ F),⟨min s r,lt_min hs hr⟩)
  obtain ⟨v,⟨hv,hM⟩,hd⟩ := Metric.mem_closure_iff.mp (mem_iInter.mp hu j) _ (lt_min hδ hη)
  rw [dist_comm] at hd
  have hv' : X f v ∈ M j := hM
  have hne : v ≠ u := by
    rintro rfl
    obtain ⟨_,_,hz,_,_,hch,_,_,hw,_⟩ := hv'
    exact (hw (hch hz)).2 (show X f v ∈ j.1 from (show X f v = d from he) ▸ Finset.mem_insert_self _ _)
  have hlt : u < v := lt_of_le_of_ne (not_lt.mp (fun hlt =>
    hno v hv (show v ∈ side u true by simpa [side] using hlt) (mem_ball.mpr (lt_min_iff.mp hd).2)
      (links_mono (fun _ hE => Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inl hE)))
        (min_le_left _ _) hv'))) (Ne.symm hne)
  exact ⟨v,hv,by simpa [side] using hlt,mem_ball.mpr (lt_min_iff.mp hd).1,
    links_mono (fun _ hF => Finset.mem_insert_of_mem (Finset.mem_union.mpr (.inr hF)))
      (min_le_right _ _) hv'⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
