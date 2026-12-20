import Conjectures.BrownianBuriedPoints.ContinuousFront.Visit
import Conjectures.BrownianBuriedPoints.ContinuousFront.Obstruction

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets and Excursions (Apache-2.0).
-/
open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def along (f : Ω) (q u : ℝ) (i : Bool) (U : Set ℂ) :=
  ∀ δ > 0, ∃ v ∈ Icc 0 q, v ∈ side u i ∧ v ∈ ball u δ ∧ X f v ∈ U

variable {f : Ω} {q b s t u v : ℝ} {p z d : ℂ} {i j : Bool} {U V : Set ℂ}

lemma separate_visits (hs : 0 ≤ s) (hqs : q ≤ s)
    (hp : p ∉ reach (T f s) (bank b)) (he : approaches f q b s z u i)
    (hl : approaches f q b t p v j) :
    ∃ D : Finset ℂ, ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧
      T f q \ (D : Set ℂ) ⊆ U ∪ V ∧ along f q u i U ∧ along f q v j V := by
  obtain ⟨_,r,hr,D,U,V,hU,hV,hd,hcov,hA,hB⟩ := no_reach_sep hs hp
  have hsub : T f q \ (D : Set ℂ) ⊆ T f s \ (D : Set ℂ) :=
    sdiff_subset_sdiff (image_mono (Icc_subset_Icc_right hqs)) Subset.rfl
  refine ⟨D,U,V,hU,hV,hd,hsub.trans hcov,?_,?_⟩
  · intro δ hδ
    obtain ⟨a,ha,hi,hδ',C,H,hc,_,_,hch,_,hh,hw,x,hx,hxa⟩ := he D r hr δ hδ
    exact ⟨a,ha,hi,hδ',hh.subset_left_of_subset_union hU hV hd (hw.trans hcov)
      ⟨x,hx,hA ⟨hxa,hw hx⟩⟩ (hch hc)⟩
  · intro δ hδ
    obtain ⟨a,ha,hi,hδ',C,H,hc,hconn,hcq,hch,⟨x,hx,hxb⟩,_,hw,_⟩ := hl D r hr δ hδ
    have hc' : C ⊆ T f s \ (D : Set ℂ) :=
      fun _ hy => hsub ⟨hcq hy,(hw (hch hy)).2⟩
    exact ⟨a,ha,hi,hδ',hconn.subset_left_of_subset_union hV hU hd.symm
      (fun _ h => (hcov (hc' h)).symm) ⟨x,hx,hB ⟨hxb,hc' hx⟩⟩ hc⟩

lemma along_closure (h : along f q u i U) (he : X f u = d) : d ∈ closure (T f q ∩ U) := by
  rw [← he,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp (continuous_X f) u _ hε
  obtain ⟨a,ha,_,had,haU⟩ := h δ hδ
  exact ⟨_,⟨⟨a,ha,rfl⟩,haU⟩,by rw [dist_comm]; exact hd a had⟩

lemma two_sides_exposed (hq : 0 ≤ q) {D : Finset ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hd : Disjoint U V)
    (hcov : T f q \ (D : Set ℂ) ⊆ U ∪ V)
    (h₁ : d ∈ closure (T f q ∩ U)) (h₂ : d ∈ closure (T f q ∩ V)) :
    d ∉ KSet (T f q) := by
  classical
  intro hk
  have dn {A B : Set ℂ} (ha : IsOpen A) (hab : Disjoint A B)
      (hb : d ∈ closure (T f q ∩ B)) : d ∉ A := by
    intro h
    obtain ⟨x,hx,_,hx'⟩ := mem_closure_iff.mp hb _ ha h
    exact disjoint_left.mp hab hx hx'
  have hh : FinSepSet (T f q) U V D := ⟨U,V,hU,hV,hd,hcov,inter_subset_left,inter_subset_left⟩
  obtain ⟨A,B,hA,hB,hAB,hc,ha,hb⟩ := finSepSet_erase_of_mem_KSet (continuous_X f) hq hk
    (dn hU hd h₂) (dn hV hd.symm h₁) hh
  let O := ((D.erase d : Finset ℂ) : Set ℂ)ᶜ
  have ho : IsOpen O := (D.erase d).finite_toSet.isClosed.isOpen_compl
  have hm : d ∈ O := by simp [O]
  rcases hc ⟨hk.1,hm⟩ with h | h
  · obtain ⟨x,⟨hx,hxo⟩,hx',hxv⟩ := mem_closure_iff.mp h₂ _ (hA.inter ho) ⟨h,hm⟩
    exact disjoint_left.mp hAB hx (hb ⟨hxv,hx',hxo⟩)
  obtain ⟨x,⟨hx,hxo⟩,hx',hxu⟩ := mem_closure_iff.mp h₁ _ (hB.inter ho) ⟨h,hm⟩
  exact disjoint_left.mp hAB (ha ⟨hxu,hx',hxo⟩) hx

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
