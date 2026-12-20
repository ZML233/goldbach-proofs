import Conjectures.BrownianBuriedPoints.FiniteContact.Similarity

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community BrownianBuriedPoints modules, in particular
FiniteContact, FrozenTargets, Excursions and Avoidance (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.InfiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceAnnulusExit
noncomputable section

open Metric

def cross (a b : ℝ) (m : ℕ) (S : Set ℂ) := arc S (sphere 0 a) (sphere 0 b) m

variable {a b c d : ℝ} {m n : ℕ} {S U : Set ℂ}

lemma onSphere {x : ℂ} : x ∈ sphere (0:ℂ) a ↔ ‖x‖ = a := by
  rw [mem_sphere,dist_zero_right]

lemma cross.mono (h : cross a b m S) (hs : S ⊆ U) : cross a b m U := by
  obtain ⟨γ,hγ,hd⟩ := h
  exact ⟨γ,fun i => ⟨(hγ i).1,(hγ i).2.1,fun _ h' => hs ((hγ i).2.2.1 h'),
    (hγ i).2.2.2⟩,hd⟩

lemma cross.less (h : cross a b m S) (hle : n ≤ m) : cross a b n S := by
  obtain ⟨γ,hγ,hd⟩ := h
  exact ⟨fun i => γ (Fin.castLE hle i), fun _ => hγ _,fun _ _ hij =>
    hd _ _ (fun he => hij (Fin.ext (congrArg (fun i : Fin m => i.val) he)))⟩

private lemma clip_one {γ : ℝ → ℂ} (hγ : ContinuousOn γ I_unit)
    (h0 : ‖γ 0‖ ≤ c) (h1 : d ≤ ‖γ 1‖) (hcd : c < d) :
    ∃ η : ℝ → ℂ, ContinuousOn η I_unit ∧ InjOn η I_unit ∧
      η '' I_unit ⊆ γ '' I_unit ∧ (∀ x ∈ η '' I_unit, c ≤ ‖x‖ ∧ ‖x‖ ≤ d) ∧
      ‖η 0‖ = c ∧ ‖η 1‖ = d := by
  let f := fun t => ‖γ t‖
  have hf : ContinuousOn f I_unit := hγ.norm
  let B := {t ∈ I_unit | f t = d}
  have hb : IsClosed B := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc zero_le_one hf
    (show d ∈ Icc (f 0) (f 1) from ⟨h0.trans hcd.le,h1⟩)
  let t := sInf B
  have ht : t ∈ B := hb.csInf_mem ⟨v,hv,hv'⟩ ⟨0,fun _ h => h.1.1⟩
  have ht0 : 0 ≤ t := ht.1.1
  have ht1 : t ≤ 1 := ht.1.2
  have ht' : f t = d := ht.2
  let A := {u ∈ Icc 0 t | f u = c}
  have hf' := hf.mono (Icc_subset_Icc_right ht1)
  have ha : IsClosed A := hf'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc ht0 hf'
    (show c ∈ Icc (f 0) (f t) from ⟨h0,ht'.symm ▸ hcd.le⟩)
  let s := sSup A
  have hs : s ∈ A := ha.csSup_mem ⟨w,hw,hw'⟩ ⟨t,fun _ h => h.1.2⟩
  have hs' : f s = c := hs.2
  have hsi : s ∈ I_unit := ⟨hs.1.1,hs.1.2.trans ht1⟩
  have hr (u : ℝ) (hu : u ∈ Icc s t) : c ≤ f u ∧ f u ≤ d := by
    have hu0 := hs.1.1.trans hu.1
    constructor
    · by_contra! hn
      obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hu.2
        (hf'.mono (Icc_subset_Icc_left hu0))
        (show c ∈ Icc (f u) (f t) from ⟨hn.le,ht'.symm ▸ hcd.le⟩)
      have hvle : v ≤ s := le_csSup (show BddAbove A from ⟨t,fun _ h => h.1.2⟩)
        (show v ∈ A from ⟨⟨hu0.trans hv.1,hv.2⟩,hv'⟩)
      exact hn.ne ((congrArg f (le_antisymm (hv.1.trans hvle) hu.1)).trans hs')
    · by_contra! hn
      obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hu0
        (hf'.mono (Icc_subset_Icc_right hu.2))
        (show d ∈ Icc (f 0) (f u) from ⟨h0.trans hcd.le,hn.le⟩)
      have htv : t ≤ v := csInf_le (show BddBelow B from ⟨0,fun _ h => h.1.1⟩)
        (show v ∈ B from ⟨⟨hv.1,hv.2.trans (hu.2.trans ht1)⟩,hv'⟩)
      exact hn.ne (ht'.symm.trans (congrArg f (le_antisymm (htv.trans hv.2) hu.2)))
  have he0 : ‖pathSub γ s t 0‖ = c := by simpa [pathSub] using (show ‖γ s‖ = c from hs')
  have he1 : ‖pathSub γ s t 1‖ = d := by simpa [pathSub] using (show ‖γ t‖ = d from ht')
  obtain ⟨η,hη,hi,hsub,hη0,hη1⟩ := exists_inj_arc_of_path
    (pathSub_continuousOn hsi ht.1 hγ)
    (fun he => hcd.ne (he0.symm.trans ((congrArg norm he).trans he1)))
  have hsub' : η '' I_unit ⊆ γ '' Icc s t := by
    apply hsub.trans
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨(1-u)*s+u*t,⟨by nlinarith [hs.1.2,hu.1],by nlinarith [hs.1.2,hu.2]⟩,rfl⟩
  refine ⟨η,hη,hi,hsub'.trans (image_mono (Icc_subset_Icc hs.1.1 ht1)),?_,
    by rwa [hη0],by rwa [hη1]⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := hsub' hx
  exact hr u hu

lemma cross.clip (h : cross a b m S) (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b)
    (hs : ∀ x ∈ S, c ≤ ‖x‖ → ‖x‖ ≤ d → x ∈ U) : cross c d m U := by
  obtain ⟨γ,hγ,hd⟩ := h
  choose η hη hi hsub hr h0 h1 using fun i => clip_one (hγ i).1
    ((onSphere.mp (hγ i).2.2.2.1).trans_le hac)
    (hdb.trans_eq (onSphere.mp (hγ i).2.2.2.2).symm) hcd
  refine ⟨η,fun i => ⟨hη i,hi i,?_,onSphere.mpr (h0 i),onSphere.mpr (h1 i)⟩,
    fun i j hij => (hd i j hij).mono (hsub i) (hsub j)⟩
  intro t ht
  have hm := mem_image_of_mem (η i) ht
  exact hs _ ((hγ i).2.2.1.image_subset (hsub i hm)) (hr i _ hm).1 (hr i _ hm).2

lemma cross.scale {k : ℂ} (hk : k ≠ 0) (h : cross a b m S)
    (hs : MapsTo (fun z => k*z) S U) : cross (‖k‖*a) (‖k‖*b) m U := by
  obtain ⟨γ,hγ,hd⟩ := h
  have hin := mul_right_injective₀ hk
  refine ⟨fun i t => k * γ i t,fun i => ⟨continuousOn_const.mul (hγ i).1,
    fun _ hx _ hy e => (hγ i).2.1 hx hy (hin e),fun _ ht => hs ((hγ i).2.2.1 ht),
    onSphere.mpr (by rw [norm_mul,onSphere.mp (hγ i).2.2.2.1]),
    onSphere.mpr (by rw [norm_mul,onSphere.mp (hγ i).2.2.2.2])⟩,?_⟩
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨s,hs',rfl⟩ ⟨t,ht,he⟩
  exact disjoint_left.mp (hd i j hij) ⟨s,hs',rfl⟩ ⟨t,ht,hin he⟩

end
end Conjectures.BrownianBuriedPoints.InfiniteArmsAux
