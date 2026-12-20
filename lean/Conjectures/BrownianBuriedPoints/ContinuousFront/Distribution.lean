import Conjectures.BrownianBuriedPoints.ContinuousFront.Basic

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets and Excursions modules (Apache-2.0).
-/

open Set Topology Filter MeasureTheory
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def disp (f : Ω) (b t : ℝ) := b - front f b t

def Stable (f : Ω) (b : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ p : ℂ, (∀ u > t, p ∈ reach (T f u) (bank b)) →
    p ∈ reach (T f t) (bank b)

lemma disp_mono (f : Ω) (b : ℝ) : Monotone (disp f b) :=
  fun _ _ h => sub_le_sub_left (decreasing f b h) b

lemma disp_right_of_le {f : Ω} {b : ℝ}
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ p : ℂ, (∀ u > t, p ∈ reach (T f u) (bank b)) →
      front f b t ≤ p.re) (t : ℝ) :
    ContinuousWithinAt (disp f b) (Ici t) t := by
  have hm := disp_mono f b
  rw [← continuousWithinAt_Ioi_iff_Ici, hm.continuousWithinAt_Ioi_iff_rightLim_eq]
  refine le_antisymm ?_ (hm.le_rightLim le_rfl)
  rcases lt_or_ge t 0 with hneg | ht
  · exact (hm.rightLim_le hneg).trans (by
      simp only [disp, initial f b le_rfl, initial f b hneg.le, le_refl])
  by_contra! hlt
  obtain ⟨a,ha,ha'⟩ := exists_between hlt
  have hba : b-a < front f b t := by unfold disp at ha; linarith
  have hzero : 0 < a := by linarith [front_le_bank f b t]
  let E (i : Ioi t) := reach (T f i.val) (bank b) ∩ {z : ℂ | z.re ≤ b-a}
  have hclosed (i : Ioi t) : IsClosed (E i) :=
    (closed_reach _ (closed_bank b)).inter (isClosed_le Complex.continuous_re continuous_const)
  have hcompact (i : Ioi t) : IsCompact (E i) := by
    refine (compact_trace f i.val).of_isClosed_subset (hclosed i) ?_
    intro z hz
    exact in_trace (compact_trace f i.val).isClosed hz.1 (fun h =>
      (show z.re < b from lt_of_le_of_lt hz.2 (sub_lt_self b hzero)).not_ge h)
  have hne (i : Ioi t) : (E i).Nonempty := by
    have hh : a < b - front f b i.val := ha'.trans_le (hm.rightLim_le i.property)
    have hh' : sInf (Complex.re '' reach (T f i.val) (bank b)) < b-a := by
      change front f b i.val < b-a
      linarith
    obtain ⟨_,⟨z,hz,rfl⟩,hza⟩ := exists_lt_of_csInf_lt ⟨_,bank_point f b i.val⟩ hh'
    exact ⟨z,hz,hza.le⟩
  have hdir : Directed (· ⊇ ·) E := by
    have hanti : Monotone E := fun i j hij =>
        (inter_subset_inter (increasing (image_mono (Icc_subset_Icc_right (show i.val ≤ j.val from hij)))) Subset.rfl)
    exact fun i j => ⟨min i j, hanti (min_le_left i j), hanti (min_le_right i j)⟩
  let i₀ : Ioi t := ⟨t+1, lt_add_one t⟩
  have : Nonempty (Ioi t) := ⟨i₀⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed E hdir
    hne hcompact hclosed
  have hr := hs t ht z fun u hu => (mem_iInter.mp hz ⟨u,hu⟩).1
  exact hba.not_ge (hr.trans (mem_iInter.mp hz i₀).2)

lemma disp_right {f : Ω} {b : ℝ} (hs : Stable f b) (t : ℝ) :
    ContinuousWithinAt (disp f b) (Ici t) t :=
  disp_right_of_le (fun u hu p hp => front_le (hs u hu p hp)) t

def distFn {f : Ω} {b : ℝ} (hs : Stable f b) : StieltjesFunction ℝ :=
  ⟨disp f b, disp_mono f b, disp_right hs⟩

lemma law {f : Ω} {b : ℝ} (hs : Stable f b) (t : ℝ) :
    (distFn hs).measure (Ioc 0 t) = ENNReal.ofReal (b - front f b t) := by
  rw [StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (b - front f b t - (b - front f b 0)) = _
  rw [initial f b le_rfl, sub_self, sub_zero]

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
