import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Attach
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.ArcBorel
import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Stop

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets
noncomputable section

variable {A K B₀ : Set ℂ} {a b t : ℝ} {f : Ω} {σ : Ω → ℝ} {B : Set Ω}

lemma meet_compact (ha : IsClosed A) (hk : IsCompact K) (ht : 0 ≤ t)
    (h : connectedAll (T f t) A K) : (reach (T f t) A ∩ K).Nonempty := by
  classical
  by_contra hn
  have hsep (x : K) : ∃ r > 0, ∃ D : Finset ℂ,
      FinSepSet (T f t) A (closedBall x.val r) D :=
    (no_reach_sep ha ht (fun hr => hn ⟨_,hr,x.property⟩)).2
  choose r hr D hD using hsep
  have hcov : K ⊆ ⋃ x : K, ball x.val (r x) := fun z hz =>
    mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (hr _)⟩
  obtain ⟨I,hI⟩ := hk.elim_finite_subcover _ (fun _ => isOpen_ball) hcov
  obtain ⟨g,hg,hsub,hg₀,hg₁⟩ := avoid_cut (I.biUnion D) (h _)
  obtain ⟨x,hx,hball⟩ := mem_iUnion₂.mp (hI hg₁)
  obtain ⟨U,V,hu,hv,hd,hc,h₁,h₂⟩ := hD x
  have hs : g '' I_unit ⊆ T f t \ (D x : Set ℂ) :=
    fun _ hz => ⟨(hsub hz).1, fun h' => (hsub hz).2 (Finset.mem_biUnion.mpr ⟨x,hx,h'⟩)⟩
  have h₀ := mem_image_of_mem g zero_mem_I_unit
  have h₁' := mem_image_of_mem g one_mem_I_unit
  exact disjoint_left.mp hd ((isPreconnected_Icc.image g hg).subset_left_of_subset_union
    hu hv hd (hs.trans hc) ⟨_,h₀,h₁ ⟨hg₀,hs h₀⟩⟩ h₁')
    (h₂ ⟨ball_subset_closedBall hball,hs h₁'⟩)

lemma measurable_all (ht : 0 ≤ t) (ha : IsClosed A) (hb : IsClosed B₀) (hd : Disjoint A B₀) :
    MeasurableSet {g : Ω | connectedAll (T g t) A B₀} := by
  simp only [connectedAll,ofPred_forall]
  exact MeasurableSet.iInter fun n => measurable_arc ht ha hb hd n

lemma measurable_near (ha : IsClosed A) (hn : A.Nonempty) (x : ℂ) :
    Measurable (fun f => infDist x (reach (T f 1) A)) := by
  refine measurable_of_Iio fun r => ?_
  let Q (q : ℚ) (f : Ω) :=
    (A ∩ closedBall x (q:ℝ)).Nonempty ∨ connectedAll (T f 1) A (closedBall x q)
  have he : (fun f => infDist x (reach (T f 1) A)) ⁻¹' Iio r =
      ⋃ q : ℚ, ⋃ (_ : (q:ℝ) < r), {f | Q q f} := by
    ext f
    rw [mem_preimage,mem_Iio,infDist_lt_iff (reach_ne hn _)]
    constructor
    · rintro ⟨z,hz,hzr⟩
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hzr
      refine mem_iUnion₂.mpr ⟨q,hq',?_⟩
      rw [dist_comm] at hq
      rcases hz with hz|hz
      · exact .inl ⟨z,hz,mem_closedBall.mpr hq.le⟩
      exact .inr fun n => arcs_mono Subset.rfl (closedBall_subset_closedBall'
        (by linarith : ((q:ℝ)-dist z x) + dist z x ≤ q)) (hz _ (sub_pos.mpr hq) n)
    intro hf
    obtain ⟨q,hq,hh⟩ := mem_iUnion₂.mp hf
    have hm : (reach (T f 1) A ∩ closedBall x (q:ℝ)).Nonempty := by
      rcases hh with ⟨z,hz,hz'⟩|h
      · exact ⟨z,.inl hz,hz'⟩
      exact meet_compact ha (isCompact_closedBall _ _) zero_le_one h
    obtain ⟨z,hz,hz'⟩ := hm
    exact ⟨z,hz,by rw [dist_comm]; exact (mem_closedBall.mp hz').trans_lt hq⟩
  rw [he]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
  by_cases h : (A ∩ closedBall x (q:ℝ)).Nonempty
  · simp [Q,h]
  simpa only [Q,h,false_or] using
    measurable_all zero_le_one ha isClosed_closedBall (not_nonempty_iff_eq_empty.mp h
      |> disjoint_iff_inter_eq_empty.mpr)

def resize (c : ℝ≥0) (f : F) : F := ⟨fun t => f (c*t),by fun_prop⟩
def resize2 (c : ℝ≥0) (f : Ω) : Ω := (resize c f.1,resize c f.2)

lemma resize_cont : Continuous (fun u : ℝ≥0 × F => resize u.1 u.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun u : (ℝ≥0 × F) × ℝ≥0 => u.1.2 (u.1.1*u.2))
  fun_prop

lemma resize_trace (c : ℝ≥0) (f : Ω) : T (resize2 c f) 1 = T f c := by
  have he (s : ℝ) (hs : 0 ≤ s) : X (resize2 c f) s = X f (c*s) := by
    have he' : ((c:ℝ)*s).toNNReal = c*s.toNNReal := by
      ext
      simp [Real.coe_toNNReal _ hs]
      exact mul_nonneg c.2 hs
    simp [X,resize2,resize,he']
  ext z
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨c*s,⟨mul_nonneg c.2 hs.1,mul_le_of_le_one_right c.2 hs.2⟩,(he s hs.1).symm⟩
  rintro ⟨s,hs,rfl⟩
  rcases c.2.eq_or_lt with h|h
  · have he' := le_antisymm (hs.2.trans_eq h.symm) hs.1
    exact ⟨0,zero_mem_I_unit,by rw [he 0 le_rfl,mul_zero,he']⟩
  exact ⟨s/c,⟨div_nonneg hs.1 h.le,(div_le_one h).mpr hs.2⟩,by
    erw [he _ (div_nonneg hs.1 h.le),mul_div_cancel₀ _ h.ne']⟩

def tip (σ : Ω → ℝ) (f : Ω) := X f (σ f)
def heightAt (a b : ℝ) (σ : Ω → ℝ) (f : Ω) :=
  gap a b (T f (σ f)) (tip σ f)

lemma Past.tip_meas (h : Past σ B) : Measurable (tip σ) :=
  path_joint.measurable.comp (measurable_id.prodMk h.meas)

lemma Past.height_meas (h : Past σ B) (a b : ℝ) : Measurable (heightAt a b σ) := by
  have hm : Measurable (fun f => resize2 (epoch σ f) f) :=
    (resize_cont.measurable.comp (h.meas.real_toNNReal.prodMk measurable_fst)).prodMk
      (resize_cont.measurable.comp (h.meas.real_toNNReal.prodMk measurable_snd))
  have aux {A : Set ℂ} (ha : IsClosed A) (hn : A.Nonempty) :
      Measurable (fun f => infDist (tip σ f) (reach (T f (σ f)) A)) := by
    have he := measurable_uncurry_of_continuous_of_measurable
      (u := fun x f => infDist x (reach (T f 1) A))
      (fun _ => continuous_infDist_pt _) (measurable_near ha hn)
    have he' := he.comp (h.tip_meas.prodMk hm)
    simpa only [Function.comp_def,Function.uncurry,resize_trace,h.coe] using he'
  exact (aux (closed_west a) (west_ne a)).max (aux (closed_bank b) (bank_ne b))

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
