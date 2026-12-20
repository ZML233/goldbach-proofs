import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Power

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

def gap (a b : ℝ) (S : Set ℂ) (x : ℂ) :=
  max (infDist x (ContinuousFrontFoundation.reach S (west a))) (infDist x (ContinuousFrontFoundation.reach S (bank b)))

lemma west_ne (a : ℝ) : (west a).Nonempty := ⟨a,by simp [west]⟩
lemma bank_ne (b : ℝ) : (bank b).Nonempty := ⟨b,by simp [bank]⟩
lemma reach_ne {A : Set ℂ} (h : A.Nonempty) (S : Set ℂ) :
    (ContinuousFrontFoundation.reach S A).Nonempty := h.mono subset_union_left

variable {S A U V G : Set ℂ} {x : ℂ} {r h a b t : ℝ} {f : Ω}

lemma gap_nonneg : 0 ≤ gap a b S x := infDist_nonneg.trans (le_max_left _ _)

lemma gap_pos : 0 < gap a b S x ↔
    x ∉ ContinuousFrontFoundation.reach S (west a) ∩ ContinuousFrontFoundation.reach S (bank b) := by
  rw [gap,lt_max_iff,← (closed_reach S (closed_west a)).notMem_iff_infDist_pos
    (reach_ne (west_ne a) _),← (closed_reach S (closed_bank b)).notMem_iff_infDist_pos
    (reach_ne (bank_ne b) _)]
  simp only [mem_inter_iff,not_and_or]

lemma near_shore (ha : A.Nonempty) (hc : IsPreconnected A)
    (h : infDist x (ContinuousFrontFoundation.reach S A) < r)
    {F : Finset ℂ} (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hcov : S \ (F : Set ℂ) ⊆ U ∪ V) (hA : A ∩ (S \ (F : Set ℂ)) ⊆ U) :
    ∃ D : Set ℂ, IsPreconnected D ∧ A ⊆ D ∧ D ⊆ A ∪ U ∧ ∃ y ∈ D, dist y x ≤ r := by
  obtain ⟨q,hq,hle⟩ := (infDist_lt_iff (reach_ne ha _)).mp h
  rw [dist_comm] at hle
  rcases hq with hq|hq
  · exact ⟨A,hc,Subset.rfl,subset_union_left,q,hq,hle.le⟩
  obtain ⟨g,hg,hs,h₀,h₁⟩ := avoid_cut F (hq _ (sub_pos.mpr hle) _)
  have hp := isPreconnected_Icc.image g hg
  have hs' := hp.subset_left_of_subset_union hu hv hd (hs.trans hcov)
    ⟨_,mem_image_of_mem g zero_mem_I_unit,hA ⟨h₀,hs (mem_image_of_mem g zero_mem_I_unit)⟩⟩
  exact ⟨_,hc.union' ⟨_,h₀,mem_image_of_mem g zero_mem_I_unit⟩ hp,subset_union_left,
    union_subset_union Subset.rfl hs',g 1,.inr (mem_image_of_mem g one_mem_I_unit),
    (dist_triangle _ q _).trans (by linarith [mem_closedBall.mp h₁])⟩

lemma touches_shore (ha : IsPreconnected A) (hy : ∃ y ∈ A, 2*r ≤ dist y x)
    (h : infDist x (ContinuousFrontFoundation.reach S A) < r/2)
    {F : Finset ℂ} (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hcov : S \ (F : Set ℂ) ⊆ U ∪ V) (hA : A ∩ (S \ (F : Set ℂ)) ⊆ U)
    (hb : barrier (r/2) (2*r) G) (hg : ∀ z ∈ G, x+z ∈ A → x+z ∈ U) :
    ((fun z => x+z) '' G ∩ U).Nonempty := by
  obtain ⟨y,hy,hy'⟩ := hy
  obtain ⟨D,hD,hAD,hs,w,hw,hw'⟩ := near_shore ⟨y,hy⟩ ha h hu hv hd hcov hA
  obtain ⟨_,⟨z,hz,rfl⟩,hg'⟩ := hb.2 _ (hD.image (fun z => z-x) (by fun_prop))
    _ (mem_image_of_mem _ hw) (by rwa [← dist_eq_norm])
    _ (mem_image_of_mem _ (hAD hy)) (by rwa [← dist_eq_norm])
  have he : x + (z-x) = z := by abel
  refine ⟨z,⟨_,hg',he⟩,(hs hz).elim (fun h' => ?_) id⟩
  rw [← he] at h' ⊢
  exact hg _ hg' h'

lemma far_shore (c : ℝ) (hc : ∀ z : ℂ, z.re = c → z ∈ A) (x : ℂ) (r : ℝ) :
    ∃ y ∈ A, 2*r ≤ dist y x := by
  let y := (c:ℂ) + ((2*r + x.im:ℝ):ℂ) * Complex.I
  refine ⟨y,hc _ (by simp [y]),?_⟩
  rw [dist_eq_norm]
  refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm (y-x)))
  simp [y]

theorem activates (hab : a < b) (ht : 0 ≤ t) (hs : S ⊆ T f t)
    (h : guarded (gap a b S x) G) (hg : MapsTo (fun z => x+z) G (T f t)) :
    active a b f t := by
  by_contra hn
  obtain ⟨F,U,V,hu,hv,hd,hcov,hU,hV⟩ :=
    sep_of_fail ht (closed_west a) (closed_bank b) (shores hab) hn
  obtain ⟨r,hr,hf⟩ := h
  obtain ⟨E,he⟩ := pull_finite F (show Function.Injective (fun z => x+z) from add_right_injective x)
  obtain ⟨C,hC,hb⟩ := hf E
  have hsub : (fun z => x+z) '' C ⊆ T f t \ (F : Set ℂ) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨hg (hC hz).1,fun h' => (hC hz).2 (he _ h')⟩
  have hss : S \ (F : Set ℂ) ⊆ T f t \ (F : Set ℂ) := sdiff_subset_sdiff hs Subset.rfl
  have h₁ := touches_shore (A := west a) (convex_halfSpace_re_le a).isPreconnected
    (far_shore a (fun _ h' => h'.le) x r) (lt_of_le_of_lt (le_max_left _ _) hr)
    hu hv hd (hss.trans hcov) (fun _ hz => hU ⟨hz.1,hss hz.2⟩) hb
    (fun _ hz hz' => hU ⟨hz',hsub (mem_image_of_mem _ hz)⟩)
  have h₂ := touches_shore (A := bank b) (convex_halfSpace_re_ge b).isPreconnected
    (far_shore b (fun _ h' => h'.ge) x r) (lt_of_le_of_lt (le_max_right _ _) hr)
    hv hu hd.symm (fun _ hz => (hcov (hss hz)).symm) (fun _ hz => hV ⟨hz.1,hss hz.2⟩) hb
    (fun _ hz hz' => hV ⟨hz',hsub (mem_image_of_mem _ hz)⟩)
  obtain ⟨z,hz,hz'⟩ := h₂
  exact disjoint_left.mp hd ((hb.1.image (fun z => x+z) (by fun_prop)).subset_left_of_subset_union
    hu hv hd (hsub.trans hcov) h₁ hz) hz'

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
