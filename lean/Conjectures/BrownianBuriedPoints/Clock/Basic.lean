import Conjectures.BrownianBuriedPoints.Clock.Foundation.Events

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ClockAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ClockFoundation

variable {S S' A B A' B' : Set ℂ} {x y z : ℂ} {n m : ℕ} {r : ℝ}

lemma arc_expand (h : arc S A B n) (hs : S ⊆ S') (ha : A ⊆ A') (hb : B ⊆ B') :
    arc S' A' B' n := by
  obtain ⟨g,hg,hd⟩ := h
  exact ⟨g,fun i => ⟨(hg i).1,(hg i).2.1,fun _ ht => hs ((hg i).2.2.1 ht),
    ha (hg i).2.2.2.1,hb (hg i).2.2.2.2⟩,hd⟩

lemma arc_flip (h : arc S A B n) : arc S B A n := by
  obtain ⟨g,hg,hd⟩ := h
  have ht : MapsTo (fun t : ℝ => 1-t) I_unit I_unit :=
    fun _ h => ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have hs (i) : pathRev (g i) '' I_unit ⊆ g i '' I_unit :=
    fun _ ⟨_,h,e⟩ => ⟨_,ht h,e⟩
  refine ⟨fun i => pathRev (g i),fun i => ⟨pathRev_continuousOn (hg i).1,?_,
    fun _ h => (hg i).2.2.1 (ht h),?_,?_⟩,
    fun i j he => (hd i j he).mono (hs i) (hs j)⟩
  · exact fun _ ha _ hb he => sub_right_inj.mp ((hg i).2.1 (ht ha) (ht hb) he)
  · simpa [pathRev] using (hg i).2.2.2.2
  simpa [pathRev] using (hg i).2.2.2.1

lemma related_self (h : x ∈ S) : x ∈ RClass S x := ⟨h,h,.inl rfl⟩

lemma related_swap (h : y ∈ RClass S x) : x ∈ RClass S y :=
  ⟨h.2.1,h.1,h.2.2.imp Eq.symm fun hh t ht k => arc_flip (hh t ht k)⟩

lemma related_mono (h : y ∈ RClass S x) (hs : S ⊆ S') : y ∈ RClass S' x :=
  ⟨hs h.1,hs h.2.1,h.2.2.imp id fun hh t ht k => arcs_mono hs Subset.rfl (hh t ht k)⟩

lemma related_closed (hs : IsClosed S) (x : ℂ) : IsClosed (RClass S x) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨z,hz,_⟩ := Metric.mem_closure_iff.mp hy 1 zero_lt_one
  refine ⟨hz.1,hs.closure_subset (closure_mono (show RClass S x ⊆ S from fun _ h => h.2.1) hy),?_⟩
  by_cases e : x = y
  · exact .inl e
  right
  intro r hr n
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp hy _ (half_pos (lt_min hr (dist_pos.mpr (Ne.symm e))))
  have he : x ≠ w := by
    intro h
    rw [← h] at hw'
    linarith [min_le_right r (dist y x),dist_pos.mpr (Ne.symm e)]
  apply arc_expand (hw.2.2.resolve_left he _ (half_pos hr) n) Subset.rfl
    (ball_subset_ball (half_le_self hr.le))
  intro v hv
  exact mem_ball.mpr ((dist_triangle v w y).trans_lt (by
    rw [dist_comm w y]
    linarith [mem_ball.mp hv,min_le_left r (dist y x)]))

lemma all_split (h : connectedAll S A (B ∪ B')) :
    connectedAll S A B ∨ connectedAll S A B' := by
  classical
  by_contra! hn
  unfold connectedAll at hn
  push Not at hn
  obtain ⟨⟨n,hn⟩,m,hm⟩ := hn
  obtain ⟨g,hg,hd⟩ := h (n+m)
  let I := Finset.univ.filter fun i => g i 1 ∈ B
  have chooseArcs (k : ℕ) (U : Set ℂ) (F : Finset (Fin (n+m)))
      (hk : k ≤ F.card) (hu : ∀ i ∈ F, g i 1 ∈ U) : arc S A U k := by
    let e := (Fin.castLEEmb hk).trans (F.equivFin.symm.toEmbedding)
    refine ⟨fun i => g (e i),fun i =>
      ⟨(hg _).1,(hg _).2.1,(hg _).2.2.1,(hg _).2.2.2.1,hu _ (e i).property⟩,?_⟩
    exact fun i j hij => hd _ _ (fun he => hij (e.injective (Subtype.ext he)))
  by_cases hle : n ≤ I.card
  · exact hn (chooseArcs n B I hle fun _ hi => (Finset.mem_filter.mp hi).2)
  have hct : I.card + Iᶜ.card = n+m := by
    simp
  exact hm (chooseArcs m B' Iᶜ (by omega) fun i hi =>
    (hg i).2.2.2.2.resolve_left fun h' => (Finset.mem_compl.mp hi)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩))

end
end Conjectures.BrownianBuriedPoints.ClockAux
