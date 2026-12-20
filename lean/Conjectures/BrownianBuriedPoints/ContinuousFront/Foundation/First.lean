import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Basic

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules FrozenTargets.PeanoMenger and Excursions.
-/
open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets
noncomputable section

def connectedAll (S A B : Set ℂ) := ∀ n : ℕ, arc S A B n
def active (a b : ℝ) (f : Ω) (t : ℝ) := connectedAll (T f t) (west a) (bank b)
def prior (a b : ℝ) (f : Ω) (t : ℝ) := ∀ u ∈ Icc (0:ℝ) t, ¬active a b f u
def timesR (a b : ℝ) (f : Ω) := {t | 0 ≤ t ∧ active a b f t}
def timesZ (a b : ℝ) (f : Ω) := {t | 0 ≤ t ∧
  X f t ∈ reach (T f t) (west a) ∩ reach (T f t) (bank b)}
def firstConclusion (a b : ℝ) (f : Ω) :=
  timesZ a b f ⊆ timesR a b f ∧ ((timesR a b f).Nonempty →
    IsLeast (timesR a b f) (sInf (timesR a b f)) ∧
    IsLeast (timesZ a b f) (sInf (timesR a b f)) ∧
    ∀ n : ℕ, ∃ t : ℝ, 0 ≤ t ∧ t < sInf (timesR a b f) ∧
      arc (T f t) (west a) (bank b) n)

variable {a b s t u r : ℝ} {f : Ω} {A B S S' : Set ℂ}

lemma shores (h : a < b) : Disjoint (west a) (bank b) :=
  disjoint_left.mpr fun _ h₁ h₂ => h.not_ge (le_trans h₂ h₁)

lemma connectedAll.mono (h : connectedAll S A B) (hs : S ⊆ S') : connectedAll S' A B :=
  fun n => arcs_mono hs Subset.rfl (h n)

lemma active_mono (a b : ℝ) (f : Ω) : Monotone (active a b f) :=
  fun _ _ h h' => connectedAll.mono h' (image_mono (Icc_subset_Icc_right h))

lemma prior_iff (ht : 0 ≤ t) : prior a b f t ↔ ¬active a b f t :=
  ⟨fun h => h t ⟨ht,le_rfl⟩, fun h _ hu h' => h (active_mono _ _ _ hu.2 h')⟩

lemma sep_of_fail (ht : 0 ≤ t) (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (hn : ¬connectedAll (T f t) A B) : ∃ D : Finset ℂ, FinSepSet (T f t) A B D := by
  unfold connectedAll at hn
  push Not at hn
  obtain ⟨n,hn⟩ := hn
  obtain ⟨D,_,h⟩ := (peano_menger_closed (continuous_X f) ht ha hb hd n).mp hn
  exact ⟨D,h⟩

lemma all_symm (ht : 0 ≤ t) (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    connectedAll (T f t) A B ↔ connectedAll (T f t) B A := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨D,hD⟩ := sep_of_fail ht hb ha hd.symm hn
    exact not_arc_of_finSep ⟨D,Nat.lt_succ_self _,flip_sep hD⟩ (h _)
  intro h
  by_contra hn
  obtain ⟨D,hD⟩ := sep_of_fail ht ha hb hd hn
  exact not_arc_of_finSep ⟨D,Nat.lt_succ_self _,flip_sep hD⟩ (h _)

lemma zero_fail (f : Ω) (A B : Set ℂ) : ¬connectedAll (T f 0) A B := by
  intro h
  obtain ⟨g,hg,_⟩ := h 1
  have hs : (T f 0).Subsingleton := by
    rw [T,Icc_self,image_singleton]
    exact subsingleton_singleton
  exact zero_ne_one ((hg 0).2.1 zero_mem_I_unit one_mem_I_unit
    (hs ((hg 0).2.2.1 zero_mem_I_unit) ((hg 0).2.2.1 one_mem_I_unit)))

lemma small_tail (f : Ω) (ht : 0 ≤ t) (hr : 0 < r) :
    ∃ s u : ℝ, 0 ≤ s ∧ (s < t ∨ s = 0) ∧ t < u ∧
      T f u ⊆ T f s ∪ ball (X f t) r ∧ s ≤ t := by
  obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp (continuous_X f) t r hr
  refine ⟨max 0 (t-δ/2),t+δ/2,le_max_left _ _,?_,by linarith,?_,max_le ht (by linarith)⟩
  · rcases ht.eq_or_lt with h|h
    · right; rw [← h,max_eq_left (by linarith)]
    exact Or.inl (max_lt h (by linarith))
  rintro _ ⟨v,⟨hv,hv'⟩,rfl⟩
  rcases le_or_gt v (max 0 (t-δ/2)) with h|h
  · exact .inl ⟨v,⟨hv,h⟩,rfl⟩
  right
  apply hd
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [le_max_right (0:ℝ) (t-δ/2)]

lemma earlier (ht : 0 ≤ t) (h : connectedAll (T f t) A B) (n : ℕ) :
    ∃ s : ℝ, 0 ≤ s ∧ s < t ∧ arc (T f s) A B n := by
  classical
  have hpos := ht.lt_of_ne (by rintro rfl; exact zero_fail f A B h)
  obtain ⟨γ,hγ,hd⟩ := h (n+1)
  have hex : ∃ i : Fin (n+1), ∀ j ≠ i, X f t ∉ γ j '' I_unit := by
    by_cases hp : ∃ i, X f t ∈ γ i '' I_unit
    · obtain ⟨i,hi⟩ := hp
      exact ⟨i,fun j hj h' => disjoint_left.mp (hd j i hj) h' hi⟩
    exact ⟨0,fun j _ h' => hp ⟨j,h'⟩⟩
  obtain ⟨i,hi⟩ := hex
  let g (j : Fin n) := γ (i.succAbove j)
  have hc : IsClosed (⋃ j, g j '' I_unit) := isClosed_iUnion_of_finite fun j =>
    (isCompact_Icc.image_of_continuousOn (hγ (i.succAbove j)).1).isClosed
  have hx : X f t ∉ ⋃ j, g j '' I_unit := by
    intro hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hp
    exact hi _ (i.succAbove_ne j) hj
  obtain ⟨r,hr,hr'⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hx
  obtain ⟨s,u,hs,hs',hu,hsub,_⟩ := small_tail f ht hr
  refine ⟨s,hs,hs'.elim id (fun he => he.trans_lt hpos),g,fun j =>
    ⟨(hγ _).1,(hγ _).2.1,?_,(hγ _).2.2.2⟩,
    fun j k hjk => hd _ _ (Fin.succAbove_right_injective.ne hjk)⟩
  intro v hv
  have hmem := (hγ (i.succAbove j)).2.2.1 hv
  exact (hsub (image_mono (Icc_subset_Icc_right hu.le) hmem)).resolve_right fun he =>
    hr' he (mem_iUnion.mpr ⟨j,mem_image_of_mem (g j) hv⟩)

/-- At the infimum, every sufficiently short continuation stays in the test ball.
A separator to that ball would force all orders at a single earlier time. -/
lemma critical_reach (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (ht : 0 ≤ t)
    (hbefore : ∀ s : ℝ, 0 ≤ s → s < t → ¬connectedAll (T f s) A B)
    (hafter : ∀ u > t, connectedAll (T f u) A B) :
    X f t ∈ reach (T f t) A := by
  classical
  by_contra hn
  obtain ⟨hx,r,hr,D,U,V,hu,hv,hd',hc,hA,hB⟩ := no_reach_sep ha ht hn
  obtain ⟨r₀,hr₀,hm⟩ := nhds_basis_closedBall.mem_iff.mp (ha.isOpen_compl.mem_nhds hx)
  let ρ := min r r₀
  obtain ⟨s,u,hs,hs',htu,hsub,hst⟩ := small_tail f ht (show 0 < ρ from lt_min hr hr₀)
  have hf : ¬connectedAll (T f s) A B := hs'.elim (hbefore s hs)
    (fun h => h.symm ▸ zero_fail f A B)
  obtain ⟨E,W,Z,hw,hz,hdis,hcov,h₁,h₂⟩ := sep_of_fail hs ha hb hd hf
  obtain ⟨g,hg,hg',hga,hgb⟩ := avoid_cut (D ∪ E) (hafter u htu _)
  have hp := isPreconnected_Icc.image g hg
  have h0 := mem_image_of_mem g zero_mem_I_unit
  have h1 := mem_image_of_mem g one_mem_I_unit
  let C := closedBall (X f t) ρ
  have hleft : ∀ z ∈ g '' I_unit, z ∉ ball (X f t) ρ →
      z ∈ T f t \ (D : Set ℂ) := by
    intro z hzg he
    have hh := hg' hzg
    exact ⟨image_mono (Icc_subset_Icc_right hst) ((hsub hh.1).resolve_right he),
      fun h' => hh.2 (Finset.mem_union.mpr (.inl h'))⟩
  have hnot : g 0 ∉ C := fun h =>
    hm (closedBall_subset_closedBall (min_le_right _ _) h) hga
  have hsmall : g '' I_unit ⊆ U \ C := by
    refine hp.subset_left_of_subset_union (hu.sdiff isClosed_closedBall)
      (hv.union (show IsOpen (ball (X f t) ρ) from isOpen_ball)) (disjoint_left.mpr ?_) ?_
      ⟨_,h0,hA ⟨hga,hleft _ h0 (fun h' => hnot (ball_subset_closedBall h'))⟩,hnot⟩
    · exact fun _ h h' => h'.elim (disjoint_left.mp hd' h.1)
        (fun he => h.2 (ball_subset_closedBall he))
    intro z hzg
    by_cases hball : z ∈ ball (X f t) ρ
    · exact .inr (.inr hball)
    have h := hleft z hzg hball
    exact (hc h).imp (fun h' => ⟨h',fun h'' => disjoint_left.mp hd' h'
      (hB ⟨closedBall_subset_closedBall (min_le_left _ _) h'',h⟩)⟩) Or.inl
  have ho : g '' I_unit ⊆ T f s \ (E : Set ℂ) := by
    intro z hz'
    have hh := hg' hz'
    exact ⟨(hsub hh.1).resolve_right fun e => (hsmall hz').2 (ball_subset_closedBall e),
      fun h' => hh.2 (Finset.mem_union.mpr (.inr h'))⟩
  exact disjoint_left.mp hdis (hp.subset_left_of_subset_union hw hz hdis
    (ho.trans hcov) ⟨_,h0,h₁ ⟨hga,ho h0⟩⟩ h1) (h₂ ⟨hgb,ho h1⟩)

theorem inf_in_Z (hab : a < b) (hne : (timesR a b f).Nonempty) :
    sInf (timesR a b f) ∈ timesZ a b f := by
  let t := sInf (timesR a b f)
  have ht : 0 ≤ t := le_csInf hne (fun _ h => h.1)
  have hb : BddBelow (timesR a b f) := ⟨0,fun _ h => h.1⟩
  have he (s : ℝ) (hs : 0 ≤ s) (hst : s < t) : ¬active a b f s :=
    fun h => hst.not_ge (csInf_le hb ⟨hs,h⟩)
  have hl (u : ℝ) (hu : t < u) : active a b f u := by
    obtain ⟨v,hv,hvu⟩ := exists_lt_of_csInf_lt hne hu
    exact active_mono a b f hvu.le hv.2
  refine ⟨ht,critical_reach (closed_west a) (closed_bank b) (shores hab) ht he hl,
    critical_reach (closed_bank b) (closed_west a) (shores hab).symm ht ?_ ?_⟩
  · exact fun s hs hst h => he s hs hst
      ((all_symm hs (closed_west a) (closed_bank b) (shores hab)).mpr h)
  exact fun u hu => (all_symm (ht.trans hu.le) (closed_west a) (closed_bank b)
    (shores hab)).mp (hl u hu)

theorem first_iff (hab : a < b) : firstConclusion a b f ↔ timesZ a b f ⊆ timesR a b f := by
  refine ⟨fun h => h.1,fun h => ⟨h,fun hne => ?_⟩⟩
  have hz := inf_in_Z hab hne
  have hr := h hz
  have lb : sInf (timesR a b f) ∈ lowerBounds (timesR a b f) :=
    fun _ hm => csInf_le ⟨0,fun _ h' => h'.1⟩ hm
  exact ⟨⟨hr,lb⟩,⟨hz,fun _ h' => lb (h h')⟩,earlier hr.1 hr.2⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
