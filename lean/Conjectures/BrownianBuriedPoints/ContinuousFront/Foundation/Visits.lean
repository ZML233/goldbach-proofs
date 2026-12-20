import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Net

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

variable {P : Measure F} [IsProbabilityMeasure P] {s t r R : ℝ} {x y : ℂ}
  {f : Ω} {l : List ℚ}

def moving (f : Ω) := ∀ u v : ℚ, 0 ≤ (u:ℝ) → (u:ℝ) < v → X f u ≠ X f v

lemma ae_moving (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ f ∂P.prod P, moving f := by
  unfold moving
  refine ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => ae_all_iff.mpr fun hu =>
    ae_all_iff.mpr fun huv => ?_
  filter_upwards [ae_point_notMem_future hB.toIsPreBrownianReal hu huv le_rfl] with f hf he
  exact hf ⟨_,⟨le_rfl,le_rfl⟩,he.symm⟩

lemma moving.next (h : moving f) (x : ℂ) (hs : 0 ≤ s) (hst : s < t) :
    ∃ b : ℚ, s < b ∧ (b:ℝ) < t ∧ X f b ≠ x := by
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn hst
  obtain ⟨v,hv,hv'⟩ := exists_rat_btwn hu'
  by_cases he : X f u = x
  · exact ⟨v,hu.trans hv,hv',fun e => h u v (hs.trans hu.le) hv (he.trans e.symm)⟩
  exact ⟨u,hu,hu',he⟩

def visitsList (f : Ω) (x : ℂ) : List ℚ → Prop
  | [] => True
  | b::l => visitsList f x l ∧ (∃ s ∈ Icc (lastRead l) (b:ℝ), X f s = x) ∧ X f b ≠ x

lemma visits_ordered (h : visitsList f x l) : ordered l := by
  induction l with
  | nil => trivial
  | cons b l ih =>
    obtain ⟨s,hs,_⟩ := h.2.1
    exact ⟨ih h.1,hs.1.trans hs.2⟩

lemma extract_visits (hm : moving f) (D : Finset ℝ) (ht : 0 < t)
    (hd : ∀ s ∈ D, s ∈ Ico 0 t ∧ X f s = x) :
    ∃ l : List ℚ, visitsList f x l ∧ lastRead l < t ∧ l.length = D.card := by
  classical
  induction D using Finset.strongInductionOn generalizing t with
  | _ D ih =>
    by_cases he : D.Nonempty
    · let u := D.max' he
      have hu := D.max'_mem he
      obtain ⟨b,hb,hb',hne⟩ := hm.next x (hd u hu).1.1 (hd u hu).1.2
      by_cases hu0 : 0 < u
      · obtain ⟨l,hl,hl',hlen⟩ := ih _ (Finset.erase_ssubset hu) hu0 (by
          intro s hs
          obtain ⟨hsu,hsD⟩ := Finset.mem_erase.mp hs
          exact ⟨⟨(hd s hsD).1.1,(D.le_max' _ hsD).lt_of_ne hsu⟩,(hd s hsD).2⟩)
        refine ⟨b::l,⟨hl,⟨u,⟨hl'.le,hb.le⟩,(hd u hu).2⟩,hne⟩,hb',?_⟩
        rw [List.length_cons,hlen,Finset.card_erase_add_one hu]
      have heq : D = {u} := by
        ext z
        rw [Finset.mem_singleton]
        exact ⟨fun hz => le_antisymm (D.le_max' z hz)
          ((not_lt.mp hu0).trans (hd z hz).1.1),fun hz => hz.symm ▸ hu⟩
      exact ⟨[b],⟨trivial,⟨u,⟨(hd u hu).1.1,hb.le⟩,(hd u hu).2⟩,hne⟩,hb',by simp [heq]⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    exact ⟨[],trivial,ht,rfl⟩

def exposedAt (f : Ω) (t : ℝ) (x y : ℂ) :=
  y ∉ T f t ∧ x ∈ frontier (connectedComponentIn (T f t)ᶜ y)

lemma exposed_access (h : exposedAt f t x y) (hs : s ≤ t) (hr : 0 < r)
    (hy : 2*R ≤ dist y x) (hr' : r ≤ R) {z : ℂ} (hz : dist x z ≤ r/2) :
    f ∈ accessible z r R s := by
  let U := connectedComponentIn (T f t)ᶜ y
  have ho : IsOpen U := (compact_trace _ _).isClosed.isOpen_compl.connectedComponentIn
  have hc : IsConnected U := isConnected_connectedComponentIn_iff.mpr h.1
  obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.mp h.2.1 _ (half_pos hr)
  have hp := (ho.isConnected_iff_isPathConnected.mp hc).joinedIn _ hw y
    (mem_connectedComponentIn h.1)
  let γ := hp.somePath
  refine ⟨range γ,isCompact_range γ.continuous,(isPreconnected_range γ.continuous),
    ⟨w,⟨0,γ.source⟩,?_⟩,⟨y,⟨1,γ.target⟩,?_⟩,?_⟩
  · rw [dist_comm] at hw'
    linarith [dist_triangle w x z]
  · linarith [dist_triangle y z x,dist_comm x z]
  rintro _ hw ⟨u,rfl⟩
  exact connectedComponentIn_subset _ _ (hp.somePath_mem u)
    (image_mono (Icc_subset_Icc_right hs) hw)

lemma visit_scale (h : exposedAt f t x y) (hl : visitsList f x l) (ht : lastRead l ≤ t)
    (hx : x ∈ T f t) : ∃ δ > 0, ∀ R : ℝ, 0 < R → R ≤ δ →
    ∀ r : ℝ, 0 < r → r ≤ R → ∀ z : ℂ, dist x z ≤ r/2 → f ∈ passes z r R l := by
  induction l with
  | nil => exact ⟨1,zero_lt_one,fun _ _ _ _ _ _ _ _ => mem_univ _⟩
  | cons b l ih =>
    obtain ⟨s,hs,he⟩ := hl.2.1
    obtain ⟨δ,hδ,hh⟩ := ih hl.1 (hs.1.trans (hs.2.trans ht))
    have hy : 0 < dist y x := dist_pos.mpr (fun e => h.1 (e.symm ▸ hx))
    have hb : 0 < dist (X f b) x := dist_pos.mpr hl.2.2
    refine ⟨min δ (min (dist y x / 2) (dist (X f b) x / 2)),
      lt_min hδ (lt_min (half_pos hy) (half_pos hb)),?_⟩
    intro R hR hR' r hr hr' z hz
    obtain ⟨hδ',hm⟩ := le_min_iff.mp hR'
    obtain ⟨hy',hb'⟩ := le_min_iff.mp hm
    refine ⟨hh R hR hδ' r hr hr' z hz,⟨⟨s,hs,?_⟩,?_⟩,exposed_access h ht hr
      (by linarith) hr' hz⟩
    · rw [sensor,he]; exact sub_nonpos.mpr hz
    change R ≤ dist (X f b) z
    linarith [dist_triangle (X f b) z x,dist_comm z x]

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
