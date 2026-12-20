import Conjectures.BrownianBuriedPoints.FiniteContact.Access
import Conjectures.BrownianBuriedPoints.Intersection.Minimal

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community modules FrozenTargets, Splice and Intersection, Apache-2.0.
-/

open Set Topology Filter
open Metric hiding mem_closure_iff
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open FrozenTargets LocalAccessMain ExcursionsBrownianBase IntersectionAux
noncomputable section

private def wing (S : Set ℂ) (z : ℂ) (r : ℝ) : Set ℂ :=
  ball z r ∪ ⋃ w ∈ ball z r, connectedComponentIn Sᶜ w

private lemma wing_open {S : Set ℂ} (hs : IsClosed S) (z : ℂ) (r : ℝ) :
    IsOpen (wing S z r) :=
  isOpen_ball.union (isOpen_biUnion fun _ _ => hs.isOpen_compl.connectedComponentIn)

private lemma wing_component {S : Set ℂ} {z u : ℂ} {r : ℝ} (hu : u ∈ wing S z r) :
    connectedComponentIn Sᶜ u ⊆ wing S z r := by
  rcases hu with h | h
  · exact fun _ hy => Or.inr (mem_biUnion h hy)
  · obtain ⟨w,hw,hw'⟩ := mem_iUnion₂.mp h
    rw [← connectedComponentIn_eq hw']
    exact fun _ hy => Or.inr (mem_biUnion hw hy)

private lemma separate_wings {f : Ω} {V : Set ℂ} {a b : ℂ}
    (ha : a ∈ V) (hb : b ∈ V) (hv : (T f 1)ᶜ ⊆ V) (hn : ¬PathIn V a b) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, Disjoint (wing (T f 1) a r) (ball b r) := by
  let S := T f 1
  have hs : IsClosed S := (isCompact_Icc.image (continuous_X f)).isClosed
  have hp : PropertyS S := by
    simpa only [S,T,union_self] using propertyS_of_two_intervals (continuous_X f)
      (show (0:ℝ) ≤ 1 from zero_le_one) (show (0:ℝ) ≤ 1 from zero_le_one)
  have hd : 0 < dist a b := dist_pos.mpr (fun he => hn (he ▸ PathIn.refl ha))
  let R := dist a b / 2
  have hR : 0 < R := half_pos hd
  let B := {G : Set ℂ | ∃ z ∈ Sᶜ ∩ ball a (R/16),
      ¬ connectedComponentIn Sᶜ z ⊆ ball a R ∧ G = connectedComponentIn Sᶜ z}
  have hf : B.Finite := finite_all_crossing_components (continuous_X f) zero_le_one a hR
  have he (G : Set ℂ) (hG : G ∈ B) :
      ∀ᶠ r : ℝ in 𝓝[>] 0, Disjoint G (ball a r) ∨ Disjoint G (ball b r) := by
    have avoid (x : ℂ) (hx : x ∉ closure G) : ∀ᶠ r : ℝ in 𝓝[>] 0, Disjoint G (ball x r) := by
      obtain ⟨d,hd',hdx⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x hx
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd')] with r hr
      exact disjoint_left.mpr fun _ hu hu' =>
        hdx (ball_subset_ball (le_of_lt hr) hu') (subset_closure hu)
    by_cases hA : a ∈ closure G
    · by_cases hB : b ∈ closure G
      · obtain ⟨z,hz,_,rfl⟩ := hG
        exact (hn ((approach hs hp hz.1 hA ha hv).trans
          (approach hs hp hz.1 hB hb hv).symm)).elim
      · exact (avoid b hB).mono fun _ h => Or.inr h
    · exact (avoid a hA).mono fun _ h => Or.inl h
  filter_upwards [hf.eventually_all.mpr he,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (show (0 : ℝ) < R / 16 by positivity))]
      with r hr hr'
  rw [disjoint_left]
  intro u h hu
  have HUB : dist u b < r := mem_ball.mp hu
  have hfar : u ∉ ball a R := by
    intro hnear
    have hdist := dist_triangle a u b
    rw [dist_comm a u] at hdist
    change r < R / 16 at hr'
    unfold R at *
    linarith [mem_ball.mp hnear]
  rcases h with h | h
  · exact hfar (ball_subset_ball (by change r < R / 16 at hr'; linarith) h)
  · obtain ⟨w,hw,hu'⟩ := mem_iUnion₂.mp h
    have hw' : w ∈ Sᶜ := connectedComponentIn_nonempty_iff.mp ⟨u,hu'⟩
    have hmem : connectedComponentIn Sᶜ w ∈ B :=
      ⟨w, ⟨hw', ball_subset_ball (le_of_lt hr') hw⟩, fun hsub => hfar (hsub hu'), rfl⟩
    rcases hr _ hmem with h1 | h2
    · exact disjoint_left.mp h1 (mem_connectedComponentIn hw') hw
    · exact disjoint_left.mp h2 hu' hu

/-- If finite spatial contacts at the given set do not suffice, a closed
obstacle missing the whole finite set still separates the two endpoints. -/
theorem obstacle_of_not_path {f : Ω} {x y : ℂ} (hx : x ∉ T f 1) (hy : y ∉ T f 1)
    {D : Set ℂ} (hd : D.Finite) (hn : ¬ PathIn ((T f 1)ᶜ ∪ D) x y) :
    ∃ A : Set ℂ, IsClosed A ∧ A ⊆ T f 1 \ D ∧ Blocks univ x y A := by
  let S := T f 1
  let V := Sᶜ ∪ D
  have hs : IsClosed S := (isCompact_Icc.image (continuous_X f)).isClosed
  have hv : Sᶜ ⊆ V := subset_union_left
  have hxv : x ∈ V := hv hx
  have hyv : y ∈ V := hv hy
  let L := {a ∈ insert x D | PathIn V x a}
  let R := {b ∈ insert y D | ¬ PathIn V x b}
  have hl : L.Finite := (hd.insert x).subset (sep_subset _ _)
  have hr : R.Finite := (hd.insert y).subset (sep_subset _ _)
  have hsep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ a ∈ L, ∀ b ∈ R, Disjoint (wing S a r) (ball b r) := by
    refine hl.eventually_all.mpr fun a ha => hr.eventually_all.mpr fun b hb => ?_
    have hbv : b ∈ V := by
      rcases hb.1 with he | hd'
      · exact (show b = y from he).symm ▸ hyv
      · exact Or.inr hd'
    exact separate_wings ha.2.right_mem hbv hv (fun h => hb.2 (ha.2.trans h))
  obtain ⟨r,hr0,hr'⟩ := (eventually_mem_nhdsWithin.and hsep).exists
  let W := ⋃ a ∈ L, wing S a r
  have ho : IsOpen W := isOpen_biUnion fun a _ => wing_open hs a r
  have hleft (a : ℂ) (ha : a ∈ L) : a ∈ W :=
    mem_biUnion ha (Or.inl (mem_ball_self hr0))
  have hright (b : ℂ) (hb : b ∈ R) : b ∉ closure W := by
    intro h
    obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.mp h r hr0
    obtain ⟨a,ha,haw⟩ := mem_iUnion₂.mp hw
    exact disjoint_left.mp (hr' a ha b hb) haw (mem_ball.mpr (by rwa [dist_comm]))
  have hxw : x ∈ W := hleft _ ⟨mem_insert _ _, PathIn.refl hxv⟩
  have hyw : y ∉ closure W := hright _ ⟨mem_insert _ _,hn⟩
  refine ⟨frontier W, isClosed_frontier, ?_, ?_⟩
  · intro u hu
    have hu' : u ∉ W := fun h => hu.2 (ho.interior_eq.symm ▸ h)
    constructor
    · by_contra hnS
      have hum : u ∈ Sᶜ := hnS
      obtain ⟨z,hz,hz'⟩ := mem_closure_iff.mp hu.1 _
        hs.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hum)
      obtain ⟨a,ha,haz⟩ := mem_iUnion₂.mp hz'
      apply hu'
      refine mem_biUnion ha (wing_component haz ?_)
      rw [← connectedComponentIn_eq hz]
      exact mem_connectedComponentIn hum
    · intro hud
      by_cases huV : PathIn V x u
      · exact hu' (hleft _ ⟨mem_insert_of_mem _ hud, huV⟩)
      · exact hright _ ⟨mem_insert_of_mem _ hud, huV⟩ hu.1
  · intro hyc
    let C := connectedComponentIn (univ \ frontier W) x
    have hc : C ⊆ W ∪ (closure W)ᶜ := by
      intro z hz
      by_cases hw : z ∈ W
      · exact Or.inl hw
      · exact Or.inr fun hzcl => (connectedComponentIn_subset _ _ hz).2
          ⟨hzcl, fun h => hw (interior_subset h)⟩
    have hxc : x ∈ C := mem_connectedComponentIn
      ⟨mem_univ _, fun h => h.2 (ho.interior_eq.symm ▸ hxw)⟩
    have hcw : C ⊆ W := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      ho isClosed_closure.isOpen_compl (disjoint_left.mpr fun _ h h' => h' (subset_closure h))
        hc ⟨x,hxc,hxw⟩
    exact hyw (subset_closure (hcw hyc))

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
