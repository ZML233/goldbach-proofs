import Conjectures.BrownianBuriedPoints.FiniteContact.Ports

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets, Excursions and Intersection modules.
-/
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase FrozenTargets IntersectionAux
noncomputable section

def ports (U : Set ℂ) (p q : ℂ) (r : ℝ) (C : Set ℂ) :=
  Blocks U p q C ∧ ball p r ⊆ U \ C ∧ ball q r ⊆ U \ C

lemma ports_pos {μ : Measure Ω} {p q : ℂ} {U : Set ℂ} {N : ℝ}
    (ho : IsOpen U) (hp : p ∈ U ∩ avoids μ) (hq : q ∈ U ∩ avoids μ)
    (hn : ¬clear μ N U p q) :
    ∃ r : ℝ, 0 < r ∧ 0 < μ (runs N (ports U p q r)) := by
  have ht : ∀ᵐ f ∂μ, ∀ n : ℕ, f ∈ runs N (ports U p q (1/(n+1:ℝ))) →
      0 < μ (runs N (ports U p q (1/(n+1:ℝ)))) :=
    ae_all_iff.mpr fun _ => typical_event _ _
  by_contra h
  apply hn
  filter_upwards [ht,show ∀ᵐ f ∂μ, p ∉ T f 1 from hp.2,
    show ∀ᵐ f ∂μ, q ∉ T f 1 from hq.2] with f hf hfp hfq
  rintro ⟨hb,hr⟩
  have ho' : IsOpen (U \ T f 1) :=
    ho.sdiff (isCompact_Icc.image (continuous_X f)).isClosed
  obtain ⟨a,ha,hpa⟩ := Metric.isOpen_iff.mp ho' p ⟨hp.1,hfp⟩
  obtain ⟨b,hb',hqb⟩ := Metric.isOpen_iff.mp ho' q ⟨hq.1,hfq⟩
  obtain ⟨n,hn'⟩ := exists_nat_one_div_lt (lt_min ha hb')
  apply h
  refine ⟨_,by positivity,hf n ⟨hb,hr.mono ?_⟩⟩
  intro C hc _ _ he
  have hs := sdiff_subset_sdiff (Subset.rfl (s := U)) hc
  exact ⟨he,(ball_subset_ball (hn'.le.trans (min_le_left _ _))).trans (hpa.trans hs),
    (ball_subset_ball (hn'.le.trans (min_le_right _ _))).trans (hqb.trans hs)⟩

lemma ports_meet {U C D : Set ℂ} {p q : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ports U p q r C) (hd : IsPreconnected D) (hs : D ⊆ U)
    (hp : (D ∩ ball p r).Nonempty) (hq : (D ∩ ball q r).Nonempty) :
    (C ∩ D).Nonempty := by
  by_contra hn
  obtain ⟨x,hx,hxp⟩ := hp
  obtain ⟨y,hy,hyq⟩ := hq
  have hsd : D ⊆ U \ C := fun z hz => ⟨hs hz, fun h' => hn ⟨z,h',hz⟩⟩
  have hx' := (convex_ball p r).isPreconnected.subset_connectedComponentIn
    (mem_ball_self hr) h.2.1 hxp
  have hy' := hd.subset_connectedComponentIn hx hsd hy
  apply h.1
  rw [connectedComponentIn_eq hx',connectedComponentIn_eq hy']
  exact (convex_ball q r).isPreconnected.subset_connectedComponentIn hyq h.2.2 (mem_ball_self hr)

structure Lock (μ : Measure Ω) where
  N : ℝ
  hN : 0 < N
  H : Set ℂ → Prop
  V : Set ℂ → Prop
  hH : 0 < μ (runs N H)
  hV : 0 < μ (runs N V)
  w : ℂ × ℂ
  live : w.2 ≠ 0
  cross : ∀ᶠ u in 𝓝 w, ∀ C D, H C → V D → IsConnected D → D ⊆ closedBall 0 N →
    (C ∩ (aff u '' D)).Nonempty

lemma lock_exists {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P)
    (h : 0 < (P.prod P) {f | ¬BoundedOrder (T f 1)}) : Nonempty (Lock (P.prod P)) := by
  obtain ⟨N,x,y,d,hN,hlt,hs⟩ := oriented h
  have hd := dense_avoids hB
  obtain ⟨U,ho,hu,hfar⟩ := far_block hd hlt hs
  have hne : x ≠ y := fun he => hlt.ne (congrArg (fun z => (axis d z).re) he)
  obtain ⟨p,hp,q,hq,hn,hw,hsub⟩ := near_block hd hne ho hu hfar
  obtain ⟨r,hr,hport⟩ := ports_pos ho hp hq hn
  let w := align x y p q
  have h1 : aff w x = p := by simp [aff,w,align]
  have h2 : aff w y = q := by
    have he := div_mul_cancel₀ (q-p) (sub_ne_zero.mpr hne.symm)
    unfold aff w align
    dsimp
    linear_combination he
  let g (v : (ℂ × ℂ) × (ℂ × ℂ)) := (aff v.1 v.2.1,aff v.1 v.2.2)
  have hg : Continuous g := by unfold g aff; fun_prop
  have he : g (w,(x,y)) ∈ ball p r ×ˢ ball q r := by
    simp only [g,h1,h2]
    exact ⟨mem_ball_self hr,mem_ball_self hr⟩
  obtain ⟨W,hW,A,hA,hg'⟩ := mem_nhds_prod_iff.mp
    (((isOpen_ball.prod isOpen_ball).preimage hg).mem_nhds he)
  obtain ⟨B,hB',hoB,hxy⟩ := mem_nhds_iff.mp hA
  refine ⟨⟨N,hN,_,_,hport,hs B hoB hxy,w,hw,?_⟩⟩
  have hev := tubeAt (isCompact_closedBall (0:ℂ) N) ho (g := aff) (by unfold aff; fun_prop) hsub
  filter_upwards [hW,hev] with u hw' hsub' C D hc hv hk hbd
  obtain ⟨a,ha,b,hb,hab⟩ := hv
  have he' : (aff u a,aff u b) ∈ ball p r ×ˢ ball q r := @hg' (u,(a,b)) ⟨hw',hB' hab⟩
  refine ports_meet hr hc (hk.2.image _ (by unfold aff; fun_prop)) ?_
    ⟨_,mem_image_of_mem _ ha,he'.1⟩ ⟨_,mem_image_of_mem _ hb,he'.2⟩
  rintro _ ⟨z,hz,rfl⟩
  exact hsub' z (hbd hz)

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
