import Conjectures.BrownianBuriedPoints.ContinuousFront.PlaceTile

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, FrozenTargets, Excursions, Avoidance and Intersection (Apache-2.0).
-/
open Set Topology Filter MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux InfiniteArmsAux
open AvoidanceRotationalTube IntersectionAux
noncomputable section

open ContinuousFrontFoundation
variable {P : Measure F} [IsProbabilityMeasure P]
  {μ : Measure Ω} {K : Set ℂ} {r ρ ε : ℝ} {c x y : ℂ}

def mobile (μ : Measure Ω) (x : ℂ) (r : ℝ) (Q : Set ℂ → Prop) :=
  ∀ c : ℂ, ∀ ρ ε : ℝ, ρ ≤ 1 → 0 < ε → ball x r ⊆ closedBall c ρ →
    canDo μ (closedBall c (ρ+ε)) (closedBall c ρ) (present Q)

/-- Two kinds of small connected pieces, with placement independent of the
disk in which they are used. The uniform overlap lets two disks share a link. -/
structure Links (μ : Measure Ω) (r : ℝ) where
  A : ℂ → Set ℂ → Prop
  B : ℂ → Set ℂ → Prop
  makeA : ∀ x, mobile μ x r (A x)
  makeB : ∀ x, mobile μ x r (B x)
  left : ∀ x C, A x C → IsCompact C ∧ IsConnected C ∧ C ⊆ ball x r
  right : ∀ x C, B x C → IsCompact C ∧ IsConnected C ∧ C ⊆ ball x r
  meet : ∀ᶠ u in 𝓝 (0:ℂ), ∀ x y : ℂ, y-x = u →
    ∀ C D, A x C → B y D → (C ∩ D).Nonempty

set_option maxHeartbeats 900000 in
lemma links_exist (hBrown : IsBrownianReal (fun t (x : F) => x t) P)
    (L : Lock (P.prod P)) {r : ℝ} (hr : 0 < r) :
    Nonempty (Links (P.prod P) r) := by
  let Z := closedBall (0:ℂ) L.N
  have hk : IsCompact Z := isCompact_closedBall _ _
  have h1 := tubeAt hk (isOpen_ball (x := (0:ℂ)) (ε := r))
    (g := fun c : ℝ => fun z => (c:ℂ)*z)
    (by fun_prop) (a := 0) (fun _ _ => by simpa using hr)
  have h2 := tubeAt hk (isOpen_ball (x := (0:ℂ)) (ε := r))
    (g := fun c : ℝ => fun z => (c:ℂ)*L.w.1 + ((c:ℂ)*L.w.2)*z)
    (by fun_prop) (a := 0) (fun _ _ => by simpa using hr)
  obtain ⟨c,hc,hc1,hc2⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c from self_mem_nhdsWithin).and
    ((h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  let b : ℂ := c
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
  let d := b*L.w.1
  let e := b*L.w.2
  have hA : ∀ᶠ w in 𝓝 (0:ℂ), ∀ z ∈ Z, w+b*z ∈ ball 0 r :=
    tubeAt hk isOpen_ball (g := fun w z => w+b*z) (by fun_prop) (by simpa only [zero_add] using hc1)
  have hB : ∀ᶠ w in 𝓝 d, ∀ z ∈ Z, w+e*z ∈ ball 0 r :=
    tubeAt hk isOpen_ball (g := fun w z => w+e*z) (by fun_prop) hc2
  let g (p : ℂ × ℂ × ℂ) := ((p.1+p.2.2-p.2.1)/b,L.w.2)
  have hg : Continuous g := by unfold g; fun_prop
  have he : g (0,0,d) = L.w := by simp [g,d,mul_div_cancel_left₀ _ hb]
  have hh := hg.continuousAt (x := (0,0,d))
  rw [ContinuousAt,he] at hh
  obtain ⟨J,hJ,W,hW,hcross⟩ := mem_nhds_prod_iff.mp (hh.eventually L.cross)
  obtain ⟨V,hV,Y,hY,hW'⟩ := mem_nhds_prod_iff.mp hW
  let VA := V ∩ {w | ∀ z ∈ Z, w+b*z ∈ ball 0 r}
  let VB := Y ∩ {w | ∀ z ∈ Z, w+e*z ∈ ball 0 r}
  refine ⟨⟨fun x => spot L.N L.H x b VA,fun x => spot L.N L.V x e VB,?_,?_,
    fun _ _ h => spot_info h (fun _ hw => hw.2),
    fun _ _ h => spot_info h (fun _ hw => hw.2),?_⟩⟩
  · intro x c₀ r₀ ε hr₀ he hs
    refine spot_do hBrown L.hN L.hH x hb (inter_mem hV hA) hr₀ he ?_
    intro w hw z hz
    apply hs
    simpa [add_assoc,mem_ball,dist_eq_norm] using hw.2 z hz
  · intro x c₀ r₀ ε hr₀ he hs
    refine spot_do hBrown L.hN L.hV x (mul_ne_zero hb L.live) (inter_mem hY hB) hr₀ he ?_
    intro w hw z hz
    apply hs
    simpa [add_assoc,mem_ball,dist_eq_norm] using hw.2 z hz
  filter_upwards [hJ] with u hu x y heq C D hC hD
  obtain ⟨w,hw,E,ha,_,_,rfl⟩ := hC
  obtain ⟨v,hv,F,hv',hk',ht,rfl⟩ := hD
  have hm := @hcross (u,w,v) ⟨hu,@hW' (w,v) ⟨hw.1,hv.1⟩⟩
  obtain ⟨_,hz,z,hz',rfl⟩ := hm E F ha.1 hv'.1 hk' ht
  refine ⟨_,mem_image_of_mem _ hz,z,hz',?_⟩
  change y + v + e*z = x + w + b * aff (g (u,w,v)) z
  simp only [aff,g,e,← heq]
  field_simp
  ring


end
end Conjectures.BrownianBuriedPoints.ContinuousFrontAux
