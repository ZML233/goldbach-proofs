import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Origin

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

variable {μ : Measure Ω} {K U V : Set ℂ}

lemma present_change {Q R : Set ℂ → Prop} (hp : Plan μ (present Q))
    (h : ∀ C, Q C → R C) : Plan μ (present R) := by
  refine .combine hp hp ?_
  intro S hs _ D
  obtain ⟨C,hc,hq⟩ := hs D
  exact ⟨C,hc,h C hq⟩

lemma both_plan {Q R : Set ℂ → Prop} (hp : Plan μ Q) (hp' : Plan μ R) :
    Plan μ (fun S => Q S ∧ R S) :=
  .combine hp hp' fun _ h h' => ⟨h,h'⟩

def spot (N : ℝ) (Q : Set ℂ → Prop) (x b : ℂ) (V : Set ℂ) (C : Set ℂ) :=
  ∃ w ∈ V, ∃ D : Set ℂ, (Q D ∧ IsCompact D) ∧ IsConnected D ∧ D ⊆ closedBall 0 N ∧
    C = (fun z => x + w + b*z) '' D

lemma spot_plan {N : ℝ} (hN : 0 < N) {Q : Set ℂ → Prop} (hp : 0 < μ (runs N Q))
    (x : ℂ) {v b : ℂ} (hb : b ≠ 0) (hv : V ∈ 𝓝 v)
    (hs : ∀ w ∈ V, ∀ z ∈ closedBall (0:ℂ) N, x + w + b*z ∈ belt) :
    Plan μ (present (spot N Q x b V)) := by
  have hp' : 0 < μ (runs N (fun D => Q D ∧ IsCompact D)) :=
    hp.trans_le (measure_mono fun _ h => ⟨h.1,h.2.mono fun _ _ hc _ hq => ⟨hq,hc⟩⟩)
  have hW : {y : ℂ | y-x ∈ V} ∈ 𝓝 (x+v) := by
    have ht : Tendsto (fun y => y-x) (𝓝 (x+v)) (𝓝 v) := by
      simpa [Pi.sub_def] using (continuous_id.sub continuous_const : Continuous (fun y : ℂ => y-x)).tendsto (x+v)
    exact ht hv
  let A : Tile μ := ⟨N,hN,_,hp',x+v,b,hb,_,hW,by
    intro y hy z hz
    simpa using hs (y-x) hy z hz⟩
  refine present_change (Plan.one A 1 (by simp)) ?_
  rintro C ⟨y,hy,D,hD,hc,hd,rfl⟩
  exact ⟨y-x,hy,D,hD,hc,hd,by simp [A]⟩

lemma spot_info {N : ℝ} {Q : Set ℂ → Prop} {x b : ℂ} {C : Set ℂ}
    (h : spot N Q x b V C) {r : ℝ}
    (hv : ∀ w ∈ V, ∀ z ∈ closedBall (0:ℂ) N, w+b*z ∈ ball 0 r) :
    IsCompact C ∧ IsConnected C ∧ C ⊆ ball x r := by
  obtain ⟨w,hw,D,hd,hc,hm,rfl⟩ := h
  refine ⟨hd.2.image (by fun_prop),hc.image _ (by fun_prop),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  simpa only [mem_ball,add_assoc,dist_self_add_left,dist_self_add_right,dist_zero_right] using
    hv w hw z (hm hz)

structure Chain (μ : Measure Ω) (K : Set ℂ) (r : ℝ) where
  A : ℂ → Set ℂ → Prop
  B : ℂ → Set ℂ → Prop
  makeA : ∀ x ∈ K, Plan μ (present (A x))
  makeB : ∀ x ∈ K, Plan μ (present (B x))
  left : ∀ x C, A x C → IsCompact C ∧ IsConnected C ∧ C ⊆ ball x r
  right : ∀ x C, B x C → IsCompact C ∧ IsConnected C ∧ C ⊆ ball x r
  meet : ∀ᶠ u in 𝓝 (0:ℂ), ∀ x y : ℂ, y-x = u →
    ∀ C D, A x C → B y D → (C ∩ D).Nonempty

set_option maxHeartbeats 900000 in
lemma make_chain (L : Lock μ) {r : ℝ} (hr : 0 < r)
    (hs : ∀ x ∈ K, ball x r ⊆ belt) : Nonempty (Chain μ K r) := by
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
  · intro x hx
    refine spot_plan L.hN L.hH x hb (inter_mem hV hA) ?_
    intro w hw z hz
    apply hs x hx
    simpa [add_assoc,mem_ball,dist_eq_norm] using hw.2 z hz
  · intro x hx
    refine spot_plan L.hN L.hV x (mul_ne_zero hb L.live) (inter_mem hY hB) ?_
    intro w hw z hz
    apply hs x hx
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
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
