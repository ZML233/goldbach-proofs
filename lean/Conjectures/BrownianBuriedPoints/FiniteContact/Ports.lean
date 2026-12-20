import Conjectures.BrownianBuriedPoints.FiniteContact.Local

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community FrozenTargets, Excursions and Intersection modules.
Strip construction adapted from Intersection.Tests.exists_test.
-/
open Set Topology TopologicalSpace Filter MeasureTheory ProbabilityTheory
open Metric hiding mem_nhds_iff
namespace Conjectures.BrownianBuriedPoints.FiniteContactAux
open ExcursionsBrownianBase FrozenTargets IntersectionAux
noncomputable section

def aff (w : ℂ × ℂ) (z : ℂ) := w.1 + w.2 * z

lemma oriented {μ : Measure Ω} (h : 0 < μ {f | ¬BoundedOrder (T f 1)}) :
    ∃ (N : ℝ) (x y : ℂ) (d : Bool), 0 < N ∧ (axis d x).re < (axis d y).re ∧
      ∀ U : Set (ℂ × ℂ), IsOpen U → (x,y) ∈ U → 0 < μ (runs N (PairIn U)) := by
  obtain ⟨N,x,y,hN,hne,hxy⟩ := support_pair h
  have he : ∃ d : Bool, (axis d x).re ≠ (axis d y).re := by
    by_contra! hc
    exact hne (Complex.ext (hc false) (by simpa [axis] using hc true))
  obtain ⟨d,hd⟩ := he
  rcases lt_or_gt_of_ne hd with hlt|hlt
  · exact ⟨N,x,y,d,hN,hlt,hxy⟩
  refine ⟨N,y,x,d,hN,hlt,fun U hu hyx => ?_⟩
  apply lt_of_lt_of_le (hxy _ (hu.preimage continuous_swap) hyx)
  exact measure_mono fun _ hf => ⟨hf.1,hf.2.mono fun _ _ _ _ ⟨a,ha,b,hb,hab⟩ =>
    ⟨b,hb,a,ha,hab⟩⟩

lemma far_block {μ : Measure Ω} (hd : Dense (avoids μ))
    {N : ℝ} {x y : ℂ} {d : Bool} (hlt : (axis d x).re < (axis d y).re)
    (hs : ∀ U : Set (ℂ × ℂ), IsOpen U → (x,y) ∈ U → 0 < μ (runs N (PairIn U))) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧
      ∃ p ∈ U ∩ avoids μ, ∃ q ∈ U ∩ avoids μ, ¬clear μ N U p q := by
  obtain ⟨a,hxa,hay⟩ := exists_rat_btwn hlt
  obtain ⟨b,hab,hby⟩ := exists_rat_btwn hay
  obtain ⟨R,hR⟩ := (isCompact_closedBall (0 : ℂ) N).bddAbove_image
    (continuous_abs.comp (Complex.continuous_im.comp (axis_continuous d))).continuousOn
  have hct := Complex.continuous_im.comp (axis_continuous d)
  let U := strip d a b
  have ho := strip_open d a b
  obtain ⟨p,⟨hp,hp'⟩,hpg⟩ := hd.inter_open_nonempty _
    (ho.inter (isOpen_lt hct (continuous_const (y := -R))))
    ⟨point d a b (-R-1),point_mem _ hab _,by
      change (axis d (point d a b _)).im < -R
      rw [point_im]; linarith⟩
  obtain ⟨q,⟨hq,hq'⟩,hqg⟩ := hd.inter_open_nonempty _
    (ho.inter (isOpen_lt (continuous_const (y := R)) hct))
    ⟨point d a b (R+1),point_mem _ hab _,by
      change R < (axis d (point d a b _)).im
      rw [point_im]; linarith⟩
  refine ⟨U,ho,(strip_convex _ _ _).isPreconnected,p,⟨hp,hpg⟩,q,⟨hq,hqg⟩,?_⟩
  intro hc
  have hct' := Complex.continuous_re.comp (axis_continuous d)
  obtain ⟨f,⟨hf,hrob⟩,hno⟩ := sample_pos (hs _
    ((isOpen_lt hct' (continuous_const (y := (a:ℝ)))).prod
      (isOpen_lt (continuous_const (y := (b:ℝ))) hct')) ⟨hxa,hby⟩) hc
  apply hno
  refine ⟨hf,hrob.mono ?_⟩
  rintro C hC hkc hk ⟨u,hu,v,hv,hu',hv'⟩
  apply strip_blocks hkc hk.2 hu hv hu' hv'
  · intro z hz
    exact lt_of_lt_of_le hp' (neg_le.mp ((neg_le_abs _).trans (hR (mem_image_of_mem _ (hf (hC hz))))))
  · intro z hz
    exact lt_of_le_of_lt ((le_abs_self _).trans (hR (mem_image_of_mem _ (hf (hC hz))))) hq'

def align (x y p q : ℂ) : ℂ × ℂ := (p - (q-p)/(y-x)*x, (q-p)/(y-x))

lemma near_block {μ : Measure Ω} (hd : Dense (avoids μ))
    {N : ℝ} {x y : ℂ} (hne : x ≠ y) {U : Set ℂ} (ho : IsOpen U)
    (hu : IsPreconnected U)
    (hf : ∃ p ∈ U ∩ avoids μ, ∃ q ∈ U ∩ avoids μ, ¬clear μ N U p q) :
    ∃ p ∈ U ∩ avoids μ, ∃ q ∈ U ∩ avoids μ, ¬clear μ N U p q ∧
      (align x y p q).2 ≠ 0 ∧ ∀ z ∈ closedBall (0:ℂ) N, aff (align x y p q) z ∈ U := by
  classical
  obtain ⟨a,ha,b,hb,hn⟩ := hf
  by_contra h
  apply hn
  refine preconnected_local hu hd (clear_trans (μ := μ) (N := N) (U := U)) ?_ ha hb
  intro z hz
  have hev := tubeAt (isCompact_closedBall (0:ℂ) N) ho
    (g := fun w : ℂ × ℂ => aff (align x y w.1 w.2))
    (by unfold aff align; dsimp; fun_prop (disch := exact sub_ne_zero.mpr hne.symm))
    (a := (z,z)) (fun t _ => by simpa [aff,align] using hz)
  obtain ⟨s,hs,t,ht,hst⟩ := mem_nhds_prod_iff.mp hev
  obtain ⟨V,hV,hv,hz'⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds hz) (inter_mem hs ht))
  refine ⟨V,hv,hz',?_⟩
  rintro p ⟨hp,hpg⟩ q ⟨hq,hqg⟩
  by_cases he : p = q
  · subst q
    filter_upwards [show ∀ᵐ f ∂μ, p ∉ T f 1 from hpg] with f hf
    rintro ⟨_,hr⟩
    obtain ⟨C,hc,_,_,hb'⟩ := hr ∅
    exact hb' (mem_connectedComponentIn ⟨(hV hp).1,fun h' => hf (hc h').1⟩)
  by_contra hn'
  exact h ⟨p,⟨(hV hp).1,hpg⟩,q,⟨(hV hq).1,hqg⟩,hn',
    div_ne_zero (sub_ne_zero.mpr (Ne.symm he)) (sub_ne_zero.mpr hne.symm),
    @hst (p,q) ⟨(hV hp).2.1,(hV hq).2.2⟩⟩

end
end Conjectures.BrownianBuriedPoints.FiniteContactAux
