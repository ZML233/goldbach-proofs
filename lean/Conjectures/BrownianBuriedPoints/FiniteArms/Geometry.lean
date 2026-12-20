import Conjectures.BrownianBuriedPoints.FiniteArms.Rectangles

/-
SPDX-License-Identifier: Apache-2.0
Uses the Goldbach community BrownianBuriedPoints modules FiniteContact,
InfiniteArms, Intersection, FrozenTargets, Excursions, Splice and Avoidance.
-/
open Set Topology Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Conjectures.BrownianBuriedPoints.FiniteArmsAux
open ExcursionsBrownianBase FrozenTargets FiniteContactAux
open AvoidanceAnnulusExit AvoidanceRotationalTube
noncomputable section

open IntersectionAux
variable {H V : Set ℂ}

lemma meet_strip (h : horiz H) (a b : ℚ) (ha : 7/10 ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 16/10)
    (hv : IsPreconnected V) (hs : ∀ z ∈ V, (a:ℝ) < z.re ∧ z.re < (b:ℝ))
    (hp : ∃ p ∈ V, p.im < 0) (hq : ∃ q ∈ V, 1/10 < q.im) : (H ∩ V).Nonempty := by
  obtain ⟨hc,hk,hi,⟨x,hx,hx',_⟩,y,hy,hy'⟩ := h
  obtain ⟨p,hp,hp'⟩ := hp
  obtain ⟨q,hq,hq'⟩ := hq
  have hblock : Blocks (strip false a b) p q H :=
    strip_blocks hc hk hx hy (d := false) (a := a) (b := b)
      (hx'.trans_le ha) (hb.trans_lt hy') (fun z hz => hp'.trans (hi z hz).1)
      (fun z hz => (hi z hz).2.trans ((by norm_num : (1:ℝ)/20 < 1/10).trans hq'))
  by_contra hn
  exact hblock (hv.subset_connectedComponentIn (F := strip false a b \ H) hp (fun z hz =>
    ⟨hs z hz,fun hz' => hn ⟨z,hz',hz⟩⟩) hq)

lemma meet_now (h : horiz H) (v : vert V) : (H ∩ V).Nonempty :=
  meet_strip h (7/10) (8/10) (by norm_num) (by norm_num) v.1
    (by intro z hz; have hh := v.2.1 z hz; norm_num at hh ⊢; exact hh) v.2.2.1 v.2.2.2

lemma meet_next (h : horiz H) (v : vert V) : (H ∩ ((fun z => 2*z) '' V)).Nonempty := by
  obtain ⟨hc,hs,⟨p,hp,hp'⟩,q,hq,hq'⟩ := v
  refine meet_strip h (14/10) (16/10) (by norm_num) (by norm_num)
    (hc.image _ (by fun_prop)) ?_ ⟨2*p,mem_image_of_mem _ hp,?_⟩ ⟨2*q,mem_image_of_mem _ hq,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨h₁,h₂⟩ := hs z hz
    norm_num
    constructor <;> linarith
  · norm_num; linarith
  · norm_num; linarith

def shape (C : Set ℂ) := ∃ H V : Set ℂ, horiz H ∧ vert V ∧ C = H ∪ V

def meshLinks : Links where
  witness r C := 0 < r ∧ ∃ D, shape D ∧ C = (fun z => (r:ℂ)*z) '' D
  connected := by
    rintro r _ ⟨_,D,⟨H,V,h,v,rfl⟩,rfl⟩
    exact (h.2.1.union' (meet_now h v) v.1).image _ (by fun_prop)
  inner := by
    rintro r _ ⟨hr,D,⟨H,V,h,_,rfl⟩,rfl⟩
    obtain ⟨x,hx,hx',hx''⟩ := h.2.2.2.1
    refine ⟨_,mem_image_of_mem _ (show x ∈ H ∪ V from .inl hx),?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    apply mul_le_of_le_one_right hr.le
    have hn := complex_norm_le_abs_re_add_abs_im x
    rw [abs_of_pos hx'',abs_of_pos (h.2.2.1 x hx).1] at hn
    linarith [(h.2.2.1 x hx).2]
  outer := by
    rintro r _ ⟨hr,D,⟨H,V,h,_,rfl⟩,rfl⟩
    obtain ⟨x,hx,hx'⟩ := h.2.2.2.2
    refine ⟨_,mem_image_of_mem _ (show x ∈ H ∪ V from .inl hx),?_⟩
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
    exact le_mul_of_one_le_right hr.le ((show 1 ≤ x.re by linarith).trans
      ((le_abs_self _).trans (Complex.abs_re_le_norm _)))
  meet := by
    rintro r _ _ ⟨_,D,⟨H,V,h,_,rfl⟩,rfl⟩ ⟨_,E,⟨A,B,_,v,rfl⟩,rfl⟩
    obtain ⟨_,hz,z,hz',rfl⟩ := meet_next h v
    refine ⟨_,mem_image_of_mem _ (show 2*z ∈ H ∪ V from .inl hz),z,.inr hz',?_⟩
    push_cast
    ring

lemma many_shapes {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (m : ℕ) :
    Feasible (P.prod P) (survives m shape) := by
  have h : Can (P.prod P) (survives m shape) := by
    refine (many_horiz hB.toIsPreBrownianReal m).combine
      (many_vert hB.toIsPreBrownianReal m) (survives_mono _ _) ?_
    intro S hh hv F hf
    obtain ⟨H,hH,h⟩ := hh F hf
    obtain ⟨V,hV,v⟩ := hv F hf
    exact ⟨H ∪ V,union_subset hH hV,H,V,h,v,rfl⟩
  exact (h _ (fun _ _ _ _ => trivial) (feasible_empty hB)).mono fun _ hs => hs.1

end
end Conjectures.BrownianBuriedPoints.FiniteArmsAux
