import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Basic

/-
SPDX-License-Identifier: Apache-2.0
Uses Goldbach community FrozenTargets.PeanoMenger (Apache-2.0).
The joint continuity proof follows FrozenTargets.BorelMeas.
-/

open Set Topology Filter MeasureTheory Metric
namespace Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
open ExcursionsBrownianBase FrozenTargets
noncomputable section

lemma path_joint : Continuous (fun p : Ω × ℝ => X p.1 p.2) := by
  unfold X
  fun_prop

lemma open_trace {O : Set ℂ} (ho : IsOpen O) (t : ℝ) :
    IsOpen {f : Ω | T f t ⊆ O} := by
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  have h : ({f} : Set Ω) ×ˢ Icc 0 t ⊆ (fun p : Ω × ℝ => X p.1 p.2) ⁻¹' O := by
    rintro ⟨g,u⟩ ⟨h',hu⟩
    have : g = f := h'
    subst g
    exact hf ⟨u,hu,rfl⟩
  obtain ⟨U,V,hU,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc
    (ho.preimage path_joint) h
  refine ⟨U,?_,hU,hu rfl⟩
  rintro g hg _ ⟨u,hu',rfl⟩
  exact hs (show (g,u) ∈ U ×ˢ V from ⟨hg,hv hu'⟩)

def tubes (S A B : Set ℂ) (n : ℕ) (r : ℝ) :=
  ∃ C : Fin n → Set ℂ, (∀ i, IsPreconnected (C i) ∧ C i ⊆ S ∧
    (C i ∩ A).Nonempty ∧ (C i ∩ B).Nonempty) ∧
    ∀ i j, i ≠ j → Disjoint (thickening r (C i)) (thickening r (C j))

variable {A B S : Set ℂ} {n : ℕ} {r t : ℝ}

lemma exists_tubes (ha : arc S A B n) : ∃ k : ℕ, tubes S A B n (1 / (k+1 : ℝ)) := by
  obtain ⟨g,hg,hd⟩ := ha
  let C (i : Fin n) := g i '' I_unit
  have hc (i : Fin n) : IsCompact (C i) := isCompact_Icc.image_of_continuousOn (hg i).1
  have he : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (thickening s (C i)) (thickening s (C j)) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ hne => (hne h).elim
    obtain ⟨U,V,hu,hv,hs,ht,hdis⟩ := normal_separation (hc i).isClosed (hc j).isClosed (hd i j h)
    obtain ⟨u,hu',hus⟩ := (hc i).exists_thickening_subset_open hu hs
    obtain ⟨v,hv',hvs⟩ := (hc j).exists_thickening_subset_open hv ht
    filter_upwards [(eventually_lt_nhds hu').filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hv').filter_mono nhdsWithin_le_nhds] with s su sv
    exact fun _ => hdis.mono ((thickening_mono su.le _).trans hus) ((thickening_mono sv.le _).trans hvs)
  obtain ⟨s,hs,he'⟩ := (eventually_mem_nhdsWithin.and he).exists
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (mem_Ioi.mp hs)
  refine ⟨k,C,fun i => ⟨isPreconnected_Icc.image _ (hg i).1,(hg i).2.2.1.image_subset,
    ⟨_,mem_image_of_mem _ zero_mem_I_unit,(hg i).2.2.2.1⟩,
    ⟨_,mem_image_of_mem _ one_mem_I_unit,(hg i).2.2.2.2⟩⟩,?_⟩
  exact fun i j h => (he' i j h).mono (thickening_mono hk.le _) (thickening_mono hk.le _)

lemma tubes_closure {f : Ω} (hr : 0 < r) (ht : 0 ≤ t) (ha : IsClosed A)
    (hb : IsClosed B) (hab : Disjoint A B)
    (h : f ∈ closure {g | tubes (T g t) A B n r}) : arc (T f t) A B n := by
  classical
  by_contra hn
  obtain ⟨D,hD,U,V,hu,hv,hd,hcov,h₁,h₂⟩ :=
    (peano_menger_closed (continuous_X f) ht ha hb hab n).mp hn
  let O := (U \ B) ∪ (V \ A) ∪ ⋃ d ∈ D, ball d r
  have ho : IsOpen O := ((hu.sdiff hb).union (hv.sdiff ha)).union
    (isOpen_biUnion fun _ _ => isOpen_ball)
  have hs : T f t ⊆ O := by
    intro z hz
    by_cases hmem : z ∈ D
    · exact .inr (mem_iUnion₂.mpr ⟨z,hmem,mem_ball_self hr⟩)
    have hz' : z ∈ T f t \ (D : Set ℂ) := ⟨hz,hmem⟩
    rcases hcov hz' with h' | h'
    · exact .inl (.inl ⟨h',fun h'' => disjoint_left.mp hd h' (h₂ ⟨h'',hz'⟩)⟩)
    exact .inl (.inr ⟨h',fun h'' => disjoint_left.mp hd (h₁ ⟨h'',hz'⟩) h'⟩)
  obtain ⟨g,hg,C,hc,hd'⟩ := mem_closure_iff.mp h _ (open_trace ho t) hs
  have hit (i : Fin n) : ∃ d : (D : Set ℂ), d.val ∈ thickening r (C i) := by
    by_contra! hn'
    have hsub : C i ⊆ (U \ B) ∪ (V \ A) := by
      intro z hz
      apply (hg ((hc i).2.1 hz)).resolve_right
      intro hz'
      obtain ⟨d,hd'',hzd⟩ := mem_iUnion₂.mp hz'
      exact hn' ⟨d,hd''⟩ (mem_thickening_iff.mpr ⟨z,hz,by rw [dist_comm]; exact hzd⟩)
    obtain ⟨x,hx,hxa⟩ := (hc i).2.2.1
    obtain ⟨y,hy,hyb⟩ := (hc i).2.2.2
    have hxy := (hc i).1.subset_left_of_subset_union (hu.sdiff hb) (hv.sdiff ha)
      (hd.mono sdiff_subset sdiff_subset) hsub
      ⟨x,hx,(hsub hx).resolve_right fun hv' => hv'.2 hxa⟩ hy
    exact hxy.2 hyb
  choose d hd₀ using hit
  have hinj : Function.Injective d := by
    intro i j hij
    by_contra hne
    exact disjoint_left.mp (hd' i j hne) (hd₀ i) (hij.symm ▸ hd₀ j)
  exact hD.not_ge (by simpa using Fintype.card_le_of_injective d hinj)

theorem measurable_arc (ht : 0 ≤ t) (ha : IsClosed A) (hb : IsClosed B)
    (hab : Disjoint A B) (n : ℕ) : MeasurableSet {f : Ω | arc (T f t) A B n} := by
  have he : {f : Ω | arc (T f t) A B n} =
      ⋃ k : ℕ, closure {f | tubes (T f t) A B n (1 / (k+1 : ℝ))} := by
    ext f
    constructor
    · intro h
      obtain ⟨k,hk⟩ := exists_tubes h
      exact mem_iUnion.mpr ⟨k,subset_closure hk⟩
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact tubes_closure (by positivity) ht ha hb hab hk
  rw [he]
  exact MeasurableSet.iUnion fun _ => isClosed_closure.measurableSet

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
