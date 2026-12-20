import Conjectures.BrownianBuriedPoints.ContinuousFront.Foundation.Transfer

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

variable {P : Measure F} [IsProbabilityMeasure P] {a b t : ℝ} {f : Ω} {q : ℚ}
    {A B U V : Set ℂ} {D : Finset ℂ}

lemma trace_nontrivial (hm : moving f) (ht : 0 < t) : (T f t).Nontrivial := by
  obtain ⟨v,hv,hv',hne⟩ := hm.next (X f 0) le_rfl ht
  exact ⟨_,⟨v,⟨hv.le,hv'.le⟩,rfl⟩,_,⟨0,⟨le_rfl,ht.le⟩,rfl⟩,hne⟩

lemma no_last_side (hm : moving f) (htr : traceHits f)
    (ha : IsClosed A) (hna : A.Nonempty) (hs : skips A f) (hh : bankHits A f)
    (hb : IsClosed B) (hnb : B.Nonempty) (hs' : skips B f) (hd : Disjoint A B)
    (h : Color (T f t) A U V D) (h' : Color (T f t) B V U D)
    (hr : X f t ∈ reach (T f t) A) (hr' : X f t ∈ reach (T f t) B)
    (hx : X f t ∈ D) (hq : 0 < (q:ℝ)) (ht : (q:ℝ) < t)
    (hend : MapsTo (X f) (Ico (q:ℝ) t) V) : False := by
  have hqsub : T f q ⊆ T f t := image_mono (Icc_subset_Icc_right ht.le)
  have hu : X f t ∉ U := fun hxu => disjoint_left.mp h'.clear hxu hx
  have ho := old_reach ha h hr hq.le hend hu
  have hnb' : X f t ∉ B := by
    intro hxb
    exact hs'.no_other hb hnb hq.le ht (h'.restrict hqsub) (.inl hxb)
      ((h.restrict hqsub).approach ho (fun hxa => disjoint_left.mp hd hxa hxb))
  have hv := hs.no_other ha hna hq.le ht (h.restrict hqsub) ho
  by_cases hxa : X f t ∈ A
  · obtain ⟨r,hr₀,hw⟩ := new_reach hb h' hr' hnb' hq.le ht hv
    refine hh q hq.le t ht hxa ?_ r hr₀ hw
    intro s hs₀ hmem
    exact h.excludes ⟨⟨s,⟨hq.le.trans hs₀.1,hs₀.2.le⟩,rfl⟩,hend hs₀⟩ (.inl hmem)
  have hxt := in_trace (compact_trace f q).isClosed ho hxa
  obtain ⟨c,hc,hct,hinc⟩ := rational_tail (hq.trans ht)
    (isClosed_closure.isOpen_compl.preimage (continuous_X f)) hv
  obtain ⟨p,hp,hpt⟩ := exists_rat_btwn (max_lt ht hct)
  obtain ⟨hqp,hcp⟩ := max_lt_iff.mp hp
  have hp₀ := hq.trans hqp
  have hsuf : ∀ s ∈ Ico (p:ℝ) t, X f s ∉ T f q := by
    intro s hsi hmem
    exact hinc ⟨hcp.le.trans hsi.1,hsi.2.le⟩
      (subset_closure ⟨hmem,hend ⟨hqp.le.trans hsi.1,hsi.2⟩⟩)
  have hv' := hs.no_other ha hna hp₀.le hpt
    (h.restrict (image_mono (Icc_subset_Icc_right hpt.le)))
    (increasing (image_mono (Icc_subset_Icc_right hqp.le)) ho)
  obtain ⟨r,hr₀,hw⟩ := new_reach hb h' hr' hnb' hp₀.le hpt hv'
  exact htr q p hq.le hqp.le (trace_nontrivial hm hq) t hpt hxt hsuf r hr₀ hw

lemma reach_zero (hr : X f 0 ∈ reach (T f 0) A) : X f 0 ∈ A := by
  rcases hr with h|h
  · exact h
  obtain ⟨g,hg,_⟩ := h 1 zero_lt_one 1
  have h₀ := (hg 0).2.2.1 zero_mem_I_unit
  rw [T,Icc_self,image_singleton,mem_singleton_iff] at h₀
  exact h₀ ▸ (hg 0).2.2.2.1

theorem contact (hm : moving f) (hf : finiteBoundary f) (htr : traceHits f)
    (ha : IsClosed A) (hna : A.Nonempty) (hs : skips A f) (hh : bankHits A f)
    (hb : IsClosed B) (hnb : B.Nonempty) (hs' : skips B f) (hh' : bankHits B f)
    (hd : Disjoint A B) (ht : 0 ≤ t) (hr : X f t ∈ reach (T f t) A)
    (hr' : X f t ∈ reach (T f t) B) : connectedAll (T f t) A B := by
  rcases ht.eq_or_lt with rfl|ht'
  · exact False.elim (disjoint_left.mp hd (reach_zero hr) (reach_zero hr'))
  by_contra hn
  obtain ⟨D,hD⟩ := sep_of_fail ht ha hb hd hn
  obtain ⟨E,hx,U,V,h,h'⟩ := split_colors hD (X f t)
  have hb' := visits_finite hm hf ha hna hs hb hnb hs' ht h h' hr hr'
  obtain ⟨q,hq,hqt,hq'⟩ := last_side ht' h hb'
  rcases hq' with hu|hv
  · exact no_last_side hm htr hb hnb hs' hh' ha hna hs hd.symm h' h hr' hr hx hq hqt hu
  exact no_last_side hm htr ha hna hs hh hb hnb hs' hd h h' hr hr' hx hq hqt hv

lemma west_nt (a : ℝ) : (west a).Nontrivial :=
  ⟨(a:ℂ),by simp [west],((a-1:ℝ):ℂ),by simp [west],by rw [Ne,Complex.ofReal_inj]; linarith⟩

lemma bank_nt (b : ℝ) : (bank b).Nontrivial :=
  ⟨(b:ℂ),by simp [bank],((b+1:ℝ):ℂ),by simp [bank],by simp⟩

theorem ae_contact (hB : IsBrownianReal (fun t (x : F) => x t) P) (hab : a < b) :
    ∀ᵐ f ∂P.prod P, timesZ a b f ⊆ timesR a b f := by
  have ha : IsPreconnected (west a) := (convex_halfSpace_le (𝕜 := ℝ) (f := Complex.re) (.mk Complex.add_re Complex.smul_re) a).isPreconnected
  have hb : IsPreconnected (bank b) := (convex_halfSpace_ge (𝕜 := ℝ) (f := Complex.re) (.mk Complex.add_re Complex.smul_re) b).isPreconnected
  filter_upwards [ae_moving hB,ae_finiteBoundary hB,ae_traceHits hB,
    ae_skips hB (closed_west a) (west_ne a),ae_skips hB (closed_bank b) (bank_ne b),
    ae_bankHits hB (closed_west a) (west_ne a) ha (west_nt a),
    ae_bankHits hB (closed_bank b) (bank_ne b) hb (bank_nt b)] with f hm hf htr hs hs' hh hh' t ht
  exact ⟨ht.1,contact hm hf htr (closed_west a) (west_ne a) hs hh
    (closed_bank b) (bank_ne b) hs' hh' (shores hab) ht.1 ht.2.1 ht.2.2⟩

end
end Conjectures.BrownianBuriedPoints.ContinuousFrontFoundation
