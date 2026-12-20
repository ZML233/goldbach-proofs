import Conjectures.BrownianBuriedPoints.DoublePoints.Common

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

open IntersectionAux ClockFoundation

private lemma walls_cross {A B : Set ℂ} {a b : ℝ}
    (ha : |a| = 3/5) (hb : |b| = 3/5)
    (h : wall false a (closure A)) (k : wall true b (closure B))
    (hc : IsPreconnected B) : (closure A ∩ B).Nonempty := by
  obtain ⟨x, hx, hxl⟩ := k.2.2.2.1
  obtain ⟨y, hy, hyh⟩ := k.2.2.2.2
  have hl : x.im < -(64/100) := by simpa [axis] using hxl
  have hr : 64/100 < y.im := by simpa [axis] using hyh
  obtain ⟨u, hu, huB⟩ := mem_closure_iff_nhds.mp hx _
    (Complex.continuous_im.continuousAt.preimage_mem_nhds (gt_mem_nhds hl))
  obtain ⟨v, hv, hvB⟩ := mem_closure_iff_nhds.mp hy _
    (Complex.continuous_im.continuousAt.preimage_mem_nhds (lt_mem_nhds hr))
  change u.im < -(64/100) at hu
  change 64/100 < v.im at hv
  apply h.hit hc _ huB hvB
  · change u.im < a - 1/100
    linarith only [hu, ha, neg_le_abs a]
  · change a + 1/100 < v.im
    linarith only [hv, ha, le_abs_self a]
  · intro z hz
    have hz' : |z.re - b| < 1/100 := by
      simpa [axis] using k.2.2.1 z (subset_closure hz)
    change |z.re| ≤ 63/100
    rw [abs_le]
    constructor
    · linarith only [hb, neg_le_abs b, (abs_lt.mp hz').1]
    · linarith only [hb, le_abs_self b, (abs_lt.mp hz').2]

private lemma walls_combine {f : Ω} {t : ℝ} {A B C D : Set ℂ}
    (hA : SupportAux.rich f t A) (hB : SupportAux.rich f t B)
    (hC : SupportAux.rich f t C) (hD : SupportAux.rich f t D)
    (wA : wall false (3/5) (closure A)) (wB : wall false (-(3/5)) (closure B))
    (wC : wall true (3/5) (closure C)) (wD : wall true (-(3/5)) (closure D)) :
    ∃ J, SupportAux.rich f t J ∧ InfiniteArmsAux.barrier (1/2) 2 (closure J) := by
  have hpos : |(3/5 : ℝ)| = 3/5 := by norm_num
  have hneg : |(-(3/5) : ℝ)| = 3/5 := by norm_num
  have hac := walls_cross hpos hpos wA wC hC.2.1.2
  have hbc := walls_cross hneg hpos wB wC hC.2.1.2
  have had := walls_cross hpos hneg wA wD hD.2.1.2
  have h₁ := RootAux.join_contact hA.2.1.2 hac hC.2.1.2
  have h₂ : IsPreconnected (B ∪ (A ∪ C)) :=
    RootAux.join_contact hB.2.1.2 (hbc.mono (inter_subset_inter_right _ subset_union_right)) h₁
  let J := (B ∪ (A ∪ C)) ∪ D
  have h₃ : IsPreconnected J := RootAux.join_contact h₂
    (had.mono (inter_subset_inter_left _ (closure_mono
      (show A ⊆ B ∪ (A ∪ C) from fun _ ha => Or.inr (Or.inl ha))))) hD.2.1.2
  have ha : A ⊆ J := fun _ hx => Or.inl (Or.inr (Or.inl hx))
  have hb : B ⊆ J := fun _ hx => Or.inl (Or.inl hx)
  have hc : C ⊆ J := fun _ hx => Or.inl (Or.inr (Or.inr hx))
  have hd : D ⊆ J := subset_union_right
  have hsub : J ⊆ KSet (T f t) :=
    union_subset (union_subset hB.1 (union_subset hA.1 hC.1)) hD.1
  have he : (closure A ∪ closure B) ∪ (closure C ∪ closure D) ⊆ closure J :=
    union_subset (union_subset (closure_mono ha) (closure_mono hb))
      (union_subset (closure_mono hc) (closure_mono hd))
  refine ⟨J, ⟨hsub, ⟨hA.2.1.1.mono ha, h₃⟩, ?_⟩, h₃.closure, ?_⟩
  · exact hA.2.2.trans_le (measure_mono fun _ hx => ⟨hx.1, ha hx.2⟩)
  · intro S hs x hx hx' y hy hy'
    exact ((four_sides wA wB wC wD).2 S hs x hx hx' y hy hy').mono
      (inter_subset_inter_right S he)

private lemma walls_build {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (he : (P.prod P) escapes = 1) :
    ∃ t : ℝ, 0 < t ∧ 0 < (P.prod P)
      {f | ∃ C, SupportAux.rich f t C ∧ InfiniteArmsAux.barrier (1/2) 2 (closure C)} := by
  have hpos : 0 < (P.prod P) {f | ∃ C, SupportAux.seeds f C} := by
    have hne : (P.prod P) RootAux.event ≠ 0 := he.symm ▸ one_ne_zero
    have hr := ((Conjectures.BrownianBuriedPoints.RootDichotomy P inferInstance hB).2.resolve_left
      hne).2.1
    have hs : ∀ᵐ f ∂P.prod P, ∃ C, SupportAux.seeds f C := by
      filter_upwards [hr (1/2) (by constructor <;> norm_num)] with f h
      exact ⟨DComp f 1 (X f (1/2)), connectedComponentIn_subset _ _,
        isConnected_connectedComponentIn_iff.mpr h.1, h.2.1, h.2.2⟩
    by_contra! h0
    obtain ⟨f, hf, hf'⟩ := (hs.and
      (measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp h0))).exists
    exact hf' hf
  obtain ⟨l⟩ := SupportAux.crossing_exists hB hpos
  obtain ⟨a, ha⟩ := SupportAux.build_wall l false (c := 3/5) (by norm_num)
  obtain ⟨b, hb⟩ := SupportAux.build_wall l false (c := -(3/5)) (by norm_num)
  obtain ⟨c, hc⟩ := SupportAux.build_wall l true (c := 3/5) (by norm_num)
  obtain ⟨d, hd⟩ := SupportAux.build_wall l true (c := -(3/5)) (by norm_num)
  obtain ⟨t, ht, h⟩ := SupportAux.install hB (a ++ b ++ c ++ d)
  refine ⟨t, ht, h.trans_le (measure_mono ?_)⟩
  intro f hf
  change SupportAux.complete _ f t at hf
  obtain ⟨A, hA, wA⟩ := ha f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨B, hB', wB⟩ := hb f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨C, hC, wC⟩ := hc f t ht (fun p hp => hf p (by simp [hp]))
  obtain ⟨D, hD, wD⟩ := hd f t ht (fun p hp => hf p (by simp [hp]))
  exact walls_combine hA hB' hC hD wA wB wC wD

private lemma walls_scale_barrier {k : ℝ} (hk : 0 < k) {C : Set ℂ}
    (h : InfiniteArmsAux.barrier (1/2) 2 (closure C)) :
    InfiniteArmsAux.barrier (k*(1/2)) (k*2) (closure ((fun z => (k:ℂ)*z) '' C)) := by
  have kn : (k:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  let g := fun z : ℂ => (k:ℂ)⁻¹*z
  let v := fun z : ℂ => (k:ℂ)*z
  have hv : Continuous v := by unfold v; fun_prop
  have he : v '' closure C = closure (v '' C) := by
    have hve : (Homeomorph.mulLeft₀ (k:ℂ) kn : ℂ → ℂ) = v := rfl
    rw [← hve, Homeomorph.image_closure]
  have hn (z : ℂ) : ‖g z‖ = ‖z‖ / k := by
    simp only [g, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hk, div_eq_inv_mul]
  refine ⟨?_, ?_⟩
  · rw [← he]
    exact h.1.image v hv.continuousOn
  · intro D hd x hx hl y hy hr
    have hl' : ‖g x‖ ≤ 1/2 := by rw [hn, div_le_iff₀ hk, mul_comm]; exact hl
    have hr' : 2 ≤ ‖g y‖ := by rw [hn, le_div_iff₀ hk, mul_comm]; exact hr
    obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ :=
      h.2 _ (hd.image g (by unfold g; fun_prop))
        _ (mem_image_of_mem _ hx) hl' _ (mem_image_of_mem _ hy) hr'
    refine ⟨z, hz, ?_⟩
    have hm := image_closure_subset_closure_image hv (mem_image_of_mem v hz')
    simpa only [v, g, mul_inv_cancel_left₀ kn] using hm

private lemma walls_scaled {f g : Ω} {t k : ℝ} (ht : 0 < t) (hk : 0 < k)
    (hx : ∀ s : ℝ, 0 ≤ s → X g s = (k:ℂ) * X f (t*s))
    {C : Set ℂ} (hc : SupportAux.rich f t C) :
    SupportAux.rich g 1 ((fun z => (k:ℂ)*z) '' C) := by
  have htime {u : ℝ} (hu : u ∈ Icc 0 t) : t⁻¹*u ∈ I_unit :=
    ⟨mul_nonneg (inv_nonneg.mpr ht.le) hu.1, by
      rw [inv_mul_le_iff₀ ht, mul_one]
      exact hu.2⟩
  have he {u : ℝ} (hu : u ∈ Icc 0 t) : X g (t⁻¹*u) = (k:ℂ) * X f u := by
    rw [hx _ (htime hu).1, mul_inv_cancel_left₀ ht.ne']
  have hm : MapsTo (fun z : ℂ => 0 + (k:ℂ)*z) (T f t) (T g 1) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨t⁻¹*u, htime hu, by simpa only [zero_add] using he hu⟩
  refine ⟨?_, hc.2.1.image _ (by fun_prop), ?_⟩
  · rintro _ ⟨x, hxC, rfl⟩
    simpa only [zero_add] using
      SupportAux.affine_buried (Complex.ofReal_ne_zero.mpr hk.ne') hm (hc.1 hxC)
  · let V := {s | s ∈ I_unit ∧ X g s ∈ (fun z => (k:ℂ)*z) '' C}
    have hs : {s | s ∈ Icc 0 t ∧ X f s ∈ C} ⊆ (t⁻¹ * ·) ⁻¹' V := by
      rintro u ⟨hu,hcu⟩
      exact ⟨htime hu, X f u, hcu, (he hu).symm⟩
    have hp : 0 < volume ((t⁻¹ * ·) ⁻¹' V) := hc.2.2.trans_le (measure_mono hs)
    rw [Real.volume_preimage_mul_left (inv_ne_zero ht.ne')] at hp
    exact pos_of_ne_zero fun hz => by
      change volume V = 0 at hz
      rw [hz, mul_zero] at hp
      exact lt_irrefl _ hp

theorem walls_together {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (he : (P.prod P) escapes = 1) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧
    0 < (P.prod P) {f | ∃ C : Set ℂ, SupportAux.rich f 1 C ∧
      InfiniteArmsAux.barrier r R (closure C)} := by
  obtain ⟨t, ht, hp⟩ := walls_build hB he
  let k := (Real.sqrt t)⁻¹
  have hk : 0 < k := inv_pos.mpr (Real.sqrt_pos.mpr ht)
  have hh : MeasurePreserving (scaleMap2 t.toNNReal) (P.prod P) (P.prod P) :=
    measurePreserving_scaleMap2 hB.toIsPreBrownianReal (Real.toNNReal_pos.mpr ht).ne'
  refine ⟨k*(1/2), k*2, by positivity, by linarith only [hk], ?_⟩
  apply pos_of_ne_zero
  intro h0
  obtain ⟨f, ⟨C,hc,hb⟩, hf⟩ := sample_pos hp
    (hh.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp h0))
  have hx (s : ℝ) (hs : 0 ≤ s) :
      X (scaleMap2 t.toNNReal f) s = (k:ℂ) * X f (t*s) := by
    rw [X_scaleMap2 _ _ hs, Real.coe_toNNReal _ ht.le]
    simp only [k, Complex.ofReal_inv]
  exact hf ⟨_, walls_scaled ht hk hx hc, walls_scale_barrier hk hb⟩

private lemma walls_touch_side {C J U V : Set ℂ} {p x : ℂ} {r R : ℝ}
    (e : ℂ ≃ₜ ℂ) (hp : e p ∈ C) (hp' : p ∉ closure J) (hc : IsPreconnected C)
    (hu : IsOpen U) (hv : IsOpen V) (hd : Disjoint U V)
    (hcov : C \ {e p} ⊆ U ∪ V) (hx : x ∈ C) (hux : x ∈ U)
    (hr : 0 < r) (hR : R < dist (e.symm x) p)
    (hit : ∀ D : Set ℂ, IsPreconnected D → (D ∩ ball p r).Nonempty →
      (∃ z ∈ D, R < dist z p) → (D ∩ closure J).Nonempty) :
    ∃ z ∈ C, z ∈ U ∧ z ∈ closure (e '' J) := by
  classical
  let g := fun z : ℂ => if z ∈ U then z else e p
  have hg : ContinuousOn g C := by
    apply ContinuousOn.if _ continuousOn_id continuousOn_const
    rintro z ⟨hz, hfr⟩
    by_contra hne
    have hz' : z ∈ C \ {e p} := ⟨hz, notMem_singleton_iff.mpr hne⟩
    rcases hcov hz' with hzu | hzv
    · exact hfr.2 (mem_interior_iff_mem_nhds.mpr (hu.mem_nhds hzu))
    · obtain ⟨v, hV, hU⟩ := mem_closure_iff_nhds.mp hfr.1 _ (hv.mem_nhds hzv)
      exact Set.disjoint_left.mp hd hU hV
  have he : g (e p) = e p := by simp [g]
  have he' : g x = x := ite_eq_left hux
  have hinside : p ∈ e.symm '' (g '' C) :=
    ⟨e p, ⟨e p,hp,he⟩, e.symm_apply_apply p⟩
  have hout : e.symm x ∈ e.symm '' (g '' C) := mem_image_of_mem e.symm ⟨x,hx,he'⟩
  obtain ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, hm⟩ :=
    hit _ ((hc.image g hg).image e.symm e.symm.continuous.continuousOn)
      ⟨p,hinside,mem_ball_self hr⟩ ⟨e.symm x,hout,hR⟩
  have hzu : z ∈ U := by
    by_contra hn
    rw [show g z = e p from ite_eq_right hn, e.symm_apply_apply] at hm
    exact hp' hm
  have hcl := image_closure_subset_closure_image e.continuous
    (mem_image_of_mem e hm)
  rw [e.apply_symm_apply, show g z = z from ite_eq_left hzu] at hcl
  exact ⟨z,hz,hzu,hcl⟩

private lemma walls_away {J : Set ℂ} {p : ℂ} (e : ℂ ≃ₜ ℂ) (hp : p ∉ closure J) :
    e p ∉ e '' J := by
  rintro ⟨y, hy, he⟩
  exact hp (subset_closure (e.injective he ▸ hy))

private lemma walls_screen_not_cut {A B : Set ℂ} {p x : ℂ}
    (h : shields A p) (e : ℂ ≃ₜ ℂ) (he : MapsTo e A B)
    (hp : e p ∈ connectedComponentIn (KSet B) x) :
    IsPreconnected (connectedComponentIn (KSet B) x \ {e p}) := by
  let C := connectedComponentIn (KSet B) x
  have hc : IsPreconnected C := isPreconnected_connectedComponentIn
  by_contra hn
  obtain ⟨U,V,hu,hv,hd,hcov,⟨u,⟨huc,hune⟩,huU⟩,⟨v,⟨hvc,hvne⟩,hvV⟩⟩ :=
    MarkedClosureAux.Panel.exists_separated hn
  have hu' : e.symm u ≠ p := fun h' => hune
    (show u = e p by rw [← h', e.apply_symm_apply])
  have hv' : e.symm v ≠ p := fun h' => hvne
    (show v = e p by rw [← h', e.apply_symm_apply])
  obtain ⟨r, R, hr, _, hR, J, hs, hJ, haway, hhit⟩ :=
    h _ (lt_min (dist_pos.mpr hu') (dist_pos.mpr hv'))
  obtain ⟨a, ha, hau, hacl⟩ :=
    walls_touch_side e hp haway hc hu hv hd hcov huc huU hr (lt_min_iff.mp hR).1 hhit
  obtain ⟨_, _, hbv, hbcl⟩ :=
    walls_touch_side e hp haway hc hv hu hd.symm (hcov.trans (union_comm U V).subset)
      hvc hvV hr (lt_min_iff.mp hR).2 hhit
  have hE := hJ.2.image e e.continuous.continuousOn
  have hEK : e '' J ⊆ KSet B := ((RootAux.map_buried e he).mono_left hs).image_subset
  have hsub : e '' J ⊆ C := by
    have hpre := RootAux.join_contact hE ⟨a, hacl, ha⟩ hc
    have ht : e '' J ∪ C ⊆ KSet B := union_subset hEK (connectedComponentIn_subset _ _)
    have hk := hpre.subset_connectedComponentIn (Or.inr hp) ht
    rw [← connectedComponentIn_eq hp] at hk
    exact subset_union_left.trans hk
  have hside : e '' J ⊆ U ∪ V := (subset_sdiff_singleton hsub (walls_away e haway)).trans hcov
  obtain ⟨a', hau', ha'⟩ := mem_closure_iff_nhds.mp hacl _ (hu.mem_nhds hau)
  obtain ⟨b', hbv', hb'⟩ := mem_closure_iff_nhds.mp hbcl _ (hv.mem_nhds hbv)
  obtain ⟨z, _, hzU, hzV⟩ := hE U V hu hv hside ⟨a',ha',hau'⟩ ⟨b',hb',hbv'⟩
  exact Set.disjoint_left.mp hd hzU hzV

theorem shields_guard {A : Set ℂ} {p : ℂ} (h : shields A p) : guarded A p := by
  intro e B he x _ C hp hne
  refine ⟨?_, walls_screen_not_cut h e he hp⟩
  obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hne
  by_cases h' : u = e p
  · exact ⟨v, hv, notMem_singleton_iff.mpr (h' ▸ huv.symm)⟩
  · exact ⟨u, hu, notMem_singleton_iff.mpr h'⟩


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

open MarkedClosureAux.Panel

private def ringTest (r R : ℝ) (S : Set ℂ) : Prop :=
  ∀ n : ℕ, TopologicalSpace.denseSeq ℂ n ∈ ball 0 r →
    Disjoint (connectedComponentIn Sᶜ (TopologicalSpace.denseSeq ℂ n)) {z | R < ‖z‖}

private lemma ringTest_meas {H : Ω → Set ℂ} (hH : Effros H) (hk : ∀ f, IsCompact (H f))
    (r R : ℝ) : MeasurableSet {f | (H f).Nonempty ∧ ringTest r R (H f)} := by
  have ho : IsOpen {z : ℂ | R < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have h₁ : MeasurableSet {f | (H f).Nonempty} := by
    simpa only [Hit,inter_univ] using hH univ isOpen_univ
  refine h₁.inter (show MeasurableSet {f | ringTest r R (H f)} from ?_)
  unfold ringTest
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro n
  by_cases hn : TopologicalSpace.denseSeq ℂ n ∈ ball 0 r
  · simp only [hn, true_implies]
    exact (hH.domain_hit hk _).misses ho
  · simp only [hn, false_implies, ofPred_true]
    exact MeasurableSet.univ

private lemma ringTest_of_barrier {S U : Set ℂ} {r R : ℝ}
    (hb : InfiniteArmsAux.barrier r R S) (hs : S ⊆ U) : ringTest r R U := by
  intro n hn
  let x := TopologicalSpace.denseSeq ℂ n
  let D := connectedComponentIn Uᶜ x
  apply Set.disjoint_left.mpr
  intro y hy hy'
  have hx : x ∈ Uᶜ := by
    by_contra hx'
    rw [connectedComponentIn_eq_empty hx'] at hy
    exact hy
  have hxr : ‖x‖ ≤ r := by
    rw [mem_ball,dist_zero_right] at hn
    exact hn.le
  obtain ⟨z,hz,hz'⟩ := hb.2 D isPreconnected_connectedComponentIn x
    (mem_connectedComponentIn hx) hxr y hy (le_of_lt hy')
  exact (connectedComponentIn_subset _ _ hz) (hs hz')

private lemma ringTest_hit {S : Set ℂ} {r R : ℝ} (hs : IsClosed S) (ht : ringTest r R S)
    {D : Set ℂ} (hd : IsPreconnected D) {x y : ℂ} (hx : x ∈ D) (hy : y ∈ D)
    (hxr : ‖x‖ < r) (hyr : R < ‖y‖) : (D ∩ S).Nonempty := by
  by_contra h
  have hd' : D ⊆ Sᶜ := fun z hz hz' => h ⟨z,hz,hz'⟩
  have hu : IsOpen (connectedComponentIn Sᶜ x) := hs.isOpen_compl.connectedComponentIn
  have hb : x ∈ ball (0:ℂ) r := by rwa [mem_ball, dist_zero_right]
  obtain ⟨n, hn, hn'⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open
    (hu.inter isOpen_ball) ⟨x,mem_connectedComponentIn (hd' hx),hb⟩
  have hdy := hd.subset_connectedComponentIn hx hd' hy
  rw [connectedComponentIn_eq hn] at hdy
  exact Set.disjoint_left.mp (ht n hn') hdy hyr

private lemma ringTest_good (μ : Measure Ω) [IsProbabilityMeasure μ] {r R : ℝ}
    (h : 0 < μ {f | ∃ C : Set ℂ, SupportAux.rich f 1 C ∧
      InfiniteArmsAux.barrier r R (closure C)}) :
    ∃ E : Set Ω, MeasurableSet E ∧ 0 < μ E ∧ ∀ f ∈ E,
      ∃ J : Set ℂ, J ⊆ KSet (T f 1) ∧ IsConnected J ∧ ringTest r R (closure J) := by
  obtain ⟨H,hk,he,hH⟩ := CatalogueProof.catalogue μ
  let E := {f | ∃ n, (H n f).Nonempty ∧ ringTest r R (H n f)}
  have hm : MeasurableSet E := by
    unfold E
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => ringTest_meas (he n) (hk n) r R
  obtain ⟨N,hN,hmN,hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hH)
  refine ⟨E \ N, hm.diff hmN, ?_, ?_⟩
  · rw [measure_sdiff_null hzero]
    refine h.trans_le (measure_mono_ae ?_)
    filter_upwards [hH] with f hf
    rintro ⟨C,⟨hsub,hC,hmass⟩,hb⟩
    obtain ⟨x,hx⟩ := hC.nonempty
    have hK := hsub hx
    let J := DComp f 1 x
    have hcj : C ⊆ J := hC.isPreconnected.subset_connectedComponentIn hx hsub
    have hj : (closure J).Nonempty := ⟨x,subset_closure (hcj hx)⟩
    have ho : 0 < occMass f 1 J :=
      hmass.trans_le (measure_mono (fun _ hy => ⟨hy.1,hcj hy.2⟩))
    have hrel : closure J ∩ KSet (T f 1) = J := by
      have hconn : IsPreconnected J := isPreconnected_connectedComponentIn
      refine Set.Subset.antisymm ?_ (fun y hy => ⟨subset_closure hy,connectedComponentIn_subset _ _ hy⟩)
      have hinc : J ⊆ closure J ∩ KSet (T f 1) :=
        fun y hy => ⟨subset_closure hy,connectedComponentIn_subset _ _ hy⟩
      exact (hconn.subset_closure hinc inter_subset_left).subset_connectedComponentIn
        (hinc (hcj hx)) inter_subset_right
    obtain ⟨n,hn⟩ := (hf (closure J) hj).mpr ⟨x,hK,rfl,hrel,ho⟩
    exact ⟨n,hn.symm ▸ hj,hn.symm ▸ ringTest_of_barrier hb (closure_mono hcj)⟩
  · rintro f ⟨⟨n,hn,ht⟩,hfn⟩
    have hc := Classical.byContradiction fun h' => hfn (hN h')
    obtain ⟨x,hx,hx',_,_⟩ := (hc (H n f) hn).mp ⟨n,rfl⟩
    exact ⟨DComp f 1 x,connectedComponentIn_subset _ _,
      ⟨⟨x,mem_connectedComponentIn hx⟩,isPreconnected_connectedComponentIn⟩,hx' ▸ ht⟩

private lemma ring_translate {f : Ω} {r R : ℝ} (hr : r < R)
    (hd : ‖X f 1‖ < r/4) (ho : (0:ℂ) ∉ X f '' Icc 1 2)
    {J : Set ℂ} (hJ : J ⊆ KSet (T (shiftMap2 1 f) 1)) (hc : IsConnected J)
    (ht : ringTest r R (closure J)) : screen (T f 2) 0 (r/2) (2*R) := by
  let z := X f 1
  let e := Homeomorph.addLeft z
  let V := T (shiftMap2 1 f) 1
  have he : MapsTo e V (X f '' Icc 1 2) := by
    rintro _ ⟨t,ht',rfl⟩
    refine ⟨1+t, ⟨by linarith only [ht'.1], by linarith only [ht'.2]⟩, ?_⟩
    change X f (1+t) = X f 1 + X (shiftMap2 1 f) t
    rw [X_shiftMap2 _ _ ht'.1, NNReal.coe_one, add_sub_cancel]
  have he' : MapsTo e V (T f 2) := by
    intro x hx
    exact Set.image_mono (Icc_subset_Icc_left zero_le_one) (he hx)
  have hv : IsClosed V := (isCompact_Icc.image (continuous_X (shiftMap2 1 f))).isClosed
  have hcl : closure J ⊆ V := closure_minimal (fun _ hy => (hJ hy).1) hv
  refine ⟨e '' J, ?_, hc.image e e.continuous.continuousOn, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact RootAux.map_buried e he' (hJ hx)
  · rw [← e.image_closure]
    rintro ⟨x,hx,hx'⟩
    exact ho (hx' ▸ he (hcl hx))
  intro D hD hnear hfar
  obtain ⟨x,hx,hx'⟩ := hnear
  obtain ⟨y,hy,hy'⟩ := hfar
  rw [mem_ball, dist_zero_right] at hx'
  rw [dist_zero_right] at hy'
  have h₁ : ‖x-z‖ < r := by
    have hnorm := norm_sub_le x z
    change ‖z‖ < r/4 at hd
    linarith only [hnorm, hd, hx', norm_nonneg z]
  have h₂ : R < ‖y-z‖ := by
    have hnorm := norm_le_norm_add_norm_sub z y
    rw [norm_sub_rev] at hnorm
    change ‖z‖ < r/4 at hd
    linarith only [hnorm, hd, hy', hr, norm_nonneg z]
  let a : ℂ → ℂ := fun u => u-z
  have ha : Continuous a := continuous_id.sub continuous_const
  obtain ⟨_, ⟨u,hu,rfl⟩, hj⟩ := ringTest_hit isClosed_closure ht
    (hD.image a ha.continuousOn) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) h₁ h₂
  refine ⟨u,hu,?_⟩
  rw [← e.image_closure]
  exact ⟨a u,hj,add_sub_cancel z u⟩

private lemma ring_positive {P : Measure F} [IsProbabilityMeasure P]
    (hb : IsPreBrownianReal (fun t (x : F) => x t) P) {d : ℝ} (hd : 0 < d)
    {E : Set Ω} (hE : MeasurableSet E) (hpos : 0 < (P.prod P) E) :
    0 < (P.prod P) {f | ‖X f 1‖ < d ∧ shiftMap2 1 f ∈ E} := by
  let A := (fun f : Ω => X f 1) ⁻¹' ball 0 d
  have hm : MeasurableSet A := measurable_X_eval _ isOpen_ball.measurableSet
  have ha : stopMap2 1 ⁻¹' A = A := by
    ext f
    simp only [A,mem_preimage,X_stopMap2_of_le 1 f (by simp : (1:ℝ) ≤ ((1:ℝ≥0):ℝ))]
  have hG : 0 < gauss2D 1 (ball 0 d) := by
    by_contra! h
    exact (Metric.measure_ball_pos (volume : Measure ℂ) 0 hd).ne'
      (volume_ac_gauss2D one_ne_zero (nonpos_iff_eq_zero.mp h))
  have hl := ClockFoundation.planar_law hb 1
  rw [NNReal.coe_one] at hl
  have hA : 0 < (P.prod P) A := by
    rwa [← hl,Measure.map_apply (measurable_X_eval _) isOpen_ball.measurableSet] at hG
  have hi := measure_stop_inter_shift hb 1 hm hE
  rw [ha] at hi
  have hset : {f | ‖X f 1‖ < d ∧ shiftMap2 1 f ∈ E} = A ∩ shiftMap2 1 ⁻¹' E := by
    ext f
    simp only [mem_ofPred_eq,mem_inter_iff,mem_preimage,A,mem_ball,dist_zero_right]
  rw [hset,hi]
  exact ENNReal.mul_pos hA.ne' hpos.ne'

theorem ring_trial {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (he : (P.prod P) escapes = 1) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∃ E : Set Ω, MeasurableSet E ∧
      0 < (P.prod P) E ∧ ∀ f ∈ E, screen (T f 2) 0 r R := by
  have hb := hB.toIsPreBrownianReal
  obtain ⟨r,R,hr,hrR,hwall⟩ := walls_together hB he
  obtain ⟨E,hE,hp,hgood⟩ := ringTest_good _ hwall
  let B := {f : Ω | ‖X f 1‖ < r/4 ∧ shiftMap2 1 f ∈ E}
  have hB' : MeasurableSet B := (measurableSet_lt (measurable_X_eval 1).norm
    measurable_const).inter (measurable_shiftMap2 1 hE)
  have ht : 0 < (P.prod P) B := ring_positive hb (by positivity) hE hp
  have hn : ∀ᵐ f ∂P.prod P, (0:ℂ) ∉ X f '' Icc 1 2 := by
    filter_upwards [ae_X_zero hb, ae_point_notMem_future hb (t₀ := 0) le_rfl
      (c := 1) (d := 2) zero_lt_one (by norm_num)] with f h0 h1
    rwa [h0] at h1
  obtain ⟨N,hsub,hmN,h0⟩ := exists_measurable_superset_of_null (ae_iff.mp hn)
  refine ⟨r/2,2*R,by positivity,by linarith only [hr,hrR], B \ N,
    hB'.diff hmN,by rwa [measure_sdiff_null h0],?_⟩
  rintro f ⟨⟨hd,hEf⟩,hN⟩
  obtain ⟨J,hJ,hc,hj⟩ := hgood _ hEf
  exact ring_translate hrR hd (fun h' => hN (hsub (fun h'' => h'' h'))) hJ hc hj


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private lemma protect_image {A B : Set ℂ} {p : ℂ} {r R k : ℝ} (hk : 0 < k)
    (e : ℂ ≃ₜ ℂ) (hd : ∀ x : ℂ, dist (e x) (e p) = k * dist x p)
    (h : MapsTo e A B) (hs : screen A p r R) :
    screen B (e p) (k*r) (k*R) := by
  obtain ⟨J, hJ, hc, hp, hhit⟩ := hs
  refine ⟨e '' J, ?_, hc.image _ e.continuous.continuousOn, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact RootAux.map_buried e h (hJ hx)
  · rw [← e.image_closure]
    rintro ⟨x,hx,hxe⟩
    exact hp (e.injective hxe ▸ hx)
  · rintro D hD ⟨x,hx,hx'⟩ ⟨y,hy,hy'⟩
    have hnear : (e.symm '' D ∩ ball p r).Nonempty := by
      refine ⟨e.symm x, mem_image_of_mem _ hx, ?_⟩
      rw [Metric.mem_ball, ← mul_lt_mul_iff_right₀ hk, ← hd, e.apply_symm_apply]
      exact hx'
    have hfar : ∃ z ∈ e.symm '' D, R < dist z p := by
      refine ⟨e.symm y, mem_image_of_mem _ hy, ?_⟩
      rw [← mul_lt_mul_iff_right₀ hk, ← hd, e.apply_symm_apply]
      exact hy'
    obtain ⟨_,⟨z,hz,rfl⟩,hcl⟩ :=
      hhit _ (hD.image e.symm e.symm.continuous.continuousOn) hnear hfar
    rw [← e.image_closure]
    exact ⟨z,hz,e.symm z,hcl,e.apply_symm_apply z⟩

private lemma protect_affine {A B : Set ℂ} {o : ℂ} {r R k : ℝ} (hk : 0 < k)
    (h : MapsTo (fun x : ℂ => o+(k:ℂ)*x) A B) (hs : screen A 0 r R) :
    screen B o (k*r) (k*R) := by
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  let e := (Homeomorph.mulLeft₀ (k:ℂ) hk').trans (Homeomorph.addLeft o)
  have he : e 0 = o := by change o+(k:ℂ)*0 = o; simp
  have hd (x : ℂ) : dist (e x) (e 0) = k * dist x 0 := by
    change dist (o+(k:ℂ)*x) (o+(k:ℂ)*0) = _
    rw [dist_add_left, mul_zero, dist_zero_right, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hk.le, dist_zero_right]
  rw [← he]
  exact protect_image hk e hd h hs

private def protectSmall (ε : ℝ) (f : Ω) : Prop :=
  ∃ r R : ℝ, 0 < r ∧ r < R ∧ R < ε ∧ screen (T f ε) (X f 0) r R

private lemma protect_pasted {c : ℝ≥0} (hc : 0 < c) (z : RootAux.Trip)
    (hz : X z.1 0 = 0) {ε r R : ℝ} (hε : (c:ℝ) ≤ ε)
    (hr : 0 < r) (hrR : r < R) (hs : Real.sqrt ((c/2:ℝ≥0):ℝ) * R < ε)
    (h : screen (T (scaleMap2 (c/2) z.1) 2) 0 r R) :
    protectSmall ε (RootAux.joinMap 0 c z) := by
  let k := Real.sqrt ((c/2 : ℝ≥0):ℝ)
  have hk : 0 < k := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (by positivity))
  refine ⟨k*r,k*R,mul_pos hk hr,mul_lt_mul_of_pos_left hrR hk,hs,protect_affine hk ?_ h⟩
  let g := paste c z.1 z.2.2
  have hg : X g 0 = 0 :=
    (X_paste_before (show (0:ℝ) ≤ c from c.coe_nonneg) z.1 z.2.2).trans hz
  rintro _ ⟨t,ht,rfl⟩
  let u := ((c/2 : ℝ≥0):ℝ) * t
  have hu : 0 ≤ u := mul_nonneg (c/2:ℝ≥0).coe_nonneg ht.1
  have hu' : u ≤ (c:ℝ) := by
    change ((c/2 : ℝ≥0):ℝ) * t ≤ (c:ℝ)
    rw [NNReal.coe_div, NNReal.coe_ofNat]
    linarith only [mul_le_mul_of_nonneg_left ht.2 c.coe_nonneg]
  refine ⟨u,⟨hu,hu'.trans hε⟩,?_⟩
  have he := X_paste_after (t := 0) hu z.2.1 g hg
  simp only [NNReal.coe_zero, zero_add] at he
  change X (paste 0 z.2.1 g) u = X (paste 0 z.2.1 g) 0 + (k:ℂ) * X (scaleMap2 (c/2) z.1) t
  rw [he, X_paste_before (t := 0) (show (0:ℝ) ≤ ((0:ℝ≥0):ℝ) by simp),
    show X g u = X z.1 u from X_paste_before hu' _ _, X_scaleMap2 _ _ ht.1]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  change _ = _ + (k:ℂ) * ((k:ℂ)⁻¹ * X z.1 u)
  rw [mul_inv_cancel_left₀ hk']

private lemma protect_small_ae {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (he : (P.prod P) escapes = 1)
    {ε : ℝ} (hε : 0 < ε) : ∀ᵐ f ∂P.prod P, protectSmall ε f := by
  obtain ⟨r,R,hr,hrR,E,hE,hp,hcert⟩ := ring_trial hB he
  rw [ae_iff]
  apply RootAux.small_window hB.toIsPreBrownianReal
    (a := fun _ => 0) continuous_const _ hp
  have hp0 : ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, 0 < c := self_mem_nhdsWithin
  have hlt : ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, (c:ℝ) < ε :=
    (NNReal.continuous_coe.continuousAt (x := 0)).continuousWithinAt
      (gt_mem_nhds (by simpa using hε))
  have hcont : Continuous (fun c : ℝ≥0 => Real.sqrt ((c/2:ℝ≥0):ℝ) * R) := by fun_prop
  have hs : ∀ᶠ c : ℝ≥0 in 𝓝[>] 0, Real.sqrt ((c/2:ℝ≥0):ℝ) * R < ε :=
    (hcont.continuousAt (x := 0)).continuousWithinAt
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [hp0,hlt,hs] with c hc ht hk
  have hpres := measurePreserving_scaleMap2 hB.toIsPreBrownianReal
    (show c/2 ≠ 0 by positivity)
  have hz : MeasurableSet {f : Ω | X f 0 = 0} :=
    measurableSet_eq_fun (measurable_X_eval 0) measurable_const
  refine ⟨(scaleMap2 (c/2) ⁻¹' E) ∩ {f : Ω | X f 0 = 0},
    (hpres.measurable hE).inter hz, ?_, ?_⟩
  · have hn : (P.prod P) {f : Ω | X f 0 = 0}ᶜ = 0 :=
      ae_iff.mp (ae_X_zero hB.toIsPreBrownianReal)
    rw [measure_inter_conull hn, hpres.measure_preimage hE.nullMeasurableSet]
  · intro z h hz'
    exact hz' (protect_pasted hc z h.2 ht.le hr hrR hk (hcert _ h.1))

private lemma protect_shift_meas :
    Measurable (fun z : Ω × ℝ => shiftMap2 z.2.toNNReal z.1) := by
  have hs (g : Ω × ℝ → F) (hg : Continuous g) :
      Measurable (fun z => shiftMap z.2.toNNReal (g z)) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun z : Ω × ℝ => g z (z.2.toNNReal + t) - g z z.2.toNNReal)
    exact (show Continuous (fun z : Ω × ℝ =>
      g z (z.2.toNNReal + t) - g z z.2.toNNReal) by fun_prop).measurable
  exact (hs (fun z => z.1.1) continuous_fst.fst).prodMk (hs (fun z => z.1.2) continuous_fst.snd)

private lemma protect_shift_ae {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (he : (P.prod P) escapes = 1) :
    ∀ᵐ z ∂(P.prod P).prod unitLaw, ∀ n : ℕ,
      protectSmall (eps n) (shiftMap2 z.2.toNNReal z.1) := by
  have hunit : IsProbabilityMeasure unitLaw := ClockAux.uni_prob
  have hsmall : ∀ᵐ f ∂P.prod P, ∀ n : ℕ, protectSmall (eps n) f :=
    ae_all_iff.mpr fun n => protect_small_ae hB he (by unfold eps; positivity)
  obtain ⟨D, hsub, hm, hn⟩ := exists_measurable_superset_of_null (ae_iff.mp hsmall)
  have hf (t : ℝ) : ∀ᵐ f ∂P.prod P, shiftMap2 t.toNNReal f ∉ D :=
    (measurePreserving_shiftMap2 hB.toIsPreBrownianReal t.toNNReal).quasiMeasurePreserving.ae
      (measure_eq_zero_iff_ae_notMem.mp hn)
  have hmeas : MeasurableSet {z : Ω × ℝ | shiftMap2 z.2.toNNReal z.1 ∉ D} :=
    protect_shift_meas hm.compl
  have hshift : ∀ᵐ z ∂(P.prod P).prod unitLaw, shiftMap2 z.2.toNNReal z.1 ∉ D := by
    apply (Measure.ae_prod_iff_ae_ae hmeas).mpr
    exact (Measure.ae_ae_comm (μ := P.prod P) (ν := unitLaw)
      (p := fun f (t : ℝ) => shiftMap2 t.toNNReal f ∉ D) hmeas).mpr (Eventually.of_forall hf)
  filter_upwards [hshift] with z hz
  exact not_not.mp (fun h => hz (hsub h))

private lemma protect_shift_image {f : Ω} {t ε : ℝ} (ht : 0 ≤ t) (hε : ε + t ≤ 1)
    (h : protectSmall ε (shiftMap2 t.toNNReal f)) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ R < ε ∧ screen (T f 1) (X f t) r R := by
  obtain ⟨r,R,hr,hrR,he,hs⟩ := h
  have hz : X (shiftMap2 t.toNNReal f) 0 = 0 := by
    rw [X_shiftMap2 _ _ le_rfl, add_zero, sub_self]
  rw [hz] at hs
  have hm : MapsTo (fun x : ℂ => X f t + ((1:ℝ):ℂ)*x)
      (T (shiftMap2 t.toNNReal f) ε) (T f 1) := by
    rintro _ ⟨u,hu,rfl⟩
    refine ⟨t+u, ⟨add_nonneg ht hu.1, by linarith only [hε,hu.2]⟩, ?_⟩
    rw [X_shiftMap2 _ _ hu.1, Real.coe_toNNReal _ ht, Complex.ofReal_one]
    simp only [one_mul]
    abel
  refine ⟨r,R,hr,hrR,he,?_⟩
  simpa only [one_mul] using protect_affine (k := 1) one_pos hm hs

theorem guard_typical {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (he : (P.prod P) escapes = 1) :
    ∀ᵐ z ∂(P.prod P).prod unitLaw, guarded (T z.1 1) (X z.1 z.2) := by
  have hi : ∀ᵐ t ∂unitLaw, t ∈ Ioo (0:ℝ) 1 := by
    rw [unitLaw, I_unit, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have ht : ∀ᵐ z ∂(P.prod P).prod unitLaw, z.2 ∈ Ioo (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae hi
  filter_upwards [protect_shift_ae hB he, ht] with z hz hzt
  apply shields_guard
  intro ε hε
  have hlim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n, hn⟩ :=
    (hlim.eventually (gt_mem_nhds (lt_min hε (sub_pos.mpr hzt.2)))).exists
  obtain ⟨hnε, hnt⟩ := lt_min_iff.mp hn
  obtain ⟨r,R,hr,hrR,hR,hs⟩ :=
    protect_shift_image hzt.1.le (le_sub_iff_add_le.mp hnt.le) (hz n)
  exact ⟨r,R,hr,hrR,hR.trans hnε,hs⟩


end Conjectures.BrownianBuriedPoints.DoubleAux

noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal

namespace Conjectures.BrownianBuriedPoints.DoubleAux

open ExcursionsBrownianBase FrozenTargets FiniteContactAux AvoidanceRotationalTube

private def stockWindows (f : Ω) (s : ℝ) : Prop :=
  ∀ q : SupportAux.Grid 0 1,
    ((q.1 : ℝ) < s → X f s ∉ X f '' Icc 0 (q.1 : ℝ)) ∧
    (s < (q.1 : ℝ) → X f s ∉ X f '' Icc (q.1 : ℝ) 1)

private lemma stock_windows_meas :
    MeasurableSet {p : Ω × ℝ | stockWindows p.1 p.2} := by
  have hmeas : Measurable (fun p : Ω × ℝ => (p.1, X p.1 p.2)) :=
    measurable_fst.prodMk measurable_X_uncurry
  unfold stockWindows
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun q => ?_
  have hl : MeasurableSet {p : Ω × ℝ | X p.1 p.2 ∈ X p.1 '' Icc 0 (q.1 : ℝ)} :=
    hmeas (measurableSet_trace_Icc _ _ q.2.1)
  have hr : MeasurableSet {p : Ω × ℝ | X p.1 p.2 ∈ X p.1 '' Icc (q.1 : ℝ) 1} :=
    hmeas (measurableSet_trace_Icc _ _ q.2.2)
  have hlt : MeasurableSet {p : Ω × ℝ | (q.1 : ℝ) < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hgt : MeasurableSet {p : Ω × ℝ | p.2 < (q.1 : ℝ)} :=
    measurableSet_lt measurable_snd measurable_const
  exact (hlt.imp hl.compl).inter (hgt.imp hr.compl)

private lemma stock_windows_ae {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) {s : ℝ} (hs : s ∈ I_unit) :
    ∀ᵐ f ∂P.prod P, stockWindows f s := by
  unfold stockWindows
  apply ae_all_iff.mpr
  intro q
  have hl : ∀ᵐ f ∂P.prod P, (q.1 : ℝ) < s → X f s ∉ X f '' Icc 0 (q.1 : ℝ) := by
    by_cases hq : (q.1 : ℝ) < s
    · filter_upwards [ae_point_notMem_past hB.toIsPreBrownianReal le_rfl q.2.1 hq] with f hf
      exact fun _ => hf
    · exact Eventually.of_forall fun _ h => (hq h).elim
  have hr : ∀ᵐ f ∂P.prod P, s < (q.1 : ℝ) → X f s ∉ X f '' Icc (q.1 : ℝ) 1 := by
    by_cases hq : s < (q.1 : ℝ)
    · filter_upwards [ae_point_notMem_future hB.toIsPreBrownianReal hs.1 hq q.2.2] with f hf
      exact fun _ => hf
    · exact Eventually.of_forall fun _ h => (hq h).elim
  exact hl.and hr

private lemma stock_once_of_windows {s : ℝ} (hs : s ∈ I_unit) {f : Ω}
    (h : stockWindows f s) : SupportAux.once f s := by
  intro t ht he
  rcases lt_trichotomy t s with hlt | heq | hgt
  · obtain ⟨q, htq, hqs⟩ := exists_rat_btwn hlt
    let i : SupportAux.Grid 0 1 := ⟨q, ht.1.trans htq.le, hqs.le.trans hs.2⟩
    exact ((h i).1 hqs ⟨t, ⟨ht.1, htq.le⟩, he⟩).elim
  · exact heq
  · obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hgt
    let i : SupportAux.Grid 0 1 := ⟨q, hs.1.trans hsq.le, hqt.le.trans ht.2⟩
    exact ((h i).2 hsq ⟨t, ⟨hqt.le, ht.2⟩, he⟩).elim

private lemma stock_once {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) :
    ∀ᵐ z ∂(P.prod P).prod unitLaw, z.2 ∈ Ioo (0:ℝ) 1 ∧ SupportAux.once z.1 z.2 := by
  have : IsProbabilityMeasure unitLaw := ClockAux.uni_prob
  have hi : ∀ᵐ t ∂unitLaw, t ∈ Ioo (0:ℝ) 1 := by
    rw [show unitLaw = (volume : Measure ℝ).restrict (Ioo 0 1) from
      (Measure.restrict_congr_set Ioo_ae_eq_Icc).symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hw : ∀ᵐ z ∂(P.prod P).prod unitLaw, stockWindows z.1 z.2 := by
    apply (Measure.ae_prod_iff_ae_ae stock_windows_meas).mpr
    apply (Measure.ae_ae_comm (p := stockWindows) stock_windows_meas).mpr
    filter_upwards [hi] with t ht
    exact stock_windows_ae hB (Ioo_subset_Icc_self ht)
  filter_upwards [hw, Measure.quasiMeasurePreserving_snd.ae hi] with z hz hs
  exact ⟨hs, stock_once_of_windows (Ioo_subset_Icc_self hs) hz⟩

private lemma stock_flip {K : Set ℂ} {x y : ℂ} (hx : x ∈ K) :
    x ∈ closure (connectedComponentIn K y) ↔ y ∈ connectedComponentIn K x := by
  constructor
  · intro h
    have hs : connectedComponentIn K y ⊆ closure (connectedComponentIn K y) ∩ K :=
      subset_inter subset_closure (connectedComponentIn_subset _ _)
    have hp : IsPreconnected (closure (connectedComponentIn K y) ∩ K) :=
      isPreconnected_connectedComponentIn.subset_closure hs inter_subset_left
    have hy := connectedComponentIn_nonempty_iff.mp
      (closure_nonempty_iff.mp (Set.nonempty_of_mem h))
    exact hp.subset_connectedComponentIn ⟨h,hx⟩ inter_subset_right
      (hs (mem_connectedComponentIn hy))
  · intro h
    rw [← connectedComponentIn_eq h]
    exact subset_closure (mem_connectedComponentIn hx)

private def stockGood (z : Ω × ℝ) : Prop :=
  X z.1 0 = 0 ∧ z.2 ∈ Ioo (0:ℝ) 1 ∧ SupportAux.once z.1 z.2 ∧
  X z.1 z.2 ∈ DComp z.1 1 (X z.1 (1/2)) ∧ guarded (T z.1 1) (X z.1 z.2)

private lemma stock_core {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (he : (P.prod P) escapes = 1) :
    ∃ K : Set (Ω × ℝ), IsCompact K ∧ 0 < ((P.prod P).prod unitLaw) K ∧ ∀ z ∈ K, stockGood z := by
  have : IsProbabilityMeasure unitLaw := ClockAux.uni_prob
  let μ := P.prod P
  let ν := μ.prod unitLaw
  let mark (z : Ω × ℝ) := (z.1,X z.1 z.2)
  have hm : Measurable mark := measurable_fst.prodMk measurable_X_uncurry
  obtain ⟨H,hc,hH,hv⟩ := MarkedClosureAux.marked_version (ν.map mark)
  have hv' : ∀ᵐ z ∂ν, H (mark z) = closure (DComp z.1 1 (X z.1 z.2)) :=
    ae_of_ae_map hm.aemeasurable hv
  let A := {z : Ω × ℝ | X z.1 (1/2) ∈ H (mark z)}
  have hA : MeasurableSet A :=
    (hm.prodMk ((measurable_X_eval (1/2)).comp measurable_fst)) (hH.graph fun z => (hc z).isClosed)
  have hm0 : ∀ᵐ f ∂μ, X f (1/2) ∈ KSet (T f 1) ∧
      0 < occMass f 1 (DComp f 1 (X f (1/2))) := by
    obtain ⟨_,h0|⟨_,hr,_⟩⟩ :=
      Conjectures.BrownianBuriedPoints.RootDichotomy P inferInstance hB
    · exact ((zero_ne_one : (0:ℝ≥0∞) ≠ 1) (h0.symm.trans he)).elim
    filter_upwards [hr (1/2) (by constructor <;> norm_num)] with f hf
    exact ⟨hf.1,hf.2.2⟩
  have hi : ∀ᵐ z ∂ν, z ∈ A ↔ X z.1 z.2 ∈ DComp z.1 1 (X z.1 (1/2)) := by
    filter_upwards [hv', Measure.quasiMeasurePreserving_fst.ae hm0] with z hz hh
    change X z.1 (1/2) ∈ H (mark z) ↔ _
    rw [hz]
    exact stock_flip hh.1
  have hp : 0 < ν A := by
    by_contra! hn
    have hnull := measure_eq_zero_iff_ae_notMem.mp (le_antisymm hn zero_le)
    obtain ⟨f,hf,hs⟩ := (hm0.and (Measure.ae_ae_of_ae_prod (hnull.and hi))).exists
    let U := {s | X f s ∈ DComp f 1 (X f (1/2))}
    have hv0 : unitLaw U = 0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [hs] with s ht
      exact fun hu => ht.1 (ht.2.mpr hu)
    rw [unitLaw, Measure.restrict_apply' measurableSet_Icc,inter_comm] at hv0
    exact hf.2.ne' hv0
  have hg : ∀ᵐ z ∂ν, z ∈ A → stockGood z := by
    filter_upwards [hi, guard_typical hB he, stock_once hB,
      Measure.quasiMeasurePreserving_fst.ae (ae_X_zero hB.toIsPreBrownianReal)] with z h hz hs hzero
    exact fun ha => ⟨hzero,hs.1,hs.2,h.mp ha,hz⟩
  obtain ⟨N,hn,hN,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
  have hvp : 0 < ν (A \ N) := by
    refine lt_of_lt_of_le hp (measure_mono_ae ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with z hnz
    exact fun ha => ⟨ha,hnz⟩
  obtain ⟨K,hK,hkc,hpos⟩ := (hA.diff hN).exists_lt_isCompact_of_ne_top (measure_ne_top _ _) hvp
  exact ⟨K,hkc,hpos,fun z h => by
    by_contra hbad
    exact (hK h).2 (hn (fun hh => hbad (hh (hK h).1)))⟩

private lemma stock_bounds {K : Set (Ω × ℝ)} (hc : IsCompact K) (hne : K.Nonempty)
    (h : ∀ z ∈ K, stockGood z) :
    ∃ d L : ℝ, 0 < d ∧ 0 < L ∧ ∀ z ∈ K,
      d ≤ ‖X z.1 z.2‖ ∧ ‖X z.1 z.2‖ ≤ L ∧
        d ≤ dist (X z.1 z.2) (X z.1 1) ∧ dist (X z.1 z.2) (X z.1 1) ≤ L := by
  let u (z : Ω × ℝ) := ‖X z.1 z.2‖
  let v (z : Ω × ℝ) := dist (X z.1 z.2) (X z.1 1)
  have hu : Continuous u := continuous_X_uncurry.norm
  have hv : Continuous v := continuous_X_uncurry.dist
    (continuous_X_uncurry.comp (continuous_fst.prodMk continuous_const))
  have low (z : Ω × ℝ) (hz : z ∈ K) : 0 < min (u z) (v z) := by
    obtain ⟨h0,hs,hsu,_⟩ := h z hz
    apply lt_min
    · apply norm_pos_iff.mpr
      intro eq
      exact hs.1.ne (hsu 0 ⟨le_rfl,zero_le_one⟩ (h0.trans eq.symm))
    · apply dist_pos.mpr
      intro eq
      exact hs.2.ne' (hsu 1 ⟨zero_le_one,le_rfl⟩ eq.symm)
  obtain ⟨p,hp,hl⟩ := hc.exists_isMinOn hne (hu.min hv).continuousOn
  obtain ⟨q,hq,hr⟩ := hc.exists_isMaxOn hne (hu.max hv).continuousOn
  refine ⟨min (u p) (v p), max (u q) (v q), low p hp,
    (low q hq).trans_le ((min_le_left _ _).trans (le_max_left _ _)), ?_⟩
  intro z hz
  exact ⟨(hl hz).trans (min_le_left _ _), (le_max_left _ _).trans (hr hz),
    (hl hz).trans (min_le_right _ _), (le_max_right _ _).trans (hr hz)⟩

private lemma stock_stop : Continuous (stopMap2 1) := by
  have h : Continuous (stopMap 1) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : F × ℝ≥0 => z.1 (min z.2 1))
    fun_prop
  exact (h.comp continuous_fst).prodMk (h.comp continuous_snd)

private lemma stock_agree {f g : Ω} (eq : stopMap2 1 f = stopMap2 1 g) :
    EqOn (X f) (X g) I_unit := by
  intro t ht
  have h : t ≤ ((1 : ℝ≥0) : ℝ) := by simpa using ht.2
  rw [← X_stopMap2_of_le 1 f h, ← X_stopMap2_of_le 1 g h, eq]

private lemma stock_lift {f g : Ω} {s d L : ℝ}
    (hstop : stopMap2 1 f = stopMap2 1 g)
    (hgood : stockGood (g,s))
    (bounds : d ≤ ‖X g s‖ ∧ ‖X g s‖ ≤ L ∧
      d ≤ dist (X g s) (X g 1) ∧ dist (X g s) (X g 1) ≤ L) :
    X f 0 = 0 ∧ s ∈ Ioo (0:ℝ) 1 ∧
    SupportAux.once f s ∧ X f s ∈ DComp f 1 (X f (1/2)) ∧ guarded (T f 1) (X f s) ∧
    d ≤ ‖X f s‖ ∧ ‖X f s‖ ≤ L ∧ d ≤ dist (X f s) (X f 1) ∧ dist (X f s) (X f 1) ≤ L := by
  have ha := stock_agree hstop
  obtain ⟨hg0,hsi,honce,hmem,hguard⟩ := hgood
  have hsx : X f s = X g s := ha (Ioo_subset_Icc_self hsi)
  have hfx : X f 1 = X g 1 := ha ⟨zero_le_one,le_rfl⟩
  have hf0 : X f 0 = 0 := (ha ⟨le_rfl,zero_le_one⟩).trans hg0
  have hhalf : X f (1/2) = X g (1/2) := ha (by constructor <;> norm_num)
  have htrace : T f 1 = T g 1 := ha.image_eq
  refine ⟨hf0,hsi,fun v hv h => honce v hv ((ha hv).symm.trans (h.trans hsx)),
    ?_, ?_, ?_⟩
  · unfold DComp
    rw [hsx,hhalf,htrace]
    exact hmem
  · rw [htrace,hsx]
    exact hguard
  · rw [hsx,hfx]
    exact bounds

theorem stock_exists {P : Measure F} [IsProbabilityMeasure P]
    (hB : IsBrownianReal (fun t (x : F) => x t) P) (he : (P.prod P) escapes = 1) :
    Nonempty (Stock (P.prod P)) := by
  obtain ⟨K,hK,hp,hg⟩ := stock_core hB he
  obtain ⟨d,L,hd,hL,hbounds⟩ := stock_bounds hK (nonempty_of_measure_ne_zero hp.ne') hg
  let cut (z : Ω × ℝ) := (stopMap2 1 z.1,z.2)
  have ht : Continuous cut := (stock_stop.comp continuous_fst).prodMk continuous_snd
  refine ⟨⟨cut '' K, hK.image ht, ?_, d, L, hd, hL, ?_⟩⟩
  · exact lt_of_lt_of_le hp (measure_mono (fun z hz => mem_image_of_mem cut hz))
  intro f s hs
  obtain ⟨⟨g,t⟩,htg,heq⟩ := hs
  have htime : t = s := congrArg Prod.snd heq
  subst t
  have hstop : stopMap2 1 f = stopMap2 1 g := (congrArg Prod.fst heq).symm
  exact stock_lift hstop (hg (g,s) htg) (hbounds (g,s) htg)


end Conjectures.BrownianBuriedPoints.DoubleAux
