import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M007

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Complex.Uniformization.Surface
section
open Complex Filter Set Topology
open scoped ContDiff Manifold
variable {S E T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace E]
    [ChartedSpace ℂ E]
  [TopologicalSpace T] [ChartedSpace ℂ T] {s : S} {f : S → T}
omit [ChartedSpace ℂ S] in
theorem OpenPartialHomeomorph.map_nhdsNE (e : OpenPartialHomeomorph S ℂ) (mem : s ∈ e.source) :
    map e (𝓝[≠] s) = 𝓝[≠] (e s) :=
  IsImage.map_nhdsWithin_eq (fun _ hx ↦ (e.injOn.eq_iff hx mem).not) mem
instance : (𝓝[≠] s).NeBot := by
  rw [← map_neBot_iff (chartAt ℂ s), (chartAt ℂ s).map_nhdsNE (mem_chart_source ℂ s)]
  infer_instance
instance (priority := low) : T1Space S := ChartedSpace.t1Space ℂ S
instance (priority := low) : LocallyPathConnectedSpace S :=
  ChartedSpace.locallyPathConnectedSpace ℂ S
instance (priority := low) : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
theorem contMDiffAt_iff_analyticAt : CMDiffAt ω f s ↔ ContinuousAt f s ∧
    AnalyticAt ℂ (chartAt ℂ (f s) ∘ f ∘ (chartAt ℂ s).symm) (chartAt ℂ s s) := by
  simp [contMDiffAt_iff, contDiffWithinAt_omega_iff_analyticWithinAt]
theorem MDifferentiable.contMDiff [IsManifold 𝓘(ℂ) ω S] [IsManifold 𝓘(ℂ) ω T] (hf : MDiff f) :
    CMDiff ω f := by
  refine contMDiff_iff.2 ⟨hf.continuous, fun x y ↦ ((mdifferentiable_iff.1 hf).2 x y).contDiffOn ?_⟩
  exact (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
    ((isOpen_extChartAt_source y).preimage hf.continuous)
theorem ContMDiffAt.nhds_le_map_of_frequently_ne (hf : CMDiffAt ω f s)
    (varies : ∃ᶠ x in 𝓝 s, f x ≠ f s) :
    𝓝 (f s) ≤ map f (𝓝 s) ∧ ∀ᶠ x in 𝓝[≠] s, f x ≠ f s := by
  obtain ⟨mem, mem'⟩ := And.intro (mem_chart_source ℂ s) (mem_chart_source ℂ (f s))
  obtain ⟨continuous, hG⟩ := contMDiffAt_iff_analyticAt.1 hf
  set e := chartAt ℂ s
  set e' := chartAt ℂ (f s)
  set G := e' ∘ f ∘ e.symm
  have centre : G (e s) = e' (f s) := by simp [G, mem]
  have eq : e'.symm ∘ G =ᶠ[𝓝 (e s)] f ∘ e.symm :=
    e.tendsto_symm mem (continuous (e'.eventually_left_inverse mem'))
  have chart : map e.symm (𝓝 (e s)) = 𝓝 s := e.symm_map_nhds_eq mem
  replace varies : ¬∀ᶠ u in 𝓝 (e s), G u = G (e s) := fun constant ↦ varies <| chart.ge <|
    (eq.and constant).mono fun u ⟨eq, same⟩ ↦ by simpa [same, centre, mem'] using eq.symm
  have isOpen : 𝓝 (G (e s)) ≤ map G (𝓝 (e s)) :=
    hG.eventually_constant_or_nhds_le_map_nhds.resolve_left varies
  have isolated : ∀ᶠ u in 𝓝[≠] (e s), G u ≠ G (e s) :=
    (hG.eventually_eq_or_eventually_ne analyticAt_const).resolve_left varies
  constructor
  · grw [← e'.symm_map_nhds_eq mem', ← centre, isOpen, map_map, map_congr eq, ← chart, map_map]
  · filter_upwards [(e.map_nhdsNE mem).le isolated,
      nhdsWithin_le_nhds (e.eventually_left_inverse mem)] with x off inverse same
    exact off (by simp [G, inverse, same, mem])
namespace ContMDiff
variable (hf : CMDiff ω f)
include hf
theorem eventually_ne [PreconnectedSpace S] (varies : ¬f.IsConst) (c : T) (s : S) :
    ∀ᶠ x in 𝓝[≠] s, f x ≠ c := by
  let A := closure {x | f x ≠ c}
  have isolated (z) (hz : z ∈ A) : ∀ᶠ x in 𝓝[≠] z, f x ≠ c := by
    obtain rfl | differs := eq_or_ne (f z) c
    · exact ((hf z).nhds_le_map_of_frequently_ne (mem_closure_iff_frequently.1 hz)).2
    · exact nhdsWithin_le_nhds ((hf z).continuousAt.eventually_ne differs)
  have isOpen : IsOpen A := isOpen_iff_mem_nhds.2 fun z hz ↦
    mem_of_superset (insert_mem_nhds_iff.2 (isolated z hz)) (insert_subset hz subset_closure)
  obtain ⟨z, differs⟩ : ∃ z, f z ≠ c := not_forall.1 (mt (.of_forall_eq c) varies)
  have whole : A = univ := IsClopen.eq_univ ⟨isClosed_closure, isOpen⟩ ⟨z, subset_closure differs⟩
  exact isolated s (whole.ge trivial)
theorem isOpenMap_of_eventually_ne (isolated : ∀ s, ∀ᶠ x in 𝓝[≠] s, f x ≠ f s) : IsOpenMap f :=
  .of_nhds_le fun s ↦ ((hf s).nhds_le_map_of_frequently_ne
    ((isolated s).frequently.filter_mono nhdsWithin_le_nhds)).1
theorem isOpenMap [PreconnectedSpace S] (varies : ¬f.IsConst) : IsOpenMap f :=
  hf.isOpenMap_of_eventually_ne fun s ↦ hf.eventually_ne varies _ s
theorem of_comp_right {G : T → E} (isOpenMap : IsOpenMap f) (comp : CMDiffAt ω (G ∘ f) s) :
    CMDiffAt ω G (f s) := by
  have onto : 𝓝 (f s) ≤ map f (𝓝 s) := isOpenMap.nhds_le s
  have continuous : ContinuousAt G (f s) := .mono_left (tendsto_map' comp.continuousAt) onto
  obtain ⟨mem, mem'⟩ := And.intro (mem_chart_source ℂ s) (mem_chart_source ℂ (f s))
  have hχ := (contMDiffAt_iff_analyticAt.1 (hf s)).2
  set e := chartAt ℂ s
  set e' := chartAt ℂ (f s)
  set χ := e' ∘ f ∘ e.symm
  let g := chartAt ℂ (G (f s)) ∘ G ∘ e'.symm
  have centre : χ (e s) = e' (f s) := by simp [χ, mem]
  have eq : e'.symm ∘ χ =ᶠ[𝓝 (e s)] f ∘ e.symm :=
    e.tendsto_symm mem ((hf s).continuousAt (e'.eventually_left_inverse mem'))
  have composite : AnalyticAt ℂ (g ∘ χ) (e s) :=
    (contMDiffAt_iff_analyticAt.1 comp).2.congr (eq.symm.fun_comp (chartAt ℂ (G (f s)) ∘ G))
  have isOpen : 𝓝 (χ (e s)) ≤ map χ (𝓝 (e s)) := by
    grw [centre, ← e'.map_nhds_eq mem', onto, ← e.symm_map_nhds_eq mem, map_map, map_map]
    rfl
  have analytic : AnalyticAt ℂ g (χ (e s)) := hχ.of_comp_of_nhds_le isOpen composite
  exact contMDiffAt_iff_analyticAt.2 ⟨continuous, by rwa [← centre]⟩
theorem of_comp_left {φ : E → S} (homeomorph : IsLocalHomeomorph f) (hφ : Continuous φ)
    (comp : CMDiff ω (f ∘ φ)) : CMDiff ω φ := fun x ↦ by
  obtain ⟨e, mem, rfl⟩ := homeomorph (φ x)
  have inverse : e.symm ∘ e =ᶠ[𝓝 (φ x)] id := e.eventually_left_inverse mem
  have holomorphic : CMDiffAt ω e.symm (e (φ x)) :=
    hf.of_comp_right homeomorph.isOpenMap (contMDiffAt_id.congr_of_eventuallyEq inverse)
  exact (holomorphic.comp x (comp x)).congr_of_eventuallyEq (.symm (hφ.continuousAt inverse))
variable (injective : f.Injective)
include injective
theorem isOpenEmbedding : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf.continuous injective <|
    hf.isOpenMap_of_eventually_ne fun _ ↦ eventually_mem_nhdsWithin.mono fun _ ↦ injective.ne
theorem exists_comp_eq {g : E → T} (hg : CMDiff ω g) (mem : ∀ x, g x ∈ range f) :
    ∃ φ : E → S, CMDiff ω φ ∧ ∀ x, f (φ x) = g x := by
  obtain ⟨φ, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 mem)
  have embedding := hf.isOpenEmbedding injective
  have continuous : Continuous φ := embedding.continuous_iff.2 hg.continuous
  exact ⟨φ, hf.of_comp_left embedding.isLocalHomeomorph continuous hg, fun _ ↦ rfl⟩
end ContMDiff
theorem ContMDiff.exists_differentiableOn_comp_eq {f g : S → ℂ} (hf : CMDiff ω f)
    (injective : f.Injective) (hg : CMDiff ω g) :
    ∃ G, DifferentiableOn ℂ G (range f) ∧ G ∘ f = g := by
  obtain ⟨G, rfl : G ∘ f = g⟩ := injective.surjective_comp_right g
  have holomorphic (s) : CMDiffAt ω G (f s) :=
    hf.of_comp_right (hf.isOpenEmbedding injective).isOpenMap (hg s)
  exact ⟨G, forall_mem_range.2 (holomorphic · |>.contDiffAt.analyticAt.differentiableWithinAt), rfl⟩
section Covering
variable {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] {Y : Set T}
structure IsHolomorphicCovering (p : D → T) (Y : Set T) : Prop where
  contMDiff : CMDiff ω p
  isCoveringMapOn : IsCoveringMapOn p Y
  range_eq : range p = Y
theorem Complex.isHolomorphicCovering_exp : IsHolomorphicCovering exp {0}ᶜ :=
  ⟨contDiff_exp.contMDiff, isCoveringMapOn_exp, range_exp⟩
namespace IsHolomorphicCovering
variable {p : D → T} (hp : IsHolomorphicCovering p Y)
include hp
theorem mem (z : D) : p z ∈ Y := hp.range_eq.le ⟨z, rfl⟩
theorem isLocalHomeomorph : IsLocalHomeomorph p := hp.isCoveringMapOn.isLocalHomeomorph hp.mem
theorem comp_homeomorph (e : E ≃ₜ D) (he : CMDiff ω e) : IsHolomorphicCovering (p ∘ e) Y :=
  ⟨hp.contMDiff.comp he, hp.isCoveringMapOn.comp_homeomorph e,
    (e.surjective.range_comp p).trans hp.range_eq⟩
omit [ChartedSpace ℂ E] in
theorem eq_of_apply_eq [T2Space D] [PreconnectedSpace E] {g g' : E → D} (hg : Continuous g)
    (hg' : Continuous g')
    (comp_eq : ∀ w, p (g w) = p (g' w)) {z : E} (eq : g z = g' z) (w : E) : g w = g' w :=
  congrFun ((T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocalHomeomorph.isLocallyInjective hg hg'
    (funext comp_eq) z eq) w
theorem exists_lift [SimplyConnectedSpace E] {f : E → T} (hf : CMDiff ω f) (mem : ∀ w, f w ∈ Y)
    {z : D} {w : E} (eq : p z = f w) :
    ∃ φ : E → D, CMDiff ω φ ∧ (∀ v, p (φ v) = f v) ∧ φ w = z := by
  obtain ⟨φ, ⟨through, rfl : p ∘ φ = f⟩, -⟩ :=
    hp.isCoveringMapOn.existsUnique_continuousMap_lifts ⟨f, hf.continuous⟩ eq mem
  exact ⟨φ, hp.contMDiff.of_comp_left hp.isLocalHomeomorph φ.continuous hf, fun _ ↦ rfl,
    through⟩
theorem exists_forall_apply_eq [SimplyConnectedSpace E] {f : E → T} (hf : CMDiff ω f)
    (mem : ∀ w, f w ∈ Y) : ∃ φ : E → D, CMDiff ω φ ∧ ∀ v, p (φ v) = f v :=
  have ⟨_, eq⟩ := hp.range_eq.ge (mem (Classical.arbitrary E))
  (hp.exists_lift hf mem eq).imp fun _ ↦ .imp_right And.left
theorem exists_leftInverse [T2Space D] [SimplyConnectedSpace D] {p' : D → T}
    (hp' : IsHolomorphicCovering p' Y) {z z' : D} (eq : p z = p' z') : ∃ φ ψ : D → D,
      CMDiff ω φ ∧ CMDiff ω ψ ∧ ψ.LeftInverse φ ∧ (∀ w, p (φ w) = p' w) ∧ φ z' = z := by
  obtain ⟨φ, hφ, lifts, rfl⟩ := hp.exists_lift hp'.contMDiff hp'.mem eq
  obtain ⟨ψ, hψ, lifts', back⟩ := hp'.exists_lift hp.contMDiff hp.mem eq.symm
  exact ⟨φ, ψ, hφ, hψ, hp'.eq_of_apply_eq (hψ.comp hφ).continuous continuous_id (by simp [*]) back,
    lifts, rfl⟩
end IsHolomorphicCovering
end Covering
variable [IsManifold 𝓘(ℂ) ω S]
section Atlas
variable {X : Type} [TopologicalSpace X]
theorem IsLocalHomeomorph.exists_isManifold {π : X → S} (hπ : IsLocalHomeomorph π) :
    ∃ _ : ChartedSpace ℂ X, IsManifold 𝓘(ℂ) ω X ∧ CMDiff ω π := by
  let e (x) := chartAt ℂ (π x)
  let ψ (x) := (hπ.localInverseAt x).symm.trans (e x)
  let _ : ChartedSpace ℂ X := ⟨range ψ, ψ, by simp [ψ, e], mem_range_self⟩
  have manifold : IsManifold 𝓘(ℂ) ω X := isManifold_of_contDiffOn _ _ _ <| by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    have change : ContDiffOn ℂ ω (e y ∘ (e x).symm) ((e x).symm.trans (e y)).source := by
      simpa using! contDiffOn_ext_coord_change (I := 𝓘(ℂ)) (π y) (π x)
    refine change.congr_mono ?_ ?_ <;>
      simp +contextual [ψ, subset_def, hπ.apply_localInverseAt_of_mem]
  refine ⟨_, manifold, fun x ↦ contMDiffAt_iff_target.2 ⟨hπ.continuous.continuousAt, ?_⟩⟩
  have chart : CMDiffAt ω (ψ x) x := contMDiffAt_extChartAt
  simpa only [ψ, OpenPartialHomeomorph.coe_trans, hπ.localInverseAt_symm] using! chart
end Atlas
section Local
variable {f : S → ℂ} {K : Set S}
theorem ContMDiff.eq_of_forall_norm_le [PreconnectedSpace S] (hf : CMDiff ω f)
    (le : ∀ x, ‖f x‖ ≤ ‖f s‖) (x : S) : f x = f s :=
  (hf.mdifferentiable (by simp)).mdifferentiableOn.eqOn_of_isPreconnected_of_isMaxOn_norm
    isPreconnected_univ isOpen_univ trivial (fun x _ ↦ le x) trivial
theorem ContMDiff.noncompactSpace [PreconnectedSpace S] (hf : CMDiff ω f)
    (varies : ¬f.IsConst) : NoncompactSpace S :=
  not_compactSpace_iff.1 fun _ ↦ varies (hf.mdifferentiable (by simp)).apply_eq_of_compactSpace
omit [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S] in
protected theorem IsCompact.frontier [R1Space S] (hK : IsCompact K) : IsCompact (frontier K) :=
  hK.closure.diff isOpen_interior
theorem norm_le_of_frontier [T2Space S] [PreconnectedSpace S] [NoncompactSpace S] (hK : IsCompact K)
    (hf : ∀ x ∈ K, CMDiffAt ω f x) {C : ℝ}
    (le : ∀ x ∈ frontier K, ‖f x‖ ≤ C) : ∀ x ∈ K, ‖f x‖ ≤ C := by
  intro x hx
  have continuous : ContinuousOn (norm ∘ f) K :=
    fun x hx ↦ (hf x hx).continuousAt.norm.continuousWithinAt
  obtain ⟨a, ha, max : IsMaxOn (norm ∘ f) K a⟩ := hK.exists_isMaxOn ⟨x, hx⟩ continuous
  let M := K ∩ (norm ∘ f) ⁻¹' {‖f a‖}
  have closed : IsClosed M :=
    continuous.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  obtain ⟨y, rim⟩ : (frontier M).Nonempty := nonempty_frontier_iff.2
    ⟨⟨a, ha, rfl⟩, mt (eq_univ_of_subset inter_subset_left) hK.ne_univ⟩
  obtain ⟨mem, eq : ‖f y‖ = ‖f a‖⟩ := closed.frontier_subset rim
  refine (max hx).trans (eq.ge.trans (le y ⟨subset_closure mem, fun inside ↦ rim.2 ?_⟩))
  rw [mem_interior_iff_mem_nhds] at inside ⊢
  have local_max : IsLocalMax (norm ∘ f) y :=
    eventually_of_mem inside fun z hz ↦ (max hz).trans eq.ge
  have holomorphic : ∀ᶠ z in 𝓝 y, MDiffAt f z :=
    eventually_of_mem inside fun z hz ↦ (hf z hz).mdifferentiableAt (by simp)
  filter_upwards [inside, norm_eventually_eq_of_mdifferentiableAt_of_isLocalMax holomorphic
    local_max] with z hz same
  exact ⟨hz, same.trans eq⟩
end Local
section Order
variable {p : S} {f g : S → ℂ} {K : Set S}
noncomputable def orderAt (f : S → ℂ) (s : S) : ℕ∞ :=
  analyticOrderAt (f ∘ (chartAt ℂ s).symm) (chartAt ℂ s s)
omit [IsManifold 𝓘(ℂ) ω S]
theorem orderAt_congr (eq : f =ᶠ[𝓝 s] g) : orderAt f s = orderAt g s :=
  analyticOrderAt_congr (eq.comp_tendsto ((chartAt ℂ s).tendsto_symm (mem_chart_source ℂ s)))
theorem orderAt_eq_top : orderAt f s = ⊤ ↔ f =ᶠ[𝓝 s] 0 :=
  analyticOrderAt_eq_top.trans ((chartAt ℂ s).eventually_nhds' (f · = 0) (mem_chart_source ℂ s))
theorem orderAt_of_ne_zero (ne : f s ≠ 0) : orderAt f s = 0 := by
  simp [orderAt, analyticOrderAt_eq_zero, ne]
theorem orderAt_chartAt_sub (hs : s ∈ (chartAt ℂ p).source) :
    orderAt (chartAt ℂ p · - chartAt ℂ p p) s = indicator {p} 1 s := by
  obtain rfl | ne := eq_or_ne s p
  · have coordinate : (chartAt ℂ s · - chartAt ℂ s s) ∘ (chartAt ℂ s).symm =ᶠ[𝓝 (chartAt ℂ s s)]
        (· - chartAt ℂ s s) :=
      ((chartAt ℂ s).eventually_right_inverse' hs).mono (by simp +contextual)
    simp [orderAt, analyticOrderAt_congr coordinate]
  · rw [indicator_of_notMem ne]
    exact orderAt_of_ne_zero (sub_ne_zero.2 ((chartAt ℂ p).injOn.ne hs (mem_chart_source ℂ p) ne))
namespace ContMDiffAt
variable (hf : CMDiffAt ω f s)
include hf
theorem analyticAt_comp_symm : AnalyticAt ℂ (f ∘ (chartAt ℂ s).symm) (chartAt ℂ s s) :=
  (contMDiffAt_iff_analyticAt.1 hf).2
theorem orderAt_eq_zero_iff : orderAt f s = 0 ↔ f s ≠ 0 := by
  simp [orderAt, hf.analyticAt_comp_symm.analyticOrderAt_eq_zero]
theorem eq_zero_iff_of_orderAt (order : orderAt f s = indicator {p} 1 s) : f s = 0 ↔ s = p := by
  simpa [order, not_iff_not] using hf.orderAt_eq_zero_iff.symm
theorem indicator_le_orderAt (zero : s = p → f p = 0) : indicator {p} 1 s ≤ orderAt f s := by
  obtain rfl | ne := eq_or_ne s p
  · simp [Order.one_le_iff_ne_zero, hf.orderAt_eq_zero_iff, zero]
  · simp [ne]
theorem orderAt_mul (hg : CMDiffAt ω g s) : orderAt (f * g) s = orderAt f s + orderAt g s :=
  analyticOrderAt_mul hf.analyticAt_comp_symm hg.analyticAt_comp_symm
theorem exists_div_eq_of_orderAt_le (hg : CMDiffAt ω g s) (le : orderAt g s ≤ orderAt f s) :
    ∃ k : S → ℂ, CMDiffAt ω k s ∧ f / g =ᶠ[𝓝[≠] s] k := by
  have mem := mem_chart_source ℂ s
  obtain ⟨hF, hG⟩ := And.intro hf.analyticAt_comp_symm hg.analyticAt_comp_symm
  set e := chartAt ℂ s
  replace le : meromorphicOrderAt (g ∘ e.symm) (e s) ≤ meromorphicOrderAt (f ∘ e.symm) (e s) := by
    rw [hF.meromorphicOrderAt_eq, hG.meromorphicOrderAt_eq]
    exact ENat.monotone_map_iff.2 Nat.mono_cast le
  have no_pole : 0 ≤ meromorphicOrderAt (f ∘ e.symm / g ∘ e.symm) (e s) := by
    grw [meromorphicOrderAt_div hF.meromorphicAt hG.meromorphicAt, sub_eq_add_neg, ← le]
    simp [← sub_eq_add_neg]
  obtain ⟨k, hk, eq⟩ :=
    (hF.meromorphicAt.div hG.meromorphicAt).meromorphicOrderAt_nonneg_iff.1 no_pole
  refine ⟨k ∘ e, hk.contDiffAt.comp_contMDiffAt contMDiffAt_extChartAt, ?_⟩
  filter_upwards [(e.map_nhdsNE mem).le eq,
    nhdsWithin_le_nhds (e.eventually_left_inverse mem)] with x eq inverse
  simpa [inverse] using eq
end ContMDiffAt
variable [IsManifold 𝓘(ℂ) ω S]
theorem exists_forall_eq_mul_of_orderAt_le (hf : ∀ s ∈ K, CMDiffAt ω f s)
    (hg : ∀ s ∈ K, CMDiffAt ω g s) (le : ∀ s ∈ K, orderAt g s ≤ orderAt f s) :
    ∃ k : S → ℂ, ∀ s ∈ K, CMDiffAt ω k s ∧ f s = g s * k s := by
  refine ⟨fun x ↦ limUnder (𝓝[≠] x) (f / g), fun s hs ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj, quotient⟩ := (hf s hs).exists_div_eq_of_orderAt_le (hg s hs) (le s hs)
    refine hj.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_setOfPred_eventually_nhdsWithin.mem_nhds quotient,
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hj] with x (near : f / g =ᶠ[𝓝[≠] x] j) hx
    exact (hx.continuousAt.continuousWithinAt.tendsto.congr' near.symm).limUnder_eq
  obtain zero | ne := eq_or_ne (g s) 0
  ·
    have f_zero : f s = 0 := by_contra fun ne ↦ by
      simpa [orderAt_of_ne_zero ne, (hg s hs).orderAt_eq_zero_iff, zero] using le s hs
    simp [f_zero, zero]
  ·
    have continuous : ContinuousAt (f / g) s := (hf s hs).continuousAt.div (hg s hs).continuousAt ne
    simp [continuous.continuousWithinAt.limUnder_eq, field]
theorem ContMDiff.exists_eq_mul (hg : CMDiff ω g) (zero : g p = 0) (hf : CMDiff ω f)
    (order : orderAt f = indicator {p} 1) : ∃ k : S → ℂ, CMDiff ω k ∧ ∀ x, g x = f x * k x := by
  have le (s) : orderAt f s ≤ orderAt g s := order ▸ (hg s).indicator_le_orderAt fun _ ↦ zero
  choose k hk eq using exists_forall_eq_mul_of_orderAt_le (K := univ)
    (fun s _ ↦ hg s) (fun s _ ↦ hf s) fun s _ ↦ le s
  exact ⟨k, (hk · trivial), (eq · trivial)⟩
end Order
end
