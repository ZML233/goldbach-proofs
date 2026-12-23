import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M093

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Complex.Variety.ProperImmersion
section
open Filter Module MvPolynomial Set Topology
open Function hiding eval
variable {A κ : Type} [Fintype κ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] {C : Set (κ → ℂ)} {n : ℕ} {x : κ → ℂ} {h : MvPolynomial κ ℂ}
theorem zeroLocus_subset_closure_coneOver_of_linear {ι L : Type} [Fintype ι] [Fintype L] {S : Set A}
    {η : A → ι → ℂ} (prime : (vanishingIdeal ℂ (coneOver η S)).IsPrime)
    (dense : zeroLocus ℂ (vanishingIdeal ℂ (coneOver η S)) ⊆ closure (coneOver η S))
    {θ : A → κ → ℂ} {g : A → L → ℂ} (ne : ∀ y ∈ S, g y ≠ 0)
    (linear : ∀ l i, ∃ α, ∀ y ∈ S, θ y i * g y l = α ⬝ᵥ η y) :
    zeroLocus ℂ (vanishingIdeal ℂ (coneOver θ S)) ⊆ closure (coneOver θ S) := by
  choose α expand using linear
  let F (l) := (Matrix.of (α l)).toMvPolynomial
  have value (l) (a : ℂ) {y} (hy : y ∈ S) : eval (a • η y) ∘ F l = (a * g y l) • θ y := by
    ext i
    simp [F, Matrix.toMvPolynomial_eval_eq_apply, Matrix.mulVec, ← expand l i y hy, mul_assoc,
      mul_comm (g y l)]
  let I (l) := vanishingIdeal ℂ ((eval · ∘ F l) '' coneOver η S)
  have common : Finset.univ.inf I ≤ vanishingIdeal ℂ (coneOver θ S) := by
    rintro Q hQ _ ⟨y, hy, t, ht, rfl⟩
    obtain ⟨l, ne : g y l ≠ 0⟩ := ne_iff.1 (ne y hy)
    rw [← div_mul_cancel₀ t ne, ← value l _ hy]
    exact Finset.inf_le (f := I) (Finset.mem_univ l) hQ _
      (mem_image_of_mem _ ⟨y, hy, _, div_ne_zero ht ne, rfl⟩)
  intro x hx
  obtain ⟨l, -, solves : x ∈ zeroLocus ℂ (I l)⟩ :=
    (RingHom.ker_isPrime (aeval x)).inf_le'.1 (common.trans hx)
  refine closure_minimal ?_ isClosed_closure (zeroLocus_image_subset_closure prime dense _ solves)
  rintro _ ⟨_, ⟨y, hy, a, -, rfl⟩, rfl⟩
  exact mem_of_eq_of_mem (value l a hy) <| map_mem_closure (f := (· • θ y)) (by fun_prop)
    (dense_compl_singleton 0 _) fun t ht ↦ ⟨y, hy, t, ht, rfl⟩
variable (C n) in
inductive Set.IsImmersed : Prop
  | intro {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → κ → ℂ) (U : Set E) (isOpen : IsOpen U) (isConnected : IsConnected U)
    (analytic : AnalyticOnNhd ℂ Φ U) (injective : ∀ w ∈ U, Injective (fderiv ℂ Φ w))
    (image_eq : Φ '' U = C) (finrank_eq : finrank ℂ E = n)
theorem isImmersed_coneOver {g : E → κ → ℂ} {U : Set E} (hU : IsOpen U) (connected : IsConnected U)
    (immersion : ∀ w ∈ U, IsProjectiveImmersionAt g w) :
    (coneOver g U).IsImmersed (finrank ℂ E + 1) := by
  let Φ (z : ℂ × E) := z.1 • g z.2
  have punctured : IsConnected {(0 : ℂ)}ᶜ := isConnected_compl_singleton_of_one_lt_rank (by simp) 0
  have image_eq : Φ '' ({0}ᶜ ×ˢ U) = coneOver g U :=
    Set.ext fun _ => ⟨fun ⟨z, hz, eq⟩ => ⟨_, hz.2, _, hz.1, eq.symm⟩,
      fun ⟨w, hw, s, hs, eq⟩ => ⟨(s, w), ⟨hs, hw⟩, eq.symm⟩⟩
  exact .intro Φ ({0}ᶜ ×ˢ U) (isOpen := isOpen_compl_singleton.prod hU)
    (isConnected := punctured.prod connected)
    (analytic := fun z hz => (immersion _ hz.2).analyticAt_smul _)
    (injective := fun z hz => (immersion _ hz.2).injective_fderiv_smul hz.1)
    image_eq (finrank_eq := by simp [add_comm])
theorem MvPolynomial.EtaleChart.nonempty_preimage_coords (c : EtaleChart (vanishingIdeal ℂ C)) :
    (c.φ.coords ⁻¹' C).Nonempty := by
  obtain ⟨v, hv, ne⟩ : ∃ v ∈ C, eval v (rename c.j c.Δ) ≠ 0 := by simpa using c.rename_notMem
  obtain ⟨z, rfl⟩ := c.range_eq.ge ⟨zeroLocus_vanishingIdeal_le C hv, ne⟩
  exact ⟨z, hv⟩
omit [FiniteDimensional ℂ E] in
theorem AnalyticOnNhd.isPrime_vanishingIdeal_image {Φ : E → κ → ℂ} {U : Set E}
    (hΦ : AnalyticOnNhd ℂ Φ U) (hU : IsOpen U) (connected : IsConnected U) :
    (vanishingIdeal ℂ (Φ '' U)).IsPrime := by
  obtain ⟨⟨w, hw⟩, connected⟩ := connected
  have analytic (F : MvPolynomial κ ℂ) : AnalyticOnNhd ℂ (fun v => eval (Φ v) F) U :=
    (AnalyticOnNhd.eval_mvPolynomial F).comp hΦ (mapsTo_univ _ _)
  refine ⟨(Ideal.ne_top_iff_one _).2 fun one => by simpa using one _ ⟨w, hw, rfl⟩, fun {F G} => ?_⟩
  simpa [EqOn] using SeveralVariables.eqOn_zero_or_eqOn_zero_of_mul_eqOn_zero hU connected
    (analytic F) (analytic G)
namespace Set.IsImmersed
variable (immersed : C.IsImmersed n)
include immersed
theorem isPrime_vanishingIdeal : (vanishingIdeal ℂ C).IsPrime := by
  obtain ⟨Φ, U, hU, connected, hΦ, -, rfl, -⟩ := immersed
  exact hΦ.isPrime_vanishingIdeal_image hU connected
theorem le_and_preimage_coords_mem_nhds (c : EtaleChart (vanishingIdeal ℂ C))
    {z : ComplexPoint ℂ c.B} (hz : c.φ.coords z ∈ C) :
    n ≤ c.d ∧ (c.d ≤ n → c.φ.coords ⁻¹' C ∈ 𝓝 z) := by
  obtain ⟨Φ, U, hU, -, hΦ, immersion, rfl, rfl⟩ := immersed
  obtain ⟨w, hw, centre⟩ := hz
  let σ := c.φ.coords ∘ c.domain.sheet z
  let ψ (v) := Φ v ∘ c.j
  have above : ψ w = c.domain z := congr($centre ∘ c.j)
  have mem : ∀ᶠ v in 𝓝 w, Φ v ∈ Φ '' U := (hU.eventually_mem hw).mono fun _ => mem_image_of_mem Φ
  have tendsto : Tendsto Φ (𝓝 w) (𝓝[zeroLocus ℂ (vanishingIdeal ℂ (Φ '' U))] c.φ.coords z) :=
    tendsto_nhdsWithin_iff.2
      ⟨centre ▸ (hΦ w hw).continuousAt, mem.mono fun _ hv => zeroLocus_vanishingIdeal_le _ hv⟩
  have factor : σ ∘ ψ =ᶠ[𝓝 w] Φ := tendsto.eventually (c.eventually_coords_sheet_eq z)
  have hψ : AnalyticAt ℂ ψ w := .pi fun i => analyticAt_pi_iff.1 (hΦ w hw) (c.j i)
  have hσ : AnalyticAt ℂ σ (ψ w) :=
    above ▸ .pi fun i => ComplexPoint.holomorphic_apply c.finiteEtale.etale _ _
  have chain : fderiv ℂ Φ w = fderiv ℂ σ (ψ w) ∘L fderiv ℂ ψ w := by
    rw [← factor.fderiv_eq, fderiv_comp w hσ.differentiableAt hψ.differentiableAt]
  have injective : Injective (fderiv ℂ ψ w) :=
    .of_comp (f := fderiv ℂ σ (ψ w)) (by simpa only [chain] using! immersion w hw)
  refine ⟨by simpa using LinearMap.finrank_le_finrank_of_injective injective, fun le => ?_⟩
  have isOpen : Filter.map ψ (𝓝 w) = 𝓝 (ψ w) := hψ.map_nhds_eq_of_injective injective (by simpa)
  have image_mem : ∀ᶠ ξ in 𝓝 (c.domain z), σ ξ ∈ Φ '' U := by
    rw [← above, ← isOpen]
    exact factor.symm.rw (fun _ u => u ∈ Φ '' U) mem
  exact c.domain.eventually_nhds_iff_eventually_sheet.2 image_mem
theorem le_pointDim {K : Type*} [Field K] [Algebra ℂ K] {w : κ → K}
    (le : RingHom.ker (aeval w) ≤ vanishingIdeal ℂ C) : n ≤ pointDim ℂ w := by
  have := immersed.isPrime_vanishingIdeal
  obtain ⟨c, -⟩ := exists_etaleChart this.one_notMem
  obtain ⟨z, hz⟩ := c.nonempty_preimage_coords
  exact (immersed.le_and_preimage_coords_mem_nhds c hz).1.trans (c.d_le_pointDim le)
variable {D : ℕ} (related : (vanishingIdeal ℂ C).ProjectsToDegree n D)
include related
theorem zeroLocus_subset_closure (closed : ∀ u ∈ closure C, eval u h ≠ 0 → u ∈ C)
    (hh : h ∉ vanishingIdeal ℂ C) : zeroLocus ℂ (vanishingIdeal ℂ C) ⊆ closure C := by
  have := immersed.isPrime_vanishingIdeal
  obtain ⟨c, unit⟩ := exists_etaleChart hh
  have := ComplexPoint.connectedSpace c.finiteEtale
  have isClosed : IsClosed (c.φ.coords ⁻¹' C) := isClosed_of_closure_subset fun z hz =>
    closed _ (c.isEmbedding.continuous.closure_preimage_subset C hz)
      ((c.φ.eval_coords z h).trans_ne (unit.map z).ne_zero)
  have le : c.d ≤ n := not_lt.1 fun lt => by
    obtain ⟨Q, ne, -, relation⟩ := related.exists_rename_mem c.j (by simpa)
    exact ne (c.eq_zero relation)
  have isOpen : IsOpen (c.φ.coords ⁻¹' C) :=
    isOpen_iff_mem_nhds.2 fun z hz => (immersed.le_and_preimage_coords_mem_nhds c hz).2 le
  have range_subset : range c.φ.coords ⊆ C :=
    preimage_eq_univ_iff.1 (IsClopen.eq_univ ⟨isClosed, isOpen⟩ c.nonempty_preimage_coords)
  exact (MvPolynomial.zeroLocus_subset_closure c.rename_notMem).trans
    (closure_mono (c.range_eq.ge.trans range_subset))
end Set.IsImmersed
variable {f : A → κ → ℂ} {S : Set A} {D : ℕ} (immersed : (coneOver f S).IsImmersed n)
  (related : (vanishingIdeal ℂ (coneOver f S)).ProjectsToDegree n D)
include immersed related
theorem Set.IsImmersed.isCutOutBy_forms :
    (vanishingIdeal ℂ (coneOver f S)).IsCutOutBy {F | ∃ d ≤ D, F.IsHomogeneous d} := by
  have := immersed.isPrime_vanishingIdeal
  obtain ⟨_, _, _, w, -, ker_eq⟩ := (vanishingIdeal ℂ (coneOver f S)).exists_ker_aeval_eq
  have n_le : n ≤ pointDim ℂ w := immersed.le_pointDim ker_eq.le
  intro x equations
  replace equations (P) := eval_eq_zero_of_mem_vanishingIdeal_coneOver (F := P) equations
  rw [← ker_eq] at related equations ⊢
  refine specializesOver_of_relations (fun _ _ y linear many => ?_)
    fun P root => equations P (root w rfl)
  obtain ⟨Q, Q_ne, hQ, root⟩ := related.exists_aeval_eq_zero linear (n_le.trans_lt many)
  exact ⟨Q, Q_ne, hQ.totalDegree_le, root⟩
theorem Set.IsImmersed.mem_coneOver_of_isSemiproperAt [TopologicalSpace A]
    (continuous : ContinuousOn f S) (ne : ∀ p ∈ S, f p ≠ 0)
    (proper : ∀ y, eval y h ≠ 0 → IsSemiproperAt f S y) (hh : h ∉ vanishingIdeal ℂ (coneOver f S))
    (at_x : IsSemiproperAt f S x) (mem : x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver f S))) :
    x ∈ coneOver f S :=
  at_x.mem_coneOver_of_mem_closure continuous ne <| immersed.zeroLocus_subset_closure related
    (fun y limit off => (proper y off).mem_coneOver_of_mem_closure continuous ne limit) hh mem
end

-- Lib.Complex.LocalEmbedding
alias Up0208_isImmersed_coneOver := isImmersed_coneOver
section
open Filter Set Topology
section
variable {X E κ : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ]
  {θ : X → κ → ℂ} {f : E → X} {Ω : Set E}
variable (θ f Ω) in
structure IsProjectivelyHolomorphicOn : Prop where
  continuousAt : ∀ z ∈ Ω, ContinuousAt f z
  exists_analyticAt : ∀ z ∈ Ω, ∃ g, AnalyticAt ℂ g z ∧ ∀ᶠ w in 𝓝 z, Proportional (θ (f w)) (g w)
theorem IsProjectivelyHolomorphicOn.analyticOnNhd_div (hf : IsProjectivelyHolomorphicOn θ f Ω) {c}
    (ne : ∀ z ∈ Ω, θ (f z) c ≠ 0) (i) : AnalyticOnNhd ℂ (fun w ↦ θ (f w) i / θ (f w) c) Ω := by
  intro z hz
  obtain ⟨g, analytic, near⟩ := hf.exists_analyticAt z hz
  have quotient : AnalyticAt ℂ (fun w ↦ g w i / g w c) z :=
    (analyticAt_pi_iff.1 analytic i).div (analyticAt_pi_iff.1 analytic c)
      (near.self_of_nhds.apply_ne_zero (ne z hz))
  exact quotient.congr (near.mono fun _ h ↦ h.div_eq i c)
end
namespace ChartedSet
variable {P E V κ : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype κ] {X S : Set P}
  {c : P → P → V} {θ : P → κ → ℂ} {p : P} {f : E → P} {Ω : Set E} {z : E}
  {w : κ → ℂ}
theorem Chart.isImmersed_coneOver {d : ℕ} (χ : Chart S c d) (hp : p ∈ S)
    (immersion : ∀ v ∈ χ.target, IsProjectiveImmersionAt (θ ∘ χ.point) v) :
    (coneOver θ S).IsImmersed (d + 1) := by
  simpa [← coneOver_image, χ.bijOn_point.image_eq] using Up0208_isImmersed_coneOver χ.isOpen_target
    (χ.convex_target.isConnected ⟨_, χ.coord_mem hp⟩) immersion
theorem IsHolomorphicMap.analyticOnNhd_pi (hf : IsHolomorphicMap X c f Ω)
    (hθ : ∀ i, IsHolomorphic X c (θ · i)) : AnalyticOnNhd ℂ (θ ∘ f) Ω :=
  .pi fun i ↦ (hθ i).analyticOnNhd_comp hf
variable (X c θ) in
structure IsLocalEmbedding : Prop where
  isHolomorphic : ∀ i, IsHolomorphic X c (θ · i)
  ne_zero : ∀ p ∈ X, θ p ≠ 0
  immersion : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → P} {Ω : Set E}
    {z v : E}, IsHolomorphicMap X c f Ω → z ∈ Ω →
      fderiv ℂ (θ ∘ f) z v ∈ ℂ ∙ θ (f z) → fderiv ℝ f z v = 0
namespace IsLocalEmbedding
theorem of_comp {π : E → P} {ψ : P → E} (hθ : ∀ i, IsHolomorphic X c (θ · i))
    (hψ : IsHolomorphic X c ψ) (hπ : ∀ p ∈ X, DifferentiableAt ℝ π (ψ p))
    (inverse : ∀ p ∈ X, π (ψ p) = p)
    (immersion : ∀ p ∈ X, IsProjectiveImmersionAt (θ ∘ π) (ψ p)) : IsLocalEmbedding X c θ where
  isHolomorphic := hθ
  ne_zero p hp := inverse p hp ▸ (immersion p hp).ne_zero
  immersion {_ _ _ f _ z v} hf hz stationary := by
    let g := ψ ∘ f
    have hg : DifferentiableAt ℂ g z := (hψ.analyticOnNhd_comp hf z hz).differentiableAt
    have factor : f =ᶠ[𝓝 z] π ∘ g :=
      (hf.eventually_mem z hz).mono fun _ mem ↦ (inverse _ mem).symm
    have at_z : IsProjectiveImmersionAt (θ ∘ π) (g z) := immersion _ (hf.mapsTo hz)
    rw [(factor.fun_comp θ).fderiv_eq, ← Function.comp_assoc,
      fderiv_comp z at_z.analyticAt.differentiableAt hg, factor.eq_of_nhds] at stationary
    rw [factor.fderiv_eq,
      ((hπ _ (hf.mapsTo hz)).hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)).fderiv]
    simp [at_z.eq_zero (fderiv ℂ g z v) stationary]
variable (h : IsLocalEmbedding X c θ)
include h
theorem isProjectiveImmersionAt {d : ℕ} (χ : Chart S c d) (subset : S ⊆ X) {v}
    (hv : v ∈ χ.target) : IsProjectiveImmersionAt (θ ∘ χ.point) v := by
  have hχ := χ.isHolomorphicMap_point.mono_right subset
  refine ⟨hχ.analyticOnNhd_pi h.isHolomorphic v hv, h.ne_zero _ (hχ.mapsTo hv),
    fun _ stationary ↦ (map_eq_zero_iff _ (χ.injective_fderiv_point hv)).1 ?_⟩
  exact h.immersion hχ hv stationary
variable [HasGlobalChart X c]
theorem exists_holomorphic_local_leftInverse (hp : p ∈ X) (hw : Proportional (θ p) w) :
    ∃ β : (κ → ℂ) → P, IsHolomorphicMap X c β {w} ∧
      ∀ᶠ x in 𝓝[X] p, ∀ w', Proportional (θ x) w' → β w' = x := by
  obtain ⟨d, ⟨χ⟩⟩ := HasGlobalChart.exists_globalChart X c
  have mem : χ.coord p ∈ χ.target := χ.coord_mem hp
  obtain ⟨ψ, -, analytic,
      inverse : ∀ᶠ v in 𝓝 (χ.coord p), ∀ w', Proportional (θ (χ.point v)) w' → ψ w' = v⟩ :=
    (h.isProjectiveImmersionAt χ subset_rfl mem).exists_analyticAt_local_leftInverse
  have above : Proportional (θ (χ.point (χ.coord p))) w := by rwa [χ.point_coord hp]
  have ψ_eq : ψ w = χ.coord p := inverse.self_of_nhds w above
  refine ⟨χ.point ∘ ψ, χ.isHolomorphicMap_point.comp (forall_eq.2 (analytic w above))
    (mapsTo_singleton.2 (ψ_eq ▸ mem)), ?_⟩
  filter_upwards [(χ.analyticOnNhd_coord.continuousOn p hp).eventually inverse,
    self_mem_nhdsWithin] with x inverse_x hx w' proportional
  have coord : ψ w' = χ.coord x := inverse_x w' (by rwa [χ.point_coord hx])
  rw [Function.comp_apply, coord, χ.point_coord hx]
theorem eventually_eq_of_proportional (hp : p ∈ X) :
    ∀ᶠ q in 𝓝[X] p ×ˢ 𝓝[X] p, Proportional (θ q.1) (θ q.2) → q.1 = q.2 := by
  obtain ⟨β, -, inverse⟩ := h.exists_holomorphic_local_leftInverse hp .rfl
  filter_upwards [inverse.prod_mk inverse] with q ⟨first, second⟩ proportional
  rw [← first _ proportional, second _ .rfl]
theorem isHolomorphicMap {f : E → X} (hf : IsProjectivelyHolomorphicOn (fun x : X ↦ θ x) f Ω) :
    IsHolomorphicMap X c (f ·) Ω := by
  refine .of_locally fun z hz ↦ ?_
  obtain ⟨g, hg, above⟩ := hf.exists_analyticAt z hz
  obtain ⟨β, hβ, inverse⟩ := h.exists_holomorphic_local_leftInverse (f z).2 above.self_of_nhds
  refine ⟨β ∘ g, hβ.comp (forall_eq.2 hg) (mapsTo_singleton.2 rfl), ?_⟩
  filter_upwards [hf.continuousAt z hz ((map_nhds_subtype_val (f z)).le inverse), above]
    with z' inverse using inverse _
variable {Γ : Type} [Group Γ] [MulAction Γ X]
theorem isUniformization [ContinuousConstSMul Γ X]
    (proper : ∀ w ∈ coneOver θ X, IsSemiproperAt θ X w)
    (fibres : ∀ x x' : X, Proportional (θ x) (θ x') ↔ ∃ γ : Γ, x' = γ • x)
    (free : ∀ (x : X) (γ : Γ), γ • x = x → γ = 1) :
    IsUniformization Γ fun x : X ↦ θ x := by
  have semiproper (x : X) : IsSemiproperAt (fun x : X ↦ θ x) univ (θ x) :=
    (IsInducing.subtypeVal.isSemiproperAt_comp_iff (by simp)).2 (proper _ ⟨x, x.2, .rfl⟩)
  have injective (x : X) :
      ∀ᶠ p : X × X in 𝓝 x ×ˢ 𝓝 x, Proportional (θ p.1) (θ p.2) → p.1 = p.2 := by
    simpa [← map_nhds_subtype_val, prod_map_map_eq, Subtype.ext_iff] using
      h.eventually_eq_of_proportional x.2
  exact .of_isSemiproperAt (continuous_pi fun i ↦ (h.isHolomorphic i).continuousOn.domRestrict)
    semiproper injective fibres free
variable (uniform : IsUniformization Γ fun x : X ↦ θ x)
include uniform
open Submodule in
theorem exists_lift (hΩ : IsOpen Ω) (convex : Convex ℝ Ω) {ρ : Type} {u : E → ρ → κ → ℂ}
    (analytic : ∀ l, AnalyticOnNhd ℂ (u · l) Ω)
    (maps : ∀ y ∈ Ω, ∃ w ∈ coneOver θ X, span ℂ (range (u y)) = ℂ ∙ w)
    (hz : z ∈ Ω) {p : X} (start : span ℂ (range (u z)) = ℂ ∙ θ p) :
    ∃ f, IsHolomorphicMap X c f Ω ∧ f z = p ∧ ∀ y ∈ Ω, span ℂ (range (u y)) = ℂ ∙ θ (f y) := by
  choose! w cone spans using maps
  have coordinates (y) (hy : y ∈ Ω) :
      ∃ g, AnalyticAt ℂ g y ∧ ∀ᶠ y' in 𝓝 y, Proportional (w y') (g y') := by
    obtain ⟨x, hx, above⟩ := cone y hy
    obtain ⟨l, ne⟩ : ∃ l, u y l ≠ 0 := by simpa [← spans y hy] using
      (span_singleton_eq_bot (R := ℂ)).not.2 (above.ne_zero (h.ne_zero _ hx))
    refine ⟨(u · l), analytic l y hy, ?_⟩
    filter_upwards [hΩ.mem_nhds hy, (analytic l y hy).continuousAt.eventually_ne ne] with y' hy' ne
    exact .of_mem_span ((spans y' hy').le (subset_span ⟨l, rfl⟩)) ne
  have continuous (y) (hy : y ∈ Ω) : ContinuousAt (projectiveClass ∘ w) y := by
    obtain ⟨g, hg, same⟩ := coordinates y hy
    refine (continuous_quot_mk.continuousAt.comp hg.continuousAt).congr ?_
    filter_upwards [same] with y' same using projectiveClass_eq_iff.2 same.symm
  obtain ⟨f, hf, lift : ∀ y ∈ Ω, Proportional (θ (f y)) (w y), through⟩ :=
    uniform.exists_continuousOn_lift convex (x := p)
      (continuousOn_of_forall_continuousAt continuous) (by simpa [coneOver] using cone)
      hz (proportional_iff_span_eq.2 (start.symm.trans (spans z hz)))
  have holomorphic : IsHolomorphicMap X c (f ·) Ω := by
    refine h.isHolomorphicMap ⟨fun y hy ↦ hf.continuousAt (hΩ.mem_nhds hy), fun y hy ↦ ?_⟩
    obtain ⟨g, hg, same⟩ := coordinates y hy
    refine ⟨g, hg, ?_⟩
    filter_upwards [hΩ.mem_nhds hy, same] with y' hy' using (lift y' hy').trans
  exact ⟨_, holomorphic, congr($through),
    fun y hy ↦ (spans y hy).trans (proportional_iff_span_eq.1 (lift y hy)).symm⟩
end IsLocalEmbedding
end ChartedSet
end

-- Lib.Optimal.Projective.CoordinateRing
section
open MvPolynomial Pointwise Set
theorem Proportional.eval_eq_zero_iff {κ : Type} {x y : κ → ℂ} (h : Proportional x y)
    {F : MvPolynomial κ ℂ} {k : ℕ} (hF : F.IsHomogeneous k) : eval x F = 0 ↔ eval y F = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  simp [hF.eval_smul, hs]
namespace QuasiProjectiveModel
variable {A : Type} {P : QuasiProjectiveModel A} {V W Y Z : Set A} {p : A}
theorem exists_coords_ne_zero (hp : p ∈ P.carrier) : ∃ i₀, P.coords p i₀ ≠ 0 :=
  Function.ne_iff.1 (P.ne_zero p hp)
variable {F : MvPolynomial P.κ ℂ} {𝒢 : Set (MvPolynomial P.κ ℂ)} {k : ℕ}
theorem eval_eq_zero_of_mem_ideal (hF : F ∈ P.ideal W) (hp : p ∈ W) : eval (P.coords p) F = 0 :=
  hF _ ⟨p, hp, .rfl⟩
theorem ideal_anti (hVW : V ⊆ W) : P.ideal W ≤ P.ideal V :=
  vanishingIdeal_anti_mono (coneOver_mono hVW)
theorem mem_ideal_iff : F ∈ P.ideal W ↔ ∀ p ∈ W, F ∈ P.ideal {p} :=
  ⟨fun hF _ hp => ideal_anti (singleton_subset_iff.2 hp) hF,
    fun hF x ⟨p, hp, above⟩ => hF p hp x ⟨p, rfl, above⟩⟩
theorem ideal_empty : P.ideal ∅ = ⊤ := by simp [ideal, coneOver, vanishingIdeal_empty]
theorem ideal_union : P.ideal (Y ∪ Z) = P.ideal Y ⊓ P.ideal Z := by
  ext
  simp [coneOver, or_and_right, exists_or, or_imp, forall_and]
theorem isPrime_ideal_singleton : (P.ideal {p}).IsPrime := by
  have line : P.cone {p} = (fun t : ℂ => t • P.coords p) '' {0}ᶜ := by
    ext
    simp [coneOver, Proportional, eq_comm]
  rw [ideal, line]
  exact AnalyticOnNhd.isPrime_vanishingIdeal_image (fun _ _ => by fun_prop) isOpen_compl_singleton
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0)
theorem subset_zeroSet_iff : W ⊆ P.zeroSet 𝒢 ↔ W ⊆ P.carrier ∧ ∀ F ∈ 𝒢, F ∈ P.ideal W := by
  grind [zeroSet, mem_ideal_iff (W := W)]
theorem mem_ideal_zeroSet (hF : F ∈ 𝒢) : F ∈ P.ideal (P.zeroSet 𝒢) :=
  (subset_zeroSet_iff.1 subset_rfl).2 F hF
theorem mem_zeroSet_singleton (hF : F.IsHomogeneous k) :
    p ∈ P.zeroSet {F} ↔ p ∈ P.carrier ∧ eval (P.coords p) F = 0 := by
  simp [zeroSet, hF.mem_vanishingIdeal_coneOver_iff, -mem_vanishingIdeal_iff]
theorem isClosed_zeroSet : P.IsClosed (P.zeroSet 𝒢) := ⟨𝒢, rfl⟩
theorem zeroSet_one : P.zeroSet {1} = ∅ := by
  simp [zeroSet, isPrime_ideal_singleton.one_notMem, -mem_vanishingIdeal_iff]
theorem zeroSet_eq : P.zeroSet 𝒢 = {p ∈ P.carrier | Ideal.span 𝒢 ≤ P.ideal {p}} :=
  sep_ext_iff.2 fun _ _ => Ideal.span_le.symm
theorem zeroSet_mul {ℋ} : P.zeroSet (𝒢 * ℋ) = P.zeroSet 𝒢 ∪ P.zeroSet ℋ := by
  simp only [zeroSet_eq, ← Ideal.span_mul_span, isPrime_ideal_singleton.mul_le, sep_or]
theorem zeroSet_prod {ι : Type} (I : Finset ι) (𝒢 : ι → Set (MvPolynomial P.κ ℂ)) :
    P.zeroSet (∏ i ∈ I, 𝒢 i) = ⋃ i ∈ I, P.zeroSet (𝒢 i) := by
  ext
  simp [zeroSet_eq, ← Ideal.prod_span, isPrime_ideal_singleton.prod_le]
theorem IsClosed.inter (hV : P.IsClosed V) (hW : P.IsClosed W) : P.IsClosed (V ∩ W) := by
  obtain ⟨𝒢, rfl⟩ := hV
  obtain ⟨ℋ, rfl⟩ := hW
  exact ⟨𝒢 ∪ ℋ, by grind [zeroSet]⟩
theorem IsClosed.subset (hV : P.IsClosed V) : V ⊆ P.carrier := by
  obtain ⟨𝒢, rfl⟩ := hV
  exact sep_subset _ _
theorem exists_homogeneousComponent (hp : p ∈ P.carrier) (notMem : p ∉ P.zeroSet 𝒢) :
    ∃ F ∈ 𝒢, ∃ k, homogeneousComponent k F ∈ P.ideal (P.zeroSet 𝒢) ∧
      eval (P.coords p) (homogeneousComponent k F) ≠ 0 := by
  obtain ⟨F, hF, fails⟩ := not_forall₂.1 (mt (And.intro hp) notMem)
  obtain ⟨k, ne⟩ : ∃ k, eval (P.coords p) (homogeneousComponent k F) ≠ 0 := by
    simpa using mem_vanishingIdeal_coneOver_iff.not.1 fails
  exact ⟨F, hF, k, homogeneousComponent_mem_vanishingIdeal_coneOver (mem_ideal_zeroSet hF) k, ne⟩
theorem IsClosed.mem_of_proportional_of_mem_zeroLocus (hW : P.IsClosed W) (hp : p ∈ P.carrier)
    {x : P.κ → ℂ} (above : Proportional (P.coords p) x) (zero : x ∈ zeroLocus ℂ (P.ideal W)) :
    p ∈ W := by
  obtain ⟨𝒢, rfl⟩ := hW
  by_contra notMem
  obtain ⟨F, -, k, mem, ne⟩ := exists_homogeneousComponent hp notMem
  exact ne ((above.eval_eq_zero_iff (homogeneousComponent_isHomogeneous k F)).2 (zero _ mem))
theorem IsClosed.mem_of_proportional {q : A} (hV : P.IsClosed V) (hp : p ∈ V) (hq : q ∈ P.carrier)
    (h : Proportional (P.coords p) (P.coords q)) : q ∈ V :=
  hV.mem_of_proportional_of_mem_zeroLocus hq .rfl fun _ hF => hF _ ⟨p, hp, h⟩
theorem isClosed_of_forall (subset : W ⊆ P.carrier)
    (mem : ∀ p ∈ P.carrier, P.coords p ∈ zeroLocus ℂ (P.ideal W) → p ∈ W) : P.IsClosed W := by
  refine ⟨P.ideal W, (subset_zeroSet_iff.2 ⟨subset, fun _ => id⟩).antisymm fun p hp => ?_⟩
  exact mem p hp.1 fun F hF => eval_eq_zero_of_mem_ideal (hp.2 F hF) rfl
theorem IsClosed.isZariskiOpenIn_cone (hW : P.IsClosed W) :
    (P.cone W).IsZariskiOpenIn (zeroLocus ℂ (P.ideal W)) :=
  P.locallyClosed.mono (zeroLocus_anti_mono (ideal_anti hW.subset)) (coneOver_mono hW.subset)
    fun _ ⟨⟨q, hq, above⟩, zero⟩ =>
      ⟨q, hW.mem_of_proportional_of_mem_zeroLocus hq above zero, above⟩
theorem exists_etaleChart {S} [prime : (vanishingIdeal ℂ S).IsPrime]
    (subset : S ⊆ P.cone P.carrier) :
    ∃ c : EtaleChart (vanishingIdeal ℂ S), (∀ z, c.φ.coords z ∈ P.cone P.carrier) ∧
      ∀ k, c.φ (X k) = 0 ∨ IsUnit (c.φ (X k)) := by
  classical
  obtain ⟨x, hx⟩ : S.Nonempty := by
    by_contra! rfl
    exact prime.ne_top vanishingIdeal_empty
  set I := vanishingIdeal ℂ S
  obtain ⟨g, g_ne : eval x g ≠ 0, mem_cone⟩ := P.locallyClosed x (subset hx)
  have g_notMem : g ∉ I := fun mem => g_ne (mem x hx)
  have notMem : g * ∏ k with X k ∉ I, X k ∉ I := by
    simpa [prime.mul_mem_iff_mem_or_mem, Ideal.IsPrime.prod_mem_iff] using g_notMem
  obtain ⟨c, unit⟩ := MvPolynomial.exists_etaleChart notMem
  obtain ⟨inside, units⟩ : IsUnit (c.φ g) ∧ ∀ k, X k ∉ I → IsUnit (c.φ (X k)) := by
    simpa [IsUnit.prod_iff] using unit
  have in_closure (z) : c.φ.coords z ∈ zeroLocus ℂ (vanishingIdeal ℂ (P.cone P.carrier)) :=
    zeroLocus_anti_mono (vanishingIdeal_anti_mono subset) (c.coords_mem_zeroLocus z)
  exact ⟨c,
    fun z => mem_cone _ (in_closure z) ((c.φ.eval_coords z g).trans_ne (inside.map z).ne_zero),
    fun k => (em (X k ∈ I)).imp (c.ker_eq.ge ·) (units k)⟩
theorem IsClosed.ideal_le_iff (hV : P.IsClosed V) (hW : P.IsClosed W) :
    P.ideal W ≤ P.ideal V ↔ V ⊆ W :=
  ⟨fun le _ hp => hW.mem_of_proportional_of_mem_zeroLocus (hV.subset hp) .rfl
    fun _ hF => eval_eq_zero_of_mem_ideal (le hF) hp, ideal_anti⟩
theorem injOn_ideal : InjOn P.ideal {W | P.IsClosed W} := fun _ hV _ hW eq =>
  ((IsClosed.ideal_le_iff hV hW).1 eq.ge).antisymm ((IsClosed.ideal_le_iff hW hV).1 eq.le)
theorem strictAntiOn_ideal : StrictAntiOn P.ideal {W | P.IsClosed W} :=
  AntitoneOn.strictAntiOn_of_injOn (fun _ _ _ _ => ideal_anti) injOn_ideal
theorem isSubvariety_iff : P.IsSubvariety W ↔ P.IsClosed W ∧ (P.ideal W).IsPrime := by
  constructor
  ·
    rintro ⟨closed, ⟨p, hp⟩, irreducible⟩
    have ne_top : P.ideal W ≠ ⊤ :=
      ne_top_of_le_ne_top isPrime_ideal_singleton.ne_top (ideal_anti (singleton_subset_iff.2 hp))
    refine ⟨closed, ne_top, fun {F G} vanish ↦ ?_⟩
    have cover : W ⊆ P.zeroSet {F} ∪ P.zeroSet {G} := by
      simpa [← zeroSet_mul, subset_zeroSet_iff, IsClosed.subset closed] using vanish
    simpa [subset_zeroSet_iff, IsClosed.subset closed, -mem_vanishingIdeal_iff]
      using irreducible _ _ isClosed_zeroSet isClosed_zeroSet cover
  ·
    rintro ⟨closed, prime⟩
    have nonempty : W.Nonempty := by
      by_contra! rfl
      exact prime.ne_top ideal_empty
    refine ⟨closed, nonempty, fun Y Z hY hZ cover ↦ ?_⟩
    rw [← closed.ideal_le_iff hY, ← closed.ideal_le_iff hZ, ← prime.inf_le, ← ideal_union]
    exact ideal_anti cover
theorem IsSubvariety.exists_mem_cone_forall_mem (hW : P.IsSubvariety W) (countable : 𝒢.Countable) :
    ∃ x ∈ P.cone W, ∀ F ∈ 𝒢, eval x F = 0 → F ∈ P.ideal W := by
  have prime := (isSubvariety_iff.1 hW).2
  obtain ⟨p, hp⟩ := hW.nonempty
  obtain ⟨g, ne, mem_cone⟩ := hW.isClosed.isZariskiOpenIn_cone _ ⟨p, hp, .rfl⟩
  have notMem : g ∉ P.ideal W := fun mem ↦ ne (eval_eq_zero_of_mem_ideal mem hp)
  obtain ⟨x, hx, general⟩ := exists_mem_zeroLocus_forall_mem (P.ideal W) (countable.insert g)
  exact ⟨x, mem_cone x hx (mt (general g (.inl rfl)) notMem), fun F hF => general F (.inr hF)⟩
variable (P) in
noncomputable def coneGenericPoint (W : Set A) :
    P.κ → AlgebraicClosure (FractionRing (MvPolynomial P.κ ℂ)) :=
  Classical.epsilon fun w => RingHom.ker (aeval w) = P.ideal W
namespace IsSubvariety
variable (hW : P.IsSubvariety W)
include hW
theorem ker_coneGenericPoint : RingHom.ker (aeval (P.coneGenericPoint W)) = P.ideal W :=
  have := (isSubvariety_iff.1 hW).2
  Classical.epsilon_spec <|
    ((algebraicIndependent_X_algebraicClosure P.κ ℂ).exists_ker_aeval_eq _).imp fun _ => And.left
theorem pointDim_lt {L : Type} [Field L] [Algebra ℂ L] {x : P.κ → L}
    (lt : P.ideal W < RingHom.ker (aeval x)) :
    pointDim ℂ x < pointDim ℂ (P.coneGenericPoint W) := by
  rw [← hW.ker_coneGenericPoint] at lt
  exact not_le.1 (mt (SpecializesOver.symm_of_pointDim_le lt.le) lt.not_ge)
theorem pointDim_pos : 0 < pointDim ℂ (P.coneGenericPoint W) := by
  obtain ⟨p, hp⟩ := hW.nonempty
  obtain ⟨i, ne⟩ := exists_coords_ne_zero (IsClosed.subset hW.isClosed hp)
  have fails : X i - C (P.coords p i) ∉ P.ideal W :=
    fun mem => by simpa [two_mul, ne] using mem _ ⟨p, hp, 2, two_ne_zero, rfl⟩
  have more : P.ideal W < RingHom.ker (aeval (P.coords p)) :=
    ⟨fun _ hF => eval_eq_zero_of_mem_ideal hF hp, fun le => fails (le (by simp))⟩
  exact (hW.pointDim_lt more).pos
theorem exists_hyperplane (hp : p ∈ W) (lt : 1 < pointDim ℂ (P.coneGenericPoint W)) :
    ∃ F, IsHomogeneous F 1 ∧ eval (P.coords p) F = 0 ∧ F ∉ P.ideal W := by
  obtain ⟨i, ne⟩ := exists_coords_ne_zero (IsClosed.subset hW.isClosed hp)
  rw [← hW.ker_coneGenericPoint]
  set x := P.coneGenericPoint W
  by_contra! vanish
  have multiple (j) : (P.coords p j / P.coords p i) • x i = x j := by
    simpa [sub_eq_zero, Algebra.smul_def] using vanish (C (P.coords p j / P.coords p i) * X i - X j)
      ((isHomogeneous_C_mul_X _ i).sub (isHomogeneous_X _ j)) (by simp [ne])
  have le : pointDim ℂ x ≤ pointDim ℂ ![x i] :=
    pointDim_le_of_mem_adjoin fun j => by
      simp [← multiple j, SMulMemClass.smul_mem, IntermediateField.mem_adjoin_of_mem]
  exact lt.not_ge (le.trans (pointDim_le_fintypeCard _))
end IsSubvariety
theorem strictMonoOn_pointDim :
    StrictMonoOn (fun W => pointDim ℂ (P.coneGenericPoint W)) {W | P.IsSubvariety W} := by
  intro W (hW : P.IsSubvariety W) Z (hZ : P.IsSubvariety Z) hWZ
  refine hZ.pointDim_lt ?_
  rw [hW.ker_coneGenericPoint]
  exact strictAntiOn_ideal hW.isClosed hZ.isClosed hWZ
variable (P) in
theorem isNoetherian : Zariski.IsNoetherian P.IsClosed P.carrier where
  subset _ := IsClosed.subset
  univ := ⟨∅, by simp [zeroSet]⟩
  empty := ⟨{1}, zeroSet_one.symm⟩
  union := by
    rintro _ _ ⟨𝒢, rfl⟩ ⟨ℋ, rfl⟩
    exact ⟨_, zeroSet_mul.symm⟩
  inter _ _ := IsClosed.inter
  isWF :=
    (strictAntiOn_iff_strictAnti.1 strictAntiOn_ideal).wellFoundedLT
  bddAbove _ := ⟨Fintype.card P.κ, Zariski.mem_upperBounds_chainLengths strictMonoOn_pointDim
    fun _ _ _ => pointDim_le_fintypeCard _⟩
theorem IsComponent.mem_minimalPrimes_of_isZariskiOpenIn (hY : P.IsComponent Y Z)
    (hZ : P.IsClosed Z) {𝔞 : Ideal (MvPolynomial P.κ ℂ)} (le : 𝔞 ≤ P.ideal Z)
    (locally : (P.cone Z).IsZariskiOpenIn (zeroLocus ℂ 𝔞)) : P.ideal Y ∈ 𝔞.minimalPrimes := by
  obtain ⟨p, hp⟩ := hY.isSubvariety.nonempty
  obtain ⟨h, ne, mem_cone⟩ := locally _ ⟨p, hY.subset hp, .rfl⟩
  obtain ⟨closed, Y_prime⟩ := isSubvariety_iff.1 hY.isSubvariety
  refine ⟨⟨Y_prime, le.trans (ideal_anti hY.subset)⟩, fun I ⟨prime, le_I⟩ I_le => ?_⟩
  have Z_le : P.ideal Z ≤ I := fun F hF => by
    have product : h * F ∈ vanishingIdeal ℂ (zeroLocus ℂ I) := fun x hx => by
      rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
      exact fun off => hF x (mem_cone x (zeroLocus_anti_mono le_I hx) off)
    rw [IsPrime.vanishingIdeal_zeroLocus] at product
    exact (prime.mem_or_mem product).resolve_left fun mem =>
      ne (eval_eq_zero_of_mem_ideal (I_le mem) hp)
  obtain ⟨W, subset, hW, W_le : P.ideal W ≤ I, -⟩ :=
    P.isNoetherian.exists_isSubvariety_of_prime (P.ideal · ≤ I)
      (by simp [ideal_empty, prime.ne_top]) (by simp [ideal_union, prime.inf_le]) hZ Z_le
  rwa [hY.eq_of_le ⟨hW, subset⟩ ((closed.ideal_le_iff hW.isClosed).1 (W_le.trans I_le))]
theorem IsSubvariety.pointDim_le_add_one (hW : P.IsSubvariety W) (hF : F.IsHomogeneous k)
    (hY : P.IsComponent Y (W ∩ P.zeroSet {F})) :
    pointDim ℂ (P.coneGenericPoint W) ≤ pointDim ℂ (P.coneGenericPoint Y) + 1 := by
  let 𝔞 := P.ideal W ⊔ .span {F}
  suffices P.ideal Y ∈ 𝔞.minimalPrimes from krull_principal_ideal (f := F) <| by
    rwa [hW.ker_coneGenericPoint, ker_coneGenericPoint hY.isSubvariety]
  have closed : P.IsClosed W := hW.isClosed
  set Z := W ∩ P.zeroSet {F}
  have le : 𝔞 ≤ P.ideal Z := sup_le (ideal_anti inter_subset_left)
    (Ideal.span_le.2 (subset_zeroSet_iff.1 inter_subset_right).2)
  have trace : P.cone W ∩ zeroLocus ℂ 𝔞 ⊆ P.cone Z := by
    rintro y ⟨⟨q, hq, above⟩, hy⟩
    have zero : eval (P.coords q) F = 0 :=
      (above.eval_eq_zero_iff hF).2 (hy F (Ideal.mem_sup_right (Ideal.mem_span_singleton_self F)))
    exact ⟨q, ⟨hq, (mem_zeroSet_singleton hF).2 ⟨closed.subset hq, zero⟩⟩, above⟩
  have locally : (P.cone Z).IsZariskiOpenIn (zeroLocus ℂ 𝔞) := closed.isZariskiOpenIn_cone.mono
    (zeroLocus_anti_mono le_sup_left) (coneOver_mono inter_subset_left) trace
  exact hY.mem_minimalPrimes_of_isZariskiOpenIn (closed.inter isClosed_zeroSet) le locally
theorem IsSubvariety.dim_add_one (hW : P.IsSubvariety W) :
    P.dim W + 1 = pointDim ℂ (P.coneGenericPoint W) := by
  refine (Zariski.dim_add_le_of_strictMonoOn (fun _ => pointDim_pos) strictMonoOn_pointDim
    hW).antisymm ?_
  induction dim_eq : P.dim W using Nat.strong_induction_on generalizing W with | _ n ih
  by_contra! large
  obtain ⟨p, hp⟩ := hW.nonempty
  obtain ⟨F, linear, root, notMem⟩ := hW.exists_hyperplane hp (by omega)
  have closed : P.IsClosed W := hW.isClosed
  obtain ⟨Y, hY, mem⟩ := P.isNoetherian.exists_isComponent_mem (closed.inter isClosed_zeroSet)
    ⟨hp, (mem_zeroSet_singleton linear).2 ⟨closed.subset hp, root⟩⟩
  have proper : ¬W ⊆ P.zeroSet {F} := fun le => notMem ((subset_zeroSet_iff.1 le).2 F rfl)
  have smaller : P.dim Y < n := dim_eq ▸ P.isNoetherian.dim_lt_dim hY.isSubvariety hW
    (hY.subset.trans_ssubset (inter_ssubset_left_iff.2 proper))
  linarith [hW.pointDim_le_add_one linear hY, ih _ smaller hY.isSubvariety rfl]
theorem IsSubvariety.coords_dependent_iff_dim_lt (hW : P.IsSubvariety W) {m : ℕ} :
    (∀ j : Fin (m + 1) → P.κ, ∃ Q ≠ 0, rename j Q ∈ P.ideal W) ↔ P.dim W < m := by
  rw [Nat.lt_iff_add_one_le, hW.dim_add_one, pointDim_le_iff_forall_not_algebraicIndependent]
  simp [algebraicIndependent_iff, ← hW.ker_coneGenericPoint, aeval_rename, and_comm]
theorem isHypersurface {H} (subset : H ⊆ P.carrier)
    (equation : ∀ p ∈ P.carrier, ∃ F G k l, IsHomogeneous F k ∧ IsHomogeneous G l ∧
      eval (P.coords p) G ≠ 0 ∧
        ∀ q ∈ P.carrier, eval (P.coords q) F = 0 ↔ q ∈ H ∨ eval (P.coords q) G = 0) :
    Zariski.IsHypersurface P.IsClosed H := by
  have closed : P.IsClosed H := P.isNoetherian.isClosed_of_forall_exists subset fun p hp off => by
    obtain ⟨F, G, k, l, hF, -, ne, iff⟩ := equation p hp
    exact ⟨P.zeroSet {F}, isClosed_zeroSet, by grind [mem_zeroSet_singleton hF]⟩
  refine ⟨closed, fun {W Y} (hW : P.IsSubvariety W) hY => ?_⟩
  obtain ⟨p, hp⟩ := hY.isSubvariety.nonempty
  obtain ⟨F, G, k, l, hF, hG, ne, iff⟩ := equation p (subset (hY.subset hp).2)
  have union : W ∩ P.zeroSet {F} = W ∩ H ∪ W ∩ P.zeroSet {G} := by
    grind [mem_zeroSet_singleton hF, mem_zeroSet_singleton hG]
  have component : P.IsComponent Y (W ∩ P.zeroSet {F}) := by
    rw [union]
    exact hY.union (hW.isClosed.inter closed) (hW.isClosed.inter isClosed_zeroSet)
      fun le => ne ((mem_zeroSet_singleton hG).1 (le hp).2).2
  linarith [hW.pointDim_le_add_one hF component, hW.dim_add_one,
    IsSubvariety.dim_add_one hY.isSubvariety]
theorem IsSubvariety.dim_lt_card (hW : P.IsSubvariety W) : P.dim W < Fintype.card P.κ :=
  hW.dim_add_one.trans_le (pointDim_le_fintypeCard _)
variable {G : Type} [Group G] [MulAction G A] {Γ : Subgroup G}
  (mapsTo : ∀ γ ∈ Γ, MapsTo (γ • ·) P.carrier P.carrier)
  (iff : ∀ p ∈ P.carrier, ∀ q ∈ P.carrier,
    Proportional (P.coords p) (P.coords q) ↔ ∃ γ ∈ Γ, q = γ • p)
  (subset : V ⊆ P.carrier)
include mapsTo iff subset
theorem cone_orbit : P.cone (Zariski.orbit Γ V) = P.cone V := by
  apply subset_antisymm
  · rintro x ⟨_, ⟨γ, hγ, p, hp, rfl⟩, above⟩
    have same := (iff p (subset hp) _ (mapsTo γ hγ (subset hp))).2 ⟨γ, hγ, rfl⟩
    exact ⟨p, hp, same.trans above⟩
  · exact coneOver_mono Zariski.subset_orbit
theorem isSubvariety_orbit {d D : ℕ}
    (closed : ∀ x ∈ zeroLocus ℂ (P.ideal V), x ∈ P.cone P.carrier → x ∈ P.cone V)
    (immersed : (P.cone V).IsImmersed (d + 1))
    (related : (P.ideal V).ProjectsToDegree (d + 1) D) :
    P.IsSubvariety (Zariski.orbit Γ V) ∧ P.dim (Zariski.orbit Γ V) = d := by
  set W := Zariski.orbit Γ V
  have cone_eq : P.cone W = P.cone V := cone_orbit mapsTo iff subset
  rw [ideal, ← cone_eq] at related
  rw [← cone_eq] at immersed
  have isClosed : P.IsClosed W := by
    refine isClosed_of_forall ?_ fun p hp zero => ?_
    · rintro _ ⟨γ, hγ, p, hp, rfl⟩
      exact mapsTo γ hγ (subset hp)
    rw [ideal, cone_eq] at zero
    obtain ⟨q, hq, same⟩ := closed _ zero ⟨p, hp, .rfl⟩
    obtain ⟨γ, hγ, eq⟩ := (iff q (subset hq) p hp).1 same
    exact ⟨γ, hγ, q, hq, eq.symm⟩
  have subvariety : P.IsSubvariety W :=
    isSubvariety_iff.2 ⟨isClosed, immersed.isPrime_vanishingIdeal⟩
  have upper : P.dim W < d + 1 := subvariety.coords_dependent_iff_dim_lt.1 fun j =>
    (related.exists_rename_mem j (by simp)).imp fun _ => .imp_right And.right
  have lower : d + 1 ≤ P.dim W + 1 :=
    (immersed.le_pointDim subvariety.ker_coneGenericPoint.le).trans subvariety.dim_add_one.ge
  exact ⟨subvariety, by omega⟩
end QuasiProjectiveModel
end

-- Lib.Optimal.Projective.Dimension
section
open MvPolynomial Set
namespace MvPolynomial
variable {κ : Type} {F : MvPolynomial κ ℂ} {δ δ' : ℕ}
theorem degreeLEOver_iff {K : Set ℂ} (zero : 0 ∈ K) :
    F.DegreeLEOver K δ ↔ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K := by
  grind [DegreeLEOver, mem_coeffs_iff]
theorem coeffs_subset_iff_mem_range (K : Subfield ℂ) :
    ↑F.coeffs ⊆ (K : Set ℂ) ↔ F ∈ (map (algebraMap K ℂ)).range := by
  simpa [Subfield.algebraMap_ofSubfield] using
    (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ)).symm
namespace DegreeLEOver
theorem mono {K K' : Set ℂ} (hF : F.DegreeLEOver K δ) (hK : K ⊆ K') (hδ : δ ≤ δ') :
    F.DegreeLEOver K' δ' :=
  ⟨hF.1.trans hδ, hF.2.trans hK⟩
end DegreeLEOver
end MvPolynomial
theorem specializesOver_iff_coeffs_subset {κ : Type} {K : Subfield ℂ} {x y : κ → ℂ} :
    SpecializesOver K x y ↔
      ∀ F : MvPolynomial κ ℂ, ↑F.coeffs ⊆ (K : Set ℂ) → eval x F = 0 → eval y F = 0 := by
  simp [SpecializesOver, coeffs_subset_iff_mem_range, aeval_def]
namespace QuasiProjectiveModel
variable {A : Type} {P : QuasiProjectiveModel A} {V W Z : Set A} {p q : A} {δ m ω : ℕ}
theorem imageCount_mono (subset : V ⊆ W) :
    P.imageCount V ≤ P.imageCount W := encard_le_encard (image_mono subset)
theorem imageCount_le_of_forall_card_le
    (cover : ∀ p ∈ V, ∃ q ∈ W, Proportional (P.coords p) (P.coords q))
    (card_le : ∀ T : Finset A, ↑T ⊆ W → T.card ≤ ω) : P.imageCount V ≤ ω := by
  have few : W.encard ≤ ω :=
    Cardinal.toENat_le_natCast.2 (Cardinal.mk_le_iff_forall_finset_subset_card_le.2 card_le)
  grw [← few, ← encard_image_le (ℂ ∙ P.coords ·)]
  refine encard_le_encard (image_subset_iff.2 fun p hp => ?_)
  obtain ⟨q, hq, same⟩ := cover p hp
  exact ⟨q, hq, proportional_iff_span_eq.1 same.symm⟩
variable (P) in
theorem zero_notMem_cone : 0 ∉ P.cone P.carrier :=
  fun ⟨p, hp, above⟩ => above.ne_zero (P.ne_zero p hp) rfl
section CutOut
variable {K : Set ℂ}
theorem IsCutOut.isClosed (hV : P.IsCutOut K δ V) : P.IsClosed V := hV.imp fun _ => And.right
theorem IsCutOut.mono {K' : Set ℂ} {δ' : ℕ} (hV : P.IsCutOut K δ V) (hK : K ⊆ K') (hδ : δ ≤ δ') :
    P.IsCutOut K' δ' V :=
  hV.imp fun _ h => ⟨fun F hF => (h.1 F hF).mono hK hδ, h.2⟩
theorem IsCutOut.inter (hV : P.IsCutOut K δ V) (hW : P.IsCutOut K δ W) :
    P.IsCutOut K δ (V ∩ W) := by
  obtain ⟨𝒢, h𝒢, rfl⟩ := hV
  obtain ⟨ℋ, hℋ, rfl⟩ := hW
  exact ⟨𝒢 ∪ ℋ, fun F hF => hF.elim (h𝒢 F) (hℋ F), by grind [zeroSet]⟩
variable (P) in
abbrev equations (K : Set ℂ) (δ : ℕ) (V : Set A) : Set (MvPolynomial P.κ ℂ) :=
  {F ∈ P.ideal V | F.DegreeLEOver K δ}
theorem isCutOut_of_forall_eval_eq_zero_imp_mem (subset : V ⊆ P.carrier)
    (mem : ∀ p ∈ P.carrier, (∀ F ∈ P.equations K δ V, eval (P.coords p) F = 0) → p ∈ V) :
    P.IsCutOut K δ V := by
  refine ⟨P.equations K δ V, fun _ => And.right, ?_⟩
  refine (subset_zeroSet_iff.2 ⟨subset, fun _ => And.left⟩).antisymm fun p ⟨hp, zero⟩ => ?_
  exact mem p hp fun F hF => eval_eq_zero_of_mem_ideal (zero F hF) rfl
theorem isCutOut_iff : P.IsCutOut K δ V ↔ V ⊆ P.carrier ∧ ∀ p ∈ P.carrier, p ∉ V →
    ∃ k ≤ δ, ∃ F, IsHomogeneous F k ∧ ↑F.coeffs ⊆ K ∧
      (∀ q ∈ V, eval (P.coords q) F = 0) ∧ eval (P.coords p) F ≠ 0 := by
  constructor
  ·
    rintro ⟨𝒢, bound, rfl⟩
    refine ⟨sep_subset .., fun p hp notMem => ?_⟩
    obtain ⟨F, hF, k, mem, ne⟩ := exists_homogeneousComponent hp notMem
    obtain ⟨degree_le, coeff_mem⟩ := bound F hF
    have le : k ≤ δ :=
      not_lt.1 fun lt => ne (by simp [homogeneousComponent_eq_zero k F (degree_le.trans_lt lt)])
    have coeffs : (homogeneousComponent k F).coeffs ⊆ F.coeffs := by
      grind [mem_coeffs_iff, coeff_homogeneousComponent]
    exact ⟨k, le, _, homogeneousComponent_isHomogeneous k F, .trans coeffs coeff_mem,
      fun _ => eval_eq_zero_of_mem_ideal mem, ne⟩
  · rintro ⟨subset, separate⟩
    refine isCutOut_of_forall_eval_eq_zero_imp_mem subset fun p hp zero => by_contra fun off => ?_
    obtain ⟨k, le, F, form, coeffs, vanish, ne⟩ := separate p hp off
    exact ne (zero F
      ⟨form.mem_vanishingIdeal_coneOver_iff.2 vanish, form.totalDegree_le.trans le, coeffs⟩)
theorem IsCutOut.mem_of_forall_eval_eq_zero (hV : P.IsCutOut K δ V) (hp : p ∈ P.carrier)
    {x : P.κ → ℂ} (above : Proportional (P.coords p) x)
    (zero : ∀ F ∈ P.equations K δ V, eval x F = 0) :
    p ∈ V := by
  by_contra notMem
  obtain ⟨k, le, F, form, coeffs, vanish, ne⟩ := (isCutOut_iff.1 hV).2 p hp notMem
  exact ne <| (above.eval_eq_zero_iff form).2 <| zero F
    ⟨form.mem_vanishingIdeal_coneOver_iff.2 vanish, form.totalDegree_le.trans le, coeffs⟩
theorem IsCutOut.cone_eq (hV : P.IsCutOut K δ V) :
    P.cone V = {x ∈ P.cone P.carrier | ∀ F ∈ P.equations K δ V, eval x F = 0} := by
  apply subset_antisymm
  · exact fun x hx => ⟨coneOver_mono hV.isClosed.subset hx, fun F hF => hF.1 x hx⟩
  · rintro x ⟨⟨p, hp, above⟩, zero⟩
    exact ⟨p, hV.mem_of_forall_eval_eq_zero hp above zero, above⟩
theorem isCutOut_carrier : P.IsCutOut K δ P.carrier := ⟨∅, nofun, by simp [zeroSet]⟩
theorem isCutOut_empty (one : 1 ∈ K) : P.IsCutOut K δ ∅ :=
  ⟨{1}, by simpa [DegreeLEOver, coeffs_one_of_nontrivial], zeroSet_one.symm⟩
theorem exists_isCutOut_zeroSet {𝒢 : Set (MvPolynomial P.κ ℂ)}
    (coeff_mem : ∀ F ∈ 𝒢, ↑F.coeffs ⊆ K) :
    ∃ δ, ∃ T : Finset ℂ, ↑T ⊆ K ∧ P.IsCutOut T δ (P.zeroSet 𝒢) := by
  classical
  obtain ⟨ℱ, subset, span_eq : Ideal.span 𝒢 = Ideal.span ℱ⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset 𝒢).mp (IsNoetherian.noetherian (Ideal.span 𝒢))
  refine ⟨ℱ.sup totalDegree,
    ℱ.biUnion coeffs, by simpa using fun F hF => coeff_mem F (subset hF), ℱ,
    fun F hF => ⟨Finset.le_sup hF, Finset.subset_biUnion_of_mem coeffs hF⟩, ?_⟩
  rw [zeroSet_eq, span_eq, zeroSet_eq]
end CutOut
theorem IsClosed.exists_isCutOut (hV : P.IsClosed V) : ∃ δ, P.IsCutOut univ δ V := by
  obtain ⟨𝒢, rfl⟩ := hV
  obtain ⟨δ, T, subset, cut⟩ := P.exists_isCutOut_zeroSet (𝒢 := 𝒢) fun _ _ => subset_univ _
  exact ⟨δ, cut.mono subset le_rfl⟩
theorem IsCutOut.preimage {B ι : Type} {Q : QuasiProjectiveModel B} {f : B → A}
    (ℓ : (Q.κ → ℂ) →ₗ[ℂ] ι → ℂ) (maps : MapsTo f Q.carrier P.carrier)
    (refines : RefinesCoords Q.carrier (fun q => ℓ (Q.coords q)) fun q => P.coords (f q))
    (hV : P.IsCutOut univ δ V) : Q.IsCutOut univ δ (Q.carrier ∩ f ⁻¹' V) := by
  classical
  refine isCutOut_iff.2 ⟨inter_subset_left, fun q hq notMem => ?_⟩
  obtain ⟨j, ne, multiple⟩ := refines q hq
  obtain ⟨k, le, F, form, -, vanish, off⟩ := (isCutOut_iff.1 hV).2 _ (maps hq) (notMem ⟨hq, ·⟩)
  let F' : MvPolynomial Q.κ ℂ := aeval (ℓ.toMatrix'.toMvPolynomial ∘ j) F
  have form' : F'.IsHomogeneous (1 * k) :=
    form.aeval _ fun _ => Matrix.toMvPolynomial_isHomogeneous ..
  have value (y) : eval y F' = eval (ℓ y ∘ j) F := by
    rw [eval_aeval_eq_aeval_eval]
    simp [Matrix.toMvPolynomial_eval_eq_apply, Function.comp_def]
  refine ⟨_, by omega, F', form', subset_univ _, fun w ⟨hw, mem⟩ => ?_, ?_⟩
  · obtain ⟨t, eq⟩ := Submodule.mem_span_singleton.1 (multiple w hw)
    simp [value, ← eq, form.eval_smul, vanish _ mem]
  · rwa [value, Ne, ← (Proportional.of_mem_span (multiple q hq) ne).eval_eq_zero_iff form]
variable {K : Subfield ℂ} {x : P.κ → ℂ}
variable (P) in
structure IsGenericPoint (K : Subfield ℂ) (W : Set A) (p : A) (x : P.κ → ℂ) : Prop where
  isSubvariety : P.IsSubvariety W
  mem : p ∈ W
  above : Proportional (P.coords p) x
  specializes : ∀ y ∈ P.cone W, SpecializesOver K x y
theorem IsGenericPoint.mem_carrier (generic : P.IsGenericPoint K W p x) : p ∈ P.carrier :=
  generic.isSubvariety.isClosed.subset generic.mem
theorem IsGenericPoint.restrictScalars {L : IntermediateField K ℂ}
    (generic : P.IsGenericPoint L.toSubfield W p x) : P.IsGenericPoint K W p x :=
  { generic with specializes y hy := .restrictScalars (R := L) K (generic.specializes y hy) }
theorem IsGenericPoint.subset_zeroSet (generic : P.IsGenericPoint K W p x) {𝒢}
    (equations : ∀ F ∈ 𝒢, ↑F.coeffs ⊆ (K : Set ℂ) ∧ eval x F = 0) : W ⊆ P.zeroSet 𝒢 :=
  subset_zeroSet_iff.2 ⟨generic.isSubvariety.isClosed.subset, fun F hF y hy =>
    (equations F hF).elim (specializesOver_iff_coeffs_subset.1 (generic.specializes y hy) F)⟩
theorem IsGenericPoint.subset_of_isCutOut_of_mem (generic : P.IsGenericPoint K W p x)
    (hV : P.IsCutOut K δ V) (hp : p ∈ V) : W ⊆ V := by
  obtain ⟨𝒢, bound, rfl⟩ := hV
  exact generic.subset_zeroSet
    fun F hF => ⟨(bound F hF).2, mem_ideal_zeroSet hF x ⟨p, hp, generic.above⟩⟩
theorem IsSubvariety.exists_isGenericPoint_forall_subset (hW : P.IsSubvariety W) (K : Subfield ℂ)
    [Countable K] {𝒮 : Set (Set A)} (countable : 𝒮.Countable) (closed : ∀ S ∈ 𝒮, P.IsClosed S) :
    ∃ p x, P.IsGenericPoint K W p x ∧ ∀ S ∈ 𝒮, p ∈ S → W ⊆ S := by
  have equation (S) (hS : S ∈ 𝒮) (proper : ¬W ⊆ S) : ∃ F ∈ P.ideal S, F ∉ P.ideal W :=
    not_subset.1 (mt (IsClosed.ideal_le_iff hW.isClosed (closed S hS)).1 proper)
  choose! F mem outside using equation
  obtain ⟨x, ⟨p, hp, above⟩, generic⟩ : ∃ x ∈ P.cone W,
      ∀ G ∈ range (map (algebraMap K ℂ)) ∪ F '' 𝒮, eval x G = 0 → G ∈ P.ideal W :=
    hW.exists_mem_cone_forall_mem ((countable_range _).union (countable.image F))
  have specializes (y) (hy : y ∈ P.cone W) : SpecializesOver K x y := fun G => by
    simpa [aeval_def] using fun zero => generic (G.map (algebraMap K ℂ)) (by simp) zero y hy
  refine ⟨p, x, ⟨hW, hp, above, specializes⟩, fun S hS in_S => by_contra fun proper => ?_⟩
  exact outside S hS proper (generic _ (by grind) (mem S hS proper x ⟨p, in_S, above⟩))
theorem IsSubvariety.exists_isGenericPoint (hW : P.IsSubvariety W) (K : Subfield ℂ) [Countable K] :
    ∃ p x, P.IsGenericPoint K W p x := by
  simpa using hW.exists_isGenericPoint_forall_subset K countable_empty nofun
end QuasiProjectiveModel
end

-- Lib.Optimal.Projective.Analytic
section
open ChartedSet MvPolynomial Set Topology
section
namespace PeriodDomain
end PeriodDomain
open PeriodDomain
variable {𝔤 : LieBasis} {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {X : Set A}
  {𝒳 : PeriodDomain 𝔤 X}
variable (𝒳) in
def PeriodDomain.IsAnalytic (Z : Set A) : Prop :=
  ∃ (ι : Type) (g : ι → A → ℂ),
    (∀ i, IsHolomorphic X 𝒳.coord (g i)) ∧ ∀ z ∈ X, z ∈ Z ↔ ∀ i, g i z = 0
theorem PeriodDomain.IsAnalytic.mem_of_mem_closure {Z y} (hZ : 𝒳.IsAnalytic Z) (subset : Z ⊆ X) (hy : y ∈ X)
    (mem : y ∈ closure Z) : y ∈ Z := by
  have := 𝒳.hasGlobalChart
  obtain ⟨_, g, hg, mem_iff⟩ := hZ
  refine (mem_iff y hy).2 fun i ↦ ?_
  have continuous : ContinuousWithinAt (g i) Z y := ((hg i).continuousOn y hy).mono subset
  exact continuous.eq_const_of_mem_closure mem fun z hz ↦ (mem_iff z (subset hz)).1 hz i
theorem PeriodDomain.IsAnalytic.isClosed {Z} (hZ : 𝒳.IsAnalytic Z) (subset : Z ⊆ X) (closed : IsClosed X) :
    IsClosed Z :=
  isClosed_of_closure_subset fun _ hy ↦
    hZ.mem_of_mem_closure subset (closure_minimal subset closed hy) hy
theorem PeriodDomain.IsAnalytic.mem_of_eventually_mem {Z} (hZ : 𝒳.IsAnalytic Z) {f : ℝ → A}
    (hf : ∀ t, AnalyticAt ℝ f t) (mem : ∀ t, f t ∈ X) (near : ∀ᶠ t in 𝓝 0, f t ∈ Z) (t) :
    f t ∈ Z := by
  obtain ⟨_, g, hg, mem_iff⟩ := hZ
  obtain ⟨_, ⟨χ⟩⟩ := 𝒳.hasGlobalChart
  refine (mem_iff _ (mem t)).2 fun i ↦ ?_
  have analytic : AnalyticOnNhd ℝ (g i ∘ f) univ := analyticOn_univ.1 <|
    (χ.analyticOn (hg i)).comp (fun s _ ↦ (hf s).analyticWithinAt) fun s _ ↦ mem s
  have zero : g i ∘ f =ᶠ[𝓝 0] 0 := near.mono fun s hs ↦ (mem_iff _ (mem s)).1 hs i
  exact congrFun (analytic.eq_of_eventuallyEq analyticOnNhd_const zero) t
theorem PeriodDomain.IsStable.isAnalytic_slice {U o} (hU : 𝒳.IsStable U o) : 𝒳.IsAnalytic (𝒳.slice U o) := by
  refine ⟨U.complexSpan.dualAnnihilator, fun φ ↦ φ.1 ∘ 𝒳.coord o,
    fun φ ↦ (𝒳.isHolomorphic_coord hU.mem).linear_comp φ.1, fun z hz ↦ ?_⟩
  rw [hU.mem_slice_iff, and_iff_right hz, ← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  exact Subtype.forall'
theorem QuasiProjectiveModel.IsClosed.isAnalytic_preimage {Q : QuasiProjectiveModel A} {V}
    (hV : Q.IsClosed V) {σ : ℂ ≃+* ℂ} {f : A → Q.κ → ℂ}
    (hf : ∀ i, IsHolomorphic X 𝒳.coord (f · i)) {p : A → A} (mem : MapsTo p X Q.carrier)
    (same : ∀ z ∈ X, Proportional (σ ∘ f z) (Q.coords (p z))) :
    𝒳.IsAnalytic (p ⁻¹' V) := by
  refine ⟨(Q.ideal V).comap (map (σ : ℂ →+* ℂ)), fun G z ↦ eval (f z) G,
    fun G ↦ isHolomorphic_eval hf _, fun z hz ↦ ⟨fun image G ↦ ?_, fun zero ↦ ?_⟩⟩
  · exact (eval_comp_map_eq_zero_iff σ).1 (G.2 _ ⟨p z, image, (same z hz).symm⟩)
  · refine hV.mem_of_proportional_of_mem_zeroLocus (mem hz) (same z hz).symm fun F hF ↦ ?_
    obtain ⟨G, rfl⟩ := map_surjective (σ : ℂ →+* ℂ) σ.surjective F
    exact (eval_comp_map_eq_zero_iff σ).2 (zero ⟨G, hF⟩)
end
end

-- Lib.Theta.LineBundle.Image
alias Up0706_isImmersed_coneOver := isImmersed_coneOver
alias Up0706_projectsToDegree_coneOver := projectsToDegree_coneOver
section
open Filter Matrix MvPolynomial Set Heisenberg
noncomputable section
theorem Heisenberg.IsAmpleFamily.mem_coneOver_of_mem_closure {μ κ : Type} [Fintype μ]
    [DecidableEq μ] {E j χ} {g : (μ → ℝ) → κ → ℂ} (hg : IsAmpleFamily j E g χ)
    {y : κ → ℂ} (ne : y ≠ 0) (mem : y ∈ closure (coneOver g univ)) :
    y ∈ coneOver g univ := by
  refine IsSemiproperAt.mem_coneOver_of_mem_closure
    ⟨ne, Icc 0 1, subset_univ _, isCompact_Icc, .of_forall fun _ x _ _ => ?_⟩
    hg.continuous.continuousOn (fun x _ => hg.ne_zero x) mem
  have period : x - Int.fract ∘ x ∈ intVectors μ := ⟨(⌊x ·⌋), funext (by simp)⟩
  exact ⟨Int.fract ∘ x, ⟨fun s => Int.fract_nonneg _, fun s => (Int.fract_lt_one _).le⟩,
    hg.proportional_of_sub_mem period⟩
namespace SiegelSpace
def thetaRelationDegree (ι : Type) [Fintype ι] (N : ℕ) : ℕ :=
  (Fintype.card ι + 1).factorial * (N ^ 2) ^ Fintype.card ι
variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) {N : ℕ} [NeZero N]
  (even : Even N)
include even
theorem isAmpleFamily_thetaBasis :
    IsAmpleFamily τ.complexStructure (N ^ 2 • -J ι ℤ) (τ.thetaBasis N) :=
  ⟨τ.isRiemannForm_neg_J.nsmul (NeZero.ne _), thetaBasis_mem_thetaFunctions even,
    fun _ => τ.unitaryThetaVector_ne_zero even _⟩
theorem projectsToDegree_coneOver :
    (vanishingIdeal ℂ (coneOver (τ.thetaBasis N) univ)).ProjectsToDegree (Fintype.card ι + 1)
      (thetaRelationDegree ι N) := by
  set D := thetaRelationDegree ι N
  have : NeZero D := ⟨by simp [D, thetaRelationDegree, NeZero.ne, Nat.factorial_ne_zero]⟩
  let L := LinearMap.pi fun x => (aeval (R := ℂ) (τ.thetaBasis N x)).toLinearMap
  have maps_to : (homogeneousSubmodule _ ℂ D).map L ≤ τ.thetaSpace (D * N ^ 2) := by
    rintro _ ⟨Q, hQ, rfl⟩
    simpa only [thetaSpace, mul_smul, one_pow] using!
      eval_mem_thetaFunctions (thetaBasis_mem_thetaFunctions even) hQ
  have rank_le : Module.rank ℂ ((homogeneousSubmodule _ ℂ D).map L) ≤
      ((N ^ 2) ^ Fintype.card ι * (D + 1) ^ Fintype.card ι : ℕ) := by
    grw [Submodule.rank_mono maps_to, τ.rank_thetaSpace_le, ← D.le_add_right 1, mul_pow, mul_comm]
  exact Up0706_projectsToDegree_coneOver L le_rfl rank_le fun Q _ zero x _ => congrFun zero x
theorem isImmersed_coneOver : (coneOver (τ.thetaBasis N) univ).IsImmersed (Fintype.card ι + 1) := by
  let θ (z) (c : ThetaChar ι N) := τ.theta c.toReal z
  have same (x) : Proportional (θ (τ.periodMap x)) (τ.unitaryThetaVector N x) :=
    ⟨_, τ.unitaryFactor_ne_zero _, funext fun _ => mul_comm ..⟩
  have onto : Function.Surjective fun x => τ.periodMap (N • x) :=
    τ.periodMap.surjective.comp (nsmul_surjective N)
  have cones : coneOver (τ.thetaBasis N) univ = coneOver θ univ := Set.ext fun y => by
    simp only [coneOver, mem_ofPred, onto.exists, mem_univ, true_and]
    exact exists_congr fun x => ⟨(same _).trans, (same _).symm.trans⟩
  have immersion (x) : IsProjectiveImmersionAt θ (τ.periodMap x) := by
    have analytic : AnalyticAt ℂ θ (τ.periodMap x) :=
      .pi fun c => (τ.differentiable_theta _).analyticAt_of_finiteDimensional _
    refine ⟨analytic, (same x).symm.ne_zero (τ.unitaryThetaVector_ne_zero even x),
      τ.periodMap.surjective.forall.2 fun y radial => ?_⟩
    choose a ne along using fun t : ℝ => (same (x + t • y)).symm
    have line : HasDerivAt (fun t : ℝ => θ (τ.periodMap (x + t • y)))
        (fderiv ℂ θ (τ.periodMap x) (τ.periodMap y)) 0 := by
      simpa using! (analytic.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt _
    have zero : y = 0 :=
      τ.eq_zero_of_hasDerivAt_smul even along (ne 0) line (by simpa using radial)
    rw [zero, map_zero]
  simpa [cones] using Up0706_isImmersed_coneOver isOpen_univ isConnected_univ
    fun z _ => τ.periodMap.surjective.forall.2 immersion z
theorem zeroLocus_subset_closure_coneOver :
    zeroLocus ℂ (vanishingIdeal ℂ (coneOver (τ.thetaBasis N) univ)) ⊆
      closure (coneOver (τ.thetaBasis N) univ) := by
  refine (τ.isImmersed_coneOver even).zeroLocus_subset_closure (h := X 0)
    (τ.projectsToDegree_coneOver even) (fun y limit off => ?_)
    fun zero => τ.thetaBasis_ne_zero 0 (funext fun x => by simpa using zero _ ⟨x, trivial, .rfl⟩)
  exact (τ.isAmpleFamily_thetaBasis even).mem_coneOver_of_mem_closure
    (fun eq => by simp [eq] at off) limit
end SiegelSpace
end
end

-- Lib.Theta.LineBundle.Lefschetz
section
open Matrix Heisenberg
namespace Heisenberg
variable {κ α : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}
  {G : (κ → ℝ) → α → ℂ} (ample : IsAmpleFamily j E G)
include ample
theorem IsAmpleFamily.exists_vanishing_on_translate {f} (hf : f ∈ thetaFunctions j E) {a y}
    (ne : f (y - a) ≠ 0) :
    ∃ F ∈ thetaFunctions j (2 • E), F y ≠ 0 ∧ ∀ x, f (x - a) = 0 → F x = 0 := by
  obtain ⟨g, hg, g_ne⟩ := ample.exists_apply_ne_zero (-a - y)
  refine ⟨fun x => f (-a + x) * g (-a - x), ?_, ?_, ?_⟩
  · simpa only [div_one] using add_mul_sub_mem_thetaFunctions ample.isRiemannForm.transpose_eq hf hg (-a)
  · simp [neg_add_eq_sub, ne, g_ne]
  · simp +contextual [neg_add_eq_sub]
open Complex Real in
theorem IsAmpleFamily.mem_intVectors_of_forall_eq_zero {ξ}
    (keeps : ∀ f ∈ thetaFunctions j E, ∀ a, f a = 0 → f (a + ξ) = 0) : ξ ∈ intVectors κ := by
  let V := thetaFunctions j E
  let value (a) (f : V) := f.1 a
  have ne (a) : value a ≠ 0 := by simpa [value, funext_iff] using ample.exists_apply_ne_zero a
  have same (a) : Proportional (value a) (value (a + ξ)) :=
    (proportional_iff_forall_mul_eq (ne a)).2 ⟨ne _, fun f g => sub_eq_zero.1 <|
      keeps _ (value a f • g - value a g • f).2 a (sub_eq_zero.2 (mul_comm ..))⟩
  let T := twistedTranslation E
  obtain ⟨c, -, eq : (fun a (f : V) => T ξ f a) = c • value⟩ := exists_eq_smul_of_proportional
    (fun f => twistedTranslation_mem f.2 ξ) (·.2) ne fun a => (same a).smul (exp_ne_zero _)
  have scalar {f} (hf : f ∈ V) : T ξ f = c • f := funext (congrFun₂ eq · ⟨f, hf⟩)
  have hE := ample.isRiemannForm
  refine mem_intVectors_iff.2 fun s => ?_
  obtain ⟨u, hu⟩ := (bijective_mulVec_map_intCast hE.det_ne_zero).2 (Pi.single s (-1))
  have coordinate (x) : bilinForm E u x = x s := by
    simp [bilinForm_swap hE.transpose_eq u, bilinForm_apply x, hu]
  obtain ⟨g, mem, g_ne⟩ := ample.exists_apply_ne_zero (u + ξ)
  have commute : T ξ (T u g) = T u (T ξ g) := by
    rw [scalar mem, map_smul,
      scalar (twistedTranslation_mem_of_integral hE.transpose_eq mem fun _ => coordinate _)]
  have phase : cexp (ξ s * (2 * π * I)) = 1 := by
    rw [twistedTranslation_comm hE.transpose_eq, coordinate] at commute
    simpa [T, twistedTranslation_apply, g_ne] using congrFun commute 0
  exact (exp_eq_one_iff.1 phase).imp fun l eq => mod_cast
    (mul_right_cancel₀ two_pi_I_ne_zero eq).symm
theorem boundedDegreeZariskiClosure_intVectors_le :
    boundedDegreeZariskiClosure j E (intVectors κ) ≤ intVectors κ := by
  refine fun ξ hξ => ample.mem_intVectors_of_forall_eq_zero fun f hf a zero => ?_
  have origin : ξ ∈ boundedDegreeZariskiClosure j E ⊥ :=
    boundedDegreeZariskiClosure_le_of_le intVectors_le_boundedDegreeZariskiClosure hξ
  simpa using origin _ _ (twistedTranslation_mem hf a) (by simpa)
end Heisenberg
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {M : ℕ} [NeZero M]
  {Φ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ}
theorem SiegelSpace.proportional_thetaBasis_iff (hM : 4 ∣ M) {x x' : ι ⊕ ι → ℝ} :
    Proportional (τ.thetaBasis M x) (τ.thetaBasis M x') ↔ x' - x ∈ intVectors _ := by
  obtain ⟨k, rfl⟩ := hM
  refine ⟨fun ⟨μ, _, eq⟩ => ?_, (τ.isAmpleFamily_thetaBasis (by grind)).proportional_of_sub_mem⟩
  have : NeZero k := ⟨right_ne_zero_of_mul (NeZero.ne (4 * k))⟩
  have ample := (τ.isAmpleFamily_thetaBasis (even_two_mul k)).pow two_ne_zero
  refine ample.mem_intVectors_of_forall_eq_zero fun f hf c vanish => by_contra fun f_ne => ?_
  obtain ⟨F, mem, ne : F x' ≠ 0, vanishes⟩ := ample.exists_vanishing_on_translate hf (a := x - c)
    (by rwa [← sub_add, add_comm])
  have zero : F x = 0 := vanishes x (by simpa)
  rw [smul_smul, smul_smul, show 2 * 2 * (2 * k) ^ 2 = (4 * k) ^ 2 by ring] at mem
  obtain ⟨α, expand⟩ := exists_eq_sum_thetaBasis (by grind) mem
  have multiple : F x' = μ * F x := by rw [expand, expand, eq, dotProduct_smul, smul_eq_mul]
  simp [multiple, zero] at ne
theorem SiegelSpace.exists_eq_pullback_principal_of_posSemidef {κ : Type} [Fintype κ] [DecidableEq κ]
    {j : Matrix κ κ ℝ} {Φ : Matrix κ κ ℤ} (mul_self : j * j = -1) (skew : Φᵀ = -Φ)
    (nonneg : (jᵀ * Φ.map ((↑) : ℤ → ℝ)).PosSemidef)
    (genus : (Φ.map ((↑) : ℤ → ℝ)).rank / 2 = Fintype.card ι) :
    ∃ (W : SiegelSpace ι) (Q : _), W.IsReduced ∧ IsComplexTorusHom j W.complexStructure Q ∧
      Φ = Qᵀ * -J ι ℤ * Q := by
  obtain ⟨Q, rfl⟩ := exists_eq_transpose_mul_neg_J_mul (ι := ι) skew (by omega)
  let R := Q.map ((↑) : ℤ → ℝ)
  have full : R.rank = Fintype.card (ι ⊕ ι) := (rank_le_card_height _).antisymm <| by
    grw [Fintype.card_sum, ← genus, map_mul_intCast, rank_mul_le_right]
    lia
  obtain ⟨W, hom⟩ := exists_complexStructure_mul_eq mul_self
    (mulVec_surjective_iff_rank_eq_card.2 full) <| by
    simpa [map_mul_intCast, transpose_map, Matrix.map_neg, Matrix.mul_assoc, map_intCast_J,
      J_transpose] using nonneg.transpose
  obtain ⟨γ, reduced : (γ • W).IsReduced⟩ := W.exists_isReduced_smul
  refine ⟨γ • W, γ.1 * Q, reduced, (W.isComplexTorusHom_smul γ).mul hom, ?_⟩
  simp [↓pullback_mul, SymplecticGroup.mem_iff'.1 γ.2]
theorem IsRiemannForm.exists_eq_pullback_principal {j} (hΦ : IsRiemannForm j Φ) :
    ∃ (W : SiegelSpace ι) (Q : _), W.IsReduced ∧ IsComplexTorusHom j W.complexStructure Q ∧
      Φ = Qᵀ * -J ι ℤ * Q :=
  exists_eq_pullback_principal_of_posSemidef hΦ.mul_self hΦ.transpose_eq hΦ.posDef.posSemidef <| by
    simp [rank_of_isUnit _ (isUnit_map_intCast ℝ hΦ.det_ne_zero), ← two_mul]
theorem IsRiemannForm.exists_isogeny_pullback_eq_smul_principal {j}
    (hΦ : IsRiemannForm j Φ) :
    ∃ (τ : SiegelSpace ι) (b : _) (M : ℕ) (_ : NeZero M), 4 ∣ M ∧
      IsComplexTorusHom τ.complexStructure j b ∧ b.det ≠ 0 ∧ bᵀ * Φ * b = M ^ 2 • -J ι ℤ := by
  obtain ⟨τ, Q, -, hQ, rfl⟩ := hΦ.exists_eq_pullback_principal
  have det_ne : Q.det ≠ 0 := hΦ.det_ne_zero_of_pullback
  refine ⟨τ, (4 : ℤ) • Q.adjugate, 4 * Q.det.natAbs, ⟨by simpa⟩, dvd_mul_right ..,
    (hQ.adjugate det_ne).smul _, by simp [det_adjugate, det_ne, -zsmul_eq_mul], ?_⟩
  rw [pullback_smul_adjugate_pullback, Int.natAbs_mul]
  rfl
end
end

-- Lib.Theta.LineBundle.Chow
section
open Matrix MvPolynomial Set SiegelSpace
namespace Heisenberg.IsAmpleFamily
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] {j Φ} {g : (ι ⊕ ι → ℝ) → κ → ℂ} {y χ}
  (hg : IsAmpleFamily j Φ g χ)
include hg
theorem mem_coneOver (y_ne : y ≠ 0)
    (mem : y ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver g univ))) : y ∈ coneOver g univ := by
  have square : IsAmpleFamily j (2 • Φ) fun x ↦ segreProduct (g x) (g (-x)) := by
    simpa using hg.add_mul_sub 0
  obtain ⟨τ, b, M, _, dvd, hb, det_ne, order⟩ :=
    square.isRiemannForm.exists_isogeny_pullback_eq_smul_principal
  have even : Even M := by grind
  let β := (b.map ((↑) : ℤ → ℝ)).mulVec
  have linear (k i) : ∃ α, ∀ x, g (β x) i * g (-β x) k = α ⬝ᵥ τ.thetaBasis M x :=
    exists_eq_sum_thetaBasis even <| by
      simpa only [order] using! comp_mem_thetaFunctions hb (square.mem (i, k))
  have dense :
      zeroLocus ℂ (vanishingIdeal ℂ (coneOver (g ∘ β) univ)) ⊆ closure (coneOver (g ∘ β) univ) :=
    zeroLocus_subset_closure_coneOver_of_linear (τ.isImmersed_coneOver even).isPrime_vanishingIdeal
      (τ.zeroLocus_subset_closure_coneOver even) (fun x _ ↦ hg.ne_zero (-β x))
      (by simpa using linear)
  rw [← coneOver_image, image_univ_of_surjective (bijective_mulVec_map_intCast det_ne).2] at dense
  exact hg.mem_coneOver_of_mem_closure y_ne (dense mem)
theorem exists_proportional_of_mem_zeroLocus (σ : ℂ ≃+* ℂ) {v} (v_ne : v ≠ 0)
    (mem : v ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver (σ ∘ g ·) univ))) :
    ∃ x, Proportional v (σ ∘ g x) := by
  obtain ⟨u, rfl : σ ∘ u = v⟩ := σ.surjective.comp_left v
  rw [mem_zeroLocus_vanishingIdeal_coneOver_iff] at mem
  have equation (d F) (form : F.IsHomogeneous d)
      (zero : ∀ x ∈ univ, eval (g x) F = 0) : eval u F = 0 :=
    (eval_comp_map_eq_zero_iff σ).1
      (mem d _ (form.map _) fun x hx ↦ (eval_comp_map_eq_zero_iff σ).2 (zero x hx))
  obtain ⟨x, -, same : Proportional (g x) u⟩ := hg.mem_coneOver (fun zero ↦ v_ne (by simp [zero]))
    (mem_zeroLocus_vanishingIdeal_coneOver_iff.2 equation)
  exact ⟨x, (same.map σ).symm⟩
end Heisenberg.IsAmpleFamily
end

-- Lib.Theta.Marking.PointMap
section
open Matrix ProfiniteInt Heisenberg NumberField
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : SiegelSpace ι} {u u' : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt}
  {x x' x'' y y' : ι ⊕ ι → ℝ} {τ₁ τ₁' : SiegelSpace ι'}
  {u₁ : Matrix (ι' ⊕ ι') (ι' ⊕ ι') ProfiniteInt} {φ φ' : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ}
  {M N : ℕ} [NeZero M] [NeZero N]
variable (σ τ τ' u x x') in
def SiegelSpace.IsConjugatePoint : Prop :=
  ∀ ⦃β : Type⦄ [Fintype β] ⦃F F' χ χ'⦄ ⦃h h' : (ι ⊕ ι → ℝ) → β → ℂ⦄,
    IsAmpleFamily τ.complexStructure F h χ → IsAmpleFamily τ'.complexStructure F' h' χ' →
      (∀ i, IsConjugateFunction σ u (h · i) (h' · i)) → Proportional (h' x') (σ ∘ h x)
theorem SiegelSpace.isConjugatePoint_of_forall_map_eq (values : ∀ f f', Continuous f → Continuous f' →
    IsConjugateFunction σ u f f' → σ (f x) = f' x') : IsConjugatePoint σ τ τ' u x x' := by
  intro β _ F F' χ χ' h h' ample ample' conj
  have value (i) : σ (h x i) = h' x' i :=
    values _ _ (ample.mem i).1.continuous (ample'.mem i).1.continuous (conj i)
  exact ⟨1, one_ne_zero, funext fun i => by simp [value]⟩
variable (τ) in
theorem SiegelSpace.isAmpleFamily_thetaBasis_four :
    IsAmpleFamily τ.complexStructure (4 ^ 2 • -J ι ℤ) (τ.thetaBasis 4) :=
  τ.isAmpleFamily_thetaBasis (by decide)
theorem SiegelSpace.proportional_iff_sub_mem_intVectors (hM : 4 ∣ M) {v : ThetaChar ι M → ℂ}
    (hy : Proportional v (σ ∘ τ.thetaBasis M y)) :
    Proportional v (σ ∘ τ.thetaBasis M x) ↔ x - y ∈ intVectors _ := by
  rw [← proportional_thetaBasis_iff hM]
  exact ⟨fun hx => by simpa [Function.comp_def] using (hy.symm.trans hx).map σ.symm,
    fun same => hy.trans (same.map σ)⟩
open MvPolynomial (zeroLocus vanishingIdeal) in
theorem Heisenberg.IsAmpleFamily.exists_proportional_of_isConjugateFunction {β : Type}
    [Fintype β] {j j' F F' χ χ'} {h h' : (ι ⊕ ι → ℝ) → β → ℂ} (hh : IsAmpleFamily j F h χ)
    (hh' : IsAmpleFamily j' F' h' χ') (unit : IsUnit u)
    (conj : ∀ i, IsConjugateFunction σ u (h · i) (h' · i)) (x') :
    ∃ x, Proportional (h' x') (σ ∘ h x) := by
  let C := coneOver (σ ∘ h ·) .univ
  let Z := zeroLocus ℂ (vanishingIdeal ℂ C)
  have closed : IsClosed (h' ⁻¹' Z) := (ComplexPoint.isClosed_zeroLocus _).preimage hh'.continuous
  have limit : h' x' ∈ Z := closed.mem_of_forall_div_mem (x := x') fun d _ a' => by
    obtain ⟨a, congr⟩ := exists_mulVecModEq_of_isUnit unit (2 * d ^ 2) a'
    exact MvPolynomial.zeroLocus_vanishingIdeal_le C ⟨(a · / d), trivial,
      by simpa only [Function.comp_def, conj _ d congr] using! .rfl⟩
  exact hh.exists_proportional_of_mem_zeroLocus σ (hh'.ne_zero _) limit
theorem SiegelSpace.isConjugatePoint_iff_of_isConjugateFunction (hM : 4 ∣ M) (unit : IsUnit u) {F' g'}
    (hg' : IsAmpleFamily τ'.complexStructure F' g')
    (coord : ∀ c, IsConjugateFunction σ u (τ.thetaBasis M · c) (g' · c)) :
    IsConjugatePoint σ τ τ' u x x' ↔ Proportional (g' x') (σ ∘ τ.thetaBasis M x) := by
  have hg : IsAmpleFamily _ _ (τ.thetaBasis M) := τ.isAmpleFamily_thetaBasis (by grind)
  refine ⟨fun hx => hx hg hg' coord, fun hx β _ F₁ F₁' χ χ' h h' hh hh' conj => ?_⟩
  have product := hg.segreProduct_comp hh (isComplexTorusHom_one _)
  have product' := hg'.segreProduct_comp hh' (isComplexTorusHom_one _)
  obtain ⟨y, both⟩ := product.exists_proportional_of_isConjugateFunction product' unit
    (fun i => (coord i.1).mul ((conj i.2).comp (by simp))) x'
  obtain ⟨hy, image⟩ :
      Proportional (g' x') (σ ∘ τ.thetaBasis M y) ∧ Proportional (h' x') (σ ∘ h y) := by
    simpa [comp_segreProduct, proportional_segreProduct_iff, hg'.ne_zero, hh'.ne_zero] using both
  have period : x - y ∈ intVectors _ := (proportional_iff_sub_mem_intVectors hM hy).1 hx
  exact image.trans ((hh.proportional_of_sub_mem period).map σ)
theorem SiegelSpace.IsMarking.exists_isConjugatePoint_iff_proportional (hu : IsMarking σ τ τ' u) (hM : 4 ∣ M) :
    ∃ g', IsAmpleFamily τ'.complexStructure (M ^ 2 • -J ι ℤ) g' ∧
      (∀ c, IsConjugateFunction σ u (τ.thetaBasis M · c) (g' · c)) ∧
      ∀ x x', IsConjugatePoint σ τ τ' u x x' ↔ Proportional (g' x') (σ ∘ τ.thetaBasis M x) := by
  have even : Even M := by grind
  obtain ⟨κ, κ_ne, n, π, onto, coord⟩ := hu.exists_isConjugateFunction_thetaBasis even
  let g' (x') (c) := κ * thetaRootOfUnity M ^ n c * τ'.thetaBasis M x' (π c)
  have ample : IsAmpleFamily _ _ g' :=
    (τ'.isAmpleFamily_thetaBasis even).mul_comp (by simp [κ_ne, thetaRootOfUnity]) onto
  exact ⟨g', ample, coord,
    fun x x' => isConjugatePoint_iff_of_isConjugateFunction hM hu.isUnit ample coord⟩
section Values
variable (hx : IsConjugatePoint σ τ τ' u x x')
include hx
theorem SiegelSpace.IsConjugatePoint.map_eq_pow_mul {β : Type} [Fintype β] {F F'} {g g' : _ → β → ℂ}
    (hg : IsAmpleFamily τ.complexStructure F g) (hg' : IsAmpleFamily τ'.complexStructure F' g')
    (coord : ∀ c, IsConjugateFunction σ u (g · c) (g' · c)) {a : ℂ} (eq : σ ∘ g x = a • g' x')
    {n : ℕ} {f f'} (hf : f ∈ thetaFunctions τ.complexStructure (n • F))
    (hf' : f' ∈ thetaFunctions τ'.complexStructure (n • F'))
    (conj : IsConjugateFunction σ u f f') : σ (f x) = a ^ n * f' x' := by
  obtain rfl | n_ne := eq_or_ne n 0
  ·
    have constant {j F f} (hf : f ∈ thetaFunctions j (0 • F)) (y : ι ⊕ ι → ℝ) : f y = f 0 := by
      simpa using apply_smul_eq_of_nonpos hf (w := y) (by simp) 1
    rw [constant hf, constant hf', conj.apply_zero, pow_zero, one_mul]
  obtain ⟨b, -, same⟩ := hx ((hg.pow n_ne).sumElim fun _ : Unit => hf)
    ((hg'.pow n_ne).sumElim fun _ : Unit => hf') (Sum.rec (fun c => (coord c).pow n) fun _ => conj)
  obtain ⟨c, c_ne⟩ := Function.ne_iff.1 (hg'.ne_zero x')
  have factor : σ (g x c ^ n) = b * g' x' c ^ n := congrFun same (.inl c)
  have value : σ (g x c) = a * g' x' c := congrFun eq c
  rw [map_pow, value, mul_pow, mul_left_inj' (pow_ne_zero _ c_ne)] at factor
  rw [factor]
  exact congrFun same (.inr ())
theorem SiegelSpace.IsConjugatePoint.exists_map_nsmul_eq (hu : IsMarking σ τ τ' u) (hM : 4 ∣ M) :
    ∃ a ≠ 0, ∀ t : ℕ, ∀ f ∈ τ.thetaSpace (M ^ 2), ∀ f' ∈ τ'.thetaSpace (M ^ 2),
      IsConjugateFunction σ u f f' → σ (f (t • x)) = a ^ t ^ 2 * f' (t • x') := by
  obtain ⟨g', hg', coord, iff⟩ := hu.exists_isConjugatePoint_iff_proportional hM
  obtain ⟨a, a_ne, eq : σ ∘ τ.thetaBasis M x = a • g' x'⟩ := (iff ..).1 hx
  exact ⟨a, a_ne, fun t f hf f' hf' conj =>
    hx.map_eq_pow_mul (τ.isAmpleFamily_thetaBasis (by grind)) hg' coord eq
      (comp_nsmul_mem_thetaFunctions hf t) (comp_nsmul_mem_thetaFunctions hf' t)
      (conj.comp_nsmul t)⟩
end Values
theorem SiegelSpace.isConjugatePoint_zero : IsConjugatePoint σ τ τ' u 0 0 :=
  isConjugatePoint_of_forall_map_eq fun _ _ _ _ conj => conj.apply_zero
section
namespace SiegelSpace.IsConjugatePoint
end SiegelSpace.IsConjugatePoint
open SiegelSpace.IsConjugatePoint
variable (hu : IsMarking σ τ τ' u) (hx : IsConjugatePoint σ τ τ' u x x')
include hu hx
theorem SiegelSpace.IsConjugatePoint.mulVec (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ)
    (hφ' : IsComplexTorusHom τ'.complexStructure τ₁'.complexStructure φ')
    (comm : u₁ * φ.map (Int.cast : ℤ → ProfiniteInt) = φ'.map (Int.cast : ℤ → ProfiniteInt) * u) :
    IsConjugatePoint σ τ₁ τ₁' u₁ (φ.map (↑) *ᵥ x) (φ'.map (↑) *ᵥ x') := by
  intro β _ F F' χ χ' h h' hh hh' conj
  obtain ⟨g', hg', coord, -⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  have graph : Proportional (segreProduct (g' x') (h' (φ'.map (↑) *ᵥ x')))
      (σ ∘ segreProduct (τ.thetaBasis 4 x) (h (φ.map (↑) *ᵥ x))) :=
    hx (τ.isAmpleFamily_thetaBasis_four.segreProduct_comp hh hφ) (hg'.segreProduct_comp hh' hφ')
      fun i => (coord i.1).mul ((conj i.2).comp comm)
  rw [comp_segreProduct, proportional_segreProduct_iff (hg'.ne_zero _) (hh'.ne_zero _)] at graph
  exact graph.2
omit hu in
theorem SiegelSpace.IsConjugatePoint.symm (inverse : u' * u = 1) : IsConjugatePoint σ⁻¹ τ' τ u' x' x := by
  intro β _ F' F χ' χ h' h hh' hh conj
  have values : Proportional (h' x') (σ ∘ h x) := hx hh hh' fun i => (conj i).symm inverse
  simpa [Function.comp_def] using (values.map σ⁻¹).symm
omit hx in
theorem SiegelSpace.IsMarking.isConjugatePoint_symm_iff :
    IsConjugatePoint σ⁻¹ τ' τ u⁻¹ x' x ↔ IsConjugatePoint σ τ τ' u x x' :=
  ⟨(·.symm hu.mul_inv), (·.symm hu.inv_mul)⟩
theorem SiegelSpace.IsConjugatePoint.iff_sub_mem_intVectors_left : IsConjugatePoint σ τ τ' u y x' ↔ y - x ∈ intVectors _ := by
  obtain ⟨g', -, -, iff⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  rw [iff] at hx ⊢
  exact proportional_iff_sub_mem_intVectors dvd_rfl hx
theorem SiegelSpace.IsConjugatePoint.iff_sub_mem_intVectors : IsConjugatePoint σ τ τ' u x x'' ↔ x'' - x' ∈ intVectors _ := by
  rw [← hu.isConjugatePoint_symm_iff] at hx ⊢
  exact hx.iff_sub_mem_intVectors_left hu.symm
theorem SiegelSpace.IsConjugatePoint.trans (hu' : IsMarking σ' τ' τ'' u') (hx' : IsConjugatePoint σ' τ' τ'' u' x' x'') :
    IsConjugatePoint (σ' * σ) τ τ'' (u' * u) x x'' := by
  obtain ⟨g', hg', first, iff⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  obtain ⟨g'', hg'', both, iff'⟩ := (hu.trans hu').exists_isConjugatePoint_iff_proportional dvd_rfl
  have second (c) : IsConjugateFunction σ' u' (g' · c) (g'' · c) := by
    simpa [mul_assoc, hu.mul_inv] using ((first c).symm hu.mul_inv).trans (both c)
  rw [iff] at hx
  rw [iff']
  exact (hx' hg' hg'' second).trans (hx.map σ')
end
section
namespace SiegelSpace.IsMarking
end SiegelSpace.IsMarking
open SiegelSpace.IsMarking
variable (hu : IsMarking σ τ τ' u)
include hu
theorem SiegelSpace.IsMarking.exists_isConjugatePoint_left (x' : ι ⊕ ι → ℝ) : ∃ x, IsConjugatePoint σ τ τ' u x x' := by
  obtain ⟨g', hg', coord, iff⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  have ample := τ.isAmpleFamily_thetaBasis_four
  simpa only [iff] using ample.exists_proportional_of_isConjugateFunction hg' hu.isUnit coord x'
theorem SiegelSpace.IsMarking.exists_isConjugatePoint (x : ι ⊕ ι → ℝ) : ∃ x', IsConjugatePoint σ τ τ' u x x' :=
  (hu.symm.exists_isConjugatePoint_left x).imp fun _ => hu.isConjugatePoint_symm_iff.1
theorem SiegelSpace.IsConjugatePoint.sub (hx : IsConjugatePoint σ τ τ' u x x')
    (hy : IsConjugatePoint σ τ τ' u y y') : IsConjugatePoint σ τ τ' u (x - y) (x' - y') := by
  obtain ⟨q, both⟩ := (hu.prod hu).exists_isConjugatePoint (pair x y)
  obtain ⟨z, w, rfl⟩ := exists_eq_pair q
  have first : IsConjugatePoint σ τ τ' u x z := by
    simpa using
      both.mulVec (hu.prod hu) isComplexTorusHom_fst isComplexTorusHom_fst
        (mul_symplecticComap_inl ..)
  have second : IsConjugatePoint σ τ τ' u y w := by
    simpa using
      both.mulVec (hu.prod hu) isComplexTorusHom_snd isComplexTorusHom_snd
        (mul_symplecticComap_inr ..)
  have difference : IsConjugatePoint σ τ τ' u (x - y) (z - w) := by
    simpa [Matrix.map_sub, sub_mulVec] using both.mulVec (hu.prod hu)
      (isComplexTorusHom_fst.sub isComplexTorusHom_snd)
        (isComplexTorusHom_fst.sub isComplexTorusHom_snd)
      (by simp [Matrix.map_sub, Matrix.mul_sub, Matrix.sub_mul, ← mul_symplecticComap_inl,
        ← mul_symplecticComap_inr])
  rw [difference.iff_sub_mem_intVectors hu, sub_sub_sub_comm]
  exact sub_mem ((first.iff_sub_mem_intVectors hu).1 hx) ((second.iff_sub_mem_intVectors hu).1 hy)
theorem SiegelSpace.IsMarking.isConjugatePoint_div_iff {a a' : ι ⊕ ι → ℤ} :
    IsConjugatePoint σ τ τ' u (a · / N) (a' · / N) ↔ MulVecModEq N u a a' := by
  obtain ⟨b, congr⟩ := exists_mulVecModEq (2 * N ^ 2) u a
  have conj : IsConjugatePoint σ τ τ' u (a · / N) (b · / N) :=
    isConjugatePoint_of_forall_map_eq fun _ _ _ _ values => values N congr
  rw [conj.iff_sub_mem_intVectors hu, div_sub_div_mem_intVectors_iff, MulVecModEq,
    congr.of_dvd ⟨2 * N, by ring⟩]
alias ⟨_, isConjugatePoint_div⟩ := isConjugatePoint_div_iff
theorem SiegelSpace.IsMarking.exists_addEquiv :
    ∃ s : (ι ⊕ ι → ℝ) ⧸ intVectors (ι ⊕ ι) ≃+ (ι ⊕ ι → ℝ) ⧸ intVectors (ι ⊕ ι),
      ∀ x x' : ι ⊕ ι → ℝ, s x = x' ↔ IsConjugatePoint σ τ τ' u x x' := by
  choose f conj using hu.exists_isConjugatePoint
  have eq_iff (x x' : ι ⊕ ι → ℝ) : (f x : _ ⧸ intVectors (ι ⊕ ι)) = x' ↔
      IsConjugatePoint σ τ τ' u x x' := by
    rw [(conj x).iff_sub_mem_intVectors hu, eq_comm, QuotientAddGroup.eq_iff_sub_mem]
  let s : (ι ⊕ ι → ℝ) →+ (ι ⊕ ι → ℝ) ⧸ intVectors _ :=
    .ofMapSub (f ·) fun x y => (eq_iff ..).2 ((conj x).sub hu (conj y))
  have onto : Function.Surjective s := QuotientAddGroup.mk_surjective.forall.2 fun x' =>
    (hu.exists_isConjugatePoint_left x').imp fun x => (eq_iff x x').2
  have periods (x) : IsConjugatePoint σ τ τ' u x 0 ↔ x ∈ intVectors _ := by
    rw [isConjugatePoint_zero.iff_sub_mem_intVectors_left hu, sub_zero]
  exact ⟨QuotientAddGroup.liftEquiv _ onto
    (AddSubgroup.ext fun x => ((eq_iff x 0).trans (periods x)).symm), eq_iff⟩
theorem SiegelSpace.IsMarking.isConjugatePoint_iff_proportional (hM : 4 ∣ M) (level : u.map (reduce (2 * M ^ 2)) = 1) :
    IsConjugatePoint σ τ τ' u x x' ↔ Proportional (τ'.thetaBasis M x') (σ ∘ τ.thetaBasis M x) := by
  have even : Even M := by grind
  obtain ⟨κ, κ_ne, coord⟩ := hu.exists_isConjugateFunction_thetaBasis_of_reduce_eq_one even level
  have ample : IsAmpleFamily _ _ (κ • τ'.thetaBasis M ·) :=
    (τ'.isAmpleFamily_thetaBasis even).mul_comp (fun _ => κ_ne) Function.surjective_id
  have scaled : Proportional (τ'.thetaBasis M x') (κ • τ'.thetaBasis M x') := .smul .rfl κ_ne
  rw [isConjugatePoint_iff_of_isConjugateFunction hM hu.isUnit ample coord]
  exact ⟨scaled.trans, scaled.symm.trans⟩
end
end
end

-- Lib.Theta.Torus.Factor
section
open Matrix Module
namespace SiegelSpace
variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {τ : SiegelSpace ι}
  {W : SiegelSpace ι'} {S : Set (ι ⊕ ι → ℝ)} {π : Matrix (ι' ⊕ ι') (ι ⊕ ι) ℤ} {n B : ℕ}
variable (τ W π n) in
structure IsPolarizedQuotient : Prop where
  hom : IsComplexTorusHom τ.complexStructure W.complexStructure π
  pos : 0 < n
  mul_adjoint : π * (SiegelSpace.symplecticAdjoint π) = n • 1
theorem IsPolarizedQuotient.isProjection (h : τ.IsPolarizedQuotient W π n) :
    τ.IsProjection ((SiegelSpace.symplecticAdjoint π) * π) n :=
  ⟨h.hom.symplecticAdjoint.mul h.hom,
    h.pos, by rw [symplecticAdjoint_mul, symplecticAdjoint_symplecticAdjoint],
    by simp [Matrix.mul_assoc, ← π.mul_assoc, h.mul_adjoint, -nsmul_eq_mul, -nsmul_one]⟩
theorem IsPolarizedQuotient.card_le (h : τ.IsPolarizedQuotient W π n) :
    Fintype.card ι' ≤ Fintype.card ι := by
  simpa [trace_mul_comm (SiegelSpace.symplecticAdjoint π), h.mul_adjoint, h.pos, ← two_mul, ← diagonal_natCast] using
    h.isProjection.compl.trace_nonneg
theorem IsPolarizedQuotient.card_lt (h : τ.IsPolarizedQuotient W π n) (ne : (SiegelSpace.symplecticAdjoint π) * π ≠ n • 1) :
    Fintype.card ι' < Fintype.card ι := by
  simpa [trace_mul_comm (SiegelSpace.symplecticAdjoint π), h.mul_adjoint, h.pos, ← two_mul, ← diagonal_natCast] using
    h.isProjection.compl.trace_pos (sub_ne_zero.2 ne.symm)
theorem IsProjection.exists_isPolarizedQuotient {e} (he : τ.IsProjection e n) :
    ∃ (c : ℕ) (V : SiegelSpace (Fin c)) (ρ : _), V.IsReduced ∧
      τ.IsPolarizedQuotient V ρ n ∧ (SiegelSpace.symplecticAdjoint ρ) * ρ = e := by
  let c := ((-J ι ℤ * e).map ((↑) : ℤ → ℝ)).rank / 2
  have skew : (-J ι ℤ * e)ᵀ = -(-J ι ℤ * e) := by
    simp [J_transpose, ← J_mul_symplecticAdjoint, he.adjoint]
  have nonneg : (τ.complexStructureᵀ * (-J ι ℤ * e).map ((↑) : ℤ → ℝ)).PosSemidef := by
    simpa [polarizationForm, Matrix.map_neg, map_mul_intCast, ← mul_assoc, map_intCast_J,
      transpose_complexStructure_mul_J] using he.posSemidef
  obtain ⟨V, ρ, reduced, hom, form_eq : -J ι ℤ * e = ρᵀ * -J (Fin c) ℤ * ρ⟩ :=
    exists_eq_pullback_principal_of_posSemidef τ.complexStructure_mul_self skew nonneg
      (Fintype.card_fin c).symm
  have left : (SiegelSpace.symplecticAdjoint ρ) * ρ = e := by
    simpa [symplecticAdjoint_mul_self, ← mul_assoc, J_squared] using congr(J ι ℤ * $form_eq.symm)
  have right : ρ.map ((↑) : ℤ → ℝ) * (SiegelSpace.symplecticAdjoint ρ).map ((↑) : ℤ → ℝ) = (n : ℝ) • 1 := by
    refine mul_eq_smul_one_of_card_le_rank ?_ ?_
    · simp only [← map_mul_intCast, left, he.mul_self, map_intCast_nsmul_eq_smul]
    · grw [← map_mul_intCast, left, ← rank_mul_le_right ((-J ι ℤ).map (↑)), ← map_mul_intCast,
        Fintype.card_sum, Fintype.card_fin]
      omega
  refine ⟨c, V, ρ, reduced, ⟨hom, he.pos, ?_⟩, left⟩
  apply map_injective (Int.cast_injective (α := ℝ))
  simpa [map_mul_intCast, map_intCast_nsmul_eq_smul, -nsmul_eq_mul, -nsmul_one] using right
variable (τ S) in
def IsGeneratedBy : Prop :=
  ∀ a ∈ τ.endomorphismRing, (∀ b ∈ τ.endomorphismRing, S ⊆ (a * b).torusKer) → a = 0
variable (τ S B) in
def IsDenseUpToLevel : Prop :=
  ∀ ⦃q n⦄, τ.IsProjection q n → n ≤ B → S ⊆ q.torusKer → q = 0
theorem IsDenseUpToLevel.mono (dense : τ.IsDenseUpToLevel S B) {S' B'} (subset : S ⊆ S')
    (le : B' ≤ B) :
    τ.IsDenseUpToLevel S' B' :=
  fun _ _ hq n_le kills => dense hq (n_le.trans le) (subset.trans kills)
end SiegelSpace
end

-- Lib.Theta.Torus.SubgroupCount
section
open Matrix AddSubgroup
variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E B : Matrix κ κ ℤ}
  {G H : AddSubgroup (κ → ℝ)}
namespace Heisenberg
variable {α : Type} {θ : (κ → ℝ) → α → ℂ} (ample : IsAmpleFamily j E θ)
include ample
theorem relIndex_sq_le_of_eq_zero_on_diff {f} (hf : f ∈ thetaFunctions j E) (ne : f 0 ≠ 0)
    (zero : ∀ x ∈ G, x ∉ H → f x = 0) : H.relIndex G ^ 2 ≤ (2 • E).det.natAbs := by
  let x (p : G ⧸ H.addSubgroupOf G) : κ → ℝ := p.out
  choose F mem F_ne F_zero using fun p =>
    ample.exists_vanishing_on_translate hf (a := x p) (y := x p) (by simpa)
  have others {p q} (distinct : p ≠ q) : F q (x p) = 0 :=
    F_zero q _ <| zero _ (sub_mem p.out.2 q.out.2) fun same => distinct <| by
      rw [← p.out_eq', ← q.out_eq', QuotientAddGroup.eq_iff_sub_mem]
      exact same
  have independent : LinearIndependent ℂ fun p => (⟨F p, mem p⟩ : thetaFunctions j (2 • E)) :=
    .of_pairwise_dual_eq_zero_one _ (fun p => (F p (x p))⁻¹ • .proj (x p) ∘ₗ Submodule.subtype _)
      (fun p q distinct => by simp [others distinct]) fun p => by simp [F_ne]
  exact (ample.isRiemannForm.nsmul two_ne_zero).card_sq_le_natAbs_det independent
theorem exists_eq_zero_on_diff (closed : boundedDegreeZariskiClosure j E H ≤ H) {n : ℕ}
    (index : H.relIndex G = n)
    (n_ne : n ≠ 0) : ∃ f ∈ thetaFunctions j (n • 2 • E), f 0 ≠ 0 ∧ ∀ x ∈ G, x ∉ H → f x = 0 := by
  have coset (p : G ⧸ H.addSubgroupOf G) :
      ∃ f ∈ thetaFunctions j (2 • E), f 0 ≠ 0 ∧ ∀ x : G, p = ↑x → ↑x ∉ H → f x = 0 := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective p
    simp only [QuotientAddGroup.eq_iff_sub_mem, mem_addSubgroupOf, AddSubgroup.coe_sub]
    by_cases mem : ↑a ∈ H
    · obtain ⟨f, hf, ne⟩ := (ample.pow two_ne_zero).exists_apply_ne_zero 0
      exact ⟨f, hf, ne, fun x hx notMem => (notMem (by simpa using sub_mem mem hx)).elim⟩
    ·
      obtain ⟨χ, f, hf, zero, ne⟩ :
          ∃ χ, ∃ f ∈ thetaFunctions j E χ, (∀ x ∈ H, f x = 0) ∧ f a ≠ 0 := by
        by_contra! vanish
        exact mem (closed vanish)
      have square := add_mul_sub_mem_thetaFunctions ample.isRiemannForm.transpose_eq hf hf a
      exact ⟨_, div_self' χ ▸ square, by simpa, fun x hx _ => by simp [zero _ hx]⟩
  choose f mem ne zero using coset
  have := fintypeOfIndexNeZero (index.trans_ne n_ne)
  refine ⟨∏ p, f p, ?_, by simpa [Finset.prod_eq_zero_iff] using ne, fun x hx notMem => ?_⟩
  · simpa [← index, relIndex, index_eq_card, -nsmul_eq_mul] using
      SetLike.prod_mem_graded (thetaFunctions j) (fun _ => 2 • E) f (F := .univ) fun p _ => mem p
  · simpa [Finset.prod_eq_zero_iff] using ⟨_, zero _ ⟨x, hx⟩ rfl notMem⟩
theorem natAbs_det_sq_le_of_boundedDegreeZariskiClosure_le (det_ne : B.det ≠ 0)
    (closed : boundedDegreeZariskiClosure j E B.torusKer ≤ B.torusKer) :
    B.det.natAbs ^ 2 ≤ (2 ^ (Fintype.card κ + 3)) ^ Fintype.card κ * E.det.natAbs := by
  set m := Fintype.card κ
  set Γ := B.torusKer
  have order (n : ℕ) : (intVectors κ).relIndex (n • B).torusKer = n ^ m * B.det.natAbs := by
    rw [relIndex_torusKer, natAbs_det_nsmul]
  have index : Γ.relIndex (2 • B).torusKer = 2 ^ m := by
    have product := relIndex_mul_relIndex (intVectors κ) Γ (2 • B).torusKer
      (fun _ => mulVec_mem_intVectors _) fun x hx => mem_torusKer_nsmul.2 (nsmul_mem hx 2)
    rw [order, relIndex_torusKer, mul_comm] at product
    exact mul_right_cancel₀ (by positivity) product
  let K := B.det.natAbs
  obtain ⟨f, hf, f_ne, f_zero⟩ :=
    exists_eq_zero_on_diff ample (boundedDegreeZariskiClosure_intVectors_le ample)
    B.relIndex_torusKer (by positivity)
  obtain ⟨h, hh, h_ne, h_zero⟩ := exists_eq_zero_on_diff ample closed index (by positivity)
  have product (k : ℕ) : ∃ n ≤ 4 ^ k * 2 ^ m, ∃ F ∈ thetaFunctions j ((n + K) • 2 • E),
      F 0 ≠ 0 ∧ ∀ x, 2 ^ k • x ∈ Γ → x ∉ intVectors κ → F x = 0 := by
    induction k with
    | zero => exact ⟨0, by simp, f, by rwa [zero_add], f_ne, by simpa only [pow_zero, one_smul]⟩
    | succ k ih =>
      obtain ⟨n, n_le, F, hF, F_ne, F_zero⟩ := ih
      refine ⟨4 ^ k * 2 ^ m + n, ?_, (fun x => h (2 ^ k • x)) * F, ?_, by simp [h_ne, F_ne],
        fun x hx notMem => ?_⟩
      · rw [pow_succ', mul_assoc]
        lia
      · simpa only [add_smul, add_assoc, mul_smul, pow_right_comm 2 k, mul_one] using!
          mul_mem_thetaFunctions (comp_nsmul_mem_thetaFunctions hh (2 ^ k)) hF
      · by_cases mem : 2 ^ k • x ∈ Γ
        · exact mul_eq_zero_of_right _ (F_zero x mem notMem)
        · exact mul_eq_zero_of_left
            (h_zero _ (by rwa [mem_torusKer_nsmul, smul_smul, ← pow_succ']) mem) _
  obtain ⟨n, n_le, F, hF, F_ne, F_zero⟩ := product K
  have K_le : K ≤ 4 ^ K * 2 ^ m :=
    (Nat.lt_pow_self (by norm_num)).le.trans (Nat.le_mul_of_pos_right _ (by positivity))
  refine le_of_mul_le_mul_left (a := (4 ^ K) ^ m) ?_ (by positivity)
  calc (4 ^ K) ^ m * B.det.natAbs ^ 2 = (intVectors κ).relIndex (2 ^ K • B).torusKer ^ 2 := by
        rw [order, mul_pow, pow_right_comm _ m, pow_right_comm 2 K]
        norm_num
    _ ≤ _ := relIndex_sq_le_of_eq_zero_on_diff ((ample.pow two_ne_zero).pow (by positivity))
        hF F_ne fun x hx => F_zero x (mem_torusKer_nsmul.1 hx)
    _ ≤ (2 * (4 ^ K * 2 ^ m + 4 ^ K * 2 ^ m) * 2) ^ m * E.det.natAbs := by
        rw [smul_smul, smul_smul, natAbs_det_nsmul]
        gcongr
    _ = _ := by ring
end Heisenberg
end

-- Lib.Theta.Torus.Graph
section
open Matrix
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ τ' : SiegelSpace ι} {N : ℕ}
theorem isDenseUpToLevel_torsion_of_lt {m : ℕ} [NeZero m] (lt : N * Fintype.card (ι ⊕ ι) < m) :
    τ.IsDenseUpToLevel (.range fun (a : ι ⊕ ι → ℤ) s => a s / m) N := by
  intro e n he le kills
  obtain ⟨χ, eq : e = m • χ⟩ := exists_eq_nsmul fun a => kills ⟨a, rfl⟩
  have small : e.trace < m := calc
    _ ≤ ((n * Fintype.card (ι ⊕ ι) : ℕ) : ℤ) := by
      simpa [← diagonal_natCast, mul_comm] using he.compl.trace_nonneg
    _ < m := by grw [le, lt]
  exact by_contra fun ne => small.not_ge <|
    Int.le_of_dvd (he.trace_pos ne) ⟨χ.trace, by rw [eq, trace_smul, nsmul_eq_mul]⟩
theorem IsProjection.exists_graph {q} (hq : (τ.prod τ').IsProjection q N)
    (dense : τ.IsDenseUpToLevel {x | ∃ x', pair x x' ∈ q.torusKer} (N * N))
    (forms : ∀ {κ : Type} [Fintype κ] {j : Matrix κ κ ℝ} A A',
      IsComplexTorusHom j τ.complexStructure A → IsComplexTorusHom j τ'.complexStructure A' →
      (∀ y : _ → ℝ, q.map (↑) *ᵥ pair (A.map (↑) *ᵥ y) (A'.map (↑) *ᵥ y) = 0) →
      A'ᵀ * J ι ℤ * A' = Aᵀ * J ι ℤ * A)
    (divisible : ∀ C : Matrix _ _ ℤ,
      (∀ x : _ → ℝ, q.map (↑) *ᵥ pair (N • x) (C.map (↑) *ᵥ x) = 0) → ∃ ψ, C = N • ψ) :
    ∃ γ : symplecticGroup ι ℤ, τ' = γ • τ ∧
      ∀ x : _ → ℝ, q.map (↑) *ᵥ pair x (γ.1.map (↑) *ᵥ x) = 0 := by
  let p := symplecticComap (ι ⊕ ι) .inl
  let p' := symplecticComap (ι ⊕ ι) .inr
  let r := N • 1 - q
  have hr : (τ.prod τ').IsProjection r N := hq.compl
  let A := p * r
  let A' := p' * r
  have hA : IsComplexTorusHom _ τ.complexStructure A := isComplexTorusHom_fst.mul hr.hom
  have hA' : IsComplexTorusHom _ τ'.complexStructure A' := isComplexTorusHom_snd.mul hr.hom
  have kernel (y : _ → ℝ) : q.map (↑) *ᵥ pair (A.map (↑) *ᵥ y) (A'.map (↑) *ᵥ y) = 0 := by
    have components : pair (A.map (↑) *ᵥ y) (A'.map (↑) *ᵥ y) = r.map (↑) *ᵥ y := by
      simp [A, A', p, p', map_mul_intCast, ← mulVec_mulVec]
    exact components ▸ hq.mulVec_compl_mulVec y
  have agree : (SiegelSpace.symplecticAdjoint A') * A' = (SiegelSpace.symplecticAdjoint A) * A := by
    simp only [symplecticAdjoint_mul_self, forms A A' hA hA' kernel]
  have half : 2 • ((SiegelSpace.symplecticAdjoint A) * A) = N • r :=
    calc _ = (SiegelSpace.symplecticAdjoint A) * A + (SiegelSpace.symplecticAdjoint A') * A' := by rw [agree, two_nsmul]
      _ = (SiegelSpace.symplecticAdjoint r) * ((SiegelSpace.symplecticAdjoint p) * p + (SiegelSpace.symplecticAdjoint p') * p') * r := by
          simp only [A, A', symplecticAdjoint_mul, mul_add, add_mul, Matrix.mul_assoc]
      _ = N • r := by rw [symplecticAdjoint_proj_mul_proj_add, mul_one, hr.adjoint, hr.mul_self]
  let B := 2 • (SiegelSpace.symplecticAdjoint p)
  have hB : IsComplexTorusHom τ.complexStructure (τ.prod τ').complexStructure B :=
    isComplexTorusHom_fst.symplecticAdjoint.smul _
  have fixes : A * B * A = N • A :=
    calc _ = p * 2 • ((SiegelSpace.symplecticAdjoint A) * A) := by
          simp [A, B, symplecticAdjoint_mul, hr.adjoint, Matrix.mul_assoc, -nsmul_eq_mul]
      _ = _ := by rw [half, Matrix.mul_smul]
  have projection : τ.IsProjection (A * B) N :=
    { hom := hA.mul hB
      pos := hq.pos
      adjoint := by
        simp [A, B, symplecticAdjoint_mul, symplecticAdjoint_symplecticAdjoint, hr.adjoint,
          Matrix.mul_assoc, -nsmul_eq_mul]
      mul_self := by rw [← Matrix.mul_assoc, fixes, Matrix.smul_mul] }
  let e := N • 1 - A * B
  have kills : e * A = 0 := by simp [e, Matrix.sub_mul, fixes, -nsmul_eq_mul, -nsmul_one]
  have factor : N • e * p = e * p * q := by
    simpa [A, r, Matrix.mul_sub, sub_eq_zero, ← Matrix.mul_assoc, -nsmul_eq_mul, -nsmul_one]
      using kills
  have zero : N • e = 0 := dense (projection.compl.nsmul hq.pos) le_rfl fun x ⟨x', mem⟩ => by
    have period : pair x x' ∈ (e * p * q).torusKer := torusKer_le_torusKer_mul _ q mem
    rwa [← factor, mem_torusKer_mul, symplecticComap_mulVec, pair_comp_inl] at period
  have scalar : N • 1 = A * B := by rwa [smul_eq_zero_iff_right hq.pos.ne', sub_eq_zero] at zero
  have := NeZero.mk hq.pos.ne'
  have multiple (x : _ → ℝ) : q.map (↑) *ᵥ pair (N • x) ((A' * B).map (↑) *ᵥ x) = 0 := by
    simpa [← map_mul_intCast, ← scalar, Matrix.map_natCast] using! kernel (B.map (↑) *ᵥ x)
  obtain ⟨ψ, eq : A' * B = N • ψ⟩ := divisible _ multiple
  have graph : ∀ x : _ → ℝ, q.map (↑) *ᵥ pair x (ψ.map (↑) *ᵥ x) = 0 :=
    (nsmul_surjective N).forall.2 fun x => by
      rw [← multiple x, eq, Matrix.map_smul _ _ (by simp), smul_mulVec, mulVec_smul]
  have hψ : IsComplexTorusHom τ.complexStructure τ'.complexStructure ψ := by
    simpa [IsComplexTorusHom, eq, map_intCast_nsmul_eq_smul, smul_right_inj,
      NeZero.ne, -nsmul_eq_mul]
      using hA'.mul hB
  have symplectic : ψᵀ * J ι ℤ * ψ = J ι ℤ := by
    simpa using forms 1 ψ (isComplexTorusHom_one _) hψ (by simpa using graph)
  exact ⟨⟨ψ, SymplecticGroup.mem_iff'.2 symplectic⟩, eq_smul_of_isComplexTorusHom hψ, graph⟩
end SiegelSpace
end

-- Lib.Theta.Torus.ZeroEstimate
section
open Matrix Module AddSubgroup Heisenberg
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι} {D : ℕ}
  {Γ : AddSubgroup (ι ⊕ ι → ℝ)}
variable (τ D Γ) in
noncomputable abbrev boundedDegreeZariskiClosure : AddSubgroup (ι ⊕ ι → ℝ) :=
  Heisenberg.boundedDegreeZariskiClosure τ.complexStructure (D • -J ι ℤ) Γ
variable (τ Γ) in
theorem exists_isProjection_boundedDegreeZariskiClosure_le_torusKer {M : ℕ} [NeZero M]
    (even : Even M) :
    ∃ q, ∃ N ≤ (2 ^ (2 * Fintype.card ι + 3) * M ^ 2) ^ (2 * Fintype.card ι), τ.IsProjection q N ∧
      τ.boundedDegreeZariskiClosure (M ^ 2) Γ ≤ q.torusKer ∧
        ∀ ξ, q.map (↑) *ᵥ ξ = 0 → ξ ∈ τ.boundedDegreeZariskiClosure (M ^ 2) Γ := by
  have theta := τ.isAmpleFamily_thetaBasis even
  set D := M ^ 2
  have D_ne : D ≠ 0 := NeZero.ne _
  obtain ⟨m, ψ, j, eq, hψ, injective⟩ := exists_eq_torusKer_of_boundedDegreeZariskiClosure_le
    (Γ := τ.boundedDegreeZariskiClosure D Γ)
      (iInf_le_of_le _ (boundedDegreeZariskiClosure_le_of_le le_rfl))
  let φ := -J ι ℤ * ψᵀ
  have principal : IsRiemannForm (-τ.complexStructureᵀ) (-J ι ℤ) :=
    τ.isRiemannForm_neg_J.dual one_ne_zero (by simp [J_squared])
  have hφ : IsComplexTorusHom (-jᵀ) τ.complexStructure φ := by
    simpa [φ] using principal.isComplexTorusHom_dual.mul hψ.transpose
  let Φ := ψ * φ
  have riemann : IsRiemannForm (-jᵀ) Φ := by
    simpa [Φ, φ, Matrix.mul_assoc] using principal.comap hψ.transpose injective
  have pullback {χ f} (hf : f ∈ thetaFunctions τ.complexStructure (D • -J ι ℤ) χ) :
      (f <| φ.map (↑) *ᵥ ·) ∈ thetaFunctions (-jᵀ) (D • Φ) (χ ∘ φ.mulVec) := by
    convert comp_mem_thetaFunctions hφ hf
    simp [Φ, φ, J_transpose, Matrix.mul_assoc, J_squared, -nsmul_eq_mul]
  let N := Φ.det.natAbs
  have N_pos : 0 < N := Int.natAbs_pos.2 riemann.det_ne_zero
  have kernel (x) : x ∈ Φ.torusKer ↔ φ.map (↑) *ᵥ x ∈ τ.boundedDegreeZariskiClosure D Γ :=
    eq ▸ mem_torusKer_mul
  have closed : Heisenberg.boundedDegreeZariskiClosure (-jᵀ) (D • Φ) Φ.torusKer ≤ Φ.torusKer :=
    fun x hx => (kernel x).2 fun χ f hf zero =>
      hx _ _ (pullback hf) fun y hy => (kernel y).1 hy χ f hf zero
  have ample : IsAmpleFamily (-jᵀ) (D • Φ) _ :=
    ⟨riemann.nsmul D_ne, fun a => pullback (theta.mem a), fun _ => theta.ne_zero _⟩
  have m_le : m ≤ 2 * Fintype.card ι := by
    simpa [two_mul] using
      (ψᵀ.map ((↑) : ℤ → ℝ)).mulVecLin.finrank_le_finrank_of_injective injective
  have small : N ≤ (2 ^ (2 * Fintype.card ι + 3) * D) ^ (2 * Fintype.card ι) := by
    refine le_of_mul_le_mul_right ?_ N_pos
    calc N * N ≤ (2 ^ (m + 3) * D) ^ m * N := by
          simpa only [Fintype.card_fin, sq, natAbs_det_nsmul, mul_pow, mul_assoc] using
            natAbs_det_sq_le_of_boundedDegreeZariskiClosure_le ample riemann.det_ne_zero closed
      _ ≤ _ := by
          gcongr
          exact Nat.succ_le_of_lt (by positivity)
  let C := Φ.det.sign • Φ.adjugate
  have inverse : Φ * C = N • 1 := by
    rw [mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self, natCast_zsmul]
  have dual : IsRiemannForm j (-C) := by simpa using riemann.dual N_pos.ne' inverse
  have hC : IsComplexTorusHom j (-jᵀ) C := by simpa using dual.isComplexTorusHom_dual.smul (-1)
  have skew : Cᵀ = -C := by simpa [neg_eq_iff_eq_neg] using dual.transpose_eq
  have multiple : ψ * (φ * C * ψ) = N • ψ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, inverse, Matrix.smul_mul, Matrix.one_mul]
  have projection : τ.IsProjection (φ * C * ψ) N :=
    { hom := (hφ.mul hC).mul hψ
      pos := N_pos
      adjoint := by simp [symplecticAdjoint, φ, skew, J_transpose, Matrix.mul_assoc, J_squared]
      mul_self := by rw [Matrix.mul_assoc, multiple, Matrix.mul_smul] }
  refine ⟨_, N, small, projection, eq.trans_le (torusKer_le_torusKer_mul _ ψ),
    fun ξ zero => eq.ge ?_⟩
  have kills : N • ψ.map ((↑) : ℤ → ℝ) *ᵥ ξ = 0 := by
    rw [← smul_mulVec, ← Matrix.map_smul _ _ (by simp), ← multiple, map_mul_intCast,
      ← mulVec_mulVec, zero, mulVec_zero]
  simp [(smul_eq_zero_iff_right N_pos.ne').1 kills]
end SiegelSpace
end

-- Lib.Hermitian.PeriodMap.Pullback
section
open Set
theorem ChartedSet.IsLocalEmbedding.exists_equivariant_lift {P V κ Γ σ k B : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℂ V] [Fintype κ]
    {X : Set P} {c : P → P → V} {θ : P → κ → ℂ} [HasGlobalChart X c]
    (h : IsLocalEmbedding X c θ) [Group Γ] [MulAction Γ X]
    (uniform : IsUniformization Γ fun x : X => θ x) [Fintype σ] [Field k] [Algebra k ℂ] [CommRing B]
    [Algebra k B] {z : σ → B} {Δ : MvPolynomial σ k} (e : ComplexPoint.Cover z Δ) {g : κ → B}
    (above : ∀ y : ComplexPoint k B, y ∘ g ∈ coneOver θ X)
    {y₀} {x₀ : X} (start : Proportional (θ x₀) (e y₀ ∘ g)) :
    ∃ (F : C(e.Y, X)) (ρ : e.group →* Γ), F y₀ = x₀ ∧ (∀ γ y, F (γ • y) = ρ γ • F y) ∧
      (∀ y, Proportional (θ (F y)) (e y ∘ g)) ∧
        ∀ y, IsHolomorphicMap X c (F <| e.p.sheet y ·) (e.p.sheet y).source := by
  have hg : e.p.Holomorphic (e · ∘ g) := e.holomorphic_comp g
  obtain ⟨F, ρ, through, moves, lift⟩ := uniform.exists_equivariant_lift (H := e.group)
    hg.continuous (by simp) (fun y => by simpa [coneOver] using above (e y)) start
  refine ⟨F, ρ, through, moves, lift, fun y => ?_⟩
  let s := e.p.sheet y
  exact h.isHolomorphicMap
    { continuousAt _ hξ := F.continuous.continuousAt.comp (s.continuousAt hξ)
      exists_analyticAt _ hξ := ⟨_, hg.analyticAt_comp_sheet hξ, .of_forall fun ξ => lift (s ξ)⟩ }
end
