import Conjectures.Erdos.MerelAllDimensions.M112
import Conjectures.Erdos.MerelAllDimensions.M118
import Conjectures.Goldbach.Ogp16Subquotient.Isolation

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted from lsernau/abc-lean, Alpöge et al., revision
6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Selected sections, changed scopes and replaced size automation.
-/

-- Lib.Hermitian.PeriodMap.Branch
section
alias subqFunext := funext
open Matrix Set Submodule MvPolynomial

noncomputable section

namespace HermitianDatum

variable {n : ℕ} {D : HermitianDatum n} {Λ : Subgroup D.aut} {W B : Set (Fin n → ℝ)}
  {b : Fin n → ℝ}

variable (D Λ B) in

structure IsBranch : Prop extends D.IsAnalyticallyIrreducible B where
  
  ad_sub_mem : ∀ x ∈ B, ∀ x' ∈ B, D.ad ℝ (x - x') ∈
    span ℝ ((D.autMatrix ℝ · - 1) '' ↑(Λ ⊓ MulAction.stabilizer D.aut B))

theorem IsBranch.ad_mem (branch : D.IsBranch Λ B) {R : Type} [CommRing R] [Algebra ℚ R] {z}
    (hz : z ∈ (rationalDirection B).piBaseChange R) :
    D.ad R z ∈ span R ((D.autMatrix R · - 1) '' ↑(Λ ⊓ MulAction.stabilizer D.aut B)) := by
  -- Let `G K` be the set of the `γ - 1` over `K`. Its span is the extension of the rational span.
  let G (K : Type) [CommRing K] := (D.autMatrix K · - 1) '' ↑(Λ ⊓ MulAction.stabilizer D.aut B)
  have extension (K : Type) [CommRing K] [Algebra ℚ K] :
      spanOver ℚ K (span ℚ (G ℚ)) = span K (G K) := by
    let ι := (Algebra.ofId ℚ K).mapMatrix (m := Fin n).toLinearMap
    change span K ((span ℚ (G ℚ)).map ι).carrier = _
    simp [G, ι, autMatrix, map_span, image_image, Matrix.map_sub _ (map_sub _), Function.comp_def]
  -- So `B - B` lies in the real span of the rational `a` with `ad a` in the span of `G ℚ`.
  have rational : rationalDirection B ≤ (span ℚ (G ℚ)).comap (D.ad ℚ) :=
    rationalDirection_le_iff.2 fun x hx x' hx' ↦
      D.mem_piBaseChange_comap_ad_iff.2 ((extension ℝ).ge (branch.ad_sub_mem x hx x' hx'))
  exact (extension R).le (D.mem_piBaseChange_comap_ad_iff.1 (piBaseChange_mono rational hz))

theorem IsBranch.lie_mem (branch : D.IsBranch Λ B) {R : Type} [CommRing R] [Algebra ℚ R]
    {V : Submodule R (Fin n → R)} {ξ z}
    (mem : ∀ γ ∈ Λ ⊓ MulAction.stabilizer D.aut B, D.autMatrix R γ *ᵥ ξ - ξ ∈ V)
    (hz : z ∈ (rationalDirection B).piBaseChange R) : ⁅z, ξ⁆ ∈ V :=
  span_le (p := V.comap ((mulVecBilin R R).flip ξ)).2
    (forall_mem_image.2 fun γ hγ ↦ by simpa [sub_mulVec] using mem γ hγ) (branch.ad_mem hz)

theorem IsBranch.isSliceDirection (branch : D.IsBranch Λ B) (hb : b ∈ B) :
    D.IsSliceDirection (rationalDirection B) b :=
  -- For `x ∈ B` the vectors `γ x - x` are differences of points of `B`.
  isSliceDirection_rationalDirection branch.subset_domain hb fun _ ha x hx ↦ branch.lie_mem
    (fun _ ⟨_, keeps⟩ ↦ sub_mem_realSpan_rationalDirection (keeps.le ⟨x, hx, rfl⟩) hx) ha

theorem isBranch_range {ι : Type} [Fintype ι] {p : UniversalCover ι}
    {G : Subgroup (deck p)} [G.FiniteIndex] {f : p.Y → D.domain}
    (holomorphic : ∀ x, D.IsHolomorphicMap ((f ·) ∘ p.sheet x) (p.sheet x).source)
    {ρ : G →* Λ} (equivariant : ∀ δ x, f (δ • x) = ρ δ • f x) : D.IsBranch Λ (range (f ·)) where
  toIsAnalyticallyIrreducible := by
    -- The identity theorem holds on the cover, a connected Baire space.
    have analytic : p.Analytic ℝ (f · |>.1) := fun x ↦
      (holomorphic x).analyticOnNhd _ (p.mem_sheet_source x)
    refine isAnalyticallyIrreducible_range analytic.continuous (f · |>.2) fun g hg _ => ?_
    have pulled : p.Holomorphic (g ∘ (f ·)) := hg.holomorphic_comp holomorphic
    exact pulled.eq_of_eventually_eq
  ad_sub_mem := by
    -- The monodromy keeps the image.
    rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩
    have keeps (δ) : (ρ δ).1 • range (f · |>.1) = range (f · |>.1) := by
      rw [smul_set_range, ← (MulAction.surjective δ).range_comp (f · |>.1)]
      exact congrArg range (subqFunext fun z ↦ congrArg Subtype.val (equivariant δ z).symm)
    -- Apply the theorem to the Hodge local system on `𝔤`, whose operators are `2 ad (f x)`.
    have double : (2 : ℝ) • D.ad ℝ (f x) - (2 : ℝ) • D.ad ℝ (f x') ∈ _ :=
      (hodgeSystem (ρ := Λ.subtype.comp ρ) equivariant holomorphic).K_sub_mem_span x x'
    rw [← smul_sub, ← map_sub, smul_mem_iff _ two_ne_zero] at double
    refine span_mono (range_subset_iff.2 fun δ ↦ ?_) double
    exact ⟨ρ δ, ⟨(ρ δ).2, keeps δ⟩, rfl⟩

theorem IsBranch.subset_orbit_slice {P : D.Model} (branch : D.IsBranch Λ B) (hb : b ∈ B)
    (dense : ∀ V, P.toQuasiProjectiveModel.IsClosed V → B ⊆ V → W ⊆ V) :
    W ⊆ Zariski.orbit P.Γ (D.slice (rationalDirection B) b) :=
  dense _ (P.isClosed_orbit_slice (branch.isSliceDirection hb).1)
    ((subset_slice_rationalDirection branch.subset_domain hb).trans Zariski.subset_orbit)

theorem IsBranch.rationalDirection_eq {P : D.Model} {U y} (branch : D.IsBranch Λ B) (hb : b ∈ B)
    (hU : D.IsSliceDirection U y) (inside : B ⊆ D.slice U y)
    (dense : ∀ V, P.toQuasiProjectiveModel.IsClosed V → B ⊆ V → D.slice U y ⊆ V) :
    rationalDirection B = U := by
  -- The translates of the slice in the direction of `B` cover `S`, which is irreducible. So one
  -- translate covers it. Compare dimensions.
  obtain ⟨γ, covers⟩ := hU.isAnalyticallyIrreducible_slice.exists_subset_slice
    (branch.isSliceDirection hb).1 (branch.subset_orbit_slice hb dense)
  have ge : U ≤ γ.1 • rationalDirection B :=
    hU.rationalDirection_eq.ge.trans (rationalDirection_le_of_subset_slice covers)
  exact eq_of_le_of_finrank_le (rationalDirection_le_of_subset_slice inside)
    ((finrank_mono ge).trans_eq finrank_smul)

namespace Model

variable {P : D.Model}

theorem subset_of_etaleChart {V : Set (Fin n → ℝ)} (hV : P.toQuasiProjectiveModel.IsClosed V)
    (subset : W ⊆ D.domain) (Z : EtaleChart (P.toQuasiProjectiveModel.ideal W))
    (above : ∀ z, ∃ p ∈ V, Proportional (P.θ p) (Z.φ.coords z)) : W ⊆ V := by
  -- An equation `F` of `V` vanishes on the chart, so lies in the ideal by the Nullstellensatz.
  refine fun x hx => hV.mem_of_proportional_of_mem_zeroLocus (subset hx) .rfl fun F hF => ?_
  have := Z.finiteEtale.etale.smooth
  have zero : Z.φ F = 0 := IsAlgClosed.eq_zero_of_forall_algHom_eq_zero (k := ℂ)
    fun z => (Z.φ.eval_coords z F).symm.trans (hF _ (above z))
  exact Z.ker_eq.le zero _ ⟨x, hx, .rfl⟩

theorem exists_isBranch (hW : P.toQuasiProjectiveModel.IsSubvariety W) {U y}
    (hU : D.IsNormalisedSubalgebra U y) (covers : W ⊆ Zariski.orbit P.Γ (D.slice U y)) :
    ∃ B ⊆ W ∩ D.slice U y, D.IsBranch P.Γ B ∧ B.Nonempty ∧
      ∀ V, P.toQuasiProjectiveModel.IsClosed V → B ⊆ V → W ⊆ V := by
  -- A chart `Z` maps onto a dense part of the cone over `W`. Lift this map from the universal cover
  -- `e` of `Z` to the domain.
  have subset_domain : W ⊆ D.domain := hW.isClosed.subset
  have : (P.toQuasiProjectiveModel.ideal W).IsPrime :=
    (QuasiProjectiveModel.isSubvariety_iff.1 hW).2
  obtain ⟨Z, mem_cone, -⟩ :=
    P.toQuasiProjectiveModel.exists_etaleChart (coneOver_mono subset_domain)
  obtain ⟨e⟩ := ComplexPoint.nonempty_cover Z.finiteEtale
  obtain ⟨z₀⟩ : Nonempty e.Y := inferInstance
  obtain ⟨x₀, mem₀, start⟩ := mem_cone (e z₀)
  obtain ⟨F, ρ, -, equivariant : ∀ δ z, F (δ • z) = ρ δ • F z,
      lift : ∀ z, Proportional (P.θ (F z)) (Z.φ.coords (e z)), holomorphic⟩ :=
    P.isLocalEmbedding.exists_equivariant_lift P.isUniformization e mem_cone
      (x₀ := ⟨x₀, mem₀⟩) start
  -- The image of the lift is irreducible and lies in `W`, so in some translate `γ S`.
  have mem {z} {p : D.domain} (above : Proportional (P.θ p) (Z.φ.coords z)) : p.1 ∈ W :=
    hW.isClosed.mem_of_proportional_of_mem_zeroLocus p.2 above (Z.coords_mem_zeroLocus z)
  obtain ⟨γ, inside⟩ := (isBranch_range holomorphic equivariant).1
    |>.exists_subset_slice hU (range_subset_iff.2 fun z ↦ covers (mem (lift z)))
  rw [slice_smul γ.1] at inside
  -- The map `f = γ⁻¹ F` is a lift too, for the conjugate monodromy. Its image `B` lies in `S`.
  let f (z) : D.domain := γ⁻¹ • F z
  let B := range (f · |>.1)
  replace lift (z) : Proportional (P.θ (f z)) (Z.φ.coords (e z)) :=
    (P.proportional_act γ⁻¹.2 (F z).2).symm.trans (lift z)
  have branch : D.IsBranch P.Γ B := isBranch_range (ρ := (MulAut.conj γ⁻¹).toMonoidHom.comp ρ)
    (fun z ↦ (holomorphic z).mulVec (isRealAut_coe γ⁻¹.1).toIsMorphism)
    (by simp [f, equivariant, mul_smul])
  replace inside (z) : (f z).1 ∈ D.slice U y := mem_smul_set_iff_inv_smul_mem.1 (inside ⟨z, rfl⟩)
  refine ⟨B, range_subset_iff.2 fun z ↦ ⟨mem (lift z), inside z⟩, branch, range_nonempty _, ?_⟩
  -- All of `Z` lies over `B`, hence over any closed set `V` that contains `B`.
  exact fun V closed contains ↦ subset_of_etaleChart closed subset_domain Z
    (e.surjective.forall.2 fun z ↦ ⟨f z, contains ⟨z, rfl⟩, lift z⟩)

variable (P) in

theorem isBranch_slice {U y} (hU : D.IsSliceDirection U y) : D.IsBranch P.Γ (D.slice U y) := by
  -- Let `B ⊆ S` be a dense branch of `Γ S`. It has the direction `U`.
  obtain ⟨B, inside, branch, ⟨b, hb⟩, dense⟩ :=
    exists_isBranch (P.isSubvariety_orbit_slice hU.1) hU.1 subset_rfl
  replace inside : B ⊆ D.slice U y := inside.trans inter_subset_right
  have same : rationalDirection B = U := branch.rationalDirection_eq hb hU inside
    fun V closed contains ↦ Zariski.subset_orbit.trans (dense V closed contains)
  -- What keeps `B` keeps its direction `U`, hence the slice `S` through its points.
  have keeps : MulAction.stabilizer D.aut B ≤ MulAction.stabilizer D.aut (D.slice U y) := by
    intro ε (keeps : ε • B = B)
    have stable : ε • U = U := by
      rw [← same, Subgroup.smul_def, int_smul_eq_map, ← rationalDirection_image,
        map_intCast_map_ratCast]
      exact congrArg rationalDirection keeps
    calc ε • D.slice U y
      _ = D.slice U (ε • b) := by
        rw [← slice_eq_of_mem (inside hb), ← slice_smul ε, stable]
      _ = D.slice U y := slice_eq_of_mem (inside (keeps.le ⟨b, hb, rfl⟩))
  refine ⟨hU.isAnalyticallyIrreducible_slice, fun x hx x' hx' ↦
    span_mono (image_mono (inf_le_inf_left _ keeps)) (branch.ad_mem ?_)⟩
  simpa [same] using! sub_mem hx.2 hx'.2

end Model

end HermitianDatum
end
end

-- Lib.Hermitian.Slice.Transport
section
open Matrix Set Pointwise FiniteAdele

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : ℂ ≃+* ℂ} {g u : T.K}
  {x y z b : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)} {B S W : Set (Fin n → ℝ)}

theorem Marking.isConjugate (marking : T.Marking σ x y u) :
    T.baseModel.toQuasiProjectiveModel.IsConjugate σ x y :=
  ⟨(T.mem_of_marking marking).1, (T.mem_of_marking marking).2, T.proportional_of_marking marking⟩

theorem exists_isConjugate (fixes : σ T.ζ = T.ζ) (x) (hx : x ∈ D.domain) :
    ∃ y, T.baseModel.toQuasiProjectiveModel.IsConjugate σ x y :=
  have ⟨y, _, marking⟩ := T.exists_marking σ fixes x hx
  ⟨y, marking.isConjugate⟩

theorem isSubvariety_conjugate (fixes : σ T.ζ = T.ζ)
    (hW : T.baseModel.toQuasiProjectiveModel.IsSubvariety W) :
    T.baseModel.toQuasiProjectiveModel.IsSubvariety
      (T.baseModel.toQuasiProjectiveModel.conjugate σ W) ∧
      T.baseModel.toQuasiProjectiveModel.dim (T.baseModel.toQuasiProjectiveModel.conjugate σ W) =
        T.baseModel.toQuasiProjectiveModel.dim W :=
  hW.conjugate (exists_isConjugate fixes) (exists_isConjugate (σ.symm_apply_eq.2 fixes.symm))

variable (T σ u z S) in

def MapsNear : Prop := u ∈ closure {v | ∃ p ∈ S, T.Marking σ z p v}

variable (hU : D.IsNormalisedSubalgebra U y)
include hU

theorem MapsNear.exists_isAdelicImage_mem_closure (near : T.MapsNear σ u z (D.slice U y))
    (marking : T.Marking σ z x (g * u)) :
    ∃ V, D.IsNormalisedSubalgebra V x ∧ U.IsAdelicImage g.1 V ∧ g ∈ closure
      (T.markingOfΓ '' {γ | γ.1 • U = V ∧ γ.1 • D.slice U y = D.slice V x}) := by
  -- If `v` is a marking of `z` into `S`, then `γ = g u v⁻¹` has `x ∈ γ S`. So `x` normalises `γ U`,
  -- which leaves a finite set `𝒱` of subalgebras.
  let A (V) := T.markingOfΓ '' {γ | γ.1 • U = V ∧ γ.1 • D.slice U y = D.slice V x}
  let 𝒱 := {V | D.IsNormalisedSubalgebra V x ∧ D.den V = D.den U}
  have finite : 𝒱.Finite :=
    finite_setOf_isNormalisedSubalgebra_den_eq (T.mem_of_marking marking).2 _
  have maps : MapsTo (g * u * ·⁻¹) {v | ∃ p ∈ D.slice U y, T.Marking σ z p v} (⋃ V ∈ 𝒱, A V) := by
    rintro v ⟨p, hp, at_z⟩
    obtain ⟨γ, rfl, eq : g * u = T.markingOfΓ γ * v⟩ := exists_eq_act_of_marking at_z marking
    have mem : γ.1 • U ∈ 𝒱 :=
      ⟨(hU.of_mem_slice hp).smul γ.1, (isMorphism_of_mem_aut γ.1.2).den_smul⟩
    exact mem_biUnion mem
      ⟨γ, ⟨rfl, by rw [slice_smul, slice_eq_of_mem hp]⟩, by simp [eq]⟩
  -- Let `v` tend to `u`. The closure of a finite union is the union of the closures.
  obtain ⟨V, ⟨hV, -⟩, limit⟩ : ∃ V ∈ 𝒱, g ∈ closure (A V) := by
    simpa [finite.closure_biUnion] using maps.closure (by fun_prop) near
  -- The members of `A V` carry `U` onto `V`. This is an equation for the projections, so `g` does
  -- too.
  have closed : IsClosed {k : T.K | U.IsAdelicImage k.1 V} := by
    simp only [isAdelicImage_iff_semiconjBy hU hV]
    exact isClosed_eq (by fun_prop) (by fun_prop)
  refine ⟨V, hV, closed.closure_subset_iff.2 ?_ limit, limit⟩
  rintro _ ⟨γ, ⟨rfl, -⟩, rfl⟩
  exact isAdelicImage_markingOfΓ γ

theorem MapsNear.prod_slice_pairAlgebra (near : T.MapsNear σ u z (D.slice U y))
    (marking : T.Marking σ b y u) (V) : (T.prod T).MapsNear σ (T.prodMarking T (u, u))
      (Fin.append z b) ((D.prod D).slice (pairAlgebra U V) (Fin.append y y)) := by
  -- Apply the continuous map `v ↦ (v, u)` to markings `v` that tend to `u`.
  have continuous : Continuous fun v ↦ T.prodMarking T (v, u) :=
    (T.continuous_prodMarking T).comp (by fun_prop)
  refine map_mem_closure (f := fun v ↦ T.prodMarking T (v, u)) continuous near
    fun v ⟨p, hp, at_z⟩ ↦ ?_
  -- If `v` is a marking from `z` to `p`, then `(v, u)` is one from `(z, b)` to `(p, y)`. This point
  -- lies in the slice: `(p, y) - (y, y) = (p - y, 0)` is in `R_ℝ`, as `p - y` is in `U_ℝ`.
  have mem : Fin.append p y - Fin.append y y ∈ (pairAlgebra U V).realSpan := by
    simpa [Fin.append_sub_append, append_mem_piBaseChange_pairAlgebra] using hp.2
  exact ⟨Fin.append p y, ⟨append_mem_domain_prod.2 ⟨hp.1, hU.mem⟩, mem⟩, marking_prod at_z marking⟩

theorem conj_mulVec_sub_mem (near : ∀ z ∈ B, T.MapsNear σ u z (D.slice U y)) (hb : b ∈ B)
    (marking : T.Marking σ b y u) {δ : T.Γ} (keeps : δ.1 • B = B) {a}
    (ha : a ∈ U.normalizer.adelicSpan) :
    (u * T.markingOfΓ δ * u⁻¹).1.1 *ᵥ a - a ∈ U.adelicSpan := by
  -- Put `g = u δ u⁻¹`. Then `g ^ k u = u δ ^ k` is a marking to `y` from the point `δ ^ (-k) b` of
  -- `B`.
  set g := u * T.markingOfΓ δ * u⁻¹
  let pair : T.K × T.K →* (T.prod T).K := T.prodMarking T
  have powers (k : ℕ) : ∃ c ∈ B, T.Marking σ c y (g ^ k * u) := by
    have keeps_pow : (δ ^ k)⁻¹.1 ∈ MulAction.stabilizer _ B := inv_mem (pow_mem keeps k)
    exact ⟨_, keeps_pow.le ⟨b, hb, rfl⟩,
      by simpa [g, conj_pow] using marking_act_left marking (δ ^ k)⁻¹⟩
  -- So the `(g, 1) ^ k` map the algebra `R` of pairs onto subalgebras normalised by `(y, y)`, and
  -- `(g, 1)` keeps `R`.
  let R := pairAlgebra U U.normalizer
  have hR : (D.prod D).IsNormalisedSubalgebra R (Fin.append y y) := hU.pairAlgebra
    (self_mem_slice hU.mem) Submodule.isSubalgebra_normalizer le_rfl hU.mem_realSpan_normalizer
  have fixed : R.IsAdelicImage (pair (g, 1)).1 R := by
    refine isAdelicImage_self_of_pow (y := Fin.append y y) fun k ↦ ?_
    obtain ⟨c, hc, at_c⟩ := powers k
    have at_pair : (T.prod T).Marking σ (Fin.append c b) (Fin.append y y)
        (pair (g, 1) ^ k * pair (u, u)) := by
      simpa [← map_pow, ← map_mul] using! marking_prod at_c marking
    obtain ⟨V, hV, image, -⟩ :=
      ((near c hc).prod_slice_pairAlgebra hU marking _).exists_isAdelicImage_mem_closure hR at_pair
    exact ⟨V, hV, image⟩
  -- Thus `(g a, a) ∈ R`.
  have image : directSum finSumFinEquiv (g.1.1, 1) *ᵥ Fin.append a a ∈ R.adelicSpan :=
    fixed.le ⟨_, append_mem_piBaseChange_pairAlgebra.2 ⟨by simp, ha⟩, rfl⟩
  rw [directSum_mulVec_append, append_mem_piBaseChange_pairAlgebra, one_mulVec] at image
  exact image.1

variable (fixes : σ T.ζ = T.ζ)
  (subset : B ⊆ T.baseModel.toQuasiProjectiveModel.conjugate σ.symm
    (Zariski.orbit T.Γ (D.slice U y)))
include fixes subset

theorem exists_mapsNear (hB : D.IsAnalyticallyIrreducible B) :
    ∃ c ∈ B, ∃ q ∈ D.slice U y, ∃ w, T.Marking σ c q w ∧
      ∀ z ∈ B, T.MapsNear σ w z (D.slice U y) := by
  -- On a model `Q N` of level `N` let `σ` act by `z ↦ p N z`: the coordinates of `p N z` are `σ` of
  -- holomorphic functions `f N` of `z`, and the markings `v N z` lie in one class `a N` modulo `N`.
  choose Q f a (le : ∀ N : ℕ+, (Q N).Γ ≤ T.Γ ⊓ D.congruenceSubgroup N) holomorphic partner using
    fun N : ℕ+ ↦ T.exists_model σ fixes N
  choose! p v (marking : ∀ N, ∀ z ∈ D.domain, T.Marking σ z (p N z) (v N z))
    (congr : ∀ N : ℕ+, ∀ z ∈ D.domain, v N z / a N ∈ T.K.level N)
    (same : ∀ N, ∀ z ∈ D.domain, Proportional (σ ∘ f N z) ((Q N).θ (p N z))) using partner
  -- So the preimages `A` of the orbits `W N γ` of the translates of `S` are analytic.
  let W (N) (γ : T.Γ) := Zariski.orbit (Q N).Γ (γ.1 • D.slice U y)
  have closed (N γ) : (Q N).toQuasiProjectiveModel.IsClosed (W N γ) := by
    simpa only [slice_smul] using (Q N).isClosed_orbit_slice (hU.smul γ.1)
  let A (i : ℕ+ × T.Γ) := p i.1 ⁻¹' W i.1 i.2
  have analytic (i) : D.periodDomain.IsAnalytic (A i) :=
    (closed i.1 i.2).isAnalytic_preimage (holomorphic i.1)
      (fun z hz ↦ (T.mem_of_marking (marking i.1 z hz)).2) (same i.1)
  -- Take a point `c` of `B` that is generic for these sets, and a marking `w` from it into `S`.
  obtain ⟨c, mem, generic : ∀ i, c ∈ A i → B ⊆ A i⟩ := hB.exists_generic analytic
  have hc : c ∈ D.domain := hB.subset_domain mem
  obtain ⟨q, hq, image⟩ : ∃ q ∈ D.slice U y, Proportional (σ ∘ T.θ c) (T.θ q) := by
    obtain ⟨_, ⟨γ, hγ, q, hq, rfl⟩, conjugate⟩ := subset mem
    exact ⟨q, hq, conjugate.symm.comp_coords.trans (T.proportional_act hγ hq.1).symm⟩
  obtain ⟨w, at_c : T.Marking σ c q w⟩ := exists_marking_of_proportional fixes hc hq.1 image
  refine ⟨c, mem, q, hq, w, at_c, fun z hz ↦ mem_closure_iff.2 fun N ↦ ?_⟩
  -- Write `p N c = γ q`. As `c` is generic, `p N z = δ γ x` lies in `W N γ` too.
  obtain ⟨γ, p_eq : p N c = γ.1 • q, v_eq : v N c = T.markingOfΓ γ * w⟩ :=
    exists_eq_act_of_marking at_c (marking N c hc)
  have c_mem : c ∈ A (N, γ) := Zariski.subset_orbit ⟨q, hq, p_eq.symm⟩
  obtain ⟨δ, hδ : δ ∈ (Q N).Γ, _, ⟨x, hx : x ∈ D.slice U y, rfl⟩,
      eq : δ • γ.1 • x = p N z⟩ := generic (N, γ) c_mem hz
  replace hz : z ∈ D.domain := hB.subset_domain hz
  -- Undo `γ` and the element `δ` of level `N`.
  lift δ to T.Γ using (le N hδ).1
  have back : T.Marking σ z x (T.markingOfΓ (δ * γ)⁻¹ * v N z) := by
    simpa [← eq, ← mul_smul] using marking_act_right (marking N z hz) (δ * γ)⁻¹
  -- Modulo `N` we have `δ ≡ 1` and `v N z ≡ v N c = γ w`, so this marking is `w`.
  have level : (T.markingOfΓ δ : T.K ⧸ T.K.level N) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (markingOfΓ_mem_level.2 (le N hδ).2)
  have constant : (v N z : T.K ⧸ T.K.level N) = v N c := QuotientGroup.eq_iff_div_mem.2 <| by
    simpa using div_mem (congr N z hz) (congr N c hc)
  have congruent : (w : T.K ⧸ T.K.level N) = ↑(T.markingOfΓ (δ * γ)⁻¹ * v N z) := by
    simp [level, constant, v_eq]
  exact ⟨_, ⟨x, hx, back⟩, congruent⟩

open Submodule in

theorem exists_mapsNear_smul_le (branch : D.IsBranch T.Γ B) :
    ∃ u, (∀ z ∈ B, T.MapsNear σ u z (D.slice U y)) ∧
      u.1 • (rationalDirection B).adelicSpan ≤ U.adelicSpan := by
  -- Take a marking `u` from `b ∈ B` to `x ∈ S` that serves. Let `E` be the image under `u` of the
  -- direction of `B`, and `N` the normaliser of `U`.
  obtain ⟨b, hb, x, hx, u, marking, near⟩ := exists_mapsNear hU fixes subset branch.1
  refine ⟨u, near, ?_⟩
  rw [← slice_eq_of_mem hx] at near
  set E := u.1 • (rationalDirection B).adelicSpan
  let N := U.normalizer.adelicSpan
  -- If `u r ∈ N`, the module `u⁻¹ U` contains the `δ r - r` with `δ B = B`, so also `[a, r]` for
  -- `a` in the direction of `B`.
  have bracket : ⁅E, N⁆ ≤ U.adelicSpan := by
    refine lie_le_iff.2 ?_
    rintro _ ⟨a, ha, rfl⟩ r hr
    obtain ⟨r, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.1.isUnit r
    refine mem_of_eq_of_mem (u.2.1.mulVec_lie a r).symm <|
      branch.lie_mem (V := U.adelicSpan.comap u.1.1.mulVecLin) (fun δ ⟨hδ, keeps⟩ ↦ ?_) ha
    simpa [mul_assoc, mulVec_sub, -coe_units_inv] using!
      conj_mulVec_sub_mem (hU.of_mem_slice hx) near hb marking (δ := ⟨δ, hδ⟩) keeps hr
  -- As `U ≤ N`, the module `E` normalises `U`. It is semisimple, so is spanned by its brackets.
  have normal : E ≤ N := fun _ ha ↦ D.transporter_piBaseChange.le fun _ hr ↦
    lie_le_iff.1 bracket _ ha _ (piBaseChange_mono hU.le_normalizer hr)
  have perfect : ⁅E, E⁆ = E := by
    refine (u.2.1.bracket_map ..).trans (congrArg _ ?_)
    rw [D.bracket_piBaseChange, (branch.isSliceDirection hb).isSemisimpleSubalgebra.perfect]
  calc E = ⁅E, E⁆ := perfect.symm
    _ ≤ ⁅E, N⁆ := lie_mono le_rfl normal
    _ ≤ U.adelicSpan := bracket

end HermitianDatum.CongruenceTower
end

-- Lib.Hermitian.SliceConjugation.Slice
section
open Matrix Pointwise Set Submodule

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : ℂ ≃+* ℂ} {y y' : Fin n → ℝ}
  {u : T.K} {U V : Submodule ℚ (Fin n → ℚ)}

theorem exists_isAdelicImage_slice (marking : T.Marking σ y y' u) (hU : D.IsSliceDirection U y) :
    ∃ V, D.IsNormalisedSubalgebra V y' ∧ U.IsAdelicImage u.1 V ∧
      ∀ z ∈ D.slice U y, T.MapsNear σ u z (D.slice V y') := by
  -- Take a dense branch `B`, with direction `U'`, of the conjugate `W` of the orbit of the slice
  -- `S`.
  set S := D.slice U y
  let W := T.baseModel.toQuasiProjectiveModel.conjugate σ (Zariski.orbit T.Γ S)
  have fixes := T.map_ζ_of_marking marking
  have fixes' := T.map_ζ_of_marking (T.marking_symm marking)
  have hW : T.baseModel.toQuasiProjectiveModel.IsSubvariety W :=
    (isSubvariety_conjugate fixes (T.baseModel.isSubvariety_orbit_slice hU.1)).1
  obtain ⟨B, inside, branch, ⟨b, hb⟩, dense⟩ :=
    Model.exists_isBranch hW (isNormalisedSubalgebra_top hU.mem) fun _ hz ↦
      Zariski.subset_orbit ⟨hW.isClosed.subset hz, by simp⟩
  let U' := rationalDirection B
  have hU' : D.IsNormalisedSubalgebra U' b := (branch.isSliceDirection hb).1
  -- As `σ⁻¹` takes `B` into the translates of `S`, some marking maps `U'` into `U`.
  obtain ⟨w', -, back : w'.1 • U'.adelicSpan ≤ U.adelicSpan⟩ :=
    exists_mapsNear_smul_le hU.1 fixes' (inside.trans inter_subset_left) branch
  -- Conversely `σ` takes `S` into the translates of the slice of `U'`, and `S` is a branch of its
  -- orbit. So some marking `w` maps `U` into `U'`, hence onto it.
  have receives :
      S ⊆ T.baseModel.toQuasiProjectiveModel.conjugate σ.symm
        (Zariski.orbit T.Γ (D.slice U' b)) := by
    intro z hz
    obtain ⟨p, conjugate⟩ := exists_isConjugate fixes z hz.1
    have mem : p ∈ W := ⟨z, Zariski.subset_orbit hz, conjugate⟩
    exact ⟨p, branch.subset_orbit_slice hb dense mem, conjugate.symm⟩
  obtain ⟨w, near : ∀ z ∈ S, T.MapsNear σ w z (D.slice U' b),
      forth : w.1 • (rationalDirection S).adelicSpan ≤ U'.adelicSpan⟩ :=
    exists_mapsNear_smul_le hU' fixes receives (T.baseModel.isBranch_slice hU)
  rw [hU.rationalDirection_eq] at forth
  have onto : U.IsAdelicImage w.1 U' := smul_eq_of_smul_le forth back
  -- Write `u = g w`. Then `g` maps `U'` onto a translate `V`.
  obtain ⟨g, rfl⟩ : ∃ g, u = g * w := ⟨u * w⁻¹, by simp⟩
  obtain ⟨V, hV, image : U'.IsAdelicImage g.1 V, limit⟩ :=
    (near y (self_mem_slice hU.mem)).exists_isAdelicImage_mem_closure hU' marking
  refine ⟨V, hV, onto.trans image, fun z hz ↦ ?_⟩
  -- If `γ` near `g` takes the slice of `U'` to that of `V`, and `v` near `w` is a marking into the
  -- first, then `γ v` is one into the second.
  refine map_mem_closure₂ continuous_mul limit (near z hz) ?_
  rintro _ ⟨γ, ⟨-, moves⟩, rfl⟩ v ⟨p, hp, at_z : T.Marking σ z p v⟩
  exact ⟨γ • p, moves.le ⟨p, hp, rfl⟩, marking_act_right at_z γ⟩

end HermitianDatum.CongruenceTower
end

-- Lib.Hermitian.SliceConjugation.Hecke
section
open Matrix FiniteAdele

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : ℂ ≃+* ℂ} {y y' : Fin n → ℝ}
  {u : T.K} {a : Fin n → ℚ}

theorem exists_rational_conj_of_mulVec_eq (marking : T.Marking σ y y' u) {α}
    (hα : α ∈ D.rationalGroup) (fixes : α.1.map (Rat.castHom ℝ) *ᵥ y = y) :
    ∃ β : Matrix _ _ ℚ, Commute (D.ad ℝ y') (β.map (Rat.castHom ℝ)) ∧
      SemiconjBy u.1.1 (α.1.map ofRat) (β.map ofRat) := by
  -- The datum is faithful, so `𝔤` is a slice direction. So is its image under `a ↦ (a, α a)`, the
  -- graph of `α`.
  have graph : (D.prod D).IsSliceDirection (graphOn ⊤ α.1) (Fin.append y y) := by
    simpa only [← Rat.coe_castHom, map_graphMatrix, graphMatrix_mulVec, fixes] using!
      (T.isFaithful.isSliceDirection_top (T.mem_of_marking marking).1).map
        hα.isMorphism_graphMatrix
  -- So the pair `(u, u)` carries the graph onto a rational subalgebra `G` that `(y', y')`
  -- normalises. Its span is the graph of `u α u⁻¹`, which is therefore a rational matrix `β`.
  obtain ⟨G, hG : (D.prod D).IsNormalisedSubalgebra G (Fin.append y' y'), image, -⟩ :=
    exists_isAdelicImage_slice (marking_prod marking marking) graph
  have span : G.adelicSpan = graphOn ⊤ (u.1.1 * α.1.map ofRat * u.1⁻¹.1) := by
    rw [← image, Submodule.adelicSpan, piBaseChange_graphOn, Submodule.piBaseChange_top]
    exact directSum_smul_graphOn_eq_iff.2 (Units.inv_mul_cancel_right ..).symm
  obtain ⟨β, rfl, conj⟩ := exists_eq_graphOn span
  refine ⟨β, ext_iff_mulVec.2 fun x ↦ ?_, (Units.mul_inv_eq_iff_eq_mul _).1 conj⟩
  -- The bracket of `(y', y')` with `(x, β x)` lies in the graph of `β`.
  have mem : Fin.append x (β.map (↑) *ᵥ x) ∈ (graphOn ⊤ β).realSpan := by
    simp [append_mem_realSpan_graphOn]
  simpa [LieLattice.append_lie_append, append_mem_realSpan_graphOn, ← mulVec_mulVec] using!
    hG.ad_mem _ mem

theorem exists_mulVec_eq_of_mem_stabilizer (marking : T.Marking σ y y' u)
    (ha : a ∈ D.stabilizer y) : ∃ b ∈ D.stabilizer y', u.1.1 *ᵥ ofRat ∘ a = ofRat ∘ b := by
  -- `ad a = p(α)` for an automorphism `α` that fixes `y`, so its conjugate is the rational matrix
  -- `M = p(β)`, where `β` commutes with `ad y'`. Let `b` be its projection to `𝔤` for the trace
  -- form.
  obtain ⟨α, hα, fixes, mem⟩ :=
    exists_mem_rationalGroup_ad_mem_adjoin (T.mem_of_marking marking).1 ha
  obtain ⟨p, hp : p.aeval α.1 = D.ad ℚ a⟩ := Algebra.adjoin_mem_exists_aeval _ _ mem
  obtain ⟨β, commute, conj⟩ := exists_rational_conj_of_mulVec_eq marking hα fixes
  have perfect := D.isKilling.isUnit_killing
  let M := p.aeval β
  refine ⟨D.killingProj ℚ M, ?_, ?_⟩
  · -- The projection is a map of `𝔤`-modules, and `M` commutes with `ad y'`.
    have central : M.map (Rat.castHom ℝ) * D.ad ℝ y' = D.ad ℝ y' * M.map (Rat.castHom ℝ) := by
      rw [map_aeval, aeval_intertwine commute.symm]
    rw [mem_stabilizer_iff, ← Rat.coe_castHom, D.comp_killingProj (perfect ℚ), lie_eq_zero_comm,
      ← D.killingProj_lie_ad (perfect ℝ), Commute.lie_eq central, map_zero]
  · -- The projection commutes with the automorphism `u`, and `M u = u (ad a)`.
    have conjugate : M.map ofRat * u.1 = u.1 * D.ad _ (ofRat ∘ a) := by
      rw [← D.map_ad, ← hp, map_aeval, map_aeval, aeval_intertwine conj.symm]
    rw [D.comp_killingProj (perfect ℚ), u.2.1.killingProj_eq_mulVec (perfect _) conjugate,
      D.killingProj_ad (perfect _)]

end HermitianDatum.CongruenceTower
end

-- Lib.Hermitian.SliceConjugation.Stable
section
open Matrix Set Submodule FiniteAdele

namespace HermitianDatum.CongruenceTower

variable {n : ℕ} {D : HermitianDatum n} {T : D.CongruenceTower} {σ : ℂ ≃+* ℂ} {y y' : Fin n → ℝ}
    {u : T.K}
  {U : Submodule ℚ (Fin n → ℚ)}

theorem exists_isAdelicImage_of_le_stabilizer (marking : T.Marking σ y y' u)
    (le : U ≤ D.stabilizer y) : ∃ U' ≤ D.stabilizer y', U.IsAdelicImage u.1 U' := by
  -- The marking sends each `a ∈ U` to a rational vector `b a`. Take their span.
  choose! b mem image using fun a (ha : a ∈ U) => exists_mulVec_eq_of_mem_stabilizer marking (le ha)
  refine ⟨span ℚ (b '' U), span_le.2 (image_subset_iff.2 mem), (map_span ..).trans ?_⟩
  rw [adelicSpan, piBaseChange_span, image_image, image_image]
  exact congrArg _ (image_congr image)

theorem Marking.isAdelicImage_stabilizer (marking : T.Marking σ y y' u) :
    (D.stabilizer y).IsAdelicImage u.1 (D.stabilizer y') := by
  obtain ⟨K', le', forth⟩ := exists_isAdelicImage_of_le_stabilizer marking le_rfl
  obtain ⟨K, le, back⟩ := exists_isAdelicImage_of_le_stabilizer (T.marking_symm marking) le_rfl
  rwa [← le'.antisymm (back.symm.mono forth le)]

theorem Marking.map_mulVec_eq (marking : T.Marking σ y y' u) (f f' : FiniteAdele →+* ℂ) {b}
    (hb : b ∈ (D.stabilizer y).complexSpan) : u.1.1.map f *ᵥ b = u.1.1.map f' *ᵥ b := by
  refine LinearMap.eqOn_span (f := mulVecLin _) (g := mulVecLin _)
    (forall_mem_image.2 fun a ha ↦ ?_) hb
  obtain ⟨c, -, eq⟩ := exists_mulVec_eq_of_mem_stabilizer marking ha
  have image (f : FiniteAdele →+* ℂ) : u.1.1.map f *ᵥ (↑) ∘ a = (↑) ∘ c := by
    simpa [Function.comp_def] using (f.comp_mulVec ..).symm.trans congr(f ∘ $eq)
  exact (image f).trans (image f').symm

theorem exists_isNormalisedSubalgebra_isAdelicImage (marking : T.Marking σ y y' u)
    (stable : D.IsNormalisedSubalgebra U y) :
    ∃ U', D.IsNormalisedSubalgebra U' y' ∧ U.IsAdelicImage u.1 U' := by
  -- `U` is the sum of the direction of its slice and a part that fixes `y`. Carry both.
  obtain ⟨E', stable', direction, -⟩ := exists_isAdelicImage_slice marking stable.isSliceDirection
  obtain ⟨K', compact, rest⟩ :=
    exists_isAdelicImage_of_le_stabilizer marking (U := D.stabilizer y ⊓ U) inf_le_left
  have image : U.IsAdelicImage u.1 (E' ⊔ K') := by
    simpa only [stable.rationalDirection_sup_stabilizer_inf] using direction.sup rest
  exact ⟨E' ⊔ K', stable'.sup_of_le_stabilizer compact (image.isSubalgebra stable.isSubalgebra),
    image⟩
end HermitianDatum.CongruenceTower
end

-- New.Shimura.GaloisOrbit.Descent
section
open Matrix NumberField Module IntermediateField HermitianDatum.CongruenceTower

namespace HermitianDatum

variable {n n' : ℕ} {D : HermitianDatum n} {D' : HermitianDatum n'} {T : D.CongruenceTower}
    {T' : D'.CongruenceTower}
  {σ : GrowthScale} {s B : ℕ} {x y : Fin n → ℝ} {x' y' : Fin n' → ℝ} {k : IntermediateField ℚ ℂ}
  {U : Submodule ℚ (Fin n → ℚ)} {φ : ℂ ≃+* ℂ} {u : T.K} {v : T'.K}

theorem IsIsolatedBySubalgebra.of_marking {R} (isolated : D.IsIsolatedBySubalgebra R U x)
    (marking : T.Marking φ x y u) (keeps : U.IsAdelicImage u.1 U) :
    ∃ R', D.IsIsolatedBySubalgebra R' U y ∧ D.den R' = D.den R := by
  obtain ⟨R', stable', image⟩ :=
    exists_isNormalisedSubalgebra_isAdelicImage marking isolated.toIsNormalisedSubalgebra
  -- The marking keeps the denominator, and carries `N(R) ∩ U` onto `N(R') ∩ U` and the stabiliser
  -- of `x` onto that of `y`.
  refine ⟨R', ⟨stable', ?_⟩, image.den_eq⟩
  exact ((image.transporter image).inf keeps).mono marking.isAdelicImage_stabilizer
    isolated.le_stabilizer

theorem IsIsolatedInFiber.of_marking {R} (isolated : D.IsIsolatedInFiber D' R x x')
    (marking : T.Marking φ x y u) (marking' : T'.Marking φ x' y' v) :
    ∃ R', D.IsIsolatedInFiber D' R' y y' ∧ (D.prod D').den R' = (D.prod D').den R := by
  have pair := marking_prod marking marking'
  have keeps : (sndFactor n n').IsAdelicImage (.directSum (u.1, v.1)) (sndFactor n n') := by
    -- The first block `u a` of the image of `(a, b)` vanishes if and only if `a` does.
    simp [Submodule.isAdelicImage_iff, Fin.forall_append, directSum_mulVec_append,
      mem_piBaseChange_sndFactor, Function.comp_def,
      (mulVec_injective_of_isUnit u.1.isUnit).eq_iff' (mulVec_zero _)]
  exact IsIsolatedBySubalgebra.of_marking isolated pair keeps

section

variable (reduces : D.SiegelSetCovers T.Γ (σ s))
include reduces

theorem IsIsolatedBySubalgebra.exists_isDefinedOver
    (isolated : D.IsIsolatedBySubalgebra U ⊤ x) (den : D.den U ≤ σ s) (dim_le : n ≤ σ.dim s)
    [FiniteDimensional ℚ k] (ζ_mem : T.ζ ∈ k) :
    ∃ k₁ ≥ k, T.IsDefinedOver k₁ x ∧ finrank ℚ k₁ ≤ σ (s + 34) * finrank ℚ k := by
  -- Each conjugate `y` of `x` is among the points counted: a subalgebra `U'` isolates it too.
  refine exists_isDefinedOver_of_encard_le ζ_mem isolated.mem reduces
    (D.encard_isIsolatedBySubalgebra_le ⊤ x dim_le) fun _ _ y _ marking => ⟨by simp, ?_⟩
  obtain ⟨U', isolated' : D.IsIsolatedBySubalgebra U' ⊤ y, same : D.den U' = D.den U⟩ :=
    isolated.of_marking marking (by simp [Submodule.isAdelicImage_iff])
  exact ⟨U', isolated', same.trans_le den⟩

theorem IsIsolatedInFiber.exists_isDefinedOver {R} (isolated : D.IsIsolatedInFiber D' R y y')
    (den : (D.prod D').den R ≤ σ s) (reduces' : D'.SiegelSetCovers T'.Γ (σ s))
    (dim_le : n + n' ≤ σ.dim s) (hy : T.IsDefinedOver k y) (ζ_mem : T'.ζ ∈ k) :
    ∃ k₁ ≥ k, T'.IsDefinedOver k₁ y' ∧ finrank ℚ k₁ ≤ σ (s + 34) * finrank ℚ k := by
  have := hy.finiteDimensional
  obtain ⟨γ, hγ, reduced : γ • y ∈ D.siegelSet 1 (σ s)⟩ := reduces hy.mem
  refine exists_isDefinedOver_of_encard_le ζ_mem (append_mem_domain_prod.1 isolated.mem).2 reduces'
    (encard_isIsolatedInFiber_le dim_le reduced) fun φ fixes x' _ marking => ?_
  -- An automorphism `φ` over `k` that takes `y'` to `x'` fixes `y`, so also takes it to `γ y`.
  obtain ⟨u, fixing : T.Marking φ y y u⟩ := hy.exists_marking fixes
  obtain ⟨R', isolated' : D.IsIsolatedInFiber D' R' (γ • y) x', same⟩ :=
    isolated.of_marking (marking_act_right fixing ⟨γ, hγ⟩) marking
  exact ⟨R', isolated', same.trans_le den⟩

end
end HermitianDatum
end
