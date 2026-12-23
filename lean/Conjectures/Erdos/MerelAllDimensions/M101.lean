import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M100

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Shimura.GaloisOrbit.Families.MonomialCurves
section
open MvPolynomial NumberField Size Ramification Set AffineBranch IntermediateField LaurentSeries
open PadicPlace Pointwise
variable {σ : GrowthScale} {H : ℝ}
section
namespace Size
end Size
open Size
variable {κ : Type} {S : κ → ℂ} {c d n X Z q r s : ℕ} {k : IntermediateField ℚ ℂ}
section Orders
variable [NumberField k] {a : Fin d → ℂ} (rational : ∀ i, a i ∈ k)
  (low : affineAbsLogHeight a ≤ σ r * H)
include rational low
theorem Size.outsideFewPlaces_pow_lt_valuation {z : ℂ} (ne : z ≠ 0) {g D : ℕ} (hg : g ≤ H) (hD : 0 < D)
    (growth : IsIntegralOfGrowth g D a z) : OutsideFewPlaces (H / σ (r + 2)) fun w ↦
      w.v.RamificationLE k (σ r) →
        uniformizerSize w.v k ^ (D * σ (r + 3)) < w.v.ring.valuation z := by
  obtain ⟨algebraic, height_le⟩ : IsAlgebraic ℚ z ∧
      absLogHeight₁ z ≤ D * affineAbsLogHeight a + g * Real.log 2 :=
    growth.isAlgebraic_and_absLogHeight₁_le rational
  let A := σ (r + 3)
  have A_pos : 0 < A := σ.one_le _
  have nonneg := g.cast_nonneg.trans hg
  have share := calc σ r * absLogHeight₁ z / (D * A : ℕ)
    _ ≤ σ r * (D * (σ r * H) + H * D) / (D * A) := by
      grw [height_le, Real.log_two_le_one, Nat.one_le_cast.2 hD, Nat.cast_mul, hg, low]
    _ = σ r * (σ r + 1) * (H / A) := by field
    _ ≤ σ (r + 2) * (H / A) := mul_le_mul_of_nonneg_right (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.one_le_cast _ _); positivity)) (by positivity)
  have few : OutsideFewPlaces (H / σ (r + 2)) fun w ↦ w.v.abs w.l ^ (D * A) < w.v.abs z ^ σ r :=
    (OutsideFewPlaces.pow_lt_abs_pow algebraic ne (by positivity) (σ r)).absorb share (by omega)
  refine few.mono fun w large ramification ↦ ?_
  obtain ⟨ϖ, size⟩ := exists_valuation_eq_uniformizerSize w.v k
  have nonunit : w.v.ring.valuation ϖ < 1 := size.trans_lt uniformizerSize_mem_Ioo.2
  rw [← size]
  by_contra! divisible
  exact large.not_ge (ramification.pow_le_pow ϖ.2 nonunit divisible)
theorem Size.outsideFewPlaces_exists_hasOrders (ne : ∀ i, a i ≠ 0) (nonneg : 0 ≤ H) (hd : d ≤ σ r) :
    OutsideFewPlaces (H / σ (r + 1)) fun w ↦ w.v.RamificationLE k (σ r) → (∀ i, a i ∈ w.v.ring) →
      ∃ b : Fin d → Fin (σ (r + 3)), ∀ i, HasOrder w.v k (a i) (b i) := by
  have rare (i) : OutsideFewPlaces (H / σ (r + 2)) fun w ↦ w.v.RamificationLE k (σ r) →
      uniformizerSize w.v k ^ σ (r + 3) < w.v.ring.valuation (a i) := by
    simpa only [one_mul] using
      outsideFewPlaces_pow_lt_valuation rational low (ne i) (mod_cast nonneg) one_pos (.self a i)
  refine (OutsideFewPlaces.forall_of_card_le (q := r) rare nonneg (by simpa)
    (levels := by omega)).mono fun w not_divisible ramification integral ↦ ?_
  choose b lt order using fun i ↦
    exists_lt_hasOrder (rational i) (integral i) (not_divisible i ramification)
  exact ⟨fun i ↦ ⟨b i, lt i⟩, order⟩
end Orders
section
namespace Size.SmallVarietyThrough
end Size.SmallVarietyThrough
open Size.SmallVarietyThrough
variable (𝓜 : SmallVarietyThrough S d X Z)
def Size.SmallVarietyThrough.IsResolvedAt (w : ValuationSubring ℂ) : Prop := (∀ i, 𝓜.image i ∈ w) ∧
  Resolves w 𝓜.place.toSpecialization (smallPolyRoots X (range 𝓜.t)) 𝓜.t (range 𝓜.ξ)
theorem Size.SmallVarietyThrough.isIntegralOfGrowth_image {f : ℂ} {g D : ℕ} (growth : IsIntegralOfGrowth g D 𝓜.t f) :
    IsIntegralOfGrowth g D 𝓜.image (𝓜.place.toSpecialization f) := by
  have t_mem : range 𝓜.t ⊆ 𝓜.place.ring :=
    (subset_insert ..).trans (subset_integralOver.trans 𝓜.integralOver_subset_ring)
  have in_ring := growth.subring (A := 𝓜.place.ring.toSubring) (t_mem ⟨·, rfl⟩)
    (integralOver_subset t_mem growth.isIntegral)
  simpa [Function.comp_def, ← 𝓜.place.toSpecialization_coe] using! in_ring.map 𝓜.place.hom
theorem Size.SmallVarietyThrough.toSpecialization_ne_zero (𝓜 : SmallVarietyThrough S d X (σ s)) {f : ℂ} (ne : f ≠ 0)
    (root : f ∈ smallPolyRoots (σ q) (range 𝓜.t)) (hs : q + 10 ≤ s) :
    𝓜.place.toSpecialization f ≠ 0 := by
  have generic : 𝓜.place.toSpecialization.IsGenericUpTo (σ s) (range 𝓜.t) :=
    𝓜.isGenericUpTo.mono le_self_add subset_union_left
  exact fun zero ↦ ne (generic.injOn hs root zero_mem_smallPolyRoots (by simpa))
variable [NumberField k]
theorem IntermediateField.exists_le_isGalois {K : Type} [Field K]
    [Algebra K ℂ] (F : IntermediateField K ℂ) [FiniteDimensional K F] :
    ∃ N ≥ F, FiniteDimensional K N ∧ IsGalois K N :=
  have : Normal K (normalClosure K F ℂ) :=
    (Algebra.IsAlgebraic.isNormalClosure_normalClosure fun _ ↦ IsAlgClosed.splits _).normal
  ⟨normalClosure K F ℂ, le_normalClosure F, inferInstance, {}⟩
theorem Size.SmallVarietyThrough.exists_forall_isRingOfGerms (F : IntermediateField 𝓜.baseField ℂ)
    [FiniteDimensional 𝓜.baseField F] (b : Fin d → ℕ) :
    ∃ (N : IntermediateField 𝓜.baseField ℂ) (e : ℕ) (_ : NeZero e),
      F ≤ N ∧ ∀ ⦃p⦄ [Fact p.Prime] ⦃w : PadicPlace p⦄, 𝓜.IsResolvedAt w.ring →
        (∀ i, HasOrder w k (𝓜.image i) (b i)) → ∃ β : PadicBranch w e 𝓜.place k b N,
          ∃ C ≤ β.summable, IsRingOfGerms w.ring 𝓜.place.toSpecialization N C ∧ range 𝓜.t ⊆ C ∧
            range 𝓜.ξ ∪ (range 𝓜.ξ - range 𝓜.ξ) ⊆ C.unitsOrZero := by
  let Θ := adjoin 𝓜.baseField (smallPolyRoots X (range 𝓜.t))
  have : Finite (smallPolyRoots X (range 𝓜.t)) := finite_smallPolyRoots (finite_range 𝓜.t)
  have : FiniteDimensional 𝓜.baseField Θ := finiteDimensional_adjoin fun _ root ↦
    (isAlgebraic_of_mem_smallPolyRoots (subset_adjoin ..) root).isIntegral
  obtain ⟨N, le, _, _⟩ := (F ⊔ Θ).exists_le_isGalois
  obtain ⟨e, _, φ, branch⟩ := exists_isPuiseuxBranch N 𝓜.algebraicIndependent b
  refine ⟨N, e, ‹_›, le_sup_left.trans le, fun p _ w ⟨_, resolves⟩ orders ↦ ?_⟩
  obtain ⟨β₀⟩ := nonempty_padicBranch orders branch
  obtain ⟨β, C, sums, units : range 𝓜.t ⊆ C.unitsOrZero, germs⟩ :=
    β₀.exists_isRingOfGerms 𝓜.algebraicIndependent
  have roots : smallPolyRoots X (range 𝓜.t) ⊆ N := adjoin_le_iff.1 (le_sup_right.trans le)
  exact ⟨β, C, sums, germs, fun _ ha ↦ (units ha).1, resolves.mono roots germs units⟩
end
variable [Fintype κ]
theorem Size.exists_smallVarietyThrough (hκ : Fintype.card κ ≤ σ.dim r)
    (hd : d ≤ σ.dim r) {π : FunctionField.PlaceOver AlgebraicNumber ℂ ℂ} {ξ : κ → ℂ}
    {u v : Fin d → ℂ} (independent : AlgebraicIndependent ℚ u) (among : range u ⊆ range ξ)
    (small : range ξ ⊆ smallPolyRoots (σ r) (range u))
    (new : range v ⊆ smallPolyRoots (σ r) (range u))
    (old : range u ⊆ smallPolyRoots (σ r) (range v))
    (generic : π.toSpecialization.IsGenericUpTo (σ s) (range u)) (hs : r + c + 41 ≤ s) :
    ∃ 𝓜 : SmallVarietyThrough (π.toSpecialization ∘ ξ) d (σ (r + 30)) (σ (r + 30 + c)),
      ∀ w, (∀ i, π.toSpecialization (v i) ∈ w) →
        Resolves w π.toSpecialization (smallPolyRoots (σ r) (range u)) v (range ξ) →
          𝓜.IsResolvedAt w := by
  have free : AlgebraicIndependent ℚ v := independent.of_isAlgebraic_of_card_le
    (fun i ↦ isAlgebraic_of_mem_smallPolyRoots Algebra.subset_adjoin (old ⟨i, rfl⟩)) le_rfl
  have over_v : smallPolyRoots (σ r) (range u) ⊆ smallPolyRoots (σ (r + 10)) (range v) :=
    fun _ root ↦ mem_smallPolyRoots_trans (finite_range u) (by (focus (with_reducible refine (Set.ncard_range_le_card _).trans ?_); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) root old
  have ξ_small (i) : ξ i ∈ smallPolyRoots (σ (r + 10)) (range v) := over_v (small ⟨i, rfl⟩)
  have few : (range v ∪ range ξ).ncard ≤ σ.dim (r + c + 31) := by
    grw [ncard_union_le, ncard_range_le_card, ncard_range_le_card, Fintype.card_fin]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.dim _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have roots : range v ∪ range ξ ⊆ smallPolyRoots (σ (r + c + 31)) (range u) :=
    subset_smallPolyRoots_of_le (union_subset new small) (by omega)
  have both : π.toSpecialization.IsGenericUpTo (σ (r + 30 + c) + 1) (range v ∪ range ξ) :=
    (generic.union (toFinite _) few roots).mono (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))) subset_union_right
  obtain ⟨disc, isDiscriminant : IsDiscriminant v ξ disc (σ (r + 30))⟩ :=
    exists_isDiscriminant (by (focus (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) ξ_small
  have disc_small : aeval v disc ∈ smallPolyValues (σ (r + 30 + c)) (range v ∪ range ξ) :=
    smallPolyValues_mono (σ.mono le_self_add) subset_union_left
      (isDiscriminant.polySizeLE.aeval_mem v)
  have disc_ne : π.toSpecialization (aeval v disc) ≠ 0 :=
    fun zero ↦ isDiscriminant.ne (both.eq_zero_of_map_eq_zero disc_small zero)
  let K := adjoin ℚ (range v)
  obtain ⟨-, degree_le : Module.finrank K (adjoin K (range ξ)) ≤ σ (r + 11)⟩ :=
    finrank_adjoin_range_le ((subset_adjoin ℚ _).trans Subtype.range_coe.ge) (by (focus (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) ξ_small
  let 𝓜 : SmallVarietyThrough (π.toSpecialization ∘ ξ) d (σ (r + 30)) (σ (r + 30 + c)) :=
    { ξ, disc, isDiscriminant
      t := v
      place := π
      algebraicIndependent := free
      finrank_le := degree_le.trans (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
      t_mem_smallPolyRoots j := smallPolyRoots_mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) among (new ⟨j, rfl⟩)
      isGenericUpTo := both
      toSpecialization_ξ _ := rfl
      toSpecialization_disc_ne_zero := disc_ne }
  exact ⟨𝓜, fun w integral resolves ↦
    ⟨integral, resolves.mono (subset_smallPolyRoots_of_le over_v (by omega))⟩⟩
theorem Size.exists_outsideFewPlaces_isResolvedAt (S : κ → ℂ) (card_le : Fintype.card κ ≤ n)
    (hs : (c + 42 * n + 82) * (n + 1) ≤ s) (top : σ s ≤ H) :
    ∃ r > n, r + 30 + c ≤ s ∧ ∃ d ≤ n,
      ∃ 𝒮 : Finset (SmallVarietyThrough S d (σ (r + 30)) (σ (r + 30 + c))), 𝒮.card ≤ σ r ∧
        OutsideFewPlaces (H / σ r) fun w ↦
          (∀ i, S i ∈ w.v.ring) → ∃ 𝓜 ∈ 𝒮, 𝓜.IsResolvedAt w.v.ring := by
  classical
  set gap := c + 42 * n + 71 with gap_eq
  obtain ⟨j, ⟨le_j : n ≤ j, j_le : j ≤ n + gap * Fintype.card κ⟩, π, ξ, d, d_le, T, rfl,
      independent, small, generic⟩ :=
    exists_placeOver_isGenericUpTo AlgebraicNumber ℂ (Algebra.aleph0_le_trdeg_of_uncountable ..)
      S gap (s := n)
  set u := ξ ∘ T
  change π.toSpecialization.IsGenericUpTo (σ (j + gap)) (range u) at generic
  replace small : range ξ ⊆ smallPolyRoots (σ j) (range u) := range_subset_iff.2 small
  replace independent : AlgebraicIndependent ℚ u :=
    independent.restrictScalars (algebraMap ℚ _).injective
  replace d_le : d ≤ n := d_le.trans card_le
  have ξ_few {t} (ht : n ≤ t) : Fintype.card κ ≤ σ.dim t := σ.le_dim_of_le_add_two (by omega)
  have u_few {t} (ht : n ≤ t) : d ≤ σ.dim t := σ.le_dim_of_le_add_two (by omega)
  set r := j + 20 + 42 * d with r_eq
  obtain ⟨m, 𝒱, atlas : IsResolvingAtlas π.toSpecialization (σ r) u (range ξ) m 𝒱⟩ :=
    exists_forall_resolves ((ξ_few le_j).trans (σ.dim_le_size _)) small (u_few le_j)
  have lt_r : n < r := by omega
  have in_gap : r + c + 41 ≤ j + gap := by omega
  have room : r + 30 + c ≤ s := by nlinarith only [r_eq, gap_eq, j_le, card_le, hs, d_le]
  have variety (v : 𝒱) :
      ∃ 𝓜 : SmallVarietyThrough (π.toSpecialization ∘ ξ) d (σ (r + 30)) (σ (r + 30 + c)),
        ∀ w, (∀ i, π.toSpecialization (v.1 i) ∈ w) →
          Resolves w π.toSpecialization (smallPolyRoots (σ r) (range u)) v.1 (range ξ) →
            𝓜.IsResolvedAt w := by
    obtain ⟨new, old⟩ := atlas.small v v.2
    exact exists_smallVarietyThrough (ξ_few lt_r.le) (u_few lt_r.le) independent
      (range_comp_subset_range T ξ) (subset_smallPolyRoots_of_le small (by omega)) new old generic
      in_gap
  choose 𝓜 resolved using variety
  let 𝒮 := Finset.univ.image 𝓜
  have few : 𝒮.card ≤ σ r := Finset.card_image_le.trans (by simpa using atlas.card_le)
  have prime : OutsideFewPlaces (H / σ r) (·.v.ring.valuation m = 1) :=
    .valuation_natCast_eq_one top atlas.mem_Ioc.1 atlas.mem_Ioc.2 (by omega : max r r < s)
  refine ⟨r, lt_r, room, d, d_le, 𝒮, few, prime.mono fun w unit integral ↦ ?_⟩
  obtain ⟨v, hv, v_integral, resolves⟩ := atlas.exists_resolves w.v.ring unit (integral <| T ·)
  exact ⟨𝓜 ⟨v, hv⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
    resolved ⟨v, hv⟩ _ v_integral resolves⟩
end
end
