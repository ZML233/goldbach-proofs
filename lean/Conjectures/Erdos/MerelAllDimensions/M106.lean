import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M094
import Conjectures.Erdos.MerelAllDimensions.M104

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Coordinates.Sizing
section
open Set Size Submodule Module IntermediateField
namespace FunctionField.AffineModel
variable {k K : Type} [Field k] {𝔠 : Finset k} [Field K] [Algebra k K] {ν : Type} [Finite ν]
  {X : AffineModel k K ν 𝔠} {σ : GrowthScale} {s : ℕ} {O : ValuationSubring K} {f : K}
  {ρ : Type} [Fintype ρ] {θ : ρ → K}
variable (k) in
def HasNoMorePoles (T : Set K) (ψ θ : ρ → K) : Prop :=
  ∀ O : ValuationSubring K, O.IsOver k → ∃ V : ValuationSubring K, V.IsOver k ∧ T ∩ V = T ∩ O ∧
    ∀ m : ρ → K, (∀ i, m i ∈ T) → θ ⬝ᵥ m ∈ V → ψ ⬝ᵥ m ∈ O
namespace IsSmallModel
variable [CharZero k] (hX : X.IsSmallModel σ s)
include hX
section Absorbs
variable (hσ : σ.Absorbs id)
include hσ
theorem exists_mul_mem_smallPolyValues : ∃ c ∈ X.smallFunctions σ (s + 60), c ≠ 0 ∧
    ∀ f, (∀ O : ValuationSubring K, O.IsOver k → f ∈ span O (X.smallFunctions σ s)) →
      c * f ∈ smallPolyValues (σ (s + 47)) (algebraMap k K '' univ ∪ range X.x) := by
  cases nonempty_fintype ν
  obtain ⟨Φ, hΦ⟩ := X.finite_smallFunctions.exists_finset_coe
  have few : Φ.card ≤ σ (s + 6) := by simpa using hX.ncard_le hσ hΦ.le
  obtain ⟨c, small : c ∈ smallPolyValues (σ (s + 34)) _, ne, clears⟩ :=
    exists_mul_mem_smallPolyValues_of_mem_span X.adjoin_x hX.card_le hX.x_mem X.basis.1 hσ
      (range_comp_subset_range ..) few hΦ.le
  refine ⟨c, by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), ne, fun f bound ↦ ?_⟩
  have polynomial : c * f ∈ smallPolyValues (σ (s + 38)) _ := clears f (hΦ ▸ bound)
  exact mem_smallPolyValues_of_le polynomial (by omega)
theorem mem_span_smallFunctions
    (bound : ∀ O : ValuationSubring K, O.IsOver k → f ∈ span O (X.smallFunctions σ s)) :
    f ∈ span k (X.smallFunctions σ (s + 80)) := by
  obtain ⟨c, c_small, c_ne, clears⟩ := hX.exists_mul_mem_smallPolyValues hσ
  obtain ⟨P, hP, eq : P.aeval X.x = c * f⟩ :=
    mem_smallPolyValues_iff_exists_aeval.1 (clears f bound)
  have monomials : c * f ∈ span k (smallPolyValues (σ (s + 47)) (range X.x)) :=
    eq ▸ aeval_mem_span_smallPolyValues (totalDegree_le_of_mem_smallPolysOver hP)
  have quotient (a) (ha : a ∈ smallPolyValues (σ (s + 47)) (range X.x)) :
      c⁻¹ * a ∈ X.smallFunctions σ (s + 80) := by
    (focus have := (smallPolyValues_subset_smallPolyRoots hσ (by (focus have := (hX.x_mem); open Size in ((try unfold smallPolysOver at *); (with_reducible refine Set.range_subset_iff.2 ?_); (with_reducible intro _); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) ha); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply inv_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  simpa [c_ne] using mapsTo_span (f := LinearMap.mulLeft k c⁻¹) quotient monomials
open MvPolynomial in
theorem exists_placeOver_hasSmallLinearRelations (hO : O.IsOver k) :
    ∃ (R : Type) (_ : Field R) (_ : Algebra k R) (π : PlaceOver k K R),
      X.smallFunctions σ s ∩ π.ring = X.smallFunctions σ s ∩ O ∧
      HasSmallLinearRelations (σ (s + 132))
        (algebraMap k K ⁻¹' X.smallFunctions σ (s + 202))
        (π.toSpecialization '' (X.smallFunctions σ s ∩ π.ring)) := by
  obtain ⟨R, _, _, π₀, rfl⟩ := exists_placeOver_ring_eq hO
  set Y := X.smallFunctions σ (s + 2) ∩ π₀.ring
  have : Fintype Y := (X.finite_smallFunctions.inter_of_left π₀.ring).fintype
  have card : Fintype.card Y ≤ σ (s + 8) := by simpa using hX.ncard_le hσ inter_subset_left
  let y : Y → R := π₀.toSpecialization ∘ (↑)
  let U := smallPolyRoots (σ (s + 131)) (𝔠 : Set k)
  obtain ⟨Ω, _, _, _, z, family : IsSmallFamily σ (s + 129) U (range z),
      same : ∀ P ∈ smallPolysOver (σ (s + 119)) U Y, aeval y P = 0 ↔ aeval z P = 0⟩ :=
    exists_isSmallFamily_aeval_eq_zero_iff (s := s + 119) (by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) U y
  have residues : SpecializesOver k ((↑) : Y → K) y := π₀.specializesOver fun a ↦ a.2.2
  have above : SpecializesOver k ((↑) : Y → K) z :=
    (hX.isSmallFamily hσ inter_subset_left).specializesOver hσ (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.dim _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) Subtype.range_coe.le
      fun P small root ↦ (same P small).1 (residues P root)
  obtain ⟨π, hπ : ∀ a : Y, a.1 ∈ π.ring ∧ π.toSpecialization a = z a⟩ := above.exists_placeOver
  have level : X.smallFunctions σ s ⊆ X.smallFunctions σ (s + 2) := smallFunctions_mono le_self_add
  have twin : X.smallFunctions σ s ∩ π.ring = X.smallFunctions σ s ∩ π₀.ring := by
    refine inter_eq_inter_iff_left.2 ⟨fun a ⟨small, mem⟩ ↦ (hπ ⟨a, level small, mem⟩).1,
      fun a ⟨small, mem⟩ ↦ by_contra fun pole ↦ ?_⟩
    obtain ⟨inv_mem, residue⟩ := π₀.inv_mem_and_eq_zero pole
    let b : Y := ⟨a⁻¹, inv_mem_smallPolyRoots small, inv_mem⟩
    have value : z b = 0 := by simpa [y, b, residue] using same (.X b) (by (focus open Size in ((try unfold smallPolysOver at *); refine mem_smallPolyValues_of_mem ?_; simp [*])))
    have ne : a ≠ 0 := (ne_of_mem_of_not_mem π₀.ring.zero_mem pole).symm
    exact π.toSpecialization.map_ne_zero (hπ b).1 (by simpa [b] using mem) (inv_ne_zero ne)
      ((hπ b).2.trans value)
  have values : π.toSpecialization '' (X.smallFunctions σ s ∩ π.ring) ⊆ range z := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, level ha.1, (twin.le ha).2⟩, (hπ _).2.symm⟩
  have coefficients :
      smallPolyRoots (σ (s + 182)) U ⊆ algebraMap k K ⁻¹' X.smallFunctions σ (s + 202) :=
    fun c hc ↦ image_smallPolyRoots_subset
      ⟨c, mem_smallPolyRoots_of_subset_smallPolyRoots hσ hc le_rfl, rfl⟩
  exact ⟨_, _, _, π, twin, (family.hasSmallLinearRelations hσ (by omega)).mono coefficients
    (values.trans fun _ ↦ mem_smallPolyValues_of_mem)⟩
theorem mem_span_dotProduct_mem_of_mem_span {T : Set K} (hT : T ⊆ X.smallFunctions σ s)
    {ι : Type} [Fintype ι] {G : ι → ρ → K} (card_ρ : Fintype.card ρ ≤ σ s)
    (card_ι : Fintype.card ι ≤ σ s) (G_small : ∀ j i, G j i ∈ X.smallFunctions σ s)
    (spanned : θ ∈ span k (range G)) {t : ℕ} (le : s + 300 * Fintype.card ι ≤ t) :
    θ ∈ span k {ψ | (∀ i, ψ i ∈ X.smallFunctions σ t) ∧ HasNoMorePoles k T ψ θ} := by
  induction eq : Fintype.card ι using Nat.strong_induction_on generalizing s ι with
    | ind _ shorter => ?_
  subst eq
  by_cases! serves : ∀ j, HasNoMorePoles k T (G j) θ
  · refine span_mono ?_ spanned
    rintro _ ⟨j, rfl⟩
    exact ⟨fun i ↦ by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), serves j⟩
  obtain ⟨g, O, hO, fails⟩ : ∃ g, ∃ O : ValuationSubring K, O.IsOver k ∧
      ∀ V : ValuationSubring K, V.IsOver k → T ∩ V = T ∩ O →
        ∃ m, (∀ i, m i ∈ T) ∧ θ ⬝ᵥ m ∈ V ∧ G g ⬝ᵥ m ∉ O := by
    simpa only [HasNoMorePoles, not_forall, not_exists, not_and, exists_prop] using serves
  obtain ⟨R, _, _, π, twin, small_relations⟩ :=
    (hX.mono (s.le_add_right 50)).exists_placeOver_hasSmallLinearRelations hσ hO
  obtain ⟨m, hm, regular, pole_O⟩ :=
    fails π.ring π.algebraMap_mem (inter_eq_inter_mono_left twin (by (focus open Size in ((with_reducible apply subset_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
  have m_small (i) : m i ∈ X.smallFunctions σ s := hT (hm i)
  classical
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun k).1 spanned
  set V := π.ring
  let y (j) := ∑ i, G j i * m i
  have y_small (j) : y j ∈ X.smallFunctions σ (s + 40) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyRoots); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have pole : y g ∉ V := fun mem ↦ pole_O (twin.le ⟨by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), mem⟩).2
  obtain ⟨l, ne, largest⟩ := exists_inChart (x := y) (fun zero ↦ pole (by simp [zero])) V
  have large : y l ∉ V := fun mem ↦ pole (by simpa [ne] using mul_mem (largest g) mem)
  obtain ⟨inverse, zero⟩ := π.inv_mem_and_eq_zero large
  have ratio (j) : y j / y l ∈ X.smallFunctions σ (s + 50) ∩ V := ⟨by (focus open Size in ((with_reducible apply div_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)), largest j⟩
  let r (j) := π.toSpecialization (y j / y l)
  have quotient : ∑ j, c j • (y j / y l) = (∑ j, c j • G j) ⬝ᵥ m * (y l)⁻¹ := by
    simp only [sum_dotProduct, smul_dotProduct, Finset.sum_mul, smul_mul_assoc, div_eq_mul_inv]
    rfl
  have relation : ∑ j, c j • r j = 0 := by
    rw [← π.isAlgHomOn.map_sum_smul c fun j _ ↦ largest j, quotient,
      π.isAlgHomOn.map_mul regular inverse, zero, mul_zero]
  let N := (Fintype.linearCombination k r).ker
  have proper : N ≠ ⊤ := fun top ↦ by simpa [N, r, ne] using top.ge (mem_top (x := Pi.single l 1))
  have generated : N.IsSpannedBy fun d ↦ ∀ j, algebraMap k K (d j) ∈ X.smallFunctions σ (s + 252) :=
    small_relations.isSpannedBy_ker (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) fun j ↦ ⟨_, ratio j, rfl⟩
  obtain ⟨B, mem, spans, -⟩ := generated.exists_basis
  let L := Fintype.linearCombination k G
  have fewer : Fintype.card (Fin (finrank k N)) < Fintype.card ι := by
    simpa using finrank_lt proper
  have small (j i) : L (B j) i ∈ X.smallFunctions σ (s + 300) := by
    simpa [L, Fintype.linearCombination_apply, Algebra.smul_def] using by (focus have := (mem j); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyRoots); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have expansion : L c ∈ span k (range (L ∘ B)) :=
    range_comp .. ▸ apply_mem_span_image_of_mem_span L (spans.ge relation)
  have budget : s + 300 + 300 * Fintype.card (Fin (finrank k N)) ≤ t := by omega
  exact shorter _ fewer (hX.mono (s.le_add_right 300)) (hT := by (focus open Size in ((with_reducible apply subset_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
    (card_ρ := by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (card_ι := by (focus have := (fewer.le.trans card_ι); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) small expansion budget rfl
end Absorbs
variable (hσ : σ.Absorbs (ack 4))
include hσ
open Matrix in
theorem mem_span_of_forall_mem_span (card : Fintype.card ρ ≤ σ s)
    (bound : ∀ O : ValuationSubring K, O.IsOver k →
      ∀ i, θ i ∈ span O (X.smallFunctions σ (s + 30))) :
    θ ∈ span k {ψ | (∀ i, ψ i ∈ X.smallFunctions σ (s + 240)) ∧
      HasNoMorePoles k (X.smallFunctions σ s) ψ θ} := by
  classical
  let Φ := X.smallFunctions σ (s + 110)
  have entries (i) : θ i ∈ span k Φ :=
    (hX.mono (s.le_add_right 30)).mem_span_smallFunctions hσ.id_of_ack (bound · · i)
  have : Fintype Φ := X.finite_smallFunctions.fintype
  let G₀ (j : ρ × Φ) : ρ → K := Pi.single j.1 j.2
  let d := σ (s + 120)
  have few : Fintype.card (ρ × Φ) ≤ d := by
    simpa using by (focus have := (hX.ncard_le hσ.id_of_ack (subset_refl Φ)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have spanned₀ : θ ∈ span k (range G₀) := by
    rw [← Finset.univ_sum_single θ]
    exact sum_mem fun i _ ↦ mapsTo_span (f := LinearMap.single k (fun _ ↦ K) i)
      (fun a ha ↦ mem_range_self (f := G₀) (i, ⟨a, ha⟩)) (entries i)
  obtain ⟨τ, hτ, τ_le⟩ := hσ.exists_absorbs_id
  have size_le {r} (hr : r ≤ s + 120) : σ r ≤ τ d := (σ.mono hr).trans τ.strictMono.le_apply
  have room : τ (301 * d) ≤ σ (s + 240) := τ_le (by (focus (with_reducible apply GrowthScale.mul_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  have G₀_level (j i) : G₀ j i ∈ X.smallFunctions τ d :=
    smallPolyRoots_mono (size_le (r := s + 110) (by omega)) le_rfl
      (by simp [G₀, Pi.single_apply, ite_mem, zero_mem_smallPolyRoots])
  have le : σ s ≤ τ d := size_le le_self_add
  have model : X.IsSmallModel τ d := hX.of_size_le (σ.mono le_self_add)
  refine span_mono ?_ <| model.mem_span_dotProduct_mem_of_mem_span hτ
    (smallPolyRoots_mono le le_rfl)
    (card.trans le) (few.trans (size_le le_rfl)) G₀_level spanned₀ (t := 301 * d) (by omega)
  exact fun ψ ⟨small, poles⟩ ↦ ⟨fun i ↦ smallPolyRoots_mono room le_rfl (small i), poles⟩
theorem mem_span_of_exists_mul_mem (bounded : ∀ O : ValuationSubring K, O.IsOver k →
      ∃ m ∈ X.smallFunctions σ s, m ≠ 0 ∧ f * m ∈ O) :
    f ∈ span k {g ∈ X.smallFunctions σ (s + 240) | ∀ O : ValuationSubring K, O.IsOver k →
      ∃ V : ValuationSubring K, V.IsOver k ∧ X.smallFunctions σ s ∩ V = X.smallFunctions σ s ∩ O ∧
        ∀ m ∈ X.smallFunctions σ s, f * m ∈ V → g * m ∈ O} := by
  have spanned := hX.mem_span_of_forall_mem_span hσ (θ := fun _ : Unit ↦ f) (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
    fun O hO _ ↦ by
    obtain ⟨m, small, ne, mem⟩ := bounded O hO
    rw [← mul_inv_cancel_right₀ ne f]
    exact smul_mem _ (⟨_, mem⟩ : O) (subset_span (by (focus open Size in ((with_reducible apply inv_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
  refine mapsTo_span (f := LinearMap.proj ()) ?_ spanned
  rintro ψ ⟨ψ_small, passes⟩
  refine ⟨ψ_small (), fun O hO ↦ ?_⟩
  obtain ⟨V, hV, twin, tests⟩ := passes O hO
  exact ⟨V, hV, twin, fun m hm ↦ by simpa [dotProduct] using tests (fun _ ↦ m) fun _ ↦ hm⟩
end IsSmallModel
end FunctionField.AffineModel
end

-- Lib.Elimination.Coordinates.Shadow
section
open Set Size NumberField Real IntermediateField
namespace FunctionField.AffineModel
variable {k K F ν : Type} [Field k] {𝔠 : Finset k} [Field K] [Algebra k K]
    [Field F] [NumberField F]
  [Finite ν] {X : AffineModel k K ν 𝔠} {σ : GrowthScale} {s t : ℕ} {z : Specialization K F}
  {H : ℝ} [CharZero k] (tame : X.IsGenericAtLevel σ s t z) (hH : 1 ≤ H)
  (low : z '' (algebraMap k K '' 𝔠) ⊆ numbersOfHeightLE F H)
include tame hH low
theorem IsGenericAtLevel.exists_isEffectiveOfDegreeLE_approximatesPlace
    (hs : s + 500 ≤ t := by omega) :
    ∃ μ, IsEffectiveOfDegreeLE (σ (s + 300) * H) μ ∧
      ∀ w, ∃ O, z.ApproximatesPlace k (X.smallFunctions σ s) (μ w) w O := by
  have absorbs := tame.absorbs
  let S := algebraMap k K '' smallPolyRoots (σ (s + 200)) 𝔠
  have S_small : S ⊆ X.smallFunctions σ (s + 200) := image_smallPolyRoots_subset
  have := (X.finite_smallFunctions.subset S_small).fintype
  have card : Fintype.card S ≤ σ (s + 206) := by simpa using tame.ncard_le absorbs S_small
  have root (e : S) : z e ∈ smallPolyRoots (σ (s + 200)) (z '' (algebraMap k K '' 𝔠)) :=
    (tame.generic.mono le_rfl subset_union_left).val_mem_smallPolyRoots
      (by simpa using image_smallPolyRoots_subset (U := ∅) e.2)
  obtain ⟨m, cost, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le fun e : S ↦ z e
  replace cost : IsEffectiveOfDegreeLE (σ (s + 211) * H) m := cost.mono <|
    (affineAbsLogHeight_le_sum _).trans <|
      sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots absorbs (by (focus open Size in ((with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) root hH low
  let b := σ (s + 61)
  let μ (w : Place F) := b * (m w + w.arch)
  have budget : b * (σ (s + 211) + 1) ≤ σ (s + 300) := by
    unfold b
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  have degree : IsEffectiveOfDegreeLE (σ (s + 300) * H) μ := by
    refine ((cost.add isEffectiveOfDegreeLE_arch).const_mul b.cast_nonneg).mono ?_
    grw [hH, ← budget]
    push_cast
    linarith
  have regular : z.IsGenericUpTo (σ (s + 10)) _ := tame.generic.mono (σ.mono (by omega)) le_rfl
  refine ⟨μ, degree, fun w ↦ z.exists_approximatesPlace_of_abs_le (toFinite _) regular
    (degree.nonneg w) fun a Y members inverse integral le_one ↦ ?_⟩
  have family := tame.isSmallFamily absorbs members
  have polynomial : a ∈ smallPolyValues b (S ∪ Y) :=
    family.mem_smallPolyValues_smallPolyRoots_of_isIntegral absorbs inverse integral
  have value : z a ∈ smallPolyValues b (z '' (S ∪ Y)) := z.map_mem_smallPolyValues
    (union_subset (fun _ hc ↦ tame.mem_domain (S_small hc)) fun _ hy ↦ regular (members (.inr hy)))
    polynomial
  have bounded : ∀ x ∈ z '' (S ∪ Y), w.abs x ≤ exp (m w) := by
    rintro _ ⟨c, constant | mem, rfl⟩
    · exact abs_le w ⟨c, constant⟩
    · exact (le_one c mem).trans (one_le_exp (cost.nonneg w))
  exact abs_le_exp_of_mem_smallPolyValues w.abs (cost.nonneg w) bounded value
theorem IsGenericAtLevel.exists_abs_mul_le (hσ : σ.Absorbs (ack 4)) (hs : s + 800 ≤ t) {f : K}
    (ne : f ≠ 0)
    (bounded : ∀ O : ValuationSubring K, O.IsOver k → ∃ a ∈ X.smallFunctions σ s,
      ∃ b ∈ X.smallFunctions σ s, a ≠ 0 ∧ O.valuation (f * a) ≤ O.valuation b) :
    ∃ c ≠ (0 : F), ∃ μ, IsEffectiveOfDegreeLE (σ (s + 600) * H) μ ∧
      ∀ w, ∃ V, z.ApproximatesPlace k (X.smallFunctions σ s) (μ w) w V ∧
        ∀ a ∈ X.smallFunctions σ s, ∀ b ∈ X.smallFunctions σ s,
          V.valuation (f * a) ≤ V.valuation b → w.abs (c * z a) ≤ exp (μ w) * w.abs (z b) := by
  let T := X.smallFunctions σ (s + 10)
  have poles (O : ValuationSubring K) (hO : O.IsOver k) : ∃ y ∈ T, y ≠ 0 ∧ f * y ∈ O :=
    have ⟨a, ha, b, hb, a_ne, le⟩ := bounded O hO
    ⟨a / b, div_mem_smallPolyRoots ha hb, div_ne_zero a_ne fun zero ↦ by simp_all,
      mul_div_assoc f a b ▸ O.div_mem_of_valuation_le le⟩
  have spanned : f ∈ Submodule.span k {g ∈ X.smallFunctions σ (s + 250) |
      ∀ O : ValuationSubring K, O.IsOver k → ∃ V : ValuationSubring K, V.IsOver k ∧
        T ∩ V = T ∩ O ∧ ∀ y ∈ T, f * y ∈ V → g * y ∈ O} :=
    (tame.mono le_self_add).mem_span_of_exists_mul_mem hσ poles
  obtain ⟨g, ⟨small, passes⟩, g_ne : g ≠ 0⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span spanned .id ne
  obtain ⟨μ, effective, rings⟩ :=
    (tame.mono (s.le_add_right 300)).exists_isEffectiveOfDegreeLE_approximatesPlace hH low
  refine ⟨z g, tame.map_ne_zero small g_ne, μ, effective, fun w ↦ ?_⟩
  obtain ⟨O, approximates : z.ApproximatesPlace k (X.smallFunctions σ (s + 300)) (μ w) w O⟩ :=
    rings w
  obtain ⟨V, hV, twin, tests⟩ := passes O approximates.isOver
  refine ⟨V, approximates.of_inter_eq (by (focus open Size in (intro _ _; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) hV (inter_eq_inter_mono_left twin (by (focus have := (T); open Size in ((try unfold smallPolysOver at *); intro _ _; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))),
    fun a ha b hb le ↦ ?_⟩
  replace le : O.valuation (g * a) ≤ O.valuation b := by
    obtain rfl | b_ne := eq_or_ne b 0
    · simp_all
    rw [ValuationSubring.valuation_le_iff_div_mem _ b_ne, mul_div_assoc] at le ⊢
    exact tests _ (div_mem_smallPolyRoots ha hb) le
  calc w.abs (z g * z a) = w.abs (z (g * a)) := by rw [tame.map_mul small ha]
    _ ≤ exp (μ w) * w.abs (z b) :=
      approximates.abs_le_mul_of_valuation_le (s := s + 260) (by (focus open Size in ((with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (by (focus open Size in ((with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) le
end FunctionField.AffineModel
end

-- Lib.Height.Transfer.Generic
section
open Set Submodule Size NumberField Real FunctionField CartierBDivisor
namespace Size
variable {ι κ μ k L : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Field k] [CharZero k] [Field L]
  [Algebra k L] {𝔠 : Finset k} {s : ℕ} {X : AffineModel k L ι 𝔠}
  {z : Specialization L k} {S : κ → L} {T : μ → L} {H : ℝ}
theorem absLogHeight_le_of_sections_ne_bot [Algebra.IsAlgebraic ℚ k] (one_le : 1 ≤ H)
    (low : ∀ c ∈ algebraMap k L '' 𝔠, absLogHeight₁ (z c) ≤ H) {t : ℕ}
    (tame : X.IsGenericAtLevel 𝒮 s t z) (level : s + 800 ≤ t)
    (hS : ∀ i, S i ∈ X.smallFunctions 𝒮 s) (hT : ∀ j, T j ∈ X.smallFunctions 𝒮 s) (S_ne : S ≠ 0)
    (T_ne : T ≠ 0) (ne_bot : (hyperplaneDivisor k S - hyperplaneDivisor k T).sections ≠ ⊥) :
    absLogHeight (z ∘ T) ≤ absLogHeight (z ∘ S) + 𝒮 (s + 600) * H := by
  obtain ⟨f, hf, ne⟩ := exists_mem_ne_zero_of_ne_bot ne_bot
  rw [mem_sections_sub_hyperplaneDivisor T_ne] at hf
  have regular (O : ValuationSubring L) (hO : O.IsOver k) (j) :
      ∃ i, O.valuation (f * T j) ≤ O.valuation (S i) :=
    (isValuativelyDominated_of_mem_sections S_ne (hf j) O hO).imp fun _ ↦ (O.valuation_le_iff ..).2
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.1 T_ne
  have := (X.finite_smallFunctions (σ := 𝒮) (s := t)).to_subtype
  obtain ⟨E, _, y, eq⟩ := exists_numberField_map_eq_of_isIntegral
    fun g : X.smallFunctions 𝒮 t ↦ Algebra.IsIntegral.isIntegral (R := ℚ) (z g)
  obtain ⟨z', same, defined⟩ := z.exists_map_eq (algebraMap E k)
  replace tame : X.IsGenericAtLevel 𝒮 s t z' :=
    { tame with
      generic g hg := defined g (tame.generic hg) ⟨_, (congrFun eq ⟨g, hg⟩).symm⟩ }
  replace low (c) (hc : c ∈ algebraMap k L '' 𝔠) : absLogHeight₁ (z' c) ≤ H := by
    grw [← low c hc, ← same c (tame.generic.subset (.inl hc)), absLogHeight₁_map]
  suffices absLogHeight (z' ∘ T) ≤ absLogHeight (z' ∘ S) + 𝒮 (s + 600) * H by
    simpa only [Function.comp_def, ← same _ (tame.mem_domain (hS _)),
      ← same _ (tame.mem_domain (hT _)), absLogHeight_map] using this
  obtain ⟨c, c_ne, ε, ⟨finite, -, ε_le : placeAverage ε ≤ 𝒮 (s + 600) * H⟩, rings⟩ :=
    tame.exists_abs_mul_le one_le (image_subset_iff.2 low) absorbs_ack level ne fun O hO ↦
      (regular O hO j₀).elim fun i le ↦ ⟨_, hT j₀, _, hS i, hj₀, le⟩
  let N (w : Place E) := log (⨆ i, w.abs (z' (S i)))
  have local_le (w : Place E) (j) : w.abs (c * z' (T j)) ≤ exp (N w + ε w) := by
    obtain ⟨V, hV, value_le⟩ := rings w
    obtain ⟨i, le⟩ := regular V hV.isOver j
    have value : w.abs (c * z' (T j)) ≤ exp (ε w) * w.abs (z' (S i)) :=
      value_le _ (hT j) _ (hS i) le
    grw [value, exp_add, ← le_exp_log, ← Finite.le_ciSup _ i, mul_comm]
  have value_ne : (fun j ↦ c * z' (T j)) ≠ 0 :=
    Function.ne_iff.2 ⟨j₀, mul_ne_zero c_ne (tame.map_ne_zero (hT j₀) hj₀)⟩
  have finN : Function.HasFiniteSupport N := Place.hasFiniteSupport_log_iSup_abs (z' ∘ S)
  calc absLogHeight (z' ∘ T)
    _ = absLogHeight fun j ↦ c * z' (T j) := (absLogHeight_const_mul _ c_ne).symm
    _ ≤ placeAverage fun w ↦ N w + ε w := absLogHeight_le_placeAverage value_ne local_le (finN.add finite)
    _ ≤ _ := by
      grw [placeAverage_add finN finite, ε_le, absLogHeight_eq_placeAverage]
      rfl
variable (S_one : 1 ∈ range S) (T_one : 1 ∈ range T)
  (curves : (hyperplaneDivisor k S - hyperplaneDivisor k T).IsNonnegOnMovableCurves)
  (hS : ∀ i, S i ∈ X.smallFunctions 𝒮 s)
include S_one T_one curves hS
theorem sections_ne_bot_of_isNonnegOnMovableCurves (hX : X.IsSmallModel 𝒮 s)
    (card : Fintype.card κ ≤ 𝒮 (s + 6)) (coords : range X.x ⊆ range S) :
    ((𝒮 (s + 130) * (𝒮 (s + 50) + 2)) • hyperplaneDivisor k S -
      (𝒮 (s + 130) * 𝒮 (s + 50)) • hyperplaneDivisor k T).sections ≠ ⊥ := by
  have absorbs := absorbs_id
  have dim_le : X.n ≤ 𝒮.dim s := by simpa using hX.card_fin_le
  have : HasDimension k L X.n := X.basis.hasDimension X.fg
  have generates : IntermediateField.adjoin k (range S) = ⊤ :=
    eq_top_mono (IntermediateField.adjoin.mono _ _ _ coords) X.adjoin_x
  have small (i) :
      S i ∈ smallPolyRoots (𝒮 (s + 10)) (algebraMap k L '' univ ∪ range X.parameters) :=
    smallPolyRoots_mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) (by grind) (hS i)
  have growth (m : ℕ) : (m • poleDivisor k S).ell ≤ 𝒮 (s + 26) * (m + 1) ^ X.n := by
    obtain ⟨_, le⟩ :=
      finrank_polesLE_le_of_mem_smallPolyRoots generates (by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) small X.basis.1 m
    grw [ell, Submodule.finrank_mono sections_le_polesLE, le, Fintype.card_fin]
  have degree : (poleDivisor k S).volume + (X.n + 2) ≤ 𝒮 (s + 40) := by
    grw [volume_le_factorial_mul growth]
    norm_cast
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  have same {β : Type} [Fintype β] {p : β → L} (one : 1 ∈ range p) :
      hyperplaneDivisor k p = poleDivisor k p :=
    hyperplaneDivisor_congr (by rw [Option.range_elim, insert_eq_of_mem one])
  rw [same S_one, same T_one] at curves ⊢
  exact effective_duality generates curves degree (Nat.lt_of_add_one_le (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible refine (Nat.sub_le _ _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)))
theorem absLogHeight_le_of_isNonnegOnMovableCurves [Algebra.IsAlgebraic ℚ k]
    (hT : ∀ j, T j ∈ X.smallFunctions 𝒮 s) (one_le : 1 ≤ H)
    (low : ∀ c ∈ algebraMap k L '' 𝔠, absLogHeight₁ (z c) ≤ H)
    (tame : X.IsGenericAtLevel 𝒮 s (s + 1000) z) :
    absLogHeight (z ∘ T) ≤
      absLogHeight (z ∘ S) + 2 * affineAbsLogHeight (z ∘ X.x) + 𝒮 (s + 771) * H := by
  have absorbs := absorbs_id
  let U := range S ∪ range X.x
  have U_small : U ⊆ X.smallFunctions 𝒮 s :=
    union_subset (range_subset_iff.2 hS) (range_subset_iff.2 tame.x_mem)
  have : Fintype U := (X.finite_smallFunctions.subset U_small).fintype
  have card : Fintype.card U ≤ 𝒮 (s + 6) := by simpa using tame.ncard_le absorbs U_small
  let v : U → L := (↑)
  have small (a) : v a ∈ X.smallFunctions 𝒮 s := U_small a.2
  let a₁ : U := ⟨1, .inl S_one⟩
  obtain ⟨i₀, S_eq⟩ := id S_one
  obtain ⟨j₀, T_eq⟩ := id T_one
  set e := 𝒮 (s + 130)
  set R := 𝒮 (s + 50)
  set y := z ∘ X.x
  let u := z ∘ v
  have S_le : hyperplaneDivisor k S ≤ hyperplaneDivisor k v :=
    (hyperplaneDivisor_le_iff (Function.ne_iff.2 ⟨i₀, by simp [S_eq]⟩)).2 fun i ↦
      mem_sections_hyperplaneDivisor (x := v) ⟨_, .inl (mem_range_self i)⟩
  have ne_bot : (hyperplaneDivisor k (v ^ (e * (R + 2))) -
      hyperplaneDivisor k (T ^ (e * R))).sections ≠ ⊥ := by
    rw [hyperplaneDivisor_pow, hyperplaneDivisor_pow]
    exact sections_ne_bot_of_isNonnegOnMovableCurves ⟨a₁, rfl⟩ T_one
      (curves.mono (sub_le_sub_right S_le _)) small tame.toIsSmallModel card
      (subset_union_right.trans_eq Subtype.range_coe.symm)
  have powers : absLogHeight (z ∘ (T ^ (e * R))) ≤
      absLogHeight (z ∘ (v ^ (e * (R + 2)))) + 𝒮 (s + 770) * H :=
    absLogHeight_le_of_sections_ne_bot one_le low (tame.mono (s.le_add_right 170)) (by omega)
      (hS := by simpa only [Pi.pow_apply] using by (focus open Size in ((with_reducible intro _); (with_reducible apply pow_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))) (hT := by simpa using by (focus open Size in ((with_reducible intro _); (with_reducible apply pow_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
      (Function.ne_iff.2 ⟨a₁, by simp [v, a₁]⟩) (Function.ne_iff.2 ⟨j₀, by simp [T_eq]⟩) ne_bot
  simp only [Function.comp_def, Pi.pow_apply, tame.map_pow (small _), tame.map_pow (hT _),
    absLogHeight_pow] at powers
  have u_le := calc absLogHeight u
    _ ≤ absLogHeight fun p : κ × Option ι ↦ z (S p.1) * p.2.elim 1 y := by
      refine absLogHeight_le_of_range_subset ?_
      rintro ⟨_, ⟨i, rfl⟩ | ⟨l, rfl⟩⟩
      · exact .inr ⟨(i, none), by simp [u, v]⟩
      · exact .inr ⟨(i₀, some l), by simp [u, v, y, S_eq]⟩
    _ ≤ absLogHeight (z ∘ S) + affineAbsLogHeight y :=
      (absLogHeight_mul_le ..).trans (add_le_add (absLogHeight_comp_le _ (z ∘ S))
        (absLogHeight_comp_le Prod.snd (Option.elim · 1 y)))
  have nonneg := affineAbsLogHeight_nonneg y
  have share : 2 * absLogHeight u ≤ R * (affineAbsLogHeight y + H) := by
    grw [absLogHeight_le_affineAbsLogHeight, affineAbsLogHeight_le_sum,
      ← show 2 * 𝒮 (s + 11) ≤ R by (focus (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))), Nat.cast_mul, mul_assoc, Nat.cast_ofNat]
    gcongr
    refine sum_absLogHeight₁_le_mul_of_mem_smallPolyRoots absorbs (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
      (tame.generic.val_mem_smallPolyRoots <| small ·) (by linarith) ?_
    rintro _ ⟨_, constant | ⟨l, rfl⟩, rfl⟩
    · grw [low _ constant, ← nonneg, zero_add]
    · exact (absLogHeight₁_le_affineAbsLogHeight y _).trans (by linarith)
  have le_exponent : (1 : ℝ) ≤ e * R := mod_cast one_le_mul (𝒮.one_le _) (𝒮.one_le _)
  have constant : (𝒮 (s + 770) + 1 : ℝ) ≤ 𝒮 (s + 771) := mod_cast 𝒮.strictMono (by omega)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le le_exponent)
  calc e * R * absLogHeight (z ∘ T)
    _ ≤ e * R * absLogHeight u + e * (2 * absLogHeight u) + 1 * (𝒮 (s + 770) * H) := by
      simpa [add_mul, mul_add, mul_assoc] using! powers
    _ ≤ e * R * (absLogHeight (z ∘ S) + affineAbsLogHeight y) +
      e * (R * (affineAbsLogHeight y + H)) +
        e * R * (𝒮 (s + 770) * H) := by gcongr
    _ = e * R * (absLogHeight (z ∘ S) + 2 * affineAbsLogHeight y + (𝒮 (s + 770) + 1) * H) := by ring
    _ ≤ _ := by grw [constant]
end Size
end
