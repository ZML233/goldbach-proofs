import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M083
import Conjectures.Erdos.MerelAllDimensions.M084

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Elimination.Ideal.RootRelations
section
open MvPolynomial Set FunctionField
section
namespace Size
end Size
open Size
variable {k K ι ρ : Type*} [Field k] [Field K] [Algebra k K] {σ : GrowthScale} {s t g : ℕ}
  {S : Set k} {W Y : Set K} {a : K}
theorem Size.isSmallFamily_smallPolyRoots {ι : Type*} [Fintype ι] {τ : ι → K} (hσ : σ.Absorbs id)
    (hτ : AlgebraicIndependent k τ) [Finite S] (card : S.ncard + Fintype.card ι ≤ σ.dim s) :
    IsSmallFamily σ (s + 7) S (smallPolyRoots (σ s) (algebraMap k K '' S ∪ range τ)) := by
  have few : (algebraMap k K '' S ∪ range τ).ncard ≤ σ.dim s := by
    grw [ncard_union_le, ncard_image_le, ncard_range_le_card, card]
  obtain ⟨finite, count : _ ≤ σ (s + 6)⟩ :=
    ncard_le_of_subset_smallPolyRoots hσ (toFinite _) few subset_rfl
  have parameters : Fintype.card ι ≤ σ.dim (s + 7) := by (focus have := (le_of_add_le_right card); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact .of_algebraicIndependent hτ parameters finite (hσ.le_dim_succ_of_le_size count)
    (smallPolyRoots_mono (σ.mono le_self_add) subset_rfl)
section Points
theorem FunctionField.PlaceOver.mem_smallPolyRoots {L : Type*} [Field L] [Algebra k L]
    (π : PlaceOver k K L) {B : Set K} (hB : B ⊆ π.ring) {P} (small : P ∈ smallUnivariatePolys g B)
    (leading : π.toSpecialization P.leadingCoeff ≠ 0) (root : P.IsRoot a) :
    a ∈ π.ring ∧ π.toSpecialization a ∈ smallPolyRoots g (π.toSpecialization '' B) := by
  have mem : a ∈ π.ring := π.ring.mem_of_root_of_valuation_leadingCoeff_eq_one (φ := .id K)
    (fun i ↦ smallPolyValues_subset_subring hB (polynomial_coeff_mem_smallPolyValues small i))
    (π.valuation_eq_one_iff_toSpecialization_ne_zero.2 leading) root
  exact ⟨mem, π.toSpecialization.map_mem_smallPolyRoots hB mem small leading root⟩
variable [CharZero k]
theorem Size.IsSmallFamily.exists_placeOver_mapsTo_smallPolyRoots (h : IsSmallFamily σ s S W)
    (le : s ≤ t) (ha : a ∈ smallPolyValues (σ t) (algebraMap k K '' univ ∪ W)) (ne : a ≠ 0) :
    ∃ π : PlaceOver k K (AlgebraicClosure k), π.toSpecialization a ≠ 0 ∧ algebraMap k K '' S ∪ W ⊆ π.ring ∧
      MapsTo π.toSpecialization W (smallPolyRoots (σ (t + 15)) (algebraMap k (AlgebraicClosure k) '' S)) := by
  obtain ⟨l, b, free, few, roots⟩ := h.exists_parameters
  let B (U) := algebraMap k K '' U ∪ range b
  have subset : B S ⊆ B univ := by grind
  lift W to Finset K using h.finite
  have card : W.card ≤ σ.dim s := by simpa using h.ncard_le
  obtain ⟨P, P_small, P_ne, P_root : ∀ w ∈ W, P.IsRoot w⟩ :=
    exists_forall_isRoot_of_mem_smallPolyRoots (x := id) (d := σ (t + 12)) roots (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  have root : a ∈ smallPolyRoots (σ (t + 10)) (B univ) :=
    mem_smallPolyRoots_trans h.finite (by (focus (with_reducible refine (Set.ncard_coe_finset _).trans_le ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (mem_smallPolyRoots_of_mem_smallPolyValues ha)
      (roots.trans (smallPolyRoots_mono (σ.mono le) subset))
  obtain ⟨Q, Q_small, Q_ne, Q_root : Q.IsRoot a⁻¹⟩ := inv_mem_smallPolyRoots root
  have P_lead : P.leadingCoeff ∈ smallPolyValues (σ (t + 12)) (B univ) :=
    smallPolyValues_mono le_rfl subset (polynomial_coeff_mem_smallPolyValues P_small _)
  have Q_lead : Q.leadingCoeff ∈ smallPolyValues (σ (t + 12)) (B univ) :=
    polynomial_coeff_mem_smallPolyValues Q_small _
  obtain ⟨H, degree, eq : aeval b H = P.leadingCoeff * Q.leadingCoeff⟩ :=
    mem_smallPolyValues_iff_exists_aeval.1 (mul_mem_smallPolyValues P_lead Q_lead)
  obtain ⟨n, n_le : ∀ i, n i ≤ σ (t + 13), off⟩ := exists_eval_add_natCast_ne_zero
    (ne_zero_of_map (eq.trans_ne (by simp [P_ne, Q_ne])))
    (totalDegree_le_of_mem_smallPolysOver degree) Nat.cast_injective.injOn 0
  obtain ⟨π, over_n⟩ := (free.specializesOver (algebraMap k (AlgebraicClosure k) ∘ (n ·))).exists_placeOver
  obtain ⟨b_mem, b_value⟩ := forall_and.1 over_n
  let z := π.toSpecialization
  have regular {U} {Y : Set K} (hY : Y ⊆ π.ring) : algebraMap k K '' U ∪ Y ⊆ π.ring :=
    union_subset (image_subset_iff.2 fun c _ ↦ π.algebraMap_mem c) hY
  have on_B {U} : B U ⊆ π.ring := regular (range_subset_iff.2 b_mem)
  have product : z (aeval b H) ≠ 0 := by
    rw [π.toSpecialization_aeval b_mem, funext (f := z ∘ b) b_value, Ne,
      aeval_algebraMap_eq_zero_iff]
    simpa using off
  have leading : z P.leadingCoeff ≠ 0 ∧ z Q.leadingCoeff ≠ 0 := by
    rwa [eq, z.map_mul (P_lead.mem_of_subset on_B) (Q_lead.mem_of_subset on_B), mul_ne_zero_iff]
      at product
  choose finite (value : ∀ w ∈ W, z w ∈ smallPolyRoots (σ (t + 12)) (z '' B S)) using
    fun w hw ↦ π.mem_smallPolyRoots on_B P_small leading.1 (P_root w hw)
  have inverse : a⁻¹ ∈ π.ring := (π.mem_smallPolyRoots on_B Q_small leading.2 Q_root).1
  refine ⟨π, z.map_ne_zero (ha.mem_of_subset (regular finite)) inverse ne, regular finite,
    fun w hw ↦ ?_⟩
  refine mem_smallPolyRoots_of_subset_smallPolyValues
    (mem_smallPolyRoots_of_le (value w hw) (by omega)) ?_
  rintro _ ⟨_, ⟨c, hc, rfl⟩ | ⟨i, rfl⟩, rfl⟩ <;> simpa [z, b_value] using by (first | (solve | (focus open Size in ((try unfold smallPolysOver at *); refine mem_smallPolyValues_of_mem ?_; simp [*]))) | (solve | (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply natCast_mem_smallPolyValues); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))))
theorem Size.IsSmallFamily.exists_finset_mem_smallPolyRoots_of_mem_definingConstants
    (h : IsSmallFamily σ s S W) (le : s ≤ t) {c : k} (hc : c ∈ definingConstants k (σ t)
      {f : ρ → K | ∀ r, f r ∈ smallPolyValues (σ t) (algebraMap k K '' S ∪ W)}) :
    ∃ T : Finset (AlgebraicClosure k), T.card ≤ σ (t + 1) ∧ ↑T ⊆ smallPolyRoots (σ (t + 17)) (algebraMap k (AlgebraicClosure k) '' S) ∧
      algebraMap k (AlgebraicClosure k) c ∈ smallPolyRoots (σ (t + 5)) (algebraMap k (AlgebraicClosure k) '' S ∪ T) := by
  classical
  obtain ⟨m, hm, v, c, hv, free, hw, i, rfl⟩ := hc
  lift W to Finset K using h.finite
  set B := algebraMap k K '' S ∪ W
  set R := smallPolyRoots (σ (t + 17)) (algebraMap k (AlgebraicClosure k) '' S)
  let Z := {π : PlaceOver k K (AlgebraicClosure k) | B ⊆ π.ring ∧ MapsTo π.toSpecialization W R}
  let z (π : Z) := π.1.toSpecialization
  have linear (π r) (e : Fin m → k) : ∑ j, e j • z π (v j r) = z π (∑ j, e j • v j r) :=
    (π.1.isAlgHomOn.map_sum_smul e fun j _ ↦ (hv j r).mem_of_subset π.2.left).symm
  have values : LinearIndependent k fun j (p : Z × ρ) ↦ z p.1 (v j p.2) := by
    rw [Fintype.linearIndependent_iff] at free ⊢
    refine fun e zero ↦ free e (funext fun r ↦ by_contra fun ne ↦ ?_)
    have low : ∑ j, e j • v j r ∈ smallPolyValues (σ (t + 2)) (algebraMap k K '' univ ∪ W) := by
      simp only [Algebra.smul_def]
      (focus have := (fun j ↦ smallPolyValues_mono le_rfl
        (show B ⊆ algebraMap k K '' univ ∪ W by grind) (hv j r)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    obtain ⟨π, off, mem⟩ :=
      h.exists_placeOver_mapsTo_smallPolyRoots (by omega) low (by simpa using ne)
    exact off (by simpa [linear] using congrFun zero (⟨π, mem⟩, r))
  obtain ⟨J, det_ne⟩ := linearIndependent_iff_exists_det_ne_zero.1
    (FixedPoints.linearIndependent_smul_pi (G := Gal((AlgebraicClosure k)/k)) values)
  obtain ⟨g, π, r, minor⟩ : ∃ (g : Fin m → Gal((AlgebraicClosure k)/k)) (π : Fin m → Z) (r : Fin m → ρ),
      LinearIndependent (AlgebraicClosure k) fun j l ↦ g l (z (π l) (v j (r l))) :=
    ⟨_, _, _, Matrix.linearIndependent_rows_of_det_ne_zero det_ne⟩
  let y (l x) := g l (z (π l) x)
  let T := Finset.univ.image₂ y W
  have few : T.card ≤ σ (t + 1) :=
    (Finset.card_image₂_le ..).trans (by (focus have := ((ncard_coe_finset W).ge.trans h.ncard_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have roots : ↑T ⊆ R := Finset.forall_mem_image₂.2 fun l _ w hw ↦
    map_mem_smallPolyRoots (g l).toRingHom.injective (by simp [image_image]) ((π l).2.right hw)
  have entry (l) {x} (hx : x ∈ smallPolyValues (σ t) B) :
      y l x ∈ smallPolyValues (σ t) (algebraMap k (AlgebraicClosure k) '' S ∪ T) := by
    refine map_mem_smallPolyValues _ ?_ ((z _).map_mem_smallPolyValues (π l).2.left hx)
    rintro _ ⟨_, ⟨c, hc, rfl⟩ | mem, rfl⟩
    · exact .inl ⟨c, hc, by simp [z]⟩
    · exact .inr (Finset.mem_image₂_of_mem (Finset.mem_univ l) mem)
  have right (l) : ∑ j, algebraMap k (AlgebraicClosure k) (c j) * y l (v j (r l)) ∈
      smallPolyValues (σ t) (algebraMap k (AlgebraicClosure k) '' S ∪ T) := by
    simpa [y, ← linear, Algebra.smul_def (A := (AlgebraicClosure k))] using entry l (hw _)
  exact ⟨T, few, roots,
    mem_smallPolyRoots_of_linearIndependent (by simpa) minor (fun j l ↦ entry l (hv j _)) right i⟩
end Points
theorem definingConstants_subset_pi {n : ℕ} {V V' : Set K} (subset : V ⊆ V') :
    definingConstants k n V ⊆ definingConstants k n {f : Unit → K | ∀ r, f r ∈ V'} := by
  rintro _ ⟨m, hm, v, c, hv, free, sum_mem, mem⟩
  let w (i) (_ : Unit) := v i
  have sum_entry (r) : (∑ i, c i • w i) r ∈ V' := by simpa [w] using subset sum_mem
  exact ⟨m, hm, w, c, fun i _ ↦ subset (hv i), .of_comp (.proj ()) free, sum_entry, mem⟩
section Absorbs
variable [CharZero k] (h : IsSmallFamily σ s S W) (hσ : σ.Absorbs id) (le : s ≤ t)
include h hσ le
theorem Size.IsSmallFamily.definingConstants_pi_subset : definingConstants k (σ t)
    {f : ρ → K | ∀ r, f r ∈ smallPolyValues (σ t) (algebraMap k K '' S ∪ W)} ⊆
      smallPolyRoots (σ (t + 28)) S := fun c hc ↦ by
  obtain ⟨T, -, roots, root⟩ := h.exists_finset_mem_smallPolyRoots_of_mem_definingConstants le hc
  exact (map_mem_smallPolyRoots_iff (algebraMap k (AlgebraicClosure k)).injective).1 <|
    mem_smallPolyRoots_of_subset_smallPolyRoots hσ root (union_subset (by (focus open Size in (intro _ _; refine mem_smallPolyRoots_of_mem ?_; assumption))) roots)
theorem Size.IsSmallFamily.definingConstants_subset {V : Set K} {r : ℕ}
    (hV : V ⊆ smallPolyValues (σ t) (algebraMap k K '' S ∪ W)) (large : t + 28 ≤ r := by omega) :
    definingConstants k (σ t) V ⊆ smallPolyRoots (σ r) S :=
  (definingConstants_subset_pi hV).trans <|
    subset_smallPolyRoots_of_le (h.definingConstants_pi_subset hσ le) large
theorem Size.IsSmallFamily.hasSmallLinearRelations {r : ℕ} (large : t + 38 ≤ r := by omega) :
    HasSmallLinearRelations (σ t) (smallPolyRoots (σ r) S) (smallPolyValues (σ t) W) := by
  let U := smallPolyRoots (σ (t + 28)) S
  have constants : definingConstants k (σ t) (smallPolyValues (σ t) W) ⊆ U :=
    h.definingConstants_subset hσ le (smallPolyValues_mono le_rfl subset_union_right)
  have over_U : HasSmallLinearRelations (σ t) (smallPolyValues (σ (t + 3)) U) _ :=
    .of_definingConstants_subset le_rfl (constants.trans (by (focus open Size in (intro _ _; apply mem_smallFractions_of_mem_smallPolyValues; refine mem_smallPolyValues_of_mem ?_; assumption))))
  refine over_U.mono (fun c hc ↦ ?_) le_rfl
  exact mem_smallPolyRoots_of_subset_smallPolyRoots hσ
    (mem_smallPolyRoots_of_mem_smallPolyValues hc) le_rfl
end Absorbs
theorem Size.exists_sum_smul_eq_of_sum_smul_eq [CharZero k] {τ : Type*} [Fintype ι] [Fintype τ]
    {u : τ → K} (hu : AlgebraicIndependent k u) (few : Fintype.card τ ≤ σ.dim s) (hσ : σ.Absorbs id)
    (card : Fintype.card ι ≤ σ s) {v : ι → ρ → K} {b : ρ → K}
    (small : ∀ i a, v i a ∈ smallPolyRoots (σ s) (range u))
    (right : ∀ a, b a ∈ smallPolyRoots (σ s) (range u)) {c : ι → k}
    (eq : ∀ a, ∑ i, c i • v i a = b a) :
    ∃ e : ι → k, (∀ i, e i ∈ smallPolyRoots (σ (s + 63)) ∅) ∧ ∀ a, ∑ i, e i • v i a = b a := by
  set W := smallPolyRoots (σ s) (range u)
  have family : IsSmallFamily σ (s + 7) (∅ : Set k) W := by
    simpa using isSmallFamily_smallPolyRoots (S := ∅) hσ hu (by simpa)
  let V := {f : ρ → K | ∀ a, f a ∈ smallPolyValues (σ (s + 7)) (algebraMap k K '' ∅ ∪ W)}
  have constants : definingConstants k (σ (s + 7)) V ⊆ smallPolyRoots (σ (s + 63)) ∅ := by
    (focus have := (family.definingConstants_pi_subset (ρ := ρ) hσ le_rfl); open Size in ((try unfold smallPolysOver at *); (with_reducible apply subset_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have member {f} (hf : ∀ a, f a ∈ W) : f ∈ V := fun a ↦ mem_smallPolyValues_of_mem (.inr (hf a))
  have solvable : b ∈ Submodule.span k (range v) :=
    (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, by simpa [funext_iff]⟩
  simpa [funext_iff] using exists_sum_smul_eq_of_definingConstants_subset constants
    zero_mem_smallPolyRoots (by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (member <| small ·) (member right) solvable
open NumberField in
theorem Size.IsSmallFamily.definingConstants_subset_smallFractions [CharZero K]
    (h : IsSmallFamily σ s (∅ : Set ℚ) W) (le : s ≤ t) :
    definingConstants ℚ (σ t) (smallPolyValues (σ t) W) ⊆ smallFractions (σ (t + 26)) ∅ := by
  intro c hc
  obtain ⟨T, card, roots, root⟩ := h.exists_finset_mem_smallPolyRoots_of_mem_definingConstants le
    (definingConstants_subset_pi (by simp) hc)
  simp only [image_empty, empty_union] at roots root
  have height := calc Real.log (max c.num.natAbs c.den)
    _ = absLogHeight₁ (c : AlgebraicClosure ℚ) := (absLogHeight₁_ratCast c).symm
    _ ≤ 2 * σ (t + 5) * (T.card + 1) * (2 * σ (t + 17)) :=
      absLogHeight₁_le_card_mul_of_mem_smallPolyRoots root (by linarith [σ.one_le_cast (t + 17)])
        fun _ hx ↦ absLogHeight₁_le_of_mem_smallPolyRoots_empty (roots hx)
    _ ≤ σ (t + 24) := by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.one_le_cast _ _); positivity; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); positivity)
  have bound : max c.num.natAbs c.den ≤ 2 ^ σ (t + 26) :=
    mod_cast (Real.le_exp_of_log_le height).trans (Real.exp_le_two_pow (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))))
  exact smallFractions_eq_div.ge ⟨_, intCast_mem_smallPolyValues (le_of_max_le_left bound),
    _, natCast_mem_smallPolyValues_of_le_two_pow (le_of_max_le_right bound), c.num_div_den⟩
theorem Size.IsSmallFamily.exists_mem_span_smallPolyValues (h : IsSmallFamily σ s S W) (le : s ≤ t)
    (hY : Y ⊆ W) (ha : a ∈ smallPolyValues (σ t) (algebraMap k K '' univ ∪ Y)) :
    ∃ n ≤ σ (t + 2), ∃ v : Fin n → K,
      (∀ j, v j ∈ smallPolyValues (σ t) Y) ∧ a ∈ Submodule.span k (range v) := by
  obtain ⟨l, card, y, rfl⟩ := h.finite.exists_le_range_eq h.ncard_le hY
  obtain ⟨P, hP, rfl⟩ := mem_smallPolyValues_iff_exists_aeval.1 ha
  have degree := totalDegree_le_of_mem_smallPolysOver hP
  have few : P.support.card ≤ σ (t + 2) := card_support_le_of_totalDegree_le (by (focus open Size in ((try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) degree
  let e := P.support.equivFin.symm
  let v (j) := aeval y (monomial (e j).1 (1 : k))
  have values : MapsTo (aeval y).toLinearMap (basisMonomials _ k '' P.support) (range v) :=
    forall_mem_image.2 fun m hm ↦ ⟨e.symm ⟨m, hm⟩, by simp [v]⟩
  exact ⟨_, few, v, fun j ↦ aeval_monomial_mem_smallPolyValues degree (e j).2,
    Submodule.mapsTo_span values ((basisMonomials _ k).mem_span_repr_support P)⟩
theorem Size.IsSmallFamily.mem_smallPolyValues_smallPolyRoots [CharZero k] {r : ℕ}
    (h : IsSmallFamily σ s S W) (hσ : σ.Absorbs id) (hY : Y ⊆ W)
    (small : a ∈ smallPolyValues (σ t) (algebraMap k K '' S ∪ W))
    (ha : a ∈ smallPolyValues (σ t) (algebraMap k K '' univ ∪ Y))
    (le : s ≤ t ∧ t + 30 ≤ r := by omega) :
    a ∈ smallPolyValues (σ (t + 4)) (algebraMap k K '' smallPolyRoots (σ r) S ∪ Y) := by
  obtain ⟨n, few, v, mem, spanned⟩ := h.exists_mem_span_smallPolyValues le.1 hY ha
  obtain ⟨c, constant : ∀ j, c j ∈ smallPolyRoots (σ r) S, rfl : ∑ j, c j • v j = a⟩ :=
    exists_sum_smul_eq_of_definingConstants_subset
      (h.definingConstants_subset hσ (by omega) le_rfl le.2) zero_mem_smallPolyRoots (by simpa)
      (hv := by (focus open Size in ((with_reducible intro _); (with_reducible apply mem_smallPolyValues_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))) (hw := by (focus open Size in ((with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) spanned
  simp only [Algebra.smul_def]
  (focus open Size in ((with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyValues_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))
theorem Size.IsSmallFamily.exists_mul_mem_smallPolyValues [CharZero K]
    (h : IsSmallFamily σ s (∅ : Set ℚ) (insert a Y)) (le : s ≤ t)
    (ha : a ∈ smallPolyValues (σ t) (algebraMap ℚ K '' univ ∪ Y)) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 2 ^ σ (t + 30) ∧ d * a ∈ smallPolyValues (σ (t + 32)) Y := by
  have subset := subset_insert a Y
  obtain ⟨n, few, v, small, spanned⟩ := h.exists_mem_span_smallPolyValues le subset ha
  obtain ⟨c, fractions : ∀ j, c j ∈ smallFractions (σ (t + 28)) ∅, rfl : ∑ j, c j • v j = a⟩ :=
    exists_sum_smul_eq_of_definingConstants_subset
      (h.definingConstants_subset_smallFractions (t := t + 2) (by omega)) (by (focus open Size in (apply mem_smallFractions_of_mem_smallPolyValues; (with_reducible refine of_forall_level (x := _ + _) (P := fun t ↦ _ ∈ smallPolyValues (GrowthScale.size _ t) _) fun _ _ ↦ ?_); beta_reduce; (try unfold smallPolysOver at *); (with_reducible exact zero_mem_smallPolyValues)))) (by simpa)
      (hv := by (focus open Size in ((with_reducible intro _); (with_reducible apply mem_smallPolyValues_of_le_of_subset); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; grind))) (hw := by (focus open Size in (refine mem_smallPolyValues_of_mem ?_; simp [*]))) spanned
  obtain ⟨_, integer, unit, clears⟩ :=
    exists_common_denom (I := .univ) (g' := σ (t + 30)) (fun j _ ↦ fractions j) (by (focus (with_reducible apply GrowthScale.mul_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  obtain ⟨d, d_le, rfl⟩ := mem_smallPolyValues_empty.1 integer
  have numerators (j) : algebraMap ℚ K (d * c j) ∈ smallPolyValues (σ (t + 30)) Y :=
    map_mem_smallPolyValues _ (mapsTo_empty ..) (clears j (by simp))
  have eq : d * ∑ j, c j • v j = ∑ j, algebraMap ℚ K (d * c j) * v j := by
    simp [Finset.mul_sum, Algebra.smul_def, mul_assoc]
  have multiple : d * ∑ j, c j • v j ∈ smallPolyValues (σ (t + 32)) Y := by
    rw [eq]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  refine ⟨d.natAbs, by simpa using unit.ne_zero, d_le, ?_⟩
  obtain ⟨N, rfl | rfl⟩ := d.eq_nat_or_neg
  · simpa using multiple
  · simpa using neg_mem_smallPolyValues multiple
theorem Size.exists_small_irreducible_relation [CharZero k] {κ : Type*} [Fintype ι] [Fintype κ]
    (hσ : σ.Absorbs id) {w : ι → K} (card : Fintype.card ι ≤ σ.dim s) {e : Option κ ≃ ι}
    (free : AlgebraicIndependent k (w ∘ e ∘ some))
    (small : w (e none) ∈ smallPolyRoots (σ s) (algebraMap k K '' S ∪ range (w ∘ e ∘ some))) :
    ∃ Q : MvPolynomial ι k, Irreducible Q ∧ Q.totalDegree ≤ σ s ∧
      (∀ m, Q.coeff m ∈ smallPolyRoots (σ (s + 40)) S) ∧ ∀ P, aeval w P = 0 ↔ Q ∣ P := by
  have relation : HasSmallRelation (σ s) (algebraMap k K '' S) (w ∘ e) :=
    hasSmallRelation_optionElim_iff.2 (.inr small)
  obtain ⟨P, ne, degree, root⟩ := (relation.of_comp e.injective).exists_totalDegree_le
  obtain ⟨Q, prime, minimal : ∀ P, aeval w P = 0 ↔ Q ∣ P⟩ :=
    free.exists_prime_forall_aeval_eq_zero_iff_dvd
      (fun independent ↦ ne (independent.eq_zero_of_aeval_eq_zero P root)) e
  replace degree : Q.totalDegree ≤ σ s :=
    (totalDegree_le_of_dvd_of_isDomain ((minimal P).1 root) ne).trans degree
  have family : IsSmallFamily σ s S (range w) := .of_algebraicIndependent free
    ((Fintype.card_le_of_injective _ free.injective.of_comp).trans card) (finite_range w) (by (focus (with_reducible refine (Set.ncard_range_le_card _).trans ?_); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    (range_subset_iff.2 <| e.surjective.forall.2 <|
      Option.rec small fun j ↦ mem_smallPolyRoots_of_mem (.inr ⟨j, rfl⟩))
  obtain ⟨c, c_ne, coeff_mem⟩ :=
    (family.hasSmallLinearRelations hσ le_self_add le_rfl).exists_coeff_C_mul_mem
      (aeval w).toLinearMap prime.ne_zero (card_support_le_of_totalDegree_le card degree)
      (fun _ ↦ aeval_monomial_mem_smallPolyValues (degree.trans (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))) minimal
  have associated : Associated Q (C c * Q) := associated_unit_mul_right _ _ (c_ne.isUnit.map C)
  exact ⟨C c * Q, associated.irreducible prime.irreducible, (totalDegree_mul ..).trans (by simpa),
    coeff_mem, fun P ↦ (minimal P).trans associated.dvd_iff_dvd_left⟩
end
end

-- Lib.Hermitian.BoundedDomain.Automorphy
section
open Matrix Complex
noncomputable section
open scoped Matrix.Norms.Operator in
theorem Matrix.det_exp {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    (NormedSpace.exp A).det = exp A.trace := by
  let d : ContinuousMultilinearMap ℂ (fun _ : ι ↦ ι → ℂ) ℂ :=
    ⟨detRowAlternating.toMultilinearMap, continuous_id.matrix_det⟩
  have jacobi (M : Matrix ι ι ℂ) := calc d.linearDeriv M (A * M)
    _ = ∑ i, (M.updateRow i ((A * M) i)).det := d.linearDeriv_apply ..
    _ = A.trace * M.det := by
      simp [mul_apply_eq_vecMul, vecMul_eq_sum, det_updateRow_sum, trace, Finset.sum_mul]
  let f (t : ℂ) := (NormedSpace.exp (t • A)).det
  have deriv (t) : HasDerivAt f (A.trace * f t) t :=
    ((d.hasFDerivAt _).comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)).congr_deriv (jacobi _)
  have zero (t) : HasDerivAt (fun t ↦ f t / exp (t * A.trace)) 0 t :=
    ((deriv t).div (hasDerivAt_mul_const A.trace).cexp (exp_ne_zero _)).congr_deriv (by ring)
  simpa [f, div_eq_one_iff_eq] using
    is_const_of_deriv_eq_zero (fun t ↦ (zero t).differentiableAt) (fun t ↦ (zero t).deriv) 1 0
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {x y : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℂ}
theorem HermitianDatum.ad_mul_eq_smul_iff {d} {B : Matrix (Fin n) (Fin d) ℂ} :
    (D.ad ℝ y).map ofReal * B = I • B ↔ ∀ v, B *ᵥ v ∈ D.pPlus y := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, smul_mulVec, mem_pPlus_iff_lie, D.map_ofReal_ad,
    ad_mulVec]
theorem HermitianDatum.hodgeForm_mulVec_of_mem_pPlus {v} (hv : v ∈ D.pPlus y) :
    (D.hodgeForm y).map ofReal *ᵥ v = D.killing ℂ *ᵥ v := by
  simp [D.map_ofReal_hodgeForm, LieLattice.cartanInvolution, two_smul, sq, Matrix.map_add,
    map_ofReal_mul, D.map_ofReal_ad, ← mulVec_mulVec, add_mulVec, neg_mulVec, mulVec_neg,
    mem_pPlus_iff_lie.1 hv, smul_smul]
open scoped ComplexOrder in
variable (D) in
theorem HermitianDatum.exists_baseFrame : ∃ T : Matrix (Fin n) (Fin D.dim) ℂ,
    T.mulVecLin.range = D.pPlus D.base ∧ Tᴴ * D.killing ℂ * T = 1 := by
  have posDef := (posDef_hodgeForm D.base_mem_domain).map_ofReal
  let := toNormedAddCommGroup _ posDef
  let := toSeminormedAddCommGroup _ posDef.posSemidef
  let := toInnerProductSpace _ posDef.posSemidef
  let b := (stdOrthonormalBasis ℂ (D.pPlus D.base)).reindex
    (finCongr (finrank_pPlus base_mem_domain))
  refine ⟨(of fun j ↦ (b j).1)ᵀ, ?spans, ext fun i j ↦ ?orthonormal⟩
  case spans =>
    simpa [range_mulVecLin, Submodule.map_span, ← Set.range_comp] using!
      congrArg (Submodule.map (Submodule.subtype _)) b.toBasis.span_eq
  case orthonormal =>
    have inner_eq : inner ℂ (b i) (b j) = star (b i).1 ⬝ᵥ D.killing ℂ *ᵥ b j := by
      rw [← hodgeForm_mulVec_of_mem_pPlus (b j).2, dotProduct_comm]
      rfl
    rw [mul_mul_apply]
    exact inner_eq.symm.trans (b.inner_eq_ite i j)
variable (D)
def HermitianDatum.baseFrame : Matrix (Fin n) (Fin D.dim) ℂ := D.exists_baseFrame.choose
def HermitianDatum.coframe : Matrix (Fin D.dim) (Fin n) ℂ := D.baseFrameᴴ * D.killing ℂ
def HermitianDatum.hodgeFrame (y : Fin n → ℝ) : Matrix (Fin n) (Fin D.dim) ℂ :=
  D.innerAut ℂ (D.harishChandraCoord D.base y) * D.baseFrame
def HermitianDatum.automorphyFactor (g : Matrix (Fin n) (Fin n) ℂ) (y : Fin n → ℝ) : ℂ :=
  (D.coframe * (g * D.hodgeFrame y)).det
def HermitianDatum.frameVolume (B : Matrix (Fin n) (Fin D.dim) ℂ) : NNReal :=
  .sqrt ‖(Bᴴ * D.killing ℂ * B).det‖₊
def HermitianDatum.kernelMetric (y : Fin n → ℝ) : NNReal := D.frameVolume (D.hodgeFrame y)
theorem HermitianDatum.hodgeFrame_base : D.hodgeFrame D.base = D.baseFrame := by
  simp [hodgeFrame, D.innerAut_zero]
theorem HermitianDatum.range_baseFrame : D.baseFrame.mulVecLin.range = D.pPlus D.base :=
  D.exists_baseFrame.choose_spec.1
theorem HermitianDatum.coframe_mul_baseFrame : D.coframe * D.baseFrame = 1 := D.exists_baseFrame.choose_spec.2
variable {D}
theorem HermitianDatum.range_hodgeFrame (hy : y ∈ D.domain) : (D.hodgeFrame y).mulVecLin.range = D.pPlus y := by
  rw [hodgeFrame, mulVecLin_mul, LinearMap.range_comp, range_baseFrame,
    (isTranslate_harishChandraCoord hy base_mem_domain).2]
theorem HermitianDatum.coframe_mul_ad {ν} {a : ℂ} (scalar : ∀ Z ∈ D.pMinus D.base, ⁅ν, Z⁆ = a • Z) :
    D.coframe * D.ad ℂ ν = -a • D.coframe := by
  have conj {w} (hw : w ∈ D.pPlus D.base) : star w ∈ D.pMinus D.base := by
    have bracket : star ⁅ofReal ∘ D.base, w⁆ = ⁅ofReal ∘ D.base, star w⁆ := by
      simpa [Function.comp_def] using! D.comp_lie (ofReal ∘ D.base) w (starRingEnd ℂ)
    simp [D.mem_pMinus_iff_lie, ← bracket, mem_pPlus_iff_lie.1 hw]
  have eigen : D.ad ℂ ν * D.baseFrameᴴᵀ = a • D.baseFrameᴴᵀ := ext_col fun j ↦
    (ad_mulVec ..).trans (scalar _ (conj (D.range_baseFrame.le ⟨_, mulVec_single_one _ j⟩)))
  calc D.coframe * D.ad ℂ ν = -((D.ad ℂ ν * D.baseFrameᴴᵀ)ᵀ * D.killing ℂ) := by
        simp [coframe, Matrix.mul_assoc, D.transpose_ad_mul_killing]
    _ = -a • D.coframe := by simp [eigen, coframe]
theorem HermitianDatum.coframe_mul_hodgeFrame (hy : y ∈ D.domain) : D.coframe * D.hodgeFrame y = 1 := by
  have kills : D.coframe * D.ad ℂ (D.harishChandraCoord D.base y) = 0 := by
    simpa using coframe_mul_ad (a := 0) fun _ mem ↦ by
      simpa using (isShort_hodgeCocharacter base_mem_domain).lie_eq_zero_of_mem_tangent
        (harishChandraCoord_mem_pMinus hy base_mem_domain) mem
  rw [hodgeFrame, ← Matrix.mul_assoc, LieLattice.innerAut,
    mul_exp_eq_exp_mul (kills.trans (Matrix.zero_mul _).symm)]
  simp [coframe_mul_baseFrame]
theorem HermitianDatum.isProj_hodgeFrame_mul_coframe (hy : y ∈ D.domain) :
    LinearMap.IsProj (D.pPlus y) (D.hodgeFrame y * D.coframe).mulVecLin := by
  rw [← range_hodgeFrame hy]
  exact ⟨by simp [-mulVec_mulVec], by simp [Matrix.mul_assoc, coframe_mul_hodgeFrame hy]⟩
theorem HermitianDatum.hodgeFrame_mul_eq_iff (hy : y ∈ D.domain) {d} {B : Matrix (Fin n) (Fin d) ℂ} :
    D.hodgeFrame y * (D.coframe * B) = B ↔ ∀ v, B *ᵥ v ∈ D.pPlus y := by
  simp [ext_iff_mulVec (A := _ * (_ * _)), (isProj_hodgeFrame_mul_coframe hy).mem_iff_map_id]
variable (D) in
def HermitianDatum.frameBundle : SubspaceFrameBundle (Fin n → ℝ) n D.dim where
  domain := D.domain
  IsFrame y B := y ∈ D.domain ∧ (D.ad ℝ y).map ofReal * of B = I • of B ∧ (of B).rank = D.dim
  frame := D.hodgeFrame
  coframe := D.coframe
  dual_mul_frame := coframe_mul_hodgeFrame
  injOn_frame x hx y hy (eq : D.hodgeFrame x = D.hodgeFrame y) :=
    (isTranslate_one hx).unique ⟨hy, by simp [← range_hodgeFrame, hx, hy, eq], hx⟩
  isFrame_iff y B := and_congr_right fun hy => by
    rw [ad_mul_eq_smul_iff, ← hodgeFrame_mul_eq_iff hy]
    exact (exists_eq_mul_iff_of_leftInverse (coframe_mul_hodgeFrame hy)).symm
theorem HermitianDatum.isFrame_iff_range_eq {B : Fin n → Fin D.dim → ℂ} :
    D.frameBundle.IsFrame y B ↔ y ∈ D.domain ∧ (of B).mulVecLin.range = D.pPlus y := by
  refine and_congr_right fun hy => ?_
  have dim := finrank_pPlus hy
  rw [ad_mul_eq_smul_iff]
  refine ⟨fun ⟨mem, rank_eq⟩ => ?_, fun eq => ⟨fun v => eq.le ⟨v, rfl⟩, by rw [rank, eq, dim]⟩⟩
  exact Submodule.eq_of_le_of_finrank_eq (Set.forall_mem_range.2 mem) (rank_eq.trans dim.symm)
theorem HermitianDatum.isTranslate_iff_isFrame {B} (hB : D.frameBundle.IsFrame x B) :
    D.IsTranslate g x y ↔ D.frameBundle.IsFrame y (g * of B :) := by
  have range : (g * of B).mulVecLin.range = (D.pPlus x).map g.mulVecLin := by
    rw [mulVecLin_mul, LinearMap.range_comp, (isFrame_iff_range_eq.1 hB).2]
  refine .trans ?_ isFrame_iff_range_eq.symm
  exact ⟨fun h => ⟨h.1, range.trans h.2.symm⟩, fun h => ⟨h.1, h.2.symm.trans range, hB.1⟩⟩
theorem HermitianDatum.IsTranslate.isFrame (h : D.IsTranslate g x y) :
    D.frameBundle.IsFrame y (g * D.hodgeFrame x :) :=
  (isTranslate_iff_isFrame (D.frameBundle.isFrame_frame h.mem_left)).1 h
section
open scoped Matrix.Norms.Operator
theorem HermitianDatum.automorphyFactor_mem_growthLE (g : Matrix (Fin n) (Fin n) ℂ) :
    D.automorphyFactor g ∈ D.growthLE 0 :=
  comp_harishChandraCoord_mem_growthLE fun Z => analyticAt_det <| analyticAt_matrix_iff.1 <|
    analyticAt_const.matrix_mul <| analyticAt_const.matrix_mul <|
      (D.analyticAt_innerAut Z).matrix_mul analyticAt_const
theorem HermitianDatum.continuousOn_kernelMetric : ContinuousOn (D.kernelMetric · : _ → ℝ) D.domain := by
  have volume : Continuous (D.frameVolume · : _ → ℝ) := by
    unfold frameVolume
    fun_prop
  exact (volume.comp (D.continuous_innerAut.matrix_mul continuous_const)).comp_continuousOn
    (D.periodDomain.analyticOnNhd_coord base_mem_domain).continuousOn
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}
  (hβ : D.IsHolomorphicMap β s)
include hβ
theorem ChartedSet.IsHolomorphicMap.analyticAt_hodgeFrame {w} (hw : w ∈ s) :
    AnalyticAt ℂ (fun w => D.hodgeFrame (β w)) w :=
  ((D.analyticAt_innerAut _).matrix_mul analyticAt_const).comp
    (analyticOnNhd_harishChandraCoord_comp base_mem_domain hβ w hw)
theorem ChartedSet.IsHolomorphicMap.analyticOnNhd_automorphyFactor
    {g : E → Matrix (Fin n) (Fin n) ℂ} (hg : ∀ i j, AnalyticOnNhd ℂ (fun w => g w i j) s) :
    AnalyticOnNhd ℂ (fun w => D.automorphyFactor (g w) (β w)) s := fun w hw =>
  analyticAt_det <| analyticAt_matrix_iff.1 <| analyticAt_const.matrix_mul <|
    (analyticAt_matrix_iff.2 (hg · · w hw)).matrix_mul (hβ.analyticAt_hodgeFrame hw)
end
theorem HermitianDatum.automorphyFactor_one (hy : y ∈ D.domain) : D.automorphyFactor 1 y = 1 := by
  simp [automorphyFactor, coframe_mul_hodgeFrame hy]
theorem HermitianDatum.IsTranslate.automorphyFactor_mul (h : D.IsTranslate g x y) (g' : Matrix (Fin n) (Fin n) ℂ) :
    D.automorphyFactor (g' * g) x = D.automorphyFactor g' y * D.automorphyFactor g x := by
  rw [automorphyFactor, Matrix.mul_assoc]
  exact D.frameBundle.relativeDet_mul_left h.isFrame g'
theorem HermitianDatum.IsRealAut.automorphyFactor_mul {g g' : Matrix (Fin n) (Fin n) ℝ} (hg' : D.IsRealAut g')
    (hy : y ∈ D.domain) : D.automorphyFactor ((g * g').map ofReal) y =
      D.automorphyFactor (g.map ofReal) (g' *ᵥ y) * D.automorphyFactor (g'.map ofReal) y := by
  rw [map_ofReal_mul, (hg'.isTranslate hy).automorphyFactor_mul]
theorem HermitianDatum.IsTranslate.automorphyFactor_ne_zero (h : D.IsTranslate g x y) :
    D.automorphyFactor g x ≠ 0 :=
  D.frameBundle.relativeDet_ne_zero h.isFrame
theorem HermitianDatum.kernelMetric_base : D.kernelMetric D.base = 1 := by
  simp [kernelMetric, frameVolume, hodgeFrame_base, ← coframe.eq_1, coframe_mul_baseFrame]
theorem HermitianDatum.frameVolume_mul_right (B : Matrix (Fin n) (Fin D.dim) ℂ) (u : Matrix _ (Fin D.dim) ℂ) :
    D.frameVolume (B * u) = D.frameVolume B * ‖u.det‖ := by
  have gram : (B * u)ᴴ * D.killing ℂ * (B * u) = uᴴ * (Bᴴ * D.killing ℂ * B) * u := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [frameVolume, gram]
  simp [frameVolume, mul_left_comm √‖u.det‖, mul_assoc]
theorem HermitianDatum.frameVolume_eq {B} (hB : D.frameBundle.IsFrame y B) :
    D.frameVolume (of B) = D.kernelMetric y * ‖D.frameBundle.relativeDet B‖ := by
  rw [← D.frameBundle.frame_mul_dual_mul hB]
  exact frameVolume_mul_right ..
theorem HermitianDatum.IsTranslate.frameVolume_mul (h : D.IsTranslate g x y) :
    D.frameVolume (g * D.hodgeFrame x) = D.kernelMetric y * ‖D.automorphyFactor g x‖ :=
  frameVolume_eq h.isFrame
namespace HermitianDatum.IsRealAut
variable {σ : Matrix (Fin n) (Fin n) ℝ} (hσ : D.IsRealAut σ)
include hσ
theorem frameVolume_mul (B) : D.frameVolume (σ.map ofReal * B) = D.frameVolume B := by
  have unitary : (σ.map ofReal)ᴴ * D.killing ℂ * σ.map ofReal = D.killing ℂ := by
    rw [show (σ.map ofReal)ᴴ = (σ.map ofReal)ᵀ by ext; simp]
    exact (hσ.isHom.map ofRealHom).transpose_mul_killing_mul
      (hσ.isUnit.map ofRealHom.mapMatrix)
  conv_rhs => rw [frameVolume, ← unitary]
  simp only [frameVolume, conjTranspose_mul, Matrix.mul_assoc]
theorem kernelMetric_mul_norm_automorphyFactor (hy : y ∈ D.domain) :
    D.kernelMetric (σ *ᵥ y) * ‖D.automorphyFactor (σ.map ofReal) y‖ = D.kernelMetric y := by
  rw [← (hσ.isTranslate hy).frameVolume_mul, hσ.frameVolume_mul, kernelMetric]
end HermitianDatum.IsRealAut
theorem HermitianDatum.kernelMetric_pos (hy : y ∈ D.domain) : 0 < D.kernelMetric y := by
  obtain ⟨H, -, rfl⟩ := (mem_domain_iff_exists_innerAut base_mem_domain).1 hy
  have law := (D.isRealAut_innerAut H).kernelMetric_mul_norm_automorphyFactor base_mem_domain
  exact pos_of_ne_zero fun zero => by simp [zero, kernelMetric_base] at law
theorem HermitianDatum.automorphyFactor_eq_det {B} {A : Matrix (Fin D.dim) (Fin D.dim) ℂ}
    (hB : D.frameBundle.IsFrame y B) (action : g * of B = of B * A) :
    D.automorphyFactor g y = A.det :=
  mul_right_cancel₀ (D.frameBundle.relativeDet_ne_zero hB) <|
    calc D.automorphyFactor g y * D.frameBundle.relativeDet B
      _ = D.frameBundle.relativeDet (g * of B :) := (D.frameBundle.relativeDet_mul_left hB g).symm
      _ = A.det * D.frameBundle.relativeDet B := by
        rw [action, D.frameBundle.relativeDet_mul, mul_comm]
theorem HermitianDatum.isTranslate_innerAut_self (hx : x ∈ D.domain) {ξ} (mem : ξ ∈ D.hodgeFiltration x) :
    D.IsTranslate (D.innerAut ℂ ξ) x x ∧ D.automorphyFactor (D.innerAut ℂ ξ) x =
      exp (ξ ⬝ᵥ D.killing ℂ *ᵥ hodgeCocharacter x / 2) := by
  have short := isShort_hodgeCocharacter hx
  let M := D.coframe * (D.ad ℂ ξ * D.hodgeFrame x)
  have keeps : D.hodgeFrame x * M = D.ad ℂ ξ * D.hodgeFrame x :=
    (hodgeFrame_mul_eq_iff hx).2 fun v => by
      simpa [← mulVec_mulVec] using!
        short.filtrationZero_le_normalizer mem _ ((range_hodgeFrame hx).le ⟨v, rfl⟩)
  have acts : D.hodgeFrame x * NormedSpace.exp M = D.innerAut ℂ ξ * D.hodgeFrame x :=
    mul_exp_eq_exp_mul keeps
  have frame := D.frameBundle.isFrame_frame hx
  have moved : D.frameBundle.IsFrame x (D.innerAut ℂ ξ * D.hodgeFrame x :) :=
    acts ▸ D.frameBundle.isFrame_mul frame (by simp [det_exp])
  refine ⟨(isTranslate_iff_isFrame frame).2 moved, ?_⟩
  rw [automorphyFactor_eq_det frame acts.symm, det_exp, trace_mul_comm, Matrix.mul_assoc,
    D.isKilling.trace_ad_mul_of_isProj short mem (isProj_hodgeFrame_mul_coframe hx)]
end
end
end

-- Lib.Hermitian.BoundedDomain.Kernel
section
open Matrix Complex
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {x y N N' : Fin n → ℝ} {κ : ℝ}
variable (D N) in
abbrev imaginaryTranslation : Matrix (Fin n) (Fin n) ℂ := D.innerAut ℂ (I • ofReal ∘ N)
theorem imaginaryTranslation_add (commute : ⁅N, N'⁆ = 0) :
    D.imaginaryTranslation (N + N') = D.imaginaryTranslation N * D.imaginaryTranslation N' := by
  rw [← D.innerAut_add_of_commute (by simp [← D.ofReal_comp_lie, commute])]
  exact congrArg (D.innerAut ℂ) (funext (by simp [mul_add]))
theorem IsTranslate.neg {Z} (h : D.IsTranslate (D.innerAut ℂ Z) x y) :
    D.IsTranslate (D.innerAut ℂ (-Z)) y x :=
  ⟨h.mem_left, by simp [h.2, ← Submodule.map_comp, ← mulVecLin_mul, D.innerAut_neg_mul], h.1⟩
theorem IsNormalisedSubalgebra.mem_slice_of_imaginaryTranslation {U}
    (hU : D.IsNormalisedSubalgebra U y) (hN : N ∈ U.realSpan)
    (h : D.IsTranslate (D.imaginaryTranslation N) x y) : x ∈ D.slice U y :=
  hU.mem_slice_of_isTranslate
    (neg_mem (Submodule.smul_mem _ I (Submodule.ofReal_mem_piBaseChange_iff.2 hN))) h.neg
namespace Polydisc
variable (P : D.Polydisc x) {c c' : P.ι → ℝ}
variable (c) in
def volumeFactor : ℝ := ∏ j, c j ^ P.weight j
theorem volumeFactor_pos (hc : ∀ j, 0 < c j) : 0 < P.volumeFactor c :=
  Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hc j) _
theorem volumeFactor_le_pow_mul {q : ℝ} (hq : 1 ≤ q)
    (le : ∀ j, c j ∈ Set.Ioc 0 (q * c' j)) : P.volumeFactor c ≤ q ^ n * P.volumeFactor c' :=
  have pos (j) : 0 < c' j := pos_of_mul_pos_right ((le j).1.trans_le (le j).2) (by positivity)
  calc _ ≤ ∏ j, (q * c' j) ^ P.weight j :=
        Finset.prod_le_prod₀ (fun j _ => Real.rpow_nonneg (le j).1.le _)
          fun j _ => Real.rpow_le_rpow (le j).1.le (le j).2 (by linarith [P.one_le_weight j])
    _ = q ^ (∑ j, P.weight j) * P.volumeFactor c' := by
        simp only [Real.mul_rpow (zero_le_one.trans hq) (pos _).le, Finset.prod_mul_distrib,
          Real.rpow_sum_of_pos (one_pos.trans_le hq), volumeFactor]
    _ ≤ _ := by
        have nonneg := (P.volumeFactor_pos pos).le
        grw [P.sum_weight_le, Real.rpow_natCast]
theorem one_le_volumeFactor (hc : ∀ j, 1 ≤ c j) :
    1 ≤ P.volumeFactor c ∧ ∀ i, c i ≤ P.volumeFactor c := by
  have le (j) : c j ≤ c j ^ P.weight j := Real.self_le_rpow_of_one_le (hc j) (P.one_le_weight j)
  have one_le (j) : 1 ≤ c j ^ P.weight j := (hc j).trans (le j)
  refine ⟨Finset.one_le_prod₀ fun j _ => one_le j, fun i => (le i).trans ?_⟩
  simpa using! Finset.prod_mono_set_of_one_le₀ one_le (Finset.subset_univ {i})
theorem imaginaryTranslation_eq_mul (hc : ∀ j, 0 < c j) {t} (ht : t = fun j => (c j).log) :
    D.imaginaryTranslation (P.combination (c - 1)) = (D.innerAut ℝ (P.flatVector t)).map ofReal *
      D.innerAut ℂ (I • ofReal ∘ P.combination t - ofReal ∘ P.flatVector t) := by
  set T := P.flatVector t
  set M := P.combination t
  set ξ := I • ofReal ∘ M - ofReal ∘ T
  let W := P.combination 1
  let e := D.imaginaryTranslation W
  have bracket : ⁅W, T⁆ = -M := by simp [← lie_skew W, T, W, M, P.flatVector_lie_combination]
  have commute : ⁅W, M⁆ = 0 := P.combination_lie_combination ..
  have conj : e *ᵥ (-ofReal ∘ T) = ξ := by
    rw [D.innerAut_mulVec_of_lie_lie_eq_zero] <;>
      simp [ξ, ← D.ofReal_comp_lie, bracket, commute, neg_add_eq_sub]
  let g := (D.innerAut ℝ T).map ofReal
  have hom : D.IsEndomorphism g := (D.isRealAut_innerAut T).isHom.map ofRealHom
  have scales : D.innerAut ℝ T *ᵥ W = P.combination (c - 1) + W := by
    simpa [T, W, ht] using (P.innerAut_mulVec_combination hc).1
  have aut : D.IsAutomorphism e := D.isAutomorphism_innerAut _
  refine aut.isUnit.mul_right_cancel ?_
  calc _ = D.imaginaryTranslation (P.combination (c - 1) + W) * g * D.innerAut ℂ (-ofReal ∘ T) := by
        rw [← imaginaryTranslation_add (P.combination_lie_combination ..)]
        simp only [g, D.map_innerAut, mul_assoc, D.innerAut_mul_neg, mul_one, W]
    _ = g * e * D.innerAut ℂ (-ofReal ∘ T) := by
        rw [hom.mul_innerAut, mulVec_smul, ← ofReal_comp_mulVec, scales]
    _ = g * D.innerAut ℂ ξ * e := by
        rw [mul_assoc, aut.isHom.mul_innerAut, conj, mul_assoc]
theorem isTranslate_point (hc : ∀ j, 0 < c j) (hN : N = P.combination (c - 1)) :
    D.IsTranslate (D.imaginaryTranslation N) x (P.point c) ∧
      D.frameVolume (D.imaginaryTranslation N * D.hodgeFrame x) =
        D.kernelMetric x * P.volumeFactor c := by
  rw [hN, P.imaginaryTranslation_eq_mul hc rfl]
  set t := fun j => (c j).log
  set M := P.combination t
  set ξ := I • ofReal ∘ M - ofReal ∘ P.flatVector t
  have real := D.isRealAut_innerAut (P.flatVector t)
  have mem : ξ ∈ D.hodgeFiltration x := ⟨I • ofReal ∘ M, by
    simp [ξ, M, flatVector, hodgeCocharacter_apply, smul_smul, D.ofReal_comp_lie, sub_eq_add_neg, add_comm]⟩
  obtain ⟨fixes, factor⟩ := isTranslate_innerAut_self P.mem mem
  have killing (v) : ofReal ∘ v ⬝ᵥ D.killing ℂ *ᵥ ofReal ∘ x = (v ⬝ᵥ D.killing ℝ *ᵥ x : ℝ) :=
    (D.map_dotProduct_killing_mulVec v x ofRealHom).symm
  have value : (ξ ⬝ᵥ D.killing ℂ *ᵥ hodgeCocharacter x / 2).re = ∑ j, t j * P.weight j := by
    simp [ξ, hodgeCocharacter_apply, mulVec_neg, mulVec_smul, killing, M, D.killing_comm _ x,
      P.killing_combination]
  refine ⟨fixes.trans (real.isTranslate P.mem), ?_⟩
  calc _ = D.kernelMetric x * ‖D.automorphyFactor (D.innerAut ℂ ξ) x‖ := by
        rw [Matrix.mul_assoc, real.frameVolume_mul, fixes.frameVolume_mul]
    _ = D.kernelMetric x * P.volumeFactor c := by
        simp only [factor, norm_exp, value, Real.exp_sum, volumeFactor, t,
          Real.rpow_def_of_pos (hc _)]
end Polydisc
theorem norm_automorphyFactor_imaginaryTranslation_add_self :
    ‖D.automorphyFactor (D.imaginaryTranslation (N + N)) D.base‖ =
      D.frameVolume (D.imaginaryTranslation N * D.hodgeFrame D.base) ^ 2 := by
  rw [imaginaryTranslation_add (lie_self N)]
  set g := D.imaginaryTranslation N
  have adjoint : gᴴ * D.killing ℂ = D.killing ℂ * g := by
    have real : -star (I • ofReal ∘ N) = I • ofReal ∘ N := by simp [Pi.star_def, funext_iff]
    simpa only [exp_conjTranspose, real] using!
      (mul_exp_eq_exp_mul (D.conjTranspose_ad_mul_killing (I • ofReal ∘ N)).symm).symm
  let T := D.baseFrame
  have gram : Tᴴ * D.killing ℂ * (g * g * T) = (g * T)ᴴ * D.killing ℂ * (g * T) := by
    rw [conjTranspose_mul, Matrix.mul_assoc _ gᴴ, adjoint]
    simp only [Matrix.mul_assoc]
  rw [frameVolume, ← NNReal.coe_pow, NNReal.sq_sqrt, automorphyFactor, coframe, hodgeFrame_base,
    gram, coe_nnNorm]
theorem Polydisc.kernelMetric_point (P : D.Polydisc D.base) {c} (hc : ∀ j, 0 < c j) :
    D.kernelMetric (P.point c) = (P.volumeFactor fun j => ((1 + c j) / 2) ^ 2 / c j)⁻¹ := by
  let m (j) := (1 + c j) / 2
  have hm (j) : 0 < m j := by positivity [hc j]
  let N := P.combination (m - 1)
  have double : N + N = P.combination (c - 1) := by
    rw [← map_add]
    exact congrArg _ (funext fun j => show m j - 1 + (m j - 1) = c j - 1 by ring)
  obtain ⟨up, volume⟩ := P.isTranslate_point hc double
  have whole : D.kernelMetric (P.point c) * P.volumeFactor m ^ 2 = P.volumeFactor c := by
    simpa only [up.frameVolume_mul, (P.isTranslate_point hm (N := N) rfl).2,
      norm_automorphyFactor_imaginaryTranslation_add_self, kernelMetric_base, NNReal.coe_one,
      one_mul] using volume
  calc _ = P.volumeFactor c / P.volumeFactor m ^ 2 :=
        eq_div_of_mul_eq (by positivity [P.volumeFactor_pos hm]) whole
    _ = (P.volumeFactor fun j => m j ^ 2 / c j)⁻¹ := by
        simp only [volumeFactor, sq, Real.div_rpow (mul_self_nonneg _) (hc _).le, inv_div,
          Real.mul_rpow (hm _).le (hm _).le, Finset.prod_div_distrib, Finset.prod_mul_distrib]
theorem Polydisc.kernelMetric_point_le (P : D.Polydisc D.base) {c} (hc : ∀ j, 1 < c j) :
    (D.kernelMetric (P.point c) : ℝ) ≤ 1 ∧ ∀ j, c j ≤ 4 / D.kernelMetric (P.point c) := by
  have pos (j) : 0 < c j := one_pos.trans (hc j)
  rw [P.kernelMetric_point pos, div_inv_eq_mul]
  have large (j) : 1 ≤ ((1 + c j) / 2) ^ 2 / c j :=
    (one_le_div (pos j)).2 (by linarith [sq_nonneg (1 - c j)])
  have ⟨one_le, factor_le⟩ := P.one_le_volumeFactor large
  refine ⟨inv_le_one_of_one_le₀ one_le, fun j => ?_⟩
  calc c j ≤ 4 * (((1 + c j) / 2) ^ 2 / c j) := by
        rw [← mul_div_assoc, le_div_iff₀ (pos j)]
        linarith [pos j]
    _ ≤ _ := by grw [factor_le j]
theorem kernelMetric_le_one (hy : y ∈ D.domain) : (D.kernelMetric y : ℝ) ≤ 1 := by
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hy base_mem_domain
  exact (P.kernelMetric_point_le hc).1
theorem hodgeNormsComparable_div_kernelMetric (hy : y ∈ D.domain) :
    D.HodgeNormsComparable (4 / D.kernelMetric y) D.base y := by
  have one_le : 1 ≤ 4 / (D.kernelMetric y : ℝ) :=
    (one_le_div (NNReal.coe_pos.2 (kernelMetric_pos hy))).2 (by linarith [kernelMetric_le_one hy])
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hy base_mem_domain
  exact (P.hodgeNormsComparable_point_iff_le hc one_le).2 (P.kernelMetric_point_le hc).2
theorem HodgeNormsComparable.one_le_pow_mul_kernelMetric (h : D.HodgeNormsComparable κ D.base y) :
    1 ≤ κ ^ n * D.kernelMetric y := by
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point h.mem_right h.mem
  have pos (j) : 0 < c j := one_pos.trans (hc j)
  let f (j) := ((1 + c j) / 2) ^ 2 / c j
  have f_pos (j) : 0 < f j := by positivity [pos j]
  have f_le (j) : f j ≤ κ :=
    calc _ ≤ c j := (div_le_iff₀ (pos j)).2 (by nlinarith [hc j])
      _ ≤ κ := (P.hodgeNormsComparable_point_iff_le hc h.one_le).1 h j
  have product : P.volumeFactor f ≤ κ ^ n := by
    simpa [Polydisc.volumeFactor] using
      P.volumeFactor_le_pow_mul (c' := 1) h.one_le (by simp [f_pos, f_le])
  have kernel : D.kernelMetric (P.point c) = (P.volumeFactor f)⁻¹ := P.kernelMetric_point pos
  rwa [kernel, le_mul_inv_iff₀ (P.volumeFactor_pos f_pos), one_mul]
end HermitianDatum
end
end

-- Lib.Hermitian.BoundedDomain.Bounds
section
open Matrix Complex
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ}
  {σ : GrowthScale} {s : ℕ}
theorem Chart.hodgeNormsComparable_point (c : D.Chart) {v : Fin D.dim → ℂ} {κ : ℝ} (hκ : 1 ≤ κ)
    (le : c.spectralNorm v ≤ (κ - 1) / (κ + 1)) :
    v ∈ c.target ∧ D.HodgeNormsComparable κ D.base (c.point v) := by
  have hv := c.mem_target_iff.2 (le.trans_lt (by bound))
  rwa [and_iff_right hv, c.hodgeNormsComparable_base_iff (c.point_mem hv) hκ, c.coord_point hv]
theorem Chart.hodgeNormsComparable_point_of_mem_segment (c : D.Chart) {x z v} {κ : ℝ}
    (hy : D.HodgeNormsComparable κ D.base y) (hx : D.HodgeNormsComparable κ D.base x)
    (between : z ∈ segment ℝ (c.coord y) (c.coord x)) (near : c.spectralNorm (v - z) ≤ (2 * κ)⁻¹) :
    v ∈ c.target ∧ D.HodgeNormsComparable (4 * κ) D.base (c.point v) := by
  have one_le := hy.one_le
  have hz : c.spectralNorm z ≤ (κ - 1) / (κ + 1) :=
    (c.spectralNorm.convexOn.le_on_segment trivial trivial between).trans <| max_le
      ((c.hodgeNormsComparable_base_iff hy.mem_right one_le).1 hy)
      ((c.hodgeNormsComparable_base_iff hx.mem_right one_le).1 hx)
  have inside := calc c.spectralNorm v
    _ ≤ c.spectralNorm z + c.spectralNorm (v - z) := le_map_add_map_sub ..
    _ ≤ (κ - 1) / κ + (2 * κ)⁻¹ := by grw [hz, near, ← le_add_of_nonneg_right zero_le_one]
    _ = (4 * κ - 1 - 1) / (4 * κ - 1 + 1) := by field
  exact (c.hodgeNormsComparable_point (by linarith) inside).imp_right (·.mono (by simp))
section Small
variable (size : D.toLieLattice.SizeIn σ s) (base : ‖D.base‖ ≤ σ s)
include size base
theorem hodgeNormsComparable_base (hy : y ∈ D.domain) :
    D.HodgeNormsComparable (σ (s + 14) * (1 + ‖y‖)) D.base y :=
  (hodgeNormsComparable_mul_one_add_norm size base_mem_domain hy).mono (by gcongr; (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity))
theorem HodgeNormsComparable.one_add_norm_le {κ : ℝ} (near : D.HodgeNormsComparable κ D.base y) :
    1 + ‖y‖ ≤ σ (s + 14) * κ :=
  have one_le := near.one_le
  calc 1 + ‖y‖ ≤ (1 + σ (s + 9) * (1 + ‖D.base‖)) * κ := by
        linarith [near.norm_right_le_mul_one_add_norm_left size]
    _ ≤ σ (s + 14) * κ := by
        gcongr
        (focus (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity)
theorem kernelMetric_mul_le (hy : y ∈ D.domain) :
    D.kernelMetric y * (1 + ‖y‖) ≤ σ (s + 20) := by
  set p := (D.kernelMetric y : ℝ)
  have pos : 0 < p := kernelMetric_pos hy
  calc p * (1 + ‖y‖) ≤ p * (σ (s + 14) * (4 / p)) := by
        grw [(hodgeNormsComparable_div_kernelMetric hy).one_add_norm_le size base]
    _ = 4 * σ (s + 14) := by field
    _ ≤ σ (s + 20) := by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))
theorem one_le_mul_kernelMetric (hy : y ∈ D.domain) :
    1 ≤ σ (s + 20) * (1 + ‖y‖) ^ n * D.kernelMetric y := by
  have rank_le := size.rank_le
  calc 1 ≤ (σ (s + 14) : ℝ) ^ n * (1 + ‖y‖) ^ n * D.kernelMetric y := by
        simpa only [mul_pow] using
          (hodgeNormsComparable_base size base hy).one_le_pow_mul_kernelMetric
    _ ≤ σ (s + 20) * (1 + ‖y‖) ^ n * D.kernelMetric y := by
        gcongr
        (focus (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact Nat.cast_nonneg _))
end Small
theorem exists_sizeIn_and_norm_base_le (D : HermitianDatum n) :
    ∃ σ s, D.toLieLattice.SizeIn σ s ∧ ‖D.base‖ ≤ σ s :=
  let σ := GrowthScale.slowest
  have ⟨s, size, base⟩ := ((D.eventually_sizeLE σ).and (σ.eventually_le ‖D.base‖)).exists
  ⟨σ, s, size.sizeIn, base⟩
theorem exists_kernelMetric_mul_le (D : HermitianDatum n) :
    ∃ b, ∀ y ∈ D.domain, D.kernelMetric y * (1 + ‖y‖) ≤ b :=
  have ⟨_, _, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  ⟨_, fun _ => kernelMetric_mul_le size base⟩
theorem exists_one_le_mul_kernelMetric (D : HermitianDatum n) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.domain, 1 ≤ C * (1 + ‖y‖) ^ n * D.kernelMetric y :=
  have ⟨σ, _, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  ⟨_, σ.cast_pos _, fun _ => one_le_mul_kernelMetric size base⟩
theorem Chart.exists_norm_fderiv_le (c : D.Chart) {f : (Fin n → ℝ) → ℂ} {k : ℕ}
    (hf : f ∈ D.growthLE k) : ∃ C : ℝ, ∀ r, ∀ y ∈ D.domainNormLE r, ∀ x ∈ D.domainNormLE r,
      ∀ z ∈ segment ℝ (c.coord y) (c.coord x), ‖fderiv ℂ (f ∘ c.point) z‖ ≤
        C * (1 + r) ^ (k + 1) := by
  obtain ⟨A, hA, growth⟩ := exists_nonneg_norm_le_of_mem_growthLE hf
  obtain ⟨σ, s, size, base⟩ := D.exists_sizeIn_and_norm_base_le
  let N := c.spectralNorm
  obtain ⟨M, hM, basis⟩ : ∃ M > 0, ∀ v, c.spectralNorm v ≤ M * ‖v‖ :=
    N.bound_of_continuous_normedSpace N.convexOn.locallyLipschitz.continuous
  refine ⟨2 * M * A * (σ (s + 14) * 4) ^ k * σ (s + 14) ^ (k + 1), fun r y hy x hx z between => ?_⟩
  let κ := σ (s + 14) * (1 + r)
  have ends {x} (hx : x ∈ D.domainNormLE r) : D.HodgeNormsComparable κ D.base x :=
    (hodgeNormsComparable_base size base hx.1).mono (by grw [hx.2])
  have pos := (ends hy).pos
  have near (v) (hv : v ∈ Metric.ball z ((2 * κ)⁻¹ / M)) :
      v ∈ c.target ∧ 1 + ‖c.point v‖ ≤ σ (s + 14) * (4 * κ) :=
    .imp_right (·.one_add_norm_le size base) <|
      c.hodgeNormsComparable_point_of_mem_segment (ends hy) (ends hx) between <| by
        grw [basis, (mem_ball_iff_norm.1 hv).le, mul_div_cancel₀ _ hM.ne']
  calc _ ≤ A * (σ (s + 14) * (4 * κ)) ^ k / ((2 * κ)⁻¹ / M) :=
        SeveralVariables.norm_fderiv_le_of_forall_mem_ball_norm_le (by positivity)
          ((c.isHolomorphic_iff.1 hf.1).differentiableOn.mono fun v hv => (near v hv).1)
          fun v hv => (growth _ (c.point_mem (near v hv).1)).trans (by grw [(near v hv).2])
    _ = _ := by
        simp only [κ, mul_pow, pow_succ]
        field
theorem IsRealAut.inv_automorphyFactor_mem_growthLE (hg : D.IsRealAut g) :
    (fun y => (D.automorphyFactor (g.map ofReal) y)⁻¹) ∈ D.growthLE 0 := by
  refine mem_growthLE_of_eqOn
    (hg.comp_mem_growthLE (automorphyFactor_mem_growthLE (g⁻¹.map ofReal))) fun y hy => ?_
  have cocycle : D.automorphyFactor (g⁻¹.map ofReal) (g *ᵥ y) *
      D.automorphyFactor (g.map ofReal) y = 1 := by
    simp [← hg.automorphyFactor_mul hy, hg.inv_mul_cancel, automorphyFactor_one hy]
  exact eq_inv_of_mul_eq_one_left cocycle
end HermitianDatum
end

-- Lib.Hermitian.BoundedDomain.ChartAction
section
open Matrix Set Complex
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {g g' : Matrix (Fin n) (Fin n) ℝ} {y : Fin n → ℝ}
  {z : Fin D.dim → ℂ}
variable (D) in
structure HasDenseOrbits {W : Type} [Monoid W] (π : W →* Matrix (Fin n) (Fin n) ℝ) : Prop where
  isRealAut (w) : D.IsRealAut (π w)
  dense : ∀ {x}, x ∈ D.domain → D.domain ⊆ closure (range (π · *ᵥ x))
namespace Chart
variable (c : D.Chart)
@[simp] theorem coord_base : c.coord D.base = 0 :=
  c.injective <| by
    rw [c.basis_mulVec_harishChandraCoord base_mem_domain, harishChandraCoord_self, mulVec_zero]
@[simp] theorem point_zero : c.point 0 = D.base := by
  rw [← c.coord_base, c.point_coord base_mem_domain]
theorem target_mem_nhds : c.target ∈ nhds 0 :=
  c.isOpen_target.mem_nhds (by simpa using c.coord_mem base_mem_domain)
protected noncomputable def act (g : Matrix (Fin n) (Fin n) ℝ) (z : Fin D.dim → ℂ) :
    Fin D.dim → ℂ :=
  c.coord (g *ᵥ c.point z)
theorem act_mem (hg : D.IsRealAut g) : MapsTo (c.act g) c.target c.target :=
  fun _ hz ↦ c.coord_mem (hg.mapsTo (c.point_mem hz))
theorem point_act (hg : D.IsRealAut g) (hz : z ∈ c.target) : c.point (c.act g z) = g *ᵥ c.point z :=
  c.point_coord (hg.mapsTo (c.point_mem hz))
protected theorem act_mul (hg' : D.IsRealAut g') (hz : z ∈ c.target) :
    c.act (g * g') z = c.act g (c.act g' z) := by
  rw [Chart.act, ← mulVec_mulVec, ← c.point_act hg' hz, ← Chart.act]
protected theorem act_one (hz : z ∈ c.target) : c.act 1 z = z := by
  rw [Chart.act, one_mulVec, c.coord_point hz]
theorem analyticOnNhd_act (hg : D.IsRealAut g) : AnalyticOnNhd ℂ (c.act g) c.target :=
  c.isHolomorphic_coord.analyticOnNhd_comp (c.isHolomorphicMap_point.mulVec hg.toIsMorphism)
theorem tendsto_act (hg : D.IsRealAut g) (hz : z ∈ c.target) :
    Filter.Tendsto c.act.uncurry (nhds (g, z)) (nhds (c.act g z)) :=
  have point := (c.isHolomorphicMap_point.analyticOnNhd z hz).continuousAt
  have moved : ContinuousAt (fun p : Matrix _ _ ℝ × _ ↦ p.1 *ᵥ c.point p.2) (g, z) := by fun_prop
  (c.analyticOnNhd_coord _ (hg.mapsTo (c.point_mem hz))).continuousAt.tendsto.comp moved
theorem eventually_norm_automorphyFactor_le : ∀ᶠ z in nhds 0, ∀ {g}, D.IsRealAut g →
    c.act g 0 = z → ‖D.automorphyFactor (g.map ofReal) D.base‖ ≤ 2 := by
  have kernel : ContinuousAt (fun z => (D.kernelMetric (c.point z) : ℝ)) 0 :=
    (continuousOn_kernelMetric.comp c.isHolomorphicMap_point.continuousOn
      fun _ => c.point_mem).continuousAt c.target_mem_nhds
  filter_upwards [kernel.eventually_const_le (u := 2⁻¹) (by norm_num [kernelMetric_base])]
    with _ large g hg rfl
  have inverse : D.kernelMetric (g *ᵥ D.base) * ‖D.automorphyFactor (g.map ofReal) D.base‖ = 1 := by
    simpa [kernelMetric_base] using hg.kernelMetric_mul_norm_automorphyFactor base_mem_domain
  rw [c.point_act hg (mem_of_mem_nhds c.target_mem_nhds), point_zero] at large
  exact (eq_inv_of_mul_eq_one_right inverse).trans_le (inv_le_of_inv_le₀ two_pos large)
theorem eventually_norm_act_sub_lt {r} (pos : 0 < r) :
    ∀ᶠ x in nhds 0, ∀ {g}, D.IsRealAut g → ‖c.act g x - c.act g 0‖ < r := by
  obtain ⟨M, le⟩ := c.isBounded_target.exists_norm_le
  exact (SeveralVariables.eventually_norm_sub_lt _ c.target_mem_nhds M pos).mono fun x close g hg ↦
    close _ (c.analyticOnNhd_act hg).differentiableOn fun z hz ↦ le _ (c.act_mem hg hz)
variable {W} [Monoid W] {π : W →* Matrix (Fin n) (Fin n) ℝ} (dense : D.HasDenseOrbits π)
include dense
theorem target_subset_closure (hz : z ∈ c.target) :
    c.target ⊆ closure (range fun w ↦ c.act (π w) z) := fun x hx ↦ by
  simpa [c.coord_point hx, ← range_comp] using! mem_closure_image
    (c.analyticOnNhd_coord _ (c.point_mem hx)).continuousAt
    (dense.dense (c.point_mem hz) (c.point_mem hx))
theorem eq_of_eventually_orbit {F} [TopologicalSpace F] [T2Space F] {f g : _ → F}
    (hz : z ∈ c.target) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (eq : ∀ᶠ x in nhds z, ∀ w, c.act (π w) 0 = x → f x = g x) : f z = g z :=
  tendsto_nhds_unique_of_frequently_eq hf hg <| (mem_closure_iff_frequently.1 <|
    c.target_subset_closure dense (mem_of_mem_nhds c.target_mem_nhds) hz).mp <|
      eq.mono fun _ eq ⟨w, hw⟩ ↦ eq w hw
end Chart
end HermitianDatum
end
