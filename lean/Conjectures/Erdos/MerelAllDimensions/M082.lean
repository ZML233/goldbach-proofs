import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M080

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.LinearAlgebra.Small.RationalMatrix
section
open Matrix
variable {σ : GrowthScale} {s : ℕ}
section
namespace Matrix
end Matrix
open Matrix
variable {ι κ : Type} {g g' : ℕ}
abbrev Matrix.RatSizeLE (α : Matrix ι κ ℚ) (g : ℕ) : Prop := ∀ i j, α i j ∈ Size.smallPolyRoots g ∅
theorem Matrix.RatSizeLE.mono {α : Matrix ι κ ℚ} (hα : α.RatSizeLE g) (le : g ≤ g') : α.RatSizeLE g' :=
  fun i j => Size.smallPolyRoots_mono le subset_rfl (hα i j)
theorem Matrix.RatSizeLE.den_dvd [Fintype ι] [Fintype κ] {α : Matrix ι κ ℚ} (hα : α.RatSizeLE g) :
    α.den ∣ (2 ^ g).factorial :=
  den_dvd_iff.2 fun i j ↦
    Nat.dvd_factorial (α i j).den_pos (Size.den_le_of_mem_smallPolyRoots (hα i j))
theorem Matrix.RatSizeLE.abs_le {α : Matrix ι κ ℚ} (hα : α.RatSizeLE (σ s)) (hσ : σ.Absorbs id) (i : ι)
    (j : κ) : |(α i j : ℝ)| ≤ σ (s + 3) :=
  (Size.norm_le_of_mem_smallPolyRoots (Size.algebraMap_mem_smallPolyRoots (R := ℝ) (hα i j))).trans
    (by (focus (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega); positivity))
theorem Matrix.RatSizeLE.exists_common_denominator_le [Fintype ι] [Fintype κ] (hσ : σ.Absorbs id)
    {α : Matrix ι κ ℚ} (hα : α.RatSizeLE (σ s)) :
    ∃ (d : ℕ) (A : Matrix ι κ ℤ), 0 < d ∧ d ≤ σ (s + 5) ∧ A.map (↑) = (d : ℚ) • α ∧
      ∀ i j, (A i j).natAbs ≤ σ (s + 5) := by
  obtain ⟨A, A_eq⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hα.den_dvd
  refine ⟨(2 ^ σ s).factorial, A, Nat.factorial_pos _, by (focus (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))), A_eq, fun i j ↦ ?_⟩
  have entry : (A i j : ℝ) = (2 ^ σ s).factorial * α i j := mod_cast congrFun₂ A_eq i j
  rw [Int.natAbs_le_iff_abs_cast_le, entry]
  (focus have := (hα.abs_le hσ i j); open Size in ((try unfold smallPolysOver at *); simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
theorem Submodule.spanSizeLE_span_of_mem_smallPolyRoots [Fintype ι] {S : Set (ι → ℚ)}
    (hσ : σ.Absorbs id) (small : ∀ x ∈ S, ∀ i, x i ∈ Size.smallPolyRoots (σ s) ∅) :
    (Submodule.span ℚ S).SpanSizeLE (σ (s + 5)) := by
  refine Submodule.spanSizeLE_span_of_nsmul fun x hx ↦ ?_
  have row_small : (replicateRow Unit x).RatSizeLE (σ s) := fun _ ↦ small x hx
  obtain ⟨d, A, pos, -, A_eq, A_le⟩ := row_small.exists_common_denominator_le hσ
  exact ⟨d, pos, A (), funext fun i ↦ by simpa using congrFun₂ A_eq () i, A_le ()⟩
theorem Matrix.spanSizeLE_range [Fintype ι] [Fintype κ] {α : Matrix ι κ ℚ} (hσ : σ.Absorbs id)
    (hα : α.RatSizeLE (σ s)) : α.mulVecLin.range.SpanSizeLE (σ (s + 10)) := by
  rw [range_mulVecLin]
  exact (Submodule.spanSizeLE_span_of_mem_smallPolyRoots hσ
    (Set.forall_mem_range.2 fun j i ↦ hα i j)).mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
variable [Fintype ι] [DecidableEq ι]
omit [Fintype ι] in
theorem Matrix.ratSizeLE_one : (1 : Matrix ι ι ℚ).RatSizeLE (σ s) := by
  simp [RatSizeLE, Matrix.one_apply, ite_mem, Size.one_mem_smallPolyRoots,
    Size.zero_mem_smallPolyRoots]
theorem Matrix.RatSizeLE.inv {α : Matrix ι ι ℚ} (hα : α.RatSizeLE (σ s))
    (card : Fintype.card ι ^ 2 ≤ σ.dim s) : α⁻¹.RatSizeLE (σ (s + 40)) :=
  fun i j => Size.mem_smallPolyRoots_of_le (Size.inv_apply_mem_smallPolyRoots card hα i j)
    (by omega)
end
theorem Submodule.SpanSizeLE.comap_of_ratSizeLE {ι κ : Type} [Fintype ι] [Fintype κ]
    {U : Submodule ℚ (κ → ℚ)} {A : Matrix κ ι ℚ} (hU : U.SpanSizeLE (σ s))
    (hσ : σ.Absorbs id) (hA : A.RatSizeLE (σ s)) (card : Fintype.card ι ≤ σ s)
    (card' : Fintype.card κ ≤ σ s) : (U.comap A.mulVecLin).SpanSizeLE (σ (s + 13)) := by
  obtain ⟨d, Z, pos, -, Z_eq : Z.map (↑) = (d : ℚ) • A, entry_le⟩ :=
    hA.exists_common_denominator_le hσ
  have integral : (U.comap (Z.map (↑)).mulVecLin).SpanSizeLE (σ (s + 13)) :=
    (hU.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))).comap (by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) entry_le
  simpa [Z_eq, Submodule.comap_smul, pos.ne'] using integral
end

-- Lib.LinearAlgebra.Integral.SymplecticBasis
section
open Module Submodule
namespace Matrix
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {σ : GrowthScale}
    {s : ℕ}
omit [Fintype κ] [DecidableEq κ] in
theorem transpose_fromRows_mul_neg_J_mul {R : Type} [CommRing R] (V U : Matrix ι κ R) :
    (fromRows V U)ᵀ * -J ι R * fromRows V U = ∑ i, ((vecMulVec (V i) (U i) - vecMulVec (U i) (V i))) := by
  ext a b
  simp [J, Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, Matrix.one_apply, neg_add_eq_sub]
section Planes
omit [DecidableEq κ]
variable {K : Type} [Field K]
theorem rank_sub_add_two_le [CharZero K] {ψ : Matrix κ κ K} (skew : ψᵀ = -ψ) {x y : κ → K}
    (one : x ᵥ* ψ ⬝ᵥ y = 1) :
    (ψ - ((vecMulVec (x ᵥ* ψ) (y ᵥ* ψ) - vecMulVec (y ᵥ* ψ) (x ᵥ* ψ)))).rank + 2 ≤ ψ.rank := by
  have swap (z w) : z ᵥ* ψ ⬝ᵥ w = -(w ᵥ* ψ ⬝ᵥ z) := by
    rw [← mulVec_transpose, skew, neg_mulVec, neg_dotProduct, dotProduct_comm, dotProduct_mulVec]
  have alt (z) : z ᵥ* ψ ⬝ᵥ z = 0 := CharZero.eq_neg_self_iff.1 (swap z z)
  let R := ψᵀ.mulVecLin.range
  have row (z) : z ᵥ* ψ ∈ R := ⟨z, mulVec_transpose ..⟩
  let zero (z : κ → K) := ((dotProductBilin K K).flip z).ker
  have le : (ψ - ((vecMulVec (x ᵥ* ψ) (y ᵥ* ψ) - vecMulVec (y ᵥ* ψ) (x ᵥ* ψ))))ᵀ.mulVecLin.range ≤ R ⊓ zero y ⊓ zero x := by
    rintro _ ⟨w, rfl⟩
    simpa [zero, vecMulVec_mulVec, alt, one, swap y x, swap w] using
      sub_mem (row w) (sub_mem (R.smul_mem _ (row y)) (R.smul_mem _ (row x)))
  have first : R ⊓ zero y < R := inf_lt_left.2 fun le ↦ by simpa [zero, one] using le (row x)
  have second : R ⊓ zero y ⊓ zero x < R ⊓ zero y :=
    inf_lt_left.2 fun le ↦ by simpa [zero, swap y x, one] using le ⟨row y, alt y⟩
  rw [← rank_transpose, ← ψ.rank_transpose]
  exact (finrank_lt_finrank_of_lt first).trans_le' (finrank_lt_finrank_of_lt (le.trans_lt second))
theorem exists_eq_sum_wedge_of_split {R : Type} [CommRing R] (c : R →+* K)
    {T : ℕ → Set (κ → R)} (mono : Monotone T) (zero : 0 ∈ T 0)
    {ψ : Matrix κ κ R} (skew : ψᵀ = -ψ) {k g : ℕ} (rows : ∀ a, ψ a ∈ T k)
    (rank_le : (ψ.map c).rank ≤ 2 * g + 1)
    (split : ∀ j, ∀ φ ≠ 0, φᵀ = -φ → (∀ a, φ a ∈ T j) →
      ∃ p ∈ T (j + 1), ∃ q ∈ T (j + 1),
        (∀ a, (φ - ((vecMulVec p q - vecMulVec q p))) a ∈ T (j + 1)) ∧
        ((φ - ((vecMulVec p q - vecMulVec q p))).map c).rank + 2 ≤ (φ.map c).rank) :
    ∃ V U : Fin g → κ → R, ψ = ∑ i, ((vecMulVec (V i) (U i) - vecMulVec (U i) (V i))) ∧ ∀ i, V i ∈ T (k + g) ∧ U i ∈ T (k + g) := by
  induction g using Nat.strong_induction_on generalizing ψ k with | ind g ih
  obtain rfl | ne := eq_or_ne ψ 0
  · exact ⟨0, 0, by simp [mono (Nat.zero_le _) zero]⟩
  obtain ⟨p, hp, q, hq, rest, lower⟩ := split k ψ ne skew rows
  have skew' : (ψ - ((vecMulVec p q - vecMulVec q p)))ᵀ = -(ψ - ((vecMulVec p q - vecMulVec q p))) := by
    simp [skew]
    abel
  obtain ⟨g, rfl⟩ : ∃ g', g = 1 + g' := ⟨g - 1, by omega⟩
  obtain ⟨V, U, sum_eq, mem⟩ := ih g (by omega) skew' rest (by omega)
  rw [← add_assoc, add_comm 1]
  exact ⟨vecCons p V, vecCons q U, by simp [Fin.sum_univ_succ, ← sum_eq, -Finset.sum_sub_distrib],
    Fin.cases ⟨mono le_self_add hp, mono le_self_add hq⟩ mem⟩
end Planes
theorem exists_eq_transpose_mul_neg_J_mul {ψ : Matrix κ κ ℤ} (skew : ψᵀ = -ψ)
    (rank_le : (ψ.map ((↑) : ℤ → ℝ)).rank ≤ 2 * Fintype.card ι + 1) :
    ∃ Q : Matrix (ι ⊕ ι) κ ℤ, ψ = Qᵀ * -J ι ℤ * Q := by
  let c := Int.castRingHom ℝ
  have split (φ : Matrix κ κ ℤ) (ne : φ ≠ 0) (skew : φᵀ = -φ) :
      ∃ p q, ((φ - ((vecMulVec p q - vecMulVec q p))).map c).rank + 2 ≤ (φ.map c).rank := by
    obtain ⟨a, row_ne⟩ := Function.ne_iff.1 ne
    obtain ⟨d, d_ne, p, y, eq : φ a = d • p, one : p ⬝ᵥ y = 1⟩ :=
      Int.exists_eq_smul_dotProduct_eq_one row_ne
    let x : κ → ℝ := Pi.single a (d : ℝ)⁻¹
    let Φ := φ.map c
    have quotient : x ᵥ* Φ = (↑) ∘ p := funext (by simp [x, Φ, eq, d_ne])
    have rest : (φ - ((vecMulVec p (y ᵥ* φ) - vecMulVec (y ᵥ* φ) p))).map c = Φ - ((vecMulVec (x ᵥ* Φ) (((↑) ∘ y) ᵥ* Φ) - vecMulVec (((↑) ∘ y) ᵥ* Φ) (x ᵥ* Φ))) := by
      ext
      simp [quotient, Φ, vecMulVec_apply, vecMul, dotProduct]
    refine ⟨p, y ᵥ* φ, rest ▸ rank_sub_add_two_le ?_ ?_⟩
    · rw [← transpose_map, skew, Matrix.map_neg _ c.map_neg]
    · simpa [quotient, dotProduct] using congr(($one : ℝ))
  obtain ⟨V, U, rfl, -⟩ := exists_eq_sum_wedge_of_split c (T := ⊤) (k := 0) monotone_const
    trivial skew (by simp) rank_le (by simpa using split)
  let e := Fintype.equivFin ι
  exact ⟨fromRows (V ∘ e) (U ∘ e),
    (e.sum_comp _).symm.trans (transpose_fromRows_mul_neg_J_mul ..).symm⟩
theorem exists_symplectic_basis (hσ : σ.Absorbs id) {ψ : Matrix κ κ ℚ} (card : Fintype.card κ ≤ σ s)
    (skew : ψᵀ = -ψ) (small : ψ.RatSizeLE (σ s)) : ∃ g ≤ σ s, 2 * g ≤ ψ.rank ∧
      ∃ Q : Matrix (Fin g ⊕ Fin g) κ ℚ, ψ = Qᵀ * -J (Fin g) ℚ * Q ∧ Q.RatSizeLE (σ (s + 250)) := by
  let g := ψ.rank / 2
  have g_le : g ≤ σ s := by grind [rank_le_card_width ψ]
  obtain ⟨ρ, start, stop⟩ :
      ∃ ρ : GrowthScale, (∀ k, σ s ≤ ρ k) ∧ ∀ k ≤ 60 * g, ρ k ≤ σ (s + 250) :=
    GrowthScale.exists_growthScale_le_size (by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega)))
  let T (k) := {p : κ → ℚ | ∀ b, p b ∈ Size.smallPolyRoots (ρ (60 * k)) ∅}
  have mono : Monotone T := fun _ _ le _ hp b ↦ Size.mem_smallPolyRoots_of_le (hp b) (by omega)
  obtain ⟨V, U, sum_eq, mem⟩ : ∃ V U : Fin g → κ → ℚ,
      ψ = ∑ i, ((vecMulVec (V i) (U i) - vecMulVec (U i) (V i))) ∧ ∀ i, V i ∈ T (0 + g) ∧ U i ∈ T (0 + g) := by
    refine exists_eq_sum_wedge_of_split (.id ℚ) mono (fun _ ↦ Size.zero_mem_smallPolyRoots) skew
      (small.mono (start _)) (by simp; omega) fun k φ ne skew rows ↦ ?_
    obtain ⟨a, c, entry_ne⟩ : ∃ a c, φ a c ≠ 0 := by simpa [← ext_iff] using ne
    let p (b) := (φ a c)⁻¹ * φ a b
    have lower : (φ - ((vecMulVec p (φ c) - vecMulVec (φ c) p))).rank + 2 ≤ φ.rank := by
      simpa only [single_vecMul, one_smul] using! rank_sub_add_two_le skew
        (x := Pi.single a (φ a c)⁻¹) (y := Pi.single c 1) (by simp [entry_ne])
    replace rows : φ.RatSizeLE (ρ (60 * k)) := rows
    have p_mem (b) : (φ a c)⁻¹ * φ a b ∈ Size.smallPolyRoots (ρ (60 * k + 30)) ∅ := by
      (focus have := (Size.inv_mem_smallPolyRoots (rows a c)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
    refine ⟨p, fun b ↦ Size.mem_smallPolyRoots_of_le (p_mem b) (by omega), φ c,
      mono k.le_succ (rows c), fun b b' ↦ ?_, lower⟩
    show φ b b' - (p b * φ c b' - φ c b * p b') ∈ Size.smallPolyRoots (ρ (60 * k + 60)) ∅
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply sub_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply sub_mem_smallPolyRoots); (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mul_mem_smallPolyRoots); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  exact ⟨g, g_le, by omega, fromRows V U, sum_eq.trans (transpose_fromRows_mul_neg_J_mul ..).symm,
    .mono (Sum.forall.2 (forall_and.1 mem)) (stop _ (by omega))⟩
end Matrix
end

-- Lib.Lie.Nilpotent.Neutral
section
open Matrix Module Polynomial
namespace LieLattice
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
structure IsNeutral (e h : Fin n → K) : Prop where
  exists_ad_mulVec_eq : ∃ a, ⁅e, a⁆ = h
  ad_h_e : ⁅h, e⁆ = (2 : K) • e
variable {L} {e h a v : Fin n → K} {k : ℤ}
theorem IsNeutral.mem_degreePart_two (N : L.IsNeutral e h) : e ∈ L.degreePart h 2 :=
  mem_degreePart.2 (mod_cast N.ad_h_e)
theorem killing_eq_zero_of_isNilpotent (nilpotent : IsNilpotent (L.ad K e))
    (commute : ⁅a, e⁆ = 0) : a ⬝ᵥ L.killing K *ᵥ e = 0 := by
  rw [dotProduct_killing_mulVec_eq_trace]
  exact (isNilpotent_trace_of_isNilpotent
    ((commute_ad_of_lie_eq_zero commute).isNilpotent_mul_left nilpotent)).eq_zero
variable [CharZero K]
theorem exists_lie_eq_of_killing_eq_zero (hL : L.IsKilling)
    (perp : ∀ a, ⁅e, a⁆ = 0 → a ⬝ᵥ L.killing K *ᵥ v = 0) : ∃ w, ⁅e, w⁆ = v := by
  have nondegenerate := hL.isUnit_killing K
  refine (killingPerp_killingPerp nondegenerate (L.ad K e).mulVecLin.range).le
    (mem_killingPerp.2 fun a ha ↦ perp a ?_)
  rw [mem_perp_range, transpose_ad_mul_killing, neg_mulVec, neg_eq_zero, ← mulVec_mulVec] at ha
  exact mulVec_injective_of_isUnit nondegenerate (by simpa using ha)
theorem isNilpotent_ad_of_mem_bracket {U V : Submodule K (Fin n → K)} {x} (mem : x ∈ ⁅U, V⁆)
    (central : x ∈ U.centralizer) : IsNilpotent (L.ad K x) := by
  refine isNilpotent_of_trace_mul_eq_zero fun g hg ↦
    trace_ad_mul_eq_zero_of_commute mem fun a ha ↦ ?_
  have commute : Commute (L.ad K a) (L.ad K x) := (commute_ad_of_lie_eq_zero (central a ha)).symm
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute hg commute
theorem isNilpotent_ad_of_lie_eq_smul {c : K} (ne : c ≠ 0) (eigen : ⁅h, e⁆ = c • e) :
    IsNilpotent (L.ad K e) := by
  have mem : ⁅h, e⁆ ∈ ⁅K ∙ e, (⊤ : Submodule K _)⁆ := Submodule.lie_mem_comm.1
    (Submodule.lie_mem_lie (Submodule.mem_span_singleton_self e) trivial)
  rw [eigen, Submodule.smul_mem_iff _ ne] at mem
  exact isNilpotent_ad_of_mem_bracket mem
    (Submodule.mem_centralizer_span_singleton_iff.2 (lie_self e))
theorem isNilpotent_ad_smul (lie_eq : ⁅h, e⁆ = e) (a : K) : IsNilpotent (L.ad K (a • e)) :=
  isNilpotent_ad_of_lie_eq_smul (h := h) one_ne_zero (by simp [lie_eq])
namespace IsNeutral
variable (N : L.IsNeutral e h)
include N
theorem ad_pow_eq_zero : L.ad K e ^ n = 0 :=
  pow_eq_zero_of_isNilpotent_of_card_le (isNilpotent_ad_of_lie_eq_smul two_ne_zero N.ad_h_e)
    (by simp)
theorem mem_degrees_Icc {m : ℕ} (kills : L.ad K e ^ m *ᵥ v = 0) :
    v ∈ L.degrees h (.Icc (1 - m) n) := by
  obtain ⟨a, ha⟩ := N.exists_ad_mulVec_eq
  let ad (x) := (L.ad K x).toLin'
  have lie_e_a : ⁅ad e, ad a⁆ = ad h := LinearMap.ext (by simp [ad, ← ha, Ring.lie_def])
  have lie_h_e : ⁅ad h, ad e⁆ = (2 : K) • ad e :=
    LinearMap.ext (by simp [ad, Ring.lie_def, leibniz_lie h, N.ad_h_e])
  have nilpotent : ad e ^ (n + 1) = 0 := by simp [ad, ← toLin'_pow, pow_succ, N.ad_pow_eq_zero]
  exact End.mem_iSup_eigenspace_of_pow_apply_eq_zero lie_e_a lie_h_e nilpotent
    (by simpa [ad, ← toLin'_pow])
theorem isBoundedGrading : L.IsBoundedGrading n h :=
  Submodule.eq_top_iff'.2 fun v ↦ by
    simpa using N.mem_degrees_Icc (m := n + 1) (v := v) (by simp [pow_succ, N.ad_pow_eq_zero])
theorem eq_zero_of_neg (kills : ⁅e, v⁆ = 0) (mem : v ∈ L.degreePart h k) (neg : k < 0) :
    v = 0 :=
  eq_zero_of_mem_degrees mem (N.mem_degrees_Icc (m := 1) (by simpa))
theorem exists_lie_eq_of_mem_degreeGE (grading : L.IsBoundedGrading 2 h)
    (hv : v ∈ L.degreeGE h 1) : ∃ u ∈ L.degreeGE h (-1), ⁅e, u⁆ = v := by
  obtain ⟨a, ha⟩ := N.exists_ad_mulVec_eq
  obtain ⟨w, hw, rfl : ⁅h, w⁆ = v⟩ := degrees_le_map_ad (S := .Ici 1) (by simp) hv
  have commute : ⁅e, w⁆ = 0 := grading.lie_eq_zero N.mem_degreePart_two hw
  exact ⟨⁅a, w⁆, lie_mem_degrees (grading.ge trivial) hw,
    by rw [leibniz_lie, ha, commute, lie_zero, add_zero]⟩
end IsNeutral
end LieLattice
end

-- Lib.Lie.Subalgebra.Semisimple
section
open Matrix Submodule
section
namespace LieLattice
end LieLattice
open LieLattice
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
structure LieLattice.IsSemisimpleSubalgebra (𝔩 : Submodule K (Fin n → K)) : Prop where
  perfect : ⁅𝔩, 𝔩⁆ = 𝔩
  nondegenerate : (L.killing K).NondegenerateOn 𝔩
variable {L} {𝔥 𝔩 V : Submodule K (Fin n → K)}
theorem LieLattice.IsSemisimpleSubalgebra.ad_mem (h𝔩 : L.IsSemisimpleSubalgebra 𝔩) : 𝔩.IsSubalgebra :=
  lie_le_iff.1 h𝔩.perfect.le
theorem LieLattice.IsSemisimpleSubalgebra.le_lie (h𝔩 : L.IsSemisimpleSubalgebra 𝔩) (le : 𝔩 ≤ 𝔥) : 𝔩 ≤ ⁅𝔥, 𝔥⁆ :=
  h𝔩.perfect.ge.trans (lie_mono le le)
open LieAlgebra LieModule in
theorem LieLattice.eq_bot_of_le_killingPerp [CharZero K] (perfect : ⁅V, V⁆ = V)
    (isotropic : V ≤ L.killingPerp V) : V = ⊥ := by
  let 𝔳 := IsSubalgebra.toLieSubalgebra (lie_le_iff.1 perfect.le)
  let 𝔡 := derivedSeries K 𝔳 1
  have image : ⁅V, V⁆ ≤ 𝔡.toSubmodule.map 𝔳.incl.toLinearMap := lie_le_iff.2 fun a ha b hb ↦
    ⟨_, LieSubmodule.lie_mem_lie (x := ⟨a, ha⟩) (m := ⟨b, hb⟩) trivial trivial, rfl⟩
  have derived : 𝔡 = ⊤ :=
    top_unique fun a _ ↦ V.injective_subtype.mem_set_image.1 (image (perfect.ge a.2))
  have acts : LieModule.IsNilpotent 𝔡 (Fin n → K) :=
    isNilpotent_derivedSeries_of_traceForm_eq_zero <| LinearMap.ext₂ fun a b ↦
      (killingForm_eq a.1 b.1).trans (mem_killingPerp.1 (isotropic b.2) _ a.2)
  have nilpotent : LieRing.IsNilpotent 𝔳 := (LieAlgebra.isNilpotent_iff_forall (R := K)).2 fun a ↦
    𝔳.isNilpotent_ad_of_isNilpotent_ad
      ((isNilpotent_iff_forall' (R := K)).1 acts ⟨a, derived.ge trivial⟩)
  by_contra ne
  have : Nontrivial 𝔳 := nontrivial_iff_ne_bot.2 ne
  exact (derivedSeries_lt_top_of_solvable K 𝔳).ne derived
theorem LieLattice.inf_killingPerp_le_centralizer (hV : V.IsSubalgebra)
    (regular : Disjoint V (L.killingPerp 𝔩))
    (into : V ≤ 𝔩.transporter 𝔥) : V ⊓ L.killingPerp 𝔥 ≤ V.centralizer := fun x ⟨hx, perp⟩ ↦
  mem_centralizer_iff.2 fun a ha ↦
    regular.le_bot ⟨hV a ha x hx, lie_mem_killingPerp (into ha) perp⟩
theorem LieLattice.reductive_of_nondegenerateOn [CharZero K] (h𝔥 : 𝔥.IsSubalgebra)
    (regular : (L.killing K).NondegenerateOn 𝔥) :
    L.IsSemisimpleSubalgebra ⁅𝔥, 𝔥⁆ ∧ 𝔥 ≤ ⁅𝔥, 𝔥⁆ ⊔ 𝔥.centralizer := by
  let D := ⁅𝔥, 𝔥⁆
  have le : D ≤ 𝔥 := lie_le_iff.2 h𝔥
  have central : 𝔥 ⊓ L.killingPerp D ≤ 𝔥.centralizer :=
    inf_killingPerp_le_centralizer h𝔥 regular (le_transporter.2 le_rfl)
  have nondegenerate : (L.killing K).NondegenerateOn D := disjoint_def.2 fun x hx perp ↦
    have commutes : x ∈ 𝔥.centralizer := central ⟨le hx, perp⟩
    regular.le_bot ⟨le hx, mem_killingPerp.2 fun a ha ↦ killing_eq_zero_of_isNilpotent
      (isNilpotent_ad_of_mem_bracket hx commutes) (mem_centralizer_iff.1 commutes a ha)⟩
  have split : 𝔥 ≤ D ⊔ 𝔥.centralizer := by
    grw [← central, inf_comm, ← sup_inf_assoc_of_le _ le, nondegenerate.isCompl.sup_eq_top,
      top_inf_eq]
  have once : 𝔥 ≤ D.transporter ⁅D, D⁆ :=
    split.trans (sup_le (le_transporter.2 le_rfl) (transporter_mono le bot_le))
  have twice : 𝔥 ≤ 𝔥.transporter ⁅D, D⁆ :=
    split.trans (sup_le (le_transporter_comm.1 once) (transporter_mono le_rfl bot_le))
  exact ⟨⟨(lie_mono le le).antisymm (le_transporter.1 twice), nondegenerate⟩, split⟩
theorem Submodule.IsIdeal.isSemisimpleSubalgebra [CharZero K] (ideal : V.IsIdeal 𝔩)
    (centerless : Disjoint V V.centralizer) (regular : Disjoint V (L.killingPerp 𝔩)) :
    L.IsSemisimpleSubalgebra V := by
  have hV := ideal.isSubalgebra
  have central : V ⊓ L.killingPerp V ≤ V.centralizer :=
    inf_killingPerp_le_centralizer hV regular (le_transporter_comm.1 ideal.normalizes)
  have nondegenerate : (L.killing K).NondegenerateOn V :=
    disjoint_iff_inf_le.2 (centerless inf_le_left central)
  have perfect : ⁅V, V⁆ = V := eq_of_le_of_inf_le_of_le_sup (lie_le_iff.2 hV)
    (centerless.le_bot.trans bot_le) (reductive_of_nondegenerateOn hV nondegenerate).2
  exact ⟨perfect, nondegenerate⟩
theorem LieLattice.IsSemisimpleSubalgebra.piBaseChange {F : Type} [Field F] [Algebra F K]
    {W : Submodule F (Fin n → F)} (hW : L.IsSemisimpleSubalgebra W) :
    L.IsSemisimpleSubalgebra (W.piBaseChange K) where
  perfect := by rw [bracket_piBaseChange, hW.perfect]
  nondegenerate := nondegenerateOn_piBaseChange hW.nondegenerate K
namespace LieLattice.IsSemisimpleSubalgebra
variable (h𝔩 : L.IsSemisimpleSubalgebra 𝔩)
include h𝔩
theorem centralizer_le_killingPerp : 𝔩.centralizer ≤ L.killingPerp 𝔩 := fun _ central ↦
  mem_killingPerp.2 fun _ hx ↦ (dotProduct_killing_mulVec_eq_trace ..).trans <|
    trace_ad_mul_eq_zero_of_commute (h𝔩.perfect.ge hx) fun a ha ↦
      commute_ad_of_lie_eq_zero (mem_centralizer_iff.1 central a ha)
theorem disjoint_centralizer : Disjoint 𝔩 𝔩.centralizer :=
  h𝔩.nondegenerate.mono_right h𝔩.centralizer_le_killingPerp
variable [CharZero K]
theorem eq_bot_of_le_centralizer (hV : V.IsIdeal 𝔩) (abelian : V ≤ V.centralizer) : V = ⊥ := by
  let N := ⁅V, 𝔩⁆
  have N_le : N ≤ V := le_transporter.1 (le_transporter_comm.1 hV.normalizes)
  have ideal : N.IsIdeal 𝔩 :=
    ⟨N_le.trans hV.le, fun b hb ↦ mem_transporter.2 fun y hy ↦ lie_mem_lie (N_le hy) hb⟩
  have nil : L.IsNilSubalgebra N :=
    { isSubalgebra := ideal.isSubalgebra
      isNilpotent x hx := isNilpotent_ad_of_mem_bracket hx (abelian (N_le hx)) }
  have zero : N ≤ ⊥ := h𝔩.nondegenerate ideal.le
    (nil.le_killingPerp_normalizer.trans (killingPerp_antitone ideal.normalizes))
  exact bot_unique (h𝔩.disjoint_centralizer hV.le (le_transporter.2 zero))
theorem of_isIdeal (hV : V.IsIdeal 𝔩) : L.IsSemisimpleSubalgebra V := by
  have normal : 𝔩 ≤ V.centralizer.normalizer :=
    hV.normalizes.trans normalizer_le_normalizer_centralizer
  have ideal : (V ⊓ V.centralizer).IsIdeal 𝔩 :=
    ⟨inf_le_left.trans hV.le, le_normalizer_inf hV.normalizes normal⟩
  have centerless : V ⊓ V.centralizer = ⊥ :=
    h𝔩.eq_bot_of_le_centralizer ideal (inf_le_right.trans (centralizer_antitone inf_le_left))
  exact hV.isSemisimpleSubalgebra (disjoint_iff.2 centerless) (h𝔩.nondegenerate.mono_left hV.le)
theorem isKilling : LieAlgebra.IsKilling K h𝔩.ad_mem.toLieSubalgebra := by
  rw [← LieAlgebra.hasTrivialRadical_iff_isKilling,
    LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals]
  intro A abelian
  let V := A.toSubmodule.map 𝔩.subtype
  have ideal : V.IsIdeal 𝔩 := ⟨map_subtype_le .., fun a ha ↦
    Set.forall_mem_image.2 fun x hx ↦ ⟨_, A.lie_mem (x := ⟨a, ha⟩) hx, rfl⟩⟩
  have central : V ≤ V.centralizer := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (have eqStep1 := abelian.trivial ⟨x, hx⟩ ⟨y, hy⟩; congr(($eqStep1).1.1))
  have zero : V = ⊥ := h𝔩.eq_bot_of_le_centralizer ideal central
  exact A.eq_bot_iff.2 fun x hx ↦ Subtype.ext (zero.le ⟨x, hx, rfl⟩)
end LieLattice.IsSemisimpleSubalgebra
variable [CharZero K] (hL : L.IsKilling)
include hL
theorem LieLattice.IsKilling.eq_zero_of_forall_lie_eq_zero {ξ : Fin n → K}
    (central : ∀ ζ : Fin n → K, ⁅ξ, ζ⁆ = 0) : ξ = 0 :=
  hL.ad_injective K <| ext_iff_mulVec.2 (by simpa using central)
theorem LieLattice.IsKilling.isSemisimpleSubalgebra_top :
    L.IsSemisimpleSubalgebra (⊤ : Submodule K (Fin n → K)) :=
  isIdeal_top.isSemisimpleSubalgebra
    (centerless := disjoint_def.2 fun _ _ central ↦
      hL.eq_zero_of_forall_lie_eq_zero (central · trivial))
    (regular := disjoint_def.2 fun a _ perp ↦
      eq_of_forall_killing_eq (hL.isUnit_killing K) fun b ↦ by simp [mem_perp.1 perp b trivial])
end
end

-- Lib.Hermitian.SymmetricSpace.Polydisc
section
open Matrix Submodule
noncomputable section
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {y H : Fin n → ℝ}
theorem lie_lie_self_eq (y v : Fin n → ℝ) :
    ⁅⁅v, y⁆, y⁆ = (2⁻¹ : ℝ) • (L.cartanInvolution y *ᵥ v - v) := by
  rw [cartanInvolution_mulVec_eq, ← lie_skew, ← lie_skew v, lie_neg]
  module
variable (hy : y ∈ L.periodPoints) (hH : H ∈ L.tangent y)
include hy
theorem cartanInvolution_mulVec_lie_self (v) : ⁅L.cartanInvolution y *ᵥ v, y⁆ = -⁅v, y⁆ := by
  simpa [cartanInvolution_mulVec_lie hy, cartanInvolution_mulVec_self, -lie_skew] using
    cartanInvolution_mulVec_of_mem_tangent hy (lie_mem_comm.1 (lie_mem_tangent (x := v)))
include hH
theorem two_mul_sq_le_killing {a} (ha : a ∈ spectrum ℝ (L.ad ℝ H)) :
    2 * a ^ 2 ≤ H ⬝ᵥ L.killing ℝ *ᵥ H := by
  obtain ⟨P, ν, eq⟩ := (isDiagonalizable_ad hy hH).exists_eq_conjDiagonal
  have opposite := neg_mem_spectrum_ad hy hH ha
  rw [eq, spectrum_conjDiagonal] at ha opposite
  obtain ⟨⟨i, rfl⟩, j, neg⟩ := And.intro ha opposite
  rw [killing_self_of_ad_eq eq]
  calc 2 * ν i ^ 2 = ∑ k ∈ {i, j}, ν k ^ 2 := by grind
    _ ≤ ∑ k, ν k ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
variable {e : ℝ → Fin n → ℝ} (he : ∀ s, (L.ad ℝ H).eigenProj s *ᵥ y = e s)
include he
theorem lie_component (s : ℝ) : ⁅H, e s⁆ = s • e s :=
  he s ▸ (isDiagonalizable_ad hy hH).mulVec_eigenProj_mulVec s y
theorem component_neg_lie (s : ℝ) : ⁅e (-s), y⁆ = -⁅e s, y⁆ := by
  rw [← he, ← he, ← cartanInvolution_mulVec_lie_self hy,
    ← (isDiagonalizable_ad hy hH).eigenProj_mulVec_mulVec neg_injective
      fun _ _ ↦ lie_cartanInvolution_mulVec hy hH, cartanInvolution_mulVec_self]
theorem component_mem {V : Submodule ℝ (Fin n → ℝ)} (stable : ∀ v ∈ V, ⁅H, v⁆ ∈ V)
    (mem : ⁅H, y⁆ ∈ V) {s : ℝ} (ne : s ≠ 0) : e s ∈ V := by
  have component : (L.ad ℝ H).eigenProj s *ᵥ ⁅H, y⁆ = s • e s := by
    rw [eigenProj_mulVec_lie (isDiagonalizable_ad hy hH) (a := 0) (by simp), sub_zero, he,
      lie_component hy hH he]
  rw [← V.smul_mem_iff ne, ← component]
  exact applyFun_mulVec_mem_of_invariant stable _ mem
theorem component_lie_component {s t : ℝ} (ne : s + t ≠ 0) : ⁅e s, e t⁆ = 0 := by
  set w := s + t
  let F (r) := ⁅e r, e (w - r)⁆
  have component (r) : F r = (L.ad ℝ H).eigenProj w *ᵥ ⁅e r, y⁆ := by
    rw [eigenProj_mulVec_lie (isDiagonalizable_ad hy hH) (lie_component hy hH he r), he]
  have periodic (r) : F (r + w) = F r := calc
    _ = -F (-r) := by simp [F, add_comm]
    _ = F r := by simp only [component, component_neg_lie hy hH he, mulVec_neg, neg_neg]
  have finite : F.support.Finite := (L.ad ℝ H).finite_spectrum.subset fun r ne ↦
    mem_spectrum_iff_exists_mulVec_eq.2
      ⟨e r, fun zero ↦ ne (by simp [F, zero]), lie_component hy hH he r⟩
  by_contra nonzero
  obtain ⟨r, hr, largest⟩ := Set.exists_max_image _ (· * w) finite ⟨s, by simpa [F, w]⟩
  linarith [largest (r + w) (by simpa [periodic] using hr), mul_self_pos.2 ne]
theorem component_lie_lie_component [DecidableEq ℝ] {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ⁅⁅e s, y⁆, e t⁆ = if s = t then (-2⁻¹ : ℝ) • e s else 0 := by
  have weight := lie_component hy hH he
  have zero : ⁅H, ⁅e s, y⁆⁆ = (0 : ℝ) • ⁅e s, y⁆ := by
    rw [zero_smul, ← (isDiagonalizable_ad hy hH).sum_eigenProj_mulVec y, lie_sum, lie_sum]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [he, lie_lie_eq_add_smul (weight s) (weight r), smul_eq_zero, or_iff_not_imp_left]
    exact component_lie_component hy hH he
  calc _ = (L.ad ℝ H).eigenProj t *ᵥ ⁅⁅e s, y⁆, y⁆ := by
        rw [eigenProj_mulVec_lie (isDiagonalizable_ad hy hH) zero, sub_zero, he]
    _ = _ := by
        rw [lie_lie_self_eq, mulVec_smul, mulVec_sub, eigenProj_mulVec_of_mulVec_eq (weight s),
          eigenProj_mulVec_of_mulVec_eq (lie_cartanInvolution_mulVec hy hH (weight s)),
          ite_eq_right (show -s ≠ t by linarith)]
        split_ifs <;> simp
end LieLattice
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y H : Fin n → ℝ}
open Classical in
variable (D y) in
structure Polydisc where
  mem : y ∈ D.domain
  ι : Type
  [fintype : Fintype ι]
  e : ι → Fin n → ℝ
  ne (j) : e j ≠ 0
  lie_lie_eq (i j) : ⁅⁅e i, y⁆, e j⁆ = if i = j then e i else 0
namespace Polydisc
variable (P : D.Polydisc y) (t l : P.ι → ℝ) {c : P.ι → ℝ}
instance : Fintype P.ι := P.fintype
def combination : (P.ι → ℝ) →ₗ[ℝ] Fin n → ℝ := Fintype.linearCombination ℝ P.e
def flatVector : Fin n → ℝ := ⁅P.combination t, y⁆
variable (c) in
def point : Fin n → ℝ := D.innerAut ℝ (P.flatVector fun j ↦ (c j).log) *ᵥ y
def weight (j : P.ι) : ℝ := y ⬝ᵥ D.killing ℝ *ᵥ P.e j / 2
theorem combination_apply : P.combination l = ∑ j, l j • P.e j := rfl
theorem flatVector_mem_tangent : P.flatVector t ∈ D.tangent y := lie_mem_comm.1 lie_mem_tangent
theorem point_mem : P.point c ∈ D.domain := (isRealAut_innerAut _).mapsTo P.mem
theorem flatVector_lie (j) : ⁅P.flatVector t, P.e j⁆ = t j • P.e j := by
  classical
  simp [flatVector, combination_apply, sum_lie, P.lie_lie_eq, -lie_lie]
theorem mem_spectrum (j) : t j ∈ spectrum ℝ (D.ad ℝ (P.flatVector t)) :=
  mem_spectrum_iff_exists_mulVec_eq.2 ⟨_, P.ne j, P.flatVector_lie t j⟩
theorem flatVector_lie_cartanInvolution (j) : ⁅P.flatVector t, (D.cartanInvolution y) *ᵥ P.e j⁆ = -t j • (D.cartanInvolution y) *ᵥ P.e j :=
  D.lie_cartanInvolution_mulVec (mem_periodPoints P.mem) (P.flatVector_mem_tangent t)
    (P.flatVector_lie t j)
theorem flatVector_lie_combination :
    ⁅P.flatVector t, P.combination l⁆ = P.combination (t * l) ∧
      ⁅P.flatVector t, (D.cartanInvolution y) *ᵥ P.combination l⁆ = -(D.cartanInvolution y) *ᵥ P.combination (t * l) := by
  simp [combination_apply, lie_sum, mulVec_sum, mulVec_smul, neg_mulVec,
    flatVector_lie, flatVector_lie_cartanInvolution, smul_smul, mul_comm]
abbrev unit : Fin n → ℝ := P.combination 1
abbrev grading : Fin n → ℝ := P.flatVector 2
abbrev topPart : Submodule ℝ (Fin n → ℝ) := D.degreePart P.grading 2
theorem grading_mem_tangent : P.grading ∈ D.tangent y := P.flatVector_mem_tangent 2
theorem grading_eq : P.grading = (2 : ℝ) • ⁅P.unit, y⁆ := by
  simp [grading, flatVector, ← smul_lie, ← map_smul, Pi.smul_def, Pi.ofNat_def]
theorem mem_topPart_iff {v} : v ∈ P.topPart ↔ ⁅⁅P.unit, y⁆, v⁆ = v := by
  simp [D.mem_degreePart, P.grading_eq, -lie_lie]
theorem combination_mem_topPart : P.combination l ∈ P.topPart :=
  P.mem_topPart_iff.2 ((P.flatVector_lie_combination 1 l).1.trans (by rw [one_mul]))
theorem unit_mem_topPart : P.unit ∈ P.topPart := P.combination_mem_topPart 1
theorem isNeutral : D.IsNeutral P.unit P.grading :=
  ⟨⟨(2 : ℝ) • y, by simp [grading_eq]⟩, mod_cast D.mem_degreePart.1 P.unit_mem_topPart⟩
theorem flatVector_lie_add :
    ⁅P.flatVector t, y + (2⁻¹ : ℝ) • (P.unit + (D.cartanInvolution y) *ᵥ P.unit)⁆ = 0 := by
  simp only [lie_add, lie_smul, P.flatVector_lie_combination, mul_one, neg_mulVec]
  rw [flatVector, D.lie_lie_self_eq]
  module
theorem innerAut_mulVec_combination (hc : ∀ j, 0 < c j) :
    let g := D.innerAut ℝ (P.flatVector fun j ↦ (c j).log)
    g *ᵥ P.unit = P.combination c ∧ g *ᵥ (D.cartanInvolution y) *ᵥ P.unit = (D.cartanInvolution y) *ᵥ P.combination c⁻¹ := by
  simp [combination_apply, mulVec_sum, mulVec_smul, Real.exp_neg, Real.exp_log, hc,
    D.innerAut_mulVec_of_lie_eq_smul (P.flatVector_lie ..),
    D.innerAut_mulVec_of_lie_eq_smul (P.flatVector_lie_cartanInvolution ..), -mulVec_mulVec]
theorem point_eq (hc : ∀ j, 0 < c j) :
    P.point c = y - (2⁻¹ : ℝ) • (P.combination (c - 1) + (D.cartanInvolution y) *ᵥ P.combination (c⁻¹ - 1)) := by
  have fixed := D.innerAut_mulVec_of_commute (P.flatVector_lie_add fun j ↦ (c j).log)
  simp only [mulVec_add, mulVec_smul, P.innerAut_mulVec_combination hc] at fixed
  simp only [point, map_sub, mulVec_sub]
  linear_combination (norm := module) fixed
theorem killing_combination : y ⬝ᵥ D.killing ℝ *ᵥ P.combination l = 2 * ∑ j, l j * P.weight j := by
  simp [combination_apply, weight, mulVec_sum, mulVec_smul,
    dotProduct_sum, Finset.mul_sum, mul_left_comm (2 : ℝ), mul_div_cancel₀]
theorem killing_flatVector :
    P.flatVector t ⬝ᵥ D.killing ℝ *ᵥ P.flatVector t = 2 * ∑ j, (t * t) j * P.weight j := by
  rw [← P.killing_combination, ← (P.flatVector_lie_combination t t).1, ← D.killing_assoc,
    D.killing_comm ⁅y, _⁆, ← D.killing_assoc, flatVector]
theorem one_le_weight (j) : 1 ≤ P.weight j := by
  classical
  simpa [P.killing_flatVector, Pi.single_apply] using D.two_mul_sq_le_killing
    (mem_periodPoints P.mem) (P.flatVector_mem_tangent _) (P.mem_spectrum (Pi.single j 1) j)
theorem le_sum_mul_weight {f : P.ι → ℝ} (nonneg : ∀ j, 0 ≤ f j) (j) :
    f j ≤ ∑ i, f i * P.weight i :=
  calc f j ≤ ∑ i, f i := Finset.single_le_sum (fun i _ ↦ nonneg i) (Finset.mem_univ j)
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ le_mul_of_one_le_right (nonneg i) (P.one_le_weight i)
theorem killing_combination_self : P.combination l ⬝ᵥ D.killing ℝ *ᵥ P.combination l = 0 :=
  D.killing_eq_zero_of_mem_degrees (P.combination_mem_topPart l) (P.combination_mem_topPart l)
theorem hodgeNormSq_combination :
    D.hodgeNormSq y (P.combination l) = 4 * ∑ j, (l * l) j * P.weight j := by
  rw [D.hodgeNormSq_eq_two_mul_sub, P.killing_combination_self, ← neg_dotProduct_neg, ← mulVec_neg,
    lie_skew, ← flatVector, P.killing_flatVector]
  ring
theorem killing_sub_killing (hc : ∀ j, 0 < c j) :
    y ⬝ᵥ D.killing ℝ *ᵥ y - y ⬝ᵥ D.killing ℝ *ᵥ P.point c =
      ∑ j, (c j - 1) ^ 2 / c j * P.weight j := by
  have reflected (v) : y ⬝ᵥ D.killing ℝ *ᵥ (D.cartanInvolution y) *ᵥ v = y ⬝ᵥ D.killing ℝ *ᵥ v := by
    simp [D.cartanInvolution_mulVec_eq, mulVec_add, mulVec_smul, ← D.killing_assoc]
  calc _ = 2⁻¹ * y ⬝ᵥ D.killing ℝ *ᵥ P.combination (c - 1 + (c⁻¹ - 1)) := by
        simp [P.point_eq hc, mulVec_sub, mulVec_add, mulVec_smul, reflected, mul_add,
          -map_sub, -mulVec_mulVec]
    _ = _ := by
        rw [P.killing_combination, inv_mul_cancel_left₀ two_ne_zero]
        congr! 2 with j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.inv_apply, Pi.one_apply]
        field [(hc j).ne']
theorem forall_mem_spectrum_le_iff {r : ℝ} (hr : 0 ≤ r) :
    (∀ a ∈ spectrum ℝ (D.ad ℝ (P.flatVector t)), a ≤ r) ↔ ∀ j, |t j| ≤ r := by
  refine ⟨fun le j ↦ le _ (D.abs_mem_spectrum_ad (mem_periodPoints P.mem)
    (P.flatVector_mem_tangent t) (P.mem_spectrum t j)), fun le a ha ↦ ?_⟩
  obtain ⟨c, le_c, largest⟩ := (finite_spectrum _).exists_le_maximal ha
  refine le_c.trans (le_of_not_gt fun lt ↦ ?_)
  obtain ⟨w, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 largest.prop
  have kills {v : Fin n → ℝ} {b} (hv : ⁅P.flatVector t, v⁆ = b • v) (hb : -r ≤ b) :
      ⁅w, ⁅w, v⁆⁆ = 0 := by_contra fun ne ↦ by
    have mem : c + (c + b) ∈ spectrum ℝ (D.ad ℝ (P.flatVector t)) :=
      mem_spectrum_iff_exists_mulVec_eq.2
        ⟨_, ne, D.lie_lie_eq_add_smul eigen (D.lie_lie_eq_add_smul eigen hv)⟩
    exact largest.not_prop_of_gt (by linarith) mem
  have up (j) : ⁅w, ⁅w, P.e j⁆⁆ = 0 := kills (P.flatVector_lie t j) (neg_le_of_abs_le (le j))
  have down (j) : ⁅w, ⁅w, (D.cartanInvolution y) *ᵥ P.e j⁆⁆ = 0 :=
    kills (P.flatVector_lie_cartanInvolution t j) (neg_le_neg (le_of_abs_le (le j)))
  have square : ⁅w, ⁅w, y⁆⁆ = 0 := by
    simpa [combination_apply, mulVec_sum, lie_sum, up, down] using
      kills ((P.flatVector_lie_add t).trans (zero_smul ..).symm) (neg_nonpos.2 hr)
  have isotropic : ⁅y, w⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅y, w⁆ = 0 := by
    rw [D.killing_assoc, ← lie_skew y, lie_neg, square]
    simp
  refine ne (eq_zero_of_hodgeNormSq_eq_zero P.mem ?_)
  rw [D.hodgeNormSq_eq_two_mul_sub, isotropic,
    D.killing_eq_zero_of_eigen eigen eigen (by linarith), mul_zero, sub_zero]
theorem isBoundedGrading : D.IsBoundedGrading 2 P.grading := by
  have integral := P.isNeutral.isBoundedGrading.isDiagonalizable
  refine integral.eq_top fun a mem v hv => ?_
  obtain ⟨k, -, rfl⟩ := integral.spectrum_subset mem
  have le : |(k : ℝ)| ≤ 2 := (P.forall_mem_spectrum_le_iff 2 zero_le_two).2 (by simp) _
    (D.abs_mem_spectrum_ad (mem_periodPoints P.mem) P.grading_mem_tangent mem)
  have bounded : k ∈ Set.Icc (-2) 2 := abs_le.1 (mod_cast le)
  exact D.mem_degrees_of_subset (D.mem_degreePart.2 hv)
theorem combination_lie_combination : ⁅P.combination t, P.combination l⁆ = 0 :=
  P.isBoundedGrading.lie_eq_zero (P.combination_mem_topPart t) (P.combination_mem_topPart l)
theorem sum_weight_le : ∑ j, P.weight j ≤ n := by
  have cauchy : (2 * ∑ j, P.weight j) ^ 2 ≤ D.hodgeNormSq y y * (4 * ∑ j, P.weight j) := by
    simpa [P.killing_combination, P.hodgeNormSq_combination] using
      D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints P.mem) y P.unit
  nlinarith [hodgeNormSq_self_le_rank P.mem, hodgeNormSq_nonneg P.mem y]
end Polydisc
theorem IsNormalisedSubalgebra.exists_eq_flatVector {U} (hU : D.IsNormalisedSubalgebra U y)
    (hH : H ∈ D.tangent y) (mem : H ∈ U.realSpan) :
    ∃ P : D.Polydisc y, (∀ j, P.e j ∈ U.realSpan) ∧ ∃ t, (∀ j, 0 < t j) ∧ H = P.flatVector t := by
  classical
  have period := mem_periodPoints hU.mem
  let e (s) := (D.ad ℝ H).eigenProj s *ᵥ y
  have he (s) : (D.ad ℝ H).eigenProj s *ᵥ y = e s := rfl
  let S := (D.ad ℝ H).finite_spectrum.toFinset
  let ι := {s ∈ S | e s ≠ 0 ∧ 0 < s}
  have pos (s : ι) : e s ≠ 0 ∧ 0 < s.1 := (Finset.mem_filter.1 s.2).2
  let P : D.Polydisc y :=
    { mem := hU.mem, ι, e s := (-2 : ℝ) • e s, ne s := by simp [(pos s).1]
      lie_lie_eq s t := by
        simp [D.component_lie_lie_component period hH he (pos s).2 (pos t).2, smul_smul, -lie_lie] }
  have e_mem (s : ι) : e s ∈ U.realSpan := D.component_mem period hH he
    (hU.isSubalgebra.piBaseChange ℝ H mem) (lie_mem_comm.1 (hU.ad_mem H mem)) (pos s).2.ne'
  refine ⟨P, fun s ↦ smul_mem _ _ (e_mem s), (·.1⁺), fun s ↦ posPart_pos (pos s).2, ?_⟩
  have symmetric : S.map (Equiv.neg ℝ).toEmbedding = S := Finset.eq_of_subset_of_card_le
    (fun s ↦ by simpa [S] using D.neg_mem_spectrum_ad period hH (a := -s)) (by simp)
  have odd : ∑ s ∈ S, |s| • ⁅e s, y⁆ = 0 := Function.Odd.finsetSum_eq_zero
    (fun s ↦ by simp [D.component_neg_lie period hH he, -lie_skew]) symmetric
  have sum_e : ∑ s ∈ S, e s = y := (D.isDiagonalizable_ad period hH).sum_eigenProj_mulVec y
  have eigen (s) : ⁅H, e s⁆ = s • e s := D.lie_component period hH he s
  calc H = -⁅⁅H, y⁆, y⁆ := by
        rw [lie_skew, ← lie_skew H, lie_neg, (D.mem_tangent_iff_ad_ad_eq_neg period).1 hH, neg_neg]
    _ = -∑ s ∈ S, s • ⁅e s, y⁆ := by
        simp only [← smul_lie, ← eigen, ← sum_lie, ← lie_sum, sum_e]
    _ = -∑ s ∈ S, (s + |s|) • ⁅e s, y⁆ := by
        simp only [add_smul, Finset.sum_add_distrib, odd, add_zero]
    _ = ⁅∑ s ∈ S, s⁺ • (-2 : ℝ) • e s, y⁆ := by
        simp [sum_lie, add_abs_eq_two_nsmul_posPart, smul_smul, mul_comm, -lie_skew]
    _ = ⁅∑ s ∈ ι, s⁺ • (-2 : ℝ) • e s, y⁆ := by
        rw [Finset.sum_filter_of_ne (by simp +contextual)]
    _ = ⁅∑ s : ι, s.1⁺ • (-2 : ℝ) • e s, y⁆ := by rw [← ι.sum_coe_sort]
theorem exists_eq_flatVector (hy : y ∈ D.domain) (hH : H ∈ D.tangent y) :
    ∃ (P : D.Polydisc y) (t : P.ι → ℝ), (∀ j, 0 < t j) ∧ H = P.flatVector t :=
  ((isNormalisedSubalgebra_top hy).exists_eq_flatVector hH (by simp)).imp fun _ ↦ And.right
end HermitianDatum
end
end

-- Lib.Hermitian.SymmetricSpace.Geodesic
section
open Matrix Topology
noncomputable section
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {κ κ' r : ℝ} {x y z H b : Fin n → ℝ}
  {g g' : Matrix (Fin n) (Fin n) ℝ}
theorem HermitianDatum.Polydisc.eq_point_of_lie_eq (P : D.Polydisc y) (hx : x ∈ D.domain) {s}
    (eq : ⁅y, x⁆ = P.flatVector s) : x = P.point fun j ↦ (s j).arsinh.exp := by
  set c := fun j ↦ (s j).arsinh.exp
  have speeds : s = (2⁻¹ : ℝ) • (c - c⁻¹) := funext fun j ↦ by
    simp [c, ← Real.exp_neg, ← div_eq_inv_mul, ← Real.sinh_eq]
  refine eq_of_lie_eq_lie hx P.point_mem P.mem ?_
  rw [eq, speeds, ← lie_skew y]
  simp only [P.point_eq (c := c) fun _ ↦ Real.exp_pos _, flatVector, map_smul, map_sub, sub_lie, add_lie, smul_lie, lie_self,
    D.cartanInvolution_mulVec_lie_self (mem_periodPoints P.mem)]
  module
theorem HermitianDatum.IsNormalisedSubalgebra.mem_slice_iff_exists_innerAut {U}
    (hU : D.IsNormalisedSubalgebra U y) :
    x ∈ D.slice U y ↔ ∃ b ∈ U.realSpan ⊓ D.tangent y, x = D.innerAut ℝ b *ᵥ y := by
  refine ⟨fun ⟨hx, sub_mem⟩ => ?_, fun ⟨_, hb, eq⟩ => eq ▸ hU.innerAut_mulVec_mem_slice hb.1⟩
  obtain ⟨P, e_mem, s, -, eq : ⁅y, x⁆ = P.flatVector s⟩ :=
    hU.exists_eq_flatVector lie_mem_tangent (by simpa using hU.ad_mem _ sub_mem)
  let t j := (s j).arsinh
  have point : x = P.point fun j ↦ (t j).exp := P.eq_point_of_lie_eq hx eq
  refine ⟨P.flatVector t, ⟨?_, P.flatVector_mem_tangent _⟩, ?_⟩
  ·
    exact Submodule.lie_mem_comm.1 (hU.ad_mem _ (Submodule.sum_smul_mem _ _ fun j _ ↦ e_mem j))
  · simpa only [Polydisc.point, Real.log_exp] using point
theorem HermitianDatum.mem_domain_iff_exists_innerAut (hy : y ∈ D.domain) :
    x ∈ D.domain ↔ ∃ H ∈ D.tangent y, x = D.innerAut ℝ H *ᵥ y := by
  simpa [slice] using (isNormalisedSubalgebra_top hy).mem_slice_iff_exists_innerAut (x := x)
theorem HermitianDatum.exists_eq_point (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    ∃ (P : D.Polydisc y) (c : P.ι → ℝ), (∀ j, 1 < c j) ∧ x = P.point c := by
  obtain ⟨P, s, pos, eq : ⁅y, x⁆ = _⟩ := exists_eq_flatVector hy lie_mem_tangent
  exact ⟨P, _, by simpa, P.eq_point_of_lie_eq hx eq⟩
theorem HermitianDatum.exists_midpoint (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    ∃ m ∈ D.domain, D.cartanInvolution m *ᵥ x = y := by
  obtain ⟨H, hH, rfl⟩ := (mem_domain_iff_exists_innerAut hx).1 hy
  refine ⟨_, (isRealAut_innerAut ((2⁻¹ : ℝ) • H)).mapsTo hx, ?_⟩
  simp [D.cartanInvolution_innerAut_mulVec (mem_periodPoints hx) (Submodule.smul_mem _ _ hH),
    ← mulVec_mulVec, D.cartanInvolution_mulVec_self]
theorem LieLattice.IsHom.isMorphism {n' : ℕ} {D' : HermitianDatum n'}
    {α : Matrix (Fin n') (Fin n) ℝ} (hα : D.IsHom D'.toLieLattice α) (hy : y ∈ D.domain)
    (mem : α *ᵥ y ∈ D'.domain) : D.IsMorphism D' α := by
  refine ⟨hα, fun x hx ↦ ?_⟩
  obtain ⟨Z, -, rfl⟩ := (mem_domain_iff_exists_innerAut hy).mp hx
  rw [hα.mulVec_innerAut_mulVec]
  exact (isRealAut_innerAut _).mapsTo mem
theorem HermitianDatum.IsMorphism.of_mul_eq_one {D' : HermitianDatum n} (hg : D'.IsMorphism D g)
    (inv : g * g' = 1) : D.IsMorphism D' g' :=
  (hg.isHom.of_mul_eq_one inv).isMorphism (hg.mapsTo base_mem_domain)
    (by simpa [mul_eq_one_comm.1 inv] using D'.base_mem_domain)
theorem HermitianDatum.IsMorphism.isHom_int {D' : HermitianDatum n} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : D'.IsMorphism D (A.map (↑))) : D'.IsHom D.toLieLattice A :=
  .of_map (f := Int.castRingHom ℝ) hA.isHom Int.cast_injective
theorem HermitianDatum.IsMorphism.domain_eq {D' : HermitianDatum n} {Q : GL (Fin n) ℤ}
    (hQ : D'.IsMorphism D (Q.1.map (↑))) : D'.domain = (Q • ·) ⁻¹' D.domain := by
  have inverse : D.IsMorphism D' (Q⁻¹.1.map (↑)) := hQ.of_mul_eq_one (by simp [← map_mul_intCast])
  exact subset_antisymm hQ.mapsTo fun x hx ↦ inv_smul_smul Q x ▸ inverse.mapsTo hx
theorem HermitianDatum.isRealAut_of_mulVec_mem (hg : D.IsAutomorphism g) (hy : y ∈ D.domain)
    (mem : g *ᵥ y ∈ D.domain) : D.IsRealAut g :=
  ⟨hg, (hg.isHom.isMorphism hy mem).mapsTo⟩
theorem HermitianDatum.isRealAut_cartanInvolution (hx : x ∈ D.domain) : D.IsRealAut (D.cartanInvolution x) :=
  D.innerAut_pi_smul (mem_periodPoints hx).1 ▸ isRealAut_innerAut _
theorem HermitianDatum.exists_isRealAut_mulVec_eq (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    ∃ g, D.IsRealAut g ∧ g * g = 1 ∧ g *ᵥ x = y :=
  have ⟨_, hm, eq⟩ := exists_midpoint hx hy
  ⟨_, isRealAut_cartanInvolution hm,
    LieLattice.cartanInvolution_mul_self (mem_periodPoints hm), eq⟩
theorem HermitianDatum.isRealAut_one : D.IsRealAut 1 where
  toIsAutomorphism := D.isAutomorphism_one
  mapsTo x hx := by rwa [one_mulVec]
theorem HermitianDatum.IsRealAut.mul (hg : D.IsRealAut g) (hg' : D.IsRealAut g') : D.IsRealAut (g * g') where
  toIsAutomorphism := hg.toIsAutomorphism.mul hg'.toIsAutomorphism
  mapsTo x hx := by simpa only [mulVec_mulVec] using hg.mapsTo (hg'.mapsTo hx)
theorem HermitianDatum.IsRealAut.inv (hg : D.IsRealAut g) : D.IsRealAut g⁻¹ :=
  have inverse : D.IsMorphism D g⁻¹ := hg.toIsMorphism.of_mul_eq_one hg.mul_inv_cancel
  ⟨⟨isUnit_nonsing_inv_iff.mpr hg.isUnit, inverse.isHom⟩, inverse.mapsTo⟩
theorem HermitianDatum.IsRealAut.image_domain (hg : D.IsRealAut g) : g.mulVec '' D.domain = D.domain := by
  refine hg.mapsTo.image_subset.antisymm fun x hx ↦ ⟨g⁻¹ *ᵥ x, hg.inv.mapsTo hx, ?_⟩
  rw [mulVec_mulVec, hg.mul_inv_cancel, one_mulVec]
theorem HermitianDatum.mem_aut_iff {γ : GL (Fin n) ℤ} : γ ∈ D.aut ↔ D.IsRealAut (γ.1.map (↑)) where
  mp hγ := ⟨.map ⟨γ.isUnit, hγ.1⟩ (Int.castRingHom ℝ), fun _ ↦ act_mem_domain ⟨γ, hγ⟩⟩
  mpr hγ := ⟨hγ.toIsMorphism.isHom_int, hγ.image_domain⟩
theorem HermitianDatum.mem_aut_iff_act_base_mem {γ : GL (Fin n) ℤ} :
    γ ∈ D.aut ↔ D.IsEndomorphism γ.1 ∧ γ • D.base ∈ D.domain :=
  ⟨fun hγ => ⟨hγ.1, act_mem_domain ⟨γ, hγ⟩ base_mem_domain⟩, fun ⟨hγ, mem⟩ =>
    mem_aut_iff.2 <| isRealAut_of_mulVec_mem
      (.map ⟨γ.isUnit, hγ⟩ (Int.castRingHom ℝ)) base_mem_domain mem⟩
variable (D) in
abbrev HermitianDatum.realMatrix (γ : D.aut) : Matrix (Fin n) (Fin n) ℝ := γ.1.1.map (↑)
@[simp] theorem HermitianDatum.realMatrix_one : D.realMatrix 1 = 1 := by simp [realMatrix]
theorem HermitianDatum.isRealAut_coe (γ : D.aut) : D.IsRealAut (D.realMatrix γ) := mem_aut_iff.1 γ.2
theorem HermitianDatum.isTranslate_act (γ : D.aut) (hy : y ∈ D.domain) :
    D.IsTranslate (γ.1.1.map (↑)) y (γ • y) := by
  simpa [aut_smul_def, Function.comp_def] using (isRealAut_coe γ).isTranslate hy
variable (D κ x y) in
structure HermitianDatum.HodgeNormsComparable : Prop where
  mem : x ∈ D.domain
  mem_right : y ∈ D.domain
  one_le : 1 ≤ κ
  le : ∀ v, D.hodgeNormSq x v ≤ κ ^ 2 * D.hodgeNormSq y v
theorem HermitianDatum.hodgeNormsComparable_innerAut (hy : y ∈ D.domain) (hr : 0 ≤ r)
    (le : ∀ v, v ⬝ᵥ D.hodgeForm y *ᵥ ⁅b, v⁆ ≤ r * D.hodgeNormSq y v) :
    D.HodgeNormsComparable r.exp y (D.innerAut ℝ b *ᵥ y) := by
  have aut := D.isRealAut_innerAut b
  refine ⟨hy, aut.mapsTo hy, Real.one_le_exp hr,
    (mulVec_surjective_iff_isUnit.2 aut.isUnit).forall.2 fun v ↦ ?_⟩
  let w (t : ℝ) := D.innerAut ℝ (t • b) *ᵥ v
  let Q := (D.hodgeForm y).toBilin'.toContinuousBilinearMap
  have rate (t) : HasDerivAt (fun t ↦ D.hodgeNormSq y (w t))
      (2 * w t ⬝ᵥ D.hodgeForm y *ᵥ ⁅b, w t⁆) t := by
    have velocity : HasDerivAt w ⁅b, w t⁆ t := hasDerivAt_innerAut_smul_mulVec b v t
    simpa [Q, toBilin'_apply', two_mul, (D.isSymm_hodgeForm y).dotProduct_mulVec_comm (x := ⁅b, _⁆)]
      using! Q.hasDerivAt_of_bilinear (fun _ ↦ velocity) fun _ ↦ velocity
  have gronwall : D.hodgeNormSq y (w 1) ≤ gronwallBound (D.hodgeNormSq y (w 0)) (2 * r) 0 (1 - 0) :=
    le_gronwallBound_of_liminf_deriv_right_le (HasDerivAt.continuousOn fun t _ ↦ rate t)
      (fun t _ _ ↦ (rate t).hasDerivWithinAt.liminf_right_slope_le) le_rfl
      (fun t _ ↦ by linarith [le (w t)]) 1 (Set.right_mem_Icc.2 zero_le_one)
  simpa [w, gronwallBound_ε0, aut.hodgeNormSq_mulVec, ← Real.exp_nat_mul, D.innerAut_zero,
    mul_comm] using gronwall
theorem HermitianDatum.hodgeNormsComparable_innerAut_of_hodgeNormSq_le (hy : y ∈ D.domain) (hr : 0 ≤ r)
    (short : D.hodgeNormSq y b ≤ r ^ 2) : D.HodgeNormsComparable r.exp y (D.innerAut ℝ b *ᵥ y) := by
  refine hodgeNormsComparable_innerAut hy hr fun v ↦ ?_
  have nonneg := hodgeNormSq_nonneg hy v
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ ≤ D.hodgeNormSq y v * D.hodgeNormSq y ⁅b, v⁆ :=
        (posDef_hodgeForm hy).posSemidef.dotProduct_mulVec_sq_le ..
    _ ≤ D.hodgeNormSq y v * (D.hodgeNormSq y b * D.hodgeNormSq y v) := by
        grw [D.hodgeForm_lie_le (mem_periodPoints hy)]
    _ ≤ _ := by grw [short, mul_pow, mul_left_comm, ← sq]
theorem HermitianDatum.hodgeNormsComparable_innerAut_iff (hy : y ∈ D.domain) (hH : H ∈ D.tangent y) (hκ : 1 ≤ κ) :
    D.HodgeNormsComparable κ y (D.innerAut ℝ H *ᵥ y) ↔ ∀ a ∈ spectrum ℝ (D.ad ℝ H), a ≤ κ.log := by
  have period := mem_periodPoints hy
  have pos := one_pos.trans_le hκ
  refine ⟨fun near a ha ↦ ?_, fun le ↦ ?_⟩
  ·
    obtain ⟨v, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
    have le := calc a.exp ^ 2 * D.hodgeNormSq y v
      _ = D.hodgeNormSq y (D.innerAut ℝ H *ᵥ v) := by
          rw [D.innerAut_mulVec_of_lie_eq_smul eigen, hodgeNormSq_smul_eq]
      _ ≤ κ ^ 2 * D.hodgeNormSq y v := by grw [near.le, (isRealAut_innerAut H).hodgeNormSq_mulVec]
    exact (Real.le_log_iff_exp_le pos).2 <|
      le_of_sq_le_sq (le_of_mul_le_mul_right le (period.2.dotProduct_mulVec_pos ne)) pos.le
  ·
    rw [← Real.exp_log pos]
    refine hodgeNormsComparable_innerAut hy (Real.log_nonneg hκ) ?_
    simpa only [← mulVec_mulVec] using! period.2.form_le_of_spectrum_le
      (D.transpose_ad_mul_hodgeForm_of_mem_tangent period hH) le
theorem HermitianDatum.Polydisc.hodgeNormsComparable_point_iff (P : D.Polydisc y) {c} (hc : ∀ j, 0 < c j)
    (hκ : 1 ≤ κ) : D.HodgeNormsComparable κ y (P.point c) ↔ ∀ j, c j ∈ Set.Icc κ⁻¹ κ := by
  rw [point, hodgeNormsComparable_innerAut_iff P.mem (P.flatVector_mem_tangent _) hκ,
    P.forall_mem_spectrum_le_iff _ (Real.log_nonneg hκ)]
  refine forall_congr' fun j ↦ ?_
  have pos := hc j
  simp (disch := positivity) only [abs_le, ← Real.log_inv, Real.log_le_log_iff, Set.mem_Icc]
theorem HermitianDatum.Polydisc.hodgeNormsComparable_point_iff_le (P : D.Polydisc y) {c} (hc : ∀ j, 1 < c j)
    (hκ : 1 ≤ κ) : D.HodgeNormsComparable κ y (P.point c) ↔ ∀ j, c j ≤ κ :=
  (P.hodgeNormsComparable_point_iff (one_pos.trans <| hc ·) hκ).trans <|
    forall_congr' fun j ↦ and_iff_right ((inv_le_one_of_one_le₀ hκ).trans (hc j).le)
namespace HermitianDatum.HodgeNormsComparable
theorem refl (hy : y ∈ D.domain) : D.HodgeNormsComparable 1 y y := ⟨hy, hy, le_rfl, by simp⟩
variable (h : D.HodgeNormsComparable κ x y)
include h
theorem pos : 0 < κ := one_pos.trans_le h.one_le
theorem mono (le : κ ≤ κ') : D.HodgeNormsComparable κ' x y :=
  ⟨h.mem, h.mem_right, h.one_le.trans le, fun v => by
    grw [h.le, le] <;> positivity [h.pos, hodgeNormSq_nonneg h.mem_right v]⟩
theorem trans (h' : D.HodgeNormsComparable κ' y z) : D.HodgeNormsComparable (κ * κ') x z :=
  ⟨h.mem, h'.mem_right, one_le_mul_of_one_le_of_one_le h.one_le h'.one_le, fun v => by
    grw [h.le, h'.le, mul_pow, mul_assoc]⟩
theorem mulVec (hg : D.IsRealAut g) : D.HodgeNormsComparable κ (g *ᵥ x) (g *ᵥ y) :=
  ⟨hg.mapsTo h.mem, hg.mapsTo h.mem_right, h.one_le,
    (mulVec_surjective_iff_isUnit.2 hg.isUnit).forall.2 <| by
    simpa only [hg.hodgeNormSq_mulVec] using h.le⟩
theorem symm : D.HodgeNormsComparable κ y x := by
  obtain ⟨g, hg, square, rfl⟩ := exists_isRealAut_mulVec_eq h.mem h.mem_right
  simpa [square] using h.mulVec hg
theorem exists_eq_innerAut_mulVec :
    ∃ H ∈ D.tangent x, y = D.innerAut ℝ H *ᵥ x ∧ D.hodgeNormSq x H ≤ n * (κ - 1) ^ 2 := by
  obtain ⟨H, hH, rfl⟩ := (mem_domain_iff_exists_innerAut h.mem).1 h.mem_right
  exact ⟨H, hH, rfl, D.hodgeNormSq_le_of_forall_mem_spectrum_le (mem_periodPoints h.mem) hH
    fun a ha ↦ ((hodgeNormsComparable_innerAut_iff h.mem hH h.one_le).1 h a ha).trans
      (Real.log_le_sub_one_of_pos h.pos)⟩
theorem half {m} (hm : m ∈ D.domain) (eq : D.cartanInvolution m *ᵥ x = y) :
    D.HodgeNormsComparable √κ x m := by
  subst eq
  refine symm ⟨hm, h.mem, Real.one_le_sqrt.2 h.one_le, fun v ↦ ?_⟩
  have nonneg := hodgeNormSq_nonneg h.mem v
  rw [Real.sq_sqrt h.pos.le]
  refine le_of_sq_le_sq ?_ (by positivity [h.pos])
  grw [D.hodgeNormSq_eq_neg_killing_cartanInvolution m, neg_sq,
    D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints h.mem), h.le (_ *ᵥ v),
    (isRealAut_cartanInvolution hm).hodgeNormSq_mulVec]
  exact le_of_eq (by ring)
end HermitianDatum.HodgeNormsComparable
theorem HermitianDatum.IsRealAut.hodgeNormsComparable_iff (hg : D.IsRealAut g) :
    D.HodgeNormsComparable κ (g *ᵥ x) (g *ᵥ y) ↔ D.HodgeNormsComparable κ x y :=
  ⟨fun h ↦ by simpa [hg.inv_mul_cancel] using h.mulVec hg.inv, (·.mulVec hg)⟩
variable (hx : x ∈ D.domain) (hy : y ∈ D.domain)
include hx hy
theorem HermitianDatum.hodgeNormsComparable_of_killing_le (hκ : 1 ≤ κ)
    (le : (y ⬝ᵥ D.killing ℝ *ᵥ y - y ⬝ᵥ D.killing ℝ *ᵥ x) * κ ≤ (κ - 1) ^ 2) :
    D.HodgeNormsComparable κ y x := by
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hx hy
  have pos (j) : 0 < c j := one_pos.trans (hc j)
  refine (P.hodgeNormsComparable_point_iff_le hc hκ).2 fun j ↦ ?_
  have term_le : (c j - 1) ^ 2 / c j ≤ ∑ i, (c i - 1) ^ 2 / c i * P.weight i :=
    P.le_sum_mul_weight (fun i ↦ by positivity [pos i]) j
  grw [P.killing_sub_killing pos, ← term_le, div_mul_eq_mul_div, div_le_iff₀ (pos j)] at le
  nlinarith [hc j, mul_le_mul_of_nonneg_left hκ (pos j).le]
theorem HermitianDatum.sqrt_hodgeNormSq_le : √(D.hodgeNormSq y x) ≤ -(y ⬝ᵥ D.killing ℝ *ᵥ x) := by
  obtain ⟨m, hm, rfl⟩ := exists_midpoint hy hx
  obtain rfl | ne := eq_or_ne y 0
  · simp [LieLattice.hodgeNormSq]
  have β_eq := D.hodgeNormSq_eq_neg_killing_cartanInvolution m y
  set β := D.hodgeNormSq m y
  let d := -(y ⬝ᵥ D.killing ℝ *ᵥ y)
  have two_le : 2 ≤ d := by
    have even : d = 2 * D.dim := (killing_self hy).trans (mod_cast finrank_tangent hy)
    have pos : 0 < d := neg_pos.2 (D.killing_neg_of_lie_eq_zero (mem_periodPoints hy) (by simp) ne)
    rw [even] at pos ⊢
    norm_cast at pos ⊢
    omega
  have le : d ≤ β := (neg_le_abs _).trans (abs_killing_le hm y)
  have far : D.HodgeNormsComparable β y (D.cartanInvolution m *ᵥ y) :=
    hodgeNormsComparable_of_killing_le hx hy (by linarith) (by nlinarith)
  rw [← β_eq, Real.sqrt_le_left far.pos.le]
  calc _ ≤ √β ^ 2 * D.hodgeNormSq m (D.cartanInvolution m *ᵥ y) := (far.half hm rfl).le _
    _ = β ^ 2 := by
      rw [Real.sq_sqrt far.pos.le, D.hodgeNormSq_cartanInvolution (mem_periodPoints hm), sq]
theorem HermitianDatum.abs_killing_le_mul {v} (hr : 0 ≤ r) (short : D.hodgeNormSq y v ≤ r ^ 2) :
    |v ⬝ᵥ D.killing ℝ *ᵥ x| ≤ r * -(y ⬝ᵥ D.killing ℝ *ᵥ x) := by
  grw [Real.abs_le_sqrt (D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints hy) v x),
    Real.sqrt_mul' _ (hodgeNormSq_nonneg hy x), short, Real.sqrt_sq hr, sqrt_hodgeNormSq_le hx hy]
omit hy
theorem HermitianDatum.exists_killing_lie_eq_zero {a S} {q : ℝ} (hr : 0 ≤ r) (pos : 0 < q - r)
    (near : D.hodgeNormSq x (q • x - a) ≤ r ^ 2) (closed : IsClosed S) (subset : S ⊆ D.domain)
    (hy : y ∈ S) : ∃ m ∈ S, (q + r) * x ⬝ᵥ D.killing ℝ *ᵥ y ≤ (q - r) * x ⬝ᵥ D.killing ℝ *ᵥ m ∧
      ∀ b, (∀ t : ℝ, D.innerAut ℝ (t • b) *ᵥ m ∈ S) → b ⬝ᵥ D.killing ℝ *ᵥ ⁅m, a⁆ = 0 := by
  let f := -(dotProductBilin ℝ ℝ a ∘ₗ (D.killing ℝ).mulVecLin).toContinuousLinearMap
  let β (z) := -(x ⬝ᵥ D.killing ℝ *ᵥ z)
  have error {z} (hz : z ∈ S) : |f z - q * β z| ≤ r * β z := by
    simpa [f, β, neg_add_eq_sub] using abs_killing_le_mul (subset hz) hx hr near
  have chain {z} (hz : z ∈ S) (le : f z ≤ f y) : (q - r) * β z ≤ (q + r) * β y := by
    linarith [le_of_abs_le (error hy), neg_le_of_abs_le (error hz)]
  have bounded (z) (hz : z ∈ S) (le : f z ≤ f y) :
      D.hodgeNormSq x z ≤ ((q + r) * β y / (q - r)) ^ 2 := (Real.sqrt_le_iff.1 <|
    (sqrt_hodgeNormSq_le (subset hz) hx).trans ((le_div_iff₀' pos).2 (chain hz le))).2
  obtain ⟨m, hm, le, critical⟩ := D.exists_fderiv_lie_eq_zero closed hy (fun _ ↦ f.hasFDerivAt)
    ((posDef_hodgeForm hx).isCompact_setOf_dotProduct_le _) bounded
  refine ⟨m, hm, by linarith [chain hm le], fun b hb => ?_⟩
  rw [← D.killing_assoc, D.killing_comm]
  simpa [f] using critical b hb
end
end
end

-- Lib.Hermitian.BoundedDomain.Cayley
section
open Matrix Complex Cocharacter Topology
open scoped BoundedContinuousFunction
noncomputable section
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
open Classical in
def rayleighQuotient (y : Fin n → ℝ) : (Fin n → ℂ) →L[ℂ] {v | D.hodgeNormSq y v ≤ 1} →ᵇ ℂ :=
  if hy : y ∈ D.domain then
    have : CompactSpace {v | D.hodgeNormSq y v ≤ 1} :=
      isCompact_iff_compactSpace.1 ((posDef_hodgeForm hy).isCompact_setOf_dotProduct_le 1)
    LinearMap.toContinuousLinearMap
      { toFun Z := .mkOfCompact <| .restrict _
          ⟨fun v => ofReal ∘ v ⬝ᵥ (D.hodgeForm y).map ofReal *ᵥ ⁅Z, ofReal ∘ v⁆,
            by simp only [← ad_mulVec, Function.comp_def]; fun_prop⟩
        map_add' Z W := by ext; simp [mulVec_add]
        map_smul' c Z := by ext; simp [mulVec_smul] }
  else 0
def spectralNorm (y : Fin n → ℝ) : Seminorm ℂ (Fin n → ℂ) :=
  (normSeminorm ℂ _).comp (D.rayleighQuotient y).toLinearMap
def cayley (y : Fin n → ℝ) (Z : Fin n → ℂ) : Fin n → ℝ :=
  ((1 - D.ad ℝ (re ∘ Z))⁻¹ * (1 + D.ad ℝ (re ∘ Z))) *ᵥ y
def rotation (t : ℝ) (y : Fin n → ℝ) := D.innerAut ℝ (-t • y)
variable {D} {x y : Fin n → ℝ} {Z : Fin n → ℂ} {r : ℝ} {U : Submodule ℚ (Fin n → ℚ)}
theorem isRealAut_rotation (t y) : D.IsRealAut (D.rotation t y) := D.isRealAut_innerAut _
theorem rotation_mulVec (hZ : Z ∈ D.pMinus y) (t : ℝ) :
    (D.rotation t y).map ofReal *ᵥ Z = exp (t * I) • Z := by
  have smul_eq : ofReal ∘ (-t • y) = (-t : ℂ) • ofReal ∘ y := funext (by simp)
  rw [rotation, D.map_innerAut, LieLattice.innerAut, exp_eq_exp_ℂ, exp_mulVec_eq_smul]
  rw [LieLattice.ad_mulVec, smul_eq, smul_lie, D.mem_pMinus_iff_lie.1 hZ, smul_smul, neg_mul_neg]
section Spectral
variable (hy : y ∈ D.domain) (hZ : Z ∈ D.pMinus y)
include hy hZ
theorem spectralNorm_le_iff (hr : 0 ≤ r) :
    D.spectralNorm y Z ≤ r ↔ ∀ a ∈ spectrum ℝ (D.ad ℝ (re ∘ Z)), a ≤ r := by
  have period := mem_periodPoints hy
  have real (W v) :
      (D.rayleighQuotient y W v).re = v ⬝ᵥ (D.hodgeForm y * D.ad ℝ (re ∘ W)) *ᵥ v := by
    rw [← mulVec_mulVec, ad_mulVec]
    simp [rayleighQuotient, hy, dotProduct, mulVec, LieLattice.lie_apply]
  refine (BoundedContinuousFunction.norm_le hr).trans ⟨fun le a ha => ?_, fun le v => ?_⟩
  ·
    obtain ⟨w, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
    let v := (√(D.hodgeNormSq y w))⁻¹ • w
    have unit : D.hodgeNormSq y v = 1 := by
      have pos : 0 < D.hodgeNormSq y w := period.2.dotProduct_mulVec_pos ne
      simp [v, hodgeNormSq_smul_eq, pos.le, pos.ne']
    calc a = a * D.hodgeNormSq y v := by rw [unit, mul_one]
      _ = (D.rayleighQuotient y Z ⟨v, unit.le⟩).re := by
          rw [real, ← mulVec_mulVec, mulVec_smul, eigen, smul_comm, mulVec_smul, dotProduct_smul]
          rfl
      _ ≤ r := (re_le_norm _).trans (le _)
  obtain ⟨c, unit, turned⟩ := exists_norm_eq_mul_self (D.rayleighQuotient y Z v)
  obtain ⟨θ, rfl⟩ := (norm_eq_one_iff c).1 unit
  let W := exp (θ * I) • Z
  have aut := isRealAut_rotation θ y (D := D)
  have image : D.rotation θ y *ᵥ re ∘ Z = re ∘ W := by
    rw [← re_comp_map_ofReal_mulVec, rotation_mulVec hZ]
  have same : spectrum ℝ (D.ad ℝ (re ∘ W)) = spectrum ℝ (D.ad ℝ (re ∘ Z)) := by
    rw [← image, aut.isHom.ad_mulVec_eq_conj _ aut.isUnit.mul_val_inv]
    exact spectrum.units_conjugate (u := aut.isUnit.unit)
  have adjoint := D.transpose_ad_mul_hodgeForm_of_mem_tangent period
    (re_mem_tangent hy (Submodule.smul_mem _ (exp (θ * I)) hZ))
  calc _ = (D.rayleighQuotient y W v).re := by simpa [W] using congrArg re turned
    _ = v ⬝ᵥ (D.hodgeForm y * D.ad ℝ (re ∘ W)) *ᵥ v := real W v
    _ ≤ r * D.hodgeNormSq y v := period.2.form_le_of_spectrum_le adjoint (by rwa [same]) v
    _ ≤ r := mul_le_of_le_one_right hr v.2
theorem le_spectralNorm : ∀ a ∈ spectrum ℝ (D.ad ℝ (re ∘ Z)), a ≤ D.spectralNorm y Z :=
  (spectralNorm_le_iff hy hZ (apply_nonneg ..)).1 le_rfl
omit hy in
theorem Polydisc.spectralNorm_eq (P : D.Polydisc y) {t} (eq : re ∘ Z = P.flatVector t) :
    D.spectralNorm y Z = ‖t‖ := by
  have le_iff {r} (hr : 0 ≤ r) : D.spectralNorm y Z ≤ r ↔ ‖t‖ ≤ r := by
    simp only [spectralNorm_le_iff P.mem hZ hr, eq, P.forall_mem_spectrum_le_iff t hr,
      pi_norm_le_iff_of_nonneg hr, Real.norm_eq_abs]
  exact le_antisymm ((le_iff (norm_nonneg t)).2 le_rfl) ((le_iff (apply_nonneg ..)).1 le_rfl)
theorem hodgeNormSq_re_le : D.hodgeNormSq y (re ∘ Z) ≤ n * D.spectralNorm y Z ^ 2 :=
  D.hodgeNormSq_le_of_forall_mem_spectrum_le (mem_periodPoints hy) (re_mem_tangent hy hZ)
    (le_spectralNorm hy hZ)
theorem eq_zero_of_spectralNorm_eq_zero (zero : D.spectralNorm y Z = 0) : Z = 0 :=
  have norm_eq : D.hodgeNormSq y (re ∘ Z) = 0 :=
    (hodgeNormSq_nonneg hy _).antisymm' (by simpa [zero] using hodgeNormSq_re_le hy hZ)
  injOn_re_pMinus hy hZ (zero_mem _)
    (eq_zero_of_hodgeNormSq_eq_zero hy norm_eq)
end Spectral
section Coordinate
theorem Polydisc.re_harishChandraCoord_point (P : D.Polydisc y) {c} (hc : ∀ j, 0 < c j) :
    re ∘ D.harishChandraCoord y (P.point c) = P.flatVector ((c - 1) / (c + 1)) := by
  set τ := (c - 1) / (c + 1)
  refine (re_harishChandraCoord_eq_iff P.point_mem P.mem).2 ⟨P.flatVector_mem_tangent τ, ?_⟩
  have bracket : ⁅P.point c + y, P.flatVector τ⁆ = (2⁻¹ : ℝ) • (P.combination (τ * (c + 1)) -
      D.cartanInvolution y *ᵥ P.combination (τ * (c⁻¹ + 1))) := by
    rw [← lie_skew]
    simp only [P.point_eq hc, lie_sub, lie_smul, lie_add, P.flatVector_lie_combination]
    simp [flatVector, D.lie_lie_self_eq, mul_sub, mul_add, mulVec_sub, mulVec_add, neg_mulVec]
    module
  obtain ⟨up, down⟩ : τ * (c + 1) = c - 1 ∧ τ * (c⁻¹ + 1) = -(c⁻¹ - 1) := by
    constructor <;> ext j <;> simp [τ] <;> field [(hc j).ne', (add_pos (hc j) one_pos).ne']
  rw [bracket, up, down]
  simp [P.point_eq hc, mulVec_neg, -neg_sub]
theorem Polydisc.spectralNorm_harishChandraCoord_point (P : D.Polydisc y) {c} (hc : ∀ j, 1 < c j) :
    D.spectralNorm y (D.harishChandraCoord y (P.point c)) = ‖(c - 1) / (c + 1)‖ :=
  P.spectralNorm_eq (harishChandraCoord_mem_pMinus P.point_mem P.mem)
    (P.re_harishChandraCoord_point fun j ↦ one_pos.trans (hc j))
variable (hx : x ∈ D.domain) (hy : y ∈ D.domain)
include hx hy
theorem hodgeNormsComparable_iff_spectralNorm_le {κ : ℝ} (hκ : 1 ≤ κ) :
    D.HodgeNormsComparable κ y x ↔ D.spectralNorm y (D.harishChandraCoord y x) ≤
      (κ - 1) / (κ + 1) := by
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hx hy
  rw [P.hodgeNormsComparable_point_iff_le hc hκ, P.spectralNorm_harishChandraCoord_point hc,
    pi_norm_le_iff_of_nonneg (by bound)]
  refine forall_congr' fun j ↦ ?_
  calc c j ≤ κ ↔ (c j - 1) / (c j + 1) ≤ (κ - 1) / (κ + 1) := by
        rw [div_le_div_iff₀ (by linarith [hc j]) (by positivity)]
        constructor <;> intro <;> linarith
    _ ↔ |(c j - 1) / (c j + 1)| ≤ _ := by rw [abs_of_nonneg (by bound [hc j])]
theorem spectralNorm_harishChandraCoord_lt_one :
    D.spectralNorm y (D.harishChandraCoord y x) < 1 := by
  obtain ⟨P, c, hc, rfl⟩ := exists_eq_point hx hy
  rw [P.spectralNorm_harishChandraCoord_point hc, pi_norm_lt_iff one_pos]
  exact fun j ↦ show |(c j - 1) / (c j + 1)| < 1 by
    rw [abs_of_nonneg] <;> bound [hc j]
end Coordinate
theorem image_harishChandraCoord (hy : y ∈ D.domain) :
    D.harishChandraCoord y '' D.domain = {Z ∈ D.pMinus y | D.spectralNorm y Z < 1} := by
  refine (Set.MapsTo.image_subset fun _ hx => ?_).antisymm fun Z hZ => ?_
  · exact ⟨harishChandraCoord_mem_pMinus hx hy, spectralNorm_harishChandraCoord_lt_one hx hy⟩
  obtain ⟨P, τ, pos, eq⟩ := exists_eq_flatVector hy (re_mem_tangent hy hZ.1)
  have norm_lt : ‖τ‖ < 1 := P.spectralNorm_eq hZ.1 eq ▸ hZ.2
  have lt (j) : τ j < 1 := lt_of_abs_lt ((norm_le_pi_norm τ j).trans_lt norm_lt)
  let c := (1 + τ) / (1 - τ)
  have hc (j) : 0 < c j := div_pos (add_pos one_pos (pos j)) (sub_pos.2 (lt j))
  have inverse : (c - 1) / (c + 1) = τ := funext fun j ↦ by
    simp only [c, Pi.div_apply, Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    field [(sub_pos.2 (lt j)).ne']
  have same : re ∘ D.harishChandraCoord y (P.point c) = re ∘ Z := by
    rw [P.re_harishChandraCoord_point hc, inverse, eq]
  exact ⟨_, P.point_mem, injOn_re_pMinus hy
    (harishChandraCoord_mem_pMinus P.point_mem hy) hZ.1 same⟩
section Cayley
variable (hx : x ∈ D.domain) (hy : y ∈ D.domain)
include hx hy
theorem isUnit_one_sub_ad : IsUnit (1 - D.ad ℝ (re ∘ D.harishChandraCoord y x)) := by
  simpa using spectrum.notMem_iff.1 fun mem => (spectralNorm_harishChandraCoord_lt_one hx hy).not_ge
    (le_spectralNorm hy (harishChandraCoord_mem_pMinus hx hy) 1 mem)
open scoped Matrix.Norms.Operator in
theorem analyticAt_cayley : AnalyticAt ℝ (D.cayley y) (D.harishChandraCoord y x) := by
  have ad : AnalyticAt ℝ (fun Z => D.ad ℝ (re ∘ Z)) (D.harishChandraCoord y x) :=
    (D.analyticAt_ad _).comp ((ContinuousLinearMap.piMap fun _ : Fin n => reCLM).analyticAt _)
  exact (((analyticAt_const.sub ad).matrix_inv (isUnit_one_sub_ad hx hy)).mul
    (analyticAt_const.add ad)).mulVec analyticAt_const
theorem cayley_harishChandraCoord : D.cayley y (D.harishChandraCoord y x) = x := by
  have : Invertible (1 - D.ad ℝ _) := (isUnit_one_sub_ad hx hy).invertible
  rw [cayley, ← mulVec_mulVec, inv_mulVec_eq_vec]
  have equation := ((re_harishChandraCoord_eq_iff hx hy).1 rfl).2
  rw [← lie_skew, lie_add] at equation
  simp only [sub_mulVec, add_mulVec, one_mulVec, ad_mulVec]
  linear_combination equation
end Cayley
theorem IsMorphism.harishChandraCoord_mulVec {n' : ℕ} {D' : HermitianDatum n'}
    {φ : Matrix (Fin n') (Fin n) ℝ} (hφ : D.IsMorphism D' φ) (hx : x ∈ D.domain)
    (hy : y ∈ D.domain) :
    D'.harishChandraCoord (φ *ᵥ y) (φ *ᵥ x) = φ.map ofReal *ᵥ D.harishChandraCoord y x := by
  have complex : D.IsHom D'.toLieLattice (φ.map ofReal) := hφ.isHom.map ofRealHom
  apply (isTransversal_hodgeCocharacter hx hy).harishChandraCoord_map (φ.map ofReal).mulVecLin
    (isTransversal_hodgeCocharacter (hφ.mapsTo hx) (hφ.mapsTo hy)) <;>
    simp [LieLattice.hodgeCocharacter_mulVec, complex.mulVec_lie, mulVec_sub]
namespace IsNormalisedSubalgebra
variable (hU : D.IsNormalisedSubalgebra U y)
include hU
theorem mem_slice_of_isTranslate (hZ : Z ∈ U.complexSpan)
    (h : D.IsTranslate (D.innerAut ℂ Z) y x) : x ∈ D.slice U y := by
  have closed := hU.isSubalgebra.piBaseChange ℂ
  have stable := hodgeCocharacter_lie_mem_iff.2 hU.ad_mem
  set ν := D.innerAut ℂ Z *ᵥ hodgeCocharacter y
  let w := hodgeCocharacter x - ν
  have congruent : w ∈ D.pPlus x := h.sub_mem_pPlus (D.isAutomorphism_innerAut Z)
  have along : ν - hodgeCocharacter y ∈ U.complexSpan :=
    D.innerAut_mulVec_sub_mem (closed Z hZ) (Submodule.lie_mem_comm.1 (stable Z hZ))
  have normal : ν ∈ U.complexSpan.normalizer := by
    simpa using add_mem (closed.le_normalizer along) stable
  have regular := D.nondegenerateOn_piBaseChange hU.nondegenerateOn_killing ℂ
  set π := D.proj U.complexSpan
  have keeps : π *ᵥ w ∈ D.pPlus x := by
    rw [mem_pPlus_iff_of_sub_mem h.1 congruent, ← D.orthogonalProj_ad_comm normal,
      (mem_pPlus_iff_of_sub_mem h.1 congruent).1 congruent]
  have π_eq : (D.proj U.realSpan).map ofReal = π :=
    (D.map_proj _ ℂ).trans (by rw [U.piBaseChange_piBaseChange])
  have fixed : x - y = D.proj U.realSpan *ᵥ (x - y) := D.eq_of_sub_mem_pPlus <| by
    have split : hodgeCocharacter (x - y) = w + (ν - hodgeCocharacter y) := by simp [w]
    rw [LieLattice.hodgeCocharacter_mulVec, π_eq, split, mulVec_add,
      regular.orthogonalProj_eq_self_iff.2 along, add_sub_add_right_eq_sub]
    exact sub_mem congruent keeps
  exact ⟨h.1, hU.nondegenerateOn_killing_realSpan.orthogonalProj_eq_self_iff.1 fixed.symm⟩
theorem mem_slice_of_harishChandraCoord_mem (hx : x ∈ D.domain)
    (mem : D.harishChandraCoord y x ∈ U.complexSpan) : x ∈ D.slice U y :=
  hU.mem_slice_of_isTranslate mem (isTranslate_harishChandraCoord hx hU.mem)
end IsNormalisedSubalgebra
end HermitianDatum
end
end

-- Lib.Hermitian.BoundedDomain.Holomorphic
section
open Matrix Complex Topology Set ChartedSet
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ} {U : Submodule ℚ (Fin n → ℚ)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}
section PeriodDomain
open Cocharacter Submodule
variable (D) in
abbrev lieBasis : LieBasis where
  ι := Fin n
  lie := mulVecBilin ℂ ℂ ∘ₗ D.ad ℂ
  lie_self a := lie_self a
  leibniz := leibniz_lie
  comp_lie φ a b := D.comp_lie a b φ.toRingHom
theorem isSubalgebra_complexSpan_iff : U.complexSpan.IsSubalgebra ↔ U.IsSubalgebra := by
  refine ⟨fun hU a ha b hb => ?_, (·.piBaseChange ℂ)⟩
  rw [← algebraMap_comp_mem_piBaseChange_iff (L := ℂ)] at ha hb ⊢
  exact D.comp_lie a b (algebraMap ℚ ℂ) ▸ hU _ ha _ hb
variable (D) in
abbrev periodDomain : PeriodDomain D.lieBasis D.domain where
  μ := hodgeCocharacter
  nonempty := ⟨_, base_mem_domain⟩
  isTransversal ho hp := isTransversal_hodgeCocharacter hp ho
  analyticOnNhd_μ y _ := hodgeCocharacter.analyticAt y
  norm := D.spectralNorm
  image_coord := image_harishChandraCoord
  exists_leftInvOn hy := ⟨_, forall_mem_image.2 fun _ hx => analyticAt_cayley hx hy,
    fun _ hx => cayley_harishChandraCoord hx hy⟩
  sub_mem (hU : IsStableAt D.domain hodgeCocharacter _ _) hp mem := hodgeCocharacter_sub_mem_iff.2
    (IsNormalisedSubalgebra.mem_slice_of_harishChandraCoord_mem
      ⟨hU.mem, isSubalgebra_complexSpan_iff.1 hU.isSubalgebra,
        hodgeCocharacter_lie_mem_iff.1 hU.lie_mem⟩ hp mem).2
theorem isNormalisedSubalgebra_periodDomain_iff :
    D.periodDomain.IsStable U y ↔ D.IsNormalisedSubalgebra U y :=
  show IsStableAt D.domain hodgeCocharacter U.complexSpan y ↔ _ from
  ⟨fun ⟨mem, closed, lie_mem⟩ =>
    ⟨mem, isSubalgebra_complexSpan_iff.1 closed, hodgeCocharacter_lie_mem_iff.1 lie_mem⟩,
    fun ⟨mem, closed, lie_mem⟩ =>
    ⟨mem, isSubalgebra_complexSpan_iff.2 closed, hodgeCocharacter_lie_mem_iff.2 lie_mem⟩⟩
theorem slice_periodDomain : D.periodDomain.slice U y = D.slice U y :=
  Set.ext fun _ => and_congr_right' hodgeCocharacter_sub_mem_iff
variable (D U) in
abbrev sliceDim : ℕ := D.periodDomain.sliceDim U
theorem IsNormalisedSubalgebra.sliceDim_eq (hU : D.IsNormalisedSubalgebra U y) :
    D.sliceDim U = Module.finrank ℂ ↥(U.complexSpan ⊓ D.pMinus y) :=
  (isNormalisedSubalgebra_periodDomain_iff.2 hU).sliceDim_eq
end PeriodDomain
instance : HasGlobalChart D.domain D.harishChandraCoord := D.periodDomain.hasGlobalChart
theorem analyticOnNhd_harishChandraCoord_comp (hy : y ∈ D.domain) (hβ : D.IsHolomorphicMap β s) :
    AnalyticOnNhd ℂ (D.harishChandraCoord y ∘ β) s :=
  (D.periodDomain.isHolomorphic_coord hy).analyticOnNhd_comp hβ
end HermitianDatum
namespace ChartedSet.IsHolomorphicMap
open HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {β : E → Fin n → ℝ} {s : Set E}
theorem cauchyRiemann (hβ : D.IsHolomorphicMap β s) (z : E) (hz : z ∈ s) (w : E) :
    fderiv ℝ β z (I • w) = -⁅β z, fderiv ℝ β z w⁆ := by
  have hx : β z ∈ D.domain := hβ.mapsTo hz
  obtain ⟨dZ, hZ⟩ := (hβ.analyticAt_coord z hz).differentiableAt
  set dβ := fderiv ℝ β z
  let μ := hodgeCocharacter ∘ β
  let f (v) := μ v - (μ z + D.harishChandraCoord (β z) (β v))
  let B := (mulVecBilin ℝ ℝ ∘ₗ (D.ad ℂ).restrictScalars ℝ).toContinuousBilinearMap
  have hμ : HasFDerivAt μ (hodgeCocharacter ∘L dβ) z :=
    hodgeCocharacter.hasFDerivAt.comp z (hβ.analyticOnNhd z hz).differentiableAt.hasFDerivAt
  have hf : HasFDerivAt f (hodgeCocharacter ∘L dβ - dZ.restrictScalars ℝ) z :=
    hμ.sub ((hZ.restrictScalars ℝ).const_add (μ z))
  have equation : ∀ᶠ v in 𝓝 z, f v = ⁅μ v, f v⁆ := (hβ.eventually_mem z hz).mono fun v hv =>
    (mem_pPlus.1 (hodgeCocharacter_sub_mem_pPlus hv hx)).symm
  have bracket := (B.hasFDerivAt_of_bilinear hμ hf).congr_of_eventuallyEq equation
  have zero : f z = 0 := by simp [f]
  have plus (w) : hodgeCocharacter (dβ w) - dZ w ∈ D.pPlus (β z) := by
    have leibniz : ⁅μ z, hodgeCocharacter (dβ w) - dZ w⁆ + ⁅hodgeCocharacter (dβ w), f z⁆ =
        hodgeCocharacter (dβ w) - dZ w := (have eqStep1 := bracket.unique hf; congr(($eqStep1) w))
    rw [zero, lie_zero, add_zero] at leibniz
    exact mem_pPlus.2 leibniz
  have difference :
      hodgeCocharacter (dβ (I • w)) - I • hodgeCocharacter (dβ w) ∈ D.pPlus (β z) := by
    simpa [smul_sub] using sub_mem (plus (I • w)) (Submodule.smul_mem _ I (plus w))
  ext i
  simpa [hodgeCocharacter_apply, ← D.ofReal_comp_lie] using
    (have eqStep1 := mem_pPlus_iff_lie.1 difference; congr((($eqStep1) i).re)).symm
theorem mulVec {m : ℕ} {D' : HermitianDatum m} {α : Matrix (Fin m) (Fin n) ℝ}
    (hβ : D.IsHolomorphicMap β s) (hα : D.IsMorphism D' α) :
    D'.IsHolomorphicMap (α.mulVec ∘ β) s :=
  hβ.linear_comp (α.mulVecLin.toContinuousLinearMap.analyticOnNhd _) hα.mapsTo
    (α.map ofReal).mulVecLin.toContinuousLinearMap fun _ hy _ hx =>
      hα.harishChandraCoord_mulVec hx hy
end ChartedSet.IsHolomorphicMap
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
export ChartedSet (isHolomorphicMap_const isHolomorphic_eval)
variable {n : ℕ} {D : HermitianDatum n} {x y : Fin n → ℝ}
theorem HermitianDatum.IsHolomorphic.comp_mulVec {m : ℕ} {D' : HermitianDatum m} {f : (Fin m → ℝ) → ℂ}
    {α : Matrix (Fin m) (Fin n) ℝ} (hf : D'.IsHolomorphic f) (hα : D.IsMorphism D' α) :
    D.IsHolomorphic (f ∘ α.mulVec) :=
  ⟨fun hβ => hf.analyticOnNhd_comp (hβ.mulVec hα)⟩
variable {U : Submodule ℚ (Fin n → ℚ)}
theorem HermitianDatum.IsNormalisedSubalgebra.nonempty_sliceChart (hU : D.IsNormalisedSubalgebra U y) :
    Nonempty (ChartedSet.Chart (D.slice U y) D.harishChandraCoord (D.sliceDim U)) := by
  rw [← slice_periodDomain]
  exact (isNormalisedSubalgebra_periodDomain_iff.2 hU).nonempty_sliceChart
namespace HermitianDatum.Chart
theorem exists_basis_eq (B : Matrix (Fin n) (Fin D.dim) ℂ) (injective : Function.Injective B.mulVec)
    (mem : ∀ j, B.col j ∈ D.pMinus D.base) : ∃ c : D.Chart, c.basis = B := by
  have spans : B.mulVecLin.range = D.pMinus D.base := Submodule.eq_of_le_of_finrank_eq
    (B.range_mulVecLin.trans_le (Submodule.span_le.2 (range_subset_iff.2 mem)))
    (by simp [B.mulVecLin.finrank_range_of_inj injective, finrank_pMinus base_mem_domain])
  let e := (LinearEquiv.ofInjective B.mulVecLin injective).trans
    (.ofEq _ _ (spans.trans (top_inf_eq _).symm))
  obtain ⟨c, -, coord_eq, -⟩ :=
    D.periodDomain.exists_chart_of_linear_section base_mem_domain (S := D.domain) (by simp) e
  exact ⟨⟨c, B, injective, spans, coord_eq _⟩, rfl⟩
def spectralNorm (c : D.Chart) : Seminorm ℂ (Fin D.dim → ℂ) :=
  (D.spectralNorm D.base).comp c.basis.mulVecLin
variable (D) in
theorem exists_spectralNorm_mem_Icc :
    ∃ c : D.Chart, ∀ v, c.spectralNorm v ∈ Icc ‖v‖ (D.dim * ‖v‖) := by
  let P := D.pMinus D.base
  obtain ⟨e, comparable⟩ := ((D.spectralNorm D.base).comp P.subtype).exists_linearEquiv_mem_Icc
    (fun Z zero => Subtype.ext (eq_zero_of_spectralNorm_eq_zero base_mem_domain Z.2 zero))
    (finrank_pMinus base_mem_domain)
  let B := (P.subtype ∘ₗ e.toLinearMap).toMatrix'
  have mulVec_eq (v) : B *ᵥ v = e v := LinearMap.toMatrix'_mulVec _ v
  obtain ⟨c, basis_eq⟩ := exists_basis_eq B (fun v w => by simp [mulVec_eq]) fun _ => (e _).2
  exact ⟨c, by simpa [spectralNorm, basis_eq, mulVec_eq] using! comparable⟩
variable (c : D.Chart) {v : Fin D.dim → ℂ}
theorem basis_mulVec_mem (v : Fin D.dim → ℂ) : c.basis *ᵥ v ∈ D.pMinus D.base :=
  c.range_basis.le ⟨v, rfl⟩
theorem projMinus_mul : D.projMinus D.base * c.basis = c.basis := ext_iff_mulVec.2 fun v => by
  simpa using (isProj_projMinus base_mem_domain).map_id _ (c.basis_mulVec_mem v)
theorem exists_leftInverse_basis :
    ∃ C : Matrix (Fin D.dim) (Fin n) ℂ, C * c.basis = 1 ∧ c.basis * C = D.projMinus D.base := by
  obtain ⟨C, eq : c.basis * C = D.projMinus D.base⟩ := exists_mul_eq_of_range_mulVecLin_le
    ((isProj_projMinus base_mem_domain).range.trans c.range_basis.symm).le
  exact ⟨C, ext_iff_mulVec.2 fun v =>
    c.injective (by simp [← Matrix.mul_assoc, eq, c.projMinus_mul]), eq⟩
theorem hodgeNormsComparable_base_iff (hx : x ∈ D.domain) {κ : ℝ} (hκ : 1 ≤ κ) :
    D.HodgeNormsComparable κ D.base x ↔ c.spectralNorm (c.coord x) ≤ (κ - 1) / (κ + 1) := by
  rw [hodgeNormsComparable_iff_spectralNorm_le hx base_mem_domain hκ,
    ← c.basis_mulVec_harishChandraCoord hx]
  rfl
theorem mem_target_iff : v ∈ c.target ↔ c.spectralNorm v < 1 := by
  have image : c.basis.mulVec '' c.target = D.harishChandraCoord D.base '' D.domain := by
    rw [← c.bijOn_coord.image_eq, image_image]
    exact image_congr fun _ => c.basis_mulVec_harishChandraCoord
  rw [← c.injective.mem_set_image, image, image_harishChandraCoord base_mem_domain]
  exact and_iff_right (c.basis_mulVec_mem v)
end HermitianDatum.Chart
variable (D) in
def HermitianDatum.fixedChart : D.Chart := (Chart.exists_spectralNorm_mem_Icc D).choose
theorem HermitianDatum.spectralNorm_fixedChart_le (v) : D.fixedChart.spectralNorm v ≤ D.dim * ‖v‖ :=
  ((Chart.exists_spectralNorm_mem_Icc D).choose_spec v).2
theorem HermitianDatum.norm_fixedChart_coord_le (hx : x ∈ D.domain) : ‖D.fixedChart.coord x‖ ≤ 1 :=
  ((Chart.exists_spectralNorm_mem_Icc D).choose_spec _).1.trans
    (D.fixedChart.mem_target_iff.1 (D.fixedChart.coord_mem hx)).le
theorem HermitianDatum.Chart.isBounded_target (c : D.Chart) : Bornology.IsBounded c.target := by
  let N := (D.rayleighQuotient D.base).toLinearMap ∘ₗ c.basis.mulVecLin
  have injective (v) (zero : N v = 0) : v = 0 := c.injective <| by
    simpa using eq_zero_of_spectralNorm_eq_zero base_mem_domain (c.basis_mulVec_mem v)
      (norm_eq_zero.2 zero)
  obtain ⟨K, -, hK⟩ := N.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 injective)
  exact (hK.isBounded_preimage (Metric.isBounded_ball (x := 0) (r := 1))).subset
    fun v hv => mem_preimage.2 (mem_ball_zero_iff.2 (c.mem_target_iff.1 hv))
def HermitianDatum.Chart.homeomorph (c : D.Chart) : D.domain ≃ₜ c.target where
  toFun y := ⟨c.coord y, c.coord_mem y.2⟩
  invFun v := ⟨c.point v, c.point_mem v.2⟩
  left_inv y := Subtype.ext (c.point_coord y.2)
  right_inv v := Subtype.ext (c.coord_point v.2)
  continuous_toFun := c.analyticOnNhd_coord.continuousOn.domRestrict.subtype_mk _
  continuous_invFun := c.isHolomorphicMap_point.continuousOn.domRestrict.subtype_mk _
theorem HermitianDatum.Chart.isOpenEmbedding_coord (c : D.Chart) : IsOpenEmbedding fun y : D.domain ↦ c.coord y :=
  c.isOpen_target.isOpenEmbedding_subtypeVal.comp c.homeomorph.isOpenEmbedding
instance HermitianDatum.instContractibleSpaceElemForallFinRealDomain : ContractibleSpace D.domain := by
  let c := D.fixedChart
  have := c.convex_target.contractibleSpace ⟨_, c.coord_mem D.base_mem_domain⟩
  exact c.homeomorph.contractibleSpace
open Metric
theorem ChartedSet.IsHolomorphicMap.schwarz_pick {β : ℂ → Fin n → ℝ}
    (hβ : D.IsHolomorphicMap β (ball 0 1)) {u : ℂ} (hu : u ∈ ball 0 1) :
    D.HodgeNormsComparable ((1 + ‖u‖) / (1 - ‖u‖)) (β 0) (β u) := by
  have pos : 0 < 1 - ‖u‖ := sub_pos.2 (mem_ball_zero_iff.1 hu)
  have centre_mem : β 0 ∈ D.domain := hβ.mapsTo (by simp)
  let f (w) := D.rayleighQuotient (β 0) (D.harishChandraCoord (β 0) (β w))
  have centre : f 0 = 0 := by simp [f]
  have analytic : AnalyticOnNhd ℂ (D.harishChandraCoord (β 0) ∘ β) (ball 0 1) :=
    analyticOnNhd_harishChandraCoord_comp centre_mem hβ
  have differentiable : DifferentiableOn ℂ f (ball 0 1) :=
    (D.rayleighQuotient (β 0)).differentiable.comp_differentiableOn analytic.differentiableOn
  have maps : MapsTo f (ball 0 1) (closedBall 0 1) := fun w hw => mem_closedBall_zero_iff.2
    (spectralNorm_harishChandraCoord_lt_one (hβ.mapsTo hw) centre_mem).le
  have one_le : 1 ≤ (1 + ‖u‖) / (1 - ‖u‖) := (one_le_div pos).2 (by linarith [norm_nonneg u])
  rw [hodgeNormsComparable_iff_spectralNorm_le (hβ.mapsTo hu) centre_mem one_le]
  calc ‖f u‖ ≤ ‖u‖ := norm_le_norm_of_mapsTo_ball differentiable maps centre (sub_pos.1 pos)
    _ = _ := by field
theorem ChartedSet.IsHolomorphicMap.hodgeNormsComparable_exp {β : ℂ → Fin n → ℝ}
    (hβ : D.IsHolomorphicMap β (ball 0 1)) {u : ℂ} (hu : u ∈ closedBall 0 2⁻¹) :
    D.HodgeNormsComparable ((1 + ‖u‖) ^ 4) (β 0) (β u) := by
  have le := mem_closedBall_zero_iff.1 hu
  refine (hβ.schwarz_pick (closedBall_subset_ball (by norm_num) hu)).mono ?_
  calc (1 + ‖u‖) / (1 - ‖u‖) ≤ 1 + 4 * ‖u‖ := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [norm_nonneg u]
    _ ≤ _ := mod_cast one_add_mul_le_pow (by linarith [norm_nonneg u]) 4
open Function.Periodic UpperHalfPlane in
theorem ChartedSet.IsHolomorphicMap.exists_extendsOverPuncture {y : ℍ → D.domain}
    (hy : D.IsHolomorphicMap ((↑) ∘ y ∘ ofComplex) upperHalfPlaneSet)
    (periodic : ∀ u, y ((1 : ℝ) +ᵥ u) = y u) : ∃ f, ExtendsOverPuncture f y := by
  let c := D.fixedChart
  let z (i u) := c.coord (y u) i
  let g (q i) := UpperHalfPlane.cuspFunction 1 (z i) q
  have period (i) : (z i ∘ ofComplex).Periodic (1 : ℝ) :=
    periodic_comp_ofComplex (by simp [z, periodic])
  have holomorphic :=
    differentiableOn_pi.1 (c.isHolomorphic_coord.analyticOnNhd_comp hy).differentiableOn
  have bounded (i) : IsBoundedAtImInfty (z i) := .of_bound' <| .of_forall fun u ↦ by
    simpa using (norm_le_pi_norm _ i).trans (norm_fixedChart_coord_le (y u).2)
  have hg : DifferentiableOn ℂ g (ball 0 1) := differentiableOn_pi.2 fun i ↦
    differentiableOn_cuspFunction_ball one_pos (period i) (mdifferentiable_iff.2 (holomorphic i))
      (bounded i)
  have eq (u : ℍ) : g (qParam 1 u) = c.coord (y u) :=
    funext fun i ↦ u.eq_cuspFunction one_ne_zero (period i)
  have maps : MapsTo g (ball 0 1) c.target := fun q hq ↦ by
    let N := D.rayleighQuotient D.base ∘L c.basis.mulVecLin.toContinuousLinearMap
    obtain ⟨r, inside : q ∈ ball 0 r, lt⟩ := exists_between (mem_ball.1 hq)
    have ne : r ≠ 0 := (pos_of_mem_ball inside).ne'
    obtain ⟨p, hp, largest⟩ := exists_mem_frontier_isMaxOn_norm isBounded_ball ⟨q, inside⟩
      ((N.differentiable.comp_differentiableOn hg).diffContOnCl_ball (closedBall_subset_ball lt))
    rw [frontier_ball _ ne] at hp
    obtain ⟨u, rfl⟩ := exists_qParam_eq one_pos (sphere_subset_ball lt hp) (ne_of_mem_sphere hp ne)
    rw [c.mem_target_iff]
    calc ‖N (g q)‖ ≤ ‖N (g (qParam 1 u))‖ := largest (subset_closure inside)
      _ < 1 := c.mem_target_iff.1 (by simpa only [eq u] using c.coord_mem (y u).2)
  let e := c.isOpenEmbedding_coord.toOpenPartialHomeomorph _
  have target : e.target = c.target := by simp [e, ← c.bijOn_coord.image_eq, image_eq_range]
  exact ⟨e.symm ∘ g, e.continuousOn_symm.comp hg.continuousOn (maps.mono_right target.ge),
    fun u ↦ (congrArg e.symm (eq u)).trans (e.left_inv trivial)⟩
end
end
end
