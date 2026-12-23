import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M078
import Conjectures.Erdos.MerelAllDimensions.M095
import Conjectures.Erdos.MerelAllDimensions.M105

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Hermitian.SpecialPoint.Basic
section
open Matrix Submodule
noncomputable section
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {F : Type} [Field F]
  {U : Submodule F (Fin n → F)} {A B : Matrix (Fin n) (Fin n) F}
variable (L A) in
abbrev polynomialsIn : Submodule F (Fin n → F) :=
  (Algebra.adjoin F {A}).toSubmodule.comap (L.ad F)
theorem self_mem_polynomialsIn (a : Fin n → F) : a ∈ L.polynomialsIn (L.ad F a) :=
  Algebra.self_mem_adjoin_singleton F _
theorem polynomialsIn_mono (mem : A ∈ Algebra.adjoin F {B}) :
    L.polynomialsIn A ≤ L.polynomialsIn B := fun _ ↦ (Algebra.adjoin_singleton_le mem ·)
theorem IsKilling.exists_forall_ad_mem_adjoin [CharZero F] [IsAlgClosed F] (hL : L.IsKilling)
    (commute : U ≤ U.centralizer)
    (semisimple : ∀ a ∈ U, Module.End.IsSemisimple (L.ad F a).mulVecLin) :
    ∃ ν, L.IsBoundedGrading (8 ^ n) ν ∧ (∃ a ∈ U, ν ∈ L.polynomialsIn (L.ad F a)) ∧
      U ≤ L.polynomialsIn (L.ad F ν) := by
  obtain ⟨a, ha, largest⟩ := L.exists_isMaxOn_minpolyDegree U
  have regular : L.IsRegularIn U a := ⟨ha, largest, semisimple a ha⟩
  obtain ⟨ν, graded, eq, -⟩ := hL.exists_isBoundedGrading regular.isSemisimple
  exact ⟨ν, graded, ⟨a, ha, eq.le (self_mem_polynomialsIn ν)⟩, fun z hz ↦
    eq.ge (regular.ad_mem_adjoin ⟨hz, commute ha z hz⟩)⟩
theorem polynomialsIn_le_centralizer {a} (ha : a ∈ U.centralizer) :
    L.polynomialsIn (L.ad F a) ≤ U.centralizer :=
  fun _ polynomial b hb ↦ kerAd_le_of_mem_adjoin polynomial (ha b hb)
theorem polynomialsIn_le_normalizer {a} (ha : a ∈ U.normalizer) :
    L.polynomialsIn (L.ad F a) ≤ U.normalizer :=
  fun _ polynomial ↦ mulVec_mem_of_mem_adjoin_singleton polynomial ha
theorem centralizer_eq_of_le {V} (contains : U ≤ V) (central : V ≤ U.centralizer.centralizer) :
    V.centralizer = U.centralizer :=
  (centralizer_antitone contains).antisymm (le_transporter_comm.1 central)
theorem centralizer_centralizer_centralizer :
    U.centralizer.centralizer.centralizer = U.centralizer :=
  centralizer_eq_of_le le_centralizer_centralizer le_rfl
end LieLattice
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {x y : Fin n → ℝ}
  {a : Fin n → ℚ} {σ : GrowthScale} {s : ℕ}
theorem HermitianDatum.exists_isMaxOn_mulVec_near (B : Matrix (Fin n) (Fin n) ℚ) (r : Fin n → ℝ) :
    ∃ c : Fin n → ℤ, IsMaxOn (minpolyDegree ∘ D.ad ℚ) B.mulVecLin.range (B *ᵥ (↑) ∘ c) ∧
      ‖r - (↑) ∘ c‖ ≤ n ^ 2 + 1 := by
  obtain ⟨_, ⟨x, rfl⟩, largest⟩ := D.exists_isMaxOn_minpolyDegree B.mulVecLin.range
  obtain ⟨k, k_le, large⟩ :=
    exists_grid_point_le_minpolyDegree (D.ad ℚ ∘ₗ B.mulVecLin) x fun j => ⌊r j⌋
  refine ⟨fun j ↦ ⌊r j⌋ + k j, isMaxOn_iff.2 fun b hb ↦ le_trans (largest hb) ?_,
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ ?_⟩
  · simpa [Function.comp_def] using large
  · have mem : (k j : ℝ) ∈ Set.Icc 0 (n ^ 2 : ℝ) := ⟨by positivity, mod_cast by simpa using k_le j⟩
    suffices |r j - (⌊r j⌋ + k j)| ≤ n ^ 2 + 1 by simpa
    grind [Int.floor_le (r j), Int.lt_floor_add_one (r j)]
theorem HermitianDatum.isSemisimple_ad_of_mem_stabilizer (hx : x ∈ D.domain) (fixes : a ∈ D.stabilizer x) :
    Module.End.IsSemisimple (D.ad ℚ a).mulVecLin := by
  rw [← isSemisimple_map_iff (Rat.castHom ℂ), D.map_ad]
  have fixed : D.cartanInvolution x *ᵥ (↑) ∘ a = (↑) ∘ a :=
    D.cartanInvolution_mulVec_of_lie_eq_zero (mem_stabilizer_iff.1 fixes)
  refine D.isSemisimple_ad_of_compactConj_eq (mem_periodPoints hx) (funext fun i ↦ ?_)
  simpa [LieLattice.compactConj, mulVec, dotProduct] using congr(($fixed i : ℂ))
variable (D) in
structure HermitianDatum.IsTorusAt (𝔷 : Submodule ℚ (Fin n → ℚ)) (x : Fin n → ℝ) : Prop where
  mem : x ∈ D.domain
  le_stabilizer : 𝔷 ≤ D.stabilizer x
  le_centralizer : 𝔷 ≤ 𝔷.centralizer
theorem HermitianDatum.ofReal_mem_centralizer (le : U ≤ D.stabilizer x) : (↑) ∘ x ∈ U.complexSpan.centralizer :=
  (D.centralizer_piBaseChange ℂ U).ge
    (ofReal_mem_piBaseChange_iff.2 (le_stabilizer_iff.1 le))
theorem HermitianDatum.isTorusAt_span (hx : x ∈ D.domain) (fixes : a ∈ D.stabilizer x) : D.IsTorusAt (ℚ ∙ a) x :=
  ⟨hx, by simpa, by simp [mem_centralizer_span_singleton_iff]⟩
theorem HermitianDatum.isTorusAt_of_mem_realSpan (hx : x ∈ D.domain) (commutative : U ≤ U.centralizer)
    (mem : x ∈ U.realSpan) : D.IsTorusAt U x :=
  ⟨hx, commutative.trans (centralizer_le_stabilizer mem), commutative⟩
namespace HermitianDatum.IsTorusAt
variable {𝔷 : Submodule ℚ (Fin n → ℚ)} (torus : D.IsTorusAt 𝔷 x)
include torus
theorem centralizer_centralizer : D.IsTorusAt 𝔷.centralizer.centralizer x :=
  ⟨torus.mem, centralizer_le_stabilizer (le_stabilizer_iff.1 torus.le_stabilizer),
    centralizer_antitone (centralizer_antitone torus.le_centralizer)⟩
theorem isNormalisedSubalgebra : D.IsNormalisedSubalgebra 𝔷 x :=
  isNormalisedSubalgebra_of_le_stabilizer torus.mem
    (torus.le_centralizer.trans centralizer_le_normalizer) torus.le_stabilizer
theorem lie_eq_zero {a b : Fin n → ℂ} (ha : a ∈ 𝔷.complexSpan) (hb : b ∈ 𝔷.complexSpan) :
    ⁅a, b⁆ = 0 :=
  D.lie_eq_zero_of_le_centralizer torus.le_centralizer ha hb
theorem isCartanIn (maximal : U ⊓ 𝔷.centralizer = 𝔷) : D.IsCartanIn U 𝔷 where
  inf_centralizer := maximal
  isSemisimple _ ha := isSemisimple_ad_of_mem_stabilizer torus.mem (torus.le_stabilizer ha)
theorem isSemisimple : ∀ a ∈ 𝔷.complexSpan, Module.End.IsSemisimple (D.ad ℂ a).mulVecLin :=
  (torus.isCartanIn (inf_of_le_left torus.le_centralizer)).piBaseChange.isSemisimple
theorem mem_realSpan (cartan : D.IsCartanIn U 𝔷) (mem : x ∈ U.realSpan) : x ∈ 𝔷.realSpan :=
  piBaseChange_mono cartan.inf_centralizer.le
    (piBaseChange_inf.ge ⟨mem, le_stabilizer_iff.1 torus.le_stabilizer⟩)
theorem exists_forall_ad_mem_adjoin : ∃ ν ∈ 𝔷.centralizer.centralizer.complexSpan,
    D.IsBoundedGrading (8 ^ n) ν ∧ 𝔷.complexSpan ≤ D.polynomialsIn (D.ad ℂ ν) ∧
      ∀ W : Submodule ℂ _, 𝔷.complexSpan ≤ W.normalizer ↔ ν ∈ W.normalizer := by
  obtain ⟨ν, graded, ⟨a, ha, polynomial⟩, generates⟩ :=
    D.isKilling.exists_forall_ad_mem_adjoin (fun _ ha _ ↦ torus.lie_eq_zero ha) torus.isSemisimple
  simp only [complexSpan, ← D.centralizer_piBaseChange]
  refine ⟨ν, D.polynomialsIn_le_centralizer (le_centralizer_centralizer ha) polynomial, graded,
    generates, fun W ↦ ⟨fun normal ↦ ?_, fun normal ↦ ?_⟩⟩
  · exact D.polynomialsIn_le_normalizer (normal ha) polynomial
  · exact generates.trans (D.polynomialsIn_le_normalizer normal)
end HermitianDatum.IsTorusAt
theorem LieLattice.IsRegularIn.isTorusAt (ha : D.IsRegularIn U a) (hx : x ∈ D.domain)
    (fixes : a ∈ D.stabilizer x) :
    D.IsTorusAt (U ⊓ (ℚ ∙ a).centralizer) x ∧ D.IsCartanIn U (U ⊓ (ℚ ∙ a).centralizer) := by
  have kernel : (ℚ ∙ a).centralizer = D.kerAd a :=
    Submodule.ext fun _ ↦ mem_centralizer_span_singleton_iff.trans lie_eq_zero_comm
  have eq : (U ⊓ D.kerAd a).centralizer = D.kerAd a := ha.centralizer_inf_kerAd
  have torus : D.IsTorusAt (U ⊓ D.kerAd a) x :=
    ⟨hx, le_transporter_comm.1 (le_trans fixes eq.ge), inf_le_right.trans eq.ge⟩
  exact kernel ▸ ⟨torus, torus.isCartanIn (by rw [eq])⟩
open Size in
theorem LieLattice.SizeLE.agree_isHom {m t : ℕ} {L : LieLattice n} {L' : LieLattice m}
    {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {Γ : Set (K × K')}
    {φ : Matrix (Fin n) (Fin m) K} {φ' : Matrix (Fin n) (Fin m) K'}
    (size : L.SizeLE (σ t)) (size' : L'.SizeLE (σ t))
    (same : ∀ i j, SameFraction σ Γ 0 (φ i j) (φ' i j)) :
    Agree σ Γ (t + 100) (L'.IsHom L φ ∧ Function.Injective φ.mulVec)
      (L'.IsHom L φ' ∧ Function.Injective φ'.mulVec) := by
  have ⟨dim_le, constants_le⟩ := size
  have ⟨dim_le', constants_le'⟩ := size'
  simp only [LieLattice.isHom_iff_forall_col, LieLattice.ad_eq_sum, Function.Injective]
  have cn (u : ℕ) : Fintype.card (Fin n) ≤ σ (t + u) := by
    rw [Fintype.card_fin]
    exact dim_le.trans (σ.mono (Nat.le_add_right _ _))
  have cm (u : ℕ) : Fintype.card (Fin m) ≤ σ (t + u) := by
    rw [Fintype.card_fin]
    exact dim_le'.trans (σ.mono (Nat.le_add_right _ _))
  apply Agree.and
  · simp only [← Matrix.ext_iff, Matrix.mul_apply, Matrix.sum_apply, Matrix.map_apply,
      Matrix.col_apply, Matrix.smul_apply, smul_eq_mul]
    refine Agree.forall_congr fun i => Agree.forall_congr fun a => Agree.forall_congr fun b => ?_
    apply Agree.eq (t := t + 98)
    · refine SameFraction.sum (t := t + 94) (by rw [Finset.card_univ]; exact cm 94) fun j => ?_
      apply SameFraction.mul (t := t + 93)
      · exact (same _ _).of_le (Nat.zero_le _)
      · exact SameFraction.intCast ((constants_le' _ _ _).trans (σ.mono (Nat.le_add_right _ _)))
    · refine SameFraction.sum (t := t + 94) (by rw [Finset.card_univ]; exact cn 94) fun j => ?_
      apply SameFraction.mul (t := t + 93)
      · refine SameFraction.sum (t := t + 89) (by rw [Finset.card_univ]; exact cn 89) fun l => ?_
        apply SameFraction.mul (t := t + 88)
        · exact (same _ _).of_le (Nat.zero_le _)
        · exact SameFraction.intCast ((constants_le _ _ _).trans (σ.mono (Nat.le_add_right _ _)))
      · exact (same _ _).of_le (Nat.zero_le _)
  · refine Agree.forall_vector (u := t + 89) (cm 89) fun H sub x x' hx => ?_
    refine Agree.forall_vector (u := t + 78) (cm 78) fun J sub' y y' hy => ?_
    apply Agree.imp
    · simp only [funext_iff, Matrix.mulVec, dotProduct]
      refine Agree.forall_congr fun i => ?_
      apply Agree.eq (t := t + 76)
      · refine SameFraction.sum (t := t + 72) (by rw [Finset.card_univ]; exact cm 72) fun j => ?_
        apply SameFraction.mul (t := t + 71)
        · exact (same _ _).mono (Set.Subset.trans sub sub') (Nat.zero_le _)
        · exact (hx _).mono sub' (Nat.zero_le _)
      · refine SameFraction.sum (t := t + 72) (by rw [Finset.card_univ]; exact cm 72) fun j => ?_
        apply SameFraction.mul (t := t + 71)
        · exact (same _ _).mono (Set.Subset.trans sub sub') (Nat.zero_le _)
        · exact (hy _).of_le (Nat.zero_le _)
    · intro _ _
      simp only [funext_iff]
      refine Agree.forall_congr fun i => ?_
      exact Agree.eq (t := t + 76) ((hx i).mono sub' (Nat.zero_le _)) ((hy i).of_le (Nat.zero_le _))
variable (D) in
structure HermitianDatum.IsSmallWithSpecialBasePoint (g : ℕ) : Prop where
  sizeLE : D.SizeLE g
  exists_torus : ∃ U : Submodule ℚ (Fin n → ℚ), U.SpanSizeLE g ∧ U ≤ U.centralizer ∧
    D.base ∈ U.realSpan
namespace HermitianDatum.IsSmallWithSpecialBasePoint
variable {g g' t : ℕ}
theorem mono (hD : D.IsSmallWithSpecialBasePoint g) (le : g ≤ g') :
    D.IsSmallWithSpecialBasePoint g' :=
  ⟨hD.sizeLE.mono le, hD.exists_torus.imp fun _ => .imp_left (·.mono le)⟩
theorem of_le (hD : D.IsSmallWithSpecialBasePoint (σ s)) (le : s ≤ t) :
    D.IsSmallWithSpecialBasePoint (σ t) :=
  hD.mono (σ.mono le)
theorem of_isHom (hD : D.IsSmallWithSpecialBasePoint (σ s)) (dim_le : n ≤ σ.dim s) {n'}
    {D' : HermitianDatum n'} (size : D'.toLieLattice.SizeLE (σ s)) {α : Matrix _ _ ℤ}
    (hα : D.IsHom D'.toLieLattice (α.map ((↑) : ℤ → ℚ))) (base_eq : D'.base = α.map (↑) *ᵥ D.base)
    (α_le : ∀ i j, (α i j).natAbs ≤ σ s) : D'.IsSmallWithSpecialBasePoint (σ (s + 2)) := by
  obtain ⟨U, spanned, commutative, mem⟩ := hD.exists_torus
  have norm_le : ‖D'.base‖ ≤ σ (s + 2) := by
    grw [base_eq, linfty_opNorm_mulVec, linfty_opNorm_le_card_mul (by positivity)
      fun i j ↦ Int.natAbs_le_iff_abs_cast_le.1 (α_le i j)]
    (focus have := (hD.sizeLE.norm_base_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity))
  let U' := U.map (α.map (↑)).mulVecLin
  have spanned' : U'.SpanSizeLE (σ (s + 2)) := spanned.map (by simpa) α_le
  have commutative' : U' ≤ U'.centralizer := (map_mono commutative).trans hα.map_centralizer_le
  have mem' : D'.base ∈ U'.realSpan :=
    (Submodule.realSpan_map _).ge ⟨_, mem, by simp [base_eq, Function.comp_def]⟩
  exact
    { sizeLE := ⟨size.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))), norm_le⟩
      exists_torus := ⟨U', spanned', commutative', mem'⟩ }
end HermitianDatum.IsSmallWithSpecialBasePoint
end
end
end

-- Lib.Hermitian.Slice.SpecialPoint
section
open Matrix Submodule
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {o y : Fin n → ℝ}
  {σ : GrowthScale} {s : ℕ}
theorem exists_mem_domainNormLE (size : D.SizeIn σ s) :
    (D.domainNormLE (σ (s + 9))).Nonempty := by
  obtain ⟨y, hy, critical⟩ : ∃ y ∈ D.domain, ∀ w, ⁅w, y⁆ ⬝ᵥ y = 0 := by
    simpa using D.exists_lie_dotProduct_eq_zero .one
  have perfect := D.isKilling.isUnit_killing ℝ
  have entry_le : ∀ i j, |(D.killing ℝ)⁻¹ i j| ≤ σ (s + 6) := size.abs_inv_killing_le
  let v := (D.killing ℝ)⁻¹ *ᵥ y
  have dual : D.killing ℝ *ᵥ v = y := by
    simp [v, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 perfect)]
  have null : ⁅y, v⁆ ⬝ᵥ D.killing ℝ *ᵥ ⁅y, v⁆ = 0 := by
    rw [← D.killing_assoc, dual, critical]
  have v_le := calc D.hodgeNormSq y v
    _ = y ⬝ᵥ (-(D.killing ℝ)⁻¹) *ᵥ y := by
      rw [D.hodgeNormSq_eq_two_mul_sub, null, dual]
      simp [v, neg_mulVec, dotProduct_comm]
    _ ≤ (n * ‖y‖) ^ 2 * σ (s + 6) := by
      simpa only [Fintype.card_fin] using dotProduct_mulVec_self_le (by simpa) (norm_le_pi_norm y)
    _ ≤ (n * ‖y‖ * σ (s + 6)) ^ 2 := by
      grw [mul_pow (n * ‖y‖), ← le_self_pow₀ (σ.one_le_cast _) two_ne_zero]
  have square := calc ‖y‖ ^ 2
    _ ≤ |v ⬝ᵥ D.killing ℝ *ᵥ y| := by
      grw [D.killing_comm, dual, pi_norm_sq_le_dotProduct, ← le_abs_self]
    _ ≤ n * ‖y‖ * σ (s + 6) * n := by
      grw [abs_killing_le_mul hy hy (by positivity) v_le, neg_killing_self_le hy]
    _ ≤ ‖y‖ * σ (s + 9) := by
      grw [← show (n * σ (s + 6) * n : ℝ) ≤ σ (s + 9) by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity))]
      exact le_of_eq (by ring)
  exact ⟨y, hy, by nlinarith [σ.cast_pos (s + 9)]⟩
namespace IsNormalisedSubalgebra
variable (hU : D.IsNormalisedSubalgebra U y)
include hU
theorem exists_mem_slice_lie_proj_eq_zero (ho : o ∈ D.domain) {a : Fin n → ℝ} {q r K : ℝ}
    (hK : 1 ≤ K) (hr : 0 < r) (large : r * (4 * n * K ^ 2 + 2) ≤ q)
    (near : D.hodgeNormSq o (q • o - a) ≤ r ^ 2) :
    ∃ z ∈ D.slice U y, (o = y → D.HodgeNormsComparable (1 + K⁻¹) z y) ∧
      ⁅z, D.proj U.realSpan *ᵥ a⁆ = 0 := by
  have gap : 4 * n * r * K ^ 2 < q - r := by linarith
  have pos : 0 < q - r := gap.trans_le' (by positivity)
  obtain ⟨z, hz, chain, critical⟩ := exists_killing_lie_eq_zero ho hr.le pos near isClosed_slice
    (fun _ ↦ And.left) (self_mem_slice (U := U) hU.mem)
  refine ⟨z, hz, ?close, ?commute⟩
  case commute =>
    have real := hU.nondegenerateOn_killing_realSpan
    have at_z := hU.of_mem_slice hz
    have perp (b) (hb : b ∈ U.realSpan) : b ⬝ᵥ D.killing ℝ *ᵥ ⁅z, a⁆ = 0 := critical b fun t ↦
      (slice_eq_of_mem hz).le (at_z.innerAut_mulVec_mem_slice (U.realSpan.smul_mem t hb))
    rw [← D.orthogonalProj_ad_comm at_z.ad_mem]
    exact real.orthogonalProj_eq_zero_iff.2 (mem_perp.2 perp)
  case close =>
    rintro rfl
    have rank : -(o ⬝ᵥ D.killing ℝ *ᵥ o) ≤ n := neg_killing_self_le ho
    have drop : o ⬝ᵥ D.killing ℝ *ᵥ o - o ⬝ᵥ D.killing ℝ *ᵥ z ≤ 2 * n * r / (q - r) := by
      rw [le_div_iff₀ pos]
      linarith [mul_le_mul_of_nonneg_left rank hr.le]
    refine (hodgeNormsComparable_of_killing_le hz.1 ho (by bound) ?_).symm
    calc _ ≤ 2 * n * r / (q - r) * (1 + 1) := by grw [drop, inv_le_one_of_one_le₀ hK]
      _ = 4 * n * r * K ^ 2 / (q - r) * K⁻¹ ^ 2 := by field
      _ ≤ _ := by grw [(div_le_one pos).2 gap.le, one_mul, add_sub_cancel_left]
theorem exists_isTorusAt (size : D.SizeIn σ s) (small : U.SpanSizeLE (σ s)) :
    ∃ x ∈ D.slice U y, (‖y‖ ≤ σ s → D.HodgeNormsComparable (1 + (σ s : ℝ)⁻¹) x y) ∧
      ∃ C, D.IsTorusAt C x ∧ D.IsCartanIn U C ∧ C.SpanSizeLE (σ (s + 56)) := by
  obtain ⟨o, ho, eq⟩ : ∃ o ∈ D.domainNormLE (σ (s + 9)), ‖y‖ ≤ σ s → o = y := by
    by_cases norm_le : ‖y‖ ≤ σ s
    · exact ⟨y, ⟨hU.mem, by (focus (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)⟩, fun _ ↦ rfl⟩
    · exact (exists_mem_domainNormLE size).imp fun o ho ↦ ⟨ho, (absurd · norm_le)⟩
  have dim_le := size.rank_le
  let B := (D.proj U).num
  let q : ℝ := σ (s + 30)
  obtain ⟨c, largest, c_near : ‖q • o - Int.cast ∘ c‖ ≤ n ^ 2 + 1⟩ :=
    D.exists_isMaxOn_mulVec_near (B.map (↑)) (q • o)
  have range := hU.nondegenerateOn_killing.range_num_orthogonalProj
  rw [range, ← intCast_comp_mulVec] at largest
  have near := calc D.hodgeNormSq o (q • o - (↑) ∘ c)
    _ ≤ σ (s + 19) * n * ‖q • o - Int.cast ∘ c‖ ^ 2 := by
      simpa using
        (isShortBasis_one_of_mem_domainNormLE (size.mono le_self_add) ho).hodgeNormSq_act_le _
    _ ≤ σ (s + 25) := by
      grw [c_near]
      (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible exact GrowthScale.one_le_cast _ _); exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity)
    _ ≤ σ (s + 25) ^ 2 := le_self_pow₀ (σ.one_le_cast _) two_ne_zero
  obtain ⟨x, hx, x_near, commute⟩ := hU.exists_mem_slice_lie_proj_eq_zero ho.1 (σ.one_le_cast s)
    (σ.cast_pos _) (by simp only [q]; (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact Nat.cast_nonneg _); positivity; (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; positivity)) near
  have fixes : (↑) ∘ (B *ᵥ c) ∈ D.stabilizer x := mem_stabilizer_iff.2 <| by
    show ⁅x, ((↑) ∘ (B *ᵥ c) : Fin n → ℝ)⁆ = 0
    rw [intCast_comp_mulVec, map_num_proj, smul_mulVec, lie_smul, commute, smul_zero]
  have regular : D.IsRegularIn U ((↑) ∘ (B *ᵥ c)) :=
    ⟨range.le ⟨_, (intCast_comp_mulVec B c).symm⟩, largest,
      isSemisimple_ad_of_mem_stabilizer hx.1 fixes⟩
  obtain ⟨torus, cartan⟩ := regular.isTorusAt hx.1 fixes
  have B_le : ∀ i j, (B i j).natAbs ≤ σ (s + 13) :=
    (D.den_le_and_num_proj_le_of_spanSizeLE size small).2
  have c_le (i) := calc (|c i| : ℝ)
    _ ≤ ‖(Int.cast ∘ c : Fin n → ℝ)‖ := norm_le_pi_norm (Int.cast ∘ c : Fin n → ℝ) i
    _ ≤ σ (s + 30) * σ (s + 9) + (n ^ 2 + 1 : ℝ) := by
      grw [norm_le_norm_add_norm_sub (q • o), c_near, norm_smul, ho.2, Real.norm_natCast]
    _ ≤ σ (s + 35) := by (focus (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible exact GrowthScale.one_le_cast _ _))
  have a_le (i) : ((B *ᵥ c) i).natAbs ≤ σ (s + 40) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply natAbs_le_iff_norm_le.2); simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible rw [Int.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
  have Z_small : (ℚ ∙ ((↑) ∘ (B *ᵥ c) : Fin n → ℚ)).centralizer.SpanSizeLE (σ (s + 50)) :=
    D.spanSizeLE_transporter (size.mono le_self_add)
      (spanSizeLE_span_singleton a_le) spanSizeLE_bot
  exact ⟨x, hx, x_near ∘ eq, _, torus, cartan, (small.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))).inf Z_small (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))⟩
theorem exists_isSmallWithSpecialBasePoint_near (size : D.SizeIn σ s)
    (small : U.SpanSizeLE (σ s)) (mem : y ∈ U.realSpan) (norm_le : ‖y‖ ≤ σ s) :
    ∃ x ∈ D.slice U y, ∃ near : D.HodgeNormsComparable (1 + (σ s : ℝ)⁻¹) x y,
      (D.recenter x near.mem).IsSmallWithSpecialBasePoint (σ (s + 56)) := by
  obtain ⟨x, hx, near_of_le, C, torus, maximal, spanned⟩ := hU.exists_isTorusAt size small
  have near : D.HodgeNormsComparable (1 + (σ s : ℝ)⁻¹) x y := near_of_le norm_le
  have x_le : ‖x‖ ≤ σ (s + 56) := by
    grw [near.symm.norm_right_le_mul_one_add_norm_left size, σ.inv_le_one]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible exact GrowthScale.one_le_cast _ _); positivity))
  have x_mem : x ∈ C.realSpan := torus.mem_realSpan maximal (by simpa using add_mem hx.2 mem)
  exact ⟨x, hx, near,
    { sizeLE := ⟨size.toSizeLE.mono (by (focus (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))), x_le⟩
      exists_torus := ⟨C, spanned, torus.le_centralizer, x_mem⟩ }⟩
theorem exists_mem_slice_isTorusAt :
    ∃ x ∈ D.slice U y, ∃ C, D.IsTorusAt C x ∧ D.IsCartanIn U C := by
  let σ := Size.𝒮
  obtain ⟨s, size, small : U.SpanSizeLE (σ s)⟩ :=
    ((D.eventually_sizeLE σ).and (U.eventually_spanSizeLE σ)).exists
  obtain ⟨x, hx, -, C, torus, maximal, -⟩ := hU.exists_isTorusAt size.sizeIn small
  exact ⟨x, hx, C, torus, maximal⟩
end IsNormalisedSubalgebra
theorem exists_isSmallWithSpecialBasePoint_recenter (hσ : σ.Absorbs id)
    (size : D.toLieLattice.SizeLE (σ s)) :
    ∃ y hy, (D.recenter y hy).IsSmallWithSpecialBasePoint (σ (s + 200)) := by
  replace size : D.SizeIn σ (s + 1) := size.sizeIn_succ hσ
  obtain ⟨z, hz, norm_le⟩ := exists_mem_domainNormLE size
  obtain ⟨y, -, near, pointed⟩ :=
    (isNormalisedSubalgebra_top hz).exists_isSmallWithSpecialBasePoint_near (size.mono le_self_add)
    Submodule.spanSizeLE_top (by simp) norm_le
  exact ⟨y, near.mem, pointed.of_le (by omega)⟩
end HermitianDatum
end

-- Lib.Lie.TorusNorm.Basic
section
open Matrix Submodule
noncomputable section
variable {n : ℕ} {F : Type} [Field F]
def LieLattice.torusNorm (L : LieLattice n) [NumberField F] (h : Fin n → F) (u : Fˣ) :
    GL (Fin n) ℚ :=
  Function.invFun (·.map (Rat.castHom ℂ))
    (Finset.univ.toList.map fun φ : F →+* ℂ ↦ L.gradingCocharacter (φ ∘ h) (u.map φ)).prod
namespace HermitianDatum
variable {D : HermitianDatum n} {𝔷 : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℝ} {h : Fin n → F}
theorem comp_mem_cocharacters_iff [CharZero F] (φ : F →+* ℂ) :
    φ ∘ h ∈ D.cocharacters 𝔷.complexSpan ↔ h ∈ D.cocharacters (𝔷.piBaseChange F) :=
  and_congr (ringHom_comp_mem_piBaseChange_iff φ) (D.isGradingElement_comp_iff φ)
namespace IsTorusAt
theorem lie_comp_comp [CharZero F] (torus : D.IsTorusAt 𝔷 x) (mem : h ∈ 𝔷.piBaseChange F)
    (φ ψ : F →+* ℂ) : ⁅φ ∘ h, ψ ∘ h⁆ = 0 :=
  torus.lie_eq_zero ((ringHom_comp_mem_piBaseChange_iff φ).2 mem)
    ((ringHom_comp_mem_piBaseChange_iff ψ).2 mem)
variable [NumberField F] (torus : D.IsTorusAt 𝔷 x) (hh : h ∈ D.cocharacters (𝔷.piBaseChange F))
  (u : Fˣ)
include torus hh
theorem torusNorm_induction {M : Type} [CommMonoid M] {r : GL (Fin n) ℂ → M → Prop}
    {m : (F →+* ℂ) → M} (one : r 1 1) (mul : ∀ ⦃φ : F →+* ℂ⦄ ⦃g a⦄, r g a →
      r (D.gradingCocharacter (φ ∘ h) (u.map φ) * g) (m φ * a)) :
    r ((D.torusNorm h u).map (Rat.castHom ℂ)) (∏ φ, m φ) := by
  let f (φ : F →+* ℂ) := D.gradingCocharacter (φ ∘ h) (u.map φ)
  have commute (φ ψ) : Commute (f φ) (f ψ) := .units_of_val <|
    (hh.2.comp ψ).commute_gradingCocharacter <| .symm <| (hh.2.comp φ).commute_gradingCocharacter <|
      D.commute_ad_of_lie_eq_zero (torus.lie_comp_comp hh.1 ψ φ)
  let N := (Finset.univ.toList.map f).prod
  have fixed (σ : ℂ ≃+* ℂ) : N.map σ.toRingHom = N := by
    let e : Equiv.Perm (F →+* ℂ) := .ofBijective σ.toRingHom.comp <|
      Finite.injective_iff_bijective.1 fun _ _ ↦ (RingHom.cancel_left σ.injective).1
    have permutes : GeneralLinearGroup.map σ.toRingHom ∘ f = f ∘ e :=
      funext fun φ ↦ (hh.2.comp φ).map_gradingCocharacter ..
    have reorder : (Finset.univ.toList.map e).Perm Finset.univ.toList := by
      simp [← Multiset.coe_eq_coe, ← Multiset.map_coe]
    rw [map_list_prod, List.map_map, permutes, ← List.map_map]
    exact (reorder.map f).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall commute))
  have rational : ∃ α : GL (Fin n) ℚ, α.map (Rat.castHom ℂ) = N :=
    N.exists_map_eq_of_forall_mem_range _ fun i j ↦
      Complex.mem_range_of_forall_ringEquiv_eq _ fun σ _ ↦ (have eqStep1 := fixed σ; congr(($eqStep1) i j))
  rw [show (D.torusNorm h u).map _ = N from Function.invFun_eq rational, ← Finset.prod_map_toList]
  exact List.prod_hom_rel _ one mul
theorem torusNorm_mulVec {v} {m : (F →+* ℂ) → ℤ}
    (degree : ∀ φ : F →+* ℂ, v ∈ D.degreePart (φ ∘ h) (m φ)) :
    (D.torusNorm h u).1.map (↑) *ᵥ v = (∏ φ, φ u.1 ^ m φ) • v := by
  have factor (φ : F →+* ℂ) : (D.gradingCocharacter (φ ∘ h) (u.map φ)).1 *ᵥ v = φ u ^ m φ • v :=
    D.gradingCocharacter_mulVec (hh.2.comp φ) (degree φ)
  exact torus.torusNorm_induction hh u (r := fun g c ↦ g.1 *ᵥ v = c • v) (by simp)
    fun φ g c eq ↦ by simp [← mulVec_mulVec, eq, mulVec_smul, factor, smul_smul, mul_comm]
theorem torusNorm_mul_eq_mul_conjDiagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix (Fin n) ι ℂ} {P : GL ι ℂ} {w : ι → (F →+* ℂ) → ℤ}
    (acts : ∀ φ : F →+* ℂ, D.ad ℂ (φ ∘ h) * B = B * conjDiagonal P (w · φ)) :
    (D.torusNorm h u).1.map ((↑) : ℚ → ℂ) * B = B * conjDiagonal P fun j ↦ ∏ φ, φ u.1 ^ w j φ :=
  mul_eq_mul_conjDiagonal_iff.2 fun j ↦ torus.torusNorm_mulVec hh u fun φ ↦
    D.mem_degreePart.2 (mul_eq_mul_conjDiagonal_iff.1 (acts φ) j)
theorem torusNorm_eq_conjDiagonal {P : GL (Fin n) ℂ} {w : Fin n → (F →+* ℂ) → ℤ}
    (diagonal : ∀ φ : F →+* ℂ, D.ad ℂ (φ ∘ h) = conjDiagonal P (w · φ)) :
    (D.torusNorm h u).1.map (↑) = conjDiagonal P fun i ↦ ∏ φ, φ u.1 ^ w i φ := by
  simpa using torus.torusNorm_mul_eq_mul_conjDiagonal hh u (B := 1) (P := P) (w := w) (by simpa)
end IsTorusAt
end HermitianDatum
end
end

-- Lib.Hermitian.SpecialPoint.Cocharacter
section
open Matrix Complex
open scoped ComplexOrder
noncomputable section
namespace HermitianDatum
open LieLattice
variable {n : ℕ} {D : HermitianDatum n}
abbrev hodgeConjugates (y : Fin n → ℝ) : Set (Fin n → ℂ) :=
  Set.range fun φ : ℂ ≃+* ℂ => φ ∘ hodgeCocharacter y
theorem isBoundedGrading_hodgeCocharacter {y : Fin n → ℝ} (hy : y ∈ D.domain) :
    D.IsBoundedGrading 1 (hodgeCocharacter y) :=
  isBoundedGrading_one_iff.2 (ad_hodgeCocharacter_pow_three (D.mem_periodPoints hy))
theorem isBoundedGrading_comp_hodgeCocharacter {y : Fin n → ℝ} (hy : y ∈ D.domain) (φ : ℂ ≃+* ℂ) :
    D.IsBoundedGrading 1 (φ ∘ hodgeCocharacter y) :=
  (isBoundedGrading_hodgeCocharacter hy).comp φ.toRingHom
theorem comp_hodgeCocharacter_mulVec {m : ℕ} (φ : ℂ ≃+* ℂ) (A : Matrix (Fin m) (Fin n) ℚ)
    (y : Fin n → ℝ) :
    φ ∘ hodgeCocharacter (A.map (↑) *ᵥ y) = A.map (↑) *ᵥ φ ∘ hodgeCocharacter y := by
  ext
  simp [hodgeCocharacter_apply, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
end HermitianDatum
end
end

-- New.WittVanishing.DigitHeight.FarPencilLaw
section
open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace
noncomputable section
theorem CatZeroCone.norm_sq_sub_norm_sq_le {X : Type*} [CatZeroCone X] (x y : X) :
    ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ 2 * ‖x‖ * dist y x := by
  have le : ‖x‖ ≤ dist y x + ‖y‖ := dist_triangle_left ..
  nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - ‖y‖)]
open DigitHeight
namespace FiltrationCone
variable {F : Type} [Field F] [NumberField F] {t : 𝓞 F} {K Q a R : ℕ} {A : FiltrationCone F}
  {Λ : ℝ≥0} (far : HasDominantDenominator t Q) {z : Option (Fin K) → A}
variable (t Q z) in
abbrev farFibre : A := (hnFiltration (negMarkedPoints F K) z).fibre ((t : F) / Q : F)
variable (t Q a z) in
def farTerms : ℝ :=
  ∑ v, (A.divisorPairing (markedPointModulus t Q a v)).pair (farFibre t Q z) (z v) -
    ∑ v, (A.divisorPairing a).pair (z v) (z none) - Real.log Q * ‖farFibre t Q z‖ ^ 2
variable (dvd : ∃ m : ℕ, a ∣ Q ^ m)
include far dvd
theorem lipschitzHeight_farFibre_le_of_isDefinableApproximation {Z : _ → ℕ → A.M.Filtration}
    {c : _ → ℝ} (approx : ∀ v, IsDefinableApproximation R (z v) (Z v))
    (low : ∀ v, ∀ᶠ k in hyperfilter ℕ, A.height (Z v k) / k.factorial ^ 2 ≤ c v) :
    lipschitzHeight Λ (farFibre t Q z) ≤
      ∑ v, c v + (farTerms t Q a z + 47 * (K + 1) ^ 4 * R ^ 2) := by
  let W (k) := (harderNarasimhanFiltration (negMarkedPoints F K) (Z · k)).fibre ((t : F) / Q : F)
  have fibres : IsDefinableApproximation _ (farFibre t Q z) W :=
    .fibre_hnFiltration far.notMem_range_negMarkedPoints approx
  let φ (k) := ∑ v, (A.pairing (markedPointModulus t Q a v)).pair (W k) (Z v k) -
    ∑ v, (A.pairing a).pair (Z v k) (Z none k) - Real.log Q * ‖W k‖ ^ 2
  set e : ℝ := 47 * (K + 1) ^ 4 * R ^ 2
  have law (k) : A.height (W k) ≤ ∑ v, A.height (Z v k) + (φ k + e * k.factorial ^ 2) := by
    let ρ : ℕ := ∑ _ : Option (Fin K), k.factorial * R
    have error : (47 * ρ ^ 2 * (K + 1) ^ 2 : ℝ) = e * k.factorial ^ 2 := by
      simp [ρ, e, -Fintype.sum_option]
      ring
    have finite_law := A.height_fibre_harderNarasimhanFiltration_le far
      (approx · |>.hasIntegerJumps k) (approx · |>.stepsIn k) dvd
    rw [sum_sub_distrib, error] at finite_law
    unfold φ
    linarith
  have terms : Tendsto (fun k => φ k / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (farTerms t Q a z)) := by
    simp only [φ, farTerms, sub_div, sum_div, mul_div_assoc]
    refine .sub (.sub (tendsto_finsetSum _ fun v _ => ?nodes)
      (tendsto_finsetSum _ fun v _ => ?data)) (.const_mul _ ?norm)
    case nodes => exact fibres.tendsto_pair _ (approx v).represents
    case data => exact (approx v).tendsto_pair _ (approx none).represents
    case norm => exact fibres.tendsto_norm_sq
  have limit : Tendsto (fun k => (φ k + e * k.factorial ^ 2) / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (farTerms t Q a z + e)) := by
    simpa [add_div, NeZero.ne] using terms.add_const e
  simpa using fibres.lipschitzHeight_le_sum_add (T := 0) low law limit
theorem farTerms_sub_le {p : Option (Fin K) → A} {r : ℝ} (z_le : ∑ v, ‖z v‖ ≤ r)
    (p_le : ∑ v, ‖p v‖ ≤ r) :
    farTerms t Q a p - farTerms t Q a z ≤
      6 * ((Real.log a + Real.log Q + K) * r) * ∑ v, dist (p v) (z v) := by
  set w := farFibre t Q z
  set w' := farFibre t Q p
  set D := ∑ v, dist (p v) (z v)
  have near : dist w' w ≤ D := dist_fibre_hnFiltration_le ..
  have w_le : ‖w‖ ≤ r := (norm_fibre_hnFiltration_le ..).trans z_le
  have r_nonneg : 0 ≤ r := (norm_nonneg w).trans w_le
  set l := Real.log a + Real.log Q + K
  let u : Option (Fin K) → _ := markedPointModulus t Q a
  have weight : ∀ v, normalizedLogAbsNorm (u v : F) ≤ l
    | none => by simp [u, l, normalizedLogAbsNorm_mul, (far.pos_of_dvd dvd).ne', far.pos.ne']
    | some j => (far.normalizedLogAbsNorm_mem_Icc j).2.trans (by simp [l, Real.log_natCast_nonneg])
  have a_le : normalizedLogAbsNorm ((a : 𝓞 F) : F) ≤ l := by
    simpa [l, add_assoc] using by positivity
  have Q_le : Real.log Q ≤ l := by simpa [l, add_right_comm] using by positivity
  let b (c) := (A.divisorPairing c).pair
  have vary {c : 𝓞 F} (le : normalizedLogAbsNorm (c : F) ≤ l) (y y' x x') :
      b c y x - b c y' x' ≤ l * (‖x‖ * dist y y' + ‖y'‖ * dist x x') := by
    grw [le_abs_self (_ - _), BusemannPairing.abs_pair_sub_le, ← le]
    · exact le_of_eq (by ring)
    · positivity [norm_nonneg x, norm_nonneg y']
  have nodes : ∑ v, (b (u v) w' (p v) - b (u v) w (z v)) ≤ l * (r * D + r * D) := by
    grw [vary (weight _), ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, p_le, near, w_le]
  have data : ∑ v, (b a (z v) (z none) - b a (p v) (p none)) ≤ l * (r * D + r * D) := by
    have infty : dist (p none) (z none) ≤ D := single_le_sum (fun _ _ => dist_nonneg) (mem_univ _)
    have short : ‖z none‖ ≤ r :=
      (single_le_sum (fun v _ => norm_nonneg (z v)) (mem_univ _)).trans z_le
    grw [vary a_le]
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, dist_comm (z _)]
    grw [short, p_le, infty]
  have norms : Real.log Q * (‖w‖ ^ 2 - ‖w'‖ ^ 2) ≤ l * (2 * r * D) := by
    grw [norm_sq_sub_norm_sq_le, w_le, near, Q_le]
  rw [farTerms, farTerms]
  rw [sum_sub_distrib] at nodes data
  linear_combination nodes + data + norms
theorem lipschitzHeight_farFibre_le {G : ℝ≥0} (short : ∀ v, ‖z v‖ ≤ R)
    (le : 6 * ((Real.log a + Real.log Q + K) * ((K + 1) * R)) ≤ G) :
    lipschitzHeight Λ (farFibre t Q z) ≤ ∑ v, lipschitzHeight (Λ + G) (z v) +
      (farTerms t Q a z + (47 * (K + 1) ^ 4 * R ^ 2 +
        (Λ + G) * ∑ v, dist (z v) ((z v).truncate R))) := by
  refine le_sum_lipschitzHeight_add fun ξ c mem _ => ?_
  set e : ℝ := 47 * (K + 1) ^ 4 * R ^ 2
  let Φ : (Option (Fin K) → A) → ℝ := farTerms t Q a
  let p (v) := (ξ v).truncate R
  let D := ∑ v, dist (p v) (z v)
  set ε := ∑ v, dist (z v) ((z v).truncate R)
  choose _ w approx low using mem
  have near (δ) (pos : δ > 0) : lipschitzHeight Λ (farFibre t Q p) ≤ ∑ v, (c v + δ) + (Φ p + e) :=
    lipschitzHeight_farFibre_le_of_isDefinableApproximation far dvd (approx · |>.truncate R)
      fun v => (approx v).eventually_height_truncate_le R (by simpa) (low v)
  have law : lipschitzHeight Λ (farFibre t Q p) ≤ ∑ v, c v + (Φ p + e) := by
    simpa only [add_zero] using le_apply_zero near
  have total {y : _ → A} (le : ∀ v : Option (Fin K), ‖y v‖ ≤ R) : ∑ v, ‖y v‖ ≤ (K + 1) * R := by
    grw [le]
    simp
  have terms_back : Φ p - Φ z ≤ G * D := by
    grw [farTerms_sub_le far dvd (total short) (total fun v => norm_truncate_le (ξ v) R), le]
  have height_back : lipschitzHeight Λ (farFibre t Q z) ≤
      lipschitzHeight Λ (farFibre t Q p) + Λ * D := by
    grw [lipschitzHeight_le_add_dist, dist_comm, dist_fibre_hnFiltration_le]
  have D_le : D ≤ ∑ v, dist (ξ v) (z v) + ε := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    grw [dist_triangle_right _ _ ((z v).truncate R), dist_truncate_le]
  rw [sum_add_distrib, ← mul_sum, NNReal.coe_add]
  linear_combination height_back + law + terms_back + (Λ + G) * D_le
end FiltrationCone
end
end

-- New.WittVanishing.FractionHeight.OneStep
section
open NumberField Discrete CatZeroCone Finset ParabolicBundle FiltrationCone Subring
  ModP SpectralMeasure DigitHeight.DigitWeight
open scoped NNReal RealInnerProductSpace
noncomputable section
theorem CatZeroCone.BusemannPairing.defect_sub_defect_le {X : Type*} [CatZeroCone X] {ν : ℝ}
    (P : BusemannPairing X ν) (y y' x : X) :
    P.defect y x - P.defect y' x ≤ ν * (‖y‖ + ‖x‖) * dist y y' := by
  have weight_nonneg := P.weight_nonneg
  unfold defect
  rw [dist_comm]
  linear_combination ν / 2 * norm_sq_sub_norm_sq_le y y' + P.pair_sub_pair_le_mul_dist_left y' y x
namespace DigitHeight.HeightScales
variable {F σ : Type} [Field F] [NumberField F] [Fintype σ] {n : ℕ} {S : HeightScales F n}
  {t : 𝓞 F} {c : ℝ≥0} {Q a : ℕ} {E : 𝓞 F → S.DigitUniformTuple σ} {A C : σ → DigitWeight n}
  {ω y : S.toFiltrationCone}
variable (c a ω y) in
def htSubExcess : ℝ := lipschitzHeight (c * S.Λ) y - (S.divisorPairing a).excess y ω
theorem htSubExcess_le_θ (low : HasNegligibleHeight y) (le : c ≤ S.U ^ 13) :
    htSubExcess c a ω y ≤ S.θ :=
  calc _ ≤ lipschitzHeight (c * S.Λ) y :=
        sub_le_self _ (sub_nonneg.2 (BusemannPairing.inner_le ..))
    _ ≤ (S.U ^ 13 : ℝ≥0) * S.ht y :=
        lipschitzHeight_le_mul (S.scales.le_monomial (x := 1) (y := S.U ^ 13)) (by grw [le])
    _ ≤ S.θ := by
        grw [low.ht_le]
        exact S.scales.le_monomial (x := S.U ^ 13 * _)
theorem neg_θ_le_htSubExcess (log_le : Real.log a ≤ S.U * S.J) (low : HasNegligibleHeight ω)
    (one_le : 1 ≤ c) (short : ‖y‖ ≤ S.U ^ 3) : -S.θ ≤ htSubExcess c a ω y := by
  have lipschitz : S.U ^ 4 * S.J ≤ (c * S.Λ : ℝ≥0) := by
    grw [← one_le, one_mul]
    exact S.scales.le_monomial
  have J_pos := S.J_pos
  rw [htSubExcess, neg_le_sub_iff_le_add]
  calc _ ≤ lipschitzHeight (c * S.Λ) y + S.J / S.U ^ 11 * ‖y‖ := low.excess_le (by simpa) lipschitz
    _ ≤ lipschitzHeight (c * S.Λ) y + S.J / S.U ^ 11 * S.U ^ 3 := by grw [short]
    _ ≤ _ := add_le_add_right S.scales.le_monomial _
theorem htSubExcess_le_add {s x : S.toFiltrationCone} (le : Real.log a * ‖ω‖ ≤ S.Λ)
    (product : ⟪s, ω⟫ ≤ ⟪x, ω⟫ + ⟪y, ω⟫) : htSubExcess 3 a ω s ≤
      htSubExcess 5 a ω x + htSubExcess 5 a ω y + 4 * S.Λ * dist s ((ConeAdd.coneAdd x y)) := by
  let P := S.divisorPairing a
  have moved : IsLocalSum S.Λ (P.pair · ω) := isLocalSum_divisorPairing (by simpa)
  have split := calc lipschitzHeight (3 * S.Λ) s - P.pair s ω
    _ ≤ lipschitzHeight (3 * S.Λ) ((ConeAdd.coneAdd x y)) - P.pair ((ConeAdd.coneAdd x y)) ω + 4 * S.Λ * dist s ((ConeAdd.coneAdd x y)) := by
        grw [lipschitzHeight_le_add_dist (y := (ConeAdd.coneAdd x y)),
          moved.lipschitzWith.le_add_mul ((ConeAdd.coneAdd x y)) s, dist_comm ((ConeAdd.coneAdd x y))]
        push_cast
        linarith
    _ ≤ lipschitzHeight (5 * S.Λ) x - P.pair x ω + (lipschitzHeight (5 * S.Λ) y - P.pair y ω) +
          4 * S.Λ * dist s ((ConeAdd.coneAdd x y)) := by
        grw [moved.lipschitzHeight_coneAdd_sub_le, show 3 * S.Λ + 2 * S.Λ = 5 * S.Λ by ring]
  unfold htSubExcess BusemannPairing.excess
  linear_combination split + mul_le_mul_of_nonneg_left product P.weight_nonneg
variable (Q ω) in
def markedPointWeights (ζ : 𝓞 F → S.toFiltrationCone) (v : Option (Fin (HeightScales.U S ^ 38))) : S.toFiltrationCone :=
  v.elim ω fun i => ζ (Q * -(i + 1))
theorem farFibre_eq_coneAdd (far : HasDominantDenominator t Q) {κ : Type} [Fintype κ]
    {P : PolynomialCoords κ} {W : SampleSpace → κ → 𝓞 F} {a b : κ → DigitWeight n}
    {ζ : 𝓞 F → S.toFiltrationCone} (eq : ∀ s : 𝓞 F, S.digitPoint (a ·) (P.chart s ∘ W) = ζ s)
    (full : ∀ s : 𝓞 F, S.HasFullNorm (a ·) (P.chart s ∘ W))
    (ha : P.IsInterlacedWithSmallGaps (a ·)) (hb : P.IsDegreeBalancedBy (a ·) (b ·))
    (absorbs : S.AbsorbsTranslation (b ·) W (S.reduce ω))
    (product : ⟪ζ t, ω⟫ ≤ profileInner (a ·) (b ·)) :
    farFibre t Q (markedPointWeights Q ω ζ) = (ConeAdd.coneAdd ω (((HeightScales.U S ^ 38) : ℝ≥0) • ζ t)) := by
  classical
  obtain rfl := funext eq
  have ne : (Q : F) ≠ 0 := mod_cast far.pos.ne'
  let γ : GL (Fin 2) F := .mkOfDetNeZero !![Q, 0; 0, 1] (by simpa using ne)
  let ν : Option (Fin (HeightScales.U S ^ 38)) ↪ OnePoint F :=
    (negMarkedPoints F _).trans ⟨(γ • ·), MulAction.injective γ⟩
  let node (i : Fin (HeightScales.U S ^ 38)) : 𝓞 F := Q * -(i + 1)
  have integral (v) : ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F) := by
    cases v <;>
      simp [ν, γ, node, negMarkedPoints_apply, OnePoint.smul_infty_eq_ite,
        OnePoint.smul_some_eq_ite]
  have moved : γ • (((t : F) / Q : F) : OnePoint F) = (t : F) := by
    simp [γ, OnePoint.smul_some_eq_ite, mul_div_cancel₀, ne]
  have off : ↑(t : F) ∉ Set.range ν := fun ⟨v, eq⟩ =>
    far.notMem_range_negMarkedPoints ⟨v, MulAction.injective γ (eq.trans moved.symm)⟩
  rw [farFibre, fibre_hnFiltration_mobius ν _ _ γ fun _ => rfl, moved]
  exact (fibre_hnFiltration_eq_coneAdd full ha hb (isCompactlySupported b) absorbs
    product integral off).trans (by simp)
variable (t Q E A C ω) in
structure IsInterpolable : Prop extends HasNegligibleHeight ω where
  far : HasDominantDenominator t Q
  log_le : Real.log Q ≤ S.U * S.J
  point_eq s : (E s).point C = ω
  isModerate : S.IsModerate A
  isModerate_flag : S.IsModerate C
  farFibre_eq : farFibre t Q (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) = (ConeAdd.coneAdd ω (((HeightScales.U S ^ 38) : ℝ≥0) • (DigitUniformTuple.point (E t) A)))
namespace IsInterpolable
variable (h : IsInterpolable t Q E A C ω)
include h
theorem norm_point_le (s) : ‖(DigitUniformTuple.point (E s) A)‖ ≤ S.U ^ 2 := (E s).norm_point_le h.isModerate
theorem point_add_smul (s) : (E s).point (A + c • C) = (ConeAdd.coneAdd (DigitUniformTuple.point (E s) A) (c • ω)) := by
  rw [DigitUniformTuple.point_add, DigitUniformTuple.point_smul, h.point_eq]
theorem inner_farFibre : ⟪farFibre t Q (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)), ω⟫ = ∑ v, ⟪(markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v, ω⟫ := by
  have same (s) : ⟪ω, (DigitUniformTuple.point (E s) A)⟫ = profileInner (C ·) (A ·) := by rw [← (E s).inner_point, h.point_eq]
  simp [h.farFibre_eq, markedPointWeights, inner_comm _ ω, inner_self_coneAdd,
    CatZeroCone.inner_smul_right, same, inner_self]
theorem add_smul (moderate : S.IsModerate (A + c • C)) : IsInterpolable t Q E (A + c • C) C ω := by
  refine { h with isModerate := moderate, farFibre_eq := ?_ }
  let τ (v : Option (Fin (HeightScales.U S ^ 38))) := v.elim 0 fun _ => c
  have data : ∀ v, markedPointWeights Q ω (E · |>.point (A + c • C)) v = (ConeAdd.coneAdd ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) (τ v • ω))
    | none => by simp [τ, markedPointWeights]
    | some _ => h.point_add_smul ..
  calc _ = farFibre t Q fun v => (ConeAdd.coneAdd ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) (τ v • ω)) := by rw [funext data]
    _ = (ConeAdd.coneAdd (farFibre t Q (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A))) ((∑ v, τ v) • ω)) :=
        fibre_hnFiltration_coneAdd_smul_of_inner_le _ _ h.inner_farFibre.le τ
    _ = (E t).point (C + ((HeightScales.U S ^ 38) : ℝ≥0) • A + ((HeightScales.U S ^ 38) * c) • C) := by
        simp [τ, h.farFibre_eq, (E t).point_add, (E t).point_smul, h.point_eq]
    _ = _ := by rw [add_assoc, mul_smul, ← smul_add, (E t).point_add, (E t).point_smul, h.point_eq]
theorem norm_point_add_le : ‖(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C))‖ ≤ S.U ^ 3 := by
  grw [h.point_add_smul, norm_coneAdd_le, CatZeroCone.norm_smul, h.norm_le, h.norm_point_le]
  exact S.scales.le_monomial (x := S.U ^ 2 + ((HeightScales.U S ^ 38) : ℝ)⁻¹ * S.U ^ 2)
theorem sum_pair_add_defect_le :
    ∑ v : Fin (HeightScales.U S ^ 38), ((divisorPairing (toFiltrationCone S) (t + (Fin.val v + 1) * Q))).pair (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) + (S.divisorPairing (t + Q)).defect (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((DigitUniformTuple.point (E (-Q)) A)) ≤
      Real.log Q * ((HeightScales.U S ^ 38) * ‖(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C))‖ ^ 2 - ⟪(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)), ω⟫) + S.θ / 2 := by
  set ν := Real.log Q
  let N := (‖(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C))‖ ^ 2 + ‖(DigitUniformTuple.point (E t) A)‖ ^ 2) / 2
  let δ (v : Fin (HeightScales.U S ^ 38)) := ((divisorPairing (toFiltrationCone S) (t + (Fin.val v + 1) * Q))).defect (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v)
  have finite (v : Fin (HeightScales.U S ^ 38)) : ((divisorPairing (toFiltrationCone S) (t + (Fin.val v + 1) * Q))).pair (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) + δ v ≤ (ν + (HeightScales.U S ^ 38)) * N := by
    have weight : normalizedLogAbsNorm ((t + (v + 1) * Q :) : F) ≤ ν + (HeightScales.U S ^ 38) :=
      mod_cast (h.far.normalizedLogAbsNorm_mem_Icc v).2
    grw [← weight]
    simp [δ, N, markedPointWeights, BusemannPairing.defect, DigitUniformTuple.norm_point_sq]
  have U_pos := S.U_pos
  have first : (S.divisorPairing (t + Q)).defect (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((DigitUniformTuple.point (E (-Q)) A)) ≤ ∑ v, δ v := by
    convert single_le_sum (f := δ) (fun _ _ => BusemannPairing.defect_nonneg ..)
      (mem_univ ⟨0, pow_pos U_pos _⟩) <;> simp [markedPointWeights]
  have cosines : ‖(DigitUniformTuple.point (E t) A)‖ ^ 2 = ‖(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C))‖ ^ 2 + (‖ω‖ / (HeightScales.U S ^ 38)) ^ 2 - 2 * (⟪(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)), ω⟫ / (HeightScales.U S ^ 38)) := by
    rw [← dist_coneAdd_self ((DigitUniformTuple.point (E t) A)) (((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • ω), ← h.point_add_smul, dist_sq_eq]
    simp [CatZeroCone.norm_smul, CatZeroCone.inner_smul_right, inv_mul_eq_div]
  have errors : ν * ‖ω‖ ^ 2 / 2 / (HeightScales.U S ^ 38) + (HeightScales.U S ^ 38) ^ 2 * N ≤ S.θ / 2 := by
    have J_pos := S.J_pos
    unfold N ν
    grw [h.norm_le, h.norm_point_add_le, h.norm_point_le, h.log_le]
    · exact S.scales.le_monomial
    all_goals exact norm_nonneg _
  calc _ ≤ (HeightScales.U S ^ 38) * ((ν + (HeightScales.U S ^ 38)) * N) := by
        grw [first, ← sum_add_distrib, finite]
        simp
    _ = ν * ((HeightScales.U S ^ 38) * ‖(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C))‖ ^ 2 - ⟪(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)), ω⟫) + (ν * ‖ω‖ ^ 2 / 2 / (HeightScales.U S ^ 38) + (HeightScales.U S ^ 38) ^ 2 * N) := by
        linear_combination (norm := field) (HeightScales.U S ^ 38) * ν / 2 * cosines
    _ ≤ _ := by grw [errors]
theorem farFibre_eq_smul : farFibre t Q (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) = ((HeightScales.U S ^ 38) : ℝ≥0) • (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) := by
  rw [h.point_add_smul, smul_coneAdd, smul_inv_smul₀ (by positivity [S.U_pos]), coneAdd_comm,
    h.farFibre_eq]
variable (dvd : ∃ m : ℕ, a ∣ Q ^ m)
include dvd
theorem farTerms_le : letI e (c : ℕ) (y) := (S.divisorPairing c).excess y ω
    farTerms t Q a (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) ≤
      (HeightScales.U S ^ 38) * (e (a * Q) (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) - (S.divisorPairing (t + Q)).defect (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((DigitUniformTuple.point (E (-Q)) A)) + S.θ / 2) -
        ∑ v, e a ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) := by
  let b (c : ℕ) (y) := (S.divisorPairing c).pair y ω
  let e (c : ℕ) (y) := (S.divisorPairing c).excess y ω
  have b_eq (c y) : b c y = e c y + Real.log c * ⟪y, ω⟫ := by simp [b, e, BusemannPairing.excess]
  have weight : Real.log (a * Q : ℕ) = Real.log a + Real.log Q :=
    Nat.cast_mul (α := ℝ) a Q ▸
      Real.log_mul (mod_cast (h.far.pos_of_dvd dvd).ne') (mod_cast h.far.pos.ne')
  have inner_sum : ∑ v, ⟪(markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v, ω⟫ = (HeightScales.U S ^ 38) * ⟪(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)), ω⟫ := by
    simp [← h.inner_farFibre, h.farFibre_eq_smul, CatZeroCone.inner_smul_left]
  let p := ∑ v : Fin (HeightScales.U S ^ 38), ((divisorPairing (toFiltrationCone S) (t + (Fin.val v + 1) * Q))).pair (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v)
  calc farTerms t Q a (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A))
    _ = (HeightScales.U S ^ 38) * (b (a * Q) (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) + p) - ∑ v, b a ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) - Real.log Q * ((HeightScales.U S ^ 38) * ‖(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C))‖) ^ 2 := by
        simp only [farTerms, h.farFibre_eq_smul, BusemannPairing.smul_left, ← mul_sum,
          CatZeroCone.norm_smul]
        rw [Fintype.sum_option]
        rfl
    _ = (HeightScales.U S ^ 38) * (e (a * Q) (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) + (Real.log a + Real.log Q) * ⟪(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)), ω⟫ + p) -
          (∑ v, e a ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) + Real.log a * ((HeightScales.U S ^ 38) * ⟪(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)), ω⟫)) - Real.log Q * ((HeightScales.U S ^ 38) * ‖(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C))‖) ^ 2 := by
        simp only [b_eq, weight, sum_add_distrib, ← mul_sum, inner_sum]
    _ = (HeightScales.U S ^ 38) * (e (a * Q) (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) + p - Real.log Q * ((HeightScales.U S ^ 38) * ‖(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C))‖ ^ 2 - ⟪(DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)), ω⟫)) - ∑ v, e a ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) := by
        ring
    _ ≤ _ := by linear_combination ((HeightScales.U S ^ 38) : ℝ) * h.sum_pair_add_defect_le
variable (a_le : Real.log a ≤ S.U * S.J) (c_le : c + S.U ^ 11 ≤ S.U ^ 13)
include a_le c_le
theorem lipschitzHeight_farFibre_le_add : lipschitzHeight (c * S.Λ) (farFibre t Q (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A))) ≤
    ∑ v, lipschitzHeight ((c + S.U ^ 11) * S.Λ) ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) +
      (farTerms t Q a (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) + S.θ) := by
  have norm_le : ∀ v, ‖(markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v‖ ≤ S.U ^ 2
    | none => h.norm_le
    | some _ => h.norm_point_le _
  have short (v) : ‖(markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v‖ ≤ (S.U ^ 3 : ℕ) := by
    grw [norm_le, Nat.cast_pow]
    exact S.scales.le_monomial
  have tail : ∀ v, dist ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) (((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v).truncate (S.U ^ 3)) ≤ 4 * S.U * Real.exp (-S.U)
    | none => h.point_eq t ▸ (E t).dist_point_truncate_le h.isModerate_flag
    | some _ => (E _).dist_point_truncate_le h.isModerate
  have J_pos := S.J_pos
  have lipschitz := calc 6 * ((Real.log a + Real.log Q + (HeightScales.U S ^ 38)) * (((HeightScales.U S ^ 38) + 1) * S.U ^ 3))
    _ ≤ 6 * ((S.U * S.J + S.U * S.J + (HeightScales.U S ^ 38)) * (((HeightScales.U S ^ 38) + 1) * S.U ^ 3)) := by grw [a_le, h.log_le]
    _ ≤ S.U ^ 11 * S.Λ := S.scales.le_monomial
  let error : ℝ := 47 * ((HeightScales.U S ^ 38) + 1) ^ 4 * (S.U ^ 3) ^ 2 +
    (c + S.U ^ 11 : ℝ≥0) * S.Λ * ∑ v, dist ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) (((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v).truncate (S.U ^ 3))
  have error_le := calc error
    _ ≤ 47 * ((HeightScales.U S ^ 38) + 1) ^ 4 * (S.U ^ 3) ^ 2 +
          S.U ^ 13 * S.Λ * (((HeightScales.U S ^ 38) + 1) * (4 * S.U * (S.J ^ 2)⁻¹)) := by
        unfold error
        grw [tail, c_le, Real.exp_neg, ← S.sq_le_exp (y := S.U) S.scales.le_monomial]
        simp
    _ ≤ S.θ := S.scales.le_monomial
  calc _ ≤ ∑ v, lipschitzHeight ((c + S.U ^ 11) * S.Λ) ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) + (farTerms t Q a (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) + error) := by
        grw [lipschitzHeight_farFibre_le h.far dvd short (mod_cast lipschitz), add_mul c]
        simp [error, add_mul]
    _ ≤ _ := by grw [error_le]
theorem htSubExcess_add_defect_le {b : ℝ}
    (near : ∀ N ∈ logHouseBall (⊥ : Subring (𝓞 F)) S.U,
      htSubExcess (c + S.U ^ 11) a ω ((DigitUniformTuple.point (E (Q * N)) A)) ≤ b) :
    htSubExcess c (a * Q) ω (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) + (S.divisorPairing (t + Q)).defect (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((DigitUniformTuple.point (E (-Q)) A)) ≤ b + S.θ := by
  have finite (v : Fin (HeightScales.U S ^ 38)) : htSubExcess (c + S.U ^ 11) a ω ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) ≤ b := by
    refine near _ (neg_mem_logHouseBall (mod_cast natCast_mem_logHouseBall (k := v + 1) ?_))
    grw [Nat.add_one_le_of_lt v.2, Nat.cast_pow]
    exact (S.sq_le_exp S.scales.le_monomial).trans' S.scales.le_monomial
  have infty : htSubExcess (c + S.U ^ 11) a ω ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) none) ≤ S.θ :=
    htSubExcess_le_θ h.toHasNegligibleHeight c_le
  let e := (S.divisorPairing (a * Q : ℕ)).excess (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ω
  set δ := (S.divisorPairing (t + Q)).defect (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((DigitUniformTuple.point (E (-Q)) A))
  refine le_of_mul_le_mul_left (a := ((HeightScales.U S ^ 38) : ℝ)) ?_ S.scales.pos_of_isMonomial
  calc (HeightScales.U S ^ 38) * (htSubExcess c (a * Q) ω (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) + δ)
    _ = lipschitzHeight (c * S.Λ) (farFibre t Q (markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A))) - (HeightScales.U S ^ 38) * (e - δ) := by
        rw [htSubExcess, h.farFibre_eq_smul, lipschitzHeight_smul]
        push_cast
        ring
    _ ≤ ∑ v, htSubExcess (c + S.U ^ 11) a ω ((markedPointWeights Q ω fun s => (DigitUniformTuple.point (E s) A)) v) + ((HeightScales.U S ^ 38) * (S.θ / 2) + S.θ) := by
        grw [h.lipschitzHeight_farFibre_le_add dvd a_le c_le, h.farTerms_le dvd]
        simp only [htSubExcess, sum_sub_distrib]
        linarith
    _ ≤ S.θ + (HeightScales.U S ^ 38) * b + ((HeightScales.U S ^ 38) * (S.θ / 2) + S.θ) := by
        grw [Fintype.sum_option, infty, finite]
        simp
    _ ≤ (HeightScales.U S ^ 38) * (b + S.θ) := by linarith [(S.scales.le_monomial : 4 * S.θ ≤ (HeightScales.U S ^ 38) * S.θ)]
omit dvd a_le c_le in
theorem defect_le
    (low : ∀ N ∈ logHouseBall (⊥ : Subring (𝓞 F)) S.U, HasNegligibleHeight ((DigitUniformTuple.point (E (Q * N)) A))) :
    (S.divisorPairing (t + Q)).defect ((DigitUniformTuple.point (E t) A)) ((DigitUniformTuple.point (E (-Q)) A)) ≤ S.J / S.U ^ 7 := by
  set b := S.divisorPairing (t + Q)
  have ⟨J_pos, weight_nonneg⟩ := And.intro S.J_pos b.weight_nonneg
  have c_le : (1 + S.U ^ 11 : ℝ≥0) ≤ S.U ^ 13 :=
    S.scales.le_monomial (x := 1 + S.U ^ 11) (y := S.U ^ 13)
  have step : htSubExcess 1 (1 * Q) ω (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) + b.defect (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((DigitUniformTuple.point (E (-Q)) A)) ≤ S.θ + S.θ :=
    h.htSubExcess_add_defect_le (dvd := ⟨0, one_dvd _⟩) (a_le := by simpa using by positivity)
      c_le fun N mem => htSubExcess_le_θ (low N mem) c_le
  have general : -S.θ ≤ htSubExcess 1 (1 * Q) ω (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) :=
    neg_θ_le_htSubExcess (by simpa using h.log_le) h.toHasNegligibleHeight le_rfl
      h.norm_point_add_le
  let ν := normalizedLogAbsNorm ((t + Q : 𝓞 F) : F)
  have weight : ν ≤ Real.log Q + 1 := by
    simpa [ν] using (h.far.normalizedLogAbsNorm_mem_Icc (0 : Fin 1)).2
  have close : dist ((DigitUniformTuple.point (E t) A)) (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ≤ S.U ^ 2 / (HeightScales.U S ^ 38) := by
    grw [h.point_add_smul, dist_self_coneAdd, CatZeroCone.norm_smul, h.norm_le]
    simp [inv_mul_eq_div]
  have moved := calc b.defect ((DigitUniformTuple.point (E t) A)) ((DigitUniformTuple.point (E (-Q)) A)) - b.defect (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) ((DigitUniformTuple.point (E (-Q)) A))
    _ ≤ ν * (‖(DigitUniformTuple.point (E t) A)‖ + ‖(DigitUniformTuple.point (E (-Q)) A)‖) * dist ((DigitUniformTuple.point (E t) A)) (DigitUniformTuple.point (E t) (A + ((HeightScales.U S ^ 38) : ℝ≥0)⁻¹ • C)) := b.defect_sub_defect_le ..
    _ ≤ (S.U * S.J + 1) * (S.U ^ 2 + S.U ^ 2) * (S.U ^ 2 / (HeightScales.U S ^ 38)) := by
        grw [h.norm_point_le, h.norm_point_le, weight, h.log_le, close]
    _ ≤ S.θ := S.scales.le_monomial
  calc b.defect ((DigitUniformTuple.point (E t) A)) ((DigitUniformTuple.point (E (-Q)) A)) ≤ 4 * S.θ := by linarith [step, general, moved]
    _ ≤ S.J / S.U ^ 7 := S.scales.le_monomial
end IsInterpolable
end DigitHeight.HeightScales
end
end

-- New.WittVanishing.FractionHeight.TaylorCoefficients
section
open NumberField Finset Function Matrix ParabolicBundle ModP SpectralMeasure MvPolynomial
noncomputable section
namespace FractionHeight
variable {R ι γ : Type} [CommRing R] [Fintype ι] {d n : ℕ}
variable (ι d) in
abbrev BoxExponent : Type := ι → Fin (d + 1)
def degree (e : BoxExponent ι d) : ℕ := ∑ i, (e i : ℕ)
@[simp] theorem degree_zero : degree (0 : BoxExponent ι d) = 0 := by simp [degree]
theorem degree_boxExponent (e : BoxExponent ι d) : (boxExponent e).degree = degree e :=
  Finsupp.degree_eq_sum _
variable (ι d n) in
abbrev LowExponent : Type := {e : BoxExponent ι d // degree e < n}
instance : Subsingleton (LowExponent ι d 1) :=
  ⟨fun e e' => Subtype.ext <| funext fun _ => by
    have ⟨lt, lt'⟩ := And.intro e.2 e'.2
    simp_all [degree]⟩
variable (q : ι → ℕ)
def jetDenominator (e : BoxExponent ι d) : ℕ := ∏ i, q i ^ (d - e i)
@[simp] theorem jetDenominator_one (e : BoxExponent ι d) : jetDenominator 1 e = 1 := by
  simp [jetDenominator]
theorem jetDenominator_pos (pos : ∀ i, 0 < q i) (e : BoxExponent ι d) : 0 < jetDenominator q e :=
  prod_pos fun i _ => pow_pos (pos i) _
variable [DecidableEq ι]
theorem card_lowExponent_le : Fintype.card (LowExponent ι d n) ≤ (Fintype.card ι + 1) ^ n := by
  let homogenise (e : LowExponent ι d n) (i : Option ι) : ℕ := i.elim (n - degree e.1) (e.1 ·)
  have mem (e) : homogenise e ∈ piAntidiag univ n := by
    simpa [homogenise] using! Nat.sub_add_cancel e.2.le
  have injective : Injective homogenise := fun _ _ eq =>
    Subtype.ext (funext fun i => Fin.ext (congrFun eq i))
  calc _ ≤ #(piAntidiag univ n) := card_le_card_of_injOn _ (fun e _ => mem e) injective.injOn
    _ = (Fintype.card ι + n).choose n := by
        simp [← map_sym_eq_piAntidiag, Sym.card_sym_eq_choose]
    _ ≤ _ := Nat.choose_add_le_add_one_pow ..
variable (d) in
abbrev coordsAt (i : ι) : PolynomialCoords (BoxExponent ι d) :=
  ⟨_, d, (Equiv.prodComm ..).trans (Equiv.funSplitAt i _).symm⟩
theorem degree_coord (i : ι) (x) : degree ((coordsAt d i).coord x) = x.2 + degree x.1 := by
  rw [degree, Fintype.sum_eq_add_sum_subtype_ne _ i]
  simpa [Equiv.funSplitAt] using! sum_congr rfl fun j _ => by rw [ite_eq_right j.2]
theorem chart_taylorMatrix_mulVec (g : ι → R) (i : ι) (s : R) (c : BoxExponent ι d → R) :
    (coordsAt d i).chart (.some s) (taylorMatrix (update g i 0) *ᵥ c) =
      taylorMatrix (update g i s) *ᵥ c := by
  set P := coordsAt d i
  have entry (s x y) : taylorMatrix (update g i s) (P.coord x) (P.coord y) =
      jetMatrix (.some s) _ x.2 y.2 * taylorMatrix (g ·.1) x.1 y.1 := by
    rw [taylorMatrix, Fintype.prod_eq_mul_prod_subtype_ne _ i, jetMatrix_coe_apply,
      mul_comm (s ^ _)]
    exact congrArg₂ _ (by simp [P, Equiv.funSplitAt])
      (prod_congr rfl fun j _ => by simp [P, Equiv.funSplitAt, j.2])
  have expand (e l) : (taylorMatrix (update g i s) *ᵥ c) (P.coord (e, l)) =
      ∑ m, jetMatrix (.some s) _ l m * (taylorMatrix (update g i 0) *ᵥ c) (P.coord (e, m)) := by
    simp [mulVec, dotProduct, ← P.coord.sum_comp, Fintype.sum_prod_type_right, entry,
      jetMatrix_zero, Matrix.one_apply, mul_sum, mul_assoc, -Equiv.trans_apply]
  exact funext (P.coord.surjective.forall.2 fun (e, l) => by rw [expand, P.chart_coord])
open Subring in
theorem taylorMatrix_mulVec_mem_logHouseBall {F : Type} [Field F] [NumberField F]
    {Λ : Subring (𝓞 F)} {y z : ℝ} (hz : 0 ≤ z) {g : ι → 𝓞 F} (hg : ∀ i, g i ∈ Λ.logHouseBall z)
    {c : BoxExponent ι d → 𝓞 F} (hc : ∀ e, c e ∈ Λ.logHouseBall y) (e) :
    (taylorMatrix g *ᵥ c) e ∈ Λ.logHouseBall (y + Fintype.card ι * d * (z + 2)) := by
  have entry (e') : taylorMatrix g e e' ∈ Λ.logHouseBall (∑ _ : ι, (d + d * z)) := by
    refine prod_mem_logHouseBall fun i => logHouseBall_mono _ ?_ <|
      mul_mem_logHouseBall _ (choose_mem_logHouseBall ..) (pow_mem_logHouseBall (hg i) _)
    grw [Nat.sub_le, (e' i).is_le]
  have few : (Fintype.card (BoxExponent ι d) : ℝ) ≤ Real.exp (Fintype.card ι * d) := by
    grw [Real.exp_nat_mul, ← Real.add_one_le_exp]
    simp
  refine logHouseBall_mono _ (le_of_eq ?_) <|
    sum_mem_logHouseBall (fun e' => mul_mem_logHouseBall _ (entry e') (hc e')) few
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring
variable (Ψ : γ → MvPolynomial ι ℤ) (g : ι → R)
abbrev generators : LowExponent ι d n ⊕ γ → BoxExponent ι d → ℤ :=
  Sum.elim (Pi.single · 1) fun β e => (Ψ β).coeff (boxExponent e)
def jets : Matrix (BoxExponent ι d) (LowExponent ι d n ⊕ γ) R :=
  (taylorMatrix g : Matrix (BoxExponent ι d) _ R) *
    of fun (e : BoxExponent ι d) x => (jetDenominator q e : R) * generators Ψ x e
section
variable {q Ψ g} {e : BoxExponent ι d} {x : LowExponent ι d n ⊕ γ}
theorem jets_inl (e' : LowExponent ι d n) :
    jets q Ψ g e (.inl e') = taylorMatrix g e e'.1 * jetDenominator q e'.1 := by
  simp [jets, Matrix.mul_apply, Pi.single_apply]
theorem jets_zero_inr (β : γ) : jets (n := n) q 0 g e (.inr β) = 0 := by
  simp [jets, Matrix.mul_apply]
theorem map_jets {R' : Type} [CommRing R'] (f : R →+* R') {s : ι → R'}
    (eq : ∀ i, f (g i) = q i * s i) :
    f (jets q Ψ g e x) = jetDenominator q e * jets 1 Ψ s e x := by
  have entry (e') : f (taylorMatrix g e e') * jetDenominator q e' =
      jetDenominator q e * taylorMatrix s e e' := by
    simp only [taylorMatrix, jetDenominator, Nat.cast_prod, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    obtain lt | le := lt_or_ge (e' i : ℕ) (e i)
    · simp [Nat.choose_eq_zero_of_lt lt]
    · rw [show d - e i = e' i - e i + (d - e' i) by omega]
      simp only [map_mul, map_pow, map_natCast, Nat.cast_pow, eq]
      ring
  simp [jets, Matrix.mul_apply, mul_sum, ← mul_assoc, entry]
theorem degree_le_of_jets_ne_zero (ne : jets q Ψ g e x ≠ 0) :
    degree e ≤ x.elim (degree ·.1) fun β => (Ψ β).totalDegree := by
  obtain ⟨e', -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  have le : degree e ≤ degree e' :=
    sum_le_sum fun i _ => le_of_taylorMatrix_ne_zero g (left_ne_zero_of_mul ne) i
  have term : generators Ψ x e' ≠ 0 := fun zero => ne (by simp [zero])
  obtain x | β := x
  · rwa [show e' = x.1 by simpa [Pi.single_apply] using term] at le
  · rw [← degree_boxExponent e'] at le
    exact le.trans (le_totalDegree (mem_support_iff.2 term))
theorem jets_inr_of_interpolates {β y}
    (h : ((Ψ β).map (Int.castRingHom R)).Interpolates g n y) (le : (Ψ β).totalDegree ≤ d)
    (lt : degree e < n) : jets (n := n) 1 Ψ g e (.inr β) = taylorMatrix g e 0 * y := by
  let Q := (Ψ β).map (Int.castRingHom R) - C y
  have fits : Q.totalDegree < d + 1 :=
    Nat.lt_succ_of_le (by grw [totalDegree_sub_C_le, totalDegree_map_le, le])
  have coeff_eq (e' : BoxExponent ι d) :
      Q.coeff (boxExponent e') = (Ψ β).coeff (boxExponent e') - if e' = 0 then y else 0 := by
    simp [Q, coeff_map, coeff_C, Finsupp.ext_iff, funext_iff, eq_comm (a := 0)]
  rw [← sub_eq_zero]
  calc _ = ∑ e', taylorMatrix g e e' * (Ψ β).coeff (boxExponent e') - taylorMatrix g e 0 * y := by
        simp [jets, Matrix.mul_apply]
    _ = ∑ e', taylorMatrix g e e' * Q.coeff (boxExponent e') := by simp [coeff_eq, mul_sub]
    _ = (taylor g Q).coeff (boxExponent e) := (coeff_taylor_boxExponent g fits e).symm
    _ = 0 := mem_ker_eval_pow_iff.1 h _ ((degree_boxExponent e).trans_lt lt)
theorem mul_jets_inr_of_interpolates {F : Type} [Field F] [NumberField F] {t : ι → 𝓞 F} {D z : 𝓞 F}
    {β : γ} (h : ((Ψ β).map (Int.castRingHom F)).Interpolates (fun i => t i / q i) n (z / D))
    (pos : ∀ i, 0 < q i) (ne : D ≠ 0) (le : (Ψ β).totalDegree ≤ d) (lt : degree e < n)
    {o : LowExponent ι d n} (zero : o.1 = 0) :
    D * jets (n := n) q Ψ t e (.inr β) = jets q Ψ t e (.inl o) * z := by
  set c := jets (n := n) q Ψ t e
  let s (i) : F := t i / q i
  have entry (x) : (c x : F) = jetDenominator q e * jets 1 Ψ s e x :=
    map_jets (algebraMap _ F) fun i => (mul_div_cancel₀ _ (mod_cast (pos i).ne')).symm
  have value : jets (n := n) 1 Ψ s e (.inr β) = jets 1 Ψ s e (.inl o) * (z / D) := by
    simp [s, jets_inr_of_interpolates h le lt, jets_inl, zero]
  ext
  push_cast [entry, value]
  field [RingOfIntegers.coe_ne_zero_iff.2 ne]
end
theorem det_jets_ne_zero [IsDomain R] [CharZero R] (pos : ∀ i, 0 < q i) :
    ((jets (n := n) q Ψ g).submatrix ((↑) : LowExponent ι d n → _) id).toCols₁.det ≠ 0 := by
  let i : LowExponent ι d n ↪ _ := .subtype _
  have block : ((jets (n := n) q Ψ g).submatrix (↑) id).toCols₁ =
      (taylorMatrix g).submatrix i i * diagonal fun e => (jetDenominator q e.1 : R) := by
    ext
    simp [i, jets_inl]
  simp [block, det_submatrix_taylorMatrix, prod_eq_zero_iff, (jetDenominator_pos q pos _).ne']
end FractionHeight
end
end

-- New.WittVanishing.FiltrationLiouville.ReductionWithNoise
section
open NumberField Discrete CatZeroCone MetricLattice CompleteMetricLattice
  RealFiltration ModP Filter Topology CatZeroCone.Ultralimit ParabolicBundle IsSortingLattice
open scoped NNReal RealInnerProductSpace
variable {F σ : Type} [Field F] [NumberField F] [Fintype σ]
namespace FiltrationCone
variable {A : FiltrationCone F} {β : Stage F → Type} {Z : ∀ k, SampleSpace → β k}
  {ξ η : A.LimitFiltrationModP}
theorem monotone_reduce : Monotone A.reduce :=
  monotone_of_represents (represents_reduce ·) fun _ _ le k => map_mono _ (le k.1)
theorem monotone_projBesideNoise : Monotone (projBesideNoise Z η) :=
  monotone_of_represents (represents_projBesideNoise η.represents_out ·)
    fun _ _ le k => monotone_condProj (fun _ => map_mono _) _ (coneAdd_mono le_rfl (le k))
theorem projBesideNoise_coneAdd_const {c : ℝ} {γ} (constant : Represents (fun _ => const c) γ) :
    projBesideNoise Z η ((ConeAdd.coneAdd ξ γ)) = (ConeAdd.coneAdd (projBesideNoise Z η ξ) γ) := by
  have out := ξ.represents_out
  refine (represents_projBesideNoise η.represents_out (out.coneAdd constant)).unique
    ((represents_projBesideNoise η.represents_out out).coneAdd constant) fun k => ?_
  rw [coneAdd_const, coneAdd_const, ← condProj_shift]
  exact congrArg _ (coneAdd_shift ..)
end FiltrationCone
namespace DigitHeight.HeightScales
open DigitWeight FiltrationCone
variable {n : ℕ} {S : HeightScales F n}
namespace DigitUniformTuple
variable (G : S.DigitUniformTuple σ) {E E' : S.FiltrationsModP} {T T' : S.toFiltrationCone}
noncomputable def noise : Noise G := G.dependsOnFinite.nonempty_noise.some
variable (E T) in
abbrev ReducesWithNoise : Prop := S.ExchangedByNoise ((fun _ => ((HeightScales.U S : ℝ≥0) • low n n : DigitWeight n)) ·) G.noise E (S.reduce T)
theorem reducesWithNoise_point {g det A} (le : A ≤ (fun _ => ((HeightScales.U S : ℝ≥0) • low n n : DigitWeight n))) :
    G.ReducesWithNoise
      (fun k => S.digitFiltrationModP k (A ·) (k.linearMap g ∘ G.noise.uniformModel k))
      ((G.map g det).point A) := by
  have reduces : S.reduce ((G.map g det).point A) = S.limitDigitFiltration (A ·) (g ∘ G) :=
    ((G.map g det).hasFullNorm_weight A).reduce_digitPoint
  rw [ReducesWithNoise, reduces]
  exact (G.hasFullNorm_weight (fun _ => ((HeightScales.U S : ℝ≥0) • low n n : DigitWeight n))).exchangedByNoise_limitDigitFiltration _
    (eventually_surjective_linearMap det) fun i _ _ => le i
namespace ReducesWithNoise
variable {G}
theorem zero : G.ReducesWithNoise 0 0 := by
  rw [ReducesWithNoise, S.isConeEmbedding_reduce.map_zero]
  exact (G.hasFullNorm_weight (fun _ => ((HeightScales.U S : ℝ≥0) • low n n : DigitWeight n))).exchangedByNoise_zero _
variable (h : G.ReducesWithNoise E T)
include h
theorem congr (agree : ∀ᶠ k in (FiltrationCone.stageUltrafilter F), E k = E' k) : G.ReducesWithNoise E' T :=
  ⟨h.forth.congr agree, h.back⟩
theorem shift (c : ℝ) : G.ReducesWithNoise (fun k => (E k).shift c) (T.shift c) := by
  let γ := S.reduce (ofConst _ (const c))
  have constant : Represents (fun _ => const c) γ :=
    (represents_reduce (.const _)).congr (by simp [RealFiltration.map_const])
  have reduces : S.reduce (T.shift c) = (ConeAdd.coneAdd (S.reduce T) γ) :=
    S.isConeEmbedding_reduce.map_coneAdd ..
  exact {
    forth := by
      simpa only [reduces, projBesideNoise_coneAdd_const constant, coneAdd_const]
        using h.forth.coneAdd constant
    back := by simp only [reduces, projBesideNoise_coneAdd_const constant, h.back] }
omit h in
theorem const (c : ℝ) : G.ReducesWithNoise (fun _ => const c) (ofConst _ (const c)) := by
  simpa [Ultralimit.shift] using! zero.shift c
variable (h' : G.ReducesWithNoise E' T')
include h'
theorem tendsto_dist : Tendsto (fun k => dist (E k) (E' k)) (FiltrationCone.stageUltrafilter F) (𝓝 (dist T T')) :=
  S.isConeEmbedding_reduce.isometry.dist_eq T T' ▸ ExchangedByNoise.tendsto_dist h h'
theorem tendsto_inner : Tendsto (fun k => ⟪E k, E' k⟫) (FiltrationCone.stageUltrafilter F) (𝓝 ⟪T, T'⟫) := by
  simpa only [S.isConeEmbedding_reduce.map_inner] using
    ExchangedByNoise.tendsto_inner h h' ((G.hasFullNorm_weight (fun _ => ((HeightScales.U S : ℝ≥0) • low n n : DigitWeight n))).exchangedByNoise_zero _)
theorem sup_and_inf :
    G.ReducesWithNoise (E ⊔ E') (T ⊔ T') ∧ G.ReducesWithNoise (E ⊓ E') (T ⊓ T') := by
  have isometry := S.isConeEmbedding_reduce.isometry.dist_eq
  have reduce : S.reduce (T ⊔ T') = S.reduce T ⊔ S.reduce T' ∧
      S.reduce (T ⊓ T') = S.reduce T ⊓ S.reduce T' :=
    map_sup_and_inf monotone_reduce (isometry · · |>.le) (isometry T T').ge
  have ⟨forth_sup, forth_inf⟩ := map_sup_and_inf monotone_projBesideNoise
    (fun _ _ => S.dist_projBesideNoise_le) (h.dist_eq h').ge
  have ⟨back_sup, back_inf⟩ := map_sup_and_inf monotone_projBesideNoise
    (fun _ _ => S.dist_projBesideNoise_le)
    ((h.dist_eq h').trans_le (congrArg₂ dist h.back h'.back).ge)
  rw [ReducesWithNoise, ReducesWithNoise, reduce.1, reduce.2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [forth_sup]
    exact h.forth.sup h'.forth
  · rw [forth_sup, back_sup, h.back, h'.back]
  · rw [forth_inf]
    exact h.forth.inf h'.forth
  · rw [forth_inf, back_inf, h.back, h'.back]
theorem sup : G.ReducesWithNoise (E ⊔ E') (T ⊔ T') := (h.sup_and_inf h').1
theorem inf : G.ReducesWithNoise (E ⊓ E') (T ⊓ T') := (h.sup_and_inf h').2
theorem le (le : E ≤ E') : T ≤ T' := by
  have meet : G.ReducesWithNoise E (T ⊓ T') := inf_of_le_left le ▸ h.inf h'
  simpa [eq_comm (a := (0 : ℝ))] using meet.tendsto_dist h
theorem tendsto_relVal : Tendsto (fun k => relVal (E k) (E' k)) (FiltrationCone.stageUltrafilter F) (𝓝 (relVal T T')) := by
  simpa only [inner_const_right, one_mul] using!
    (h.tendsto_inner (const 1)).sub ((h.inf h').tendsto_inner (const 1))
end ReducesWithNoise
end DigitUniformTuple
end DigitHeight.HeightScales
end


-- New.WittVanishing.FiltrationLiouville.OneDigit
section
open NumberField Discrete CatZeroCone RealFiltration MetricLattice
  CompleteMetricLattice ModP FiltrationCone DigitHeight.DigitWeight
open scoped NNReal RealInnerProductSpace
theorem RealFiltration.neg_le_mean_add {L : Type*} [CompleteMetricLattice L]
    (unit : val (⊤ : L) = 1) (s : RealFiltration L) {c : ℝ} (hc : 0 ≤ c) :
    -c ≤ s.mean + √(relVal ⊤ (s.step (-c))) * ‖s‖ := by
  set S := s.step (-c)
  calc -c ≤ -c * val S := by grw [neg_mul, val_le_val_top, unit, mul_one]
    _ ≤ ⟪indicator S, s⟫ := mul_val_le_inner_indicator le_rfl
    _ ≤ ⟪indicator ⊤, s⟫ + √(relVal ⊤ S) * ‖s‖ := inner_le_inner_add_of_dist_le
        (by simp [dist_indicator_indicator, relVal_eq_dist, dist_comm]) _
    _ = _ := by rw [inner_indicator_top]
theorem RealFiltration.le_relVal_step_of_dist_truncate_le {L : Type*} [CompleteMetricLattice L]
    (top_eq : val (⊤ : L) = 1) {w : RealFiltration L} (centred : w.mean = 0) (unit : ‖w‖ = 1)
    (near : dist w (w.truncate (2 ^ 20)) ≤ 2⁻¹) :
    (2 ^ 46)⁻¹ ≤ relVal ⊤ (w.step (-(1 / 2 ^ 27))) := by
  set η := relVal ⊤ (w.step (-(1 / 2 ^ 27)))
  have spread : -(1 / 2 ^ 27) ≤ (w ⊓ 0).mean + √η := by
    grw [neg_le_mean_add top_eq (w ⊓ 0) (by positivity), norm_inf_le]
    simp [η, unit, step_inf, step_zero]
  set w' := w.truncate (2 ^ 20)
  have correlated := calc (1 : ℝ)
    _ = ⟪w, w⟫ := by rw [inner_self, unit, one_pow]
    _ ≤ ⟪w', w⟫ + 2⁻¹ * ‖w‖ := inner_le_inner_add_of_dist_le ((dist_comm ..).trans_le near) w
    _ = ⟪w', w⟫ + 2⁻¹ := by rw [unit, mul_one]
  have hölder : ⟪w', w⟫ ≤ 2 ^ 20 * (relVal w 0 + relVal 0 w) := by
    simpa [CatZeroCone.inner_zero_right] using! (w.isBounded_truncate _).inner_sub_inner_le w 0
  have positive : relVal w 0 = -(w ⊓ 0).mean := by simp [relVal, val_eq_mean, centred]
  have negative : relVal 0 w = -(w ⊓ 0).mean := by simp [relVal, val_eq_mean, mean_zero, inf_comm]
  have root : (2 ^ 23)⁻¹ ≤ √η := by linarith [spread, correlated, hölder, positive, negative]
  linarith [(Real.le_sqrt' (by positivity)).1 root]
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : DigitHeight.HeightScales F n}
theorem DigitHeight.HeightScales.DigitUniformTuple.dist_truncate_lt (G : S.DigitUniformTuple Unit) :
    letI T := G.point fun _ => low n 1
    dist T (T.truncate (2 ^ 20)) < 2⁻¹ :=
  calc _ ≤ 2 * (2 : ℝ≥0) * Real.exp (-8) :=
        (G.hasFullNorm_weight _).dist_truncate_le (fun _ => low_le_smul_window) 8 (by norm_num)
    _ < 2⁻¹ := by
        grw [Real.exp_neg, ← Real.add_one_le_exp]
        norm_num
variable (S) in
theorem DigitHeight.HeightScales.eventually_hasStandardDigit :
    ∀ᶠ k in stageUltrafilter F, (S.spectralMeasure k).HasStandardDigit band 1 := by
  obtain ⟨G, -⟩ := S.exists_independent Unit (DependsOnFinite.const ())
  let A (_ : Unit) := low n 1
  let T := G.point A
  let E (k) := G.noise.uniformModel k
  let ξ (k) := S.digitFiltrationModP k (A ·) (E k)
  have le (α) : A α ≤ (S.U : ℝ≥0) • low n n := low_le_smul (mod_cast S.U_pos)
  have reduces : G.ReducesWithNoise ξ T := by
    simpa [Stage.linearMap] using! G.reducesWithNoise_point (g := .id) (det := by simp) le
  have truncated : G.ReducesWithNoise (fun k => (ξ k).truncate (2 ^ 20)) (T.truncate (2 ^ 20)) :=
    (reduces.inf (.const _)).sup (.const _)
  have tails : ∀ᶠ k in stageUltrafilter F, dist (ξ k) ((ξ k).truncate (2 ^ 20)) ≤ 2⁻¹ :=
    (reduces.tendsto_dist truncated).eventually_le_const G.dist_truncate_lt
  filter_upwards [tails, S.eventually_norm_sum_eq (isCompactlySupported A),
    eventually_le_depth F 1] with k near norm_eq deep
  set σ := S.spectralMeasure k
  have hE : Uniform (E k) := G.noise.uniform_uniformModel k
  have centred : (ξ k).mean = 0 :=
    ((S.digitFiltrationModP k (A ·)).dependsOnVar hE).mean_eq_zero hE.dependsOnFinite
  have unit := calc ‖ξ k‖
    _ = profileNorm fun α => (A α : DigitProfile) := by simpa [ξ] using norm_eq
    _ = 1 := by simp [profileInner, A, logInner_low S.depth_pos]
  have negative : (2 ^ 46)⁻¹ ≤ relVal ⊤ ((ξ k).step (-(1 / 2 ^ 27))) :=
    le_relVal_step_of_dist_truncate_le (RankModule.val_top_unit _) centred unit near
  let y := σ.filtration 1 (.onAllDigits band)
  have digit := calc ξ k
    _ = σ.filtration k.1 (.onLowDigits 1 band) (E k · ()) :=
        (σ.piFiltration_eq_filtration () (by simp) hE).trans (by simp [A, coe_low S.depth_pos])
    _ = y (ZMod.cast ∘ (E k · ())) := σ.filtration_onLowDigits_apply deep _ (hE.apply _)
  have moved (Z c) : relVal ⊤ ((ξ k).step c) = relVal ⊤ ((y Z).step c) := by
    simp [digit, relVal, CenteredFamily.toFun, GaussianModel.dim_step_smul]
  exact
    { norm_eq := by simpa [digit] using unit
      le_relVal Z := negative.trans_eq (moved Z _) }
end
