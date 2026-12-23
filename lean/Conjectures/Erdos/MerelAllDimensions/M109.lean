import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M099
import Conjectures.Erdos.MerelAllDimensions.M108

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Hermitian.Cusp.Positive
section
open Matrix Complex
noncomputable section
section
namespace HermitianDatum
end HermitianDatum
open HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {x u v H N : Fin n → ℝ} {r : ℝ}
theorem HermitianDatum.hodgeForm_eq_zero_of_mem_degrees {S : Set ℤ} {k : ℤ} (hx : x ∈ D.domain)
    (hH : H ∈ D.tangent x) (hu : u ∈ D.degrees H S) (hv : v ∈ D.degreePart H k) (ne : k ∉ S) :
    u ⬝ᵥ D.hodgeForm x *ᵥ v = 0 := by
  have reflected : D.cartanInvolution x *ᵥ v ∈ D.degreePart H (-k) := D.mem_degreePart.2 <| by
    simpa using D.lie_cartanInvolution_mulVec (mem_periodPoints hx) hH (D.mem_degreePart.1 hv)
  simpa [LieLattice.hodgeForm, neg_mulVec] using D.killing_eq_zero_of_mem_degrees hu reflected
theorem HermitianDatum.hodgeForm_innerAut_mulVec (hx : x ∈ D.domain) (hH : H ∈ D.tangent x) :
    D.hodgeForm (D.innerAut ℝ H *ᵥ x) = D.hodgeForm x * D.innerAut ℝ ((-2 : ℝ) • H) := by
  have period := mem_periodPoints hx
  have reflected : D.cartanInvolution x *ᵥ (-2 : ℝ) • H = (2 : ℝ) • H := by
    rw [mulVec_smul, D.cartanInvolution_mulVec_of_mem_tangent period hH, neg_smul_neg]
  simp only [LieLattice.hodgeForm, D.cartanInvolution_innerAut_mulVec period hH, neg_mul, mul_assoc,
    (isRealAut_cartanInvolution hx).isHom.mul_innerAut, reflected]
def HermitianDatum.nonnegCone (D : HermitianDatum n) : PointedCone ℝ (Fin n → ℝ) :=
  .dual ((dotProductBilin ℝ ℝ).flip ∘ₗ (D.killing ℝ).mulVecLin) D.domain
theorem LieLattice.IsBoundedGrading.innerAut_eq {L : LieLattice n} {𝕜 : Type} [RCLike 𝕜]
    {H v : Fin n → 𝕜} (grading : L.IsBoundedGrading 2 H) (hv : v ∈ L.degreePart H 2) :
    L.innerAut 𝕜 v = 1 + L.ad 𝕜 v + (2⁻¹ : 𝕜) • L.ad 𝕜 v ^ 2 := by
  refine L.innerAut_eq_of_ad_cube_eq_zero (ext_iff_mulVec.2 fun a => ?_)
  have twice : ⁅v, ⁅v, a⁆⁆ ∈ L.degreeGE H 2 :=
    L.lie_mem_degrees hv (L.lie_mem_degrees (U := .Ici 0) hv (grading.ge trivial))
  simpa [pow_three, ← mulVec_mulVec] using grading.lie_eq_zero hv twice
theorem HermitianDatum.killing_lie_lie_nonneg (grading : D.IsBoundedGrading 2 H) (hv : v ∈ D.degreePart H 2)
    (hN : N ∈ D.nonnegCone) {z} (hz : z ∈ D.domain) : 0 ≤ N ⬝ᵥ D.killing ℝ *ᵥ ⁅v, ⁅v, z⁆⁆ := by
  let B (w) := N ⬝ᵥ D.killing ℝ *ᵥ w
  let a := B ⁅v, ⁅v, z⁆⁆
  have parabola (s : ℝ) : 0 ≤ a / 2 * (s * s) + B ⁅v, z⁆ * s + B z := by
    have point : 0 ≤ B (D.innerAut ℝ (s • v) *ᵥ z) := hN ((isRealAut_innerAut _).mapsTo hz)
    refine point.trans_eq ?_
    simp [a, B, grading.innerAut_eq (Submodule.smul_mem _ s hv), add_mulVec, smul_mulVec, sq,
      ← mulVec_mulVec, mulVec_add, mulVec_smul]
    ring
  refine le_of_not_gt fun (neg : a < 0) => ?_
  obtain ⟨s, -, large⟩ := exists_lt_mul_self (-2 * B z / a)
  linarith [parabola s, parabola (-s), (div_lt_iff_of_neg neg).1 large]
theorem HermitianDatum.Polydisc.le_half_of_hodgeNormSq_le (P : D.Polydisc x) {l} (hr : 0 ≤ r)
    (short : D.hodgeNormSq x (P.combination l) ≤ r ^ 2) (j) : l j ≤ r / 2 := by
  have term_le : l j * l j ≤ ∑ i, (l * l) i * P.weight i :=
    P.le_sum_mul_weight (f := l * l) (fun i ↦ mul_self_nonneg (l i)) j
  have sq_le : l j ^ 2 ≤ (r / 2) ^ 2 := by linarith [P.hodgeNormSq_combination l]
  exact le_of_sq_le_sq sq_le (by positivity)
theorem HermitianDatum.exists_polydisc_of_idempotent (hx : x ∈ D.domain) (idempotent : ⁅⁅u, x⁆, u⁆ = u) :
    ∃ P : D.Polydisc x, P.unit = u := by
  simp only [Polydisc.unit, Polydisc.combination_apply]
  by_cases zero : u = 0
  ·
    exact ⟨{ mem := hx, ι := Empty, e := nofun, ne := nofun, lie_lie_eq := nofun }, by simp [zero]⟩
  ·
    exact ⟨{ mem := hx, ι := Unit, e _ := u, ne _ := zero, lie_lie_eq := by simp [idempotent] },
      by simp⟩
namespace HermitianDatum.Polydisc
variable (P : D.Polydisc x)
theorem combination_lie_lie (l) :
    ⁅P.combination l, ⁅P.combination l, x⁆⁆ = -P.combination (l * l) :=
  (lie_skew ..).symm.trans (congrArg Neg.neg (P.flatVector_lie_combination l l).1)
abbrev halving : Matrix (Fin n) (Fin n) ℝ := D.innerAut ℝ (-(Real.log 2 / 2) • P.grading)
theorem halving_mulVec (hv : v ∈ P.topPart) : P.halving *ᵥ v = (2⁻¹ : ℝ) • v := by
  rw [D.innerAut_mulVec_of_lie_eq_smul (a := -Real.log 2), Real.exp_neg, Real.exp_log two_pos]
  simp [D.mem_degreePart.1 hv, smul_smul]
theorem hodgeNormSq_halving_mulVec (hv : v ∈ P.topPart) :
    D.hodgeNormSq (P.halving *ᵥ x) v = 2 ^ 2 * D.hodgeNormSq x v := by
  rw [← (D.isAutomorphism_innerAut _).hodgeNormSq_mulVec x, P.halving_mulVec hv,
    hodgeNormSq_smul_eq]
  ring
theorem unit_lie_lie_cartanInvolution (hv : v ∈ P.topPart) :
    ⁅P.unit, ⁅P.unit, D.cartanInvolution x *ᵥ v⁆⁆ = (2 : ℝ) • v := by
  have unit : ⁅⁅P.unit, x⁆, v⁆ = v := P.mem_topPart_iff.1 hv
  have kills : ⁅P.unit, v⁆ = 0 := P.isBoundedGrading.lie_eq_zero P.unit_mem_topPart hv
  have once : ⁅P.unit, ⁅x, v⁆⁆ = v := by rw [leibniz_lie, unit, kills, lie_zero, add_zero]
  have zero : ⁅P.unit, ⁅⁅P.unit, x⁆, ⁅x, v⁆⁆⁆ = 0 := by
    rw [leibniz_lie, P.combination_lie_lie, mul_one, neg_lie, once, unit, neg_add_cancel]
  simp [D.cartanInvolution_mulVec_eq, leibniz_lie P.unit x ⁅x, v⁆, kills, once, zero, -lie_lie]
section Nested
variable {Q : D.Polydisc x} (nested : Q.unit ∈ P.topPart)
include nested
theorem grading_lie_grading : ⁅P.grading, Q.grading⁆ = 0 := by
  have nonneg : Q.grading ∈ D.degreeGE P.grading 0 := Q.grading_eq ▸
    Submodule.smul_mem _ _ (D.lie_mem_degrees nested (P.isBoundedGrading.ge trivial))
  have positive : ⁅P.grading, Q.grading⁆ ∈ D.degreeGE P.grading 1 :=
    D.lie_mem_degreeGE_one nonneg
  have period := mem_periodPoints P.mem
  have commute : ⁅x, ⁅P.grading, Q.grading⁆⁆ = 0 :=
    D.lie_lie_eq_zero_of_mem_tangent period P.grading_mem_tangent Q.grading_mem_tangent
  exact D.eq_zero_of_killing_nonneg period commute
    (D.killing_eq_zero_of_mem_degrees positive positive).ge
theorem exists_polydisc_halving : ∃ R : D.Polydisc (P.halving *ᵥ x),
    R.unit = (2⁻¹ : ℝ) • Q.unit ∧ R.grading = Q.grading := by
  set g := P.halving
  have aut : D.IsRealAut g := D.isRealAut_innerAut _
  have idempotent : ⁅⁅g *ᵥ Q.unit, g *ᵥ x⁆, g *ᵥ Q.unit⁆ = g *ᵥ Q.unit := by
    simp only [← aut.isHom.mulVec_lie, Q.mem_topPart_iff.1 Q.unit_mem_topPart]
  obtain ⟨R, unit⟩ := exists_polydisc_of_idempotent (aut.mapsTo P.mem) idempotent
  refine ⟨R, unit.trans (P.halving_mulVec nested), ?_⟩
  calc R.grading = g *ᵥ Q.grading := by
        rw [R.grading_eq, unit, Q.grading_eq, mulVec_smul, aut.isHom.mulVec_lie]
    _ = Q.grading := D.innerAut_mulVec_of_commute (by simp [P.grading_lie_grading nested])
end Nested
theorem hodgeNormSq_unit_le : D.hodgeNormSq x P.unit ≤ 4 * n := by
  simpa [P.hodgeNormSq_combination] using P.sum_weight_le
theorem add_smul_mem_nonnegCone (hv : v ∈ P.topPart) (hr : 0 ≤ r)
    (short : D.hodgeNormSq x v ≤ r ^ 2) :
    v + (r / 2) • P.unit ∈ D.nonnegCone := fun z hz => by
  let u := D.cartanInvolution x *ᵥ v - r • x
  have nonneg : u ∈ D.nonnegCone := fun p hp => by
    simpa [u] using neg_le_of_abs_le (abs_killing_le_mul hp P.mem hr
      ((D.hodgeNormSq_cartanInvolution (mem_periodPoints P.mem) v).trans_le short))
  have image : v + (r / 2) • P.unit = (2⁻¹ : ℝ) • ⁅P.unit, ⁅P.unit, u⁆⁆ := by
    simp only [u, lie_sub, lie_smul, P.unit_lie_lie_cartanInvolution hv, P.combination_lie_lie,
      mul_one]
    module
  simpa [image, D.lie_dotProduct_killing, -lie_skew] using
    killing_lie_lie_nonneg P.isBoundedGrading P.unit_mem_topPart nonneg hz
theorem isTranslate_half :
    D.IsTranslate (D.imaginaryTranslation ((2⁻¹ : ℝ) • P.unit)) (P.halving *ᵥ x) x ∧
      D.HodgeNormsComparable 2 x (P.halving *ᵥ x) := by
  have speeds : -(Real.log 2 / 2) • P.grading = P.flatVector fun _ => Real.log 2⁻¹ := by
    simp [grading, flatVector, ← smul_lie, ← map_smul, Pi.smul_def, -neg_smul]
  have pos (j : P.ι) : 0 < (2⁻¹ : P.ι → ℝ) j := by simp
  rw [show P.halving *ᵥ x = P.point 2⁻¹ from congrArg (D.innerAut ℝ · *ᵥ x) speeds]
  constructor
  ·
    have eq : -((2⁻¹ : ℝ) • P.unit) = P.combination (2⁻¹ - 1) := by
      rw [← map_smul, ← map_neg]
      exact congrArg _ (funext (by norm_num))
    simpa using (P.isTranslate_point pos eq).1.neg
  ·
    exact (P.hodgeNormsComparable_point_iff pos one_le_two).2 (by norm_num)
end HermitianDatum.Polydisc
theorem HermitianDatum.exists_eq_combination (hN : N ∈ D.nonnegCone) (null : N ⬝ᵥ D.killing ℝ *ᵥ N = 0)
    (hx : x ∈ D.domain) :
    ∃ (P : D.Polydisc x) (l : P.ι → ℝ), N = P.combination l ∧ ∀ j, 0 < l j := by
  obtain ⟨P, l, pos, eq : ⁅N, x⁆ = _⟩ :=
    exists_eq_flatVector hx (Submodule.lie_mem_comm.1 lie_mem_tangent)
  let M := P.combination l
  have commute : ⁅x, N - M⁆ = 0 := lie_eq_zero_comm.1 ((sub_lie ..).trans (sub_eq_zero.2 eq))
  have isotropic : M ⬝ᵥ D.killing ℝ *ᵥ M = 0 := P.killing_combination_self l
  let R := P.combination fun j => √(l j)
  have square : ⁅R, ⁅R, x⁆⁆ = -M := by simp [R, M, P.combination_lie_lie, Pi.mul_def, (pos _).le]
  have nonpos : 0 ≤ N ⬝ᵥ D.killing ℝ *ᵥ -M :=
    square ▸ killing_lie_lie_nonneg P.isBoundedGrading (P.combination_mem_topPart _) hN hx
  have nonneg : 0 ≤ (N - M) ⬝ᵥ D.killing ℝ *ᵥ (N - M) := by
    simpa [mulVec_sub, mulVec_neg, null, isotropic, D.killing_comm M N] using nonpos
  have zero : N - M = 0 := D.eq_zero_of_killing_nonneg (mem_periodPoints hx) commute nonneg
  exact ⟨P, l, sub_eq_zero.1 zero, pos⟩
variable {V : Submodule ℝ (Fin n → ℝ)} (hx : x ∈ D.domain)
  (abelian : ∀ v ∈ V, ∀ w ∈ V, ⁅v, w⁆ = 0)
  (inner : ∀ v ∈ V, ∀ w ∈ V, ∀ a, ⁅v, ⁅w, a⁆⁆ ∈ V)
include hx abelian inner
theorem HermitianDatum.exists_unit_of_lie_lie_mem : ∃ e ∈ V, ∀ v ∈ V, ⁅⁅e, x⁆, v⁆ = v := by
  have period := mem_periodPoints hx
  set Q := D.hodgeForm x
  let π := Q.orthogonalProj V
  let e := π *ᵥ ((-2 : ℝ) • x)
  have he : e ∈ V := orthogonalProj_mem _
  refine ⟨e, he, fun v hv => ?_⟩
  let A := D.ad ℝ ⁅v, x⁆
  have keeps (w) (hw : w ∈ V) : A *ᵥ w ∈ V := Submodule.lie_mem_comm.1 (inner w hw v hv x)
  have adjoint : Aᵀ * Q = Q * A := D.transpose_ad_mul_hodgeForm_of_mem_tangent period
    (Submodule.lie_mem_comm.1 lie_mem_tangent)
  have commute : A * π = π * A :=
    mul_orthogonalProj_comm .rfl keeps fun _ => mulVec_mem_perp adjoint.symm keeps
  have cube : D.ad ℝ v ^ 3 = 0 := ext_iff_mulVec.2 fun a => by
    simpa [pow_three, ← mulVec_mulVec] using abelian v hv _ (inner v hv v hv a)
  have perp : D.cartanInvolution x *ᵥ v ∈ Q.perp V := mem_perp.2 fun w hw => by
    simpa [Q, LieLattice.hodgeForm, mul_assoc, D.cartanInvolution_mul_self period, neg_mulVec] using
      D.killing_eq_zero_of_isNilpotent ⟨3, cube⟩ (abelian w hw v hv)
  calc ⁅⁅e, x⁆, v⁆ = ⁅⁅v, x⁆, e⁆ := by
        rw [lie_lie, abelian e he v hv, lie_zero, sub_zero, ← lie_skew, ← neg_lie, lie_skew]
    _ = π *ᵥ ⁅⁅v, x⁆, (-2 : ℝ) • x⁆ := by simpa only [← mulVec_mulVec] using! congr($commute *ᵥ _)
    _ = π *ᵥ (v - D.cartanInvolution x *ᵥ v) := by simp [D.lie_lie_self_eq, -lie_lie]
    _ = v := ((posDef_hodgeForm hx).nondegenerateOn V).orthogonalProj_eq_iff.2
        ⟨hv, by simpa using perp⟩
theorem HermitianDatum.exists_topPart_eq : ∃ P : D.Polydisc x, P.topPart = V := by
  obtain ⟨e, he, unit⟩ := exists_unit_of_lie_lie_mem hx abelian inner
  obtain ⟨P, rfl⟩ := exists_polydisc_of_idempotent hx (unit e he)
  have le : P.topPart ≤ V := fun v hv => by
    rw [← V.smul_mem_iff (two_ne_zero' ℝ), ← P.unit_lie_lie_cartanInvolution hv]
    exact inner _ he _ he _
  exact ⟨P, le.antisymm fun v hv => P.mem_topPart_iff.2 (unit v hv)⟩
end
end
end

-- Lib.Hermitian.Cusp.ShortVectors
section
open Matrix Submodule
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s : ℕ} {y : Fin n → ℝ} {Z Z' ρ ρ' : ℝ}
structure IsThick (D : HermitianDatum n) (Z : ℝ) (y : Fin n → ℝ) : Prop where
  mem : y ∈ D.domain
  one_le : 1 ≤ Z
  le : ∀ a : Fin n → ℤ, a ≠ 0 → 1 ≤ Z * D.hodgeNormSq y ((↑) ∘ a)
theorem IsThick.pos (thick : D.IsThick Z y) : 0 < Z := one_pos.trans_le thick.one_le
theorem IsThick.mono (thick : D.IsThick Z y) (le : Z ≤ Z') : D.IsThick Z' y :=
  ⟨thick.mem, thick.one_le.trans le, fun a ne => (thick.le a ne).trans
    (mul_le_mul_of_nonneg_right le (hodgeNormSq_nonneg thick.mem _))⟩
theorem IsThick.of_act (hy : y ∈ D.domain) (one_le : 1 ≤ Z) (P : GL (Fin n) ℤ)
    (le : ∀ a : Fin n → ℤ, a ≠ 0 → 1 ≤ Z * D.hodgeNormSq y (P • (↑) ∘ a)) : D.IsThick Z y := by
  refine ⟨hy, one_le, fun a ne => ?_⟩
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_isUnit.2 P.isUnit a
  rw [intCast_comp_mulVec]
  exact le a fun zero => ne (by simp [zero])
def shortVectors (D : HermitianDatum n) (y : Fin n → ℝ) (ρ : ℝ) : Set (Fin n → ℝ) :=
  {v | (∃ a : Fin n → ℤ, (↑) ∘ a = v) ∧ D.hodgeNormSq y v ≤ ρ}
theorem shortVectors_mono (le : ρ ≤ ρ') : D.shortVectors y ρ ⊆ D.shortVectors y ρ' :=
  fun _ => .imp_right (·.trans le)
theorem lie_mem_shortVectors (hy : y ∈ D.domain) {u v : Fin n → ℝ}
    (hu : u ∈ D.shortVectors y ρ) (hv : v ∈ D.shortVectors y ρ') :
    ⁅u, v⁆ ∈ D.shortVectors y (ρ * ρ') := by
  obtain ⟨⟨⟨a, rfl⟩, a_le⟩, ⟨b, rfl⟩, b_le⟩ := And.intro hu hv
  exact ⟨⟨_, D.comp_lie a b (Int.castRingHom ℝ)⟩,
    (D.hodgeForm_lie_le (mem_periodPoints hy) _ _).trans <|
      mul_le_mul a_le b_le (hodgeNormSq_nonneg hy _) ((hodgeNormSq_nonneg hy _).trans a_le)⟩
theorem den_smul_mulVec_mem_shortVectors {M : Matrix (Fin n) (Fin n) ℚ} {X : ℕ} {v}
    (norm_le : ∀ v, D.hodgeNormSq y (M.map (↑) *ᵥ v) ≤ X * D.hodgeNormSq y v)
    (hv : v ∈ D.shortVectors y ρ) :
    (M.den : ℝ) • M.map (↑) *ᵥ v ∈ D.shortVectors y (M.den ^ 2 * (X * ρ)) := by
  obtain ⟨⟨a, rfl⟩, short⟩ := hv
  exact ⟨⟨M.num *ᵥ a, by rw [intCast_comp_mulVec, map_num_eq_smul, smul_mulVec]⟩,
    by grw [hodgeNormSq_smul_eq, norm_le, short]⟩
theorem IsThick.exists_dotProduct_le (thick : D.IsThick Z y) (dim_le : n ≤ σ.dim s) :
    ∃ P : GL (Fin n) ℤ, ∀ v : Fin n → ℝ, v ⬝ᵥ v ≤ Z * σ (s + 3) * D.hodgeNormSq y (P • v) := by
  have pos := thick.pos
  refine ((posDef_hodgeForm thick.mem).exists_dotProduct_le pos.le thick.le).imp
    fun P le v => ?_
  grw [le v, ← hodgeNormSq_act_eq_gramCols, reductionConstant_le σ (by simpa)]
  exact hodgeNormSq_nonneg thick.mem _
theorem IsThick.span_shortVectors_eq_top (thick : D.IsThick Z y) (disc : D.DiscrLE σ s) :
    span ℝ (D.shortVectors y (σ (s + 4) * Z)) = ⊤ := by
  have hy := thick.mem
  have pos := thick.pos
  obtain ⟨P, le⟩ := thick.exists_dotProduct_le disc.dim_le
  have coord_le (v : Fin n → ℝ) (j) : (P⁻¹ • v) j ^ 2 ≤ Z * σ (s + 3) * D.hodgeNormSq y v := by
    grw [← sq_abs, ← Real.norm_eq_abs, norm_le_pi_norm, pi_norm_sq_le_dotProduct, le, smul_inv_smul]
  let d := (D.killing ℤ).det
  let A := P⁻¹.1 * (D.killing ℤ).adjugate
  have product : A.map (↑) * D.killing ℝ = (d : ℝ) • P⁻¹.1.map (↑) := by
    rw [← D.map_intCast_killing, ← map_mul_intCast, mul_assoc, adjugate_mul, mul_smul_one]
    exact Matrix.ext fun _ _ => Int.cast_mul ..
  have dual (j) (v : Fin n → ℝ) : (↑) ∘ A j ⬝ᵥ D.killing ℝ *ᵥ v = d * (P⁻¹ • v) j := by
    simpa only [← mulVec_mulVec, smul_mulVec] using! congr(($product *ᵥ v) j)
  have short (j) : D.hodgeNormSq y ((↑) ∘ A j) ≤ σ (s + 4) * Z := by
    set w : Fin n → ℝ := (↑) ∘ A j
    have d_le : |(d : ℝ)| ≤ σ s := Int.natAbs_le_iff_abs_cast_le.1 disc.natAbs_det_le
    have sq_le := calc D.hodgeNormSq y w ^ 2
      _ = |(d : ℝ)| ^ 2 * (P⁻¹ • D.cartanInvolution y *ᵥ w) j ^ 2 := by
        rw [D.hodgeNormSq_eq_neg_killing_cartanInvolution, dual, neg_sq, mul_pow, sq_abs]
      _ ≤ |(d : ℝ)| ^ 2 * σ (s + 3) * Z * D.hodgeNormSq y w := by
        grw [coord_le, D.hodgeNormSq_cartanInvolution (mem_periodPoints hy)]
        exact le_of_eq (by ring)
      _ ≤ σ (s + 4) * Z * D.hodgeNormSq y w := by
        grw [show |(d : ℝ)| ^ 2 * σ (s + 3) ≤ σ (s + 4) by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))]
        exact hodgeNormSq_nonneg hy w
    by_contra! lt
    nlinarith [mul_pos (σ.cast_pos (s + 4)) pos]
  have unit : IsUnit (A.map ((↑) : ℤ → ℝ)) := Matrix.isUnit_map_intCast ℝ <| by
    simp [A, det_adjugate, D.isKilling.det_ne_zero, (isUnits_det_units P⁻¹).ne_zero, -coe_units_inv]
  rw [eq_top_iff,
    ← (linearIndependent_row_iff_isUnit.2 unit).span_eq_top_of_card_eq_finrank' (by simp)]
  exact span_mono (Set.range_subset_iff.2 fun j => ⟨⟨A j, rfl⟩, short j⟩)
theorem IsThick.eq_zero_of_mem_shortVectors (thick : D.IsThick Z y) (lt : Z * ρ < 1) {v}
    (hv : v ∈ D.shortVectors y ρ) : v = 0 := by
  obtain ⟨⟨a, rfl⟩, short⟩ := hv
  by_contra ne
  exact lt.not_ge <| calc
    1 ≤ Z * D.hodgeNormSq y ((↑) ∘ a) := thick.le a fun zero => ne (by simp [zero])
    _ ≤ Z * ρ := mul_le_mul_of_nonneg_left short thick.pos.le
theorem IsShortBasis.isThick {P X} (hP : D.IsShortBasis P y X) : D.IsThick X y := by
  refine .of_act hP.mem hP.isComparable.one_le P fun a ne => ?_
  grw [hodgeNormSq_act_eq_gramCols, ← (hP.isComparable.le _).2, one_mulVec]
  exact one_le_intCast_dotProduct_self ne
theorem IsThick.mem_domainNormLE_of_mem_siegelSet_one (thick : D.IsThick (σ s) y)
    (reduced : y ∈ D.siegelSet 1 (σ s)) (dim_le : n ≤ σ.dim s) :
    y ∈ D.domainNormLE (σ (s + 20)) := by
  rw [mem_siegelSet_one_iff] at reduced
  have self_le : σ s * D.hodgeNormSq y y ≤ σ s ^ 2 := by
    grw [hodgeNormSq_self_le_rank reduced.1, show (n : ℝ) ≤ σ s by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega), sq]
  have cell : y ∈ (D.hodgeForm y).cell (σ s) :=
    reduced.2.posDef.posSemidef.mem_cell thick.le self_le (by simp)
  exact ⟨reduced.1, (reduced.2.norm_le_mul (by simpa) cell (by simp)).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))⟩
theorem domainNormLE_subset_siegelSet_one (size : D.SizeIn σ s) :
    D.domainNormLE (σ s) ⊆ D.siegelSet 1 (σ (s + 21)) := fun y hy => by
  have short : D.IsShortBasis 1 y (σ (s + 10)) := isShortBasis_one_of_mem_domainNormLE size hy
  have thick : D.IsThick (σ (s + 10)) y := short.isThick
  have posDef := posDef_hodgeForm hy.1
  have reduced : y ∈ D.siegelSet 1 (σ (s + 10)) := ⟨hy.1, posDef.isWeaklyReduced_gramCols fun j =>
    posDef.posSemidef.mem_cell thick.le
      (by grw [sq, ← LieLattice.hodgeNormSq, short.hodgeNormSq_col_le]) thick.pos.le⟩
  exact siegelSet_mono (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) reduced
theorem hodgeNormSq_act (γ : D.aut) (y v : Fin n → ℝ) :
    D.hodgeNormSq (γ • y) (γ • v) = D.hodgeNormSq y v :=
  (isRealAut_coe γ).toIsAutomorphism.hodgeNormSq_mulVec y v
theorem IsThick.act_of_mem_aut (thick : D.IsThick Z y) (γ : D.aut) : D.IsThick Z (γ • y) :=
  .of_act (act_mem_domain γ thick.mem) thick.one_le γ fun a ne =>
    (thick.le a ne).trans_eq (congrArg _ (hodgeNormSq_act γ y _).symm)
theorem isThick_of_norm_act_le (size : D.SizeIn σ s) (hy : y ∈ D.domain) (γ : D.aut)
    (le : ‖γ • y‖ ≤ σ s) : D.IsThick (σ (s + 10)) y := by
  have short : D.IsShortBasis 1 (γ • y) (σ (s + 10)) :=
    isShortBasis_one_of_mem_domainNormLE size ⟨act_mem_domain γ hy, le⟩
  simpa using short.isThick.act_of_mem_aut γ⁻¹
end HermitianDatum
end
end

-- Lib.Hermitian.Thick.ShortBasis
section
open Matrix
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {s : ℕ} {x y : Fin n → ℝ}
  {P : GL (Fin n) ℤ} {γ δ : D.aut} {M : ℕ} {κ : ℝ}
theorem isShortBasis_of_dotProduct_le (disc : D.DiscrLE τ s) (hy : y ∈ D.domain)
    (le : ∀ v, v ⬝ᵥ v ≤ τ s * D.hodgeNormSq y (P • v)) : D.IsShortBasis P y (τ (s + 2)) := by
  have posDef := (posDef_hodgeForm hy).gramCols P
  simp only [hodgeNormSq_act_eq_gramCols] at le
  set G := (D.hodgeForm y).gramCols P.1
  have det_le : τ s ^ Fintype.card (Fin n) * |G.det| ≤ τ (s + 2) := by
    rw [det_gramCols, LieLattice.abs_det_hodgeForm (mem_periodPoints hy)]
    (focus have := (disc.dim_le); have := (Int.natAbs_le_iff_abs_cast_le.1 disc.natAbs_det_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity))
  refine ⟨hy, posDef, .one, τ.one_le_cast _, fun v => ⟨?_, ?_⟩⟩ <;> rw [one_mulVec]
  · grw [posDef.posSemidef.dotProduct_mulVec_le_pow_mul_det (τ.one_le_cast s) le, det_le]
    exact dotProduct_self_star_nonneg v
  · grw [le, τ.mono le_self_add]
    exact posDef.posSemidef.dotProduct_mulVec_nonneg v
theorem IsThick.exists_isShortBasis (hy : D.IsThick (τ s) y) (disc : D.DiscrLE τ s) :
    ∃ P, D.IsShortBasis P y (τ (s + 8)) :=
  (hy.exists_dotProduct_le disc.dim_le).imp fun _ le =>
    isShortBasis_of_dotProduct_le (disc.mono (s.le_add_right 6)) hy.mem fun v => (le v).trans <|
      mul_le_mul_of_nonneg_right (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _))) (hodgeNormSq_nonneg hy.mem _)
theorem HodgeNormsComparable.mul_inv_smul (near : D.HodgeNormsComparable κ y (γ • x))
    (near' : D.HodgeNormsComparable κ y (δ • x)) :
    D.HodgeNormsComparable (κ ^ 2) y ((γ * δ⁻¹) • y) := by
  have moved : D.HodgeNormsComparable κ ((γ * δ⁻¹) • δ • x) ((γ * δ⁻¹) • y) :=
    near'.symm.mulVec (isRealAut_coe _)
  rw [smul_smul, inv_mul_cancel_right] at moved
  exact sq κ ▸ near.trans moved
namespace IsShortBasis
variable (hP : D.IsShortBasis P y (τ s))
include hP
theorem norm_act_inv_self_le (dim_le : n ≤ τ.dim s) : ‖P⁻¹ • y‖ ≤ τ s :=
  hP.norm_act_inv_le ((hodgeNormSq_self_le_rank hP.mem).trans (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (by positivity) (sq _).ge
theorem abs_entry_le_of_hodgeNormSq_mulVec_le {A : Matrix (Fin n) (Fin n) ℤ} (hκ : 0 ≤ κ)
    (hA : ∀ v, D.hodgeNormSq y (A.map (↑) *ᵥ v) ≤ κ ^ 2 * D.hodgeNormSq y v) (i j : Fin n) :
    |((P⁻¹.1 * A * P.1) i j : ℝ)| ≤ τ s * κ := by
  set w := A.map (↑) *ᵥ ((↑) ∘ P.1.col j : Fin n → ℝ)
  have short : D.hodgeNormSq y w ≤ κ ^ 2 * τ s := by grw [hA, hP.hodgeNormSq_col_le j]
  calc _ = |(P⁻¹ • w) i| := by
        simp only [w, int_smul_def, ← intCast_comp_mulVec, mul_assoc]
        rfl
    _ ≤ ‖P⁻¹ • w‖ := norm_le_pi_norm (P⁻¹ • w) i
    _ ≤ τ s * κ := hP.norm_act_inv_le short (by positivity) (le_of_eq (by ring))
theorem exists_isHom_structureConstants_le (dim_le : n ≤ τ.dim s) :
    ∃ L : LieLattice n, L.IsHom D.toLieLattice P.1 ∧ L.SizeLE (τ (s + 2)) := by
  let c (i) := P⁻¹.1 * D.ad ℤ (P.1.col i) * P.1
  have norm_le (i v) := calc D.hodgeNormSq y ((D.ad ℤ (P.1.col i)).map (Int.castRingHom ℝ) *ᵥ v)
    _ ≤ D.hodgeNormSq y ((↑) ∘ P.1.col i) * D.hodgeNormSq y v := by
        rw [D.map_ad]
        exact D.hodgeForm_lie_le (mem_periodPoints hP.mem) ..
    _ ≤ τ s ^ 2 * D.hodgeNormSq y v := by
        grw [hP.hodgeNormSq_col_le, ← le_self_pow₀ (τ.one_le_cast s) two_ne_zero] <;>
          exact hodgeNormSq_nonneg hP.mem v
  have c_le (i j k) : (c i j k).natAbs ≤ τ (s + 2) := Int.natAbs_le_iff_abs_cast_le.2 <|
    (hP.abs_entry_le_of_hodgeNormSq_mulVec_le (by positivity) (norm_le i) j k).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  obtain ⟨L, c_eq : L.c = c, hom : L.IsHom D.toLieLattice P.1⟩ :=
    LieLattice.exists_isHom_of_intCast
      ((linearIndependent_cols_of_isUnit P.isUnit).restrict_scalars' ℤ)
      fun _ ↦ P.eq_inv_mul_iff_mul_eq.1 (mul_assoc ..)
  exact ⟨L, hom, GrowthScale.le_size_of_le_dim dim_le (by omega), by rwa [c_eq]⟩
theorem abs_apply_le_of_hodgeNormsComparable (γ : D.aut)
    (near : D.HodgeNormsComparable κ y (γ • y)) (i j : Fin n) :
    |((P⁻¹ * γ * P).1 i j : ℝ)| ≤ τ s * κ :=
  hP.abs_entry_le_of_hodgeNormSq_mulVec_le near.pos.le
    (fun v => (near.le _).trans_eq (congrArg _ (hodgeNormSq_act γ y v))) i j
theorem eq_one_of_hodgeNormsComparable (hγ : γ ∈ D.congruenceSubgroup M)
    (near : D.HodgeNormsComparable κ y (γ • y)) (le : τ (s + 12) * κ ≤ M) : γ = 1 := by
  let g := P⁻¹ * γ * P
  have level : g ∈ (Units.coeHom _).congruenceSubgroup M :=
    Subgroup.Normal.conj_mem' inferInstance γ.1 hγ P
  have entry_lt (i j) : (|g.1 i j| : ℝ) + 1 < M := by
    nlinarith [hP.abs_apply_le_of_hodgeNormsComparable γ near i j, near.one_le,
      show (τ s + 2 : ℝ) ≤ τ (s + 12) by (focus (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num)]
  have eq_one : g = 1 := Units.ext <| sub_eq_zero.1 <| Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (MonoidHom.mem_congruenceSubgroup_iff.1 level i j) ?_
    show |g.1 i j - if i = j then 1 else 0| < M
    norm_cast at entry_lt
    grind
  simpa [g, mul_assoc, inv_mul_eq_one] using eq_one
end IsShortBasis
theorem IsThick.eq_of_hodgeNormsComparable (hy : D.IsThick (τ s) y) (disc : D.DiscrLE τ s)
    (hγ : γ ∈ D.congruenceSubgroup M) (hδ : δ ∈ D.congruenceSubgroup M)
    (near : D.HodgeNormsComparable κ y (γ • x)) (near' : D.HodgeNormsComparable κ y (δ • x))
    (le : τ (s + 20) * κ ^ 2 ≤ M) : γ = δ := by
  obtain ⟨_, hP⟩ := hy.exists_isShortBasis disc
  exact mul_inv_eq_one.1 <|
    hP.eq_one_of_hodgeNormsComparable (mul_mem hγ (inv_mem hδ)) (near.mul_inv_smul near') le
end HermitianDatum
end

-- Lib.Hermitian.Cusp.Family
section
open Matrix Complex Filter
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n}
structure Cusp (D : HermitianDatum n) where
  m : ℕ
  N : Fin m → Fin n → ℤ
  mem_nonnegCone : ∀ j, (↑) ∘ N j ∈ D.nonnegCone
  exists_grading : ∃ H : Fin n → ℝ, D.IsBoundedGrading 2 H ∧ ∀ j, (↑) ∘ N j ∈ D.degreePart H 2
  linearIndependent : LinearIndependent ℝ fun j => ((↑) ∘ N j : Fin n → ℝ)
namespace Cusp
variable (c : D.Cusp) {R : Type} [CommRing R]
theorem card_le : c.m ≤ n := by simpa using c.linearIndependent.fintype_card_le_finrank
def combination : (Fin c.m → R) →ₗ[R] Fin n → R :=
  Fintype.linearCombination R fun j => (↑) ∘ c.N j
theorem combination_apply (z : Fin c.m → R) : c.combination z = ∑ j, z j • (↑) ∘ c.N j := rfl
section Grading
variable {𝕜 : Type} [RCLike 𝕜]
variable (𝕜) in
theorem exists_combination_mem_degreePart : ∃ H : Fin n → 𝕜,
    D.IsBoundedGrading 2 H ∧ ∀ z, c.combination z ∈ D.degreePart H 2 := by
  obtain ⟨H, grading, mem⟩ := c.exists_grading
  let φ := algebraMap ℝ 𝕜
  have degree (j) : (↑) ∘ c.N j ∈ D.degreePart (φ ∘ H) 2 := by
    simpa [Function.comp_def] using (D.comp_mem_degrees_iff φ).2 (mem j)
  exact ⟨_, grading.comp φ, fun z =>
    c.combination_apply z ▸ sum_mem fun j _ => Submodule.smul_mem _ _ (degree j)⟩
theorem combination_lie_combination (z z' : Fin c.m → 𝕜) :
    ⁅c.combination z, c.combination z'⁆ = 0 :=
  have ⟨_, grading, mem⟩ := c.exists_combination_mem_degreePart 𝕜
  grading.lie_eq_zero (mem z) (mem z')
theorem innerAut_combination (z : Fin c.m → 𝕜) :
    D.innerAut 𝕜 (c.combination z) =
      1 + D.ad 𝕜 (c.combination z) + (2⁻¹ : 𝕜) • D.ad 𝕜 (c.combination z) ^ 2 :=
  have ⟨_, grading, mem⟩ := c.exists_combination_mem_degreePart 𝕜
  grading.innerAut_eq (mem z)
end Grading
def translation : AddChar (Fin c.m → ℂ) (Matrix (Fin n) (Fin n) ℂ) where
  toFun z := D.innerAut ℂ (c.combination z)
  map_zero_eq_one' := by simp [LieLattice.innerAut_zero]
  map_add_eq_mul' z z' := by
    rw [map_add, D.innerAut_add_of_commute (c.combination_lie_combination z z')]
open scoped Matrix.Norms.Operator in
theorem analyticAt_translation (z : Fin c.m → ℂ) : AnalyticAt ℂ c.translation z :=
  (D.analyticAt_innerAut _).comp (c.combination.toContinuousLinearMap.analyticAt z)
open scoped Matrix.Norms.Operator in
theorem norm_translation_le (z : Fin c.m → ℂ) :
    ‖c.translation z‖ ≤ (‖D.ad ℂ (c.combination z)‖ + 1) ^ 2 := by
  set Z := D.ad ℂ (c.combination z)
  calc _ = ‖1 + Z + (2⁻¹ : ℂ) • Z ^ 2‖ := congrArg _ (c.innerAut_combination z)
    _ ≤ 1 + ‖Z‖ + 2⁻¹ * ‖Z‖ ^ 2 := by
        grw [norm_add₃_le, norm_smul, norm_pow_le' _ two_pos, linfty_opNorm_one_le]
        simp
    _ ≤ _ := by nlinarith [norm_nonneg Z]
theorem inv_translation (z : Fin c.m → ℂ) : (c.translation z)⁻¹ = c.translation (-z) :=
  inv_eq_right_inv (by simp [← AddChar.map_add_eq_mul])
theorem translation_ofReal (r : Fin c.m → ℝ) :
    c.translation (fun j => r j) = (D.innerAut ℝ (c.combination r)).map ofReal :=
  (congrArg (D.innerAut ℂ) (funext fun i => by simp [combination_apply])).trans
    (D.map_innerAut _).symm
theorem translation_I_mul (t : Fin c.m → ℝ) :
    c.translation (fun j => I * t j) = D.imaginaryTranslation (c.combination t) :=
  congrArg (D.innerAut ℂ) (funext fun i => by simp [combination_apply, Finset.mul_sum, mul_assoc])
def region (K : Set (Fin n → ℝ)) : Set (Fin n → ℝ) :=
  {y | ∃ t : Fin c.m → ℝ, (∀ j, 0 ≤ t j) ∧
    ∃ x ∈ K, D.IsTranslate (c.translation fun j => I * t j) x y}
theorem exists_translation_eq_mul {z : Fin c.m → ℂ} {t : Fin c.m → ℝ} (ht : ∀ j, (z j).im = t j) :
    ∃ σ, D.IsRealAut σ ∧ c.translation z = σ.map ofReal * c.translation fun j => I * t j := by
  have sum : z = (fun j => ((z j).re : ℂ)) + fun j => I * t j :=
    funext (by simp [Complex.ext_iff, ht])
  exact ⟨_, isRealAut_innerAut _, by rw [← c.translation_ofReal, ← AddChar.map_add_eq_mul, ← sum]⟩
theorem exists_innerAut_eq_quadratic (b : Fin c.m → ℤ) : ∃ A B : Matrix (Fin n) (Fin n) ℤ, ∀ t : ℝ,
    D.innerAut ℝ (c.combination fun j => 2 * t * b j) = 1 + t • A.map (↑) + t ^ 2 • B.map (↑) := by
  let A := D.ad ℤ (c.combination b)
  refine ⟨2 • A, 2 • (A * A), fun t => ?_⟩
  have ad_eq : D.ad ℝ (c.combination fun j => 2 * t * b j) = (2 * t) • A.map (↑) := by
    rw [D.map_intCast_ad, ← map_smul]
    congr 1 with i
    simp [combination_apply, Finset.mul_sum, mul_assoc]
  simp only [innerAut_combination, ad_eq, sq, smul_mul_smul_comm, map_intCast_nsmul_eq_smul,
    map_mul_intCast]
  module
theorem exists_mem_congruenceSubgroup_eq_translation (M : ℕ) (b : Fin c.m → ℤ) :
    ∃ γ ∈ D.congruenceSubgroup M, γ.1.1.map (↑) = c.translation fun j => 2 * M * b j := by
  obtain ⟨A, B, series⟩ := c.exists_innerAut_eq_quadratic b
  let g := D.innerAut ℝ (c.combination fun j => 2 * M * b j)
  have congruent : g = 1 + (M : ℝ) • (A + M • B).map (↑) :=
    calc g = 1 + (M : ℝ) • A.map (↑) + (M : ℝ) ^ 2 • B.map (↑) := series M
      _ = _ := by
        rw [Matrix.map_add _ Int.cast_add, map_intCast_nsmul_eq_smul]
        module
  obtain ⟨γ, hγ, eq : g = γ.1.1.map (↑)⟩ :=
    (isRealAut_innerAut _).exists_mem_congruenceSubgroup congruent
  have complexified : c.translation (fun j => 2 * M * b j) = g.map ofReal := by
    simpa using c.translation_ofReal fun j => 2 * M * b j
  exact ⟨γ, hγ, by simpa [eq] using! complexified.symm⟩
theorem exists_isTranslate_act (b : Fin c.m → ℤ) : ∃ γ : D.aut, ∀ {z x y},
    D.IsTranslate (c.translation z) x y →
      D.IsTranslate (c.translation fun j => 2 * b j + z j) x (γ • y) := by
  obtain ⟨γ, -, eq⟩ := c.exists_mem_congruenceSubgroup_eq_translation 1 b
  refine ⟨γ, fun {z x y} translate => ?_⟩
  simpa [eq, ← AddChar.map_add_eq_mul, Pi.add_def] using
    translate.trans (isTranslate_act γ translate.1)
variable {x y : Fin n → ℝ} {z : Fin c.m → ℂ} {t : Fin c.m → ℝ}
section Polydisc
variable {c} {P : D.Polydisc x} {l : P.ι → ℝ} (eq : c.combination t = P.combination l)
  (pos : ∀ j, 0 < 1 + l j)
include eq pos
theorem isTranslate_point : D.IsTranslate (c.translation (I * t ·)) x (P.point (1 + l ·)) :=
  c.translation_I_mul t ▸ (P.isTranslate_point pos (by simpa [Pi.sub_def] using eq)).1
theorem kernelMetric_mul_norm_automorphyFactor (h : D.IsTranslate (c.translation z) x y)
    (ht : ∀ j, (z j).im = t j) : D.kernelMetric y * ‖D.automorphyFactor (c.translation z) x‖ =
      D.kernelMetric x * P.volumeFactor (1 + l ·) := by
  obtain ⟨σ, hσ, factors⟩ := c.exists_translation_eq_mul ht
  rw [← h.frameVolume_mul, factors, Matrix.mul_assoc, hσ.frameVolume_mul, c.translation_I_mul]
  exact (P.isTranslate_point pos (by simpa [Pi.sub_def] using eq)).2
omit pos in
theorem tendsto_volumeFactor_smul (hl : ∀ j, 0 < l j) (ne : t ≠ 0) :
    Tendsto (fun s : ℝ => P.volumeFactor (1 + s * l ·)) atTop atTop := by
  obtain ⟨j⟩ : Nonempty P.ι := by
    contrapose! ne
    exact c.linearIndependent.fintypeLinearCombination_injective
      (eq.trans (by simp [Subsingleton.elim l 0]))
  have linear : Tendsto (fun s => 1 + s * l j) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const (hl j))
  refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun s hs => ?_) linear
  exact (P.one_le_volumeFactor (c := (1 + s * l ·)) fun j => by bound [hl j]).2 j
end Polydisc
variable (hx : x ∈ D.domain)
include hx
theorem exists_polydisc (ht : ∀ j, 0 ≤ t j) :
    ∃ (P : D.Polydisc x) (l : P.ι → ℝ), c.combination t = P.combination l ∧ ∀ j, 0 < l j :=
  have ⟨_, _, degree⟩ := c.exists_combination_mem_degreePart ℝ
  have nonneg : c.combination t ∈ D.nonnegCone :=
    c.combination_apply t ▸ sum_mem fun j _ => D.nonnegCone.smul_mem (ht j) (c.mem_nonnegCone j)
  exists_eq_combination nonneg (D.killing_eq_zero_of_mem_degrees (degree t) (degree t)) hx
omit hx in
theorem exists_isTranslate (z : Fin c.m → ℂ) (hz : ∀ j, 0 ≤ (z j).im) (x : Fin n → ℝ)
    (hx : x ∈ D.domain) : ∃ y, D.IsTranslate (c.translation z) x y := by
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc hx hz
  have up : D.IsTranslate (c.translation fun j => I * (z j).im) x (P.point (1 + l ·)) :=
    isTranslate_point eq fun j => by positivity [hl j]
  obtain ⟨σ, hσ, factors⟩ := c.exists_translation_eq_mul (z := z) fun _ => rfl
  exact ⟨_, factors ▸ up.trans (hσ.isTranslate up.1)⟩
omit hx in
theorem kernelMetric_le_mul_norm_automorphyFactor (hz : ∀ j, 0 ≤ (z j).im)
    (h : D.IsTranslate (c.translation z) x y) :
    D.kernelMetric x ≤ D.kernelMetric y * ‖D.automorphyFactor (c.translation z) x‖ := by
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc h.mem_left hz
  have one_le : 1 ≤ P.volumeFactor (1 + l ·) := (P.one_le_volumeFactor fun j => by bound [hl j]).1
  rw [kernelMetric_mul_norm_automorphyFactor eq (fun j => by positivity [hl j]) h fun _ => rfl]
  exact le_mul_of_one_le_right (by positivity) one_le
variable (ht : ∀ j, 0 ≤ t j) (short : D.hodgeNormSq x (c.combination t) ≤ 1)
include ht short
theorem exists_isTranslate_neg :
    ∃ y, D.IsTranslate (c.translation fun j => -(I * t j)) x y ∧ D.HodgeNormsComparable 2 x y ∧
      D.kernelMetric x ≤ 2 ^ n * ‖D.automorphyFactor (c.translation fun j => -(I * t j)) x‖ := by
  obtain ⟨P, l, eq, hl⟩ := c.exists_polydisc hx ht
  have mem (j) : 1 - l j ∈ Set.Icc 2⁻¹ 2 := by
    have le : l j ≤ 1 / 2 := P.le_half_of_hodgeNormSq_le zero_le_one (by simpa [← eq]) j
    constructor <;> linarith [hl j]
  have pos (j) : 0 < 1 - l j := (mem j).1.trans_lt' (by norm_num)
  replace eq : c.combination (-t) = P.combination (-l) := by simp [eq]
  have down : D.IsTranslate (c.translation fun j => -(I * t j)) x (P.point (1 - l ·)) := by
    simpa using! isTranslate_point eq pos
  refine ⟨_, down, (P.hodgeNormsComparable_point_iff pos one_le_two).2 mem, ?_⟩
  have shrink : 1 ≤ 2 ^ n * P.volumeFactor (1 + (-l) ·) := by
    simpa [Polydisc.volumeFactor] using P.volumeFactor_le_pow_mul (c := 1) one_le_two fun j => by
      simpa [inv_le_iff_one_le_mul₀'] using! (mem j).1
  calc (D.kernelMetric x : ℝ) ≤ 2 ^ n * (D.kernelMetric x * P.volumeFactor (1 + (-l) ·)) := by
        grw [mul_left_comm, ← shrink, mul_one]
    _ ≤ _ := by
        grw [← kernelMetric_mul_norm_automorphyFactor eq pos down (by simp),
          kernelMetric_le_one down.1, one_mul]
theorem exists_isTranslate_of_neg_le_im (hz : ∀ j, -t j ≤ (z j).im) :
    ∃ y, D.IsTranslate (c.translation z) x y := by
  obtain ⟨p, down, -⟩ := c.exists_isTranslate_neg hx ht short
  obtain ⟨y, up⟩ := c.exists_isTranslate (fun j => z j + I * t j)
    (by simpa [neg_le_iff_add_nonneg] using hz) p down.1
  exact ⟨y, by simpa [← AddChar.map_add_eq_mul, Pi.add_def] using down.trans up⟩
end Cusp
end HermitianDatum
end
end

-- Lib.Hermitian.Cusp.Reduction
section
open Matrix Submodule
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {τ : GrowthScale} {s : ℕ} {x y : Fin n → ℝ}
  {M V : Submodule ℝ (Fin n → ℝ)}
theorem one_le_mul_hodgeNormSq_of_notMem (hx : x ∈ D.domain) {ρ}
    (short : (D.killingPerp M).IsSpannedBy (· ∈ D.shortVectors x ρ)) {m : Fin n → ℤ}
    {p} (congruent : (↑) ∘ m - p ∈ M) (outside : p ∉ M) : 1 ≤ ρ * D.hodgeNormSq x p := by
  rw [← D.killingPerp_killingPerp (D.isKilling.isUnit_killing ℝ) M, ← short.span_eq,
    mem_perp_span] at outside
  push Not at outside
  obtain ⟨_, ⟨a_perp, ⟨a, rfl⟩, a_le⟩, a_ne : (↑) ∘ a ⬝ᵥ D.killing ℝ *ᵥ p ≠ 0⟩ := outside
  let k := a ⬝ᵥ D.killing ℤ *ᵥ m
  have integer : (k : ℝ) = (↑) ∘ a ⬝ᵥ D.killing ℝ *ᵥ p :=
    (D.map_dotProduct_killing_mulVec a m (Int.castRingHom ℝ)).trans <| by
      simpa [D.killing_comm (Int.cast ∘ a), sub_eq_zero] using
        D.mem_killingPerp.1 a_perp _ congruent
  have k_ne : k ≠ 0 := mod_cast integer.trans_ne a_ne
  calc (1 : ℝ) ≤ k ^ 2 := mod_cast sq_pos_of_ne_zero k_ne
    _ ≤ D.hodgeNormSq x ((↑) ∘ a) * D.hodgeNormSq x p :=
      integer ▸ D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints hx) ..
    _ ≤ _ := mul_le_mul_of_nonneg_right a_le (hodgeNormSq_nonneg hx p)
variable (thick : D.IsThick (τ s) x) (disc : D.DiscrLE τ s)
include thick disc
theorem IsThick.isSpannedBy_killingPerp {t} (le : s + 8 ≤ t)
    (hV : V.IsSpannedBy (· ∈ D.shortVectors x (τ t))) :
    (D.killingPerp V).IsSpannedBy (· ∈ D.shortVectors x (τ (t + 7))) := by
  obtain ⟨P, hP⟩ := thick.exists_isShortBasis disc
  replace hP : D.IsShortBasis P x (τ t) := hP.mono (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  have dim_le : n ≤ τ.dim t := by (focus have := (disc.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  obtain ⟨m, -, A, short, spans, -⟩ := hV.exists_matrix_range_eq
  let C := Aᵀ * D.killing ℤ * P.1
  have mem_iff (u) : P • u ∈ D.killingPerp V ↔ C.map (↑) *ᵥ u = 0 := by
    simp only [C, ← spans, mem_perp_range, map_mul_intCast, ← mulVec_mulVec]
    rfl
  have entry_le (a i) : (C a i).natAbs ≤ τ t := by
    have entry : C a i = (↑) ∘ A.col a ⬝ᵥ D.killing ℝ *ᵥ (↑) ∘ P.1.col i :=
      (congrArg _ (dotProduct_mulVec ..).symm).trans
        (D.map_dotProduct_killing_mulVec _ _ (Int.castRingHom ℝ))
    refine Int.natAbs_le_iff_abs_cast_le.2 (abs_le_of_sq_le_sq ?_ (by positivity))
    calc (C a i : ℝ) ^ 2
      _ ≤ D.hodgeNormSq x ((↑) ∘ A.col a) * D.hodgeNormSq x ((↑) ∘ P.1.col i) := by
          grw [entry, D.killing_sq_le_hodgeNormSq_mul_hodgeNormSq (mem_periodPoints hP.mem)]
      _ ≤ τ t ^ 2 := by
          grw [short, hP.hodgeNormSq_col_le, sq]
          exact hodgeNormSq_nonneg hP.mem _
  let f := (P.1.map ((↑) : ℤ → ℝ)).mulVecLin
  have kernel : ((D.killingPerp V).comap f).SpanSizeLE (τ (t + 3)) :=
    spanSizeLE_of_mem_iff_mulVec_eq_zero (by simpa) entry_le mem_iff
  rw [← map_comap_eq_of_surjective (f := f) (MulAction.surjective P) (D.killingPerp V)]
  refine IsSpannedBy.map kernel f ?_
  rintro _ ⟨v, rfl, v_le⟩
  have short : D.hodgeNormSq x (P • ((↑) ∘ v)) ≤ τ (t + 7) := by
    grw [hP.hodgeNormSq_act_le, show ‖((↑) ∘ v : Fin n → ℝ)‖ ≤ τ (t + 3) by (focus open Size in ((with_reducible refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 ?_); (with_reducible intro _); simp only [Matrix.mul_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace, Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul]; simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact Nat.cast_nonneg _); positivity))
  exact ⟨⟨P.1 *ᵥ v, intCast_comp_mulVec ..⟩, short⟩
theorem IsThick.isSpannedBy_degreeGE {Q : D.Polydisc x}
    (short : Q.topPart.IsSpannedBy (· ∈ D.shortVectors x 1)) (j : ℤ) :
    (D.degreeGE Q.grading j).IsSpannedBy (· ∈ D.shortVectors x (τ (s + 22))) := by
  have grading := Q.isBoundedGrading
  let Short (t j) := (D.degreeGE Q.grading j).IsSpannedBy (· ∈ D.shortVectors x (τ t))
  have perp {t j} (le : s + 8 ≤ t) (short : Short t j) : Short (t + 7) (1 - j) := by
    simp only [Short, ← grading.killingPerp_degrees (S := .Ici j) (T := .Ici (1 - j)) D.isKilling]
    exact thick.isSpannedBy_killingPerp disc le short
  have two {t} : Short t 2 := (congrArg (IsSpannedBy · _) grading.degreeGE_eq_degreePart).mpr
    (short.mono (shortVectors_mono (τ.one_le_cast t)))
  have neg_one : Short (s + 15) (1 - 2) := perp le_rfl two
  have one : Short (s + 15) 1 := by
    intro v hv
    obtain ⟨w, hw, rfl : ⁅Q.unit, w⁆ = v⟩ := Q.isNeutral.exists_lie_eq_of_mem_degreeGE grading hv
    refine lie_mem_of_mem_span (short Q.unit_mem_topPart) (neg_one hw) ?_
    rintro a ⟨a_degree, a_short⟩ b ⟨b_degree, b_short⟩
    refine subset_span ⟨D.lie_mem_degrees a_degree b_degree, ?_⟩
    simpa using lie_mem_shortVectors thick.mem a_short b_short
  have positive (j) (pos : 1 ≤ j) : Short (s + 15) j := by
    obtain rfl | rfl | large : j = 1 ∨ j = 2 ∨ 2 < j := by omega
    · exact one
    · exact two
    · simp [Short, IsSpannedBy, grading.degreeGE_eq_bot large]
  obtain pos | nonpos := le_or_gt 1 j
  · exact (positive j pos).mono (shortVectors_mono (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
  · simpa using perp (by omega) (positive (1 - j) (by omega))
variable {ι : Type} {Q : ι → D.Polydisc x}
  (short : ∀ k, (Q k).topPart.IsSpannedBy (· ∈ D.shortVectors x 1))
include short
theorem IsThick.one_le_mul_hodgeNormSq_of_minimal {a : (ι → ℤ) →₀ Fin n → ℝ} {m : Fin n → ℤ}
    (weight : ∀ μ k, a μ ∈ D.degreePart (Q k).grading (μ k))
    (sum_eq : ∑ μ ∈ a.support, a μ = (↑) ∘ m) {ν} (hν : Minimal (· ∈ a.support) ν) :
    1 ≤ τ (s + 29) * D.hodgeNormSq x (a ν) := by
  classical
  let S := {b ∈ D.shortVectors x (τ (s + 22)) | b ⬝ᵥ D.hodgeForm x *ᵥ a ν = 0}
  have congruent : (↑) ∘ m - a ν ∈ span ℝ S := by
    rw [← sum_eq, ← Finset.sum_erase_eq_sub hν.prop]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨other, mem⟩ := Finset.mem_erase.1 hμ
    obtain ⟨k, above⟩ : ∃ k, ¬μ k ≤ ν k := not_forall.1 fun le => other (hν.eq_of_le mem le)
    have generated := thick.isSpannedBy_degreeGE disc (short k) (μ k)
      (D.mem_degrees_of_subset (weight μ k))
    refine span_mono (fun b hb => ?_) generated
    exact ⟨hb.2, hodgeForm_eq_zero_of_mem_degrees thick.mem (Q k).grading_mem_tangent hb.1
      (weight ν k) above⟩
  have orthogonal : a ν ∈ (D.hodgeForm x).perp (span ℝ S) := mem_perp_span.2 fun _ => And.right
  have outside : a ν ∉ span ℝ S := fun mem => Finsupp.mem_support_iff.1 hν.prop
    (eq_zero_of_hodgeNormSq_eq_zero thick.mem (mem_perp.1 orthogonal _ mem))
  exact one_le_mul_hodgeNormSq_of_notMem (M := span ℝ S) thick.mem
    (thick.isSpannedBy_killingPerp disc (by omega) (.span fun _ => And.left)) congruent outside
variable [Fintype ι] (commute : ∀ k l, ⁅(Q k).grading, (Q l).grading⁆ = 0)
  {t : ℝ} (ht : 0 ≤ t) (eq : D.innerAut ℝ (t • ∑ k, (Q k).grading) *ᵥ x = y)
include commute ht eq
theorem IsThick.mem_cell (v) :
    v ∈ (D.hodgeForm y).cell √(τ (s + 29) * D.hodgeNormSq x v) := fun m => by
  have hx := thick.mem
  have tangent (k) := (Q k).grading_mem_tangent
  obtain ⟨a, weight, sum_eq⟩ :=
    D.exists_sum_eq_of_commute commute (Q · |>.isBoundedGrading) ((↑) ∘ m)
  let w (μ : ι → ℤ) := Real.exp (-2 * (t * (∑ k, μ k :)))
  have scaled (μ) : D.innerAut ℝ ((-2 : ℝ) • t • ∑ k, (Q k).grading) *ᵥ a μ = w μ • a μ :=
    D.innerAut_mulVec_of_lie_eq_smul
      (by simp [sum_lie, D.mem_degreePart.1 (weight μ _), mul_smul, Finset.sum_smul])
  let u := ∑ μ ∈ a.support, w μ • a μ
  have form : D.hodgeForm y *ᵥ (↑) ∘ m = D.hodgeForm x *ᵥ u := by
    rw [← eq, hodgeForm_innerAut_mulVec hx (smul_mem _ _ (sum_mem fun k _ => tangent k)),
      ← mulVec_mulVec, ← sum_eq, mulVec_sum]
    simp only [scaled, u]
  let r (μ) := w μ * D.hodgeNormSq x (a μ)
  have nonneg (μ) : 0 ≤ r μ := mul_nonneg (Real.exp_nonneg _) (hodgeNormSq_nonneg hx _)
  have part (μ) : a μ ⬝ᵥ D.hodgeForm x *ᵥ u = r μ := by
    simp only [u, mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
    refine Finset.sum_eq_single μ (fun ν _ ne => smul_eq_zero_of_right _ ?_) (by simp +contextual)
    obtain ⟨k, ne⟩ := Function.ne_iff.1 ne
    exact hodgeForm_eq_zero_of_mem_degrees hx (tangent k) (weight μ k) (weight ν k) ne
  let N := ∑ μ ∈ a.support, r μ
  have length : (↑) ∘ m ⬝ᵥ D.hodgeForm x *ᵥ u = N := by simp [← sum_eq, sum_dotProduct, part, N]
  have factor_le (μ) (hμ : μ ∈ a.support) : w μ ≤ τ (s + 29) * N := by
    obtain ⟨ν, le, hν⟩ := a.support.exists_le_minimal hμ
    have long := thick.one_le_mul_hodgeNormSq_of_minimal disc short weight sum_eq hν
    calc w μ ≤ w ν * 1 := by grw [mul_one, Real.exp_le_exp, neg_mul, neg_mul, le _]
      _ ≤ τ (s + 29) * r ν := by grw [long, mul_left_comm]
      _ ≤ τ (s + 29) * N := by grw [Finset.single_le_sum (fun μ _ => nonneg μ) hν.prop]
  have u_le := calc D.hodgeNormSq x u
    _ = ∑ μ ∈ a.support, w μ * r μ := (sum_dotProduct ..).trans (by simp [part])
    _ ≤ ∑ μ ∈ a.support, τ (s + 29) * N * r μ := by
        gcongr with μ hμ
        · exact nonneg μ
        · exact factor_le μ hμ
    _ = τ (s + 29) * N * N := (Finset.mul_sum ..).symm
  rw [form, length]
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun μ _ => nonneg μ))
  have v_nonneg := hodgeNormSq_nonneg hx v
  calc _ ≤ D.hodgeNormSq x v * D.hodgeNormSq x u :=
        (posDef_hodgeForm hx).posSemidef.dotProduct_mulVec_sq_le v u
    _ ≤ τ (s + 29) * D.hodgeNormSq x v * N ^ 2 := by linear_combination D.hodgeNormSq x v * u_le
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
theorem IsThick.isShortBasis_of_mem_siegelSet {B} (hy : y ∈ D.siegelSet B (τ (s + 30))) :
    D.IsShortBasis B x (τ (s + 41)) := by
  refine isShortBasis_of_dotProduct_le (disc.mono (s.le_add_right 39)) thick.mem fun v => ?_
  have nonneg := hodgeNormSq_nonneg thick.mem (B • v)
  set q := D.hodgeNormSq x (B • v)
  have cell : B • v ∈ (D.hodgeForm y).cell √(τ (s + 29) * q) :=
    thick.mem_cell disc short commute ht eq _
  calc v ⬝ᵥ v ≤ 4 * n * (2 * n * τ (s + 30)) ^ (n + n) * τ (s + 29) * q := by
        grw [hy.2.dotProduct_le_of_mem_cell (by positivity) (mem_cell_gramCols cell),
          Fintype.card_fin, two_mul n, ← mul_assoc]
    _ ≤ τ (s + 39) * q := mul_le_mul_of_nonneg_right (by (focus have := (disc.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))) nonneg
end HermitianDatum
end

-- Lib.Hermitian.Cusp.Descent
section
open Matrix Complex Module Submodule
noncomputable section
theorem Real.mem_convexHull_intCast (c : ℝ) : c ∈ convexHull ℝ ((↑) '' {a : ℤ | |a - c| ≤ 1}) := by
  refine segment_subset_convexHull ?floor ?ceil
    (Icc_subset_segment ⟨Int.floor_le _, Int.le_ceil _⟩)
  case floor => exact ⟨_, by grind [Int.floor_le c, Int.lt_floor_add_one c], rfl⟩
  case ceil => exact ⟨_, by grind [Int.le_ceil c, Int.ceil_lt_add_one c], rfl⟩
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {σ : GrowthScale} {s C : ℕ} {x y u : Fin n → ℝ}
  {κ b L Z : ℝ} {U : Submodule ℚ (Fin n → ℚ)} {V : Submodule ℝ (Fin n → ℝ)}
structure IsMarkedSlice (D : HermitianDatum n) (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ)
    (M : Option (Fin n) → Matrix (Fin n) (Fin n) ℚ) (X : ℕ) : Prop
    extends D.IsNormalisedSubalgebra U y where
  le_commutant : ∀ j, U ≤ D.commutant (M j)
  den_le : ∀ j, (M j).den ≤ X
  norm_le : ∀ j v, D.hodgeNormSq y ((M j).map (↑) *ᵥ v) ≤ X * D.hodgeNormSq y v
  proj_eq : M none = D.proj U
  exists_ad_mem : ∃ c, y - c ∈ U.realSpan ∧ D.ad ℝ c ∈ spanOver ℚ ℝ (Set.range M)
theorem IsNormalisedSubalgebra.isMarkedSlice (hU : D.IsNormalisedSubalgebra U y)
    (mem : y ∈ U.realSpan) : D.IsMarkedSlice U y (fun _ ↦ D.proj U) (D.den U) where
  __ := hU
  le_commutant _ := hU.le_commutant_proj
  den_le _ := le_rfl
  norm_le _ v := (hU.sharesOrthogonalComplement.form_orthogonalProj_le v).trans
    (le_mul_of_one_le_left (hodgeNormSq_nonneg hU.mem v) (mod_cast den_pos _))
  proj_eq := rfl
  exists_ad_mem := ⟨0, by simpa, by simp⟩
theorem IsMarkedSlice.mono {M X X'} (hM : D.IsMarkedSlice U y M X) (le : X ≤ X') :
    D.IsMarkedSlice U y M X' :=
  { hM with
    den_le j := (hM.den_le j).trans le
    norm_le j v := by grw [hM.norm_le, le]; exact hodgeNormSq_nonneg hM.mem v }
theorem IsMarkedSlice.of_mem_slice {M X} (hM : D.IsMarkedSlice U y M X) (hx : x ∈ D.slice U y) :
    D.IsMarkedSlice U x M X :=
  { hM.1.of_mem_slice hx, hM with
    norm_le j v := by
      obtain ⟨b, ⟨hb, -⟩, rfl⟩ := hM.mem_slice_iff_exists_innerAut.1 hx
      have aut := D.isAutomorphism_innerAut b
      have commute : Commute (D.innerAut ℝ b) ((M j).map (↑)) := .exp_left <|
        D.mem_piBaseChange_commutant.1 (Submodule.piBaseChange_mono (hM.le_commutant j) hb)
      obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 aut.isUnit v
      rw [mulVec_mulVec, ← commute.eq, ← mulVec_mulVec, aut.hodgeNormSq_mulVec,
        aut.hodgeNormSq_mulVec]
      exact hM.norm_le j v
    exists_ad_mem := hM.exists_ad_mem.imp fun _ ↦ .imp_left fun mem ↦ by
      simpa using add_mem hx.2 mem }
theorem IsNormalisedSubalgebra.exists_isMarkedSlice (hU : D.IsNormalisedSubalgebra U y) :
    ∃ M X, D.IsMarkedSlice U y M X := by
  obtain ⟨B, range_eq⟩ := exists_range_mulVecLin_eq U.centralizer
  let M (j : Option (Fin n)) := j.elim (D.proj U) fun j ↦ D.ad ℚ (B.col j)
  have central (j) : B.col j ∈ U.centralizer := range_eq.le ⟨_, mulVec_single_one B j⟩
  have commute : ∀ j, U ≤ D.commutant (M j) := Option.forall.2 ⟨hU.le_commutant_proj, fun j a ha ↦
    D.mem_commutant.2 (D.commute_ad_of_lie_eq_zero (U.mem_centralizer_iff.1 (central j) a ha))⟩
  obtain ⟨u, hu, hc⟩ := hU.exists_sub_mem_centralizer
  obtain ⟨z, eq : B.map (algebraMap ℚ ℝ) *ᵥ z = y - u⟩ :=
    (piBaseChange_range ℝ B).le (by rwa [range_eq])
  have spans : D.ad ℝ (y - u) ∈ spanOver ℚ ℝ (Set.range M) := by
    rw [← eq, LieLattice.ad_mulVec_eq_sum_smul_ad_col]
    exact sum_mem fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨some j, rfl⟩, D.map_ad ..⟩)
  have hQ := posDef_hodgeForm hU.mem
  have bounded (A : Matrix _ _ ℝ) : ∃ C, ∀ v, D.hodgeNormSq y (A *ᵥ v) ≤ C * D.hodgeNormSq y v :=
    ⟨_, fun v ↦ (dotProduct_transpose_mul_mul_mulVec ..).ge.trans
      (hQ.dotProduct_mulVec_le_trace_mul (hQ.posSemidef.conjTranspose_mul_mul_same A) v)⟩
  choose C norm_le using bounded
  obtain ⟨X, le⟩ := Finite.exists_le fun j ↦ max (M j).den ⌈C ((M j).map (↑))⌉₊
  simp only [max_le_iff, Nat.ceil_le, forall_and] at le
  exact ⟨M, X, { hU with
    le_commutant := commute
    den_le := le.1
    norm_le j v := by grw [norm_le, le.2]; exact hodgeNormSq_nonneg hU.mem v
    proj_eq := rfl
    exists_ad_mem := ⟨y - u, by simpa, spans⟩ }⟩
structure IsSmallSlice (D : HermitianDatum n) (U : Submodule ℚ (Fin n → ℚ)) (y : Fin n → ℝ)
    (σ : GrowthScale) (s : ℕ) : Prop where
  discrLE : D.DiscrLE σ s
  exists_isMarkedSlice : ∃ M, D.IsMarkedSlice U y M (σ s)
theorem IsNormalisedSubalgebra.isSmallSlice (hU : D.IsNormalisedSubalgebra U y)
    (disc : D.DiscrLE σ s) (mem : y ∈ U.realSpan) (den_le : D.den U ≤ σ s) :
    D.IsSmallSlice U y σ s :=
  ⟨disc, _, (hU.isMarkedSlice mem).mono den_le⟩
theorem isSmallSlice_top (disc : D.DiscrLE σ s) (hy : y ∈ D.domain) : D.IsSmallSlice ⊤ y σ s :=
  (isNormalisedSubalgebra_top hy).isSmallSlice disc (by simp) (by simp [den_top, σ.one_le])
theorem IsNormalisedSubalgebra.eventually_isSmallSlice (hU : D.IsNormalisedSubalgebra U y)
    (τ : GrowthScale) : ∀ᶠ s in .atTop, D.IsSmallSlice U y τ s := by
  obtain ⟨M, X, hM⟩ := hU.exists_isMarkedSlice
  filter_upwards [D.eventually_discrLE τ, τ.eventually_le X] with s disc X_le
  exact ⟨disc, M, hM.mono (mod_cast X_le)⟩
namespace IsSmallSlice
variable (hU : D.IsSmallSlice U y σ s)
include hU
theorem isNormalisedSubalgebra : D.IsNormalisedSubalgebra U y :=
  hU.exists_isMarkedSlice.elim fun _ hM ↦ hM.1
theorem mono {t : ℕ} (le : s ≤ t) : D.IsSmallSlice U y σ t :=
  ⟨hU.discrLE.mono le, hU.exists_isMarkedSlice.imp fun _ hM ↦ hM.mono (σ.mono le)⟩
theorem of_mem_slice (hx : x ∈ D.slice U y) : D.IsSmallSlice U x σ s :=
  ⟨hU.discrLE, hU.exists_isMarkedSlice.imp fun _ hM ↦ hM.of_mem_slice hx⟩
end IsSmallSlice
structure CuspPosition (D : HermitianDatum n) (y : Fin n → ℝ) (b : ℕ) extends D.Cusp where
  x : Fin n → ℝ
  depth : Fin m → ℝ
  isThick : D.IsThick b x
  hodgeNormSq_sum_le : ∀ r : Fin m → ℝ, D.hodgeNormSq x (toCusp.combination r) ≤ ‖r‖ ^ 2
  depth_nonneg : ∀ j, 0 ≤ depth j
  isTranslate : D.IsTranslate (toCusp.translation fun j => I * depth j) x y
theorem CuspPosition.mem_slice {b} (c : D.CuspPosition y b) (hU : D.IsNormalisedSubalgebra U y)
    (mem : c.combination c.depth ∈ U.realSpan) : c.x ∈ D.slice U y :=
  hU.mem_slice_of_imaginaryTranslation mem
    (by simpa only [c.translation_I_mul] using c.isTranslate)
variable (D C y Z V) in
private def IsThin : Prop :=
  V.IsSpannedBy (· ∈ D.shortVectors y ((C ^ 3 ^ finrank ℝ V : ℕ) / Z))
variable (D C y Z) in
private def shortSubspace : Submodule ℝ (Fin n → ℝ) := sSup {V | D.IsThin C y Z V}
private theorem IsThin.of_hodgeNormsComparable (thin : D.IsThin C y (κ ^ 2 * L) V)
    (near : D.HodgeNormsComparable κ x y) : D.IsThin C x L V :=
  thin.mono fun _ => .imp_right fun short => (near.le _).trans
    (by grw [short, mul_div_assoc', mul_div_mul_left _ _ (pow_pos near.pos 2).ne'])
private theorem isThin_shortSubspace (hC : 1 ≤ C) (pos : 0 < Z) :
    D.IsThin C y Z (D.shortSubspace C y Z) := by
  refine sSup_le fun W thin => le_trans thin (span_mono fun v ⟨mem, short⟩ => ?_)
  have le : W ≤ D.shortSubspace C y Z := le_sSup thin
  refine ⟨le mem, shortVectors_mono ?_ short⟩
  grw [finrank_mono le]
variable (D y) in
private theorem exists_gap (hC : 1 ≤ C) (pos : 0 < Z) : ∃ c ∈ Set.Icc C (C ^ 3 ^ n),
    D.shortSubspace C y Z ≤ span ℝ (D.shortVectors y (c / Z)) ∧
      span ℝ (D.shortVectors y (c ^ 3 / Z)) ≤ D.shortSubspace C y Z := by
  set V := D.shortSubspace C y Z
  set c := C ^ 3 ^ finrank ℝ V with hc
  have short : V ≤ span ℝ (D.shortVectors y (c / Z)) :=
    (isThin_shortSubspace hC pos).trans (span_mono fun _ => And.right)
  refine ⟨c, ⟨Nat.le_self_pow (by positivity) _, by grw [hc, V.finrank_le, finrank_fin_fun]⟩,
    short, ?_⟩
  set S := span ℝ (D.shortVectors y (c ^ 3 / Z))
  have le : V ≤ S := short.trans <| span_mono <|
    shortVectors_mono (by grw [← Nat.cast_pow, ← Nat.le_self_pow three_ne_zero])
  obtain eq | lt := le.eq_or_lt
  · exact eq.ge
  have cube_le : c ^ 3 ≤ C ^ 3 ^ finrank ℝ S := by
    grw [hc, ← pow_mul, ← pow_succ, Order.add_one_le_of_lt (finrank_lt_finrank_of_lt lt)]
  exact le_sSup (IsSpannedBy.span (shortVectors_mono (by grw [← cube_le, Nat.cast_pow c])))
private theorem IsThick.exists_topPart_eq_shortSubspace (thick : D.IsThick Z y)
    (disc : D.DiscrLE σ s) (large : σ (s + 30) ≤ Z) :
    ∃ P : D.Polydisc y, P.topPart = D.shortSubspace (σ (s + 4)) y Z := by
  have lie {a b v w} (hv : v ∈ span ℝ (D.shortVectors y a)) (hw : w ∈ span ℝ (D.shortVectors y b)) :
      ⁅v, w⁆ ∈ span ℝ (D.shortVectors y (a * b)) :=
    lie_mem_of_mem_span hv hw fun _ hv _ hw => subset_span (lie_mem_shortVectors thick.mem hv hw)
  have pos := thick.pos
  obtain ⟨c, hc, short, gap⟩ := D.exists_gap y (σ.one_le (s + 4)) pos
  have c_le : c ≤ σ (s + 5) := hc.2.trans (by (focus have := (disc.pow_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  have lt : c * c < Z := by linarith [show (c * c + 1 : ℝ) ≤ σ (s + 30) by (focus (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible exact GrowthScale.one_le_cast _ _))]
  refine exists_topPart_eq thick.mem (fun v hv w hw => ?abelian) fun v hv w hw a => ?inner
  case abelian =>
    have zero : span ℝ (D.shortVectors y (c / Z * (c / Z))) = ⊥ :=
      span_eq_bot.2 fun _ => thick.eq_zero_of_mem_shortVectors (by field_simp; linarith)
    exact zero.le (lie (short hv) (short hw))
  case inner =>
    have ha : a ∈ span ℝ (D.shortVectors y (σ (s + 4) * Z)) :=
      (thick.span_shortVectors_eq_top disc).ge trivial
    have le : c / Z * (c / Z * (σ (s + 4) * Z)) ≤ c ^ 3 / Z := by
      grw [hc.1]
      exact le_of_eq (by field)
    have bracket : ⁅v, ⁅w, a⁆⁆ ∈ span ℝ (D.shortVectors y (c ^ 3 / Z)) :=
      span_mono (shortVectors_mono le) (lie (short hv) (lie (short hw) ha))
    exact gap bracket
private theorem IsMarkedSlice.mulVec_mem_shortSubspace {M X} (hM : D.IsMarkedSlice U y M X)
    (hC : 1 ≤ C) (cube_le : X ^ 3 ≤ C) (pos : 0 < Z) (T) (hT : T ∈ spanOver ℚ ℝ (Set.range M)) (v)
    (hv : v ∈ D.shortSubspace C y Z) : T *ᵥ v ∈ D.shortSubspace C y Z := by
  obtain ⟨c, hc, short, gap⟩ := D.exists_gap y hC pos
  set V := D.shortSubspace C y Z
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span V _ _ (mulVecBilin ℝ ℝ) ?_ T v hT (short hv)
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩ w hw
  have le : (M j).den ^ 2 * X ≤ c ^ 2 := by
    grw [hM.den_le j, ← pow_succ, cube_le, hc.1, ← Nat.le_self_pow two_ne_zero]
  have below : (M j).den ^ 2 * (X * (c / Z)) ≤ c ^ 3 / Z := by
    grw [← mul_assoc, mul_div_assoc', pow_succ _ 2, ← Nat.cast_pow,
      ← Nat.cast_mul, le, Nat.cast_pow]
  have multiple : ((M j).den : ℝ) • (M j).map (↑) *ᵥ w ∈ V := gap <| subset_span <|
    shortVectors_mono below (den_smul_mulVec_mem_shortVectors (hM.norm_le j) hw)
  exact (V.smul_mem_iff (mod_cast (M j).den_ne_zero)).1 multiple
private theorem mem_convexHull_of_isSpannedBy (hx : x ∈ D.domain) (nonneg : 0 ≤ b)
    (short : V.IsSpannedBy (· ∈ D.shortVectors x b)) (hu : u ∈ V) : u ∈ convexHull ℝ
      {w ∈ V | (∃ a : Fin n → ℤ, (↑) ∘ a = w) ∧ D.hodgeNormSq x (w - u) ≤ n ^ 2 * b} := by
  obtain ⟨m, m_le, B, hB, rfl, -⟩ := short.exists_matrix_range_eq
  obtain ⟨c, rfl⟩ := hu
  let box : Set (Fin m → ℝ) := Set.univ.pi fun i => (↑) '' {a : ℤ | |a - c i| ≤ 1}
  have hull : c ∈ convexHull ℝ box := mem_convexHull_pi fun i _ => (c i).mem_convexHull_intCast
  refine convexHull_mono ?_ ((LinearMap.image_convexHull _ box).le ⟨c, hull, rfl⟩)
  rintro _ ⟨_, rounded, rfl⟩
  choose a close eq using Set.mem_univ_pi.1 rounded
  obtain rfl : Int.cast ∘ a = _ := funext eq
  refine ⟨⟨_, rfl⟩, ⟨B *ᵥ a, intCast_comp_mulVec ..⟩, ?_⟩
  calc _ = D.hodgeNormSq x (B.map (↑) *ᵥ ((↑) ∘ a - c)) := by simp [mulVec_sub]
    _ ≤ (m * 1) ^ 2 * b := by
      simpa only [mulVec_eq_sum _ (B.map _), op_smul_eq_smul, Fintype.card_fin] using!
        (posDef_hodgeForm hx).posSemidef.dotProduct_mulVec_sum_smul_le hB close
    _ ≤ _ := by grw [mul_one, m_le, Fintype.card_fin]
private theorem Polydisc.unit_mem_hull (P : D.Polydisc x) (pos : 0 < b)
    (short : P.topPart.IsSpannedBy (· ∈ D.shortVectors x b)) : P.unit ∈ PointedCone.hull ℝ
      (P.topPart ∩ D.shortVectors x (2 * (n + 1) ^ 3 * b) ∩ D.nonnegCone) := by
  obtain ⟨r, r_pos, r_sq⟩ : ∃ r > 0, r ^ 2 = (n + 1) ^ 2 * b :=
    ⟨_, by positivity, Real.sq_sqrt (by positivity)⟩
  let u := (r / 2) • P.unit
  have hu : u ∈ P.topPart := smul_mem _ _ P.unit_mem_topPart
  refine (PointedCone.smul_mem_iff _ (half_pos r_pos)).1 <| convexHull_min ?_
    (PointedCone.convex _) (mem_convexHull_of_isSpannedBy P.mem pos.le short hu)
  intro w ⟨w_mem, integral, near⟩
  replace near : D.hodgeNormSq x (w - u) ≤ r ^ 2 := by grw [near, r_sq, ← lt_add_one (n : ℝ)]
  have w_le := calc D.hodgeNormSq x w
    _ ≤ 2 * (D.hodgeNormSq x (w - u) + D.hodgeNormSq x u) := by
      simpa only [sub_add_cancel] using!
        (posDef_hodgeForm P.mem).posSemidef.add_dotProduct_mulVec_add_le (w - u) u
    _ ≤ 2 * (r ^ 2 + (r / 2) ^ 2 * (4 * n)) := by
      grw [near, hodgeNormSq_smul_eq, P.hodgeNormSq_unit_le]
    _ = 2 * (n + 1) ^ 3 * b := by linear_combination 2 * (n + 1) * r_sq
  have cone : w ∈ D.nonnegCone := by
    simpa [u] using P.add_smul_mem_nonnegCone (sub_mem w_mem hu) r_pos.le near
  exact PointedCone.subset_hull ⟨⟨w_mem, integral, w_le⟩, cone⟩
private theorem IsThick.at_half (thick : D.IsThick (2 ^ 2 * L) y) (one_le : 1 ≤ L)
    (P : D.Polydisc y) (shortest : D.shortVectors y (2 ^ 2 / L) ⊆ P.topPart) :
    D.IsThick L (P.halving *ᵥ y) := by
  have near := P.isTranslate_half.2
  refine ⟨near.mem_right, one_le, fun a ne => ?_⟩
  obtain short | long := le_total (D.hodgeNormSq y ((↑) ∘ a)) (2 ^ 2 / L)
  · rw [P.hodgeNormSq_halving_mulVec (shortest ⟨⟨a, rfl⟩, short⟩), mul_left_comm, ← mul_assoc]
    exact thick.le a ne
  · rw [div_le_iff₀ (one_pos.trans_le one_le)] at long
    nlinarith [near.le ((↑) ∘ a)]
private theorem IsMarkedSlice.unit_mem_realSpan {M X} (hM : D.IsMarkedSlice U y M X)
    (P : D.Polydisc y)
    (keeps : ∀ T ∈ spanOver ℚ ℝ (Set.range M), ∀ v ∈ P.topPart, T *ᵥ v ∈ P.topPart) :
    P.unit ∈ U.realSpan := by
  set e := P.unit
  have he : e ∈ P.topPart := P.unit_mem_topPart
  have regular := hM.nondegenerateOn_killing_realSpan
  let π := D.proj U.realSpan
  have π_mem : π ∈ spanOver ℚ ℝ (Set.range M) :=
    Submodule.subset_span ⟨_, ⟨none, hM.proj_eq⟩, D.map_proj U ℝ⟩
  let v := e - π *ᵥ e
  have hv : v ∈ P.topPart := sub_mem he (keeps π π_mem e he)
  have perp_B : v ∈ (D.killing ℝ).perp U.realSpan := regular.sub_orthogonalProj_mem e
  have perp_Q : v ∈ (D.hodgeForm y).perp U.realSpan :=
    hM.sharesOrthogonalComplement.perp_le (by rwa [← Rat.coe_castHom, D.map_killing])
  obtain ⟨p, congruent, ad_mem⟩ := hM.exists_ad_mem
  have kills : ⁅e, ⁅e, p⁆⁆ = 0 :=
    P.isBoundedGrading.lie_eq_zero he (Submodule.lie_mem_comm.1 (keeps _ ad_mem e he))
  have length := calc v ⬝ᵥ D.hodgeForm y *ᵥ v
    _ = e ⬝ᵥ D.hodgeForm y *ᵥ v := by
      rw [sub_dotProduct, mem_perp.1 perp_Q _ (orthogonalProj_mem e), sub_zero]
    _ = ⁅e, ⁅e, y - p⁆⁆ ⬝ᵥ D.killing ℝ *ᵥ D.cartanInvolution y *ᵥ v := by
      simp [kills, e, P.combination_lie_lie, LieLattice.hodgeForm, neg_mulVec]
    _ = (y - p) ⬝ᵥ D.killing ℝ *ᵥ (2 : ℝ) • v := by
      simp only [D.lie_dotProduct_killing, neg_neg, e, P.unit_lie_lie_cartanInvolution hv]
    _ = 0 := mem_perp.1 (smul_mem _ _ perp_B) _ congruent
  exact regular.orthogonalProj_eq_self_iff.1
    (sub_eq_zero.1 (eq_zero_of_hodgeNormSq_eq_zero hM.mem length)).symm
variable {j : ℕ} {Q : Fin j → D.Polydisc x}
variable (Q) in
private def direction : Fin n → ℝ := ∑ k, (2 : ℝ) ^ k.1 • (Q k).unit
variable (C y L U Q) in
private structure IsFoot : Prop where
  isThick : D.IsThick L x
  hodgeNormsComparable : D.HodgeNormsComparable (2 ^ j) x y
  commute : ∀ k l, ⁅(Q k).grading, (Q l).grading⁆ = 0
  isThin : ∀ k, D.IsThin C x L (Q k).topPart
  eq : D.innerAut ℝ ((Real.log 2 / 2) • ∑ k, (Q k).grading) *ᵥ x = y
  isTranslate : D.IsTranslate (D.imaginaryTranslation (direction Q)) x y
  mem : direction Q ∈ U.realSpan
private theorem IsFoot.exists_isFoot_succ (foot : IsFoot C y (2 ^ 2 * L) U Q) (hC : 16 ≤ C)
    (one_le : 1 ≤ L) {P : D.Polydisc x} (top : P.topPart = D.shortSubspace C x (2 ^ 2 * L))
    (mem : P.unit ∈ U.realSpan) :
    ∃ R : Fin (j + 1) → D.Polydisc (P.halving *ᵥ x), IsFoot C y L U R := by
  let Q' : Fin (j + 1) → D.Polydisc x := Fin.cons P Q
  have thin (k) : D.IsThin C x (2 ^ 2 * L) (Q' k).topPart :=
    k.cases (top.symm.subst (isThin_shortSubspace (by omega) foot.isThick.pos)) foot.isThin
  have short (k) : (Q' k).unit ∈ P.topPart :=
    top.ge (mem_sSup_of_mem (thin k) (Q' k).unit_mem_topPart)
  have commute (k) : ⁅P.grading, (Q' k).grading⁆ = 0 := P.grading_lie_grading (short k)
  choose R vector grading using fun k => P.exists_polydisc_halving (short k)
  have sum_eq : direction R = direction Q + (2⁻¹ : ℝ) • P.unit := by
    simp [direction, vector, Q', Fin.sum_univ_succ, pow_succ, smul_smul, add_comm]
  obtain ⟨back, near⟩ := P.isTranslate_half
  have shortest : D.shortVectors x (2 ^ 2 / L) ⊆ P.topPart := by
    refine top ▸ span_le.1 (le_sSup (IsSpannedBy.span (shortVectors_mono ?_)))
    grw [← Nat.le_self_pow (by positivity), ← hC]
    exact le_of_eq (by ring)
  refine ⟨R, {
    isThick := foot.isThick.at_half one_le P shortest
    hodgeNormsComparable := pow_succ' (2 : ℝ) j ▸ near.symm.trans foot.hodgeNormsComparable
    commute k l := by
      rw [grading, grading]
      exact k.cases (commute l) fun k => l.cases (lie_eq_zero_comm.1 (commute _)) (foot.commute k)
    isThin k := by
      simpa only [Polydisc.topPart, grading] using (thin k).of_hodgeNormsComparable near.symm
    eq := ?torus
    isTranslate := ?translation
    mem := sum_eq ▸ add_mem foot.mem (smul_mem _ _ mem) }⟩
  case torus =>
    let c := Real.log 2 / 2
    have undo : ⁅c • ∑ k, (Q' k).grading, -c • P.grading⁆ = 0 := by
      simp [sum_lie, lie_eq_zero_comm.1 (commute _)]
    calc _ = D.innerAut ℝ (c • ∑ k, (Q' k).grading + -c • P.grading) *ᵥ x := by
          simp only [grading, mulVec_mulVec, D.innerAut_add_of_commute undo, c]
      _ = y := by simpa [Q', Fin.sum_univ_succ] using foot.eq
  case translation =>
    have abelian : ⁅direction Q, (2⁻¹ : ℝ) • P.unit⁆ = 0 := P.isBoundedGrading.lie_eq_zero
      (sum_smul_mem _ _ fun k _ => short k.succ) (smul_mem _ _ (short 0))
    rw [sum_eq, imaginaryTranslation_add abelian]
    exact back.trans foot.isTranslate
private theorem IsSmallSlice.exists_isFoot (bound : D.IsSmallSlice U y σ s) (j : ℕ)
    (large : σ (s + 30) ≤ L) (thick : D.IsThick ((2 ^ 2) ^ j * L) y) :
    ∃ (x : Fin n → ℝ) (Q : Fin j → D.Polydisc x), IsFoot (σ (s + 4)) y L U Q := by
  induction j generalizing L with
  | zero =>
    exact ⟨y, nofun, {
      isThick := by simpa using thick
      hodgeNormsComparable := .refl thick.mem
      commute := nofun, isThin := nofun, mem := sum_mem nofun
      eq := by simp [D.innerAut_zero]
      isTranslate := by simpa [LieLattice.innerAut, direction] using isTranslate_one thick.mem }⟩
  | succ j ih =>
    have one_le : 1 ≤ L := (σ.one_le_cast _).trans large
    have larger : σ (s + 30) ≤ 2 ^ 2 * L := by linarith
    obtain ⟨x, Q, foot⟩ := ih larger (by rwa [← mul_assoc, ← pow_succ])
    have hx : x ∈ D.slice U y :=
      bound.isNormalisedSubalgebra.mem_slice_of_imaginaryTranslation foot.mem foot.isTranslate
    obtain ⟨disc, M, hM⟩ := bound.of_mem_slice hx
    obtain ⟨P, top⟩ := foot.isThick.exists_topPart_eq_shortSubspace disc larger
    have mem : P.unit ∈ U.realSpan :=
      hM.unit_mem_realSpan P
        (top ▸ hM.mulVec_mem_shortSubspace (σ.one_le _) (by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega))) foot.isThick.pos)
    exact ⟨_, foot.exists_isFoot_succ (by (focus refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num)) one_le top mem⟩
namespace IsFoot
variable (foot : IsFoot (σ (s + 4)) y (σ (s + 30)) U Q) (disc : D.DiscrLE σ s)
include foot disc
private theorem isSpannedBy (k) :
    (Q k).topPart.IsSpannedBy (· ∈ D.shortVectors x (σ (s + 5) / σ (s + 30))) :=
  have le : 3 ^ finrank ℝ (Q k).topPart ≤ σ.dim s :=
    (Nat.pow_le_pow_right three_pos (by simpa using (Q k).topPart.finrank_le)).trans disc.pow_le
  (foot.isThin k).mono (shortVectors_mono (by gcongr; (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
private theorem isShortBasis {P} (hy : y ∈ D.siegelSet P (σ (s + 60))) :
    D.IsShortBasis P x (σ (s + 71)) := by
  have le_one : (σ (s + 5) / σ (s + 30) : ℝ) ≤ 1 := div_le_one_of_le₀ (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) (by positivity)
  have short (k) : (Q k).topPart.IsSpannedBy (· ∈ D.shortVectors x 1) :=
    (foot.isSpannedBy disc k).mono (shortVectors_mono le_one)
  exact foot.isThick.isShortBasis_of_mem_siegelSet (disc.mono le_self_add) (short := short)
    (commute := foot.commute) (ht := by positivity) (eq := foot.eq) hy
private theorem exists_cuspPosition :
    ∃ c : D.CuspPosition y (σ (s + 30)), c.x = x ∧ c.combination c.depth ∈ U.realSpan := by
  have dim_le := disc.dim_le
  have pos := foot.isThick.pos
  obtain ⟨P, top⟩ := foot.isThick.exists_topPart_eq_shortSubspace disc le_rfl
  have le (k) : (Q k).topPart ≤ P.topPart := top ▸ le_sSup (foot.isThin k)
  let b : ℝ := σ (s + 5) / σ (s + 30)
  let S : Set _ := P.topPart ∩ D.shortVectors x (2 * (n + 1) ^ 3 * b) ∩ D.nonnegCone
  have rounded (k) : (Q k).unit ∈ PointedCone.hull ℝ S :=
    span_mono (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left _ (le k))) <|
      (Q k).unit_mem_hull (div_pos (σ.cast_pos _) pos) (foot.isSpannedBy disc k)
  have cone : direction Q ∈ PointedCone.hull ℝ S :=
    sum_mem fun k _ => PointedCone.smul_mem _ (by positivity) (rounded k)
  obtain ⟨m, v, t, hv, independent : LinearIndependent ℝ v, ht : ∀ i, 0 ≤ t i,
      sum_eq : ∑ i, t i • v i = direction Q⟩ :=
    PointedCone.exists_linearIndependent_of_mem_hull cone
  simp only [S, shortVectors, Set.mem_inter_iff, Set.mem_ofPred, forall_and] at hv
  obtain ⟨⟨degree, integral, a_le⟩, nonneg⟩ := hv
  choose a eq using integral
  obtain rfl : (fun i => (↑) ∘ a i) = v := funext eq
  let c : D.Cusp :=
    { m
      N := a
      mem_nonnegCone := nonneg
      exists_grading := ⟨_, P.isBoundedGrading, degree⟩
      linearIndependent := independent }
  replace sum_eq : direction Q = c.combination t := sum_eq.symm
  have sum_le (r : Fin c.m → ℝ) : D.hodgeNormSq x (c.combination r) ≤ ‖r‖ ^ 2 := calc
    _ ≤ (Fintype.card (Fin c.m) * ‖r‖) ^ 2 * (2 * (n + 1) ^ 3 * b) :=
      (posDef_hodgeForm foot.isThick.mem).posSemidef.dotProduct_mulVec_sum_smul_le a_le
        (norm_le_pi_norm r)
    _ = c.m ^ 2 * (2 * (n + 1) ^ 3 * σ (s + 5)) / σ (s + 30) * ‖r‖ ^ 2 := by simp [b, field]
    _ ≤ _ := by grw [c.card_le, (div_le_one pos).2 (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.one_le_cast _ _); exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); positivity)), one_mul]
  have translate : D.IsTranslate (c.translation fun i => I * t i) x y := by
    simpa only [c.translation_I_mul, sum_eq] using foot.isTranslate
  exact ⟨{ c with
    x
    depth := t
    isThick := foot.isThick
    hodgeNormSq_sum_le := sum_le
    depth_nonneg := ht
    isTranslate := translate }, rfl, by simpa only [sum_eq] using foot.mem⟩
end IsFoot
theorem IsSmallSlice.exists_cuspPosition_of_isThick (bound : D.IsSmallSlice U y σ s)
    (thick : D.IsThick κ y) : ∃ c : D.CuspPosition y (σ (s + 30)),
      c.combination c.depth ∈ U.realSpan ∧ D.HodgeNormsComparable (2 * κ) c.x y ∧
      ∀ P, y ∈ D.siegelSet P (σ (s + 60)) → D.IsShortBasis P c.x (σ (s + 71)) := by
  obtain ⟨i, le, lt⟩ : ∃ i : ℕ, 2 ^ i ≤ κ ∧ κ < 2 ^ (i + 1) :=
    exists_nat_pow_near thick.one_le one_lt_two
  have start : κ ≤ (2 ^ 2) ^ (i + 1) * σ (s + 30) := by
    grw [lt, ← σ.one_le_cast, mul_one, ← le_self_pow₀ one_le_two two_ne_zero]
  obtain ⟨x, Q, foot⟩ := bound.exists_isFoot (i + 1) le_rfl (thick.mono start)
  have cost : (2 : ℝ) ^ (i + 1) ≤ 2 * κ := by grw [pow_succ', le]
  obtain ⟨c, rfl, mem⟩ := foot.exists_cuspPosition bound.discrLE
  exact ⟨c, mem, foot.hodgeNormsComparable.mono cost, fun _ => foot.isShortBasis bound.discrLE⟩
theorem exists_isThick (hy : y ∈ D.domain) : ∃ κ, D.IsThick κ y := by
  obtain ⟨μ, pos, le : ∀ a ≠ 0, μ ≤ D.hodgeNormSq y (Int.cast ∘ a)⟩ :=
    (posDef_hodgeForm hy).exists_pos_le_dotProduct_intCast
  refine ⟨max 1 μ⁻¹, hy, le_max_left .., fun a ne => ?_⟩
  grw [← le a ne, ← le_max_right, inv_mul_cancel₀ pos.ne']
theorem exists_cuspPosition (disc : D.DiscrLE σ s) (hy : y ∈ D.domain) :
    ∃ c : D.CuspPosition y (σ (s + 30)),
      ∀ P, y ∈ D.siegelSet P (σ (s + 60)) → D.IsShortBasis P c.x (σ (s + 71)) :=
  have ⟨_, thick⟩ := exists_isThick hy
  have ⟨c, _, _, short⟩ := (isSmallSlice_top disc hy).exists_cuspPosition_of_isThick thick
  ⟨c, short⟩
end HermitianDatum
end
end

-- Lib.Hermitian.Model.Image
section
open Matrix MvPolynomial Set Topology
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}
namespace Model
variable (P : D.Model)
theorem proportional_act {γ : D.aut} (hγ : γ ∈ P.Γ) (hy : y ∈ D.domain) :
    Proportional (P.θ y) (P.θ (γ • y)) :=
  (P.proportional_iff y hy _ (act_mem_domain γ hy)).2 ⟨γ, hγ, rfl⟩
theorem continuousOn_θ : ContinuousOn P.θ D.domain :=
  continuousOn_pi.2 fun i => (P.isHolomorphic i).continuousOn
theorem isImmersed_cone_slice (hU : D.IsNormalisedSubalgebra U y) :
    (coneOver P.θ (D.slice U y)).IsImmersed (D.sliceDim U + 1) :=
  hU.nonempty_sliceChart.elim fun χ => χ.isImmersed_coneOver (self_mem_slice hU.mem)
    fun _ => P.isLocalEmbedding.isProjectiveImmersionAt χ (sep_subset ..)
@[simp] theorem coe_smul (γ : P.Γ) (y : D.domain) : (γ • y).1 = γ.1 • y.1 := rfl
instance : ContinuousConstSMul P.Γ D.domain :=
  ⟨fun _ => (continuous_const.matrix_mulVec continuous_subtype_val).subtype_mk _⟩
theorem isUniformization : IsUniformization P.Γ fun y : D.domain => P.θ y :=
  P.isLocalEmbedding.isUniformization P.isSemiproperAt
    (fun y y' => (P.proportional_iff y y.2 y' y'.2).trans (by simp [Subtype.ext_iff]))
    fun y γ fixed => Subtype.ext
      (eq_one_of_act_eq le_rfl (P.le_congruenceSubgroup γ.2) y.2 congr($fixed))
end Model
end HermitianDatum
end

-- Lib.Definable.SmallSet
section
open MvPolynomial Set Filter Topology
namespace Size
variable {ι : Type} {σ : GrowthScale} {s g g' : ℕ} {A B : Set (ι → ℂ)}
abbrev IsSmallConstructible (g : ℕ) (A : Set (ι → ℂ)) : Prop :=
  IsConstructibleOfSize g (smallPolyRoots g ∅) A
namespace IsSmallConstructible
theorem mono (hA : IsSmallConstructible g A) (hg : g ≤ g') : IsSmallConstructible g' A :=
  IsConstructibleOfSize.mono hA hg (smallPolyRoots_mono hg Subset.rfl)
theorem of_le (hA : IsSmallConstructible (σ s) A) {t : ℕ} (hst : s ≤ t) :
    IsSmallConstructible (σ t) A :=
  hA.mono (σ.mono hst)
end IsSmallConstructible
theorem IsConstructibleOfSize.mem_smallPolyRoots_of_countable [Fintype ι] {S : Set ℂ} {y}
    (hA : IsConstructibleOfSize (σ s) S A) (hS : S.Finite) (card : Fintype.card ι ≤ σ.dim s)
    (countable : A.Countable) (hy : y ∈ A) (i : ι) : y i ∈ smallPolyRoots (σ (s + 8)) S :=
  mem_smallPolyRoots_of_forall_isArc hS card fun γ arc ↦ arc.eventually_eq_of_countable
    (countable.image (· i)) (arc.keeps.mono fun t alike ↦ ⟨γ t, hA y _ alike hy, rfl⟩)
end Size
end
