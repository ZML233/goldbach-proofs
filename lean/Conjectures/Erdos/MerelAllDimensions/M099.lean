import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M088
import Conjectures.Erdos.MerelAllDimensions.M098

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Lie.Automorphism.InnerGroup
section
open Matrix Module.End NormedSpace Submodule
theorem Matrix.exp_mulVec_eq_of_mulVec_eq {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι]
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] {A B : Matrix ι ι 𝕜}
    (unit : IsUnit (exp A)) (unit' : IsUnit (exp B)) (commute : Commute B A) {x}
    (agree : A *ᵥ x = B *ᵥ x) : exp A *ᵥ x = exp B *ᵥ x := by
  have powers (k : ℕ) : A ^ k *ᵥ x = B ^ k *ᵥ x := by
    simpa [← mulVec_mulVec, sub_mulVec, agree, sub_eq_zero, eq_comm] using
      (have eqStep1 := commute.geom_sum₂_mul k; congr(($eqStep1) *ᵥ x))
  exact (hasSum_exp_mulVec unit x).unique (by simpa only [powers] using hasSum_exp_mulVec unit' x)
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
  {𝔥 : Submodule K (Fin n → K)}
namespace IsSemisimpleSubalgebra
variable (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) {g u : GL (Fin n) K}
def innerGroup : Subgroup (GL (Fin n) K) where
  carrier := {g | ∃ e ∈ L.elementaryGroup 𝔥, ∀ x ∈ 𝔥, e.1 *ᵥ x = g.1 *ᵥ x}
  one_mem' := ⟨1, one_mem _, fun _ _ ↦ rfl⟩
  mul_mem' := fun ⟨e, he, agrees⟩ ⟨e', he', agrees'⟩ ↦ ⟨e * e', mul_mem he he', fun x hx ↦ by
    simp only [Units.val_mul, ← mulVec_mulVec, ← agrees' x hx,
      agrees _ (mulVec_mem_of_mem_elementaryGroup h𝔥.ad_mem he' x hx)]⟩
  inv_mem' := fun {g} ⟨e, he, agrees⟩ ↦ ⟨e⁻¹, inv_mem he, fun x hx ↦
    (eq_inv_smul_iff (g := g)).2 <| (agrees _
      (mulVec_mem_of_mem_elementaryGroup h𝔥.ad_mem (inv_mem he) x hx)).symm.trans
      (smul_inv_smul e x)⟩
omit [CharZero K] in
theorem innerGroup_le_of_eq_top (top : 𝔥 = ⊤) : h𝔥.innerGroup ≤ L.elementaryGroup ⊤ := by
  subst top
  rintro g ⟨e, he, agrees⟩
  rwa [← Units.ext (ext_iff_mulVec.2 (agrees · trivial))]
variable [IsAlgClosed K]
theorem mem_innerGroup_of_eqOn_cartan (hg : g ∈ L.autGroup K) (stable : ∀ x ∈ 𝔥, g.1 *ᵥ x ∈ 𝔥)
    {𝔰} (cartan : L.IsCartanIn 𝔥 𝔰) (hu : u ∈ L.elementaryGroup 𝔥.normalizer)
    (agree : ∀ x ∈ 𝔰, g.1 *ᵥ x = u.1 *ᵥ x) : g ∈ h𝔥.innerGroup := by
  obtain ⟨F, rfl⟩ := cartan.exists_cartan_eq h𝔥
  obtain ⟨t, ht, g_eq : g.1 * F.φ = F.φ * t.1⟩ := F.exists_mem_autGroup_restrict hg stable
  obtain ⟨s, hs, u_eq : u.1 * F.φ = F.φ * s.1⟩ := F.exists_restrict_mem_elementaryGroup hu
  obtain ⟨r, rfl : s * r = t⟩ := mul_left_surjective s t
  have hr : r ∈ F.H.autGroup K := (mul_mem_cancel_left (elementaryGroup_le_autGroup hs)).1 ht
  have coweights (ν) : r.1 *ᵥ F.H.coweight K ν = F.H.coweight K ν :=
    mulVec_injective_of_isUnit s.isUnit <| F.injective <| by
      simpa [g_eq, u_eq] using agree (F.φ *ᵥ _) (F.coweight_mem_cartan ν)
  have torus : r ∈ F.H.torus K :=
    F.H.induces_one_iff.1 ⟨hr, fun ne ν ↦ not_imp_comm.1
      ((F.H.mulVec_coweight_eq_iff_apply_eq_zero hr).1 (coweights ν) _ _) ne⟩
  obtain ⟨e, he, lifts⟩ := F.exists_elementary (mul_mem hs (F.H.torus_le_elementaryGroup torus))
  exact ⟨e, he, by simp [← F.range_eq, lifts, g_eq, -Units.val_mul]⟩
end IsSemisimpleSubalgebra
variable [IsAlgClosed K] (hL : L.IsKilling) {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {g : GL (Fin n) 𝕜} (hg : g ∈ L.autGroup 𝕜) {a : Fin n → 𝕜} (exp_eq : exp (L.ad 𝕜 a) = g)
  (φ : 𝕜 →+* K)
include hL hg exp_eq
theorem IsKilling.map_mem_innerGroup_of_exp_eq (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (ha : φ ∘ a ∈ 𝔥.normalizer) (stable : ∀ x ∈ 𝔥, g.1.map φ *ᵥ x ∈ 𝔥) :
    g.map φ ∈ h𝔥.innerGroup := by
  obtain ⟨s, e, rfl, semisimple, nilpotent, polynomial, commute⟩ :=
    hL.exists_eq_isSemisimple_add_isNilpotent a
  have he : φ ∘ e ∈ 𝔥.normalizer := mulVec_mem_of_mem_adjoin_singleton
    (by simpa only [map_ad, Set.image_singleton] using map_mem_adjoin φ polynomial) ha
  have hs : φ ∘ s ∈ 𝔥.normalizer :=
    (add_mem_cancel_right he).1 (by simpa [Function.comp_def, Pi.add_def] using ha)
  have hu : (L.expAdUnit e).map φ ∈ L.elementaryGroup 𝔥.normalizer :=
    Set.mem_of_eq_of_mem (map_expAdUnit φ nilpotent) (expAdUnit_mem_elementaryGroup he)
  have exp_e : exp (L.ad 𝕜 e) = L.expAdUnit e := by
    have zero : L.ad 𝕜 e ^ n = 0 := ad_pow_eq_zero nilpotent
    rw [val_expAdUnit_eq_sum zero, exp_eq_sum_of_pow_eq_zero 𝕜 zero]
  have agree (x) (hx : ⁅s, x⁆ = 0) : g.1 *ᵥ x = (L.expAdUnit e).1 *ᵥ x := by
    rw [← exp_eq, ← exp_e]
    exact exp_mulVec_eq_of_mulVec_eq (exp_eq ▸ g.isUnit) (by simp [exp_e])
      (commute_ad_of_lie_eq_zero commute) (by simp [add_mulVec, hx])
  have agree_map (x) (hx : ⁅φ ∘ s, x⁆ = 0) : g.1.map φ *ᵥ x = (L.expAdUnit e).1.map φ *ᵥ x := by
    let := φ.toAlgebra
    exact map_mulVec_eq_of_mem_piBaseChange (V := L.kerAd s) agree
      (by rwa [piBaseChange_ker, map_ad])
  obtain ⟨F, central⟩ := h𝔥.exists_mem_centralizer_cartan hs (isSemisimple_ad_comp φ semisimple)
  exact h𝔥.mem_innerGroup_of_eqOn_cartan (IsHom.map hg φ) stable F.isCartanIn hu
    fun x hx ↦ agree_map x (central x hx)
end LieLattice
end

-- Lib.Lie.Norm.Basic
section
open Matrix
noncomputable section
namespace Matrix.GeneralLinearGroup
variable {R : Type*} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem inv_mulVec_mulVec (g : GL ι R) (y : ι → R) : g⁻¹.1 *ᵥ g.1 *ᵥ y = y := inv_smul_smul g y
theorem mulVec_inv_mulVec (g : GL ι R) (y : ι → R) : g.1 *ᵥ g⁻¹.1 *ᵥ y = y := smul_inv_smul g y
theorem inv_mulVec_eq_iff {g : GL ι R} {y z : ι → R} : g⁻¹.1 *ᵥ y = z ↔ g.1 *ᵥ z = y :=
  (inv_smul_eq_iff (g := g)).trans eq_comm
end Matrix.GeneralLinearGroup
namespace LieLattice
variable {n : ℕ} (L : LieLattice n) {K : Type} [Field K]
structure HasGoodReductionUpTo (v : AbsoluteValue K ℝ) (d : ℕ) (b : ℝ) : Prop where
  dim_lt : n < d
  one_le : 1 ≤ b * v ((2 * d).factorial * (L.killing ℤ).det.natAbs : ℕ)
variable {L} {v : AbsoluteValue K ℝ} [Fact (IsNonarchimedean v)] {d : ℕ} {b b' : ℝ}
  {x y : Fin n → K}
theorem HasGoodReductionUpTo.of_factorial_mul_det_killing_dvd [CharZero K] {q : ℕ}
    (dim_lt : n < d) (pos : 0 < q)
    (dvd : (2 * d).factorial * (L.killing ℤ).det.natAbs ∣ q) :
    L.HasGoodReductionUpTo v d (v q)⁻¹ := by
  refine ⟨dim_lt, (one_le_inv_mul₀ (v.pos (mod_cast pos.ne'))).2 ?_⟩
  exact IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd
theorem matrixNorm_ad_le : v.matrixNorm (L.ad K x) ≤ v.supNorm x := by
  rw [L.ad_eq_sum]
  refine v.matrixNorm_sum_le_of_forall_le v.supNorm_nonneg fun i _ ↦ ?_
  grw [v.matrixNorm_smul, v.matrixNorm_map_intCast_le_one, mul_one, v.le_supNorm]
theorem supNorm_lie_le : v.supNorm ⁅x, y⁆ ≤ v.supNorm x * v.supNorm y :=
  v.supNorm_mulVec_le_of_le matrixNorm_ad_le y
theorem abs_killing_le_matrixNorm_ad :
    v (x ⬝ᵥ L.killing K *ᵥ y) ≤ v.matrixNorm (L.ad K x) * v.supNorm y := by
  grw [L.dotProduct_killing_mulVec_eq_trace, v.apply_trace_le_matrixNorm,
    v.matrixNorm_mul_le_mul le_rfl matrixNorm_ad_le]
theorem abs_killing_le_supNorm :
    v (x ⬝ᵥ L.killing K *ᵥ y) ≤ v.supNorm x * v.supNorm y :=
  abs_killing_le_matrixNorm_ad.trans (mul_le_mul_of_nonneg_right matrixNorm_ad_le v.supNorm_nonneg)
omit [Fact (IsNonarchimedean v)] in
theorem supNorm_killing_mulVec_le_of_abs_le {r : ℝ} (nonneg : 0 ≤ r)
    (le : ∀ y, v (x ⬝ᵥ L.killing K *ᵥ y) ≤ r * v.supNorm y) : v.supNorm (L.killing K *ᵥ x) ≤ r :=
  (v.supNorm_le_iff nonneg).2 fun i ↦ by
    simpa only [L.killing_comm x, single_one_dotProduct, v.supNorm_single, map_one, mul_one] using
      le (Pi.single i 1)
open LieModule LieSubalgebra in
theorem abs_killing_le_of_commute [IsAlgClosed K] {h} {r : ℝ} (commute : ⁅h, y⁆ = 0)
    (nonneg : 0 ≤ r) (le : ∀ c ∈ spectrum K (L.ad K h), v c ≤ r) :
    v (h ⬝ᵥ L.killing K *ᵥ y) ≤ r * v.supNorm y := by
  let A := lieSpan K _ {h, y}
  have : IsLieAbelian A :=
    isLieAbelian_lieSpan_iff.2 (by simp [commute, lie_eq_zero_comm.1 commute])
  let h' : A := ⟨h, subset_lieSpan (by simp)⟩
  let y' : A := ⟨y, subset_lieSpan (by simp)⟩
  have weights : killingForm K _ h y =
      ∑ χ : Weight K A _, Module.finrank K (genWeightSpace _ χ) • (χ h' * χ y') :=
    traceForm_eq_sum_finrank_nsmul_mul K A _ h' y'
  rw [← killingForm_eq, weights]
  have ultra : IsNonarchimedean v := Fact.out
  refine ultra.abs_sum_le_of_forall_le (mul_nonneg nonneg v.supNorm_nonneg) fun χ _ ↦ ?_
  obtain ⟨x, ne, eigen⟩ := exists_forall_lie_eq_smul K A _ χ
  have mem (a : A) : χ a ∈ spectrum K (L.ad K a) :=
    mem_spectrum_iff_exists_mulVec_eq.2 ⟨x, ne, eigen a⟩
  grw [ultra.nsmul_le (by simp [mul_nonneg]), map_mul, le _ (mem h'),
    abs_le_matrixNorm_of_mem_spectrum (mem y'), matrixNorm_ad_le]
namespace HasGoodReductionUpTo
variable (hL : L.HasGoodReductionUpTo v d b)
include hL
omit [Fact (IsNonarchimedean v)] in
theorem mono (le : b ≤ b') : L.HasGoodReductionUpTo v d b' where
  dim_lt := hL.dim_lt
  one_le := hL.one_le.trans (by gcongr)
omit [Fact (IsNonarchimedean v)] in
theorem bound_pos : 0 < b := pos_of_mul_pos_left (one_pos.trans_le hL.one_le) (v.nonneg _)
theorem one_le_mul_abs_of_dvd {k : ℕ} (dvd : k ∣ (2 * d).factorial * (L.killing ℤ).det.natAbs) :
    1 ≤ b * v k := by
  have pos := hL.bound_pos
  grw [← IsNonarchimedean.abs_natCast_le_of_dvd Fact.out dvd, ← hL.one_le]
omit [Fact (IsNonarchimedean v)] in
theorem isKilling : L.IsKilling := fun zero => by
  simpa [zero, one_pos.not_ge] using hL.one_le
theorem inv_abs_intCast_le {k : ℤ} (ne : k ≠ 0) (le : k.natAbs ≤ 2 * d) : (v k)⁻¹ ≤ b := by
  rw [← v.apply_natAbs_eq]
  have dvd : k.natAbs ∣ (2 * d).factorial := Nat.dvd_factorial (Int.natAbs_pos.2 ne) le
  have one_le : 1 ≤ b * v k.natAbs := hL.one_le_mul_abs_of_dvd (dvd.mul_right _)
  simpa using mul_inv_le_of_le_mul₀ (v.nonneg _) hL.bound_pos.le one_le
theorem one_le_bound : 1 ≤ b := by simpa using hL.one_le_mul_abs_of_dvd (one_dvd _)
theorem abs_le_mul_abs_natCast_mul {k : ℕ} (dvd : k ∣ (2 * d).factorial) (x : K) :
    v x ≤ b * v (k * x) := by
  have unit : 1 ≤ b * v k := hL.one_le_mul_abs_of_dvd (dvd.mul_right _)
  grw [map_mul, ← mul_assoc, ← unit, one_mul]
theorem supNorm_le_mul_supNorm_killing : v.supNorm x ≤ b * v.supNorm (L.killing K *ᵥ x) := by
  have pos := hL.bound_pos
  have det : 1 ≤ b * v (L.killing ℤ).det := by
    rw [← v.apply_natAbs_eq]
    exact hL.one_le_mul_abs_of_dvd (dvd_mul_left ..)
  have cramer : v (L.killing ℤ).det * v.supNorm x ≤ v.supNorm (L.killing K *ᵥ x) :=
    L.map_killing (Int.castRingHom K) ▸ v.abs_det_mul_supNorm_le _ x
  grw [← cramer, ← mul_assoc]
  exact le_mul_of_one_le_left v.supNorm_nonneg det
theorem supNorm_le_mul_matrixNorm_ad : v.supNorm x ≤ b * v.matrixNorm (L.ad K x) := by
  have pos := hL.bound_pos
  grw [hL.supNorm_le_mul_supNorm_killing,
    supNorm_killing_mulVec_le_of_abs_le v.matrixNorm_nonneg fun _ ↦ abs_killing_le_matrixNorm_ad]
end HasGoodReductionUpTo
end LieLattice
end
end

-- Lib.Lie.Subalgebra.Reductive
section
open Matrix Submodule
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K]
  {V : Submodule K (Fin n → K)} {a : Fin n → K}
theorem mem_centralizer_iff_le_degreePart : a ∈ V.centralizer ↔ V ≤ L.degreePart a 0 := by
  simp [mem_transporter', IsConcreteLE.le_iff, mem_degreePart]
variable [CharZero K]
theorem IsSemisimpleSubalgebra.disjoint_degreeGE_one (hV : L.IsSemisimpleSubalgebra V)
    (nonneg : V ≤ L.degreeGE a 0) : Disjoint V (L.degreeGE a 1) :=
  hV.nondegenerate.mono_right fun _ hx ↦
    mem_killingPerp.2 fun _ hy ↦ killing_eq_zero_of_mem_degrees (nonneg hy) hx
omit [CharZero K] in
theorem proj_mem_degrees (normal : a ∈ V.normalizer) {S x} (hx : x ∈ L.degrees a S) :
    L.proj V *ᵥ x ∈ V ⊓ L.degrees a S :=
  ⟨orthogonalProj_mem x, mulVec_mem_degrees (commute_ad_proj normal).symm hx⟩
theorem IsSemisimpleSubalgebra.exists_neg_mem_degreePart (hV : L.IsSemisimpleSubalgebra V) {S}
    (graded : V ≤ L.degrees a S) (normal : a ∈ V.normalizer) (moves : a ∉ V.centralizer) :
    ∃ j < 0, ∃ x ∈ V ⊓ L.degreePart a j, x ≠ 0 := by
  contrapose! moves with none
  have parts : L.degrees a S ≤ (L.degreeGE a 0).comap (L.proj V).mulVecLin := by
    refine degrees_le.2 fun j _ x hx ↦ ?_
    obtain neg | nonneg := lt_or_ge j 0
    · simp [none j neg _ (proj_mem_degrees normal hx)]
    · exact mem_degrees_of_subset (proj_mem_degrees normal hx).2
  have nonneg : V ≤ L.degreeGE a 0 := fun x hx ↦ by
    simpa [hV.nondegenerate.orthogonalProj_eq_self_iff.2 hx] using parts (graded hx)
  exact fun x hx ↦
    (hV.disjoint_degreeGE_one nonneg).le_bot ⟨normal x hx, lie_mem_degreeGE_one (nonneg hx)⟩
variable (hL : L.IsKilling)
include hL
theorem IsKilling.nondegenerateOn_inf_kerAd (hV : (L.killing K).NondegenerateOn V)
    (semisimple : Module.End.IsSemisimple (L.ad K a).mulVecLin) (normal : a ∈ V.normalizer) :
    (L.killing K).NondegenerateOn (V ⊓ L.kerAd a) := disjoint_def.2 fun y hy perp ↦ by
  obtain ⟨w, rfl⟩ := exists_lie_eq_of_killing_eq_zero (e := a) hL fun b hb ↦ by
    rw [killing_comm, ← hV.dotProduct_orthogonalProj hy.1, killing_comm]
    exact mem_killingPerp.1 perp _ (proj_mem_inf_kerAd normal hb)
  simpa using semisimple.apply_eq_zero_of_apply_apply (v := w) (by simpa using hy.2)
end LieLattice
end

-- Lib.Lie.Norm.Grading
alias Up0479_zpow_neg := zpow_neg
section
open Matrix Submodule AbsoluteValue
namespace LieLattice
variable {n d : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {v : AbsoluteValue K ℝ}
  [Fact (IsNonarchimedean v)] {h y : Fin n → K} {b r : ℝ} {c : ℕ}
  {A : Matrix (Fin n) (Fin n) K}
theorem IsBoundedGrading.supNorm_mulVec_le (grading : L.IsBoundedGrading c h)
    (le : ∀ i : ℤ, |i| ≤ c → v.supNorm (A *ᵥ L.degreeProj h i *ᵥ y) ≤ r) :
    v.supNorm (A *ᵥ y) ≤ r := by
  rw [← grading.sum_degreeProj_mulVec y, mulVec_sum]
  exact supNorm_sum_le_of_forall_le
    (supNorm_nonneg.trans (le 0 (by simp))) fun i hi ↦ le i (by grind)
omit [CharZero K] in
theorem IsGradingElement.supNorm_killing_mulVec_le [IsAlgClosed K] {V}
    (grading : L.IsGradingElement h) (regular : (L.killing K).NondegenerateOn V)
    (mem : h ∈ V ⊓ V.centralizer) : v.supNorm (L.killing K *ᵥ h) ≤ v.matrixNorm (L.proj V) := by
  refine supNorm_killing_mulVec_le_of_abs_le matrixNorm_nonneg fun e ↦ ?_
  have integral (c) (hc : c ∈ spectrum K (L.ad K h)) : v c ≤ 1 := by
    obtain ⟨k, -, rfl⟩ := grading.isDiagonalizable.spectrum_subset hc
    exact apply_intCast_le_one k
  have commute : ⁅h, L.proj V *ᵥ e⁆ = 0 := mem.2 _ (orthogonalProj_mem e)
  calc v (h ⬝ᵥ L.killing K *ᵥ e) = v (h ⬝ᵥ L.killing K *ᵥ L.proj V *ᵥ e) := by
        rw [regular.dotProduct_orthogonalProj mem.1]
    _ ≤ v.supNorm (L.proj V *ᵥ e) := by
        simpa using abs_killing_le_of_commute commute zero_le_one integral
    _ ≤ _ := supNorm_mulVec_le e
namespace HasGoodReductionUpTo
variable (hL : L.HasGoodReductionUpTo v d b) (le : v.supNorm h ≤ b)
  (grading : L.IsBoundedGrading c h) (c_le : c ≤ d)
include hL le grading c_le
theorem supNorm_degreeProj_le (i : ℤ) (y : Fin n → K) :
    v.supNorm (L.degreeProj h i *ᵥ y) ≤ b ^ (4 * c) * v.supNorm y := by
  have one_le := hL.one_le_bound
  obtain large | i_le := lt_or_ge (c : ℤ) |i|
  · rw [degreeProj_mulVec_eq_zero (grading.ge trivial) (by grind), supNorm_eq_zero.2 rfl]
    exact mul_nonneg (by positivity) supNorm_nonneg
  refine supNorm_mulVec_le_of_le ?_ y
  let others := (Finset.Icc (-c : ℤ) c).erase i
  have factor (j) (hj : j ∈ others) : b / v (i - j) ≤ b ^ 2 := by
    have inv_le : (v (i - j))⁻¹ ≤ b :=
      mod_cast hL.inv_abs_intCast_le (k := i - j) (by grind) (by grind)
    grw [div_eq_mul_inv, inv_le, sq]
  have diagonal := grading.isDiagonalizable
  rw [← Finset.coe_Icc] at diagonal
  classical
  calc _ ≤ ∏ j ∈ others, b / v (i - j) := by
        simpa [Finset.filter_ne'] using! diagonal.matrixNorm_eigenProj_le
          (matrixNorm_ad_le.trans le) (fun j ↦ (apply_intCast_le_one j).trans one_le) i
    _ ≤ ∏ _ ∈ others, b ^ 2 := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) factor
    _ = b ^ (4 * c) := by
        rw [Finset.prod_const, ← pow_mul, Finset.card_erase_of_mem (by grind), Int.card_Icc]
        grind
theorem supNorm_mulVec_le_of_homogeneous {S} (mem : y ∈ L.degrees h S) (nonneg : 0 ≤ r)
    (homogeneous : ∀ k ∈ S, ∀ x ∈ L.degreePart h k, v.supNorm (A *ᵥ x) ≤ r * v.supNorm x) :
    v.supNorm (A *ᵥ y) ≤ b ^ (4 * c) * r * v.supNorm y := by
  refine grading.supNorm_mulVec_le fun k _ ↦ ?_
  by_cases hk : k ∈ S
  · grw [homogeneous k hk _ (grading.degreeProj_mulVec_mem k y), mul_comm _ r, mul_assoc,
      hL.supNorm_degreeProj_le le grading c_le]
  · rw [degreeProj_mulVec_eq_zero mem hk, mulVec_zero, supNorm_eq_zero.2 rfl]
    exact mul_nonneg (by positivity [hL.bound_pos]) supNorm_nonneg
theorem matrixNorm_le_of_homogeneous (nonneg : 0 ≤ r)
    (homogeneous : ∀ k ∈ Set.Icc (-c : ℤ) c, ∀ x ∈ L.degreePart h k,
      v.supNorm (A *ᵥ x) ≤ r * v.supNorm x) : v.matrixNorm A ≤ b ^ (4 * c) * r :=
  matrixNorm_le_of_forall_supNorm_mulVec_le (by positivity [hL.bound_pos]) fun _ ↦
    hL.supNorm_mulVec_le_of_homogeneous le grading c_le (grading.ge trivial) nonneg homogeneous
theorem isBoundedWithInverse_gradingCocharacter {t : Kˣ} (upper : v t ≤ r) (lower : (v t)⁻¹ ≤ r) :
    v.IsBoundedWithInverse (b ^ (4 * c) * r ^ c) (L.gradingCocharacter h t) := by
  have nonneg : 0 ≤ r := (v.nonneg _).trans upper
  have bound {t : Kˣ} (upper : v t ≤ r) (lower : (v t)⁻¹ ≤ r) :
      v.matrixNorm (L.gradingCocharacter h t).1 ≤ b ^ (4 * c) * r ^ c := by
    refine hL.matrixNorm_le_of_homogeneous le grading c_le (by positivity) fun k hk x hx ↦ ?_
    have power : v t ^ k ≤ r ^ c := by
      obtain small | large := le_total (v t) 1
      · grw [zpow_le_zpow_right_of_le_one₀ (v.pos t.ne_zero) small hk.1,
          Up0479_zpow_neg, zpow_natCast, ← inv_pow, lower]
      · grw [hk.2, zpow_natCast, upper]
    grw [gradingCocharacter_mulVec grading hx, supNorm_smul, map_zpow₀, power]
    exact supNorm_nonneg
  exact ⟨bound upper lower, map_inv (L.gradingCocharacter h) t ▸ bound (by simpa) (by simpa)⟩
theorem supNorm_gradingCocharacter_le {t : Kˣ} (t_le : v t ≤ 1) {i : ℤ} (ge : y ∈ L.degreeGE h i) :
    v.supNorm ((L.gradingCocharacter h t).1 *ᵥ y) ≤ b ^ (4 * c) * (v t ^ i * v.supNorm y) := by
  rw [← mul_assoc]
  refine hL.supNorm_mulVec_le_of_homogeneous le grading c_le ge (by positivity) fun k hk x hx ↦ ?_
  grw [gradingCocharacter_mulVec grading hx, supNorm_smul, map_zpow₀,
    zpow_le_zpow_right_of_le_one₀ (v.pos t.ne_zero) t_le hk]
  exact supNorm_nonneg
end HasGoodReductionUpTo
end LieLattice
end

-- Lib.Lie.Padic.NearIdentity
section
open Matrix Padic NormedSpace
open scoped Norms.Elementwise
namespace LieLattice.IsKilling
variable {n p : ℕ} [Fact p.Prime] {L : LieLattice n} (hL : L.IsKilling)
include hL
variable {g : GL (Fin n) ℚ_[p]} (hg : g ∈ L.autGroup ℚ_[p]) (close : ‖g.1 - 1‖ < 1 / p)
include hg close
theorem exists_exp_ad_eq : ∃ a, HasPadicLog p g.1 (L.ad ℚ_[p] a) ∧ exp (L.ad ℚ_[p] a) = g :=
  have ⟨a, log⟩ :=
    hL.exists_hasPadicLog_ad hg (exists_hasPadicLog_of_pow one_pos (by rwa [pow_one]))
  ⟨a, log, (exp_eq_of_hasPadicLog close log).2⟩
variable {K : Type} [Field K] (φ : ℚ_[p] →+* K)
open Algebra in
theorem exists_adjoin_pow_eq : ∃ z, ∀ i > 0, adjoin K {g.1.map φ ^ i} = adjoin K {L.ad K z} := by
  obtain ⟨a, log, -⟩ := hL.exists_exp_ad_eq hg close
  refine ⟨φ ∘ a, fun i pos ↦ ?_⟩
  have mem : g.1 ^ i ∈ adjoin ℚ_[p] {L.ad ℚ_[p] a} := pow_mem (log.self_mem_adjoin close) i
  have mem' : L.ad ℚ_[p] a ∈ adjoin ℚ_[p] {g.1 ^ i} := log.mem_adjoin_pow pos
  simpa [le_antisymm_iff, adjoin_le_iff, map_ad, Matrix.map_pow] using
    And.intro (map_mem_adjoin φ mem) (map_mem_adjoin φ mem')
variable [CharZero K] [IsAlgClosed K]
theorem map_mem_innerGroup_of_norm_lt {𝔥 : Submodule K (Fin n → K)}
    (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) (stable : ∀ x ∈ 𝔥, g.1.map φ *ᵥ x ∈ 𝔥) :
    g.map φ ∈ h𝔥.innerGroup := by
  obtain ⟨a, log, exp_eq⟩ := hL.exists_exp_ad_eq hg close
  have normalizes : φ ∘ a ∈ 𝔥.normalizer := mulVec_mem_of_mem_adjoin_singleton
    (by simpa only [map_ad, Set.image_singleton] using map_mem_adjoin φ log.mem_adjoin) stable
  exact hL.map_mem_innerGroup_of_exp_eq hg exp_eq φ h𝔥 normalizes stable
theorem map_mem_elementaryGroup : g.map φ ∈ L.elementaryGroup ⊤ :=
  hL.isSemisimpleSubalgebra_top.innerGroup_le_of_eq_top rfl <|
    hL.map_mem_innerGroup_of_norm_lt hg close φ _ (by simp)
end LieLattice.IsKilling
end

-- Lib.Lie.Root.SubalgebraRoots
section
open Matrix Submodule
theorem LieLattice.IsSemisimpleSubalgebra.adLieSpan_self {n : ℕ} {L : LieLattice n} {K : Type}
    [Field K] {U : Submodule K (Fin n → K)} {a}
    (hP : L.IsSemisimpleSubalgebra (U.adLieSpan (K ∙ a))) :
    (U.adLieSpan (K ∙ a)).adLieSpan (K ∙ a) = U.adLieSpan (K ∙ a) := by
  have ideal := hP.ad_mem.isIdeal_adLieSpan mem_adLieSpan
  refine ideal.le.antisymm (adLieSpan_le isSubalgebra_adLieSpan ?_ le_adLieSpan)
  exact le_normalizer_adLieSpan.trans (hP.normalizer_le_of_isIdeal ideal)
namespace LieLattice.Frame
variable {n m : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K]
  {𝔥 V : Submodule K (Fin n → K)} (F : L.Frame K 𝔥 m) {ν : Fin F.H.rank → ℤ}
theorem compactPart_eq_bot (generates : 𝔥.adLieSpan (K ∙ F.coweight ν) = 𝔥) :
    F.H.compactPart K ν = ⊥ := by
  let H := F.H
  have generates : adLieSpan ⊤ (K ∙ H.coweight K ν) = ⊤ := by
    apply map_injective_of_injective (f := F.φ.mulVecLin) F.injective
    rwa [F.isHom.map_adLieSpan, map_span, Set.image_singleton, mulVecLin_apply,
      Submodule.map_top, F.range_eq]
  have commutes : H.coweight K ν ∈ (H.compactPart K ν).centralizer := fun _ hx ↦
    H.coweight_lie_eq_zero_iff.2 (H.compactPart_le_weightSpace_degree_zero hx)
  have central : H.compactPart K ν ≤ (adLieSpan ⊤ (K ∙ H.coweight K ν)).centralizer :=
    le_centralizer_adLieSpan (H.isIdeal_compactPart ν).normalizes commutes
  exact eq_bot_iff.2 fun x hx ↦ H.isKilling.eq_zero_of_forall_lie_eq_zero fun z ↦
    central hx z (generates.ge trivial)
theorem exists_weylOrbit_conjugates {μ S} (graded : L.IsGradingElement μ S)
    (normal : μ ∈ 𝔥.normalizer) : ∃ ν, ∀ w : F.H.weylGroup, ∃ g ∈ L.elementaryGroup 𝔥,
      g.1 *ᵥ μ - F.coweight (w ν) ∈ 𝔥.centralizer := by
  obtain ⟨s, mem, acts⟩ := F.isSemisimpleSubalgebra.exists_sub_mem_centralizer normal
  obtain ⟨g, hg, ν, rfl⟩ := F.exists_eq_conj_coweight mem graded acts
  refine ⟨ν, fun w ↦ ?_⟩
  obtain ⟨k, hk, lifts⟩ := F.exists_mem_elementaryGroup w
  have mem : k * g⁻¹ ∈ L.elementaryGroup 𝔥 := mul_mem hk (inv_mem hg)
  have eq : (k * g⁻¹).1 *ᵥ (F.conj hg).coweight ν = F.coweight (w ν) := by
    simp [← lifts, coweight_apply, Matrix.mul_assoc]
  exact ⟨_, mem, eq ▸ mulVec_sub_mem_centralizer mem acts⟩
end LieLattice.Frame
end

-- Lib.Chevalley.Group.CocharacterConjugacy
section
open Matrix MulAction
noncomputable section
namespace MinusculeChevalleyLattice
open ChevalleyLattice
variable {n d : ℕ} {H : MinusculeChevalleyLattice n d} {R : Type} [CommRing R]
    {u : GL (Fin n) R}
variable (H R) in
abbrev conjClassStabilizer : Subgroup (GL (Fin n) R) := H.classStabilizer R (.perp H.μ)
theorem opposite_conjClassStabilizer :
    H.opposite.conjClassStabilizer R = H.conjClassStabilizer R := by
  change H.classStabilizer R (.perp (-H.μ)) = H.classStabilizer R (.perp H.μ)
  rw [AddSubgroup.perp_neg]
theorem exists_elementaryGroup_mul_levi_eq [IsLocalRing R] (hR : H.IsLargeCharacteristic R)
    (hu : u ∈ H.conjClassStabilizer R) : ∃ a ∈ H.elementaryGroup ⊤, ∃ m ∈ H.levi R H.μ, a * m = u :=
  exists_mul_eq_of_mem_sup
    (hR.mem_elementaryGroup_sup_gradedAut (IsLocalRing.residue R) hu.1 (hu.2 _ _))
variable {K : Type} [Field K] [CharZero K] {g : GL (Fin n) K}
theorem mem_conjClassStabilizer_iff : g ∈ H.conjClassStabilizer K ↔ g ∈ H.autGroup K ∧
    g.1 *ᵥ H.coweight _ H.μ ∈ orbit (H.elementaryGroup (R := K) ⊤) (H.coweight K H.μ) := by
  refine ⟨fun hg ↦ ⟨hg.1, ?_⟩, fun ⟨hg, ⟨u, hu⟩, (eq : u.1 *ᵥ _ = _)⟩ ↦ ?_⟩
  · obtain ⟨u, hu, a, ha, rfl⟩ :=
      exists_elementaryGroup_mul_levi_eq H.isLargeCharacteristic_of_charZero hg
    rw [Units.val_mul, ← mulVec_mulVec, (mem_levi_iff.1 ha).2]
    exact ⟨⟨u, hu⟩, rfl⟩
  · have levi : u⁻¹ * g ∈ H.levi K H.μ := mem_levi_iff.2
      ⟨mul_mem (inv_mem (H.elementaryGroup_le_autGroup hu)) hg,
        by rw [Units.val_mul, ← mulVec_mulVec, ← eq, u.inv_mulVec_mulVec]⟩
    simpa using mul_mem (identityComponent_le_classStabilizer
      (H.elementaryGroup_le_identityComponent hu)) (gradedAut_le_classStabilizer levi)
end MinusculeChevalleyLattice
end
end

-- Lib.Chevalley.Building.PadicGroup
section
open Matrix
open NormedField (unitBall)
noncomputable section
variable {n d p : ℕ} [Fact p.Prime]
theorem LieLattice.isClosed_autGroup (L : LieLattice n) (R : Type) [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    IsClosed (L.autGroup R : Set (GL (Fin n) R)) := by
  change IsClosed {g : GL (Fin n) R | ∀ v, g.1 * L.ad R v = L.ad R (g.1 *ᵥ v) * g.1}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun v ↦ isClosed_eq (by fun_prop) (by fun_prop)
theorem ChevalleyLattice.isLargeCharacteristic_of_lt {H : ChevalleyLattice n} (A : Type)
    [CommRing A] [IsPadicRing p A] (lt : H.characteristicBound < p) : H.IsLargeCharacteristic A :=
  IsAdicComplete.isUnit_of_isCoprime (Nat.Prime.coprime_factorial_of_lt Fact.out lt).cast
variable {H : MinusculeChevalleyLattice n d} {ν : Fin H.rank → ℤ} {g : GL (Fin n) ℚ_[p]}
namespace MinusculeChevalleyLattice
variable (H p) in
def padicIntegralGroup : Subgroup (GL (Fin n) ℚ_[p]) := (H.conjClassStabilizer ℤ_[p]).mapRat
variable (H p) in
abbrev padicIntegralLevi : Subgroup (GL (Fin n) ℚ_[p]) :=
  H.padicIntegralGroup p ⊓ H.levi ℚ_[p] H.μ
variable (H p) in
abbrev Vertex : Type := GL (Fin n) ℚ_[p] ⧸ H.padicIntegralGroup p
theorem padicIntegralGroup_le_conjClassStabilizer :
    H.padicIntegralGroup p ≤ H.conjClassStabilizer ℚ_[p] :=
  Subgroup.map_le_iff_le_comap.2 fun _ ↦ H.map_mem_classStabilizer _
theorem padicIntegralGroup_le_generalLinear :
    H.padicIntegralGroup p ≤ (PadicInt.subring p).generalLinear (Fin n) :=
  fun _ ⟨u, _, eq⟩ ↦ eq ▸ Subring.map_subtype_mem_generalLinear u
end MinusculeChevalleyLattice
namespace ChevalleyLattice.IsLargeCharacteristic
open MinusculeChevalleyLattice
variable (good : H.IsLargeCharacteristic ℤ_[p])
include good
theorem mem_padicIntegralGroup_iff (hg : g ∈ H.conjClassStabilizer ℚ_[p]) :
    g ∈ H.padicIntegralGroup p ↔ ∀ i j, g.1 i j ∈ (algebraMap ℤ_[p] ℚ_[p]).range :=
  good.mem_map_classStabilizer_iff (IsFractionRing.injective ..) hg
theorem mem_padicIntegralGroup (hg : g ∈ H.conjClassStabilizer ℚ_[p]) (le : ∀ i j, ‖g.1 i j‖ ≤ 1) :
    g ∈ H.padicIntegralGroup p :=
  (good.mem_padicIntegralGroup_iff hg).2 fun i j ↦ ⟨⟨_, le i j⟩, rfl⟩
theorem exists_eq_mul_cocharacterAtPrime_mul (hg : g ∈ H.conjClassStabilizer ℚ_[p]) :
    ∃ u ∈ H.elementaryGroup ⊤, ∃ ν, ∃ b ∈ H.padicIntegralLevi p,
      g = u * H.cocharacterAtPrime p ν * b := by
  have : IsDiscreteValuationRing (unitBall ℚ_[p]) :=
    inferInstanceAs (IsDiscreteValuationRing ℤ_[p])
  have hO : H.IsLargeCharacteristic (unitBall ℚ_[p]) := good
  let U := (unitBall ℚ_[p]).toSubring.generalLinear (Fin n)
  obtain ⟨a, ha, m, levi, rfl⟩ :=
    exists_elementaryGroup_mul_levi_eq H.isLargeCharacteristic_of_charZero hg
  obtain ⟨u, hu, s, hs, iwasawa : m⁻¹ * u * s ∈ U⟩ := hO.iwasawa_decomposition
    (hO.hasSelfDualLattice (inv_mem levi).1) (inv_mem levi).2 isRegular_one
  obtain ⟨ν, _, order : (H.cocharacterAtPrime p ν)⁻¹ * s ∈ U⟩ :=
    hO.exists_inv_cocharacter_mul_mem (ϖ := (IsUnit.natCast p).unit) hs
      fun _ ↦ (unitBall ℚ_[p]).exists_valuation_eq_zpow (ϖ := p) PadicInt.irreducible_p
  let b := (H.cocharacterAtPrime p ν)⁻¹ * (u⁻¹ * m)
  have integral : b ∈ U := by simpa [b, mul_assoc] using mul_mem order (inv_mem iwasawa)
  have central : b ∈ H.levi ℚ_[p] H.μ := mul_mem (inv_mem cocharacter_mem_gradedAut)
    (mul_mem (inv_mem (unipotentRadical_le_gradedAut hu)) levi)
  exact ⟨a * u, mul_mem ha (H.elementaryGroup_mono le_top hu), ν, b,
    ⟨good.mem_padicIntegralGroup (gradedAut_le_classStabilizer central) integral.1, central⟩,
    by simp [b, mul_assoc]⟩
omit good in
theorem weightSpace_le_of_mulVec_coweight_mem {R : Type} [CommRing R]
    (hR : H.IsLargeCharacteristic R) {Λ : AddSubgroup (Fin H.rank → ℤ)}
    {V : Submodule R (Fin n → R)}
    (mem : ∀ u ∈ H.identityComponent R ⊓ H.gradedAut R Λ, ∀ ν, u.1 *ᵥ H.coweight R ν ∈ V) :
    H.weightSpace R Λ ≤ V := by
  have coweight_mem (ν) : H.coweight R ν ∈ V := by simpa using mem 1 (one_mem _) ν
  refine weightSpace_le_of_single_mem fun i hi ↦ ?_
  obtain root | ⟨a, rfl⟩ := (ne_or_eq (H.wt i) 0).imp_right (H.wt_eq_zero_iff i).1
  ·
    obtain ⟨u, hu, moves⟩ := hR.exists_mulVec_coweight_one_eq
      (single_mem_nilradical (ν := H.coroot i) hi (by simp [degree_coroot_self root]) 1)
    rw [← V.add_mem_iff_right (coweight_mem 1), ← moves]
    exact mem u (unipotentRadical_le_inf hu) 1
  · simpa only [single_ω] using coweight_mem _
end ChevalleyLattice.IsLargeCharacteristic
namespace MinusculeChevalleyLattice
open ChevalleyLattice
theorem mem_parabolic_of_conj_mem
    (mem : ∀ j : ℕ, H.cocharacterAtPrime p ν ^ j * g * (H.cocharacterAtPrime p ν ^ j)⁻¹ ∈
      H.padicIntegralGroup p) :
    g ∈ (H.parabolic ℤ_[p] ν).mapRat := by
  obtain ⟨u, hu, rfl⟩ : g ∈ H.padicIntegralGroup p := by simpa using mem 0
  refine ⟨u, ⟨hu.1, fun i k lt ↦
    IsHausdorff.eq_zero_of_forall_pow_dvd (π := (p : ℤ_[p])) fun j : ℕ ↦ ?_⟩, rfl⟩
  obtain ⟨w, -, eq⟩ := mem j
  rw [← map_pow] at eq
  have modulo : H.MapsFiltration ν ν u (.span {(p : ℤ_[p]) ^ j}) := .of_conj_mem_range
    (IsFractionRing.injective ..) (by simp) fun i k ↦ ⟨w i k, congr(($eq).1 i k)⟩
  exact Ideal.mem_span_singleton.1 (modulo i k lt)
theorem mulVec_eq_self_of_forall_conj_mem {Λ : AddSubgroup (Fin H.rank → ℤ)}
    (mem : ∀ m ∈ H.identityComponent ℚ_[p] ⊓ H.gradedAut ℚ_[p] Λ,
      m⁻¹ * g * m ∈ H.padicIntegralGroup p) :
    ∀ x ∈ H.weightSpace ℚ_[p] Λ, g.1 *ᵥ x = x := by
  have hF : H.IsLargeCharacteristic ℚ_[p] := H.isLargeCharacteristic_of_charZero
  refine hF.weightSpace_le_of_mulVec_coweight_mem (V := g.1.mulVecLin.fixedSubmodule)
    fun m hm ν ↦ ?_
  have parabolic (ν) : m⁻¹ * g * m ∈ H.parabolic ℚ_[p] ν := by
    refine Subgroup.map_le_iff_le_comap.2 (fun _ ↦ map_mem_parabolic _)
      (mem_parabolic_of_conj_mem fun j : ℕ ↦ ?_)
    have ht : (H.cocharacterAtPrime p ν ^ j)⁻¹ ∈ H.torus ℚ_[p] :=
      inv_mem (pow_mem (cocharacter_mem_torus _) j)
    simpa [mul_assoc] using mem _ (mul_mem hm (torus_le_inf ht))
  have fixes : (m⁻¹ * g * m).1 *ᵥ H.coweight _ ν = H.coweight _ ν :=
    (mem_levi_iff.1 (parabolic_inf_parabolic_neg.le ⟨parabolic ν, parabolic (-ν)⟩)).2
  simpa [mul_assoc, -coe_units_inv] using congr(m.1 *ᵥ $fixes)
end MinusculeChevalleyLattice
end
end

-- Lib.Hermitian.Adele.Level
section
open Matrix Filter Topology RestrictedProduct
noncomputable abbrev Matrix.GeneralLinearGroup.toPadic {n : ℕ} (l : ℕ) [Fact l.Prime] :
    GL (Fin n) ℚ →* GL (Fin n) ℚ_[l] :=
  map (Rat.castHom ℚ_[l])
noncomputable abbrev Matrix.GeneralLinearGroup.toAdelic {n : ℕ} :
    GL (Fin n) ℚ →* GL (Fin n) FiniteAdele :=
  map FiniteAdele.ofRat
theorem Matrix.GeneralLinearGroup.map_map_intCast {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (γ : GL ι ℤ) :
    (γ.map (Int.castRingHom R)).map f = γ.map (Int.castRingHom S) :=
  ext (by simp)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem Matrix.GeneralLinearGroup.map_sub_one_apply {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (g : GL ι R) (i j) : ((g.map f).1 - 1) i j = f ((g.1 - 1) i j) := by
  simp [Matrix.one_apply, apply_ite f]
theorem map_mem_padicCongruenceSubgroup_iff_dvd {M l : ℕ} [Fact l.Prime] {a : GL ι ℤ_[l]} :
    a.map (algebraMap _ ℚ_[l]) ∈ padicCongruenceSubgroup l M ↔
      ∀ i j, (M : ℤ_[l]) ∣ (a.1 - 1) i j := by
  refine (and_iff_right (isBoundedWithInverse_one_iff_exists_map.2 ⟨a, rfl⟩)).trans ?_
  simp only [matrixNorm_padicAbs_le_iff (norm_nonneg _), a.map_sub_one_apply,
    PadicInt.dvd_iff_norm_le, PadicInt.algebraMap_apply, ← PadicInt.coe_natCast, PadicInt.norm_coe]
theorem eq_one_of_forall_mem_padicCongruenceSubgroup {M l : ℕ} [Fact l.Prime] {g : GL ι ℚ_[l]}
    (congr : ∀ j : ℕ, g ∈ padicCongruenceSubgroup l (M * l ^ j)) : g = 1 := by
  ext i k
  have close (j : ℕ) : ‖(g.1 - 1) i k‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
    grw [(matrixNorm_padicAbs_le_iff (norm_nonneg _)).1 (congr j).2 i k,
      Padic.norm_natCast_le_of_dvd (dvd_mul_left ..), Nat.cast_pow, norm_pow]
  simpa [sub_eq_zero] using ge_of_tendsto'
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one) close
namespace FiniteAdele
variable {N N' : ℕ} {a b : GL ι FiniteAdele}
noncomputable abbrev localPart (l : ℕ) [Fact l.Prime] : GL ι FiniteAdele →* GL ι ℚ_[l] :=
  GeneralLinearGroup.map (component l)
theorem ext_localPart (eq : ∀ (l : ℕ) [Fact l.Prime], localPart l a = localPart l b) : a = b :=
  Units.ext (ext_component fun l _ ↦ congrArg Units.val (eq l))
@[simp]
theorem localPart_toAdelic {n l : ℕ} [Fact l.Prime] (α : GL (Fin n) ℚ) :
    localPart l α.toAdelic = α.toPadic l := rfl
noncomputable def ofLocalParts :
    (Πʳ l : Nat.Primes, [GL ι ℚ_[l], padicCongruenceSubgroup (ι := ι) l N]) →*
      GL ι FiniteAdele :=
  MonoidHom.toHomUnits
    { toFun g i j := ⟨fun l ↦ (g l).1 i j,
        g.2.mono fun _ level ↦ (AbsoluteValue.le_matrixNorm i j).trans level.1.le⟩
      map_one' := ext_component fun _ _ ↦ (Matrix.map_one _ (map_zero _) (map_one _)).symm
      map_mul' _ _ := ext_component fun _ _ ↦ .symm Matrix.map_mul }
theorem localPart_ofLocalParts {g} (l : ℕ) [prime : Fact l.Prime] :
    localPart l (ofLocalParts (ι := ι) (N := N) g) = g ⟨l, prime.out⟩ := by
  rw [ofLocalParts]
  exact Units.ext rfl
section Place
variable {l : ℕ} [prime : Fact l.Prime] {g : GL ι ℚ_[l]}
variable (l) in
noncomputable def placeAt : GL ι ℚ_[l] →* GL ι FiniteAdele :=
  (ofLocalParts (N := 1)).comp <|
    mulSingleMonoidHom (G := fun q : Nat.Primes ↦ GL ι ℚ_[q]) _ ⟨l, prime.out⟩
@[simp]
theorem localPart_placeAt : localPart l (placeAt l g) = g :=
  (localPart_ofLocalParts l).trans (Pi.mulSingle_eq_same ..)
theorem localPart_placeAt_of_ne (q : ℕ) [Fact q.Prime] (ne : q ≠ l) :
    localPart q (placeAt l g) = 1 :=
  (localPart_ofLocalParts q).trans (Pi.mulSingle_eq_of_ne (Subtype.coe_ne_coe.1 ne) _)
theorem localPart_placeAt_mem {H : ∀ (q : ℕ) [Fact q.Prime], Subgroup (GL ι ℚ_[q])} (hg : g ∈ H l)
    (q : ℕ) [Fact q.Prime] : localPart q (placeAt l g) ∈ H q := by
  obtain rfl | ne := eq_or_ne q l <;> simp [localPart_placeAt_of_ne, *]
theorem semiconjBy_placeAt {A : Matrix ι ι FiniteAdele} {g'}
    (eq : SemiconjBy (A.map (component l)) g.1 g'.1) :
    SemiconjBy A (placeAt l g).1 (placeAt l g').1 := by
  have at_prime (q : ℕ) [Fact q.Prime] : SemiconjBy (A.map (component q))
      (localPart q (placeAt l g)).1 (localPart q (placeAt l g')).1 := by
    obtain rfl | ne := eq_or_ne q l
    · rwa [localPart_placeAt, localPart_placeAt]
    · simp [localPart_placeAt_of_ne q ne]
  exact ext_component fun q _ ↦ Matrix.map_mul.trans ((at_prime q).eq.trans Matrix.map_mul.symm)
theorem continuous_localPart : Continuous fun a : GL ι FiniteAdele ↦ (localPart l a).1 :=
  Units.continuous_val.matrix_map (RestrictedProduct.continuous_eval _)
end Place
variable (ι N) in
noncomputable def congruenceSubgroup : Subgroup (GL ι FiniteAdele) :=
  ⨅ (l : ℕ) (_ : Fact l.Prime), (padicCongruenceSubgroup l N).comap (localPart l)
theorem mem_congruenceSubgroup_iff_localPart : a ∈ congruenceSubgroup ι N ↔
    ∀ (l : ℕ) [Fact l.Prime], localPart l a ∈ padicCongruenceSubgroup l N := by
  simp only [congruenceSubgroup, Subgroup.mem_iInf, Subgroup.mem_comap]
theorem placeAt_mem_congruenceSubgroup {l : ℕ} [Fact l.Prime] {g : GL ι ℚ_[l]}
    (hg : g ∈ padicCongruenceSubgroup l N) : placeAt l g ∈ congruenceSubgroup ι N :=
  mem_congruenceSubgroup_iff_localPart.2 (localPart_placeAt_mem hg)
theorem map_ofProfinite_mem_congruenceSubgroup_iff_dvd {v : GL ι ProfiniteInt} :
    v.map ofProfinite ∈ congruenceSubgroup ι N ↔ ∀ i j, (N : ProfiniteInt) ∣ (v.1 - 1) i j := by
  have at_prime (l : Nat.Primes) : localPart l (v.map ofProfinite) ∈ padicCongruenceSubgroup l N ↔
      ∀ i j, (N : ℤ_[l]) ∣ (v.1 - 1) i j l := by
    simpa only [v.map_sub_one_apply] using!
      map_mem_padicCongruenceSubgroup_iff_dvd (a := v.map (Pi.evalRingHom _ l))
  simp only [mem_congruenceSubgroup_iff_localPart, pi_dvd_iff, Pi.natCast_apply]
  exact ⟨fun level i j l ↦ (at_prime l).1 (level l) i j,
    fun dvd l _ ↦ (at_prime ⟨l, Fact.out⟩).2 fun i j ↦ dvd i j _⟩
theorem map_ofProfinite_mem_congruenceSubgroup_iff [NeZero N] {v : GL ι ProfiniteInt} :
    v.map ofProfinite ∈ congruenceSubgroup ι N ↔ v.1.map (ProfiniteInt.reduce N) = 1 := by
  simp [map_ofProfinite_mem_congruenceSubgroup_iff_dvd, ← ProfiniteInt.reduce_eq_zero_iff_dvd,
    ← Matrix.ext_iff, sub_eq_zero, Matrix.one_apply, apply_ite (ProfiniteInt.reduce N)]
theorem norm_le_one_of_mem_congruenceSubgroup (ha : a ∈ congruenceSubgroup ι N) (l : ℕ)
    [Fact l.Prime] (i j : ι) : ‖(localPart l a).1 i j‖ ≤ 1 :=
  (matrixNorm_padicAbs_le_iff zero_le_one).1 (mem_congruenceSubgroup_iff_localPart.1 ha l).1.le i j
theorem exists_map_ofProfinite_eq (ha : a ∈ congruenceSubgroup ι N) :
    ∃ v : GL ι ProfiniteInt, v.map ofProfinite = a :=
  have integral {a} (ha : a ∈ congruenceSubgroup ι N) (i j) : a.1 i j ∈ ofProfinite.range :=
    ⟨fun l ↦ ⟨_, norm_le_one_of_mem_congruenceSubgroup ha l i j⟩, rfl⟩
  (Subring.mem_generalLinear_range_iff ofProfinite_injective).1 ⟨integral ha, integral (inv_mem ha)⟩
theorem mem_congruenceSubgroup_iff_exists_profinite [NeZero N] : a ∈ congruenceSubgroup ι N ↔
    ∃ v : GL ι ProfiniteInt,
      GeneralLinearGroup.map ofProfinite v = a ∧ v.1.map (ProfiniteInt.reduce N) = 1 := by
  refine ⟨fun mem ↦ ?_, fun ⟨v, eq, congr⟩ ↦
    eq ▸ map_ofProfinite_mem_congruenceSubgroup_iff.2 congr⟩
  obtain ⟨v, rfl⟩ := exists_map_ofProfinite_eq mem
  exact ⟨v, rfl, map_ofProfinite_mem_congruenceSubgroup_iff.1 mem⟩
theorem map_ofProfinite_mem_congruenceSubgroup_one (v : GL ι ProfiniteInt) :
    GeneralLinearGroup.map ofProfinite v ∈ congruenceSubgroup ι 1 :=
  map_ofProfinite_mem_congruenceSubgroup_iff.2 (Subsingleton.elim _ _)
theorem toRat_toAdelic_mem_congruenceSubgroup_one {n : ℕ} (γ : GL (Fin n) ℤ) :
    γ.toRat.toAdelic ∈ congruenceSubgroup _ 1 := by
  simpa using! map_ofProfinite_mem_congruenceSubgroup_one (γ.map (Int.castRingHom _))
theorem congruenceSubgroup_anti (dvd : N ∣ N') : congruenceSubgroup ι N' ≤ congruenceSubgroup ι N :=
  iInf₂_mono fun _ _ ↦ Subgroup.comap_mono
    fun _ ⟨bounded, near⟩ ↦ ⟨bounded, near.trans (Padic.norm_natCast_le_of_dvd dvd)⟩
theorem mem_congruenceSubgroup_pow_mul (ha : a ∈ congruenceSubgroup ι N)
    (one : ∀ (l : ℕ) [Fact l.Prime], l ∣ N' → localPart l a = 1) (e : ℕ) :
    a ∈ congruenceSubgroup ι (N' ^ e * N) := by
  refine mem_congruenceSubgroup_iff_localPart.2 fun l prime ↦ ?_
  by_cases dvd : l ∣ N'
  · simp [one l dvd]
  · simpa [padicCongruenceSubgroup,
      Padic.norm_natCast_eq_one_iff.2 (prime.out.coprime_iff_not_dvd.2 dvd)] using
      mem_congruenceSubgroup_iff_localPart.1 ha l
theorem conj_mem_congruenceSubgroup (ha : a ∈ congruenceSubgroup ι N)
    (hb : b ∈ congruenceSubgroup ι N') : b * a * b⁻¹ ∈ congruenceSubgroup ι N := by
  simp only [mem_congruenceSubgroup_iff_localPart, map_mul, map_inv] at ha hb ⊢
  exact fun l _ ↦ conj_mem_padicCongruenceSubgroup_of_mul_sq one_pos (by simpa using (hb l).1)
    (by simpa using ha l)
theorem map_intCast_mem_congruenceSubgroup_iff {γ : GL ι ℤ} :
    γ.map (Int.castRingHom _) ∈ congruenceSubgroup ι N ↔
      γ ∈ (Units.coeHom _).congruenceSubgroup N := by
  rw [← γ.map_map_intCast ofProfinite, map_ofProfinite_mem_congruenceSubgroup_iff_dvd,
    MonoidHom.mem_congruenceSubgroup_iff]
  simp only [γ.map_sub_one_apply]
  exact forall₂_congr fun _ _ ↦ ProfiniteInt.intCast_dvd_iff (n := N)
theorem exists_map_intCast_eq {g : GL ι ℚ} (mem : g.map ofRat ∈ congruenceSubgroup ι N) :
    ∃ γ : GL ι ℤ, γ.map (Int.castRingHom ℚ) = g := by
  have integer {g : GL ι ℚ} (mem : g.map ofRat ∈ congruenceSubgroup ι N) (i j) :
      g.1 i j ∈ (Int.castRingHom ℚ).range :=
    Rat.exists_intCast_eq_iff_forall_norm_le_one.2 fun l _ ↦
      norm_le_one_of_mem_congruenceSubgroup mem l i j
  exact (Subring.mem_generalLinear_range_iff Int.cast_injective).1
    ⟨integer mem, integer (g := g⁻¹) (inv_mem mem)⟩
theorem isOpen_congruenceSubgroup (pos : 0 < N) :
    IsOpen (congruenceSubgroup ι N : Set (GL ι FiniteAdele)) := by
  have := NeZero.of_pos pos
  have embedding : IsOpenEmbedding fun v : Matrix ι ι ProfiniteInt ↦ v.map ofProfinite :=
    isOpenEmbedding_ofProfinite.matrix_map
  have isOpen : IsOpen {v : GL ι _ | v.1.map (ProfiniteInt.reduce N) = 1} :=
    (isOpen_discrete {1}).preimage
      (Units.continuous_val.matrix_map (ProfiniteInt.continuous_reduce N))
  convert Units.isOpenMap_map (f := ofProfinite.mapMatrix.toMonoidHom) embedding.injective
    embedding.isOpenMap _ isOpen
  exact Set.ext fun _ ↦ mem_congruenceSubgroup_iff_exists_profinite.trans
    (exists_congr fun _ ↦ and_comm)
theorem isCompact_congruenceSubgroup (pos : 0 < N) :
    IsCompact (congruenceSubgroup ι N : Set (GL ι FiniteAdele)) :=
  (isCompact_range continuous_ofProfinite.generalLinearGroup_map).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_congruenceSubgroup pos))
    fun _ ↦ exists_map_ofProfinite_eq
theorem eq_one_of_forall_mem_congruenceSubgroup (mem : ∀ N, 0 < N → a ∈ congruenceSubgroup ι N) :
    a = 1 :=
  ext_localPart fun l _ ↦ (eq_one_of_forall_mem_padicCongruenceSubgroup (M := 1) fun _ ↦
    mem_congruenceSubgroup_iff_localPart.1 (mem _ (NeZero.pos _)) l).trans (map_one _).symm
variable (ι) in
theorem hasBasis_nhds_one_congruenceSubgroup :
    (𝓝 (1 : GL ι FiniteAdele)).HasBasis (0 < ·) fun N ↦
    (congruenceSubgroup ι N : Set (GL ι FiniteAdele)) := by
  refine ⟨fun U ↦ ⟨fun hU ↦ ?_, fun ⟨N, pos, subset⟩ ↦
    mem_of_superset ((isOpen_congruenceSubgroup pos).mem_nhds (one_mem _)) subset⟩⟩
  obtain ⟨N, subset⟩ := exists_subset_nhds_of_isCompact
    (V := fun N : ℕ+ ↦ (congruenceSubgroup ι N : Set (GL ι FiniteAdele))) (U := U)
    (fun N M ↦ ⟨N * M, congruenceSubgroup_anti (dvd_mul_right _ _),
      congruenceSubgroup_anti (dvd_mul_left _ _)⟩)
    (fun N ↦ isCompact_congruenceSubgroup N.pos) <| mem_nhdsSet_iff_forall.2 fun a mem ↦ by
      rwa [eq_one_of_forall_mem_congruenceSubgroup fun N pos ↦ Set.mem_iInter.1 mem ⟨N, pos⟩]
  exact ⟨N, N.pos, subset⟩
theorem mem_closure_iff {S : Set (GL ι FiniteAdele)} :
    a ∈ closure S ↔ ∀ N, 0 < N → ∃ b ∈ S, a⁻¹ * b ∈ congruenceSubgroup ι N := by
  refine (mem_closure_iff_nhds_basis
    ((hasBasis_nhds_one_congruenceSubgroup _).nhds_of_one' a)).trans ?_
  simp [Set.mem_smul_set_iff_inv_smul_mem]
end FiniteAdele
namespace Subgroup
variable {N N' : ℕ} {H : Subgroup (GL ι FiniteAdele)}
variable (H N) in
noncomputable abbrev level : Subgroup H := (FiniteAdele.congruenceSubgroup ι N).subgroupOf H
theorem level_anti (dvd : N ∣ N') : H.level N' ≤ H.level N :=
  comap_mono (FiniteAdele.congruenceSubgroup_anti dvd)
theorem isClopen_level (pos : 0 < N) : IsClopen (H.level N : Set H) :=
  have isOpen := (FiniteAdele.isOpen_congruenceSubgroup pos).preimage continuous_subtype_val
  ⟨isClosed_of_isOpen _ isOpen, isOpen⟩
variable (H) in
theorem hasBasis_nhds_one_level : (𝓝 1).HasBasis (0 < ·) fun N ↦ (H.level N : Set H) :=
  IsInducing.subtypeVal.basis_nhds (FiniteAdele.hasBasis_nhds_one_congruenceSubgroup _)
end Subgroup
namespace HermitianDatum
variable {n N : ℕ} {D : HermitianDatum n}
noncomputable def autToRational : D.aut →* D.rationalGroup :=
  ((GeneralLinearGroup.map (Int.castRingHom ℚ)).comp D.aut.subtype).codRestrict _
    fun γ => toRat_mem_rationalGroup_iff.2 γ.2
variable (D) in
noncomputable abbrev adelicClosure : Subgroup (GL (Fin n) FiniteAdele) :=
  (D.rationalGroup.map GeneralLinearGroup.toAdelic).topologicalClosure
variable (D) in
noncomputable def adelicCongruenceSubgroup (N : ℕ) : Subgroup (GL (Fin n) FiniteAdele) :=
  D.autGroup FiniteAdele ⊓ FiniteAdele.congruenceSubgroup _ N
theorem toAdelic_mem_adelicClosure {α : GL (Fin n) ℚ} (hα : α ∈ D.rationalGroup) :
    α.toAdelic ∈ D.adelicClosure :=
  Subgroup.le_topologicalClosure _ ⟨α, hα, rfl⟩
variable (D) in
noncomputable def toAdelicClosure : D.rationalGroup →* D.adelicClosure :=
  (GeneralLinearGroup.toAdelic.domRestrict _).codRestrict _ fun g ↦ toAdelic_mem_adelicClosure g.2
theorem denseRange_toAdelicClosure : DenseRange D.toAdelicClosure :=
  Subtype.dense_iff.2 (closure_mono fun _ ⟨g, hg, eq⟩ ↦ ⟨_, ⟨⟨g, hg⟩, rfl⟩, eq⟩)
theorem toRat_toAdelic_mem_congruenceSubgroup_iff {γ : D.aut} :
    γ.1.toRat.toAdelic ∈ FiniteAdele.congruenceSubgroup _ N ↔ γ ∈ D.congruenceSubgroup N :=
  γ.1.map_map_intCast FiniteAdele.ofRat ▸ FiniteAdele.map_intCast_mem_congruenceSubgroup_iff
theorem exists_autToRational_eq {g} (level : D.toAdelicClosure g ∈ D.adelicClosure.level N) :
    ∃ γ ∈ D.congruenceSubgroup N, autToRational γ = g := by
  obtain ⟨g, rational⟩ := g
  obtain ⟨γ, rfl⟩ := FiniteAdele.exists_map_intCast_eq level
  exact ⟨⟨γ, toRat_mem_rationalGroup_iff.1 rational⟩,
    toRat_toAdelic_mem_congruenceSubgroup_iff.1 level, rfl⟩
theorem isCompact_level (pos : 0 < N) : IsCompact (D.adelicClosure.level N : Set D.adelicClosure) :=
  (Subgroup.isClosed_topologicalClosure _).isClosedEmbedding_subtypeVal.isCompact_preimage
    (FiniteAdele.isCompact_congruenceSubgroup pos)
theorem exists_eq_toAdelicClosure_mul (x : D.adelicClosure) (pos : 0 < N) :
    ∃ g, ∃ c ∈ D.adelicClosure.level N, x = D.toAdelicClosure g * c :=
  have ⟨_, ⟨g, hg, rfl⟩, close⟩ := FiniteAdele.mem_closure_iff.1 x.2 N pos
  ⟨⟨g, hg⟩, (x⁻¹ * D.toAdelicClosure ⟨g, hg⟩)⁻¹, inv_mem close, by group⟩
theorem mem_autGroup_of_forall_localPart {a : GL (Fin n) FiniteAdele}
    (component : ∀ (l : ℕ) [Fact l.Prime], FiniteAdele.localPart l a ∈ D.autGroup ℚ_[l]) :
    a ∈ D.autGroup FiniteAdele :=
  fun x ↦ FiniteAdele.ext_component fun l _ ↦ by
    simpa only [Matrix.map_mul, D.map_ad, RingHom.comp_mulVec] using! component l _
theorem placeAt_mem_autGroup {l : ℕ} [Fact l.Prime] {g : GL (Fin n) ℚ_[l]}
    (hg : g ∈ D.autGroup ℚ_[l]) : FiniteAdele.placeAt l g ∈ D.autGroup FiniteAdele :=
  mem_autGroup_of_forall_localPart (FiniteAdele.localPart_placeAt_mem hg)
theorem adelicClosure_le_autGroup : D.adelicClosure ≤ D.autGroup FiniteAdele :=
  Subgroup.topologicalClosure_minimal _
    (Subgroup.map_le_iff_le_comap.2 fun _ hg ↦ (rationalGroup_le_autGroup hg).map _)
    (D.isClosed_autGroup _)
theorem localPart_mem_autGroup {l : ℕ} [Fact l.Prime] {a} (ha : a ∈ D.adelicClosure) :
    FiniteAdele.localPart l a ∈ D.autGroup ℚ_[l] :=
  (adelicClosure_le_autGroup ha).map _
theorem mem_padicCongruenceSubgroup_iff_norm_le {l : ℕ} [Fact l.Prime] {g : GL (Fin n) ℚ_[l]}
    (hg : g ∈ D.autGroup ℚ_[l]) :
    g ∈ padicCongruenceSubgroup l N ↔ (padicAbs l).matrixNorm (g.1 - 1) ≤ ‖(N : ℚ_[l])‖ := by
  refine ⟨And.right, fun near ↦ ⟨?_, near⟩⟩
  have integral : ∀ i j, ‖g.1 i j‖ ≤ 1 :=
    (matrixNorm_padicAbs_le_iff zero_le_one).1 (matrixNorm_le_one_of_sub_one_le near)
  let A : Matrix (Fin n) (Fin n) ℤ_[l] := fun i j ↦ ⟨_, integral i j⟩
  have aut : D.IsAutomorphism A :=
    .of_map D.isKilling (f := PadicInt.Coe.ringHom) Subtype.val_injective ⟨g.isUnit, hg⟩
  exact isBoundedWithInverse_one_iff_exists_map.2 ⟨aut.isUnit.unit, Units.ext rfl⟩
end HermitianDatum
end

-- Lib.Hermitian.Adele.Denominator
section
open Matrix
namespace FiniteAdele
variable {n M N N' : ℕ} {a b : GL (Fin n) FiniteAdele}
def HasDenominator (N : ℕ) (a : GL (Fin n) FiniteAdele) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], (padicAbs l).IsBoundedWithInverse ‖(N : ℚ_[l])‖⁻¹ (localPart l a)
theorem hasDenominator_of_mem_congruenceSubgroup (ha : a ∈ congruenceSubgroup _ M) :
    HasDenominator 1 a :=
  fun l _ ↦ by simpa using (mem_congruenceSubgroup_iff_localPart.1 ha l).1
namespace HasDenominator
theorem inv (ha : HasDenominator N a) : HasDenominator N a⁻¹ := fun l _ ↦ (ha l).inv
theorem mul (ha : HasDenominator N a) (hb : HasDenominator N' b) :
    HasDenominator (N * N') (a * b) :=
  fun l _ ↦ by simpa [mul_comm] using (ha l).mul (hb l)
theorem mul_left_of_mem (ha : HasDenominator N a) (hb : b ∈ congruenceSubgroup _ M) :
    HasDenominator N (b * a) := by
  simpa using (hasDenominator_of_mem_congruenceSubgroup hb).mul ha
theorem mul_right_of_mem (ha : HasDenominator N a) (hb : b ∈ congruenceSubgroup _ M) :
    HasDenominator N (a * b) := by
  simpa using ha.mul (hasDenominator_of_mem_congruenceSubgroup hb)
theorem of_dvd (ha : HasDenominator N a) (dvd : N ∣ N') (pos : 0 < N' := by positivity) :
    HasDenominator N' a := fun l _ ↦
  (ha l).mono (inv_anti₀ (by simpa using pos.ne') (Padic.norm_natCast_le_of_dvd dvd))
theorem conj_mem_congruenceSubgroup_of_sq_mul (ha : HasDenominator N a)
    (hb : b ∈ congruenceSubgroup _ (N ^ 2 * M))
    (pos : 0 < N := by positivity) : a * b * a⁻¹ ∈ congruenceSubgroup _ M := by
  refine mem_congruenceSubgroup_iff_localPart.2 fun l _ ↦ ?_
  simpa only [map_mul, map_inv] using
    conj_mem_padicCongruenceSubgroup_of_mul_sq pos (ha l)
      (mul_comm M _ ▸ mem_congruenceSubgroup_iff_localPart.1 hb l)
end HasDenominator
theorem hasDenominator_one (pos : 0 < N) : HasDenominator N (1 : GL (Fin n) FiniteAdele) :=
  (hasDenominator_of_mem_congruenceSubgroup (M := 1) (one_mem _)).of_dvd (one_dvd N)
theorem hasDenominator_placeAt {q : ℕ} [Fact q.Prime] {g : GL (Fin n) ℚ_[q]} (pos : 0 < N)
    (bounded : (padicAbs q).IsBoundedWithInverse ‖(N : ℚ_[q])‖⁻¹ g) :
    HasDenominator N (placeAt q g) := by
  intro l _
  obtain rfl | ne := eq_or_ne l q
  · rwa [localPart_placeAt]
  · simpa [localPart_placeAt_of_ne l ne] using hasDenominator_one pos l
theorem exists_forall_hasDenominator {X : Type*} [Finite X] (a : X → GL (Fin n) FiniteAdele) :
    ∃ N > 0, ∀ x, HasDenominator N (a x) := by
  let A := of fun (x, i) ↦ fromCols (a x).1 (a x)⁻¹.1 i
  obtain ⟨N, pos, z, eq⟩ := exists_common_denominator A
  refine ⟨N, pos, fun x l _ ↦ (isBoundedWithInverse_inv_norm_natCast_iff pos).2 fun i j ↦ ?_⟩
  have integral (j) : ‖N * component l (A (x, i) j)‖ ≤ 1 := by
    rw [← nsmul_eq_mul, ← map_nsmul, ← Matrix.smul_apply, eq]
    exact PadicInt.norm_le_one _
  exact ⟨integral (.inl j), integral (.inr j)⟩
theorem exists_hasDenominator (a : GL (Fin n) FiniteAdele) : ∃ N, 0 < N ∧ HasDenominator N a := by
  simpa using exists_forall_hasDenominator fun _ : Unit ↦ a
theorem exists_coset_coloring_of_hasDenominator (hN : 0 < N) (hM : 0 < M) {X : Type*}
    {a : X → GL (Fin n) FiniteAdele} (denominator : ∀ x, HasDenominator N (a x)) :
    ∃ color : X → Fin ((N ^ 2 * M) ^ n ^ 2),
      ∀ x x', color x = color x' → a x * (a x')⁻¹ ∈ congruenceSubgroup _ M := by
  have : NeZero (N ^ 2 * M) := .of_pos (by positivity)
  let z (x i j) : ProfiniteInt := fun l ↦ ⟨N * (localPart l (a x)).1 i j,
    ((isBoundedWithInverse_inv_norm_natCast_iff hN).1 (denominator x l) i j).1⟩
  have encode : (Fin n → Fin n → ZMod (N ^ 2 * M)) ≃ Fin ((N ^ 2 * M) ^ n ^ 2) :=
    Fintype.equivFinOfCardEq (by simp [← pow_mul, sq n])
  refine ⟨fun x ↦ encode fun i j ↦ ProfiniteInt.reduce _ (z x i j), fun x x' eq ↦
    mem_congruenceSubgroup_iff_localPart.2 fun l _ ↦ ?_⟩
  let g := (localPart l (a x)).1
  let g' := (localPart l (a x')).1
  have pos : 0 < ‖(N : ℚ_[l])‖ := by simpa using hN.ne'
  have close : (padicAbs l).matrixNorm (g - g') * ‖(N : ℚ_[l])‖⁻¹ ≤ ‖(M : ℚ_[l])‖ := by
    rw [mul_inv_le_iff₀' pos, matrixNorm_padicAbs_le_iff (by positivity)]
    intro i j
    have dvd : (↑(N ^ 2 * M) : ProfiniteInt) ∣ z x i j - z x' i j :=
      ProfiniteInt.reduce_eq_zero_iff_dvd.1
        ((map_sub ..).trans (sub_eq_zero.2 (have eqStep1 := encode.injective eq; congr(($eqStep1) i j))))
    have le : ‖N * g i j - N * g' i j‖ ≤ ‖(N ^ 2 * M : ℚ_[l])‖ := by
      simpa [PadicInt.dvd_iff_norm_le] using! map_dvd (Pi.evalRingHom _ ⟨l, Fact.out⟩) dvd
    simpa [← mul_sub, sq, mul_assoc, pos] using le
  simpa using mul_inv_mem_padicCongruenceSubgroup (denominator x l) (denominator x' l) close
theorem exists_padic_coset_coloring {l : ℕ} [Fact l.Prime] (hN : 0 < N) (hM : 0 < M) {X : Type*}
    {a : X → GL (Fin n) ℚ_[l]}
    (bounded : ∀ x, (padicAbs l).IsBoundedWithInverse ‖(N : ℚ_[l])‖⁻¹ (a x)) :
    ∃ color : X → Fin ((N ^ 2 * M) ^ n ^ 2),
      ∀ x x', color x = color x' → a x * (a x')⁻¹ ∈ padicCongruenceSubgroup l M := by
  obtain ⟨color, same⟩ :=
    exists_coset_coloring_of_hasDenominator hN hM fun x ↦ hasDenominator_placeAt hN (bounded x)
  refine ⟨color, fun x x' eq ↦ ?_⟩
  simpa using mem_congruenceSubgroup_iff_localPart.1 (same x x' eq) l
theorem encard_range_le_of_hasDenominator (hN : 0 < N) (hM : 0 < M) {X Y : Type*}
    {a : X → GL (Fin n) FiniteAdele} (denominator : ∀ x, HasDenominator N (a x)) {f : X → Y}
    (eq : ∀ x x', (a x)⁻¹ * a x' ∈ congruenceSubgroup _ M → f x = f x') :
    (Set.range f).encard ≤ ((N ^ 2 * M) ^ n ^ 2 : ℕ) := by
  choose x hx using fun y : Set.range f ↦ y.2
  obtain ⟨color, same⟩ := exists_coset_coloring_of_hasDenominator hN hM fun y ↦
    (denominator (x y)).inv
  have injective : color.Injective := fun y y' color_eq ↦ by
    rw [Subtype.ext_iff, ← hx, ← hx]
    exact eq _ _ (same y y' color_eq)
  simpa using! ENat.card_le_card_of_injective injective
end FiniteAdele
namespace HermitianDatum
open FiniteAdele
variable {n N N' : ℕ} {D : HermitianDatum n} {α β : GL (Fin n) ℚ}
variable (D) in
structure IsHecke (N : ℕ) (α : GL (Fin n) ℚ) : Prop where
  pos : 0 < N
  mem : α ∈ D.rationalGroup
  hasDenominator : HasDenominator N α.toAdelic
theorem IsHecke.den_dvd (hα : D.IsHecke N α) : α.1.den ∣ N :=
  den_dvd_iff_forall_padic_norm_le_one.2 fun l _ i j ↦
    ((isBoundedWithInverse_inv_norm_natCast_iff hα.pos).1 (hα.hasDenominator l) i j).1
theorem exists_isHecke (hα : α ∈ D.rationalGroup) : ∃ N, D.IsHecke N α :=
  have ⟨N, pos, den⟩ := exists_hasDenominator α.toAdelic
  ⟨N, pos, hα, den⟩
theorem IsHecke.mul (hα : D.IsHecke N α) (hβ : D.IsHecke N' β) : D.IsHecke (N * N') (α * β) :=
  ⟨mul_pos hα.pos hβ.pos, mul_mem hα.mem hβ.mem,
    by simpa using hα.hasDenominator.mul hβ.hasDenominator⟩
theorem IsHecke.inv (hα : D.IsHecke N α) : D.IsHecke N α⁻¹ :=
  ⟨hα.pos, inv_mem hα.mem, hα.hasDenominator.inv⟩
theorem isHecke_one_of_mem_aut {γ : GL (Fin n) ℤ} (hγ : γ ∈ D.aut) : D.IsHecke 1 γ.toRat :=
  ⟨one_pos, toRat_mem_rationalGroup_iff.2 hγ,
    hasDenominator_of_mem_congruenceSubgroup (toRat_toAdelic_mem_congruenceSubgroup_one γ)⟩
variable {B B' : ℕ}
variable (D) in
def autDenLE (B : ℕ) : Set (GL (Fin n) ℚ) :=
  {α | D.IsRealAut (α.1.map (↑)) ∧ ∃ N ≤ B, D.IsHecke N α}
theorem autDenLE_mono (le : B ≤ B') : D.autDenLE B ⊆ D.autDenLE B' :=
  fun _ ⟨aut, N, hN, den⟩ => ⟨aut, N, hN.trans le, den⟩
theorem IsHecke.mem_autDenLE (hα : D.IsHecke B α) (le : B ≤ B') : α ∈ D.autDenLE B' :=
  ⟨hα.mem, B, le, hα⟩
theorem toRat_mem_autDenLE (γ : D.aut) (pos : 0 < B) : γ.1.toRat ∈ D.autDenLE B :=
  (isHecke_one_of_mem_aut γ.2).mem_autDenLE pos
theorem one_mem_autDenLE (pos : 0 < B) : 1 ∈ D.autDenLE B := by
  simpa using toRat_mem_autDenLE (1 : D.aut) pos
theorem inv_mem_autDenLE (hα : α ∈ D.autDenLE B) : α⁻¹ ∈ D.autDenLE B :=
  have ⟨_, le, hecke⟩ := hα.2
  hecke.inv.mem_autDenLE le
theorem isHecke_factorial (hα : α ∈ D.autDenLE B) : D.IsHecke B.factorial α :=
  have ⟨_, le, hecke⟩ := hα.2
  ⟨B.factorial_pos, hecke.mem, hecke.hasDenominator.of_dvd (Nat.dvd_factorial hecke.pos le)⟩
theorem mul_mem_autDenLE (hα : α ∈ D.autDenLE B) (hβ : β ∈ D.autDenLE B') :
    α * β ∈ D.autDenLE (B * B') :=
  have ⟨_, le, hecke⟩ := hα.2
  have ⟨_, le', hecke'⟩ := hβ.2
  (hecke.mul hecke').mem_autDenLE (mul_le_mul' le le')
end HermitianDatum
end

-- Lib.Hermitian.ArithmeticGroup.Commensurator
section
open Matrix
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {α : GL (Fin n) ℚ} {Λ : Subgroup D.aut}
variable (α Λ) in
open GeneralLinearGroup in
noncomputable def conjInto : Subgroup D.aut :=
  have ι := toRat.comp D.aut.subtype
  (Λ.map ι).comap ((MulAut.conj α).toMonoidHom.comp ι)
theorem mem_conjInto {δ} : δ ∈ conjInto α Λ ↔ ∃ γ ∈ Λ, γ.1.toRat * α = α * δ.1.toRat := by
  simp [conjInto, eq_mul_inv_iff_mul_eq]
theorem le_conjInto_toRat [Λ.Normal] (γ : D.aut) : Λ ≤ conjInto γ.1.toRat Λ :=
  fun δ hδ => mem_conjInto.2 ⟨_, Subgroup.Normal.conj_mem δ hδ γ, by simp⟩
theorem IsHecke.congruenceSubgroup_le_conjInto {q : ℕ} (hecke : D.IsHecke q α) (N : ℕ) :
    D.congruenceSubgroup (N * q ^ 2) ≤ conjInto α (D.congruenceSubgroup N) := by
  intro δ hδ
  let g : D.rationalGroup := ⟨α, hecke.mem⟩
  rw [mul_comm] at hδ
  have level : D.toAdelicClosure (g * autToRational δ * g⁻¹) ∈ D.adelicClosure.level N := by
    simpa only [map_mul, map_inv] using! hecke.hasDenominator.conj_mem_congruenceSubgroup_of_sq_mul
      (toRat_toAdelic_mem_congruenceSubgroup_iff.2 hδ) hecke.pos
  obtain ⟨γ, hγ, eq⟩ := exists_autToRational_eq level
  exact ⟨γ, hγ, congr($eq.1)⟩
end HermitianDatum
end

-- Lib.Hermitian.Model.Basic
section
abbrev sourceTypeUp0415.{u} {α : Sort u} (_ : α) : Sort u := α
open Matrix MvPolynomial NumberField
noncomputable section
namespace HermitianDatum
variable {n : ℕ} (D : HermitianDatum n)
structure Model where
  κ : Type
  [fintype : Fintype κ]
  θ : (Fin n → ℝ) → κ → ℂ
  Γ : Subgroup D.aut
  le_congruenceSubgroup : Γ ≤ D.congruenceSubgroup 3
  finiteIndex : Γ.FiniteIndex
  exists_mem_growthLE : ∃ a, ∀ i, (θ · i) ∈ D.growthLE a
  proportional_iff : ∀ y ∈ D.domain, ∀ y' ∈ D.domain,
    Proportional (θ y) (θ y') ↔ ∃ γ ∈ Γ, y' = γ • y
  isLocalEmbedding : ChartedSet.IsLocalEmbedding D.domain D.harishChandraCoord θ
  exists_isSemiproperAt_off_hypersurface : ∀ x ∈ coneOver θ D.domain,
    ∃ F, eval x F ≠ 0 ∧ ∀ v, eval v F ≠ 0 → IsSemiproperAt θ D.domain v
instance srcUp04151 : sourceTypeUp0415 (@Model.fintype) := @Model.fintype
instance srcUp04152 : sourceTypeUp0415 (@Model.finiteIndex) := @Model.finiteIndex
namespace Model
variable {D} (P : D.Model)
theorem isHolomorphic (i : P.κ) : D.IsHolomorphic fun y => P.θ y i :=
  P.isLocalEmbedding.isHolomorphic i
theorem mem_moderateGrowth (i : P.κ) : (P.θ · i) ∈ D.moderateGrowth :=
  mem_moderateGrowth_iff_exists_growthLE.2 (P.exists_mem_growthLE.imp fun _ growth => growth i)
abbrev cone : Set (P.κ → ℂ) := coneOver P.θ D.domain
theorem isSemiproperAt (x : P.κ → ℂ) (hx : x ∈ P.cone) : IsSemiproperAt P.θ D.domain x :=
  have ⟨_, ne, proper⟩ := P.exists_isSemiproperAt_off_hypersurface x hx
  proper x ne
theorem ne_zero (y : Fin n → ℝ) (hy : y ∈ D.domain) : P.θ y ≠ 0 :=
  P.isLocalEmbedding.ne_zero y hy
instance : Nonempty P.κ := (Function.ne_iff.1 (P.ne_zero _ base_mem_domain)).nonempty
end Model
def IsFaithful : Prop :=
  ∀ x : Fin n → ℚ, (∀ y ∈ D.domain, ⁅y, (Rat.castHom ℝ) ∘ x⁆ = 0) → x = 0
structure CongruenceTower extends baseModel : D.Model where
  boundary : Set (Finset baseModel.κ)
  M : ℕ+
  weight : ℕ := 0
  ζ : ℂ
  Marking : (ℂ ≃+* ℂ) → (Fin n → ℝ) → (Fin n → ℝ) → D.adelicCongruenceSubgroup M → Prop
  isBoundary : IsBoundary baseModel.θ D.domain boundary
  isFaithful : D.IsFaithful
  four_dvd : 4 ∣ (M : ℕ)
  le_congruenceSubgroup_M : baseModel.Γ ≤ D.congruenceSubgroup M
  isIntegral_ζ : IsIntegral ℤ ζ
  mem_of_marking : ∀ {σ y y' u}, Marking σ y y' u → y ∈ D.domain ∧ y' ∈ D.domain
  map_ζ_of_marking : ∀ {σ y y' u}, Marking σ y y' u → σ ζ = ζ
  proportional_of_marking : ∀ {σ y y' u}, Marking σ y y' u →
    Proportional (σ ∘ baseModel.θ y) (baseModel.θ y')
  marking_refl : ∀ y ∈ D.domain, ∀ γ ∈ baseModel.Γ, ∀ u : D.adelicCongruenceSubgroup M,
    u.1.1 = γ.1.1.map (↑) → Marking 1 y (γ • y) u
  eq_one_of_marking : ∀ {y u}, Marking 1 y y u → u = 1
  marking_trans : ∀ {σ σ' y y' y'' u u'}, Marking σ y y' u → Marking σ' y' y'' u' →
    Marking (σ' * σ) y y'' (u' * u)
  exists_model : ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ (N : ℕ) [NeZero N],
    ∃ (Q : D.Model) (f : (Fin n → ℝ) → Q.κ → ℂ) (a : D.adelicCongruenceSubgroup M),
      Q.Γ ≤ baseModel.Γ ⊓ D.congruenceSubgroup N ∧ (∀ i, D.IsHolomorphic (f · i)) ∧
        ∀ x ∈ D.domain, ∃ x' v,
        Marking σ x x' v ∧ (v / a).1 ∈ FiniteAdele.congruenceSubgroup _ N ∧
          Proportional (σ ∘ f x) (Q.θ x')
namespace CongruenceTower
variable {D} (T : D.CongruenceTower)
abbrev K : Subgroup (GL (Fin n) FiniteAdele) := D.adelicCongruenceSubgroup T.M
def IsEffectivelyProper (b : ℕ) : Prop :=
  ∀ y ∈ D.domain, ∀ Y : ℝ, 0 ≤ Y → IsFarFromZeroLocus T.boundary (T.θ y) Y →
    ∃ γ : D.aut, ‖γ • y‖ ≤ b * (1 + Y) ^ b
variable {T} in
theorem IsEffectivelyProper.mono {b b'} (h : T.IsEffectivelyProper b) (le : b ≤ b') :
    T.IsEffectivelyProper b' :=
  fun y hy Y hY far => (h y hy Y hY far).imp fun _ bound => bound.trans <| by
    gcongr
    exact le_add_of_nonneg_right hY
instance (N : ℕ) : (T.K.level N).Normal :=
  ⟨fun _ mem u ↦ FiniteAdele.conj_mem_congruenceSubgroup mem u.2.2⟩
theorem exists_marking (σ : ℂ ≃+* ℂ) (fixes : σ T.ζ = T.ζ) (y : Fin n → ℝ) (hy : y ∈ D.domain) :
    ∃ y' u, T.Marking σ y y' u :=
  have ⟨_, _, _, _, _, marking⟩ := T.exists_model σ fixes 1
  (marking y hy).imp fun _ => .imp fun _ => And.left
structure IsDefinedOver (k : IntermediateField ℚ ℂ) (y : Fin n → ℝ) : Prop where
  mem : y ∈ D.domain
  finiteDimensional : FiniteDimensional ℚ k
  ζ_mem : T.ζ ∈ k
  hasRatiosIn : HasRatiosIn k (T.θ y)
end CongruenceTower
end HermitianDatum
end
end

-- Lib.Theta.NullCone.Injective
section
open Matrix Heisenberg
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
namespace SiegelSpace
variable {τ τ' : SiegelSpace ι} {κ : ℂ}
variable (large : largeThetaLevel (Fintype.card ι) ∣ M) (h : τ'.thetaNull M = κ • τ.thetaNull M)
include large h
omit large h [NeZero M] in
theorem thetaBasis_four_div (a : ι ⊕ ι → ℤ) :
    τ.thetaBasis 4 (fun s => (a s / (4 * M : ℕ) : ℝ)) = τ.unitaryThetaVector 4 (a · / M) :=
  congrArg (τ.unitaryThetaVector 4) (funext (by norm_num [field]))
theorem thetaBasis_torsion_eq_smul (a : ι ⊕ ι → ℤ) :
    τ'.thetaBasis 4 (fun s => (a s / (4 * M : ℕ) : ℝ)) = κ • τ.thetaBasis 4 (fun s => (a s / (4 * M : ℕ) : ℝ)) := by
  ext c
  obtain ⟨k, translate⟩ := exists_twistedTranslation_unitaryThetaVector_eq a (c.raiseLevel M)
  have value (τ : SiegelSpace ι) : τ.thetaBasis 4 (fun s => (a s / (4 * M : ℕ) : ℝ)) c =
      thetaRootOfUnity M ^ k * τ.thetaNull M (c.raiseLevel M + (↑) ∘ a) := by
    rw [thetaBasis_four_div,
      ← τ.unitaryThetaVector_raiseLevel (four_dvd_of_largeThetaLevel_dvd large)]
    simpa [twistedTranslation_apply] using congrFun (translate τ) 0
  simp only [value, h, Pi.smul_apply, smul_eq_mul, mul_left_comm κ]
omit h [DecidableEq ι] in
theorem mul_self_lt_of_largeThetaLevel_dvd {N : ℕ}
    (le : N ≤ (2 ^ (2 * Fintype.card (ι ⊕ ι) + 3) * 2 ^ 4) ^ (2 * Fintype.card (ι ⊕ ι))) :
    N * N * Fintype.card (ι ⊕ ι) < 4 * M := by
  grw [(Nat.lt_two_pow_self (n := Fintype.card _)).le, le, ← pow_add 2, ← pow_mul, ← pow_add,
    ← pow_add, Fintype.card_sum]
  calc _ ≤ M := Nat.le_of_dvd (NeZero.pos M) (two_pow_dvd_of_largeThetaLevel_dvd large (by lia))
    _ < 4 * M := by grind [NeZero.pos M]
theorem exists_eq_smul_and_thetaBasis_eq_smul : ∃ γ : symplecticGroup ι ℤ, τ = γ • τ' ∧
    ∀ x, τ'.thetaBasis 4 x = κ • τ.thetaBasis 4 (γ.1.map (↑) *ᵥ x) := by
  let t (a : ι ⊕ ι → ℤ) := (fun s => (a s / (4 * M : ℕ) : ℝ))
  have copy (a) : τ'.thetaBasis 4 (t a) = κ • τ.thetaBasis 4 (t a) :=
    thetaBasis_torsion_eq_smul large h a
  let P := τ'.prod τ
  let Δ : (ι ⊕ ι → ℤ) →+ _ := .mk' (fun a => pair (t a) (t a)) (by simp [t, add_div, ← Pi.add_def])
  obtain ⟨q, N, N_le, hq, kills : P.boundedDegreeZariskiClosure (4 ^ 2) Δ.range ≤ q.torusKer,
      mem : ∀ ξ, q.map Int.cast *ᵥ ξ = 0 → ξ ∈ P.boundedDegreeZariskiClosure (4 ^ 2) Δ.range⟩ :=
    P.exists_isProjection_boundedDegreeZariskiClosure_le_torusKer Δ.range (M := 4) (by decide)
  have same {x' x} (zero : q.map (↑) *ᵥ pair x' x = 0) :
      Proportional (τ'.thetaBasis 4 x') (τ.thetaBasis 4 x) := by
    refine (proportional_iff_forall_mul_eq (τ'.thetaBasis_four_ne_zero _)).2
      ⟨τ.thetaBasis_four_ne_zero _, fun c d => ?_⟩
    let f := (P.thetaBasis 4 · (pair c d)) - (P.thetaBasis 4 · (pair d c))
    have on_pairs (a) : f (Δ a) = 0 := by simp [f, P, Δ, thetaBasis_pair, copy, mul_right_comm]
    have basis := P.isAmpleFamily_thetaBasis_four.mem
    have at_point : f (pair x' x) = 0 :=
      mem _ zero _ f (sub_mem (basis _) (basis _)) (by simpa using on_pairs)
    simpa [f, P, thetaBasis_pair, sub_eq_zero] using at_point
  have basis (τ : SiegelSpace ι) := τ.isAmpleFamily_thetaBasis_four.mem
  have forms {ν : Type} [Fintype ν] {j : Matrix ν ν ℝ} (A' A)
      (hA' : IsComplexTorusHom j τ'.complexStructure A')
      (hA : IsComplexTorusHom j τ.complexStructure A)
      (kernel : ∀ y : _ → ℝ, q.map (↑) *ᵥ pair (A'.map (↑) *ᵥ y) (A.map (↑) *ᵥ y) = 0) :
      Aᵀ * J ι ℤ * A = A'ᵀ * J ι ℤ * A' := by
    let E := 4 ^ 2 • -J ι ℤ
    have types : Aᵀ * E * A = A'ᵀ * E * A' :=
      type_eq_of_proportional
        (hf := fun c => comp_mem_thetaFunctions hA (basis τ c))
        (hg := fun c => comp_mem_thetaFunctions hA' (basis τ' c))
        (ne := fun _ => τ'.thetaBasis_four_ne_zero _) (same := fun y => same (kernel y))
    simpa [E, -nsmul_eq_mul] using types
  have periods (a : ι ⊕ ι → ℤ) {x} (zero : q.map (↑) *ᵥ pair ((↑) ∘ a) x = 0) :
      x ∈ intVectors _ := by
    have base : Proportional (τ.thetaBasis 4 0) (τ'.thetaBasis 4 0) :=
      .symm (same (by simp [pair_zero]))
    have period : Proportional (τ'.thetaBasis 4 0) (τ'.thetaBasis 4 ((↑) ∘ a)) :=
      (proportional_thetaBasis_iff dvd_rfl).2 ⟨a, (sub_zero _).symm⟩
    simpa using (proportional_thetaBasis_iff dvd_rfl).1 (base.trans (period.trans (same zero)))
  have := NeZero.mk hq.pos.ne'
  have divisible (C : Matrix _ _ ℤ)
      (kernel : ∀ x : _ → ℝ, q.map (↑) *ᵥ pair (N • x) (C.map (↑) *ᵥ x) = 0) : ∃ ψ, C = N • ψ :=
    exists_eq_nsmul fun a => periods a <| by
      simpa [Pi.mul_def, mul_div_cancel₀, NeZero.ne] using! kernel (a · / N)
  have dense : τ'.IsDenseUpToLevel (.range t) (N * N) :=
    isDenseUpToLevel_torsion_of_lt (mul_self_lt_of_largeThetaLevel_dvd large N_le)
  have lifts (a) : ∃ x, pair (t a) x ∈ q.torusKer :=
    ⟨t a, kills (le_boundedDegreeZariskiClosure ⟨a, rfl⟩)⟩
  obtain ⟨γ, rfl, graph : ∀ x : _ → ℝ, q.map Int.cast *ᵥ pair x (γ.1.map Int.cast *ᵥ x) = 0⟩ :=
    hq.exists_graph (dense.mono (Set.range_subset_iff.2 lifts) le_rfl) forms divisible
  obtain ⟨c, -, law⟩ := exists_eq_smul_of_proportional (basis τ')
    (fun c => comp_mem_thetaFunctions (τ'.isComplexTorusHom_smul γ) (basis _ c))
    (fun _ => thetaBasis_four_ne_zero _ _) fun x => (same (graph x)).symm
  obtain rfl : c = κ := smul_left_injective ℂ (thetaBasis_four_ne_zero _ 0)
    (by simpa [t, ← Pi.zero_def, law] using copy 0)
  exact ⟨γ, rfl, congrFun law⟩
theorem exists_mem_thetaNullStabilizer_theta_eq_mul : ∃ γ ∈ thetaNullStabilizer ι M, γ • τ' = τ ∧
    ∀ x, τ'.theta x 0 = κ * τ.theta (γ.1.map (↑) *ᵥ x) 0 := by
  obtain ⟨γ, τ_eq, law⟩ := exists_eq_smul_and_thetaBasis_eq_smul large h
  have κ_ne : κ ≠ 0 := left_ne_zero_of_smul (h.symm.trans_ne (τ'.thetaNull_ne_zero large))
  have same (a : ι ⊕ ι → ℤ) : τ.thetaBasis 4 (fun s => ((γ.1 *ᵥ a) s / (4 * M : ℕ) : ℝ)) = τ.thetaBasis 4 (fun s => (a s / (4 * M : ℕ) : ℝ)) :=
    smul_right_injective _ κ_ne <| by
      simpa [law, map_intCast_mulVec_div] using thetaBasis_torsion_eq_smul large h a
  obtain ⟨Y, eq⟩ : ∃ Y, γ.1 - 1 = (4 * M) • Y := exists_eq_nsmul fun a => by
    have period : (fun s => ((γ.1 *ᵥ a) s / (4 * M : ℕ) : ℝ)) - (fun s => (a s / (4 * M : ℕ) : ℝ)) ∈ intVectors _ :=
      (τ.proportional_thetaBasis_iff dvd_rfl).1 (by simpa only [same] using .rfl)
    simpa [Matrix.map_sub, sub_mulVec, map_intCast_mulVec_div] using period
  have level : γ ∈ symplecticGroup.congruenceSubgroup ι (2 * M) :=
    map_zmod_eq_one_iff.2 ⟨2 • Y, (eq_add_of_sub_eq' eq).trans (by module)⟩
  refine ⟨γ, ⟨level, fun τ₁ l => funext fun z => ?_⟩, τ_eq.symm, (nsmul_surjective 4).forall.2
    fun y => by simpa only [← thetaBasis_zero, mulVec_smul] using! congrFun (law y) 0⟩
  let x (s) : ℝ := l s / M
  let w : ι ⊕ ι → ℝ := (↑) ∘ (4 • Y *ᵥ l)
  have shift : ((γ.1 *ᵥ l) · / M : _ → ℝ) = x + w := funext fun s => by
    simp [x, w, eq_add_of_sub_eq' eq, add_mulVec, smul_mulVec, add_div, mul_right_comm,
      -nsmul_eq_mul]
  obtain ⟨c, ne : τ.unitaryTheta c.toReal x ≠ 0⟩ :=
    Function.ne_iff.1 (τ.unitaryThetaVector_ne_zero (M := 4) (by decide) x)
  have invariant : τ.unitaryTheta c.toReal (x + w) = τ.unitaryTheta c.toReal x := by
    simpa only [thetaBasis_four_div, shift] using! congrFun (same l) c
  have phase : symplecticPhase x w = 1 := by
    rw [apply_add_eq_symplecticPhase_mul (τ.unitaryTheta _),
      (τ.unitaryTheta_mem_thetaFunctions _).2] at invariant
    simpa [exp_mul_neg_one_zpow_nsmul (by decide) c, ne, -nsmul_eq_mul, -map_neg] using invariant
  rw [shift, theta_add_intCast, Even.neg_one_zpow_nsmul_dotProduct (by decide), phase, one_mul,
    one_mul]
omit h in
theorem proportional_thetaNull_iff : Proportional (τ.thetaNull M) (τ'.thetaNull M) ↔
    ∃ γ ∈ thetaNullStabilizer ι M, γ • τ = τ' := by
  refine ⟨fun same => ?_, fun ⟨γ, mem, eq⟩ => eq ▸ τ.proportional_thetaNull_smul mem⟩
  obtain ⟨κ, -, nulls⟩ := same.symm
  obtain ⟨γ, mem, eq, -⟩ := exists_mem_thetaNullStabilizer_theta_eq_mul large nulls
  exact ⟨γ, mem, eq⟩
end SiegelSpace
end
end

-- Lib.Padic.Ramification.Unramified
section
open IsLocalRing Polynomial NumberField
noncomputable section
namespace PadicPlace
variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p) (E : Type) [Field E] [Algebra E ℂ]
def integers : ValuationSubring E := v.ring.comap (algebraMap E ℂ)
instance : Algebra (v.integers E) v.ring :=
  ((algebraMap (v.integers E) ℂ).codRestrict v.ring (·.2)).toAlgebra
instance {R : Type} [CommRing R] [Algebra R v.Residue] : Algebra.IsIntegral R v.Residue where
  isIntegral a := by
    obtain ⟨f, pos, fixed⟩ := v.exists_pow_eq_self a
    have one_lt : 1 < p ^ f := Nat.one_lt_pow pos.ne' (Fact.out : p.Prime).one_lt
    exact ⟨X ^ p ^ f - X, monic_X_pow_sub (degree_X_le.trans_lt (mod_cast one_lt)), by simp [fixed]⟩
instance [NumberField E] : IsDiscreteValuationRing (v.integers E) := by
  obtain ⟨Q, -, below⟩ := v.isPadic_abs.exists_liesOver E
  rw [show v.integers E = _ from below.comap_valuationSubring]
  infer_instance
variable {v E} {a b : v.integers E}
theorem integers.injective : Function.Injective (algebraMap (v.integers E) ℂ) :=
  (algebraMap E ℂ).injective.comp Subtype.val_injective
theorem integers.dvd_iff : a ∣ b ↔ v.abs (algebraMap _ ℂ b) ≤ v.abs (algebraMap _ ℂ a) :=
  (v.integers E).dvd_iff_valuation_le.trans
    ((v.ring.isEquiv_valuation_comap ..).trans ring_valuation_le_iff)
theorem integers.isUnit_natCast {R : Type} [CommRing R] (f : v.integers E →+* R)
    (d : ℕ) (prime : ¬p ∣ d) : IsUnit (d : R) := by
  have unit : IsUnit (d : v.integers E) := by
    simp [isUnit_iff_dvd_one, dvd_iff, v.isPadic_abs.apply_natCast_eq_one_iff.2 prime]
  simpa using unit.map f
namespace integers
variable {E : IntermediateField ℚ ℂ} (unramified : E ≤ v.inertiaField) {a : v.integers E}
include unramified
theorem algebraMap_eq_zero_iff : algebraMap _ v.Residue a = 0 ↔ ↑p ∣ a := by
  rw [dvd_iff, map_natCast]
  exact residue_eq_zero_iff_abs_lt_one.trans
    ⟨abs_le_of_mem_inertiaField (unramified (a : E).2),
      (·.trans_lt v.isPadic_abs.apply_prime_lt_one)⟩
theorem prime : Prime (p : v.integers E) :=
  have ker : RingHom.ker (algebraMap _ v.Residue) = .span {(p : v.integers E)} :=
    Ideal.ext fun _ ↦ (algebraMap_eq_zero_iff unramified).trans Ideal.mem_span_singleton.symm
  (Ideal.span_singleton_prime (NeZero.ne _)).1 (ker ▸ RingHom.ker_isPrime _)
theorem formallyEtale [NumberField E] : Algebra.FormallyEtale ℤ (v.integers E) := by
  obtain ⟨Q, -, below⟩ := v.isPadic_abs.exists_liesOver E
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) Q.asIdeal := Ideal.ramificationIdx_eq_one_iff.1
    (v.ramificationIdx_eq_one_of_inertia_fixed below fun a ↦
      v.mem_ring_inertiaField (unramified a.2))
  have : Algebra.FinitePresentation (𝓞 ℚ) (𝓞 E) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat (R := 𝓞 ℚ) Q.asIdeal
  have : Algebra.FormallyEtale ℤ (𝓞 ℚ) := .of_equiv Rat.ringOfIntegersEquiv.symm.toIntAlgEquiv
  have := Algebra.FormallyEtale.comp ℤ (𝓞 ℚ) (Localization.AtPrime Q.asIdeal)
  have ring_eq : Q.valuationSubringAtPrime E = v.integers E :=
    Q.valuationSubringAtPrime_eq_valuationSubring.trans below.comap_valuationSubring.symm
  exact ring_eq ▸ .of_equiv (.restrictScalars ℤ
    (IsLocalization.algEquiv Q.asIdeal.primeCompl (Localization.AtPrime Q.asIdeal) _))
end integers
variable (padic : ∀ a : E, algebraMap E ℂ a ∈ v.ofPadic.range)
include padic
theorem integers.exists_dvd_sub (a : v.integers E) : ∃ c : ℕ, ↑p ∣ a - c := by
  obtain ⟨z, eq : v.ofPadic z = algebraMap _ ℂ a⟩ := mem_padicInt_iff.1 ⟨a.2, padic a⟩
  obtain ⟨c, close : dist z c < v.abs p⟩ :=
    PadicInt.denseRange_natCast.exists_dist_lt z (v.abs.pos (NeZero.ne (p : ℂ)))
  rw [dist_eq_norm, PadicInt.norm_def, ← v.abs_ofPadic] at close
  exact ⟨c, dvd_iff.2 (by simpa [eq] using close.le)⟩
theorem integers.ringHom_ext {A : Type} [CommRing A] [IsHausdorff (.span {(p : A)}) A]
    (f g : v.integers E →+* A) : f = g :=
  RingHom.ext_of_natCast_dvd_sub fun a ↦
    have ⟨c, close⟩ := exists_dvd_sub padic a
    ⟨c, by simp, close⟩
end PadicPlace
end
end

-- Lib.Padic.Ramification.Witt
section
open IsLocalRing MulAction
noncomputable section
namespace PadicPlace
variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)
abbrev Witt : Type := WittVector p v.Residue
abbrev WittField : Type := FractionRing v.Witt
open Polynomial in
theorem ringHom_ext_of_residue_eq {j j' : v.Witt →+* v.ring}
    (congruent : ∀ a, residue v.ring (j a) = residue v.ring (j' a)) : j = j' := by
  refine WittVector.ringHom_ext fun c ↦ ?_
  obtain ⟨f, pos, fixed⟩ := v.exists_pow_eq_self c
  have root (j : v.Witt →+* v.ring) : eval (j (.teichmuller p c)) (X ^ p ^ f - X) = 0 := by
    simp [← map_pow, fixed]
  refine eq_of_eval_eq_zero_of_not_isUnit_sub (root j) (root j') ?_ ?_
  · simp [← residue_ne_zero_iff_isUnit, congruent]
  · simp [← residue_ne_zero_iff_isUnit, derivative_X_pow, pos.ne']
theorem exists_residue_fontaineTheta_map_eq : ∃ i : v.Residue →+* PreTilt v.ring p,
    ∀ a : v.Witt, residue _ (WittVector.fontaineTheta _ p (a.map i)) = a.coeff 0 := by
  let T := PreTilt v.ring p
  let := ZMod.algebra v.Residue p
  let := ZMod.algebra T p
  let e : v.Residue →ₐ[ZMod p] FractionRing T := IsAlgClosed.lift
  have integral (a) : IsIntegral (ZMod p) (e a) := (Algebra.IsIntegral.isIntegral a).map e
  obtain ⟨i, -⟩ := RingHom.exists_comp_eq_of_forall_mem_range (IsFractionRing.injective T _)
    e.toRingHom fun a ↦ IsIntegrallyClosed.algebraMap_eq_of_integral (integral a).tower_top
  let π : ModP v.ring p →+* v.Residue := Ideal.Quotient.factor (by simpa using Fact.out)
  let ρ := (π.comp (PreTilt.coeff 0)).comp i
  have bijective : Function.Bijective ρ :=
    let := ρ.toAlgebra
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let σ := RingEquiv.ofBijective ρ bijective
  exact ⟨i.comp σ.symm, fun a ↦
    (have eqStep1 := WittVector.mk_fontaineTheta _; congr(π ($eqStep1))).trans (σ.apply_symm_apply (a.coeff 0))⟩
def toTilt : v.Residue →+* PreTilt v.ring p := v.exists_residue_fontaineTheta_map_eq.choose
def ofWitt : v.Witt →+* v.ring := (WittVector.fontaineTheta _ p).comp (WittVector.map v.toTilt)
variable {v} in
@[simp] theorem fontaineTheta_map_toTilt (a : v.Witt) :
    WittVector.fontaineTheta v.ring p (a.map v.toTilt) = v.ofWitt a := rfl
theorem residue_ofWitt (a : v.Witt) : residue v.ring (v.ofWitt a) = a.coeff 0 :=
  v.exists_residue_fontaineTheta_map_eq.choose_spec a
theorem residue_comp_ofWitt_surjective : Function.Surjective ((residue _).comp v.ofWitt) :=
  fun a ↦ ⟨.teichmuller p a, by simp [v.residue_ofWitt]⟩
theorem isInjectiveMod_ofWitt : v.ofWitt.IsInjectiveMod p := fun a dvd ↦
  WittVector.natCast_dvd_iff_coeff_zero_eq_zero.2
    (by simpa [residue_ofWitt] using map_dvd (residue _) dvd)
theorem ofWitt_injective : Function.Injective v.ofWitt := v.isInjectiveMod_ofWitt.injective
instance : IsRationalization v.ring ℂ := ValuationRing.isRationalization p
abbrev ofWittField : v.WittField →+* ℂ := v.ofWitt.rationalize
abbrev frobenius : v.WittField →+* v.WittField :=
  (WittVector.frobenius : v.Witt →+* v.Witt).rationalize
variable {v}
theorem ofWittField_algebraMap (a : v.Witt) : v.ofWittField (algebraMap _ _ a) = v.ofWitt a :=
  v.ofWitt.rationalize_algebraMap a
variable (v) in
def wittEmbedding : v.Witt →+* ℂ := v.ring.subtype.comp v.ofWitt
theorem wittEmbedding_injective : Function.Injective v.wittEmbedding :=
  v.ring.subtype_injective.comp v.ofWitt_injective
theorem ofWittField_ofPadic (a : ℚ_[p]) :
    v.ofWittField (WittVector.ofPadic p _ a) = v.ofPadic a := by
  let i := (v.ofPadic.comp PadicInt.Coe.ringHom).codRestrict v.ring fun z ↦
    (abs_ofPadic z.1).trans_le z.2
  have extension : i.rationalize = v.ofPadic := i.rationalize_eq_of_map_algebraMap fun _ ↦ rfl
  rw [← RingHom.comp_apply, ← RingHom.rationalize_comp, Subsingleton.elim (v.ofWitt.comp _) i,
    extension]
theorem IsFrobeniusPow.map_ofWitt {f : ℕ} {τ : ℂ ≃+* ℂ}
    (hτ : v.IsFrobeniusPow f τ) (a : v.Witt) :
    τ (v.ofWitt a) = v.ofWitt ((WittVector.frobenius ^ f : v.Witt →+* v.Witt) a) := by
  have comm : hτ.ringHom.comp v.ofWitt = v.ofWitt.comp (WittVector.frobenius ^ f) :=
    v.ringHom_ext_of_residue_eq fun b ↦ by
      simp [hτ.residue_ringHom, residue_ofWitt, WittVector.iterate_frobenius_coeff]
  exact congr(($comm a : ℂ))
theorem IsFrobeniusPow.map_ofWittField {f : ℕ} {τ : ℂ ≃+* ℂ} (hτ : v.IsFrobeniusPow f τ)
    (a : v.WittField) : τ (v.ofWittField a) = v.ofWittField (v.frobenius^[f] a) := by
  have semiconj :
      Function.Semiconj (algebraMap v.Witt v.WittField) WittVector.frobenius v.frobenius :=
    fun b ↦ (RingHom.rationalize_algebraMap _ b).symm
  have on_field : τ.toRingHom.comp v.ofWittField = v.ofWittField.comp (v.frobenius ^ f) :=
    IsFractionRing.ringHom_ext (A := v.Witt) fun b ↦ by
      simpa [ofWittField_algebraMap, ← (semiconj.iterate_right f).eq] using hτ.map_ofWitt b
  simpa using RingHom.congr_fun on_field a
theorem smul_ofWittField (γ : v.inertia) (a : v.WittField) :
    γ • v.ofWittField a = v.ofWittField a :=
  γ.2.map_ofWittField a
section Root
open Polynomial
variable {ε : ℕ} {ϖ : ℂ} (hϖ : ϖ ^ ε = p)
include hϖ
theorem index_stabilizer_of_pow_eq_prime : (stabilizer v.inertia ϖ).index = ε := by
  have roots : orbit v.inertia ϖ ⊆ nthRootsFinset ε (p : ℂ) := by
    rintro _ ⟨γ, rfl⟩
    simp [mem_nthRootsFinset (pos_of_pow_eq_prime hϖ), ← map_pow, hϖ, Subgroup.smul_def]
  have : (stabilizer v.inertia ϖ).FiniteIndex :=
    finite_orbit_iff.1 ((Finset.finite_toSet _).subset roots)
  refine le_antisymm ?_ ?_
  · grw [index_stabilizer, Set.ncard_le_ncard roots, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (card_nthRoots ..)
  ·
    obtain ⟨pos, lt⟩ := v.abs_mem_Ioo_of_pow_eq_prime hϖ
    rw [← pow_le_pow_iff_right_of_lt_one₀ pos lt, ← map_pow _ _ ε, hϖ]
    exact abs_pow_index_le (·.2) lt
theorem finiteIndex_stabilizer_of_pow_eq_prime : (stabilizer v.inertia ϖ).FiniteIndex :=
  ⟨(index_stabilizer_of_pow_eq_prime hϖ).trans_ne (pos_of_pow_eq_prime hϖ).ne'⟩
theorem natCast_dvd_pow {z : v.ring} (fixed : z.1 ∈ FixedPoints.subfield (stabilizer v.inertia ϖ) ℂ)
    (small : v.abs z < 1) : ↑p ∣ z ^ ε :=
  have := finiteIndex_stabilizer_of_pow_eq_prime (v := v) hϖ
  dvd_iff_abs_le.2 <| by
    simpa [index_stabilizer_of_pow_eq_prime hϖ] using abs_pow_index_le fixed small
end Root
section Digits
variable {ε : ℕ} {ϖ z : v.ring} (root : ϖ ^ ε = p)
  (fixed : z.1 ∈ FixedPoints.subfield (stabilizer v.inertia ϖ.1) ℂ)
include root fixed
theorem exists_eq_root_mul (small : v.abs z < 1) :
    ∃ y : v.ring, y.1 ∈ FixedPoints.subfield (stabilizer v.inertia ϖ.1) ℂ ∧ z = ϖ * y := by
  have hϖ : ϖ.1 ^ ε = p := congr(($root).1)
  obtain ⟨y, rfl⟩ : ϖ ∣ z := (dvd_iff_natCast_dvd_pow root).2 (natCast_dvd_pow hϖ fixed small)
  exact ⟨y, by simpa [ne_zero_of_pow_eq_prime hϖ] using div_mem fixed (y := ϖ.1) (·.2), rfl⟩
theorem exists_sum_ofWitt_mul_pow_eq :
    ∃ a : Fin ε → v.Witt, ∑ i, v.ofWitt (a i) * ϖ ^ i.1 = z := by
  let F := FixedPoints.subfield (stabilizer v.inertia ϖ.1) ℂ
  have digit (z : v.ring) (fixed : z.1 ∈ F) : ∃ t y, ↑y ∈ F ∧ z = v.ofWitt t + ϖ * y := by
    obtain ⟨t, same⟩ := v.residue_comp_ofWitt_surjective (residue _ z)
    let d := z - v.ofWitt t
    have invariant : d.1 ∈ F := sub_mem fixed fun γ ↦ γ.1.2.map_ofWitt t
    have small : v.abs d < 1 := residue_eq_residue_iff.1 same.symm
    obtain ⟨y, hy, eq : d = ϖ * y⟩ := exists_eq_root_mul root invariant small
    exact ⟨t, y, hy, eq_add_of_sub_eq' eq⟩
  let f (k : ℕ) : (Fin k → v.Witt) →+ v.ring :=
    .mk' (fun a ↦ ∑ i, v.ofWitt (a i) * ϖ ^ i.1) (by simp [add_mul, Finset.sum_add_distrib])
  have digits (k : ℕ) (z : v.ring) (fixed : z.1 ∈ F) : ∃ a y, ↑y ∈ F ∧ z = f k a + ϖ ^ k * y := by
    induction k with
    | zero => exact ⟨0, z, fixed, by simp [f]⟩
    | succ k ih =>
      obtain ⟨a, y, hy, rfl⟩ := ih
      obtain ⟨t, y', hy', rfl⟩ := digit y hy
      refine ⟨Fin.snoc a t, y', hy', ?_⟩
      simp [f, Fin.sum_univ_castSucc]
      ring
  exact (f ε).mem_range_of_eq_add_mul (p := p) (by simpa only [root] using digits ε) fixed
end Digits
def inertiaHom (τ : v.inertia) : v.ring →+* v.ring := IsFrobeniusPow.ringHom τ.2
theorem mem_range_ofWitt {z : v.ring} (fixed : z.1 ∈ v.inertiaField) : z ∈ v.ofWitt.range :=
  have ⟨a, eq⟩ := exists_sum_ofWitt_mul_pow_eq (pow_one (p : v.ring)) fun τ ↦ fixed τ
  ⟨a 0, by simpa using eq⟩
theorem mem_range_ofWittField {z : ℂ} (fixed : z ∈ v.inertiaField) :
    z ∈ v.ofWittField.fieldRange := by
  wlog mem : z ∈ v.ring generalizing z
  · exact inv_mem_iff.1 <| this (inv_mem fixed) ((v.ring.mem_or_inv_mem z).resolve_left mem)
  obtain ⟨a, eq⟩ := mem_range_ofWitt (z := ⟨z, mem⟩) fixed
  exact ⟨_, (ofWittField_algebraMap a).trans congr($eq)⟩
theorem IsFrobeniusPow.mem_range_ofPadic {φ : ℂ ≃+* ℂ} (hφ : v.IsFrobeniusPow 1 φ) {a : ℂ}
    (unramified : a ∈ v.inertiaField) (fixed : φ a = a) : a ∈ v.ofPadic.range := by
  obtain ⟨b, rfl⟩ := v.mem_range_ofWittField unramified
  obtain ⟨z, rfl⟩ := WittVector.FractionRing.frobenius_eq_self_iff.1
    (v.ofWittField.injective ((hφ.map_ofWittField b).symm.trans fixed))
  exact ⟨z, (ofWittField_ofPadic z).symm⟩
theorem mem_range_ofPadic {a : ℂ} (fixed : ∀ ρ ∈ v.decompositionGroup, ρ a = a) :
    a ∈ v.ofPadic.range :=
  have ⟨φ, hφ⟩ := v.exists_isFrobenius
  hφ.mem_range_ofPadic (fun τ ↦ fixed τ τ.2.abs_map) (fixed φ hφ.abs_map)
variable (v) in
def wittIntegers : ValuationSubring v.WittField := v.ring.comap v.ofWittField
theorem wittIntegers_eq_range :
    v.wittIntegers.toSubring = (algebraMap v.Witt v.WittField).range :=
  Subring.ext fun _ ↦ .trans (by simp [wittIntegers])
    v.isInjectiveMod_ofWitt.rationalize_mem_range_iff
variable (v) in
def wittIntegersEquiv : v.Witt ≃+* v.wittIntegers :=
  (algebraMap _ _).equivOfRangeEq (IsFractionRing.injective _ _)
    (SetLike.ext'_iff.1 wittIntegers_eq_range.symm)
instance : IsDiscreteValuationRing v.wittIntegers :=
  IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing v.wittIntegersEquiv
end PadicPlace
end
end
