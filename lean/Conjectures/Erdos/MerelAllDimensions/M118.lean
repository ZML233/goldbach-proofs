import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M116

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Automorphic.Cusp.Bound
section
open Matrix Complex Set Filter Topology SeveralVariables Size
namespace HermitianDatum
variable {n k l : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {f u : (Fin n → ℝ) → ℂ}
  {y : Fin n → ℝ}
variable [Γ.FiniteIndex]
theorem automorphicForms_le_growthLE (k : ℕ) :
    D.automorphicForms Γ k ≤ D.growthLE (3 * n * k) := fun f hf => by
  obtain ⟨s, small⟩ := (eventually_isSmallQuotient Γ 𝒮).exists
  obtain ⟨q, growth⟩ := mem_moderateGrowth_iff_exists_growthLE.1 hf.1
  obtain ⟨C, hC, le_C⟩ := exists_nonneg_norm_le_of_mem_growthLE growth
  let M := C * (1 + 𝒮 (s + 140)) ^ q
  have core (x) (thick : D.IsThick (𝒮 (s + 50)) x) : D.peterssonNorm k f x ≤ M := by
    obtain ⟨γ, hγ, mem, norm_le : _ ≤ (𝒮 (s + 140) : ℝ)⟩ :=
      small.exists_act_mem_domainNormLE_of_isThick absorbs_id (thick.mono (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
    grw [← hf.2.peterssonNorm_act hγ thick.mem, peterssonNorm_le_norm mem, le_C _ mem, norm_le]
  have ⟨holomorphic, moderate⟩ := hf.1
  have maximum {κ y} (thick : D.IsThick κ y) : D.peterssonNorm k f y ≤ (2 * κ) ^ (n * k) * M :=
    (small.isSmallSlice absorbs_id thick.mem).peterssonNorm_le_pow_mul
      (slice_top y ▸ holomorphic) (slice_top y ▸ moderate) (core · ·.2)
      ⟨self_mem_slice thick.mem, thick⟩
  have bound (y) (hy : y ∈ D.domain) : D.peterssonNorm k f y ≤
      (2 * 𝒮 (s + 10)) ^ (n * k) * M * (1 + ‖y‖) ^ (2 * (n * k)) := by
    have thick : D.IsThick (𝒮 (s + 10) * (1 + ‖y‖) ^ 2) y :=
      (isShortBasis_one (small.sizeIn absorbs_id) hy).isThick
    grw [maximum thick, ← mul_assoc 2, mul_pow, ← pow_mul, mul_right_comm]
  rw [show 3 * n * k = n * k + 2 * (n * k) by ring]
  exact ⟨holomorphic, isBigO_of_peterssonNorm_le subset_rfl bound⟩
theorem exists_peterssonNorm_mul_le (hu : u ∈ D.boundedForms Γ l) (hl : 0 < l) {E : Type}
    [NormedAddCommGroup E] {v : _ → E} (hv : IsPolyBounded (.principal D.domain) v id) :
    ∃ B, ∀ y ∈ D.domain, ∃ γ ∈ Γ, D.peterssonNorm l u y * ‖v (γ • y)‖ ≤ B := by
  obtain ⟨A, m, v_le⟩ := isPolyBounded_principal.1 hv
  obtain ⟨s, small⟩ := (eventually_isSmallQuotient Γ 𝒮).exists
  obtain ⟨C, hC, decay⟩ := exists_peterssonNorm_le_exp hl hu
  let ε := (Γ.index : ℝ)⁻¹
  let B := |A| * C * (1 + 𝒮 (s + 200)) ^ m
  refine ⟨B * (1 + m / ε) ^ m, fun y hy => ?_⟩
  obtain ⟨c, -⟩ := exists_cuspPosition (small.discrLE absorbs_id) hy
  set t := ‖c.depth‖
  obtain ⟨γ, hγ, norm_le⟩ : ∃ γ ∈ Γ, ‖γ • y‖ ≤ 𝒮 (s + 200) * (1 + t / 2) :=
    small.exists_norm_act_le absorbs_id c.isThick c.hodgeNormsComparable
  refine ⟨γ, hγ, ?_⟩
  have linear : 1 + ‖γ • y‖ ≤ (1 + 𝒮 (s + 200)) * (1 + t) := by
    grw [norm_le, half_le_self (norm_nonneg _)]
    linarith [norm_nonneg c.depth]
  replace decay : D.peterssonNorm l u y ≤ C * Real.exp (-(t * ε)) := decay c
  calc D.peterssonNorm l u y * ‖v (γ • y)‖
    _ ≤ C * Real.exp (-(t * ε)) * (|A| * (1 + ‖γ • y‖) ^ m) := by
        grw [decay, v_le _ (act_mem_domain γ hy), le_abs_self A, id]
    _ ≤ B * (Real.exp (-(ε * t)) * (1 + t) ^ m) := by
        grw [linear, mul_pow, mul_comm t]
        exact le_of_eq (by ring)
    _ ≤ _ := by grw [Real.exp_neg_mul_mul_pow_le (by positivity [Γ.index_pos]) (norm_nonneg _)]
theorem mul_mem_boundedForms_of_mem_automorphicForms (hf : f ∈ D.automorphicForms Γ k)
    (hu : u ∈ D.boundedForms Γ l) (hl : 0 < l) :
    f * u ∈ D.boundedForms Γ (k + l) := by
  have form := mul_mem_automorphicForms hf (boundedForms_le_automorphicForms hu)
  obtain ⟨B, bound⟩ := exists_peterssonNorm_mul_le hu hl hf.1.2
  refine ⟨form.1.1, form.2, B, fun y hy => ?_⟩
  obtain ⟨γ, hγ, le_B⟩ := bound y hy
  calc _ = D.peterssonNorm l u y * D.peterssonNorm k f (γ • y) := by
        rw [peterssonNorm_mul, hf.2.peterssonNorm_act hγ hy, mul_comm]
    _ ≤ B := by
        grw [peterssonNorm_le_norm (act_mem_domain γ hy), le_B]
        exact peterssonNorm_nonneg
theorem exists_act_mem_domainNormLE_of_le_peterssonNorm (hu : u ∈ D.boundedForms Γ l) (hl : 0 < l)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ y ∈ D.domain, ε ≤ D.peterssonNorm l u y → ∃ γ ∈ Γ, γ • y ∈ D.domainNormLE R := by
  obtain ⟨B, bound⟩ := exists_peterssonNorm_mul_le hu hl isPolyBounded_self
  refine ⟨B / ε, fun y hy le => (bound y hy).imp fun γ ⟨hγ, le_B⟩ =>
    ⟨hγ, act_mem_domain γ hy, (le_div_iff₀' hε).2 ?_⟩⟩
  grw [← le_B, ← le, id]
end HermitianDatum
end

-- Lib.Automorphic.Degree.Dimension
section
open ChartedSet Matrix Set SeveralVariables Topology
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {p x y : Fin n → ℝ}
  {Γ : Subgroup D.aut} {τ : GrowthScale} {s k q t : ℕ} {f : (Fin n → ℝ) → ℂ} {M : ℝ}
namespace IsSmallSlice
variable (hU : D.IsSmallSlice U y τ s)
include hU
theorem eqOn_zero_of_dense (dense : ∀ x ∈ D.thickPart U y (τ (s + 50)),
      ∃ p ∈ D.slice U y, f p = 0 ∧ D.HodgeNormsComparable (1 + (τ (s + 70) : ℝ)⁻¹) p x)
    (hf : f ∈ D.growthLE (τ s)) : EqOn f 0 (D.slice U y) := by
  set L := τ (s + 65) with hL
  let N := D.peterssonNorm (τ s) f
  let ρ : ℝ := 1 + (L : ℝ)⁻¹
  have n_le := hU.discrLE.dim_le
  refine hU.eqOn_zero_of_forall_le_div (growthLE_le_bounded (sep_subset ..) hf) (κ := τ (s + 50))
    (l := L) (Nat.lt_of_add_one_le (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))) fun B bound x ⟨hx, thick⟩ => ?_
  have halves (i) : ∀ z ∈ D.thickPart U y (τ (s + 50) / (ρ ^ i) ^ 2), N z ≤ B / 2 ^ i := by
    induction i with
    | zero => simpa using bound
    | succ i ih =>
      intro z ⟨hz, thick⟩
      obtain ⟨p, hp, zero, close⟩ :=
        dense z ⟨hz, thick.mono (div_le_self (by positivity) (by bound))⟩
      simp only [thickPart, ← slice_eq_of_mem hz] at hp ih
      have schwarz : N z ≤ 3 * N p + B / 2 ^ i / (2 * 1) :=
        (hU.isNormalisedSubalgebra.of_mem_slice hz).peterssonNorm_le_add hf.1
          (Nat.lt_of_add_one_le (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))) le_rfl (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible exact GrowthScale.one_le_cast _ _); positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
          (fun w hw (step : D.HodgeNormsComparable ρ z w) =>
            ih w ⟨hw, thick.of_hodgeNormsComparable step (le_of_eq (by field))⟩) hp close.symm
      simpa [N, peterssonNorm.eq_1 D _ f p, zero, pow_succ, div_div] using schwarz
  refine halves L x ⟨hx, thick.mono ?_⟩
  grw [le_div_iff₀ (by positivity), Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
  (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity))
theorem eqOn_zero_of_high_order_zeros
    (hf : f ∈ bounded (D.slice U y) D.harishChandraCoord D.kernelMetric k)
    (ht : τ (s + 70) * (k + 1) ≤ t)
    (dense : ∀ x ∈ D.thickPart U y (τ (s + 40)), ∃ p ∈ D.slice U y,
      D.HodgeNormsComparable (τ (s + 50)) x p ∧ VanishesToOrder f p t (𝓝[D.slice U y] p)) :
    EqOn f 0 (D.slice U y) := by
  set κ := τ (s + 50) with hκ
  set r := τ (s + 57) with hr
  refine hU.eqOn_zero_of_forall_le_div hf (κ := r) (lt_add_one _) fun B bound z ⟨hz, thick⟩ => ?_
  obtain ⟨p, hp, near, order⟩ := dense z ⟨hz, thick⟩
  have around (w) (hw : w ∈ D.slice U y) (close : D.HodgeNormsComparable (2 * κ) p w) :
      D.peterssonNorm k f w ≤ B :=
    bound w ⟨hw, thick.of_hodgeNormsComparable (near.trans close) (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); positivity; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity))⟩
  have enough := calc 2 * κ * (κ * n * k + (r * (n * k) + 1))
    _ ≤ 2 * κ * (κ * n + r * n + 1) * (k + 1) := by lia
    _ ≤ t := ht.trans' (Nat.mul_le_mul_right _ (by (focus have := (hU.discrLE.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))))
  rw [← slice_eq_of_mem hp] at hf hz around order
  exact near.symm.peterssonNorm_le_of_vanishesToOrder (hU.isNormalisedSubalgebra.of_mem_slice hp)
    hz hf.1 (Nat.mul_le_pow (by simp) κ) around enough order
theorem exists_isNet (Γ : Subgroup D.aut) [Γ.FiniteIndex] :
    ∃ T, T.card ≤ τ (s + 60) * Γ.index ∧ IsNet (D.slice U y) D.harishChandraCoord D.kernelMetric
      (SetLike.coe (Γ ⊓ MulAction.stabilizer D.aut (D.slice U y))) T (τ (s + 70)) := by
  obtain ⟨T, subset, card_le, net⟩ := (hU.mono (s.le_add_right 40)).exists_net Γ
  refine ⟨T, card_le, {
    differentiable γ _ := (γ.1.1.map ((↑) : ℤ → ℝ)).mulVecLin.toContinuousLinearMap.differentiable
    mapsTo γ hγ _ hx := hγ.2.le (smul_mem_smul_set hx)
    mem q hq := (subset hq).1
    eqOn_zero k f hf zeros := hU.eqOn_zero_of_high_order_zeros hf le_rfl fun x hx => ?_ }⟩
  obtain ⟨γ, hγ, q, hq, close⟩ := net x hx
  obtain ⟨p, hp, rfl⟩ : q ∈ γ • D.slice U y := hγ.2.ge (subset hq).1
  exact ⟨p, hp, (isRealAut_coe γ).hodgeNormsComparable_iff.1 close, zeros γ hγ p hp hq⟩
end IsSmallSlice
theorem rank_formSpace_le (Γ : Subgroup D.aut) [Γ.FiniteIndex] (disc : D.DiscrLE τ s) (k : ℕ) :
    Module.rank ℂ (D.formSpace Γ k) ≤ (τ (s + 80) * Γ.index * (k + 1) ^ D.dim : ℕ) := by
  have keeps (f) (hf : f ∈ D.automorphicForms Γ k) (γ) (hγ : γ ∈ Γ) (x) :
      f =O[𝓝[D.domain] x] (f ∘ (γ • ·)) := by
    obtain ⟨C, -, le⟩ := exists_nonneg_norm_le_of_mem_growthLE
      ((isRealAut_coe γ).slash_mem_growthLE (k := k) (SetLike.one_mem_graded _))
    refine .of_bound C (eventually_nhdsWithin_of_forall fun z hz => ?_)
    calc ‖f z‖ = ‖D.slash k (D.realMatrix γ) 1 z * f (γ • z)‖ :=
          congrArg _ ((one_div_mul_eq_div ..).trans (hf.2 γ hγ hz)).symm
      _ ≤ C * ‖f (γ • z)‖ := by grw [norm_mul, le z hz, pow_zero, mul_one]
  have n_le := disc.dim_le
  have whole : D.IsSmallSlice ⊤ D.base τ s := isSmallSlice_top disc base_mem_domain
  obtain ⟨T, card_le : T.card ≤ τ (s + 60) * Γ.index, net⟩ := whole.exists_isNet Γ
  rw [slice_top] at net
  let V := (D.automorphicForms Γ k).map D.restrict.toLinearMap
  have embeds : Module.rank ℂ (D.formSpace Γ k) ≤ Module.rank ℂ V :=
    (D.holomorphic.val.toLinearMap.submoduleComap V).rank_le_of_injective fun _ _ eq =>
      Subtype.ext (Subtype.ext congr($eq))
  have rank_le : Module.rank ℂ V ≤ (T.card * (τ (s + 70) * (3 * n * k + 1)) ^ D.dim : ℕ) :=
    net.rank_map_le D.fixedChart.toChart
      ((automorphicForms_le_growthLE k).trans (growthLE_le_bounded subset_rfl))
      fun f hf γ hγ x _ => keeps f hf γ hγ.1 x
  have factor : τ (s + 60) * (τ (s + 70) * (3 * n + 1)) ^ D.dim ≤ τ (s + 80) := by
    (focus have := (D.dim_le_rank.trans n_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have degree : 3 * n * k + 1 ≤ (3 * n + 1) * (k + 1) := by lia
  grw [embeds, rank_le, card_le, degree, ← factor, ← mul_assoc, mul_pow, ← mul_assoc,
    mul_right_comm (τ (s + 60))]
theorem finrank_formSpace_le (disc : D.DiscrLE τ s) [Γ.FiniteIndex] (k : ℕ) :
    Module.finrank ℂ (D.formSpace Γ k) ≤ τ (s + 80) * Γ.index * (k + 1) ^ D.dim :=
  Module.finrank_le_of_rank_le (rank_formSpace_le Γ disc k)
variable (Γ) [Γ.FiniteIndex]
instance finite_formSpace (k : ℕ) : Module.Finite ℂ (D.formSpace Γ k) :=
  have ⟨_, _, disc⟩ := D.exists_discrLE
  have := Module.Free.of_divisionRing ℂ (D.formSpace Γ k)
  Module.rank_lt_aleph0_iff.1 <|
    (rank_formSpace_le Γ disc k).trans_lt Cardinal.natCast_lt_aleph0
variable {Γ}
open MvPolynomial in
theorem exists_isHomogeneous_eval_eq_zero (disc : D.DiscrLE τ s) {w : ℕ} {ι : Type} [Fintype ι]
    (many : D.dim + 1 < Fintype.card ι) {θ : (Fin n → ℝ) → ι → ℂ}
    (hθ : ∀ i, (θ · i) ∈ D.automorphicForms Γ w) : ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧
      P.IsHomogeneous ((D.dim + 1).factorial * (τ (s + 80) * Γ.index * (w + 1) ^ D.dim)) ∧
        ∀ y ∈ D.domain, eval (θ y) P = 0 := by
  obtain ⟨P, ne, homogeneous, zero : P.aeval (D.holomorphicComponent θ) = 0⟩ :=
    exists_isHomogeneous_map_eq_zero_of_forall_rank_le (V := fun j => D.formSpace Γ (w * j))
      (aeval (D.holomorphicComponent θ)).toLinearMap (fun j => rank_formSpace_le Γ disc (w * j))
      many fun _ _ => aeval_holomorphicComponent_mem_formSpace hθ
  refine ⟨P, ne, homogeneous, fun y hy => ?_⟩
  calc eval (θ y) P = (P.aeval (D.holomorphicComponent θ)).1 ⟨y, hy⟩ :=
        (aeval_holomorphicComponent_apply (isHolomorphic_of_mem_automorphicForms <| hθ ·) P
          ⟨y, hy⟩).symm
    _ = 0 := by simp [zero]
end HermitianDatum
end
end

-- Lib.Automorphic.Degree.Basis
section
open Matrix Set Filter Asymptotics
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {w : ℕ} {κ : Type}
  {z : (Fin n → ℝ) → κ → ℂ}
variable (D Γ w) in
noncomputable def cuspFormSpace : Submodule ℂ (D.domain → ℂ) :=
  (D.boundedForms Γ w).map D.restrict.toLinearMap
theorem cuspFormSpace_le :
    D.cuspFormSpace Γ w ≤ (D.formSpace Γ w).map D.holomorphic.val.toLinearMap := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨_, toHolomorphic_mem_formSpace (boundedForms_le_automorphicForms hf),
    val_toHolomorphic hf.1⟩
instance finite_cuspFormSpace (Γ : Subgroup D.aut) [Γ.FiniteIndex] (w : ℕ) :
    Module.Finite ℂ (D.cuspFormSpace Γ w) :=
  Submodule.finiteDimensional_of_le cuspFormSpace_le
variable (D Γ w z) in
structure SpansCuspForms : Prop where
  mem_boundedForms : ∀ i, (z · i) ∈ D.boundedForms Γ w
  spans : D.cuspFormSpace Γ w ≤ .span ℂ (range fun i => D.restrict (z · i))
variable (D Γ w z) in
structure IsFormBasis : Prop extends D.SpansCuspForms Γ w z where
  linearIndependent : LinearIndependent ℂ fun i => D.restrict (z · i)
theorem exists_isFormBasis_restrict_eq (B : Module.Basis κ ℂ (D.cuspFormSpace Γ w)) :
    ∃ z : (Fin n → ℝ) → κ → ℂ, D.IsFormBasis Γ w z ∧ ∀ i, D.restrict (z · i) = B i := by
  choose z mem restrict_eq using fun i => Submodule.mem_map.1 (B i).2
  have eq : (fun i => D.restrict (z i)) = (D.cuspFormSpace Γ w).subtype ∘ B := funext restrict_eq
  refine ⟨fun y i => z i y, ⟨⟨mem, ?_⟩, ?_⟩, restrict_eq⟩
  · rw [eq, range_comp, Submodule.span_image, B.span_eq, Submodule.map_subtype_top]
  · rw [eq]
    exact B.linearIndependent.map' _ (Submodule.ker_subtype _)
theorem exists_isFormBasis (Γ : Subgroup D.aut) [Γ.FiniteIndex] (w : ℕ) :
    ∃ (r : ℕ) (z : (Fin n → ℝ) → Fin r → ℂ), D.IsFormBasis Γ w z :=
  have ⟨z, basis, _⟩ := exists_isFormBasis_restrict_eq (Module.finBasis ℂ (D.cuspFormSpace Γ w))
  ⟨_, z, basis⟩
theorem SpansCuspForms.of_comp {ι : Type} (η : ι → κ) (hη : D.SpansCuspForms Γ w (z · ∘ η))
    (mem : ∀ i, (z · i) ∈ D.boundedForms Γ w) : D.SpansCuspForms Γ w z where
  mem_boundedForms := mem
  spans := hη.spans.trans (Submodule.span_mono fun _ ⟨i, eq⟩ ↦ ⟨η i, eq⟩)
namespace SpansCuspForms
variable (hz : D.SpansCuspForms Γ w z)
include hz
theorem mem_automorphicForms (i) :
    (z · i) ∈ D.automorphicForms Γ w := boundedForms_le_automorphicForms (hz.mem_boundedForms i)
theorem mem_formSpace (i) : D.holomorphicComponent z i ∈ D.formSpace Γ w :=
  toHolomorphic_mem_formSpace (hz.mem_automorphicForms i)
theorem span_eq : .span ℂ (range fun i => D.restrict (z · i)) = D.cuspFormSpace Γ w :=
  hz.spans.antisymm' <| Submodule.span_le.2 <| range_subset_iff.2 fun i ↦
    ⟨_, hz.mem_boundedForms i, rfl⟩
variable [Fintype κ]
theorem exists_eq_sum {f} (hf : f ∈ D.boundedForms Γ w) :
    ∃ a : κ → ℂ, ∀ y ∈ D.domain, f y = ∑ j, a j * z y j := by
  obtain ⟨a, eq⟩ : ∃ a : κ → ℂ, ∑ j, a j • D.restrict (z · j) = D.restrict f :=
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hz.spans ⟨f, hf, rfl⟩)
  exact ⟨a, fun y hy ↦ by simpa [restrict] using congrFun eq.symm ⟨y, hy⟩⟩
open MvPolynomial in
theorem exists_eval_eq {f} (hf : f ∈ D.boundedForms Γ w) :
    ∃ L : MvPolynomial κ ℂ, L.IsHomogeneous 1 ∧ ∀ y ∈ D.domain, f y = eval (z y) L :=
  have ⟨b, eq⟩ := hz.exists_eq_sum hf
  ⟨∑ i, C (b i) * X i, .sum _ _ _ fun i _ ↦ (isHomogeneous_X ℂ i).C_mul _, by simpa⟩
end SpansCuspForms
variable (D w z) in
theorem exists_one_le_mul_of_isLargeAt [Fintype κ] : ∃ B, ∀ {y A} {a : κ → ℂ}, y ∈ D.domain →
    D.IsLargeAt w (fun x ↦ ∑ j, a j * z x j) y A → 1 ≤ A * (B * D.peterssonNorm w z y) := by
  let Z (x) := (D.kernelMetric x ^ w : ℂ) • z x
  have norm_Z (x) : ‖Z x‖ = D.peterssonNorm w z x := by
    simp [Z, norm_smul, peterssonNorm, mul_comm]
  obtain ⟨b, mem, spans, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Z '' D.domain)
  let V := Submodule.span ℂ (range b)
  let β := Module.Basis.span independent
  obtain ⟨B, -, bound : ∀ {φ : V →L[ℂ] ℂ} {M}, 0 ≤ M → (∀ i, ‖φ (β i)‖ ≤ M) → ‖φ‖ ≤ B * M⟩ :=
    β.exists_opNorm_le (F := ℂ)
  refine ⟨B, fun {y A a} hy large ↦ (le_mul_iff_one_le_right large.pos).1 ?_⟩
  set P := D.peterssonNorm w fun x ↦ ∑ j, a j * z x j
  let φ := ((dotProductBilin ℂ ℂ a).domRestrict V).toContinuousLinearMap
  have value (x) : ‖a ⬝ᵥ Z x‖ = P x := by
    rw [dotProduct_smul, norm_smul, mul_comm]
    simp [P, peterssonNorm, dotProduct]
  have on_basis (i) : ‖φ (β i)‖ ≤ A * P y := by
    obtain ⟨x, hx, eq⟩ := mem i
    simpa [φ, β, V, ← eq, value] using (large x hx).le
  have φ_le : ‖φ‖ ≤ B * (A * P y) := bound (large.pos.trans (large y hy)).le on_basis
  let v : V := ⟨Z y, spans.ge (Submodule.subset_span ⟨y, hy, rfl⟩)⟩
  calc P y = ‖φ v‖ := (value y).symm
    _ ≤ B * (A * P y) * ‖Z y‖ := φ.le_of_opNorm_le φ_le v
    _ = P y * (A * (B * D.peterssonNorm w z y)) := by
        rw [norm_Z]
        ring
theorem IsFormBasis.card_le [Fintype κ] (hz : D.IsFormBasis Γ w z) [Γ.FiniteIndex] :
    Fintype.card κ ≤ Module.finrank ℂ (D.formSpace Γ w) := by
  rw [← finrank_span_eq_card hz.linearIndependent, hz.span_eq]
  exact (Submodule.finrank_mono (cuspFormSpace_le (D := D) (Γ := Γ) (w := w))).trans
    (Submodule.finrank_map_le D.holomorphic.val.toLinearMap (D.formSpace Γ w))
theorem IsFormBasis.card_le_pow {r} {z : _ → Fin r → ℂ} (hz : D.IsFormBasis Γ w z)
    {τ : GrowthScale} {s : ℕ} (disc : D.DiscrLE τ s) [Γ.FiniteIndex]
    (hΓ : Γ.index ≤ w) (hw : τ (s + 85) ≤ w) : r ≤ 8 ^ w := by
  have constant : τ (s + 80) * D.dim ^ D.dim ≤ τ (s + 85) := by
    (focus have := (D.dim_le_rank.trans disc.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  calc r ≤ τ (s + 80) * Γ.index * (w + 1) ^ D.dim := by
        grw [← finrank_formSpace_le disc, ← hz.card_le, Fintype.card_fin]
    _ ≤ τ (s + 80) * D.dim ^ D.dim * (Γ.index * 2 ^ w) := by
        grw [w.add_one_pow_le_pow_self_mul_two_pow, mul_mul_mul_comm]
    _ ≤ 2 ^ w * (2 ^ w * 2 ^ w) := by
        grw [constant, hw.trans w.lt_two_pow_self.le, hΓ.trans w.lt_two_pow_self.le]
    _ = 8 ^ w := by simp [← mul_pow]
variable (D Γ w) in
structure IsLagrangeBasis {r : ℕ} (p : Fin r → Fin n → ℝ) (ℓ : Fin r → (Fin n → ℝ) → ℂ) : Prop
    extends D.IsFormBasis Γ w fun y j ↦ ℓ j y where
  mem_domain : ∀ j, p j ∈ D.domain
  dual : ∀ i j, ℓ j (p i) * D.kernelMetric (p i) ^ w = if i = j then 1 else 0
  lt_two : ∀ j, ∀ y ∈ D.domain, D.peterssonNorm w (ℓ j) y < 2
theorem exists_isLagrangeBasis (Γ : Subgroup D.aut) [Γ.FiniteIndex] (w : ℕ) :
    ∃ (r : ℕ) (p : Fin r → _) (ℓ : _), D.IsLagrangeBasis Γ w p ℓ := by
  let S := LinearMap.mulRight ℂ (fun y : D.domain ↦ (D.kernelMetric y ^ w : ℂ)) ∘ₗ
    (D.cuspFormSpace Γ w).subtype
  have norm_eq {f φ} (eq : D.restrict f = φ.1) (y) : ‖S φ y‖ = D.peterssonNorm w f y := by
    simp [S, ← eq, restrict, peterssonNorm]
  have injective : Function.Injective S := fun φ ψ eq ↦ Subtype.ext <| funext fun y ↦
    mul_right_cancel₀ (by simp [(kernelMetric_pos y.2).ne']) (congrFun eq y)
  obtain ⟨p, B, dual, lt_two⟩ := LinearMap.exists_lagrange_basis injective
    fun ⟨_, f, ⟨_, _, M, le_M⟩, eq⟩ ↦ ⟨M, fun y ↦ (norm_eq eq y).trans_le (le_M y y.2)⟩
  obtain ⟨z, basis, eq⟩ := exists_isFormBasis_restrict_eq B
  exact ⟨_, (p ·), fun j ↦ (z · j),
    { basis with
      mem_domain j := (p j).2
      dual i j := by simpa [S, ← eq, restrict] using dual i j
      lt_two j y hy := (norm_eq (eq j) ⟨y, hy⟩).symm.trans_lt (lt_two j _) }⟩
namespace IsLagrangeBasis
variable {r : ℕ} {p : Fin r → Fin n → ℝ} {ℓ : Fin r → (Fin n → ℝ) → ℂ}
  (nodes : D.IsLagrangeBasis Γ w p ℓ)
include nodes
theorem peterssonNorm_act (i j) (γ) (hγ : γ ∈ Γ) :
    D.peterssonNorm w (ℓ j) (γ • p i) = if i = j then 1 else 0 := by
  rw [(nodes.mem_automorphicForms j).2.peterssonNorm_act hγ (nodes.mem_domain i)]
  simpa [peterssonNorm, apply_ite norm] using (have eqStep1 := nodes.dual i j; congr(‖($eqStep1)‖))
variable {f y} (hf : f ∈ D.boundedForms Γ w) (hy : y ∈ D.domain)
include hf hy
theorem eq_sum : f y = ∑ j, f (p j) * D.kernelMetric (p j) ^ w * ℓ j y := by
  obtain ⟨a, eq⟩ := nodes.exists_eq_sum hf
  simp [eq _ (nodes.mem_domain _), eq y hy, Finset.sum_mul _ _ (_ ^ w), mul_assoc (a _), nodes.dual]
theorem peterssonNorm_le_sum : D.peterssonNorm w f y ≤ 2 * ∑ j, D.peterssonNorm w f (p j) :=
  calc _ ≤ ∑ j, D.peterssonNorm w f (p j) * D.peterssonNorm w (ℓ j) y := by
        simpa [peterssonNorm, nodes.eq_sum hf hy] using
          peterssonNorm_sum_smul_le (fun j ↦ f (p j) * D.kernelMetric (p j) ^ w) ℓ
    _ ≤ ∑ j, D.peterssonNorm w f (p j) * 2 := by
        grw [nodes.lt_two _ y hy]
        exact peterssonNorm_nonneg
    _ = _ := by rw [← Finset.sum_mul, mul_comm]
end IsLagrangeBasis
end HermitianDatum
end

-- Lib.Automorphic.Model
section
open MvPolynomial
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n}
variable (D) in
structure IsBoundaryForm (k : ℕ) (β : (Fin n → ℝ) → ℂ) : Prop where
  mem : β ∈ D.boundedForms (D.congruenceSubgroup 3) k
  exists_isBigO : ∃ r, ∃ z : _ → Fin r → ℂ,
    (∀ i, (z · i) ∈ D.boundedForms (D.congruenceSubgroup 3) k) ∧
      D.peterssonNorm k β =O[.principal D.domain] (D.peterssonNorm k z · ^ 2)
  pow_mul_mem : ∀ Λ ≤ D.congruenceSubgroup 3, Λ.FiniteIndex →
    ∀ j : ℕ, ∀ f ∈ D.automorphicForms Λ (k * j),
    D.restrict (β ^ (j + 1) * f) ∈ D.cuspFormSpace Λ k ^ (2 * j + 1)
variable {Γ : Subgroup D.aut} {k : ℕ} {κ : Type} {θ : (Fin n → ℝ) → κ → ℂ}
  {β : (Fin n → ℝ) → ℂ} [Fintype κ]
variable (D) in
structure IsLargeWeight (k : ℕ) : Prop where
  le_weight : 8 * (n ^ 2 + 1) ≤ k
  exists_isBoundaryForm : ∀ y ∈ D.domain, ∃ β, D.IsBoundaryForm k β ∧ β y ≠ 0
theorem IsLargeWeight.pos (large : D.IsLargeWeight k) : 0 < k :=
  large.le_weight.trans_lt' (by positivity)
variable (D) in
structure GeneratesForms (Γ : Subgroup D.aut) (k : ℕ) {κ : Type} [Fintype κ]
    (θ : (Fin n → ℝ) → κ → ℂ) :
    Prop extends D.SpansCuspForms Γ k θ, D.IsLargeWeight k where
  finiteIndex : Γ.FiniteIndex
  le_congruenceSubgroup : Γ ≤ D.congruenceSubgroup 3
theorem GeneratesForms.isBigO_sq (hθ : D.GeneratesForms Γ k θ) (hβ : D.IsBoundaryForm k β) :
    D.peterssonNorm k β =O[.principal D.domain] (D.peterssonNorm k θ · ^ 2) := by
  obtain ⟨_, z, hz, fast⟩ := hβ.exists_isBigO
  choose a eq using fun i ↦ hθ.exists_eq_sum (boundedForms_anti hθ.le_congruenceSubgroup (hz i))
  have linear : z =O[.principal D.domain] θ :=
    ((Matrix.of a).mulVecLin.toContinuousLinearMap.isBigO_comp θ _).congr'
      (fun y hy ↦ funext fun i ↦ (eq i y hy).symm) .rfl
  exact fast.trans ((linear.norm_norm.mul (Asymptotics.isBigO_refl ..)).pow 2)
omit [Fintype κ] in
theorem exists_eq_eval_of_mem_span_pow {j f}
    (hf : D.restrict f ∈ Submodule.span ℂ (.range fun i ↦ D.restrict (θ · i)) ^ j) :
    ∃ F : MvPolynomial κ ℂ, F.IsHomogeneous j ∧ ∀ y ∈ D.domain, f y = eval (θ y) F :=
  (Submodule.mem_span_range_pow_iff.1 hf).imp fun F ↦ .imp_right fun eq y hy ↦ by
    simpa [aeval_def, eval₂_eq, eval_eq, restrict] using congr($eq ⟨y, hy⟩).symm
theorem GeneratesForms.exists_pow_mul_eq_eval (hθ : D.GeneratesForms Γ k θ)
    (hβ : D.IsBoundaryForm k β) (j f) (hf : f ∈ D.automorphicForms Γ (k * j)) :
      ∃ F : MvPolynomial κ ℂ,
      F.IsHomogeneous (2 * j + 1) ∧ ∀ y ∈ D.domain, β y ^ (j + 1) * f y = eval (θ y) F :=
  exists_eq_eval_of_mem_span_pow <| pow_le_pow_left' hθ.spans _
    (hβ.pow_mul_mem Γ hθ.le_congruenceSubgroup hθ.finiteIndex j f hf)
namespace Model
structure WronskianChart (P : D.Model) (k : ℕ) (ω : ℂ) where
  toFun : Fin (D.dim + 1) → P.κ
  isBoundaryForm : D.IsBoundaryForm k (P.θ · (toFun 0))
  exists_factor : ∃ factor : Fin (D.wronskianDegree k) → P.κ,
    (∀ l, ∃ i, ∀ y ∈ D.domain, P.θ y (factor l) * P.θ y i = P.θ y (toFun 0) ^ 2) ∧
      ∀ y ∈ D.domain, D.wronskianPowers k P.θ ω y toFun = ∏ l, P.θ y (factor l)
theorem WronskianChart.ext {P : D.Model} {k : ℕ} {ω : ℂ} {x y : P.WronskianChart k ω}
    (hp0 : x.toFun = y.toFun) : x = y := by
  cases x
  cases y
  cases hp0
  rfl
variable {P : D.Model} {ω : ℂ}
instance : CoeFun (P.WronskianChart k ω) fun _ ↦ Fin (D.dim + 1) → P.κ := ⟨(·.toFun)⟩
instance : Finite (P.WronskianChart k ω) :=
  .of_injective (·.toFun) fun _ _ ↦ WronskianChart.ext
noncomputable def WronskianChart.factor (J : P.WronskianChart k ω) :
    Fin (D.wronskianDegree k) → P.κ := J.exists_factor.choose
theorem WronskianChart.exists_mul_eq (J : P.WronskianChart k ω) (l) :
    ∃ i, ∀ y ∈ D.domain, P.θ y (J.factor l) * P.θ y i = P.θ y (J 0) ^ 2 :=
  J.exists_factor.choose_spec.1 l
theorem WronskianChart.wronskian_pow (J : P.WronskianChart k ω) :
    ∀ y ∈ D.domain, D.wronskianPowers k P.θ ω y J = ∏ l, P.θ y (J.factor l) :=
  J.exists_factor.choose_spec.2
abbrev WronskianChart.monomial (J : P.WronskianChart k ω) {A : Type} [CommMonoid A] (x : P.κ → A) :
    A := ∏ l, x (J.factor l)
theorem WronskianChart.wronskian_ne_zero (J : P.WronskianChart k ω) (pos : 0 < k) {y}
    (hy : y ∈ D.domain) (ne : P.θ y (J 0) ≠ 0) : D.wronskians P.θ y J ≠ 0 := by
  have factor (l) : P.θ y (J.factor l) ≠ 0 :=
    have ⟨_, eq⟩ := J.exists_mul_eq l
    left_ne_zero_of_mul ((eq y hy).trans_ne (pow_ne_zero 2 ne))
  intro zero
  simpa [wronskianPowers, zero, pos.ne', Finset.prod_eq_zero_iff, factor] using
    (J.wronskian_pow y hy).symm
def wronskianFactor (P : D.Model) (k : ℕ) : ℂ :=
  Classical.epsilon fun ω ↦ ∀ y ∈ D.domain, ∃ J : P.WronskianChart k ω, P.θ y (J 0) ≠ 0
abbrev Atlas (P : D.Model) (k : ℕ) : Type := P.WronskianChart k (P.wronskianFactor k)
structure IsAutomorphic (P : D.Model) (k : ℕ) : Prop extends D.GeneratesForms P.Γ k P.θ where
  restrict_ne_zero : ∀ i, D.restrict (P.θ · i) ≠ 0
  exists_cover : ∃ ω, ∀ y ∈ D.domain, ∃ J : P.WronskianChart k ω, P.θ y (J 0) ≠ 0
theorem IsAutomorphic.exists_wronskianChart (hP : P.IsAutomorphic k) :
    ∀ y ∈ D.domain, ∃ J : P.Atlas k, P.θ y (J 0) ≠ 0 :=
  Classical.epsilon_spec hP.exists_cover
end Model
end HermitianDatum
end
end

-- Lib.Automorphic.BailyBorel.EtaleLocus
section
open Matrix MvPolynomial Filter Topology Complex
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {κ : Type} (c : D.Chart) {θ : (Fin n → ℝ) → κ → ℂ}
  {y : Fin n → ℝ}
theorem Chart.restrict_ne_zero {f} (hy : y ∈ D.domain) (ne : c.wronskian f y ≠ 0) (i) :
    D.restrict (f i) ≠ 0 := fun zero =>
  have eq : Set.EqOn (f i) 0 D.domain := fun x hx => congrFun zero ⟨x, hx⟩
  ne <| det_eq_zero_of_row_eq_zero i <| Fin.cases (eq hy) fun p =>
    (c.partialDeriv_congr eq hy p).trans (by simp [partialDeriv])
theorem Chart.isProjectiveImmersionAt_iff [Fintype κ] (hθ : ∀ i, D.IsHolomorphic (θ · i))
    (hy : y ∈ D.domain) :
    IsProjectiveImmersionAt (θ ∘ c.point) (c.coord y) ↔
      ∃ J : Fin (D.dim + 1) → κ, c.wronskian (fun l y => θ y (J l)) y ≠ 0 := by
  let M := of fun i => c.firstJet (θ · i) y
  set g := θ ∘ c.point
  have analytic : AnalyticAt ℂ g (c.coord y) :=
    c.isHolomorphicMap_point.analyticOnNhd_pi hθ _ (c.coord_mem hy)
  have jets (a v) : M *ᵥ Fin.cons a v = a • g (c.coord y) + fderiv ℂ g (c.coord y) v := by
    ext i
    rw [fderiv_pi (differentiableAt_pi.1 analytic.differentiableAt), pi_eq_sum_univ' v]
    simp [M, g, firstJet, partialDeriv, mulVec, dotProduct, Fin.sum_univ_succ, c.point_coord hy,
      mul_comm, Function.comp_def, Pi.single_apply]
  have immersion : IsProjectiveImmersionAt g (c.coord y) ↔ Function.Injective M.mulVec := by
    rw [analytic.isProjectiveImmersionAt_iff, ← coe_mulVecLin, injective_iff_map_eq_zero,
      Fin.forall_fin_succ_pi]
    simp only [mulVecLin_apply, jets, ← cons_eq_zero_iff, vecCons]
  rw [immersion, mulVec_injective_iff, linearIndependent_iff_exists_det_ne_zero]
  refine exists_congr fun J => ?_
  rw [← det_transpose]
  rfl
namespace Model
variable (P : D.Model) (c : D.Chart)
theorem exists_wronskian_ne_zero {y : Fin n → ℝ} (hy : y ∈ D.domain) :
    ∃ J : Fin (D.dim + 1) → P.κ, c.wronskian (fun l y => P.θ y (J l)) y ≠ 0 :=
  (c.isProjectiveImmersionAt_iff P.isLocalEmbedding.isHolomorphic hy).1 <|
    P.isLocalEmbedding.isProjectiveImmersionAt c.toChart subset_rfl (c.coord_mem hy)
theorem isImmersed_cone : P.cone.IsImmersed (D.dim + 1) :=
  D.fixedChart.isImmersed_coneOver base_mem_domain
    fun _ ↦ P.isLocalEmbedding.isProjectiveImmersionAt _ subset_rfl
end Model
end HermitianDatum
end
end

-- Lib.Automorphic.Wronskian.Division
section
open Matrix Set
namespace HermitianDatum
variable {n a k : ℕ} {D : HermitianDatum n} {Γ : Subgroup D.aut} {x y : Fin n → ℝ}
  {f G : (Fin n → ℝ) → ℂ} {t : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ}
namespace Chart
open SeveralVariables
variable (c : D.Chart)
noncomputable def secantJet (f : (Fin n → ℝ) → ℂ) (y x : Fin n → ℝ) : Fin (D.dim + 1) → ℂ :=
  Fin.cons (f y) fun p => meanFDeriv (f ∘ c.point) (c.coord y) (c.coord x) (Pi.single p 1)
theorem secantJet_self : c.secantJet f y y = c.firstJet f y := by
  simp [secantJet, firstJet, meanFDeriv, partialDeriv]
theorem secantJet_dotProduct (hf : D.IsHolomorphic f) (hy : y ∈ D.domain) (hx : x ∈ D.domain) :
    c.secantJet f y x ⬝ᵥ Fin.cons 1 (c.coord x - c.coord y) = f x := by
  have hadamard := eq_add_meanFDeriv c.convex_target (c.isHolomorphic_iff.1 hf) (c.coord_mem hy)
    (c.coord_mem hx)
  rw [pi_eq_sum_univ' (_ - _)] at hadamard
  simpa [secantJet, dotProduct, Fin.sum_univ_succ, c.point_coord hx, c.point_coord hy, mul_comm]
    using hadamard.symm
theorem analyticOnNhd_secantJet (hf : D.IsHolomorphic f) {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {α β : E → Fin n → ℝ} {s} (hα : D.IsHolomorphicMap α s)
    (hβ : D.IsHolomorphicMap β s) (l) :
    AnalyticOnNhd ℂ (fun z => c.secantJet f (α z) (β z) (.succ l)) s :=
  have ends : AnalyticOnNhd ℂ (fun z => (c.coord (α z), c.coord (β z))) s :=
    (c.isHolomorphic_coord.analyticOnNhd_comp hα).prod (c.isHolomorphic_coord.analyticOnNhd_comp hβ)
  have mean := (analyticOnNhd_meanFDeriv c.convex_target (c.isHolomorphic_iff.1 hf)).comp ends
    fun _ hz => ⟨c.coord_mem (hα.mapsTo hz), c.coord_mem (hβ.mapsTo hz)⟩
  (ContinuousLinearMap.apply ℂ ℂ (Pi.single l 1 : _ → ℂ)).comp_analyticOnNhd mean
theorem secantJet_mem_growthLE (hf : f ∈ D.growthLE a) (l) :
    (fun p => c.secantJet f (p ∘ Fin.castAdd n) (p ∘ Fin.natAdd n) l) ∈
      (D.prod D).growthLE (a + 1) := by
  cases l using Fin.cases with
  | zero =>
    simpa only [Function.comp_def, map_submatrix_one_mulVec] using! growthLE_mono a.le_succ
      (isMorphism_fst.comp_mem_growthLE hf)
  | succ l =>
    obtain ⟨C, cauchy⟩ := c.exists_norm_fderiv_le hf
    refine mem_growthLE_of_le
      ⟨fun hβ => c.analyticOnNhd_secantJet hf.1 hβ.fst hβ.snd l⟩ C fun p hp => ?_
    obtain ⟨hy, hx⟩ := mem_domain_prod.1 hp
    set y := p ∘ Fin.castAdd n
    set x := p ∘ Fin.natAdd n
    calc ‖c.secantJet f y x l.succ‖ ≤ ‖meanFDeriv (f ∘ c.point) (c.coord y) (c.coord x)‖ :=
          ContinuousLinearMap.unit_le_opNorm _ _ (by simp [Pi.norm_single])
      _ ≤ C * (1 + ‖p‖) ^ (a + 1) :=
          norm_meanFDeriv_le (cauchy _ y ⟨hy, pi_norm_comp_le ..⟩ x ⟨hx, pi_norm_comp_le ..⟩)
noncomputable def bezoutian (t : Fin (D.dim + 1) → (Fin n → ℝ) → ℂ) (y x : Fin n → ℝ) : ℂ :=
  (of fun i => c.secantJet (t i) y x).det
theorem bezoutian_self : c.bezoutian t y y = c.wronskian t y := by
  simp only [bezoutian, secantJet_self]
  rfl
theorem bezoutian_mem (ht : ∀ i, t i ∈ D.growthLE a) :
    (fun p => c.bezoutian t (p ∘ Fin.castAdd n) (p ∘ Fin.natAdd n)) ∈
      (D.prod D).growthLE ((D.dim + 1) * (a + 1)) := by
  let T := of fun i l p => c.secantJet (t i) (p ∘ Fin.castAdd n) (p ∘ Fin.natAdd n) l
  have det_mem : T.det ∈ (D.prod D).growthLE (∑ _, (a + 1) + ∑ _, 0) :=
    det_mem_graded_sum_add_sum _ fun i l => c.secantJet_mem_growthLE (ht i) l
  convert det_mem using 1
  · simp
  · exact funext fun p => ((Pi.evalRingHom (fun _ => ℂ) p).map_det T).symm
theorem bezoutian_apply_mem (ht : ∀ i, t i ∈ D.growthLE a) (hy : y ∈ D.domain) :
    c.bezoutian t y ∈ D.growthLE ((D.dim + 1) * (a + 1)) := by
  simpa only [Function.comp_def, Fin.append_left, Fin.append_right] using!
    comp_append_mem_growthLE (c.bezoutian_mem ht) hy
theorem bezoutian_eq_zero (ht : ∀ i, D.IsHolomorphic (t i)) (hy : y ∈ D.domain) (hx : x ∈ D.domain)
    (ne : x ≠ y) {s : ℂ} (fibre : ∀ i, t i x = s * t i y) : c.bezoutian t y x = 0 := by
  refine exists_mulVec_eq_zero_iff.1 ⟨Fin.cons 1 (c.coord x - c.coord y) - Pi.single 0 s,
    fun zero => ne ?_, funext fun i => ?_⟩
  · have same : c.coord x = c.coord y := funext fun p => by
      simpa [sub_eq_zero] using congrFun zero p.succ
    rw [← c.point_coord hx, same, c.point_coord hy]
  · simpa [mulVec, c.secantJet_dotProduct (ht i) hy hx, sub_eq_zero, mul_comm s] using! fibre i
theorem exists_ne_zero_and_eq_zero_on_line (ht : ∀ i, t i ∈ D.growthLE a) (hy : y ∈ D.domain)
    (etale : c.wronskian t y ≠ 0) (v : Fin (D.dim + 1) → ℂ) :
    ∃ h ∈ D.growthLE ((n + 1) * (a + 1)), h y ≠ 0 ∧
      ∀ x ∈ D.domain, x ≠ y → (∃ s : ℂ, ∀ i, t i x = s * v i) → h x = 0 := by
  by_cases through : ∃ b : ℂ, v = b • (t · y)
  ·
    obtain ⟨b, rfl⟩ := through
    refine ⟨c.bezoutian t y, growthLE_mono (by simp [dim_le_rank]) (c.bezoutian_apply_mem ht hy),
      c.bezoutian_self.trans_ne etale, fun x hx ne ⟨s, line⟩ => ?_⟩
    exact c.bezoutian_eq_zero (ht · |>.1) hy hx ne (s := s * b) (by simp [line, mul_assoc])
  ·
    obtain ⟨p, q, minor⟩ : ∃ p q, v p * t q y ≠ v q * t p y := by
      simpa [Pi.exists_eq_smul_iff_forall_mul_eq (ne_zero_of_wronskian_ne_zero etale)]
        using through
    refine ⟨v p • t q - v q • t p, ?_, sub_ne_zero.2 minor, fun x _ _ ⟨s, line⟩ => ?_⟩
    · exact growthLE_mono (by lia)
        (sub_mem (Submodule.smul_mem _ _ (ht q)) (Submodule.smul_mem _ _ (ht p)))
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, line]
      ring
theorem sum_bezoutian_smul_secantJet (T : Fin (D.dim + 2) → (Fin n → ℝ) → ℂ) :
    ∑ o : Fin _, ((-1) ^ (o : ℕ) * c.bezoutian (T ∘ o.succAbove) y x) • c.secantJet
      (T o) y x = 0 := by
  ext l
  let M : Matrix _ (Fin (D.dim + 2)) ℂ :=
    of fun o => Fin.cons (c.secantJet (T o) y x l) (c.secantJet (T o) y x)
  have repeated : M.det = 0 := det_zero_of_column_eq l.succ_ne_zero fun _ => rfl
  rw [det_succ_column_zero] at repeated
  simpa [M, mul_right_comm, bezoutian, submatrix] using repeated
end Chart
theorem act_ne_of_ne_one (three : Γ ≤ D.congruenceSubgroup 3) (hy : y ∈ D.domain) {γ : Γ}
    (ne : γ ≠ 1) : γ.1 • y ≠ y :=
  fun fixed => ne (Subtype.ext (eq_one_of_act_eq le_rfl (three γ.2) hy fixed))
theorem poincareSeries_eq_of_forall_eq_zero (zero : ∀ γ : Γ, γ ≠ 1 → G (γ.1 • y) = 0)
    (hy : y ∈ D.domain) : D.poincareSeries Γ k G y = G y := by
  refine (tsum_eq_single 1 fun γ ne => slash_eq_zero (zero γ ne)).trans ?_
  simp [slash_one hy]
theorem Model.exists_eq_one_and_eq_zero_on_orbit (P : D.Model)
    (growth : ∀ i, (P.θ · i) ∈ D.growthLE a) (hy : y ∈ D.domain) :
    ∃ G ∈ D.growthLE ((n + 1) * (a + 1)),
      G y = 1 ∧ ∀ γ : P.Γ, γ ≠ 1 → G (γ.1 • y) = 0 := by
  obtain ⟨J, etale⟩ := P.exists_wronskian_ne_zero D.fixedChart hy
  obtain ⟨G, hG, G_ne, on_line⟩ := D.fixedChart.exists_ne_zero_and_eq_zero_on_line
    (fun j => growth (J j)) hy etale fun j => P.θ y (J j)
  have zero (γ : P.Γ) (ne : γ ≠ 1) : G (γ.1 • y) = 0 :=
    have ⟨s, _, eq⟩ := P.proportional_act γ.2 hy
    on_line _ (act_mem_domain γ.1 hy) (act_ne_of_ne_one P.le_congruenceSubgroup hy ne)
      ⟨s, fun j => congrFun eq (J j)⟩
  exact ⟨(G y)⁻¹ • G, Submodule.smul_mem _ _ hG, inv_mul_cancel₀ G_ne,
    fun γ hγ => by simp [zero γ hγ]⟩
theorem Model.exists_mul_mem_boundedForms (P : D.Model) (growth : ∀ i, (P.θ · i) ∈ D.growthLE a)
    (hk : (n + 1) * (a + 1) + a + 4 * n ^ 2 ≤ k) (hy : y ∈ D.domain) :
    ∃ v : (Fin n → ℝ) → ℂ, (∀ i, v * (P.θ · i) ∈ D.boundedForms P.Γ k) ∧ v y = 1 := by
  obtain ⟨G, hG, G_eq, zero⟩ := P.exists_eq_one_and_eq_zero_on_orbit growth hy
  choose! m _ moved using fun γ (hγ : γ ∈ P.Γ) x (hx : x ∈ D.domain) => P.proportional_act hγ hx
  let v (x) := ∑' γ : P.Γ, D.slash k (D.realMatrix γ) G x * m γ x
  have series_eq (x) (hx : x ∈ D.domain) (i) :
      D.poincareSeries P.Γ k (G * (P.θ · i)) x = v x * P.θ x i := by
    rw [← tsum_mul_right]
    refine tsum_congr fun γ => ?_
    simp [slash, ← aut_smul_def, moved γ γ.2 x hx, Function.comp_def, div_mul_eq_mul_div, mul_assoc]
  refine ⟨v, fun i => ?bounded, ?value⟩
  case bounded =>
    have series_mem : D.poincareSeries P.Γ k (G * (P.θ · i)) ∈ D.boundedForms P.Γ k :=
      poincareSeries_mem_boundedForms hk (SetLike.mul_mem_graded hG (growth i))
    exact mem_boundedForms_of_eqOn series_mem fun x hx => series_eq x hx i
  case value =>
    refine smul_left_injective ℂ (P.ne_zero y hy) (funext fun i => ?_)
    calc v y * P.θ y i = D.poincareSeries P.Γ k (G * (P.θ · i)) y := (series_eq y hy i).symm
      _ = G y * P.θ y i :=
        poincareSeries_eq_of_forall_eq_zero (fun γ ne => mul_eq_zero_of_left (zero γ ne) _) hy
      _ = 1 * P.θ y i := by rw [G_eq]
end HermitianDatum
end

-- Lib.Hermitian.Model.Closed
section
open Matrix MvPolynomial Set
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}
namespace Model
variable (P : D.Model) {τ : GrowthScale} {s : ℕ}
theorem projectsToDegree_cone_slice (growth : ∀ i, (P.θ · i) ∈ D.growthLE (τ s))
    (slice : D.IsSmallSlice U y τ s) (index : P.Γ.index ≤ τ s) :
    (vanishingIdeal ℂ (coneOver P.θ (D.slice U y))).ProjectsToDegree (D.sliceDim U + 1)
      (τ (s + 200)) := by
  obtain ⟨T, card_le : T.card ≤ τ (s + 60) * P.Γ.index, net⟩ :=
    slice.exists_isNet P.Γ
  obtain ⟨chart⟩ := slice.isNormalisedSubalgebra.nonempty_sliceChart
  set e := D.sliceDim U
  let order := τ (s + 70) * (τ s + 1)
  have e_le : e ≤ τ.dim s :=
    (PeriodDomain.sliceDim_le_card.trans_eq (Fintype.card_fin n)).trans slice.discrLE.dim_le
  have large : (e + 1).factorial * (T.card * order ^ e) ≤ τ (s + 200) := by
    grw [card_le]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.add_le_dim); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have rank_le (k : ℕ) : Module.rank ℂ _ ≤ (T.card * order ^ e * (k + 1) ^ e : ℕ) :=
    net.rank_map_homogeneousSubmodule_le chart
      (growth := fun i => growthLE_le_bounded (sep_subset ..) (growth i))
      (ne := fun x hx => P.ne_zero x hx.1)
      (same := fun γ hγ x hx => P.proportional_act hγ.1 hx.1) k
  exact projectsToDegree_coneOver _ large (rank_le _) fun _ _ zero x hx => congrFun zero ⟨x, hx⟩
theorem exists_projectsToDegree_cone_slice (hU : D.IsNormalisedSubalgebra U y) :
    ∃ k, (vanishingIdeal ℂ (coneOver P.θ (D.slice U y))).ProjectsToDegree
      (D.sliceDim U + 1) k := by
  let τ := GrowthScale.slowest
  obtain ⟨a, growth⟩ := P.exists_mem_growthLE
  obtain ⟨s, small, index, a_le⟩ := ((hU.eventually_isSmallSlice τ).and
    ((τ.eventually_le P.Γ.index).and (τ.eventually_le a))).exists
  exact ⟨_, P.projectsToDegree_cone_slice (fun i => growthLE_mono (mod_cast a_le) (growth i)) small
    (mod_cast index)⟩
theorem isSemiproperAt_slice (hU : D.IsNormalisedSubalgebra U y) {w}
    (proper : IsSemiproperAt P.θ D.domain w) : IsSemiproperAt P.θ (D.slice U y) w := by
  obtain ⟨K, subset, compact, near⟩ := proper.exists_isCompact
  obtain ⟨r, norm_le⟩ := compact.isBounded.exists_norm_le
  let σ := GrowthScale.slowest
  obtain ⟨s, size, small, r_le⟩ := ((D.eventually_sizeLE σ).and
    ((hU.eventually_isSmallSlice σ).and (σ.eventually_le r))).exists
  obtain ⟨T, -, -, net⟩ := (small.mono (s.le_add_right 10)).exists_net P.Γ
  obtain ⟨R, T_le⟩ := T.finite_toSet.isBounded.exists_norm_le
  refine ⟨proper.point_ne_zero, D.slice U y ∩ D.domainNormLE (σ (s + 9) * (1 + R) * σ (s + 20)),
    inter_subset_left, (D.isCompact_domainNormLE _).inter_left isClosed_slice,
    near.mono fun v in_K q hq line => ?_⟩
  obtain ⟨x, hx, same⟩ : P.θ q ∈ coneOver P.θ K := in_K q hq.1 line
  obtain ⟨γ, -, rfl⟩ := (P.proportional_iff q hq.1 x (subset hx)).1 same.symm
  have thick : D.IsThick (σ (s + 10)) q :=
    isThick_of_norm_act_le size.sizeIn hq.1 γ ((norm_le _ hx).trans r_le)
  obtain ⟨δ, ⟨hδ, keeps⟩, t, ht, close : D.HodgeNormsComparable (σ (s + 20)) (δ • q) t⟩ :=
    net q ⟨hq, thick⟩
  refine ⟨δ • q, ⟨keeps.le (smul_mem_smul_set hq), close.mem, ?_⟩,
    (P.proportional_act hδ hq.1).symm⟩
  grw [close.symm.norm_right_le_mul_one_add_norm_left size.sizeIn, T_le t ht]
theorem mem_coneOver_slice_of_mem_zeroLocus (hU : D.IsNormalisedSubalgebra U y) {x : P.κ → ℂ}
    (mem : x ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver P.θ (D.slice U y))))
    (at_x : IsSemiproperAt P.θ D.domain x) : x ∈ coneOver P.θ (D.slice U y) := by
  obtain ⟨F, ne : eval (P.θ y) F ≠ 0, proper⟩ :=
    P.exists_isSemiproperAt_off_hypersurface _ ⟨y, hU.mem, .rfl⟩
  have off (v) (hv : eval v F ≠ 0) : IsSemiproperAt P.θ (D.slice U y) v :=
    P.isSemiproperAt_slice hU (proper v hv)
  have notMem : F ∉ vanishingIdeal ℂ (coneOver P.θ (D.slice U y)) :=
    fun zero => ne (zero _ ⟨y, self_mem_slice hU.mem, .rfl⟩)
  obtain ⟨_, related⟩ := P.exists_projectsToDegree_cone_slice hU
  exact (P.isImmersed_cone_slice hU).mem_coneOver_of_isSemiproperAt related
    (P.continuousOn_θ.mono (sep_subset ..)) (fun p hp => P.ne_zero p hp.1) off notMem
    (P.isSemiproperAt_slice hU at_x) mem
theorem mem_coneOver_of_mem_zeroLocus {x : P.κ → ℂ} :
    x ∈ zeroLocus ℂ (vanishingIdeal ℂ P.cone) → IsSemiproperAt P.θ D.domain x → x ∈ P.cone := by
  simpa only [slice_top] using
    P.mem_coneOver_slice_of_mem_zeroLocus (isNormalisedSubalgebra_top D.base_mem_domain) (x := x)
noncomputable abbrev toQuasiProjectiveModel : QuasiProjectiveModel (Fin n → ℝ) where
  κ := P.κ
  carrier := D.domain
  coords := P.θ
  ne_zero := P.ne_zero
  locallyClosed x hx := (P.exists_isSemiproperAt_off_hypersurface x hx).imp fun _ => .imp_right
    fun proper v closure off => P.mem_coneOver_of_mem_zeroLocus closure (proper v off)
theorem coneOver_orbit {W : Set (Fin n → ℝ)} (subset : W ⊆ D.domain) :
    coneOver P.θ (Zariski.orbit P.Γ W) = coneOver P.θ W :=
  P.toQuasiProjectiveModel.cone_orbit (fun γ _ _ => act_mem_domain γ) P.proportional_iff
    subset
variable (hU : D.IsNormalisedSubalgebra U y)
include hU
theorem isSubvariety_and_dim_orbit_slice :
    P.toQuasiProjectiveModel.IsSubvariety (Zariski.orbit P.Γ (D.slice U y)) ∧
      P.toQuasiProjectiveModel.dim (Zariski.orbit P.Γ (D.slice U y)) = D.sliceDim U := by
  obtain ⟨_, related⟩ := P.exists_projectsToDegree_cone_slice hU
  exact P.toQuasiProjectiveModel.isSubvariety_orbit (fun γ _ _ => act_mem_domain γ)
    P.proportional_iff (sep_subset ..)
    (fun w hw mem => P.mem_coneOver_slice_of_mem_zeroLocus hU hw (P.isSemiproperAt w mem))
    (P.isImmersed_cone_slice hU) related
theorem isSubvariety_orbit_slice :
    P.toQuasiProjectiveModel.IsSubvariety (Zariski.orbit P.Γ (D.slice U y)) :=
  (P.isSubvariety_and_dim_orbit_slice hU).1
theorem isClosed_orbit_slice :
    P.toQuasiProjectiveModel.IsClosed (Zariski.orbit P.Γ (D.slice U y)) :=
  (P.isSubvariety_orbit_slice hU).isClosed
theorem dim_orbit_slice :
    P.toQuasiProjectiveModel.dim (Zariski.orbit P.Γ (D.slice U y)) = D.sliceDim U :=
  (P.isSubvariety_and_dim_orbit_slice hU).2
end Model
end HermitianDatum
end

-- Lib.Hermitian.Slice.Irreducible
section
open Matrix MvPolynomial Set Filter Topology
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {U : Submodule ℚ (Fin n → ℚ)} {y : Fin n → ℝ}
  {B : Set (Fin n → ℝ)}
theorem IsNormalisedSubalgebra.isAnalytic_slice (hU : D.IsNormalisedSubalgebra U y) :
    D.periodDomain.IsAnalytic (D.slice U y) :=
  slice_periodDomain ▸ (isNormalisedSubalgebra_periodDomain_iff.2 hU).isAnalytic_slice
variable (D) in
structure IsAnalyticallyIrreducible (B : Set (Fin n → ℝ)) : Prop where
  subset_domain : B ⊆ D.domain
  exists_generic : ∀ {ι : Type} [Countable ι] {Z : ι → Set (Fin n → ℝ)},
    (∀ i, D.periodDomain.IsAnalytic (Z i)) → ∃ b ∈ B, ∀ i, b ∈ Z i → B ⊆ Z i
theorem isAnalyticallyIrreducible_range {Y : Type} [TopologicalSpace Y] [BaireSpace Y] [Nonempty Y]
    {f : Y → Fin n → ℝ} (hf : Continuous f) (mem : ∀ p, f p ∈ D.domain)
    (identity : ∀ g, D.IsHolomorphic g → ∀ p, (∀ᶠ q in 𝓝 p, g (f q) = 0) → ∀ q, g (f q) = 0) :
    D.IsAnalyticallyIrreducible (range f) where
  subset_domain := range_subset_iff.2 mem
  exists_generic {_ _ Z} analytic := by
    by_contra! covered
    choose _ g (hg : ∀ i j, D.IsHolomorphic (g i j)) mem_iff using analytic
    let F (i : {i // ¬range f ⊆ Z i}) := ⋂ j, {p | g i j (f p) = 0}
    have closed (i) : IsClosed (F i) := isClosed_iInter fun j ↦
      isClosed_eq ((hg i j).continuousOn.comp_continuous hf mem) continuous_const
    have cover : ⋃ i, F i = univ := eq_univ_of_forall fun p ↦
      have ⟨i, hi, misses⟩ := covered _ (mem_range_self p)
      mem_iUnion.2 ⟨⟨i, misses⟩, mem_iInter.2 ((mem_iff _ _ (mem p)).1 hi)⟩
    obtain ⟨i, p, hp⟩ := nonempty_interior_of_iUnion_of_closed closed cover
    refine i.2 (range_subset_iff.2 fun q ↦ (mem_iff _ _ (mem q)).2 fun j ↦ ?_)
    exact identity _ (hg i j) p
      (mem_of_superset (mem_interior_iff_mem_nhds.1 hp) (iInter_subset _ j)) q
theorem IsNormalisedSubalgebra.isAnalyticallyIrreducible_slice (hU : D.IsNormalisedSubalgebra U y) :
    D.IsAnalyticallyIrreducible (D.slice U y) := by
  have : CompleteSpace (D.slice U y) := isClosed_slice.completeSpace_coe
  have : Nonempty (D.slice U y) := ⟨⟨y, self_mem_slice hU.mem⟩⟩
  obtain ⟨c⟩ := hU.nonempty_sliceChart
  rw [← Subtype.range_coe (s := D.slice U y)]
  exact isAnalyticallyIrreducible_range continuous_subtype_val (·.2.1) fun g hg p zero q =>
    c.eqOn_zero (hg.mono (sep_subset ..)) p.2
      ((eventually_nhds_subtype_iff _ p (g · = 0)).1 zero) q.2
theorem IsAnalyticallyIrreducible.exists_subset_slice (hB : D.IsAnalyticallyIrreducible B)
    (hU : D.IsNormalisedSubalgebra U y) {Γ : Subgroup D.aut}
    (subset : B ⊆ Zariski.orbit Γ (D.slice U y)) :
    ∃ γ : Γ, B ⊆ D.slice (γ.1 • U) (γ.1 • y) :=
  have ⟨_, hb, generic⟩ :=
    hB.exists_generic fun γ : Γ => (hU.smul γ.1).isAnalytic_slice
  have ⟨γ, hγ, mem⟩ := subset hb
  ⟨⟨γ, hγ⟩, generic _ ((slice_smul γ).ge mem)⟩
end HermitianDatum
end

-- Lib.Hermitian.Datum.Faithful
section
open Matrix Submodule
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {y : Fin n → ℝ}
variable (D) in
noncomputable abbrev domainDirection : Submodule ℚ (Fin n → ℚ) := rationalDirection D.domain
theorem isSliceDirection_domainDirection : D.IsSliceDirection D.domainDirection D.base := by
  simpa only [slice_top] using (isNormalisedSubalgebra_top base_mem_domain).isSliceDirection
theorem lie_mem_domainDirection (b : Fin n → ℝ) (hy : y ∈ D.domain) :
    ⁅b, y⁆ ∈ D.domainDirection.realSpan := by
  simpa [slice_top,
    hy] using (isNormalisedSubalgebra_top hy).lie_mem_rationalDirection (b := b) (x := y)
theorem isIdeal_domainDirection : D.domainDirection.IsIdeal :=
  ⟨le_top, fun _ _ ↦ mem_normalizer_rationalDirection fun _ ↦ lie_mem_domainDirection _⟩
theorem mem_realSpan_domainDirection (hy : y ∈ D.domain) : y ∈ D.domainDirection.realSpan := by
  rw [← D.sum_lie_lie_killing_inv_eq_self (D.isKilling.isUnit_killing ℝ) y]
  exact sum_mem fun a _ => lie_mem_comm.1 <|
    isIdeal_domainDirection.piBaseChange.mem_normalizer _ _ <|
      lie_mem_comm.1 (lie_mem_domainDirection _ hy)
theorem domainDirection_le_iff {U : Submodule ℚ (Fin n → ℚ)} :
    D.domainDirection ≤ U ↔ ∀ y ∈ D.domain, y ∈ U.realSpan :=
  ⟨fun le _ hy => piBaseChange_mono le (mem_realSpan_domainDirection hy),
    fun mem => rationalDirection_le (y := 0) (by simpa)⟩
theorem mem_centralizer_domainDirection_iff {a : Fin n → ℚ} :
    a ∈ D.domainDirection.centralizer ↔ ∀ y ∈ D.domain, ⁅y, ((↑) : ℚ → ℝ) ∘ a⁆ = 0 := by
  simp only [mem_centralizer_iff_le_centralizer_span, domainDirection_le_iff,
    LieLattice.mem_realSpan_centralizer_span_singleton_iff]
theorem IsFaithful.domainDirection_eq_top (faithful : D.IsFaithful) : D.domainDirection = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun a => ?_
  obtain ⟨v, hv, central⟩ :=
    isSliceDirection_domainDirection.isSemisimpleSubalgebra.exists_sub_mem_centralizer
      (isIdeal_domainDirection.mem_normalizer a)
  rwa [sub_eq_zero.1 (faithful _ (mem_centralizer_domainDirection_iff.1 central))]
theorem IsFaithful.isSliceDirection_top (faithful : D.IsFaithful) (hy : y ∈ D.domain) :
    D.IsSliceDirection ⊤ y :=
  ⟨isNormalisedSubalgebra_top hy, by rw [slice_top, ← faithful.domainDirection_eq_top]⟩
theorem IsFaithful.eq_zero_of_forall_mem_domain_mulVec_eq_zero (faithful : D.IsFaithful) {ι : Type}
    {β : Matrix ι (Fin n) ℚ} (zero : ∀ y ∈ D.domain, β.map (↑) *ᵥ y = 0) : β = 0 := by
  have le : ⊤ ≤ β.mulVecLin.ker :=
    faithful.domainDirection_eq_top.ge.trans <| domainDirection_le_iff.2 fun y hy =>
      (piBaseChange_ker ℝ β).ge (zero y hy)
  exact ext_iff_mulVec.2 fun a => by simpa using le trivial
end HermitianDatum
end

-- Lib.Hermitian.Siegel.Pointed
section
open Matrix
namespace Siegel
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem isFaithful_datum : (datum ι).IsFaithful := fun q commute => by
  simpa [funext_iff] using eq_zero_of_forall_periodPoint_lie fun τ => commute _
    (periodPoint_mem_domain τ)
theorem exists_base_eq : ∃ m : Fin (spDim ι) → ℤ,
    (∀ i, (m i).natAbs ≤ 1) ∧ (datum ι).base = (2⁻¹ : ℝ) • (↑) ∘ m := by
  refine ⟨ofMatrix (J ι ℤ), fun i => ?_, ?_⟩
  · simp [ofMatrix, J_squared, Matrix.one_apply, apply_ite (Int.natAbs · ≤ 1)]
  · change periodPoint (SiegelSpace.imDiagonal (ι := ι) 1) = _
    simpa [periodPoint, complexStructure_imDiagonal_one, map_intCast_J] using
      ofMatrix_map (Int.castRingHom ℝ) (J ι ℤ)
theorem natAbs_structureConstant_le (i j k : Fin (spDim ι)) :
    ((lieLattice ι).c i j k).natAbs ≤ 4 * Fintype.card ι := by
  have coordinate : ofMatrix ⁅spBasis i, spBasis k⁆ j = (lieLattice ι).c i j k := rfl
  have product_le (i k : Fin (spDim ι)) :=
    natAbs_mul_apply_le (natAbs_spBasis_le i) (natAbs_spBasis_le k)
  obtain ⟨a, b, entry⟩ := exists_abs_ofMatrix ⁅spBasis i, spBasis k⁆ j
  rw [← coordinate, Int.natAbs_eq_natAbs_iff.2 (abs_eq_abs.1 entry)]
  grw [Ring.lie_def, Matrix.sub_apply, Int.natAbs_sub_le, product_le, product_le, Fintype.card_sum]
  omega
omit [DecidableEq ι] in
theorem spDim_le : spDim ι ≤ (2 * Fintype.card ι + 1) ^ 2 := by
  rw [spDim, Sym2.card, Fintype.card_sum, ← two_mul]
  exact Nat.choose_le_pow _ _
variable {b : ℕ} (le : (2 * Fintype.card ι + 1) ^ 2 ≤ b)
include le
theorem sizeLE_datum : (datum ι).SizeLE b where
  dim_le := spDim_le.trans le
  natAbs_le i j k := (natAbs_structureConstant_le i j k).trans (by lia)
  norm_base_le := (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 fun i => by
    obtain ⟨m, m_le, eq⟩ := exists_base_eq (ι := ι)
    have half : ‖(datum ι).base i‖ = 2⁻¹ * |(m i : ℝ)| := by simp [eq]
    grw [half, Int.natAbs_le_iff_abs_cast_le.1 (m_le i), ← show 1 ≤ b by lia]
    norm_num
theorem isSmallWithSpecialBasePoint_datum : (datum ι).IsSmallWithSpecialBasePoint b := by
  obtain ⟨m, m_le, eq⟩ := exists_base_eq (ι := ι)
  let U := ℚ ∙ ((↑) : ℤ → ℚ) ∘ m
  have small : U.SpanSizeLE 1 := Submodule.spanSizeLE_span_singleton m_le
  have commutative : U ≤ U.centralizer := by
    simp [U, Submodule.mem_centralizer_span_singleton_iff]
  have mem : (datum ι).base ∈ U.realSpan :=
    eq ▸ U.realSpan.smul_mem _
      (U.algebraMap_comp_mem_piBaseChange_iff.2 (Submodule.mem_span_singleton_self _))
  exact ⟨sizeLE_datum le, U, small.mono (by lia), commutative, mem⟩
end Siegel
end

-- Lib.Hermitian.Siegel.Reduction
section
open Matrix HermitianDatum
noncomputable section
namespace Siegel
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M] {σ : GrowthScale} {s : ℕ}
theorem periodPoint_mem_siegelSet_one (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s)
    {τ : SiegelSpace ι} (hτ : τ.polarizationForm.IsWeaklyReduced (σ s)) :
    periodPoint τ ∈ (datum ι).siegelSet 1 (σ (s + 60)) := by
  set L := lieLattice ι
  set Q := τ.polarizationForm with hQ
  have size : L.SizeLE (σ.dim (s + 30)) :=
    (sizeLE_datum (hσ.le_dim_succ_of_le_size (by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega))))).toSizeLE
  have period := periodPoint_mem_periodPoints τ
  refine HermitianDatum.mem_siegelSet_one_iff.2 ⟨periodPoint_mem_domain τ, period.2, fun m i => ?_⟩
  let z := L.cartanInvolution (periodPoint τ) *ᵥ (↑) ∘ m
  set h := (↑) ∘ m ⬝ᵥ (datum ι).hodgeForm (periodPoint τ) *ᵥ (↑) ∘ m
  have nonneg : 0 ≤ h := period.2.posSemidef.dotProduct_mulVec_nonneg _
  let A : Matrix _ _ ℝ := (toMatrix m).map (↑)
  have real : A = toMatrix ((↑) ∘ m) := toMatrix_map (Int.castRingHom ℝ) m
  have basis_le (k a b) : |toMatrix (ι := ι) (Pi.single k (1 : ℝ)) a b| ≤ σ (s + 30) :=
    (norm_toMatrix_apply_le (Pi.single k (1 : ℝ)) a b).trans
      (by simpa [Pi.norm_single] using σ.one_le _)
  have trace_le : (-toMatrix z * A).trace ≤ σ (s + 40) * h := by
    rw [trace_mul_comm, real]
    exact size.sizeIn.trace_map_mul_le period toMatrix_lie (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) basis_le _
  have adjoint : (-toMatrix z)ᵀ * Q = Q * A := by
    simp [hQ, transpose_toMatrix_mul, z, L, LieLattice.cartanInvolution_mul_self period, real]
  have reduced : Q.IsWeaklyReduced (σ (s + 30)) := hτ.mono (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
  let C : ℝ := σ (s + 34) * σ s * (σ (s + 40) * h)
  have entry_le : ∀ a b, |(-toMatrix z) a b| ≤ C :=
    reduced.abs_le_of_adjoint (hσ.le_dim_succ_of_le_size (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) hτ adjoint trace_le
  have z_le (k) : |z k| ≤ C := by
    obtain ⟨a, b, eq⟩ := exists_abs_ofMatrix (toMatrix z) k
    simpa [← eq] using entry_le a b
  calc _ = |(L.killing ℝ *ᵥ z) i| := by
        change |(L.hodgeForm (periodPoint τ) *ᵥ ((Int.cast : ℤ → ℝ) ∘ m)) i| = _
        simp [z, LieLattice.hodgeForm, neg_mulVec]
    _ ≤ Fintype.card (Fin (spDim ι)) * (σ (s + 33) * C) :=
        abs_dotProduct_le_card_mul (size.sizeIn.abs_killing_le i) z_le
    _ ≤ σ (s + 60) * h := by
        simp only [C, ← mul_assoc]
        gcongr
        (focus have := (size.dim_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
theorem norm_periodPoint_le {τ : SiegelSpace ι} {t : ℝ} (le : ∀ a b, |τ.complexStructure a b| ≤ t)
    (nonneg : 0 ≤ t) : ‖periodPoint τ‖ ≤ t := by
  refine (pi_norm_le_iff_of_nonneg nonneg).2 fun i => ?_
  obtain ⟨a, b, eq⟩ := exists_abs_ofMatrix τ.complexStructure i
  have half : ‖periodPoint τ i‖ = 2⁻¹ * |τ.complexStructure a b| := by simp [periodPoint, eq]
  linarith [le a b]
theorem det_imPart_le_one_of_act_base_eq {τ : SiegelSpace ι} {α : (datum ι).aut}
    (eq : α • (datum ι).base = periodPoint τ) : τ.imPart.det ≤ 1 := by
  obtain ⟨m, -, base_eq⟩ := exists_base_eq (ι := ι)
  let v := -(α.1.1 *ᵥ m)
  have point : (-2 : ℝ) • periodPoint τ = Int.castRingHom ℝ ∘ v := by
    simp [← eq, base_eq, v, aut_smul_def, mulVec_smul, ← intCast_comp_mulVec, funext_iff]
  have integral : τ.complexStructure = (toMatrix v).map (Int.castRingHom ℝ) := by
    simp [toMatrix_map, ← point, toMatrix_periodPoint, -Int.coe_castRingHom]
  calc τ.imPart.det = τ.complexStructure.toBlocks₁₂.det⁻¹ := by
        simp [τ.complexStructure_eq_fromBlocks rfl rfl]
    _ = ((toMatrix v).toBlocks₁₂.det : ℝ)⁻¹ := by
        rw [integral, Int.cast_det]
        rfl
    _ ≤ 1 := inv_le_one_iff₀.2 (mod_cast le_or_gt _ 0)
theorem exists_natAbs_symplecticAut_mul_le (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s)
    (α : (datum ι).aut) : ∃ δ, ∀ i j, ((symplecticAut δ * α).1.1 i j).natAbs ≤ σ (s + 60) := by
  have size : (datum ι).SizeLE (σ.dim (s + 30)) :=
    sizeLE_datum (hσ.le_dim_succ_of_le_size (by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega))))
  obtain ⟨τ, eq⟩ := range_periodPoint.ge (act_mem_domain α base_mem_domain)
  obtain ⟨δ, reduced⟩ := τ.exists_isReduced_smul
  have moved : (symplecticAut δ * α) • (datum ι).base = periodPoint (δ • τ) := by
    rw [mul_smul, ← eq, symplecticAut_smul_periodPoint]
  have norm_le : ‖periodPoint (δ • τ)‖ ≤ σ (s + 40) := by
    refine norm_periodPoint_le (fun a b => ?_) (by positivity)
    grw [reduced.abs_complexStructure_le, det_imPart_le_one_of_act_base_eq moved]
    (focus have := (reductionConstant_le σ (hσ.le_dim_succ_of_le_size hι)); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible exact GrowthScale.one_le_cast _ _); positivity; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity))
  have aut := isRealAut_coe (symplecticAut δ * α)
  refine ⟨δ, fun i j => Int.natAbs_le_iff_abs_cast_le.2 ?_⟩
  calc _ ≤ σ (s + 39) * ((1 + ‖(datum ι).base‖) * (1 + ‖periodPoint (δ • τ)‖)) :=
        moved ▸ aut.abs_apply_le size.toSizeLE.sizeIn base_mem_domain i j
    _ ≤ _ := by (focus have := ((size.mono (σ.dim_le_size _)).norm_base_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity))
theorem index_range_symplecticAut_mem_Icc (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s) :
    (symplecticAut (ι := ι)).range.index ∈ Set.Icc 1 (σ (s + 64)) := by
  have dim_le : Fintype.card (Fin (spDim ι)) ≤ σ.dim (s + 60) :=
    hσ.le_dim_succ_of_le_size ((Fintype.card_fin _).trans_le (spDim_le.trans (by (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega)))))
  obtain ⟨T, card_le, mem⟩ := exists_finset_card_le_forall_mem_of_natAbs_le dim_le
  choose δ entry_le using fun α : (datum ι).aut =>
    exists_natAbs_symplecticAut_mul_le hσ hι α⁻¹
  refine Subgroup.index_mem_Icc_of_mem_finset card_le (fun α ↦ mem _ (entry_le α)) fun a b same ↦ ?_
  have eq : symplecticAut (δ a) * a⁻¹ = symplecticAut (δ b) * b⁻¹ := Subtype.ext (Units.ext same)
  exact ⟨(δ b)⁻¹ * δ a, by simp [mul_inv_eq_iff_eq_mul.1 eq, mul_assoc]⟩
theorem index_map_thetaNullStabilizer (hσ : σ.Absorbs id) (hι : Fintype.card ι ≤ σ s)
    (hM : M ≤ σ s) :
    ((thetaNullStabilizer ι M).map symplecticAut).index ∈ Set.Icc 1 (σ (s + 130)) := by
  have level : (thetaNullStabilizer ι M).index ∈
      Set.Icc 1 ((2 * M ^ 2) ^ Fintype.card (ι ⊕ ι) ^ 2) :=
    Subgroup.index_mem_Icc_of_le congruenceSubgroup_le_thetaNullStabilizer
      (MonoidHom.index_congruenceSubgroup_mem_Icc (NeZero.pos _))
  refine Set.Icc_subset_Icc_right ?_
    (Subgroup.index_map_mem_Icc level (index_range_symplecticAut_mem_Icc hσ hι))
  rw [Fintype.card_sum]
  (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
end Siegel
end
end
