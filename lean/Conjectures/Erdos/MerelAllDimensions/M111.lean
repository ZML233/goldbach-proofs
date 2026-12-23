import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M106
import Conjectures.Erdos.MerelAllDimensions.M110

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Height.Transfer.EtaleModel
section
open MvPolynomial Set Size NumberField Real FunctionField CartierBDivisor
theorem RiemannDomain.Holomorphic.exists_eq_smul {X E κ : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] {p : RiemannDomain X E} {f g : X → κ → ℂ}
    (hg : p.Holomorphic g) (same : ∀ x, Proportional (f x) (g x)) {i} (one : ∀ x, f x i = 1) :
    ∃ c : X → ℂ, p.Holomorphic c ∧ (∀ x, c x ≠ 0) ∧ ∀ x, g x = c x • f x := by
  choose c ne eq using same
  exact ⟨c, fun x ↦ by simpa [eq, one] using! analyticAt_pi_iff.1 (hg x) i, ne, eq⟩
theorem EtaleModel.isNonnegOnMovableCurves_of_mul_norm_le {K α β : Type} [Field K]
    [Algebra AlgebraicNumber K] [Fintype α] [Fintype β] {n : ℕ}
    {ξ : Fin n → K} {N : EtaleModel AlgebraicNumber ξ} {B : N.Cover}
    {S : α → N.ring} {T : β → N.ring} {i₀ : α} {j₀ : β} (S_one : S i₀ = 1) (T_one : T j₀ = 1)
    {S' : B.Y → α → ℂ} {T' : B.Y → β → ℂ} (hS : B.p.Holomorphic S') (hT : B.p.Holomorphic T')
    (same_S : ∀ y, Proportional (B y ∘ S) (S' y)) (same_T : ∀ y, Proportional (B y ∘ T) (T' y))
    {a b : ℕ}
    (weight : ∀ y₀ : B.Y, ∃ (F : B.Y → ℂ) (C : ℝ),
      B.p.Plurisubharmonic (fun y ↦ ENNReal.log ‖F y‖ₑ) ∧
      F y₀ ≠ 0 ∧
      ∀ y, ‖F y‖ * ‖T' y‖ ^ b ≤ C * ‖S' y‖ ^ a) :
    (a • hyperplaneDivisor AlgebraicNumber (S · : α → K) -
      b • hyperplaneDivisor AlgebraicNumber (T · : β → K)).IsNonnegOnMovableCurves := by
  obtain ⟨φ⟩ := N.denseRange_genericPoint.nonempty
  obtain ⟨y₀, above⟩ := B.surjective (N.genericPoint φ)
  obtain ⟨F, C, subharmonic, ne, bound⟩ := weight y₀
  obtain ⟨s, hs, s_ne, S_eq : ∀ y, S' y = s y • B y ∘ S⟩ :=
    hS.exists_eq_smul same_S (i := i₀) (by simp [S_one])
  obtain ⟨t, ht, t_ne, T_eq : ∀ y, T' y = t y • B y ∘ T⟩ :=
    hT.exists_eq_smul same_T (i := j₀) (by simp [T_one])
  let u (y) := t y ^ b / s y ^ a
  let w (y) := ENNReal.log ‖F y‖ₑ + ENNReal.log ‖u y‖ₑ
  have hw : B.p.Plurisubharmonic w := fun y ↦
    (subharmonic y).add_log_enorm (((ht y).pow b).div ((hs y).pow a) (pow_ne_zero a (s_ne _)))
  have le (y) : ‖F y‖ * ‖u y‖ * ‖B y ∘ T‖ ^ b ≤ C * ‖B y ∘ S‖ ^ a := by
    have pos := norm_pos_iff.2 (s_ne y)
    simpa [u, S_eq, T_eq, norm_smul, mul_pow, field, mul_comm C] using bound y
  have isBigO : (fun y ↦ ‖F y‖ * ‖u y‖ * ‖B y ∘ T‖ ^ b) =O[⊤] (‖B · ∘ S‖ ^ a) :=
    .of_bound C (by simpa using le)
  obtain ⟨c, w_le⟩ : ∃ c : ℝ, ∀ y,
      w y + b * ENNReal.log ‖B y ∘ T‖ₑ ≤ a * ENNReal.log ‖B y ∘ S‖ₑ + c := by
    simpa [w, ENNReal.log_mul_add, ENNReal.log_pow] using isBigO.exists_log_enorm_le
  have finite : w y₀ ≠ ⊥ := by simp [w, u, ne, s_ne, t_ne]
  have S_potential := IsPotential.intro S (Function.ne_iff.2 ⟨i₀, by simp [S_one]⟩)
  have T_potential := IsPotential.intro T (Function.ne_iff.2 ⟨j₀, by simp [T_one]⟩)
  exact (S_potential.nsmul a).isNonnegOnMovableCurves (T_potential.nsmul b) hw w_le above finite
namespace FunctionField.AffineModel.IsGenericAtLevel
variable {κ L : Type} [Fintype κ] [Field L] [Algebra AlgebraicNumber L]
  {𝔠 : Finset AlgebraicNumber} {s t : ℕ}
  {X : AffineModel AlgebraicNumber L κ 𝔠} {z : Specialization L AlgebraicNumber}
  (hom : IsAlgHomOn AlgebraicNumber z z.domain)
include hom
theorem mul_absLogHeight_le (tame : X.IsGenericAtLevel 𝒮 s (s + 1010) z)
    {H : ℝ} (one_le : 1 ≤ H) (low : ∀ c ∈ 𝔠, absLogHeight₁ c ≤ H)
    {α : Type} [Fintype α] {S : α → L} (hS : ∀ i, S i ∈ X.smallFunctions 𝒮 s) {i₀ j₀}
    (S_one : S i₀ = 1) (x_one : X.x j₀ = 1)
    {a b : ℕ} (ha : a ≤ 𝒮 s) (hb : b ≤ 𝒮 s)
    (curves : (a • hyperplaneDivisor _ S -
      b • hyperplaneDivisor AlgebraicNumber X.x).IsNonnegOnMovableCurves) :
    (b - 2) * absLogHeight (z ∘ X.x) ≤ a * absLogHeight (z ∘ S) + 𝒮 (s + 781) * H := by
  rw [← hyperplaneDivisor_pow, ← hyperplaneDivisor_pow] at curves
  have values : ∀ c ∈ algebraMap AlgebraicNumber L '' 𝔠, absLogHeight₁ (z c) ≤ H := by
    simpa only [forall_mem_image, hom.map_algebraMap] using! low
  have transfer : b * absLogHeight (z ∘ X.x) ≤
      a * absLogHeight (z ∘ S) + 2 * affineAbsLogHeight (z ∘ X.x) + 𝒮 (s + 781) * H := by
    simpa only [Function.comp_def, Pi.pow_apply, tame.map_pow (hS _), tame.map_pow (tame.x_mem _),
      absLogHeight_pow] using absLogHeight_le_of_isNonnegOnMovableCurves
        ⟨i₀, by simp [S_one]⟩ ⟨j₀, by simp [x_one]⟩ curves
        (fun i ↦ pow_mem_smallPolyRoots (hS i) ha)
        (fun j ↦ pow_mem_smallPolyRoots (tame.x_mem j) hb) one_le values (tame.mono le_self_add)
  have affine_le : affineAbsLogHeight (z ∘ X.x) ≤ absLogHeight (z ∘ X.x) := by
    simpa [x_one] using! affineAbsLogHeight_div_le_absLogHeight (z ∘ X.x) id j₀
  linarith
theorem exists_etaleModel (tame : X.IsGenericAtLevel 𝒮 s t z) {A : Set (κ → ℂ)}
    (hA : IsSmallConstructible (𝒮 s) A) (le : s + 30 ≤ t)
    (mem : algebraMap _ ℂ ∘ z ∘ X.x ∈ A) :
      ∃ (N : EtaleModel AlgebraicNumber X.parameters) (x : κ → N.ring),
      (x · : κ → L) = X.x ∧ ∀ q : N.Point, q ∘ x ∈ A := by
  let k := AlgebraicNumber
  have : Algebra.EssFiniteType k L := X.fg
  have : Finite (X.smallFunctions 𝒮 (s + 30)) := X.finite_smallFunctions
  obtain ⟨N, regular⟩ :=
    EtaleModel.exists_of_isTranscendenceBasis X.basis (X.smallFunctions 𝒮 (s + 30))
  let x (c) : N.ring := ⟨X.x c, regular (by (focus have := (tame.x_mem); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))⟩
  refine ⟨N, x, rfl, fun q ↦ ?_⟩
  have constants : smallPolyRoots (𝒮 s) ∅ ⊆ algebraMap k ℂ '' smallPolyRoots (𝒮 s) 𝔠 :=
    fun c small ↦ by
    lift c to k using smallPolyRoots_subset_algebraicClosure small
    exact ⟨c, smallPolyRoots_mono le_rfl (empty_subset _)
      ((Size.map_mem_smallPolyRoots_iff (algebraMap k ℂ).injective).1 (by simpa)), rfl⟩
  let R := N.ring ⊓ hom.subalgebra
  have defined : X.smallFunctions 𝒮 (s + 30) ⊆ R := fun _ ha ↦ ⟨regular ha, tame.mem_domain ha⟩
  let atZ : R →ₐ[k] ℂ := (Algebra.ofId k ℂ).comp (hom.toAlgHom inter_subset_right)
  let atQ : R →ₐ[k] ℂ := q.comp (R.inclusion inf_le_left)
  let xR (c) : R := ⟨X.x c, defined (by (focus have := (tame.x_mem); open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyRoots_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))⟩
  have transfer : atZ ∘ xR ∈ A → atQ ∘ xR ∈ A :=
    tame.comp_mem absorbs_id (.mono hA le_rfl constants) atZ atQ defined rfl
  exact transfer mem
end FunctionField.AffineModel.IsGenericAtLevel
theorem Size.IsSmallConstructible.absLogHeight_le_of_degree_le {κ α : Type} [Fintype κ] [Fintype α]
    {s w n : ℕ} {A : Set (κ → ℂ)} (hA : IsSmallConstructible (𝒮 s) A)
    (data_le : Fintype.card κ + w ≤ 𝒮 s) {e : α → κ} {i : α}
    (degrees : ∀ {K : Type} [Field K] [Algebra AlgebraicNumber K] {m : ℕ} {ξ : Fin m → K}
        {N : EtaleModel AlgebraicNumber ξ} {x : κ → N.ring},
      (∀ q : N.Point, q ∘ x ∈ A) → x (e i) = 1 →
      (w • hyperplaneDivisor AlgebraicNumber (x <| e · : α → K) -
        hyperplaneDivisor AlgebraicNumber (x · : κ → K)).IsNonnegOnMovableCurves)
    (n_le : n ≤ 𝒮 s) {p : κ → AlgebraicNumber} (mem : algebraMap _ ℂ ∘ p ∈ A) (one : p (e i) = 1) :
    absLogHeight p ≤ (w + 1 / (n + 1 : ℝ)) * absLogHeight (p ∘ e) + 𝒮 (𝒮 (s + 20)) := by
  have absorbs := absorbs_id
  have card_le : Nat.card κ ≤ 𝒮 s := Nat.card_eq_fintype_card.trans_le (by omega)
  obtain ⟨r, ⟨lower : s + 10 ≤ r, upper : r ≤ s + 10 + 1130 * Nat.card κ⟩, K, _, _, X, z,
      general : X.IsGenericAtLevel 𝒮 r (r + 1010) z, (rfl : z ∘ X.x = p), hom⟩ :=
    AffineModel.exists_isGenericAtLevel_comp_eq AlgebraicNumber absorbs
      (s := s + 10) (by (focus (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (c := 1010) p
  have x_one : X.x (e i) = 1 := general.x_eq_one one
  obtain ⟨N, x, x_eq : (x · : κ → K) = X.x, inside : ∀ q : N.Point, q ∘ x ∈ A⟩ :=
    general.exists_etaleModel hom (hA.mono (𝒮.mono (by omega))) (by omega) mem
  let D := hyperplaneDivisor AlgebraicNumber X.x
  let D' := hyperplaneDivisor AlgebraicNumber (X.x ∘ e)
  have curves : (w • D' - D).IsNonnegOnMovableCurves := by
    simpa only [D, D', ← x_eq] using! degrees inside (Subtype.ext ((congrFun x_eq _).trans x_one))
  obtain ⟨c, hc⟩ : ∃ c, c = (2 * w + 1) * (n + 1) := ⟨_, rfl⟩
  have multiple : (((c + 2) * w) • D' - (c + 2) • D).IsNonnegOnMovableCurves := by
    simpa [smul_sub, smul_smul] using curves.nsmul (c + 2)
  have w_le : w ≤ 𝒮 s := by omega
  have add_le : c + 2 ≤ 𝒮 (s + 5) := hc ▸ by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)
  have mul_le : (c + 2) * w ≤ 𝒮 (s + 10) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  set h := absLogHeight (z ∘ X.x)
  set h' := absLogHeight ((z ∘ X.x) ∘ e)
  set C : ℝ := ↑(𝒮 (𝒮 (s + 20)))
  have transfer : c * h ≤ (c + 2) * w * h' + 𝒮 (r + 781) := by
    simpa using! general.mul_absLogHeight_le hom (one_le := le_rfl) (low := nofun)
      (hS := fun _ ↦ general.x_mem _) (S_one := x_one) (x_one := x_one)
      (ha := by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (hb := by (focus (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) (curves := multiple)
  have level_le : r + 781 ≤ 𝒮 (s + 20) := by
    grw [upper]
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num))
  have cost_le : 𝒮 (r + 781) ≤ C := Nat.cast_le.2 (𝒮.mono level_le)
  have one_le : (1 : ℝ) ≤ c := mod_cast Nat.one_le_iff_ne_zero.2 (hc ▸ by positivity)
  have nonneg : 0 ≤ h' := absLogHeight_nonneg _
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le one_le)
  calc c * h ≤ (c + 2) * w * h' + C := by linear_combination transfer + cost_le
    _ ≤ (c * w + (2 * w + 1)) * h' + c * C := by linear_combination nonneg + C * one_le
    _ = c * ((w + 1 / (n + 1 : ℝ)) * h' + C) := by
        push_cast [hc]
        field
end

-- Lib.Automorphic.Holomorphic.VectorField
section
open Matrix Filter Topology
noncomputable section
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} (c : D.Chart) {f f' : (Fin n → ℝ) → ℂ} {x y : Fin n → ℝ}
  {g : Matrix (Fin n) (Fin n) ℂ}
def Chart.partialDeriv (p : Fin D.dim) (f : (Fin n → ℝ) → ℂ) (y : Fin n → ℝ) : ℂ :=
  fderiv ℂ (f ∘ c.point) (c.coord y) (Pi.single p 1)
theorem IsHolomorphic.differentiableAt_comp_point (hf : D.IsHolomorphic f) (c : D.Chart)
    (hy : y ∈ D.domain) : DifferentiableAt ℂ (f ∘ c.point) (c.coord y) :=
  (c.isHolomorphic_iff.1 hf _ (c.coord_mem hy)).differentiableAt
theorem Chart.hasFDerivAt_comp {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (hf : D.IsHolomorphic f) {β : E → Fin n → ℝ} {e z'}
    (mem : ∀ᶠ x in 𝓝 e, β x ∈ D.domain) (hz : HasFDerivAt (𝕜 := 𝕜) (c.coord ∘ β) z' e) :
    HasFDerivAt (f ∘ β) (∑ p, c.partialDeriv p f (β e) • .proj p ∘L z') e := by
  have factors : f ∘ β =ᶠ[𝓝 e] (f ∘ c.point) ∘ c.coord ∘ β :=
    mem.mono fun x hx => by simp [c.point_coord hx]
  have outer := (hf.differentiableAt_comp_point c mem.self_of_nhds).hasFDerivAt.restrictScalars 𝕜
  refine ((outer.comp e hz).congr_of_eventuallyEq factors).congr_fderiv
    (DFunLike.ext _ _ fun v => ?_)
  rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (z' v)]
  simp [partialDeriv, mul_comm]
theorem Chart.partialDeriv_congr (eq : Set.EqOn f f' D.domain) (hy : y ∈ D.domain)
    (p : Fin D.dim) : c.partialDeriv p f y = c.partialDeriv p f' y := by
  simp only [partialDeriv, (eq.eventuallyEq_nhdsWithin.comp_tendsto (c.tendsto_point hy)).fderiv_eq]
theorem Chart.partialDeriv_mul (hf : D.IsHolomorphic f) (hf' : D.IsHolomorphic f')
    (hy : y ∈ D.domain) (p : Fin D.dim) :
    c.partialDeriv p (f * f') y = f y * c.partialDeriv p f' y + f' y * c.partialDeriv p f y := by
  simp [partialDeriv, Pi.mul_comp, c.point_coord hy,
    fderiv_mul (hf.differentiableAt_comp_point c hy) (hf'.differentiableAt_comp_point c hy)]
theorem Chart.partialDeriv_mem_moderateGrowth (hf : f ∈ D.moderateGrowth) (p : Fin D.dim) :
    c.partialDeriv p f ∈ D.moderateGrowth := by
  obtain ⟨k, mem⟩ := mem_moderateGrowth_iff_exists_growthLE.1 hf
  obtain ⟨C, cauchy⟩ := c.exists_norm_fderiv_le mem
  have analytic := (ContinuousLinearMap.apply ℂ ℂ (Pi.single p 1)).comp_analyticOnNhd
    (c.isHolomorphic_iff.1 hf.1).fderiv
  refine ⟨c.isHolomorphic_comp_coord analytic,
    isPolyBounded_principal.2 ⟨C, k + 1, fun y hy => ?_⟩⟩
  calc ‖c.partialDeriv p f y‖ ≤ ‖fderiv ℂ (f ∘ c.point) (c.coord y)‖ :=
        ContinuousLinearMap.unit_le_opNorm _ _ (by simp [Pi.norm_single])
    _ ≤ C * (1 + ‖y‖) ^ (k + 1) := cauchy _ y ⟨hy, le_rfl⟩ y ⟨hy, le_rfl⟩ _ (left_mem_segment ..)
variable (D) in
def framePoint (B : Matrix (Fin n) (Fin D.dim) ℂ) : Fin n → ℝ :=
  D.fixedChart.point <| (B * (D.coframe * B)⁻¹ * (D.coframe * D.fixedChart.dualBasis))ᵀ *ᵥ
    D.killing ℂ *ᵥ (-hodgeCocharacter D.base)
open scoped Matrix.Norms.Operator in
theorem framePoint_eq_and_isHolomorphicMap {B} (hB : D.frameBundle.IsFrame y B) :
    D.framePoint (of B) = y ∧ D.IsHolomorphicMap (fun B => D.framePoint (of B)) {B} := by
  let c := D.fixedChart
  let F (B : Fin n → Fin D.dim → ℂ) := of B * (D.coframe * of B)⁻¹
  let w (B) := (F B * (D.coframe * c.dualBasis))ᵀ *ᵥ D.killing ℂ *ᵥ (-hodgeCocharacter D.base)
  have standard : F B = D.hodgeFrame y := D.frameBundle.mul_inv_eq_frame hB
  have value : w B = c.coord y := by
    simp only [w]
    rw [standard, ← c.plusBasis_coord hB.1]
    exact c.transpose_plusBasis_mulVec_base _
  have hF : AnalyticAt ℂ F B := D.frameBundle.analyticAt_mul_inv hB
  have hw : AnalyticAt ℂ w B :=
    (hF.matrix_mul analyticAt_const).matrix_transpose.mulVec analyticAt_const
  have inside : w B ∈ c.target := value ▸ c.coord_mem hB.1
  exact ⟨(congrArg c.point value).trans (c.point_coord hB.1),
    c.isHolomorphicMap_point.comp (forall_eq.2 hw) (Set.mapsTo_singleton.2 inside)⟩
variable (D) in
def translate (g : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℝ) : Fin n → ℝ :=
  D.framePoint (g * D.hodgeFrame x)
namespace IsTranslate
variable (h : D.IsTranslate g x y)
include h
theorem translate_eq : D.translate g x = y := (framePoint_eq_and_isHolomorphicMap h.isFrame).1
theorem translate_mul (g' : Matrix (Fin n) (Fin n) ℂ) :
    D.translate (g' * g) x = D.translate g' y := by
  obtain ⟨-, u, det_ne, eq : g * D.hodgeFrame x = D.hodgeFrame y * u⟩ :=
    (D.frameBundle.isFrame_iff ..).1 h.isFrame
  let B := g' * D.hodgeFrame y
  have basis : g' * g * D.hodgeFrame x = B * u := by rw [Matrix.mul_assoc, eq, Matrix.mul_assoc]
  have cancel : B * u * (D.coframe * (B * u))⁻¹ = B * (D.coframe * B)⁻¹ := by
    rw [← D.coframe.mul_assoc, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
      mul_nonsing_inv_cancel_right _ _ det_ne.isUnit]
  simp only [translate, framePoint, basis, cancel, B]
end IsTranslate
end HermitianDatum
end
end

-- Lib.Lie.TorusNorm.Rotation
alias Up0500_zpow_mul := zpow_mul
section
open Matrix Complex NumberField.ComplexEmbedding
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {𝔷 : Submodule ℚ (Fin n → ℚ)} {x : Fin n → ℝ} {F : Type}
  [Field F] [NumberField F] {h : Fin n → F} {u : Fˣ} {θ : (F →+* ℂ) → ℝ}
variable (h) in
noncomputable def rotationAxis : ((F →+* ℂ) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
  Fintype.linearCombination ℝ fun φ ↦ -(im ∘ φ ∘ h)
namespace IsTorusAt
variable (torus : D.IsTorusAt 𝔷 x) (hh : h ∈ D.cocharacters (𝔷.piBaseChange F))
include torus hh
theorem conjugate_comp (φ : F →+* ℂ) : conjugate φ ∘ h = -(φ ∘ h) :=
  torus.star_eq_neg ((comp_mem_cocharacters_iff φ).2 hh)
theorem ofReal_comp_rotationAxis (θ) : ofReal ∘ rotationAxis h θ = ∑ φ, (θ φ * I) • φ ∘ h := by
  have imaginary (φ : F →+* ℂ) (j) : (φ (h j)).re = 0 := by
    simpa [self_eq_neg] using (have eqStep1 := torus.conjugate_comp hh φ; congr(re (($eqStep1) j)))
  ext j
  simp [rotationAxis, Fintype.linearCombination_apply, Complex.ext_iff, imaginary]
theorem lie_rotationAxis (θ) : ⁅x, rotationAxis h θ⁆ = 0 := by
  have complex : ofReal ∘ rotationAxis h θ ∈ 𝔷.complexSpan := by
    rw [torus.ofReal_comp_rotationAxis hh]
    exact Submodule.sum_smul_mem _ _ fun φ _ ↦
      (Submodule.ringHom_comp_mem_piBaseChange_iff φ).2 hh.1
  exact lie_eq_zero_of_le_stabilizer torus.le_stabilizer
    ((Submodule.ringHom_comp_mem_piBaseChange_iff ofRealHom).1 complex)
section Eigenbasis
variable {P : GL (Fin n) ℂ} {w : Fin n → (F →+* ℂ) → ℤ}
  (diagonal : ∀ φ : F →+* ℂ, D.ad ℂ (φ ∘ h) = conjDiagonal P (w · φ))
include diagonal
theorem ad_rotationAxis (θ) :
    D.ad ℂ (ofReal ∘ rotationAxis h θ) = conjDiagonal P (∑ φ, θ φ * I * w · φ) := by
  rw [torus.ofReal_comp_rotationAxis hh, D.ad_sum_smul_eq_conjDiagonal diagonal]
theorem map_innerAut_rotationAxis (θ) : (D.innerAut ℝ (rotationAxis h θ)).map ofReal =
    conjDiagonal P fun j ↦ ∏ φ, exp (θ φ * I) ^ w j φ := by
  refine (D.map_innerAut _).trans (eq_conjDiagonal fun j ↦ ?_)
  have value : ∏ φ, exp (θ φ * I) ^ w j φ = exp (∑ φ, θ φ * I * w j φ) := by
    simp [exp_sum, ← exp_int_mul, mul_comm (w j _ : ℂ)]
  rw [value, LieLattice.innerAut, torus.ad_rotationAxis hh diagonal, exp_eq_exp_ℂ,
    exp_mulVec_eq_smul (conjDiagonal_mulVec_col ..)]
theorem norm_prod_zpow_eq_one (u : Fˣ) (j) : ‖∏ φ : F →+* ℂ, φ u ^ w j φ‖ = 1 := by
  have odd (φ) : w j (conjugate φ) = -w j φ := by
    have eq := diagonal (conjugate φ)
    rw [torus.conjugate_comp hh, map_neg, diagonal, ← map_neg] at eq
    simpa [← Int.cast_neg] using (congrFun (conjDiagonal_injective P eq) j).symm
  have real (φ) (eq : conjugate φ = φ) : w j φ = 0 := by grind
  rw [norm_prod]
  exact Finset.prod_ninvolution conjugate (by simp [odd, zpow_ne_zero])
    (fun φ ↦ mt fun eq ↦ by simp [real φ eq]) (by simp) (involutive_conjugate F)
end Eigenbasis
theorem map_torusNorm_eq_innerAut (polar : ∀ φ : F →+* ℂ, ‖φ u‖ * exp (θ φ * I) = φ u) :
    (D.torusNorm h u).1.map (↑) = D.innerAut ℝ (rotationAxis h θ) := by
  obtain ⟨P, w, -, diagonal⟩ :=
    D.exists_forall_ad_eq_conjDiagonal (torus.lie_comp_comp hh.1) hh.2.comp
  refine map_injective ofReal_injective ?_
  calc _ = conjDiagonal P fun j ↦ ∏ φ, φ u ^ w j φ :=
        torus.torusNorm_eq_conjDiagonal hh u diagonal
    _ = conjDiagonal P fun j ↦ ‖∏ φ, φ u ^ w j φ‖ * ∏ φ, exp (θ φ * I) ^ w j φ := by
        simp [← Finset.prod_mul_distrib, ← mul_zpow, polar]
    _ = _ := by simp [torus.map_innerAut_rotationAxis hh diagonal,
        torus.norm_prod_zpow_eq_one hh diagonal]
theorem torusNorm_fixes (u : Fˣ) : D.torusNorm h u • x = x ∧ D.torusNorm h u ∈ D.rationalGroup := by
  let b := rotationAxis h fun φ ↦ arg (φ u)
  have rotation : (D.torusNorm h u).1.map (↑) = D.innerAut ℝ b :=
    torus.map_torusNorm_eq_innerAut hh fun φ ↦ norm_mul_exp_arg_mul_I _
  have commute : ⁅b, x⁆ = 0 := lie_eq_zero_comm.1 (torus.lie_rotationAxis hh _)
  exact ⟨congr($rotation *ᵥ x).trans (D.innerAut_mulVec_of_commute commute),
    rotation.symm.subst (isRealAut_innerAut b)⟩
theorem ad_mem_adjoin_torusNorm (independent : ∀ k : (F →+* ℂ) → ℤ, ∏ φ, φ u ^ k φ = 1 → k = 0)
    (ψ : F →+* ℂ) :
    D.ad ℂ (ψ ∘ h) ∈ Algebra.adjoin ℂ {(D.torusNorm h u).1.map ((↑) : ℚ → ℂ)} := by
  obtain ⟨P, w, -, diagonal⟩ :=
    D.exists_forall_ad_eq_conjDiagonal (torus.lie_comp_comp hh.1) hh.2.comp
  rw [diagonal, torus.torusNorm_eq_conjDiagonal hh u diagonal]
  refine conjDiagonal_mem_adjoin P fun i j (eq : ∏ φ, _ ^ w i φ = ∏ φ, _ ^ w j φ) ↦ ?_
  have quotient : ∏ φ, φ u.1 ^ (w i - w j) φ = 1 := by
    simp [zpow_sub₀, eq, Finset.prod_eq_zero_iff, zpow_ne_zero]
  have exponents : w i = w j := sub_eq_zero.1 (independent _ quotient)
  rw [exponents]
theorem innerAut_mem_closure_torusNorm_pow
    (independent : ∀ k : (F →+* ℂ) → ℤ, ∏ φ, φ u ^ k φ = 1 → k = 0) (θ) :
    D.innerAut ℝ (rotationAxis h θ) ∈
      closure (Set.range fun m : ℕ ↦ (D.torusNorm h u).1.map ((↑) : ℚ → ℝ) ^ m) := by
  obtain ⟨P, w, -, diagonal⟩ :=
    D.exists_forall_ad_eq_conjDiagonal (torus.lie_comp_comp hh.1) hh.2.comp
  let M (z : (F →+* ℂ) → ℂ) (j) := ∏ φ, z φ ^ w j φ
  have regroup {z} (ne : ∀ φ, z φ ≠ 0) (k : Fin n → ℤ) :
      ∏ j, M z j ^ k j = ∏ φ, z φ ^ ∑ j, w j φ * k j := by
    induction (.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons j s _ ih =>
      simp only [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (ne _), Finset.prod_mul_distrib, ih,
        Up0500_zpow_mul, Finset.prod_zpow, M]
  have limit : M (fun φ ↦ exp (θ φ * I)) ∈ closure (.range fun m : ℕ ↦ M (· u) ^ m) := by
    refine mem_closure_range_pow (torus.norm_prod_zpow_eq_one hh diagonal u) (by simp [M])
      fun k one ↦ ?_
    have zero := independent _ ((regroup (by simp) k).symm.trans one)
    simp [regroup, congrFun zero]
  rw [isometry_ofReal.isEmbedding.matrix_map.closure_eq_preimage_closure_image, Set.mem_preimage,
    torus.map_innerAut_rotationAxis hh diagonal, ← Set.range_comp]
  refine map_mem_closure (conjDiagonal P).toLinearMap.continuous_of_finiteDimensional limit
    (Set.forall_mem_range.2 fun m ↦ ⟨m, ?_⟩)
  rw [map_pow, ← torus.torusNorm_eq_conjDiagonal hh u diagonal]
  exact map_pow ofRealHom.mapMatrix _ m
theorem hodgeNormSq_rotationAxis_le (graded : D.IsBoundedGrading 1 h) :
    D.hodgeNormSq x (rotationAxis h θ) ≤ (n * Module.finrank ℚ F * ‖θ‖) ^ 2 := by
  obtain ⟨P, w, w_le, diagonal⟩ :=
    D.exists_forall_ad_eq_conjDiagonal (torus.lie_comp_comp hh.1) graded.comp
  have unit (j φ) : ‖(w j φ : ℂ)‖ ≤ 1 := mod_cast abs_le.2 (w_le j φ)
  set b := rotationAxis h θ
  let d (j) := ∑ φ, θ φ * I * w j φ
  have commute : ⁅x, b⁆ = 0 := torus.lie_rotationAxis hh θ
  have square : ofRealHom (b ⬝ᵥ D.killing ℝ *ᵥ b) = ∑ j, d j ^ 2 :=
    (D.map_dotProduct_killing_mulVec ..).trans
      (D.killing_self_of_ad_eq (torus.ad_rotationAxis hh diagonal θ))
  calc D.hodgeNormSq x b ≤ ‖∑ j, d j ^ 2‖ := by
        simp [D.hodgeNormSq_eq_two_mul_sub, ← square, commute, neg_le_abs]
    _ ≤ (∑ j, ‖d j‖) ^ 2 := by
        grw [norm_sum_le, norm_pow_le, Finset.sum_sq_le_sq_sum_of_nonneg (by simp)]
    _ ≤ (∑ j, ∑ φ, ‖θ φ‖ * ‖(w j φ : ℂ)‖) ^ 2 := by
        grw [norm_sum_le]
        simp
    _ ≤ (∑ _ : Fin n, ∑ _ : F →+* ℂ, ‖θ‖ * 1) ^ 2 := by grw [unit, norm_le_pi_norm θ]
    _ = _ := by simp [NumberField.Embeddings.card, mul_assoc]
end IsTorusAt
end HermitianDatum
end

-- New.WittVanishing.FiltrationLiouville.Fractions
section
open NumberField CatZeroCone MetricLattice RealFiltration Finset
  CatZeroCone.Ultralimit DigitHeight DigitWeight WittJet FiltrationCone ModP FractionHeight
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace WittVanishing.JetScales
open HeightScales Subring
variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  {X : JetScales R n C} {κ b : WittIndex C n → ℝ≥0} {β : WittIndex C n}
theorem isModerate_of_le {A : WittIndex C n ⊕ WittIndex C n → DigitWeight n}
    (le : ∀ α, A α ≤ (X.maxExponent : ℝ≥0) • low n n) : X.IsModerate A where
  card_le := X.card_sum_le_W.trans (Nat.le_self_pow (by simp) X.W)
  le α := (le α).trans (smul_mono (X.scales.le_monomial (x := X.maxExponent) (y := X.U)) le_rfl)
theorem isModerate_weight (hb : ∀ β, b β ≤ X.maxExponent) :
    X.IsModerate (rightWeight (σ := WittIndex C n) b) :=
  isModerate_of_le fun α => smul_mono (α.rec (fun _ => zero_le) hb) le_rfl
theorem hasNegligibleHeight_smallIntegers {A} (h : X.IsModerate A) :
    HasNegligibleHeight (X.smallIntegers.point A) :=
  hasNegligibleHeight_point h fun α ω =>
    logHouseBall_mono _ X.scales.le_monomial (X.smallIntegers_mem ω α)
theorem hasNegligibleHeight_weightPoint (hκ : ∀ β, κ β ≤ X.maxExponent) :
    HasNegligibleHeight (X.weightPoint κ) :=
  hasNegligibleHeight_smallIntegers (isModerate_weight hκ)
theorem weightPoint_mul (t : ℝ≥0) (b : WittIndex C n → ℝ≥0) :
    (X.weightPoint fun β => t * b β) = t • X.weightPoint b := by
  rw [weightPoint, weightPoint, ← DigitUniformTuple.point_smul]
  congr 1
  ext1 (_ | _) <;> simp [rightWeight, mul_smul]
variable [DecidableEq C] {i : ℕ} {N M : 𝓞 F}
theorem point_lineTuple : (X.lineTuple i N).point (rightWeight κ) = X.weightPoint κ :=
  DigitUniformTuple.point_congr <| Sum.rec (by simp) fun _ _ => ⟨1, one_ne_zero, by simp⟩
theorem inner_linePoint_weightPoint : ⟪X.linePoint β i N, X.weightPoint κ⟫ = 0 := by
  rw [← point_lineTuple, linePoint, DigitUniformTuple.inner_point]
  simp [profileInner, logInner]
theorem isModerate_lineWeight : X.IsModerate (lineWeight β) :=
  isModerate_of_le fun _ => by grind [low_le_smul X.one_le_maxExponent, zero_le]
theorem residualHeight_linePoint_le (hκ : ∀ β, κ β ≤ X.maxExponent) (hi : i ≤ κ β)
    (hN : N ∈ R.logHouseBall (i * Real.log X.t₀ + X.J)) :
    residualHeight X.t₀ (X.weightPoint κ) (X.linePoint β i N) ≤
      (16 * (Fintype.card (WittIndex C n) * n) + 2 : ℕ) * X.J := by
  let z := Sum.elim (Pi.single β ((X.t₀ : 𝓞 F) ^ i)) (Pi.single β N)
  let Y := (X.lineTuple i N).restrict (.punit (.inl β))
  have form (ω) : Y ω () = ∑ α, z α * X.smallIntegers ω α :=
    (X.lineTuple_inl ..).trans (by simp [z, Pi.single_apply])
  let κ' : _ ⊕ _ → ℝ≥0 := Sum.elim (fun _ : WittIndex C n => 0) κ
  have fraction (α) : X.IsSmallFraction R X.t₀ (κ' α) (z α / X.t₀ ^ i) := by
    by_cases zero : z α = 0
    · exact ⟨0, by simp, 0, zero_mem_logHouseBall _, by simp [zero]⟩
    obtain rfl | rfl : α = .inl β ∨ α = .inr β := by cases α <;> grind
    ·
      exact ⟨0, by simp, 1, one_mem_logHouseBall _ (by simp [X.J_pos.le]),
        by simp [z, X.t₀_ne_zero]⟩
    ·
      exact ⟨i, hi, N, hN, by simp [z]⟩
  set ξ := X.linePoint β i N
  set η := X.weightPoint κ
  set b := X.divisorPairing X.t₀
  have cost : X.ht ξ - b.pair ξ η ≤
      (1 + 8 * n * Fintype.card (WittIndex C n ⊕ WittIndex C n)) * X.J := by
    rw [show ξ = Y.point fun _ => low n (blockDepth β) from DigitUniformTuple.point_single ..]
    exact X.interpolants.ht_sub_pair_le X.log_mem X.card_sum_le_W _ X.smallIntegers_mem
      (κ_le := Sum.rec (fun _ => zero_le) fun α => (hκ α).trans (mod_cast X.maxExponent_le))
      fraction (hj := ⟨by simp [blockDepth], blockDepth_le β⟩) form
  have excess_eq : b.excess ξ η = b.pair ξ η := by
    simp [BusemannPairing.excess, ξ, η, inner_linePoint_weightPoint]
  have short : X.J / X.U ^ 2 * ‖ξ‖ ≤ X.J := by
    have J_pos := X.J_pos
    grw [show ‖ξ‖ ≤ X.U ^ 2 from DigitUniformTuple.norm_point_le _ isModerate_lineWeight]
    exact X.scales.le_monomial
  rw [residualHeight, excess_eq]
  push_cast [Fintype.card_sum] at cost ⊢
  linear_combination cost + short
theorem hasNegligibleHeight_linePoint : HasNegligibleHeight (X.linePoint β 0 0) := by
  have same : X.lineTuple 0 0 = X.smallIntegers := by
    apply DigitUniformTuple.ext
    ext ω (_ | _) <;> simp
  rw [linePoint, same]
  exact hasNegligibleHeight_smallIntegers isModerate_lineWeight
section
variable (far : HasDominantDenominator M (X.t₀ ^ X.maxExponent))
include far
omit [DecidableEq C] in
theorem isCoprime_and_normalizedLogAbsNorm_mem : IsCoprime (X.t₀ : 𝓞 F) (X.t₀ ^ X.maxExponent + M) ∧
    normalizedLogAbsNorm ((X.t₀ ^ X.maxExponent + M : 𝓞 F) : F) ∈
      Set.Icc (X.maxExponent * Real.log X.t₀ - 1) (X.U * X.J) := by
  have coprime : IsCoprime ((X.t₀ : 𝓞 F) ^ X.maxExponent) (X.t₀ ^ X.maxExponent + M) := by
    simpa using far.isCoprime.symm.mul_add_left_right 1
  have near : normalizedLogAbsNorm ((X.t₀ ^ X.maxExponent + M : 𝓞 F) : F) ∈
      Set.Icc (X.maxExponent * Real.log X.t₀ - 1) (X.maxExponent * Real.log X.t₀ + 1) := by
    simpa [add_comm M] using far.normalizedLogAbsNorm_mem_Icc (0 : Fin 1)
  have le : X.maxExponent * Real.log X.t₀ + 1 ≤ X.U * X.J := by
    grw [X.log_t₀_le]
    exact X.scales.le_monomial
  exact ⟨(IsCoprime.pow_left_iff (mod_cast X.one_le_maxExponent)).1 coprime,
    near.1, near.2.trans le⟩
variable (X β) in
abbrev linePair : X.DigitUniformTuple (LowExponent Unit X.U 1 ⊕ Unit) :=
  X.smallIntegers.restrict (.sumMap ⟨fun _ => β, Function.injective_of_subsingleton _⟩ (.punit β))
omit [DecidableEq C] in
theorem isSmallSystem_line :
    IsSmallSystem (j := 1) (fun _ : Unit => M) (fun _ => (X.t₀ ^ X.maxExponent)) (fun _ : Unit => 1 + .X ()) 1
      (X.linePair β) (X.t₀ ^ X.maxExponent) fun _ => (X.t₀ ^ X.maxExponent) + M where
  far _ := far
  exists_base := ⟨1, (), fun _ => one_dvd _, fun _ ne => absurd rfl ne⟩
  log_le _ := by
    grw [Nat.cast_pow, Real.log_pow, X.log_t₀_le]
    exact X.scales.le_monomial
  order_le := X.depth_pos
  card_variable_le := by simpa using X.scales.le_monomial (x := 1) (y := X.L ^ 5)
  card_le := by simpa using mod_cast X.scales.le_monomial (x := 1) (y := X.W)
  abs_le _ e := by
    grw [← X.scales.le_monomial (x := 2) (y := X.U)]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one,
      MvPolynomial.coeff_X]
    split_ifs <;> norm_num
  degree_le _ := Nat.cast_le_one.2 <| (MvPolynomial.totalDegree_add ..).trans (by simp)
  weight_le _ := X.scales.le_monomial (x := 1) (y := X.U)
  interpolates _ := by simp [MvPolynomial.Interpolates, add_div, X.t₀_ne_zero]
  mem ω _ := X.smallIntegers_mem ω _
variable (hβ : blockDepth β = 1)
include hβ
omit far in
theorem point_addConstant_linePair (ne : (X.t₀ ^ i : 𝓞 F) ≠ 0) :
    ((X.linePair β).addConstant ne fun _ => N).point jetWeight = X.linePoint β i N := by
  let o : LowExponent Unit X.U 1 := ⟨0, by simp⟩
  have weight : jetWeight = Pi.single (.inl o : _ ⊕ Unit) (low n (blockDepth β)) := by
    ext1 (e | _)
    · simp [jetWeight, Subsingleton.elim e o, hβ, o]
    · simp [jetWeight]
  have constant (ω) := calc (X.linePair β).addConstant ne (fun _ => N) ω (.inl o)
    _ = X.t₀ ^ i * X.linePair β ω (.inl o) + N * X.linePair β ω (.inr ()) := by
        simp [o, DigitUniformTuple.addConstant_inl]
    _ = X.lineTuple i N ω (.inl β) := (X.lineTuple_inl ..).symm
  rw [weight, linePoint, DigitUniformTuple.point_single, DigitUniformTuple.point_single]
  exact congrArg (X.digitPoint _) (funext₂ fun ω _ => constant ω)
theorem defect_linePoint_le :
    (X.divisorPairing ((X.t₀ ^ X.maxExponent) + M)).defect (X.linePoint β X.maxExponent ((X.t₀ ^ X.maxExponent) + M)) (X.linePoint β 0 0) ≤
      X.J / X.U ^ 7 := by
  have system := isSmallSystem_line (β := β) far
  let E := (X.linePair β).jetsAt (fun _ => 1 + .X ()) system.pos
  let ξ (g : 𝓞 F) := (E (Function.update 0 () g)).point jetWeight
  have congruent : (X.divisorPairing (M + ((X.t₀ ^ X.maxExponent) : ℕ))).defect (ξ M) (ξ (-((X.t₀ ^ X.maxExponent) : ℕ))) ≤ X.J / X.U ^ 7 :=
    (system.isInterpolable 0 ()).defect_le fun N hN =>
      system.hasNegligibleHeight_jetsAt fun _ => ⟨N, hN, Function.update_self ..⟩
  have point {g N : 𝓞 F} {i} (value : 1 + (g / X.t₀ ^ X.maxExponent : F) = N / X.t₀ ^ i) :
      ξ g = X.linePoint β i N := by
    rw [← point_addConstant_linePair hβ (by simp [X.t₀_ne_zero])]
    exact system.point_jetsAt_eq _ (values := by simp [MvPolynomial.Interpolates, ← value])
      (mono := fun e e' _ => by rw [Subsingleton.elim e e'])
  have centre : ξ M = X.linePoint β X.maxExponent ((X.t₀ ^ X.maxExponent) + M) :=
    point (by simp [add_div, X.t₀_ne_zero])
  have node : ξ (-((X.t₀ ^ X.maxExponent) : ℕ)) = X.linePoint β 0 0 := point (by simp [X.t₀_ne_zero])
  rwa [centre, node, add_comm M, Nat.cast_pow] at congruent
end
end WittVanishing.JetScales
end
end

-- New.Shimura.GaloisOrbit.UniformizedModel.Value
section
open Filter Set Size Topology
namespace UniformizedModel
variable {Pt : Type} [TopologicalSpace Pt] {M : UniformizedModel Pt} {x x' : Pt} {i₀ : M.κ}
  {σ : ℂ ≃+* ℂ} {γ : M.Γ} {b : ℕ}
namespace IsConjugate
variable (h : M.IsConjugate σ x x')
include h
theorem θ_ne_zero (ne : M.θ x i₀ ≠ 0) : M.θ x' i₀ ≠ 0 :=
  h.proportional.apply_ne_zero (σ.map_ne_zero_iff.2 ne)
theorem comp_ratio (i₀ : M.κ) : σ ∘ M.ratio i₀ x = M.ratio i₀ x' :=
  funext fun i ↦ (map_div₀ σ ..).trans (h.proportional.div_eq i i₀).symm
theorem smul (γ : M.Γ) : M.IsConjugate σ x (γ • x') :=
  ⟨h.map_ζ, h.proportional.trans ((M.isUniformization.proportional_iff ..).2 ⟨γ, rfl⟩)⟩
theorem symm : M.IsConjugate σ.symm x' x :=
  ⟨σ.symm_apply_eq.2 h.map_ζ.symm,
    by simpa [Function.comp_def] using (h.proportional.map σ.symm).symm⟩
theorem trans {σ' x''} (h' : M.IsConjugate σ' x' x'') : M.IsConjugate (σ.trans σ') x x'' :=
  ⟨(congrArg σ' h.map_ζ).trans h'.map_ζ, (h.proportional.map σ').trans h'.proportional⟩
end IsConjugate
theorem isConjugate_refl (x : Pt) : M.IsConjugate (.refl ℂ) x x := ⟨rfl, .rfl⟩
theorem θ_smul_ne_zero (ne : M.θ x i₀ ≠ 0) (γ : M.Γ) : M.θ (γ • x) i₀ ≠ 0 :=
  ((isConjugate_refl x).smul γ).θ_ne_zero ne
theorem ratio_smul (i₀ : M.κ) (γ : M.Γ) (x : Pt) : M.ratio i₀ (γ • x) = M.ratio i₀ x :=
  (((isConjugate_refl x).smul γ).comp_ratio i₀).symm
theorem isConjugate_of_map_ratio (ne : M.θ x i₀ ≠ 0) (fixes : σ M.ζ = M.ζ)
    (eq : ∀ i, σ (M.ratio i₀ x i) = M.ratio i₀ x' i) : M.IsConjugate σ x x' :=
  have ratios (i) : σ (M.θ x i) / σ (M.θ x i₀) = M.θ x' i / M.θ x' i₀ :=
    (map_div₀ σ ..).symm.trans (eq i)
  ⟨fixes, .symm (.of_div_eq (σ.map_ne_zero_iff.2 ne) ratios)⟩
namespace Cover
variable (Λ : M.Cover)
theorem eq_of_value_eq {π π'} (ne : M.θ x i₀ ≠ 0) (mem : π ∈ Λ.twists) (mem' : π' ∈ Λ.twists)
    (eq : ∀ a, Λ.value i₀ x (π a) = Λ.value i₀ x (π' a)) : π = π' :=
  Λ.separated ne (O := ⊤) (M.isOffZeroLocus x)
    (ValuationSubring.valuation_top_eq_one_iff.2 (NeZero.ne _)) mem mem' (by simp [eq])
section Lifts
variable {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y] {p : Y → Pt}
theorem twist_eq_of_continuousAt {π : Y → Λ.twists} (hp : Continuous p)
    (lift : ∀ y, ∃ i₀, M.θ (p y) i₀ ≠ 0 ∧ ContinuousAt (fun z ↦ Λ.value i₀ (p z) ∘ (π z).1) y)
    (y y' : Y) : π y = π y' := by
  refine ((IsLocallyConstant.iff_eventually_eq π).2 fun y ↦ ?_).apply_eq_of_preconnectedSpace y y'
  obtain ⟨i₀, ne, continuous⟩ := lift y
  have near (ρ : Λ.twists) : ∀ᶠ z in 𝓝 y, π z = ρ → ρ = π y :=
    eventually_imp_distrib_right.2 fun often ↦ by
      have twisted : ContinuousAt (fun z ↦ Λ.value i₀ (p z) ∘ ρ.1) y :=
        continuousAt_pi.2 fun _ ↦ (Λ.continuousAt_value ne _).comp hp.continuousAt
      have same := tendsto_nhds_unique_of_frequently_eq twisted continuous
        (often.mono fun _ eq ↦ by rw [eq])
      exact Subtype.ext (Λ.eq_of_value_eq ne ρ.2 (π y).2 (congrFun same))
  exact (eventually_all.2 near).mono fun z serves ↦ serves _ rfl
theorem eq_value_of_dense {f : Y → Λ.Index → ℂ} (hp : Continuous p) (hf : Continuous f)
    (ne : ∀ z, M.θ (p z) i₀ ≠ 0)
    (dense : Dense (⋃ π : Λ.twists, {z | f z = Λ.value i₀ (p z) ∘ π.1}))
    {y} (start : f y = Λ.value i₀ (p y)) (z : Y) : f z = Λ.value i₀ (p z) := by
  have closed (π : Λ.twists) : IsClosed {z | f z = Λ.value i₀ (p z) ∘ π.1} :=
    isClosed_eq hf <| continuous_pi fun a ↦
      continuous_iff_continuousAt.2 fun z ↦ (Λ.continuousAt_value (ne z) _).comp hp.continuousAt
  choose π (twist : ∀ z, f z = Λ.value i₀ (p z) ∘ (π z).1) using
    fun z ↦ mem_iUnion.1 ((isClosed_iUnion_of_finite closed).closure_subset (dense z))
  have constant : π z = π y :=
    Λ.twist_eq_of_continuousAt hp (fun z ↦ ⟨i₀, ne z, funext twist ▸ hf.continuousAt⟩) z y
  have trivial : (π y).1 = id :=
    Λ.eq_of_value_eq (ne y) (π y).2 Λ.id_mem (congrFun ((twist y).symm.trans start))
  rw [twist z, constant, trivial, Function.comp_id]
end Lifts
theorem exists_twist_value_smul (γ : M.Γ) :
    ∃ π : Λ.twists, ∀ i₀ x a, Λ.value i₀ (γ • x) a = Λ.value i₀ x (π.1 a) := by
  have acts (x) : ∃ π : Λ.twists, ∀ i₀, Λ.value i₀ (γ • x) = Λ.value i₀ x ∘ π.1 := by
    simpa [funext_iff] using Λ.exists_map_value ((isConjugate_refl x).smul γ).symm
  choose π twist using acts
  have := M.connected
  have constant : ∀ x x', π x = π x' := Λ.twist_eq_of_continuousAt continuous_id' fun x ↦ by
    obtain ⟨i₀, ne⟩ := Function.ne_iff.1 (M.ne_zero x)
    have moved : ContinuousAt (fun y ↦ Λ.value i₀ (γ • y)) x := continuousAt_pi.2 fun a ↦
      (Λ.continuousAt_value (θ_smul_ne_zero ne γ) a).comp (continuous_const_smul γ).continuousAt
    exact ⟨i₀, ne, by simpa only [twist] using moved⟩
  exact ⟨π (Classical.arbitrary Pt), fun i₀ x ↦ constant x _ ▸ congrFun (twist x i₀)⟩
noncomputable def twist (γ : M.Γ) : Λ.twists := (Λ.exists_twist_value_smul γ).choose
theorem value_smul (γ : M.Γ) (i₀ x a) :
    Λ.value i₀ (γ • x) a = Λ.value i₀ x ((Λ.twist γ).1 a) :=
  (Λ.exists_twist_value_smul γ).choose_spec i₀ x a
theorem mem_group_iff (ne : M.θ x i₀ ≠ 0) :
    γ ∈ Λ.group ↔ ∀ a, Λ.value i₀ (γ • x) a = Λ.value i₀ x a := by
  refine ⟨fun keeps ↦ keeps i₀ x, fun keeps i y a ↦ ?_⟩
  have trivial : (Λ.twist γ).1 = id :=
    Λ.eq_of_value_eq ne (Λ.twist γ).2 Λ.id_mem (by simpa [value_smul] using keeps)
  simp [value_smul, trivial]
theorem isConjugate_of_valuation_sub_lt_one (h : M.IsConjugate σ x x') (ne : M.θ x' i₀ ≠ 0)
    {O : ValuationSubring ℂ} (off : IsOffZeroLocus M.boundary (M.θ x') O)
    (unit : O.valuation (Λ.N : ℕ) = 1)
    (close : ∀ a, O.valuation (σ (Λ.value i₀ x a) - Λ.value i₀ x' a) < 1) :
    Λ.IsConjugate σ x x' := by
  obtain ⟨π, mem, twist⟩ := Λ.exists_map_value h
  obtain rfl : π = id := Λ.separated ne off unit mem Λ.id_mem (by simpa [twist] using close)
  exact ⟨h, twist⟩
theorem isConjugate_of_map_value (h : M.IsConjugate σ x x') (ne : M.θ x' i₀ ≠ 0)
    (eq : ∀ a, σ (Λ.value i₀ x a) = Λ.value i₀ x' a) : Λ.IsConjugate σ x x' := by
  obtain ⟨π, mem, twist⟩ := Λ.exists_map_value h
  obtain rfl : π = id := Λ.eq_of_value_eq ne mem Λ.id_mem (by simpa [twist] using eq)
  exact ⟨h, twist⟩
variable {Λ}
theorem IsConjugate.symm (h : Λ.IsConjugate σ x x') : Λ.IsConjugate σ.symm x' x :=
  ⟨h.toIsConjugate.symm, fun i₀ a ↦ σ.symm_apply_eq.2 (h.map_value i₀ a).symm⟩
theorem IsConjugate.trans {σ' x''} (h : Λ.IsConjugate σ x x') (h' : Λ.IsConjugate σ' x' x'') :
    Λ.IsConjugate (σ.trans σ') x x'' :=
  ⟨h.toIsConjugate.trans h'.toIsConjugate, by simp [h.map_value, h'.map_value]⟩
theorem IsConjugate.smul (h : Λ.IsConjugate σ x x') (γ : M.Γ) : Λ.IsConjugate σ (γ • x) (γ • x') :=
  ⟨((h.toIsConjugate.smul γ).symm.smul γ).symm, by simp [value_smul, h.map_value]⟩
theorem IsConjugate.twist_eq_id (h : Λ.IsConjugate σ x x') {π} (mem : π ∈ Λ.twists)
    (twist : ∀ i₀ a, σ (Λ.value i₀ x a) = Λ.value i₀ x' (π a)) : π = id :=
  have ⟨_, ne⟩ := Function.ne_iff.1 (M.ne_zero x')
  Λ.eq_of_value_eq ne mem Λ.id_mem fun _ ↦ (twist ..).symm.trans (h.map_value ..)
theorem isConjugate_refl_smul (mem : γ ∈ Λ.group) (x : Pt) : Λ.IsConjugate (.refl ℂ) x (γ • x) :=
  ⟨(isConjugate_refl x).smul γ, fun i₀ a ↦ (mem i₀ x a).symm⟩
variable (Λ x) in
def galoisGroup : Subgroup M.Γ where
  carrier := {γ | ∃ σ, Λ.IsConjugate σ x (γ⁻¹ • x)}
  one_mem' := ⟨_, isConjugate_refl_smul (by simp) x⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ ↦ ⟨_, by simpa [mul_smul] using h'.trans (h.smul _)⟩
  inv_mem' {γ} := fun ⟨_, h⟩ ↦ ⟨_, by simpa using (h.smul γ).symm⟩
variable (Λ x x') in
theorem exists_mul_mem_galoisGroup :
    ∃ δ, ∀ σ γ, Λ.IsConjugate σ x (γ⁻¹ • x') → δ * γ ∈ Λ.galoisGroup x := by
  by_cases! some : ∃ σ, ∃ δ : M.Γ, Λ.IsConjugate σ x (δ⁻¹ • x')
  · obtain ⟨σ', δ, h'⟩ := some
    refine ⟨δ⁻¹, fun σ γ h ↦ ⟨_, h.trans (σ' := σ'.symm) ?_⟩⟩
    simpa [mul_smul] using h'.symm.smul (γ⁻¹ * δ)
  · exact ⟨1, fun σ γ h ↦ (some σ γ h).elim⟩
end Cover
theorem HasEquationsOfSize.mono {b'} (h : M.HasEquationsOfSize b) (le : b ≤ b') :
    M.HasEquationsOfSize b' where
  card_le := h.card_le.trans le
  ζ_mem_smallPolyRoots := Size.smallPolyRoots_mono le subset_rfl h.ζ_mem_smallPolyRoots
  isSmallConstructible := h.isSmallConstructible.mono le
theorem HasEquationsOfSize.pos (h : M.HasEquationsOfSize b) : 0 < b :=
  have ⟨i, _⟩ := Function.ne_iff.1 (M.ne_zero M.connected.toNonempty.some)
  (Fintype.card_pos_iff.2 ⟨i⟩).trans_le h.card_le
theorem HasEquationsOfSize.card_pair_le (h : M.HasEquationsOfSize b) :
    Fintype.card (Bool × Option M.κ) ≤ 2 * (b + 1) := by
  simpa using h.card_le
variable {Level : ∀ (r : ℕ) [NeZero r], (ℂ ≃+* ℂ) → Pt → Pt → Prop}
variable (M Level) in
def HasLevelCovers (b : ℕ) : Prop := ∀ j : ℕ, ∃ Λ : M.Cover,
  Λ.size ≤ (2 * 2 ^ j) ^ b ∧ (Λ.N : ℕ) ≤ 2 ^ b ∧
    ∀ ⦃σ x x'⦄, Λ.IsConjugate σ x x' → Level (2 ^ j) σ x x'
theorem HasLevelCovers.mono {b b' : ℕ} (h : M.HasLevelCovers Level b) (le : b ≤ b') :
    M.HasLevelCovers Level b' := fun j => by
  grw [← le]
  exact h j
theorem HasLevelCovers.imp {Level'} (h : M.HasLevelCovers Level b)
    (level : ∀ r [NeZero r] σ x x', M.IsConjugate σ x x' → Level r σ x x' → Level' r σ x x') :
    M.HasLevelCovers Level' b := fun j => (h j).imp fun _ ⟨size, N_le, given⟩ =>
  ⟨size, N_le, fun _ _ _ conjugate => level _ _ _ _ conjugate.1 (given conjugate)⟩
end UniformizedModel
end

-- Lib.Theta.NullCone.Uniformization
section
open Filter SiegelSpace Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
  (large : largeThetaLevel (Fintype.card ι) ∣ M)
include large
theorem SiegelSpace.exists_analyticAt_local_leftInverse (τ₀ : SiegelSpace ι) :
    ∃ ψ : (ThetaChar ι M → ℂ) → Sym2 ι → ℂ,
      (∀ w, Proportional (τ₀.thetaNull M) w → AnalyticAt ℂ ψ w) ∧
        ∀ᶠ τ in 𝓝 τ₀, ∀ v, Proportional (τ.thetaNull M) v → ψ v = τ.coord := by
  obtain ⟨ψ, -, analytic, inverse⟩ :=
    (τ₀.isProjectiveImmersionAt_thetaNull
      (four_dvd_of_largeThetaLevel_dvd large)).exists_analyticAt_local_leftInverse
  refine ⟨ψ, by simpa only [invFun_coord] using analytic, ?_⟩
  simpa only [invFun_coord] using isOpenEmbedding_coord.continuous.continuousAt.eventually inverse
theorem isUniformization_thetaNull :
    IsUniformization (thetaNullStabilizer ι M) fun τ : SiegelSpace ι => τ.thetaNull M := by
  have dvd := four_dvd_of_largeThetaLevel_dvd large
  have : ContinuousConstSMul (thetaNullStabilizer ι M) (SiegelSpace ι) :=
    ⟨(continuous_const_smul ·.1)⟩
  refine .of_isSemiproperAt (isModularImmersion_thetaNull dvd).continuous (fun τ => ?proper)
    (fun τ => ?injective) (fun τ τ' => ?fibres) fun τ γ fixes => ?free
  case proper =>
    have boundary := isBoundary_thetaNull (ι := ι) dvd
    exact boundary.isSemiproperAt _ (boundary.isOffZeroLocus τ trivial)
  case injective =>
    obtain ⟨ψ, -, inverse⟩ := τ.exists_analyticAt_local_leftInverse large
    filter_upwards [inverse.prod_mk inverse] with p ⟨first, second⟩ same
    exact isOpenEmbedding_coord.injective ((first _ same).symm.trans (second _ .rfl))
  case fibres => simpa [eq_comm (a := τ')] using proportional_thetaNull_iff large
  case free =>
    have isometry := τ.polarizationForm_smul γ.1
    rw [show γ.1 • τ = τ from fixes] at isometry
    exact Subtype.ext <| Subtype.ext <| τ.posDef_polarizationForm.eq_one_of_isometry_of_map_eq_one
      (three_le_two_mul_of_largeThetaLevel_dvd large) γ.2.1 isometry
theorem UniversalCover.exists_proportional_thetaNull {σ : Type} [Fintype σ]
    {p : UniversalCover σ} {y : p.Y → ThetaChar ι M → ℂ} (hy : p.Holomorphic y)
    (cone : ∀ x, y x ∈ thetaNullCone ι M) :
    ∃ τ : p.Y → SiegelSpace ι, p.Holomorphic (fun x => (τ x).coord) ∧
      ∀ x, Proportional (y x) ((τ x).thetaNull M) := by
  obtain ⟨τ₀, -, start⟩ := cone (Classical.arbitrary p.Y)
  obtain ⟨τ, -, -, -, above : ∀ x, Proportional ((τ x).thetaNull M) (y x)⟩ :=
    (isUniformization_thetaNull large).exists_equivariant_lift (H := (⊥ : Subgroup (deck p)))
      hy.continuous (invariant := by simp [Subsingleton.eq_one]) cone start
  refine ⟨τ, fun x => ?_, fun x => (above x).symm⟩
  obtain ⟨ψ, hψ, inverse⟩ := (τ x).exists_analyticAt_local_leftInverse large
  have near : ψ ∘ y =ᶠ[𝓝 x] fun x => (τ x).coord :=
    ((τ.continuousAt x).eventually inverse).mono fun x recovers => recovers _ (above x)
  exact ((hψ _ (above x)).comp_of_eq (hy x) (by simp)).congr (p.comp_sheet_congr near)
end
end
