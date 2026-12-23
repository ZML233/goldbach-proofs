import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M026
import Conjectures.Erdos.MerelAllDimensions.M047
import Conjectures.Erdos.MerelAllDimensions.M071

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Theta.Series
section
open Complex Matrix
open scoped Real
noncomputable section
variable {ι : Type} [Fintype ι]
open MvPolynomial (X)
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable (τ : SiegelSpace ι)
theorem SiegelSpace.norm_thetaTerm (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (n : ι → ℤ) :
    ‖τ.thetaTerm x z n‖ = Real.exp (-π *
      ((Int.cast ∘ n + x ∘ .inl) ⬝ᵥ τ.imPart *ᵥ (Int.cast ∘ n + x ∘ .inl) +
        2 * ((Int.cast ∘ n + x ∘ .inl) ⬝ᵥ im ∘ z))) := by
  simp [thetaTerm, norm_exp, dotProduct, mulVec, imPart]
@[simp] abbrev SiegelSpace.weightedTerm (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (n : ι → ℤ) : ℂ :=
  P.eval (fun j => (n j + x (.inl j) : ℂ)) * τ.thetaTerm x z n
omit τ in
theorem SiegelSpace.exists_summable_majorant_of_le_imPart (P : MvPolynomial ι ℂ) {s : ℝ} (hs : 0 < s)
    (R : ℝ) : ∃ b : (ι → ℤ) → ℝ, Summable b ∧ ∀ (τ : SiegelSpace ι) x z,
      (∀ v, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ τ.imPart *ᵥ v) → ‖(x, z)‖ ≤ R →
        ∀ n, ‖τ.weightedTerm P x z n‖ ≤ b n := by
  obtain ⟨K, hK, eval_le⟩ := (P.isBigO_eval le_rfl fun ξ ↦ ξ).exists_pos
  set d := P.totalDegree
  obtain ⟨b, hb, -, le_b⟩ :=
    Real.exists_summable_gaussian_translate_le (ι := ι) hs (d + 2 * π * R) R
  refine ⟨(K * b ·), hb.mul_left K, fun τ x z hτ near n => ?_⟩
  obtain ⟨hx, hz⟩ : ‖x‖ ≤ R ∧ ‖z‖ ≤ R := max_le_iff.1 near
  let u : ι → ℝ := Int.cast ∘ n + x ∘ .inl
  let N := ∑ j, |u j|
  have norm_le : ‖u‖ ≤ N := pi_norm_le_sum u
  have poly_le : ‖P.eval fun j => (n j + x (.inl j) : ℂ)‖ ≤ K * Real.exp (d * N) := by
    grw [Asymptotics.isBigOWith_top.1 eval_le, Real.norm_of_nonneg (by positivity),
      Real.exp_nat_mul, ← norm_le, ← Real.add_one_le_exp ‖u‖, add_comm 1]
    simp [Pi.norm_def, u, ← nnNorm_real]
  have linear_le : |u ⬝ᵥ im ∘ z| ≤ N * R := by
    grw [dotProduct, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
    gcongr with j
    grw [abs_mul, Function.comp_apply, abs_im_le_norm, norm_le_pi_norm z, hz]
  have term_le : ‖τ.thetaTerm x z n‖ ≤ Real.exp (2 * π * R * N) * τ.imPart.gaussian u := by
    rw [norm_thetaTerm, Matrix.gaussian, ← Real.exp_add, Real.exp_le_exp]
    linear_combination 2 * π * neg_le_of_abs_le linear_le
  have shift : ‖x ∘ .inl‖ ≤ R := (pi_norm_comp_le x _).trans hx
  calc _ ≤ K * Real.exp (d * N) * (Real.exp (2 * π * R * N) * τ.imPart.gaussian u) :=
        norm_mul_le_of_le poly_le term_le
    _ = K * (Real.exp ((d + 2 * π * R) * N) * τ.imPart.gaussian u) := by
        simp only [add_mul, Real.exp_add, mul_assoc]
    _ ≤ K * b n := by simpa [N, u, hK, add_comm, Pi.add_def] using le_b hτ n _ shift
omit τ in
theorem SiegelSpace.exists_summable_majorant_thetaTerm (P : MvPolynomial ι ℂ) {A : Type} [TopologicalSpace A]
    {τ : A → SiegelSpace ι} {x : A → ι ⊕ ι → ℝ} {z : A → ι → ℂ} {a : A}
    (hτ : ContinuousAt τ a) (hx : ContinuousAt x a) (hz : ContinuousAt z a) :
    ∃ b : (ι → ℤ) → ℝ, Summable b ∧
      ∀ᶠ e in nhds a, ∀ n, ‖(τ e).weightedTerm P (x e) (z e) n‖ ≤ b n := by
  obtain ⟨s, hs, le_imPart⟩ := (τ a).exists_eventually_le_imPart
  obtain ⟨R, bounded⟩ := (hx.prodMk hz).norm.isBoundedUnder_le.eventually_le
  obtain ⟨b, hb, le_b⟩ := exists_summable_majorant_of_le_imPart P hs R
  exact ⟨b, hb, (hτ.eventually le_imPart).mp (bounded.mono fun e near hτ => le_b _ _ _ hτ near)⟩
theorem SiegelSpace.summable_eval_mul_thetaTerm (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) :
    Summable fun n => τ.weightedTerm P x z n := by
  obtain ⟨b, hb, near⟩ := exists_summable_majorant_thetaTerm P (a := τ)
    continuousAt_id continuousAt_const continuousAt_const
  exact hb.of_norm_bounded near.self_of_nhds
def SiegelSpace.weightedTheta : MvPolynomial ι ℂ →ₗ[ℂ] (ι ⊕ ι → ℝ) → (ι → ℂ) → ℂ where
  toFun P x z := ∑' n, τ.weightedTerm P x z n
  map_add' P Q := funext₂ fun x z => by
    simp [add_mul, Summable.tsum_add, summable_eval_mul_thetaTerm]
  map_smul' a P := funext₂ fun x z => by simp [tsum_mul_left, mul_assoc]
theorem SiegelSpace.summable_thetaTerm (x : ι ⊕ ι → ℝ) (z : ι → ℂ) : Summable (τ.thetaTerm x z) := by
  simpa using τ.summable_eval_mul_thetaTerm 1 x z
@[simp] theorem SiegelSpace.weightedTheta_one (x : ι ⊕ ι → ℝ) (z : ι → ℂ) :
    τ.weightedTheta 1 x z = τ.theta x z := by
  simp [weightedTheta, theta]
theorem SiegelSpace.continuous_theta_comp {A : Type} [TopologicalSpace A] {τ : A → SiegelSpace ι}
    {x : A → ι ⊕ ι → ℝ} (hτ : Continuous τ) (hx : Continuous x) :
    Continuous fun a => (τ a).theta (x a) 0 := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨b, hb, near⟩ := exists_summable_majorant_thetaTerm 1 (z := fun _ => 0) (a := a)
    hτ.continuousAt hx.continuousAt continuousAt_const
  refine tendsto_tsum_of_dominated_convergence hb (fun n => Continuous.tendsto ?_ a)
    (by simpa using near)
  simp only [thetaTerm]
  fun_prop
open scoped FourierTransform in
theorem SiegelSpace.theta_elim_eq_mul_tsum (a b : ι → ℝ) : τ.theta (a ⊕ᵥ b) 0 =
    𝐞 (a ⬝ᵥ b / 2) * ∑' n : ι → ℤ, τ.thetaTerm (a ⊕ᵥ 0) 0 n * 𝐞 (∑ i, n i * b i) := by
  rw [theta, ← tsum_mul_left]
  congr! 2 with n
  simp [thetaTerm, Real.fourierChar_apply, ← exp_add, dotProduct, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring_nf
theorem Even.neg_one_zpow_nsmul_dotProduct {N : ℕ} (even : Even N) (m : ι ⊕ ι → ℤ) :
    (-1 : ℂ) ^ ((N • m) ∘ .inl ⬝ᵥ (N • m) ∘ .inr) = 1 :=
  Even.neg_one_zpow (Finset.even_sum _ fun j _ => by simp [parity_simps, even])
section
variable [DecidableEq ι]
def symplecticPhase (x y : ι ⊕ ι → ℝ) : ℂ :=
  exp (π * I * bilinForm (-J ι ℤ) x y)
theorem SiegelSpace.theta_add_intCast (x : ι ⊕ ι → ℝ) (l : ι ⊕ ι → ℤ) (z : ι → ℂ) :
    τ.theta (x + Int.cast ∘ l) z =
      (-1) ^ (l ∘ .inl ⬝ᵥ l ∘ .inr) * symplecticPhase x (Int.cast ∘ l) * τ.theta x z := by
  rw [theta, theta, ← (Equiv.addRight (l ∘ .inl)).tsum_eq (τ.thetaTerm x z), ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have index (j) : (n j + (x + Int.cast ∘ l : ι ⊕ ι → ℝ) (.inl j) : ℂ) =
      (n + l ∘ .inl : ι → ℤ) j + x (.inl j) := by
    simp [add_assoc, add_comm (x (.inl j) : ℂ)]
  simp only [thetaTerm, symplecticPhase, Equiv.coe_addRight, index, ← exp_pi_mul_I, ← exp_int_mul,
    ← exp_add]
  refine exp_eq_exp_iff_exists_int.2 ⟨n ⬝ᵥ l ∘ .inr, ?_⟩
  simp only [bilinForm_neg_J, dotProduct, Int.cast_sum, ofReal_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  ring
def SiegelSpace.unitaryFactor (x : ι ⊕ ι → ℝ) : ℂ := exp (π * I * (ofReal ∘ x ∘ .inl ⬝ᵥ τ.periodMap x))
def SiegelSpace.unitaryTheta (c x : ι ⊕ ι → ℝ) : ℂ := τ.theta c (τ.periodMap x) * τ.unitaryFactor x
@[simp] theorem symplecticPhase_ne_zero (x y : ι ⊕ ι → ℝ) : symplecticPhase x y ≠ 0 :=
  exp_ne_zero _
theorem SiegelSpace.unitaryFactor_ne_zero (x : ι ⊕ ι → ℝ) : τ.unitaryFactor x ≠ 0 := exp_ne_zero _
theorem SiegelSpace.unitaryTheta_eq_symplecticPhase_mul_theta (c x : ι ⊕ ι → ℝ) :
    τ.unitaryTheta c x = symplecticPhase c x * τ.theta (c + x) 0 := by
  simp only [unitaryTheta, theta, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  let u (j : ι) : ℂ := n j + c (.inl j)
  let a : ι → ℂ := ofReal ∘ x ∘ .inl
  have point_eq : (fun j => (n j + (c + x) (.inl j) : ℂ)) = u + a := by
    ext j
    simp [u, a, add_assoc]
  simp only [thetaTerm, point_eq, unitaryFactor, symplecticPhase, periodMap_apply, ← exp_add,
    mulVec_add, dotProduct_add, add_dotProduct, τ.isSymm.dotProduct_mulVec_comm (x := a) (y := u)]
  congr 1
  simp only [bilinForm_neg_J, dotProduct, ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [u, a]
  ring
end
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
private theorem SiegelSpace.analyticAt_and_hasSum_fderiv (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ)
    {τ : E → SiegelSpace ι} {z : E → ι → ℂ} {s : Set E} {e : E} (hs : s ∈ nhds e)
    (hτ : DifferentiableOn ℂ (fun e => (τ e).coord) s) (hz : DifferentiableOn ℂ z s) :
    let F (n e) := (τ e).weightedTerm P x (z e) n
    AnalyticAt ℂ (∑' n, F n ·) e ∧
      ∀ v, HasSum (fun n => fderiv ℂ (F n) e v) (fderiv ℂ (∑' n, F n ·) e v) := by
  intro F
  have continuous : ContinuousAt τ e :=
    isOpenEmbedding_coord.isInducing.continuousAt_iff.2 (hτ.continuousOn.continuousAt hs)
  obtain ⟨b, summable, near : ∀ᶠ e in nhds e, ∀ n, ‖F n e‖ ≤ b n⟩ :=
    exists_summable_majorant_thetaTerm P continuous continuousAt_const
      (hz.continuousOn.continuousAt hs)
  have entries (j k) : DifferentiableOn ℂ (fun e => (τ e).val j k) s :=
    differentiableOn_pi.1 hτ s(j, k)
  have holomorphic (n) : DifferentiableOn ℂ (F n) s := by
    simp only [F, weightedTerm, thetaTerm, dotProduct, mulVec]
    fun_prop
  refine SeveralVariables.analyticAt_tsum (b := fun _ => ∑' n, b n) (Filter.inter_mem hs near)
    (fun n => (holomorphic n).mono Set.inter_subset_left) continuousOn_const fun e ⟨_, le⟩ S => ?_
  exact (S.sum_le_sum fun n _ => le n).trans
    (summable.sum_le_tsum S fun n _ => (norm_nonneg _).trans (le n))
theorem SiegelSpace.differentiableOn_weightedTheta (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ)
    {τ : E → SiegelSpace ι} {z : E → ι → ℂ} {s : Set E} (hs : IsOpen s)
    (hτ : DifferentiableOn ℂ (fun e => (τ e).coord) s) (hz : DifferentiableOn ℂ z s) :
    DifferentiableOn ℂ (fun e => (τ e).weightedTheta P x (z e)) s := fun _ he =>
  (analyticAt_and_hasSum_fderiv P x (hs.mem_nhds he) hτ hz).1.differentiableWithinAt
theorem SiegelSpace.differentiable_theta (x : ι ⊕ ι → ℝ) : Differentiable ℂ (τ.theta x) := by
  simpa [differentiableOn_univ] using! differentiableOn_weightedTheta 1 x isOpen_univ
    (differentiableOn_const τ.coord) differentiableOn_id
variable [DecidableEq ι]
theorem SiegelSpace.hasDerivAt_weightedTheta (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (B : Sym2 ι → ℂ)
    (w : ι → ℂ) :
    let Q := (π * I) • ∑ j, X j * ∑ k, B s(j, k) • X k + (2 * π * I) • ∑ j, w j • X j
    HasDerivAt (fun t : ℂ => (coord.invFun (τ.coord + t • B)).weightedTheta P x (z + t • w))
      (τ.weightedTheta (Q * P) x z) 0 := by
  have near : ∀ᶠ t : ℂ in nhds 0, τ.coord + t • B ∈ Set.range coord :=
    ContinuousAt.eventually_mem (by fun_prop) (isOpen_range_coord.mem_nhds (by simp))
  let u (n : ι → ℤ) (j : ι) : ℂ := n j + x (.inl j)
  let slope (n) := π * I * (u n ⬝ᵥ ofSym2 B *ᵥ u n) + 2 * π * I * (u n ⬝ᵥ w)
  have line (n) :
      (fun t : ℂ => (coord.invFun (τ.coord + t • B)).thetaTerm x (z + t • w) n) =ᶠ[nhds 0]
        fun t => τ.thetaTerm x z n * exp (t * slope n) := by
    filter_upwards [near] with t ht
    have entries : (coord.invFun (τ.coord + t • B)).val = τ.val + t • ofSym2 B :=
      congrArg ofSym2 (Function.invFun_eq ht)
    simp only [thetaTerm, entries, slope, u, ← exp_add, add_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    ring_nf
  obtain ⟨analytic, termwise⟩ := analyticAt_and_hasSum_fderiv P x
    (z := fun t => z + t • w) near (.congr (by fun_prop) fun _ => Function.invFun_eq) (by fun_prop)
  refine analytic.differentiableAt.hasDerivAt.congr_deriv ((termwise 1).tsum_eq.symm.trans ?_)
  refine tsum_congr fun n => ?_
  simp [(line n).deriv_eq, slope, u, dotProduct, mulVec, mul_comm (w _)]
  ring
theorem SiegelSpace.hasDerivAt_weightedTheta_line (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (j : ι) :
    HasDerivAt (fun t : ℂ => τ.weightedTheta P x (z + t • Pi.single j 1))
      (2 * π * I * τ.weightedTheta (X j * P) x z) 0 := by
  simpa [Pi.single_apply] using τ.hasDerivAt_weightedTheta P x z 0 (Pi.single j 1)
theorem SiegelSpace.fderiv_theta (x : ι ⊕ ι → ℝ) (z : ι → ℂ) (j : ι) :
    fderiv ℂ (τ.theta x) z (Pi.single j 1) = 2 * π * I * τ.weightedTheta (X j) x z :=
  ((τ.differentiable_theta x z).hasFDerivAt.hasLineDerivAt _).unique
    (by simpa [HasLineDerivAt] using τ.hasDerivAt_weightedTheta_line 1 x z j)
theorem SiegelSpace.analyticAt_weightedTheta (P : MvPolynomial ι ℂ) (x : ι ⊕ ι → ℝ) (z : ι → ℂ) :
    AnalyticAt ℂ (fun s => (coord.invFun s).weightedTheta P x z) τ.coord :=
  (analyticAt_and_hasSum_fderiv P x (isOpen_range_coord.mem_nhds ⟨τ, rfl⟩)
    (differentiableOn_id.congr fun _ => Function.invFun_eq) (differentiableOn_const z)).1
end
end
end

-- Lib.Theta.Identities.Level
alias Up0702_one_zpow := one_zpow
section
open Complex Matrix
open scoped Real
noncomputable section
variable {ι : Type}
theorem ZMod.exists_eq_add_nsmul_of_intCast_comp_eq {κ : Type} {N : ℕ} {y y' : κ → ℤ}
    (congr : (Int.cast ∘ y : κ → ZMod N) = Int.cast ∘ y') : ∃ l : κ → ℤ, y' = y + N • l := by
  choose l hl using fun s => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).1 (congrFun congr s)
  exact ⟨l, funext fun s => by simpa using eq_add_of_sub_eq' (hl s)⟩
theorem thetaRootOfUnity_zpow_pow {M : ℕ} [NeZero M] (r : ℤ) :
    (thetaRootOfUnity M ^ r) ^ (2 * M ^ 2) = 1 := by
  rw [← zpow_natCast, zpow_comm, isPrimitiveRoot_thetaRootOfUnity.zpow_eq_one, Up0702_one_zpow]
theorem exists_pow_eq_symplecticPhase [Fintype ι] [DecidableEq ι] {M : ℕ} [NeZero M]
    {x y : ι ⊕ ι → ℝ} (l m : ι ⊕ ι → ℤ) (hx : x = (l · / M : _ → ℝ))
    (hy : y = (m · / M : _ → ℝ)) :
    ∃ k : ℕ, thetaRootOfUnity M ^ k = symplecticPhase x y := by
  have root : symplecticPhase x y ^ (2 * M ^ 2) = 1 := by
    have M_ne := NeZero.ne M
    rw [symplecticPhase, ← exp_nat_mul, exp_eq_one_iff]
    use bilinForm (-J ι ℤ) l m
    simp [hx, hy, ↓bilinForm_neg_J, dotProduct, div_mul_div_comm, ← Finset.sum_div, field]
  exact (isPrimitiveRoot_thetaRootOfUnity.eq_pow_of_pow_eq_one root).imp fun _ => And.right
namespace ThetaChar
variable {M N : ℕ}
theorem parity_raiseLevel [NeZero M] (dvd : 2 * N ∣ M) (c : ThetaChar ι N) :
    (c.raiseLevel M).parity = 0 := by
  funext s
  have even : 2 ∣ M / N := Nat.dvd_div_of_mul_dvd (by rwa [mul_comm])
  exact (ZMod.cast_natCast (dvd_of_mul_right_dvd dvd) _).trans
    ((ZMod.natCast_eq_zero_iff _ _).2 (even.mul_left _))
theorem parity_raiseLevel_add [NeZero M] (dvd : 2 * N ∣ M) (c : ThetaChar ι N) (l : ι ⊕ ι → ℤ) :
    (c.raiseLevel M + Int.cast ∘ l).parity = Int.cast ∘ l := funext fun s => by
  simpa [parity, dvd_of_mul_right_dvd dvd] using congrFun (c.parity_raiseLevel dvd) s
theorem exists_toReal_eq_div [NeZero M] (c : ThetaChar ι M) :
    ∃ l : ι ⊕ ι → ℤ, Int.cast ∘ l = c ∧ c.toReal = (l · / M : _ → ℝ) :=
  ⟨fun s => (c s).val, funext (by simp), rfl⟩
theorem stdAddChar_apply [NeZero M] (c : ThetaChar ι M) (s) :
    ZMod.stdAddChar (c s) = exp (2 * π * I * c.toReal s) := by
  simp [ZMod.stdAddChar_apply, ZMod.toCircle_apply, toReal, mul_div_assoc, -ZMod.natCast_val]
theorem stdAddChar_raiseLevel_two [NeZero M] (even : Even M) {η : ThetaChar ι 2} {s} {n : ℤ}
    (eq : η s = n) : ZMod.stdAddChar (η.raiseLevel M s) = (-1 : ℂ) ^ n := by
  rw [stdAddChar_apply, toReal_raiseLevel even.two_dvd, ← stdAddChar_apply, eq,
    ZMod.stdAddChar_coe, ← exp_pi_mul_I, ← exp_int_mul]
  ring_nf
theorem toReal_zero : (0 : ThetaChar ι M).toReal = 0 := by
  ext s
  simp [toReal]
end ThetaChar
namespace SiegelSpace
variable [Fintype ι] (τ : SiegelSpace ι) {M N : ℕ}
theorem thetaNull_raiseLevel [NeZero M] (h : N ∣ M) (c : ThetaChar ι N) :
    τ.thetaNull M (c.raiseLevel M) = τ.thetaNull N c := by
  simp only [thetaNull, ThetaChar.toReal_raiseLevel h]
theorem theta_intCast_div_congr [NeZero M] {c c' : ι ⊕ ι → ℤ}
    (congr : (Int.cast ∘ c : _ → ZMod (2 * M ^ 2)) = Int.cast ∘ c') :
    τ.theta (c · / M) = τ.theta (c' · / M) := by
  classical
  obtain ⟨w, rfl⟩ := ZMod.exists_eq_add_nsmul_of_intCast_comp_eq congr
  have M_ne := NeZero.ne M
  have phase : symplecticPhase (c · / M) (Int.cast ∘ ((2 * M) • w)) = 1 := by
    refine exp_eq_one_iff.2 ⟨bilinForm (-J ι ℤ) c w, ?_⟩
    simp [↓bilinForm_neg_J, dotProduct, div_mul_eq_mul_div, ← Finset.sum_div, mul_left_comm,
      ← Finset.mul_sum, field]
  ext z
  calc _ = τ.theta ((c · / M : _ → ℝ) + Int.cast ∘ ((2 * M) • w)) z := by
        simp only [theta_add_intCast, (even_two_mul M).neg_one_zpow_nsmul_dotProduct, phase,
          one_mul]
    _ = _ := congrArg (τ.theta · z) (funext (by simp [field]))
end SiegelSpace
end
end

-- Lib.Theta.NullCone.FourierExpansion
alias Up0722_funext_iff := funext_iff
section
open Complex Matrix MvPolynomial Size
open scoped FourierTransform Real
noncomputable section
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι L : Type} {M : ℕ} [NeZero M]
def SiegelSpace.twistChar (k : ℕ) (l : ι ⊕ ι → ℤ) : ι ⊕ ι → ℤ := Sum.elim (l ∘ .inl) (k • l ∘ .inr)
@[simp] theorem SiegelSpace.twistChar_one (l : ι ⊕ ι → ℤ) : twistChar 1 l = l := by
  simp [twistChar]
theorem Size.mem_smallPolyValues_of_pow_eq_one {b : ℕ} (hb : 2 * M ^ 2 ≤ b) {a : ℂ}
    (root : a ^ (2 * M ^ 2) = 1) : a ∈ smallPolyValues b {(thetaRootOfUnity M)} := by
  obtain ⟨k, lt, rfl⟩ := isPrimitiveRoot_thetaRootOfUnity.eq_pow_of_pow_eq_one root
  exact smallPolyValues_mono (by omega) subset_rfl
    (pow_mem_smallPolyValues_mul (mem_smallPolyValues_self le_rfl rfl) k)
variable [Fintype ι]
theorem SiegelSpace.card_sym2_le {σ : GrowthScale} {s : ℕ} (hι : Fintype.card ι ≤ σ s) :
    Fintype.card (Sym2 ι) ≤ σ (s + 3) := by
  grw [Sym2.card, Nat.choose_le_pow]
  (focus (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega))
theorem SiegelSpace.thetaTerm_twistChar (τ : SiegelSpace ι) (k : ℕ) (l : ι ⊕ ι → ℤ) (n : ι → ℤ) :
    letI v := M • n + l ∘ .inl
    τ.thetaTerm (twistChar k l · / M) 0 n =
      ((thetaRootOfUnity M) ^ k) ^ ((2 • v - l ∘ .inl) ⬝ᵥ l ∘ .inr) *
        exp (π * I / M ^ 2 * ((↑) ∘ v ⬝ᵥ τ.val *ᵥ (↑) ∘ v)) := by
  have M_ne : (M : ℂ) ≠ 0 := NeZero.ne _
  set v := M • n + l ∘ .inl
  have index : (fun j ↦ (n j + (twistChar k l (.inl j) / M : ℝ) : ℂ)) = (M : ℂ)⁻¹ • (↑) ∘ v := by
    simp [v, twistChar, Up0722_funext_iff, field]
  simp only [thetaTerm, index, thetaRootOfUnity, ← exp_int_mul, ← exp_nat_mul, ← exp_add,
    mulVec_smul, dotProduct, Int.cast_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine congrArg exp (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [twistChar, v]
  field
variable (ι) in
abbrev SiegelSpace.FourierExponent : Type := {T : Matrix ι ι ℤ // T.PosSemidef}
variable [Fintype L]
theorem SiegelSpace.exists_finset_trace_le (B : ℕ) : ∃ S : Finset (FourierExponent ι),
    (∀ T, T ∈ S ↔ T.1.trace ≤ B) ∧ S.card ≤ (2 * B + 1) ^ Fintype.card (Sym2 ι) := by
  let entries (T : FourierExponent ι) : Sym2 ι → ℤ :=
    Sym2.lift ⟨T.1, fun j k ↦ (T.2.isHermitian.apply j k).symm⟩
  have injective : entries.Injective := fun _ _ eq ↦ Subtype.ext (congrArg ofSym2 eq)
  have diag_le (T : FourierExponent ι) (j) : T.1 j j ≤ T.1.trace :=
    Finset.single_le_sum (fun j _ ↦ T.2.diag_nonneg) (Finset.mem_univ j)
  obtain ⟨S, eq, card_le⟩ := injective.injOn.exists_finset_card_le_of_abs_le
    fun T (le : T ∈ {T : FourierExponent ι | T.1.trace ≤ B}) ↦
      Sym2.ind fun j k ↦ (T.2.abs_apply_le (diag_le T) j k).trans le
  exact ⟨S, Set.ext_iff.1 eq, card_le⟩
theorem SiegelSpace.abs_le_trace_gram (v : L → ι → ℤ) (i j) : |v i j| ≤ ((of v)ᵀ * of v).trace :=
  calc |v i j| ≤ v i j ^ 2 := by grw [← sq_abs, ← Int.le_self_sq]
    _ ≤ ∑ p : ι × L, v p.2 p.1 ^ 2 :=
      Finset.single_le_sum (fun p _ ↦ sq_nonneg (v p.2 p.1)) (Finset.mem_univ (j, i))
    _ = _ := by simp [trace, Matrix.mul_apply, Fintype.sum_prod_type, sq]
variable {F : SiegelSpace ι → ℂ} {a : FourierExponent ι → ℂ}
variable (M) in
def SiegelSpace.fourierMonomial (τ : SiegelSpace ι) (T : FourierExponent ι) : ℂ :=
  exp (π * I / M ^ 2 * (T.1.map Int.cast * τ.val).trace)
variable (M F a) in
def SiegelSpace.HasFourierSeries : Prop :=
  ∀ τ : SiegelSpace ι, HasSum (fun T ↦ a T * τ.fourierMonomial M T) (F τ)
theorem SiegelSpace.HasFourierSeries.eq_zero_iff (hF : HasFourierSeries M F a) : F = 0 ↔ a = 0 := by
  refine ⟨fun zero ↦ funext fun T ↦ ?_, fun zero ↦ funext fun τ ↦ (hF τ).unique (by simp [zero])⟩
  classical
  let τ : SiegelSpace ι := imDiagonal 1
  suffices ‖a T * τ.fourierMonomial M T‖ ≤ 0 by
    simpa [fourierMonomial] using norm_le_zero_iff.1 this
  refine TorusFourier.norm_le_of_hasSum (c := fun T ↦ a T * τ.fourierMonomial M T)
    (e := fun (T : FourierExponent ι) (p : ι × ι) ↦ T.1 p.1 p.2)
    (fun _ _ eq ↦ Subtype.ext (Matrix.ext fun j k ↦ congrFun eq (j, k))) (fun x ↦ ?_) T
  let X : Matrix ι ι ℂ := .of fun j k ↦ M ^ 2 * x (j, k)
  have im_eq : (τ.val + (X + Xᵀ)).map im = τ.imPart := by
    ext
    simp [X, imPart, sq]
  let τ' : SiegelSpace ι :=
    ⟨_, τ.isSymm.add (isSymm_add_transpose_self X), by simpa only [im_eq] using! τ.posDef_im⟩
  refine ⟨_, (hF τ').congr_fun fun ⟨T, hT⟩ ↦ ?_, by simp [zero]⟩
  have transpose : (T.map Int.cast * Xᵀ).trace = M ^ 2 * ∑ p : ι × ι, (T p.1 p.2 * x p : ℂ) := by
    simp [X, trace, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm]
  have symm : (T.map Int.cast * X).trace = (T.map Int.cast * Xᵀ).trace := by
    rw [← trace_transpose_mul, ← transpose_map, show Tᵀ = T from hT.isHermitian]
  simp only [fourierMonomial, mul_assoc, Real.fourierChar_apply, ← exp_add, τ', mul_add, trace_add,
    symm, transpose]
  congr 2
  push_cast
  field [NeZero.ne (M : ℂ)]
theorem SiegelSpace.exists_hasFourierSeries_prod (l : L → ι ⊕ ι → ℤ) (o : L → Option ι) :
    letI θ (k : ℕ) (τ : SiegelSpace ι) (i : L) : ℂ :=
      τ.weightedTheta ((o i).elim 1 (M • X ·)) (twistChar k (l i) · / M) 0
    ∃ a : FourierExponent ι → ℂ,
      (∀ {σ : GrowthScale} {s : ℕ}, Fintype.card ι ≤ σ s → Fintype.card L ≤ σ s → M ≤ σ s →
        ∀ T : FourierExponent ι, T.1.trace ≤ σ s → a T ∈ smallPolyValues (σ (s + 10)) {(thetaRootOfUnity M)}) ∧
      ∀ (φ : ℂ →+* ℂ) (k : ℕ), φ (thetaRootOfUnity M) = (thetaRootOfUnity M) ^ k →
        HasFourierSeries M (fun τ ↦ ∏ i, θ k τ i) (φ ∘ a) := by
  let v (n : L → ι → ℤ) (i) := M • n i + l i ∘ .inl
  let ω (n i) := (thetaRootOfUnity M) ^ ((2 • v n i - l i ∘ .inl) ⬝ᵥ l i ∘ .inr)
  let d (n i) : ℂ := ((o i).elim 1 (v n i) : ℤ) * ω n i
  let c (n) := ∏ i, d n i
  let gram (n) : FourierExponent ι := ⟨_, posSemidef_conjTranspose_mul_self (of (v n))⟩
  have injective : Function.Injective fun n ↦ (v n).uncurry :=
    fun n n' eq ↦ by simpa [v, Up0722_funext_iff, NeZero.ne M] using eq
  have abs_le (T) (n) (eq : n ∈ gram ⁻¹' {T}) (p : L × ι) : |v n p.1 p.2| ≤ T.1.trace.toNat :=
    eq ▸ (abs_le_trace_gram (v n) ..).trans (Int.self_le_toNat _)
  choose S (fibre : ∀ T, ↑(S T) = gram ⁻¹' {T})
    (card_le : ∀ T, (S T).card ≤ (2 * T.1.trace.toNat + 1) ^ Fintype.card (L × ι))
    using fun T ↦ injective.injOn.exists_finset_card_le_of_abs_le (abs_le T)
  refine ⟨fun T ↦ ∑ n ∈ S T, c n, fun {σ s} hι hL hM T low ↦ ?_, fun φ k hφ τ ↦ ?_⟩
  ·
    replace low : T.1.trace.toNat ≤ σ s := Int.toNat_le.2 low
    suffices ∀ n ∈ S T, c n ∈ smallPolyValues (σ (s + 9)) {(thetaRootOfUnity M)} from
      sum_mem_smallPolyValues ((card_le T).trans (by (focus (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; apply GrowthScale.le_two_pow_of_le; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) this
    intro n hn
    have entry_le (i j) : (v n i j).natAbs ≤ σ s := by
      grind [abs_le T n ((fibre T).le hn) (i, j)]
    have factor_le (i) : ((o i).elim 1 (v n i)).natAbs ≤ σ s := by
      cases o i <;> simp [entry_le, σ.one_le]
    have root_small (i) : ω n i ∈ smallPolyValues (σ (s + 5)) {(thetaRootOfUnity M)} :=
      mem_smallPolyValues_of_pow_eq_one (by (focus (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega))) (thetaRootOfUnity_zpow_pow _)
    (focus have := (c); have := (d); have := (factor_le); have := (root_small); open Size in ((try unfold smallPolysOver at *); (with_reducible apply prod_mem_smallPolyValues); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); (with_reducible apply intCast_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  ·
    have pairing (n) : ((gram n).1.map Int.cast * τ.val).trace =
        ∑ i, (↑) ∘ v n i ⬝ᵥ τ.val *ᵥ (↑) ∘ v n i := by
      let V := (of (v n)).map (Int.cast : ℤ → ℂ)
      have cast : (gram n).1.map Int.cast = Vᵀ * V := Matrix.map_mul (f := Int.castRingHom ℂ)
      rw [cast, Matrix.mul_assoc, trace_mul_comm]
      exact Finset.sum_congr rfl fun i _ ↦ (dotProduct_mulVec ..).symm
    let x (i s) : ℝ := twistChar k (l i) s / M
    have term (n i) : eval (fun j ↦ (n i j + x i (.inl j) : ℂ)) ((o i).elim 1 (M • X ·)) *
        τ.thetaTerm (x i) 0 (n i) =
          φ (d n i) * exp (π * I / M ^ 2 * ((↑) ∘ v n i ⬝ᵥ τ.val *ᵥ (↑) ∘ v n i)) := by
      rw [thetaTerm_twistChar, map_mul, map_intCast, map_zpow₀, hφ, mul_assoc]
      congr 1
      cases o i <;> simp [v, x, twistChar, mul_add, mul_div_cancel₀, NeZero.ne M]
    let f (n) := φ (c n) * τ.fourierMonomial M (gram n)
    have product : HasSum f (∏ i, τ.weightedTheta ((o i).elim 1 (M • X ·)) (x i) 0) := by
      refine (RCLike.hasSum_pi_prod fun i ↦
        (τ.summable_eval_mul_thetaTerm _ (x i) 0).hasSum).congr_fun fun n ↦ ?_
      simp only [f, c, term, fourierMonomial, pairing, Finset.prod_mul_distrib, Finset.mul_sum,
        exp_sum, map_prod]
    refine (product.tsum_fiberwise gram).congr_fun fun T ↦ ?_
    calc φ (∑ n ∈ S T, c n) * τ.fourierMonomial M T
        = ∑ n ∈ S T, φ (c n) * τ.fourierMonomial M T := by rw [map_sum, Finset.sum_mul]
      _ = ∑ n ∈ S T, f n :=
        Finset.sum_congr rfl fun n hn ↦ by rw [← show gram n = T from (fibre T).le hn]
      _ = ∑' n : gram ⁻¹' {T}, f n := by rw [← fibre, Finset.tsum_subtype']
theorem SiegelSpace.exists_linearMap_hasFourierSeries {κ : Type} [Fintype κ] (l : κ → ι ⊕ ι → ℤ)
    (o : κ → Option ι) :
    letI θ (k : ℕ) (τ : SiegelSpace ι) (c : κ) : ℂ :=
      τ.weightedTheta ((o c).elim 1 (M • X ·)) (twistChar k (l c) · / M) 0
    ∃ E : MvPolynomial κ ℂ →ₗ[ℂ] FourierExponent ι → ℂ,
      (∀ {σ : GrowthScale} {s : ℕ}, Fintype.card ι + Fintype.card κ + M ≤ σ s →
        ∀ Q ∈ smallPolysOver (σ s) {(thetaRootOfUnity M)} κ, ∀ T : FourierExponent ι, T.1.trace ≤ σ s →
          E Q T ∈ smallPolyValues (σ (s + 15)) {(thetaRootOfUnity M)}) ∧
      ∀ (φ : ℂ →+* ℂ) (k : ℕ), φ (thetaRootOfUnity M) = (thetaRootOfUnity M) ^ k → ∀ Q : MvPolynomial κ ℂ,
        HasFourierSeries M (fun τ ↦ eval (θ k τ) (Q.map φ)) (φ ∘ E Q) := by
  choose A A_small series using fun m : κ →₀ ℕ ↦
    exists_hasFourierSeries_prod (M := M) (L := Σ c, Fin (m c)) (l ·.1) (o ·.1)
  let E := (basisMonomials κ ℂ).constr ℂ A
  have value (Q T) : E Q T = ∑ m ∈ Q.support, Q.coeff m * A m T :=
    (congrFun (Module.Basis.constr_apply ..) T).trans (Finset.sum_apply ..)
  refine ⟨E, fun {σ s} data_le Q hQ T low ↦ ?_, fun φ k hφ Q τ ↦ ?_⟩
  ·
    have degree_le : Q.totalDegree ≤ σ s := totalDegree_le_of_mem_smallPolysOver hQ
    rw [value]
    refine sum_mem_smallPolyValues (s := s + 14)
      ((card_support_le_pow_of_totalDegree_le degree_le).trans (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; grind only [!Size.size_bounds_at_levels, !Size.dim_bounds_at_levels, !GrowthScale.dim_le_size])))) fun m hm ↦ ?_
    have factors : Fintype.card (Σ c, Fin (m c)) ≤ σ s := by
      simpa [Finsupp.sum_fintype] using (le_totalDegree hm).trans degree_le
    have coeff_small : Q.coeff m ∈ smallPolyValues (σ s) {(thetaRootOfUnity M)} := coeff_mem_smallPolyValues hQ m
    have term_small : A m T ∈ smallPolyValues (σ (s + 10)) {(thetaRootOfUnity M)} :=
      A_small m (by omega) factors (by omega) T low
    exact smallPolyValues_mono (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) subset_rfl
      (mul_mem_smallPolyValues_add coeff_small term_small)
  ·
    let θ (c) := τ.weightedTheta ((o c).elim 1 (M • X ·)) (twistChar k (l c) · / M) 0
    have product (m) : HasSum (fun T ↦ φ (A m T) * τ.fourierMonomial M T) (∏ c, θ c ^ m c) := by
      simpa [θ, Fintype.prod_sigma] using! series m φ k hφ τ
    simpa [θ, value, eval₂_eq', Finset.sum_mul, mul_assoc] using
      hasSum_sum fun m _ ↦ (product m).mul_left (φ (Q.coeff m))
theorem SiegelSpace.eval_map_theta_twistChar_eq_zero {σ : ℂ ≃+* ℂ} {k : ℕ} (hσ : σ.symm (thetaRootOfUnity M) = (thetaRootOfUnity M) ^ k)
    {κ : Type} [Fintype κ] (l : κ → ι ⊕ ι → ℤ) {P : MvPolynomial κ ℂ}
    (hP : ∀ τ : SiegelSpace ι, eval (fun c => τ.theta (l c · / M) 0) P = 0) (τ : SiegelSpace ι) :
    eval (fun c => σ (τ.theta (twistChar k (l c) · / M) 0)) P = 0 := by
  obtain ⟨E, -, series⟩ := exists_linearMap_hasFourierSeries (M := M) l fun _ ↦ none
  simp only [Option.elim_none, weightedTheta_one] at series
  have zero : E P = 0 := (series (.id ℂ) 1 (by simp) P).eq_zero_iff.1 (funext (by simpa using hP))
  have conjugate : eval (fun c => τ.theta (twistChar k (l c) · / M) 0) (P.map σ.symm) = 0 :=
    congrFun ((series σ.symm k hσ P).eq_zero_iff.2 (by simp [zero])) τ
  rw [eval_eq']
  simpa [eval₂_eq'] using congr(σ $conjugate)
end
end
end

-- Lib.Abelian.Torus.ComplexStructure
section
open Matrix
noncomputable section
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι)
theorem continuous_complexStructure : Continuous (complexStructure (ι := ι)) := by
  have hv := continuous_val (ι := ι)
  have hi := continuous_imPart (ι := ι)
  have continuous_re := hv.matrix_map Complex.continuous_re
  have continuous_inv : Continuous fun τ : SiegelSpace ι => τ.imPart⁻¹ :=
    continuous_imPart.matrix_inv fun τ => τ.posDef_im.det_pos.ne'
  rw [funext fun τ : SiegelSpace ι => τ.complexStructure_eq_fromBlocks rfl rfl]
  fun_prop
open Complex in
theorem isClosedEmbedding_complexStructure :
    Topology.IsClosedEmbedding (complexStructure (ι := ι)) where
  injective := complexStructure_injective
  eq_induced := by
    refine le_antisymm continuous_complexStructure.le_induced ?_
    let : TopologicalSpace (SiegelSpace ι) := .induced complexStructure inferInstance
    have induced : Continuous (complexStructure (ι := ι)) := continuous_induced_dom
    have inverse : Continuous fun τ : SiegelSpace ι => τ.realPeriodMatrix⁻¹ := by
      simp only [inv_realPeriodMatrix]
      fun_prop
    have parts : Continuous (realPeriodMatrix (ι := ι)) := by
      simpa using! inverse.matrix_inv fun τ => (isUnit_det_of_invertible _).ne_zero
    exact continuous_iff_le_induced.1 <| continuous_matrix fun a b =>
      equivRealProdCLM.symm.continuous.comp
        ((parts.matrix_elem (.inr a) (.inl b)).prodMk (parts.matrix_elem (.inl a) (.inl b)))
  isClosed_range := by
    have range_eq : Set.range complexStructure = {j | (J ι ℝ * j).PosSemidef} ∩ {j | j * j = -1} :=
      subset_antisymm (Set.range_subset_iff.2 fun τ =>
        ⟨τ.posDef_polarizationForm.posSemidef, τ.complexStructure_mul_self⟩)
        fun _ => And.elim exists_complexStructure_eq
    rw [range_eq]
    exact (isClosed_setOfPred_posSemidef.preimage
      (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))
instance : ContinuousConstSMul (symplecticGroup ι ℤ) (SiegelSpace ι) where
  continuous_const_smul γ := isClosedEmbedding_complexStructure.isInducing.continuous_iff.2 <|
    .congr ((continuous_const.mul continuous_complexStructure).mul continuous_const)
      fun τ => (τ.complexStructure_smul γ).symm
theorem inv_polarizationForm : τ.polarizationForm⁻¹ = τ.complexStructure * J ι ℝ :=
  inv_eq_right_inv <| by simp [polarizationForm, mul_assoc, ← mul_assoc τ.complexStructure,
    complexStructure_mul_self, J_squared]
theorem inv_polarizationForm_apply_self (i) :
    τ.polarizationForm⁻¹ i i = τ.polarizationForm i.swap i.swap := by
  rw [inv_polarizationForm]
  cases i <;> simp [polarizationForm, J, Matrix.mul_apply, Matrix.one_apply]
variable {τ} in
theorem abs_polarizationForm_apply_le {t : ℝ} (small : ∀ a b, |τ.complexStructure a b| ≤ t) (a b) :
    |τ.polarizationForm a b| ≤ t ∧ |τ.polarizationForm⁻¹ a b| ≤ t := by
  rw [inv_polarizationForm]
  cases a <;> cases b <;> simp [polarizationForm, Matrix.mul_apply, J, Matrix.one_apply, small]
end SiegelSpace
end
end

-- Lib.Abelian.Torus.Hom
section
open Matrix
noncomputable section
section
variable {κ κ₂ κ₃ : Type} [Fintype κ] [Fintype κ₂] [Fintype κ₃]
def IsComplexTorusHom (j : Matrix κ κ ℝ) (j₂ : Matrix κ₂ κ₂ ℝ) (φ : Matrix κ₂ κ ℤ) : Prop :=
  j₂ * φ.map (Int.cast : ℤ → ℝ) = φ.map (Int.cast : ℤ → ℝ) * j
structure IsRiemannForm [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) : Prop where
  transpose_eq : Eᵀ = -E
  posDef : (jᵀ * E.map (Int.cast : ℤ → ℝ)).PosDef
  mul_self : j * j = -1
theorem isRiemannForm_iff [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) :
    IsRiemannForm j E ↔
    (Eᵀ = -E) ∧
    ((jᵀ * E.map (Int.cast : ℤ → ℝ)).PosDef) ∧
    (j * j = -1) := by
  constructor
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
variable {j : Matrix κ κ ℝ} {j₂ : Matrix κ₂ κ₂ ℝ} {j₃ : Matrix κ₃ κ₃ ℝ} {φ φ' : Matrix κ₂ κ ℤ}
  {ψ : Matrix κ₃ κ₂ ℤ}
theorem isComplexTorusHom_one [DecidableEq κ] (j : Matrix κ κ ℝ) : IsComplexTorusHom j j 1 := by
  simp [IsComplexTorusHom]
theorem IsComplexTorusHom.neg_complexStructure (hφ : IsComplexTorusHom j j₂ φ) :
    IsComplexTorusHom (-j) (-j₂) φ := by
  simpa [IsComplexTorusHom] using hφ
theorem IsComplexTorusHom.eq_zero_of_antilinear [DecidableEq κ₂] (linear : IsComplexTorusHom j j₂ φ)
    (antilinear : IsComplexTorusHom j (-j₂) φ) (mul_self : j₂ * j₂ = -1) : φ = 0 := by
  have zero : j₂ * φ.map ((↑) : ℤ → ℝ) = 0 := by
    simpa [Matrix.neg_mul, eq_neg_iff_add_eq_zero, ← two_smul ℝ] using linear.trans antilinear.symm
  refine map_injective (Int.cast_injective (α := ℝ)) ?_
  simpa [← Matrix.mul_assoc, mul_self] using congr(j₂ * $zero)
theorem IsComplexTorusHom.mul (hψ : IsComplexTorusHom j₂ j₃ ψ) (hφ : IsComplexTorusHom j j₂ φ) :
    IsComplexTorusHom j j₃ (ψ * φ) := by
  rw [IsComplexTorusHom, map_mul_intCast, ← Matrix.mul_assoc, hψ, Matrix.mul_assoc,
    hφ, Matrix.mul_assoc]
theorem IsComplexTorusHom.add (hφ : IsComplexTorusHom j j₂ φ) (hφ' : IsComplexTorusHom j j₂ φ') :
    IsComplexTorusHom j j₂ (φ + φ') := by
  rw [IsComplexTorusHom, Matrix.map_add _ Int.cast_add, Matrix.mul_add, Matrix.add_mul, hφ, hφ']
theorem IsComplexTorusHom.sub (hφ : IsComplexTorusHom j j₂ φ) (hφ' : IsComplexTorusHom j j₂ φ') :
    IsComplexTorusHom j j₂ (φ - φ') := by
  rw [IsComplexTorusHom, Matrix.map_sub _ Int.cast_sub, Matrix.mul_sub, Matrix.sub_mul, hφ, hφ']
theorem IsComplexTorusHom.smul (hφ : IsComplexTorusHom j j₂ φ) (n : ℤ) :
    IsComplexTorusHom j j₂ (n • φ) := by
  rw [IsComplexTorusHom, Matrix.map_smul _ _ (by simp), Matrix.mul_smul, Matrix.smul_mul, hφ]
theorem IsComplexTorusHom.sum_smul {α : Type} [Fintype α] {φ : α → Matrix κ₂ κ ℤ}
    (hφ : ∀ a, IsComplexTorusHom j j₂ (φ a)) (n : α → ℤ) :
    IsComplexTorusHom j j₂ (∑ a, n a • φ a) :=
  Finset.sum_induction _ _ (fun _ _ ↦ .add) (by simp [IsComplexTorusHom]) fun a _ ↦ (hφ a).smul _
theorem IsComplexTorusHom.mulVec_eq_zero (hφ : IsComplexTorusHom j j₂ φ) {w : κ → ℝ}
    (hw : φ.map (↑) *ᵥ w = 0) :
    φ.map (↑) *ᵥ j *ᵥ w = 0 := by
  rw [mulVec_mulVec, ← hφ, ← mulVec_mulVec, hw, mulVec_zero]
theorem IsComplexTorusHom.of_mul_left (hψ : IsComplexTorusHom j₂ j₃ ψ)
    (injective : Function.Injective (ψ.map (Int.cast : ℤ → ℝ)).mulVec)
    (hψφ : IsComplexTorusHom j j₃ (ψ * φ)) : IsComplexTorusHom j j₂ φ := by
  apply mul_left_cancel_of_mulVec_injective injective
  rw [← Matrix.mul_assoc, ← hψ]
  simpa only [IsComplexTorusHom, map_mul_intCast, Matrix.mul_assoc] using hψφ
theorem IsComplexTorusHom.of_mul_eq_one [DecidableEq κ] {j₂ : Matrix κ κ ℝ} {φ ψ : Matrix κ κ ℤ}
    (hφ : IsComplexTorusHom j j₂ φ) (inverse : φ * ψ = 1) : IsComplexTorusHom j₂ j ψ :=
  hφ.of_mul_left (bijective_mulVec_map_intCast (isUnit_det_of_right_inverse inverse).ne_zero).1
    (by simp [inverse, isComplexTorusHom_one])
theorem IsComplexTorusHom.adjugate [DecidableEq κ] {j₂ : Matrix κ κ ℝ} {φ : Matrix κ κ ℤ}
    (hφ : IsComplexTorusHom j j₂ φ) (det_ne : φ.det ≠ 0) : IsComplexTorusHom j₂ j φ.adjugate := by
  apply hφ.of_mul_left (bijective_mulVec_map_intCast det_ne).injective
  rw [mul_adjugate]
  exact (isComplexTorusHom_one j₂).smul _
theorem Matrix.pullback_smul_adjugate_pullback [DecidableEq κ] (ψ E : Matrix κ κ ℤ) (c : ℤ) :
    (c • ψ.adjugate)ᵀ * (ψᵀ * E * ψ) * c • ψ.adjugate = (c * ψ.det).natAbs ^ 2 • E :=
  calc _ = (ψ * c • ψ.adjugate)ᵀ * E * (ψ * c • ψ.adjugate) := (pullback_mul ..).symm
    _ = (c * ψ.det) ^ 2 • E := by simp [mul_adjugate, smul_smul, sq, -zsmul_eq_mul, -zsmul_one]
    _ = _ := by rw [← Int.natAbs_sq, ← Nat.cast_pow, natCast_zsmul]
theorem exists_isComplexTorusHom_of_det_ne_zero [DecidableEq κ] (j : Matrix κ κ ℝ)
    {ψ : Matrix κ κ ℤ} (det_ne : ψ.det ≠ 0) : ∃ j₁, IsComplexTorusHom j₁ j ψ :=
  (isUnit_map_intCast ℝ det_ne).dvd
theorem IsComplexTorusHom.transpose (hφ : IsComplexTorusHom j j₂ φ) :
    IsComplexTorusHom (-j₂ᵀ) (-jᵀ) φᵀ := by
  rw [IsComplexTorusHom, transpose_map, Matrix.neg_mul, Matrix.mul_neg,
    ← transpose_mul, ← transpose_mul,
    hφ]
theorem IsComplexTorusHom.transpose_mul_map_transpose_mul_mul (hφ : IsComplexTorusHom j j₂ φ)
    (E : Matrix κ₂ κ₂ ℤ) :
    jᵀ * (φᵀ * E * φ).map Int.cast = (φ.map (Int.cast : ℤ → ℝ))ᵀ *
      (j₂ᵀ * E.map (Int.cast : ℤ → ℝ)) * φ.map (Int.cast : ℤ → ℝ) := by
  simp only [map_mul_intCast, transpose_map, ← Matrix.mul_assoc, ← transpose_mul]
  rw [hφ]
namespace IsRiemannForm
variable [DecidableEq κ] [DecidableEq κ₂] {E : Matrix κ κ ℤ} {E₂ : Matrix κ₂ κ₂ ℤ}
theorem det_ne_zero (hE : IsRiemannForm j E) : E.det ≠ 0 := fun zero ↦ by
  simpa [← Int.cast_det, zero] using hE.posDef.det_pos
theorem det_ne_zero_of_pullback {ψ : Matrix κ κ ℤ} (hE : IsRiemannForm j (ψᵀ * E * ψ)) :
    ψ.det ≠ 0 :=
  right_ne_zero_of_mul (det_mul _ ψ ▸ hE.det_ne_zero)
theorem isComplexTorusHom_dual (hE : IsRiemannForm j E) : IsComplexTorusHom j (-jᵀ) E := by
  have symm : (jᵀ * E.map (Int.cast : ℤ → ℝ))ᵀ = jᵀ * E.map Int.cast := hE.posDef.isHermitian
  rw [IsComplexTorusHom, Matrix.neg_mul, ← symm, transpose_mul, ← transpose_map, hE.transpose_eq]
  simp [Matrix.map_neg]
theorem comap (hE : IsRiemannForm j₂ E₂) (hφ : IsComplexTorusHom j j₂ φ)
    (injective : Function.Injective (φ.map (Int.cast : ℤ → ℝ)).mulVec) :
    IsRiemannForm j (φᵀ * E₂ * φ) where
  transpose_eq := by simp [hE.transpose_eq, Matrix.mul_assoc]
  posDef := by
    rw [hφ.transpose_mul_map_transpose_mul_mul]
    exact hE.posDef.conjTranspose_mul_mul_same injective
  mul_self := mul_left_cancel_of_mulVec_injective injective <| calc
    φ.map ((↑) : ℤ → ℝ) * (j * j) = j₂ * j₂ * φ.map ((↑) : ℤ → ℝ) := by
      rw [← Matrix.mul_assoc, ← hφ, Matrix.mul_assoc, ← hφ, Matrix.mul_assoc]
    _ = _ := by simp [hE.mul_self]
theorem nsmul_iff {n : ℕ} (n_ne : n ≠ 0) : IsRiemannForm j (n • E) ↔ IsRiemannForm j E := by
  have scale {M : Matrix κ κ ℝ} : ((n : ℝ) • M).PosDef ↔ M.PosDef :=
    ⟨fun pos ↦ by simpa [n_ne] using pos.smul (a := (n : ℝ)⁻¹) (by positivity),
      (·.smul (by positivity))⟩
  simp only [isRiemannForm_iff, map_intCast_nsmul_eq_smul, Matrix.mul_smul, scale, transpose_smul,
    ← smul_neg, (smul_right_injective _ n_ne).eq_iff]
alias ⟨_, nsmul⟩ := nsmul_iff
protected theorem neg (hE : IsRiemannForm j E) : IsRiemannForm (-j) (-E) where
  transpose_eq := by simp [hE.transpose_eq]
  posDef := by simpa [Matrix.map_neg] using hE.posDef
  mul_self := by simp [hE.mul_self]
protected theorem fromBlocks (hE : IsRiemannForm j E) (hE₂ : IsRiemannForm j₂ E₂) :
    IsRiemannForm (fromBlocks j 0 0 j₂) (fromBlocks E 0 0 E₂) where
  transpose_eq := by simp [fromBlocks_transpose, fromBlocks_neg, hE.transpose_eq, hE₂.transpose_eq]
  posDef := by
    simpa [fromBlocks_transpose, fromBlocks_map, fromBlocks_multiply] using
      hE.posDef.fromBlocks_zero hE₂.posDef
  mul_self := by
    simp [fromBlocks_multiply, hE.mul_self, hE₂.mul_self, ← fromBlocks_one, fromBlocks_neg]
theorem of_comap {ψ : Matrix κ κ ℤ} {j₁ : Matrix κ κ ℝ} (hψ : IsComplexTorusHom j₁ j ψ)
    (hE : IsRiemannForm j₁ (ψᵀ * E * ψ)) : IsRiemannForm j E :=
  have det_ne : ψ.det ≠ 0 := hE.det_ne_zero_of_pullback
  (nsmul_iff (by simpa)).1 <| pullback_smul_adjugate_pullback ψ E 1 ▸
    hE.comap ((hψ.adjugate det_ne).smul 1)
      (bijective_mulVec_map_intCast (by simp [det_adjugate, det_ne])).1
theorem dual (hE : IsRiemannForm j E) {C} {n : ℕ} (n_ne : n ≠ 0) (inverse : E * C = n • 1) :
    IsRiemannForm (-jᵀ) (-C) :=
  of_comap hE.isComplexTorusHom_dual (by simpa [hE.transpose_eq, inverse] using hE.nsmul n_ne)
end IsRiemannForm
open scoped Kronecker
theorem Matrix.map_kronecker {R S κ μ κ' μ' : Type*} [Mul R] [Mul S] {f : R → S}
    (hf : ∀ a b, f (a * b) = f a * f b) (V : Matrix κ μ R) (V' : Matrix κ' μ' R) :
    (V ⊗ₖ V').map f = V.map f ⊗ₖ V'.map f :=
  ext fun _ _ ↦ hf _ _
theorem IsRiemannForm.one_kronecker [DecidableEq κ] {E : Matrix κ κ ℤ} (hE : IsRiemannForm j E)
    (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsRiemannForm ((1 : Matrix ι ι ℝ) ⊗ₖ j) (1 ⊗ₖ E) where
  transpose_eq := by
    rw [← kroneckerMap_transpose, transpose_one, hE.transpose_eq, ← neg_one_smul ℤ E,
      kronecker_smul, neg_one_smul]
  posDef := by
    simpa [map_kronecker Int.cast_mul, ← kroneckerMap_transpose, ← mul_kronecker_mul] using
      PosDef.one.kronecker hE.posDef
  mul_self := by
    rw [← mul_kronecker_mul, hE.mul_self, ← neg_one_smul ℝ (1 : Matrix κ κ ℝ), kronecker_smul]
    simp
end
theorem Matrix.map_intCast_J {ι R : Type} [DecidableEq ι] [CommRing R] :
    (J ι ℤ).map (Int.cast : ℤ → R) = J ι R :=
  map_J ι (Int.castRingHom R)
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem isRiemannForm_neg_J (τ : SiegelSpace ι) : IsRiemannForm τ.complexStructure (-J ι ℤ) where
  transpose_eq := by rw [transpose_neg, J_transpose]
  posDef := by
    simpa [Matrix.map_neg, map_intCast_J, transpose_complexStructure_mul_J] using!
      τ.posDef_polarizationForm
  mul_self := τ.complexStructure_mul_self
theorem isComplexTorusHom_smul (τ : SiegelSpace ι) (γ : symplecticGroup ι ℤ) :
    IsComplexTorusHom τ.complexStructure (γ • τ).complexStructure γ.1 :=
  τ.complexStructure_smul_mul γ
theorem eq_smul_of_isComplexTorusHom {τ τ' : SiegelSpace ι} {γ : symplecticGroup ι ℤ}
    (hγ : IsComplexTorusHom τ.complexStructure τ'.complexStructure γ.1) : τ' = γ • τ :=
  complexStructure_injective <|
    ((SymplecticGroup.isUnit γ).map (Int.castRingHom ℝ).mapMatrix).mul_right_cancel
      (Eq.trans hγ (τ.isComplexTorusHom_smul γ).symm)
end SiegelSpace
end
end

-- Lib.Theta.LineBundle.Section
section
open Matrix Complex
open scoped ComplexConjugate Real
noncomputable section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
open Filter Topology in
theorem Complex.eq_zero_of_forall_ofReal {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (zero : ∀ t : ℝ, F t = 0) : F = 0 := by
  have tendsto : Tendsto ofReal (𝓝[≠] 0) (𝓝[≠] 0) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht => ofReal_ne_zero.2 ht
  exact AnalyticOnNhd.eq_of_frequently_eq (fun z _ => hF.analyticAt z) analyticOnNhd_const
    (tendsto.frequently (.of_forall zero))
open MeasureTheory Metric in
theorem Complex.differentiable_setIntegral {ι : Type} [Fintype ι] {K : Set (ι → ℝ)}
    (hK : IsCompact K) {F : (ι → ℝ) → ℂ → ℂ} (hF : Continuous F.uncurry)
    (entire : ∀ t, Differentiable ℂ (F t)) : Differentiable ℂ fun z => ∫ t in K, F t z := by
  intro c
  obtain ⟨C, bound⟩ := (hK.prod (isCompact_closedBall c 1)).exists_bound_of_continuousOn
    hF.continuousOn
  have dominated : ∀ᵐ t ∂volume.restrict K, ∀ z ∈ closedBall c 1, ‖F t z‖ ≤ C :=
    ae_restrict_of_forall_mem hK.measurableSet fun t ht z hz => bound (t, z) ⟨ht, hz⟩
  exact (hasDerivAt_integral_of_norm_le entire
    (fun z => Continuous.aestronglyMeasurable (by fun_prop)) (integrableOn_const hK.measure_ne_top)
    (closedBall_mem_nhds c one_pos) dominated).2.differentiableAt
section
namespace Heisenberg
end Heisenberg
open Heisenberg
def Heisenberg.twistedTranslation (E : Matrix κ κ ℤ) (y : κ → ℝ) : Module.End ℂ ((κ → ℝ) → ℂ) where
  toFun f p := exp (π * I * bilinForm E y p) * f (p + y)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..
def Heisenberg.onLine (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (w : κ → ℝ) (f : (κ → ℝ) → ℂ) (z : ℂ) : ℂ :=
  exp (-(π * I * bilinForm E (j *ᵥ w) w * z * z.im)) * f (z.re • w + z.im • j *ᵥ w)
structure Heisenberg.IsHolomorphicSection (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (f : (κ → ℝ) → ℂ) :
    Prop where
  continuous : Continuous f
  entire (y w) : Differentiable ℂ (onLine j E w (twistedTranslation E y f))
theorem Heisenberg.isHolomorphicSection_iff (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (f : (κ → ℝ) → ℂ) :
    IsHolomorphicSection j E f ↔
    (Continuous f) ∧
    (∀ y w, Differentiable ℂ (onLine j E w (twistedTranslation E y f))) := by
  constructor
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
  · rintro ⟨hf0, hf1⟩
    exact ⟨hf0, hf1⟩
variable {E E' : Matrix κ κ ℤ} {f g : (κ → ℝ) → ℂ}
theorem Heisenberg.twistedTranslation_apply (y p : κ → ℝ) :
    twistedTranslation E y f p = exp (π * I * bilinForm E y p) * f (p + y) := rfl
theorem Heisenberg.norm_twistedTranslation (y p : κ → ℝ) : ‖twistedTranslation E y f p‖ = ‖f (p + y)‖ := by
  simp [twistedTranslation_apply, norm_exp]
@[simp] theorem Heisenberg.twistedTranslation_zero : twistedTranslation E 0 f = f := by
  simp [funext_iff, twistedTranslation_apply]
@[simp] theorem Heisenberg.twistedTranslation_apply_eq_zero_iff {y p} :
    twistedTranslation E y f p = 0 ↔ f (y + p) = 0 := by
  simp [twistedTranslation_apply, add_comm]
@[simp] theorem Heisenberg.twistedTranslation_eq_zero_iff {y} : twistedTranslation E y f = 0 ↔ f = 0 := by
  simp [funext_iff, (add_left_surjective y).forall (p := (f · = 0))]
theorem Heisenberg.twistedTranslation_mul (y : κ → ℝ) : twistedTranslation (E + E') y (f * g) =
    twistedTranslation E y f * twistedTranslation E' y g := by
  ext p
  simp [twistedTranslation_apply, mul_add, exp_add, field]
theorem Heisenberg.twistedTranslation_comp (φ : Matrix κ κ' ℤ) (y : κ' → ℝ) :
    twistedTranslation (φᵀ * E * φ) y (fun x => f (φ.map (↑) *ᵥ x)) =
      fun x => twistedTranslation E (φ.map (↑) *ᵥ y) f (φ.map (↑) *ᵥ x) := by
  ext p
  simp only [twistedTranslation_apply, bilinForm_transpose_mul_mul, mulVec_add]
theorem Heisenberg.twistedTranslation_twistedTranslation (y w : κ → ℝ) :
    twistedTranslation E y (twistedTranslation E w f) =
      exp (π * I * bilinForm E w y) • twistedTranslation E (y + w) f := by
  ext p
  simp [twistedTranslation_apply, mul_add, exp_add, add_assoc, field]
theorem Heisenberg.twistedTranslation_neg_twistedTranslation (skew : Eᵀ = -E) (y : κ → ℝ) :
    twistedTranslation E (-y) (twistedTranslation E y f) = f := by
  have alternating : bilinForm E y y = 0 := self_eq_neg.1 (bilinForm_swap skew y y)
  simp [twistedTranslation_twistedTranslation, alternating]
theorem Heisenberg.twistedTranslation_comm (skew : Eᵀ = -E) (y w : κ → ℝ) :
    twistedTranslation E y (twistedTranslation E w f) =
      exp (bilinForm E w y * (2 * π * I)) • twistedTranslation E w (twistedTranslation E y f) := by
  rw [twistedTranslation_twistedTranslation, twistedTranslation_twistedTranslation, smul_smul,
    ← exp_add, bilinForm_swap skew y w, add_comm y]
  push_cast
  ring_nf
theorem Heisenberg.twistedTranslation_swap (skew : Eᵀ = -E) (x w : κ → ℝ) : twistedTranslation E x f w =
    exp (bilinForm E x w * (2 * π * I)) * twistedTranslation E w f x := by
  simpa [twistedTranslation_apply] using! congrFun (twistedTranslation_comm (f := f) skew w x) 0
theorem Heisenberg.onLine_mul (w : κ → ℝ) :
    onLine j (E + E') w (f * g) = onLine j E w f * onLine j E' w g := by
  ext z
  simp [onLine, mul_add, add_mul, exp_add, field]
theorem Heisenberg.onLine_ofReal (w : κ → ℝ) (t : ℝ) : onLine j E w f t = f (t • w) := by
  simp [onLine]
theorem Heisenberg.norm_onLine (w : κ → ℝ) (z : ℂ) : ‖onLine j E w f z‖ =
    ‖f (z.re • w + z.im • j *ᵥ w)‖ * Real.exp (π * z.im ^ 2 * bilinForm E (j *ᵥ w) w) := by
  simp [onLine, norm_exp]
  ring_nf
@[simp] theorem Heisenberg.onLine_eq_zero_iff {w : κ → ℝ} {z} :
    onLine j E w f z = 0 ↔ f (z.re • w + z.im • j *ᵥ w) = 0 := by
  simp [onLine]
namespace Heisenberg.IsHolomorphicSection
open MeasureTheory in
theorem setIntegral {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} (hK : IsCompact K)
    {f : (ι → ℝ) → (κ → ℝ) → ℂ} (joint : Continuous f.uncurry)
    (hf : ∀ t, IsHolomorphicSection j E (f t)) :
    IsHolomorphicSection j E fun x => ∫ t in K, f t x where
  continuous := continuous_parametric_integral_of_continuous (by fun_prop) hK
  entire y w := by
    have continuous :
        Continuous (fun t => onLine j E w (twistedTranslation E y (f t))).uncurry := by
      simp only [Function.uncurry_def, onLine, twistedTranslation_apply, bilinForm_apply]
      fun_prop
    simpa only [onLine, twistedTranslation_apply, integral_const_mul] using!
      differentiable_setIntegral hK continuous fun t => (hf t).entire y w
variable (hf : IsHolomorphicSection j E f)
include hf
theorem add (hg : IsHolomorphicSection j E g) : IsHolomorphicSection j E (f + g) :=
  ⟨hf.continuous.add hg.continuous, fun y w => by
    simpa [onLine.eq_unfold, mul_add] using (hf.entire y w).fun_add (hg.entire y w)⟩
theorem smul (c : ℂ) : IsHolomorphicSection j E (c • f) :=
  ⟨hf.continuous.const_smul c, fun y w => by
    simpa [onLine.eq_unfold, mul_left_comm c] using (hf.entire y w).const_mul c⟩
theorem twistedTranslation (x : κ → ℝ) : IsHolomorphicSection j E (twistedTranslation E x f) where
  continuous := by
    have := hf.continuous
    have := (bilinForm E x).continuous_of_finiteDimensional
    exact Continuous.mul (by fun_prop) (by fun_prop)
  entire y w := by
    simpa only [onLine.eq_unfold, twistedTranslation_twistedTranslation, map_smul]
      using (hf.smul _).entire (y + x) w
theorem apply_add_mulVec_eq_zero {y w : κ → ℝ} (zero : ∀ t : ℝ, f (y + t • w) = 0) :
    f (y + j *ᵥ w) = 0 := by
  simpa using congrFun (eq_zero_of_forall_ofReal (hf.entire y w) (by simp [zero])) I
end Heisenberg.IsHolomorphicSection
theorem LinearEquiv.isHolomorphicSection {ι : Type} [Fintype ι] [DecidableEq κ]
    (p : (κ → ℝ) ≃ₗ[ℝ] (ι → ℂ)) {B : (κ → ℝ) →ₗ[ℝ] (ι → ℂ) →L[ℂ] ℂ}
    (alternating : ∀ x y, π * I * bilinForm E x y = B x (p y) - B y (p x)) {F : (ι → ℂ) → ℂ}
    (entire : Differentiable ℂ F) :
    IsHolomorphicSection p.complexStructure E fun x => exp (B x (p x)) * F (p x) where
  continuous := by
    have : Continuous p := p.toLinearMap.continuous_of_finiteDimensional
    have := B.continuous_of_finiteDimensional
    have := entire.continuous
    fun_prop
  entire y w := by
    set v := p.complexStructure *ᵥ w with hv
    have point (z : ℂ) : p (z.re • w + z.im • v) = z • p w := by
      simp [v, p.apply_complexStructure_mulVec, ← coe_smul, smul_smul, ← add_smul]
    have form : π * I * bilinForm E v w = B v (p w) - I * B w (p w) := by
      simp [v, alternating, p.apply_complexStructure_mulVec]
    have quadratic (z : ℂ) : -(π * I * bilinForm E v w * z * z.im) +
        B (z.re • w + z.im • v) (z • p w) = B w (p w) * z ^ 2 := by
      simp [form]
      grind [re_add_im z]
    have value (z) : onLine p.complexStructure E w
        (twistedTranslation E y fun x => exp (B x (p x)) * F (p x)) z =
        exp (B w (p w) * z ^ 2 + 2 * B y (z • p w) + B y (p y)) * F (z • p w + p y) := by
      simp only [onLine, twistedTranslation_apply, alternating y, map_add _ _ y, map_add (B _),
        ← hv, point, ← quadratic, ← mul_assoc, ← exp_add, add_apply]
      ring_nf
    rw [funext value]
    fun_prop
def Heisenberg.thetaFunctions (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (χ : (κ → ℤ) → Circle := 1) :
    Submodule ℂ ((κ → ℝ) → ℂ) where
  carrier := {f | IsHolomorphicSection j E f ∧
    ∀ l : κ → ℤ, twistedTranslation E ((↑) ∘ l) f = (χ l : ℂ) • f}; add_mem' hf hg := ⟨hf.1.add hg.1, fun l => by rw [map_add, hf.2, hg.2, smul_add]⟩
  zero_mem' := by simp [isHolomorphicSection_iff, onLine.eq_unfold, continuous_zero]
  smul_mem' c f hf := ⟨hf.1.smul c, fun l => by rw [map_smul, hf.2, smul_comm]⟩
theorem Heisenberg.twistedTranslation_eq_self (hf : f ∈ thetaFunctions j E) (l : κ → ℤ) :
    twistedTranslation E ((↑) ∘ l) f = f :=
  (hf.2 l).trans (one_smul ..)
theorem Heisenberg.twistedTranslation_mem {χ} (hf : f ∈ thetaFunctions j E χ) (u) :
    twistedTranslation E u f ∈ thetaFunctions j E fun l =>
      Circle.exp ((bilinForm E u ((↑) ∘ l) - bilinForm E ((↑) ∘ l) u) * π) * χ l := by
  refine ⟨hf.1.twistedTranslation u, fun l => ?_⟩
  rw [Circle.coe_mul, mul_smul, ← map_smul _ (χ l : ℂ), ← hf.2]
  simp only [twistedTranslation_twistedTranslation, smul_smul, Circle.coe_exp, ← exp_add, add_comm u]
  push_cast
  ring_nf
theorem Heisenberg.mul_mem_thetaFunctions {χ χ'} (hf : f ∈ thetaFunctions j E χ)
    (hg : g ∈ thetaFunctions j E' χ') : f * g ∈ thetaFunctions j (E + E') (χ * χ') :=
  ⟨⟨hf.1.continuous.mul hg.1.continuous,
      fun y w => by
        simpa only [twistedTranslation_mul, onLine_mul] using
          (hf.1.entire y w).mul (hg.1.entire y w)⟩,
    fun l => by simp [twistedTranslation_mul, hf.2, hg.2, smul_smul, mul_comm]⟩
instance : SetLike.GradedMonoid (thetaFunctions j) where
  one_mem := by
    simp [thetaFunctions, isHolomorphicSection_iff, onLine.eq_unfold, funext_iff,
      twistedTranslation_apply, continuous_one]
  mul_mem _ _ _ _ hf hg := by simpa using mul_mem_thetaFunctions hf hg
instance Heisenberg.gradedMonoid_pow (χ) :
    SetLike.GradedMonoid fun n : ℕ => thetaFunctions j (n • E) (χ ^ n) where
  one_mem := by simpa using SetLike.one_mem_graded (thetaFunctions j)
  mul_mem _ _ _ _ := by simpa only [add_smul, pow_add] using mul_mem_thetaFunctions
open MvPolynomial in
theorem Heisenberg.eval_mem_thetaFunctions {σ : Type} {g : (κ → ℝ) → σ → ℂ} {F : MvPolynomial σ ℂ} {k χ}
    (hg : ∀ i, (g · i) ∈ thetaFunctions j E χ) (hF : F.IsHomogeneous k) :
    (fun x => eval (g x) F) ∈ thetaFunctions j (k • E) (χ ^ k) := by
  convert hF.aeval_mem (fun n : ℕ => thetaFunctions j (n • E) (χ ^ n)) (by simpa using hg)
  simp [aeval_pi_apply]
theorem Heisenberg.comp_mem_thetaFunctions {φ : Matrix κ κ' ℤ} {χ} (hφ : IsComplexTorusHom j' j φ)
    (hf : f ∈ thetaFunctions j E χ) :
    (fun x => f (φ.map (↑) *ᵥ x)) ∈ thetaFunctions j' (φᵀ * E * φ) (χ ∘ φ.mulVec) := by
  refine ⟨⟨hf.1.continuous.comp (by fun_prop), fun y w => ?_⟩, fun l => ?_⟩
  ·
    have map_j : φ.map (↑) *ᵥ j' *ᵥ w = j *ᵥ φ.map (↑) *ᵥ w := by simp [Eq.symm hφ]
    simpa only [onLine.eq_unfold, twistedTranslation_comp, bilinForm_transpose_mul_mul, mulVec_add,
      mulVec_smul, map_j] using hf.1.entire (φ.map (↑) *ᵥ y) (φ.map (↑) *ᵥ w)
  · simp [twistedTranslation_comp, ← intCast_comp_mulVec, hf.2, Pi.smul_def]
theorem Heisenberg.comp_mem_thetaFunctions_nsmul {φ : Matrix κ κ' ℤ} {n : ℕ} (hφ : IsComplexTorusHom j' j φ)
    (hf : f ∈ thetaFunctions j (n • E)) :
    (fun x => f (φ.map (↑) *ᵥ x)) ∈ thetaFunctions j' (n • (φᵀ * E * φ)) := by
  simpa [-nsmul_eq_mul] using comp_mem_thetaFunctions hφ hf
theorem Heisenberg.mul_mem_thetaFunctions_fromBlocks {E' g χ} (hf : f ∈ thetaFunctions j E)
    (hg : g ∈ thetaFunctions j' E' χ) :
    (fun x => f (x ∘ .inl) * g (x ∘ .inr)) ∈
      thetaFunctions (fromBlocks j 0 0 j') (fromBlocks E 0 0 E') fun l => χ (l ∘ .inr) := by
  classical
  let p : Matrix κ (κ ⊕ κ') ℤ := fromCols 1 0
  let q : Matrix κ' (κ ⊕ κ') ℤ := fromCols 0 1
  have ⟨hp, hq⟩ : IsComplexTorusHom (fromBlocks j 0 0 j') j p ∧
      IsComplexTorusHom (fromBlocks j 0 0 j') j' q := by
    simp [p, q, IsComplexTorusHom, fromCols_map, fromCols_mul_fromBlocks]
  have type : pᵀ * E * p + qᵀ * E' * q = fromBlocks E 0 0 E' := by
    ext (_ | _) (_ | _) <;> simp [p, q, transpose_fromCols, fromRows_mul]
  have mem := mul_mem_thetaFunctions (comp_mem_thetaFunctions hp hf) (comp_mem_thetaFunctions hq hg)
  rw [type] at mem
  simpa [p, q, fromCols_map, fromCols_mulVec, Function.comp_def χ] using! mem
theorem Heisenberg.comp_nsmul_mem_thetaFunctions {χ} (hf : f ∈ thetaFunctions j E χ) (N : ℕ) :
    (fun x => f (N • x)) ∈ thetaFunctions j (N ^ 2 • E) fun l => χ (N • l) := by
  classical
  let φ : Matrix κ κ ℤ := (N : ℤ) • 1
  have type : N ^ 2 • E = φᵀ * E * φ := by simp [φ, sq, ← Nat.cast_comm N, mul_assoc]
  rw [type]
  convert comp_mem_thetaFunctions ((isComplexTorusHom_one j).smul N) hf <;>
    simp [Matrix.map_natCast, ← Nat.cast_smul_eq_nsmul ℝ]
theorem Heisenberg.comp_neg_mem_thetaFunctions {χ} (hf : f ∈ thetaFunctions j E χ) :
    (fun x => f (-x)) ∈ thetaFunctions j E fun l => χ (-l) := by
  classical
  simpa [Matrix.map_neg, neg_mulVec, Function.comp_def] using
    comp_mem_thetaFunctions ((isComplexTorusHom_one j).smul (-1)) hf
theorem Heisenberg.star_mem_thetaFunctions (hf : f ∈ thetaFunctions j E) :
    star f ∈ thetaFunctions (-j) (-E) := by
  have translate (y) : twistedTranslation (-E) y (star f) = star (twistedTranslation E y f) := by
    ext
    simp [twistedTranslation_apply, ← exp_conj]
  have reflect (w g) : onLine (-j) (-E) w (star g) = conj ∘ onLine j E w g ∘ conj := by
    ext
    simp [onLine, neg_mulVec, ← exp_conj]
  refine ⟨⟨hf.1.continuous.star, fun y w z => ?_⟩, fun l => by simp [translate, hf.2]⟩
  rw [translate, reflect]
  exact differentiableAt_conj_conj_iff.2 (hf.1.entire ..)
theorem IsRiemannForm.add_pullback [DecidableEq κ] [DecidableEq κ'] {E' φ}
    (hE' : IsRiemannForm j' E') (hE : IsRiemannForm j E) (hφ : IsComplexTorusHom j' j φ) :
    IsRiemannForm j' (E' + φᵀ * E * φ) :=
  { hE' with
    transpose_eq := by simp [hE.transpose_eq, hE'.transpose_eq, Matrix.mul_assoc, add_comm]
    posDef := by
      rw [Matrix.map_add _ Int.cast_add, mul_add, hφ.transpose_mul_map_transpose_mul_mul]
      exact hE'.posDef.add_posSemidef (hE.posDef.posSemidef.conjTranspose_mul_mul_same _) }
end
end
end

-- Lib.Theta.LineBundle.Unitary
section
open Matrix Complex Heisenberg
open scoped Real
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace SiegelSpace
variable (τ : SiegelSpace ι) {M N : ℕ} [NeZero M]
variable (N) in
def unitaryThetaVector (x : ι ⊕ ι → ℝ) (c : ThetaChar ι N) : ℂ := τ.unitaryTheta c.toReal x
variable (M) in
def thetaBasis (x : ι ⊕ ι → ℝ) : ThetaChar ι M → ℂ := τ.unitaryThetaVector M (M • x)
theorem unitaryThetaVector_raiseLevel (dvd : N ∣ M) (x : ι ⊕ ι → ℝ) (c : ThetaChar ι N) :
    τ.unitaryThetaVector M x (c.raiseLevel M) = τ.unitaryThetaVector N x c := by
  simp only [unitaryThetaVector, ThetaChar.toReal_raiseLevel dvd]
@[simp] theorem unitaryFactor_zero : τ.unitaryFactor 0 = 1 := by simp [unitaryFactor]
@[simp] theorem unitaryTheta_zero_right (c : ι ⊕ ι → ℝ) : τ.unitaryTheta c 0 = τ.theta c 0 := by
  simp [unitaryTheta]
@[simp] theorem unitaryThetaVector_zero (N : ℕ) : τ.unitaryThetaVector N 0 = τ.thetaNull N :=
  funext fun _ => τ.unitaryTheta_zero_right _
theorem unitaryTheta_zero_left (x : ι ⊕ ι → ℝ) : τ.unitaryTheta 0 x = τ.theta x 0 := by
  simp [unitaryTheta_eq_symplecticPhase_mul_theta, symplecticPhase]
theorem exists_unitaryTheta_eq_pow_mul (l : ι ⊕ ι → ℤ) : ∃ k : ℕ, ∀ (τ : SiegelSpace ι) x,
    τ.unitaryTheta (l · / M) x = thetaRootOfUnity M ^ k * τ.unitaryThetaVector M x ((↑) ∘ l) := by
  obtain ⟨v, congr, hv⟩ := ThetaChar.exists_toReal_eq_div (M := M) ((↑) ∘ l)
  obtain ⟨m, hm⟩ := ZMod.exists_eq_add_nsmul_of_intCast_comp_eq congr
  set c := ThetaChar.toReal (M := M) ((↑) ∘ l)
  have split : (l · / M : _ → ℝ) = c + (↑) ∘ m := funext (by simp [hv, hm, add_div, NeZero.ne M])
  obtain ⟨k, phase⟩ : ∃ k : ℕ, thetaRootOfUnity M ^ k = symplecticPhase c ((↑) ∘ m) :=
    exists_pow_eq_symplecticPhase v (M • m) hv (funext (by simp [NeZero.ne M]))
  obtain ⟨j, -, sign⟩ : ∃ j < 2 * M ^ 2, thetaRootOfUnity M ^ j = (-1) ^ (m ∘ .inl ⬝ᵥ m ∘ .inr) :=
    isPrimitiveRoot_thetaRootOfUnity.eq_pow_of_pow_eq_one (by simp [pow_mul, sq, ← mul_zpow])
  exact ⟨j + k, fun τ x => by
    simp only [unitaryThetaVector, unitaryTheta, split, theta_add_intCast, pow_add, sign, phase,
      mul_assoc, c]⟩
abbrev thetaSpace (D : ℕ) : Submodule ℂ ((ι ⊕ ι → ℝ) → ℂ) :=
  thetaFunctions τ.complexStructure (D • -J ι ℤ)
instance : SetLike.GradedMonoid τ.thetaSpace := by
  simpa only [one_pow] using gradedMonoid_pow (E := -J ι ℤ) 1
theorem isHolomorphicSection_unitaryTheta (c : ι ⊕ ι → ℝ) :
    IsHolomorphicSection τ.complexStructure (-J ι ℤ) (τ.unitaryTheta c) := by
  let B : (ι ⊕ ι → ℝ) →ₗ[ℝ] (ι → ℂ) →L[ℂ] ℂ :=
    (π * I) • ∑ j, (LinearMap.proj (.inl j)).smulRight (.proj j)
  have B_eq (x z) : B x z = π * I * (ofReal ∘ x ∘ .inl ⬝ᵥ z) := by simp [B, dotProduct]
  have alternating (x y) :
      π * I * bilinForm (-J ι ℤ) x y = B x (τ.periodMap y) - B y (τ.periodMap x) := by
    rw [τ.bilinForm_neg_J_eq_periodMap, B_eq, B_eq, mul_sub]
  simpa only [B_eq, mul_comm (exp _)] using!
    τ.periodMap.isHolomorphicSection alternating (τ.differentiable_theta c)
theorem contDiff_unitaryFactor : ContDiff ℝ ⊤ τ.unitaryFactor := by
  have cast : ContDiff ℝ ⊤ ofReal := ofRealCLM.contDiff
  refine .cexp ?_
  simp only [periodMap_apply, mulVec, dotProduct, Pi.add_apply, Function.comp_apply]
  fun_prop
theorem analyticAt_unitaryTheta (c x : ι ⊕ ι → ℝ) : AnalyticAt ℝ (τ.unitaryTheta c) x :=
  .mul (((τ.differentiable_theta c).analyticAt_of_finiteDimensional _).restrictScalars.comp
    (τ.periodMap.toContinuousLinearEquiv.analyticAt x))
    τ.contDiff_unitaryFactor.contDiffAt.analyticAt
theorem continuous_unitaryThetaVector : Continuous (τ.unitaryThetaVector N) :=
  continuous_pi fun _ => (τ.isHolomorphicSection_unitaryTheta _).continuous
theorem apply_add_eq_symplecticPhase_mul (f : (ι ⊕ ι → ℝ) → ℂ) (x y) :
    f (x + y) = symplecticPhase x y * twistedTranslation (-J ι ℤ) y f x := by
  simp [twistedTranslation_apply, symplecticPhase, bilinForm_swap (J_transpose ..) x, ← mul_assoc,
    ← exp_add]
theorem unitaryTheta_eq_twistedTranslation (c) :
    τ.unitaryTheta c = twistedTranslation (-J ι ℤ) c (τ.theta · 0) := by
  ext x
  rw [unitaryTheta_eq_symplecticPhase_mul_theta, twistedTranslation_apply, add_comm,
    symplecticPhase]
theorem twistedTranslation_unitaryTheta (c y) : twistedTranslation (-J ι ℤ) y (τ.unitaryTheta c) =
    symplecticPhase c y • τ.unitaryTheta (c + y) := by
  simp only [unitaryTheta_eq_twistedTranslation, twistedTranslation_twistedTranslation, add_comm,
    symplecticPhase]
theorem unitaryTheta_mem_thetaFunctions (c) :
    τ.unitaryTheta c ∈ thetaFunctions τ.complexStructure (-J ι ℤ) fun l : ι ⊕ ι → ℤ =>
      Circle.exp (2 * π * bilinForm (-J ι ℤ) c ((↑) ∘ l)) * (-1) ^ (l ∘ .inl ⬝ᵥ l ∘ .inr) := by
  refine ⟨τ.isHolomorphicSection_unitaryTheta c, fun l => funext fun x => ?_⟩
  rw [twistedTranslation_unitaryTheta]
  simp [unitaryTheta, theta_add_intCast, symplecticPhase, two_mul, add_mul, -map_neg]
  ring_nf
theorem theta_mem_thetaFunctions : (τ.theta · 0) ∈ thetaFunctions τ.complexStructure (-J ι ℤ)
    fun l : ι ⊕ ι → ℤ => (-1) ^ (l ∘ .inl ⬝ᵥ l ∘ .inr) := by
  simpa [funext τ.unitaryTheta_zero_left] using τ.unitaryTheta_mem_thetaFunctions 0
theorem exp_mul_neg_one_zpow_nsmul (even : Even M) (c : ThetaChar ι M) (l : ι ⊕ ι → ℤ) :
    Circle.exp (2 * π * bilinForm (-J ι ℤ) c.toReal ((↑) ∘ (M • l))) *
      (-1) ^ ((M • l) ∘ .inl ⬝ᵥ (M • l) ∘ .inr) = 1 := by
  obtain ⟨v, -, hv⟩ := c.exists_toReal_eq_div
  have integer : bilinForm (-J ι ℤ) c.toReal ((↑) ∘ (M • l)) = bilinForm (-J ι ℤ) v l := by
    simp [hv, ↓bilinForm_neg_J, dotProduct, ← mul_assoc, NeZero.ne]
  rw [integer, mul_comm (2 * π), Circle.exp_int_mul_two_pi, one_mul]
  exact Circle.ext (by simpa using even.neg_one_zpow_nsmul_dotProduct l)
variable {τ} in
theorem thetaBasis_mem_thetaFunctions (even : Even M) (c : ThetaChar ι M) :
    (τ.thetaBasis M · c) ∈ τ.thetaSpace (M ^ 2) := by
  simpa only [exp_mul_neg_one_zpow_nsmul even] using!
    comp_nsmul_mem_thetaFunctions (τ.unitaryTheta_mem_thetaFunctions c.toReal) M
theorem exists_twistedTranslation_unitaryThetaVector_eq (e : ι ⊕ ι → ℤ) (c : ThetaChar ι M) :
    ∃ k : ℕ, ∀ τ : SiegelSpace ι,
      twistedTranslation (-J ι ℤ) (e · / M) (τ.unitaryThetaVector M · c) =
        thetaRootOfUnity M ^ k • (τ.unitaryThetaVector M · (c + (↑) ∘ e)) := by
  obtain ⟨l, rfl, hl⟩ := c.exists_toReal_eq_div
  obtain ⟨k, reduce⟩ := exists_unitaryTheta_eq_pow_mul (M := M) (l + e)
  obtain ⟨n, phase⟩ := exists_pow_eq_symplecticPhase l e hl rfl
  have point : ((l + e) · / M : _ → ℝ) = ThetaChar.toReal (M := M) ((↑) ∘ l) + (e · / M : _ → ℝ) :=
    funext (by simp [hl, add_div])
  have residue : ((↑) ∘ (l + e) : ThetaChar ι M) = (↑) ∘ l + (↑) ∘ e := funext (by simp)
  refine ⟨n + k, fun τ => ?_⟩
  calc _ = thetaRootOfUnity M ^ n • τ.unitaryTheta ((l + e) · / M) := by
        simp only [unitaryThetaVector, twistedTranslation_unitaryTheta, phase, point]
    _ = _ := funext (by simp [-Pi.add_apply, reduce, residue, pow_add, mul_assoc])
end SiegelSpace
end
end

-- Lib.Abelian.Torus.Frame
section
noncomputable section
open Complex Matrix MeasureTheory
variable {ι : Type} [Fintype ι]
theorem ComplexTorus.exists_apply_mem_iff (Λ : Submodule ℤ (ι → ℂ)) [DiscreteTopology Λ]
    [IsZLattice ℝ Λ] : ∃ p : (ι ⊕ ι → ℝ) ≃L[ℝ] (ι → ℂ),
      ∀ x, p x ∈ Λ ↔ x ∈ intVectors _ := by
  let b := (Module.Free.chooseBasis ℤ Λ).ofZLatticeBasis ℝ
  let p := b.reindex (b.indexEquiv (imReBasis ι))
  have span_eq : .span ℤ (.range p) = Λ := by simp [p, b, Module.Basis.ofZLatticeBasis_span]
  refine ⟨p.equivFunL.symm, fun x ↦ ?_⟩
  rw [← span_eq, p.mem_span_iff_repr_mem ℤ]
  simp only [← p.equivFunL_apply, ContinuousLinearEquiv.apply_symm_apply]
  exact mem_intVectors_iff.symm
variable [DecidableEq ι]
theorem ContinuousLinearEquiv.volume_preimage_symm_cube (p : (ι ⊕ ι → ℝ) ≃L[ℝ] (ι → ℂ)) :
    volume (p.symm ⁻¹' Set.univ.pi fun _ ↦ .Ico 0 1) =
      .ofReal |(imReBasis ι).det (p <| Pi.single · 1)| := by
  let square : Set ℂ := measurableEquivRealProd ⁻¹' Set.Ico 0 1 ×ˢ Set.Ico 0 1
  have product : ZSpan.fundamentalDomain (imReBasis ι) = Set.univ.pi fun _ ↦ square := by
    ext z
    simp [square, ← forall_and, and_comm]
  have area : volume square = 1 := by
    rw [volume_preserving_equiv_real_prod.measure_preimage_equiv]
    simp [Measure.volume_eq_prod]
  let b := Module.Basis.ofEquivFun p.symm.toLinearEquiv
  calc _ = volume (ZSpan.fundamentalDomain b) := congrArg _ (Set.ext (by simp [b]))
    _ = _ := by
        rw [ZSpan.measure_fundamentalDomain _ _ (imReBasis ι)]
        simp [b, product, volume_pi_pi, area, Module.Basis.coe_ofEquivFun]
namespace SiegelSpace
variable (τ : SiegelSpace ι)
theorem det_mulVec_periodMap (P : Matrix ι ι ℂ) :
    (imReBasis ι).det (fun k ↦ P *ᵥ τ.periodMap (Pi.single k 1)) = ‖P.det‖ ^ 2 * τ.imPart.det := by
  let t (k) := τ.periodMap (Pi.single k 1)
  have blocks : (imReBasis ι).toMatrix t = τ.realPeriodMatrix :=
    Matrix.ext (by simp [t, Module.Basis.toMatrix_apply, ↓repr_periodMap])
  simpa [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, normSq_eq_norm_sq,
    Module.Basis.det_apply, blocks, realPeriodMatrix] using!
    (imReBasis ι).det_comp (P.toLin'.restrictScalars ℝ) t
theorem det_imPart_smul (γ : symplecticGroup ι ℤ) :
    (γ • τ).imPart.det = ‖(τ.tangentMap γ).det‖ ^ 2 * τ.imPart.det := by
  have image : (imReBasis ι).toMatrix (fun k ↦ τ.tangentMap γ *ᵥ τ.periodMap (Pi.single k 1)) =
      (γ • τ).realPeriodMatrix * γ.1.map (↑) := by
    ext i k
    rw [Module.Basis.toMatrix_apply, ← periodMap_smul, repr_periodMap, mulVec_mulVec]
    simp
  rw [← det_mulVec_periodMap, Module.Basis.det_apply, image]
  simp [realPeriodMatrix, ← Int.cast_det, SymplecticGroup.det_eq_one γ.2]
end SiegelSpace
end
end

-- Lib.Theta.LineBundle.Family
section
open Complex Filter Function Matrix Topology TorusFourier
open scoped Real
variable {κ α : Type} [Fintype κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {χ : (κ → ℤ) → Circle}
namespace Heisenberg
section
variable {f g : (κ → ℝ) → ℂ}
theorem comp_neg_mem_thetaFunctions_inv (skew : Eᵀ = -E) (hf : f ∈ thetaFunctions j E χ) :
    (fun x => f (-x)) ∈ thetaFunctions j E χ⁻¹ := by
  refine ⟨(comp_neg_mem_thetaFunctions hf).1, fun l => funext fun x => ?_⟩
  have back : (χ l : ℂ) • twistedTranslation E (-((↑) ∘ l)) f = f := by
    rw [← map_smul, ← hf.2, twistedTranslation_neg_twistedTranslation skew]
  simpa [twistedTranslation_apply, eq_inv_mul_iff_mul_eq₀, add_comm] using congrFun back (-x)
theorem add_mul_sub_mem_thetaFunctions (skew : Eᵀ = -E) {χ'} (hf : f ∈ thetaFunctions j E χ)
    (hg : g ∈ thetaFunctions j E χ') (w : κ → ℝ) :
    (fun x => f (w + x) * g (w - x)) ∈ thetaFunctions j (2 • E) (χ / χ') := by
  convert mul_mem_thetaFunctions (twistedTranslation_mem hf w)
    (comp_neg_mem_thetaFunctions_inv skew (twistedTranslation_mem hg w)) using 2 with x
  · exact two_smul ..
  · exact funext fun _ => ((mul_div_mul_left_eq_div ..).symm.trans (div_eq_mul_inv ..))
  · simp [twistedTranslation_apply, Complex.exp_neg, add_comm, sub_eq_neg_add, field]
end
variable {f : (κ → ℝ) → α → ℂ}
section
variable [DecidableEq κ]
structure IsAmpleFamily (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (f : (κ → ℝ) → α → ℂ)
    (χ : (κ → ℤ) → Circle := 1) : Prop where
  isRiemannForm : IsRiemannForm j E
  mem (i : α) : (f · i) ∈ thetaFunctions j E χ
  ne_zero (x : κ → ℝ) : f x ≠ 0
theorem IsAmpleFamily.continuous (hf : IsAmpleFamily j E f χ) : Continuous f :=
  continuous_pi fun i => (hf.mem i).1.continuous
theorem IsAmpleFamily.exists_apply_ne_zero (hf : IsAmpleFamily j E f) (x) :
    ∃ g ∈ thetaFunctions j E, g x ≠ 0 :=
  have ⟨i, ne⟩ := ne_iff.1 (hf.ne_zero x)
  ⟨_, hf.mem i, ne⟩
theorem IsAmpleFamily.pow (hf : IsAmpleFamily j E f) {n : ℕ} (n_ne : n ≠ 0) :
    IsAmpleFamily j (n • E) (f · · ^ n) where
  isRiemannForm := hf.isRiemannForm.nsmul n_ne
  mem i := SetLike.pow_mem_graded (A := thetaFunctions j) n (hf.mem i)
  ne_zero x := by simpa [funext_iff, n_ne] using hf.ne_zero x
theorem IsAmpleFamily.sumElim (hf : IsAmpleFamily j E f) {β : Type} {g : (κ → ℝ) → β → ℂ}
    (mem : ∀ i, (g · i) ∈ thetaFunctions j E) : IsAmpleFamily j E fun x => Sum.elim (f x) (g x) :=
  ⟨hf.isRiemannForm, Sum.rec hf.mem mem, fun x zero => hf.ne_zero x congr($zero ∘ .inl)⟩
theorem IsAmpleFamily.mul_comp (hf : IsAmpleFamily j E f) {β : Type} {c : β → ℂ} {p : β → α}
    (ne : ∀ i, c i ≠ 0) (onto : p.Surjective) : IsAmpleFamily j E fun x i => c i * f x (p i) where
  isRiemannForm := hf.isRiemannForm
  mem i := Submodule.smul_mem _ _ (hf.mem (p i))
  ne_zero x := by simpa [funext_iff, ne, onto.exists] using hf.ne_zero x
theorem IsAmpleFamily.add_mul_sub (hf : IsAmpleFamily j E f χ) (w : κ → ℝ) :
    IsAmpleFamily j (2 • E) fun x => segreProduct (f (w + x)) (f (w - x)) where
  isRiemannForm := hf.isRiemannForm.nsmul two_ne_zero
  mem i := div_self' χ ▸ add_mul_sub_mem_thetaFunctions hf.isRiemannForm.transpose_eq (hf.mem i.1) (hf.mem i.2) w
  ne_zero _ := segreProduct_ne_zero.2 ⟨hf.ne_zero _, hf.ne_zero _⟩
theorem IsAmpleFamily.segreProduct_comp (hf : IsAmpleFamily j E f χ) {μ β : Type} [Fintype μ]
    [DecidableEq μ] {j' E' χ' φ} {g : (μ → ℝ) → β → ℂ} (hg : IsAmpleFamily j' E' g χ')
    (hφ : IsComplexTorusHom j j' φ) : IsAmpleFamily j (E + φᵀ * E' * φ)
      (fun x => segreProduct (f x) (g (φ.map (↑) *ᵥ x))) (χ * χ' ∘ φ.mulVec) where
  isRiemannForm := hf.isRiemannForm.add_pullback hg.isRiemannForm hφ
  mem _ := mul_mem_thetaFunctions (hf.mem _) (comp_mem_thetaFunctions hφ (hg.mem _))
  ne_zero _ := segreProduct_ne_zero.2 ⟨hf.ne_zero _, hg.ne_zero _⟩
theorem IsAmpleFamily.proportional_of_sub_mem (hf : IsAmpleFamily j E f χ) {x y}
    (period : x - y ∈ intVectors κ) : Proportional (f y) (f x) := by
  obtain ⟨l, period⟩ := period
  rw [← add_eq_of_eq_sub' period]
  have law : Proportional (f (y + (↑) ∘ l)) ((χ l : ℂ) • f y) :=
    ⟨_, Complex.exp_ne_zero _, funext fun i => (congrFun ((hf.mem i).2 l) y).symm⟩
  exact .trans (.smul .rfl (χ l).coe_ne_zero) law.symm
end
theorem isPeriodic_norm {g : (κ → ℝ) → ℂ} (hg : g ∈ thetaFunctions j E χ) :
    IsPeriodic (‖g ·‖) :=
  fun l x ↦ by simpa [norm_twistedTranslation] using (have eqStep1 := hg.2 l; congr(‖($eqStep1) x‖))
theorem apply_smul_eq_of_nonpos {g : (κ → ℝ) → ℂ} (hg : g ∈ thetaFunctions j E χ) {w}
    (nonpos : bilinForm E (j *ᵥ w) w ≤ 0) (t : ℝ) : g (t • w) = g 0 := by
  obtain ⟨C, bound⟩ := ((isPeriodic_norm hg).isCompact_range hg.1.continuous.norm).bddAbove
  let F := onLine j E w g
  have entire : Differentiable ℂ F := by simpa using hg.1.entire 0 w
  have bounded (z) := calc ‖F z‖
    _ ≤ ‖g (z.re • w + z.im • j *ᵥ w)‖ * Real.exp (π * z.im ^ 2 * 0) := by
      grw [norm_onLine, nonpos]
    _ ≤ C := by simpa using bound ⟨_, rfl⟩
  have liouville : F t = F (0 : ℝ) := entire.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨C, Set.forall_mem_range.2 bounded⟩) _ _
  simpa [F, onLine_ofReal, -ofReal_zero] using liouville
theorem isRiemannForm_of_mem_thetaFunctions [DecidableEq κ]
    (hf : ∀ i, (f · i) ∈ thetaFunctions j E χ) (skew : Eᵀ = -E) (mul_self : j * j = -1)
    (symm : ∀ x y, bilinForm E (j *ᵥ x) y = bilinForm E (j *ᵥ y) x)
    (moves : ∀ w, (∀ t : ℝ, f (t • w) = f 0) → w = 0) : IsRiemannForm j E := by
  have form_eq (x y) : x ⬝ᵥ (jᵀ * E.map (↑)) *ᵥ y = bilinForm E (j *ᵥ x) y := by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, bilinForm_apply]
  refine ⟨skew, .of_dotProduct_mulVec_pos ?_ fun w hw ↦ ?_, mul_self⟩
  · exact isHermitian_iff_isSymm.2 <|
      isSymm_toBilin'_iff_isSymm.1 ⟨by simpa only [toBilin'_apply', form_eq] using symm⟩
  rw [star_trivial, form_eq]
  by_contra! nonpos
  exact hw <| moves w fun t ↦ funext fun i ↦ apply_smul_eq_of_nonpos (hf i) nonpos t
variable {E' : Matrix κ κ ℤ} {χ' : (κ → ℤ) → Circle} {g : (κ → ℝ) → α → ℂ}
  (hf : ∀ i, (f · i) ∈ thetaFunctions j E χ) (hg : ∀ i, (g · i) ∈ thetaFunctions j E' χ')
  (ne : ∀ x, g x ≠ 0)
include hf hg ne
theorem ratio_mem_thetaFunctions {a : (κ → ℝ) → ℂ} (eq : ∀ x, f x = a x • g x) :
    a ∈ thetaFunctions j (E - E') (χ / χ') := by
  have product (i) : a * (g · i) ∈ thetaFunctions j (E - E' + E') χ := by
    simpa only [sub_add_cancel, eq] using! hf i
  choose i (unit : ∀ x, g x (i x) ≠ 0) using fun x => ne_iff.1 (ne x)
  have continuous (x) : ContinuousAt a x :=
    (tendsto_mul_iff_of_ne_zero ((hg (i x)).1.continuous.tendsto x) (unit x)).1
      ((product (i x)).1.continuous.tendsto x)
  have entire (y w z) :
      DifferentiableAt ℂ (onLine j (E - E') w (twistedTranslation (E - E') y a)) z := by
    let x := y + (z.re • w + z.im • j *ᵥ w)
    let G := onLine j E' w (twistedTranslation E' y (g · (i x)))
    have numerator :
        AnalyticAt ℂ (G * onLine j (E - E') w (twistedTranslation (E - E') y a)) z := by
      simpa only [twistedTranslation_mul, onLine_mul, mul_comm G] using
        ((product (i x)).1.entire y w).analyticAt z
    have denominator : AnalyticAt ℂ G z := ((hg (i x)).1.entire y w).analyticAt z
    have nonzero : G z ≠ 0 := by simpa [G] using unit x
    exact ((analyticAt_iff_analytic_mul denominator nonzero).2 numerator).differentiableAt
  refine ⟨⟨continuous_iff_continuousAt.2 continuous, entire⟩, fun l => funext fun x => ?_⟩
  have law := congrFun ((product (i x)).2 l) x
  rw [twistedTranslation_mul, (hg _).2] at law
  simpa [unit x, field] using law
variable (same : ∀ x, Proportional (g x) (f x))
include same
theorem exists_eq_smul_of_proportional : ∃ c ≠ (0 : ℂ), f = c • g := by
  choose a a_ne eq using same
  have ratio : a ∈ thetaFunctions j (E - E') (χ / χ') := ratio_mem_thetaFunctions hf hg ne eq
  have inverse : a⁻¹ ∈ thetaFunctions j (E' - E) (χ' / χ) :=
    ratio_mem_thetaFunctions hg hf (by simp [eq, a_ne, ne]) (by simp [eq, a_ne])
  have constant (w) : a w = a 0 := by
    obtain le | ge := le_total (bilinForm E (j *ᵥ w) w) (bilinForm E' (j *ᵥ w) w)
    · simpa using apply_smul_eq_of_nonpos ratio (w := w) (by simpa) 1
    · simpa using apply_smul_eq_of_nonpos inverse (w := w) (by simpa) 1
  exact ⟨a 0, a_ne 0, funext fun x => by rw [eq, constant, Pi.smul_apply]⟩
theorem type_eq_of_proportional : E = E' := by
  classical
  obtain ⟨c, c_ne, eq⟩ := exists_eq_smul_of_proportional hf hg ne same
  have law := (ratio_mem_thetaFunctions hf hg ne (congrFun eq)).2
  set D := E - E'
  have phase (l : κ → ℤ) (y : κ → ℝ) : exp (π * I * bilinForm D ((↑) ∘ l) y) = 1 := by
    simpa [twistedTranslation_apply, c_ne] using
      (congrFun (law l) y).trans (congrFun (law l) 0).symm
  refine sub_eq_zero.1 (Matrix.ext fun s t => by_contra fun d_ne : D s t ≠ 0 => ?_)
  simpa [bilinForm_apply, dotProduct, Pi.single_apply, d_ne, neg_eq_self] using
    phase (Pi.single s 1) (Pi.single t (D s t : ℝ)⁻¹)
end Heisenberg
end

-- Lib.Theta.LineBundle.TorsionTranslation
section
open Matrix Complex Heisenberg
open scoped Real
noncomputable section
theorem Matrix.map_intCast_mulVec_div {m n K : Type*} [Fintype n] [Field K] (A : Matrix m n ℤ)
    (l : n → ℤ) (c : K) : (A.map (↑) *ᵥ fun s => l s / c) = fun s => (A *ᵥ l) s / c := by
  ext s
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]
namespace Heisenberg
variable {κ : Type} [Fintype κ] {N : ℕ} {a b : κ → ℤ} {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ}
  {f : (κ → ℝ) → ℂ}
theorem bilinForm_div (n : ℕ) (a b : κ → ℤ) (c d : ℝ) :
    bilinForm (n • E) (a · / c) (b · / d) = n * (a ⬝ᵥ E *ᵥ b : ℤ) / (c * d) := by
  simp [bilinForm_apply (E := E), map_intCast_mulVec_div, dotProduct, div_mul_div_comm,
    Finset.sum_div, mul_div_assoc]
theorem twistedTranslation_mem_of_integral (skew : Eᵀ = -E) (hf : f ∈ thetaFunctions j E)
    {u : κ → ℝ} {n : (κ → ℤ) → ℤ} (integral : ∀ l, bilinForm E u ((↑) ∘ l) = n l) :
    twistedTranslation E u f ∈ thetaFunctions j E :=
  ⟨hf.1.twistedTranslation _, by simp [twistedTranslation_comm skew _ u, hf.2, integral]⟩
variable (N a E) in
def torsionTranslation : Module.End ℂ ((κ → ℝ) → ℂ) := twistedTranslation (N • E) (a · / N)
variable (f) in
theorem torsionTranslation_comp_nsmul : torsionTranslation (N ^ 2) a E (f <| N • ·) =
    (twistedTranslation E (a · / N) f <| N • ·) := by
  ext x
  have point : (fun s => (a s / N : ℝ)) = (N : ℝ) • fun s => (a s / (N ^ 2 : ℕ) : ℝ) :=
    funext (by simp [field])
  rw [torsionTranslation, point]
  simp [twistedTranslation_apply, ← Nat.cast_smul_eq_nsmul ℝ, sq, mul_assoc]
variable [NeZero N]
theorem torsionTranslation_nsmul {χ} (hf : f ∈ thetaFunctions j E χ) (l : κ → ℤ) :
    torsionTranslation (N ^ 2) (N • l) E (f <| N • ·) = (χ l : ℂ) • (f <| N • ·) := by
  have period : ((N • l) · / N : _ → ℝ) = (↑) ∘ l := funext (by simp [NeZero.ne])
  rw [torsionTranslation_comp_nsmul, period, hf.2]
  rfl
theorem torsionTranslation_apply_div (d : ℕ) [NeZero d] :
    torsionTranslation N a E f (b · / d) =
      exp (π * I / d) ^ (a ⬝ᵥ E *ᵥ b) * f ((N • b + d • a) · / (N * d : ℕ)) := by
  have phase : π * I * (N * (a ⬝ᵥ E *ᵥ b : ℤ) / (N * d) : ℝ) =
      (a ⬝ᵥ E *ᵥ b : ℤ) * (π * I / d) := by
    push_cast
    field [NeZero.ne (N : ℂ)]
  have ⟨N_ne, d_ne⟩ : N ≠ 0 ∧ d ≠ 0 := ⟨NeZero.ne N, NeZero.ne d⟩
  have point : (b · / d : κ → ℝ) + (a · / N : κ → ℝ) =
      fun s => ((N • b + d • a) s / (N * d : ℕ) : ℝ) :=
    funext (by simp [field])
  rw [torsionTranslation, twistedTranslation_apply, bilinForm_div, phase, point, exp_int_mul]
variable (hf : f ∈ thetaFunctions j (N • E))
include hf
theorem torsionTranslation_congr (congr : (Int.cast ∘ a : _ → ZMod (2 * N)) = Int.cast ∘ b) :
    torsionTranslation N a E f = torsionTranslation N b E f := by
  obtain ⟨m, rfl⟩ := ZMod.exists_eq_add_nsmul_of_intCast_comp_eq congr
  have N_ne := NeZero.ne N
  have form : bilinForm (N • E) ((↑) ∘ (2 • m)) (a · / N : _ → ℝ) = 2 * (m ⬝ᵥ E *ᵥ a : ℤ) := by
    simpa [Function.comp_def, two_smul, two_mul, N_ne] using bilinForm_div N (m + m) a 1 N
  calc _ = torsionTranslation N a E (twistedTranslation (N • E) ((↑) ∘ (2 • m)) f) := by
        rw [twistedTranslation_eq_self hf]
    _ = twistedTranslation (N • E) ((a · / N : _ → ℝ) + (↑) ∘ (2 • m)) f := by
        rw [torsionTranslation, twistedTranslation_twistedTranslation, form,
          exp_eq_one_iff.2 ⟨m ⬝ᵥ E *ᵥ a, by push_cast; ring⟩, one_smul]
    _ = _ := congrArg (twistedTranslation _ · f) (funext (by simp [field]))
variable (a) in
theorem torsionTranslation_mem (skew : Eᵀ = -E) :
    torsionTranslation N a E f ∈ thetaFunctions j (N • E) :=
  twistedTranslation_mem_of_integral (n := (a ⬝ᵥ E *ᵥ ·)) (by simp [skew]) hf fun l => by
    simpa [NeZero.ne N] using! bilinForm_div N a l N 1
end Heisenberg
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι) {M : ℕ}
  {f : (ι ⊕ ι → ℝ) → ℂ}
theorem thetaBasis_zero (x) : τ.thetaBasis M x 0 = τ.theta (M • x) 0 := by
  rw [thetaBasis, unitaryThetaVector, ThetaChar.toReal_zero, unitaryTheta_zero_left]
theorem torsionTranslation_thetaBasis_zero (c : ThetaChar ι M) :
    (torsionTranslation (M ^ 2) (fun s => (c s).val) (-J ι ℤ)) (τ.thetaBasis M · 0) = (τ.thetaBasis M · c) := by
  simp only [thetaBasis_zero, torsionTranslation_comp_nsmul (τ.theta · 0),
    ← unitaryTheta_eq_twistedTranslation]
  rfl
variable [NeZero M]
theorem thetaBasis_raiseLevel {N : ℕ} (dvd : N ∣ M) (x) (c : ThetaChar ι N) :
    τ.thetaBasis M x (c.raiseLevel M) = τ.unitaryThetaVector N (M • x) c :=
  τ.unitaryThetaVector_raiseLevel dvd _ c
theorem exists_torsionTranslation_thetaBasis_eq (b : ι ⊕ ι → ℤ) (c : ThetaChar ι M) : ∃ k : ℕ,
    (torsionTranslation (M ^ 2) b (-J ι ℤ)) (τ.thetaBasis M · c) = thetaRootOfUnity M ^ k • (τ.thetaBasis M · (c + (↑) ∘ b)) := by
  refine (exists_twistedTranslation_unitaryThetaVector_eq b c).imp fun k law => ?_
  simp only [thetaBasis, torsionTranslation_comp_nsmul (τ.unitaryThetaVector M · c), law]
  rfl
theorem torsionTranslation_row_thetaBasis (t) (c : ThetaChar ι M) :
    (torsionTranslation (M ^ 2) (M • -J ι ℤ t) (-J ι ℤ)) (τ.thetaBasis M · c) = ZMod.stdAddChar (c t) • (τ.thetaBasis M · c) := by
  simp only [thetaBasis, unitaryThetaVector, bilinForm_neg_J_row, c.stdAddChar_apply,
    torsionTranslation_nsmul (τ.unitaryTheta_mem_thetaFunctions _)]
  cases t <;> simp [J, dotProduct, mul_right_comm]
end SiegelSpace
end
end
