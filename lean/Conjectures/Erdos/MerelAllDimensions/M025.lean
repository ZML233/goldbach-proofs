import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M014
import Conjectures.Erdos.MerelAllDimensions.M024

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Polynomial.Norm.Growth
section
namespace MvPolynomial
variable {σ : Type*} [Fintype σ]
theorem isBigO_eval {P : MvPolynomial σ ℂ} {d : ℕ} (degree : P.totalDegree ≤ d) {α : Type*}
    (ξ : α → σ → ℂ) : (fun x ↦ eval (ξ x) P) =O[⊤] fun x ↦ (1 + ‖ξ x‖) ^ d := by
  simp only [eval_eq']
  refine .fun_sum fun m mem ↦ .const_mul_left (.of_norm_le fun x ↦ ?_) _
  calc _ = ∏ i, ‖ξ x i‖ ^ m i := by simp
    _ ≤ ∏ i, (1 + ‖ξ x‖) ^ m i := by grw [norm_le_pi_norm, ← zero_le_one, zero_add]
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
      exact pow_le_pow_right₀ (by simp) ((le_totalDegree mem).trans degree)
open scoped FourierTransform in
theorem norm_coeff_mul_pow_le {P : MvPolynomial σ ℂ} {ρ B : ℝ} (nonneg : 0 ≤ ρ)
    (eval_le : ∀ z : σ → ℂ, (∀ j, ‖z j‖ = ρ) → ‖eval z P‖ ≤ B) (ν : σ →₀ ℕ) :
    ‖P.coeff ν‖ * ρ ^ ν.degree ≤ B := by
  have series (t : σ → ℝ) :
      HasSum (fun m : σ →₀ ℕ ↦ P.coeff m * ρ ^ m.degree * 𝐞 (∑ j, (m j : ℤ) * t j))
        (eval (fun j ↦ (ρ * 𝐞 (t j) : ℂ)) P) := by
    have monomial (m : σ →₀ ℕ) : ∏ j, (𝐞 (t j) : ℂ) ^ m j = 𝐞 (∑ j, (m j : ℤ) * t j) := by
      simp [Real.fourierChar_apply, Finset.mul_sum, Finset.sum_mul, Complex.exp_sum,
        ← Complex.exp_nat_mul, mul_assoc, mul_left_comm]
    simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, monomial,
      Finsupp.degree_eq_sum, mul_assoc]
    exact hasSum_sum_of_ne_finset_zero (by simp +contextual)
  have injective : Function.Injective fun (m : σ →₀ ℕ) j ↦ (m j : ℤ) :=
    Nat.cast_injective.comp_left.comp DFunLike.coe_injective
  simpa [abs_of_nonneg nonneg] using
    TorusFourier.norm_le_of_hasSum injective (fun t ↦ ⟨_, series t, eval_le _ (by simp [nonneg])⟩) ν
end MvPolynomial
end

-- Lib.Analysis.PolyBounded
section
open Asymptotics Filter
variable {α β E V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W] {l : Filter α}
  {w : α → W}
def IsPolyBounded [Norm E] (l : Filter α) (f : α → E) (w : α → W) : Prop :=
  ∃ N : ℕ, f =O[l] fun x => (1 + ‖w x‖) ^ N
theorem isPolyBounded_self : IsPolyBounded l w w := ⟨1, .of_norm_le (by simp)⟩
theorem isPolyBounded_const [Norm E] (c : E) : IsPolyBounded l (fun _ => c) w :=
  ⟨0, .of_bound ‖c‖ (by simp)⟩
theorem isPolyBounded_principal [Norm E] {f : α → E} {S : Set α} :
    IsPolyBounded (𝓟 S) f w ↔ ∃ (C : ℝ) (k : ℕ), ∀ x ∈ S, ‖f x‖ ≤ C * (1 + ‖w x‖) ^ k := by
  rw [exists_comm]
  simp [IsPolyBounded, isBigO_principal, abs_of_nonneg, add_nonneg]
theorem isPolyBounded_top [Norm E] {f : α → E} :
    IsPolyBounded ⊤ f w ↔ ∃ (C : ℝ) (k : ℕ), ∀ x, ‖f x‖ ≤ C * (1 + ‖w x‖) ^ k := by
  simpa using isPolyBounded_principal (S := .univ)
namespace IsPolyBounded
theorem eventually_atTop [Norm E] {f : α → E} (hf : IsPolyBounded l f w) :
    ∀ᶠ N : ℕ in atTop, f =O[l] fun x => (1 + ‖w x‖) ^ N := by
  obtain ⟨M, growth⟩ := hf
  filter_upwards [eventually_ge_atTop M] with N hN
  exact growth.trans (.pow_of_le_right (.of_forall (by simp)) hN)
theorem exists_le_pow [Norm E] {f : α → E} (hf : IsPolyBounded ⊤ f w) :
    ∃ N : ℕ, ∀ x T, 2 ≤ T → ‖w x‖ ≤ T → ‖f x‖ ≤ T ^ N := by
  obtain ⟨C, N, le⟩ := isPolyBounded_top.1 hf
  obtain ⟨M, lt⟩ := pow_unbounded_of_one_lt C one_lt_two
  refine ⟨M + 2 * N, fun x T two_le w_le => ?_⟩
  have C_le : C ≤ T ^ M := by grw [lt, two_le]
  have base_le : 1 + ‖w x‖ ≤ T ^ 2 := by nlinarith [two_le, w_le]
  grw [le x, C_le, base_le, pow_add, pow_mul]
theorem congr [Norm E] {f g : α → E} (hf : IsPolyBounded l f w) (eq : f =ᶠ[l] g) :
    IsPolyBounded l g w :=
  hf.imp fun _ => eq.symm.trans_isBigO
theorem of_isBigO [Norm E] {f : α → E} {g : α → V} (hg : IsPolyBounded l g w) (le : f =O[l] g) :
    IsPolyBounded l f w :=
  hg.imp fun _ => le.trans
theorem of_le [Norm E] {f : α → E} {g : α → ℝ} (hg : IsPolyBounded l g w)
    (le : ∀ᶠ x in l, ‖f x‖ ≤ g x) : IsPolyBounded l f w :=
  hg.of_isBigO (.of_norm_eventuallyLE le)
protected theorem norm [SeminormedAddCommGroup E] {f : α → E} (hf : IsPolyBounded l f w) :
    IsPolyBounded l (fun x => ‖f x‖) w :=
  hf.of_isBigO (isBigO_refl f l).norm_left
theorem add [SeminormedAddCommGroup E] {f g : α → E} (hf : IsPolyBounded l f w)
    (hg : IsPolyBounded l g w) : IsPolyBounded l (fun x => f x + g x) w := by
  obtain ⟨N, hf, hg⟩ := (hf.eventually_atTop.and hg.eventually_atTop).exists
  exact ⟨N, hf.add hg⟩
theorem mul [SeminormedRing E] {f g : α → E} (hf : IsPolyBounded l f w)
    (hg : IsPolyBounded l g w) : IsPolyBounded l (fun x => f x * g x) w := by
  obtain ⟨M, hf⟩ := hf
  obtain ⟨N, hg⟩ := hg
  exact ⟨M + N, by simpa only [pow_add] using hf.mul hg⟩
theorem const_mul [SeminormedRing E] {f : α → E} (hf : IsPolyBounded l f w) (c : E) :
    IsPolyBounded l (fun x => c * f x) w :=
  (isPolyBounded_const c).mul hf
theorem pow [SeminormedRing E] {f : α → E} (hf : IsPolyBounded l f w) (N : ℕ) :
    IsPolyBounded l (fun x => f x ^ N) w := by
  obtain ⟨M, hf⟩ := hf
  exact ⟨M * N, by simpa only [pow_mul] using hf.pow N⟩
theorem sum {ι : Type*} [SeminormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, IsPolyBounded l (f i) w) : IsPolyBounded l (fun x => ∑ i ∈ s, f i x) w := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction f (IsPolyBounded l · w) (fun _ _ => add) (isPolyBounded_const 0) hf
theorem comp_tendsto [Norm E] {l' : Filter β} {v : β → V} {f : β → E} (hf : IsPolyBounded l' f v)
    {g : α → β} (tendsto : Tendsto g l l') (hg : IsPolyBounded l (fun x => v (g x)) w) :
    IsPolyBounded l (fun x => f (g x)) w :=
  have ⟨N, growth⟩ := hf
  (((isPolyBounded_const 1).add hg.norm).pow N).of_isBigO (growth.comp_tendsto tendsto)
theorem comp [Norm E] {v : β → V} {f : β → E} (hf : IsPolyBounded ⊤ f v) {g : α → β}
    (hg : IsPolyBounded l (fun x => v (g x)) w) : IsPolyBounded l (fun x => f (g x)) w :=
  hf.comp_tendsto tendsto_top hg
theorem apply {ι : Type*} [Fintype ι] [SeminormedAddCommGroup E] {f : α → ι → E}
    (hf : IsPolyBounded l f w) (i : ι) : IsPolyBounded l (fun x => f x i) w :=
  hf.imp fun _ growth => isBigO_pi.1 growth i
theorem pi {ι : Type*} [Fintype ι] [SeminormedAddCommGroup E] {f : α → ι → E}
    (hf : ∀ i, IsPolyBounded l (f · i) w) : IsPolyBounded l f w := by
  obtain ⟨N, growth⟩ := (eventually_all.2 fun i => (hf i).eventually_atTop).exists
  exact ⟨N, isBigO_pi.2 growth⟩
theorem aeval_mvPolynomial {k σ : Type*} [CommRing k] [Algebra k ℂ] [Fintype σ] {f : α → σ → ℂ}
    (hf : IsPolyBounded l f w) (P : MvPolynomial σ k) :
    IsPolyBounded l (fun x => P.aeval (f x)) w := by
  simp only [← MvPolynomial.aeval_map_algebraMap ℂ _ P]
  exact .comp ⟨_, MvPolynomial.isBigO_eval le_rfl id⟩ hf
end IsPolyBounded
theorem LinearMap.isPolyBounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup E] [NormedSpace ℝ E] (L : F →ₗ[ℝ] E)
    {l : Filter F} : IsPolyBounded l L fun x => x :=
  isPolyBounded_self.of_isBigO (L.toContinuousLinearMap.isBigO_id l)
theorem isPolyBounded_dslope {t : ℂ → ℂ} {a : ℂ} (ht : DifferentiableAt ℂ t a) :
    IsPolyBounded ⊤ (fun u ↦ ‖dslope t a u‖ * (1 + ‖u‖)) t := by
  set k := dslope t a
  obtain ⟨ε, pos, bounded⟩ := Metric.continuousAt_iff.1 (continuousAt_dslope_same.2 ht) 1 one_pos
  have mul_le (u) : ‖k u‖ * ‖u - a‖ ≤ ‖t u‖ + ‖t a‖ := by
    simpa [← sub_smul_dslope t a u, mul_comm] using norm_sub_le (t u) (t a)
  have k_le (u) : ‖k u‖ ≤ ‖k a‖ + 1 + ε⁻¹ * (‖t u‖ + ‖t a‖) := by
    obtain small | large := lt_or_ge (dist u a) ε
    · exact le_add_of_le_of_nonneg (norm_lt_of_mem_ball (bounded small)).le (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ((le_inv_mul_iff₀ pos).2 ?_)
      grw [large, ← mul_le, dist_eq_norm, mul_comm]
  have gauge : IsPolyBounded ⊤ t t := isPolyBounded_self
  have base := gauge.norm.add (isPolyBounded_const ‖t a‖)
  have slope : IsPolyBounded ⊤ k t := .of_le
    ((isPolyBounded_const (‖k a‖ + 1)).add (base.const_mul ε⁻¹)) (.of_forall k_le)
  refine .of_le (g := fun u ↦ ‖k u‖ * (1 + ‖a‖) + (‖t u‖ + ‖t a‖))
    ((slope.norm.mul (isPolyBounded_const (1 + ‖a‖))).add base)
    (.of_forall fun u ↦ ?_)
  grw [Real.norm_of_nonneg (by positivity), ← mul_le, norm_le_insert' u a, ← mul_add, add_assoc]
end

-- Lib.Polynomial.Norm.Exhaustion
section
open Metric Set
namespace MvPolynomial
theorem isOpen_eval_ne_zero {𝕜 σ : Type*} [RCLike 𝕜] (h : MvPolynomial σ 𝕜) :
    IsOpen {ξ | eval ξ h ≠ 0} :=
  isOpen_ne_fun (continuous_eval h) continuous_const
section
variable {k σ : Type*} [CommRing k] [Algebra k ℂ] [Fintype σ] (Δ : MvPolynomial σ k) (ξ : σ → ℂ)
noncomputable def exhaustion : ℝ := 2 + ‖ξ‖ + ‖aeval ξ Δ‖⁻¹
theorem two_le_exhaustion : 2 ≤ Δ.exhaustion ξ := by
  rw [exhaustion, add_assoc]
  exact le_add_of_nonneg_right (by positivity)
theorem one_le_exhaustion : 1 ≤ Δ.exhaustion ξ := one_le_two.trans (Δ.two_le_exhaustion ξ)
theorem exhaustion_pos : 0 < Δ.exhaustion ξ := one_pos.trans_le (Δ.one_le_exhaustion ξ)
theorem one_add_norm_le_exhaustion : 1 + ‖ξ‖ ≤ Δ.exhaustion ξ :=
  le_add_of_le_of_nonneg (by linarith) (by positivity)
theorem inv_norm_aeval_le_exhaustion : ‖aeval ξ Δ‖⁻¹ ≤ Δ.exhaustion ξ :=
  le_add_of_nonneg_left (by positivity)
theorem isPolyBounded_exhaustion {X : Type*} {l : Filter X} (g : X → σ → ℂ) :
    IsPolyBounded l g fun x ↦ Δ.exhaustion (g x) :=
  isPolyBounded_self.of_le <| .of_forall fun x ↦ by linarith [Δ.one_add_norm_le_exhaustion (g x)]
theorem exists_isPolyBounded_mul_pow {X V : Type*} [SeminormedAddCommGroup V] {g : X → σ → ℂ}
    {f : X → V} (hf : IsPolyBounded ⊤ f (Δ.exhaustion <| g ·)) :
    ∃ N : ℕ, IsPolyBounded ⊤ (fun x ↦ ‖f x‖ * ‖aeval (g x) Δ‖ ^ N) g := by
  obtain ⟨N, f_le⟩ := hf.exists_le_pow
  have cleared : IsPolyBounded ⊤ (fun x ↦ (2 + ‖g x‖) * ‖aeval (g x) Δ‖ + 1) g :=
    (((isPolyBounded_const 2).add isPolyBounded_self.norm).mul
      (isPolyBounded_self.aeval_mvPolynomial _).norm).add (isPolyBounded_const 1)
  refine ⟨N, (cleared.pow N).of_le (.of_forall fun x ↦ ?_)⟩
  have pos := Δ.exhaustion_pos (g x)
  calc _ ≤ (Δ.exhaustion (g x) * ‖aeval (g x) Δ‖) ^ N := by
        grw [Real.norm_of_nonneg (by positivity), mul_pow,
          f_le x _ (Δ.two_le_exhaustion _) (abs_of_pos pos).le]
    _ ≤ _ := by grw [exhaustion, add_mul, inv_mul_le_one]
variable {Δ ξ} in
theorem exhaustion_le_two_mul {ρ : ℝ} {a : ℕ} (ne : aeval ξ Δ ≠ 0) (ρ_ge : Δ.exhaustion ξ ≤ ρ)
    (growth : ∀ ζ : σ → ℂ, ‖ζ‖ ≤ ρ → ‖aeval ζ Δ‖ ≤ ρ ^ a)
    {η : σ → ℂ} (hη : η ∈ ball ξ (ρ ^ (a + 3))⁻¹) : aeval η Δ ≠ 0 ∧ Δ.exhaustion η ≤ 2 * ρ := by
  have Δ_pos := norm_pos_iff.2 ne
  have ξ_le : 1 + ‖ξ‖ ≤ ρ := (Δ.one_add_norm_le_exhaustion ξ).trans ρ_ge
  have two_le : 2 ≤ ρ := (Δ.two_le_exhaustion ξ).trans ρ_ge
  have inv_le : ρ⁻¹ ≤ ‖aeval ξ Δ‖ :=
    inv_le_of_inv_le₀ Δ_pos ((Δ.inv_norm_aeval_le_exhaustion ξ).trans ρ_ge)
  have bound (ζ) (hζ : ζ ∈ ball ξ 1) : ‖aeval ζ Δ‖ ≤ ρ ^ a :=
    growth ζ (by linarith [norm_lt_of_mem_ball hζ])
  have near : 4 * ρ ^ a * ‖η - ξ‖ ≤ ‖aeval ξ Δ‖ := by
    grw [show 4 ≤ ρ ^ 2 by nlinarith, mem_ball_iff_norm.1 hη, ← inv_le]
    exact le_of_eq (by field)
  have mem : η ∈ ball ξ 1 :=
    ball_subset_ball (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))) hη
  have analytic : AnalyticOnNhd ℂ (aeval · Δ) (ball ξ 1) :=
    .aeval_mvPolynomial (analyticOnNhd_pi_iff.1 analyticOnNhd_id) Δ
  have schwarz : ‖aeval η Δ - aeval ξ Δ‖ ≤ 2 * ρ ^ a / 1 * ‖η - ξ‖ :=
    SeveralVariables.norm_sub_le_of_forall_mem_ball_norm_le analytic.differentiableOn bound mem
  have half_le : ‖aeval ξ Δ‖ / 2 ≤ ‖aeval η Δ‖ := by
    linarith [norm_le_insert (aeval η Δ) (aeval ξ Δ)]
  have doubles : ‖aeval η Δ‖⁻¹ ≤ 2 * ‖aeval ξ Δ‖⁻¹ := by grw [← half_le, inv_div, div_eq_mul_inv]
  unfold exhaustion at ρ_ge ⊢
  exact ⟨norm_pos_iff.1 (by linarith), by linarith [norm_lt_of_mem_ball mem, norm_nonneg ξ]⟩
theorem exists_exhaustion_le_two_mul : ∃ c : ℕ, ∀ {ξ} {ρ : ℝ}, aeval ξ Δ ≠ 0 → Δ.exhaustion ξ ≤ ρ →
    ∀ η ∈ ball ξ (ρ ^ c)⁻¹, aeval η Δ ≠ 0 ∧ Δ.exhaustion η ≤ 2 * ρ := by
  have growth : IsPolyBounded ⊤ (aeval · Δ) id := isPolyBounded_self.aeval_mvPolynomial Δ
  obtain ⟨a, le⟩ := growth.exists_le_pow
  exact ⟨a + 3, fun ne ρ_ge _ ↦
    exhaustion_le_two_mul ne ρ_ge (le · _ ((Δ.two_le_exhaustion _).trans ρ_ge))⟩
end
variable {𝕜 σ : Type*} [RCLike 𝕜] [Fintype σ] {h : MvPolynomial σ 𝕜} {ξ : σ → 𝕜} {R : ℝ}
noncomputable def smoothExhaustion (h : MvPolynomial σ 𝕜) (ξ : σ → 𝕜) : ℝ :=
  ‖(eval ξ h)⁻¹‖ ^ 2 + ∑ i, ‖ξ i‖ ^ 2
theorem smoothExhaustion_le (Δ : MvPolynomial σ ℂ) (ξ : σ → ℂ) :
    Δ.smoothExhaustion ξ ≤ (Fintype.card σ + 1) * Δ.exhaustion ξ ^ 2 := by
  grw [smoothExhaustion, norm_inv, ← aeval_eq_eval, inv_norm_aeval_le_exhaustion,
    Finset.sum_le_card_nsmul _ _ (Δ.exhaustion ξ ^ 2) fun i _ ↦ by
      grw [norm_le_pi_norm, ← one_add_norm_le_exhaustion, ← zero_le_one, zero_add]]
  simp [add_mul, add_comm]
theorem norm_le_of_smoothExhaustion_le (one_le : 1 ≤ R) (le : h.smoothExhaustion ξ ≤ R) :
    ‖eval ξ h‖⁻¹ ≤ R ∧ ‖ξ‖ ≤ R := by
  have of_sq {a : ℝ} (sq_le : a ^ 2 ≤ h.smoothExhaustion ξ) : a ≤ R := by nlinarith
  refine ⟨norm_inv (eval ξ h) ▸ of_sq (le_add_of_nonneg_right (by positivity)),
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ of_sq ?_⟩
  exact le_add_of_nonneg_of_le (by positivity)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖ξ j‖) (Finset.mem_univ i))
variable (h) in
theorem contDiffOn_smoothExhaustion {n : WithTop ℕ∞} :
    ContDiffOn ℝ n h.smoothExhaustion {ξ | eval ξ h ≠ 0} := by
  have smooth : ContDiff ℝ n (eval · h) :=
    ((AnalyticOnNhd.eval_mvPolynomial h).contDiff (n := n)).restrict_scalars ℝ
  exact ((smooth.contDiffOn.inv fun _ ↦ id).norm_sq 𝕜).add
    (ContDiff.sum fun i _ ↦ .norm_sq 𝕜 (by fun_prop)).contDiffOn
variable (h R) in
theorem isCompact_smoothExhaustion_le :
    IsCompact {ξ ∈ {ξ | eval ξ h ≠ 0} | h.smoothExhaustion ξ ≤ R} := by
  have eq : {ξ ∈ {ξ | eval ξ h ≠ 0} | h.smoothExhaustion ξ ≤ R} =
      {ξ | 1 ≤ (R - ∑ i, ‖ξ i‖ ^ 2) * ‖eval ξ h‖ ^ 2} := by
    ext ξ
    obtain zero | ne := eq_or_ne (eval ξ h) 0
    · simp [zero]
    · have pos : 0 < ‖eval ξ h‖ ^ 2 := by positivity
      simp [smoothExhaustion, ne, ← le_sub_iff_add_le, inv_le_iff_one_le_mul₀ pos]
  refine isCompact_of_isClosed_isBounded ?_ (isBounded_iff_forall_norm_le.2 ⟨max 1 R, fun ξ hξ ↦
    (norm_le_of_smoothExhaustion_le (le_max_left ..) (le_max_of_le_right hξ.2)).2⟩)
  have continuous := continuous_eval h
  rw [eq]
  exact isClosed_le continuous_const (by fun_prop)
end MvPolynomial
end

-- Lib.Complex.Variety.Point
alias Up0237_continuous_apply := continuous_apply
section
open AlgHom MvPolynomial Topology
abbrev ComplexPoint (k A : Type*) [CommRing k] [Algebra k ℂ] [CommRing A] [Algebra k A] :=
  A →ₐ[k] ℂ
namespace ComplexPoint
variable {k A B : Type*} [CommRing k] [Algebra k ℂ] [CommRing A] [Algebra k A] [CommRing B]
  [Algebra k B]
noncomputable instance : TopologicalSpace (ComplexPoint k A) :=
  .induced (fun x a ↦ x a) Pi.topologicalSpace
theorem isClosedEmbedding_coe :
    IsClosedEmbedding fun (x : ComplexPoint k A) (a : A) ↦ x a := by
  refine ⟨⟨⟨rfl⟩, DFunLike.coe_injective⟩, ?_⟩
  convert (LinearMap.isClosed_range_coe A ℂ (.id k)).inter (MonoidHom.isClosed_range_coe A ℂ)
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x ↦ ⟨⟨x.toLinearMap, rfl⟩, x, rfl⟩) ?_
  rintro _ ⟨⟨L, rfl⟩, M, eq⟩
  exact ⟨.ofLinearMap L (by simp [← eq]) (by simp [← eq]), rfl⟩
instance : T2Space (ComplexPoint k A) := isClosedEmbedding_coe.isEmbedding.t2Space
theorem continuous_apply (a : A) : Continuous fun x : ComplexPoint k A ↦ x a :=
  (Up0237_continuous_apply a).comp isClosedEmbedding_coe.continuous
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {f : Y → ComplexPoint k A} :
    Continuous f ↔ ∀ a, Continuous fun y ↦ f y a :=
  isClosedEmbedding_coe.isInducing.continuous_iff.trans continuous_pi_iff
theorem tendsto_iff {Y : Type*} {l : Filter Y} {f : Y → ComplexPoint k A} {x : ComplexPoint k A} :
    Filter.Tendsto f l (𝓝 x) ↔ ∀ a, Filter.Tendsto (fun y ↦ f y a) l (𝓝 (x a)) :=
  isClosedEmbedding_coe.isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds
theorem continuous_comp (f : A →ₐ[k] B) :
    Continuous fun x : ComplexPoint k B ↦ x.comp f :=
  continuous_iff.2 fun a ↦ continuous_apply (f a)
theorem isCompact_of_norm_le {S : Set (ComplexPoint k A)} (closed : IsClosed S)
    (bound : ∀ a, ∃ M, ∀ x ∈ S, ‖x a‖ ≤ M) : IsCompact S := by
  choose M le using bound
  have tychonoff := (isClosedEmbedding_coe (k := k)).isCompact_preimage
    (isCompact_univ_pi fun a ↦ isCompact_closedBall 0 (M a))
  exact tychonoff.of_isClosed_subset closed fun x hx a _ ↦ mem_closedBall_zero_iff.2 (le a x hx)
theorem isProperMap_of_norm_le {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    [CompactlyCoherentSpace Z] {p : ComplexPoint k A → Z} (hp : Continuous p)
    (bound : ∀ a, ∃ g : Z → ℝ, Continuous g ∧ ∀ x, ‖x a‖ ≤ g (p x)) : IsProperMap p := by
  refine isProperMap_iff_isCompact_preimage.2
    ⟨hp, fun K hK ↦ isCompact_of_norm_le (hK.isClosed.preimage hp) fun a ↦ ?_⟩
  obtain ⟨g, hg, le⟩ := bound a
  obtain ⟨R, largest⟩ := hK.bddAbove_image hg.continuousOn
  exact ⟨R, fun x hx ↦ (le x).trans (largest ⟨p x, hx, rfl⟩)⟩
theorem continuous_aeval {ι : Type*} (P : MvPolynomial ι k) :
    Continuous fun ξ : ι → ℂ ↦ aeval ξ P := by
  simpa only [aeval_def, eval_map] using continuous_eval (map (algebraMap k ℂ) P)
theorem isPolyBounded_apply_of_isIntegralElem {σ : Type*} [Fintype σ] {z : σ → B} {b : B}
    (integral : (aeval (R := k) z).toRingHom.IsIntegralElem b) :
    IsPolyBounded ⊤ (fun x : ComplexPoint k B ↦ x b) (· ∘ z) := by
  obtain ⟨m, Q, cauchy⟩ := integral.exists_norm_le ℂ
  have growth (i) : IsPolyBounded ⊤ (fun x : ComplexPoint k B ↦ x (aeval z (Q i))) (· ∘ z) := by
    simpa only [comp_aeval_apply] using! isPolyBounded_self.aeval_mvPolynomial _
  exact (IsPolyBounded.sum fun i _ ↦ (growth i).norm).of_le (.of_forall (cauchy ·))
theorem isClosed_zeroLocus {k ι : Type*} [Field k] [Algebra k ℂ] (I : Ideal (MvPolynomial ι k)) :
    IsClosed (zeroLocus ℂ I) := by
  simp only [zeroLocus, Set.ofPred_forall]
  exact isClosed_biInter fun P _ ↦ isClosed_eq (continuous_aeval P) continuous_const
theorem isClosedEmbedding_generators {ι : Type*} [Finite ι] {y : ι → A}
    (hy : Algebra.adjoin k (Set.range y) = ⊤) :
    IsClosedEmbedding fun (x : ComplexPoint k A) (i : ι) ↦ x (y i) := by
  have proper : IsProperMap fun (x : ComplexPoint k A) i ↦ x (y i) := by
    refine isProperMap_of_norm_le (continuous_pi fun i => continuous_apply (y i)) fun a ↦ ?_
    obtain ⟨P, rfl : aeval y P = a⟩ := (Algebra.adjoin_range_eq_range_aeval k y).le (hy.ge trivial)
    exact ⟨(‖aeval · P‖), (continuous_aeval P).norm, fun x ↦ by rw [comp_aeval_apply]⟩
  refine .of_continuous_injective_isClosedMap proper.continuous (fun x x' same ↦ ?_)
    proper.isClosedMap
  exact AlgHom.ext_of_adjoin_eq_top hy (Set.forall_mem_range.2 (congrFun same))
instance [Algebra.FiniteType k A] : PolishSpace (ComplexPoint k A) := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  exact (isClosedEmbedding_generators (y := ((↑) : s → A)) (by simpa using hs)).polishSpace
theorem isHomeomorph_aeval (k σ : Type*) [CommRing k] [Algebra k ℂ] :
    IsHomeomorph (aeval : (σ → ℂ) → ComplexPoint k (MvPolynomial σ k)) :=
  isHomeomorph_iff_exists_inverse.2 ⟨continuous_iff.2 continuous_aeval, (· ∘ X),
    fun ξ ↦ funext (aeval_X ξ), fun x ↦ (aeval_unique x).symm, continuous_pi fun i => continuous_apply (X i)⟩
variable [Algebra A B] [IsScalarTower k A B]
theorem range_domRestrict_away (c : A) [IsLocalization.Away c B] :
    Set.range (domRestrict A : ComplexPoint k B → _) = {x | x c ≠ 0} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((IsLocalization.Away.algebraMap_isUnit c).map y).ne_zero
  · intro hx
    exact ⟨IsLocalization.Away.liftAlgHom c (Ne.isUnit hx), AlgHom.ext (by simp [domRestrict])⟩
theorem isEmbedding_domRestrict (S : Submonoid A) [IsLocalization S B] :
    IsEmbedding (domRestrict A : ComplexPoint k B → _) := by
  let π : ComplexPoint k B → _ := domRestrict A
  refine IsInducing.isEmbedding (isInducing_iff_nhds.2 fun y ↦ ?_)
  refine ((continuous_comp _).tendsto y).le_comap.antisymm
    (Filter.tendsto_id'.1 (tendsto_iff.2 fun b ↦ ?_))
  obtain ⟨⟨a, s⟩, hb⟩ := IsLocalization.surj S b
  have ne (x) : π x s ≠ 0 := ((IsLocalization.map_units B s).map x).ne_zero
  have value (x : ComplexPoint k B) : x b = π x a / π x s :=
    eq_div_of_mul_eq (ne x) ((map_mul ..).symm.trans (congrArg x hb))
  have restricted := tendsto_iff.1 (Filter.tendsto_comap (f := π) (x := 𝓝 (π y)))
  simpa only [value] using! (restricted a).div (restricted s) (ne y)
variable {k' K K' : Type*} [CommRing k'] [CommRing K] [CommRing K'] [Algebra k' ℂ] [Algebra k k']
  [Algebra k K] [Algebra k' K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k k' ℂ]
  [IsScalarTower k k' K'] [IsScalarTower k K K'] {R : Subalgebra k K} {R' : Subalgebra k' K'}
noncomputable def restrict (le : Set.MapsTo (algebraMap K K') R R') :
    C(ComplexPoint k' R', ComplexPoint k R) where
  toFun y := (y.restrictScalars k).comp <|
    ((IsScalarTower.toAlgHom k K K').comp R.val).codRestrict (R'.restrictScalars k) fun a ↦ le a.2
  continuous_toFun := continuous_iff.2 fun a ↦ continuous_apply (⟨_, le a.2⟩ : R')
end ComplexPoint
end

-- Lib.Complex.Holomorphic.ExponentialType
section
open Asymptotics Complex Filter Metric Set Topology
namespace Complex
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {F : ℂ → V} {M : ℝ} {ζ : ℂ}
theorem norm_le_of_norm_ofReal_le (holomorphic : ∀ ζ : ℂ, 0 ≤ ζ.im → DifferentiableAt ℂ F ζ)
    (growth : IsPolyBounded (𝓟 {ζ | 0 ≤ ζ.im}) F id) (axis : ∀ r : ℝ, ‖F r‖ ≤ M)
    (hζ : 0 ≤ ζ.im) : ‖F ζ‖ ≤ M := by
  have upper {z : ℂ} (re : 0 ≤ z.re) (im : 0 ≤ z.im) : 0 ≤ (z ^ 2).im := by
    rw [sq, mul_im]
    positivity
  have differentiable : DiffContOnCl ℂ (fun z ↦ F (z ^ 2)) (Ioi 0 ×ℂ Ioi 0) :=
    DifferentiableOn.diffContOnCl fun z hz ↦ by
      rw [closure_reProdIm, closure_Ioi] at hz
      have := holomorphic _ (upper hz.1 hz.2)
      exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  obtain ⟨N, polynomial⟩ : IsPolyBounded (𝓟 (Ioi 0 ×ℂ Ioi 0)) (fun z ↦ F (z ^ 2)) id :=
    growth.comp_tendsto (tendsto_principal_principal.2 fun z hz ↦ upper hz.1.le hz.2.le)
      (isPolyBounded_self.pow 2)
  have order : (fun z ↦ F (z ^ 2)) =O[𝓟 (Ioi 0 ×ℂ Ioi 0)] fun z ↦ Real.exp (N * ‖z‖) :=
    polynomial.trans <| .of_norm_le fun z ↦ by
      grw [Real.norm_of_nonneg (by positivity), id, add_comm, Real.add_one_le_exp,
        Real.exp_nat_mul]
  obtain ⟨z, re, im, rfl⟩ : ∃ z : ℂ, 0 ≤ z.re ∧ 0 ≤ z.im ∧ z ^ 2 = ζ :=
    ⟨ζ ^ (2⁻¹ : ℂ), by simp only [cpow_inv_two_re, Real.sqrt_nonneg],
      by simp only [cpow_inv_two_im_eq_sqrt hζ, Real.sqrt_nonneg], cpow_ofNat_inv_pow ζ 2⟩
  exact PhragmenLindelof.quadrant_I (f := fun z ↦ F (z ^ 2)) differentiable
    ⟨1, one_lt_two, N, by simpa using order.mono inf_le_right⟩
    (fun r _ ↦ mod_cast axis (r ^ 2))
    (fun r _ ↦ by simpa [mul_pow] using axis (-r ^ (2 : ℕ))) re im
theorem norm_le_of_isPolyBounded {ι : Type*} [Fintype ι] {F : (ι → ℂ) → V}
    (holomorphic : ∀ z, (∀ j, 0 ≤ (z j).im) → DifferentiableAt ℂ F z)
    (growth : IsPolyBounded (𝓟 {z | ∀ j, 0 ≤ (z j).im}) F id)
    (real : ∀ r : ι → ℝ, ‖F (ofReal ∘ r)‖ ≤ M) {z : ι → ℂ}
    (hz : ∀ j, 0 ≤ (z j).im) : ‖F z‖ ≤ M := by
  let w (ζ : ℂ) (j) := (z j).re + ζ * (z j).im
  have upper (ζ : ℂ) (hζ : 0 ≤ ζ.im) (j) : 0 ≤ (w ζ j).im := by simpa [w] using mul_nonneg hζ (hz j)
  have affine : IsPolyBounded (𝓟 {ζ | 0 ≤ ζ.im}) w id :=
    .pi fun j => (isPolyBounded_const _).add (isPolyBounded_self.mul (isPolyBounded_const _))
  have axis (r : ℝ) : ‖F (w r)‖ ≤ M := by simpa [Function.comp_def] using real (re ∘ z + r • im ∘ z)
  have at_I : ‖F (w I)‖ ≤ M := norm_le_of_norm_ofReal_le (F := F ∘ w)
    (fun ζ hζ => (holomorphic _ (upper ζ hζ)).comp ζ (by fun_prop))
    (growth.comp_tendsto (tendsto_principal_principal.2 upper) affine) axis (by simp)
  simpa [w, mul_comm I] using at_I
open Function.Periodic UpperHalfPlane Manifold in
theorem norm_le_mul_exp_of_periodic {F : ℂ → ℂ} {a h : ℝ} (pos : 0 < h)
    (holomorphic : ∀ ζ : ℂ, a < ζ.im → DifferentiableAt ℂ F ζ)
    (periodic : ∀ ζ : ℂ, a < ζ.im → F (ζ + h) = F ζ) (bound : ∀ ζ : ℂ, a < ζ.im → ‖F ζ‖ ≤ M)
    (tendsto : Tendsto F (comap Complex.im atTop) (𝓝 0)) (hζ : a < ζ.im) :
    ‖F ζ‖ ≤ M * Real.exp (-2 * Real.pi * (ζ.im - a) / h) := by
  let f (z : ℍ) := F (z + Complex.I * a)
  let g := UpperHalfPlane.cuspFunction h f
  have above (z : ℍ) : a < (z + Complex.I * a).im := by simpa using z.im_pos
  have period : (f ∘ ofComplex).Periodic h :=
    periodic_comp_ofComplex fun z ↦ by simp [f, ← periodic _ (above z), add_rotate (h : ℂ)]
  have hf : MDiff f := fun z ↦ (differentiableAt_comp_add_const.2
    (holomorphic _ (above z))).mdifferentiableAt.comp z (mdifferentiable_coe z)
  have zero : IsZeroAtImInfty f := tendsto.comp <|
    tendsto_comap_iff.2 (tendsto_comap.atTop_add tendsto_const_nhds)
  have differentiable : DifferentiableOn ℂ g (ball 0 1) :=
    differentiableOn_cuspFunction_ball pos period hf zero.isBoundedAtImInfty
  have centre : g 0 = 0 := zero.cuspFunction_apply_zero pos
  have eq (z : ℍ) : g (qParam h z) = f z := z.eq_cuspFunction pos.ne' period
  have maps : MapsTo g (ball 0 1) (closedBall (g 0) M) := fun q hq => by
    obtain rfl | ne := eq_or_ne q 0
    · exact mem_closedBall_self ((norm_nonneg _).trans (bound ζ hζ))
    · obtain ⟨z, rfl⟩ := exists_qParam_eq pos hq ne
      simpa [centre, eq z] using bound _ (above z)
  let z : ℍ := ⟨ζ - Complex.I * a, by simpa⟩
  simpa [centre, eq z, f, z, norm_qParam] using dist_le_div_mul_dist_of_mapsTo_ball differentiable
    maps (mem_ball_zero_iff.2 (norm_qParam_lt_one pos z.im_pos))
end Complex
end

-- Lib.Valuation.Extension.Finite
section
open FunctionField IsLocalRing Module Polynomial
noncomputable section
namespace ValuationSubring
variable {F L : Type*} [Field F] [Field L] [Algebra F L] {O : ValuationSubring F}
  {U : ValuationSubring L} {x y : L}
theorem LiesOver.isEquiv (hU : U.LiesOver O) :
    O.valuation.IsEquiv (U.valuation.comap (algebraMap F L)) :=
  hU ▸ U.isEquiv_valuation_comap _
section Valuation
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {a : F}
  (hU : U.LiesOver v.valuationSubring)
include hU
theorem LiesOver.comap_isEquiv : (U.valuation.comap (algebraMap F L)).IsEquiv v :=
  (v.isEquiv_valuation_valuationSubring.trans hU.isEquiv).symm
theorem LiesOver.valuation_algebraMap_eq_one_iff : U.valuation (algebraMap F L a) = 1 ↔ v a = 1 :=
  hU.comap_isEquiv.eq_one_iff_eq_one
end Valuation
theorem valuation_algebraMap_lt_one_iff (hU : U.LiesOver O) {a : F} :
    U.valuation (algebraMap F L a) < 1 ↔ O.valuation a < 1 :=
  hU.isEquiv.lt_one_iff_lt_one.symm
theorem LiesOver.algebraMap_mem (hU : U.LiesOver O) (a : O) : algebraMap O L a ∈ U :=
  mem_comap.1 (Eq.ge hU a.2)
theorem exists_valuation_pow_eq (U : ValuationSubring L) (hx : IsAlgebraic F x) :
    ∃ n > 0, ∃ a : F, U.valuation x ^ n = U.valuation (algebraMap F L a) :=
  let ⟨n, a, pos, _, eq⟩ := U.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic hx
  ⟨n, pos, a, eq⟩
theorem exists_liesOver_le {V : ValuationSubring L} (hV : V.IsOver O) : ∃ U ≤ V, U.LiesOver O := by
  obtain ⟨A, subset, lt_one⟩ := exists_composite_valuation_lt_one (algebraMap O L) hV
  exact ⟨V.place.composite A, V.place.composite_le A, liesOver_of_valuation_lt_one subset lt_one⟩
section IntegralClosure
variable (hU : U.LiesOver O)
include hU
theorem integralClosure_subset : (integralClosure O L : Set L) ⊆ U :=
  fun _ ↦ IsOver.mem_of_isIntegral hU.algebraMap_mem
abbrev LiesOver.centre : Ideal (integralClosure O L) :=
  FunctionField.centre _ U (integralClosure_subset hU)
theorem under_centre : hU.centre.under O = maximalIdeal O := by
  ext a
  rw [O.valuation_lt_one_iff, ← valuation_algebraMap_lt_one_iff hU]
  exact mem_centre (integralClosure_subset hU)
theorem isMaximal_centre : hU.centre.IsMaximal :=
  Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := O) _ (under_centre hU ▸ inferInstance)
variable [Algebra.IsAlgebraic F L]
theorem coe_localAt_integralClosure : (localAt (integralClosure O L) U : Set L) = U :=
  (dominates_localAt (integralClosure_subset hU)).subset.antisymm fun x ↦
    ((IsFractionRing.isAlgebraic_iff O F L).2
      (Algebra.IsAlgebraic.isAlgebraic x)).mem_localAt_integralClosure hU.algebraMap_mem
theorem eq_of_centre_le {V : ValuationSubring L} (hV : V.LiesOver O) (le : hU.centre ≤ hV.centre) :
    U = V := by
  have ge := ((isMaximal_centre hU).eq_of_le Ideal.IsPrime.ne_top' le).ge
  exact le_antisymm
    ((coe_localAt_integralClosure hU).ge.trans (localAt_subset_of_centre_le _ _ ge))
    ((coe_localAt_integralClosure hV).ge.trans (localAt_subset_of_centre_le _ _ le))
theorem exists_valuation_sub_lt_one (y : U) :
    ∃ b : integralClosure O L, U.valuation (b - y) < 1 := by
  obtain ⟨s, hs, unit, hsy⟩ := (coe_localAt_integralClosure hU).ge y.2
  obtain ⟨t, m, hm, inverse⟩ :=
    (isMaximal_centre hU).exists_inv ((notMem_centre _ (a := ⟨s, hs⟩)).2 unit)
  obtain rfl : m = 1 - t * ⟨s, hs⟩ := eq_sub_of_add_eq' inverse
  refine ⟨t * ⟨s * y, hsy⟩, ?_⟩
  calc U.valuation (t * (s * y) - y : L) = U.valuation (-y * (1 - t * s) : L) := by ring_nf
    _ < 1 := valuation_mul_lt_one (-y).2 ((mem_centre _).1 hm)
end IntegralClosure
theorem isIntegral_of_forall_liesOver (hx : ∀ U : ValuationSubring L, U.LiesOver O → x ∈ U) :
    IsIntegral O x := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ ?_
  obtain ⟨U, le, hU⟩ := exists_liesOver_le hV
  exact le (hx U hU)
variable (O) in
theorem forall_coeff_minpoly_mem_iff (hx : IsIntegral F x) :
    (∀ i, (minpoly F x).coeff i ∈ O) ↔ ∀ U : ValuationSubring L, U.LiesOver O → x ∈ U := by
  constructor
  · rintro integral U rfl
    exact U.mem_of_root_of_valuation_leadingCoeff_eq_one integral
      (by simp [minpoly.monic hx]) (minpoly.aeval F x)
  · intro regular
    simp [minpoly.isIntegrallyClosed_eq_field_fractions' F
      (O.isIntegral_of_forall_liesOver regular)]
theorem exists_forall_valuation_sub_lt_one [Algebra.IsAlgebraic F L] {σ : Type*} [Finite σ]
    {U : σ → ValuationSubring L} (injective : U.Injective) (hU : ∀ s, (U s).LiesOver O)
    (y : ∀ s, U s) : ∃ x : integralClosure O L, ∀ s, (U s).valuation (x - y s) < 1 := by
  have maximal (s : σ) := isMaximal_centre (hU s)
  have coprime : Pairwise fun s t ↦ IsCoprime (hU s).centre (hU t).centre := fun s t ne ↦
    Ideal.isCoprime_of_isMaximal fun eq ↦ injective.ne ne (eq_of_centre_le (hU s) (hU t) eq.le)
  choose b close using fun s ↦ exists_valuation_sub_lt_one (hU s) (y s)
  obtain ⟨x, hx⟩ := Ideal.exists_forall_sub_mem_ideal coprime b
  exact ⟨x, fun s ↦ by simpa using (U s).valuation.map_add_lt ((mem_centre _).1 (hx s)) (close s)⟩
theorem isAlgebraic_residueField [CharZero L] [Algebra.IsAlgebraic ℚ L] (U : ValuationSubring L)
    (κ : Type*) [Field κ] [Algebra κ (ResidueField U)] :
      Algebra.IsAlgebraic κ (ResidueField U) := by
  have integral {t : U} (ht : IsIntegral ℤ (t : L)) : IsAlgebraic κ (residue U t) :=
    ((isIntegral_algebraMap_iff.1 ht).map_of_comp_eq (Int.castRingHom κ) (residue U)
      (RingHom.ext_int ..)).isAlgebraic
  refine ⟨residue_surjective.forall.2 fun x ↦ ?_⟩
  have algebraic : IsAlgebraic ℤ x.1 :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ L).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨s, hs, unit, hsx⟩ := algebraic.mem_localAt_integralClosure (intCast_mem U) x.2
  lift s to U using U.mem_of_valuation_le_one s unit.le
  have ne : residue U s ≠ 0 := (U.residue_eq_zero_iff_valuation_lt_one s).not.2 unit.not_lt
  exact .of_mul (mem_nonZeroDivisors_of_ne_zero ne) (integral hs) (integral (t := s * x) hsx)
end ValuationSubring
end
end

-- Lib.Valuation.Place.ResIndependent
section
section
namespace FunctionField
end FunctionField
open FunctionField
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {ι : Type*}
  {O : ValuationSubring K} {A B : Subalgebra k K}
open MvPolynomial
variable {u : ι → K}
theorem ValuationSubring.IsOver.isGaussFamily_iff (hO : O.IsOver k) :
    O.valuation.IsGaussFamily k u ↔
      ∀ P : MvPolynomial ι k, P ≠ 0 → O.valuation (aeval u P) = 1 := by
  refine ⟨fun hu P hP ↦ ?_, fun units ↦ ⟨fun i ↦ ?_, fun P d ↦ ?_⟩⟩
  ·
    obtain ⟨d, ne⟩ := ne_zero_iff.1 hP
    exact le_antisymm (O.valuation.map_aeval_le (fun _ ↦ hO.valuation_le_one _) hu.le_one)
      ((hO.valuation_algebraMap ne).ge.trans (hu.coeff_le P d))
  · simpa using (units (X i) (X_ne_zero i)).le
  ·
    obtain rfl | hP := eq_or_ne P 0
    · simp
    · exact units P hP ▸ hO.valuation_le_one _
theorem Valuation.IsGaussFamily.isOver_adjoin (hu : O.valuation.IsGaussFamily k u)
    (hO : O.IsOver k) : O.IsOver (IntermediateField.adjoin k (.range u)) :=
  fun c ↦ (hu.exists_valuation_eq_valuation_algebraMap c.2).elim fun a eq ↦
    O.mem_of_valuation_le eq.le (hO a)
open IntermediateField Set
theorem AlgebraicIndependent.trdeg_adjoin_le_one [Fintype ι] (hu : AlgebraicIndependent k u)
    (dim : Algebra.trdeg k K ≤ Fintype.card ι + 1) : Algebra.trdeg (adjoin k (range u)) K ≤ 1 := by
  rwa [← hu.trdeg_adjoin_add_card, add_comm _ 1, Cardinal.add_nat_le_add_nat_iff] at dim
theorem FunctionField.Dominates.coe_eq_of_isGaussFamily {R : Type*} [CommRing R] [Algebra R K]
    {B : Subalgebra R K} [IsIntegrallyClosedIn B K] (hO : Dominates O B)
    (constants : ∀ c : k, algebraMap k K c ∈ O → algebraMap k K c ∈ B) (mem : ∀ i, u i ∈ B)
    (gauss : O.valuation.IsGaussFamily k u)
    (algebraic : ∀ a : K, IsAlgebraic (adjoin k (range u)) a) : (B : Set K) = O := by
  let F := adjoin k (range u)
  let G := O.comap (algebraMap F K)
  have : FaithfulSMul G K :=
    (faithfulSMul_iff_algebraMap_injective ..).2 (F.val.injective.comp G.subtype_injective)
  have integers (c : G) : algebraMap G K c ∈ B := gauss.mem_of_mem_adjoin (B := B.toSubring) mem
    (by simpa) hO.inv_mem c.1.2 (O.valuation_le_one ⟨_, c.2⟩)
  exact hO.subset.antisymm fun a ha ↦ hO.mem_of_isAlgebraic integers ha
    ((IsFractionRing.isAlgebraic_iff G F K).2 (algebraic a))
theorem FunctionField.Dominates.coe_eq_of_trdeg_le [Fintype ι] [IsFractionRing B K]
    [IsIntegrallyClosedIn B K] (hO : Dominates O B) (mem : ∀ i, u i ∈ B)
    (free : O.valuation.IsGaussFamily k u) (dim : Algebra.trdeg k K ≤ Fintype.card ι + 1) :
    (B : Set K) = O := by
  let F := adjoin k (range u)
  have isOver : O.IsOver F := free.isOver_adjoin (.of_subalgebra_subset hO.subset)
  have constants (x : F) : x.1 ∈ B := free.mem_of_mem_adjoin (B := B.toSubring) mem
    (fun c _ ↦ B.algebraMap_mem c) hO.inv_mem x.2 (isOver.valuation_le_one x)
  let B' : Subalgebra F K := { B with algebraMap_mem' := constants }
  have : IsFractionRing B' K := ‹_›
  have : IsIntegrallyClosedIn B' K := ‹_›
  exact Dominates.coe_eq_of_trdeg_le_one (B := B') ⟨hO.subset, hO.inv_mem⟩
    (free.algebraicIndependent.trdeg_adjoin_le_one dim)
end
end

-- Lib.Theta.SiegelSpace.Coordinates
section
open Complex Matrix
open scoped Real
noncomputable section
variable {ι : Type} {R : Type*} [Semiring R]
def Matrix.ofSym2 : (Sym2 ι → R) →ₗ[R] Matrix ι ι R where
  toFun s := .of fun j k => s s(j, k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp] theorem Matrix.ofSym2_apply (s : Sym2 ι → R) (j k) : ofSym2 s j k = s s(j, k) := rfl
theorem Matrix.isSymm_ofSym2 (s : Sym2 ι → R) : (ofSym2 s).IsSymm :=
  .ext fun _ _ => congrArg s Sym2.eq_swap
theorem Matrix.ofSym2_injective : Function.Injective (ofSym2 (ι := ι) (R := R)) :=
  fun _ _ h => funext <| Sym2.ind fun j k => congrFun₂ h j k
theorem Matrix.continuous_ofSym2 [TopologicalSpace R] : Continuous (ofSym2 (ι := ι) (R := R)) :=
  continuous_matrix fun j k => continuous_apply s(j, k)
namespace SiegelSpace
def coord (τ : SiegelSpace ι) : Sym2 ι → ℂ :=
  Sym2.lift ⟨fun j k => τ.val j k, fun j k => τ.isSymm.apply k j⟩
variable (τ : SiegelSpace ι)
@[simp] theorem ofSym2_coord : ofSym2 τ.coord = τ.val := rfl
theorem mem_range_coord {s : Sym2 ι → ℂ} : s ∈ Set.range coord ↔ ((ofSym2 s).map im).PosDef :=
  ⟨fun ⟨τ, eq⟩ => eq ▸ τ.posDef_im, fun h => ⟨⟨_, isSymm_ofSym2 s, h⟩, ofSym2_injective rfl⟩⟩
theorem convex_range_coord : Convex ℝ (Set.range (coord (ι := ι))) := by
  have cone : Convex ℝ {A : Matrix ι ι ℝ | A.PosDef} :=
    convex_iff_forall_pos.2 fun _ hA _ hB _ _ ha hb _ => (hA.out.smul ha).add (hB.out.smul hb)
  let imaginary : (Sym2 ι → ℂ) →ₗ[ℝ] Matrix ι ι ℝ := ofSym2 ∘ₗ imLm.compLeft (Sym2 ι)
  have preimage : Set.range coord = imaginary ⁻¹' {A | A.PosDef} :=
    Set.ext fun _ => mem_range_coord
  exact preimage ▸ cone.linear_preimage imaginary
theorem continuous_val : Continuous (val (ι := ι)) := continuous_induced_dom
theorem continuous_imPart : Continuous (imPart (ι := ι)) := continuous_val.matrix_map continuous_im
def imDiagonal [DecidableEq ι] (y : ι → ℝ) (pos : ∀ i, 0 < y i := by simp) : SiegelSpace ι where
  val := diagonal fun i => y i * I
  isSymm := isSymm_diagonal _
  posDef_im := by simpa using PosDef.diagonal pos
instance [DecidableEq ι] : Nonempty (SiegelSpace ι) := ⟨imDiagonal 1⟩
variable [Fintype ι]
theorem isOpen_range_coord : IsOpen (Set.range (coord (ι := ι))) := by
  have cont : Continuous fun s : Sym2 ι → ℂ => (ofSym2 s).map im :=
    continuous_ofSym2.matrix_map continuous_im
  simp only [isOpen_iff_eventually, mem_range_coord]
  intro s hs
  filter_upwards [(cont.tendsto s).eventually hs.eventually_posDef] with t posDef_of_symm
  exact posDef_of_symm (isHermitian_iff_isSymm.2 ((isSymm_ofSym2 t).map _))
theorem exists_eventually_le_imPart :
    ∃ s > (0 : ℝ), ∀ᶠ τ' in nhds τ, ∀ v : ι → ℝ, s * (v ⬝ᵥ v) ≤ v ⬝ᵥ τ'.imPart *ᵥ v := by
  obtain ⟨c, pos, le⟩ := τ.posDef_im.exists_pos_mul_dotProduct_self_le
  refine ⟨c / 2, half_pos pos, ?_⟩
  filter_upwards [continuous_imPart.tendsto τ τ.posDef_im.eventually_le_two_mul] with τ' near v
  linarith [le v, near v]
theorem isOpenEmbedding_coord : Topology.IsOpenEmbedding (coord (ι := ι)) := by
  have val_embedding : Topology.IsEmbedding (val (ι := ι)) :=
    Function.Injective.isEmbedding_induced fun _ _ => SiegelSpace.ext
  have cont : Continuous (coord (ι := ι)) :=
    continuous_pi <| Sym2.ind fun j k => continuous_val.matrix_elem j k
  exact ⟨.of_comp cont continuous_ofSym2 val_embedding, isOpen_range_coord⟩
variable [DecidableEq ι]
theorem polarizationForm_imDiagonal {y : ι → ℝ} (pos : ∀ i, 0 < y i) :
    (imDiagonal y pos).polarizationForm = diagonal (Sum.elim y y⁻¹) := by
  have inv_eq : (diagonal y)⁻¹ = diagonal y⁻¹ := inv_eq_left_inv (by simp [(pos _).ne'])
  simp [polarizationForm_eq_conj_fromBlocks_imPart, imPart, imDiagonal, inv_eq]
instance : ConnectedSpace (SiegelSpace ι) where
  isPreconnected_univ := by
    rw [← isOpenEmbedding_coord.isInducing.isPreconnected_image, Set.image_univ]
    exact convex_range_coord.isPreconnected
  toNonempty := inferInstance
@[simp] theorem invFun_coord : coord.invFun τ.coord = τ :=
  Function.leftInverse_invFun isOpenEmbedding_coord.injective τ
end SiegelSpace
end
end

-- Lib.Scheme.AffineChart
section
abbrev sourceTypeUp0684.{u} {α : Sort u} (_ : α) : Sort u := α
open CategoryTheory Limits CommRingCat
open IsLocalRing (closedPoint)
open scoped TensorProduct
noncomputable section
namespace AlgebraicGeometry
theorem exists_eq_specMap_comp {X : Scheme.{0}} {A O : Type} [CommRing A] [CommRing O]
    [IsLocalRing O] (v : Spec (.of A) ⟶ X) [IsOpenImmersion v] (t : Spec (.of O) ⟶ X)
    (ht : t (closedPoint O) ∈ Set.range v) : ∃ ψ : A →+* O, t = Spec.map (ofHom ψ) ≫ v := by
  have range_subset : Set.range t ⊆ Set.range v := Set.range_subset_iff.2 fun _ ↦
    (Scheme.preimage_eq_top_of_closedPoint_mem t (U := v.opensRange) ht).ge trivial
  exact ⟨(Spec.preimage (IsOpenImmersion.lift v t range_subset)).hom, by simp⟩
theorem range_sectionValue_specMap_comp {X : Scheme.{0}} {B K : Type} [CommRing B] [CommRing K]
    (v : Spec (.of B) ⟶ X) [IsOpenImmersion v] (φ : B →+* K) :
    Set.range (sectionValue (Spec.map (ofHom φ) ≫ v) v.opensRange) = Set.range φ := by
  let e : Γ(X, v ''ᵁ ⊤) ≃+* B := (v.appIso ⊤ ≪≫ Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv
  rw [← v.image_top_eq_opensRange, ← e.surjective.range_comp]
  refine congrArg Set.range (funext fun s ↦ ?_)
  calc _ = sectionValue (Spec.map (ofHom φ)) ⊤ ((v.appIso ⊤).hom s) := by
        rw [v.appIso_hom', sectionValue_appLE le_top]
    _ = φ (e s) := sectionValue_specMap φ _
theorem exists_algHom_comp_eq {Y : Scheme.{0}} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {t : Y ⟶ Spec (.of R)} {z : Spec (.of A) ⟶ Y} {q : Spec (.of B) ⟶ Y}
    (hz : z ≫ t = Spec.algebraMap R A) (hq : q ≫ t = Spec.algebraMap R B)
    (factors : ∃ r, r ≫ z = q) :
    ∃ φ : A →ₐ[R] B, Spec.map (ofHom φ.toRingHom) ≫ z = q := by
  obtain ⟨r, rfl⟩ := factors
  obtain ⟨φ, eq⟩ := Spec.homEquivAlgHom.symm.surjective ⟨r, by simpa [hz] using hq⟩
  exact ⟨φ, congr(($eq).1 ≫ z)⟩
theorem exists_isPullback_spec_tensorProduct {X T Z : Scheme.{0}} {π : X ⟶ T} {R E B : Type}
    [CommRing R] [CommRing E] [CommRing B] [Algebra R E] [Algebra R B]
    {v : Spec (.of R) ⟶ T} [Mono v] {fst : Z ⟶ X} {snd : Z ⟶ Spec (.of E)}
    (hZ : IsPullback fst snd π (Spec.algebraMap R E ≫ v)) {μ : Spec (.of B) ⟶ X}
    (hμ : μ ≫ π = Spec.algebraMap R B ≫ v) :
    ∃ ν : Spec (.of (E ⊗[R] B)) ⟶ Z,
      IsPullback ν (Spec.map (ofHom Algebra.TensorProduct.includeRight.toRingHom)) fst μ ∧
        ν ≫ snd = Spec.algebraMap E (E ⊗[R] B) := by
  have outer : IsPullback (Spec.algebraMap E (E ⊗[R] B))
      (Spec.map (ofHom Algebra.TensorProduct.includeRight.toRingHom))
      (Spec.algebraMap R E ≫ v) (μ ≫ π) := by
    rw [hμ]
    exact .of_isLimit <| PullbackCone.isLimitOfCompMono _ _ v _
      (isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_tensorProduct R E B)).isLimit
  exact ⟨_, outer.of_right' hZ.flip, hZ.flip.lift_fst _ _ _⟩
theorem IsIntegral.of_isSchemeTheoreticallyDominant {X Y : Scheme.{0}} (f : X ⟶ Y)
    [IsSchemeTheoreticallyDominant f] [QuasiCompact f] [IsIntegral X] : IsIntegral Y where
  nonempty := .map f inferInstance
  component_integral U hU :=
    have : Nonempty (f ⁻¹ᵁ U) :=
      nonempty_subtype.2 (f.denseRange.exists_mem_open U.isOpen (nonempty_subtype.1 hU))
    (f.app_injective U).isDomain
end AlgebraicGeometry
namespace Curve
open AlgebraicGeometry Algebra TensorProduct
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}}
structure AffineChart (f : 𝒳 ⟶ Spec (.of A)) where
  (Ring : Type)
  [commRing : CommRing Ring]
  [algebra : Algebra A Ring]
  (ι : Spec (.of Ring) ⟶ 𝒳)
  [isOpenImmersion : IsOpenImmersion ι]
  ι_comp : ι ≫ f = Spec.algebraMap A Ring
instance srcUp06841 : sourceTypeUp0684 (@AffineChart.commRing) := @AffineChart.commRing
instance srcUp06842 : sourceTypeUp0684 (@AffineChart.algebra) := @AffineChart.algebra
instance srcUp06843 : sourceTypeUp0684 (@AffineChart.isOpenImmersion) := @AffineChart.isOpenImmersion
instance (p : Spec (.of A)) : p.asIdeal.IsPrime := p.isPrime
variable {f : 𝒳 ⟶ Spec (.of A)}
namespace AffineChart
variable (f) in
abbrev ofIsAffineOpen {U : 𝒳.Opens} (hU : IsAffineOpen U) : AffineChart f where
  Ring := Γ(𝒳, U)
  algebra := (f.constSection U).toAlgebra
  ι := hU.fromSpec
  isOpenImmersion := hU.isOpenImmersion_fromSpec
  ι_comp := hU.fromSpec_comp_eq_specMap_constSection f
variable (c : AffineChart f) (p : Spec (.of c.Ring))
theorem of_hasRingHomProperty (P : MorphismProperty Scheme.{0})
    {Q : ∀ {A B : Type} [CommRing A] [CommRing B], (A →+* B) → Prop} [HasRingHomProperty P Q]
    (hf : P f) : Q (algebraMap A c.Ring) := by
  have comp := HasRingHomProperty.comp_of_isOpenImmersion P c.ι f hf
  rwa [c.ι_comp, HasRingHomProperty.Spec_iff (P := P)] at comp
instance finiteType [LocallyOfFiniteType f] : FiniteType A c.Ring :=
  RingHom.finiteType_algebraMap.1 (c.of_hasRingHomProperty @LocallyOfFiniteType ‹_›)
instance finitePresentation [LocallyOfFinitePresentation f] : FinitePresentation A c.Ring :=
  RingHom.finitePresentation_algebraMap.1 (c.of_hasRingHomProperty @LocallyOfFinitePresentation ‹_›)
instance flat [Flat f] : Module.Flat A c.Ring :=
  RingHom.flat_algebraMap_iff.1 (c.of_hasRingHomProperty @Flat ‹_›)
instance smooth [AlgebraicGeometry.Smooth f] : Algebra.Smooth A c.Ring :=
  RingHom.smooth_algebraMap.1 (c.of_hasRingHomProperty @AlgebraicGeometry.Smooth ‹_›)
instance etale [AlgebraicGeometry.Etale f] : Algebra.Etale A c.Ring :=
  RingHom.etale_algebraMap.1 (c.of_hasRingHomProperty @AlgebraicGeometry.Etale ‹_›)
instance quasiFinite [LocallyQuasiFinite f] : QuasiFinite A c.Ring :=
  RingHom.quasiFinite_algebraMap.1 (c.of_hasRingHomProperty @LocallyQuasiFinite ‹_›)
theorem asIdeal_apply : (f (c.ι p)).asIdeal = p.asIdeal.under A := by
  rw [← Scheme.Hom.comp_apply, c.ι_comp]
  rfl
section Point
variable {S : Type} [CommRing S] [Algebra A S]
def point (ρ : c.Ring →ₐ[A] S) : Spec (.of S) ⟶ 𝒳 :=
  Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ c.ι
theorem point_comp (ρ : c.Ring →ₐ[A] S) : c.point ρ ≫ f = Spec.algebraMap A S := by
  rw [point, Category.assoc, c.ι_comp, Spec.map_comp_algebraMap]
theorem point_apply_eq_iff {ρ : c.Ring →ₐ[A] S} {q : Spec (.of S)} :
    c.point ρ q = c.ι p ↔ q.asIdeal.comap ρ = p.asIdeal :=
  c.ι.isOpenEmbedding.injective.eq_iff.trans PrimeSpectrum.ext_iff
theorem point_closedPoint {k : Type} [Field k] [Algebra A k] (ρ : c.Ring →ₐ[A] k) :
    c.point ρ (IsLocalRing.closedPoint _) = c.ι ⟨RingHom.ker ρ, RingHom.ker_isPrime ρ⟩ :=
  (c.point_apply_eq_iff _).2 (congrArg (Ideal.comap ρ) IsLocalRing.maximalIdeal_eq_bot)
theorem etale_point_iff {ρ : c.Ring →ₐ[A] S} :
    AlgebraicGeometry.Etale (c.point ρ) ↔ ρ.toRingHom.Etale := by
  refine .trans ?_ (HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)
    (φ := CommRingCat.ofHom ρ.toRingHom))
  rw [point]
  exact ⟨fun _ ↦ .of_comp _ c.ι, fun _ ↦ inferInstance⟩
theorem exists_point_eq {x : Spec (.of S) ⟶ 𝒳}
    (hx : x ≫ f = Spec.algebraMap A S)
    (mem : ∀ q, x q ∈ Set.range c.ι) : ∃ ρ : c.Ring →ₐ[A] S, c.point ρ = x :=
  exists_algHom_comp_eq c.ι_comp hx
    ⟨_, IsOpenImmersion.lift_fac c.ι x (Set.range_subset_iff.2 mem)⟩
end Point
def away (s : c.Ring) : AffineChart f where
  Ring := Localization.Away s
  ι := c.point (IsScalarTower.toAlgHom A c.Ring _)
  isOpenImmersion := inferInstanceAs
    (IsOpenImmersion (Spec.algebraMap c.Ring _ ≫ c.ι))
  ι_comp := c.point_comp _
theorem mem_range_away {s : c.Ring} (hs : s ∉ p.asIdeal) : c.ι p ∈ Set.range (c.away s).ι := by
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap c.Ring (Localization.Away s))) :=
    (PrimeSpectrum.localization_away_comap_range (Localization.Away s) s).ge hs
  exact ⟨q, rfl⟩
theorem formallySmooth_stalkMap_iff :
    (f.stalkMap (c.ι p)).hom.FormallySmooth ↔ IsSmoothAt A p.asIdeal := by
  have respects := RingHom.FormallySmooth.respectsIso.{0}
  let := Localization.AtPrime.algebraOfLiesOver (p.asIdeal.under A) p.asIdeal
  calc (f.stalkMap (c.ι p)).hom.FormallySmooth
    _ ↔ ((c.ι ≫ f).stalkMap p).hom.FormallySmooth := by
      rw [Scheme.Hom.stalkMap_comp]
      exact (respects.cancel_right_isIso _ (c.ι.stalkMap p)).symm
    _ ↔ FormallySmooth (Localization.AtPrime (p.asIdeal.under A))
        (Localization.AtPrime p.asIdeal) := by
      rw [c.ι_comp, ← RingHom.formallySmooth_algebraMap]
      exact respects.arrow_mk_iso_iff (Scheme.arrowStalkMapSpecIso _ p)
    _ ↔ IsSmoothAt A p.asIdeal := FormallySmooth.iff_restrictScalars.symm
variable {A' : Type} [CommRing A'] [Algebra A A'] {𝒴 : Scheme.{0}} {g : 𝒴 ⟶ Spec (.of A')}
  {i : 𝒴 ⟶ 𝒳} (h : IsPullback i g f (Spec.algebraMap A A'))
include h in
theorem exists_isPullback_baseChange : ∃ j : Spec (.of (A' ⊗[A] c.Ring)) ⟶ 𝒴,
    IsPullback j (Spec.map (CommRingCat.ofHom (includeRight (R := A)).toRingHom)) i c.ι ∧
      j ≫ g = Spec.algebraMap A' _ :=
  exists_isPullback_spec_tensorProduct (v := 𝟙 _) (π := f)
    (by simpa using h) (by simpa using c.ι_comp)
def baseChange : AffineChart g where
  Ring := A' ⊗[A] c.Ring
  ι := (c.exists_isPullback_baseChange h).choose
  isOpenImmersion := MorphismProperty.of_isPullback
    (c.exists_isPullback_baseChange h).choose_spec.1.flip c.isOpenImmersion
  ι_comp := (c.exists_isPullback_baseChange h).choose_spec.2
theorem exists_baseChange_ι_eq {y : 𝒴} (hp : c.ι p = i y) : ∃ Q, (c.baseChange h).ι Q = y :=
  (Scheme.exists_preimage_of_isPullback (c.exists_isPullback_baseChange h).choose_spec.1 y p
    hp.symm).imp fun _ ↦ And.left
end AffineChart
variable (f) in
theorem exists_affineChart (y : 𝒳) : ∃ (c : AffineChart f) (p : Spec (.of c.Ring)), c.ι p = y := by
  obtain ⟨U, hU, hy, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  exact ⟨.ofIsAffineOpen f hU, hU.range_fromSpec.ge hy⟩
theorem AffineChart.of_cover (P : MorphismProperty Scheme.{0})
    {Q : ∀ {A B : Type} [CommRing A] [CommRing B], (A →+* B) → Prop} [HasRingHomProperty P Q]
    (cover : ∀ y, ∃ c : AffineChart f, y ∈ Set.range c.ι ∧ Q (algebraMap A c.Ring)) : P f := by
  choose c mem holds using cover
  let 𝒰 : 𝒳.OpenCover := .mkOfCovers 𝒳 _ (fun y ↦ (c y).ι) fun y ↦ ⟨y, mem y⟩
  refine IsZariskiLocalAtSource.of_openCover 𝒰 fun y : 𝒳 ↦ ?_
  change P ((c y).ι ≫ f)
  rw [(c y).ι_comp]
  exact HasRingHomProperty.Spec_iff.2 (holds y)
theorem smoothOfRelativeDimension_one (cover : ∀ y, ∃ (c : AffineChart f) (u : Fin 1 → c.Ring),
    y ∈ Set.range c.ι ∧ IsEtaleCoordinates A u) : SmoothOfRelativeDimension 1 f := by
  refine AffineChart.of_cover (@SmoothOfRelativeDimension 1) fun y ↦ ?_
  obtain ⟨c, u, mem, hu⟩ := cover y
  refine ⟨c, mem, RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).2 ?_)⟩
  simpa using hu.isStandardSmoothOfRelativeDimension
end Curve
end
end

-- Lib.Scheme.Centre
section
open CategoryTheory
open IsLocalRing (closedPoint)
noncomputable section
namespace AlgebraicGeometry
open Scheme (localRing constants)
variable {Y : Scheme.{0}} {R K L : Type} [CommRing R] [Field K] [Field L] {p : Spec (.of L) ⟶ Y}
  {W W' : ValuationSubring L} {y y' : Y} {U : Y.Opens}
open Limits in
theorem exists_comp_eq_of_mem_range {Z : Scheme.{0}} (z : Z ⟶ Y) [IsPreimmersion z]
    {q : Spec (.of L) ⟶ Y} (mem : q (closedPoint L) ∈ Set.range z) : ∃ p, p ≫ z = q := by
  have : IsClosedImmersion (pullback.snd z q) := .of_isPreimmersion _ (isClosed_discrete _)
  have : Surjective (pullback.snd z q) := ⟨fun p ↦
    (Scheme.Pullback.range_snd ..).ge (by rwa [Subsingleton.elim p (closedPoint _)])⟩
  have := isIso_of_isClosedImmersion_of_surjective (pullback.snd z q)
  exact ⟨inv (pullback.snd z q) ≫ pullback.fst z q, by simp [pullback.condition]⟩
def IsCentre (p : Spec (.of L) ⟶ Y) (W : ValuationSubring L) (y : Y) : Prop :=
  ∃ l : Spec (.of W) ⟶ Y, Spec.map (CommRingCat.ofHom W.subtype) ≫ l = p ∧ l (closedPoint W) = y
section Factor
variable {A : CommRingCat.{0}} {l : Spec A ⟶ Y} {φ : A ⟶ .of L} (factors : Spec.map φ ≫ l = p)
include factors
theorem exists_specMap_comp_eq {B : Type} [CommRing B] {i : B →+* L} (hi : Function.Injective i)
    (mem : ∀ a, φ a ∈ i.range) : ∃ q, Spec.map (CommRingCat.ofHom i) ≫ q = p := by
  obtain ⟨ψ, hψ⟩ := RingHom.exists_comp_eq_of_forall_mem_range hi φ.hom mem
  use Spec.map (CommRingCat.ofHom ψ) ≫ l
  rwa [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, RingHom.ext (f := i.comp ψ) hψ]
theorem exists_isCentre_mem_range (mem : ∀ a, φ a ∈ W) : ∃ y ∈ Set.range l, IsCentre p W y :=
  let ψ : A ⟶ .of W := CommRingCat.ofHom (φ.hom.codRestrict W mem)
  ⟨_, ⟨_, rfl⟩, Spec.map ψ ≫ l, (Spec.map_comp_assoc ..).symm.trans factors, rfl⟩
theorem isCentre_of_specMap_comp_eq {𝔭 : Spec A} (hy : l 𝔭 = y) (mem : ∀ a, φ a ∈ W)
    (centre : ∀ a, W.valuation (φ a) < 1 ↔ a ∈ 𝔭.asIdeal) : IsCentre p W y := by
  let ψ : A ⟶ .of W := CommRingCat.ofHom (φ.hom.codRestrict W mem)
  have closed : Spec.map ψ (closedPoint W) = 𝔭 :=
    PrimeSpectrum.ext (Ideal.ext fun a ↦ (W.valuation_lt_one_iff (ψ a)).trans (centre a))
  exact ⟨Spec.map ψ ≫ l, (Spec.map_comp_assoc ..).symm.trans factors, (congrArg l closed).trans hy⟩
end Factor
theorem eq_of_specMap_comp_eq [Y.IsSeparated] {B : Type} [CommRing B] {φ : R →+* B}
    (hφ : Function.Injective φ) {l l' : Spec (.of R) ⟶ Y}
    (eq : Spec.map (CommRingCat.ofHom φ) ≫ l = Spec.map (CommRingCat.ofHom φ) ≫ l') : l = l' :=
  have := isSchemeTheoreticallyDominant_specMap hφ
  ext_of_isSchemeTheoreticallyDominant _ eq
theorem IsCentre.unique [Y.IsSeparated] (h : IsCentre p W y) (h' : IsCentre p W y') : y = y' := by
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨l', hl', rfl⟩ := h'
  rw [eq_of_specMap_comp_eq W.subtype_injective (hl.trans hl'.symm)]
theorem exists_lift_of_universallyClosed {S : Scheme.{0}} (t : Y ⟶ S) [UniversallyClosed t]
    {b : Spec (.of W) ⟶ S} (hp : p ≫ t = Spec.map (CommRingCat.ofHom W.subtype) ≫ b) :
    ∃ l, Spec.map (CommRingCat.ofHom W.subtype) ≫ l = p ∧ l ≫ t = b := by
  have criterion : ValuativeCriterion.Existence t :=
    (UniversallyClosed.eq_valuativeCriterion.le _ _ t ‹_›).1
  obtain ⟨⟨lift⟩⟩ := criterion { R := W, K := L, commSq := ⟨hp⟩, .. }
  exact ⟨lift.l, lift.fac_left, lift.fac_right⟩
theorem IsCentre.exists_lift {S : Scheme.{0}} {t : Y ⟶ S} [UniversallyClosed t] {s : S}
    (h : IsCentre (p ≫ t) W s) : ∃ y, IsCentre p W y ∧ t y = s := by
  obtain ⟨b, extension, rfl⟩ := h
  obtain ⟨l, lift, rfl⟩ := exists_lift_of_universallyClosed t extension.symm
  exact ⟨_, ⟨l, lift, rfl⟩, rfl⟩
theorem exists_isCentre (t : Y ⟶ Spec (.of R)) [UniversallyClosed t] {φ : R →+* L}
    (hp : p ≫ t = Spec.map (CommRingCat.ofHom φ)) (hW : ∀ r, φ r ∈ W) : ∃ y, IsCentre p W y :=
  have ⟨_, _, below⟩ := exists_isCentre_mem_range ((Category.comp_id _).trans hp.symm) hW
  below.exists_lift.imp fun _ ↦ And.left
theorem exists_isCentre_of_ratCast_mem (t : Y ⟶ Spec (.of ℚ)) [UniversallyClosed t]
    (p : Spec (.of L) ⟶ Y) (hW : ∀ a : ℚ, (a : L) ∈ W) : ∃ y, IsCentre p W y := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (p ≫ t)
  exact exists_isCentre t (φ := φ.hom) hφ.symm fun a ↦ eq_ratCast φ.hom a ▸ hW a
namespace IsCentre
theorem specializes (h : IsCentre p W y) : p (closedPoint L) ⤳ y := by
  obtain ⟨l, rfl, rfl⟩ := h
  exact (IsLocalRing.specializes_closedPoint _).map l.continuous
theorem comp {Y' : Scheme.{0}} (h : IsCentre p W y) (φ : Y ⟶ Y') : IsCentre (p ≫ φ) W (φ y) := by
  obtain ⟨l, rfl, rfl⟩ := h
  exact ⟨l ≫ φ, (Category.assoc _ _ _).symm, rfl⟩
theorem exists_specializes_of_le [Algebra K L] {S : Scheme.{0}} {t : Y ⟶ S} [UniversallyClosed t]
    {q : Spec (.of K) ⟶ S} {V s} (h : IsCentre q V s) (hp : p ≫ t = Spec.algebraMap K L ≫ q)
    (hV : V ≤ W.comap (algebraMap K L)) : ∃ y, IsCentre p W y ∧ t y ⤳ s := by
  obtain ⟨b, rfl, rfl⟩ := h
  obtain ⟨x, below⟩ : ∃ x, IsCentre (p ≫ t) W (b x) :=
    Set.exists_range_iff.1 <| exists_isCentre_mem_range
      ((Spec.map_comp_assoc ..).trans hp.symm) fun a ↦ hV a.2
  obtain ⟨y, centre, above : t y = b x⟩ := below.exists_lift
  have specializes : b x ⤳ b (closedPoint V) :=
    (IsLocalRing.specializes_closedPoint x).map b.continuous
  rw [← above] at specializes
  exact ⟨y, centre, specializes⟩
theorem sectionValue_mem (h : IsCentre p W y) (hy : y ∈ U) (a : Γ(Y, U)) :
    sectionValue p U a ∈ W := by
  obtain ⟨l, rfl, rfl⟩ := h
  rw [sectionValue_specMap_comp (le_preimage_iff_closedPoint_mem.2 hy)]
  exact Subtype.property _
theorem mem_of_sectionValue_mem [Y.IsSeparated] (h : IsCentre p W y) (hU : IsAffineOpen U)
    (hp : ⊤ ≤ p ⁻¹ᵁ U) (mem : ∀ a, sectionValue p U a ∈ W) : y ∈ U := by
  obtain ⟨z, hz, centre⟩ :=
    exists_isCentre_mem_range (specMap_sectionValueHom_comp_fromSpec hU hp) mem
  exact h.unique centre ▸ hU.range_fromSpec.le hz
theorem mem_basicOpen_iff (h : IsCentre p W y) (hy : y ∈ U) (a : Γ(Y, U)) :
    y ∈ Y.basicOpen a ↔ W.valuation (sectionValue p U a) = 1 := by
  obtain ⟨l, rfl, rfl⟩ := h
  rw [sectionValue_specMap_comp (le_preimage_iff_closedPoint_mem.2 hy),
    closedPoint_mem_basicOpen_iff]
  exact W.valuation_eq_one_iff _
end IsCentre
variable [IsIntegral Y] {f : Y.functionField}
theorem IsCentre.evalAt_mem (h : IsCentre p W y) (hf : f ∈ localRing y) : evalAt p f ∈ W := by
  obtain ⟨U, -, hy, a, rfl⟩ := mem_localRing_iff.1 hf
  exact evalAt_germ (h.specializes.mem_open U.isOpen hy) a ▸ h.sectionValue_mem hy a
theorem IsCentre.valuation_evalAt_eq_one_iff (h : IsCentre p W y) (hf : f ∈ localRing y) :
    W.valuation (evalAt p f) = 1 ↔ IsUnitIn (localRing y) f := by
  obtain ⟨U, -, hy, a, rfl⟩ := mem_localRing_iff.1 hf
  rw [evalAt_germ (h.specializes.mem_open U.isOpen hy), isUnitIn_germ_iff hy,
    h.mem_basicOpen_iff hy]
end AlgebraicGeometry
end
end
