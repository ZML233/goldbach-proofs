import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M019
import Conjectures.Erdos.MerelAllDimensions.M026
import Conjectures.Erdos.MerelAllDimensions.M027

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Height.House
section
open Module Function Real Matrix IsDedekindDomain
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem isIntegral_and_house_le_iff {x : K} {t : ℝ} :
    IsIntegral ℤ x ∧ house x ≤ exp t ↔ ∀ w : Place K, w.abs x ≤ exp (w.arch * t) := by
  rw [Place.isIntegral_iff_abs_finite_le_one, house_le_iff_forall_infinitePlace]
  constructor
  · rintro ⟨finite_le, infinite_le⟩ (v | v) <;> simp [finite_le, infinite_le]
  · exact fun le ↦ ⟨fun v ↦ by simpa using le (.finite v), fun v ↦ by simpa using le (.infinite v)⟩
theorem absLogHeight₁_le_abs_of_abs_le {x : K} {t : ℝ}
    (le : ∀ w : Place K, w.abs x ≤ exp (w.arch * t)) : absLogHeight₁ x ≤ |t| := by
  have le_abs (w : Place K) : w.abs x ≤ exp (w.arch * |t|) := by grw [le, le_abs_self t]
  simpa using absLogHeight₁_le_placeAverage (fun w ↦ by positivity) le_abs (Place.hasFiniteSupport_arch.mul_left (fun _ ↦ |t|))
theorem absLogHeight₁_le_of_house_le {x : K} (integral : IsIntegral ℤ x) {t : ℝ} (ht : 0 ≤ t)
    (house_le : house x ≤ exp t) : absLogHeight₁ x ≤ t :=
  (absLogHeight₁_le_abs_of_abs_le (isIntegral_and_house_le_iff.1 ⟨integral, house_le⟩)).trans_eq
    (abs_of_nonneg ht)
end NumberField
end

-- Lib.Height.Northcott
section
open Module Function Real
section
namespace NumberField
end NumberField
open NumberField
open Polynomial
theorem NumberField.abs_le_exp_absLogHeight_of_gcd_eq_one (K : Type*) [Field K] [CharZero K]
    {ι : Type*} [Fintype ι] {x : ι → ℤ} (coprime : Finset.univ.gcd x = 1) (i : ι) :
    |(x i : ℝ)| ≤ exp (absLogHeight fun j ↦ (x j : K)) := by
  have := Nonempty.intro i
  have height : absLogHeight (fun j ↦ (x j : K)) = log (⨆ j, |x j| : ℤ) := by
    simpa [← Rat.logHeight_eq_max_abs_of_gcd_eq_one coprime, absLogHeight_eq_logHeight_div_finrank]
      using! absLogHeight_map (algebraMap ℚ K) fun j ↦ (x j : ℚ)
  grw [height, ← le_exp_log]
  exact mod_cast Finite.le_ciSup (|x ·|) i
theorem Polynomial.IsPrimitive.abs_coeff_le_exp_absLogHeight {f : ℤ[X]} (hf : f.IsPrimitive)
    (i : ℕ) :
    |(f.coeff i : ℝ)| ≤ exp (absLogHeight fun j : Fin (f.natDegree + 1) ↦ (f.coeff j : ℚ)) := by
  have coprime : Finset.univ.gcd (fun j : Fin (f.natDegree + 1) ↦ f.coeff j) = 1 := by
    rw [← hf.content_eq_one, content_eq_gcd_range_succ, ← Finset.image_fin_univ, Finset.gcd_image]
    rfl
  obtain lt | le := lt_or_ge i (f.natDegree + 1)
  · exact abs_le_exp_absLogHeight_of_gcd_eq_one ℚ coprime ⟨i, lt⟩
  · simp [coeff_eq_zero_of_natDegree_lt le, exp_nonneg]
theorem NumberField.exists_aeval_eq_zero_natAbs_coeff_le {K : Type*} [Field K] [CharZero K]
    [FiniteDimensional ℚ K] {x : K} {d B : ℕ} (hd : finrank ℚ K ≤ d) (hx : absLogHeight₁ x ≤ B) :
    ∃ f : ℤ[X], f ≠ 0 ∧ aeval x f = 0 ∧ f.natDegree ≤ d ∧
      ∀ i, (f.coeff i).natAbs ≤ 2 ^ (2 * (d * (B + 1))) := by
  obtain ⟨f, primitive, degree_eq, c, c_ne, eq⟩ :=
    exists_isPrimitive_eq_C_mul (minpoly.ne_zero_of_finite ℚ x)
  have root : aeval x f = 0 := by simpa [eq, c_ne, -algebraMap_int_eq] using minpoly.aeval ℚ x
  have coeff_eq (i) : (minpoly ℚ x).coeff i = c * f.coeff i := by simp [eq]
  have degree_le : f.natDegree ≤ d := degree_eq.trans_le ((minpoly.natDegree_le x).trans hd)
  refine ⟨f, primitive.ne_zero, root, degree_le, fun i ↦ ?_⟩
  have nonneg := absLogHeight₁_nonneg x
  rify
  calc _ ≤ exp (absLogHeight fun j : Fin (f.natDegree + 1) ↦ (minpoly ℚ x).coeff j) := by
        simpa only [coeff_eq, absLogHeight_const_mul _ c_ne] using
          primitive.abs_coeff_le_exp_absLogHeight i
    _ ≤ exp (d * (B + 1)) := by
        grw [absLogHeight_le_affineAbsLogHeight, affineAbsLogHeight_coeff_minpoly_le, hd, hx]
    _ ≤ _ := exp_le_two_pow (by simp)
theorem NumberField.finite_setOf_absLogHeight₁_le (K : Type*) [Field K] [NumberField K] (H : ℝ) :
    {x : K | absLogHeight₁ x ≤ H}.Finite := by
  refine (finite_setOfPred_logHeight₁_le K (finrank ℚ K * H)).subset fun x hx ↦ ?_
  grw [Set.mem_ofPred, ← finrank_mul_absLogHeight₁, hx.out]
end
end

-- Lib.NumberField.Adelic.Norm
section
open Module Real Function Filter IsDedekindDomain
theorem Filter.Eventually.finite_range {α β : Type*} {f : α → β} {b : β}
    (eq : ∀ᶠ a in cofinite, f a = b) :
    (Set.range f).Finite :=
  ((Set.Finite.image f eq).insert b).subset
    (Set.range_subset_iff.2 fun a ↦ or_iff_not_imp_left.2 (⟨a, ·, rfl⟩))
namespace NumberField
variable {K V W ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
section Radii
variable {r : Place K → ℝ}
theorem placeAverage_nonneg_of_abs_le {c : K} (hc : c ≠ 0) (le : ∀ w, w.abs c ≤ exp (r w))
    (hr : r.HasFiniteSupport := by fun_prop) : 0 ≤ placeAverage r :=
  (placeAverage_log_abs c).ge.trans <|
    placeAverage_mono (fun w ↦ (log_le_iff_le_exp (w.abs.pos hc)).2 (le w)) (Place.hasFiniteSupport_log_abs c) hr
theorem exists_forall_eq_mul_valueGroupStep (hr : r.HasFiniteSupport)
    (mem : ∀ w, r w ∈ w.valueGroup) :
    ∃ n : HeightOneSpectrum (𝓞 K) → ℤ, n.HasFiniteSupport ∧
      ∀ v, r (.finite v) = n v * (Place.finite v).valueGroupStep := by
  choose n hn using fun v ↦ AddSubgroup.mem_zmultiples_iff.1 (mem (.finite v))
  refine ⟨n, (Place.hasFiniteSupport_iff_comp_finite.1 hr).subset fun v ↦ ?_, by simp [← hn]⟩
  simp [← hn, (Place.valueGroupStep_finite_pos v).ne']
end Radii
variable (K V ι) in
structure AdelicNorm where
  forms : Place K → V →ₗ[K] ι → K
  side : Place K → ι → ℝ
  injective : ∀ w, Injective (forms w)
  finite_range : (Set.range forms).Finite
  hasFiniteSupport_side : HasFiniteSupport side
  side_mem : ∀ w i, side w i ∈ w.valueGroup
namespace AdelicNorm
variable [Finite ι] (N : AdelicNorm K V ι)
noncomputable def localNorm (w : Place K) : AddGroupNorm V where
  toFun x := ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i)
  map_zero' := by simp
  neg' := (by simp); add_le' x y := by
    cases isEmpty_or_nonempty ι
    · simp
    refine ciSup_le fun i ↦ ?_
    grw [← Finite.le_ciSup _ i, ← Finite.le_ciSup _ i, map_add, Pi.add_apply, w.abs.add_le, mul_add]
  eq_zero_of_map_eq_zero' x zero := N.injective w <| funext fun i ↦ by
    simpa using nonpos_of_mul_nonpos_right ((Finite.le_ciSup _ i).trans zero.le) (exp_pos _)
noncomputable instance : CoeFun (AdelicNorm K V ι) fun _ ↦ Place K → AddGroupNorm V := ⟨localNorm⟩
theorem apply_eq (w : Place K) (x : V) : N w x = ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i) :=
  rfl
theorem smul_eq (w : Place K) (c : K) (x : V) : N w (c • x) = w.abs c * N w x := by
  simp [apply_eq, mul_iSup_of_nonneg (w.abs.nonneg c), mul_left_comm]
def comap (f : W →ₗ[K] V) (hf : Injective f) : AdelicNorm K W ι :=
  { N with
    forms w := N.forms w ∘ₗ f
    injective w := (N.injective w).comp hf
    finite_range := by simpa only [← Set.range_comp'] using N.finite_range.image (· ∘ₗ f) }
abbrev restrict (U : Submodule K V) : AdelicNorm K U ι := N.comap U.subtype U.injective_subtype
@[simp] theorem comap_apply {f : W →ₗ[K] V} (hf : Injective f) (w : Place K) (x : W) :
    N.comap f hf w x = N w (f x) := rfl
def IsShort (t : ℝ) (x : V) : Prop := ∀ w, N w x ≤ exp (w.arch * t)
def IsFormOfHeightLE (U : Submodule K V) (s : ℝ) (φ : Dual K V) : Prop :=
  ∃ β, HasFiniteSupport β ∧ placeAverage β ≤ s ∧ ∀ w, ∀ x ∈ U, w.abs (φ x) ≤ exp (β w) * N w x
def MeanLogDistLE (U : Submodule K V) (t : ℝ) (x : V) : Prop :=
  ∃ μ, HasFiniteSupport μ ∧ placeAverage μ ≤ t ∧ ∀ w, ∃ z ∈ U, N w (x + z) ≤ exp (μ w)
section
variable {N} {U U' : Submodule K V} {s t : ℝ} {x : V} {β : Place K → ℝ}
  {κ : Type*} [Finite κ] {N' : AdelicNorm K W κ}
theorem IsShort.mono (hx : N.IsShort s x) (hst : s ≤ t) : N.IsShort t x :=
  fun w ↦ (hx w).trans (by gcongr)
theorem IsFormOfHeightLE.mono {φ : Dual K V} (short : N.IsFormOfHeightLE U' s φ) (le : U ≤ U') :
    N.IsFormOfHeightLE U s φ :=
  have ⟨β, finite, average, bounded⟩ := short
  ⟨β, finite, average, fun w x hx ↦ bounded w x (le hx)⟩
theorem IsFormOfHeightLE.comp {p : V →ₗ[K] W} {φ : Dual K W}
    (short : N'.IsFormOfHeightLE (U.map p) s φ) (contracts : ∀ w x, N' w (p x) ≤ N w x) :
    N.IsFormOfHeightLE U s (φ ∘ₗ p) :=
  have ⟨β, finite, average, bounded⟩ := short
  ⟨β, finite, average, fun w x hx ↦ (bounded w _ (Submodule.mem_map_of_mem hx)).trans
    (mul_le_mul_of_nonneg_left (contracts w x) (exp_nonneg _))⟩
theorem IsFormOfHeightLE.of_eq_div {φ ψ : Dual K V} {c : K} (short : N.IsFormOfHeightLE U s φ)
    (hc : c ≠ 0) (eq : ∀ x ∈ U, ψ x = φ x / c) : N.IsFormOfHeightLE U s ψ := by
  obtain ⟨β, finite, average, bounded⟩ := short
  refine ⟨fun w ↦ β w - log (w.abs c), finite.sub (Place.hasFiniteSupport_log_abs c),
    by rwa [placeAverage_sub finite (Place.hasFiniteSupport_log_abs c), placeAverage_log_abs, sub_zero], fun w x hx ↦ ?_⟩
  grw [eq x hx, map_div₀, bounded w x hx, exp_sub, exp_log (w.abs.pos hc), div_mul_eq_mul_div]
theorem meanLogDistLE_of_mem (hx : x ∈ U) : N.MeanLogDistLE U t x :=
  ⟨(·.arch * t), Place.hasFiniteSupport_arch.mul_left (fun _ ↦ t), by simp, fun _ ↦ ⟨_, neg_mem hx, by simp [exp_nonneg]⟩⟩
theorem IsShort.meanLogDistLE (hx : N.IsShort t x) : N.MeanLogDistLE U t x :=
  ⟨(·.arch * t), Place.hasFiniteSupport_arch.mul_left (fun _ ↦ t), by simp, fun w ↦ ⟨0, zero_mem _, by simpa using hx w⟩⟩
namespace MeanLogDistLE
variable (h : N.MeanLogDistLE U s x)
include h
theorem mono (hst : s ≤ t) (le : U ≤ U' := by rfl) : N.MeanLogDistLE U' t x :=
  h.imp fun _ ⟨finite, average, near⟩ ↦ ⟨finite, average.trans hst,
    fun w ↦ (near w).imp fun _ ↦ .imp_left (@le _)⟩
theorem of_le_exp_mul {T : Submodule K W} {y : W} (hβ : HasFiniteSupport β)
    (bounded : ∀ w, ∀ z ∈ U, ∃ z' ∈ T, N' w (y + z') ≤ exp (β w) * N w (x + z)) :
    N'.MeanLogDistLE T (placeAverage β + s) y := by
  obtain ⟨μ, _, average, near⟩ := h
  refine ⟨fun w ↦ β w + μ w, by fun_prop, by grw [placeAverage_add, average], fun w ↦ ?_⟩
  obtain ⟨z, hz, norm_le⟩ := near w
  obtain ⟨z', hz', le⟩ := bounded w z hz
  exact ⟨z', hz', by grw [le, norm_le, exp_add]⟩
theorem map {p : V →ₗ[K] W} {H : Submodule K V} {T : Submodule K W} (hx : x ∈ H) (le : U ≤ H)
    (maps : U ≤ T.comap p) (hβ : HasFiniteSupport β)
    (bounded : ∀ w, ∀ y ∈ H, ∃ z ∈ T, N' w (p y + z) ≤ exp (β w) * N w y) :
    N'.MeanLogDistLE T (placeAverage β + s) (p x) := by
  refine h.of_le_exp_mul hβ fun w u hu ↦ ?_
  obtain ⟨z, hz, image_le⟩ := bounded w (x + u) (add_mem hx (le hu))
  exact ⟨p u + z, add_mem (maps hu) hz, by simpa [add_assoc] using image_le⟩
end MeanLogDistLE
theorem IsFormOfHeightLE.add_nonneg {φ : Dual K V} (short : N.IsFormOfHeightLE U s φ)
    (near : N.MeanLogDistLE (U ⊓ φ.ker) t x) (hx : x ∈ U) (ne : φ x ≠ 0) : 0 ≤ s + t := by
  obtain ⟨β, _, β_le, bounded⟩ := short
  obtain ⟨μ, _, μ_le, near⟩ := near
  have value_le (w : Place K) : w.abs (φ x) ≤ exp (β w + μ w) := by
    obtain ⟨z, hz, norm_le⟩ := near w
    calc w.abs (φ x) = w.abs (φ (x + z)) := by simp [φ.mem_ker.1 hz.2]
      _ ≤ exp (β w + μ w) := by grw [bounded w _ (add_mem hx hz.1), norm_le, exp_add]
  grw [placeAverage_nonneg_of_abs_le ne value_le, placeAverage_add, β_le, μ_le]
end
variable {w : Place K} {x : V} {r t : ℝ}
theorem le_iff (hr : 0 ≤ r := by positivity) :
    N w x ≤ r ↔ ∀ i, w.abs (N.forms w x i) ≤ exp (N.side w i) * r := by
  simp only [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  exact ⟨fun le i ↦ (Finite.le_ciSup _ i).trans le, (Real.iSup_le · hr)⟩
theorem abs_forms_le (i : ι) : w.abs (N.forms w x i) ≤ exp (N.side w i) * N w x :=
  N.le_iff.1 le_rfl i
theorem isShort_iff : N.IsShort t x ↔ ∀ w i, w.abs (N.forms w x i) ≤
    exp (N.side w i + w.arch * t) := by
  simp only [IsShort, N.le_iff (exp_nonneg _), exp_add]
theorem exists_forms_eq (pos : 0 < N w x) :
    ∃ i, N.forms w x i ≠ 0 ∧ exp (-N.side w i) * w.abs (N.forms w x i) = N w x := by
  cases isEmpty_or_nonempty ι
  · simp [apply_eq] at pos
  obtain ⟨i, eq : _ = N w x⟩ :=
    exists_eq_ciSup_of_finite (f := fun i ↦ exp (-N.side w i) * w.abs (N.forms w x i))
  exact ⟨i, fun zero ↦ by simp [← eq, zero] at pos, eq⟩
variable (w) in
theorem log_mem_valueGroup (hx : x ≠ 0) : log (N w x) ∈ w.valueGroup := by
  obtain ⟨i, ne, eq⟩ := N.exists_forms_eq (map_pos_of_ne_zero (N w) hx)
  simp [← eq, ne, log_mul, add_mem, N.side_mem]
theorem hasFiniteSupport_log (x : V) : HasFiniteSupport fun w ↦ log (N w x) := by
  have sides : ∀ᶠ w in cofinite, N.side w = 0 := N.hasFiniteSupport_side
  have values : ∀ᶠ w : Place K in cofinite, ∀ φ ∈ Set.range N.forms, log (⨆ i, w.abs (φ x i)) = 0 :=
    N.finite_range.eventually_all.2 fun φ _ ↦ Place.hasFiniteSupport_log_iSup_abs (φ x)
  show ∀ᶠ w in cofinite, log (N w x) = 0
  filter_upwards [sides, values] with w side_eq value_eq
  simpa [apply_eq, side_eq] using value_eq _ ⟨w, rfl⟩
theorem meanLogDistLE_log {U : Submodule K V} :
    N.MeanLogDistLE U (placeAverage fun w ↦ log (N w x)) x :=
  ⟨_, N.hasFiniteSupport_log x, le_rfl, fun w ↦ ⟨0, zero_mem _, by grw [add_zero, ← le_exp_log]⟩⟩
variable (K ι) in
def supNorm : AdelicNorm K (ι → K) ι where
  forms _ := .id
  side := 0
  injective _ := injective_id
  finite_range := Set.finite_range_const
  hasFiniteSupport_side := by simp [HasFiniteSupport]
  side_mem _ _ := zero_mem _
theorem supNorm_apply_le_iff (w) {x : ι → K} (hr : 0 ≤ r := by positivity) :
    supNorm K ι w x ≤ r ↔ ∀ i, w.abs (x i) ≤ r := by
  simp [le_iff _ hr, supNorm]
theorem meanLogDistLE_absLogHeight {x : ι → K} {U : Submodule K (ι → K)} :
    (supNorm K ι).MeanLogDistLE U (absLogHeight x) x := by
  simpa [supNorm, apply_eq, absLogHeight_eq_placeAverage] using
    (supNorm K ι).meanLogDistLE_log (x := x)
end AdelicNorm
end NumberField
end

-- Lib.NumberField.Adelic.Volume
section
open Module Real Function Matrix Submodule Set exteriorPower
namespace Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U H : Submodule K V}
theorem inf_ker_sup_span {φ : Dual K V} {x : V} (hx : x ∈ H) (ne : φ x ≠ 0) :
    H ⊓ φ.ker ⊔ K ∙ x = H := by
  rw [inf_sup_assoc_of_le _ (by simpa), sup_comm, φ.span_singleton_sup_ker_eq_top ne, inf_top_eq]
variable [FiniteDimensional K V]
variable (U) in
theorem exists_linearIndependent_span_eq :
    ∃ (m : ℕ) (u : Fin m → V), LinearIndependent K u ∧ span K (range u) = U :=
  have ⟨u, _, span_eq, hu⟩ := exists_fun_fin_finrank_span_eq K (U : Set V)
  ⟨_, u, hu, span_eq.trans U.span_eq⟩
theorem le_add_finrank_sub_mul_of_adjoin {F : Submodule K V → ℝ} {t : ℝ} (le : U ≤ H)
    (step : ∀ T, U ≤ T → T < H → ∃ x ∈ H, x ∉ T ∧ F (T ⊔ K ∙ x) ≤ F T + t) :
    F H ≤ F U + (finrank K H - finrank K U) * t := by
  induction U using WellFoundedGT.induction with | ind U ih
  obtain rfl | lt := le.eq_or_lt
  · simp
  obtain ⟨x, hx, notMem, first⟩ := step U le_rfl lt
  have rest : F H ≤ F (U ⊔ K ∙ x) + (finrank K H - (finrank K U + 1)) * t := by
    simpa [finrank_sup_span_singleton notMem] using
      ih (U ⊔ K ∙ x) (by simpa) (by simp [le, hx]) fun T hT ↦ step T (le_sup_left.trans hT)
  linarith
end Submodule
section
namespace NumberField.AdelicNorm
end NumberField.AdelicNorm
open NumberField NumberField.AdelicNorm
variable {K V W ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Finite ι] (N : AdelicNorm K V ι) (w : Place K) {m : ℕ}
variable (m) in
noncomputable def NumberField.AdelicNorm.exteriorPower : AdelicNorm K (⋀[K]^m V) (Fin m → ι) where
  forms w := .pi (fun p ↦ pairingDual K _ m (ιMulti K m (.proj ∘ p))) ∘ₗ map m (N.forms w)
  side w p := ∑ j, N.side w (p j)
  injective w ξ η eq := by
    classical
    let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    refine map_injective_field (N.injective w) <|
      ((Pi.basisFun K ι).exteriorPower m).ext_elem fun s ↦ ?_
    simpa only [basis_repr_apply] using! congrFun eq (powersetCard.ofFinEmbEquiv.symm s)
  finite_range := by
    simpa only [← range_comp'] using N.finite_range.image (_ ∘ₗ map m ·)
  hasFiniteSupport_side :=
    N.hasFiniteSupport_side.subset fun w ↦ mt fun zero ↦ by simp [zero, Pi.zero_def]
  side_mem w p := sum_mem fun j _ ↦ N.side_mem w (p j)
variable (m) in
@[simp] theorem NumberField.AdelicNorm.exteriorPower_side (p : Fin m → ι) :
    (N.exteriorPower m).side w p = ∑ j, N.side w (p j) := rfl
@[simp] theorem NumberField.AdelicNorm.forms_exteriorPower (u : Fin m → V) (p : Fin m → ι) :
    (N.exteriorPower m).forms w (ιMulti K m u) p = (of fun i j ↦ N.forms w (u i) (p j)).det := by
  simp [exteriorPower, pairingDual_ιMulti_ιMulti]
noncomputable abbrev NumberField.AdelicNorm.maxMinor (u : Fin m → V) : ℝ := N.exteriorPower m w (ιMulti K m u)
variable {u : Fin m → V} {x z : V}
theorem NumberField.AdelicNorm.maxMinor_cons_add (hz : z ∈ span K (range u)) :
    N.maxMinor w (vecCons (x + z) u) = N.maxMinor w (vecCons x u) := by
  have zero : ιMulti K _ (vecCons z u) = 0 :=
    AlternatingMap.map_linearDependent _ _ fun hzu ↦ (linearIndependent_finCons.1 hzu).2 hz
  rw [maxMinor, AlternatingMap.map_vecCons_add, zero, add_zero]
theorem NumberField.AdelicNorm.maxMinor_pos (hu : LinearIndependent K u) : 0 < N.maxMinor w u :=
  map_pos_of_ne_zero _ hu.ιMulti_ne_zero
theorem NumberField.AdelicNorm.maxMinor_cons_le : N.maxMinor w (vecCons x u) ≤
    (m + 1) ^ w.arch * (N w x * N.maxMinor w u) := by
  refine (le_iff _).2 fun p ↦ ?_
  let minor := (N.exteriorPower m).forms w (ιMulti K m u)
  let term (j : Fin (m + 1)) := (-1) ^ (j : ℕ) * N.forms w x (p j) * minor (p ∘ j.succAbove)
  have term_le (j) : w.abs (term j) ≤ exp (∑ i, N.side w (p i)) * (N w x * N.maxMinor w u) := by
    grw [map_mul, map_mul, abs_forms_le, abs_forms_le, j.sum_univ_succAbove, exp_add]
    simp [mul_mul_mul_comm]
  have expansion : (N.exteriorPower _).forms w (ιMulti K _ (vecCons x u)) p = ∑ j, term j := by
    simp only [term, minor, forms_exteriorPower, det_succ_row_zero]
    rfl
  grw [expansion, w.abs.sum_le_card_pow_arch_mul (by positivity) fun j _ ↦ term_le j, mul_left_comm]
  simp
theorem NumberField.AdelicNorm.exists_det_eq_maxMinor (hu : LinearIndependent K u) : ∃ p : Fin m → ι,
    (of fun i j ↦ N.forms w (u i) (p j)).det ≠ 0 ∧ exp (-∑ j, N.side w (p j)) *
      w.abs (of fun i j ↦ N.forms w (u i) (p j)).det = N.maxMinor w u := by
  simpa only [forms_exteriorPower, exteriorPower_side] using
    exists_forms_eq _ (N.maxMinor_pos w hu)
theorem NumberField.AdelicNorm.exists_mul_maxMinor_le (hu : LinearIndependent K u) (x : V) :
    ∃ z ∈ span K (range u), N w (x + z) * N.maxMinor w u ≤ N.maxMinor w (vecCons x u) := by
  obtain ⟨p, ne, largest⟩ := N.exists_det_eq_maxMinor w hu
  set A := of fun i j ↦ N.forms w (u i) (p j)
  obtain ⟨c, hc : c ᵥ* A = fun j ↦ -N.forms w x (p j)⟩ :=
    vecMul_surjective_iff_isUnit.2 (A.isUnit_iff_isUnit_det.2 ne.isUnit) _
  let z := ∑ i, c i • u i
  have hz : z ∈ span K (range u) := (mem_span_range_iff_exists_fun K).2 ⟨_, rfl⟩
  have zero (j) : N.forms w (x + z) (p j) = 0 := by
    simpa [z, A, vecMul, dotProduct, eq_neg_iff_add_eq_zero, add_comm] using congrFun hc j
  let minor := (N.exteriorPower _).forms w (ιMulti K _ (vecCons (x + z) u))
  have value_le (k) := calc exp (-N.side w k) * w.abs (N.forms w (x + z) k) * N.maxMinor w u
    _ = exp (-∑ j, N.side w (vecCons k p j)) * w.abs (minor (vecCons k p)) := by
      simp [← largest, minor, det_succ_row_zero, Fin.sum_univ_succ, zero, exp_add,
        submatrix, A, mul_mul_mul_comm, mul_comm, -map_add]
    _ ≤ N.maxMinor w (vecCons (x + z) u) := Finite.le_ciSup_of_le _ le_rfl
    _ = N.maxMinor w (vecCons x u) := N.maxMinor_cons_add w hz
  exact ⟨z, hz, (iSup_mul_of_nonneg (by positivity) _).trans_le
    (Real.iSup_le value_le (by positivity))⟩
variable [FiniteDimensional K V] {U H : Submodule K V}
variable (U) in
noncomputable def NumberField.AdelicNorm.height : ℝ := placeAverage fun w ↦ log (N.maxMinor w ((↑) ∘ finBasis K U))
theorem NumberField.AdelicNorm.height_span (hu : LinearIndependent K u) :
    N.height (span K (range u)) = placeAverage fun w ↦ log (N.maxMinor w u) := by
  generalize span_eq : span K (range u) = U
  obtain rfl : m = finrank K U := by rw [← span_eq, finrank_span_eq_card hu, Fintype.card_fin]
  let b : _ → V := (↑) ∘ finBasis K U
  have hb : LinearIndependent K b := (finBasis K U).linearIndependent.map' _ U.ker_subtype
  obtain ⟨g, ne : g.det ≠ 0, eq : ∀ i, ∑ j, g i j • u j = b i⟩ :=
    hb.exists_det_ne_zero_of_mem_span fun i ↦ span_eq.ge (coe_mem _)
  have log_eq (w : Place K) : log (N.maxMinor w b) = log (w.abs g.det) + log (N.maxMinor w u) := by
    rw [← funext eq, maxMinor, AlternatingMap.map_sum_smul_eq_det_smul, smul_eq,
      log_mul (w.abs.ne_zero ne) (N.maxMinor_pos w hu).ne']
  rw [height, funext log_eq, placeAverage_add (Place.hasFiniteSupport_log_abs g.det)
      ((N.exteriorPower _).hasFiniteSupport_log (ιMulti K _ u)), placeAverage_log_abs, zero_add]
@[simp] theorem NumberField.AdelicNorm.height_bot : N.height ⊥ = 0 := by
  simpa [apply_eq] using N.height_span (u := ![]) linearIndependent_empty_type
@[simp] theorem NumberField.AdelicNorm.height_comap [FiniteDimensional K W] {f : W →ₗ[K] V} (hf : Injective f)
    (U : Submodule K W) : (N.comap f hf).height U = N.height (U.map f) := by
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  rw [map_span, ← range_comp, height_span _ hu,
    N.height_span (hu.map' f (LinearMap.ker_eq_bot.2 hf))]
  simp [apply_eq, comap]
theorem NumberField.AdelicNorm.height_top_eq {ι : Type*} [Fintype ι] (N : AdelicNorm K (ι → K) ι) :
    N.height ⊤ = placeAverage fun w ↦ log (w.abs (N.forms w).det) - ∑ i, N.side w i := by
  classical
  let e := Fintype.equivFin ι
  let u := (Pi.basisFun K ι).reindex e
  rw [← u.span_eq, N.height_span u.linearIndependent]
  congr with w
  obtain ⟨p, ne, largest⟩ := N.exists_det_eq_maxMinor w u.linearIndependent
  have injective : Injective p := fun i j eq ↦
    by_contra fun ne' ↦ ne (det_zero_of_column_eq ne' (by simp [eq]))
  obtain ⟨σ, rfl⟩ : ∃ σ : _ ≃ ι, ⇑σ = p :=
    ⟨.ofBijective p (injective.bijective_of_nat_card_le (by simp)), rfl⟩
  have minor_eq : (of fun i j ↦ N.forms w (u i) (σ j)) =
      (N.forms w).toMatrix'ᵀ.reindex e σ.symm := by simp [u, submatrix]
  rw [← largest, log_mul (exp_ne_zero _) (w.abs.ne_zero ne), minor_eq, det_reindex]
  simp [neg_add_eq_sub, σ.sum_comp]
theorem NumberField.AdelicNorm.height_span_sup (hu : LinearIndependent K u) (hx : x ∉ span K (range u)) :
    N.height (span K (range u) ⊔ K ∙ x) =
      placeAverage fun w ↦ log (N.maxMinor w (vecCons x u)) := by
  simpa [span_insert, sup_comm] using N.height_span (u := vecCons x u) (hu.finCons hx)
variable {N} {s t : ℝ} {φ : Dual K V}
theorem NumberField.AdelicNorm.meanLogDistLE_height_sub : N.MeanLogDistLE U (N.height (U ⊔ K ∙ x) - N.height U) x := by
  by_cases hx : x ∈ U
  · exact meanLogDistLE_of_mem hx
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  have fin_u : HasFiniteSupport (fun w ↦ log (N.maxMinor w u)) :=
    (N.exteriorPower m).hasFiniteSupport_log (ιMulti K m u)
  have fin_cons : HasFiniteSupport (fun w ↦ log (N.maxMinor w (vecCons x u))) :=
    (N.exteriorPower (m + 1)).hasFiniteSupport_log (ιMulti K _ (vecCons x u))
  rw [N.height_span_sup hu hx, N.height_span hu, ← placeAverage_sub fin_cons fin_u]
  refine ⟨_, by fun_prop, le_rfl, fun w ↦ ?_⟩
  have pos := N.maxMinor_pos w hu
  obtain ⟨z, hz, le⟩ := N.exists_mul_maxMinor_le w hu x
  exact ⟨z, hz, by grw [exp_sub, exp_log pos, le_div_iff₀ pos, le, ← le_exp_log]⟩
theorem NumberField.AdelicNorm.MeanLogDistLE.height_le (near : N.MeanLogDistLE U t x) (hx : x ∉ U) :
    N.height (U ⊔ K ∙ x) ≤ N.height U + (t + finrank K U) := by
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  obtain ⟨μ, _, average, near⟩ := near
  have log_le (w : Place K) :
      log (N.maxMinor w (vecCons x u)) ≤ w.arch * m + (μ w + log (N.maxMinor w u)) := by
    obtain ⟨z, hz, norm_le⟩ := near w
    have pos := N.maxMinor_pos w hu
    refine (log_le_iff_le_exp (N.maxMinor_pos w (hu.finCons hx))).2 ?_
    grw [exp_add, exp_add, exp_log pos, exp_nat_mul, ← add_one_le_exp, ← norm_le]
    exact (N.maxMinor_cons_add w hz).ge.trans (N.maxMinor_cons_le w)
  have fin_u : HasFiniteSupport (fun w ↦ log (N.maxMinor w u)) :=
    (N.exteriorPower m).hasFiniteSupport_log (ιMulti K m u)
  have fin_cons : HasFiniteSupport (fun w ↦ log (N.maxMinor w (vecCons x u))) :=
    (N.exteriorPower (m + 1)).hasFiniteSupport_log (ιMulti K _ (vecCons x u))
  have fin_arch := Place.hasFiniteSupport_arch (K := K)
  grw [N.height_span_sup hu hx, placeAverage_mono log_le, placeAverage_add, placeAverage_add,
    placeAverage_arch_mul, average, N.height_span hu, finrank_span_eq_card hu, Fintype.card_fin]
  exact le_of_eq (by ring)
variable (N) in
theorem NumberField.AdelicNorm.IsFormOfHeightLE.height_inf_ker_le (short : N.IsFormOfHeightLE H s φ) (hx : x ∈ H)
    (ne : φ x ≠ 0) :
    N.height (H ⊓ φ.ker) ≤ N.height H + s := by
  have near : N.MeanLogDistLE (H ⊓ φ.ker) _ x := meanLogDistLE_height_sub
  rw [inf_ker_sup_span hx ne] at near
  linarith [short.add_nonneg near hx ne]
theorem NumberField.AdelicNorm.height_inf_iInf_ker_le {α : Type*} [Fintype α] {φ : α → Dual K V} {C : α → ℝ}
    (short : ∀ a, N.IsFormOfHeightLE ⊤ (C a) (φ a)) (nonneg : ∀ a, 0 ≤ C a) (H : Submodule K V) :
    N.height (H ⊓ ⨅ a, (φ a).ker) ≤ N.height H + ∑ a, C a := by
  classical
  suffices ∀ s : Finset α, N.height (H ⊓ ⨅ a ∈ s, (φ a).ker) ≤ N.height H + ∑ a ∈ s, C a by
    simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s notMem ih =>
    set U := H ⊓ ⨅ a ∈ s, (φ a).ker
    have step : N.height (U ⊓ (φ a).ker) ≤ N.height U + C a := by
      by_cases! zero : ∀ x ∈ U, φ a x = 0
      · simpa [inf_of_le_left (b := (φ a).ker) zero] using nonneg a
      obtain ⟨x, hx, ne⟩ := zero
      exact ((short a).mono le_top).height_inf_ker_le N hx ne
    rw [Finset.iInf_insert, Finset.sum_insert notMem, inf_comm (φ a).ker, ← inf_assoc]
    linarith
theorem NumberField.AdelicNorm.height_le_sum {σ : Type*} [Fintype σ] {u : σ → V} (hu : LinearIndependent K u) {t : σ → ℝ}
    (short : ∀ i, N.IsShort (t i) (u i)) :
    N.height (span K (range u)) ≤ ∑ i, t i + Fintype.card σ ^ 2 := by
  suffices ∀ s : Finset σ, N.height (span K (u '' s)) ≤ ∑ i ∈ s, (t i + Fintype.card σ) by
    simpa [Finset.sum_add_distrib, sq] using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have rank_le : finrank K (span K (u '' s)) ≤ Fintype.card σ :=
      (Set.finrank_mono (image_subset_range ..)).trans (finrank_range_le_card u)
    grw [Finset.coe_cons, image_insert_eq, span_insert, sup_comm, Finset.sum_cons,
      (short i).meanLogDistLE.height_le (hu.notMem_span_image hi), ih, rank_le, add_comm]
theorem NumberField.AdelicNorm.height_le_of_isSpannedBy (spans : H.IsSpannedBy (N.MeanLogDistLE U t)) (le : U ≤ H)
    (hs : t + finrank K V ≤ s) : N.height H ≤ N.height U + (finrank K H - finrank K U) * s := by
  refine le_add_finrank_sub_mul_of_adjoin (F := N.height) le fun T hT lt ↦ ?_
  obtain ⟨x, ⟨hx, near⟩, notMem : x ∉ T⟩ :=
    not_subset.1 fun subset ↦ lt.not_ge (spans.trans (span_le.2 subset))
  exact ⟨x, hx, notMem, by grw [(near.mono le_rfl hT).height_le notMem, T.finrank_le, hs]⟩
variable {ι : Type*} [Finite ι] {B : Matrix (Fin m) ι K}
theorem NumberField.AdelicNorm.height_supNorm_span (hB : LinearIndependent K B.row) :
    (supNorm K ι).height (span K (range B.row)) = absLogHeight B.maximalMinor := by
  rw [height_span _ hB, absLogHeight_eq_placeAverage]
  simp [apply_eq, supNorm, maximalMinor, submatrix]
theorem NumberField.AdelicNorm.height_supNorm_nonneg (U : Submodule K (ι → K)) : 0 ≤ (supNorm K ι).height U := by
  obtain ⟨m, B, hB, rfl⟩ := U.exists_linearIndependent_span_eq
  exact (absLogHeight_nonneg _).trans_eq (height_supNorm_span hB).symm
theorem Submodule.EchelonBasis.absLogHeight₁_le {U : Submodule K (ι → K)}
    (E : U.EchelonBasis) (a i) : absLogHeight₁ (E.row a i) ≤ (supNorm K ι).height U := by
  let B := Matrix.of E.row
  have pivots : B.submatrix id E.pivot = 1 := Matrix.ext E.row_pivot
  calc absLogHeight₁ (B a i)
      = absLogHeight₁ (B.maximalMinor (update E.pivot a i) / B.maximalMinor E.pivot) := by
        rw [← B.adjugate_submatrix_mul_apply_eq_maximalMinor, maximalMinor, pivots]
        simp
    _ ≤ absLogHeight B.maximalMinor := absLogHeight₁_div_le_absLogHeight ..
    _ = _ := (height_supNorm_span E.linearIndependent).symm.trans (congrArg _ E.span_eq)
end
end


-- Lib.NumberField.Discriminant.Index
section
open IsLocalRing
namespace NumberField
variable {K E : Type*} [Field K] [NumberField K] [Field E] [CharZero E] [IsAlgClosed E]
  {O : ValuationSubring E} {p : ℕ} [Fact p.Prime]
theorem pow_sum_cycleType_sub_one_dvd_discr [DecidableEq (K →ₐ[ℚ] E)] (above : O.valuation p < 1)
    {σ : Gal(E/ℚ)} (inertial : σ ∈ O.inertia Gal(E/ℚ)) :
    p ^ ((Equiv.Perm.cycleType (α := K →ₐ[ℚ] E) (AlgEquiv.arrowCongr .refl σ)).map (· - 1)).sum ∣
      (discr K).natAbs := by
  set π : Equiv.Perm (K →ₐ[ℚ] E) := AlgEquiv.arrowCongr .refl σ
  have := O.charP_residueField Fact.out above
  let ι (τ : K →ₐ[ℚ] E) : 𝓞 K →+* O := (τ.toRingHom.comp (algebraMap _ K)).codRestrict O fun x ↦
    O.map_mem_of_isIntegral τ.toRingHom (by simp) x.2
  have trace_eq (x : 𝓞 K) : (Algebra.trace ℤ (𝓞 K) x : O) = ∑ τ, ι τ x := by
    ext
    simpa [ι, ← Algebra.coe_trace_int] using trace_eq_sum_embeddings E (K := ℚ) (x := (x : K))
  let b := RingOfIntegers.basis K
  let A := Matrix.of fun i τ ↦ residue O (ι τ (b i))
  have traceMatrix_eq : (Algebra.traceMatrix ℤ b).map (↑) = (A * A.transpose :) := by
    ext i j
    simpa [A, Matrix.mul_apply] using congrArg (residue O) (trace_eq (b i * b j))
  have col_eq (τ) : A.col (π τ) = A.col τ :=
    funext fun i ↦ O.residue_eq_iff_valuation_sub_lt_one.2 (inertial _ (ι τ (b i)).2)
  have rank_le : (A * A.transpose).rank + (π.cycleType.map (· - 1)).sum ≤
      Fintype.card (K →ₐ[ℚ] E) := by
    grw [Matrix.rank_mul_le_left, A.rank_eq_finrank_span_cols,
      finrank_span_le_ncard _ (Set.finite_range _),
      Equiv.Perm.ncard_range_add_sum_cycleType_le col_eq]
  rw [AlgHom.card, ← RingOfIntegers.rank, Module.finrank_eq_card_chooseBasisIndex] at rank_le
  rw [← Int.natCast_dvd, Nat.cast_pow]
  exact Matrix.pow_dvd_det_of_add_rank_le (K := ResidueField O) (by rwa [traceMatrix_eq])
end NumberField
end

-- Lib.LinearAlgebra.Denominator.Local
section
theorem Matrix.den_dvd_iff_forall_padic_norm_le_one {ι κ : Type} [Fintype ι] [Fintype κ]
    {α : Matrix ι κ ℚ} {N : ℕ} :
    α.den ∣ N ↔ ∀ (l : ℕ) [Fact l.Prime] i j, ‖N * (α i j : ℚ_[l])‖ ≤ 1 := by
  simp only [den_dvd_iff, Rat.den_dvd_iff_exists_intCast_eq,
    Rat.exists_intCast_eq_iff_forall_norm_le_one, Rat.cast_mul, Rat.cast_natCast]
  exact ⟨fun le l _ i j ↦ le i j l, fun le i j l _ ↦ le l i j⟩
end

-- Lib.Complex.Variety.Etale
section
open MvPolynomial
namespace ComplexPoint
variable {k A σ : Type*} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A]
  {z : σ → A} (hz : Algebra.IsEtaleCoordinates k z)
include hz
open Classical Algebra.FormallyUnramified in
theorem exists_sum_mul_eq_indicator_diagonal : ∃ S : Finset (A × A), ∀ x y : ComplexPoint k A,
    y ∘ z = x ∘ z → ∑ q ∈ S, x q.1 * y q.2 = if y = x then 1 else 0 := by
  let R := MvPolynomial σ k
  let := (aeval z : R →ₐ[k] A).toAlgebra
  have : Algebra.Etale R A := hz
  obtain ⟨S, idempotent⟩ := (elem R A).exists_finset
  refine ⟨S, fun x y same ↦ ?_⟩
  let := (aeval (x ∘ z) : R →ₐ[k] ℂ).toAlgebra
  let x' : A →ₐ[R] ℂ := ⟨x, comp_aeval_apply z x⟩
  let y' : A →ₐ[R] ℂ := ⟨y, fun P ↦ (comp_aeval_apply z y P).trans congr(aeval $same P)⟩
  let e := equalizerIdempotent x' y'
  have sum_eq : ∑ q ∈ S, x' q.1 * y' q.2 = e := by simp [e, equalizerIdempotent, idempotent]
  have one_iff : e = 1 ↔ ∀ a, x a = y a := equalizerIdempotent_eq_one_iff.trans AlgHom.ext_iff
  refine sum_eq.trans ?_
  split_ifs with eq
  · simp [one_iff, eq]
  ·
    exact (isIdempotentElem_equalizerIdempotent x' y').eq_zero_or_one.resolve_right
      fun one ↦ eq (AlgHom.ext (one_iff.1 one)).symm
end ComplexPoint
end

-- Lib.Complex.Holomorphic.Roots
alias Up0199_funext := funext
alias Up0199_funext_iff := funext_iff
section
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {c : E}
theorem AnalyticAt.exists_eq_zero_iff [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [FiniteDimensional ℂ F] {G : E × F → F} {r : F} {d : F →L[ℂ] F}
    (hG : AnalyticAt ℂ G (c, r)) (zero : G (c, r) = 0) (slope : HasFDerivAt (G ⟨c, ·⟩) d r)
    (injective : Function.Injective d) :
    ∃ g, AnalyticAt ℂ g c ∧ g c = r ∧ ∀ᶠ q in 𝓝 (c, r), G q = 0 ↔ g q.1 = q.2 := by
  have fibre := hG.differentiableAt.hasFDerivAt.comp r (hasFDerivAt_prodMk_right (𝕜 := ℂ) c r)
  have invertible : (fderiv ℂ G (c, r) ∘L .inr ℂ E F).IsInvertible :=
    ⟨(LinearEquiv.ofInjectiveEndo d.1 injective).toContinuousLinearEquiv, slope.unique fibre⟩
  have smooth : ContDiffAt ℂ ⊤ G (c, r) := hG.contDiffAt
  have graph := smooth.eventually_apply_eq_iff_implicitFunction (by simp) invertible
  exact ⟨_, (smooth.contDiffAt_implicitFunction (by simp) invertible).analyticAt,
    graph.self_of_nhds.1 rfl, zero ▸ graph⟩
namespace MvPolynomial
variable {R ι : Type*} [CommRing R] [Fintype ι] {x : E → R →+* ℂ}
  (hx : ∀ r, AnalyticAt ℂ (x · r) c)
include hx
theorem analyticAt_eval₂ {w : E → ι → ℂ} (hw : AnalyticAt ℂ w c) (P : MvPolynomial ι R) :
    AnalyticAt ℂ (fun z ↦ eval₂ (x z) (w z) P) c := by
  simp only [eval₂_eq]
  have := analyticAt_pi_iff.1 hw
  fun_prop
theorem exists_analyticAt_eval₂_eq_zero_iff [CompleteSpace E] [DecidableEq ι]
    {f : ι → MvPolynomial ι R} {w : ι → ℂ} (root : ∀ j, eval₂ (x c) w (f j) = 0)
    (simple : (Matrix.of fun i j ↦ eval₂ (x c) w (pderiv i (f j))).det ≠ 0) :
    ∃ ρ : E → ι → ℂ, AnalyticAt ℂ ρ c ∧ ρ c = w ∧
      ∀ᶠ q in 𝓝 (c, w), (∀ j, eval₂ (x q.1) q.2 (f j) = 0) ↔ ρ q.1 = q.2 := by
  set J := Matrix.of fun i j ↦ eval₂ (x c) w (pderiv i (f j))
  let G (q : E × (ι → ℂ)) (j) := eval₂ (x q.1) q.2 (f j)
  have hG : AnalyticAt ℂ G (c, w) :=
    .pi fun j ↦ analyticAt_eval₂ (fun r ↦ (hx r).comp_of_eq analyticAt_fst rfl) analyticAt_snd (f j)
  have slope : HasFDerivAt (G ⟨c, ·⟩) J.vecMulLinear.toContinuousLinearMap w := by
    algebraize [x c]
    refine hasFDerivAt_pi'' fun j ↦ ((f j).hasFDerivAt_aeval w).congr_fderiv ?_
    ext v
    simp [J, Matrix.vecMul, dotProduct, derivAlong_apply, aeval_def, RingHom.algebraMap_toAlgebra]
  simpa only [Up0199_funext_iff (f := G _)] using! hG.exists_eq_zero_iff (Up0199_funext root) slope
    (J.vecMul_injective_of_isUnit (J.isUnit_iff_isUnit_det.2 simple.isUnit))
end MvPolynomial
end

-- Lib.Complex.Variety.FiniteEtale
section
open MvPolynomial Topology
open FunctionField (partials)
theorem Algebra.Etale.exists_square_presentation (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Etale R S] :
    ∃ (ι : Type) (_ : Fintype ι) (P : SubmersivePresentation R S ι ι), ∀ i, P.map i = i := by
  obtain ⟨ι, κ, _, _, P, dim⟩ := (iff_isStandardSmoothOfRelativeDimension_zero.1 ‹_›).out
  let e := Equiv.ofBijective _ (P.map_inj.bijective_of_nat_card_le (Nat.le_of_sub_eq_zero dim))
  exact ⟨κ, .ofFinite κ, P.reindex e (.refl κ), e.symm_apply_apply⟩
section
namespace ComplexPoint
end ComplexPoint
open ComplexPoint
variable {k B σ : Type*} [Field k] [Algebra k ℂ] [CommRing B] [Algebra k B] {z : σ → B}
  {Δ : MvPolynomial σ k} (hz : Algebra.FiniteEtaleAway z Δ)
section Etale
variable [Fintype σ] (etale : Algebra.IsEtaleCoordinates k z)
include etale
theorem ComplexPoint.exists_analytic_local_inverse (y : ComplexPoint k B) :
    ∃ s : (σ → ℂ) → ComplexPoint k B, (∀ b, AnalyticAt ℂ (s · b) (y ∘ z)) ∧
      (∀ᶠ u : ComplexPoint k B in 𝓝 y, s (u ∘ z) = u) ∧ ∀ᶠ ξ in 𝓝 (y ∘ z), s ξ ∘ z = ξ := by
  classical
  let := (aeval z : MvPolynomial σ k →ₐ[k] B).toAlgebra
  have : Algebra.Etale (MvPolynomial σ k) B := etale
  obtain ⟨ι, _, P, square⟩ := Algebra.Etale.exists_square_presentation (MvPolynomial σ k) B
  let x (ξ : σ → ℂ) := (aeval (R := k) ξ).toRingHom
  let w := y ∘ P.val
  have hx (F) : AnalyticAt ℂ (x · F) (y ∘ z) :=
    .aeval_mvPolynomial (analyticAt_pi_iff.1 analyticAt_id) F
  have value (u : ComplexPoint k B) (F) : eval₂ (x (u ∘ z)) (u ∘ P.val) F = u (aeval P.val F) := by
    have above : u.toRingHom.comp (algebraMap _ B) = x (u ∘ z) := RingHom.ext (comp_aeval_apply z u)
    exact above ▸ (map_aeval P.val u.toRingHom F).symm
  have jacobian : (Matrix.of fun i j ↦ eval₂ (x (y ∘ z)) w (pderiv i (P.relation j))).det =
      y P.jacobian := by
    rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply, AlgHom.map_det, AlgHom.map_det]
    congr! 1
    ext i j
    simp [w, value, P.jacobiMatrix_apply, square]
  obtain ⟨ρ, hρ, centre, graph⟩ := exists_analyticAt_eval₂_eq_zero_iff hx (by simp [w, value])
    (jacobian.trans_ne (P.jacobian_isUnit.map y).ne_zero)
  have points : ∀ᶠ ξ in 𝓝 (y ∘ z), ∃ s : ComplexPoint k B,
      ∀ F, s (aeval P.val F) = eval₂ (x ξ) (ρ ξ) F := by
    rw [← centre] at graph
    filter_upwards [(continuousAt_id.prodMk hρ.continuousAt).eventually graph] with ξ root
    have kernel : RingHom.ker (aeval P.val) ≤ RingHom.ker (eval₂Hom (x ξ) (ρ ξ)) := by
      rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker, Ideal.span_le]
      exact Set.range_subset_iff.2 (root.2 rfl)
    exact ⟨_, AlgHom.liftOfSurjective_apply ((aeval P.val).restrictScalars k)
      P.aeval_val_surjective (aevalTower (aeval ξ) (ρ ξ)) kernel⟩
  obtain ⟨s, hs⟩ := points.choice
  have analytic : ∀ b, AnalyticAt ℂ (s · b) (y ∘ z) := P.aeval_val_surjective.forall.2 fun F ↦
    (analyticAt_eval₂ hx hρ F).congr (hs.mono fun ξ eq ↦ (eq F).symm)
  have above : ∀ᶠ ξ in 𝓝 (y ∘ z), s ξ ∘ z = ξ := hs.mono fun ξ eq ↦ funext fun i ↦ by
    simpa [x, RingHom.algebraMap_toAlgebra] using eq (C (X i))
  have solution : Continuous fun u : ComplexPoint k B ↦ (u ∘ z, u ∘ P.val) :=
    (continuous_pi fun i ↦ ComplexPoint.continuous_apply (k := k) (z i)).prodMk
      (continuous_pi fun i ↦ ComplexPoint.continuous_apply (k := k) (P.val i))
  refine ⟨s, analytic, ?_, above⟩
  filter_upwards [solution.fst.continuousAt hs, solution.continuousAt graph] with u eq root
  refine AlgHom.ext (P.aeval_val_surjective.forall.2 fun F ↦ ?_)
  rw [eq, root.1 (by simp [value]), value]
noncomputable def Algebra.IsEtaleCoordinates.domain :
    RiemannDomain (ComplexPoint k B) (σ → ℂ) where
  toFun x i := x (z i)
  isLocalHomeomorph := by
    choose s analytic left right using exists_analytic_local_inverse etale
    have injective : IsLocallyInjective fun (x : ComplexPoint k B) i ↦ x (z i) :=
      isLocallyInjective_iff_nhds.2 fun y ↦ ⟨_, left y, by
        intro u hu v hv h
        exact (show s y (u ∘ z) = u from hu).symm.trans ((congrArg (s y) h).trans hv)⟩
    refine injective.isLocalHomeomorph (continuous_pi fun i ↦
      ComplexPoint.continuous_apply (k := k) (z i)) (.of_nhds_le fun y ↦ ?_)
    refine Filter.le_map_of_right_inverse (right y) (tendsto_iff.2 fun b ↦ ?_)
    simpa only [(left y).self_of_nhds] using! (analytic y b).continuousAt.tendsto
theorem ComplexPoint.holomorphic_apply (b : B) : etale.domain.Holomorphic (· b) := by
  intro y
  obtain ⟨s, analytic, left, -⟩ := exists_analytic_local_inverse etale y
  exact (analytic b).congr <| (etale.domain.comp_comp_sheet _ y).symm.trans <|
    etale.domain.comp_sheet_congr (left.mono fun u eq ↦ congr($eq b))
theorem ComplexPoint.fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p : RiemannDomain (ComplexPoint k B) E} (hp : ∀ b, p.Holomorphic (· b))
    (x : ComplexPoint k B) (v : E) (a : B) :
    p.fderiv ℂ (· a) x v = ∑ i, x (partials k z i a) * p.fderiv ℂ (· (z i)) x v := by
  let φ : B →ₐ[k] p.holomorphic := (AlgHom.pi id).codRestrict (p.holomorphic.restrictScalars k) hp
  let D := (p.derivation v).restrictScalars k
  have chain : D (φ a) = ∑ i, φ (partials k z i a) • D (φ (z i)) := etale.apply_algHom φ D a
  simpa using! congr(($chain).1 x)
end Etale
include hz in
theorem ComplexPoint.aeval_ne_zero (x : ComplexPoint k B) : aeval (x ∘ z) Δ ≠ 0 :=
  (comp_aeval_apply z x Δ).symm.trans_ne (hz.isUnit.map x).ne_zero
variable [Fintype σ]
include hz
open Set
theorem ComplexPoint.isPolyBounded_apply (b : B) :
    IsPolyBounded ⊤ (fun x : ComplexPoint k B ↦ x b) fun x ↦ Δ.exhaustion (x ∘ z) := by
  obtain ⟨n, integral⟩ := hz.exists_isIntegralElem b
  set E := fun x : ComplexPoint k B ↦ Δ.exhaustion (x ∘ z)
  have coords : IsPolyBounded ⊤ (fun x : ComplexPoint k B ↦ x ∘ z) E := Δ.isPolyBounded_exhaustion _
  have inv : IsPolyBounded ⊤ (fun x ↦ (x (aeval z Δ))⁻¹) E := isPolyBounded_self.of_le <|
    .of_forall fun x ↦ by simpa [comp_aeval_apply] using! Δ.inv_norm_aeval_le_exhaustion (x ∘ z)
  refine ((inv.pow n).mul ((isPolyBounded_apply_of_isIntegralElem integral).comp coords)).congr
    (.of_forall fun x ↦ ?_)
  simp [(hz.isUnit.map x).ne_zero, -map_aeval]
theorem ComplexPoint.isProperMap_of_finiteEtaleAway :
    IsProperMap (codRestrict hz.etale.domain {ξ | aeval ξ Δ ≠ 0} (aeval_ne_zero hz)) := by
  refine isProperMap_of_norm_le (hz.etale.domain.continuous.subtype_mk _) fun b ↦ ?_
  obtain ⟨C, l, le⟩ := isPolyBounded_top.1 (isPolyBounded_apply hz b)
  let E (ξ : {ξ : σ → ℂ | aeval ξ Δ ≠ 0}) := Δ.exhaustion ξ
  have continuous : Continuous E := by
    have hΔ : Continuous fun ξ : {ξ : σ → ℂ | aeval ξ Δ ≠ 0} ↦ aeval ξ.val Δ :=
      (ComplexPoint.continuous_aeval Δ).comp continuous_subtype_val
    unfold E exhaustion
    exact (continuous_const.add continuous_subtype_val.norm).add
      (hΔ.norm.inv₀ fun ξ ↦ norm_ne_zero_iff.mpr ξ.property)
  exact ⟨fun ξ ↦ C * (1 + ‖E ξ‖) ^ l, by fun_prop, le⟩
theorem ComplexPoint.isCoveringMapOn : IsCoveringMapOn hz.etale.domain {ξ | aeval ξ Δ ≠ 0} :=
  hz.etale.domain.isLocalHomeomorph.isCoveringMapOn_of_isProperMap
    (isOpen_ne_fun (continuous_aeval Δ) continuous_const) _ (isProperMap_of_finiteEtaleAway hz)
theorem ComplexPoint.finite_fiber (ξ) : (hz.etale.domain ⁻¹' {ξ}).Finite :=
  hz.etale.domain.isLocalHomeomorph.finite_fiber <|
    (isProperMap_of_finiteEtaleAway hz).isCompact_preimage
      (subsingleton_singleton.preimage Subtype.val_injective).isCompact
end
end

-- Lib.Complex.Variety.Domination
section
open Asymptotics MvPolynomial Topology Filter
variable {k K A ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι] [CommRing A] [Algebra k A]
  [Algebra A K] [IsScalarTower k A K] [FaithfulSMul A K]
theorem pi_norm_pow [Nonempty ι] (z : ι → ℂ) (n : ℕ) : ‖fun i ↦ z i ^ n‖ = ‖z‖ ^ n := by
  simp [Pi.norm_def, ← NNReal.coe_pow, Function.comp_def,
    Finset.apply_sup_eq_sup_comp_of_nonempty (pow_left_mono n) Finset.univ_nonempty]
variable [Algebra k ℂ]
theorem IsValuativelyDominated.exists_pos_le_norm {a : K} {b : ι → K}
    (h : IsValuativelyDominated k a b) (ha : a ≠ 0) :
    ∃ δ > 0, ∀ w : ι → ℂ, SpecializesOver k (b · / a) w → δ ≤ ‖w‖ := by
  obtain ⟨P, hP0, hP⟩ := h.exists_aeval_div_eq_one ha
  obtain ⟨δ, hδ, small⟩ : ∃ δ > 0, ∀ ⦃w : ι → ℂ⦄, ‖w‖ < δ → aeval w P ≠ 1 :=
    NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1
      ((ComplexPoint.continuous_aeval P).continuousAt.eventually_ne (by simp [hP0]))
  refine ⟨δ, hδ, fun w hw ↦ not_lt.1 fun lt ↦ small lt ?_⟩
  simpa [hP, sub_eq_zero] using hw (P - 1)
namespace ComplexPoint
theorem isBigO_of_isValuativelyDominated {a : A} {b : ι → A}
    (h : IsValuativelyDominated k (algebraMap A K a) fun j ↦ algebraMap A K (b j)) :
    (fun x : ComplexPoint k A ↦ x a) =O[⊤] fun x j ↦ x (b j) := by
  obtain rfl | ha := eq_or_ne a 0
  · simpa only [map_zero] using isBigO_zero _ _
  obtain ⟨δ, hδ, large⟩ := h.exists_pos_le_norm (by simpa using ha)
  refine isBigO_iff''.2 ⟨δ, hδ, .of_forall fun x ↦ ?_⟩
  obtain zero | ne := eq_or_ne (x a) 0
  · simp [zero]
  have specializes : SpecializesOver k (algebraMap A K) x :=
    .comp_of_injective id (IsScalarTower.toAlgHom k A K) (FaithfulSMul.algebraMap_injective A K) x
  have quotients : δ ≤ ‖fun j ↦ x (b j) / x a‖ :=
    large _ (by simpa using specializes.aeval_div (X ∘ b) (fun _ ↦ X a) (by simp [ne]))
  calc δ * ‖x a‖ ≤ ‖x a • fun j ↦ x (b j) / x a‖ := by grw [norm_smul, ← quotients, mul_comm]
    _ = ‖fun j ↦ x (b j)‖ := by simp [Pi.smul_def, mul_div_cancel₀, ne]
end ComplexPoint
end

-- Lib.Complex.Multivalued.Basic
section
abbrev sourceTypeUp0209.{u} {α : Sort u} (_ : α) : Sort u := α
open MvPolynomial Set Filter Topology MulAction
structure UniversalCover (σ : Type) extends TopCat.{0}, RiemannDomain carrier (σ → ℂ) where
  discr : MvPolynomial σ ℂ
  range_eq : range toFun = {ξ | eval ξ discr ≠ 0}
  isCoveringMapOn : IsCoveringMapOn toFun {ξ | eval ξ discr ≠ 0}
  [simplyConnectedSpace : SimplyConnectedSpace carrier]
instance srcUp02091 : sourceTypeUp0209 (@UniversalCover.simplyConnectedSpace) := @UniversalCover.simplyConnectedSpace
theorem MvPolynomial.exists_universalCover {σ : Type} [Fintype σ] {Δ : MvPolynomial σ ℂ}
    (ne : Δ ≠ 0) : ∃ p : UniversalCover σ, p.discr = Δ := by
  have connected : IsConnected {ξ | eval ξ Δ ≠ 0} :=
    ⟨(dense_eval_ne_zero ne).nonempty, Δ.isPreconnected_eval_ne_zero⟩
  obtain ⟨Y, _, c, _, -, isCoveringMapOn, range_eq⟩ :=
    Δ.isOpen_eval_ne_zero.exists_simplyConnectedSpace_isCoveringMapOn (σ → ℂ) connected
  let p : UniversalCover σ :=
    { toTopCat := .of Y
      toFun := c
      isLocalHomeomorph := isCoveringMapOn.isLocalHomeomorph fun y ↦ range_eq.le ⟨y, rfl⟩
      discr := Δ
      range_eq
      isCoveringMapOn }
  exact ⟨p, rfl⟩
section
namespace UniversalCover
end UniversalCover
open UniversalCover
variable {σ : Type} {X V : Type*} (p : UniversalCover σ)
abbrev UniversalCover.Y : Type := p.carrier
instance : LocallyPathConnectedSpace p.Y := p.locallyPathConnectedSpace
instance [Finite σ] : LocallyCompactSpace p.Y := p.locallyCompactSpace
instance : CoeFun (UniversalCover σ) fun p ↦ p.Y → σ → ℂ := ⟨fun p ↦ p.toFun⟩
abbrev UniversalCover.base : Set (σ → ℂ) := {ξ | eval ξ p.discr ≠ 0}
theorem UniversalCover.eval_discr_ne_zero (y : p.Y) : eval (p y) p.discr ≠ 0 := p.range_eq.le ⟨y, rfl⟩
theorem UniversalCover.isCoveringMap : IsCoveringMap (codRestrict p p.base p.eval_discr_ne_zero) :=
  have all : univ = p ⁻¹' p.base := (eq_univ_of_forall p.eval_discr_ne_zero).symm
  p.isCoveringMapOn.isCoveringMap_restrictPreimage.comp_homeomorph
    ((Homeomorph.Set.univ p.Y).symm.trans (.setCongr all))
instance : T2Space p.Y := p.isCoveringMap.isSeparatedMap.t2Space p.isCoveringMap.continuous
theorem UniversalCover.discr_ne_zero : p.discr ≠ 0 :=
  ne_zero_of_map (p.eval_discr_ne_zero (Classical.arbitrary p.Y))
@[simp] theorem UniversalCover.apply_smul (γ : deck p) (y : p.Y) : p (γ • y) = p y := deck.proj_smul γ y
variable [TopologicalSpace X] {q : X → σ → ℂ}
variable (q) in
abbrev UniversalCover.Branch := {e : C(p.Y, X) // q ∘ e = p}
instance : CoeFun (p.Branch q) fun _ ↦ p.Y → X := ⟨(·.1)⟩
theorem UniversalCover.Branch.apply_eq {p : UniversalCover σ} (e : p.Branch q) (y : p.Y) : q (e y) = p y :=
  congrFun e.2 y
theorem UniversalCover.Branch.isLocalHomeomorph {p : UniversalCover σ} {q : RiemannDomain X (σ → ℂ)}
    (e : p.Branch q) : IsLocalHomeomorph e :=
  .of_comp (e.2.symm.subst p.isLocalHomeomorph) q.isLocalHomeomorph e.1.continuous
theorem UniversalCover.Branch.comp_sheet {p : UniversalCover σ} {q : RiemannDomain X (σ → ℂ)} (e : p.Branch q)
    (y : p.Y) : e ∘ p.sheet y =ᶠ[𝓝 (p y)] q.sheet (e y) := by
  have continuous := e.1.continuous.continuousAt.comp (p.continuousAt_sheet y)
  simpa using! q.eventuallyEq_sheet_comp continuous
    ((p.eventually_apply_sheet y).mono fun _ ↦ (e.apply_eq _).trans)
instance : MulAction (deck p) (p.Branch q) where
  smul γ e := ⟨e.1.comp γ⁻¹.1, (have eqStep1 := e.2; congr(($eqStep1) ∘ _)).trans γ⁻¹.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
@[simp] theorem UniversalCover.smul_branch_apply (γ : deck p) (e : p.Branch q) (y : p.Y) :
    (γ • e) y = e (γ⁻¹ • y) := rfl
instance (H : Subgroup (deck p)) : ContinuousConstSMul H p.Y := ⟨fun h ↦ continuous_const_smul h.1⟩
theorem UniversalCover.bijOn_branch (hq : IsCoveringMapOn q p.base) (y : p.Y) :
    BijOn (fun e : p.Branch q ↦ e y) univ (q ⁻¹' {p y}) := by
  have lift {x} (hx : q x = p y) : ∃! e : C(p.Y, X), e y = x ∧ q ∘ e = p :=
    hq.existsUnique_continuousMap_lifts ⟨_, p.continuous⟩ hx p.eval_discr_ne_zero
  refine ⟨fun e _ ↦ congrFun e.2 y, fun e _ e' _ eq ↦ ?_, fun x hx ↦ ?_⟩
  · exact Subtype.ext ((lift (congrFun e'.2 y)).unique ⟨eq, e.2⟩ ⟨rfl, e'.2⟩)
  · obtain ⟨e, through, above⟩ := (lift hx).exists
    exact ⟨⟨e, above⟩, trivial, through⟩
theorem UniversalCover.finite_branch (hq : IsCoveringMapOn q p.base) (finite : ∀ ξ, (q ⁻¹' {ξ}).Finite) :
    Finite (p.Branch q) :=
  finite_univ_iff.1 ((p.bijOn_branch hq (Classical.arbitrary _)).finite_iff_finite.2 (finite _))
theorem UniversalCover.exists_branch_apply_eq (hq : IsCoveringMapOn q p.base) {x : X} (hx : q x ∈ p.base) :
    ∃ (e : p.Branch q) (y : p.Y), e y = x := by
  obtain ⟨y, above⟩ := p.range_eq.ge hx
  obtain ⟨e, -, through⟩ := (p.bijOn_branch hq y).surjOn above.symm
  exact ⟨e, y, through⟩
theorem UniversalCover.eq_id_of_apply_eq {g : p.Y → p.Y} (hg : Continuous g) (above : ∀ y, p (g y) = p y) {x}
    (fixed : g x = x) : g = id :=
  p.isCoveringMap.eq_of_comp_eq hg continuous_id (funext fun y ↦ Subtype.ext (above y)) x fixed
theorem UniversalCover.exists_smul_eq {x y : p.Y} (eq : p y = p x) : ∃ γ : deck p, γ • x = y := by
  obtain ⟨e, -, rfl : e x = y⟩ := (p.bijOn_branch p.isCoveringMapOn x).surjOn eq
  obtain ⟨e', -, back : e' (e x) = x⟩ := (p.bijOn_branch p.isCoveringMapOn _).surjOn eq.symm
  have inverse (e e' : p.Branch p) {x} (back : e' (e x) = x) : Function.LeftInverse e' e :=
    congrFun <| p.eq_id_of_apply_eq (e'.1.comp e.1).continuous (by simp [Branch.apply_eq]) back
  let γ : p.Y ≃ₜ p.Y :=
    { toFun := e, invFun := e', left_inv := inverse e e' back,
      right_inv := inverse e' e (x := e x) (by rw [back]) }
  exact ⟨⟨γ, e.2⟩, rfl⟩
instance : IsCancelSMul (deck p) p.Y := isCancelSMul_iff_eq_one_of_smul_eq.2 fun γ _ fixed ↦
  Subtype.ext <| DFunLike.ext' <| p.eq_id_of_apply_eq γ.1.continuous (p.apply_smul γ) fixed
theorem UniversalCover.isQuotientCoveringMap :
    IsQuotientCoveringMap (codRestrict p p.base p.eval_discr_ne_zero) (deck p) :=
  have fibre {x y} : p y = p x ↔ y ∈ orbit (deck p) x :=
    ⟨p.exists_smul_eq, fun ⟨γ, moves⟩ ↦ moves ▸ p.apply_smul γ x⟩
  (isQuotientCoveringMap_iff_isCoveringMap_and ..).2 ⟨p.isCoveringMap,
    (surjective_codRestrict _).2 p.range_eq, inferInstance, inferInstance,
    Subtype.ext_iff.trans fibre⟩
theorem UniversalCover.exists_map {τ : Type} (c : UniversalCover τ)
    {g : (τ → ℂ) → σ → ℂ} (hg : Continuous g) (mem : ∀ x, g (c x) ∈ p.base) {x y}
    (above : p y = g (c x)) : ∃ (j : C(c.Y, p.Y)) (ρ : deck c →* deck p), j x = y ∧
      (∀ x, p (j x) = g (c x)) ∧ ∀ γ x, j (γ • x) = ρ γ • j x := by
  let g' : C(c.Y, p.base) := ⟨_, (hg.comp c.continuous).subtype_mk mem⟩
  obtain ⟨j, ρ, start, lifts, moves⟩ := p.isQuotientCoveringMap.exists_equivariant_lift
    (H := deck c) g' (by simp [g']) (Subtype.ext above)
  exact ⟨j, ρ, start, fun x ↦ congr(($lifts x).1), moves⟩
section Translate
variable {p} {H : Subgroup (deck p)} {f : p.Y → V}
noncomputable def UniversalCover.translate (f : p.Y → V) (c : deck p ⧸ H) (y : p.Y) : V := f (c.out⁻¹ • y)
variable (invariant : ∀ (h : H) y, f (h • y) = f y)
include invariant
theorem UniversalCover.translate_mk (γ : deck p) (y : p.Y) : translate f (γ : deck p ⧸ H) y = f (γ⁻¹ • y) := by
  obtain ⟨h, eq⟩ := QuotientGroup.mk_out_eq_mul H γ
  simpa only [translate, eq, mul_inv_rev, mul_smul] using! invariant h⁻¹ _
theorem UniversalCover.translate_smul (γ : deck p) (c : deck p ⧸ H) (y : p.Y) :
    translate f (γ • c) (γ • y) = translate f c y := by
  obtain ⟨δ, rfl⟩ := QuotientGroup.mk_surjective c
  simp [translate_mk invariant, mul_smul, -QuotientGroup.mk_mul]
end Translate
theorem UniversalCover.exists_eventually_lt_of_invariant {w : p.Y → ℝ} (hw : Continuous w) {H : Subgroup (deck p)}
    [H.FiniteIndex] (invariant : ∀ (h : H) y, w (h • y) = w y) (y : p.Y) :
    ∃ c : deck p ⧸ H, ∀ M, translate w c y < M → ∀ᶠ x in comap p (𝓝 (p y)), w x < M := by
  obtain ⟨c, largest⟩ := Finite.exists_max (translate (H := H) w · y)
  refine ⟨c, fun M lt ↦ ?_⟩
  have near : ∀ᶠ z in 𝓝 y, ∀ c : deck p ⧸ H, translate w c z < M := eventually_all.2 fun c ↦
    ((hw.comp (continuous_const_smul _)).tendsto y).eventually_lt_const ((largest c).trans_lt lt)
  filter_upwards [preimage_mem_comap (p.isOpenMap.image_mem_nhds near)] with z ⟨z', lt, eq⟩
  obtain ⟨γ, rfl⟩ := p.exists_smul_eq eq.symm
  simpa [translate_mk invariant] using lt ↑γ⁻¹
variable [Fintype σ]
theorem UniversalCover.Branch.holomorphic {p : UniversalCover σ} (e : p.Branch q) : p.Holomorphic (q ∘ e) :=
  e.2.symm.subst p.holomorphic_proj
theorem UniversalCover.Branch.fderiv_comp {p : UniversalCover σ} {q : RiemannDomain X (σ → ℂ)}
    (e : p.Branch q) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : X → F) (y v) :
    p.fderiv ℂ (fun y ↦ f (e y)) y v = q.fderiv ℂ f (e y) v := by
  have same : fderiv ℂ (f ∘ e ∘ p.sheet y) (p y) = fderiv ℂ (f ∘ q.sheet (e y)) (p y) :=
    ((e.comp_sheet y).fun_comp f).fderiv_eq
  simpa only [RiemannDomain.fderiv, e.apply_eq] using! congr($same v)
theorem UniversalCover.holomorphic_comp_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : p.Y → F}
    (hf : p.Holomorphic f) (γ : deck p) : p.Holomorphic (fun y ↦ f (γ • y)) :=
  hf.comp (by fun_prop) (by simpa [Function.comp_def] using p.holomorphic_proj)
noncomputable instance : MulSemiringAction (deck p) p.holomorphic where
  smul γ f := ⟨_, p.holomorphic_comp_smul f.2 γ⁻¹⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl
theorem RiemannDomain.holomorphic_aeval {k : Type*} [CommRing k] [Algebra k ℂ]
    (q : RiemannDomain X (σ → ℂ)) (P : MvPolynomial σ k) : q.Holomorphic (fun x ↦ aeval (q x) P) :=
  RiemannDomain.holomorphic_comp_proj fun _ ↦
    .aeval_mvPolynomial (analyticAt_pi_iff.1 analyticAt_id) P
variable {p} in
theorem UniversalCover.exists_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} {g : E → σ → ℂ}
    (hs : IsOpen s) (convex : Convex ℝ s) (hg : AnalyticOnNhd ℂ g s) (maps : MapsTo g s p.base)
    {z : E} (hz : z ∈ s) {x : p.Y} (hx : p x = g z) :
    ∃ β, (∀ w ∈ s, p.IsHolomorphicAt β w) ∧ EqOn (p ∘ β) g s ∧ β z = x := by
  obtain ⟨β, continuousOn, lifts, through⟩ :=
    p.isCoveringMapOn.exists_continuousOn_lift convex hg.continuousOn maps hz hx
  have analytic : AnalyticOnNhd ℂ (p ∘ β) s := hg.congr hs (EqOn.symm lifts)
  exact ⟨β, fun w hw ↦ ⟨continuousOn.continuousAt (hs.mem_nhds hw), analytic w hw⟩, lifts, through⟩
def UniversalCover.sublevelSet (T : ℕ) : Set (σ → ℂ) := {ξ ∈ p.base | p.discr.exhaustion ξ ≤ 2 ^ T}
def RiemannDomain.moderateGrowth {σ W : Type*} [Fintype σ] [SeminormedAddCommGroup W]
    (p : RiemannDomain X (σ → ℂ)) (w : X → W) : Subalgebra ℂ (X → ℂ) where
  carrier := {f | p.Holomorphic f ∧ IsPolyBounded ⊤ f w}
  mul_mem' hf hg := ⟨hf.1.mul hg.1, hf.2.mul hg.2⟩; add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  algebraMap_mem' c := ⟨RiemannDomain.holomorphic_const c, isPolyBounded_const c⟩
noncomputable def UniversalCover.moderateGrowth :
    Subalgebra ℂ (p.Y → ℂ) := p.toRiemannDomain.moderateGrowth fun x ↦ p.discr.exhaustion (p x)
theorem UniversalCover.eval_mem_moderateGrowth (P : MvPolynomial σ ℂ) :
    (fun x ↦ eval (p x) P) ∈ p.moderateGrowth :=
  ⟨p.holomorphic_aeval P, (p.discr.isPolyBounded_exhaustion p).aeval_mvPolynomial P⟩
theorem UniversalCover.comp_smul_mem_moderateGrowth {f : p.Y → ℂ} (hf : f ∈ p.moderateGrowth) (γ : deck p) :
    (fun y ↦ f (γ • y)) ∈ p.moderateGrowth :=
  ⟨p.holomorphic_comp_smul hf.1 γ, hf.2.comp (by simpa using isPolyBounded_self)⟩
end
end

-- Lib.Complex.SiegelCount
alias Up0226_funext := funext
section
open Asymptotics Complex Metric MvPolynomial NNReal Set SeveralVariables Topology
noncomputable section
theorem Complex.exists_ratio_radii_pow_le_half {κ b : ℕ} (pos : 0 < κ) (le : 2 * κ ≤ b) :
    ∃ r : ℝ, 2⁻¹ ≤ r ∧ (κ - 1 : ℝ) / (κ + 1) ≤ r * ((2 * κ - 1) / (2 * κ + 1)) ∧
      ‖(r : ℂ)‖ ^ b ≤ 2⁻¹ := by
  have one_le : (1 : ℝ) ≤ κ := mod_cast pos
  replace le : (2 * κ : ℝ) ≤ b := mod_cast le
  have b_pos : (0 : ℝ) < b := by linarith
  refine ⟨(1 + 1 / b)⁻¹, ?_, ?_, ?_⟩
  · simp [field]
    linarith
  ·
    simp [field]
    nlinarith
  rw [Complex.norm_of_nonneg (by positivity), inv_pow]
  gcongr
  calc (2 : ℝ) = 1 + b * (1 / b) := by field
    _ ≤ _ := one_add_mul_le_pow (by linarith [one_div_pos.2 b_pos]) b
section Graded
variable {A κ M : Type*} [AddCommMonoid M] {𝒜 : M → Submodule ℂ (A → ℂ)} [SetLike.GradedMonoid 𝒜]
  {θ : A → κ → ℂ} {j : ℕ} {k : M} {P : MvPolynomial κ ℂ}
theorem MvPolynomial.IsWeightedHomogeneous.eval_mem_graded {d : κ → ℕ}
    (hP : P.IsWeightedHomogeneous d j) (hθ : ∀ i, (θ · i) ∈ 𝒜 (d i • k)) :
    (fun y => eval (θ y) P) ∈ 𝒜 (j • k) := by
  have weighted : P.IsWeightedHomogeneous (d · • k) (j • k) := fun m hm => by
    simp [← hP hm, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]
  have eq : MvPolynomial.aeval (fun i => (θ · i)) P = fun y => eval (θ y) P :=
    Up0226_funext fun y => comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
  exact eq ▸ weighted.aeval_mem 𝒜 hθ
theorem MvPolynomial.IsHomogeneous.eval_mem_graded (hP : P.IsHomogeneous j)
    (hθ : ∀ i, (θ · i) ∈ 𝒜 k) : (fun y => eval (θ y) P) ∈ 𝒜 (j • k) :=
  IsWeightedHomogeneous.eval_mem_graded hP (by simpa)
end Graded
namespace ChartedSet
variable {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℂ V] (S : Set P) (c : P → P → V) (μ : P → ℝ≥0)
def bounded (k : ℕ) : Submodule ℂ (P → ℂ) where
  carrier := {f | IsHolomorphic S c f ∧ ∃ C : ℝ, ∀ x ∈ S, ‖f x‖ * μ x ^ k ≤ C}; add_mem' := by
    rintro f g ⟨hf, C, f_le⟩ ⟨hg, C', g_le⟩
    refine ⟨hf.add hg, C + C', fun x hx => ?_⟩
    grw [Pi.add_apply, norm_add_le, add_mul, f_le x hx, g_le x hx]
  zero_mem' := ⟨isHolomorphic_const 0, 0, by simp⟩
  smul_mem' := by
    rintro t f ⟨hf, C, f_le⟩
    refine ⟨(isHolomorphic_const t).mul hf, ‖t‖ * C, fun x hx => ?_⟩
    grw [Pi.smul_apply, norm_smul, mul_assoc, f_le x hx]
instance : SetLike.GradedMonoid (bounded S c μ) where
  one_mem := ⟨isHolomorphic_const 1, 1, by simp⟩
  mul_mem := by
    rintro a b f g ⟨hf, C, f_le⟩ ⟨hg, C', g_le⟩
    refine ⟨hf.mul hg, |C| * C', fun x hx => ?_⟩
    grw [Pi.mul_apply, norm_mul, pow_add, mul_mul_mul_comm, f_le x hx, le_abs_self C, g_le x hx]
structure IsNet {Γ : Type} [SMul Γ P] (G : Set Γ) (T : Finset P) (b : ℕ) : Prop where
  differentiable : ∀ g ∈ G, Differentiable ℝ (g • · : P → P)
  mapsTo : ∀ g ∈ G, MapsTo (g • ·) S S
  mem : ∀ q ∈ T, q ∈ S
  eqOn_zero : ∀ ⦃k f⦄, f ∈ bounded S c μ k →
    (∀ g ∈ G, ∀ y ∈ S, g • y ∈ T → VanishesToOrder f y (b * (k + 1)) (𝓝[S] y)) → EqOn f 0 S
variable {S c μ} {f : P → ℂ} {b k q : ℕ}
theorem IsHolomorphicMap.norm_le_of_vanishesToOrder {β u : ℂ → _} {B : ℝ} {a : ℂ} {e l t : ℕ}
    (hβ : IsHolomorphicMap S c β (ball 0 1)) (hu : AnalyticOnNhd ℂ u (ball 0 1))
    (frame : ∀ ζ ∈ ball (0 : ℂ) 1, ‖(u ζ : ℂ)‖ ∈ Icc (μ (β ζ) : ℝ) (2 ^ e * μ (β ζ)))
    (radius : ‖a‖ ^ b ≤ 2⁻¹) (hf : IsHolomorphic S c f)
    (bound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖f (β ζ)‖ * μ (β ζ) ^ k ≤ B)
    (le : b * (e * k + l) ≤ t) (order : VanishesToOrder f (β 0) t (𝓝[S] β 0)) :
    ‖f (β a)‖ * μ (β a) ^ k ≤ B / 2 ^ l := by
  let M := 2 ^ (e * k) * B
  let F (ζ) := f (β ζ) * u ζ ^ k
  have centre : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  have vanishes : VanishesToOrder F 0 t := by
    simpa only [mul_one] using! (hβ.vanishesToOrder_comp centre order).mul
      (((hu 0 centre).pow k).continuousAt.isBigO_one ℝ)
  have F_le (ζ) (hζ : ζ ∈ ball 0 1) : ‖F ζ‖ ≤ M := by
    grw [norm_mul, norm_pow, (frame ζ hζ).2, mul_pow, mul_left_comm, bound ζ hζ, ← pow_mul]
  have nonneg : 0 ≤ M := (norm_nonneg _).trans (F_le 0 centre)
  have lt : ‖a‖ < 1 := lt_of_pow_lt_pow_left₀ b zero_le_one (radius.trans_lt (by norm_num))
  calc _ ≤ ‖F a‖ := by grw [norm_mul, norm_pow, ← (frame a (by simpa)).1]
    _ ≤ M * (‖a - 0‖ / 1) ^ t := vanishes.norm_le
        ((hf.analyticOnNhd_comp hβ).mul (hu.pow k)).differentiableOn F_le (by simpa)
    _ ≤ M * 2⁻¹ ^ (e * k + l) := by
        grw [sub_zero, div_one, pow_le_pow_of_le_one (norm_nonneg a) lt.le le, pow_mul, radius]
    _ = B / 2 ^ l := by simp [M, pow_add, field]
namespace IsNet
variable {Γ : Type} [SMul Γ P] {G : Set Γ} {T : Finset P} {d : ℕ} (hT : IsNet S c μ G T b)
  (χ : Chart S c d)
include hT χ
theorem rank_map_le {N : Submodule ℂ (P → ℂ)} (growth : N ≤ bounded S c μ k)
    (keeps : ∀ f ∈ N, ∀ g ∈ G, ∀ x ∈ S, f =O[𝓝[S] x] (f ∘ (g • ·))) :
    Module.rank ℂ (N.map (.funLeft ℂ ℂ ((↑) : S → P))) ≤ (T.card * (b * (k + 1)) ^ d : ℕ) := by
  let t := b * (k + 1)
  have determines (f) (hf : f ∈ N)
      (zeros : ∀ p : T, VanishesToOrder (f ∘ χ.point) (χ.coord p) t) : EqOn f 0 S := by
    refine hT.eqOn_zero (growth hf) fun g hg y hy mem => ?_
    have at_net : VanishesToOrder f (g • y) t (𝓝[S] (g • y)) :=
      χ.vanishesToOrder_of_comp_point (hT.mem _ mem) (zeros ⟨_, mem⟩)
    have smooth : DifferentiableWithinAt ℝ (g • ·) S y :=
      (hT.differentiable g hg).differentiableOn y hy
    exact (keeps f hf g hg y hy).trans <| at_net.comp
      (smooth.continuousWithinAt.tendsto_nhdsWithin (hT.mapsTo g hg)) smooth.isBigO_sub
  refine (rank_map_le_of_vanishesToOrder (fun _ : T => .funLeft ℂ ℂ χ.point)
    (fun p f hf => χ.isHolomorphic_iff.1 (growth hf).1 _ (χ.coord_mem (hT.mem _ p.2)))
    fun f hf zeros => funext fun x => determines f hf zeros x.2).trans_eq ?_
  simp [t]
theorem rank_map_homogeneousSubmodule_le {ι : Type} {z : P → ι → ℂ}
    (growth : ∀ i, (z · i) ∈ bounded S c μ q) (ne : ∀ x ∈ S, z x ≠ 0)
    (same : ∀ g ∈ G, ∀ x ∈ S, Proportional (z x) (z (g • x))) (k : ℕ) :
    Module.rank ℂ ((homogeneousSubmodule ι ℂ k).map (.pi fun x : S => (aeval (z x)).toLinearMap)) ≤
      (T.card * (b * (q + 1)) ^ d * (k + 1) ^ d : ℕ) := by
  have continuous (i) : ContinuousOn (z · i) S := (χ.analyticOn (growth i).1).continuousOn
  let L : MvPolynomial ι ℂ →ₗ[ℂ] P → ℂ := .pi fun x => (aeval (z x)).toLinearMap
  have keeps (Q) (hQ : IsHomogeneous Q k) (g) (hg : g ∈ G) (x) (hx : x ∈ S) :
      L Q =O[𝓝[S] x] (L Q ∘ (g • ·)) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne _ (hT.mapsTo g hg hx))
    have moved : ContinuousOn (fun y => z (g • y) i) S :=
      (continuous i).comp (hT.differentiable g hg).continuous.continuousOn (hT.mapsTo g hg)
    refine hQ.isBigO_eval (continuous i x hx) (moved x hx) hi
      (eventually_nhdsWithin_of_forall fun y hy => ?_)
    obtain ⟨t, -, eq⟩ := same g hg y hy
    simp [eq, smul_smul, mul_comm]
  have count := hT.rank_map_le χ (N := (homogeneousSubmodule ι ℂ k).map L)
    (Submodule.map_le_iff_le_comap.2 fun Q (hQ : IsHomogeneous Q k) => hQ.eval_mem_graded growth)
    (forall_mem_image.2 keeps)
  rw [← Submodule.map_comp] at count
  refine count.trans (Nat.cast_le.2 ?_)
  rw [mul_assoc, ← mul_pow, mul_assoc, smul_eq_mul]
  gcongr
  lia
end IsNet
end ChartedSet
end
end

-- Lib.Lie.ShortGrading.PeriodDomain
section
abbrev sourceTypeUp0490.{u} {α : Sort u} (_ : α) : Sort u := α
open ChartedSet Cocharacter Filter Matrix Module Set Topology
noncomputable section
structure LieBasis where
  ι : Type
  [fintype : Fintype ι]
  [decidableEq : DecidableEq ι]
  lie : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ι → ℂ
  lie_self : ∀ a, lie a a = 0
  leibniz : ∀ a b c, lie a (lie b c) = lie (lie a b) c + lie b (lie a c)
  comp_lie : ∀ (φ : ℂ ≃+* ℂ) a b, φ ∘ lie a b = lie (φ ∘ a) (φ ∘ b)
instance srcUp04901 : sourceTypeUp0490 (@LieBasis.fintype) := @LieBasis.fintype
instance srcUp04902 : sourceTypeUp0490 (@LieBasis.decidableEq) := @LieBasis.decidableEq
namespace LieBasis
variable (𝔤 : LieBasis)
instance : LieRing (𝔤.ι → ℂ) where
  bracket a b := 𝔤.lie a b; add_lie := 𝔤.lie.map_add₂
  lie_add a := (𝔤.lie a).map_add
  lie_self := 𝔤.lie_self
  leibniz_lie := 𝔤.leibniz
instance : LieAlgebra ℂ (𝔤.ι → ℂ) where
  lie_smul c a := (𝔤.lie a).map_smul c
local instance (priority := 100) srcUp04903 : sourceTypeUp0490 (@LieRing.ofAssociativeRing) := @LieRing.ofAssociativeRing
local instance (priority := 100) srcUp04904 : sourceTypeUp0490 (@LieAlgebra.ofAssociativeAlgebra) := @LieAlgebra.ofAssociativeAlgebra
def adjoint : (𝔤.ι → ℂ) →ₗ⁅ℂ⁆ Matrix 𝔤.ι 𝔤.ι ℂ := lieEquivMatrix'.toLieHom.comp (LieAlgebra.ad ℂ _)
@[simp] theorem adjoint_mulVec (a b : 𝔤.ι → ℂ) : 𝔤.adjoint a *ᵥ b = ⁅a, b⁆ :=
  LinearMap.toMatrix'_mulVec ..
variable {𝔤} in
theorem exists_complexSpan_eq_normalizer (N : Submodule ℚ (𝔤.ι → ℚ)) :
    ∃ N' : Submodule ℚ (𝔤.ι → ℚ), N'.complexSpan = N.complexSpan.normalizer := by
  refine Submodule.exists_complexSpan_eq fun φ a ha b hb => ?_
  obtain ⟨b, rfl⟩ := φ.surjective.comp_left b
  rw [← φ.coe_toRingHom, Submodule.ringHom_comp_mem_piBaseChange_iff] at hb
  exact (𝔤.comp_lie φ a b).subst (Submodule.ringEquiv_comp_mem_complexSpan (ha b hb) φ)
theorem adjoint_comp (φ : ℂ ≃+* ℂ) (a : 𝔤.ι → ℂ) : 𝔤.adjoint (φ ∘ a) = (𝔤.adjoint a).map φ :=
  ext_iff_mulVec.2 <| φ.surjective.comp_left.forall.2 fun b => funext fun i => by
    rw [adjoint_mulVec, ← φ.coe_toRingHom, ← RingHom.map_mulVec, adjoint_mulVec]
    exact congrFun (𝔤.comp_lie φ a b).symm i
variable {𝔤} in
theorem analyticAt_harishChandraCoord {o ν : 𝔤.ι → ℂ} (h : IsTransversal o ν) :
    AnalyticAt ℂ (harishChandraCoord o) ν := by
  let e := End.toContinuousLinearMap (𝕜 := ℂ) (𝔤.ι → ℂ)
  let π (μ : 𝔤.ι → ℂ) := e (tangentProj μ)
  let T (μ : 𝔤.ι → ℂ) := e (LieAlgebra.ad ℂ _ o + 1) + π μ
  have coord_eq (μ) : harishChandraCoord o μ = Ring.inverse (T μ) (-π μ o) :=
    (have eqStep1 := map_ringInverse e (LieAlgebra.ad ℂ _ o + 1 + tangentProj μ); congr(($eqStep1) _))
  have ad := 𝔤.lie.toContinuousBilinearMap.analyticAt ν
  have proj : AnalyticAt ℂ π ν := ((ad.mul ad).sub ad).const_smul (c := (2⁻¹ : ℂ))
  have unit : IsUnit (T ν) := h.isUnit_ad_add_one_add_tangentProj.map e
  have inverse : AnalyticAt ℂ (fun μ => Ring.inverse (T μ)) ν :=
    (analyticOnNhd_inverse _ unit).comp (analyticAt_const.add proj)
  rw [funext coord_eq]
  exact (inverse.contDiffAt.clm_apply (proj.contDiffAt.clm_apply contDiffAt_const).neg).analyticAt
end LieBasis
structure PeriodDomain (𝔤 : LieBasis) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (X : Set P) where
  μ : P → 𝔤.ι → ℂ
  nonempty : X.Nonempty
  isTransversal {o p} : o ∈ X → p ∈ X → IsTransversal (μ o) (μ p)
  analyticOnNhd_μ : AnalyticOnNhd ℝ μ X
  norm : P → Seminorm ℂ (𝔤.ι → ℂ)
  image_coord {o} : o ∈ X →
    (harishChandraCoord (μ o) <| μ ·) '' X = {Z ∈ tangent (μ o) | norm o Z < 1}
  exists_leftInvOn {o} : o ∈ X → ∃ g, AnalyticOnNhd ℝ g ((harishChandraCoord (μ o) <| μ ·) '' X) ∧
    LeftInvOn g (harishChandraCoord (μ o) <| μ ·) X
  sub_mem {U : Submodule ℚ (𝔤.ι → ℚ)} {o p} : IsStableAt X μ U.complexSpan o → p ∈ X →
    harishChandraCoord (μ o) (μ p) ∈ U.complexSpan → μ p - μ o ∈ U.complexSpan
namespace PeriodDomain
variable {𝔤 : LieBasis} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {X : Set P}
  (𝒳 : PeriodDomain 𝔤 X)
abbrev coord (o p : P) : 𝔤.ι → ℂ := Cocharacter.harishChandraCoord (𝒳.μ o) (𝒳.μ p)
variable {𝒳} {U : Submodule ℚ (𝔤.ι → ℚ)} {o p q : P} {S : Set P}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → P} {Ω : Set E} {z : E}
theorem isShort (hp : p ∈ X) : IsShort (𝒳.μ p) := (𝒳.isTransversal hp hp).left
section Chart
variable (ho : o ∈ X)
include ho
theorem coord_mem_tangentSpace (hp : p ∈ X) : 𝒳.coord o p ∈ tangent (𝒳.μ o) :=
  (𝒳.isTransversal ho hp).harishChandraCoord_mem_tangent
theorem analyticOnNhd_coord : AnalyticOnNhd ℝ (𝒳.coord o) X := fun p hp =>
  (𝔤.analyticAt_harishChandraCoord (𝒳.isTransversal ho hp)).restrictScalars.comp
    (𝒳.analyticOnNhd_μ p hp)
theorem coord_eq_zero_iff (hp : p ∈ X) : 𝒳.coord o p = 0 ↔ p = o := by
  obtain ⟨_, -, inverse⟩ := 𝒳.exists_leftInvOn ho
  rw [← inverse.injOn.eq_iff hp ho, harishChandraCoord_self]
theorem analyticAt_coord_comp (hp : p ∈ X) (mem : ∀ᶠ w in 𝓝 z, f w ∈ X)
    (analytic : AnalyticAt ℂ (𝒳.coord o ∘ f) z) : AnalyticAt ℂ (𝒳.coord p ∘ f) z := by
  have moved {x} (hx : x ∈ X) : IsTransversal (𝒳.μ p) (𝒳.μ o + 𝒳.coord o x) :=
    (𝒳.isTransversal ho hx).add_harishChandraCoord (𝒳.isTransversal hp ho) (𝒳.isTransversal hp hx)
  have coord_eq {x} (hx : x ∈ X) :
      harishChandraCoord (𝒳.μ p) (𝒳.μ o + 𝒳.coord o x) = 𝒳.coord p x :=
    (𝒳.isTransversal ho hx).harishChandraCoord_add_harishChandraCoord (𝒳.isTransversal hp ho)
      (𝒳.isTransversal hp hx)
  exact ((𝔤.analyticAt_harishChandraCoord (moved mem.self_of_nhds)).comp_of_eq
    (analyticAt_const.add analytic) rfl).congr (mem.mono fun _ => coord_eq)
theorem isHolomorphic_coord : IsHolomorphic X 𝒳.coord (𝒳.coord o) :=
  ⟨fun hf z hz => 𝒳.analyticAt_coord_comp (hf.mapsTo hz) ho (hf.eventually_mem z hz)
    (hf.analyticAt_coord z hz)⟩
theorem isHolomorphicMap_of_analyticOnNhd (near : ∀ z ∈ Ω, ∀ᶠ w in 𝓝 z, f w ∈ X)
    (holomorphic : AnalyticOnNhd ℂ (𝒳.coord o ∘ f) Ω) : IsHolomorphicMap X 𝒳.coord f Ω := by
  obtain ⟨g, analytic_g, inverse⟩ := 𝒳.exists_leftInvOn ho
  have mapsTo : MapsTo f Ω X := fun z hz => (near z hz).self_of_nhds
  have analytic : AnalyticOnNhd ℝ (g ∘ 𝒳.coord o ∘ f) Ω :=
    analytic_g.comp holomorphic.restrictScalars ((mapsTo_image (𝒳.coord o) X).comp mapsTo)
  exact ⟨near, fun z hz => (analytic z hz).congr ((near z hz).mono fun _ => @inverse _),
    fun z hz => 𝒳.analyticAt_coord_comp ho (mapsTo hz) (near z hz) (holomorphic z hz)⟩
variable {W : Submodule ℂ (𝔤.ι → ℂ)} (mem_iff : ∀ p, p ∈ S ↔ p ∈ X ∧ 𝒳.coord o p ∈ W)
include mem_iff
theorem isHolomorphicMap_comp {g} (inverse : LeftInvOn g (𝒳.coord o) X) (isOpen : IsOpen Ω) {v}
    (analytic : AnalyticOnNhd ℂ v Ω)
    (small : MapsTo v Ω {Z ∈ tangent (𝒳.μ o) | 𝒳.norm o Z < 1}) (mem : MapsTo v Ω W) :
    IsHolomorphicMap S 𝒳.coord (g ∘ v) Ω ∧ EqOn v (𝒳.coord o ∘ g ∘ v) Ω := by
  have onto : MapsTo v Ω (𝒳.coord o '' X) := small.mono_right (𝒳.image_coord ho).ge
  have mapsTo : MapsTo (g ∘ v) Ω X := (inverse.mapsTo (surjOn_image ..)).comp onto
  have coord_eq : EqOn v (𝒳.coord o ∘ g ∘ v) Ω :=
    fun _ hw => (inverse.rightInvOn_image (onto hw)).symm
  have holomorphic : IsHolomorphicMap X 𝒳.coord (g ∘ v) Ω :=
    isHolomorphicMap_of_analyticOnNhd ho (fun _ hw => eventually_of_mem (isOpen.mem_nhds hw) mapsTo)
      (analytic.congr isOpen coord_eq)
  exact ⟨holomorphic.restrict isOpen fun _ hw =>
    (mem_iff _).2 ⟨mapsTo hw, (coord_eq hw).subst (mem hw)⟩, coord_eq⟩
theorem exists_chart_of_linear_section {d : ℕ} (e : (Fin d → ℂ) ≃ₗ[ℂ] ↥(W ⊓ tangent (𝒳.μ o))) :
    ∃ χ : Chart S 𝒳.coord d, χ.target = {v | 𝒳.norm o (e v) < 1} ∧
      (∀ p ∈ S, e (χ.coord p) = 𝒳.coord o p) ∧ ∃ r : _ →ₗ[ℂ] _, χ.coord = r ∘ 𝒳.coord o := by
  let c := 𝒳.coord o
  let ι := Submodule.subtype _ ∘ₗ e.toLinearMap
  let N := (𝒳.norm o).comp ι
  let U := {v | N v < 1}
  have isOpen : IsOpen U := isOpen_lt N.convexOn.locallyLipschitz.continuous continuous_const
  have subset : S ⊆ X := fun p hp => ((mem_iff p).1 hp).1
  obtain ⟨g, -, inverse : LeftInvOn g c X⟩ := 𝒳.exists_leftInvOn ho
  obtain ⟨holomorphic, c_g : EqOn ι (c ∘ g ∘ ι) U⟩ := isHolomorphicMap_comp ho mem_iff inverse
    isOpen (ι.toContinuousLinearMap.analyticOnNhd U) (fun v hv => ⟨(e v).2.2, hv⟩)
    fun v _ => (e v).2.1
  obtain ⟨r, extend⟩ := e.symm.toLinearMap.exists_extend
  have r_ι (v) : r (ι v) = v := (LinearMap.congr_fun extend (e v)).trans (e.symm_apply_apply v)
  have ι_r (p) (hp : p ∈ S) : ι (r (c p)) = c p := by
    obtain ⟨v, hv⟩ := e.surjective ⟨_, ((mem_iff p).1 hp).2, coord_mem_tangentSpace ho (subset hp)⟩
    rw [show c p = ι v from congrArg Subtype.val hv.symm, r_ι]
  let χ : Chart S 𝒳.coord d :=
    { target := U
      point := g ∘ ι
      coord := r ∘ c
      isOpen_target := isOpen
      convex_target := by simpa [U] using N.convexOn.convex_lt 1
      isHolomorphicMap_point := holomorphic
      coord_mem hp := (congrArg (𝒳.norm o) (ι_r _ hp)).trans_lt
        ((𝒳.image_coord ho).le ⟨_, subset hp, rfl⟩).2
      coord_point hv := (congrArg r (c_g hv).symm).trans (r_ι _)
      point_coord hp := by simp [ι_r _ hp, inverse (subset hp)]
      analyticOnNhd_coord := (r.toContinuousLinearMap.restrictScalars ℝ).comp_analyticOnNhd
        ((𝒳.analyticOnNhd_coord ho).mono subset)
      isHolomorphic_coord := ((𝒳.isHolomorphic_coord ho).mono subset).linear_comp r }
  exact ⟨χ, rfl, ι_r, r, rfl⟩
end Chart
instance hasGlobalChart : HasGlobalChart X 𝒳.coord :=
  ⟨_, (exists_chart_of_linear_section 𝒳.nonempty.some_mem (W := ⊤) (by simp)
    (finBasis ℂ _).equivFun.symm).nonempty⟩
variable (𝒳 U p) in
abbrev IsStable : Prop := IsStableAt X 𝒳.μ U.complexSpan p
variable (𝒳 U p) in
abbrev slice : Set P := sliceOf X 𝒳.μ U.complexSpan p
variable (𝒳 U) in
def sliceDim : ℕ := ⨆ q : X, finrank ℂ ↥(U.complexSpan ⊓ tangent (𝒳.μ q))
theorem finrank_le_sliceDim (hq : q ∈ X) :
    finrank ℂ ↥(U.complexSpan ⊓ tangent (𝒳.μ q)) ≤ 𝒳.sliceDim U :=
  le_ciSup_of_le ⟨_, forall_mem_range.2 fun _ => Submodule.finrank_le _⟩ ⟨q, hq⟩ le_rfl
theorem sliceDim_mono {V} (le : U ≤ V) : 𝒳.sliceDim U ≤ 𝒳.sliceDim V := ciSup_le' fun q =>
  (Submodule.finrank_mono (inf_le_inf_right _ (Submodule.piBaseChange_mono le))).trans
    (𝒳.finrank_le_sliceDim q.2)
theorem sliceDim_le_card : 𝒳.sliceDim U ≤ Fintype.card 𝔤.ι := ciSup_le' fun _ =>
  (Submodule.finrank_le _).trans_eq (finrank_fintype_fun_eq_card ℂ)
theorem IsStable.sliceDim_eq (hU : 𝒳.IsStable U p) :
    𝒳.sliceDim U = finrank ℂ ↥(U.complexSpan ⊓ tangent (𝒳.μ p)) :=
  le_antisymm
    (ciSup_le' fun q => (𝒳.isTransversal q.2 hU.mem).finrank_inf_tangent_le hU.lie_mem)
    (𝒳.finrank_le_sliceDim hU.mem)
theorem IsStable.mem_slice_iff (hU : 𝒳.IsStable U p) :
    q ∈ 𝒳.slice U p ↔ q ∈ X ∧ 𝒳.coord p q ∈ U.complexSpan :=
  and_congr_right fun hq =>
    ⟨(𝒳.isTransversal hU.mem hq).harishChandraCoord_mem_of_sub_mem hU.isSubalgebra hU.lie_mem,
      𝒳.sub_mem hU hq⟩
theorem IsStable.slice_subset_iff {V} (hU : 𝒳.IsStable U p) (hV : 𝒳.IsStable V p) :
    𝒳.slice U p ⊆ 𝒳.slice V p ↔ U.complexSpan ⊓ tangent (𝒳.μ p) ≤ V.complexSpan := by
  constructor
  · rintro subset Z ⟨mem, hZ⟩
    have absorbent := (𝒳.norm p).absorbent_ball_zero one_pos
    obtain ⟨c, small, hc : c ≠ 0⟩ :=
      ((absorbent.eventually_nhdsNE_zero Z).and eventually_mem_nhdsWithin).exists
    obtain ⟨q, hq, coord_eq : 𝒳.coord p q = c • Z⟩ :=
      (𝒳.image_coord hU.mem).ge ⟨Submodule.smul_mem _ c hZ, by simpa using small⟩
    have on_slice : q ∈ 𝒳.slice U p := by
      rw [hU.mem_slice_iff, coord_eq]
      exact ⟨hq, Submodule.smul_mem _ c mem⟩
    rw [← Submodule.smul_mem_iff _ hc, ← coord_eq]
    exact (hV.mem_slice_iff.1 (subset on_slice)).2
  · intro le q hq
    rw [hV.mem_slice_iff]
    exact ⟨hq.1, le ⟨(hU.mem_slice_iff.1 hq).2, coord_mem_tangentSpace hU.mem hq.1⟩⟩
theorem IsStable.slice_subset_of_lie_mem {V} (hU : 𝒳.IsStable U p) (hV : 𝒳.IsStable V p)
    (le : ∀ b ∈ U.complexSpan, ⁅𝒳.μ p, b⁆ ∈ V.complexSpan) : 𝒳.slice U p ⊆ 𝒳.slice V p :=
  (hU.slice_subset_iff hV).2 fun Z ⟨mem, hZ⟩ => by simpa [mem_tangent_iff.1 hZ] using le Z mem
theorem IsStable.nonempty_sliceChart (hU : 𝒳.IsStable U p) :
    Nonempty (Chart (𝒳.slice U p) 𝒳.coord (𝒳.sliceDim U)) :=
  hU.sliceDim_eq ▸ (exists_chart_of_linear_section hU.mem (fun _ => hU.mem_slice_iff)
    (finBasis ℂ _).equivFun.symm).nonempty
theorem IsStable.exists_disc (hU : 𝒳.IsStable U p) (hq : q ∈ 𝒳.slice U p) {r ρ : ℝ} (pos : 0 < r)
    (le_one : ρ ≤ 1) (le : 𝒳.norm p (𝒳.coord p q) ≤ r * ρ) :
    ∃ f, IsHolomorphicMap (𝒳.slice U p) 𝒳.coord f (Metric.ball (0 : ℂ) 1) ∧ f 0 = p ∧ f r = q ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1,
        𝒳.coord p (f w) = (w / r) • 𝒳.coord p q ∧ 𝒳.norm p (𝒳.coord p (f w)) ≤ ρ := by
  obtain ⟨g, -, inverse⟩ := 𝒳.exists_leftInvOn hU.mem
  let v (w : ℂ) := (w / r) • 𝒳.coord p q
  have nonneg : 0 ≤ ρ := nonneg_of_mul_nonneg_right ((apply_nonneg ..).trans le) pos
  have norm_le (w : ℂ) : 𝒳.norm p (v w) ≤ ‖w‖ * ρ := by
    grw [map_smul_eq_mul, norm_div, Complex.norm_of_nonneg pos.le, le, ← mul_assoc,
      div_mul_cancel₀ _ pos.ne']
  have small : MapsTo v (Metric.ball 0 1) {Z ∈ tangent (𝒳.μ p) | 𝒳.norm p Z < 1} := fun w hw =>
    ⟨Submodule.smul_mem _ _ (coord_mem_tangentSpace hU.mem hq.1),
      by grw [norm_le, le_one, mul_one, mem_ball_zero_iff.1 hw]⟩
  obtain ⟨holomorphic, coord_eq : EqOn v (𝒳.coord p ∘ g ∘ v) _⟩ :=
    isHolomorphicMap_comp hU.mem (fun _ => hU.mem_slice_iff) inverse Metric.isOpen_ball
      (fun _ _ => by fun_prop) small fun _ _ => Submodule.smul_mem _ _ (hU.mem_slice_iff.1 hq).2
  refine ⟨g ∘ v, holomorphic, by simpa [v] using inverse hU.mem,
    by simpa [v, pos.ne'] using inverse hq.1, fun w hw => ⟨(coord_eq hw).symm, ?_⟩⟩
  calc _ = 𝒳.norm p (v w) := congrArg _ (coord_eq hw).symm
    _ ≤ ρ := by grw [norm_le, mem_ball_zero_iff.1 hw, one_mul]
end PeriodDomain
end
end

-- Lib.Valuation.Derivation.Coordinates
section
namespace FunctionField
open MvPolynomial Set KaehlerDifferential
section
variable {A k K ι : Type*} [CommRing A] [Field k] [Field K] [Algebra A K]
    {B : Subalgebra A K} {z : ι → K}
structure IsLocalCoordinates (B : Subalgebra A K) (z : ι → K) : Prop where
  [essFiniteType : Algebra.EssFiniteType A B]
  [isFractionRing : IsFractionRing B K]
  independent : AlgebraicIndependent A z
  mem (i : ι) : z i ∈ B
  span_eq_top : Submodule.span B (range fun i ↦ D A B ⟨z i, mem i⟩) = ⊤
namespace IsLocalCoordinates
variable (hz : IsLocalCoordinates B z)
include hz
theorem basis : IsTranscendenceBasis A z := by
  obtain ⟨independent, mem, span⟩ := hz
  have := (algebraMap A K).domain_nontrivial
  have := IsLocalization.isAlgebraic K (nonZeroDivisors B)
  replace independent : AlgebraicIndependent A fun i ↦ (⟨z i, mem i⟩ : B) :=
    .of_comp B.val independent
  have basis := independent.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_of_span_eq_top span)
  exact basis.algebraMap_comp (A := K)
protected theorem localAt (O : ValuationSubring K) : IsLocalCoordinates (localAt B O) z := by
  obtain ⟨independent, mem, span⟩ := hz
  exact ⟨independent, fun j ↦ le_localAt B O (mem j), (span_range_D_localAt span :)⟩
theorem comp_equiv {σ : Type*} (e : σ ≃ ι) : IsLocalCoordinates B (z ∘ e) :=
  { hz with
    independent := hz.independent.comp e e.injective
    mem i := hz.mem (e i)
    span_eq_top := (congrArg _ (e.surjective.range_comp _)).trans hz.span_eq_top }
variable [IsDomain A] [IsIntegrallyClosed A] [Finite ι]
theorem formallyEtale : (aeval (R := A) fun i ↦ (⟨z i, hz.mem i⟩ : B)).toRingHom.FormallyEtale :=
  have := hz.essFiniteType
  (formallyEtale_and_isIntegrallyClosed hz.span_eq_top (.of_comp B.val hz.independent)).1
theorem formallySmooth : Algebra.FormallySmooth A B := by
  have etale := hz.formallyEtale
  algebraize [(aeval (R := A) fun i ↦ (⟨z i, hz.mem i⟩ : B)).toRingHom]
  exact .comp A (MvPolynomial ι A) B
theorem isIntegrallyClosed : IsIntegrallyClosed B :=
  have := hz.essFiniteType
  (formallyEtale_and_isIntegrallyClosed hz.span_eq_top (.of_comp B.val hz.independent)).2
end IsLocalCoordinates
variable [Algebra A k] [Algebra k K] [IsScalarTower A k K]
theorem IsLocalCoordinates.derivation_apply_mem_of_forall_apply_mem (hz : IsLocalCoordinates B z)
    (δ : Derivation k K K) (hδ : ∀ i, δ (z i) ∈ B) (a : K) (ha : a ∈ B) : δ a ∈ B :=
  δ.map_mem_of_span_eq_top hz.span_eq_top B.subtype (fun b _ ↦ mul_mem b.2)
    (fun c ↦ mem_of_eq_of_mem ((δ.restrictScalars A).map_algebraMap c) (zero_mem B)) hδ ⟨a, ha⟩
variable [IsDomain A] [IsFractionRing A k]
theorem IsLocalCoordinates.isTranscendenceBasis (hz : IsLocalCoordinates B z) :
    IsTranscendenceBasis k z :=
  have := IsLocalization.isAlgebraic k (nonZeroDivisors A)
  (Algebra.IsAlgebraic.isTranscendenceBasis_iff A k).1 hz.basis
theorem IsLocalCoordinates.partials_mem [CharZero k] (hz : IsLocalCoordinates B z) (i : ι) {a : K}
    (ha : a ∈ B) : partials k z i a ∈ B := by
  classical
  exact hz.derivation_apply_mem_of_forall_apply_mem _
    (fun l ↦ by simp [hz.isTranscendenceBasis.1.partials_apply, ite_mem]) a ha
end
variable {A k K ι : Type} [CommRing A] [Field k] [Field K] [Algebra A K] [Algebra A k] [Algebra k K]
  [IsScalarTower A k K] [IsDomain A] [IsFractionRing A k] [Fintype ι] {B : Subalgebra A K}
  {z : ι → K}
theorem IsLocalCoordinates.exists_equiv {σ : Type} [Fintype σ] (hz : IsLocalCoordinates B z)
    (dim : Algebra.trdeg k K = Fintype.card σ) : ∃ e : σ ≃ ι, IsLocalCoordinates B (z ∘ e) :=
  have ⟨e⟩ := Fintype.card_eq.1
      (mod_cast dim.symm.trans hz.isTranscendenceBasis.trdeg_eq_fintypeCard)
  ⟨e, hz.comp_equiv e⟩
variable [Algebra.EssFiniteType A B]
theorem IsLocalCoordinates.of_span_eq_top_of_card_le_trdeg [IsFractionRing B K] {u : ι → B}
    (le : Fintype.card ι ≤ Algebra.trdeg k K)
    (span : Submodule.span B (range fun i ↦ D A B (u i)) = ⊤) : IsLocalCoordinates B
      (B.val ∘ u) := by
  have : FaithfulSMul A K := .trans A k K
  have : FaithfulSMul A B := .tower_bot A B K
  have dim : Algebra.trdeg k K ≤ Algebra.trdeg A B := by
    rw [Algebra.trdeg_eq_of_isFractionRing A B K, ← trdeg_add_eq A k]
    exact le_add_self
  have basis : IsTranscendenceBasis A u :=
    (isAlgebraic_of_span_eq_top span).isTranscendenceBasis_of_le_trdeg_of_finite A u
      (by simpa using le.trans dim)
  exact ⟨basis.1.map' Subtype.val_injective, fun i ↦ (u i).2, span⟩
theorem exists_isLocalCoordinates_of_finrank_le [IsFractionRing B K] {F J : Type} [Field F]
    [Algebra A F]
    [Algebra B F] [IsScalarTower A B F] [IsLocalHom (algebraMap B F)] [Finite J] {y c : J → B}
    (generate : Submodule.span B (range fun j ↦ D A B (y j)) = ⊤) {W : Submodule F (J → F)}
    (mem : ∀ ξ (d : Derivation A B F), (∀ j, d (y j) = c j • ξ j) → ξ ∈ W)
    (few : Module.finrank F W ≤ Fintype.card ι) (le : Fintype.card ι ≤ Algebra.trdeg k K) :
    ∃ q : ι → J, IsLocalCoordinates B (B.val ∘ y ∘ q) ∧ ∀ j ∉ range q, IsUnit (c j) := by
  classical
  obtain ⟨E⟩ := W.nonempty_echelonBasis
  let q := E.pivot
  have pivots {ξ} (mem : ξ ∈ W) (zero : ∀ j ∈ range q, ξ j = 0) : ξ = 0 :=
    E.eq_zero_of_pivot mem (forall_mem_range.1 zero)
  have unit (j) (hj : j ∉ range q) : algebraMap B F (c j) ≠ 0 := fun vanishes ↦ by
    have zero : Pi.single j (1 : F) = 0 :=
      pivots (mem _ 0 (by simp +contextual [Algebra.smul_def, Pi.single_apply, vanishes]))
        fun l hl ↦ Pi.single_eq_of_ne (ne_of_mem_of_not_mem hl hj) 1
    simp at zero
  have span : Submodule.span B (range fun i ↦ D A B ((y ∘ q) i)) = ⊤ := by
    refine span_range_D_eq_top_of_separates_tangents (F := F) fun d kills ↦ ?_
    have on_q : ∀ j ∈ range q, d (y j) = 0 := forall_mem_range.2 kills
    let ξ (j) := d (y j) / algebraMap B F (c j)
    have tangent (j) : d (y j) = c j • ξ j := by
      by_cases hj : j ∈ range q <;> simp [ξ, Algebra.smul_def, mul_div_cancel₀, on_q, unit, hj]
    have zero : ξ = 0 := pivots (mem ξ d tangent) fun j hj ↦ by simp [ξ, on_q j hj]
    exact d.eq_zero_of_span_eq_top generate (by simp [tangent, zero])
  rw [← Fintype.card_fin (Module.finrank F W), ← Nat.cast_le (α := Cardinal)] at few
  have chart : IsLocalCoordinates B (B.val ∘ y ∘ q) :=
    .of_span_eq_top_of_card_le_trdeg (few.trans le) span
  obtain ⟨ε, coordinates⟩ := chart.exists_equiv <|
    le.antisymm' (chart.isTranscendenceBasis.trdeg_eq_fintypeCard.trans_le few)
  exact ⟨q ∘ ε, coordinates, fun j hj ↦ .of_map _ _ (unit j (by simpa using hj)).isUnit⟩
theorem IsLocalCoordinates.of_eq_or_eq_one_add {B : Subalgebra k K} (hz : IsLocalCoordinates B z)
    {u : ι → K} (shift : ∀ i, u i = z i ∨ u i = 1 + z i) : IsLocalCoordinates B u := by
  obtain ⟨-, mem, span⟩ := id hz
  have same (i) : ∃ v : B, v = u i ∧ D k B v = D k B ⟨z i, mem i⟩ := by
    obtain eq | eq := shift i
    · exact ⟨_, eq.symm, rfl⟩
    · exact ⟨1 + ⟨z i, mem i⟩, eq.symm, by simp⟩
  choose v value same using same
  obtain rfl : B.val ∘ v = u := funext value
  exact .of_span_eq_top_of_card_le_trdeg hz.basis.trdeg_eq_fintypeCard.ge (by simp [same, span])
theorem exists_isLocalCoordinates_comp [IsFractionRing B K] [IsLocalRing B]
    [Algebra.FormallySmooth A B]
    {κ : Type} {y : κ → B} (span : Submodule.span B (range fun l ↦ D A B (y l)) = ⊤)
    (dim : Algebra.trdeg k K = Fintype.card ι) :
      ∃ I : ι → κ, IsLocalCoordinates B (B.val ∘ y ∘ I) := by
  have : FaithfulSMul A K := .trans A k K
  have : FaithfulSMul A B := .tower_bot A B K
  obtain ⟨τ, _, I, independent, spans⟩ :=
    Algebra.FormallySmooth.exists_algebraicIndependent_span_eq_top span
  have chart : IsLocalCoordinates B (B.val ∘ y ∘ I) :=
    ⟨independent.map' Subtype.val_injective, fun i ↦ (y (I i)).2, spans⟩
  exact (chart.exists_equiv dim).elim fun e reindexed ↦ ⟨I ∘ e, reindexed⟩
variable (B) in
theorem exists_isLocalCoordinates_of_formallySmooth [IsFractionRing B K] [IsLocalRing B]
    [Algebra.FormallySmooth A B] (dim : Algebra.trdeg k K = Fintype.card ι) :
    ∃ T : ι → K, IsLocalCoordinates B T :=
  (exists_isLocalCoordinates_comp (span_range_derivation A B) dim).elim fun _ chart ↦ ⟨_, chart⟩
omit [Fintype ι] [Algebra.EssFiniteType A B] in
theorem IsLocalCoordinates.sumElim {F σ : Type} [CharZero k] [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] [Algebra.EssFiniteType k F] {R : Subalgebra F K} {v : ι → K}
    (hv : IsLocalCoordinates R v) {t : σ → F} (ht : IsTranscendenceBasis k t) :
    IsLocalCoordinates (R.restrictScalars k) (Sum.elim (algebraMap F K ∘ t) v) := by
  have basis := ht.sumElim_algebraMap hv.basis
  obtain ⟨-, mem, fibre⟩ := hv
  have regular : ∀ q, Sum.elim (algebraMap F K ∘ t) v q ∈ R :=
    Sum.rec (R.algebraMap_mem <| t ·) mem
  let d := D k R
  let N := Submodule.span R (range fun q ↦ d ⟨_, regular q⟩)
  have on_F : ∀ c, d (algebraMap F R c) ∈ N :=
    d.map_mem_of_span_eq_top ht.span_range_kaehlerDifferential_eq_top (algebraMap F R)
      (stable := fun _ _ ↦ N.smul_mem _) (const_mem := by simp [← IsScalarTower.algebraMap_apply])
      (coord_mem := fun i ↦ Submodule.subset_span ⟨.inl i, rfl⟩)
  have on_R : ∀ a, d a ∈ N :=
    d.map_mem_of_span_eq_top fibre (.id R) (stable := fun _ _ ↦ N.smul_mem _) (const_mem := on_F)
      (coord_mem := fun i ↦ Submodule.subset_span ⟨.inr i, rfl⟩)
  exact
    { essFiniteType := Algebra.EssFiniteType.comp k F R
      isFractionRing := ‹_›
      independent := basis.1
      mem := regular
      span_eq_top := eq_top_of_forall_D_mem on_R }
variable {A₀ K₀ : Type} [CommRing A₀] [Field K₀] [Algebra A₀ K₀] [Algebra A₀ A] [Algebra A₀ K]
    [IsScalarTower A₀ A K]
section Product
variable {I σ : Type} {C : I → Subalgebra A₀ K₀} {u : I → σ → K₀}
  (hu : ∀ a, IsLocalCoordinates (C a) (u a)) {j : I → K₀ →ₐ[A₀] K}
include hu
open IntermediateField in
theorem IsLocalCoordinates.adjoin_eq_top_of_forall_mem (top : adjoin k (⋃ a, range (j a)) = ⊤)
    {S : Set K} (mem : ∀ a, ∀ c ∈ C a, j a c ∈ S) : adjoin k S = ⊤ := by
  rw [eq_top_iff, ← top, adjoin_le_iff]
  refine iUnion_subset fun a ↦ range_subset_iff.2 fun f ↦ ?_
  have := (hu a).isFractionRing
  obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (C a) f
  rw [map_div₀]
  exact div_mem (subset_adjoin k _ (mem a r r.2)) (subset_adjoin k _ (mem a s s.2))
omit [IsDomain A] [Fintype ι] [Algebra.EssFiniteType A B] in
theorem IsLocalCoordinates.span_eq_top_of_eq_adjoin (hB : B = Algebra.adjoin A (⋃ a, j a '' C a))
    {w : ι → B} (hw : ∀ a i, ∃ q, w q = j a (u a i)) :
    Submodule.span B (range fun q ↦ D A B (w q)) = ⊤ := by
  set N := Submodule.span B (range fun q ↦ D A B (w q))
  let φ (a) : C a →+* B := ((j a).comp (C a).val).toRingHom.codRestrict B
    fun c ↦ hB.ge (Algebra.subset_adjoin (mem_iUnion_of_mem a ⟨c, c.2, rfl⟩))
  have constants (a c) : φ a (algebraMap A₀ _ c) = algebraMap A B (algebraMap A₀ A c) :=
    Subtype.ext (((j a).commutes c).trans (IsScalarTower.algebraMap_apply ..))
  have factor (a) : ∀ c, D A B (φ a c) ∈ N :=
    (D A B).map_mem_of_span_eq_top (hu a).span_eq_top (φ a)
      (stable := fun b _ ↦ N.smul_mem _) (const_mem := by simp [constants])
      (coord_mem := fun i ↦ (hw a i).elim fun q eq ↦
        Submodule.subset_span ⟨q, congrArg _ (Subtype.ext eq)⟩)
  refine eq_top_of_eq_adjoin hB ?_
  rintro ⟨_, _⟩ ⟨_, ⟨a, rfl⟩, c, hc, rfl⟩
  exact factor a ⟨c, hc⟩
theorem IsLocalCoordinates.prod [Fintype I] [Fintype σ]
    (top : IntermediateField.adjoin k (⋃ a, range (j a)) = ⊤)
    (le : Fintype.card (I × σ) ≤ Algebra.trdeg k K) :
    IsLocalCoordinates (Algebra.adjoin A (⋃ a, j a '' C a)) fun q : I × σ ↦ j q.1 (u q.1 q.2) := by
  set B := Algebra.adjoin A (⋃ a, j a '' C a)
  have : Algebra.EssFiniteType A B := .adjoin_iUnion_image (hu · |>.essFiniteType) j
  have maps (a c) (hc : c ∈ C a) : j a c ∈ B :=
    Algebra.subset_adjoin (mem_iUnion_of_mem a ⟨c, hc, rfl⟩)
  have : IsFractionRing B K :=
    B.isFractionRing_of_adjoin_eq_top (adjoin_eq_top_of_forall_mem hu top maps) subset_rfl
  let w (q : I × σ) : B := ⟨_, maps q.1 _ ((hu q.1).mem q.2)⟩
  exact .of_span_eq_top_of_card_le_trdeg (u := w) le
    (span_eq_top_of_eq_adjoin hu rfl fun a i ↦ ⟨(a, i), rfl⟩)
end Product
theorem IsLocalCoordinates.adjoin {C : Subalgebra A₀ K₀} {u : ι → K₀}
    (hu : IsLocalCoordinates C u) {j : K₀ →ₐ[A₀] K}
    (top : IntermediateField.adjoin k (range j) = ⊤) (le : Fintype.card ι ≤ Algebra.trdeg k K) :
    IsLocalCoordinates (Algebra.adjoin A (j '' C)) (j ∘ u) := by
  have product := prod (A := A) (j := fun _ : Unit ↦ j) (fun _ ↦ hu) (by rwa [iUnion_const])
    (by simpa)
  simpa only [iUnion_const] using! product.comp_equiv (Equiv.punitProd ι).symm
end FunctionField
end

-- Lib.Valuation.Gauss.ValuationRing
section
open MvPolynomial IntermediateField.algebraAdjoinAdjoin in
theorem AlgebraicIndependent.mem_of_forall_isGaussFamily {k E ι : Type*} [Field k] [Field E]
    [Algebra k E] {t : ι → E} (independent : AlgebraicIndependent k t) {a : E}
    (integral : IsIntegral (Algebra.adjoin k (Set.range t)) a) {O : ValuationSubring E}
    (ht : ∀ i, t i ∈ O) (mem : ∀ U : ValuationSubring E, U.LiesOver (O.comap (algebraMap k E)) →
      U.valuation.IsGaussFamily k t → a ∈ U) : a ∈ O := by
  let F := IntermediateField.adjoin k (Set.range t)
  let s (i) : F := ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  obtain ⟨V, above, gauss⟩ := (O.comap (algebraMap k E)).exists_isGaussFamily (T := s)
    (.of_comp F.val independent)
  have extensions (U : ValuationSubring E) (same : U.LiesOver V) : a ∈ U := by
    subst same
    exact mem U above (U.isGaussFamily_comap_iff.1 gauss)
  have criterion (W : ValuationSubring F) :=
    W.forall_coeff_minpoly_mem_iff (L := E) integral.tower_top
  refine (criterion _).1 (fun i ↦ ?_) O rfl
  have in_V : (minpoly F a).coeff i ∈ V := (criterion V).2 extensions i
  have : IsIntegrallyClosed (Algebra.adjoin k (Set.range t)) :=
    .of_equiv independent.aevalEquiv.toRingEquiv
  obtain ⟨P, value⟩ : ∃ P, aeval s P = (minpoly F a).coeff i := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' F integral, Polynomial.coeff_map]
    exact ((Algebra.adjoin_range_eq_range_aeval k t).le (Subtype.prop _)).imp
      fun P eq ↦ Subtype.ext ((aeval_algebraMap_apply E s P).symm.trans eq)
  rw [← value] at in_V ⊢
  have constants (d) : algebraMap k E (P.coeff d) ∈ O :=
    above.le (V.mem_of_valuation_le (gauss.coeff_le P d) in_V)
  exact eval₂_mem (s := O.comap _) (fun d _ ↦ constants d) ht
open IntermediateField
variable {K L Ω Γ Γ' ι : Type*} [Field K] [Field L] [Field Ω] [Algebra K L] [Algebra K Ω]
  [LinearOrderedCommGroupWithZero Γ] [LinearOrderedCommGroupWithZero Γ'] {v : Valuation L Γ}
  {T : ι → L}
namespace Valuation.IsGaussFamily
theorem exists_algHom_comp_eq_and_comap_eq [CharZero K] [IsAlgClosed Ω]
    (hT : v.IsGaussFamily K T) (basis : IsTranscendenceBasis K T) {w : Valuation Ω Γ'} {S : ι → Ω}
    (hS : w.IsGaussFamily K S) (same : ∀ c, v (algebraMap K L c) ≤ 1 ↔ w (algebraMap K Ω c) ≤ 1) :
    ∃ χ : L →ₐ[K] Ω, χ ∘ T = S ∧ (w.comap χ.toRingHom).valuationSubring = v.valuationSubring := by
  obtain ⟨χ₀, rfl⟩ := basis.exists_algHom_comp_eq hS.algebraicIndependent
  let E := adjoin K (Set.range T)
  algebraize [(χ₀.comp E.val).toRingHom]
  have := basis.isAlgebraic_field
  have agree (x : E) : v (algebraMap E L x) ≤ 1 ↔ w (algebraMap E Ω x) ≤ 1 :=
    hT.le_one_iff_of_mem_adjoin ((isGaussFamily_comap_algHom_iff χ₀).2 hS) (by simpa) x.2
  obtain ⟨χ, hχ⟩ : ∃ χ : L →ₐ[E] Ω, w.valuationSubring.comap χ = v.valuationSubring :=
    ValuationSubring.exists_algHom_comap_eq agree
  exact ⟨χ.restrictScalars K, funext fun i ↦ χ.commutes ⟨T i, subset_adjoin K _ ⟨i, rfl⟩⟩, hχ⟩
open Polynomial
variable {U : ValuationSubring L} {s : L} {P : K[X]}
theorem coeff_mem (h : U.valuation.IsGaussFamily K fun _ : Unit ↦ s) (mem : aeval s P ∈ U)
    (n : ℕ) : algebraMap K L (P.coeff n) ∈ U := by
  obtain ⟨P, rfl⟩ := (MvPolynomial.uniqueAlgEquiv K Unit).surjective P
  rw [aeval_def, MvPolynomial.eval₂_const_uniqueAlgEquiv] at mem
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  exact U.mem_of_valuation_le (h.coeff_le P _) mem
theorem mul_coeff_mem_of_mul_aeval_mem {a c : K} {i : ℕ}
    (h : U.valuation.IsGaussFamily K fun _ : Unit ↦ algebraMap K L a * s) (ha : a ≠ 0)
    (mem : algebraMap K L (c * a ^ i) * aeval s P ∈ U) :
    c * P.coeff i ∈ U.comap (algebraMap K L) := by
  let Q := C (c * a ^ i) * P.comp (C a⁻¹ * X)
  have coeff_eq : Q.coeff i = c * P.coeff i := by simp [Q, -map_mul, -map_pow, field]
  have value : aeval (algebraMap K L a * s) Q ∈ U := by simpa [Q, aeval_comp, ha] using mem
  exact coeff_eq ▸ h.coeff_mem value i
end Valuation.IsGaussFamily
end

-- Lib.Scheme.Variety
section
open CategoryTheory CommRingCat Module TensorProduct
noncomputable section
theorem Algebra.IsEtaleCoordinates.trdeg_eq {k A : Type} (K : Type) [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K] {n : ℕ}
    {u : Fin n → A} (hu : IsEtaleCoordinates k u) : trdeg k K = n := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain
  simpa [trdeg_eq_of_isFractionRing k A K] using
    hu.isTranscendenceBasis.lift_cardinalMk_eq_trdeg.symm
namespace AlgebraicGeometry
variable {X : Scheme.{0}}
namespace IsModel
variable {k K : Type} [Field k] [Field K] [Algebra k K] {t : X ⟶ Spec (.of k)}
  {η : Spec (.of K) ⟶ X} (h : IsModel t η) [SurjectiveOnStalks η] {n : ℕ}
include h
theorem essFiniteType [LocallyOfFiniteType t] : Algebra.EssFiniteType k K :=
  let A := h.stalk (η (IsLocalRing.closedPoint K))
  have : Algebra.EssFiniteType A K := .of_isLocalization K (nonZeroDivisors A)
  .comp k A K
theorem isIntegrallyClosedIn [GeometricallyIntegral t] : IsIntegrallyClosedIn k K := by
  obtain ⟨U, A, -, chart⟩ := h.exists_isAffineChart (η (IsLocalRing.closedPoint K))
  let E := AlgebraicClosure k
  let c := chart.toAffineChart.baseChange (IsPullback.of_hasPullback t (Spec.algebraMap k E))
  have : Nontrivial c.Ring := inferInstanceAs (Nontrivial (E ⊗[k] A))
  have : IsDomain (E ⊗[k] A) := (affine_isIntegral_iff _).mp (isIntegral_of_isOpenImmersion c.ι)
  have := chart.isFractionRing
  algebraize [(Algebra.TensorProduct.map (.id E E) A.val).toRingHom]
  have localization :=
    IsLocalization.tensorProduct_tensorProduct_right k E (nonZeroDivisors A) K rfl
  have : IsDomain (E ⊗[k] K) := localization.isDomain_of_le_nonZeroDivisors _ <|
    map_le_nonZeroDivisors_of_injective _
      (Algebra.TensorProduct.includeRight_injective (algebraMap k E).injective) le_rfl
  exact Algebra.TensorProduct.isIntegrallyClosedIn_of_isDomain E
variable (n) in
theorem trdeg_eq_of_smoothOfRelativeDimension [smooth : SmoothOfRelativeDimension n t] :
    Algebra.trdeg k K = n := by
  let y := η (IsLocalRing.closedPoint K)
  obtain ⟨B, -, U, hU, hy, le, standard⟩ := smooth.exists_isStandardSmoothOfRelativeDimension y
  obtain ⟨A, chart⟩ := h.exists_isAffineChart_of_isAffineOpen hU hy
  have respects := RingHom.isStandardSmoothOfRelativeDimension_respectsIso.{0} (n := n)
  have : Algebra.IsStandardSmoothOfRelativeDimension n k A := by
    rw [← RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    convert respects.1 _ chart.equiv (t.constSection_of_appLE respects hy standard)
    exact (RingHom.ext chart.equiv_constSection).symm
  obtain ⟨φ, etale⟩ := this.exists_etale_mvPolynomial
  have := chart.isFractionRing
  exact (Algebra.isEtaleCoordinates_X.map etale).trdeg_eq K
theorem topologicalKrullDim_eq [LocallyOfFiniteType t] (trdeg_eq : Algebra.trdeg k K = n) :
    topologicalKrullDim X = n := by
  have dim_chart {U A} (chart : h.IsAffineChart U A) : ringKrullDim A = n :=
    have := chart.toAffineChart.finiteType
    have := chart.isFractionRing
    ringKrullDim_eq_of_trdeg_eq ((Algebra.trdeg_eq_of_isFractionRing k _ K).trans trdeg_eq)
  apply le_antisymm
  ·
    rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso irreducibleSetEquivPoints,
      Order.krullDim_eq_iSup_coheight]
    refine iSup_le fun y ↦ ?_
    obtain ⟨U, A, hy, chart⟩ := h.exists_isAffineChart y
    obtain ⟨p, rfl⟩ := chart.range_fromSpec.ge hy
    rw [coheight_eq_of_isOpenImmersion chart.fromSpec, ← idealHeight_eq_coheight, ← dim_chart chart]
    exact p.asIdeal.height_le_ringKrullDim_of_ne_top p.isPrime.ne_top
  · obtain ⟨U, A, -, chart⟩ := h.exists_isAffineChart (η (IsLocalRing.closedPoint K))
    rw [← dim_chart chart, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact chart.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
end IsModel
end AlgebraicGeometry
end
end
