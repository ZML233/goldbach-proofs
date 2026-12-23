import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M050
import Conjectures.Erdos.MerelAllDimensions.M051

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.NumberField.Approximation.Covering
section
open Module Function Real IsDedekindDomain Submodule Finset
open scoped ComplexConjugate
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}
theorem exists_basis_abs_le_exp (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K - log (finrank ℚ K) ≤ placeAverage r) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i w, w.abs (b i) ≤ exp (r w) := by
  let N : AdelicNorm K K Unit :=
    { forms _ := .pi fun _ ↦ .id
      side w _ := r w
      injective _ _ _ eq := congrFun eq ()
      finite_range := Set.finite_range_const
      hasFiniteSupport_side := hr.subset fun w ↦ by simp [funext_iff]
      side_mem w _ := mem w }
  let C := log (rootDiscr K) + 2 + 4 * (log (finrank ℚ K) + 1)
  have C_lt : C < placeAverage r := by
    linarith [logDegreeRootDiscr.eq_def K, log_natCast_nonneg (finrank ℚ K)]
  have near (U) : N.MeanLogDistLE U (-placeAverage r) 1 := by
    simpa [N, AdelicNorm.apply_eq] using N.meanLogDistLE_log (x := 1)
  have long (φ) (short : N.IsFormOfHeightLE ⊤ C φ) : φ = 0 := LinearMap.ext_ring <|
    by_contra fun ne ↦ C_lt.not_ge (by simpa using short.add_nonneg (near _) mem_top ne)
  have spans (z) : z ∈ span ℚ {z | N.IsShort 0 z} :=
    N.mem_span_isShort_of_le ℚ (s := C) (fun φ short ↦ by simp [long φ short]) (by simp [C])
  obtain ⟨b, short⟩ := (finBasis ℚ K).exists_forall_mem_of_span_eq_top (eq_top_iff'.2 spans)
  exact ⟨b, fun i w ↦ by simpa using! N.isShort_iff.1 (short i) w ()⟩
section Interval
variable (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
  (volume : logDegreeRootDiscr K ≤ placeAverage r)
include hr mem volume
theorem exists_ne_zero_abs_le_exp : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (r w) :=
  have ⟨b, hb⟩ :=
    exists_basis_abs_le_exp hr mem ((sub_le_self _ (log_natCast_nonneg _)).trans volume)
  ⟨b ⟨0, finrank_pos⟩, b.ne_zero _, hb _⟩
theorem exists_abs_le_and_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ z : K, (∀ v, (Place.finite v).abs z ≤ exp (r (.finite v))) ∧
      ∀ σ : K →+* ℂ, ‖x σ - σ z‖ ≤ exp (r (.infinite (.mk σ))) := by
  set d := finrank ℚ K
  have harch := Place.hasFiniteSupport_arch (K := K)
  have pos : (0 : ℝ) < d := mod_cast finrank_pos
  have large : logDegreeRootDiscr K - log d ≤ placeAverage fun w ↦ r w - w.arch * log d := by
    grw [placeAverage_sub, placeAverage_arch_mul, volume]
  obtain ⟨e, he⟩ := exists_basis_abs_le_exp (by fun_prop) (by simp [sub_mem, mem]) large
  let c (i) := (∑ τ, τ (e.traceDual i) * x τ).re
  have hc (σ) : x σ = ∑ i, c i * σ (e i) := by
    simp [c, sum_re_mul_embedding_eq, hx, -Complex.re_sum]
  refine ⟨∑ i, ⌊c i⌋ * e i, fun v ↦ ?_, fun σ ↦ ?_⟩
  · refine (Place.isNonarchimedean_abs_finite v).abs_sum_le_of_forall_le (exp_nonneg _) fun i _ ↦ ?_
    grw [map_mul, AbsoluteValue.intCast_le_pow_arch, he]
    simp
  have e_le (i) : ‖σ (e i)‖ ≤ exp (r (.infinite (.mk σ))) / d := by
    simpa [exp_sub, exp_log, pos] using he i (.infinite (.mk σ))
  calc _ = ‖∑ i, Int.fract (c i) • σ (e i)‖ := by
        simp [hc, Int.fract, sub_mul, -Int.self_sub_floor]
    _ ≤ ∑ _ : Fin d, 1 * (exp (r (.infinite (.mk σ))) / d) := by
        grw [norm_sum_le, norm_smul_le, e_le,
          (norm_of_nonneg (Int.fract_nonneg _)).le, Int.fract_lt_one]
    _ = _ := by simp [field]
end Interval
variable (K) in
theorem exists_basis_house_le : ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ exp (logDegreeRootDiscr K) := by
  obtain ⟨b, hb⟩ :=
    exists_basis_abs_le_exp (r := fun w : Place K ↦ w.arch * logDegreeRootDiscr K)
      (Place.hasFiniteSupport_arch.mul_left (fun _ ↦ logDegreeRootDiscr K)) (by simp)
      (by simp [log_natCast_nonneg])
  exact ⟨b, fun i ↦ isIntegral_and_house_le_iff.2 (hb i)⟩
theorem isIntegral_and_house_sum_le {ι : Type*} [Fintype ι] {b : ι → K} {c : ι → ℕ} {C : ℕ} {H : ℝ}
    (hb : ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ H) (hc : ∀ i, c i ≤ C) :
    IsIntegral ℤ (∑ i, c i * b i) ∧ house (∑ i, c i * b i) ≤ Fintype.card ι * (C * H) := by
  refine ⟨.sum _ fun i _ ↦ (isIntegral_natCast _).mul (hb i).1, ?_⟩
  have term (i) : house (c i * b i) ≤ C * H := (house_nat_mul ..).trans_le <|
    mul_le_mul (mod_cast hc i) (hb i).2 (house_nonneg _) C.cast_nonneg
  grw [house_sum_le_sum_house, term]
  simp
variable (K) in
theorem exists_basis_absLogHeight₁_le :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i, absLogHeight₁ (b i) ≤ logDegreeRootDiscr K :=
  (exists_basis_house_le K).imp fun _ hb i ↦
    absLogHeight₁_le_of_house_le (hb i).1 (zero_le_one.trans (one_le_logDegreeRootDiscr K)) (hb i).2
theorem exists_integer_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ u : 𝓞 K, ∀ σ : K →+* ℂ, ‖x σ - σ u‖ ≤ exp (logDegreeRootDiscr K) := by
  obtain ⟨u, integral, near⟩ :=
    exists_abs_le_and_norm_sub_le (r := (·.arch * logDegreeRootDiscr K))
      (Place.hasFiniteSupport_arch.mul_left (fun _ ↦ logDegreeRootDiscr K)) (by simp) (by simp) hx
  exact ⟨⟨u, Place.isIntegral_iff_abs_finite_le_one.2 (by simpa using integral)⟩,
    by simpa using! near⟩
end NumberField
end

-- Lib.NumberField.Approximation.Strong
section
open Module Function Real IsDedekindDomain
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}
theorem exists_abs_sub_le_exp (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K ≤ placeAverage r) {a : Place K → K}
    (integral : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in .cofinite, a (.finite v) ∈ v.valuationRing) :
    ∃ z : K, ∀ w : Place K, w.abs (z - a w) ≤ exp (r w) := by
  obtain ⟨n, steps, hn⟩ := exists_forall_eq_mul_valueGroupStep hr mem
  obtain ⟨b, hb⟩ : ∃ b, ∀ v, (Place.finite v).abs (b - a (.finite v)) ≤ exp (r (.finite v)) := by
    simpa only [hn, Place.abs_finite_le_exp_mul_valueGroupStep_iff] using!
      HeightOneSpectrum.exists_valuation_sub_le steps integral
  obtain ⟨u, small, near⟩ := exists_abs_le_and_norm_sub_le hr mem volume
    (x := fun σ ↦ σ (a (.infinite (.mk σ)) - b)) (by simp [InfinitePlace.mk_conjugate_eq])
  refine ⟨b + u, Place.rec (fun w ↦ ?_) fun v ↦ ?_⟩
  · simpa [← w.norm_embedding_eq, sub_sub, norm_sub_rev] using near w.embedding
  · rw [add_sub_right_comm]
    exact (Place.isNonarchimedean_abs_finite v).abs_add_le (hb v) (small v)
theorem exists_ne_zero_abs_le_of_truncatedCount_le {f : Place K → ℝ}
    {T : Set (HeightOneSpectrum (𝓞 K))}
    (hT : T.Finite) (mem : ∀ v ∉ T, f (.finite v) ∈ (Place.finite v).valueGroup)
    (le : truncatedCount T + logDegreeRootDiscr K ≤ placeAverage f)
    (hf : HasFiniteSupport f := by fun_prop) : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (f w) := by
  let loss := (Place.finite '' T).indicator Place.valueGroupStep
  have round (w : Place K) : ∃ r ∈ w.valueGroup, f w - loss w ≤ r ∧ r ≤ f w := by
    obtain w | v := w
    · exact ⟨f (.infinite w), trivial, by simp [loss]⟩
    by_cases hv : v ∈ T
    · obtain ⟨n, le, lt⟩ :=
        (existsUnique_zsmul_near_of_pos (Place.valueGroupStep_finite_pos v) (f (.finite v))).exists
      exact ⟨_, ⟨n, rfl⟩, by simpa [loss, hv, add_mul] using lt.le, le⟩
    · exact ⟨_, mem v hv, by simp [loss, hv]⟩
  choose r r_mem lower upper using round
  have finite_loss : HasFiniteSupport loss := (hT.image _).subset Set.support_indicator_subset
  have finite : HasFiniteSupport r := (hf.union finite_loss).subset fun w ↦ by
    grind [lower w, upper w]
  have volume : logDegreeRootDiscr K ≤ placeAverage r := by
    grw [← placeAverage_mono lower, placeAverage_sub, ← le]
    simp [loss, placeAverage_indicator_valueGroupStep]
  obtain ⟨c, ne, abs_le⟩ := exists_ne_zero_abs_le_exp finite r_mem volume
  exact ⟨c, ne, fun w ↦ by grw [abs_le w, upper]⟩
theorem exists_abs_pow_mul_le {N : ℕ} (hN : N ≠ 0) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) {ι : Type*} [Finite ι] {x : ι → K} (power : ∀ v ∉ S,
      (N : ℝ)⁻¹ * log (⨆ i, (Place.finite v).abs (x i)) ∈ (Place.finite v).valueGroup) {B : ℝ}
    (hB : absLogHeight x + N * (truncatedCount S + logDegreeRootDiscr K) ≤ B) :
    ∃ c : K, c ≠ 0 ∧ ∀ i (w : Place K), w.abs (c ^ N * x i) ≤ exp (w.arch * B) := by
  let r (w : Place K) := (N : ℝ)⁻¹ * (w.arch * B - log (⨆ i, w.abs (x i)))
  have harch := Place.hasFiniteSupport_arch (K := K)
  have hs := Place.hasFiniteSupport_log_iSup_abs x
  have average : truncatedCount S + logDegreeRootDiscr K ≤ placeAverage r := by
    rwa [placeAverage_const_mul, placeAverage_sub, placeAverage_arch_mul,
      ← absLogHeight_eq_placeAverage, le_inv_mul_iff₀ (by positivity), le_sub_iff_add_le']
  obtain ⟨c, hc, size⟩ :=
    exists_ne_zero_abs_le_of_truncatedCount_le hS (by simpa [r] using power) average
      (by unfold r; fun_prop)
  refine ⟨c, hc, fun i w ↦ ?_⟩
  grw [map_mul, map_pow, size, w.abs_le_exp_log_iSup x i, ← exp_nat_mul, ← exp_add,
    mul_inv_cancel_left₀ (by positivity), sub_add_cancel]
end NumberField
end

-- Lib.NumberField.Place.LocalError
section
open IsDedekindDomain Real Function
namespace NumberField
variable {F : Type*} [Field F] [NumberField F] {K K' : ℝ} {m m' : Place F → ℝ}
structure IsEffectiveOfDegreeLE (K : ℝ) (m : Place F → ℝ) : Prop where
  hasFiniteSupport : HasFiniteSupport m
  nonneg : ∀ w, 0 ≤ m w
  placeAverage_le : placeAverage m ≤ K
theorem IsEffectiveOfDegreeLE.mono (h : IsEffectiveOfDegreeLE K m) (le : K ≤ K') :
    IsEffectiveOfDegreeLE K' m :=
  { h with placeAverage_le := h.placeAverage_le.trans le }
theorem IsEffectiveOfDegreeLE.add (h : IsEffectiveOfDegreeLE K m)
    (h' : IsEffectiveOfDegreeLE K' m') : IsEffectiveOfDegreeLE (K + K') (m + m') where
  hasFiniteSupport := h.hasFiniteSupport.add h'.hasFiniteSupport
  nonneg w := add_nonneg (h.nonneg w) (h'.nonneg w)
  placeAverage_le := (placeAverage_add h.hasFiniteSupport h'.hasFiniteSupport).trans_le
    (add_le_add h.placeAverage_le h'.placeAverage_le)
theorem IsEffectiveOfDegreeLE.sum {ι : Type*} [Fintype ι] {K : ι → ℝ} {m : ι → Place F → ℝ}
    (h : ∀ i, IsEffectiveOfDegreeLE (K i) (m i)) :
    IsEffectiveOfDegreeLE (∑ i, K i) fun w ↦ ∑ i, m i w := by
  have finite (i) := (h i).hasFiniteSupport
  refine ⟨by fun_prop, fun w ↦ Finset.sum_nonneg fun i _ ↦ (h i).nonneg w, ?_⟩
  grw [placeAverage_sum, fun i ↦ (h i).placeAverage_le]
theorem IsEffectiveOfDegreeLE.const_mul (h : IsEffectiveOfDegreeLE K m) {r : ℝ} (hr : 0 ≤ r) :
    IsEffectiveOfDegreeLE (r * K) fun w => r * m w where
  hasFiniteSupport := h.hasFiniteSupport.comp (mul_zero r)
  nonneg w := mul_nonneg hr (h.nonneg w)
  placeAverage_le := by grw [placeAverage_const_mul, h.placeAverage_le]
theorem IsEffectiveOfDegreeLE.comp_under {k : Type} [Field k] [NumberField k] [Algebra k F]
    {m : Place k → ℝ} (h : IsEffectiveOfDegreeLE K m) :
    IsEffectiveOfDegreeLE K fun w : Place F ↦ m (w.under k) where
  hasFiniteSupport := Place.hasFiniteSupport_comp_under F h.hasFiniteSupport
  nonneg _ := h.nonneg _
  placeAverage_le := (placeAverage_under F h.hasFiniteSupport).trans_le h.placeAverage_le
theorem IsEffectiveOfDegreeLE.exists_truncatedCount_le (h : IsEffectiveOfDegreeLE K m) :
    ∃ T : Set (HeightOneSpectrum (𝓞 F)), T.Finite ∧ truncatedCount T ≤ K ∧
      ∀ v ∉ T, m (.finite v) < (Place.finite v).valueGroupStep := by
  obtain ⟨support, nonneg, average_le⟩ := h
  let T := {v | (Place.finite v).valueGroupStep ≤ m (.finite v)}
  have finite : T.Finite := (Place.hasFiniteSupport_iff_comp_finite.1 support).subset fun v le ↦
    ((Place.valueGroupStep_finite_pos v).trans_le le).ne'
  refine ⟨T, finite, average_le.trans' ?_, by simp [T]⟩
  have le : (Place.finite '' T).indicator Place.valueGroupStep ≤ m :=
    Set.indicator_le' (by simp [T]) fun w _ ↦ nonneg w
  simpa [placeAverage_indicator_valueGroupStep] using
    placeAverage_mono le ((finite.image _).subset Set.support_indicator_subset)
theorem Place.natCast_pow_arch_le (w : Place F) (n : ℕ) :
    (n : ℝ) ^ w.arch ≤ exp (n * w.arch) := by
  grw [mul_comm, exp_nat_mul, ← add_one_le_exp, ← zero_le_one, add_zero]
theorem isEffectiveOfDegreeLE_arch : IsEffectiveOfDegreeLE 1 fun w : Place F => (w.arch : ℝ) where
  hasFiniteSupport := Place.hasFiniteSupport_arch
  nonneg _ := Nat.cast_nonneg _
  placeAverage_le := placeAverage_arch.le
theorem isEffectiveOfDegreeLE_abs_log_abs (x : F) :
    IsEffectiveOfDegreeLE (2 * absLogHeight₁ x) fun w ↦ |log (w.abs x)| :=
  ⟨(Place.hasFiniteSupport_log_abs x).subset (fun _ ↦ mt fun hz ↦ by simp [hz]),
    fun _ ↦ abs_nonneg _, (placeAverage_abs_log_abs x).le⟩
theorem exists_isEffectiveOfDegreeLE_abs_le {ι : Type*} [Finite ι] (c : ι → F) :
    ∃ m : Place F → ℝ,
      IsEffectiveOfDegreeLE (affineAbsLogHeight c) m ∧ ∀ w i, w.abs (c i) ≤ exp (m w) :=
  ⟨fun w ↦ log⁺ (⨆ i, w.abs (c i)),
    ⟨(Place.hasFiniteSupport_log_iSup_abs c).posLog, fun _ ↦ posLog_nonneg,
      (affineAbsLogHeight_eq_placeAverage c).ge⟩,
    fun w ↦ w.abs_le_exp_posLog_iSup c⟩
theorem exists_truncatedCount_le_valuation_le_one {ι : Type*} [Finite ι] (x : ι → F) :
    ∃ T : Set (HeightOneSpectrum (𝓞 F)), T.Finite ∧ truncatedCount T ≤ affineAbsLogHeight x ∧
      ∀ v ∉ T, ∀ i, v.valuation F (x i) ≤ 1 := by
  obtain ⟨m, effective, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le x
  obtain ⟨T, finite, count_le, small⟩ := effective.exists_truncatedCount_le
  exact ⟨T, finite, count_le, fun v hv i ↦
    Place.valuation_le_one_of_abs_lt v (by grw [abs_le, exp_lt_exp, small v hv])⟩
theorem isEffectiveOfDegreeLE_indicator_valueGroupStep {S : Set (HeightOneSpectrum (𝓞 F))}
    (finite : S.Finite) :
    IsEffectiveOfDegreeLE (truncatedCount S)
    ((Place.finite '' S).indicator Place.valueGroupStep) where
  hasFiniteSupport := (finite.image _).subset Set.support_indicator_subset
  nonneg := Set.indicator_nonneg fun w _ => w.valueGroupStep_nonneg
  placeAverage_le := by simp [placeAverage_indicator_valueGroupStep]
variable (F) in
theorem isEffectiveOfDegreeLE_valueGroupStep_under_sub (k : Type) [Field k] [NumberField k]
    [Algebra k F] : IsEffectiveOfDegreeLE (log (rootDiscr F) - log (rootDiscr k))
      fun w : Place F ↦ (w.under k).valueGroupStep - w.valueGroupStep := by
  have eq : (fun w : Place F ↦ (w.under k).valueGroupStep - w.valueGroupStep) =
      Place.divisorSize fun w ↦ w.asIdeal.ramificationIdx (𝓞 k) - 1 := by
    ext (_ | _) <;> simp [Place.valueGroupStep_under, sub_one_mul, -Place.under_finite]
  have hr := hasFiniteSupport_ramificationIdx_sub_one k F
  refine ⟨eq ▸ Place.hasFiniteSupport_divisorSize hr,
    fun w ↦ sub_nonneg.2 (w.valueGroupStep_le_valueGroupStep_under k), ?_⟩
  rw [eq, placeAverage_divisorSize, log_rootDiscr_eq_add_primeAverage k F, add_sub_cancel_left]
  exact primeAverage_mono (fun w ↦
    sub_le_iff_le_add.2 (mod_cast w.ramificationIdx_le_differentExponent_add_one)) hr
    (HeightOneSpectrum.hasFiniteSupport_differentExponent k F)
end NumberField
end


-- Lib.NumberField.Place.AbsoluteValue
section
open Module Real IsDedekindDomain
namespace AbsoluteValue
variable {K Ω : Type*} [Field K] [Field Ω] {v w : AbsoluteValue Ω ℝ} {p : ℕ}
theorem isNonarchimedean_iff_forall_natCast_le_one : IsNonarchimedean w ↔ ∀ n : ℕ, w n ≤ 1 :=
  let := w.toNormedField
  IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.symm.trans
    isUltrametricDist_iff_forall_norm_natCast_le_one
structure IsPadic (w : AbsoluteValue Ω ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  isNonarchimedean : IsNonarchimedean w
  apply_prime : w p = (p : ℝ)⁻¹
theorem isPadic_iff (w : AbsoluteValue Ω ℝ) (p : ℕ) :
    IsPadic w p ↔
    (p.Prime) ∧
    (IsNonarchimedean w) ∧
    (w p = (p : ℝ)⁻¹) := by
  constructor
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
  · rintro ⟨hf0, hf1, hf2⟩
    exact ⟨hf0, hf1, hf2⟩
theorem isPadic_iff_of_apply_eq {u : AbsoluteValue K ℝ} {φ : Ω →+* K} (above : ∀ x, u (φ x) = w x) :
    u.IsPadic p ↔ w.IsPadic p := by
  simp [isPadic_iff, isNonarchimedean_iff_forall_natCast_le_one, ← above]
namespace IsPadic
theorem natCast_prime_ne_zero (hw : w.IsPadic p) : (p : Ω) ≠ 0 :=
  w.pos_iff.1 (by simp [hw.apply_prime, hw.prime.pos])
theorem apply_prime_lt_one (hw : w.IsPadic p) : w p < 1 := by
  rw [hw.apply_prime]
  exact inv_lt_one_of_one_lt₀ (mod_cast hw.prime.one_lt)
theorem isNontrivial (hw : w.IsPadic p) : w.IsNontrivial :=
  ⟨p, hw.natCast_prime_ne_zero, hw.apply_prime_lt_one.ne⟩
theorem apply_natCast_eq_one_iff (hw : w.IsPadic p) {n : ℕ} : w n = 1 ↔ ¬p ∣ n :=
  NNReal.coe_eq_one.trans <|
    (w.toValuation hw.isNonarchimedean).map_natCast_eq_one_iff hw.prime hw.apply_prime_lt_one
theorem apply_natCast (hw : w.IsPadic p) {n : ℕ} (ne : n ≠ 0) :
    w n = ((p : ℝ) ^ n.factorization p)⁻¹ := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  simp [hw.apply_prime, hw.apply_natCast_eq_one_iff.2 (Nat.not_dvd_ordCompl hw.prime ne),
    -Nat.cast_div]
theorem charZero (hw : w.IsPadic p) : CharZero Ω := charZero_of_inj_zero fun n zero ↦
  not_not.1 fun ne ↦ by simpa [zero, hw.prime.ne_zero] using (hw.apply_natCast ne).symm
theorem inv_apply_natCast_le (hw : w.IsPadic p) (q : ℕ) : (w q)⁻¹ ≤ q := by
  obtain rfl | ne := eq_or_ne q 0
  · simp
  rw [hw.apply_natCast ne, inv_inv]
  exact mod_cast Nat.ordProj_le p ne
theorem apply_prime_eq_one_of_ne (hw : w.IsPadic p) {q : ℕ} (hq : q.Prime) (ne : p ≠ q) : w q = 1 :=
  hw.apply_natCast_eq_one_iff.2 (mt (Nat.prime_dvd_prime_iff_eq hw.prime hq).1 ne)
theorem apply_two_eq_one_of_ne_two (hw : w.IsPadic p) (odd : p ≠ 2) : w 2 = 1 :=
  hw.apply_prime_eq_one_of_ne Nat.prime_two odd
theorem comp (hw : w.IsPadic p) (φ : K →+* Ω) : (w.comp φ.injective).IsPadic p :=
  (isPadic_iff_of_apply_eq fun _ ↦ rfl).1 hw
theorem apply_map_eq {u : AbsoluteValue K ℝ} (hw : w.IsPadic p) (hu : u.IsPadic p) (φ : K →+* Ω)
    (ball : ∀ ⦃x⦄, u x ≤ 1 → w (φ x) ≤ 1) (x : K) : w (φ x) = u x := by
  have reflects (x) (lt : w (φ x) < 1) : u x < 1 := by
    by_contra! large
    have integral : w (φ x⁻¹) ≤ 1 := ball (by simpa using inv_le_one_of_one_le₀ large)
    simp [inv_le_one₀, u.pos_iff.1 (one_pos.trans_le large), lt.not_ge] at integral
  obtain ⟨c, -, power : (fun x ↦ w (φ x) ^ c) = u⟩ :=
    isEquiv_iff_exists_rpow_eq.1 (isEquiv_of_lt_one_imp (hw.comp φ).isNontrivial reflects)
  obtain rfl : c = 1 :=
    (Real.rpow_right_inj (w.pos hw.natCast_prime_ne_zero) hw.apply_prime_lt_one.ne).1 <| by
      simpa [hw.apply_prime, hu.apply_prime] using congrFun power p
  simpa using congrFun power x
theorem exists_algHom_apply_eq (E : Type*) [Field E] [Algebra E K] [Algebra E Ω]
    [Algebra.IsAlgebraic E K] [IsAlgClosed Ω] {u : AbsoluteValue K ℝ} (hu : u.IsPadic p)
    (hv : v.IsPadic p) (agree : ∀ a, u (algebraMap E K a) = v (algebraMap E Ω a)) :
    ∃ φ : K →ₐ[E] Ω, ∀ x, v (φ x) = u x := by
  have := (hu.comp (algebraMap E K)).charZero
  obtain ⟨φ, comap_eq⟩ : ∃ φ : K →ₐ[E] Ω, (v.valuationSubring hv.isNonarchimedean).comap
      (φ : K →+* Ω) = u.valuationSubring hu.isNonarchimedean :=
    ValuationSubring.exists_algHom_comap_eq (by simp [agree])
  exact ⟨φ, hv.apply_map_eq hu φ comap_eq.ge⟩
theorem exists_ringHom_apply_eq [CharZero K] [Algebra.IsAlgebraic ℚ K] [CharZero Ω] [IsAlgClosed Ω]
    {u : AbsoluteValue K ℝ} (hu : u.IsPadic p) (hv : v.IsPadic p) :
    ∃ φ : K →+* Ω, ∀ x, v (φ x) = u x := by
  have agree : u.comp (algebraMap ℚ K).injective = v.comp (algebraMap ℚ Ω).injective :=
    Rat.AbsoluteValue.eq_on_nat_iff_eq.1 fun n ↦ by
      obtain rfl | ne := eq_or_ne n 0
      · simp
      · rw [(hu.comp _).apply_natCast ne, (hv.comp _).apply_natCast ne]
  obtain ⟨φ, eq⟩ := hu.exists_algHom_apply_eq ℚ hv (DFunLike.congr_fun agree)
  exact ⟨φ, eq⟩
end IsPadic
end AbsoluteValue
section
namespace NumberField
end NumberField
open NumberField
variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
theorem AbsoluteValue.LiesOver.apply {F : Type*} [Field F] [Algebra F Ω]
    {v : AbsoluteValue Ω ℝ} {u : AbsoluteValue F ℝ} (h : v.LiesOver u) (x : F) :
    v (algebraMap F Ω x) = u x :=
  congr($h.under_eq x)
theorem AbsoluteValue.LiesOver.under {k : Type*} [Field k] [NumberField k] [Algebra k K]
    [Algebra k Ω] [IsScalarTower k K Ω] {w : Place K} {v : AbsoluteValue Ω ℝ}
    (h : v.LiesOver w.abs) : v.LiesOver (w.under k).abs where
  under_eq := AbsoluteValue.ext fun x ↦ by
    simp [IsScalarTower.algebraMap_apply k K Ω, h.apply, Place.abs_algebraMap]
theorem AbsoluteValue.LiesOver.unique {w w' : Place K} {v : AbsoluteValue Ω ℝ}
    (h : v.LiesOver w.abs) (h' : v.LiesOver w'.abs) : w = w' :=
  Place.abs_injective (h.under_eq.symm.trans h'.under_eq)
theorem NumberField.Place.isPadic_abs_finite (l : HeightOneSpectrum (𝓞 K)) :
    (Place.finite l).abs.IsPadic l.p :=
  ⟨l.prime_p, isNonarchimedean_abs_finite l, abs_finite_p l⟩
end
namespace AbsoluteValue.LiesOver
open NumberField NumberField.Place
variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  {l : HeightOneSpectrum (𝓞 K)} {v : AbsoluteValue Ω ℝ} (h : v.LiesOver (Place.finite l).abs)
include h
theorem isPadic : v.IsPadic l.p :=
  (AbsoluteValue.isPadic_iff_of_apply_eq h.apply).2 (isPadic_abs_finite l)
theorem isNonarchimedean : IsNonarchimedean v := h.isPadic.isNonarchimedean
theorem isNontrivial : v.IsNontrivial := h.isPadic.isNontrivial
theorem apply_le_one_iff_valuation_le_one {x : K} :
    v (algebraMap K Ω x) ≤ 1 ↔ l.valuation K x ≤ 1 := by
  rw [h.apply, abs_finite_le_one_iff]
theorem apply_lt_one_iff_valuation_lt_one {x : K} :
    v (algebraMap K Ω x) < 1 ↔ l.valuation K x < 1 := by
  rw [h.apply, abs_finite_lt_one_iff]
theorem apply_lt_one_iff_mem {z : 𝓞 K} : v (algebraMap K Ω z) < 1 ↔ z ∈ l.asIdeal :=
  h.apply_lt_one_iff_valuation_lt_one.trans (l.valuation_lt_one_iff_mem z)
theorem comap_valuationSubring :
    (v.valuationSubring h.isNonarchimedean).comap (algebraMap K Ω) = l.valuationRing :=
  ValuationSubring.ext _ _ fun _ ↦ h.apply_le_one_iff_valuation_le_one
end AbsoluteValue.LiesOver
open NumberField in
theorem AbsoluteValue.IsPadic.exists_liesOver {Ω : Type*} [Field Ω] {v : AbsoluteValue Ω ℝ}
    {p : ℕ} (hv : v.IsPadic p) (k : Type*) [Field k] [NumberField k] [Algebra k Ω] :
    ∃ l : HeightOneSpectrum (𝓞 k), l.p = p ∧ v.LiesOver (Place.finite l).abs := by
  have pole : ¬v (algebraMap k Ω (p : k)⁻¹) ≤ 1 := by simp [hv.apply_prime, hv.prime.one_lt]
  obtain ⟨l, ring_eq⟩ :=
    (v.valuationSubring hv.isNonarchimedean).exists_comap_eq_valuationRing pole
  have ball ⦃x⦄ (le : (Place.finite l).abs x ≤ 1) : v (algebraMap k Ω x) ≤ 1 :=
    ring_eq.ge ((Place.abs_finite_le_one_iff l).1 le)
  have hl := Place.isPadic_abs_finite l
  obtain rfl : l.p = p := by_contra fun ne ↦
    pole (ball (by simp [hl.apply_prime_eq_one_of_ne hv.prime ne]))
  exact ⟨l, rfl, ⟨ext (hv.apply_map_eq hl _ ball)⟩⟩
end

-- Lib.NumberField.Presentation.ShortPolynomial
section
open NumberField Module Finset MvPolynomial Pointwise
noncomputable section
namespace WittVanishing
theorem pow_add_pow_le_pow {Y : ℝ} (hY : 2 ≤ Y) {j k l : ℕ} (lt : max j k < l) :
    Y ^ j + Y ^ k ≤ Y ^ l :=
  have one_le : 1 ≤ Y := by linarith
  calc _ ≤ Y ^ max j k + Y ^ max j k := by gcongr <;> simp
    _ ≤ Y ^ (max j k + 1) := by grw [← mul_two, pow_succ, hY]
    _ ≤ _ := pow_le_pow_right₀ one_le lt
variable {F : Type} [Field F] [NumberField F]
variable (F) in
structure BoundsDegreeDiscr (X : ℝ) : Prop where
  field_le : Real.exp (logDegreeRootDiscr F) ≤ X
namespace BoundsDegreeDiscr
variable {X : ℝ} (h : BoundsDegreeDiscr F X)
include h
theorem mono {Y : ℝ} (le : X ≤ Y) : BoundsDegreeDiscr F Y := ⟨h.field_le.trans le⟩
theorem hundred_mul_le : 100 * finrank ℚ F ≤ X := (hundred_mul_finrank_le_exp F).trans h.field_le
theorem hundred_le : 100 ≤ X := by
  grw [← h.hundred_mul_le, ← Nat.one_le_cast.2 finrank_pos, mul_one]
theorem two_le : 2 ≤ X := by linarith [h.hundred_le]
theorem one_le : 1 ≤ X := by linarith [h.hundred_le]
theorem two_mul_finrank_le : 2 * finrank ℚ F ≤ X := by linarith [h.hundred_mul_le, h.one_le]
theorem finrank_le : finrank ℚ F ≤ X := by linarith [h.two_mul_finrank_le, h.one_le]
theorem add_one_le_pow (j : ℕ) : j + 1 ≤ X ^ j := by
  grw [← h.two_le]
  exact_mod_cast j.lt_two_pow_self
end BoundsDegreeDiscr
variable (F) in
abbrev IntegerVarPolynomial : Type := MvPolynomial (𝓞 F) F
instance : Algebra (𝓞 F) (IntegerVarPolynomial F) := AddMonoidAlgebra.algebra
namespace IntegerVarPolynomial
variable {A : Type} [CommRing A] [Algebra A F] {S S' : Finset (𝓞 F)} {Y Y' : ℝ} {j k k' : ℕ}
  {P Q : IntegerVarPolynomial F} {m : 𝓞 F →₀ ℕ} {x : 𝓞 F}
section
omit [NumberField F]
section
variable {B : Type} [CommRing B] [Algebra (𝓞 F) B]
def value : MvPolynomial (𝓞 F) B →ₐ[B] B := aeval (algebraMap (𝓞 F) B)
@[simp] theorem value_X (x : 𝓞 F) : value (X x : MvPolynomial (𝓞 F) B) = algebraMap _ B x :=
  aeval_X ..
@[simp] theorem value_C (z : B) : value (C z : MvPolynomial (𝓞 F) B) = z := aeval_C ..
abbrev vanishingIdealAt : Ideal (MvPolynomial (𝓞 F) B) := RingHom.ker value
end
def conjValue (σ τ : F →+* ℂ) : IntegerVarPolynomial F →+* ℂ := eval₂Hom τ fun x => σ x
theorem conjValue_self (σ : F →+* ℂ) (P : IntegerVarPolynomial F) : conjValue σ σ P = σ (value P) :=
  (eval₂_comp σ _ P).symm
theorem smul_def (x : 𝓞 F) (P : IntegerVarPolynomial F) :
    x • P = C (x : F) * P := Algebra.smul_def x P
open Classical in
def exponents (S : Finset (𝓞 F)) (k : ℕ) : Finset (𝓞 F →₀ ℕ) :=
  k • insert 0 (S.image (Finsupp.single · 1))
theorem exponents_induction {p : ℕ → (𝓞 F →₀ ℕ) → Prop} (hm : m ∈ exponents S k) (one : p 0 0)
    (succ : ∀ k m, p k m → p (k + 1) m)
    (mul_X : ∀ k, ∀ m ∈ exponents S k, ∀ x ∈ S, p k m → p (k + 1) (m + .single x 1)) : p k m := by
  classical
  induction k generalizing m with
  | zero => rwa [Finset.mem_zero.1 hm]
  | succ k ih =>
    obtain ⟨m, lower, e, he, rfl⟩ := Finset.mem_add.1 hm
    obtain rfl | ⟨x, hx, rfl⟩ : e = 0 ∨ ∃ x ∈ S, .single x 1 = e := by simpa using he
    · simpa using succ k m (ih lower)
    · exact mul_X k m lower x hx (ih lower)
variable (A) in
def ofDegreeLE (S : Finset (𝓞 F)) (k : ℕ) : Submodule A (IntegerVarPolynomial F) :=
  .span A ((monomial · 1) '' exponents S k)
theorem monomial_mem_ofDegreeLE (hm : m ∈ exponents S k) : monomial m 1 ∈ ofDegreeLE A S k :=
  Submodule.subset_span ⟨m, hm, rfl⟩
theorem mem_ofDegreeLE : P ∈ ofDegreeLE A S k ↔
    P.support ⊆ exponents S k ∧ ∀ m, ∃ z : A, algebraMap A F z = P.coeff m := by
  refine ⟨fun hP => ?_, fun ⟨subset, coeff_mem⟩ => ?_⟩
  ·
    have support : P ∈ restrictSupport F (exponents S k) := by
      rw [restrictSupport_eq_span]
      exact Submodule.span_subset_span A F _ hP
    have coeffs : ofDegreeLE A S k ≤ coeffsIn _ 1 := Submodule.span_le.2 <|
      Set.image_subset_iff.2 fun _ _ => monomial_mem_coeffsIn.2 (Submodule.one_le.1 le_rfl)
    exact ⟨support, fun m => Submodule.mem_one.1 (coeffs hP m)⟩
  · choose z hz using coeff_mem
    rw [P.as_sum]
    refine sum_mem fun m hm => ?_
    rw [← hz, Algebra.algebraMap_eq_smul_one, ← smul_monomial]
    exact Submodule.smul_mem _ (z m) (monomial_mem_ofDegreeLE (subset hm))
theorem ofDegreeLE_mono (hP : P ∈ ofDegreeLE A S k) (hk : k ≤ k' := by omega)
    (hS : S ⊆ S' := by rfl) : P ∈ ofDegreeLE A S' k' := by
  classical
  exact Submodule.span_mono (Set.image_mono <|
    coe_subset.2 (nsmul_subset_nsmul (by gcongr) (mem_insert_self 0 _) hk)) hP
theorem mem_ofDegreeLE_of_tower (B : Type) [CommRing B] [Algebra A B] [Algebra B F]
    [IsScalarTower A B F] (hP : P ∈ ofDegreeLE A S k) : P ∈ ofDegreeLE B S k :=
  Submodule.span_subset_span A B _ hP
theorem ofDegreeLE_add : ofDegreeLE A S (j + k) = ofDegreeLE A S j * ofDegreeLE A S k := by
  classical
  simp only [ofDegreeLE, Submodule.span_mul_span, exponents, add_nsmul, Finset.coe_add]
  exact congrArg _ (Set.image_image2_distrib (by simp))
instance : SetLike.GradedMonoid (ofDegreeLE A S) where
  one_mem := monomial_mem_ofDegreeLE Finset.zero_mem_zero
  mul_mem _ _ _ _ hP hQ := ofDegreeLE_add.ge (Submodule.mul_mem_mul hP hQ)
theorem C_mem_ofDegreeLE (z : A) : C (algebraMap A F z) ∈ ofDegreeLE A S k :=
  ofDegreeLE_mono (SetLike.algebraMap_mem_graded _ z)
theorem X_mem_ofDegreeLE (hx : x ∈ S) : X x ∈ ofDegreeLE A S 1 := by
  classical
  exact monomial_mem_ofDegreeLE (by simpa [exponents] using ⟨x, hx, rfl⟩)
theorem map_mem_of_mem_ofDegreeLE {B : Type} [CommRing B] [Algebra A B]
    (φ : IntegerVarPolynomial F →ₐ[A] B) {N : ℕ → Submodule A B} [SetLike.GradedMonoid N]
    (mono : Monotone N) (hφ : ∀ x ∈ S, φ (X x) ∈ N 1) (hP : P ∈ ofDegreeLE A S k) : φ P ∈ N k := by
  suffices ∀ m ∈ exponents S k, φ (monomial m 1) ∈ N k from
    (φ.toLinearMap.map_span_le _ _).2 (Set.forall_mem_image.2 this) (Submodule.mem_map_of_mem hP)
  refine fun m hm => exponents_induction (p := fun k m => φ (monomial m 1) ∈ N k)
    hm ?one (fun k m => ?succ) fun k m _ x hx ih => ?mul_X
  case one => simpa using SetLike.one_mem_graded N
  case succ => apply mono k.le_succ
  case mul_X => simpa [monomial_add_single] using SetLike.mul_mem_graded ih (hφ x hx)
theorem value_mem (hP : P ∈ ofDegreeLE A S k) {R : Subalgebra A F} (hS : ∀ x ∈ S, ↑x ∈ R) :
    value P ∈ R :=
  have : SetLike.GradedMonoid fun _ : ℕ => R.toSubmodule :=
    { one_mem := R.one_mem, mul_mem _ _ _ _ := R.mul_mem }
  map_mem_of_mem_ofDegreeLE (value.restrictScalars A) (N := fun _ => R.toSubmodule) monotone_const
    (by simpa) hP
theorem exists_coe_eq_value [Algebra A (𝓞 F)] [IsScalarTower A (𝓞 F) F]
    (hP : P ∈ ofDegreeLE A S k) : ∃ x : 𝓞 F, x = value P :=
  value_mem hP (R := (IsScalarTower.toAlgHom A (𝓞 F) F).range) (by simp)
end
instance : Module.Finite ℚ (ofDegreeLE ℚ S k) := .span_of_finite _ (Set.toFinite _)
theorem finrank_ofDegreeLE_le : finrank ℚ (ofDegreeLE ℚ S k) ≤ (#S + 1) ^ k := by
  classical
  grw [ofDegreeLE, ← coe_image, ← Set.finrank, finrank_span_finset_le_card, card_image_le,
    exponents, card_nsmul_le, card_insert_le, card_image_le]
def houseNorm : RingSeminorm (IntegerVarPolynomial F) :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant F fun x : 𝓞 F ↦ ‖(x : F)‖₊
theorem houseNorm_apply (P : IntegerVarPolynomial F) :
    houseNorm P = ∑ m ∈ P.support, house (P.coeff m) * m.prod fun x (e : ℕ) ↦ house (x : F) ^ e :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant_apply ..
theorem houseNorm_monomial (m : 𝓞 F →₀ ℕ) (z : F) :
    houseNorm (monomial m z) = house z * m.prod fun x (e : ℕ) ↦ house (x : F) ^ e :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant_monomial ..
theorem houseNorm_C (z : F) : houseNorm (C z) = house z := by
  simpa using houseNorm_monomial 0 z
theorem houseNorm_smul_le (z : A) (P : IntegerVarPolynomial F) :
    houseNorm (z • P) ≤ house (algebraMap A F z) * houseNorm P := by
  grw [Algebra.smul_def, map_mul_le_mul, MvPolynomial.algebraMap_apply, houseNorm_C]
theorem norm_conjValue_le (σ τ : F →+* ℂ) (P : IntegerVarPolynomial F) :
    ‖conjValue σ τ P‖ ≤ houseNorm P := by
  rw [conjValue, coe_eval₂Hom, eval₂_eq, houseNorm_apply]
  refine norm_sum_le_of_le _ fun m _ => norm_mul_le_of_le (norm_embedding_le_house ..) ?_
  simp only [norm_prod, norm_pow, Finsupp.prod]
  gcongr
  exact norm_embedding_le_house ..
variable (A) in
structure IsShort (S : Finset (𝓞 F)) (Y : ℝ) (k : ℕ) (P : IntegerVarPolynomial F) : Prop where
  mem : P ∈ ofDegreeLE A S k
  norm_le : houseNorm P ≤ Y ^ k
theorem isShort_C {z : A} (hz : house (algebraMap A F z) ≤ Y ^ k) :
    IsShort A S Y k (C (algebraMap A F z)) :=
  ⟨C_mem_ofDegreeLE z, (houseNorm_C _).trans_le hz⟩
theorem isShort_one : IsShort A S Y 0 1 := by
  simpa using isShort_C (F := F) (z := (1 : A)) (k := 0) (by simp [house])
theorem isShort_X (hx : x ∈ S) (house_le : house (x : F) ≤ Y) : IsShort A S Y 1 (X x) :=
  ⟨X_mem_ofDegreeLE hx, by simpa [X, houseNorm_monomial, house] using house_le⟩
namespace IsShort
theorem mono (h : IsShort A S Y k P) (hY : 1 ≤ Y) (hk : k ≤ k' := by omega) (hS : S ⊆ S' := by rfl)
    (le : Y ≤ Y' := by rfl) : IsShort A S' Y' k' P :=
  ⟨ofDegreeLE_mono h.mem hk hS, by grw [h.norm_le, pow_le_pow_right₀ hY hk, le]⟩
theorem pow_nonneg (h : IsShort A S Y k P) : 0 ≤ Y ^ k := (apply_nonneg ..).trans h.norm_le
theorem mul (h : IsShort A S Y k P) (h' : IsShort A S Y k' Q) : IsShort A S Y (k + k') (P * Q) :=
  have := h.pow_nonneg
  ⟨SetLike.mul_mem_graded h.mem h'.mem, by grw [map_mul_le_mul, h.norm_le, h'.norm_le, pow_add]⟩
theorem smul (h : IsShort A S Y k P) {z : A} (hz : house (algebraMap A F z) ≤ Y ^ j) :
    IsShort A S Y (j + k) (z • P) := by
  simpa [Algebra.smul_def] using (isShort_C hz).mul h
theorem sum {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F} (hY : 1 ≤ Y)
    (card_le : #I ≤ Y ^ j)
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) : IsShort A S Y (j + k) (∑ i ∈ I, p i) where
  mem := ofDegreeLE_mono (sum_mem fun i hi => (h i hi).mem)
  norm_le := by
    grw [map_sum_le_sum, sum_le_card_nsmul _ _ _ fun i hi => (h i hi).norm_le, nsmul_eq_mul,
      card_le, pow_add]
theorem sub (hY : 2 ≤ Y) (h : IsShort A S Y j P) (h' : IsShort A S Y k Q)
    (lt : max j k < k' := by omega) : IsShort A S Y k' (P - Q) :=
  ⟨sub_mem (ofDegreeLE_mono h.mem) (ofDegreeLE_mono h'.mem),
    by grw [map_sub_le_add, h.norm_le, h'.norm_le, pow_add_pow_le_pow hY lt]⟩
theorem prod {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F}
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) :
    IsShort A S Y (#I * k) (∏ i ∈ I, p i) := by
  induction I using Finset.cons_induction with
  | empty => simpa using isShort_one
  | cons i I hi ih =>
    rw [forall_mem_cons] at h
    simpa [add_mul, add_comm] using h.1.mul (ih h.2)
theorem pow (h : IsShort A S Y k P) (j : ℕ) : IsShort A S Y (j * k) (P ^ j) := by
  simpa using prod (I := range j) fun _ _ => h
theorem house_value_le (h : IsShort A S Y k P) : house (value P) ≤ Y ^ k :=
  house_le_iff_forall_embedding.2 fun σ => by grw [← conjValue_self, norm_conjValue_le, h.norm_le]
end IsShort
theorem isShort_map_monomial (hY : 1 ≤ Y) {φ : IntegerVarPolynomial F →ₐ[F] IntegerVarPolynomial F}
    (hφ : ∀ x ∈ S, IsShort A S Y j (φ (X x))) (hm : m ∈ exponents S k) :
    IsShort A S Y (k * j) (φ (monomial m 1)) := by
  refine exponents_induction (p := fun k m => IsShort A S Y (k * j) (φ (monomial m 1)))
    hm ?one (fun k m ih => ?succ) fun k m _ x hx ih => ?mul_X
  case one => simpa using isShort_one
  case succ => exact ih.mono hY (by grind)
  case mul_X => simpa [monomial_add_single, add_one_mul] using ih.mul (hφ x hx)
theorem isShort_monomial (hY : 1 ≤ Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y) (hm : m ∈ exponents S k) :
    IsShort A S Y k (monomial m 1) := by
  simpa using isShort_map_monomial hY (φ := .id F _) (fun x hx => isShort_X hx (hS x hx)) hm
theorem isShort_sum_zsmul (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F}
    (hp : ∀ i, IsShort A S Y k (p i)) {c : _ → ℤ} (hc : ∀ i, |(c i : ℝ)| ≤ Y ^ j) :
    IsShort A S Y (1 + (j + k)) (∑ i, c i • p i) :=
  .sum h.one_le (by simpa using h.two_mul_finrank_le) fun i _ =>
    Int.cast_smul_eq_zsmul A (c i) (p i) ▸ (hp i).smul (by simpa using hc i)
theorem exists_value_sum_zsmul_eq_zero (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F} (hp : ∀ i, IsShort ℤ S Y k (p i)) :
    ∃ c : _ → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ Y ^ (k + 3)) ∧ value (∑ i, c i • p i) = 0 := by
  obtain ⟨b, hb⟩ := exists_basis_house_le F
  choose a ha using fun i => exists_coe_eq_value (hp i).mem
  let A (j i) := Algebra.trace ℤ (𝓞 F) (a i * ⟨b j, (hb j).1⟩)
  have cast_A (j i) : A j i = Algebra.trace ℚ F (value (p i) * b j) :=
    ha i ▸ Algebra.coe_trace_int _
  have one_le := h.one_le
  have A_le (j i) : |(A j i : ℝ)| ≤ Y ^ (k + 2) := by
    have nonneg := house_nonneg (b j)
    grw [← Rat.cast_intCast, cast_A, abs_trace_le_finrank_mul_house, house_mul_le,
      (hp i).house_value_le, (hb j).2, h.field_le, h.finrank_le, ← pow_succ, ← pow_succ']
  have := Fin.pos_iff_nonempty.1 (mul_pos two_pos (finrank_pos (R := ℚ) (M := F)))
  obtain ⟨c, ne, zero, c_le⟩ := Int.exists_dotProduct_eq_zero_norm_le (by simp) (one_le_pow₀ one_le)
    fun j => (pi_norm_le_iff_of_nonempty (A j)).2 (A_le j)
  refine ⟨c, ne, fun i => (norm_le_pi_norm c i).trans ?_, b.traceDual.ext_elem fun j => ?_⟩
  · grw [c_le, pow_succ' Y (k + 2), ← h.two_mul_finrank_le]
    simp
  · simpa [dotProduct, cast_A, mul_comm, -zsmul_eq_mul, zsmul_eq_mul (_ : ℚ)] using
      (have eqStep1 := zero j; congr((($eqStep1) : ℚ)))
end IntegerVarPolynomial
end WittVanishing
end
end

-- Lib.NumberField.Presentation.Separation
section
open NumberField Module Finset MvPolynomial
noncomputable section
variable {F : Type} [Field F] [NumberField F]
namespace WittVanishing.IntegerVarPolynomial
variable {A : Type} [CommRing A] [Algebra A F] {S : Finset (𝓞 F)} {Y : ℝ} {j k n : ℕ}
  {P E : IntegerVarPolynomial F} (L : F →+ F)
omit [NumberField F] in
theorem map_mem_ofDegreeLE {B : Type} [CommRing B] [Algebra B F] (hP : P ∈ ofDegreeLE A S k)
    (mem : ∀ z : A, ∃ c, algebraMap B F c = L (algebraMap A F z)) :
    AddMonoidAlgebra.map L P ∈ ofDegreeLE B S k :=
  have ⟨subset, coeffs⟩ := mem_ofDegreeLE.1 hP
  mem_ofDegreeLE.2 ⟨(Finsupp.support_mapRange (hf := L.map_zero)).trans subset,
    fun m => (coeffs m).elim fun z hz => by simpa [← hz] using mem z⟩
theorem houseNorm_map_le {c : ℝ} (le : ∀ z, house (L z) ≤ c * house z)
    (P : IntegerVarPolynomial F) : houseNorm (AddMonoidAlgebra.map L P) ≤ c * houseNorm P := by
  have terms : AddMonoidAlgebra.map L P = ∑ m ∈ P.support, monomial m (L (P.coeff m)) := by
    classical
    ext
    simp +contextual [coeff_monomial]
  grw [terms, map_sum_le_sum, houseNorm_apply P, mul_sum]
  simp only [houseNorm_monomial, ← mul_assoc, Finsupp.prod]
  gcongr
  · exact prod_nonneg fun x _ => pow_nonneg (house_nonneg _) _
  · apply le
def trace : IntegerVarPolynomial F →ₗ[ℚ] IntegerVarPolynomial F := AddMonoidHom.toRatLinearMap <|
  .mk' (AddMonoidAlgebra.map (Algebra.linearMap ℚ F ∘ₗ Algebra.trace ℚ F).toAddMonoidHom)
    (AddMonoidAlgebra.map_add _)
@[simp] theorem coeff_trace (P : IntegerVarPolynomial F) (m) :
    (trace P).coeff m = Algebra.trace ℚ F (P.coeff m) := rfl
theorem trace_mem (hP : P ∈ ofDegreeLE A S k) : trace P ∈ ofDegreeLE ℚ S k :=
  map_mem_ofDegreeLE _ hP fun _ => ⟨_, rfl⟩
theorem trace_mem_ofDegreeLE_int (hP : P ∈ ofDegreeLE (𝓞 F) S k) : trace P ∈ ofDegreeLE ℤ S k :=
  map_mem_ofDegreeLE _ hP fun z => ⟨Algebra.trace ℤ _ z, by simp [← Algebra.coe_trace_int]⟩
theorem houseNorm_trace_le (P : IntegerVarPolynomial F) :
    houseNorm (trace P) ≤ finrank ℚ F * houseNorm P :=
  houseNorm_map_le _ (fun z => house_le_iff_forall_embedding.2 fun _ => by
    simpa using abs_trace_le_finrank_mul_house z) P
theorem IsShort.trace (h : IsShort (𝓞 F) S Y k P) (large : BoundsDegreeDiscr F Y) :
    IsShort ℤ S Y (k + 1) (trace P) :=
  have := large.one_le
  ⟨ofDegreeLE_mono (trace_mem_ofDegreeLE_int h.mem),
    by grw [houseNorm_trace_le, large.finrank_le, h.norm_le, pow_succ']⟩
theorem trace_mul (hP : P ∈ ofDegreeLE ℚ S k) (Q : IntegerVarPolynomial F) :
    trace (P * Q) = P * trace Q := by
  classical
  choose q hq using (mem_ofDegreeLE.1 hP).2
  ext m
  simp [coeff_mul, ← hq, ← Rat.smul_def]
def SeparatesConjugates (E : IntegerVarPolynomial F) : Prop :=
  Pairwise fun σ τ => conjValue σ τ E = 0
theorem SeparatesConjugates.trace_sub_mem_of_pow_dvd (h : SeparatesConjugates E)
    (dvd : E ^ n ∣ P) : trace P - P ∈ vanishingIdealAt ^ n := by
  classical
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have others : map σ (trace P - P) = ∑ τ ∈ univ.erase σ, map τ P := by
    ext
    simp [coeff_map, ratCast_trace_eq_sum]
  refine (map_mem_ker_eval_pow_iff σ.injective).1 ?_
  rw [others]
  refine sum_mem fun τ hτ => Ideal.mem_of_dvd _ (map_dvd (map τ) dvd) ?_
  rw [map_pow]
  exact Ideal.pow_mem_pow ((eval_map ..).trans (h (ne_of_mem_erase hτ).symm)) n
theorem SeparatesConjugates.value_trace_smul_pow (h : SeparatesConjugates E) (hn : 0 < n)
    (q : 𝓞 F) : value (trace (q • E ^ n)) = value (E ^ n) * q := by
  simpa [smul_def, sub_eq_zero, mul_comm] using
    Ideal.pow_le_self hn.ne' (h.trace_sub_mem_of_pow_dvd (dvd_smul_of_dvd q dvd_rfl))
theorem SeparatesConjugates.trace_hermite_interpolation (h : SeparatesConjugates E)
    (value_eq : value E = 1) {i : ℕ} (hP : P ∈ vanishingIdealAt ^ i) (hn : n = i + j) :
    trace (P * (1 - (1 - E ^ n) ^ j)) - P ∈ vanishingIdealAt ^ n := by
  set R := P * (1 - (1 - E ^ n) ^ j)
  have factor : E ^ n ∣ R := by
    simpa using (one_sub_dvd_one_sub_pow (1 - E ^ n) j).mul_left P
  have trace_error : trace R - R ∈ vanishingIdealAt ^ n := h.trace_sub_mem_of_pow_dvd factor
  have zero : 1 - E ^ n ∈ vanishingIdealAt := by simp [value_eq]
  have product_error : P - R ∈ vanishingIdealAt ^ n := by
    simpa [R, mul_sub, hn, pow_add] using Ideal.mul_mem_mul hP (Ideal.pow_mem_pow zero j)
  simpa using sub_mem trace_error product_error
open Classical in
theorem separatesConjugates_of_eq_ite (unit : ∀ σ τ, conjValue σ τ E = if σ = τ then 1 else 0) :
    SeparatesConjugates E ∧ value E = 1 := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  exact ⟨fun σ τ ne => by simp [unit, ne], σ.injective (by simp [← conjValue_self, unit])⟩
variable (F) in
theorem exists_separatesConjugates_mem_coeffsIn_inverseDifferent :
    ∃ E ∈ coeffsIn (𝓞 F) (inverseDifferent ℚ F), SeparatesConjugates E ∧ value E = 1 := by
  classical
  obtain ⟨β, mem, dual⟩ := exists_mem_inverseDifferent_sum_mul_eq_ite F ℂ
  let E : IntegerVarPolynomial F := ∑ i, C (β i) * X (RingOfIntegers.basis F i)
  have diagonal (σ τ : F →+* ℂ) : conjValue σ τ E = if σ = τ then 1 else 0 := by
    simpa [E, conjValue, mul_comm] using dual σ τ
  exact ⟨E, sum_mem fun i _ => by simp [mem], separatesConjugates_of_eq_ite diagonal⟩
end WittVanishing.IntegerVarPolynomial
end
end

-- Lib.NumberField.Place.Degree
section
open NumberField Module Real IsDedekindDomain
theorem NumberField.exists_abs_le_exp_mul {K : Type*} [Field K] [NumberField K] {f : Place K → ℝ}
    (pos : 0 < placeAverage f) (hf : f.HasFiniteSupport := by fun_prop) :
    ∃ n > (0 : ℕ), ∃ x ≠ (0 : K), ∀ v, v.abs x ≤ exp (n * f v) := by
  let T := Function.support fun v ↦ f (.finite v)
  obtain ⟨n, n_pos, large⟩ :
      ∃ n > (0 : ℕ), truncatedCount T + logDegreeRootDiscr K ≤ n * placeAverage f :=
    ((Filter.eventually_gt_atTop 0).and
      ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_ge_atTop _)).exists
  exact ⟨n, n_pos, exists_ne_zero_abs_le_of_truncatedCount_le (T := T)
    (Place.hasFiniteSupport_iff_comp_finite.1 hf)
    (by simp +contextual [T]) (by simpa using large)⟩
theorem isAlgebraic_of_forall_norm_le {z : ℂ} {R : ℝ} (le : ∀ φ : ℂ ≃+* ℂ, ‖φ z‖ ≤ R) :
    IsAlgebraic ℚ z := by
  by_contra transcendental
  obtain ⟨n, large⟩ := exists_nat_gt (R + ‖z‖)
  obtain ⟨φ, moves : φ z = z + n⟩ :=
    Transcendental.exists_algEquiv_apply_eq_add transcendental (isAlgebraic_natCast n)
  refine large.not_ge ?_
  calc (n : ℝ) = ‖φ z - z‖ := by simp [moves]
    _ ≤ R + ‖z‖ := norm_sub_le_of_le (le φ) le_rfl
section
namespace AbsoluteValue
end AbsoluteValue
open AbsoluteValue
variable {Ω : Type} [Field Ω] {w : AbsoluteValue Ω ℝ} {k : Type*} [Field k]
    [NumberField k] [Algebra k Ω]
theorem AbsoluteValue.arch_comp {K : Type*} [Field K] (φ : K →+* Ω) : (w.comp φ.injective).arch = w.arch := by
  unfold arch
  congr 1
  simp [isNonarchimedean_iff_forall_natCast_le_one]
@[simp] theorem AbsoluteValue.arch_place (σ : Ω →+* ℂ) : (place σ).arch = 1 := arch_eq_one (by simp [map_ofNat])
theorem AbsoluteValue.LiesOver.comp {v : Place k} (below : w.LiesOver v.abs) (g : Gal(Ω/k)) :
    (w.comp (g : Ω →+* Ω).injective).LiesOver v.abs :=
  ⟨ext fun x ↦ (congrArg w (g.commutes x)).trans (below.apply x)⟩
theorem AbsoluteValue.LiesOver.arch_eq {v : Place k} (below : w.LiesOver v.abs) : w.arch = v.arch :=
  (arch_comp (algebraMap k Ω)).symm.trans (congrArg arch below.under_eq)
inductive AbsoluteValue.IsPlace : AbsoluteValue Ω ℝ → Prop
  | infinite (σ : Ω →+* ℂ) : IsPlace (place σ)
  | finite {w : AbsoluteValue Ω ℝ} {p : ℕ} (padic : w.IsPadic p) : IsPlace w
variable (k) in
theorem AbsoluteValue.liesOver_place (σ : Ω →+* ℂ) :
    (place σ).LiesOver (Place.infinite (.mk (σ.comp (algebraMap k Ω)))).abs := ⟨rfl⟩
variable (k) in
theorem AbsoluteValue.IsPlace.exists_liesOver (hw : w.IsPlace) : ∃ v : Place k, w.LiesOver v.abs := by
  obtain σ | padic := hw
  · exact ⟨_, liesOver_place k σ⟩
  · exact (padic.exists_liesOver k).imp' _ fun _ ↦ And.right
theorem AbsoluteValue.IsPlace.exists_eq_place_or_finite (hw : w.IsPlace) {v : Place k}
    (below : w.LiesOver v.abs) :
    (∃ σ : Ω →+* ℂ, w = place σ ∧ v = .infinite (.mk (σ.comp (algebraMap k Ω)))) ∨
      ∃ l, v = .finite l := by
  obtain σ | padic := hw
  · exact .inl ⟨σ, rfl, below.unique (liesOver_place k σ)⟩
  · obtain ⟨l, -, below'⟩ := padic.exists_liesOver k
    exact .inr ⟨l, below.unique below'⟩
variable (Ω) in
theorem NumberField.Place.exists_isPlace [Nonempty (Ω →+* ℂ)] (v : Place k) :
    ∃ w : AbsoluteValue Ω ℝ, w.IsPlace ∧ w.LiesOver v.abs := by
  obtain ⟨_, φ, rfl⟩ | l := v
  ·
    obtain ⟨ι⟩ := ‹Nonempty (Ω →+* ℂ)›
    obtain ⟨σ, rfl⟩ : ∃ σ : ℂ ≃+* ℂ, σ.toRingHom.comp (ι.comp (algebraMap k Ω)) = φ :=
      Complex.surjective_comp _ φ
    exact ⟨_, .infinite (σ.toRingHom.comp ι), liesOver_place k _⟩
  ·
    obtain ⟨V, comap_eq⟩ := FunctionField.exists_valuation_comap_eq Ω l.realValuation
    have below : V.toAbsoluteValue.LiesOver (Place.finite l).abs :=
      ⟨ext fun x ↦ congr(($comap_eq x : ℝ))⟩
    exact ⟨_, .finite below.isPadic, below⟩
theorem AbsoluteValue.IsPlace.exists_algEquiv_apply_eq [Algebra.IsAlgebraic k Ω] [IsAlgClosed Ω]
    {w' : AbsoluteValue Ω ℝ} (hw : w.IsPlace) (hw' : w'.IsPlace) {v : Place k}
    (below : w.LiesOver v.abs) (below' : w'.LiesOver v.abs) :
    ∃ γ : Gal(Ω/k), ∀ a, w (γ a) = w' a := by
  obtain ⟨σ, rfl, rfl⟩ | ⟨l, rfl⟩ := hw.exists_eq_place_or_finite below
  ·
    obtain ⟨σ', rfl, same⟩ | ⟨_, ⟨⟩⟩ := hw'.exists_eq_place_or_finite below'
    have : IsAlgClosure k Ω := ⟨‹_›, ‹_›⟩
    obtain ⟨γ, conj⟩ : ∃ γ : Gal(Ω/k), γ • InfinitePlace.mk σ = .mk σ' :=
      InfinitePlace.exists_smul_eq_of_comap_eq (Place.infinite.inj same)
    exact ⟨γ.symm, fun a ↦ congr($conj a)⟩
  · obtain ⟨γ, conj⟩ := below'.isPadic.exists_algHom_apply_eq k below.isPadic
      fun a ↦ (below'.apply a).trans (below.apply a).symm
    exact ⟨.ofBijective γ (Algebra.IsAlgebraic.algHom_bijective γ), conj⟩
theorem NumberField.Place.isPlace_abs [NumberField Ω] : ∀ v : Place Ω, v.abs.IsPlace
  | .infinite v => v.mk_embedding ▸ .infinite v.embedding
  | .finite l => .finite (Place.isPadic_abs_finite l)
theorem AbsoluteValue.IsPlace.comp {K : Type} [Field K] (hw : w.IsPlace) (φ : K →+* Ω) :
    (w.comp φ.injective).IsPlace := by
  obtain σ | padic := hw
  · exact .infinite (σ.comp φ)
  · exact .finite (padic.comp φ)
noncomputable abbrev AbsoluteValue.arithmeticPlaces : PlaceSystem Ω (AbsoluteValue Ω ℝ) where
  IsPlace := IsPlace
  abs w := w
  infinity w := w.arch
  infinity_nonneg _ := Nat.cast_nonneg _
variable {F G : AbsoluteValue Ω ℝ → ℝ} {a b : ℝ}
theorem AbsoluteValue.degreeLE_mul_arch (a : ℝ) :
    arithmeticPlaces.DegreeLE (fun w : AbsoluteValue Ω ℝ ↦ a * w.arch) a := by
  simpa using arithmeticPlaces.degreeLE_log_add (1 : Ω) a
theorem AbsoluteValue.degreeLE_log (c : Ω) : arithmeticPlaces.DegreeLE (fun w ↦ log (w c)) 0 := by
  simpa using arithmeticPlaces.degreeLE_log_add c 0
theorem PlaceSystem.DegreeLE.comp {Ω' H : Type} [Field Ω'] [FunLike H Ω Ω']
    [RingHomClass H Ω Ω'] (hF : arithmeticPlaces.DegreeLE F a) (φ : H) :
    arithmeticPlaces.DegreeLE (fun w ↦ F (w.comp (φ : Ω →+* Ω').injective)) a := by
  intro b lt
  obtain ⟨c, ne, le⟩ := hF b lt
  refine ⟨φ c, by simpa, fun w (hw : w.IsPlace) ↦ ?_⟩
  simpa [arch_comp] using le _ (hw.comp (φ : Ω →+* Ω'))
section Average
variable [IsAlgClosed Ω]
theorem AbsoluteValue.degreeLE_placeAverage {f : Place k → ℝ}
    (le : ∀ v w, w.IsPlace → w.LiesOver v.abs → F w ≤ f v)
    (hf : f.HasFiniteSupport := by fun_prop) : arithmeticPlaces.DegreeLE F (placeAverage f) := by
  refine .of_forall_exists_log_le_mul fun b lt ↦ ?_
  have pos : 0 < placeAverage fun v ↦ b * v.arch - f v := by
    rw [placeAverage_sub (f := fun v : Place k ↦ b * v.arch) (Place.hasFiniteSupport_arch.mul_right (fun _ ↦ b)) hf]
    simpa
  obtain ⟨n, n_pos, x, ne, x_le : ∀ v, v.abs x ≤ exp (n * (b * v.arch - f v))⟩ :=
    exists_abs_le_exp_mul pos ((Place.hasFiniteSupport_arch.mul_right (fun _ ↦ b)).sub hf)
  refine ⟨n, n_pos, algebraMap k Ω x, fun w (hw : w.IsPlace) ↦ ?_⟩
  obtain ⟨v, below⟩ := hw.exists_liesOver k
  show log (w _) ≤ n * (b * w.arch - F w)
  grw [le v w hw below, below.apply, below.arch_eq, log_le_iff_le_exp (v.abs.pos ne), x_le]
theorem AbsoluteValue.degreeGE_placeAverage {f : Place k → ℝ}
    (le : ∀ v w, w.IsPlace → w.LiesOver v.abs → f v ≤ F w)
    (hf : f.HasFiniteSupport := by fun_prop) :
    arithmeticPlaces.DegreeGE F (placeAverage f) := by
  simpa using degreeLE_placeAverage (f := (-f ·)) fun v w hw below ↦
    neg_le_neg (le v w hw below)
theorem AbsoluteValue.hasDegree_placeAverage {f : Place k → ℝ} (eq : ∀ ⦃v w⦄, w.LiesOver v.abs → F w = f v)
    (hf : f.HasFiniteSupport := by fun_prop) :
    arithmeticPlaces.HasDegree F (placeAverage f) where
  upper := degreeLE_placeAverage fun _ _ _ below ↦ (eq below).le
  lower := degreeGE_placeAverage fun _ _ _ below ↦ (eq below).ge
variable (Ω) in
theorem AbsoluteValue.exists_hasDegree_placeAverage (f : Place k → ℝ)
    (hf : f.HasFiniteSupport := by fun_prop) : ∃ F : AbsoluteValue Ω ℝ → ℝ,
      arithmeticPlaces.HasDegree F (placeAverage f) ∧
        ∀ ⦃v w⦄, w.LiesOver v.abs → F w = f v :=
  let F (w : AbsoluteValue Ω ℝ) := Function.extend Place.abs f 0 (w.under k)
  have eq ⦃v : Place k⦄ ⦃w : AbsoluteValue Ω ℝ⦄ (below : w.LiesOver v.abs) : F w = f v :=
    (congrArg _ below.under_eq).trans (Place.abs_injective.extend_apply ..)
  ⟨F, hasDegree_placeAverage eq, eq⟩
variable [CharZero Ω]
theorem AbsoluteValue.hasDegree_log_iSup {κ : Type} [Finite κ] {x : κ → Ω}
    (algebraic : ∀ i j, IsIntegral ℚ (x i / x j)) :
    arithmeticPlaces.HasDegree (fun w ↦ log (⨆ i, w (x i))) (absLogHeight x) := by
  obtain ⟨L, _, c, hc, y, rfl⟩ := exists_numberField_eq_mul_coe algebraic
  have average : arithmeticPlaces.HasDegree
      (fun w : AbsoluteValue Ω ℝ ↦ log (⨆ i, w (y i))) (absLogHeight y) := by
    rw [absLogHeight_eq_placeAverage]
    exact hasDegree_placeAverage (fun v w below ↦
      congrArg log (iSup_congr fun i ↦ below.apply (y i))) (Place.hasFiniteSupport_log_iSup_abs y)
  rw [absLogHeight_const_mul _ hc, absLogHeight_coe]
  obtain rfl | ne := eq_or_ne y 0
  · simpa using average
  · exact ((PlaceSystem.hasDegree_log _ c).add average).congr
      (log_iSup_mul · hc (by simpa [funext_iff] using ne)) (by simp)
theorem AbsoluteValue.hasDegree_posLog {a : Ω} (ha : IsAlgebraic ℚ a) :
    arithmeticPlaces.HasDegree (fun w ↦ log⁺ (w a)) (absLogHeight₁ a) := by
  obtain ⟨L, _, y, eq⟩ := exists_numberField_map_eq_of_isIntegral fun _ : Unit ↦ ha.isIntegral
  rw [congrFun eq (), absLogHeight₁_coe, absLogHeight₁_eq_placeAverage]
  exact hasDegree_placeAverage (fun v w below ↦ congrArg log⁺ (below.apply _))
    (Place.hasFiniteSupport_log_abs (y ())).posLog
theorem AbsoluteValue.degreeLE_abs_log {a : Ω} (ha : IsAlgebraic ℚ a) :
    arithmeticPlaces.DegreeLE (fun w ↦ |log (w a)|) (2 * absLogHeight₁ a) := by
  simpa [abs_log_eq_posLog_add_posLog_inv, two_mul] using
    ((hasDegree_posLog ha).add (hasDegree_posLog ha.inv)).upper
theorem AbsoluteValue.degreeLE_abs_log_natCast (N : ℕ) :
    arithmeticPlaces.DegreeLE (fun w : AbsoluteValue Ω ℝ ↦ |log (w N)|) (2 * log N) :=
  absLogHeight₁_natCast (K := Ω) N ▸ degreeLE_abs_log (isAlgebraic_natCast N)
end Average
end
namespace PlaceSystem.DegreeLE
open AbsoluteValue MulAction MulSemiringAction
variable {a b : ℝ}
section Orbit
variable {w : AbsoluteValue ℂ ℝ} {F : AbsoluteValue ℂ ℝ → ℝ} (k : Type*) [Field k] [NumberField k]
  [Algebra k ℂ] (hF : arithmeticPlaces.DegreeLE F a) (Γ : Type) [Group Γ] [MulSemiringAction Γ ℂ]
  [Algebra.IsInvariant k ℂ Γ]
include hF
theorem exists_isAlgebraic_le_log_add (lt : a < b) {t₀ : ℝ}
    (lower : ∀ σ : ℂ ≃+* ℂ, t₀ ≤ F (place (σ : ℂ →+* ℂ))) :
    ∃ c ≠ 0, IsAlgebraic ℚ c ∧ ∀ w, w.IsPlace → F w ≤ log (w c) + b * w.arch := by
  obtain ⟨c, ne, F_le⟩ := hF b lt
  have bounded (σ : ℂ ≃+* ℂ) : ‖σ c⁻¹‖ ≤ exp (b - t₀) :=
    le_exp_of_log_le (by simpa [le_sub_iff_add_le] using (lower σ).trans (F_le _ (.infinite _)))
  exact ⟨c, ne, IsAlgebraic.inv_iff.1 (isAlgebraic_of_forall_norm_le bounded), F_le⟩
variable (nonneg : 0 ≤ F)
include nonneg
variable {k} in
theorem placeAverage_le {f : Place k → ℝ} (le : ∀ v, 0 < f v →
    ∃ w : AbsoluteValue ℂ ℝ, w.IsPlace ∧ w.LiesOver v.abs ∧
      ∀ g : Γ, f v ≤ F (w.comp (toRingHom Γ ℂ g).injective))
    (hf : f.HasFiniteSupport := by fun_prop) : placeAverage f ≤ a := by
  replace le (v) : ∃ w : AbsoluteValue ℂ ℝ, w.IsPlace ∧ w.LiesOver v.abs ∧
      ∀ g : Γ, f v ≤ F (w.comp (toRingHom Γ ℂ g).injective) := by
    refine (lt_or_ge 0 (f v)).elim (le v) fun nonpos ↦ ?_
    obtain ⟨w, hw, below⟩ := v.exists_isPlace ℂ
    exact ⟨w, hw, below, fun _ ↦ nonpos.trans (nonneg _)⟩
  refine le_of_forall_gt_imp_ge_of_dense fun b lt ↦ ?_
  obtain ⟨c, ne, algebraic, F_le⟩ := hF.exists_isAlgebraic_le_log_add lt fun _ ↦ nonneg _
  have := (algebraic.finite_orbit Γ).fintype
  have := (nonempty_orbit (M := Γ) c).to_subtype
  let n := Fintype.card (orbit Γ c)
  have fixed (γ : Γ) : γ • ∏ y : orbit Γ c, y.1 = ∏ y : orbit Γ c, y.1 :=
    Finset.smul_prod'.trans (Equiv.prod_comp (toPerm γ) Subtype.val)
  obtain ⟨x, x_eq⟩ := Algebra.IsInvariant.isInvariant (A := k) _ fixed
  suffices ∀ v, f v ≤ (n : ℝ)⁻¹ * log (v.abs x) + b * v.arch by
    have h1 : Function.HasFiniteSupport (fun v : Place k ↦ (n : ℝ)⁻¹ * log (v.abs x)) := (Place.hasFiniteSupport_log_abs x).mul_right (fun _ ↦ (n : ℝ)⁻¹)
    have h2 : Function.HasFiniteSupport (fun v : Place k ↦ b * v.arch) := (Place.hasFiniteSupport_arch (K := k)).mul_right (fun _ ↦ b)
    grw [placeAverage_mono this hf (h1.add h2), placeAverage_add h1 h2]
    simp
  intro v
  obtain ⟨w, hw, below, f_le⟩ := le v
  have member (y : orbit Γ c) : w y ≠ 0 ∧ f v - b * v.arch ≤ log (w y) := by
    obtain ⟨_, g, rfl⟩ := y
    simpa [smul_eq_zero_iff_eq, ne, arch_comp, below.arch_eq] using
      (f_le g).trans (F_le _ (hw.comp _))
  rw [← sub_le_iff_le_add, le_inv_mul_iff₀ (by positivity), ← nsmul_eq_mul]
  calc n • (f v - b * v.arch) ≤ ∑ y : orbit Γ c, log (w y) :=
        Finset.card_nsmul_le_sum _ _ _ fun y _ ↦ (member y).2
    _ = log (v.abs x) := by
        rw [← below.apply x, x_eq, w.map_prod, log_prod fun y _ ↦ (member y).1]
theorem liouville_inequality (hw : w.IsPlace) {t : ℝ}
    (le : ∀ g : Γ, t ≤ F (w.comp (toRingHom Γ ℂ g).injective)) : t ≤ finrank ℚ k * a := by
  classical
  obtain ⟨v, below⟩ := hw.exists_liesOver k
  let f : Place k → ℝ := Pi.single v (max t 0)
  have finite : f.HasFiniteSupport := (Set.finite_singleton v).subset Pi.support_single_subset
  have average : placeAverage f ≤ a := hF.placeAverage_le Γ nonneg fun u pos ↦ by
    obtain rfl : u = v := by_contra fun ne ↦ by simp [f, ne] at pos
    exact ⟨w, hw, below, fun g ↦ by simpa [f] using ⟨le g, nonneg _⟩⟩
  have f_nonneg : 0 ≤ f := Pi.single_nonneg.2 (le_max_right ..)
  grw [← average, ← le_finrank_mul_placeAverage f_nonneg v]
  simp [f]
end Orbit
variable {Ω : Type} [Field Ω] [Nonempty (Ω →+* ℂ)]
instance : (arithmeticPlaces (Ω := Ω)).HasProductFormula where
  nonneg zero := by
    obtain ⟨ι⟩ := ‹Nonempty (Ω →+* ℂ)›
    simpa using (zero.comp ι).placeAverage_le Gal(ℂ/ℚ) le_rfl (f := fun _ : Place ℚ ↦ 0) (by simp)
variable [CharZero Ω] {F : AbsoluteValue Ω ℝ → ℝ} (hF : arithmeticPlaces.DegreeLE F a) {κ : Type}
  {y : κ → Ω} (le : ∀ w, w.IsPlace → ∀ i, w (y i) ≤ exp (F w))
include hF le
theorem isAlgebraic_div (i j : κ) : IsAlgebraic ℚ (y i / y j) := by
  obtain ⟨c, ne, F_le⟩ := hF _ (lt_add_one a)
  obtain ⟨ι⟩ := ‹Nonempty (Ω →+* ℂ)›
  have bounded (i) (σ : Ω →+* ℂ) : ‖σ (y i / c)‖ ≤ exp (a + 1) := by
    simpa [div_le_iff₀', exp_add, exp_log, ne] using
      (le _ (.infinite σ) i).trans (exp_le_exp.2 (F_le _ (.infinite σ)))
  have algebraic (i) : IsAlgebraic ℚ (y i / c) :=
    (isAlgebraic_algHom_iff ι.toRatAlgHom ι.injective).1
      (isAlgebraic_of_forall_norm_le fun σ ↦ bounded i (.comp σ ι))
  simpa [div_eq_mul_inv, mul_assoc, ne] using (algebraic i).mul (algebraic j).inv
theorem absLogHeight_le [IsAlgClosed Ω] [Finite κ] (ne : y ≠ 0) : absLogHeight y ≤ a := by
  refine (hasDegree_log_iSup fun i j ↦ (hF.isAlgebraic_div le i j).isIntegral).lower.le
    (hF.of_le fun w hw ↦ ?_)
  exact (log_le_iff_le_exp (w.iSup_apply_pos ne)).2 (Real.iSup_le (le w hw) (exp_nonneg _))
end PlaceSystem.DegreeLE
end

-- Lib.Elimination.Arithmetic.HeightBound
section
open Set Height NumberField MvPolynomial
section
namespace Size
end Size
open Size
variable {g : ℕ}
theorem Size.abs_le_of_mem_smallPolyValues {K : Type*} [Field K] (w : AbsoluteValue K ℝ) {S : Set K}
    {M : ℝ} (hM : 1 ≤ M) (hS : ∀ c ∈ S, w c ≤ M) {a : K} (ha : a ∈ smallPolyValues g S) :
    w a ≤ (2 ^ g : ℕ) ^ w.arch * M ^ g := by
  suffices ∀ {N d a}, IsSignedMonomialSum S N d a → w a ≤ N ^ w.arch * M ^ d from this ha
  intro N d a ha
  induction ha with
  | @intCast N d n hn =>
    calc w n ≤ n.natAbs ^ w.arch := by grw [← w.apply_natAbs_eq, w.natCast_le_pow_arch]
      _ ≤ N ^ w.arch * M ^ d := by grw [hn, ← one_le_pow₀ hM, mul_one]
  | add _ _ ih ih' => simpa using w.add_le_add_pow_mul ih ih'
  | mul_left hx _ ih => grw [map_mul, hS _ hx, ih, pow_succ', mul_left_comm]
open Real in
theorem Size.abs_le_exp_of_mem_smallPolyValues {K : Type*} [Field K] (w : AbsoluteValue K ℝ)
    {S : Set K} {m : ℝ} (hm : 0 ≤ m) (hS : ∀ c ∈ S, w c ≤ exp m)
    {a : K} (ha : a ∈ smallPolyValues g S) :
    w a ≤ exp (g * (m + w.arch)) := by
  grw [abs_le_of_mem_smallPolyValues w (one_le_exp hm) hS ha, exp_nat_mul, exp_add m,
    ← exp_one_pow, ← exp_one_gt_two]
  simp [mul_pow, mul_comm, ← pow_mul]
open Real in
theorem Size.affineAbsLogHeight_le_of_abs_le_exp {F κ : Type*} [Field F] [NumberField F] [Finite κ]
    {S : Set F} {u : κ → F} (hu : ∀ j, u j ∈ smallPolyValues g S) {B : ℝ} {m : Place F → ℝ}
    (cost : IsEffectiveOfDegreeLE B m) (le : ∀ w, ∀ c ∈ S, w.abs c ≤ exp (m w)) :
    affineAbsLogHeight u ≤ g * (B + 1) := by
  have bound : IsEffectiveOfDegreeLE (g * (B + 1)) fun w ↦ g * (m w + w.arch) :=
    (cost.add isEffectiveOfDegreeLE_arch).const_mul g.cast_nonneg
  have local_le (w : Place F) (j) : w.abs (u j) ≤ exp (g * (m w + w.arch)) :=
    abs_le_exp_of_mem_smallPolyValues w.abs (cost.nonneg w) (le w) (hu j)
  exact (affineAbsLogHeight_le_placeAverage bound.nonneg local_le bound.hasFiniteSupport).trans
    bound.placeAverage_le
section Algebraic
variable {K ι κ : Type*} [Field K] [Finite ι] {c : ι → K} {a : K}
theorem Size.affineAbsLogHeight_le_of_mem_smallPolyValues [NumberField K] [Finite κ] {u : κ → K}
    (hu : ∀ j, u j ∈ smallPolyValues g (range c)) :
    affineAbsLogHeight u ≤ g * (affineAbsLogHeight c + 1) := by
  obtain ⟨m, cost, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le c
  exact affineAbsLogHeight_le_of_abs_le_exp hu cost fun w ↦ forall_mem_range.2 (abs_le w)
variable [CharZero K]
open IntermediateField in
theorem Size.absLogHeight₁_le_of_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g (range c))
    (hc : ∀ i, IsAlgebraic ℚ (c i) := by exact fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) :
    absLogHeight₁ a ≤ 2 * g * (affineAbsLogHeight c + 1) := by
  have algebraic : IsAlgebraic ℚ a :=
    isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (forall_mem_range.2 hc) ha
  obtain ⟨F, _, subset⟩ :
      ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ insert a (range c) ⊆ F :=
    ⟨_, finiteDimensional_adjoin (by simp [← isAlgebraic_iff_isIntegral, *]), subset_adjoin ..⟩
  lift a to F using subset (by simp)
  lift c to ι → F using fun i ↦ subset (by simp)
  replace ha : a ∈ smallPolyRoots g (range c) :=
    (map_mem_smallPolyRoots_iff (algebraMap F K).injective).1 (by rwa [← range_comp])
  rw [absLogHeight₁_coe, affineAbsLogHeight_coe]
  obtain ⟨P, ne, root, deg, coeff_mem⟩ := exists_polynomial_of_mem_smallPolyRoots ha
  have height_le :
      affineAbsLogHeight (fun i : Fin (g + 1) ↦ P.coeff i) ≤ g * (affineAbsLogHeight c + 1) :=
    affineAbsLogHeight_le_of_mem_smallPolyValues fun i ↦ coeff_mem i
  have log_le : Real.log g ≤ g * (affineAbsLogHeight c + 1) := by
    grw [Real.log_le_self (by positivity), ← affineAbsLogHeight_nonneg c, zero_add, mul_one]
  linarith [Polynomial.absLogHeight₁_le_of_isRoot ne root deg]
theorem Size.absLogHeight₁_le_card_mul_of_mem_smallPolyRoots [Algebra.IsAlgebraic ℚ K] {T : Finset K}
    (ha : a ∈ smallPolyRoots g (T : Set K)) {B : ℝ} (one_le : 1 ≤ B)
    (low : ∀ c ∈ T, absLogHeight₁ c ≤ B) : absLogHeight₁ a ≤ 2 * g * (T.card + 1) * B := by
  grw [absLogHeight₁_le_of_mem_smallPolyRoots (c := ((↑) : T → K)) (g := g) (by simpa using ha),
    affineAbsLogHeight_le_mul (Fintype.card_coe T).le fun c ↦ low c c.2, one_le, mul_assoc _ _ B, add_one_mul]
theorem GrowthScale.affineAbsLogHeight_add_one_le [Fintype κ] (σ : GrowthScale) {s : ℕ}
    {J : ℝ} (one_le : 1 ≤ J) {y : κ → K} (card : Fintype.card κ ≤ σ s)
    (height_le : ∀ l, absLogHeight₁ (y l) ≤ σ s * J) : affineAbsLogHeight y + 1 ≤ σ (s + 2) * J :=
  calc _ ≤ σ s * (σ s * J) + J := by grw [affineAbsLogHeight_le_mul card height_le, one_le]
    _ = (σ s * σ s + 1) * J := by ring
    _ ≤ _ := by
        gcongr
        exact mod_cast σ.add_le (σ.mul_self_le s) (σ.one_le _)
end Algebraic
end
end

-- Lib.NumberField.House.BallSize
section
open MvPolynomial NumberField Real Size IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : ℝ}
namespace Subring
variable {R : Subring (𝓞 F)}
open scoped NumberField.House in
theorem eval_mem_logHouseBall {σ : Type*} {Λ : ℝ} {P : MvPolynomial σ (𝓞 F)} {z : σ → 𝓞 F}
    (hP : P ∈ smallPolysOver g (R.logHouseBall Λ) σ) (hB : 0 ≤ B) (hΛ : Λ ≤ B)
    (hz : ∀ i, z i ∈ R.logHouseBall B) : eval z P ∈ R.logHouseBall (g * (B + 1)) := by
  have mem : eval z P ∈ smallPolyValues g (R.logHouseBall B) := smallPolyValues_mono le_rfl
    (Set.union_subset (R.logHouseBall_mono hΛ) (Set.range_subset_iff.2 hz))
    (eval_mem_smallPolyValues hP z)
  refine ⟨smallPolyValues_subset_subring (Set.sep_subset _ _) mem, ?_⟩
  calc ‖eval z P‖ ≤ (2 ^ g : ℕ) * exp B ^ g :=
        mem.seminorm_le_mul_pow (normRingSeminorm (𝓞 F)) (norm_one (α := 𝓞 F)).le
          (one_le_exp hB) fun _ ↦ And.right
    _ = (exp B * 2) ^ g := by simp [mul_pow, mul_comm]
    _ ≤ exp (g * (B + 1)) := by grw [exp_nat_mul, exp_add, exp_one_gt_two]
end Subring
namespace Size
variable {σ α : Type*} {Λ : ℝ}
theorem abs_le_of_mem_logHouseBall {R : Subring (𝓞 F)} {y : 𝓞 F} (hy : y ∈ R.logHouseBall Λ)
    (w : Place F) : w.abs (y : F) ≤ exp (w.arch * Λ) :=
  isIntegral_and_house_le_iff.1 ⟨y.isIntegral_coe, hy.2⟩ w
theorem absLogHeight₁_aeval_le_of_mem_smallPolysOver [Finite σ] {R : Subring (𝓞 F)} (hΛ : 0 ≤ Λ)
    {P : MvPolynomial σ (𝓞 F)} (hP : P ∈ smallPolysOver g (R.logHouseBall Λ) σ) (x : σ → F) :
    absLogHeight₁ (aeval x P) ≤ g * (affineAbsLogHeight x + (Λ + 1)) := by
  obtain ⟨m, cost, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le x
  let S := {a : F | ∀ w : Place F, w.abs a ≤ exp (m w + Λ * w.arch)}
  have mem : aeval x P ∈ smallPolyValues g S := by
    refine map_mem_smallPolyValues (aeval x) ?_ hP
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩) w
    · grw [← cost.nonneg w]
      simpa [mul_comm] using abs_le_of_mem_logHouseBall hc w
    · grw [← hΛ]
      simpa using abs_le w i
  have degree : IsEffectiveOfDegreeLE (affineAbsLogHeight x + Λ) fun w ↦ m w + Λ * w.arch := by
    simpa using! cost.add (isEffectiveOfDegreeLE_arch.const_mul hΛ)
  rw [← add_assoc, absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_le_of_abs_le_exp (fun _ ↦ mem) degree fun w a ha ↦ ha w
theorem exists_mul_mem_logHouseBall {x : α → F} [Finite α]
    (hB : absLogHeight x + logDegreeRootDiscr F ≤ B) :
    ∃ c ≠ (0 : F), ∀ i, c * x i ∈ algebraMap (𝓞 F) F '' Subring.logHouseBall ⊤ B := by
  obtain ⟨c, hc, abs_le⟩ :
      ∃ c ≠ (0 : F), ∀ i (w : Place F), w.abs (c * x i) ≤ exp (w.arch * B) := by
    simpa using exists_abs_pow_mul_le one_ne_zero Set.finite_empty (x := x) (by simp)
      (by simpa using hB)
  choose integral house_le using fun i ↦ isIntegral_and_house_le_iff.2 (abs_le i)
  exact ⟨c, hc, fun i ↦ ⟨⟨c * x i, integral i⟩, ⟨trivial, house_le i⟩, rfl⟩⟩
theorem exists_C_mul_mem_smallPolysOver [Fintype σ] {P : MvPolynomial σ F} {d : ℕ} {H : ℝ}
    (degree : P.totalDegree ≤ d) (coeff : ∀ a, absLogHeight₁ (P.coeff a) ≤ H)
    (hg : d * Fintype.card σ + (1 + d) ≤ g)
    (hB : (d + 1) ^ Fintype.card σ * H + logDegreeRootDiscr F ≤ B) :
    ∃ c ≠ (0 : F), C c * P ∈ smallPolysOver g
      (algebraMap (𝓞 F) F '' Subring.logHouseBall ⊤ B) σ := by
  have hH : 0 ≤ H := (absLogHeight₁_nonneg _).trans (coeff 0)
  have height_le : absLogHeight (fun a : P.support ↦ P.coeff a) ≤ (d + 1) ^ Fintype.card σ * H := by
    grw [absLogHeight_le_affineAbsLogHeight]
    exact mod_cast affineAbsLogHeight_le_mul
      (by simpa using card_support_le_pow_of_totalDegree_le degree) (coeff ·)
  obtain ⟨c, hc, coeff_mem⟩ := exists_mul_mem_logHouseBall (hB.trans' (by grw [height_le]))
  refine ⟨c, hc, ?_⟩
  rw [← smul_eq_C_mul]
  exact mem_smallPolysOver_of_totalDegree_le ((totalDegree_smul_le c P).trans degree)
    (fun a ha ↦ mem_smallPolyValues_self le_rfl (coeff_mem ⟨a, support_smul ha⟩)) hg
end Size
end

-- Lib.NumberField.Presentation.Bezoutian
section
open NumberField Module Finset MvPolynomial SetLike
open scoped Matrix
noncomputable section
namespace WittVanishing.IntegerVarPolynomial
variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {Y : ℝ} {k : ℕ}
variable (S) in
def centeredVar (x : S) : IntegerVarPolynomial F := X x.1 - C (x.1 : F)
variable (large : BoundsDegreeDiscr F Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y)
include large hS
theorem exists_differenceQuotients_monomial {m : 𝓞 F →₀ ℕ} (hm : m ∈ exponents S k) :
    ∃ h : S → IntegerVarPolynomial F, (∀ x, IsShort (𝓞 F) S Y (2 * k) (h x)) ∧
      monomial m 1 = C (value (monomial m (1 : F))) + h ⬝ᵥ centeredVar S := by
  classical
  refine exponents_induction (p := fun k m => ∃ h : S → IntegerVarPolynomial F,
      (∀ x, IsShort (𝓞 F) S Y (2 * k) (h x)) ∧
      monomial m 1 = C (value (monomial m (1 : F))) + h ⬝ᵥ centeredVar S)
    hm ?one (fun k m ⟨h, short, eq⟩ => ?succ)
    fun k m lower x hx ⟨h, short, eq⟩ => ?mul_X
  case one => exact ⟨0, fun _ => ⟨zero_mem _, by simp⟩, by simp⟩
  case succ => exact ⟨h, fun y => (short y).mono large.one_le, eq⟩
  have hM : IsShort (𝓞 F) S Y k (monomial m 1) := isShort_monomial large.one_le hS lower
  rw [monomial_add_single, pow_one]
  generalize (monomial m 1 : IntegerVarPolynomial F) = M at eq hM ⊢
  have first (y : S) : IsShort (𝓞 F) S Y k (Pi.single (M := fun _ => _) ⟨x, hx⟩ M y) := by
    rw [Pi.single_apply]
    split_ifs
    · exact hM
    · exact ⟨zero_mem _, by simpa using hM.pow_nonneg⟩
  have second (y) : IsShort (𝓞 F) S Y (1 + 2 * k) ((-x) • h y) :=
    (short y).smul (by simpa [house] using hS x hx)
  refine ⟨Pi.single ⟨x, hx⟩ M - (-x) • h,
    fun y => (first y).sub large.two_le (second y), ?_⟩
  simp [smul_dotProduct, smul_def, centeredVar]
  linear_combination C (x : F) * eq
variable (rational : ∀ P ∈ ofDegreeLE F S 1, ∃ p ∈ ofDegreeLE ℚ S k, p - P ∈ vanishingIdealAt ^ 2)
include rational
theorem span_gradient_eq_top : Submodule.span F ((value ∘ ·) '' {h : S → IntegerVarPolynomial F |
    (∀ x, IsShort (𝓞 F) S Y (3 * k + 4) (h x)) ∧ ∀ σ τ, conjValue σ τ
    (h ⬝ᵥ centeredVar S) = 0}) = ⊤ := by
  classical
  by_contra ne
  obtain ⟨φ, hφ, kills⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top ne)
  let D := mkDerivation F fun x : 𝓞 F =>
    (C (φ fun y => if x = y then 1 else 0) : IntegerVarPolynomial F)
  let Φ : IntegerVarPolynomial F →ₗ[ℚ] F × F :=
    (value.toLinearMap.prod (value.toLinearMap ∘ₗ D.toLinearMap)).restrictScalars ℚ
  have Φ_apply (z : F) (h : S → IntegerVarPolynomial F) :
      Φ (C z + h ⬝ᵥ centeredVar S) = (z, φ (value ∘ h)) := by
    simp [Φ, D, dotProduct, centeredVar, mkDerivation_X, φ.pi_apply_eq_sum_univ (value ∘ h)]
  have onto : (ofDegreeLE ℚ S k).map Φ = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun ⟨z, y⟩ => ?_
    obtain ⟨v, rfl⟩ := φ.surjective hφ y
    let P : IntegerVarPolynomial F := C z + (C ∘ v) ⬝ᵥ centeredVar S
    have linear : P ∈ ofDegreeLE F S (0 + 1) := add_mem (C_mem_ofDegreeLE z) <| sum_mem fun x _ =>
      mul_mem_graded (C_mem_ofDegreeLE _) (sub_mem (X_mem_ofDegreeLE x.2) (C_mem_ofDegreeLE _))
    obtain ⟨p, hp, near⟩ := rational P linear
    have same : Φ (p - P) = 0 := Submodule.mul_induction_on ((sq vanishingIdealAt).le near)
      (by simp +contextual [Φ]) (by simp +contextual)
    exact ⟨p, hp, by simpa [sub_eq_zero, P, Φ_apply, Function.comp_def, -map_add] using same⟩
  rw [ofDegreeLE, Submodule.map_span, Set.image_image] at onto
  obtain ⟨e, mem⟩ := (finBasisOfFinrankEq (n := 2 * finrank ℚ F) _ _
    (by simp [two_mul])).exists_forall_mem_of_span_eq_top onto
  choose m hm basis using mem
  obtain ⟨c, ne_zero, c_le, relation⟩ :=
    exists_value_sum_zsmul_eq_zero large fun i => isShort_monomial large.one_le hS (hm i)
  choose q q_short q_eq using fun i => exists_differenceQuotients_monomial large hS (hm i)
  set f : IntegerVarPolynomial F := ∑ i, c i • monomial (m i) 1
  let h := ∑ i, c i • q i
  have f_eq : f = C (value f) + h ⬝ᵥ centeredVar S := by
    simp only [f, h, map_sum, map_zsmul, sum_dotProduct, smul_dotProduct, ← sum_add_distrib,
      ← smul_add, ← q_eq]
  have short (x : S) : IsShort (𝓞 F) S Y (3 * k + 4) (h x) := by
    simpa [h] using (isShort_sum_zsmul large (q_short · x) c_le).mono large.one_le
  have vanishes (σ τ) : conjValue σ τ (h ⬝ᵥ centeredVar S) = 0 :=
    calc _ = conjValue σ τ f := by rw [f_eq, relation, C_0, zero_add]
      _ = conjValue σ σ f := by simp [f, conjValue, eval₂Hom_monomial, -coe_eval₂Hom]
      _ = 0 := by rw [conjValue_self, relation, map_zero]
  have image_eq : Φ f = 0 := by
    rw [f_eq, Φ_apply, relation, kills (Submodule.subset_span ⟨h, ⟨short, vanishes⟩, rfl⟩)]
    rfl
  have combination : ∑ i, c i • e i = 0 := by
    simpa only [← basis, f, map_sum, map_zsmul] using image_eq
  exact ne_zero (funext <|
    Fintype.linearIndependent_iff.1 (e.linearIndependent.restrict_scalars' ℤ) c combination)
theorem exists_bezoutian :
    ∃ Γ, IsShort (𝓞 F) S Y (#S * (3 * k + 4 + #S)) Γ ∧ SeparatesConjugates Γ ∧ value Γ ≠ 0 := by
  classical
  obtain ⟨h, det_ne⟩ := Matrix.exists_det_ne_zero_of_span_eq_top
    (Set.image_eq_range _ _ ▸ span_gradient_eq_top large hS rational)
  let H : Matrix S S (IntegerVarPolynomial F) := .of fun i => (h i).1
  have short (i x) : IsShort (𝓞 F) S Y (3 * k + 4) (H i x) := (h i).2.1 x
  have vanishes (i σ τ) : conjValue σ τ (H i ⬝ᵥ centeredVar S) = 0 := (h i).2.2 σ τ
  have jacobian : value H.det ≠ 0 := by rwa [AlgHom.map_det]
  have term_short (π : Equiv.Perm S) :
      IsShort (𝓞 F) S Y (0 + #(univ) * (3 * k + 4)) (((π.sign : ℤ) : 𝓞 F) • ∏ i, H (π i) i) :=
    (IsShort.prod fun i _ => short _ _).smul (by simp [-Int.cast_abs, π.sign_abs])
  have count_le : #(univ : Finset (Equiv.Perm S)) ≤ Y ^ (#S * #S) := by
    grw [card_univ, Fintype.card_perm, Nat.factorial_le_pow, Fintype.card_coe, Nat.cast_pow,
      pow_mul, ← large.add_one_le_pow, ← zero_le_one, add_zero]
  have det_short : IsShort (𝓞 F) S Y (#S * (3 * k + 4 + #S)) H.det := by
    convert IsShort.sum large.one_le count_le fun π _ => term_short π using 1
    · simp
      ring
    · simp [Matrix.det_apply', smul_def]
  refine ⟨H.det, det_short, fun σ τ ne => ?_, jacobian⟩
  let u : S → ℂ := conjValue σ τ ∘ centeredVar S
  have kernel : H.map (conjValue σ τ) *ᵥ u = 0 :=
    funext fun i => (RingHom.map_dotProduct ..).symm.trans (vanishes i σ τ)
  have apart : u ≠ 0 := fun zero => ne <| RingHom.ext fun y => by
    have agree (x) (hx : x ∈ S) : σ x = τ x := by
      simpa [u, conjValue, centeredVar, sub_eq_zero] using congrFun zero ⟨x, hx⟩
    obtain ⟨p, hp, near⟩ := rational _ (C_mem_ofDegreeLE y)
    obtain rfl : value p = y := by simpa [sub_eq_zero] using Ideal.pow_le_self two_ne_zero near
    exact value_mem hp (R := AlgHom.equalizer σ.toRatAlgHom τ.toRatAlgHom) agree
  calc conjValue σ τ H.det = (H.map (conjValue σ τ)).det := RingHom.map_det ..
    _ = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, apart, kernel⟩
end WittVanishing.IntegerVarPolynomial
end
end

-- Lib.NumberField.Adelic.Minkowski
section
open Module Real Function Submodule Filter Finset Fintype
namespace NumberField.AdelicNorm
variable {K V ι κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Fintype ι] [Fintype κ]
  (N : AdelicNorm K V κ)
include N in
theorem finrank_le_card : finrank K V ≤ card κ := by
  simpa using
    LinearMap.finrank_le_finrank_of_injective (N.injective (.infinite (Classical.arbitrary _)))
variable [FiniteDimensional K V]
theorem exists_isShort_height_sub [Nontrivial V] : ∃ (φ : Dual K V) (x : V), φ x ≠ 0 ∧
    N.IsShort (N.height ⊤ - N.height φ.ker + (card κ + 2) * logDegreeRootDiscr K) x := by
  obtain ⟨y, y_ne⟩ := exists_ne (0 : V)
  let A := (N.height ·.ker) '' {φ : Dual K V | φ y ≠ 0}
  let r := placeAverage fun w ↦ log (N w y)
  have bounded (φ : Dual K V) (ne : φ y ≠ 0) :
      N.height ⊤ - (r + finrank K V) ≤ N.height φ.ker := by
    grw [← φ.span_singleton_sup_ker_eq_top ne, sup_comm, N.meanLogDistLE_log.height_le ne,
      φ.ker.finrank_le, add_sub_cancel_right]
  obtain ⟨ψ, ψ_ne⟩ := Projective.exists_dual_ne_zero K y_ne
  obtain ⟨_, ⟨φ, ne, rfl⟩, almost⟩ : ∃ a ∈ A, a < sInf A + 1 :=
    exists_lt_of_csInf_lt ⟨_, ψ, ψ_ne, rfl⟩ (lt_add_one _)
  let s := N.height φ.ker - N.height ⊤ - 1
  have killed (ψ) (short : N.IsFormOfHeightLE ⊤ s ψ) : ψ y = 0 := by_contra fun ne ↦ by
    have kernel_le : N.height ψ.ker ≤ N.height ⊤ + s := by
      simpa using short.height_inf_ker_le N mem_top ne
    linarith [csInf_le (s := A) ⟨_, Set.forall_mem_image.2 bounded⟩ ⟨ψ, ne, rfl⟩]
  have mem : y ∈ span K {x ∈ ⊤ |
      N.IsShort (N.height ⊤ - N.height φ.ker + (card κ + 2) * logDegreeRootDiscr K) x} :=
    N.mem_span_isShort .id mem_top (s := s) (by simpa using killed)
      (by linarith [one_le_logDegreeRootDiscr K])
  obtain ⟨x, ⟨-, hx⟩, outside⟩ := exists_apply_ne_zero_of_mem_span mem φ ne
  exact ⟨φ, x, outside, hx⟩
theorem exists_basis_isShort_sum_le_height (hι : card ι = finrank K V) :
    ∃ (x : Basis ι K V) (t : ι → ℝ), (∀ j, N.IsShort (t j) (x j)) ∧
      ∑ j, t j ≤ N.height ⊤ + (card κ + 1) ^ 2 * logDegreeRootDiscr K := by
  have one_le := one_le_logDegreeRootDiscr K
  have σ := (Fintype.equivFin ι).symm
  generalize card ι = n at *
  suffices ∃ (x : Basis (Fin n) K V) (t : Fin n → ℝ), (∀ j, N.IsShort (t j) (x j)) ∧
      ∑ j, t j ≤ N.height ⊤ + n * (card κ + 2) * logDegreeRootDiscr K by
    obtain ⟨x, t, short, sum_le⟩ := this
    have error_le : (n * (card κ + 2) : ℝ) ≤ (card κ + 1) ^ 2 :=
      mod_cast by grw [hι, N.finrank_le_card]; lia
    grw [error_le] at sum_le
    exact ⟨x.reindex σ, t ∘ σ.symm, by simp [short], (σ.symm.sum_comp t).trans_le sum_le⟩
  clear σ
  induction n generalizing V with
  | zero =>
    have trivial : (⊤ : Submodule K V) = ⊥ := by simp [← Submodule.finrank_eq_zero, ← hι]
    exact ⟨finBasisOfFinrankEq K V hι.symm, 0, nofun, by simp [trivial]⟩
  | succ n ih =>
    have := nontrivial_of_finrank_eq_succ hι.symm
    obtain ⟨φ, y, ne, short⟩ := N.exists_isShort_height_sub
    have rank : finrank K φ.ker + 1 = finrank K V :=
      φ.finrank_ker_add_one_of_ne_zero (DFunLike.ne_iff.2 ⟨y, ne⟩)
    obtain ⟨x, t, x_short, sum_le⟩ := ih (N.restrict φ.ker) (by omega)
    let b := Basis.mkFinCons y x (fun c z hz eq ↦ by simpa [φ.mem_ker.1 hz, ne] using congr(φ $eq))
      fun z ↦ ⟨-(φ z / φ y), by simp [ne]⟩
    refine ⟨b, Fin.cons _ t, Fin.cases (by simpa [b] using short) (by simpa [b] using! x_short), ?_⟩
    grw [Fin.sum_cons, sum_le, height_comap, map_subtype_top, Nat.cast_succ]
    exact le_of_eq (by ring)
theorem exists_ne_zero_isShort_map_eq_zero (U : Submodule K V) {φ : ι → Dual K V} {C : ι → ℝ}
    (short : ∀ a, N.IsFormOfHeightLE ⊤ (C a) (φ a)) (nonneg : ∀ a, 0 ≤ C a) {L : ℝ} (hL : 0 ≤ L)
    (room : N.height U + ∑ a, C a + (card κ + 1) ^ 2 * logDegreeRootDiscr K <
      (finrank K U - card ι) * L) :
    ∃ u ∈ U, u ≠ 0 ∧ (∀ a, φ a u = 0) ∧ N.IsShort L u := by
  let R := U ⊓ ⨅ a, (φ a).ker
  have le_rank : finrank K U ≤ card ι + finrank K R := by
    grw [← U.finrank_map_add_finrank_inf_ker (.pi φ), LinearMap.ker_pi, Submodule.finrank_le,
      finrank_pi]
  have low : N.height R ≤ N.height U + ∑ a, C a := height_inf_iInf_ker_le short nonneg U
  obtain ⟨x, t, x_short, t_le⟩ :=
    (N.restrict R).exists_basis_isShort_sum_le_height (Fintype.card_fin _)
  rw [height_comap, map_subtype_top] at t_le
  have sum_lt : ∑ j, t j < ∑ _j : Fin (finrank K R), L :=
    calc ∑ j, t j < (finrank K U - card ι) * L := by grw [t_le, low, room]
      _ ≤ finrank K R * L := by grw [le_rank, Nat.cast_add, add_sub_cancel_left]
      _ = ∑ _j : Fin (finrank K R), L := by simp
  obtain ⟨j, -, lt⟩ := exists_lt_of_sum_lt sum_lt
  obtain ⟨mem, kernel⟩ := (x j).2
  exact ⟨x j, mem, by simpa using x.ne_zero j, (mem_iInf _).1 kernel, (x_short j).mono lt.le⟩
end NumberField.AdelicNorm
namespace NumberField
variable {F μ : Type*} [Field F] [NumberField F] [Fintype μ] {Y : Option μ → F}
theorem exists_basis_abs_minor_le (one : Y none = 1) {g : ℝ}
    (hg : (card μ + 2) ^ 2 * logDegreeRootDiscr F ≤ g)
    (no_relation : ¬ ∃ c ≠ 0, absLogHeight c ≤ 2 * g ∧ c ⬝ᵥ Y = 0) :
    ∃ z : Module.Basis μ F (μ → F), ∀ b (w : Place F) (i j : Option μ),
      w.abs (Y i * j.elim 0 (z b) - Y j * i.elim 0 (z b)) ≤
        exp (w.arch * (absLogHeight Y - g)) := by
  classical
  let p := Matrix.wedge Y
  let ι : (μ → F) →ₗ[F] Option μ → F := .pi (Option.elim · 0 .proj)
  have ι_apply (z i) : ι z i = i.elim 0 z := by cases i <;> rfl
  have mem_image (u : Option μ → F) : p u ∈ Submodule.map (p ∘ₗ ι) ⊤ := by
    have shift : ι ((u - u none • Y) ∘ some) = u - u none • Y := by
      ext (_ | _) <;> simp [ι_apply, one]
    exact ⟨(u - u none • Y) ∘ some, mem_top, by simp [shift, p, Matrix.wedge_self]⟩
  set h := absLogHeight Y
  let N := AdelicNorm.supNorm F (Option μ × Option μ)
  have one_le := one_le_logDegreeRootDiscr F
  have forms : (card (Option μ × Option μ) + 1 : ℝ) ≤ (card μ + 2) ^ 2 :=
    mod_cast by simpa using by lia
  have loss_le : (card (Option μ × Option μ) + 1) * logDegreeRootDiscr F ≤ 2 * g - h + (h - g) := by
    grw [forms, hg]
    linarith
  have killed (u φ) (short : N.IsFormOfHeightLE (map (p ∘ₗ ι) ⊤) (2 * g - h) φ) : φ (p u) = 0 := by
    by_contra ne
    let c (k : Option μ) := φ (p (Pi.single k 1))
    have hc (u) : c ⬝ᵥ u = φ (p u) := by
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp [c, dotProduct, mul_comm]
    have c_ne_zero : c ≠ 0 := fun eq ↦ ne (by simp [← hc, eq])
    let size (w : Place F) := log (⨆ i, w.abs (Y i))
    have unit_le (w : Place F) (k) : N w (p (Pi.single k 1)) ≤ exp (size w) := by
      refine (AdelicNorm.supNorm_apply_le_iff w).2 fun (i, j) ↦ ?_
      by_cases hi : i = k <;> by_cases hj : j = k <;>
        simp [p, size, Matrix.wedge_apply, hi, hj, w.abs_le_exp_log_iSup, exp_nonneg]
    obtain ⟨β, hβ, average : placeAverage β ≤ 2 * g - h, bounded⟩ := short
    have hsize : HasFiniteSupport size := Place.hasFiniteSupport_log_iSup_abs Y
    have c_le (w : Place F) (k) : w.abs (c k) ≤ exp (β w + size w) := by
      grw [bounded w _ (mem_image _), unit_le, exp_add]
    have height_le := calc absLogHeight c
      _ ≤ placeAverage fun w ↦ β w + size w := absLogHeight_le_placeAverage c_ne_zero c_le (hβ.add hsize)
      _ = placeAverage β + h := by rw [placeAverage_add hβ hsize, ← absLogHeight_eq_placeAverage]
      _ ≤ 2 * g := by linarith
    exact no_relation ⟨c, c_ne_zero, height_le, by rw [hc, Matrix.wedge_self, map_zero]⟩
  have span_eq : span F {z ∈ ⊤ | N.IsShort (h - g) (p (ι z))} = ⊤ :=
    eq_top_iff'.2 fun z ↦ N.mem_span_isShort (p ∘ₗ ι) mem_top (killed _) loss_le
  obtain ⟨z, mem⟩ := (Pi.basisFun F μ).exists_forall_mem_of_span_eq_top span_eq
  refine ⟨z, fun b w i j ↦ ?_⟩
  simpa [p, Matrix.wedge_apply, ι_apply] using
    (AdelicNorm.supNorm_apply_le_iff w).1 ((mem b).2 w) (i, j)
end NumberField
end

-- Lib.NumberField.Adelic.Quotient
section
open Module Real Function Submodule
namespace NumberField.AdelicNorm
variable {K V Q X ι κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q] [AddCommGroup X] [Module K X] [FiniteDimensional K V]
  [FiniteDimensional K Q] [FiniteDimensional K X] [Finite ι] [Finite κ] (N : AdelicNorm K V ι)
theorem height_sub_le_of_bounded (N' : AdelicNorm K Q κ) {a : X →ₗ[K] V} {p : X →ₗ[K] Q} {s μ}
    (hμ : IsEffectiveOfDegreeLE s μ) {U H : Submodule K X} (le : U ≤ H) (ker_le : p.ker ≤ U)
    (bounded : ∀ w x, ∃ y ∈ U, N' w (p (x + y)) ≤ exp (μ w) * N w (a x)) :
    N'.height (H.map p) - N'.height (U.map p) ≤
      N.height (H.map a) - N.height (U.map a) + finrank K X * (s + finrank K Q) := by
  let F (T : Submodule K X) := N'.height (T.map p) - N.height (T.map a)
  have hs : 0 ≤ s := (placeAverage_nonneg hμ.nonneg).trans hμ.placeAverage_le
  suffices F H ≤ F U + (finrank K H - finrank K U) * (s + finrank K Q) by
    grw [sub_le_self (finrank K H : ℝ) (Nat.cast_nonneg _), H.finrank_le] at this
    linarith
  refine le_add_finrank_sub_mul_of_adjoin le fun T hT lt ↦ ?_
  obtain ⟨x, hx, outside⟩ := IsConcreteLE.exists_of_lt lt
  have image_outside : p x ∉ T.map p := fun mem ↦
    outside ((comap_map_eq_self (ker_le.trans hT)).le mem)
  let t := N.height (T.map a ⊔ K ∙ a x) - N.height (T.map a)
  have near : N.MeanLogDistLE (T.map a) t (a x) := meanLogDistLE_height_sub
  have image_near : N'.MeanLogDistLE (T.map p) (placeAverage μ + t) (p x) := by
    refine near.of_le_exp_mul hμ.hasFiniteSupport fun w ↦ Set.forall_mem_image.2 fun z hz ↦ ?_
    obtain ⟨y, hy, norm_le⟩ := bounded w (x + z)
    exact ⟨p (z + y), mem_map_of_mem (add_mem hz (hT hy)), by simpa [add_assoc] using norm_le⟩
  refine ⟨x, hx, outside, ?_⟩
  simp only [F, Submodule.map_sup, map_span, Set.image_singleton]
  grw [image_near.height_le image_outside, Submodule.finrank_le, hμ.placeAverage_le]
  exact le_of_eq (by ring)
theorem height_sub_le_of_contracts (N' : AdelicNorm K Q κ) {p : V →ₗ[K] Q} (hp : Surjective p)
    (contracts : ∀ w x, N' w (p x) ≤ N w x) (W : Submodule K Q) :
    N'.height ⊤ - N'.height W ≤ N.height ⊤ - N.height (W.comap p) + finrank K V ^ 2 := by
  have bounded (w x) : ∃ y ∈ W.comap p, N' w (p (x + y)) ≤ exp 0 * N w x :=
    ⟨0, zero_mem _, by simp [contracts]⟩
  have slope : N'.height ⊤ - N'.height W ≤ N.height ⊤ - N.height (W.comap p) +
      finrank K V * finrank K Q := by
    simpa [p.range_eq_top.2 hp, map_comap_eq_of_surjective hp] using N.height_sub_le_of_bounded N'
      (a := .id) ⟨hasFiniteSupport_zero, by simp, le_rfl⟩ le_top p.ker_le_comap bounded
  grw [slope, p.finrank_le_finrank_of_surjective hp, sq]
omit [FiniteDimensional K V] [FiniteDimensional K X] in
theorem isSpannedBy_sup_map₂ {B : X →ₗ[K] End K V} {W : Submodule K X} {U H : Submodule K V}
    {ℓ t : ℝ} (le : U ≤ H) (kills : map₂ B W U ≤ H)
    (contracts : W.IsSpannedBy fun u ↦
      ∀ w, ∀ x ∈ H, ∃ z ∈ H, N w (B u x + z) ≤ exp (w.arch * ℓ) * N w x)
    (small : H.IsSpannedBy (N.MeanLogDistLE U t)) :
    (H ⊔ map₂ B W H).IsSpannedBy (N.MeanLogDistLE H (ℓ + t)) := by
  refine .sup (fun x hx ↦ subset_span ⟨hx, meanLogDistLE_of_mem hx⟩) ?_
  conv in map₂ B W H => rw [← small.span_eq, ← contracts.span_eq, map₂_span_span]
  refine .span (Set.forall_mem_image2.2 fun u ⟨hu, bounded⟩ x ⟨hx, near⟩ ↦ ?_)
  simpa using near.map hx le (fun z hz ↦ kills (apply_mem_map₂ B hu hz))
    (show HasFiniteSupport fun w : Place K ↦ (w.arch : ℝ) * ℓ from
      Place.hasFiniteSupport_arch.mul_left (fun _ ↦ ℓ)) bounded
theorem height_le_of_filtration {M : ℕ → Submodule K V} (mono : Monotone M) {t : ℕ → ℝ} {s : ℝ}
    {i j : ℕ} (le : i ≤ j)
    (spans : ∀ l < j, (M (l + 1)).IsSpannedBy (N.MeanLogDistLE (M l) (t l)))
    (hs : ∀ l ≥ i, t l + finrank K V ≤ s) :
    N.height (M j) ≤ N.height (M i) + (finrank K (M j) - finrank K (M i)) * s := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    linarith [ih fun l hl ↦ spans l (by omega),
      height_le_of_isSpannedBy (spans j j.lt_succ_self) (mono j.le_succ) (hs j le)]
theorem two_mul_height_radical_sub_le {B : LinearMap.BilinForm K V} (refl : B.IsRefl)
    {β : Place K → ℝ} (hβ : HasFiniteSupport β) {s : ℝ} (β_le : placeAverage β ≤ s)
    (bounded : ∀ w x y, w.abs (B x y) ≤ exp (β w) * N w x * N w y) :
    2 * (N.height (B.orthogonal ⊤) - N.height ⊤) ≤
      (finrank K V - finrank K (B.orthogonal ⊤)) * s := by
  let F (T : Submodule K V) := N.height (B.orthogonal T) - N.height T
  have step (T) (hT : B.orthogonal ⊤ ≤ T) (lt : T < ⊤) :
      ∃ x ∈ (⊤ : Submodule K V), x ∉ T ∧ F (T ⊔ K ∙ x) ≤ F T + s := by
    let T' := B.orthogonal T
    have larger : finrank K (B.orthogonal ⊤) < finrank K T' := by
      linarith [finrank_lt lt.ne, inf_of_le_right hT ▸ B.finrank_add_finrank_orthogonal refl T]
    obtain ⟨y, hy, x, ne⟩ : ∃ y ∈ T', ∃ x, B x y ≠ 0 := by
      simpa [IsConcreteLE.not_le_iff_exists] using mt finrank_mono larger.not_ge
    have outside : x ∉ T := mt (hy x) ne
    have orthogonal_eq : B.orthogonal (T ⊔ K ∙ x) = T' ⊓ (B x).ker := by
      simp [T', LinearMap.BilinForm.orthogonal, orthogonalBilin_sup, orthogonalBilin_span_singleton]
    let t := N.height (T ⊔ K ∙ x) - N.height T
    obtain ⟨μ, _, μ_le, near⟩ : N.MeanLogDistLE T t x := meanLogDistLE_height_sub
    have form_le (w v) (hv : v ∈ T') : w.abs (B x v) ≤ exp (β w + μ w) * N w v := by
      obtain ⟨z, hz, le⟩ := near w
      calc w.abs (B x v) = w.abs (B (x + z) v) := by simp [show B z v = 0 from hv z hz]
        _ ≤ exp (β w + μ w) * N w v := by grw [bounded, le, exp_add]
    have short : N.IsFormOfHeightLE T' (s + t) (B x) :=
      ⟨fun w ↦ β w + μ w, by fun_prop, by grw [placeAverage_add, β_le, μ_le], form_le⟩
    have gain : N.height (T' ⊓ (B x).ker) ≤ N.height T' + (s + t) := short.height_inf_ker_le N hy ne
    refine ⟨x, mem_top, outside, ?_⟩
    simp only [F, orthogonal_eq]
    linarith
  have total := le_add_finrank_sub_mul_of_adjoin le_top step
  have start : B.orthogonal (B.orthogonal ⊤) = ⊤ := top_unique (B.le_orthogonal_orthogonal refl)
  simp only [F, start, finrank_top] at total
  linarith
end NumberField.AdelicNorm
end

-- Lib.NumberField.Place.TorusLocalHeight
section
open IsDedekindDomain Real Function Module
namespace NumberField
variable {k ι : Type*} [Field k] [NumberField k] [Fintype ι]
protected noncomputable def Place.ord : Place k → k → ℤ
  | .infinite _, _ => 0
  | .finite v, x => v.ord x
@[simp] theorem Place.ord_zero (w : Place k) : w.ord 0 = 0 := by cases w <;> simp [Place.ord]
@[simp] theorem Place.ord_one (w : Place k) : w.ord 1 = 0 := by cases w <;> simp [Place.ord]
theorem Place.natAbs_ord_lt_of_abs_log_lt {w : Place k} {a : k} {n : ℕ}
    (lt : |log (w.abs a)| < n * w.valueGroupStep) : (w.ord a).natAbs < n := by
  have le : (w.ord a).natAbs * w.valueGroupStep ≤ |log (w.abs a)| := by
    cases w <;> simp [Place.ord, log_abs_finite, abs_of_nonneg (valueGroupStep_nonneg _)]
  exact_mod_cast lt_of_mul_lt_mul_right (le.trans_lt lt) w.valueGroupStep_nonneg
theorem Place.hasFiniteSupport_ord (x : ι → k) :
    HasFiniteSupport fun (w : Place k) l ↦ w.ord (x l) := by
  rw [Place.hasFiniteSupport_iff_comp_finite]
  simp only [Place.ord]
  refine (Set.finite_iUnion fun i ↦
    HeightOneSpectrum.hasFiniteSupport_ord (R := 𝓞 k) (x i)).subset ?_
  intro v hv
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Set.mem_iUnion.2 ⟨i, hi⟩
theorem Place.abs_mul_mul_exp_abs_log_div_le (w : Place k) {a b : k} {B : ℝ} (ha : w.abs a ≤ B)
    (hb : w.abs b ≤ B) : w.abs (a * b) * exp |log (w.abs (b / a))| ≤ B ^ 2 := by
  obtain zero | ne := eq_or_ne (a * b) 0
  · simp [zero, sq_nonneg]
  obtain ⟨a_pos, b_pos⟩ : 0 < w.abs a ∧ 0 < w.abs b := by simpa using ne
  have eq : w.abs (a * b) * exp |log (w.abs (b / a))| = max (w.abs b ^ 2) (w.abs a ^ 2) := by
    rw [map_mul, map_div₀, exp_abs_log (by positivity), mul_max_of_nonneg _ _ (by positivity)]
    congr 1 <;> field
  grw [eq, ha, hb, max_self]
noncomputable def torusLocalHeight (x : ι → k) (w : Place k) : ℝ := ∑ l, |log (w.abs (x l))|
theorem isEffectiveOfDegreeLE_torusLocalHeight (x : ι → k) :
    IsEffectiveOfDegreeLE (2 * ∑ l, absLogHeight₁ (x l)) (torusLocalHeight x) :=
  (IsEffectiveOfDegreeLE.sum fun l ↦ isEffectiveOfDegreeLE_abs_log_abs (x l)).mono
    (Finset.mul_sum ..).ge
theorem torusLocalHeight_nonneg (x : ι → k) (w : Place k) : 0 ≤ torusLocalHeight x w :=
  (isEffectiveOfDegreeLE_torusLocalHeight x).nonneg w
theorem abs_log_le_torusLocalHeight (x : ι → k) (w : Place k) (l : ι) :
    |log (w.abs (x l))| ≤ torusLocalHeight x w :=
  Finset.single_le_sum (f := fun l ↦ |log (w.abs (x l))|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ l)
theorem hasFiniteSupport_torusLocalHeight (x : ι → k) : (torusLocalHeight x).HasFiniteSupport :=
  (isEffectiveOfDegreeLE_torusLocalHeight x).hasFiniteSupport
theorem isEffectiveOfDegreeLE_torusLocalHeight_div {x : ι → k} {a d : ℕ} {H : ℝ}
    (card : Fintype.card ι ≤ a) (nonneg : 0 ≤ H) (height_le : ∀ l, absLogHeight₁ (x l) ≤ a * H) :
    IsEffectiveOfDegreeLE (2 * a ^ 2 * (H / d)) fun w ↦ torusLocalHeight x w / d := by
  simp only [div_eq_inv_mul (torusLocalHeight x _)]
  refine ((isEffectiveOfDegreeLE_torusLocalHeight x).const_mul (by positivity)).mono ?_
  grw [Finset.sum_le_card_nsmul _ _ _ fun l _ ↦ height_le l, nsmul_eq_mul, Finset.card_univ, card]
  exact le_of_eq (by ring)
theorem exists_truncatedCount_le_natAbs_ord_lt (x : ι → k) {N : ℕ} (pos : 0 < N) :
    ∃ T : Set (HeightOneSpectrum (𝓞 k)), T.Finite ∧
      N * truncatedCount T ≤ 2 * ∑ l, absLogHeight₁ (x l) ∧
      ∀ v ∉ T, ∀ l, (v.ord (x l)).natAbs < N := by
  have N_pos : (0 : ℝ) < N := mod_cast pos
  obtain ⟨T, finite, count_le, small⟩ :=
    ((isEffectiveOfDegreeLE_torusLocalHeight x).const_mul
      (inv_pos.2 N_pos).le).exists_truncatedCount_le
  rw [le_inv_mul_iff₀ N_pos] at count_le
  refine ⟨T, finite, count_le, fun v hv l ↦ Place.natAbs_ord_lt_of_abs_log_lt (w := .finite v) ?_⟩
  exact (abs_log_le_torusLocalHeight x _ l).trans_lt ((inv_mul_lt_iff₀ N_pos).1 (small v hv))
end NumberField
end

-- Lib.NumberField.Approximation.Scale
section
open Module Function Real IsDedekindDomain
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}
theorem exists_natCast_log_mem_Ioc_coprime {Y : ℝ} (large : logDegreeRootDiscr K ≤ Y)
    (hr : IsEffectiveOfDegreeLE (exp Y) r) :
    ∃ q : ℕ+, log q ∈ Set.Ioc (2 * Y) (4 * Y) ∧ ∀ w, w.valueGroupStep ≤ r w → 1 ≤ w.abs q := by
  obtain ⟨T, finite, count_le, small⟩ := hr.exists_truncatedCount_le
  obtain ⟨N, ne, dvd, log_le⟩ := exists_p_dvd_log_le finite
  have degree_le : 100 * finrank ℚ K ≤ exp Y := by grw [hundred_mul_finrank_le_exp, large]
  have sq_large : 100 ≤ exp Y ^ 2 := by
    grw [← degree_le, ← Nat.one_le_cast.2 finrank_pos]
    norm_num
  have log_small : 100 * log N ≤ exp Y ^ 2 := by
    grw [log_le, count_le, ← mul_assoc, degree_le, sq]
  obtain ⟨q, coprime, lower, upper⟩ := Nat.exists_coprime_mem_Ioc ne sq_large (by linarith)
  have pos : (0 : ℝ) < q := lower.trans' (by positivity)
  lift q to ℕ+ using Nat.cast_pos.1 pos
  refine ⟨q, ⟨?_, ?_⟩, ?_⟩
  · simpa using log_lt_log (by positivity) lower
  · simpa [← pow_mul] using log_le_log pos upper
  rintro (v | v) step_le
  · simp [q.pos.nat_succ_le]
  have mem : v ∈ T := by_contra fun off ↦ (small v off).not_ge step_le
  refine ge_of_eq ?_
  rw [Place.abs_finite_eq_one_iff, v.valuation_natCast_eq_one_iff,
    ← v.prime_p.coprime_iff_not_dvd]
  exact coprime.symm.coprime_dvd_left (dvd v mem)
theorem exists_forall_neg_log_abs_sub_mem_Ioc {y : Place K → ℝ} (hr : r.HasFiniteSupport)
    (mem : ∀ w, r w ∈ w.valueGroup) (hy : ∀ w, y w ∈ Set.Icc 0 (r w)) :
    ∃ u : Kˣ, absLogHeight₁ u.val ≤ 6 * placeAverage r + 10 * logDegreeRootDiscr K ∧
      ∀ w, y w ≠ 0 → -log (w.abs u) - y w ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
  set φ := logDegreeRootDiscr K
  have one_le : 1 ≤ φ := one_le_logDegreeRootDiscr K
  have nonneg (w) : 0 ≤ r w := (hy w).1.trans (hy w).2
  have average_nonneg := placeAverage_nonneg nonneg
  choose c ball using fun w : Place K ↦ w.exists_ball_neg_log_abs_sub_mem_Ioc (y w)
  have integral (w : Place K) : w.abs (c w) ≤ 1 := by
    have ⟨ne, order, _⟩ := ball w (c w) (by simp [exp_nonneg])
    exact (log_nonpos_iff (w.abs.nonneg _)).1 (by linarith [(hy w).1])
  set Y := (6 * placeAverage r + 9 * φ) / 4 with Y_eq
  obtain ⟨q, ⟨lt_log, log_le⟩, coprime⟩ := exists_natCast_log_mem_Ioc_coprime (Y := Y)
    (by linarith) ⟨hr, nonneg, by linarith [add_one_le_exp Y]⟩
  let pole (w : Place K) := log⁺ (w.abs (q : K)⁻¹)
  have hpole : HasFiniteSupport pole := (Place.hasFiniteSupport_log_abs (q : K)⁻¹).posLog
  have ha (t : ℝ) : HasFiniteSupport fun w : Place K ↦ (w.arch : ℝ) * t :=
    Place.hasFiniteSupport_arch.mul_left (fun _ ↦ t)
  have h3 : HasFiniteSupport fun w ↦ 3 * r w := hr.comp (mul_zero (3 : ℝ))
  have hsum : HasFiniteSupport fun w ↦ 3 * r w + w.arch * 2 := h3.add (ha 2)
  have pole_average : placeAverage pole = log q := by
    rw [← absLogHeight₁_eq_placeAverage, absLogHeight₁_inv, absLogHeight₁_natCast]
  let ρ (w) := pole w - (3 * r w + w.arch * 2)
  have ρ_mem (w) : ρ w ∈ w.valueGroup := sub_mem (max_rec' _ (zero_mem _) (w.log_abs_mem _))
    (add_mem (w.natCast_mul_mem (mem w) 3) (w.arch_mul_mem 2))
  have volume : φ ≤ placeAverage ρ := by
    unfold ρ
    rw [placeAverage_sub hpole hsum, placeAverage_add h3 (ha 2),
      placeAverage_const_mul, placeAverage_arch_mul]
    linarith
  obtain ⟨u, near⟩ : ∃ u : K, ∀ w : Place K, w.abs (u - c w) ≤ exp (ρ w) :=
    exists_abs_sub_le_exp (hpole.sub hsum) ρ_mem volume
      (.of_forall fun v ↦ (Place.abs_finite_le_one_iff v).1 (integral _))
  have size (w) (step_le : w.valueGroupStep ≤ r w) :
      u ≠ 0 ∧ -log (w.abs u) - y w ∈ Set.Ioc 0 (w.valueGroupStep + w.arch) := by
    have no_pole : pole w = 0 := by
      simpa [pole, posLog_eq_zero_iff] using inv_le_one_of_one_le₀ (coprime w step_le)
    have ρ_le : ρ w ≤ -y w - 2 * (w.valueGroupStep + w.arch) := by linarith [(hy w).2]
    exact ball w u (by grw [near, ρ_le])
  lift u to Kˣ using (size (.infinite (Classical.arbitrary _)) (nonneg _)).1.isUnit
  refine ⟨u, ?_, fun w ne ↦ (size w (w.valueGroupStep_le (mem w) (by grind [hy w]))).2⟩
  have pole_nonneg (w) : 0 ≤ pole w := posLog_nonneg
  have abs_le (w : Place K) : w.abs u ≤ exp (w.arch * 1 + pole w) := by
    have ρ_le : ρ w ≤ pole w := sub_le_self _ (by positivity [nonneg w])
    grw [← sub_add_cancel u.val (c w), w.abs.add_le_two_pow_arch_mul_max, near, ρ_le, integral,
      max_eq_left (one_le_exp (pole_nonneg w)), exp_add, exp_nat_mul, exp_one_gt_two]
  grw [absLogHeight₁_le_placeAverage (fun w ↦ by positivity [pole_nonneg w]) abs_le
      ((ha 1).add hpole),
    placeAverage_add (ha 1) hpole, placeAverage_arch_mul, pole_average, log_le]
  linarith
theorem Place.exists_sub_mul_mem_Icc (w : Place K) {l y : ℝ} {r : ℕ} (hl : l ∈ w.valueGroup)
    (hy : y ∈ w.valueGroup) (y_pos : 0 < y) (le : |l| ≤ r * y) :
    ∃ k : Set.Icc (-r : ℤ) r, l - k * y ∈ Set.Icc 0 (y - w.valueGroupStep) := by
  obtain ⟨lower, upper⟩ : -r ≤ l / y ∧ l / y ≤ r :=
    abs_le.1 (by rwa [abs_div, abs_of_pos y_pos, div_le_iff₀ y_pos])
  have mem : ⌊l / y⌋ ∈ Set.Icc (-r : ℤ) r :=
    ⟨Int.le_floor.2 (mod_cast lower), (Int.floor_mono upper).trans_eq (Int.floor_natCast r)⟩
  exact ⟨⟨_, mem⟩, Int.sub_floor_div_mul_nonneg l y_pos, w.le_sub_valueGroupStep
    (sub_mem hl (AddSubgroup.int_mul_mem _ hy)) hy (Int.sub_floor_div_mul_lt l y_pos)⟩
theorem Place.exists_forall_abs_mem_Icc (w : Place K) (μ : ℝ) {N : ℕ} (pos : 0 < N) :
    ∃ q : Kˣ, ∀ a ≠ 0, |log (w.abs a)| ≤ μ →
      ∃ k : ℤ, k.natAbs ≤ N ∧ w.abs (q ^ k * a) ∈ Set.Icc 1 (exp (μ / N + w.arch)) := by
  obtain ⟨q, lt, q_le⟩ := w.exists_neg_log_abs_sub_mem_Ioc (μ / N)
  set y := -log (w.abs q)
  refine ⟨q, fun a ne le ↦ ?_⟩
  set l := log (w.abs a)
  have l_lt : |l| < N * y := by grw [le, ← div_lt_iff₀' (by positivity), ← sub_pos.1 lt]
  have y_pos : 0 < y := pos_of_mul_pos_right ((abs_nonneg l).trans_lt l_lt) N.cast_nonneg
  obtain ⟨⟨k, lower, upper⟩, nonneg : 0 ≤ l - k * y,
    rest_le : l - k * y ≤ y - w.valueGroupStep⟩ :=
    w.exists_sub_mul_mem_Icc (by simp [l]) (by simp [y]) y_pos l_lt.le
  have abs_eq : w.abs (q ^ k * a) = exp (l - k * y) := by
    rw [← exp_log (w.abs.pos (by simp [ne, zpow_ne_zero])), exp_eq_exp]
    simp [l, y, log_mul, ne, zpow_ne_zero, add_comm]
  have share : l - k * y ≤ μ / N + w.arch := by linarith
  exact ⟨k, by omega, by grw [abs_eq, ← nonneg, exp_zero], by grw [abs_eq, share]⟩
end NumberField
end

-- New.Lift.Adelic.FiltrationHeight
section
open Discrete RealFiltration
open ValuedModule (IsDefinableFrom)
open scoped NNReal
namespace AdelicModel
variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
@[simp] theorem height_zero : A.height 0 = 0 := by simp [height, lovasz_zero]
theorem height_smul (t : ℝ≥0) (y : A.M.Filtration) : A.height (t • y) = t * A.height y := by
  rw [height, height, lovasz_smul, mul_neg]
theorem height_localPerm_smul (g : LocalPerm) (y : A.M.Filtration) :
    A.height (g • y) = A.height y := by
  have same (a) : A.boxDeg 0 ((g • y).step a) = A.boxDeg 0 (y.step a) := A.boxDeg_action g
  simp only [height, lovasz, same]
open Finset in
theorem exists_height_truncate_le : ∃ C, ∀ {y : A.M.Filtration} {ρ}, y.HasIntegerJumps ρ →
    ∀ R : ℕ, A.height (y.truncate R) ≤ A.height y + C * (ρ + R) := by
  let χ : A.M.Sub Unit → ℝ := A.boxDeg 0
  obtain ⟨C, le⟩ : ∃ C, ∀ S, χ S ≤ C := A.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.1
  let D := C + |χ ⊤|
  refine ⟨2 * D, fun {y ρ} hy R => ?_⟩
  have near (a) : χ (y.step a) ≤ χ ((y.truncate R).step a) + D := by
    grind [step_truncate, boxDeg_bot, le ⊥, le (y.step a)]
  have cut : (y.truncate R).HasIntegerJumps (ρ + R) := (hy.truncate R).mono le_add_self
  have integrals : lovasz χ y ≤ lovasz χ (y.truncate R) + 2 * D * (ρ + R) := by
    grw [(hy.mono le_self_add).lovasz_eq_sum (R := ρ + R) A.boxDeg_bot,
      cut.lovasz_eq_sum A.boxDeg_bot, sum_le_sum fun j _ => near _]
    simp [sum_add_distrib]
    linarith
  unfold height
  linarith
variable {A} {y y' : A.M.Filtration}
open Finset in
theorem height_sup_add_height_inf_le {ρ : ℕ} (hy : y.HasIntegerJumps ρ)
    (hy' : y'.HasIntegerJumps ρ) (steps : y.StepsIn {U | IsDefinableFrom A.steps U})
    (steps' : y'.StepsIn {U | IsDefinableFrom A.steps U}) (s x) :
    A.height (y ⊔ y') + A.height (y ⊓ y') + submodularGap (A.lattices.pair s · x) y y' ≤
      A.height y + A.height y' + 2 * ρ := by
  let χ : A.M.Sub Unit → ℝ := A.adelicDeg s 0 x
  let S (w : A.M.Filtration) := ∑ j ∈ range (2 * ρ), χ (w.step (ρ - j))
  have eq_sum {w} (hw : HasIntegerJumps w ρ) :
      A.lattices.pair s w x - A.height w = S w - ρ * χ ⊤ :=
    (A.pair_sub_height hw.isFinite x).trans (hw.lovasz_eq_sum (by simp))
  have sum_le : S y + S y' ≤ S (y ⊓ y') + S (y ⊔ y') + 2 * ρ := by
    have le (a) : χ (y.step a) + χ (y'.step a) ≤ χ ((y ⊓ y').step a) + χ ((y ⊔ y').step a) + 1 := by
      simpa using! A.slope_inequality_row (steps a) (steps' a) (l := 0) (r := 1) (b := 0)
        (by simp [NumberField.house]) fun 𝔭 (_ : 𝔭 ∈ s) => (A.lattices 𝔭).mem_reesHom_self
    simpa [S, sum_add_distrib] using sum_le_sum fun j (_ : j ∈ range (2 * ρ)) => le (ρ - j)
  unfold submodularGap
  linarith [eq_sum hy, eq_sum hy', eq_sum (hy.sup hy'), eq_sum (hy.inf hy')]
end AdelicModel
end

-- New.Lift.Adelic.GoodReduction
section
open NumberField CatZeroCone RealFiltration Finset ParabolicBundle MetricLattice Filter Topology
  IsDedekindDomain
open scoped RealInnerProductSpace
noncomputable section
namespace AdelicModel
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {A : AdelicModel F}
  {μ : ι ↪ OnePoint F} {z : ι → A.M.Filtration} {R : ι → ℕ} {a : ι → OnePoint (𝓞 F)}
theorem tendsto_dist_reductionAt_map {κ : Type} [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : A.M.Sub ι) :
    Tendsto (fun v => dist ((A.reductionAt v).app (S.map (t.mapAlgebraMap F)))
      (((A.reductionAt v).app S).map (t.map v.toResidue))) cofinite (𝓝 0) := by
  let r := A.reductionAt
  let d (v) (U : A.M.Sub ι) :=
    dist ((r v).app (U.map (t.mapAlgebraMap F))) (((r v).app U).map (t.map v.toResidue))
  have lipschitz (v) : LipschitzWith 2 (d v) := .of_dist_le_mul fun U U' => by
    grw [dist_dist_dist_le, (r v).dist_app_le, RankModule.dist_map_le, RankModule.dist_map_le,
      (r v).dist_app_le, NNReal.coe_two, two_mul]
  have closed : IsClosed {U | Tendsto (d · U) cofinite (𝓝 0)} :=
    (LipschitzWith.uniformEquicontinuous d 2 lipschitz).equicontinuous.isClosed_setOfPred_tendsto
      continuous_const
  refine (A.dense ι).induction (fun S mem => ?_) closed S
  let B := A.η ⟨S, mem⟩ + t.hadamardSize - A.η (.infKer ⟨S, mem⟩ t)
  have definable (v) : d v S ≤ B / v.normalizedLogNorm :=
    (A.dist_reductionAt_map ..).trans_le (A.truncatedIndex_le ⟨S, mem⟩ t _ 1)
  exact squeeze_zero (fun _ => dist_nonneg) definable
    (HeightOneSpectrum.tendsto_normalizedLogNorm.const_div_atTop B)
theorem eventually_dist_fibre_harderNarasimhanFiltration_le {s} {b : OnePoint (𝓞 F)}
    (jumps : ∀ i, (z i).HasIntegerJumps (R i))
    (nodes : ∀ i, μ i = (a i).map (algebraMap (𝓞 F) F))
    (point : s = b.map (algebraMap _ F)) (off : s ∉ Set.range μ) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ {ν : ι ↪ _},
      (∀ i, ν i = (a i).map v.toResidue) →
        letI r := A.reductionAt v
        dist (((harderNarasimhanFiltration μ z).fibre s).map r.subspaceHom)
          ((hnFiltration ν (z · |>.map r.subspaceHom)).fibre (b.map v.toResidue)) ≤ 1 := by
  let ev (j) := jetRow b (j + 1) 0
  let Γ (j) := parabolicSections μ z (R ·) (j + 1)
  let ρ := ∑ i, R i
  let V (v j) := ((A.reductionAt v).app (Γ j)).map ((ev j).map v.toResidue)
  let e (v j) := dist ((A.reductionAt v).app ((Γ j).map ((ev j).mapAlgebraMap F))) (V v j)
  have vanishes : Tendsto (fun v => 4 * ρ * ∑ j ∈ range (2 * ρ), e v j) _ (𝓝 _) :=
    (tendsto_finsetSum _ fun j _ => tendsto_dist_reductionAt_map (ev j) (Γ j)).const_mul _
  filter_upwards [vanishes.eventually_le_const (by simp : _ < (1 : ℝ))] with v small ν hν
  let r := A.reductionAt v
  set y := ((harderNarasimhanFiltration μ z).fibre s).map r.subspaceHom
  set x := (hnFiltration ν (z · |>.map r.subspaceHom)).fibre (b.map v.toResidue)
  have hy : y.HasIntegerJumps ρ := (hasIntegerJumps_fibre_harderNarasimhanFiltration jumps _).map _
  have hx : x.HasIntegerJumps ρ := hasIntegerJumps_fibre_hnFiltration _ _ fun i => (jumps i).map _
  have mean_eq : val y = val x := by
    simp [x, y, val_eq_mean, mean_map, mean_fibre_harderNarasimhanFiltration jumps,
      mean_fibre_hnFiltration]
  have holder := calc dist y x ^ 2
    _ = (⟪y, y⟫ - ⟪y, x⟫) + (⟪x, x⟫ - ⟪x, y⟫) := by
        simp only [dist_sq_eq, inner_self, inner_comm x y]
        ring
    _ ≤ ρ * (relVal y x + relVal x y) + ρ * (relVal x y + relVal y x) := by
        grw [hy.isBounded.inner_sub_inner_le, hx.isBounded.inner_sub_inner_le]
    _ = 4 * ρ * relVal y x := by linear_combination 2 * ρ * (val_sub_val y x - mean_eq)
  have steps (j : ℕ) : relVal (y.step (ρ - j)) (x.step (ρ - j)) ≤ e v j := by
    have values : y.step (ρ - j) = r.app ((Γ j).map ((ev j).mapAlgebraMap F)) := by
      rw [Matrix.mapAlgebraMap, jetRow_map, ← point]
      exact congrArg r.app (step_fibre_harderNarasimhanFiltration_of_notMem jumps off j)
    have values_le : V v j ≤ x.step (ρ - j) := by
      unfold V Γ
      refine (ValuedModule.Sub.map_mono _ (r.app_parabolicSections_le
        (z := z) (r := fun i ↦ (R i : ℝ)) (e := j + 1) nodes hν)).trans ?_
      unfold ev
      rw [jetRow_map]
      simpa [ρ] using!
        map_parabolicSections_le_step_fibre_hnFiltration ν _ (b.map v.toResidue) (R ·) j
    calc _ ≤ relVal (y.step (ρ - j)) (V v j) := relVal_mono le_rfl values_le
      _ ≤ e v j := by simp [e, values, r, dist_eq_relVal_add_relVal, relVal_nonneg]
  refine (sq_le_one_iff₀ dist_nonneg).1 ?_
  grw [holder, hy.relVal_eq_sum (hy.inf hx), steps, small]
end AdelicModel
end
end
