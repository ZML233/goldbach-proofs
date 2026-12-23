import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M058
import Conjectures.Erdos.MerelAllDimensions.M081
import Conjectures.Erdos.MerelAllDimensions.M082

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Vojta.TangentVectors.Defs
section
open NumberField IsDedekindDomain Real Module Function
namespace LogTangent
variable {k ι κ : Type*} [Field k] [NumberField k] [Fintype ι] [Fintype κ]
variable {x ξ : ι → k} {w : Place k} {ρ : ℝ}
open Classical in
noncomputable def logTangentNorm (x : ι → k) : AdelicNorm k (ι → k) (ι ⊕ ι × ι) where
  forms w := .pi (Sum.elim .proj fun q ↦ w.ord (x q.2) • .proj q.1 - w.ord (x q.1) • .proj q.2)
  side w := Sum.elim (fun l ↦ if w.abs (w.ord (x l)) = 1 then w.valueGroupStep else 0) 0
  injective w ξ η eq := funext fun l ↦ congrFun eq (.inl l)
  finite_range := Filter.Eventually.finite_range (b := .pi (Sum.elim .proj fun _ ↦ 0)) <|
    (Place.hasFiniteSupport_ord x).subset fun w ↦ mt (by simp +contextual [funext_iff])
  hasFiniteSupport_side :=
    (Place.hasFiniteSupport_ord x).subset fun w ↦ mt (by simp +contextual [funext_iff])
  side_mem w := by simp [ite_mem]
theorem logTangentNorm_le_iff : logTangentNorm x w ξ ≤ ρ ↔
    ∃ c : k, w.abs c ≤ exp w.valueGroupStep * ρ ∧ ∀ l, w.abs (ξ l - c * w.ord (x l)) ≤ ρ := by
  obtain neg | hρ := lt_or_ge ρ 0
  · exact iff_of_false (neg.trans_le (apply_nonneg ..)).not_ge fun ⟨c, le, _⟩ ↦ by
      linarith [w.abs.nonneg c, mul_neg_of_pos_of_neg (exp_pos w.valueGroupStep) neg]
  set e : ι → k := fun l ↦ w.ord (x l)
  have box : logTangentNorm x w ξ ≤ ρ ↔
    (∀ l, w.abs (ξ l) ≤ exp (if w.abs (e l) = 1 then w.valueGroupStep else 0) * ρ) ∧
      ∀ l m, w.abs (e m * ξ l - e l * ξ m) ≤ ρ := by
    simp [AdelicNorm.le_iff _ hρ, logTangentNorm, e]
  refine box.trans ⟨fun ⟨le, parallel⟩ ↦ ?_, fun ⟨c, pole_le, le⟩ ↦ ?_⟩
  ·
    by_cases! unit : ∃ j, w.abs (e j) = 1
    · obtain ⟨j, unit⟩ := unit
      have ne : e j ≠ 0 := fun zero ↦ by simp [zero] at unit
      have rest (l) : ξ l - ξ j / e j * e l = (e j * ξ l - e l * ξ j) / e j := by field
      refine ⟨ξ j / e j, by simpa [unit] using le j, fun l ↦ ?_⟩
      rw [rest, map_div₀, unit, div_one]
      exact parallel l j
    ·
      exact ⟨0, by simpa using by positivity, by simpa [unit] using le⟩
  obtain v | v := w
  · simpa [e, Place.ord, hρ] using le
  have add_le := Place.isNonarchimedean_abs_finite v
  have le_one (l) : (Place.finite v).abs (e l) ≤ 1 := by
    simpa using (Place.finite v).abs.intCast_le_pow_arch _
  refine ⟨fun l ↦ ?_, fun l m ↦ ?_⟩
  ·
    have sum_le : (Place.finite v).abs (ξ l) ≤ max ρ
      ((Place.finite v).abs (e l) * exp (Place.finite v).valueGroupStep * ρ) := by
      grw [← sub_add_cancel (ξ l) (c * e l), add_le _ _, le, map_mul, pole_le, ← mul_rotate]
    split_ifs with unit
    ·
      simpa [unit, le_mul_of_one_le_left, hρ, Place.valueGroupStep_nonneg] using sum_le
    ·
      grw [sum_le, Place.abs_le_exp_neg_valueGroupStep _ ((le_one l).lt_of_ne unit)]
      simp [← exp_add]
  ·
    have term_le (l m) : (Place.finite v).abs (e m * (ξ l - c * e l)) ≤ ρ := by
      grw [map_mul, le_one, le, one_mul]
    rw [show e m * ξ l - e l * ξ m = e m * (ξ l - c * e l) - e l * (ξ m - c * e m) by ring]
    exact add_le.abs_sub_le (term_le l m) (term_le m l)
theorem logTangentNorm_le_of_forall_le (hξ : ∀ l, w.abs (ξ l) ≤ ρ) (hρ : 0 ≤ ρ := by positivity) :
    logTangentNorm x w ξ ≤ ρ :=
  logTangentNorm_le_iff.2 ⟨0, by simpa using by positivity, by simpa⟩
theorem abs_le_logTangentNorm {l : ι} (hl : w.ord (x l) = 0) :
    w.abs (ξ l) ≤ logTangentNorm x w ξ := by
  obtain ⟨c, -, near⟩ := logTangentNorm_le_iff.1 (le_refl (logTangentNorm x w ξ))
  simpa [hl] using near l
theorem abs_sub_le_logTangentNorm {v : HeightOneSpectrum (𝓞 k)} {l m : ι}
    (eq : (Place.finite v).abs (x l) = (Place.finite v).abs (x m)) :
    (Place.finite v).abs (ξ l - ξ m) ≤ logTangentNorm x (.finite v) ξ := by
  have ord_eq : (Place.finite v).ord (x l) = (Place.finite v).ord (x m) := by
    simpa [Place.log_abs_finite, (Place.valueGroupStep_finite_pos v).ne'] using! congrArg log eq
  obtain ⟨c, -, near⟩ := logTangentNorm_le_iff.1 (le_refl (logTangentNorm x (.finite v) ξ))
  simpa [ord_eq] using (Place.isNonarchimedean_abs_finite v).abs_sub_le (near l) (near m)
theorem logTangentNorm_comp_le (j : κ → ι) :
    logTangentNorm (x ∘ j) w (ξ ∘ j) ≤ logTangentNorm x w ξ := by
  obtain ⟨c, pole_le, near⟩ := logTangentNorm_le_iff.1 (le_refl (logTangentNorm x w ξ))
  exact logTangentNorm_le_iff.2 ⟨c, pole_le, fun l ↦ near (j l)⟩
theorem abs_le_exp_valueGroupStep_mul_logTangentNorm (l : ι) :
    w.abs (ξ l) ≤ exp w.valueGroupStep * logTangentNorm x w ξ := by
  have side_le : (logTangentNorm x).side w (.inl l) ≤ w.valueGroupStep := by
    simp [logTangentNorm, apply_ite (· ≤ w.valueGroupStep), w.valueGroupStep_nonneg]
  grw [← side_le]
  exact (logTangentNorm x).abs_forms_le (.inl l)
theorem abs_le_exp_abs_log_mul_logTangentNorm (l : ι) :
    w.abs (ξ l) ≤ exp |log (w.abs (x l))| * logTangentNorm x w ξ := by
  obtain step_le | lt := le_or_gt w.valueGroupStep |log (w.abs (x l))|
  · grw [abs_le_exp_valueGroupStep_mul_logTangentNorm (x := x), step_le]
  have order_zero : w.ord (x l) = 0 := by
    simpa using Place.natAbs_ord_lt_of_abs_log_lt (n := 1) (by simpa)
  grw [abs_le_logTangentNorm order_zero, ← one_le_exp (abs_nonneg _), one_mul]
theorem abs_le_exp_torusLocalHeight_mul (l : ι) :
    w.abs (ξ l) ≤ exp (torusLocalHeight x w) * logTangentNorm x w ξ := by
  grw [abs_le_exp_abs_log_mul_logTangentNorm (x := x), abs_log_le_torusLocalHeight]
theorem abs_mul_le_logTangentNorm {l : ι} (hx : w.abs (x l) ≤ 1) :
    w.abs (x l * ξ l) ≤ logTangentNorm x w ξ := by
  have le_one : w.abs (x l) * exp |log (w.abs (x l))| ≤ 1 := by
    simpa using w.abs_mul_mul_exp_abs_log_div_le (a := 1) (by simp) hx
  grw [map_mul, abs_le_exp_abs_log_mul_logTangentNorm (ξ := ξ), ← mul_assoc, le_one, one_mul]
theorem isFormOfHeightLE_proj (x : ι → k) (l : ι) :
    (logTangentNorm x).IsFormOfHeightLE ⊤ (2 * absLogHeight₁ (x l)) (.proj l) :=
  ⟨fun w ↦ |log (w.abs (x l))|,
    (Place.hasFiniteSupport_log_abs (x l)).comp (show |(0 : ℝ)| = 0 from abs_zero),
    (placeAverage_abs_log_abs _).le,
    fun _ _ _ ↦ abs_le_exp_abs_log_mul_logTangentNorm l⟩
theorem height_supNorm_le (T : Submodule k (ι → k)) :
    (AdelicNorm.supNorm k ι).height T ≤ (logTangentNorm x).height T +
      Fintype.card ι * (2 * ∑ l, absLogHeight₁ (x l) + Fintype.card ι) := by
  set N := logTangentNorm x
  set N' := AdelicNorm.supNorm k ι
  set s := 2 * ∑ l, absLogHeight₁ (x l)
  let μ := torusLocalHeight x
  have hμ : IsEffectiveOfDegreeLE s μ := isEffectiveOfDegreeLE_torusLocalHeight x
  have bounded (w ξ) : N' w ξ ≤ exp (μ w) * N w ξ :=
    (AdelicNorm.supNorm_apply_le_iff w).2 abs_le_exp_torusLocalHeight_mul
  simpa using N.height_sub_le_of_bounded N' (a := .id) (p := .id) (U := ⊥) (H := T) hμ bot_le
    le_rfl fun w ξ ↦ ⟨0, rfl, by simpa using bounded w ξ⟩
abbrev IsShort (x : ι → k) (L : ℝ) (u : ι → k) : Prop := (logTangentNorm x).IsShort L (u / x)
variable {T T' : Submodule k (ι → k)} {L L' : ℝ}
variable (κ x T L) in
def HasShortFamily : Prop :=
  ∃ (u : κ → ι → k) (ℓ : κ → ℝ), LinearIndependent k (u · / x) ∧
    (∀ s, u s ∈ T ∧ IsShort x (ℓ s) (u s)) ∧ ∑ s, ℓ s ≤ L
theorem HasShortFamily.mono (h : HasShortFamily κ x T L) (le : L ≤ L') (hT : T ≤ T' := by rfl) :
    HasShortFamily κ x T' L' :=
  have ⟨u, ℓ, independent, short, sum_le⟩ := h
  ⟨u, ℓ, independent, fun s ↦ (short s).imp_left (@hT _), sum_le.trans le⟩
theorem HasShortFamily.exists_finrank_eq_height_le (h : HasShortFamily κ x T L) :
    ∃ U ≤ T.map (.mulLeft k x⁻¹), finrank k U = Fintype.card κ ∧
      (logTangentNorm x).height U ≤ L + Fintype.card κ ^ 2 := by
  obtain ⟨u, _, independent, short, sum_le⟩ := h
  have mem (s) : u s / x ∈ T.map (.mulLeft k x⁻¹) := ⟨u s, (short s).1, inv_mul_eq_div ..⟩
  refine ⟨_, Submodule.span_le.2 (Set.range_subset_iff.2 mem), finrank_span_eq_card independent, ?_⟩
  grw [AdelicNorm.height_le_sum independent fun s ↦ (short s).2, sum_le]
variable {F σ : Type} [Field F] [Fintype σ] {g g' : ℕ} {x : σ → F} {S S' : Set F}
variable (g x) in
noncomputable abbrev logTangentSpace (S : Set F := ∅) : Submodule F (σ → F) :=
  (Size.relationTangentSpace g x S).map (.mulLeft F x⁻¹)
theorem logTangentSpace_anti (le : g' ≤ g) (subset : S' ⊆ S) :
    logTangentSpace g x S ≤ logTangentSpace g' x S' :=
  Submodule.map_mono (Size.relationTangentSpace_anti le subset)
end LogTangent
end

-- New.Vojta.TangentVectors.Congruence
section
open MvPolynomial NumberField AdelicNorm Real Fintype Module Size Matrix Submodule
open Subring (logHouseBall)
noncomputable section
namespace LogTangent
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {P : ShortTangentParameters (ι ⊕ ι)}
  {f : ι → MvPolynomial ι (𝓞 F)} {x δ : ι → F} {Λ W ℓ t : ℝ} {q q' : ℕ+}
def IsPrimeTo (a : F) (q : ℕ+) : Prop := ∀ w : Place F, w.abs q < 1 → a ≠ 0 → w.abs a = 1
theorem IsPrimeTo.abs_le_one {a : F} (coprime : IsPrimeTo a q) {w : Place F} (above : w.abs q < 1) :
    w.abs a ≤ 1 := by
  by_cases zero : a = 0 <;> simp [zero, coprime w above]
theorem IsPrimeTo.prod {a : F} {α : Type*} {q : α → ℕ+} (coprime : ∀ i, IsPrimeTo a (q i))
    (s : Finset α) : IsPrimeTo a (∏ i ∈ s, q i) := fun w above ↦ by
  obtain ⟨i, lt⟩ : ∃ i, w.abs (q i) < 1 := by
    contrapose! above
    simpa using Finset.one_le_prod₀ fun i _ ↦ above i
  exact coprime i w lt
theorem arch_eq_zero_of_above {w : Place F} (above : w.abs q < 1) : w.arch = 0 := by
  cases w <;> simp_all
variable (f x) in
def IsTangentModulo (q : ℕ+) (δ : ι → F) : Prop :=
  ∀ w : Place F, w.abs q < 1 → ∀ i, w.abs (derivAlong x δ (f i)) ≤ w.abs q
theorem IsTangentModulo.of_dvd (congruent : IsTangentModulo f x q' δ) (dvd : q ∣ q') :
    IsTangentModulo f x q δ := fun w above i ↦ by
  obtain ⟨d, rfl⟩ := dvd
  have le : w.abs (q * d : ℕ+) ≤ w.abs q := by
    grw [PNat.mul_coe, Nat.cast_mul, map_mul, w.abs.natCast_le_pow_arch d]
    simp [arch_eq_zero_of_above above]
  exact (congruent w (le.trans_lt above) i).trans le
theorem exists_mem_zariskiTangentSpace_of_isTangentModulo {m : ℕ} (lt : card ι < m)
    {δ : Fin m → ι → F} {q : Fin m → ℕ+} (ht : 0 ≤ t)
    (height_le : ∀ i l, absLogHeight₁ (δ i l) ≤ t) (large : ∀ i, m ^ 2 * (t + 1) < log (q i))
    (coprime : ∀ i k, IsPrimeTo (derivAlong x (δ i) (f k)) (q i))
    (congruent : ∀ i j, i < j → IsTangentModulo f x (q i) (δ j)) :
    ∃ i, δ i ∈ zariskiTangentSpace (.range f) x := by
  obtain ⟨y, y_mem, y_ne⟩ := exists_mem_ne_zero_of_ne_bot <|
    (of δ)ᵀ.mulVecLin.ker_ne_bot_of_finrank_lt (by simpa)
  obtain ⟨c, c_ne, relation, small⟩ := exists_ne_zero_mulVec_eq_zero_absLogHeight_le
    (A := (of δ)ᵀ) (by positivity) (fun l ↦ (absLogHeight_le_affineAbsLogHeight _).trans <|
      affineAbsLogHeight_le_mul (card_fin m).le (height_le · l))
    y_ne y_mem
  obtain ⟨i, first⟩ := exists_minimal_of_wellFoundedLT (c · ≠ 0) (Function.ne_iff.1 c_ne)
  have combination : δ i = -∑ j ∈ .Ioi i, (c j / c i) • δ j := by
    have sum_eq : ∑ j ∈ .Ici i, c j • δ j = 0 := by
      rw [Finset.sum_subset (Finset.subset_univ _) fun j _ earlier ↦
        smul_eq_zero_of_left (not_not.1 (first.not_prop_of_lt (by simpa using earlier))) _]
      rwa [mulVec_transpose, vecMul_eq_sum] at relation
    rw [← Finset.add_sum_Ioi_eq_sum_Ici, add_eq_zero_iff_eq_neg,
      ← eq_inv_smul_iff₀ first.prop] at sum_eq
    simpa [Finset.smul_sum, smul_smul, div_eq_inv_mul] using sum_eq
  refine ⟨i, ?_⟩
  rintro _ ⟨k, rfl⟩ -
  by_contra not_tangent
  let size (w : Place F) := log⁺ (⨆ j, w.abs (c j / c i))
  have pole (w : Place F) : w.abs (q i : F)⁻¹ ≤ exp (size w) := by
    rw [map_inv₀, inv_le_iff_one_le_mul₀ (w.abs.pos (by simp))]
    obtain above | away := lt_or_ge (w.abs (q i)) 1
    · have term_le (j) (mem : j ∈ Finset.Ioi i) :
          w.abs (c j / c i * derivAlong x (δ j) (f k)) ≤ exp (size w) * w.abs (q i) := by
        grw [map_mul, w.abs_le_exp_posLog_iSup (c · / c i) j,
          congruent i j (by simpa using mem) w above]
      calc 1 = w.abs (derivAlong x (δ i) (f k)) := (coprime i k w above not_tangent).symm
        _ = w.abs (∑ j ∈ .Ioi i, c j / c i * derivAlong x (δ j) (f k)) := by simp [combination]
        _ ≤ _ := by
            simpa [arch_eq_zero_of_above above] using
              w.abs.sum_le_card_pow_arch_mul (by positivity) term_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_exp posLog_nonneg) away
  refine (large i).not_ge ?_
  calc log (q i) = absLogHeight₁ (q i : F)⁻¹ := by rw [absLogHeight₁_inv, absLogHeight₁_natCast]
    _ ≤ affineAbsLogHeight (c · / c i) := by
        rw [affineAbsLogHeight_eq_placeAverage]
        exact absLogHeight₁_le_placeAverage (fun _ ↦ posLog_nonneg) pole
          (Place.hasFiniteSupport_log_iSup_abs (c · / c i)).posLog
    _ ≤ absLogHeight c := affineAbsLogHeight_div_le_absLogHeight c id i
    _ ≤ m ^ 2 * (t + 1) := by
        grw [small, card_fin, log_le_self m.cast_nonneg]
        linarith
variable (P f x Λ W ℓ) in
structure IsZeroOfBoundedHeight : Prop where
  nonneg : 0 ≤ Λ
  size : ∀ l, f l ∈ smallPolysOver P.H (logHouseBall ⊤ Λ) ι
  root : ∀ l, aeval x (f l) = 0
  length_le : ℓ + (card (ι ⊕ ι) + 2) * (4 * ∑ l, absLogHeight₁ (x l)) ≤ W / (card ι + 1) ^ 3
  le_mul_length : W ≤ P.precision * ℓ
  large : P.atlasSize * (Λ + logDegreeRootDiscr F) ≤ W
namespace IsZeroOfBoundedHeight
variable (Z : IsZeroOfBoundedHeight P f x Λ W ℓ)
include Z
theorem mul_logDegreeRootDiscr_le {c : ℕ} (hc : c ≤ P.atlasSize) :
    c * logDegreeRootDiscr F ≤ W := by
  have one_le := one_le_logDegreeRootDiscr F
  grw [← Z.large, hc, ← Z.nonneg, zero_add]
theorem natCast_le {c : ℕ} (hc : c ≤ P.atlasSize) : c ≤ W :=
  (le_mul_of_one_le_right c.cast_nonneg (one_le_logDegreeRootDiscr F)).trans
    (Z.mul_logDegreeRootDiscr_le hc)
theorem heightBound_pos : 0 < W := (P.growthScale.cast_pos 10).trans_le (Z.natCast_le le_rfl)
theorem length_pos : 0 < ℓ :=
  pos_of_mul_pos_right (Z.heightBound_pos.trans_le Z.le_mul_length) P.precision.cast_nonneg
theorem div_le : W / (card ι + 1) ^ 3 ≤ W :=
  div_le_self Z.heightBound_pos.le (by simp [one_le_pow₀])
theorem height_le : 4 * ∑ l, absLogHeight₁ (x l) ≤ W := by
  nlinarith [Z.length_le.trans Z.div_le, sum_absLogHeight₁_nonneg x,
    (card (ι ⊕ ι)).cast_nonneg (α := ℝ), Z.length_pos]
theorem absLogHeight₁_derivAlong_le (le : ∀ l, absLogHeight₁ (δ l) ≤ W) (i) :
    absLogHeight₁ (derivAlong x δ (f i)) ≤ P.growthScale 3 * ((card ι + 2) * W) := by
  let D : MvPolynomial (ι ⊕ ι) (𝓞 F) := ∑ l, X (.inr l) * rename .inl (pderiv l (f i))
  have size : D ∈ smallPolysOver (P.growthScale 3) (logHouseBall ⊤ Λ) (ι ⊕ ι) := by
    have mem := smallPolysOver_mono P.H_le_growthScale_zero subset_rfl (Z.size i)
    (focus have := (fun l ↦ rename_mem_smallPolysOver (pderiv_mem_smallPolysOver mem l) (Sum.inl (β := ι))); have := (P.card_right_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply sum_mem_smallPolyValues); apply GrowthScale.le_two_pow_of_le; simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply mul_mem_smallPolyValues); refine mem_smallPolyValues_of_mem ?_; simp [*]; (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
  have Λ_le : Λ + 1 ≤ W := by
    nlinarith only [Z.large, Z.nonneg, one_le_logDegreeRootDiscr F, P.growthScale.one_le_cast 10]
  calc _ = absLogHeight₁ (aeval (Sum.elim x δ) D) := by simp [D, derivAlong_apply, aeval_rename]
    _ ≤ P.growthScale 3 * (∑ l, absLogHeight₁ (x l) + ∑ l, absLogHeight₁ (δ l) + (Λ + 1)) := by
        grw [absLogHeight₁_aeval_le_of_mem_smallPolysOver Z.nonneg size, affineAbsLogHeight_le_sum]
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, le_refl]
    _ ≤ _ := by
        gcongr
        grw [le, Λ_le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith [Z.height_le, Z.heightBound_pos]
theorem exists_isPrimeTo (height_le : ∀ l, absLogHeight₁ (δ l) ≤ W) :
    ∃ q : ℕ+, (∃ b, q = b ^ P.exponentBound) ∧
      log q ∈ Set.Ioc (2 * W / (card ι + 1)) (4 * W / (card ι + 1)) ∧
      ∀ o, IsPrimeTo (Sum.elim x (fun i ↦ derivAlong x δ (f i)) o) q := by
  have W_pos := Z.heightBound_pos
  have r_le := P.exponentBound_le_growthScale_zero
  have card_le := P.card_right_le_growthScale_zero
  set r := P.exponentBound
  set n := card ι
  set y := Sum.elim x fun i ↦ derivAlong x δ (f i)
  let R := (n + 1) * r
  let Y := W / R
  have R_pos : (0 : ℝ) < R := mod_cast Nat.mul_pos n.succ_pos P.exponentBound_pos
  have field_le : logDegreeRootDiscr F ≤ Y :=
    (le_div_iff₀' R_pos).2 (Z.mul_logDegreeRootDiscr_le (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
  let B := P.growthScale 3 * (n + 2)
  let A := 4 * n * B + 1
  have large : A * R ^ 2 ≤ W := mod_cast Z.natCast_le (c := A * R ^ 2) (by (focus (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega)))
  have degree_le := calc 2 * ∑ o, absLogHeight₁ (y o)
    _ = 2 * (∑ l, absLogHeight₁ (x l) + ∑ i, absLogHeight₁ (derivAlong x δ (f i))) := by simp [y]
    _ ≤ A * W / 2 := by
        grw [Z.absLogHeight₁_derivAlong_le height_le]
        push_cast [A, B, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith [Z.height_le]
    _ ≤ W / R ^ 2 * W / 2 := by grw [(le_div_iff₀ (by positivity)).2 large]
    _ = Y ^ 2 / 2 := by ring
    _ ≤ exp Y := pow_div_factorial_le_exp _ (by positivity) 2
  obtain ⟨b, log_mem : log b ∈ Set.Ioc (2 * Y) (4 * Y),
      avoids : ∀ w, w.valueGroupStep ≤ torusLocalHeight y w → 1 ≤ w.abs b⟩ :=
    exists_natCast_log_mem_Ioc_coprime field_le
      ((isEffectiveOfDegreeLE_torusLocalHeight y).mono degree_le)
  refine ⟨b ^ r, ⟨b, rfl⟩, ?_, fun o w above ne ↦ ?_⟩
  ·
    have r_pos : (0 : ℝ) < r := mod_cast P.exponentBound_pos
    simpa [Y, R, ← div_div, ← mul_div_assoc, div_lt_iff₀' r_pos, le_div_iff₀' r_pos] using log_mem
  by_contra not_unit : w.abs (y o) ≠ 1
  have step_le : w.valueGroupStep ≤ torusLocalHeight y w :=
    (w.valueGroupStep_le_abs_log ne not_unit).trans (abs_log_le_torusLocalHeight y w o)
  exact above.not_ge (by simpa using one_le_pow₀ (avoids w step_le))
theorem exists_modulus : ∃ q : ℕ+, (∃ b, q = b ^ P.exponentBound) ∧
    log q ∈ Set.Icc (2 * W) (4 * W) ∧ (∀ l, IsPrimeTo (x l) q) ∧
      ∀ δ, (∀ l, absLogHeight₁ (δ l) ≤ W / (card ι + 1) ^ 3) →
        IsTangentModulo f x q δ → δ ∈ zariskiTangentSpace (.range f) x := by
  set n := card ι
  set t := W / (n + 1) ^ 3
  set K := zariskiTangentSpace (.range f) x
  have W_pos := Z.heightBound_pos
  let S (q : ℕ+) := {δ : ι → F | (∀ l, absLogHeight₁ (δ l) ≤ t) ∧ IsTangentModulo f x q δ}
  have witness (q) : ∃ δ ∈ S q, δ ∈ K → S q ⊆ K := by
    by_cases good : S q ⊆ K
    · exact ⟨0, ⟨fun _ ↦ by simpa using by positivity, by simp [IsTangentModulo]⟩, fun _ ↦ good⟩
    · exact (Set.not_subset.1 good).imp fun δ ⟨mem, notMem⟩ ↦ ⟨mem, notMem.elim⟩
  choose δ δ_mem witness using witness
  choose factor power log_mem coprime using fun q ↦
    Z.exists_isPrimeTo fun l ↦ ((δ_mem q).1 l).trans Z.div_le
  have large (q) : (n + 1 : ℕ) ^ 2 * (t + 1) < log (factor q) := by
    have dim_le : (n + 1) ^ 3 ≤ W := mod_cast Z.natCast_le (c := (n + 1) ^ 3) <| by
      (focus have := (P.card_right_le_growthScale_zero); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; exact GrowthScale.le_dim_of_le_add_two (by omega)))
    have mul_eq : (n + 1) ^ 3 * t = W := by simp [t, field]
    refine (log_mem q).1.trans_le' ((le_div_iff₀ (by positivity)).2 ?_)
    push_cast
    linarith
  obtain ⟨q, q_eq⟩ : ∃ q : ℕ → ℕ+, ∀ i, q i = ∏ j ∈ .range i, factor (q j) :=
    ⟨Nat.rec 1 fun _ q ↦ q * factor q, fun i ↦ by
      induction i <;> simp_all [Finset.prod_range_succ]⟩
  have congruent (i j : ℕ) (lt : i < j) : IsTangentModulo f x (factor (q i)) (δ (q j)) := by
    refine (δ_mem (q j)).2.of_dvd ?_
    rw [q_eq j]
    exact Finset.dvd_prod_of_mem _ (by simpa)
  obtain ⟨i, tangent⟩ : ∃ i : Fin (n + 1), δ (q i) ∈ K :=
    exists_mem_zariskiTangentSpace_of_isTangentModulo n.lt_add_one (by positivity)
      (fun i ↦ (δ_mem (q i)).1) (fun i ↦ large (q i)) (fun i k ↦ coprime (q i) (.inr k))
      (congruent · ·)
  refine ⟨∏ j ∈ .range (n + 1), factor (q j), ?_, ?_,
    fun l ↦ .prod (fun j ↦ coprime (q j) (.inl l)) _, fun ε small congruent ↦ ?_⟩
  ·
    choose b eq_pow using power
    exact ⟨∏ j ∈ .range (n + 1), b (q j), by simp [eq_pow, Finset.prod_pow]⟩
  · rw [Finset.PNat.coe_prod, Nat.cast_prod, log_prod (by simp)]
    constructor
    · grw [← (log_mem _).1]
      simp [field]
    · grw [(log_mem _).2]
      simp [field]
  · refine witness (q i) tangent ⟨small, congruent.of_dvd ?_⟩
    rw [q_eq i]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (by simp)
end IsZeroOfBoundedHeight
end LogTangent
end
end


-- New.Vojta.RootVelocity.ShortOverSubfield
section
open NumberField IsDedekindDomain Real LogTangent Module
open scoped Nat
variable {k F ι τ : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] [Fintype ι]
theorem NumberField.Place.exists_mul_ord_algebraMap_eq (w : Place F) {d : ℕ}
    (hd : finrank k F ≤ d) :
    ∃ m : F, w.abs m ≤ 1 ∧ ∀ a : k, m * w.ord (algebraMap k F a) = d ! * (w.under k).ord a := by
  obtain w | p := w
  · exact ⟨0, by simp [Place.ord]⟩
  let e := p.asIdeal.ramificationIdx (𝓞 k)
  obtain ⟨m, eq⟩ : e ∣ d ! :=
    Nat.dvd_factorial (Ideal.ramificationIdx_pos ..) (p.ramificationIdx_le_finrank.trans hd)
  exact ⟨m, by simpa using (Place.finite p).abs.natCast_le_pow_arch m,
    by simp [eq, e, Place.ord, p.ord_algebraMap, mul_left_comm, mul_assoc]⟩
namespace Vojta
variable (k) in
structure IsShortOver (ℓ : τ → ℝ) (x : ι → F) (u : τ → ι → F) : Prop where
  logTangentNorm_le (w : Place F) (a) : logTangentNorm x w (u a / x) ≤ exp
    ((w.under k).valueGroupStep - w.valueGroupStep + w.arch * ℓ a)
  rank_one (p) : ∃ (r : τ → F) (ξ : ι → F), ∀ a l,
  (Place.finite p).abs (u a l / x l - r a * ξ l) ≤ 1
variable {ℓ ℓ' : τ → ℝ} {x : ι → F} {u : τ → ι → F}
theorem isShortOver_self (short : ∀ a, IsShort x (ℓ a) (u a)) : IsShortOver F ℓ x u where
  logTangentNorm_le w a := by simpa [w.under_self] using short a w
  rank_one p := by
    choose r _ integral using fun a ↦ logTangentNorm_le_iff.1 (short a (.finite p))
    exact ⟨r, fun l ↦ (Place.finite p).ord (x l), by simpa using integral⟩
namespace IsShortOver
variable (h : IsShortOver k ℓ x u)
include h
theorem mono (le : ℓ ≤ ℓ') : IsShortOver k ℓ' x u :=
  { h with logTangentNorm_le w a := by grw [h.logTangentNorm_le, le a] }
theorem abs_div_le (w : Place F) (a : τ) (l : ι) :
    w.abs (u a l / x l) ≤ exp ((w.under k).valueGroupStep + w.arch * ℓ a) := by
  grw [← Pi.div_apply, abs_le_exp_valueGroupStep_mul_logTangentNorm (x := x), h.logTangentNorm_le,
    ← exp_add, ← add_assoc, add_sub_cancel]
theorem abs_div_le_exp_abs_log (w : Place F) (a : τ) (l : ι) : w.abs (u a l / x l) ≤
    exp (|log (w.abs (x l))| + ((w.under k).valueGroupStep - w.valueGroupStep + w.arch * ℓ a)) := by
  grw [← Pi.div_apply, abs_le_exp_abs_log_mul_logTangentNorm (x := x), h.logTangentNorm_le,
    ← exp_add]
theorem abs_det_le {κ : Type} [Fintype κ] [DecidableEq κ] (p) (a : κ → τ) (l : κ → ι) {B : ℝ}
    (one_le : 1 ≤ B) (le : ∀ i j, (Place.finite p).abs (u (a i) (l j) / x (l j)) ≤ B) :
    (Place.finite p).abs (Matrix.of fun i j ↦ u (a i) (l j) / x (l j)).det ≤ B :=
  have ⟨_, _, integral⟩ := h.rank_one p
  (Place.isNonarchimedean_abs_finite p).apply_det_le_of_sub_mul one_le (fun _ _ ↦ integral ..) le
end IsShortOver
end Vojta
end

-- Lib.Hermitian.SymmetricSpace.HodgeBound
section
open Matrix Complex Filter
namespace LieLattice
variable {n : ℕ} {L : LieLattice n} {σ : GrowthScale} {s : ℕ} {𝕜 : Type} [RCLike 𝕜]
theorem exists_sizeLE (L : LieLattice n) : ∃ g, L.SizeLE g :=
  have ⟨b, le⟩ := Finite.exists_le fun ((i, j, k) : Fin n × Fin n × Fin n) ↦ (L.c i j k).natAbs
  ⟨max n b, le_max_left .., fun i j k ↦ le_max_of_le_right (le (i, j, k))⟩
theorem eventually_sizeLE (L : LieLattice n) (σ : GrowthScale) :
    ∀ᶠ s in atTop, L.SizeLE (σ.dim s) :=
  have ⟨g, size⟩ := L.exists_sizeLE
  (eventually_ge_atTop g).mono fun _ le ↦ size.mono (GrowthScale.le_dim_of_le_add_two (by omega))
structure SizeIn (L : LieLattice n) (σ : GrowthScale) (s : ℕ) : Prop extends L.SizeLE (σ s) where
  rank_le : n ≤ σ.dim s
theorem SizeIn.mono {t : ℕ} (size : L.SizeIn σ s) (le : s ≤ t) : L.SizeIn σ t :=
  ⟨size.toSizeLE.mono (σ.mono le), σ.le_dim_of_level_le size.rank_le le⟩
theorem SizeLE.sizeIn (size : L.SizeLE (σ.dim s)) : L.SizeIn σ s :=
  ⟨size.mono (σ.dim_le_size s), size.dim_le⟩
theorem SizeLE.sizeIn_succ (size : L.SizeLE (σ s)) (hσ : σ.Absorbs id) : L.SizeIn σ (s + 1) :=
  (size.mono (hσ.le_dim_succ_of_le_size le_rfl)).sizeIn
variable (size : L.SizeLE (σ s))
include size
theorem SizeLE.natAbs_killing_le (i j : Fin n) : (L.killing ℤ i j).natAbs ≤ σ (s + 3) := by
  have dim_le := size.dim_le
  calc _ = (∑ k : Fin n × Fin n, L.c i k.1 k.2 * L.c j k.2 k.1).natAbs := by
        simp [killing, trace, Matrix.mul_apply, Fintype.sum_prod_type]
    _ ≤ σ (s + 3) := by (focus have := (size.natAbs_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply natAbs_le_iff_norm_le.2); (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.mul_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply natAbs_le_iff_norm_le.1); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
theorem SizeLE.abs_killing_le (i j : Fin n) : |L.killing ℝ i j| ≤ σ (s + 3) :=
  Int.natAbs_le_iff_abs_cast_le.1 (size.natAbs_killing_le i j)
open scoped Matrix.Norms.Operator in
theorem SizeLE.norm_ad_le_growthScale (Z : Fin n → 𝕜) : ‖L.ad 𝕜 Z‖ ≤ σ (s + 2) * ‖Z‖ := by
  have dim_le := size.dim_le
  have constant_le (k i j : Fin n) : ‖(L.c k i j : 𝕜)‖ ≤ σ s := by
    rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal]
    exact Int.natAbs_le_iff_abs_cast_le.1 (size.natAbs_le k i j)
  have basis_le (k) : ‖(L.c k).map (Int.cast : ℤ → 𝕜)‖ ≤ Fintype.card (Fin n) * σ s :=
    linfty_opNorm_le_card_mul (by positivity) (constant_le k)
  grw [ad_eq_sum, norm_sum_smul_le_card_mul basis_le]
  gcongr
  (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); positivity))
omit size
theorem SizeIn.abs_inv_killing_le (size : L.SizeIn σ s) (i j : Fin n) :
    |(L.killing ℝ)⁻¹ i j| ≤ σ (s + 6) := by
  rw [← L.map_killing (Int.castRingHom ℝ)]
  exact (abs_inv_apply_le_growthScale (by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) size.natAbs_killing_le i j).trans
    (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))
open scoped Matrix.Norms.Operator in
theorem SizeIn.trace_map_mul_le (size : L.SizeIn σ s) {y} (hy : y ∈ L.periodPoints)
    {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : (Fin n → ℝ) →ₗ[ℝ] Matrix κ κ ℝ}
    (lie : ∀ x z, ρ ⁅x, z⁆ = ρ x * ρ z - ρ z * ρ x) (card : Fintype.card κ ≤ σ s)
    (entry_le : ∀ i a b, |ρ (Pi.single i 1) a b| ≤ σ s) (x) :
    (ρ x * -ρ (L.cartanInvolution y *ᵥ x)).trace ≤ σ (s + 10) * L.hodgeNormSq y x := by
  have hL := isKilling_of_mem_periodPoints hy
  let T := traceForm ρ
  let C := (L.killing ℝ)⁻¹ * T
  have invariant := transpose_ad_mul_traceForm lie y
  have gram : L.hodgeForm y * C = -(T * L.cartanInvolution y) := by
    have := (hL.isUnit_killing ℝ).invertible
    rw [hodgeForm_eq_transpose_mul, neg_mul, mul_assoc, mul_inv_cancel_left_of_invertible,
      transpose_cartanInvolution_mul invariant]
  have symm : (L.hodgeForm y * C).IsSymm :=
    gram ▸ (isSymm_mul_cartanInvolution (isSymm_traceForm ρ) invariant).neg
  have adjoint : Cᵀ * L.hodgeForm y = L.hodgeForm y * C := by
    simpa only [IsSymm, transpose_mul _ C, (L.isSymm_hodgeForm y).eq] using symm
  have T_le (i j) : |T i j| ≤ σ (s + 6) := show |∑ a, ∑ b, ρ _ a b * ρ _ b a| ≤ _ by (focus open Size in (simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply norm_sum_le_size); (try unfold smallPolysOver at *); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
  have C_le (i j) : |C i j| ≤ σ (s + 9) := show |∑ k, _ * T k j| ≤ _ by
    (focus have := (size.dim_le); have := (size.abs_inv_killing_le); open Size in ((try unfold smallPolysOver at *); simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast, ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast, Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]; (with_reducible apply norm_sum_le_size); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible intro _); (with_reducible intro _); (with_reducible apply le_trans); (with_reducible apply norm_mul_le); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible rw [Real.norm_eq_abs]); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply norm_nonneg)))
  have eigenvalue_le (a) (ha : a ∈ spectrum ℝ C) : a ≤ σ (s + 10) := by
    grw [le_of_abs_le (spectrum.norm_le_norm_mul_of_mem ha), linfty_opNorm_one_le, mul_one,
      linfty_opNorm_le_card_mul (by positivity) C_le]
    (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  simpa [gram, T, neg_mulVec, ← dotProduct_traceForm_mulVec] using!
    hy.2.form_le_of_spectrum_le adjoint eigenvalue_le x
end LieLattice
namespace HermitianDatum
variable {n : ℕ} {D : HermitianDatum n} {x y : Fin n → ℝ} {g : Matrix (Fin n) (Fin n) ℝ}
  {σ : GrowthScale} {s : ℕ}
theorem two_mul_dim_le (D : HermitianDatum n) : 2 * D.dim ≤ n :=
  (Nat.mul_div_le _ 2).trans (rank_le_width _)
theorem dim_le_rank : D.dim ≤ n := by linarith [D.two_mul_dim_le]
variable {P : GL (Fin n) ℤ} {X X' κ : ℝ}
variable (D) in
structure IsShortBasis (P : GL (Fin n) ℤ) (y : Fin n → ℝ) (X : ℝ) : Prop where
  mem : y ∈ D.domain
  isComparable : IsComparable X ((D.hodgeForm y).gramCols P.1) 1
theorem hodgeNormSq_act_eq_gramCols (v : Fin n → ℝ) :
    D.hodgeNormSq y (P • v) = v ⬝ᵥ (D.hodgeForm y).gramCols P.1 *ᵥ v := by
  rw [int_smul_def]
  exact (dotProduct_transpose_mul_mul_mulVec ..).symm
namespace IsShortBasis
variable (hP : D.IsShortBasis P y X)
include hP
theorem mono (le : X ≤ X') : D.IsShortBasis P y X' := ⟨hP.mem, hP.isComparable.mono le⟩
theorem mul (γ : D.aut) : D.IsShortBasis (γ * P) (γ • y) X :=
  ⟨act_mem_domain γ hP.mem, by
    simpa only [Units.val_mul, gramCols_mul, transpose_mul_hodgeForm_act_mul] using hP.isComparable⟩
theorem hodgeNormsComparable (hx : D.IsShortBasis P x X') (one_le : 1 ≤ κ) (le : X' * X ≤ κ ^ 2) :
    D.HodgeNormsComparable κ x y := by
  refine ⟨hx.mem, hP.mem, one_le, fun v => ?_⟩
  rw [← smul_inv_smul P (v), hodgeNormSq_act_eq_gramCols, hodgeNormSq_act_eq_gramCols]
  exact (((hx.isComparable.trans hP.isComparable.symm).mono le).le _).1
theorem hodgeNormSq_col_le (j : Fin n) : D.hodgeNormSq y ((↑) ∘ P.1.col j) ≤ X := by
  simpa [gramCols_apply] using! (hP.isComparable.le (Pi.single j 1)).1
theorem hodgeNormSq_act_le (v : Fin n → ℝ) : D.hodgeNormSq y (P • v) ≤ X * n * ‖v‖ ^ 2 := by
  grw [hodgeNormSq_act_eq_gramCols, (hP.isComparable.le v).1, one_mulVec,
    dotProduct_self_le_card_mul_norm_sq, Fintype.card_fin, mul_assoc]
  exact hP.isComparable.nonneg
theorem norm_act_inv_le {w} (hw : D.hodgeNormSq y w ≤ X') (hκ : 0 ≤ κ) (le : X * X' ≤ κ ^ 2) :
    ‖P⁻¹ • w‖ ≤ κ := by
  refine le_of_sq_le_sq ?_ hκ
  set v := P⁻¹ • w
  have sq_le : v ⬝ᵥ v ≤ X * D.hodgeNormSq y (P • v) := by
    simpa [hodgeNormSq_act_eq_gramCols] using (hP.isComparable.le v).2
  grw [pi_norm_sq_le_dotProduct, sq_le, smul_inv_smul, hw, le]
  exact hP.isComparable.nonneg
end IsShortBasis
theorem IsShortBasis.isComparable_one (h : D.IsShortBasis 1 y X) :
    IsComparable X (D.hodgeForm y) 1 := by
  simpa [gramCols] using h.isComparable
section SizeIn
variable (size : D.toLieLattice.SizeIn σ s)
include size
open scoped Matrix.Norms.Operator in
theorem isShortBasis_one (hy : y ∈ D.domain) : D.IsShortBasis 1 y (σ (s + 9) * (1 + ‖y‖) ^ 2) := by
  have rank_le := size.rank_le
  set X := σ (s + 7) * (σ (s + 4) * (1 + ‖y‖) ^ 2) with hX
  have involution : ‖D.cartanInvolution y‖ ≤ σ (s + 4) * (1 + ‖y‖) ^ 2 := calc
    _ ≤ 1 + 2 * σ (s + 2) ^ 2 * ‖y‖ ^ 2 := by
        grw [LieLattice.cartanInvolution, norm_add_le, linfty_opNorm_one_le, norm_smul,
          norm_pow_le' _ two_pos, size.norm_ad_le_growthScale, mul_pow, mul_assoc, Real.norm_two]
    _ ≤ _ := by
        grw [show (2 * σ (s + 2) ^ 2 : ℝ) ≤ σ (s + 4) by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible exact Nat.cast_nonneg _); positivity)]
        nlinarith [norm_nonneg y, σ.one_le_cast (s + 4)]
  have killing : ‖D.killing ℝ‖ ≤ σ (s + 7) :=
    (linfty_opNorm_le_card_mul (by positivity) size.abs_killing_le).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  have inverse : ‖(D.killing ℝ)⁻¹‖ ≤ σ (s + 7) :=
    (linfty_opNorm_le_card_mul (by positivity) size.abs_inv_killing_le).trans (by (focus (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  have le : ‖D.hodgeForm y‖ ≤ X := by
    grw [LieLattice.hodgeForm, norm_neg, norm_mul_le, killing, involution]
  have inv_le : ‖(D.hodgeForm y)⁻¹‖ ≤ X := by
    grw [D.inv_hodgeForm_eq (mem_periodPoints hy), norm_neg, norm_mul_le, inverse,
      involution, mul_comm]
  have entry_le {A : Matrix (Fin n) (Fin n) ℝ} (hA : ‖A‖ ≤ X) (i) : A i i ≤ X :=
    le_of_abs_le ((norm_apply_le_linfty_opNorm A i i).trans hA)
  have trace_le : Fintype.card (Fin n) * X ≤ σ (s + 9) * (1 + ‖y‖) ^ 2 := by
    simp only [hX, ← mul_assoc]
    gcongr
    (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact Nat.cast_nonneg _)))
  refine ⟨hy, ?_⟩
  simpa [gramCols] using (posDef_hodgeForm hy).isComparable_one_of_diag_le_of_inv_diag_le
    (entry_le le) (entry_le inv_le) trace_le (by bound [σ.one_le_cast (s + 9)])
theorem isShortBasis_one_of_mem_domainNormLE (hy : y ∈ D.domainNormLE (σ s)) :
    D.IsShortBasis 1 y (σ (s + 10)) :=
  (isShortBasis_one size hy.1).mono (by (focus have := (hy.2); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible exact GrowthScale.one_le_cast _ _); (with_reducible apply GrowthScale.le_cast_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity)))
theorem norm_le_of_hodgeNormSq_le (hy : y ∈ D.domain) {v : Fin n → ℝ} (hκ : 0 ≤ κ)
    (le : D.hodgeNormSq y v ≤ n * κ ^ 2) : ‖v‖ ≤ σ (s + 9) * (1 + ‖y‖) * κ := by
  have product : σ (s + 9) * (1 + ‖y‖) ^ 2 * (n * κ ^ 2) ≤ (σ (s + 9) * (1 + ‖y‖) * κ) ^ 2 := by
    grw [show (n : ℝ) ≤ σ (s + 9) by (focus have := (size.rank_le); open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))]
    exact le_of_eq (by ring)
  simpa using (isShortBasis_one size hy).norm_act_inv_le le (by positivity) product
theorem hodgeNormsComparable_mul_one_add_norm (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    D.HodgeNormsComparable (σ (s + 9) * (1 + ‖x‖) * (1 + ‖y‖)) x y :=
  (isShortBasis_one size hy).hodgeNormsComparable (isShortBasis_one size hx)
    (by bound [σ.one_le_cast (s + 9)]) (le_of_eq (by ring))
theorem HodgeNormsComparable.norm_right_le_mul_one_add_norm_left
    (h : D.HodgeNormsComparable κ x y) : ‖y‖ ≤ σ (s + 9) * (1 + ‖x‖) * κ := by
  apply norm_le_of_hodgeNormSq_le size h.mem h.pos.le
  grw [h.le, hodgeNormSq_self_le_rank h.mem_right, mul_comm]
theorem IsRealAut.abs_apply_le (hg : D.IsRealAut g) (hy : y ∈ D.domain) (i j : Fin n) :
    |g i j| ≤ σ (s + 9) * ((1 + ‖y‖) * (1 + ‖g *ᵥ y‖)) := by
  have short : D.hodgeNormSq (g *ᵥ y) (g *ᵥ Pi.single j 1) ≤ σ (s + 9) * (1 + ‖y‖) ^ 2 := by
    rw [hg.hodgeNormSq_mulVec]
    simpa [LieLattice.hodgeNormSq] using
      ((isShortBasis_one size hy).isComparable_one.le (Pi.single j 1)).1
  refine (norm_le_pi_norm (g.col j) i).trans ?_
  simpa using (isShortBasis_one size (hg.mapsTo hy)).norm_act_inv_le short (by positivity)
    (le_of_eq (by ring))
theorem norm_le_mul_spectralNorm (hy : y ∈ D.domain) {Z} (hZ : Z ∈ D.pMinus y) :
    ‖Z‖ ≤ σ (s + 9) * (1 + ‖y‖) * D.spectralNorm y Z := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  obtain ⟨c, hc : ‖c‖ = 1, rotate : ‖Z i‖ = c * Z i⟩ := exists_norm_eq_mul_self (Z i)
  have short : D.hodgeNormSq y (re ∘ (c • Z)) ≤ n * D.spectralNorm y Z ^ 2 := by
    simpa only [map_smul_eq_mul, hc, one_mul] using hodgeNormSq_re_le hy (Submodule.smul_mem _ c hZ)
  calc ‖Z i‖ = ‖(re ∘ (c • Z)) i‖ := by simp [← rotate]
    _ ≤ ‖re ∘ (c • Z)‖ := norm_le_pi_norm _ i
    _ ≤ _ := norm_le_of_hodgeNormSq_le size hy (apply_nonneg ..) short
theorem norm_harishChandraCoord_le (hx : x ∈ D.domain) (hy : y ∈ D.domain) :
    ‖D.harishChandraCoord y x‖ ≤ σ (s + 9) * (1 + ‖y‖) := by
  grw [norm_le_mul_spectralNorm size hy (harishChandraCoord_mem_pMinus hx hy),
    spectralNorm_harishChandraCoord_lt_one hx hy, mul_one]
end SizeIn
theorem exists_norm_harishChandraCoord_le (hy : y ∈ D.domain) :
    ∃ C ≥ 0, ∀ x ∈ D.domain, ‖D.harishChandraCoord y x‖ ≤ C :=
  have ⟨_, size⟩ := (D.eventually_sizeLE .slowest).exists
  ⟨_, by positivity, fun _ hx => norm_harishChandraCoord_le size.sizeIn hx hy⟩
end HermitianDatum
end

-- Lib.NumberField.Place.FewPlaces
section
open AbsoluteValue IsDedekindDomain Module NumberField PadicPlace Real
namespace PadicPlace
variable {p e n : ℕ} [Fact p.Prime] (v : PadicPlace p) {K : IntermediateField ℚ ℂ}
def RamificationLE (k : Set ℂ) (e : ℕ) : Prop := ∀ a ∈ k, v.abs a < 1 → v.abs a ^ e ≤ v.abs p
variable {v}
theorem ramificationLE_one (le : K ≤ v.inertiaField) : v.RamificationLE K 1 :=
  fun _ ha lt ↦ (pow_one _).trans_le (abs_le_of_mem_inertiaField (le ha) lt)
theorem RamificationLE.mono {k : Set ℂ} (h : v.RamificationLE k e) (le : e ≤ n) :
    v.RamificationLE k n :=
  fun a ha lt ↦ (pow_le_pow_of_le_one (v.abs.nonneg a) lt.le le).trans (h a ha lt)
theorem RamificationLE.of_finrank_mul_le (h : v.RamificationLE K e) {E : IntermediateField K ℂ}
    [FiniteDimensional K E] (le : finrank K E * e ≤ n) : v.RamificationLE E n := by
  intro a ha lt
  obtain ⟨m, r, pos, m_le, same⟩ := v.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
    (IsAlgebraic.of_finite K (⟨a, ha⟩ : E)).algebraMap
  replace same : v.abs a ^ m = v.abs r := congrArg NNReal.toReal same
  replace m_le : m ≤ finrank K E := m_le.trans (E.natDegree_minpoly_le_finrank ha)
  calc v.abs a ^ n ≤ v.abs a ^ (m * e) :=
        pow_le_pow_of_le_one (v.abs.nonneg a) lt.le (by grw [m_le, le])
    _ = v.abs r ^ e := by rw [pow_mul, same]
    _ ≤ v.abs p := h r r.2 (same.ge.trans_lt (pow_lt_one₀ (v.abs.nonneg a) lt pos.ne'))
theorem RamificationLE.pow_le_pow {k : Set ℂ} (h : v.RamificationLE k e) {ϖ z : ℂ} (mem : ϖ ∈ k)
    (lt : v.ring.valuation ϖ < 1) (le : v.ring.valuation z ≤ v.ring.valuation ϖ ^ n) :
    v.abs z ^ e ≤ v.abs p ^ n := by
  rw [← map_pow, ring_valuation_le_iff] at le
  grw [le, map_pow, pow_right_comm, h ϖ mem (ring_valuation_lt_one_iff.1 lt)]
theorem ramificationLE_of_index_mem {H : Subgroup (ℂ ≃+* ℂ)} (index : H.index ∈ Set.Icc 1 n) :
    v.RamificationLE (FixedPoints.intermediateField (F := ℚ) (E := ℂ) ↥(H ⊓ v.inertia)) n := by
  let I := H.comap v.inertia.subtype
  obtain ⟨pos, le⟩ : I.index ∈ Set.Icc 1 n := H.index_comap_mem_Icc _ index
  have : I.FiniteIndex := ⟨by omega⟩
  exact .mono (fun z fixed ↦ abs_pow_index_le fun τ : I ↦ fixed ⟨_, τ.2, τ.1.2⟩) le
theorem RamificationLE.abs_le_exp {k : Set ℂ} (h : v.RamificationLE k e) {z : ℂ} (mem : z ∈ k)
    (lt : v.abs z < 1) : v.abs z ≤ exp (-(log p / e)) := by
  obtain rfl | ne := eq_or_ne e 0
  · simpa using lt.le
  refine le_of_pow_le_pow_left₀ ne (exp_nonneg _) ((h z mem lt).trans_eq ?_)
  simp [← exp_nat_mul, mul_div_cancel₀, ne, exp_neg, exp_log, NeZero.pos, v.isPadic_abs.apply_prime]
end PadicPlace
def OutsideFewPlaces (B : ℝ) (P : WithPrime → Prop) : Prop :=
  ∃ F ≥ 0, arithmeticPlaces.DegreeLE F B ∧ ∀ w, F w.v.abs < log w.l → P w
section
namespace OutsideFewPlaces
end OutsideFewPlaces
open OutsideFewPlaces
variable {B B' : ℝ} {P Q : WithPrime → Prop}
theorem OutsideFewPlaces.of_forall (h : ∀ w, P w) : OutsideFewPlaces 0 P :=
  ⟨0, le_rfl, by simpa using! degreeLE_mul_arch 0, fun w _ ↦ h w⟩
theorem OutsideFewPlaces.mono (h : OutsideFewPlaces B P) (imp : ∀ w, P w → Q w) : OutsideFewPlaces B Q :=
  h.imp fun _ ⟨nonneg, degree, holds⟩ ↦ ⟨nonneg, degree, fun w lt ↦ imp w (holds w lt)⟩
theorem OutsideFewPlaces.trans_le (h : OutsideFewPlaces B P) (le : B ≤ B') : OutsideFewPlaces B' P :=
  h.imp fun _ ⟨nonneg, degree, holds⟩ ↦ ⟨nonneg, degree.trans_le le, holds⟩
theorem OutsideFewPlaces.nonneg (h : OutsideFewPlaces B P) : 0 ≤ B :=
  h.elim fun _ ⟨nonneg, degree, _⟩ ↦ degree.nonneg fun w _ ↦ nonneg w
theorem OutsideFewPlaces.allIndices {ι : Type*} [Fintype ι] {B : ι → ℝ} {P : ι → WithPrime → Prop}
    (h : ∀ i, OutsideFewPlaces (B i) (P i)) : OutsideFewPlaces (∑ i, B i) (∀ i, P i ·) := by
  choose F nonneg degree holds using h
  refine ⟨_, fun w ↦ Finset.sum_nonneg fun i _ ↦ nonneg i w, .sum degree _, fun w lt i ↦ ?_⟩
  exact holds i w ((Finset.single_le_sum (fun i _ ↦ nonneg i _) (Finset.mem_univ i)).trans_lt lt)
theorem OutsideFewPlaces.and (hP : OutsideFewPlaces B P) (hQ : OutsideFewPlaces B' Q) :
    OutsideFewPlaces (B + B') fun w ↦ P w ∧ Q w := by
  simpa [Fin.forall_fin_two] using OutsideFewPlaces.allIndices (B := ![B, B']) (P := ![P, Q])
    (Fin.forall_fin_two.2 ⟨hP, hQ⟩)
theorem OutsideFewPlaces.lt_mul_log {F : AbsoluteValue ℂ ℝ → ℝ} {a : ℝ} {c : ℕ} (nonneg : ∀ w, 0 ≤ F w)
    (degree : arithmeticPlaces.DegreeLE F a) (pos : 0 < c) :
    OutsideFewPlaces (a / c) fun w ↦ F w.v.abs < c * log w.l :=
  ⟨((c : ℝ)⁻¹ * F ·), fun w ↦ by positivity [nonneg w],
    (degree.const_mul _).trans_le (inv_mul_eq_div ..).le,
    fun _ ↦ (inv_mul_lt_iff₀ (Nat.cast_pos.2 pos)).1⟩
theorem OutsideFewPlaces.pow_lt_abs_pow {x : ℂ} (hx : IsAlgebraic ℚ x) (ne : x ≠ 0) {A : ℕ} (hA : 0 < A) (n : ℕ) :
    OutsideFewPlaces (n * absLogHeight₁ x / A) fun w ↦ w.v.abs w.l ^ A < w.v.abs x ^ n := by
  have degree : arithmeticPlaces.DegreeLE (fun w ↦ n * log⁺ (w x⁻¹)) (n * absLogHeight₁ x) := by
    simpa using (hasDegree_posLog hx.inv).upper.const_mul n
  refine (lt_mul_log (fun w ↦ mul_nonneg n.cast_nonneg posLog_nonneg) degree hA).mono
    fun w lt ↦ (log_lt_log_iff (by simp [NeZero.ne]) (by simp [ne])).1 ?_
  have pole_lt : n * log (w.v.abs x⁻¹) < A * log w.l :=
    lt_of_le_of_lt (by grw [posLog_apply, ← le_max_right]) lt
  simpa [w.v.isPadic_abs.apply_prime] using neg_lt_neg pole_lt
theorem OutsideFewPlaces.not_dvd {N : ℕ} (pos : 0 < N) : OutsideFewPlaces (log N) (¬·.l ∣ N) := by
  have few : OutsideFewPlaces (log N) fun w ↦ w.v.abs w.l < w.v.abs N := by
    simpa [absLogHeight₁_natCast] using
      pow_lt_abs_pow (isAlgebraic_natCast N) (mod_cast pos.ne') one_pos 1
  exact few.mono fun w lt dvd ↦
    lt.not_ge (w.v.isPadic_abs.isNonarchimedean.abs_natCast_le_of_dvd dvd)
theorem OutsideFewPlaces.abs_le_one {N : ℕ} (pos : 0 < N) {x : ℂ} (integral : IsIntegral ℤ (N * x)) :
    OutsideFewPlaces (log N) (·.v.abs x ≤ 1) :=
  (not_dvd pos).mono fun w coprime ↦
    calc w.v.abs x = w.v.abs (N * x) := by
          rw [map_mul, w.v.isPadic_abs.apply_natCast_eq_one_iff.2 coprime, one_mul]
      _ ≤ 1 := w.v.abs_le_one_of_isIntegral integral
theorem OutsideFewPlaces.natCast_lt (n : ℕ) : OutsideFewPlaces (n * n) (n < ·.l) := by
  refine ((not_dvd n.factorial_pos).trans_le ?_).mono fun w ↦ ?_
  · grw [Nat.factorial_le_pow, Nat.cast_pow, log_pow, log_le_self n.cast_nonneg]
  · simp [w.prime.out.dvd_factorial]
theorem OutsideFewPlaces.le_inertiaField (k : IntermediateField ℚ ℂ) [NumberField k] :
    OutsideFewPlaces (log (discr k).natAbs) (k ≤ ·.v.inertiaField) :=
  (not_dvd (by positivity [discr_ne_zero k])).mono fun w ↦ w.v.le_inertiaField_of_not_dvd_discr
open Height in
theorem HasRatiosIn.outsideFewPlaces_apply_le_one {κ : Type} [Fintype κ] {v : κ → ℂ}
    {k : IntermediateField ℚ ℂ} [NumberField k] (h : HasRatiosIn k v) :
    OutsideFewPlaces (Fintype.card κ ^ 2 * (finrank ℚ k * absLogHeight v)) fun w ↦
      ∀ c : κ × κ, w.v.abs (v c.1 / v c.2) ≤ 1 := by
  suffices ∀ c : κ × κ, OutsideFewPlaces (finrank ℚ k * absLogHeight v) fun w ↦
      w.v.abs (v c.1 / v c.2) ≤ 1 from (OutsideFewPlaces.allIndices this).trans_le (by simp [sq])
  intro (i, j)
  let x : k := ⟨v i / v j, h i j⟩
  obtain ⟨n, ne, le : n ≤ mulHeight₁ x, integral : IsIntegral ℤ (n * x)⟩ :=
    exists_nat_le_mulHeight₁ x
  have mass : log n ≤ finrank ℚ k * absLogHeight v := by
    grw [le, ← logHeight₁_eq_log_mulHeight₁, ← finrank_mul_absLogHeight₁, ← absLogHeight₁_coe,
      h.absLogHeight₁_div_le]
  exact (abs_le_one ne.bot_lt (integral.algebraMap (B := ℂ))).trans_le mass
section
variable {k : Type*} [Field k] [NumberField k] [Algebra k ℂ]
theorem OutsideFewPlaces.primeAverage_le (h : OutsideFewPlaces B P) {b : HeightOneSpectrum (𝓞 k) → ℝ}
    (finite : b.HasFiniteSupport) (b_le : ∀ 𝔭, b 𝔭 ≤ 𝔭.asIdeal.ramificationIdx (𝓞 ℚ))
    (fails : ∀ 𝔭, 0 < b 𝔭 → ∀ v, v.abs.LiesOver (Place.finite 𝔭).abs → ¬P ⟨𝔭.p, v⟩) :
    primeAverage b ≤ B := by
  obtain ⟨F, nonneg, degree, holds⟩ := h
  rw [← placeAverage_divisorSize]
  refine degree.placeAverage_le Gal(ℂ/k) nonneg ?_ (Place.hasFiniteSupport_divisorSize finite)
  rintro (_ | 𝔭) pos
  · exact pos.false.elim
  obtain ⟨v, below⟩ := PadicPlace.exists_liesOver 𝔭
  refine ⟨v.abs, .finite v.isPadic_abs, below, fun g ↦ ?_⟩
  let u : WithPrime := ⟨_, g.toRingEquiv.trans v⟩
  have step_nonneg := (Place.finite 𝔭).valueGroupStep_nonneg
  have exceptional : ¬P u := fails 𝔭 (pos_of_mul_pos_left pos step_nonneg) u.v (below.comp g)
  calc b 𝔭 * (Place.finite 𝔭).valueGroupStep ≤ log u.l := by
        grw [b_le, ← Place.valueGroupStep_under, Place.valueGroupStep_under_rat]
    _ ≤ F u.v.abs := le_of_not_gt fun lt ↦ exceptional (holds u lt)
open Finset in
theorem OutsideFewPlaces.exists_finset (h : OutsideFewPlaces B P) (k : Type*) [Field k] [NumberField k]
    [Algebra k ℂ] : ∃ T : Finset (HeightOneSpectrum (𝓞 k)),
      ∑ 𝔭 ∈ T, 𝔭.logNorm ≤ finrank ℚ k * B ∧ #T ≤ 2 * (finrank ℚ k * B) ∧
      ∀ 𝔭 ∉ T, ∃ v, v.abs.LiesOver (Place.finite 𝔭).abs ∧ P ⟨𝔭.p, v⟩ := by
  let S := {𝔭 : HeightOneSpectrum (𝓞 k) |
    ∀ v, v.abs.LiesOver (Place.finite 𝔭).abs → ¬P ⟨𝔭.p, v⟩}
  have sum_le (T : Finset (HeightOneSpectrum (𝓞 k))) (subset : ↑T ⊆ S) :
      ∑ 𝔭 ∈ T, 𝔭.logNorm ≤ finrank ℚ k * B := by
    rw [← div_le_iff₀' (mod_cast finrank_pos), ← truncatedCount_coe, truncatedCount_eq_primeAverage]
    exact h.primeAverage_le (T.finite_toSet.subset Set.support_indicator_subset)
      (fun 𝔭 ↦ (Set.indicator_le_self' (by simp) 𝔭).trans (mod_cast Ideal.ramificationIdx_pos ..))
      fun 𝔭 pos ↦ subset (Set.mem_of_indicator_ne_zero pos.ne')
  have card_le (T : Finset (HeightOneSpectrum (𝓞 k))) (subset : ↑T ⊆ S) :
      Finset.card T ≤ 2 * (finrank ℚ k * B) := by
    have log_ge (𝔭 : HeightOneSpectrum (𝓞 k)) : 1 ≤ 2 * 𝔭.logNorm := by
      grw [HeightOneSpectrum.logNorm, ← (HeightOneSpectrum.one_lt_absNorm 𝔭).nat_succ_le]
      exact_mod_cast (by linarith [log_two_gt_d9] : 1 ≤ 2 * log 2)
    grw [← sum_le T subset, mul_sum, ← log_ge]
    simp
  have finite : S.Finite := by
    by_contra! infinite
    obtain ⟨n, large⟩ := exists_nat_gt (2 * (finrank ℚ k * B))
    obtain ⟨T, subset, rfl⟩ := infinite.exists_subset_card_eq n
    exact large.not_ge (card_le T subset)
  exact ⟨finite.toFinset, sum_le _ (by simp), card_le _ (by simp), by simp [S]⟩
end
variable {k : IntermediateField ℚ ℂ} [NumberField k]
theorem OutsideFewPlaces.truncatedCount_add_log_rootDiscr_le {S : Set (HeightOneSpectrum (𝓞 k))} (finite : S.Finite)
    (h : OutsideFewPlaces B fun w ↦
      k ≤ w.v.inertiaField ∧ ∀ 𝔭 ∈ S, ¬w.v.abs.LiesOver (Place.finite 𝔭).abs) :
    truncatedCount S + log (rootDiscr k) ≤ B + 6 * finrank ℚ k := by
  let e (𝔭 : HeightOneSpectrum (𝓞 k)) := 𝔭.asIdeal.ramificationIdx (𝓞 ℚ)
  let a := S.indicator fun _ ↦ (1 : ℝ)
  have : a.HasFiniteSupport := finite.subset Set.support_indicator_subset
  have le (𝔭) : a 𝔭 + (e 𝔭 - 1) ≤ e 𝔭 := by
    linarith [S.indicator_le_self' (f := fun _ ↦ (1 : ℝ)) (by simp) 𝔭]
  have hr : Function.HasFiniteSupport (fun 𝔭 ↦ (e 𝔭 : ℝ) - 1) :=
    hasFiniteSupport_ramificationIdx_sub_one ℚ k
  have degree_le : primeAverage (fun 𝔭 ↦ a 𝔭 + (e 𝔭 - 1)) ≤ B := by
    refine h.primeAverage_le (this.add hr) le fun 𝔭 pos v below ⟨fixes, off⟩ ↦ ?_
    have unramified : e 𝔭 = 1 := v.ramificationIdx_eq_one_of_inertia_fixed below fun x ↦
      v.mem_ring_inertiaField (fixes x.2)
    have notMem : 𝔭 ∉ S := (off 𝔭 · below)
    simp [a, unramified, notMem] at pos
  grw [log_rootDiscr_le_add_primeAverage ℚ k, log_rootDiscr_rat, zero_add, ← add_assoc,
    truncatedCount_eq_primeAverage, ← primeAverage_add this hr, degree_le]
theorem OutsideFewPlaces.log_rootDiscr_le (h : OutsideFewPlaces B (k ≤ ·.v.inertiaField)) :
    log (rootDiscr k) ≤ B + 6 * finrank ℚ k := by
  simpa [truncatedCount] using truncatedCount_add_log_rootDiscr_le Set.finite_empty (by simpa)
theorem OutsideFewPlaces.mul_degreeDiscrError_le (h : OutsideFewPlaces B (k ≤ ·.v.inertiaField)) {σ : GrowthScale}
    {b s : ℕ} (hb : b ≤ σ.dim s) (degree_le : finrank ℚ k ≤ σ s) :
    b * degreeDiscrError k b + 1 ≤ σ (s + 10) * (B + 1) := by
  have rest_le : (b * (finrank ℚ k ^ b + 6 * finrank ℚ k) + 1 : ℝ) ≤ σ (s + 10) := by (focus (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; positivity; positivity; (with_reducible exact GrowthScale.one_le_cast _ _))
  calc _ ≤ b * B + (b * (finrank ℚ k ^ b + 6 * finrank ℚ k) + 1) := by
        grw [degreeDiscrError_le, h.log_rootDiscr_le]
        linarith
    _ ≤ σ (s + 10) * B + σ (s + 10) := by
        grw [rest_le, show b ≤ σ (s + 10) by (focus (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)]
        exact h.nonneg
    _ = _ := (mul_add_one ..).symm
theorem OutsideFewPlaces.log_le (h : OutsideFewPlaces B P) {p : ℕ} [Fact p.Prime] (fails : ∀ v, ¬P ⟨p, v⟩) :
    log p ≤ B := by
  obtain ⟨F, nonneg, degree, holds⟩ := h
  obtain ⟨v⟩ : Nonempty (PadicPlace p) := inferInstance
  have large (u : PadicPlace p) : log p ≤ F u.abs := le_of_not_gt fun lt ↦ fails u (holds ⟨p, u⟩ lt)
  simpa using degree.liouville_inequality ℚ Gal(ℂ/ℚ) nonneg (.finite v.isPadic_abs)
    fun g ↦ large (g.toRingEquiv.trans v)
variable {σ : GrowthScale} {μ H : ℝ} {q s s' t : ℕ}
theorem OutsideFewPlaces.absorb (few : OutsideFewPlaces μ P) (le : μ ≤ σ q * (H / σ s')) (levels : max q s < s') :
    OutsideFewPlaces (H / σ s) P := by
  have pos := σ.cast_pos s
  have nonneg : 0 ≤ H := by simpa [le_div_iff₀, σ.cast_pos] using few.nonneg.trans le
  refine few.trans_le (le.trans ?_)
  grw [σ.mul_div_le nonneg (by (focus (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))) levels, ← σ.mono (le_max_right q s)]
theorem OutsideFewPlaces.forall_of_card_le {ι : Type*} [Fintype ι] {P : ι → WithPrime → Prop}
    (few : ∀ i, OutsideFewPlaces (H / σ s') (P i)) (nonneg : 0 ≤ H)
    (card_le : Fintype.card ι ≤ σ q) (levels : max q s < s') :
    OutsideFewPlaces (H / σ s) (∀ i, P i ·) :=
  (OutsideFewPlaces.allIndices few).absorb
    (by grw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_le]) levels
theorem OutsideFewPlaces.and_of_lt (hP : OutsideFewPlaces (H / σ s') P) (hQ : OutsideFewPlaces (H / σ s') Q)
    (levels : s < s') : OutsideFewPlaces (H / σ s) fun w ↦ P w ∧ Q w :=
  have nonneg := hP.nonneg
  (hP.and hQ).absorb (by grw [← σ.two_le s, Nat.cast_two, two_mul]) (by omega)
theorem OutsideFewPlaces.of_le_size (few : OutsideFewPlaces μ P) (le : μ ≤ σ q) (top : σ t ≤ H)
    (levels : max q s < t) : OutsideFewPlaces (H / σ s) P :=
  few.absorb (by grw [le, ← (one_le_div (σ.cast_pos t)).2 top, mul_one]) levels
theorem OutsideFewPlaces.not_dvd_of_le {N : ℕ} (top : σ t ≤ H) (pos : 0 < N) (le : N ≤ 2 ^ σ q)
    (levels : max q s < t) : OutsideFewPlaces (H / σ s) (¬·.l ∣ N) :=
  (not_dvd pos).of_le_size (σ.log_natCast_le le) top levels
theorem OutsideFewPlaces.valuation_natCast_eq_one {N : ℕ} (top : σ t ≤ H) (pos : 0 < N) (le : N ≤ 2 ^ σ q)
    (levels : max q s < t) : OutsideFewPlaces (H / σ s) (·.v.ring.valuation N = 1) :=
  (not_dvd_of_le top pos le levels).mono fun w not_dvd ↦
    AbsoluteValue.valuation_eq_one_iff.2 (w.v.isPadic_abs.apply_natCast_eq_one_iff.2 not_dvd)
end
end

-- New.Shimura.CMTorsion.AntilinearSubtorus
section
open Matrix Submodule
variable {κ μ : Type} [Fintype κ] [Fintype μ] {j : Matrix κ κ ℝ} {j' : Matrix μ μ ℝ} {N n : ℕ}
variable (j n) in
def IsAntilinearMod (φ : Matrix κ κ ℤ) : Prop :=
  IsComplexTorusHom j j φ ∧ ∃ s x, IsComplexTorusHom j (-j) s ∧ φ = s + n • x
theorem IsAntilinearMod.mul_mul {φ a b} (hφ : IsAntilinearMod j n φ) (ha : IsComplexTorusHom j j' a)
    (hb : IsComplexTorusHom j' j b) : IsAntilinearMod j' n (a * φ * b) := by
  obtain ⟨hom, s, x, hs, rfl⟩ := hφ
  exact ⟨(ha.mul hom).mul hb, a * s * b, a * x * b, (ha.neg_complexStructure.mul hs).mul hb,
    by simp [Matrix.mul_add, Matrix.add_mul, -nsmul_eq_mul]⟩
theorem Matrix.HasTraceDenominator.exists_intCast_eq_smul_projection [DecidableEq κ]
    {C : Subring (Matrix κ κ ℤ)} (h : HasTraceDenominator C N) {K : Submodule ℚ (κ → ℚ)}
    (keeps : ∀ w ∈ C, ∀ x ∈ K, w.map (↑) *ᵥ x ∈ K) {π} (π_mem : π ∈ spanOver ℤ ℚ C)
    (onto : ∀ x, π *ᵥ x ∈ K) (π_fixes : ∀ x ∈ K, π *ᵥ x = x) :
    ∃ q : Matrix κ κ ℤ, q.map (↑) = (N : ℚ) • π := by
  let c : ℤ → ℚ := (↑)
  obtain ⟨P, P_mem : ∀ x, P.map c *ᵥ x ∈ K, fixes : ∀ x ∈ K, P.map c *ᵥ x = x⟩ :=
    K.exists_projection_of_isDedekindDomain ℤ
  have left : P.map c * π = π := ext_iff_mulVec.2 fun x ↦ by simpa using fixes _ (onto x)
  have right (w) (hw : w ∈ C) : π * (w.map c * P.map c) = w.map c * P.map c :=
    ext_iff_mulVec.2 fun x ↦ by simpa using π_fixes _ (keeps w hw _ (P_mem x))
  obtain ⟨q, q_mem, trace_eq⟩ := h.exists_projection P
  refine ⟨q, h.eq_of_trace_mul_eq (subset_span ⟨q, q_mem, rfl⟩)
    (smul_mem _ _ π_mem) fun w hw ↦ ?_⟩
  calc (q.map c * w.map c).trace = N * (P.map c * w.map c).trace :=
        trace_mul_eq_of_mem_span trace_eq (subset_span ⟨w, hw, rfl⟩)
    _ = N * (π * w.map c * P.map c).trace := by rw [mul_assoc, right w hw, trace_mul_comm]
    _ = ((N : ℚ) • π * w.map c).trace := by simp [trace_mul_cycle π, left]
namespace SiegelSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι] {τ : SiegelSpace ι}
  {C : Subring (Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ)}
theorem isComplexTorusHom_neg_iff {z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ} :
    IsComplexTorusHom (complexStructure τ) (-(complexStructure τ)) z ↔ (complexStructure τ) * z.map (↑) * (complexStructure τ) = z.map (↑) :=
  ⟨fun hz : -(complexStructure τ) * _ = _ ↦ by simp [mul_assoc, ← hz, ← mul_assoc (complexStructure τ) (complexStructure τ), complexStructure_mul_self],
    fun hz ↦ by simpa [IsComplexTorusHom, ← mul_assoc, complexStructure_mul_self] using
      congr(-(complexStructure τ) * $hz).symm⟩
variable (τ C N) in
structure IsAveragingRing : Prop extends HasTraceDenominator C N where
  le : τ.endomorphismRing ≤ C
  stable : ∀ z ∈ C, (complexStructure τ) * z.map (↑) * (complexStructure τ) ∈ spanOver ℤ ℝ C
  exists_commute : ∃ u ≠ (0 : Matrix _ _ ℝ), ∀ w ∈ C,
    Commute u (w.map (↑)) ∧ Commute ((complexStructure τ) * u) (w.map (↑))
namespace IsAveragingRing
variable (h : τ.IsAveragingRing N C)
include h
theorem exists_nsmul_eq_add {φ} (hφ : IsAntilinearMod (complexStructure τ) n φ) :
    ∃ z ∈ C, IsComplexTorusHom (complexStructure τ) (-(complexStructure τ)) z ∧ ∃ y, N • φ = z + n • y := by
  obtain ⟨hom, s, x, hs, rfl⟩ := hφ
  obtain ⟨y, y_mem, trace_eq⟩ := h.exists_projection x
  let z := N • (s + n • x) - n • y
  have z_mem : z ∈ C := sub_mem (nsmul_mem (h.le hom) N) (nsmul_mem y_mem n)
  refine ⟨z, z_mem, isComplexTorusHom_neg_iff.2 ?_, y, (sub_add_cancel ..).symm⟩
  let S : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := s.map (↑)
  let Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := z.map (↑)
  have average {W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ} (hW : W ∈ spanOver ℤ ℝ C) :
      (Z * W).trace = N * (S * W).trace :=
        trace_mul_eq_of_mem_span (c := N) (hw := hW) fun w hw ↦ by
    simp [z, sub_mul, add_mul, trace_eq w hw, mul_left_comm, -nsmul_eq_mul]
  have turn (u w : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
      ((complexStructure τ) * u * (complexStructure τ) * w).trace = (u * ((complexStructure τ) * w * (complexStructure τ))).trace := by
    simp only [mul_assoc, trace_mul_comm (complexStructure τ) (u * _)]
  refine h.eq_of_trace_mul_eq (h.stable z z_mem) (subset_span ⟨z, z_mem, rfl⟩) fun w hw ↦ ?_
  let W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := w.map (↑)
  calc ((complexStructure τ) * Z * (complexStructure τ) * W).trace = N * ((complexStructure τ) * S * (complexStructure τ) * W).trace := by
        rw [turn, turn, average (h.stable w hw)]
    _ = (Z * W).trace := by
        rw [isComplexTorusHom_neg_iff.1 hs, average (W := W) (subset_span ⟨w, hw, rfl⟩)]
theorem exists_isProjection_of_invariant_subtorus {K : Submodule ℚ (ι ⊕ ι → ℚ)}
    (keeps : ∀ w ∈ C, ∀ x ∈ K, w.map (↑) *ᵥ x ∈ K)
    (complex : ∀ x ∈ K.realSpan, (complexStructure τ) *ᵥ x ∈ K.realSpan) :
    ∃ q, τ.IsProjection q N ∧ ∀ a : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ, q * a = N • a ↔
      ∀ x, a.map (↑) *ᵥ x ∈ K := by
  let c : ℤ → ℚ := (↑)
  have hK : (Matrix.J ι ℚ).NondegenerateOn K := nondegenerateOn_J complex
  let π := (Matrix.J ι ℚ).orthogonalProj K
  have hom : IsComplexTorusHom (complexStructure τ) (complexStructure τ) π.num :=
    (isProjection_of_map_eq_smul_orthogonalProj complex π.den_ne_zero.pos (map_num_eq_smul π)).hom
  have π_mem : π ∈ spanOver ℤ ℚ C :=
    (smul_mem_iff _ (mod_cast π.den_ne_zero)).1 (subset_span ⟨π.num, h.le hom, map_num_eq_smul π⟩)
  obtain ⟨q, eq : q.map c = (N : ℚ) • π⟩ := h.exists_intCast_eq_smul_projection keeps π_mem
    orthogonalProj_mem fun _ ↦ hK.orthogonalProj_eq_self_iff.2
  refine ⟨q, isProjection_of_map_eq_smul_orthogonalProj complex h.pos eq, fun a ↦ ?_⟩
  calc q * a = N • a ↔ π * a.map c = a.map c := by
        rw [← (map_injective (Int.cast_injective (α := ℚ))).eq_iff, map_mul_intCast,
          map_intCast_nsmul_eq_smul, eq, smul_mul_assoc, smul_right_inj (mod_cast h.pos.ne')]
    _ ↔ ∀ x, a.map c *ᵥ x ∈ K := by
        simp only [ext_iff_mulVec, ← mulVec_mulVec, π, hK.orthogonalProj_eq_self_iff]
theorem exists_invariant_subtorus_ne_top {z} (hz : z ∈ C)
    (antilinear : IsComplexTorusHom (complexStructure τ) (-(complexStructure τ)) z) :
    ∃ K ≠ (⊤ : Submodule ℚ (ι ⊕ ι → ℚ)), (∀ w ∈ C, ∀ x ∈ K, w.map (↑) *ᵥ x ∈ K) ∧
      (∀ x ∈ K.realSpan, (complexStructure τ) *ᵥ x ∈ K.realSpan) ∧ ∀ x, z.map (↑) *ᵥ x ∈ K := by
  let K : Submodule ℚ (ι ⊕ ι → ℚ) := ⨆ w ∈ C, ((w * z).map (↑)).mulVecLin.range
  have range_le {w} (hw : w ∈ C) : ((w * z).map (↑)).mulVecLin.range ≤ K :=
    le_iSup₂_of_le w hw le_rfl
  have keeps (v) (hv : v ∈ C) : K ≤ K.comap (v.map (↑)).mulVecLin :=
    iSup₂_le fun w hw ↦ Set.range_subset_iff.2 fun x ↦
      range_le (mul_mem hv hw) ⟨x, by simp [map_mul_intCast, mul_assoc]⟩
  let Z : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := z.map (↑)
  have Z_eq : (complexStructure τ) * Z * (complexStructure τ) = Z := isComplexTorusHom_neg_iff.1 antilinear
  have real_le {W : Submodule ℝ (ι ⊕ ι → ℝ)} :
      K.realSpan ≤ W ↔ ∀ w ∈ C, ∀ x, w.map (↑) *ᵥ Z *ᵥ x ∈ W := by
    simp only [K, gc_piBaseChange.l_iSup, iSup_le_iff, piBaseChange_range]
    simp [Z, LinearMap.range_le_iff_comap, eq_top_iff', map_mul_intCast]
  have span_mem {v} (hv : v ∈ spanOver ℤ ℝ C) (x) : v *ᵥ Z *ᵥ x ∈ K.realSpan :=
    (span_le (p := K.realSpan.comap ((mulVecBilin ℝ ℝ).flip (Z *ᵥ x)))).2
      (Set.forall_mem_image.2 fun w hw ↦ real_le.1 le_rfl w hw x) hv
  have complex : K.realSpan ≤ K.realSpan.comap ((complexStructure τ)).mulVecLin := real_le.2 fun w hw x ↦ by
    let W : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ := w.map (↑)
    have turned : ((complexStructure τ) * W * (complexStructure τ)) *ᵥ Z *ᵥ (complexStructure τ) *ᵥ x ∈ K.realSpan := span_mem (h.stable w hw) _
    have regroup : ((complexStructure τ) * W * (complexStructure τ)) *ᵥ Z *ᵥ (complexStructure τ) *ᵥ x = (complexStructure τ) *ᵥ W *ᵥ ((complexStructure τ) * Z * (complexStructure τ)) *ᵥ x := by
      simp only [← mulVec_mulVec]
    rwa [regroup, Z_eq] at turned
  obtain ⟨u, u_ne, commute⟩ := h.exists_commute
  have eq_neg : u * Z = -(u * Z) :=
    calc u * Z = (complexStructure τ) * Z * (complexStructure τ) * u := by rw [Z_eq, (commute z hz).1]
      _ = (complexStructure τ) * ((complexStructure τ) * u * Z) := by simp only [Z, (commute z hz).2.eq, mul_assoc]
      _ = -(u * Z) := by simp [← mul_assoc, complexStructure_mul_self]
  have kills : u * Z = 0 := Matrix.ext fun i j ↦ self_eq_neg.1 (congrFun₂ eq_neg i j)
  have killed : K.realSpan ≤ u.mulVecLin.ker := real_le.2 fun w hw x ↦ by
    simp [(commute w hw).1.left_comm, kills]
  have ne_top : K ≠ ⊤ := fun all ↦ u_ne <| by
    simpa [all, ext_iff_mulVec, eq_top_iff'] using killed
  exact ⟨K, ne_top, keeps, complex, fun x ↦ range_le C.one_mem ⟨x, by simp⟩⟩
theorem exists_isProjection {φ} (hφ : IsAntilinearMod (complexStructure τ) n φ) :
    ∃ q ≠ N • 1, τ.IsProjection q N ∧ ∃ y, N ^ 2 • φ = q * φ * q + n • y := by
  obtain ⟨z, hz, antilinear, y, eq : N • φ = z + n • y⟩ := h.exists_nsmul_eq_add hφ
  obtain ⟨K, ne_top, keeps, complex, z_mem⟩ := h.exists_invariant_subtorus_ne_top hz antilinear
  obtain ⟨q, hq, fixes : ∀ b : Matrix _ _ ℤ, q * b = N • b ↔ ∀ x, b.map Int.cast *ᵥ x ∈ K⟩ :=
    h.exists_isProjection_of_invariant_subtorus keeps complex
  refine ⟨q, fun q_eq ↦ ne_top ?_, hq, N • y - q * y, ?_⟩
  ·
    simpa [eq_top_iff'] using (fixes 1).1 (by rw [q_eq, mul_one])
  have q_z : q * z = N • z := (fixes z).2 z_mem
  have q_adjoint : q * ((SiegelSpace.symplecticAdjoint φ) * q) = N • ((SiegelSpace.symplecticAdjoint φ) * q) :=
    (fixes _).2 fun x ↦ by
    rw [map_mul_intCast, ← mulVec_mulVec]
    exact keeps _ (h.le hφ.1.symplecticAdjoint) _ ((fixes q).1 hq.mul_self x)
  have q_φ : q * φ * q = q * N • φ := by
    simpa only [symplecticAdjoint_mul, map_nsmul, symplecticAdjoint_symplecticAdjoint, hq.adjoint,
      mul_smul_comm] using congr((SiegelSpace.symplecticAdjoint ($q_adjoint)))
  calc N ^ 2 • φ = q * z + N • n • y := by rw [sq, mul_smul, eq, smul_add, q_z]
    _ = q * (z + n • y) + n • (N • y - q * y) := by
        rw [mul_add, mul_smul_comm]
        module
    _ = _ := by rw [q_φ, eq]
end IsAveragingRing
end SiegelSpace
end
