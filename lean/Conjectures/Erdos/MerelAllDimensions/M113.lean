import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M112

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.WittVanishing.FiltrationLiouville.ModPrimes
section
open Discrete NumberField DigitHeight DigitWeight WittJet Finset FiltrationCone
  RealFiltration MetricLattice Filter Topology CatZeroCone ModP
open LocalComparison (Margins gridValue abs_gridValue_le)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace WittVanishing
variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  (X : JetScales R n C)
namespace JetScales
open HeightScales
abbrev N : ℝ := X.errorRatio / 2 ^ 30
section
variable [DecidableEq C]
theorem exists_corner_eventually_jetDuality : ∃ c : _ → ℝ, (∀ α, |c α| ≤ X.U) ∧
    ∀ᶠ k : Stage F in (stageUltrafilter F), ∃ᶠ δ : ℕ in atTop, ∀ z, Nonempty (JetDuality δ
      ((X.spectralMeasure k).distributionFiltrations (X.smallIntegers.noise.uniformModel k) c X.errorRatio) z) := by
  suffices stages : ∀ᶠ k : Stage F in (stageUltrafilter F), ∀ a : ℕ, ∃ δ ≥ a, ∃ c : _ → Fin (X.errorRatio ^ 2), ∀ z,
      Nonempty (JetDuality δ ((X.spectralMeasure k).distributionFiltrations (X.smallIntegers.noise.uniformModel k)
        (gridValue X.errorRatio <| c ·) X.errorRatio) z) by
    obtain ⟨c, duality⟩ := Ultrafilter.eventually_exists_iff.1 <|
      stages.mono fun k h => frequently_exists.1 (frequently_atTop.2 h)
    exact ⟨_, fun α => (abs_gridValue_le Fin.is_le').trans X.scales.le_monomial, duality⟩
  filter_upwards [eventually_le_depth F n, eventually_le_depth F X.errorRatio,
    eventually_le_depth F (X.errorRatio * (12 * n)),
    eventually_le_prime (X.errorRatio ^ (10 * (Fintype.card (WittIndex C n))) * ·.factorial), X.eventually_hasStandardDigit]
    with k n_le ρ_le mul_le le_p standard a
  have ρ_pos : 0 < X.errorRatio := by positivity [X.thousand_le_errorRatio]
  obtain ⟨Δ₀, scale⟩ : X.errorRatio ∣ k.1.factorial := Nat.dvd_factorial ρ_pos ρ_le
  have le_Δ₀ : 12 * n ≤ Δ₀ :=
    Nat.le_of_mul_le_mul_left ((mul_le.trans k.1.self_le_factorial).trans_eq scale) ρ_pos
  replace le_p : X.errorRatio ^ (10 * (Fintype.card (WittIndex C n))) * (X.errorRatio * Δ₀) ≤ k.2.p := by
    rw [← scale]
    exact_mod_cast le_p
  let P : Margins k.2.p C n :=
    { nonempty := X.nonempty_wittIndex
      ρ := X.errorRatio
      mul_le_ρ := X.mul_le_errorRatio
      Δ₀
      le_Δ₀
      le_p
      a := n + a
      n_le := le_self_add }
  have large : a ≤ P.Δ := le_add_self.trans (P.a_le_Δ (Nat.Prime.one_lt Fact.out))
  have σ_eq : P.σ = k.2.p ^ P.a * k.1.factorial := by rw [P.σ_eq, scale]
  exact ⟨P.Δ, large, (X.spectralMeasure k).exists_jetDuality P σ_eq n_le standard
    (X.smallIntegers.noise.uniform_uniformModel k)⟩
def corner : WittIndex C n ⊕ WittIndex C n → ℝ := X.exists_corner_eventually_jetDuality.choose
theorem abs_corner_le (α) : |X.corner α| ≤ X.U :=
  X.exists_corner_eventually_jetDuality.choose_spec.1 α
abbrev distributionFiltrations (k : Stage F) :=
  (X.spectralMeasure k).distributionFiltrations (X.smallIntegers.noise.uniformModel k) X.corner X.errorRatio
end
theorem eventually_jetDuality [DecidableEq C] :
    ∀ᶠ k in (stageUltrafilter F), ∃ᶠ δ : ℕ in atTop, ∀ z, Nonempty (JetDuality δ (X.distributionFiltrations k) z) :=
  X.exists_corner_eventually_jetDuality.choose_spec.2
variable {X} {θ γ : ℝ}
theorem N_mem : X.N ∈ Set.Icc 0 X.N := ⟨by positivity, le_rfl⟩
section
variable {k : Stage F} {z : C → ℤ_[k.2.p]} {b : WittIndex C n → ℝ≥0} {β : WittIndex C n}
variable (X k z) in
abbrev shearedModel := shear (PadicInt.toZModPow k.1 <| z ·.1) ∘ X.smallIntegers.noise.uniformModel k
theorem uniform_shearedModel : Uniform (X.shearedModel k z) :=
  (X.smallIntegers.noise.uniform_uniformModel k).comp_equiv _
theorem digitFiltrationModP_weight {E} (hE : Uniform E) :
    X.digitFiltrationModP k (rightWeight (n := n) (σ := WittIndex C n) b ·) E =
      coneSum univ fun β => b β •
        (X.spectralMeasure k).filtration k.1 (low n n) (E · (.inr β)) := by
  let S := X.spectralMeasure k
  calc S.piFiltration k.1 (rightWeight b ·) E
    _ = S.piFiltration k.1 ((rightWeight b ·) ∘ .inr) (E · ∘ .inr) := by
        rw [← S.piFiltration_comp_comap .inr (by simp [-Sigma.exists])]
        exact CenteredFamily.comap_apply _ _ _ hE
    _ = coneSum univ fun β => S.filtration k.1 (b β • low n n) (E · (.inr β)) :=
        S.piFiltration_eq_coneSum _ _ (hE.subfamily Sum.inr_injective)
    _ = _ := by simp [S, S.filtration_smul]
variable [DecidableEq C]
theorem digitFiltrationModP_single :
    X.digitFiltrationModP k (lineWeight β ·) (X.shearedModel k z) = (X.distributionFiltrations k).x β (z β.1) :=
  (SpectralMeasure.piFiltration_eq_filtration _ (.inl β) (fun _ ne => by simp [lineWeight, ne])
    uniform_shearedModel).trans (by simp [lineWeight])
theorem reducesWithNoise_linePoint {i : ℕ} {M : 𝓞 F} {z : ∀ k : Stage F, ℤ_[k.2.p]}
    (eq : ∀ᶠ k in (stageUltrafilter F), X.t₀ ^ i * z k = k.2.toPadicInt M) :
    X.smallIntegers.ReducesWithNoise (fun k => (X.distributionFiltrations k).x β (z k)) (X.linePoint β i M) := by
  let ζ (k) := X.digitFiltrationModP k (lineWeight β ·)
  suffices agree : ∀ᶠ k in (stageUltrafilter F), ζ k (k.linearMap (X.lineMap i M) ∘ X.smallIntegers.noise.uniformModel k) = (X.distributionFiltrations k).x β (z k) from
    (X.smallIntegers.reducesWithNoise_point isModerate_lineWeight.le).congr agree
  have diagonal :
      DependsOnHeavier (ω := DigitProfile) (X.lineMap i 0) (lineWeight β ·) (lineWeight β ·) := by
    rintro (α | α) (γ | γ) <;> simp +contextual [Matrix.diagonal_apply, Matrix.one_apply]
  filter_upwards [eq, X.eventually_comap_linearMap_eq (X.det_lineMap_ne_zero i 0) diagonal]
    with k eq ⟨balanced, fixed⟩
  let sheared := X.shearedModel k fun _ => z k
  have factor : k.linearMap (X.lineMap i M) ∘ X.smallIntegers.noise.uniformModel k = k.linearMap (X.lineMap i 0) ∘ sheared := by
    ext ω (α | α) <;> simp [sheared, linearMap_toLin', Matrix.fromBlocks_map,
      Matrix.fromBlocks_mulVec, PadicIntPoint.toZModPow, ← eq, mul_add, mul_assoc]
  calc _ = ζ k sheared := by
        rw [factor, ← CenteredFamily.comap_apply _ _ balanced uniform_shearedModel, fixed]
    _ = _ := digitFiltrationModP_single
theorem reducesWithNoise_weightPoint (hb : ∀ β, b β ≤ X.maxExponent) :
    X.smallIntegers.ReducesWithNoise (fun k => coneSum univ fun β => b β • (X.distributionFiltrations k).y β)
      (X.weightPoint b) := by
  have uniform := X.smallIntegers.noise.uniform_uniformModel
  simpa [Stage.linearMap, ← digitFiltrationModP_weight (uniform _)]
    using! X.smallIntegers.reducesWithNoise_point (g := .id) (det := by simp)
      (isModerate_weight hb).le
omit [DecidableEq C] in
theorem div_sum_le_maxExponent (β) : b β / ∑ β, b β ≤ X.maxExponent :=
  (div_le_one_of_le₀ (single_le_sum (fun _ _ => zero_le) (mem_univ β)) zero_le).trans
    X.one_le_maxExponent
theorem reducesWithNoise_weightGE (t : ℝ) :
    let s := ∑ β, b β
    let B := ∑ β, b β * X.corner (.inr β)
    X.smallIntegers.ReducesWithNoise (fun k => (X.distributionFiltrations k).weightGE b t)
      ((X.weightPoint (b · / s)).shift (-(B + t) / s / X.errorRatio)) := by
  intro s B
  exact (reducesWithNoise_weightPoint div_sum_le_maxExponent).shift (-(B + t) / s / X.errorRatio)
end
variable {κ b : WittIndex C n → ℝ≥0} {η T : X.toFiltrationCone} {i j : ℕ} {E E' : X.FiltrationsModP}
  {o z : ∀ k : Stage F, C → ℤ_[k.2.p]}
theorem le_errorRatio : (1000 : ℝ) ≤ X.errorRatio := mod_cast X.thousand_le_errorRatio
theorem error_mono (le : i ≤ j) : (X.errorRatio ^ i * X.J : ℝ) ≤ (X.errorRatio ^ j * X.J : ℝ) := by
  have J_pos := X.J_pos
  grw [pow_le_pow_right₀ (by linarith [X.le_errorRatio]) le]
theorem mul_error_le (c : ℝ) (le : c ≤ 1000 := by norm_num) : c * (X.errorRatio ^ j * X.J : ℝ) ≤ (X.errorRatio ^ (j + 1) * X.J : ℝ) := by
  have J_pos := X.J_pos
  grw [le, X.le_errorRatio, pow_succ', mul_assoc]
variable (η j E) in
def HasSmallResidualHeight : Prop :=
  ∃ T, X.smallIntegers.ReducesWithNoise E T ∧ residualHeight X.t₀ η T ≤ (X.errorRatio ^ j * X.J : ℝ)
variable (X) in
abbrev HasSmallHeight := HasSmallResidualHeight (X := X) 0
theorem HasSmallResidualHeight.mono (h : HasSmallResidualHeight η i E) (le : i ≤ j) :
    HasSmallResidualHeight η j E :=
  h.imp fun _ => .imp_right (·.trans (error_mono le))
theorem residualHeight_shift_div_le {m : ℝ} (tight : residualHeight X.t₀ η T ≤ m * X.J)
    (le : m + 1 ≤ X.errorRatio) {l : ℝ} (hl : |l| ≤ X.N + X.U) :
    residualHeight X.t₀ η (T.shift (l / X.errorRatio)) ≤ (X.errorRatio ^ 1 * X.J : ℝ) := by
  have J_pos := X.J_pos
  have index : |l / X.errorRatio| ≤ X.U ^ 2 := by
    grw [abs_div, Nat.abs_cast, div_le_self (abs_nonneg l) (by linarith [X.le_errorRatio]), hl]
    exact X.scales.le_monomial
  calc _ ≤ m * X.J + X.J := by grw [residualHeight_shift_le index, tight]
    _ ≤ (X.errorRatio ^ 1 * X.J : ℝ) := by grw [← add_one_mul, le, pow_one]
theorem HasSmallHeight.sup (h : X.HasSmallHeight j E) (h' : X.HasSmallHeight j E') :
    X.HasSmallHeight (j + 1) (E ⊔ E') :=
  have ⟨⟨_, name, low⟩, _, name', low'⟩ := And.intro h h'
  ⟨_, name.sup name',
    by grw [residualHeight_sup_and_inf_le.1, low, low', ← two_mul, mul_error_le 2]⟩
theorem HasSmallHeight.inf (h : X.HasSmallHeight j E) (h' : X.HasSmallHeight j E') :
    X.HasSmallHeight (j + 1) (E ⊓ E') :=
  have ⟨⟨_, name, low⟩, _, name', low'⟩ := And.intro h h'
  ⟨_, name.inf name',
    by grw [residualHeight_sup_and_inf_le.2, low, low', ← two_mul, mul_error_le 2]⟩
theorem HasSmallHeight.sup' {α : Type} {s : Finset α} (ne : s.Nonempty) {V : α → X.FiltrationsModP}
    (h : ∀ a, X.HasSmallHeight j (V a)) (card_le : #s ≤ X.errorRatio ^ i) :
    X.HasSmallHeight (i + j) (s.sup' ne V) := by
  choose T name low using h
  have join : X.smallIntegers.ReducesWithNoise (s.sup' ne V) (s.sup' ne T) ∧
      residualHeight X.t₀ 0 (s.sup' ne T) ≤ #s * (X.errorRatio ^ j * X.J : ℝ) := by
    clear card_le
    induction ne using Finset.Nonempty.cons_induction with
    | singleton a => simpa using ⟨name a, low a⟩
    | cons a s _ ne ih =>
      rw [sup'_cons ne, sup'_cons ne, card_cons, Nat.cast_succ, add_one_mul, add_comm]
      exact ⟨(name a).sup ih.1, by grw [residualHeight_sup_and_inf_le.1, low a, ih.2]⟩
  have J_pos := X.J_pos
  exact ⟨_, join.1, by grw [join.2, card_le, Nat.cast_pow, pow_add, mul_assoc]⟩
theorem HasSmallResidualHeight.inf {y} (low : HasNegligibleHeight η)
    (η_name : X.smallIntegers.ReducesWithNoise y η) (h : HasSmallResidualHeight η j E)
    (h' : HasSmallResidualHeight η j E')
    (additive : ∀ k, ⟪y k, (ConeAdd.coneAdd (E k) (E' k))⟫ = ⟪y k, E k⟫ + ⟪y k, E' k⟫) :
    HasSmallResidualHeight η (j + 1) (E ⊓ E') := by
  obtain ⟨⟨T, name, tight⟩, T', name', tight'⟩ := And.intro h h'
  have stage (k) : ⟪y k, E k ⊓ E' k⟫ + ⟪y k, E k ⊔ E' k⟫ ≤ ⟪y k, E k⟫ + ⟪y k, E' k⟫ := by
    grw [RealFiltration.inner_add_inner_le, inf_coneAdd_sup, additive]
  have inner {V S} (name : X.smallIntegers.ReducesWithNoise V S) :
      Tendsto (fun k => ⟪y k, V k⟫) (stageUltrafilter F) (𝓝 ⟪η, S⟫) := η_name.tendsto_inner name
  have limit : ⟪η, T ⊓ T'⟫ + ⟪η, T ⊔ T'⟫ ≤ ⟪η, T⟫ + ⟪η, T'⟫ := le_of_tendsto_of_tendsto'
    ((inner (name.inf name')).add (inner (name.sup name'))) ((inner name).add (inner name')) stage
  have gap_nonneg : 0 ≤ submodularGap (⟪·, η⟫) T T' := by
    simp only [submodularGap, inner_comm _ η]
    linarith
  let c := residualHeight X.t₀ η
  refine ⟨T ⊓ T', name.inf name', ?_⟩
  calc c (T ⊓ T')
    _ ≤ c (T ⊓ T') + Real.log X.t₀ * submodularGap (⟪·, η⟫) T T' :=
        le_add_of_nonneg_right (by positivity)
    _ ≤ 2 * (c T + c T') := by
        simpa [submodularGap, BusemannPairing.zero_right] using
          residualHeight_inf_add_le X.normalizedLogAbsNorm_t₀_le low isCoprime_one_right
            (by simp [X.J_pos])
            (ξ := 0) (by simp)
    _ ≤ 4 * (X.errorRatio ^ j * X.J : ℝ) := by linarith
    _ ≤ (X.errorRatio ^ (j + 1) * X.J : ℝ) := mul_error_le 4
variable (X) in
def HasDenominatorLE (z : ∀ k : Stage F, ℤ_[k.2.p]) (κ : ℝ≥0) : Prop :=
  ∃ i : ℕ, i ≤ κ ∧ ∃ N ∈ R.logHouseBall (i * Real.log X.t₀ + X.J),
    ∀ᶠ k in (stageUltrafilter F), X.t₀ ^ i * z k = k.2.toPadicInt N
variable (X) in
theorem hasDenominatorLE_of_eq {z κ N} (mem : N ∈ R.logHouseBall X.J)
    (eq : ∀ᶠ k in (stageUltrafilter F), z k = k.2.toPadicInt N) : X.HasDenominatorLE z κ :=
  ⟨0, by simp, N, by simpa, by simpa⟩
variable [DecidableEq C]
theorem hasSmallResidualHeight_weightGE (hb : 1 ≤ ∑ β, b β) (hγ : γ ∈ Set.Icc 0 X.N)
    (hj : 0 < j) : HasSmallResidualHeight (X := X) η j fun k => (X.distributionFiltrations k).weightGE b γ := by
  let s := ∑ β, b β
  let B := ∑ β, b β * X.corner (.inr β)
  have one_le : (1 : ℝ) ≤ s := hb
  have B_le : |B| ≤ X.U * s := by
    grw [abs_sum_le_sum_abs, NNReal.coe_sum, mul_sum]
    gcongr with β
    grw [abs_mul, NNReal.abs_eq, abs_corner_le, mul_comm]
  have level : |-(B + γ) / s| ≤ X.N + X.U :=
    calc _ ≤ (X.U * s + X.N * s) / s := by
          grw [abs_div, abs_neg, NNReal.abs_eq, abs_add_le, B_le, abs_of_nonneg hγ.1, hγ.2,
            ← le_mul_of_one_le_right N_mem.1 one_le]
      _ = _ := by field
  let ζ := X.weightPoint (b · / s)
  have low : HasNegligibleHeight ζ := hasNegligibleHeight_weightPoint div_sum_le_maxExponent
  have J_pos := X.J_pos
  have tight := calc residualHeight X.t₀ η ζ
    _ ≤ X.ht ζ + X.J / X.U ^ 2 * ‖ζ‖ :=
      residualHeight_le_residualHeight_zero.trans_eq residualHeight_zero
    _ ≤ X.J / X.U ^ 24 + X.J / X.U ^ 2 * X.U ^ 2 := by grw [low.ht_le, low.norm_le]
    _ ≤ 2 * X.J := X.scales.le_monomial
  have translate : residualHeight X.t₀ η (ζ.shift (-(B + γ) / s / X.errorRatio)) ≤ (X.errorRatio ^ 1 * X.J : ℝ) :=
    residualHeight_shift_div_le tight (by linarith [X.le_errorRatio]) level
  exact ⟨_, reducesWithNoise_weightGE γ, translate.trans (error_mono hj)⟩
theorem hasSmallResidualHeight_distributionsAt (hκ : ∀ β, κ β ≤ X.maxExponent) {I}
    (poles : ∀ β ∈ I, X.HasDenominatorLE (z · β.1) (κ β)) (hθ : θ ∈ Set.Icc 0 X.N)
    (hj : 3 * (Fintype.card (WittIndex C n)) ≤ j) :
    HasSmallResidualHeight (X.weightPoint κ) j fun k => (X.distributionFiltrations k).distributionsAt (z k) I θ := by
  choose D _ flat steps using fun k => IsFlat.exists_isDistributive <|
    (X.spectralMeasure k).isFlat_range_piFiltration (X.shearedModel k (z k))
  have x_steps (k β) : ((X.distributionFiltrations k).x β (z k β.1)).StepsIn (D k) :=
    steps k _ ⟨_, digitFiltrationModP_single⟩
  have y_steps (k) (b : _ → ℝ≥0) : (coneSum univ fun β => b β • (X.distributionFiltrations k).y β).StepsIn (D k) :=
    steps k _ ⟨_, digitFiltrationModP_weight uniform_shearedModel⟩
  let Small (i E) := HasSmallResidualHeight (X.weightPoint κ) i E ∧ ∀ k, (E k).StepsIn (D k)
  have meet {i E E'} : Small i E → Small i E' → Small (i + 1) (E ⊓ E') := by
    rintro ⟨low, mem⟩ ⟨low', mem'⟩
    refine ⟨?_, fun k t => (D k).inf_mem (mem k t) (mem' k t)⟩
    exact low.inf (hasNegligibleHeight_weightPoint hκ) (reducesWithNoise_weightPoint hκ) low'
      fun k => (flat k).additive (y_steps k κ) (mem k) (mem' k)
  have meets {i E} {s : Finset (WittIndex C n)} {V : _ → X.FiltrationsModP} (hi : 0 < i)
      (h : Small i E) (h' : ∀ β ∈ s, Small 1 (V β)) :
      Small (i + #s) fun k => s.fold (· ⊓ ·) (E k) (V · k) := by
    induction s using Finset.cons_induction with
    | empty => exact h
    | cons β s _ ih =>
      obtain ⟨new, others⟩ := (forall_mem_cons ..).1 h'
      have raised : Small (i + #s) (V β) := ⟨new.1.mono (by omega), new.2⟩
      simpa only [fold_cons, card_cons] using! meet raised (ih others)
  have weight (ω) (hω : 1 ≤ ∑ β, ω β) : Small 1 fun k => (X.distributionFiltrations k).weightGE ω 0 :=
    ⟨hasSmallResidualHeight_weightGE hω ⟨le_rfl, N_mem.1⟩ one_pos,
      fun k => (y_steps k (ω · / ∑ β, ω β)).shift _⟩
  have order (β) (hβ : β ∈ I) : Small 1 fun k =>
      ((X.distributionFiltrations k).x β (z k β.1)).shift ((θ - X.corner (.inl β)) / (X.distributionFiltrations k).ρ) := by
    obtain ⟨i, hi, N, hN, eq⟩ := poles β hβ
    let l := θ - X.corner (.inl β)
    have level : |l| ≤ X.N + X.U := by
      grw [abs_sub, abs_of_nonneg hθ.1, hθ.2, abs_corner_le]
    have lt : 16 * ((Fintype.card (WittIndex C n)) * n) + 2 < X.errorRatio := by
      lia [X.mul_le_errorRatio, X.thousand_le_errorRatio]
    refine ⟨⟨_, (reducesWithNoise_linePoint eq).shift (l / X.errorRatio), ?_⟩,
      fun k => (x_steps k β).shift _⟩
    exact residualHeight_shift_div_le (residualHeight_linePoint_le hκ hi hN) (mod_cast lt) level
  have := X.nonempty_wittIndex
  have window : Small (1 + (Fintype.card (WittIndex C n))) fun k => (X.distributionFiltrations k).window := by
    unfold DistributionFiltrations.window
    exact meets one_pos (weight 1 DistributionFiltrations.one_le_sum_one)
      fun β _ => weight (Pi.single β 1) (by simp)
  have distributions : Small (1 + (Fintype.card (WittIndex C n)) + #I) fun k => (X.distributionFiltrations k).distributionsAt (z k) I θ := by
    unfold DistributionFiltrations.distributionsAt
    exact meets (by omega) window order
  exact distributions.1.mono (by lia [card_le_univ I, X.card_pos])
theorem hasSmallHeight_distributionsAt {I} (small : ∀ β ∈ I, X.HasDenominatorLE (z · β.1) 0)
    (hθ : θ ∈ Set.Icc 0 X.N) (hj : 3 * (Fintype.card (WittIndex C n)) ≤ j) :
    X.HasSmallHeight j fun k => (X.distributionFiltrations k).distributionsAt (z k) I θ := by
  have zero : X.weightPoint 0 = 0 := by
    simpa using! weightPoint_mul (X := X) 0 0
  rw [HasSmallHeight, ← zero]
  exact hasSmallResidualHeight_distributionsAt (fun _ => zero_le) small hθ hj
variable (X z) in
structure HasPolesAndNumerator (T : Finset (WittIndex C n)) (ω : C → ℝ≥0) (c₀ : C) : Prop where
  hasDenominatorLE : ∀ β ∈ T, X.HasDenominatorLE (z · β.1) (X.maxExponent * ω β.1)
  weight_le_one : ω ≤ 1
  weight_eq_one : ω c₀ = 1
  first_mem : X.firstWittCoord c₀ ∈ T
  exists_numerator : ∃ M : 𝓞 F, HasDominantDenominator M (X.t₀ ^ X.maxExponent) ∧
    ∀ᶠ k in (stageUltrafilter F), X.t₀ ^ X.maxExponent * z k c₀ = k.2.toPadicInt (X.t₀ ^ X.maxExponent + M)
omit [DecidableEq C] in
theorem HasPolesAndNumerator.one_le_sum {T ω c₀} (x : X.HasPolesAndNumerator z T ω c₀) :
    1 ≤ ∑ β : WittIndex C n, ω β.1 :=
  x.weight_eq_one.ge.trans
    (single_le_sum (f := fun β => ω β.1) (by simp) (mem_univ (X.firstWittCoord c₀)))
omit [DecidableEq C] in
theorem HasPolesAndNumerator.mul_weight_le {T ω c₀} (x : X.HasPolesAndNumerator z T ω c₀)
    (β : WittIndex C n) : X.maxExponent * ω β.1 ≤ X.maxExponent :=
  mul_le_of_le_one_right' (x.weight_le_one β.1)
omit [DecidableEq C] in
theorem le_gain_sub_cost {ν g : ℝ} (le_ν : (X.maxExponent * Real.log X.t₀ : ℝ) - 1 ≤ ν) (hg : g ∈ Set.Icc 0 X.N) (gap : γ + 2 ≤ g) :
    (X.maxExponent * Real.log X.t₀ : ℝ) ≤ g * ν - γ * (X.maxExponent * Real.log X.t₀ : ℝ) := by
  have g_le := calc g
    _ ≤ X.N := hg.2
    _ ≤ X.J := X.scales.le_monomial
    _ ≤ (X.maxExponent * Real.log X.t₀ : ℝ) := by simpa using X.pow_mul_J_le zero_le
  linear_combination g_le + (X.maxExponent * Real.log X.t₀ : ℝ) * gap + mul_le_mul_of_nonneg_left le_ν hg.1
variable (X o) in
structure NearlyContains (I : Finset (WittIndex C n)) (j : ℕ) (U : X.FiltrationsModP) : Prop where
  hasSmallHeight : X.HasSmallHeight j U
  relVal_le : ∀ᶠ k in (stageUltrafilter F), (X.maxExponent * Real.log X.t₀ : ℝ) * relVal ((X.distributionFiltrations k).distributionsAt (o k) I 0) (U k) ≤ (X.errorRatio ^ j * X.J : ℝ)
namespace NearlyContains
open DistributionFiltrations
variable {I I' : Finset (WittIndex C n)} {U U' : X.FiltrationsModP}
theorem of_le (low : X.HasSmallHeight j U)
    (le : ∀ᶠ k in (stageUltrafilter F), (X.distributionFiltrations k).distributionsAt (o k) I 0 ≤ U k) : X.NearlyContains o I j U :=
  ⟨low, le.mono fun k le => by
    rw [relVal_of_le le, mul_zero]
    positivity [X.J_pos]⟩
variable (h : X.NearlyContains o I j U)
include h
theorem mono (subset : I ⊆ I') : X.NearlyContains o I' j U :=
  ⟨h.hasSmallHeight, h.relVal_le.mono fun k rel_le => by
    grw [relVal_mono (distributionsAt_anti subset) le_rfl, rel_le]⟩
theorem sup (low : X.HasSmallHeight j U') : X.NearlyContains o I (j + 1) (U ⊔ U') :=
  ⟨h.hasSmallHeight.sup low, h.relVal_le.mono fun k rel_le => by
    grw [relVal_mono le_rfl (le_sup_left (b := U') k), rel_le, error_mono j.le_succ]⟩
theorem inf (h' : X.NearlyContains o I j U') : X.NearlyContains o I (j + 1) (U ⊓ U') := by
  refine ⟨h.hasSmallHeight.inf h'.hasSmallHeight, ?_⟩
  filter_upwards [h.relVal_le, h'.relVal_le] with k rel_le rel_le'
  grw [Pi.inf_apply, relVal_inf_le, mul_add, rel_le, rel_le', ← two_mul, mul_error_le 2]
theorem relVal_lt (hj : j + 2 ≤ 10 * (Fintype.card (WittIndex C n))) :
    ∀ᶠ k in (stageUltrafilter F), relVal ((X.distributionFiltrations k).distributionsAt (o k) I 0) (U k) <
      1 / (8 * X.errorRatio ^ (10 * (Fintype.card (WittIndex C n)) + 1)) := by
  filter_upwards [h.relVal_le] with k rel_le
  have J_pos := X.J_pos
  have le_ρ := X.le_errorRatio
  have le_D : (X.errorRatio ^ (j + (10 * (Fintype.card (WittIndex C n)) + 2)) * X.J : ℝ) ≤ (X.maxExponent * Real.log X.t₀ : ℝ) := X.pow_mul_J_le (by lia)
  have D_pos : (0 : ℝ) < (X.maxExponent * Real.log X.t₀ : ℝ) := le_D.trans_lt' (by positivity)
  calc relVal ((X.distributionFiltrations k).distributionsAt (o k) I 0) (U k)
    _ ≤ (X.errorRatio ^ j * X.J : ℝ) / (X.maxExponent * Real.log X.t₀ : ℝ) := (le_div_iff₀' D_pos).2 rel_le
    _ ≤ (X.errorRatio ^ j * X.J : ℝ) / (X.errorRatio ^ (j + (10 * (Fintype.card (WittIndex C n)) + 2)) * X.J : ℝ) := by gcongr
    _ = 1 / (X.errorRatio * X.errorRatio ^ (10 * (Fintype.card (WittIndex C n)) + 1)) := by field
    _ < 1 / (8 * X.errorRatio ^ (10 * (Fintype.card (WittIndex C n)) + 1)) := by
        gcongr
        linarith
variable {ω : C → ℝ≥0} {c₀ : C} (x : X.HasPolesAndNumerator o I ω c₀) {g : ℝ} (gap : γ + 2 ≤ g)
include x gap
omit h in
theorem mul_relVal_le_of_reducesWithNoise (hg : g ∈ Set.Icc 0 X.N)
    (U_mem : U ∈ Set.Icc ((fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) X.N) ⊓ (fun k => DistributionFiltrations.window (X.distributionFiltrations k))) (fun k => DistributionFiltrations.window (X.distributionFiltrations k))) {U₀ K₀ : X.toFiltrationCone}
    (E_name : X.smallIntegers.ReducesWithNoise (fun k => (X.distributionFiltrations k).distributionsAt (o k) I 0) T)
    (U_name : X.smallIntegers.ReducesWithNoise U U₀)
    (K_name : X.smallIntegers.ReducesWithNoise (U ⊓ (fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) γ) ⊔ U ⊓ (fun k => DistributionFiltrations.distributionsAt (X.distributionFiltrations k) 0 {firstWittCoord X c₀} g)) K₀)
    (tight : residualHeight X.t₀ (X.weightPoint fun β => X.maxExponent * ω β.1) T ≤ (X.errorRatio ^ j * X.J : ℝ))
    (U_low : residualHeight X.t₀ 0 U₀ ≤ (X.errorRatio ^ j * X.J : ℝ)) (K_low : residualHeight X.t₀ 0 K₀ ≤ (X.errorRatio ^ j * X.J : ℝ)) :
    (X.maxExponent * Real.log X.t₀ : ℝ) * relVal T K₀ ≤ (1 + 3 * X.N) * ((X.maxExponent * Real.log X.t₀ : ℝ) * relVal T U₀) + 15 * (X.errorRatio ^ (j + 1) * X.J : ℝ) := by
  let ρ : ℝ := X.errorRatio
  let s := ∑ β : WittIndex C n, ω β.1
  let ζ := X.weightPoint (ω ·.1 / s)
  let B := ∑ β : WittIndex C n, ω β.1 * X.corner (.inr β)
  let l := -B / s / ρ
  have Z_name (t) : X.smallIntegers.ReducesWithNoise ((fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) t)) (ζ.shift (l - t / s / ρ)) := by
    rw [show l - t / s / ρ = -(B + t) / s / ρ by ring]
    exact reducesWithNoise_weightGE t
  let E (k) := (X.distributionFiltrations k).distributionsAt (o k) I 0
  have E_le : E ≤ (fun k => DistributionFiltrations.window (X.distributionFiltrations k)) := fun _ => (le_distributionsAt_iff.1 le_rfl).1
  have weights : T ≤ ζ.shift l := by
    simpa using E_name.le (Z_name 0) fun k => (E_le k).trans (window_le x.one_le_sum)
  have heavy : (T ⊔ U₀) ⊓ ζ.shift (l - X.N / s / ρ) ≤ U₀ :=
    ((E_name.sup U_name).inf (Z_name X.N)).le U_name <|
      calc (E ⊔ U) ⊓ (fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) X.N) ≤ (fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) X.N) ⊓ (fun k => DistributionFiltrations.window (X.distributionFiltrations k)) := by grw [sup_le E_le U_mem.2, inf_comm]
        _ ≤ U := U_mem.1
  have K_le : K₀ ≤ U₀ := K_name.le U_name (by simp)
  have heavy' : U₀ ⊓ ζ.shift (l - γ / s / ρ) ≤ K₀ :=
    (U_name.inf (Z_name γ)).le K_name le_sup_left
  obtain ⟨M, far, fraction⟩ := x.exists_numerator
  let w := X.t₀ ^ X.maxExponent + M
  let β := X.firstWittCoord c₀
  let ξ' := X.linePoint β X.maxExponent w
  let ξ := X.linePoint β 0 0
  let a (θ : ℝ) := (θ - X.corner (.inl β)) / ρ
  have ξ'_name : X.smallIntegers.ReducesWithNoise (fun k => (X.distributionFiltrations k).x β (o k c₀)) ξ' :=
    reducesWithNoise_linePoint fraction
  have ξ_name : X.smallIntegers.ReducesWithNoise (fun k => (X.distributionFiltrations k).x β 0) ξ :=
    reducesWithNoise_linePoint (by simp)
  have below : T ≤ ξ'.shift (a 0) := E_name.le (ξ'_name.shift (a 0))
    fun _ => (le_distributionsAt_iff.1 le_rfl).2 β x.first_mem
  have low_order : (U ⊓ fun k => ((X.distributionFiltrations k).x β 0).shift (a g)) ≤ U ⊓ (fun k => DistributionFiltrations.distributionsAt (X.distributionFiltrations k) 0 {firstWittCoord X c₀} g) :=
    le_inf inf_le_left fun k =>
      le_distributionsAt_iff.2 ⟨inf_le_of_left_le (U_mem.2 k), by simp [a, ρ, β]⟩
  have order : U₀ ⊓ ξ.shift (a 0 + g / ρ) ≤ K₀ := by
    rw [show a 0 + g / ρ = a g by ring]
    exact (U_name.inf (ξ_name.shift (a g))).le K_name (le_sup_of_le_right low_order)
  have s_ne : s ≠ 0 := (one_pos.trans_le x.one_le_sum).ne'
  have η_eq : (X.weightPoint fun β => X.maxExponent * ω β.1) = (s * X.maxExponent) • ζ := by
    simp [ζ, ← weightPoint_mul, mul_comm s, mul_assoc, s_ne]
  have cost (t) :
      t / s / ρ * ((s * X.maxExponent : ℝ≥0) * normalizedLogAbsNorm ((X.t₀ : 𝓞 F) : F)) =
      t / ρ * (X.maxExponent * Real.log X.t₀ : ℝ) := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, map_natCast, normalizedLogAbsNorm_natCast]
    field
  let ν := normalizedLogAbsNorm ((w : 𝓞 F) : F)
  obtain ⟨coprime, le_ν : (X.maxExponent * Real.log X.t₀ : ℝ) - 1 ≤ ν, ν_le : ν ≤ X.U * X.J⟩ :=
    isCoprime_and_normalizedLogAbsNorm_mem far
  have gain : (X.maxExponent * Real.log X.t₀ : ℝ) ≤ g * ν - γ * (X.maxExponent * Real.log X.t₀ : ℝ) := le_gain_sub_cost le_ν hg gap
  have slope := calc (X.maxExponent * Real.log X.t₀ : ℝ) / ρ
    _ ≤ (g * ν - γ * (X.maxExponent * Real.log X.t₀ : ℝ)) / ρ := by grw [← gain]
    _ = g / ρ * ν - γ / ρ * (X.maxExponent * Real.log X.t₀ : ℝ) := by ring
  have congruent : (X.divisorPairing w).defect ξ' ξ ≤ X.J / X.U ^ 7 := defect_linePoint_le far rfl
  have low' : HasNegligibleHeight ξ := hasNegligibleHeight_linePoint
  have bound :
      (X.maxExponent * Real.log X.t₀ : ℝ) / ρ * (relVal T K₀ - relVal T U₀) ≤ 3 * (X.N / ρ * (X.maxExponent * Real.log X.t₀ : ℝ)) * relVal T U₀ + 15 * (X.errorRatio ^ j * X.J : ℝ) := by
    rw [← cost γ] at slope
    rw [← cost X.N]
    exact liouville_inequality_filtration X.normalizedLogAbsNorm_t₀_le
      (hasNegligibleHeight_weightPoint x.mul_weight_le)
      coprime ν_le η_eq low' congruent weights below heavy K_le heavy' order slope tight U_low K_low
  have le_ρ : 1000 ≤ ρ := le_errorRatio
  calc _ = (X.maxExponent * Real.log X.t₀ : ℝ) * relVal T U₀ + ρ * ((X.maxExponent * Real.log X.t₀ : ℝ) / ρ * (relVal T K₀ - relVal T U₀)) := by field
    _ ≤ (X.maxExponent * Real.log X.t₀ : ℝ) * relVal T U₀ + ρ * (3 * (X.N / ρ * (X.maxExponent * Real.log X.t₀ : ℝ)) * relVal T U₀ + 15 * (X.errorRatio ^ j * X.J : ℝ)) := by grw [bound]
    _ = _ := by field
theorem liouville (hγ : 0 ≤ γ) (hg : g ≤ X.N) (hj : 3 * (Fintype.card (WittIndex C n)) ≤ j)
    (U_mem : U ∈ Set.Icc ((fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) X.N) ⊓ (fun k => DistributionFiltrations.window (X.distributionFiltrations k))) (fun k => DistributionFiltrations.window (X.distributionFiltrations k))) : X.NearlyContains o I (j + 4) (U ⊓ (fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) γ) ⊔ U ⊓ (fun k => DistributionFiltrations.distributionsAt (X.distributionFiltrations k) 0 {firstWittCoord X c₀} g)) := by
  have Z_low : X.HasSmallHeight j ((fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) γ)) :=
    hasSmallResidualHeight_weightGE x.one_le_sum ⟨hγ, by linarith⟩ (by lia [X.card_pos])
  have g_mem : g ∈ Set.Icc 0 X.N := ⟨by linarith, hg⟩
  have O_low : X.HasSmallHeight j (fun k => DistributionFiltrations.distributionsAt (X.distributionFiltrations k) 0 {firstWittCoord X c₀} g) := hasSmallHeight_distributionsAt
    (fun _ _ => X.hasDenominatorLE_of_eq R.zero_mem_logHouseBall (by simp)) g_mem hj
  have hK : X.HasSmallHeight (j + 2) (U ⊓ (fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) γ) ⊔ U ⊓ (fun k => DistributionFiltrations.distributionsAt (X.distributionFiltrations k) 0 {firstWittCoord X c₀} g)) :=
    (h.hasSmallHeight.inf Z_low).sup (h.hasSmallHeight.inf O_low)
  refine ⟨hK.mono (by omega), ?_⟩
  obtain ⟨T, E_name, tight⟩ := hasSmallResidualHeight_distributionsAt (j := j + 2) x.mul_weight_le
    x.hasDenominatorLE ⟨le_rfl, N_mem.1⟩ (by omega)
  obtain ⟨U₀, U_name, U_low⟩ := h.hasSmallHeight.mono (j.le_add_right 2)
  obtain ⟨K₀, K_name, K_low⟩ := hK
  have near : (X.maxExponent * Real.log X.t₀ : ℝ) * relVal T U₀ ≤ (X.errorRatio ^ j * X.J : ℝ) :=
    le_of_tendsto ((E_name.tendsto_relVal U_name).const_mul _) h.relVal_le
  refine ((E_name.tendsto_relVal K_name).const_mul _).eventually_le_const ?_
  have factor : 1 + 3 * X.N < X.errorRatio := by
    unfold N
    linarith [X.le_errorRatio]
  calc (X.maxExponent * Real.log X.t₀ : ℝ) * relVal T K₀
    _ ≤ (1 + 3 * X.N) * ((X.maxExponent * Real.log X.t₀ : ℝ) * relVal T U₀) + 15 * (X.errorRatio ^ (j + 3) * X.J : ℝ) :=
        mul_relVal_le_of_reducesWithNoise x gap g_mem U_mem E_name U_name K_name tight U_low K_low
    _ < (X.errorRatio ^ (j + 1) * X.J : ℝ) + 15 * (X.errorRatio ^ (j + 3) * X.J : ℝ) := by
        grw [near, pow_succ' _ j, mul_assoc]
        gcongr
        positivity [X.J_pos, X.thousand_le_errorRatio]
    _ ≤ 16 * (X.errorRatio ^ (j + 3) * X.J : ℝ) := by linarith [X.error_mono (show j + 1 ≤ j + 3 by omega)]
    _ ≤ (X.errorRatio ^ (j + 4) * X.J : ℝ) := mul_error_le 16
theorem cut (hγ : 0 ≤ γ) (hg : g ≤ X.N) (hj : 3 * (Fintype.card (WittIndex C n)) ≤ j) :
    let Y := (U ⊔ (fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) X.N)) ⊓ (fun k => DistributionFiltrations.window (X.distributionFiltrations k))
    X.NearlyContains o I (j + 6) (Y ⊓ (fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) γ) ⊔ Y ⊓ (fun k => DistributionFiltrations.distributionsAt (X.distributionFiltrations k) 0 {firstWittCoord X c₀} g)) := by
  have window : X.NearlyContains o I (j + 1) (fun k => DistributionFiltrations.window (X.distributionFiltrations k)) :=
    of_le (hasSmallHeight_distributionsAt (z := o) (I := ∅) (by simp) N_mem (by omega))
      (.of_forall fun _ => (le_distributionsAt_iff.1 le_rfl).1)
  have heavy : X.NearlyContains o I (j + 1) (U ⊔ (fun k => DistributionFiltrations.weightGE (X.distributionFiltrations k) (ω ∘ Sigma.fst) X.N)) :=
    h.sup (hasSmallResidualHeight_weightGE x.one_le_sum N_mem (by lia [X.card_pos]))
  exact (heavy.inf window).liouville x gap hγ hg (by omega)
    ⟨inf_le_inf_right _ le_sup_right, inf_le_right⟩
end NearlyContains
end JetScales
end WittVanishing
end
end

-- New.WittVanishing.OneDenominator.SolutionAtPrime
section
open MvPolynomial WittJet NumberField DigitHeight Size
open WittVector (ghostComponent ghostComponent_eq_pow ofPadicInt)
noncomputable section
namespace WittVanishing
namespace PolynomialSystem
variable {F ι : Type} [Field F] {n s k : ℕ} (D : PolynomialSystem F ι n s k)
abbrev varWeight : Option ι → ℕ := (·.elim 1 D.denomExponent)
def paddedDen (o : Option ι) (o' : Option D.PointIndex) (I : Finset D.DenIndex) :
    MvPolynomial (Option ι) (𝓞 F) :=
  X o * X none ^ (k - D.denWeight - D.varWeight o) *
    rename (some ∘ D.proj) (homogenizedDen D.denDegree D.den o' I)
open Classical in
def projCoord : Option D.Entry → MvPolynomial (Option ι) (𝓞 F)
  | none => D.paddedDen none none .univ
  | some (.inl (.inl l)) => D.paddedDen (some l) none .univ
  | some (.inl (.inr l)) => D.paddedDen none (some l) .univ
  | some (.inr i) => D.paddedDen none none (.erase .univ i)
abbrev formDegree (_ : PolynomialSystem F ι n s k) : ℕ := k ^ 3
abbrev Coordinate (_ : PolynomialSystem F ι n s k) : Type := Fin (s + 1) × Option ι ⊕ Option ι
abbrev copy (a : Fin (s + 1)) (o : Option ι) : D.Coordinate := .inl (a, o)
def graph (b : Bool) : D.Coordinate → MvPolynomial (Option ι) (𝓞 F)
  | .inl (_, o) => X o
  | .inr none => X (some D.u) ^ D.formDegree + D.projCoord none ^ k ^ 2
  | .inr (some l) =>
    if b then bind₁ D.projCoord (homogenize none some (k ^ 2) (D.relation l)) else 0
def graphPoint [NumberField F] (v : PadicIntPoint F) (b : Bool) (z : Option ι → ℤ_[v.p])
    (c : D.Coordinate) :=
  eval₂ v.toPadicInt z (D.graph b c)
def activeFrom : D.Coordinate → ℕ := Sum.elim (·.1) 0
def weight : D.Coordinate → ℕ := Sum.elim (D.varWeight ·.2) fun _ ↦ D.formDegree
def activePoleWeight (i : ℕ) : D.Coordinate → NNReal :=
  {c | D.activeFrom c ≤ i ∧ c ≠ D.copy 0 D.u}.indicator (D.weight · / D.formDegree)
theorem le_formDegree : k ≤ D.formDegree := Nat.le_self_pow three_ne_zero _
theorem varWeight_mem : ∀ o, D.varWeight o ∈ Set.Icc 1 (k - D.denWeight)
  | none => ⟨le_rfl, Nat.sub_pos_of_lt D.denWeight_lt⟩
  | some l => ⟨D.denomExponent_pos l, Nat.le_sub_of_add_le (D.add_le l)⟩
theorem weight_mem : ∀ c, D.weight c ∈ Set.Icc 1 D.formDegree
  | .inl (_, o) => Set.Icc_subset_Icc_right (tsub_le_self.trans D.le_formDegree) (D.varWeight_mem o)
  | .inr _ => ⟨Nat.one_le_pow _ _ D.k_pos, le_rfl⟩
theorem isWeightedHomogeneous_projCoord (e) :
    (D.projCoord e).IsWeightedHomogeneous D.varWeight k := by
  suffices padded : ∀ o o' I, (D.paddedDen o o' I).IsWeightedHomogeneous D.varWeight k by
    fun_cases D.projCoord e <;> exact padded ..
  intro o o' I
  let w := D.denomExponent (D.proj none)
  let c := D.denWeight
  let P := homogenizedDen D.denDegree D.den o' I
  have form : P.IsHomogeneous (1 + D.denDegree) :=
    (isHomogeneous_X _ o').mul (isHomogeneous_homogenize ..)
  have den : P.IsWeightedHomogeneous (D.varWeight ∘ some ∘ D.proj) c := by
    simpa [Function.comp_def, D.denomExponent_proj] using form.smul_const w
  have var (o) := isWeightedHomogeneous_X (𝓞 F) D.varWeight o
  have product : (D.paddedDen o o' I).IsWeightedHomogeneous D.varWeight
      (D.varWeight o + (k - c - D.varWeight o) * 1 + c) :=
    ((var o).mul ((var none).pow _)).mul den.rename
  convert product
  lia [(D.varWeight_mem o).2, D.denWeight_lt]
variable [Fintype ι]
theorem card_wittIndex :
    Fintype.card (WittIndex D.Coordinate n) = (s + 2) * Fintype.card (Option ι) * n := by
  simp [add_mul, two_mul, add_assoc]
theorem n_le_card_wittIndex : n ≤ Fintype.card (WittIndex D.Coordinate n) :=
  D.card_wittIndex ▸ Nat.le_mul_of_pos_left _ (by positivity)
abbrev activeBlocks (i : ℕ) : Finset (WittIndex D.Coordinate n) := {β | D.activeFrom β.1 ≤ i}
variable [NumberField F]
structure ScaledSolution (R : Subring (𝓞 F)) extends JetScales R n D.Coordinate where
  e : ℕ
  mul_card_le : 2 ^ 12 * Fintype.card (WittIndex D.Coordinate n) ≤ k
  exponent_eq : maxExponent = D.formDegree * e
  le_errorRatio : k ^ (4 * s + 11) ≤ errorRatio
  y : ι → 𝓞 F
  z : D.Entry → F
  denValue : 𝓞 F
  ne_zero : denValue ≠ 0
  coprime : IsCoprime (t₀ : 𝓞 F) denValue
  denValue_mem : denValue ∈ R.logHouseBall (k * Real.log (t₀ ^ e : ℕ) - 1)
  isSolution : D.IsSolution R (t₀ ^ e) (J / errorRatio) denValue y z
variable {D} {R : Subring (𝓞 F)} (S : ScaledSolution D R)
namespace ScaledSolution
include S in
theorem mul_n_le : 2 ^ 12 * n ≤ k := by grw [D.n_le_card_wittIndex, S.mul_card_le]
theorem mul_degree_lt_errorRatio : n * (6 * D.formDegree) < S.errorRatio :=
  calc _ < 2 ^ 12 * n * k ^ 3 := by lia [Nat.mul_pos S.depth_pos (pow_pos D.k_pos 3)]
    _ ≤ k ^ 4 := by grw [S.mul_n_le, ← pow_succ']
    _ ≤ S.errorRatio := (Nat.pow_le_pow_right D.k_pos (by omega)).trans S.le_errorRatio
abbrev t : ℕ := S.t₀ ^ S.e
theorem denValue_pow_mem :
    S.denValue ^ k ^ 2 ∈ R.logHouseBall (D.formDegree * Real.log S.t - 1) := by
  refine R.logHouseBall_mono ?_ (R.pow_mem_logHouseBall S.denValue_mem _)
  push_cast
  linarith [one_le_pow₀ (n := 2) (Nat.one_le_cast (α := ℝ).2 D.k_pos)]
theorem hasDominantDenominator :
    HasDominantDenominator (S.denValue ^ k ^ 2) (S.t ^ D.formDegree) := by
  have t_pos : 0 < S.t := pow_pos S.t₀_ne_zero.pos _
  refine ⟨by simpa using S.coprime.symm.pow.pow_right, by positivity, ?_⟩
  grw [S.denValue_pow_mem.2, Real.exp_one_gt_two, ← Real.exp_add, add_sub_cancel,
    ← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow S.t]
abbrev smallPolys (g : ℕ) := smallPolysOver g (R.logHouseBall (S.J / S.errorRatio)) (Option ι)
theorem projCoord_mem (e) : D.projCoord e ∈ S.smallPolys (2 * k) := by
  suffices padded : ∀ o o' I, D.paddedDen o o' I ∈ S.smallPolys (2 * k) by
    fun_cases D.projCoord e <;> exact padded ..
  intro o o' I
  let c := D.denWeight
  have le_c : 1 + D.denDegree ≤ c := Nat.le_mul_of_pos_right _ (D.denomExponent_pos _)
  have size_le : 1 + (k - c - D.varWeight o) + (1 + 2 * D.denDegree) ≤ 2 * k := by
    lia [D.denWeight_lt]
  exact smallPolysOver_mono size_le le_rfl <| mul_mem_smallPolyValues_add
    (mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) (X_pow_mem_smallPolysOver ..))
    (rename_mem_smallPolysOver (homogenizedDen_mem (S.isSolution.den_mem I) o') _)
theorem relation_mem (l) :
    D.relation l ∈ smallPolysOver (k ^ 2) (R.logHouseBall (S.J / S.errorRatio)) _ :=
  smallPolysOver_mono (Nat.le_self_pow two_ne_zero _) le_rfl (S.isSolution.relation_mem l)
theorem graph_mem (b c) : (D.graph b c).IsWeightedHomogeneous D.varWeight (D.weight c) ∧
    D.graph b c ∈ S.smallPolys (6 * D.formDegree) := by
  have mono {g g'} (le : g ≤ g') : S.smallPolys g ⊆ S.smallPolys g' := smallPolysOver_mono le le_rfl
  have one_le : 1 ≤ D.formDegree := (D.weight_mem (.inr none)).1
  match b, c with
  | _, .inl _ => exact ⟨isWeightedHomogeneous_X .., mono (by lia) (X_mem_smallPolysOver _)⟩
  | _, .inr none =>
    have form_u : (X (some D.u) ^ k ^ 3).IsWeightedHomogeneous (R := 𝓞 F) D.varWeight (k ^ 3) := by
      simpa [D.denomExponent_u] using (isWeightedHomogeneous_X _ D.varWeight (some D.u)).pow _
    have form_den : (D.projCoord none ^ k ^ 2).IsWeightedHomogeneous D.varWeight (k ^ 2 • k) :=
      (D.isWeightedHomogeneous_projCoord none).pow _
    have size_den : D.projCoord none ^ k ^ 2 ∈ S.smallPolys (k ^ 2 * (2 * k)) :=
      pow_mem_smallPolyValues_mul (S.projCoord_mem none) _
    exact ⟨form_u.add form_den, add_mem_smallPolyValues_of_lt (X_pow_mem_smallPolysOver ..) size_den (by lia)⟩
  | false, .inr (some _) => exact ⟨isWeightedHomogeneous_zero .., zero_mem_smallPolyValues⟩
  | true, .inr (some l) =>
    let ρ := homogenize none some (k ^ 2) (D.relation l)
    have ρ_form : ρ.IsHomogeneous (k ^ 2) := isHomogeneous_homogenize ..
    have form : (bind₁ D.projCoord ρ).IsWeightedHomogeneous D.varWeight (k ^ 2 • k) :=
      (ρ_form.smul_const k).aeval_mem (weightedHomogeneousSubmodule _ D.varWeight)
        (by simpa using D.isWeightedHomogeneous_projCoord)
    have size : bind₁ D.projCoord ρ ∈ S.smallPolys (2 * k ^ 2 * (2 * k + 1)) :=
      bind₁_mem_smallPolysOver (homogenize_mem_smallPolysOver (S.relation_mem l) ..)
        (by positivity [D.k_pos]) S.projCoord_mem
    have le : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right D.k_pos (by omega)
    exact ⟨form, mono (by lia) size⟩
include S in
theorem eval₂_graph_true {A : Type} [CommRing A] {σ : 𝓞 F →+* A} {x y}
    (coord_eq : ∀ o, eval₂ σ x (D.projCoord (some o)) = y o * eval₂ σ x (D.projCoord none)) (l) :
    eval₂ σ x (D.graph true (.inr (some l))) = eval₂ σ x (D.projCoord none) ^ k ^ 2 *
      eval₂ σ y (D.relation l) :=
  (eval₂Hom_bind₁ ..).trans <| eval₂_homogenize
    (totalDegree_le_of_mem_smallPolysOver (S.relation_mem l)) σ coord_eq
section
variable {A : Type} [CommRing A] {σ : 𝓞 F →+* A} {x : Option ι → A} {z : D.Entry → A}
  (ratio : ∀ l, x (D.proj (some l)) = z (.inl (.inr l)) * x (D.proj none))
include S ratio
theorem eval₂_paddedDen (o o' I) : eval₂ σ x (D.paddedDen o o' I) =
    x o * x none ^ (k - D.denWeight - D.varWeight o) * (x (D.proj o') *
      (x (D.proj none) ^ D.denDegree * ∏ i ∈ I, eval₂ σ (z ∘ .inl) (D.atlas.den i))) := by
  simp only [paddedDen, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename]
  exact congrArg _ (eval₂_homogenizedDen (S.isSolution.den_mem I) σ ratio o')
theorem eval₂_projCoord_some
    (power : ∀ l, x (some l) = x none ^ D.denomExponent l * z (.inl (.inl l)))
    (isPoint : D.atlas.IsPoint σ z) (e) :
    eval₂ σ x (D.projCoord (some e)) = z e * eval₂ σ x (D.projCoord none) := by
  classical
  let a := k - D.denWeight
  rcases e with (l | l) | i <;> simp only [projCoord, S.eval₂_paddedDen ratio]
  ·
    have padded {o y} (eq : x o = x none ^ D.varWeight o * y) :
        x o * x none ^ (a - D.varWeight o) = y * x none ^ a := by
      rw [eq, mul_right_comm, pow_mul_pow_sub _ (D.varWeight_mem o).2, mul_comm]
    rw [padded (power l), padded (y := 1) (by simp), one_mul, mul_assoc]
  ·
    rw [ratio]
    ring
  ·
    let e (j) := eval₂ σ (z ∘ .inl) (D.atlas.den j)
    have erased : ∏ j ∈ .erase .univ i, e j = z (.inr i) * ∏ j, e j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, mul_comm (z _), isPoint i,
        one_mul]
    rw [erased]
    ring
end
def numerator : D.Coordinate → 𝓞 F
  | .inl (_, o) => o.elim 1 S.y
  | .inr o => o.elim (S.t ^ D.formDegree + S.denValue ^ k ^ 2) 0
theorem numerator_mem : ∀ c, S.numerator c ∈ R.logHouseBall (D.weight c * Real.log S.t + 1)
  | .inl (_, none) => R.one_mem_logHouseBall (by positivity)
  | .inl (_, some l) => S.isSolution.mem l
  | .inr none => by
    have t_pow : (S.t : 𝓞 F) ^ D.formDegree ∈ R.logHouseBall (D.formDegree * Real.log S.t) :=
      R.pow_mem_logHouseBall (R.natCast_mem_logHouseBall (Real.le_exp_log _)) _
    exact R.add_mem_logHouseBall t_pow (R.logHouseBall_mono (sub_le_self _ zero_le_one)
      S.denValue_pow_mem)
  | .inr (some _) => R.zero_mem_logHouseBall
theorem eval_projCoord_none : eval (S.numerator ∘ D.copy 0) (D.projCoord none) = S.denValue := by
  simpa [projCoord, paddedDen, numerator, eval_rename] using! S.isSolution.eval_den
theorem eval_graph (b c) : eval (S.numerator ∘ D.copy 0) (D.graph b c) = S.numerator c := by
  match b, c with
  | _, .inl _ => exact eval_X _
  | _, .inr none => simp [graph, numerator, eval_projCoord_none, S.isSolution.apply_u]
  | false, .inr (some _) => simp [graph, numerator]
  | true, .inr (some l) =>
    let σ := algebraMap (𝓞 F) F
    let x : Option ι → F := σ ∘ S.numerator ∘ D.copy 0
    have power (l) : x (some l) = x none ^ D.denomExponent l * S.z (.inl (.inl l)) := by
      simp [x, σ, numerator, S.isSolution.apply_inl]
    have coord_eq := S.eval₂_projCoord_some S.isSolution.apply_proj power S.isSolution.isPoint
    have zero := calc σ (eval (S.numerator ∘ D.copy 0) (D.graph true (.inr l)))
      _ = eval₂ σ x (D.projCoord none) ^ k ^ 2 * eval₂ σ S.z (D.relation l) :=
          (eval₂_comp ..).trans (S.eval₂_graph_true coord_eq l)
      _ = 0 := mul_eq_zero_of_right _ (S.isSolution.aeval_relation l)
    simpa [σ] using! zero
def solutionPoint (st : FiltrationCone.Stage F) (c : D.Coordinate) : ℤ_[st.2.p] :=
  Ring.inverse (S.t : ℤ_[st.2.p]) ^ D.weight c * st.2.toPadicInt (S.numerator c)
open FiltrationCone in
theorem eventually_isUnit_t :
    ∀ᶠ st : Stage F in stageUltrafilter F, IsUnit (S.t : ℤ_[st.2.p]) := by
  simpa only [map_natCast] using eventually_isUnit (F := F) (a := S.t) (by simp [S.t₀_ne_zero])
theorem eventually_pow_mul_solutionPoint (c) : ∀ᶠ st in FiltrationCone.stageUltrafilter F,
    S.t₀ ^ (S.e * D.weight c) * S.solutionPoint st c = st.2.toPadicInt (S.numerator c) :=
  S.eventually_isUnit_t.mono fun _ unit ↦ by
    rw [pow_mul, ← Nat.cast_pow, solutionPoint, Ring.inverse_pow,
      Ring.mul_inverse_cancel_left _ _ (unit.pow _)]
theorem solutionPoint_copy_u {st : FiltrationCone.Stage F} (unit : IsUnit (S.t : ℤ_[st.2.p])) :
    S.solutionPoint st (D.copy 0 D.u) = 1 := by
  simpa [solutionPoint, weight, D.denomExponent_u, numerator, S.isSolution.apply_u] using
    Ring.inverse_mul_cancel _ unit
theorem eval₂_solutionPoint (st : FiltrationCone.Stage F) {f e}
    (hf : IsWeightedHomogeneous D.varWeight f e) :
    eval₂ st.2.toPadicInt (S.solutionPoint st ∘ D.copy 0) f =
      Ring.inverse (S.t : ℤ_[_]) ^ e * st.2.toPadicInt (eval (S.numerator ∘ D.copy 0) f) := by
  let := st.2.toPadicInt.toAlgebra
  rw [eval₂_comp]
  exact hf.aeval_weightedSMul ..
theorem graphPoint_solutionPoint (st : FiltrationCone.Stage F) (b) :
    D.graphPoint st.2 b (S.solutionPoint st ∘ D.copy 0) = S.solutionPoint st := by
  ext1 c
  rw [graphPoint, S.eval₂_solutionPoint st (S.graph_mem b c).1, S.eval_graph]
  rfl
theorem hasDenominatorLE_graphPoint (b) {y : Option ι → ℕ} (lt : ∀ l, y l < S.W) (c) :
    S.HasDenominatorLE (fun st ↦ D.graphPoint st.2 b (y ·) c) 0 := by
  let z (l) : 𝓞 F := y l
  let g := 6 * D.formDegree
  let ρ := S.errorRatio
  let ε := S.J / ρ
  have g_lt : g < ρ := (Nat.le_mul_of_pos_left _ S.depth_pos).trans_lt S.mul_degree_lt_errorRatio
  have ρ_pos : (0 : ℝ) < ρ := mod_cast g_lt.pos
  have W_le : S.W ≤ ε := (le_div_iff₀ ρ_pos).2 S.scales.le_monomial
  have g_le : g ≤ ε := by grw [g_lt, ← W_le, ← S.errorRatio_le]
  have nonneg : 0 ≤ ε := g.cast_nonneg.trans g_le
  have z_mem (l) : z l ∈ R.logHouseBall ε := Subring.natCast_mem_logHouseBall <| by
    grw [lt l, W_le, ← Real.add_one_le_exp, ← zero_le_one, add_zero]
  have value_mem : eval z (D.graph b c) ∈ R.logHouseBall (g * (ε + 1)) :=
    R.eval_mem_logHouseBall (S.graph_mem b c).2 nonneg le_rfl z_mem
  have size_le := calc g * (ε + 1)
    _ ≤ (g + 1) * ε := by linarith
    _ ≤ ρ * ε := mul_le_mul_of_nonneg_right (mod_cast g_lt) nonneg
    _ = S.J := mul_div_cancel₀ _ ρ_pos.ne'
  exact S.hasDenominatorLE_of_eq (R.logHouseBall_mono size_le value_mem)
    (by simp [z, graphPoint, eval₂_comp, Function.comp_def])
theorem hasPolesAndNumerator (i : ℕ) : S.HasPolesAndNumerator S.solutionPoint (D.activeBlocks i)
    (D.activePoleWeight i) (.inr none) where
  hasDenominatorLE := by
    rintro ⟨c, _⟩ mem
    obtain rfl | ne := eq_or_ne c (D.copy 0 D.u)
    ·
      refine S.hasDenominatorLE_of_eq (R.one_mem_logHouseBall S.J_pos.le) ?_
      filter_upwards [S.eventually_isUnit_t] with _ unit
      rw [S.solutionPoint_copy_u unit, map_one]
    let w := D.weight c
    have pole : D.activePoleWeight i c = w / D.formDegree :=
      Set.indicator_of_mem (by simpa [ne] using mem) _
    have exponent_eq : (S.e * w : ℕ) = S.maxExponent * D.activePoleWeight i c := by
      have k_pos := D.k_pos
      simp [pole, S.exponent_eq, field]
    have size : S.numerator c ∈ R.logHouseBall ((S.e * w : ℕ) * Real.log S.t₀ + S.J) := by
      refine R.logHouseBall_mono ?_ (S.numerator_mem c)
      push_cast [Real.log_pow]
      linarith [(S.scales.le_monomial : 1 ≤ S.J)]
    exact ⟨S.e * w, exponent_eq.le, S.numerator c, size, S.eventually_pow_mul_solutionPoint c⟩
  weight_le_one := Set.indicator_le fun c _ ↦
    div_le_one_of_le₀ (Nat.cast_le.2 (D.weight_mem c).2) zero_le
  weight_eq_one := by
    simp [activePoleWeight, activeFrom, weight, D.k_pos.ne']
  first_mem := by simp [activeFrom]
  exists_numerator := by
    use S.denValue ^ k ^ 2
    simp only [S.exponent_eq, pow_mul']
    exact ⟨S.hasDominantDenominator,
      by simpa [pow_mul, numerator] using! S.eventually_pow_mul_solutionPoint (.inr none)⟩
end ScaledSolution
structure SolutionAtPrime where
  stage : FiltrationCone.Stage F
  isUnit_t : IsUnit (S.t : ℤ_[stage.2.p])
  isUnit_denValue : IsUnit (stage.2.toPadicInt S.denValue)
  isUnit_numerator : IsUnit (stage.2.toPadicInt (S.numerator (.inr none)))
open FiltrationCone in
theorem ScaledSolution.eventually_exists_solutionAtPrime :
    ∀ᶠ st in stageUltrafilter F, ∃ Y : SolutionAtPrime S, Y.stage = st := by
  have ne : S.numerator (.inr none) ≠ 0 := by
    simpa [numerator, add_comm] using S.hasDominantDenominator.add_mul_ne_zero 0
  filter_upwards [S.eventually_isUnit_t, eventually_isUnit S.ne_zero, eventually_isUnit ne]
    with st t denValue numerator using ⟨⟨st, t, denValue, numerator⟩, rfl⟩
namespace SolutionAtPrime
variable {S} (Y : SolutionAtPrime S)
abbrev prime : PadicIntPoint F := Y.stage.2
abbrev ConstantField : Type := (AlgebraicClosure (ZMod Y.prime.p))
variable (b : Bool) {i : ℕ} {γ : ℝ}
abbrev forms := weightedHomogeneousSubmodule (ConstantField Y)
  (normalizedWeight Y.prime.p (n := n) (D.weight ·))
instance : GradedAlgebra (forms Y) := weightedGradedAlgebra ..
theorem forms_le_weightLE {ω : _ → ℝ} {a : ℕ} (le : ∀ c, ω c ≤ D.weight c / a) :
    (forms Y) γ ≤ weightLE (ConstantField Y) (normalizedWeight Y.prime.p ω) (γ / a) := by
  refine fun _ form ↦ mem_weightLE.2 fun m hm ↦ ?_
  rw [← form (mem_support_iff.1 hm)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, coordWeight, Pi.div_apply,
    smul_div_assoc, div_right_comm _ _ (a : ℝ)]
  grw [le]
  simp
abbrev genericCoord : D.Coordinate → WittVector Y.prime.p (JetRing (ConstantField Y) D.Coordinate n) :=
  genericWittPoint Y.prime.p (ConstantField Y) n
theorem isIsobaricBelow_genericCoord (c) :
    (Y.genericCoord c).IsIsobaricBelow (forms Y) n (D.weight c / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) :=
  isIsobaricBelow_genericWittPoint fun j ↦ isWeightedHomogeneous_X
    (σ := WittIndex D.Coordinate n) _ _ ⟨c, j⟩
abbrev evalCopy (a : Fin (s + 1)) :=
  eval₂Hom (baseChange _ Y.prime.toWittVector) (Y.genericCoord ∘ D.copy a)
def toJetRing : MvPolynomial (Option ι) (𝓞 F) →+* JetRing (ConstantField Y) D.Coordinate n :=
  (ghostComponent (n - 1)).comp (Y.evalCopy 0)
section
variable {f : MvPolynomial (Option ι) (𝓞 F)} {e : ℕ} (hf : f.IsWeightedHomogeneous D.varWeight e)
include hf
theorem isIsobaricBelow_evalCopy {ℬ : ℝ → Submodule (ConstantField Y) (JetRing (ConstantField Y) D.Coordinate n)}
    [SetLike.GradedMonoid ℬ] {a}
    (var : ∀ o, (Y.genericCoord (D.copy a o)).IsIsobaricBelow ℬ n (D.varWeight o / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1)))) :
    (Y.evalCopy a f).IsIsobaricBelow ℬ n (e / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) := by
  simp only [div_eq_mul_inv, ← nsmul_eq_mul] at var ⊢
  exact (hf.smul_const _).eval₂_mem (WittVector.isobaricBelow Y.prime.p n ℬ) (φ := baseChange ..)
    (fun _ ↦ WittVector.IsIsobaricBelow.const _) var
theorem isIsobaricBelow_forms (a) : (Y.evalCopy a f).IsIsobaricBelow (forms Y) n (e / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) :=
  Y.isIsobaricBelow_evalCopy hf fun o ↦ Y.isIsobaricBelow_genericCoord (D.copy a o)
theorem toJetRing_mem : Y.toJetRing f ∈ (forms Y) e := by
  simpa [mul_div_cancel₀, NeZero.ne] using!
    (Y.isIsobaricBelow_forms hf 0).ghostComponent_mem S.depth_pos (n - 1)
end
theorem ghostComponent_genericCoord (c) :
    ghostComponent (n - 1) (Y.genericCoord c) = X (S.firstWittCoord c) ^ Y.prime.p ^ (n - 1) := by
  simp [ghostComponent_eq_pow, genericWittPoint, S.depth_pos]
theorem padicEval_genericCoord (z c) :
    padicEval (ConstantField Y) _ z (ghostComponent (n - 1) (Y.genericCoord c)) =
      ghostComponent (n - 1) (ofPadicInt _ (ConstantField Y) (z c)) := by
  simp [ghostComponent_eq_pow, genericWittPoint, padicEval, S.depth_pos]
theorem padicEval_toJetRing (z f) :
    padicEval (ConstantField Y) _ z (Y.toJetRing f) =
      ghostComponent (n - 1) (ofPadicInt _ (ConstantField Y) (eval₂ Y.prime.toPadicInt (z ∘ D.copy 0) f)) := by
  induction f using MvPolynomial.induction_on with
  | C => simp [toJetRing, ghostComponent_eq_pow, PadicIntPoint.toWittVector]
  | add _ _ hf hg => simp [hf, hg]
  | mul_X _ _ hf =>
    simp only [map_mul, eval₂_mul, hf]
    simp [toJetRing, padicEval_genericCoord]
theorem padicEval_toJetRing_ne_zero :
    padicEval (ConstantField Y) _ (S.solutionPoint Y.stage) (Y.toJetRing (D.projCoord none)) ≠ 0 := by
  have unit : IsUnit
      (eval₂ Y.prime.toPadicInt (S.solutionPoint Y.stage ∘ D.copy 0) (D.projCoord none)) := by
    rw [S.eval₂_solutionPoint _ (D.isWeightedHomogeneous_projCoord none), S.eval_projCoord_none]
    exact (Y.isUnit_t.ringInverse.pow _).mul Y.isUnit_denValue
  exact (Y.padicEval_toJetRing ..).trans_ne ((unit.map _).map _).ne_zero
def orderAlongGraph (i : ℕ) (r : ℝ) : Submodule (ConstantField Y) (JetRing (ConstantField Y) D.Coordinate n) :=
  ⨅ z, orderGEAt _ (D.graphPoint Y.prime b z) (D.activeBlocks i) r
instance : SetLike.GradedMonoid (Y.orderAlongGraph b i) where
  one_mem := by simp [orderAlongGraph, SetLike.one_mem_graded]
  mul_mem := by simp +contextual [orderAlongGraph, SetLike.mul_mem_graded]
theorem mem_orderAlongGraph_zero (P) : P ∈ Y.orderAlongGraph b i 0 :=
  (Submodule.mem_iInf _).2 fun _ ↦ mem_orderGEAt_zero P
abbrev graphError (a c) := Y.genericCoord c - Y.evalCopy a (D.graph b c)
theorem isIsobaricBelow_forms_graphError (a c) :
    (Y.graphError b a c).IsIsobaricBelow (forms Y) n (D.weight c / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) :=
  (Y.isIsobaricBelow_genericCoord c).sub (Y.isIsobaricBelow_forms (S.graph_mem b c).1 a)
theorem isIsobaricBelow_graphError (a : Fin (s + 1)) {c} (active : D.activeFrom c ≤ a) :
    (Y.graphError b a c).IsIsobaricBelow (Y.orderAlongGraph b a) n (1 / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) := by
  refine fun j hj ↦ (Submodule.mem_iInf _).2 fun y ↦ ?_
  let z := D.graphPoint Y.prime b y
  let 𝒥 := WittVector.isobaricBelow Y.prime.p n (orderGEAt _ z (D.activeBlocks a))
  let const := baseChange (JetRing (ConstantField Y) D.Coordinate n) (ofPadicInt Y.prime.p (ConstantField Y))
  have var {c} (active : D.activeFrom c ≤ a) : Y.genericCoord c - const (z c) ∈ 𝒥 (1 / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) :=
    fun j hj ↦ vanishingOrderGE_anti (by simp [coordWeight, active])
      (coeff_sub_mem_vanishingOrderGE _ _ ⟨c, j, hj⟩)
  have base (o) : Y.genericCoord (D.copy a o) - const (y o) ∈ 𝒥 (1 / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) := by
    simpa [z, graphPoint, graph] using var (c := D.copy a o) le_rfl
  have top (x) : x ∈ 𝒥 0 := fun _ _ ↦ by simpa using mem_orderGEAt_zero _
  let f := D.graph b c
  have value : const (z c) = eval₂ (const.comp Y.prime.toPadicInt) (const ∘ y) f :=
    eval₂_comp_left ..
  have congruent : Y.evalCopy a f - const (z c) ∈ 𝒥 (1 / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) :=
    value ▸ eval₂_sub_eval₂_mem top _ base f
  simpa only [sub_sub_sub_cancel_right] using sub_mem (var active) congruent j hj
abbrev poleLE (i : ℕ) : ℝ → Submodule (ConstantField Y) (JetRing (ConstantField Y) D.Coordinate n) :=
  weightLE (ConstantField Y) (normalizedWeight Y.prime.p (D.activePoleWeight i ·))
theorem X_mem_poleLE {v : WittIndex D.Coordinate n} (free : D.activePoleWeight i v.1 = 0) :
    X v ∈ Y.poleLE i 0 :=
  weightLE_mono (by simp [coordWeight, free]) (X_mem_weightLE v)
theorem forms_le_poleLE : (forms Y) γ ≤ Y.poleLE i (γ / (formDegree D)) :=
  Y.forms_le_weightLE fun c ↦ mod_cast Set.indicator_le_self _ (fun c ↦ (D.weight c / (formDegree D) : NNReal)) c
theorem forms_le_poleLE_sup (hi : i < s) (r : ℝ) :
    (forms Y) γ ≤ (forms Y) γ ⊓ Y.poleLE i r ⊔ (forms Y) γ ⊓ Y.orderAlongGraph b (i + 1) r := by
  let ℳ (γ) := ⨆ r', (forms Y) γ ⊓ (Y.poleLE i r' ⊓ Y.orderAlongGraph b (i + 1) r')
  have sorted : ℳ γ ≤ (forms Y) γ ⊓ Y.poleLE i r ⊔ (forms Y) γ ⊓ Y.orderAlongGraph b (i + 1) r := by
    refine iSup_le fun r' _ ⟨form, pole, order⟩ ↦ ?_
    obtain low | high := le_total r' r
    · exact Submodule.mem_sup_left ⟨form, weightLE_mono low pole⟩
    · exact Submodule.mem_sup_right ⟨form, iInf_mono (fun _ ↦ vanishingOrderGE_anti high) order⟩
  have mul_le (γ γ') : ℳ γ * ℳ γ' ≤ ℳ (γ + γ') := by
    simp only [ℳ, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, Submodule.mul_le]
    exact fun r r' _ ⟨form, pole, order⟩ _ ⟨form', pole', order'⟩ ↦ open SetLike in
      Submodule.mem_iSup_of_mem (r' + r)
        ⟨mul_mem_graded form form', mul_mem_graded pole pole', mul_mem_graded order order'⟩
  have : SetLike.GradedMonoid ℳ :=
    { one_mem := Submodule.mem_iSup_of_mem 0 (by simp [SetLike.one_mem_graded])
      mul_mem _ _ _ _ h h' := mul_le _ _ (Submodule.mul_mem_mul h h') }
  suffices coord : ∀ c, (Y.genericCoord c).IsIsobaricBelow ℳ n (D.weight c / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) by
    refine fun f form ↦ sorted ?_
    simpa using form.aeval_mem ℳ (x := X) fun v ↦ by
      simpa only [coeff_genericWittPoint] using! coord v.1 v.2 v.2.2
  have free {c} (later : i < D.activeFrom c) :
      (Y.genericCoord c).IsIsobaricBelow ℳ n (D.weight c / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) :=
    isIsobaricBelow_genericWittPoint fun j ↦ Submodule.mem_iSup_of_mem 0
      ⟨isWeightedHomogeneous_X .., Y.X_mem_poleLE (by simp [activePoleWeight, later.not_ge]),
        Y.mem_orderAlongGraph_zero b _⟩
  refine fun c ↦ (le_or_gt _ i).elim (fun active ↦ ?_) free
  let a : Fin (s + 1) := ⟨i + 1, by omega⟩
  have value : (Y.evalCopy a (D.graph b c)).IsIsobaricBelow ℳ n (D.weight c / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) :=
    Y.isIsobaricBelow_evalCopy (S.graph_mem b c).1 fun o ↦
      free (c := D.copy a o) i.lt_succ_self
  have error : (Y.graphError b a c).IsIsobaricBelow ℳ n (D.weight c / ((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1))) := fun j hj ↦ by
    have form := Y.isIsobaricBelow_forms_graphError b a c j hj
    have order := Y.isIsobaricBelow_graphError b a active.step j hj
    refine Submodule.mem_iSup_of_mem _ ⟨form, weightLE_mono ?_ (Y.forms_le_poleLE form), order⟩
    grw [(D.weight_mem c).2, smul_div_assoc, div_right_comm, div_self_le_one]
  simpa [graphError] using error.add value
end SolutionAtPrime
end PolynomialSystem
end WittVanishing
end
end

-- New.WittVanishing.OneDenominator.ReductionToForms
section
open MvPolynomial WittJet Valuation Filter NumberField Ideal
open WittVector (ghostComponent ghostComponent_eq_pow)
open scoped NNReal Pointwise
noncomputable section
theorem Ideal.pow_mul_mem_of_sub_pow_mem {R : Type*} [CommRing R] {J : Ideal R} {u v z w : R}
    {a b c G : ℕ} (le : a + b + c ≤ G) (hu : u ^ a ∈ J) (hv : v ^ b * w ∈ J)
    (hz : (z - (u + v)) ^ c ∈ J) : z ^ G * w ∈ J := by
  have sum : (u + v) ^ (a + b) ∈ J.colon {w} := add_pow_mem_of_pow_mem_of_le _ (le_colon hu) (Submodule.mem_colon_singleton.2 hv) le_self_add
  simpa using add_pow_mem_of_pow_mem_of_le _ sum (le_colon hz) le.step
namespace WittVanishing.PolynomialSystem
variable {F ι : Type} [Field F] [NumberField F] {n s k : ℕ} {D : PolynomialSystem F ι n s k}
namespace SolutionAtPrime
variable [Fintype ι] {R : Subring (𝓞 F)} {S : ScaledSolution D R}
  (Y : SolutionAtPrime S) {i : ℕ}
abbrev multiplierForm := Y.toJetRing (X (some D.u)) ^ (formDegree D)
abbrev denominatorForm := Y.toJetRing (D.projCoord none) ^ k ^ 2
abbrev numeratorForm := ghostComponent (n - 1) (Y.genericCoord (.inr none))
theorem multiplierForm_mem : (multiplierForm Y) ∈ (forms Y) (formDegree D) := by
  simpa [D.denomExponent_u] using
    SetLike.pow_mem_graded (formDegree D) (Y.toJetRing_mem (isWeightedHomogeneous_X _ _ (some D.u)))
theorem multiplierForm_mem_poleLE : (multiplierForm Y) ∈ Y.poleLE i 0 := by
  have free := Y.X_mem_poleLE (i := i) (v := S.firstWittCoord (D.copy 0 D.u))
    (by simp [activePoleWeight])
  simpa [multiplierForm, toJetRing, ghostComponent_genericCoord, ← pow_mul] using
    SetLike.pow_mem_graded _ free
theorem denominatorForm_mem : (denominatorForm Y) ∈ (forms Y) (formDegree D) := by
  rw [denominatorForm, ← map_pow]
  exact Y.toJetRing_mem ((D.isWeightedHomogeneous_projCoord none).pow _)
theorem numeratorForm_mem : (numeratorForm Y) ∈ (forms Y) (formDegree D) := by
  simpa [weight, mul_div_cancel₀, NeZero.ne] using
    (Y.isIsobaricBelow_genericCoord (.inr none)).ghostComponent_mem S.depth_pos (n - 1)
theorem toJetRing_X_dvd : (toJetRing Y (X none)) ∣ (denominatorForm Y) :=
  have dvd_coord : X none ∣ D.projCoord none := (dvd_mul_right ..).mul_right _
  (map_dvd _ dvd_coord).pow (by positivity [D.k_pos])
abbrev pointIdeal := Ideal.comap (padicEval (ConstantField Y) n (S.solutionPoint Y.stage)) ⊥
abbrev JetLocalization : Type := Localization.AtPrime Y.pointIdeal
instance : CharP Y.JetLocalization Y.prime.p :=
  charP_of_injective_algebraMap (algebraMap (ConstantField Y) _).injective _
def homogeneousVar (o : Option ι) := (WittVector.map (p := (IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)))) (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y))) (Y.genericCoord (D.copy 0 o))
theorem eval₂_homogeneousVar (f) : eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) f = (WittVector.map (p := (IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)))) (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y))) (Y.evalCopy 0 f) := by
  refine .trans ?_ (eval₂_comp_left ..).symm
  congr 1
theorem algebraMap_toJetRing (f) : (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (Y.toJetRing f) = ghostComponent (n - 1) (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) f) := by
  rw [eval₂_homogeneousVar]
  simp only [toJetRing, RingHom.comp_apply, ghostComponent_eq_pow, WittVector.map_coeff, map_pow]
theorem algebraMap_denominatorForm : (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y) = (((eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none))).coeff 0 ^ k) ^ (k * Y.prime.p ^ (n - 1)) := by
  rw [map_pow, algebraMap_toJetRing, ghostComponent_eq_pow]
  ring
theorem isUnit_denominatorForm : IsUnit ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) :=
  IsLocalization.map_units _
    (⟨_, pow_mem Y.padicEval_toJetRing_ne_zero _⟩ : Y.pointIdeal.primeCompl)
theorem isUnit_projCoord : IsUnit (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none)) := by
  have power := Y.isUnit_denominatorForm
  rw [algebraMap_denominatorForm, ← pow_mul,
    isUnit_pow_iff (by positivity [D.k_pos, NeZero.pos Y.prime.p])] at power
  exact (WittVector.mkUnit power.unit_spec.symm).isUnit
theorem isUnit_homogeneousVar : IsUnit ((homogeneousVar Y) none) ∧ IsUnit ((homogeneousVar Y) (D.proj none)) := by
  have unit := Y.isUnit_projCoord
  simp only [projCoord, paddedDen, homogenizedDen, map_mul, rename_X, eval₂_mul, eval₂_X,
    IsUnit.mul_iff] at unit
  obtain ⟨⟨T_unit, -⟩, Γ_unit, -⟩ := unit
  exact ⟨T_unit, Γ_unit⟩
def universalPoint : D.Entry → WittVector (IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y))) Y.JetLocalization :=
  let z := Sum.elim (fun l ↦ Ring.inverse ((homogeneousVar Y) none ^ D.denomExponent l) * (homogeneousVar Y) (some l))
    fun l ↦ (homogeneousVar Y) (D.proj (some l)) * Ring.inverse ((homogeneousVar Y) (D.proj none))
  Sum.elim z fun i ↦ Ring.inverse (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) z (D.atlas.den i))
theorem homogeneousVar_some (l) :
    (homogeneousVar Y) (some l) = (homogeneousVar Y) none ^ D.denomExponent l * Y.universalPoint (.inl (.inl l)) :=
  (Ring.mul_inverse_cancel_left _ _ (Y.isUnit_homogeneousVar.1.pow _)).symm
theorem homogeneousVar_proj (l) :
    (homogeneousVar Y) (D.proj (some l)) = Y.universalPoint (.inl (.inr l)) * (homogeneousVar Y) (D.proj none) :=
  (Ring.inverse_mul_cancel_right _ _ Y.isUnit_homogeneousVar.2).symm
theorem isPoint : D.atlas.IsPoint (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) Y.universalPoint := fun i ↦ by
  have dvd : eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (Y.universalPoint ∘ .inl) (D.atlas.den i) ∣ (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none)) := by
    rw [projCoord, S.eval₂_paddedDen Y.homogeneousVar_proj, ← mul_assoc, ← mul_assoc]
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _
  exact Ring.mul_inverse_cancel _ (isUnit_of_dvd_unit dvd Y.isUnit_projCoord)
theorem eval₂_projCoord_some (o) : eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (D.projCoord (some o)) = Y.universalPoint o * (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none)) :=
  S.eval₂_projCoord_some Y.homogeneousVar_proj Y.homogeneousVar_some Y.isPoint o
theorem exists_form_eq_pow_mul {G} (hG : G ∈ valuesDegreeLE n k Y.universalPoint) :
    ∃ f ∈ (forms Y) (formDegree D), (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) f = (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y) * G := by
  let 𝒜' (γ) := ((forms Y) γ).map ((IsScalarTower.toAlgHom (ConstantField Y) (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y))).toLinearMap
  have : SetLike.GradedMonoid 𝒜' := .map _
  change (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y) * G ∈ 𝒜' (formDegree D)
  let a := k / (((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y))) : ℝ) ^ (n - 1))
  have coord_mem (o) : (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (D.projCoord o)).IsIsobaricBelow 𝒜' n a := by
    rw [eval₂_homogeneousVar]
    exact fun j hj ↦ ⟨_, Y.isIsobaricBelow_forms (D.isWeightedHomogeneous_projCoord o) 0 j hj, rfl⟩
  have point_mem (o) : ((eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none)) ^ 1 * Y.universalPoint o).IsIsobaricBelow 𝒜' n a := by
    simpa [eval₂_projCoord_some, mul_comm] using coord_mem (some o)
  let s := ((eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none))).coeff 0 ^ k
  have s_mem : s ∈ 𝒜' (k • a) :=
    SetLike.pow_mem_graded k ((coord_mem none).coeff_zero_mem S.depth_pos)
  have divided (o) : (.teichmuller _ s * Y.universalPoint o).IsIsobaricBelow 𝒜' n (k • a) := by
    obtain ⟨m, rfl⟩ := exists_add_of_le D.k_pos.nat_succ_le
    rw [add_nsmul, one_nsmul, add_comm a]
    exact (coord_mem none).teichmuller_pow_mul (by lia [S.mul_n_le]) (point_mem o)
  let N := k * Y.prime.p ^ (n - 1)
  have degree_eq : ((formDegree D) : ℝ) = N * k • a := by simp [N, a, field]
  rw [algebraMap_denominatorForm, degree_eq]
  exact pow_mul_mem_of_mem_valuesWeightLE s_mem divided hG
def clearedIdeal : ℕ → Ideal (JetRing (ConstantField Y) D.Coordinate n)
  | 0 => span {f ∈ (forms Y) (formDegree D) | ∃ b, f ∈ Y.orderAlongGraph b 0 1}
  | i + 1 =>
    span {f ∈ (forms Y) (formDegree D) | (denominatorForm Y) ^ 3 * (multiplierForm Y) * f ∈ (clearedIdeal i ⊔ span {(toJetRing Y (X none)) * (denominatorForm Y) ^ 4}).integralClosure}
theorem clearedIdeal_eq_span (i) : (clearedIdeal Y) i = span {f ∈ (forms Y) (formDegree D) | f ∈ (clearedIdeal Y) i} := by
  refine le_antisymm ?_ (span_le.2 fun _ ↦ And.right)
  cases i <;> exact span_mono fun _ mem ↦ ⟨mem.1, subset_span mem⟩
theorem monotone_clearedIdeal : Monotone (clearedIdeal Y) :=
  monotone_nat_of_le_succ fun i ↦ (Y.clearedIdeal_eq_span i).trans_le <| span_mono fun _ mem ↦
    ⟨mem.1, le_integralClosure (mem_sup_left (mul_mem_left _ _ mem.2))⟩
theorem graphError_pow_mem (b o) {j} (hj : j < n) :
    (Y.graphError b 0 (.inr o)).coeff j ^ Y.prime.p ^ (n - 1 - j) ∈ (clearedIdeal Y) i :=
  have form := pow_prime_pow_mem_graded hj
    (Y.isIsobaricBelow_forms_graphError b 0 (.inr o) j hj)
  have order := pow_prime_pow_mem_graded hj
    (Y.isIsobaricBelow_graphError b 0 (c := .inr o) le_rfl j hj)
  Y.monotone_clearedIdeal i.zero_le (subset_span ⟨form, b, order⟩)
theorem numeratorForm_sub_mem : (numeratorForm Y) - ((multiplierForm Y) + (denominatorForm Y)) ∈ (clearedIdeal Y) i := by
  have value : (multiplierForm Y) + (denominatorForm Y) = Y.toJetRing (D.graph true (.inr none)) := by simp [graph]
  have error : (numeratorForm Y) - ((multiplierForm Y) + (denominatorForm Y)) = ghostComponent (n - 1) (Y.graphError true 0 (.inr none)) :=
    value ▸ (RingHom.map_sub ..).symm
  rw [error, ghostComponent_eq_pow]
  exact Y.graphError_pow_mem true none (j := 0) S.depth_pos
abbrev dependenceIdeal (i : ℕ) := (clearedIdeal Y) i ⊔ span {(toJetRing Y (X none)) * (denominatorForm Y) ^ 4}
abbrev clearingFactor := (numeratorForm Y) ^ 6 * ((denominatorForm Y) ^ 3 * (multiplierForm Y))
open SetLike in
theorem clearingFactor_mul_mem {f} (hf : f ∈ (forms Y) (formDegree D)) : Y.clearingFactor * f ∈ (forms Y) (11 * (formDegree D)) := by
  convert mul_mem_graded (mul_mem_graded (pow_mem_graded 6 Y.numeratorForm_mem)
    (mul_mem_graded (pow_mem_graded 3 Y.denominatorForm_mem) Y.multiplierForm_mem)) hf using 2
  ring
theorem clearingFactor_notMem : Y.clearingFactor ∉ Y.pointIdeal := by
  have unit : IsUnit (S.solutionPoint Y.stage (.inr none)) :=
    (Y.isUnit_t.ringInverse.pow _).mul Y.isUnit_numerator
  have numerator : padicEval (ConstantField Y) n (S.solutionPoint Y.stage) (numeratorForm Y) ≠ 0 :=
    (Y.padicEval_genericCoord ..).trans_ne ((unit.map _).map _).ne_zero
  have multiplier : padicEval (ConstantField Y) n (S.solutionPoint Y.stage) (multiplierForm Y) = 1 := by
    simp [padicEval_toJetRing, S.solutionPoint_copy_u Y.isUnit_t]
  simp [numerator, multiplier, Y.padicEval_toJetRing_ne_zero]
theorem exists_eq_pow_mul_add_of_mem_pow {m a e : ℕ} (le : m + a ≤ e)
    (large : ((dependenceIdeal Y) i).integralClosure ^ e ≤ (dependenceIdeal Y) i ^ (m + a)) {z}
    (mem : z ∈ (span {Y.clearingFactor} * (clearedIdeal Y) (i + 1)) ^ e) :
    ∃ w ∈ span {(numeratorForm Y) ^ (6 * e)} ⊓ (span {(multiplierForm Y) ^ e} ⊔ (clearedIdeal Y) i ^ m), ∃ x ∈ (clearedIdeal Y) i ^ m,
      z = ((toJetRing Y (X none)) * (denominatorForm Y) ^ 4) ^ a * w + x := by
  let Q := span {(denominatorForm Y) ^ 3 * (multiplierForm Y)} * (clearedIdeal Y) (i + 1)
  have split : span {Y.clearingFactor} * (clearedIdeal Y) (i + 1) = span {(numeratorForm Y) ^ 6} * Q := by
    rw [← mul_assoc, span_singleton_mul_span_singleton]
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ Q ^ e, ((numeratorForm Y) ^ 6) ^ e * g = z := by
    rwa [split, mul_pow, span_singleton_pow, mem_span_singleton_mul] at mem
  have Q_le : Q ≤ span {(multiplierForm Y)} :=
    mul_le_left.trans (span_singleton_le_span_singleton.2 (dvd_mul_left ..))
  have multiple : g ∈ span {(multiplierForm Y) ^ e} := span_singleton_pow (multiplierForm Y) e ▸ pow_right_mono Q_le e hg
  have integral : Q ≤ ((dependenceIdeal Y) i).integralClosure := by
    simp only [Q, clearedIdeal, span_mul_span, Set.singleton_mul, span_le]
    rintro _ ⟨f, ⟨-, hf⟩, rfl⟩
    exact hf
  have binomial := calc Q ^ e
    _ ≤ (dependenceIdeal Y) i ^ (m + a) := (pow_right_mono integral e).trans large
    _ ≤ span {((toJetRing Y (X none)) * (denominatorForm Y) ^ 4) ^ a} ⊔ (clearedIdeal Y) i ^ m := by
        grw [sup_pow_add_le_pow_sup_pow, span_singleton_pow, sup_comm]
  obtain ⟨w, x, hx, rfl⟩ := mem_span_singleton_sup.1 (binomial hg)
  let J := span {(multiplierForm Y) ^ e} ⊔ (clearedIdeal Y) i ^ m
  have factor : ((toJetRing Y (X none)) * (denominatorForm Y) ^ 4) ^ a * w ∈ J := by
    simpa [mul_comm w] using Submodule.sub_mem_sup multiple hx
  have dvd : (toJetRing Y (X none)) * (denominatorForm Y) ^ 4 ∣ (denominatorForm Y) ^ 5 := by grw [Y.toJetRing_X_dvd, ← pow_succ']
  have denominator : (denominatorForm Y) ^ (5 * a) * w ∈ J := mem_of_dvd _ (by grw [dvd, ← pow_mul]) factor
  have error : ((numeratorForm Y) - ((multiplierForm Y) + (denominatorForm Y))) ^ m ∈ J := mem_sup_right (pow_mem_pow Y.numeratorForm_sub_mem m)
  have euclid : (numeratorForm Y) ^ (6 * e) * w ∈ J := pow_mul_mem_of_sub_pow_mem (by lia)
    (mem_sup_left (mem_span_singleton_self _)) denominator error
  exact ⟨_, ⟨mem_span_singleton.2 (dvd_mul_right ..), euclid⟩,
    (numeratorForm Y) ^ (6 * e) * x, mul_mem_left _ _ hx, by ring⟩
structure Tube (i : ℕ) where
  v : Valuation Y.JetLocalization ℝ≥0
  le_one (f) : v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) f) ≤ 1
  le_pow {f} : f ∈ (clearedIdeal Y) i → v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) f) ≤ v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) ^ 3
theorem mem_clearedIdeal_succ {f} (hf : f ∈ (forms Y) (formDegree D))
    (cleared : ∀ w : Y.Tube i, w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) ((multiplierForm Y) * f)) ≤ w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) ((toJetRing Y (X none)) * (denominatorForm Y)))) : f ∈ (clearedIdeal Y) (i + 1) := by
  refine subset_span
    ⟨hf, mem_integralClosure_of_forall_valuation Y.JetLocalization fun v integral ↦ ?_⟩
  rw [mul_assoc, map_mul, map_mul]
  by_cases! small : ∀ a ∈ (clearedIdeal Y) i, v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) a) ≤ v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) ^ 3
  ·
    use (toJetRing Y (X none)) * (denominatorForm Y) ^ 4, mem_sup_right (mem_span_singleton_self _)
    calc _ ≤ v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) ((denominatorForm Y) ^ 3)) * v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) ((toJetRing Y (X none)) * (denominatorForm Y))) := by grw [cleared ⟨v, integral, small _⟩]
      _ = _ := by rw [← map_mul, ← map_mul, mul_left_comm, ← pow_succ]
  ·
    obtain ⟨a, ha, large⟩ := small
    use a, mem_sup_left ha
    grw [integral ((multiplierForm Y) * f), mul_one, map_pow, map_pow, large]
namespace Tube
variable {Y} (w : Y.Tube i)
theorem wittSizeLE_zero (f) : w.v.WittSizeLE (ConstantField Y) n 0 (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) f) := fun _ _ ↦ by
  simpa [mem_ball, eval₂_homogeneousVar] using w.le_one _
theorem apply_projCoord_ne_zero : w.v (((eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none))).coeff 0) ≠ 0 :=
  ((Y.isUnit_projCoord.map WittVector.constantCoeff).map w.v).ne_zero
abbrev divisionCost : ℝ := k * -Real.log (w.v (((eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none))).coeff 0))
theorem divisionCost_nonneg : 0 ≤ (divisionCost w) := mul_nonneg k.cast_nonneg <| neg_nonneg.2 <|
  log_le_of_mem_ball w.apply_projCoord_ne_zero ((w.wittSizeLE_zero _).coeff_zero_mem S.depth_pos)
theorem wittSizeLE_of_pow_mul {e m : ℕ} (le : e + (n - 1) ≤ m * k) {c z}
    (size : w.v.WittSizeLE (ConstantField Y) n c ((eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none)) ^ e * z)) : w.v.WittSizeLE (ConstantField Y) n (c + m * (divisionCost w)) z := by
  obtain ⟨l, eq⟩ := exists_add_of_le (le_of_add_le_left le)
  have divided : w.v.WittSizeLE (ConstantField Y) n (c + l * 0 - (e + l) * Real.log (w.v (((eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none))).coeff 0))) z :=
    (w.wittSizeLE_zero _).of_pow_mul (by lia) w.apply_projCoord_ne_zero size
  rw [show (e + l : ℝ) = m * k from mod_cast eq.symm] at divided
  exact divided.mono (by linarith)
def boundedValuation : BoundedValuation n Y.universalPoint where
  v := w.v
  bound := .mk (divisionCost w) w.divisionCost_nonneg
  le o := by
    have numerator : w.v.WittSizeLE (ConstantField Y) n 0 ((eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none)) ^ 1 * Y.universalPoint o) := by
      simpa only [pow_one, eval₂_projCoord_some, mul_comm] using
        w.wittSizeLE_zero (D.projCoord (some o))
    simpa using w.wittSizeLE_of_pow_mul (m := 1) (by lia [S.depth_pos, S.mul_n_le]) numerator
theorem apply_denominatorForm : w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) = Real.exp (-(k * (divisionCost w)) * (((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y))) : ℝ) ^ (n - 1))) := by
  rw [algebraMap_denominatorForm, ← pow_mul, map_pow, NNReal.coe_pow,
    ← Real.exp_log (NNReal.coe_pos.2 w.apply_projCoord_ne_zero.pos), ← Real.exp_nat_mul]
  push_cast [divisionCost]
  ring_nf
theorem mem_decayGE {f G} (mem : f ∈ (clearedIdeal Y) i) (eq : (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) f = (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y) * G) :
    G ∈ w.boundedValuation.decayGE k := by
  have pos : 0 < w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) := (Y.isUnit_denominatorForm.map w.v).ne_zero.pos
  have le := calc w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) * w.v G
    _ ≤ w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) ^ 3 := by grw [← map_mul, ← eq, w.le_pow mem]
    _ ≤ w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) * w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) := by grw [pow_three', mul_le_of_le_one_right' (w.le_one (denominatorForm Y))]
  exact (NNReal.coe_le_coe.2 (le_of_mul_le_mul_left le pos)).trans_eq w.apply_denominatorForm
theorem wittSizeLE_relation (l) :
    w.v.WittSizeLE (ConstantField Y) n (-(k * (divisionCost w))) (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) Y.universalPoint (D.relation l)) := by
  have error (b) : w.v.WittSizeLE (ConstantField Y) n (3 * -(k * (divisionCost w))) ((WittVector.map (p := (IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)))) (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y))) (Y.graphError b 0 (.inr l))) := by
    refine wittSizeLE_iff_coeff_pow_mem_ball.2 fun j hj ↦ ?_
    grw [WittVector.map_coeff, ← map_pow, mem_ball, w.le_pow (Y.graphError_pow_mem b l hj),
      NNReal.coe_pow, apply_denominatorForm, ← Real.exp_nat_mul, mul_assoc, Nat.cast_ofNat]
  set ρ := eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) Y.universalPoint (D.relation l)
  have difference : (WittVector.map (p := (IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)))) (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y))) (Y.graphError false 0 (.inr l)) - (WittVector.map (p := (IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)))) (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y))) (Y.graphError true 0 (.inr l)) =
      (eval₂ (baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))) (homogeneousVar Y) (projCoord D none)) ^ k ^ 2 * ρ := by
    rw [← S.eval₂_graph_true Y.eval₂_projCoord_some, eval₂_homogeneousVar]
    simp [graph]
  have size : w.v.WittSizeLE (ConstantField Y) n (3 * -(k * (divisionCost w)) + (2 * k : ℕ) * (divisionCost w)) ρ :=
    w.wittSizeLE_of_pow_mul (by lia [S.mul_n_le, Nat.le_self_pow two_ne_zero k])
      (difference ▸ (error false).sub (error true))
  exact size.mono (by push_cast; linarith)
theorem apply_mul_le_of_clearsPoles {f G} (eq : (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) f = (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y) * G) (clears :
    (D.atlas.chartFamily ()).ClearsPoles n k Y.prime.toWittVector Y.universalPoint w.v G) :
    w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) ((multiplierForm Y) * f)) ≤ w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) ((toJetRing Y (X none)) * (denominatorForm Y))) := by
  have size (o) : w.v.WittSizeLE (ConstantField Y) n 0 ((homogeneousVar Y) o) := by simpa using w.wittSizeLE_zero (X o)
  let y := Y.universalPoint ∘ .inl ∘ .inl
  have numerators (l) : w.v.WittSizeLE (ConstantField Y) n 0 ((homogeneousVar Y) none ^ D.denomExponent l * y l) :=
    Y.homogeneousVar_some l ▸ size (some l)
  obtain ⟨e, e_eq⟩ : ∃ e : ℕ, k = e + 1 := Nat.exists_eq_add_one.2 D.k_pos
  let a := ghostComponent (n - 1) (y D.u ^ k) * G
  have bounded (α) (hα : α ≥ 0) :
      (∀ l, w.v.WittSizeLE (ConstantField Y) n ((D.denomExponent l + n) * α) (y l)) →
        a ∈ w.v.ball (ConstantField Y) (e * α * (((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y))) : ℝ) ^ (n - 1))) := by
    simpa [a, y, e_eq, mul_comm α] using clears () α hα 0 le_rfl
  let T := ghostComponent (n - 1) ((homogeneousVar Y) none)
  have cleared : T ^ e * a ∈ w.v.ball (ConstantField Y) ((0 + e * 0) * (((IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y))) : ℝ) ^ (n - 1))) := by
    apply (size none).mem_ball_of_clear_denominator (τ := 0) S.depth_pos
    case he => lia [S.mul_n_le, S.depth_pos]
    case hz => simpa using numerators
    case ha => simpa using bounded
  have integral : w.v (T ^ e * a) ≤ 1 := by simpa [mem_ball, -map_mul] using cleared
  let U := Y.toJetRing (X (some D.u))
  have U_eq : (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) U = T * ghostComponent (n - 1) (y D.u) := by
    simp [U, T, y, algebraMap_toJetRing, homogeneousVar_some, D.denomExponent_u]
  have product_eq : (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (U ^ k * f) = (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) ((toJetRing Y (X none)) * (denominatorForm Y)) * (T ^ e * a) := by
    rw [map_mul, map_mul, eq, algebraMap_toJetRing, eval₂_X]
    simp only [a, map_pow, U_eq, e_eq]
    ring
  calc w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (U ^ (formDegree D) * f))
    _ ≤ w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (U ^ k * f)) := by
      simp only [map_mul, map_pow]
      grw [pow_le_pow_of_le_one zero_le (w.le_one U) D.le_formDegree]
    _ ≤ w.v ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) ((toJetRing Y (X none)) * (denominatorForm Y))) := by grw [product_eq, map_mul w.v, integral, mul_one]
end Tube
theorem hasVanishingChain_of_eval_eq_zero (zero : (clearedIdeal Y) s ≤ Y.pointIdeal) {N : ℕ}
    (hN : N < Y.prime.p) : D.HasVanishingChain N := by
  let z := S.solutionPoint Y.stage
  have unit (f : Y.pointIdeal.primeCompl) : IsUnit (padicEval _ _ z f.1) := Ne.isUnit f.2
  let π : Y.JetLocalization →ₐ[(ConstantField Y)] (ConstantField Y) := IsLocalization.liftAlgHom unit
  have π_eq (f) : π ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) f) = padicEval _ _ z f := IsLocalization.lift_eq unit f
  let T (i) := Set.range (Tube.boundedValuation : Y.Tube i → _)
  have cleared (i G) (hG : G ∈ valuesDegreeLE n k Y.universalPoint) (clears : ∀ w ∈ T i,
      (D.atlas.chartFamily ()).ClearsPoles n k Y.prime.toWittVector Y.universalPoint w.v G) :
      (∀ w ∈ T (i + 1), G ∈ w.decayGE k) ∧ (i < s → π G = 0) := by
    obtain ⟨f, hf, eq : (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) f = (algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y) * G⟩ := Y.exists_form_eq_pow_mul hG
    have mem : f ∈ (clearedIdeal Y) (i + 1) :=
      Y.mem_clearedIdeal_succ hf fun w ↦ w.apply_mul_le_of_clearsPoles eq (clears _ ⟨w, rfl⟩)
    constructor
    ·
      rintro _ ⟨w, rfl⟩
      exact w.mem_decayGE mem eq
    ·
      intro lt
      have mem_point : f ∈ Y.pointIdeal := zero (Y.monotone_clearedIdeal lt mem)
      have vanish : π ((algebraMap (JetRing (ConstantField Y) (Coordinate D) n) (JetLocalization Y)) (denominatorForm Y)) * π G = 0 := by rwa [← map_mul, ← eq, π_eq]
      exact (Y.isUnit_denominatorForm.map π).mul_right_eq_zero.1 vanish
  let 𝒯 : D.atlas.VanishingChain n s k :=
    { p := Y.prime.p
      S := Y.JetLocalization
      σ := Y.prime.toWittVector
      x := Y.universalPoint
      isPoint := Y.isPoint
      T
      π
      cleared _ := cleared }
  exact ⟨𝒯, hN, fun l _ ↦ Set.forall_mem_range.2 (·.wittSizeLE_relation l)⟩
end SolutionAtPrime
end WittVanishing.PolynomialSystem
end
end

-- New.Shimura.GaloisOrbit.Families.FamilyThroughPair
section
open MvPolynomial Size Set MulAction
noncomputable section
namespace UniformizedModel
variable {Pt : Type} [TopologicalSpace Pt] (M : UniformizedModel Pt) {d X Z : ℕ}
section
variable {κ : Type} {S : κ → ℂ} {𝓜 : SmallVarietyThrough S d X Z}
structure Lift (π : ComplexPoint.Cover 𝓜.base (𝓜.disc.map (Int.castRingHom AlgebraicNumber)))
    extends ContinuousMap π.Y Pt where
  monodromy : π.group →* M.Γ
  map_smul : ∀ γ q, toContinuousMap (γ • q) = monodromy γ • toContinuousMap q
  index : M.κ → κ
  proportional : ∀ q, Proportional (M.θ (toContinuousMap q)) (π q ∘ 𝓜.coord ∘ index)
variable {π : ComplexPoint.Cover 𝓜.base (𝓜.disc.map (Int.castRingHom AlgebraicNumber))}
instance : CoeFun (M.Lift π) fun _ ↦ π.Y → Pt := ⟨(·.toContinuousMap)⟩
namespace Lift
variable {M} (f : M.Lift π)
abbrev smul (a : M.Γ) : M.Lift π where
  toContinuousMap := ⟨(a • f ·), f.continuous.const_smul a⟩
  monodromy := (MulAut.conj a).toMonoidHom.comp f.monodromy
  map_smul := by simp [f.map_smul, mul_smul]
  index := f.index
  proportional q :=
    ((M.isUniformization.proportional_iff ..).2 ⟨a, rfl⟩).symm.trans (f.proportional q)
theorem isHolomorphicOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Ω : Set E}
    {c : E → π.Y} (hc : ∀ z ∈ Ω, π.p.IsHolomorphicAt c z) :
    IsProjectivelyHolomorphicOn M.θ (f ∘ c) Ω where
  continuousAt z hz := f.continuous.continuousAt.comp (hc z hz).continuousAt
  exists_analyticAt z hz :=
    ⟨_, (π.holomorphic_comp (𝓜.coord ∘ f.index)).analyticAt_comp (hc z hz),
      .of_forall fun z ↦ f.proportional (c z)⟩
variable [Fintype κ]
theorem θ_ne_zero_of_ne_zero {q c} (ne : M.θ (f q) c ≠ 0) (q' : π.Y) : M.θ (f q') c ≠ 0 :=
  have unit : IsUnit (𝓜.coord (f.index c)) := 𝓜.isUnit_coord ((f.proportional q).apply_ne_zero ne)
  (f.proportional q').symm.apply_ne_zero (unit.map (π q')).ne_zero
theorem exists_forall_θ_ne_zero : ∃ c, ∀ q, M.θ (f q) c ≠ 0 :=
  (Function.ne_iff.1 (M.ne_zero (f (Classical.arbitrary _)))).imp fun _ ↦ f.θ_ne_zero_of_ne_zero
end Lift
end
structure PairChart (x : Bool → Pt) where
  i₀ : M.κ
  diagonal : Bool
  θ_ne_zero : ∀ j, M.θ (x j) i₀ ≠ 0
  smul_ne : diagonal → ∀ γ : M.Γ, γ • x true ≠ x false
namespace PairChart
variable {M} {x : Bool → Pt} (C : M.PairChart x)
def affinePoint (y : Bool → Pt) (p : Bool × Option M.κ) : ℂ :=
  p.2.elim M.ζ (M.ratio C.i₀ (y p.1))
structure IsDegenerate (s : Bool → M.κ → ℂ) : Prop where
  eq : s false = s true
  diagonal_iff : C.diagonal ↔ IsOffZeroLocus M.boundary (s false)
structure FamilyThroughPair (𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z) extends
    ComplexPoint.Cover 𝓜.base (𝓜.disc.map (Int.castRingHom AlgebraicNumber)) where
  point : Bool → M.Lift toCover
  basePoint : toCover.Y
  point_base : ∀ j, point j basePoint = x j
  branch_base : toCover basePoint = 𝓜.point
  branch_coord : ∀ q i, toCover q (𝓜.coord i) = C.affinePoint (point · q) i
namespace FamilyThroughPair
variable {C} {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} (R : C.FamilyThroughPair 𝓜)
  (Λ : M.Cover)
abbrev G : Type := R.group
theorem discr_p : R.p.discr = 𝓜.disc.map (Int.castRingHom ℂ) :=
  R.discr_eq.trans ((map_map ..).trans (have eqStep1 := RingHom.ext_int ..; congr(𝓜.disc.map ($eqStep1))))
theorem eval_discr (ξ : Fin d → ℂ) : eval ξ R.p.discr = aeval ξ 𝓜.disc := by
  simp [R.discr_p, eval_map, aeval_def]
abbrev coord (q : R.Y) : Bool × Option M.κ → ℂ := C.affinePoint (R.point · q)
theorem coord_smul (γ : R.G) (q : R.Y) : R.coord (γ • q) = R.coord q :=
  funext fun p => by simp only [affinePoint, Lift.map_smul, ratio_smul]
theorem θ_ne_zero (j : Bool) (q : R.Y) : M.θ (R.point j q) C.i₀ ≠ 0 :=
  have base : M.θ (R.point j R.basePoint) C.i₀ ≠ 0 := by simpa [R.point_base] using C.θ_ne_zero j
  (R.point j).θ_ne_zero_of_ne_zero base q
theorem isConjugate_point {τ : ℂ ≃+* ℂ} {q q' : R.Y} (carries : ∀ i, τ (R.coord q i) = R.coord q' i)
    (j : Bool) : M.IsConjugate τ (R.point j q) (R.point j q') :=
  isConjugate_of_map_ratio (R.θ_ne_zero j q) (carries (j, none)) fun c ↦ carries (j, some c)
def coverCoordinates (q : R.Y) : (Bool × Option M.κ) ⊕ Bool × Λ.Index → ℂ :=
  Sum.elim (R.coord q) fun p => Λ.value C.i₀ (R.point p.1 q) p.2
def reindex {A I J : Type} (u : Bool → I → J) : A ⊕ Bool × I → A ⊕ Bool × J :=
  Sum.map id fun p ↦ (p.1, u p.1 p.2)
theorem isIntegralOfGrowth_coverCoordinates (q : R.Y) (i) :
    IsIntegralOfGrowth Λ.size Λ.size (R.coord q) (R.coverCoordinates Λ q i) := by
  obtain i | ⟨j, a⟩ := i
  · exact (IsIntegralOfGrowth.self _ i).mono zero_le Λ.size_pos
  · exact (Λ.isIntegralOfGrowth_value (R.θ_ne_zero j q) a).of_range_subset
      (range_comp_subset_range (j, some ·) (R.coord q))
theorem branch_comp_base (q : R.Y) : R.branch q ∘ 𝓜.base = R.p q := R.branch.apply_eq q
abbrev GenericMember : Type := {q : R.Y // R.branch q = 𝓜.ring.val}
theorem nonempty_genericMember : Nonempty R.GenericMember := nonempty_subtype.2 (R.surjective _)
variable {R} in
theorem GenericMember.p_eq (𝔮 : R.GenericMember) : R.p 𝔮 = 𝓜.t :=
  (R.branch_comp_base _).symm.trans (have eqStep1 := 𝔮.2; congr(($eqStep1) ∘ 𝓜.base))
variable {R} in
theorem GenericMember.coord_eq (𝔮 : R.GenericMember) : R.coord 𝔮 = 𝓜.ξ :=
  funext fun i ↦ (R.branch_coord _ i).symm.trans (have eqStep1 := 𝔮.2; congr(($eqStep1) (𝓜.coord i)))
theorem degree_le : R.group.index ≤ X := by
  obtain ⟨𝔮⟩ := R.nonempty_genericMember
  have := ComplexPoint.finite_branch R.finiteEtale R.discr_eq
  have count := (ComplexPoint.bijOn_branch R.finiteEtale R.discr_eq 𝔮).ncard_eq
  calc R.group.index = (orbit _ R.branch).ncard := index_stabilizer ..
    _ ≤ {z : 𝓜.Point | z ∘ 𝓜.base = R.p 𝔮}.ncard :=
      (ncard_le_ncard (subset_univ _)).trans_eq count
    _ ≤ X := 𝔮.p_eq ▸ 𝓜.ncard_fiber_le
theorem norm_branch_le {a : 𝓜.ring} (growth : IsIntegralOfGrowth X X 𝓜.t (aeval 𝓜.t 𝓜.disc * a))
    (q : R.Y) : ‖R.branch q a‖ ≤ R.p.discr.exhaustion (R.p q) ^ (2 * X + 1) := by
  set H := R.p.discr.exhaustion (R.p q)
  have two_le : 2 ≤ H := R.p.discr.two_le_exhaustion _
  let Δ : 𝓜.ring := aeval 𝓜.base 𝓜.disc
  replace growth : IsIntegralOfGrowth X X 𝓜.base (Δ * a) :=
    .of_map (f := 𝓜.ring.val.toRingHom) Subtype.val_injective <| by
      simpa only [Δ, map_mul, RingHom.map_aeval] using! growth
  have above := R.branch_comp_base q
  have base_le : 1 + ‖R.branch q ∘ 𝓜.base‖ ≤ H := above ▸ R.p.discr.one_add_norm_le_exhaustion _
  have product_le : ‖R.branch q (Δ * a)‖ ≤ 2 ^ X * H ^ X :=
    growth.norm_map_le (R.branch q).toRingHom (by linarith)
      fun j ↦ (norm_le_pi_norm (R.branch q ∘ 𝓜.base) j).trans (by linarith)
  let v := eval (R.p q) R.p.discr
  have value : R.branch q Δ = v := by
    simp only [v, R.eval_discr, ← above]
    exact (R.branch q).toRingHom.map_aeval 𝓜.base _
  have v_ne : v ≠ 0 := R.p.eval_discr_ne_zero q
  have inv_le : ‖v‖⁻¹ ≤ H := R.p.discr.inv_norm_aeval_le_exhaustion _
  calc _ = ‖R.branch q (Δ * a)‖ * ‖v‖⁻¹ := by simp [value, field]
    _ ≤ H ^ X * H ^ X * H := by grw [product_le, inv_le, two_le]
    _ = _ := by ring
end FamilyThroughPair
end PairChart
theorem Lift.norm_θ_div_le_exhaustion_pow {M : UniformizedModel Pt} {x} {C : M.PairChart x}
    {𝓜 : SmallVarietyThrough (C.affinePoint x) d X Z} {R : C.FamilyThroughPair 𝓜}
    (f : M.Lift R.toCover) (q : R.Y) (c c') :
    ‖M.θ (f q) c / M.θ (f q) c'‖ ≤ R.p.discr.exhaustion (R.p q) ^ (4 * X + 2) := by
  set H := R.p.discr.exhaustion (R.p q)
  have two_le : 2 ≤ H := R.p.discr.two_le_exhaustion _
  let i := f.index c
  let i' := f.index c'
  have ratio : M.θ (f q) c / M.θ (f q) c' = R.branch q (𝓜.coord i) / R.branch q (𝓜.coord i') :=
    ((f.proportional q).div_eq c c').symm
  obtain zero | ne := eq_or_ne (R.branch q (𝓜.coord i')) 0
  · simp [ratio, zero, zero_le_two.trans two_le]
  obtain ⟨u, eq⟩ := 𝓜.isUnit_coord ne
  have inverse : (u⁻¹).1 = (𝓜.ξ i')⁻¹ := (map_units_inv 𝓜.ring.val u).trans (by rw [eq]; rfl)
  calc _ = ‖R.branch q (𝓜.coord i)‖ * ‖R.branch q u⁻¹.1‖ := by simp [ratio, eq, div_eq_mul_inv]
    _ ≤ H ^ (2 * X + 1) * H ^ (2 * X + 1) := by
      gcongr
      · exact R.norm_branch_le (𝓜.isDiscriminant.mul i) q
      · exact R.norm_branch_le (by simpa only [inverse] using 𝓜.isDiscriminant.mul_inv i') q
    _ = _ := by ring
end UniformizedModel
end
end

-- New.Shimura.GaloisOrbit.UniformizedModel.Covers
section
open Set Size
noncomputable section
namespace UniformizedModel
variable {Pt Pt' : Type} [TopologicalSpace Pt] [TopologicalSpace Pt'] {M : UniformizedModel Pt}
  {M' : UniformizedModel Pt'} {σ : ℂ ≃+* ℂ} {x x' : Pt}
namespace Cover
variable (Λ Λ' : M.Cover)
def fiberProduct : M.Cover where
  Index := Λ.Index ⊕ Λ'.Index
  value i₀ x := Sum.elim (Λ.value i₀ x) (Λ'.value i₀ x)
  twists := image2 Sum.map Λ.twists Λ'.twists
  id_mem := ⟨_, Λ.id_mem, _, Λ'.id_mem, Sum.map_id_id⟩
  exists_map_value h := by
    obtain ⟨⟨π, mem, twist⟩, π', mem', twist'⟩ := Λ.exists_map_value h, Λ'.exists_map_value h
    exact ⟨_, mem_image2_of_mem mem mem', fun i₀ ↦ Sum.rec (twist i₀) (twist' i₀)⟩
  continuousAt_value ne := Sum.rec (Λ.continuousAt_value ne) (Λ'.continuousAt_value ne)
  size := Λ.size * Λ'.size
  ncard_twists_le := by
    grw [← image_prod, ncard_image_le, ncard_prod, Λ.ncard_twists_le, Λ'.ncard_twists_le]
  isIntegralOfGrowth_value ne :=
    have le := Nat.le_mul_of_pos_right Λ.size Λ'.size_pos
    have le' := Nat.le_mul_of_pos_left Λ'.size Λ.size_pos
    Sum.rec (Λ.isIntegralOfGrowth_value ne · |>.mono le le)
      (Λ'.isIntegralOfGrowth_value ne · |>.mono le' le')
  N := Λ.N * Λ'.N
  separated {_ _ O _ _} ne off unit := by
    rintro ⟨π, mem, π', mem', rfl⟩ ⟨ρ, other, ρ', other', rfl⟩ close
    have unit {k : ℕ} (dvd : k ∣ Λ.N * Λ'.N) := O.valuation.map_natCast_eq_one_of_dvd dvd unit
    rw [Λ.separated ne off (unit (dvd_mul_right ..)) mem other fun a ↦ close (.inl a),
      Λ'.separated ne off (unit (dvd_mul_left ..)) mem' other' fun a ↦ close (.inr a)]
variable {Λ Λ'}
theorem IsConjugate.of_fiberProduct (h : (Λ.fiberProduct Λ').IsConjugate σ x x') :
    Λ.IsConjugate σ x x' ∧ Λ'.IsConjugate σ x x' :=
  ⟨⟨h.1, fun i₀ a ↦ h.map_value i₀ (.inl a)⟩, h.1, fun i₀ a ↦ h.map_value i₀ (.inr a)⟩
end Cover
variable (M M') in
structure Projection where
  toFun : Pt → Pt'
  chart : M.κ → M'.κ
  index : M.κ → M'.κ → M.κ
  continuous : Continuous toFun
  map_ζ {σ : ℂ ≃+* ℂ} : σ M.ζ = M.ζ → σ M'.ζ = M'.ζ
  θ_ne_zero {i₀ x} : M.θ x i₀ ≠ 0 → M'.θ (toFun x) (chart i₀) ≠ 0
  ratio_eq {i₀ x} : M.θ x i₀ ≠ 0 → ∀ i, M.ratio i₀ x (index i₀ i) = M'.ratio (chart i₀) (toFun x) i
  isOffZeroLocus {x : Pt} {O : ValuationSubring ℂ} : IsOffZeroLocus M.boundary (M.θ x) O →
    IsOffZeroLocus M'.boundary (M'.θ (toFun x)) O
instance : CoeFun (M.Projection M') fun _ ↦ Pt → Pt' := ⟨Projection.toFun⟩
theorem IsConjugate.map (h : M.IsConjugate σ x x') (φ : M.Projection M') :
    M'.IsConjugate σ (φ x) (φ x') := by
  obtain ⟨i₀, ne⟩ := Function.ne_iff.1 (M.ne_zero x)
  have ne' := h.θ_ne_zero ne
  refine isConjugate_of_map_ratio (φ.θ_ne_zero ne) (φ.map_ζ h.map_ζ) fun i ↦ ?_
  simpa [← φ.ratio_eq ne, ← φ.ratio_eq ne'] using congrFun (h.comp_ratio i₀) _
namespace Cover
variable (Λ : M'.Cover) (φ : M.Projection M')
def comap : M.Cover where
  __ := Λ
  value i₀ x := Λ.value (φ.chart i₀) (φ x)
  exists_map_value h := (Λ.exists_map_value (h.map φ)).imp fun _ ↦ .imp_right fun twist _ ↦ twist _
  continuousAt_value ne a :=
    (Λ.continuousAt_value (φ.θ_ne_zero ne) a).comp φ.continuous.continuousAt
  isIntegralOfGrowth_value ne a :=
    (Λ.isIntegralOfGrowth_value (φ.θ_ne_zero ne) a).of_range_subset <|
    range_subset_iff.2 fun i ↦ ⟨_, φ.ratio_eq ne i⟩
  separated ne off := Λ.separated (φ.θ_ne_zero ne) (φ.isOffZeroLocus off)
variable {Λ φ} in
theorem IsConjugate.of_comap (h : (Λ.comap φ).IsConjugate σ x x') :
    Λ.IsConjugate σ (φ x) (φ x') := by
  obtain ⟨i₀, ne⟩ := Function.ne_iff.1 (M.ne_zero x')
  exact Λ.isConjugate_of_map_value (h.map φ) (φ.θ_ne_zero ne) (h.map_value i₀)
end Cover
namespace HasLevelCovers
variable {Level₁ Level₂ : ∀ (r : ℕ) [NeZero r], (ℂ ≃+* ℂ) → Pt → Pt → Prop} {b : ℕ}
theorem comap {Level'} (h : M'.HasLevelCovers Level' b) (φ : M.Projection M') :
    M.HasLevelCovers (fun r _ σ x x' ↦ Level' r σ (φ x) (φ x')) b := fun j ↦
  have ⟨Λ, size, N_le, level⟩ := h j
  ⟨Λ.comap φ, size, N_le, fun _ _ _ conjugate ↦ level conjugate.of_comap⟩
theorem and {b'} (h₁ : M.HasLevelCovers Level₁ b) (h₂ : M.HasLevelCovers Level₂ b') :
    M.HasLevelCovers (fun r _ σ x x' ↦ Level₁ r σ x x' ∧ Level₂ r σ x x') (b + b') := by
  intro j
  obtain ⟨⟨Λ₁, size₁, N_le₁, level₁⟩, Λ₂, size₂, N_le₂, level₂⟩ := h₁ j, h₂ j
  rw [pow_add, pow_add]
  exact ⟨Λ₁.fiberProduct Λ₂, Nat.mul_le_mul size₁ size₂, Nat.mul_le_mul N_le₁ N_le₂,
    fun _ _ _ conjugate ↦ conjugate.of_fiberProduct.imp (level₁ ·) (level₂ ·)⟩
end HasLevelCovers
end UniformizedModel
end
end
