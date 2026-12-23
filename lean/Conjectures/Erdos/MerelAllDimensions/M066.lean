import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M056
import Conjectures.Erdos.MerelAllDimensions.M065

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.Model.Gaussian.Main
section
namespace Gaussian
open RankFamily in
theorem LocalLogVolumeFamily.nonempty (K : Type) [Field K] [NumberField K] :
    Nonempty (LocalLogVolumeFamily K) := by
  obtain ⟨μ, hμ, invariant, hadamard⟩ := exists_isGeneralizedLimit_weightedLoss_le K
  let J := gaussianMeanSlope hμ invariant
  let Δ 𝔭 := meanDilationSlope (·.rankAt 𝔭) hμ invariant fun _ _ => rfl
  refine ⟨{
    J with
    Δ
    hasOrderGE 𝔭 e a mem := congrArg μ (funext (·.hasOrderGE 𝔭 e a mem))
    sum_loss_mem_Icc P _ _ _ _ v hv p := ?_ }⟩
  have mean_eq : μ (weightedLoss P v p) = ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm *
      (J.vol (v.mapAlgebraMap K) p - (Δ 𝔭).vol (v.mapAlgebraMap _) p) := by
    simp [weightedLoss, J, Δ, gaussianMeanSlope, meanDilationSlope]
  have nonneg : 0 ≤ μ (weightedLoss P v p) :=
    hμ.le_apply (boundedAtFilter_weightedLoss p hv) (.of_forall (weightedLoss_nonneg p))
  exact mean_eq ▸ ⟨nonneg, hadamard P hv p⟩
end Gaussian
end

-- New.Model.Adelic.Lattices.StepLattice
section
open NumberField IsDedekindDomain ValuedModule RankModule Discrete Filter Topology PlaceModule
  MetricLattice Matrix
noncomputable section
namespace Gaussian.LocalLogVolumeFamily
variable {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ] [Fintype κ]
  (h : LocalLogVolumeFamily K) (𝔭 : HeightOneSpectrum (𝓞 K)) (s : Finset (HeightOneSpectrum (𝓞 K)))
def countDefect {P : HeightOneSpectrum (𝓞 K) → PlaceModule (𝓞 (AlgebraicClosure K))}
    (X : h.placeModule.Sub κ) (Y : ∀ 𝔭, (P 𝔭).Sub κ) (v : Matrix ρ κ (𝓞 K)) (d : ρ → ℕ) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm *
    (X.conditions (v.mapAlgebraMap K) (.box fun j => ball _ (d j) Unit) -
      (Y 𝔭).conditions (v.mapAlgebraMap _) (.box fun j => ball _ (d j) Unit))
open ConvexLogVolume
theorem abs_countDefect_le (v : Matrix ρ κ (𝓞 K)) (p : κ → _) {n : ℕ} {d : ρ → ℕ}
    (le : ∀ j, d j ≤ n) :
    |h.countDefect s ((Sub.box fun i => h.step (p i)).1 n)
      (fun 𝔭 => (Sub.box fun i => (h.Δ 𝔭).step (p i)).1 n) v d| ≤
        Fintype.card κ * Real.log 2 + v.hadamardSize := by
  classical
  let δ (t : NNReal) := h.countDefect s (ball _ 0 κ ⊓ .box (h.lattice ∘ (t • p)))
    (fun 𝔭 => ball _ 0 κ ⊓ .box ((h.Δ 𝔭).lattice ∘ (t • p))) v d
  have limit : Tendsto δ atTop (𝓝 _) := tendsto_finsetSum s fun 𝔭 _ => .const_mul _ <|
    (h.tendsto_conditions _ p (ball_le_box le)).sub (tendsto_conditions _ _ p (ball_le_box le))
  refine le_of_tendsto' limit.abs fun t => ?_
  let loss {ι} [Fintype ι] [DecidableEq ι] (w : Matrix ι κ (𝓞 K)) (q) :=
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (h.vol (w.mapAlgebraMap K).bordered (Sum.elim 0 q) -
      (h.Δ 𝔭).vol (w.mapAlgebraMap _).bordered (Sum.elim 0 q))
  have loss_mem {ι} [Fintype ι] [DecidableEq ι] (w : Matrix ι κ (𝓞 K)) q :
      0 ≤ loss w q ∧ loss w q ≤ w.hadamardSize := by
    simpa [loss, fromCols_map] using!
      h.sum_loss_mem_Icc s w.bordered_mulVec_surjective (Sum.elim 0 q)
  have split : δ t = loss (fromRows 1 v) (Sum.elim (t • p) (0, -d ·)) - loss 1 (t • p) := by
    rw [← Finset.sum_sub_distrib]
    refine s.sum_congr rfl fun 𝔭 _ => ?_
    simp [ball_eq_lattice, conditions_inf_box, conditions_ball, fromRows_map]
    ring
  rw [split, ← hadamardSize_one (K := K), ← hadamardSize_fromRows]
  refine abs_sub_le_of_nonneg_of_le (loss_mem ..).1 (loss_mem ..).2 (loss_mem ..).1 ?_
  grw [(loss_mem ..).2, hadamardSize_fromRows, ← v.hadamardSize_nonneg, add_zero]
theorem dim_span_step_eq (v : Matrix ρ κ (𝓞 K)) (p : κ → Label) :
    dim ((Sub.box fun i => (h.Δ 𝔭).step (p i)).map (v.mapAlgebraMap _)) =
      dim ((Sub.box fun i => h.stepInClosure (p i)).map (v.mapAlgebraMap K)) := by
  let A := Sub.box fun i => h.step (p i)
  let A' (𝔭) := Sub.box fun i => (h.Δ 𝔭).step (p i)
  let δ (m : ℕ) := h.countDefect {𝔭} (A.1 m) (fun 𝔭 => (A' 𝔭).1 m) v fun _ => m
  have near (m) : |δ m| ≤ Fintype.card κ * Real.log 2 + v.hadamardSize :=
    h.abs_countDefect_le {𝔭} v p fun _ => le_rfl
  have zero : Tendsto (fun m => δ m / m) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m => by simpa using div_le_div_of_nonneg_right (near m) m.cast_nonneg)
      (tendsto_const_div_atTop_nhds_zero_nat _)
  have rates : Tendsto (fun m => δ m / m) atTop (𝓝 (𝔭.normalizedLogNorm *
      (dim (A.map (v.mapAlgebraMap K)) - dim ((A' 𝔭).map (v.mapAlgebraMap _))))) := by
    refine (((tendsto_conditions_div ..).sub (tendsto_conditions_div ..)).const_mul _).congr ?_
    simp [δ, countDefect, mul_div_assoc, sub_div, ball_eq_box (ι := ρ)]
  rw [h.dim_span_step, eq_comm]
  simpa [𝔭.normalizedLogNorm_pos.ne', sub_eq_zero] using tendsto_nhds_unique rates zero
theorem exists_integralStructure :
    ∃ L : (h.Δ 𝔭).placeModule.IntegralStructure (𝓞 K) h.model.M,
      (∀ g, L.IsEquivariant (h.model.action g) (rayAction _ ((h.Δ 𝔭).action g))) ∧
        ∀ p, L.app (h.stepInClosure p) = (h.Δ 𝔭).step p := by
  obtain ⟨r, steps, moves⟩ := exists_reduction h.dense_isDefinableFrom
    (h.model.steps_union_bot_top.trans h.steps_model).le _ (h.dim_span_step_eq 𝔭)
  have source (g p) : h.stepInClosure (g • p) = (h.model.action g).app (h.stepInClosure p) :=
    Subtype.ext (h.step_smul g p)
  exact ⟨⟨r⟩, fun g => moves (g • ·) (source g) ((h.Δ 𝔭).step_smul g), steps⟩
def localLattices : LocalLattices h.model 𝔭 where
  place := (h.Δ 𝔭).placeModule
  toIntegralStructure := (h.exists_integralStructure 𝔭).choose
  pow_le_annihilator e a mem := (h.Δ 𝔭).smul_mem_hom (h.hasOrderGE 𝔭 e a mem)
  placeAction := (h.Δ 𝔭).action
  isEquivariant := (h.exists_integralStructure 𝔭).choose_spec.1
theorem localLattices_step (p : Label) :
    (h.localLattices 𝔭).app (h.stepInClosure p) = (h.Δ 𝔭).step p :=
  (h.exists_integralStructure 𝔭).choose_spec.2 p
end Gaussian.LocalLogVolumeFamily
end
end

-- New.Model.Adelic.Lattices.Hadamard
section
open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  Finset GlobalLattices MetricLattice
noncomputable section
namespace Gaussian.LocalLogVolumeFamily
open ConvexLogVolume GaussianModel.Definable
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (h : LocalLogVolumeFamily K)
def trivialLattices : h.placeModule.IntegralStructure (𝓞 K) h.model.M where
  __ := h.toRays
  isLax := ⟨fun t _ _ => h.toRays.isLax.mem_hom (t.mapAlgebraMap K)⟩
theorem trivialLattices_app_box (a : ι → Label) :
    h.trivialLattices.app (.box fun i => h.stepInClosure (a i)) = .box fun i => h.step (a i) :=
  h.trivialLattices.isLax.map_box _
theorem truncatedIndex_trivialLattices_le (A : h.model.Definable) (p : Matrix ι A.ι (𝓞 K)) (n) :
    h.trivialLattices.truncatedIndex p A.sub n ≤ 0 := by
  obtain ⟨w, defines⟩ : ∃ w : PPFormula (𝓞 K) Label A.ι,
      w.eval (algebraMap _ K) h.stepInClosure = A.sub :=
    PPFormula.exists_eval_eq (h.model.steps_union_bot_top.trans h.steps_model).le A.mem
  set L := h.trivialLattices
  let V : h.model.M.Sub _ := .box (h.stepInClosure <| w.label ·)
  let v := w.eqn.fromRows (p * w.out)
  have count : (L.lattice V n).conditions (v.mapAlgebraMap K) (ball _ n _) =
      n * dim (V.map (v.mapAlgebraMap K)) := by
    rw [IntegralStructure.lattice, trivialLattices_app_box, h.conditions_eq_mul]
    exact congrArg _ (h.dim_span_step ..).symm
  calc
    _ ≤ L.truncatedIndex (p * w.out) (V.infKer (w.eqn.mapAlgebraMap K)) n :=
        defines ▸ L.truncatedIndex_map_le ..
    _ ≤ L.truncatedIndex v V n := L.truncatedIndex_infKer_le ..
    _ = 0 := by linarith [L.conditions_lattice v V n]
variable (L : GlobalLattices h.model)
def IsHadamardConst (A : h.model.Definable) (y : ℝ) : Prop :=
  ∀ ⦃ρ : Type⦄ [Fintype ρ] (v : Matrix ρ A.ι (𝓞 K)) (n : ℕ) (d : ρ → ℕ), (∀ j, d j ≤ n) →
    ∀ᶠ s in .atTop, (countDefect h s (IntegralStructure.lattice (trivialLattices h) (sub A) n) fun 𝔭 => IntegralStructure.lattice (LocalLattices.toIntegralStructure (L 𝔭)) (sub A) n) v d ≤ y + v.hadamardSize
theorem isHadamardConst_box (U : ι → h.model.steps) :
    h.IsHadamardConst h.localLattices (box U) (Fintype.card ι * Real.log 2) := by
  intro _ _ v n d le
  choose a ha using fun i => h.steps_model.le (U i).2
  have over_K : h.trivialLattices.app (box U).sub = .box fun i => h.step (a i) := by
    simpa only [← ha] using h.trivialLattices_app_box a
  have at_prime (𝔭) : (h.localLattices 𝔭).app (box U).sub =
      .box fun i => (h.Δ 𝔭).step (a i) :=
    ((Reduction.isLax _).map_box _).trans (by simp only [← ha, localLattices_step])
  filter_upwards with s
  simpa only [IntegralStructure.lattice, over_K, at_prime] using!
    le_of_abs_le (h.abs_countDefect_le s v a le)
namespace IsHadamardConst
variable {h L} {A B : h.model.Definable} {y : ℝ} (bound : h.IsHadamardConst L A y)
include bound
theorem nonneg : 0 ≤ y := by
  obtain ⟨s, le⟩ := (bound (0 : Matrix Empty A.ι _) 0 0 nofun).exists
  simpa [countDefect, Sub.conditions_eq, hadamardSize] using le
theorem map (f : B.ι → A.ι) (eq : B.sub = A.sub.map (selectionMatrix K f)) :
    h.IsHadamardConst L B y := fun _ _ v n d le => by
  let w := selectionMatrix (𝓞 K) f
  rw [← selectionMatrix_map (algebraMap (𝓞 K) K)] at eq
  filter_upwards [bound (v * w) n d le] with s bound
  calc (countDefect h s (IntegralStructure.lattice (trivialLattices h) (sub B) n) fun 𝔭 => IntegralStructure.lattice (LocalLattices.toIntegralStructure (L 𝔭)) (sub B) n) v d
    _ ≤ (countDefect h s (IntegralStructure.lattice (trivialLattices h) (sub A) n) fun 𝔭 => IntegralStructure.lattice (LocalLattices.toIntegralStructure (L 𝔭)) (sub A) n) (v * w) d := by
        rw [eq]
        refine sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
        obtain ⟨-, le_index⟩ :=
          h.trivialLattices.conditions_map_sub_mem_Icc w A.sub (ball_le_box le) v
        obtain ⟨nonneg, -⟩ := (L 𝔭).conditions_map_sub_mem_Icc w A.sub (ball_le_box le) v
        linarith [h.truncatedIndex_trivialLattices_le A w n]
    _ ≤ y + (v * w).hadamardSize := bound
    _ ≤ y + v.hadamardSize := by grw [hadamardSize_mul_selectionMatrix_le]
theorem infKer (p : Matrix ι A.ι (𝓞 K)) (s k) : h.IsHadamardConst L (A.infKer p)
    (p.hadamardSize - L.index s k p A.sub + y) := fun _ _ v n d le => by
  let w := p.fromRows v
  let d' : ι ⊕ _ → ℕ := Sum.elim (fun _ => n + k) d
  have le' : ∀ j, d' j ≤ n + k := by simpa [d'] using fun j => le_add_right (le j)
  filter_upwards [bound w (n + k) d' le', Filter.eventually_ge_atTop s]
    with s' bound subset
  calc (countDefect h s' (IntegralStructure.lattice (trivialLattices h) (sub (A.infKer p)) n) fun 𝔭 => IntegralStructure.lattice (LocalLattices.toIntegralStructure (L 𝔭)) (sub (A.infKer p)) n) v d
    _ ≤ (countDefect h s' (IntegralStructure.lattice (trivialLattices h) (sub A) (n + k)) fun 𝔭 => IntegralStructure.lattice (LocalLattices.toIntegralStructure (L 𝔭)) (sub A) (n + k)) w d' - L.index s' k p A.sub := by
        simp only [countDefect, index, ← sum_sub_distrib, ← mul_sub]
        refine sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
        linarith! [(h.trivialLattices.conditions_infKer_sub_mem_Icc (k := k) p A.sub le v).2,
          h.truncatedIndex_trivialLattices_le A p (n + k),
          ((L 𝔭).conditions_infKer_sub_mem_Icc (k := k) p A.sub le v).1]
    _ ≤ y + w.hadamardSize - L.index s k p A.sub := by grw [bound, index_mono _ subset]
    _ = p.hadamardSize - L.index s k p A.sub + y + v.hadamardSize := by
        linarith! [hadamardSize_fromRows p v]
end IsHadamardConst
@[local simp] alias auxUp09501 := Sub.ext_iff
@[local simp] alias auxUp09502 := Sum.forall_fun_iff_forall_elim
@[local simp] alias auxUp09503 := Sum.exists_fun_iff_exists_elim
@[local simp] alias auxUp09504 := Sub.mem_map_selectionMatrix
@[local simp] alias auxUp09505 := Sum.elim_eq_iff
@[local simp] alias auxUp09506 := Sum.comp_elim
@[local simp] alias auxUp09507 := Sum.elim_comp_map
theorem hadamardBound (x) (built : Builds h.localLattices zero zero x) : 0 ≤ x := by
  let C (A : h.model.Definable) (y : ℝ) := ∀ ⦃μ : Type⦄ [Fintype μ] (V : μ → h.model.steps),
    h.IsHadamardConst h.localLattices (A.directSum (box V)) (y + Fintype.card μ * Real.log 2)
  have moves {A B x y} (built : Builds h.localLattices A B x) (bound : C A y) : C B (x + y) := by
    induction built generalizing y with
    | trans _ _ first second => simpa only [add_assoc] using second (first bound)
    | @box ν _ B U =>
      intro μ _ V
      have regrouped : h.IsHadamardConst h.localLattices ((B.directSum (box U)).directSum (box V))
          (y + Fintype.card (ν ⊕ μ) * Real.log 2) :=
        (bound (Sum.elim U V)).map (Equiv.sumAssoc ..)
          (by simp [Equiv.sumAssoc, ← Function.comp_assoc, and_assoc])
      simpa [add_mul, add_assoc, add_left_comm y] using regrouped
    | map f eq =>
      intro μ _ V
      simpa only [zero_add] using (bound V).map _ (directSum_eq_map eq (box V))
    | infKer p s n =>
      intro μ _ V
      rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n (box V), add_assoc]
      exact (bound V).infKer ..
  have start : C zero 0 := fun μ _ V => by
    rw [zero_add]
    exact (h.isHadamardConst_box V).map _ (zero_directSum_eq_map _)
  simpa using (moves built start (nofun : Empty → _)).nonneg
end Gaussian.LocalLogVolumeFamily
end
end

-- New.Model.Adelic.Main
section
open Discrete
open scoped NNReal
variable {K : Type} [Field K] [NumberField K]
variable (K) in
theorem AdelicModel.nonempty : Nonempty (AdelicModel K) := by
  obtain ⟨h⟩ := Gaussian.LocalLogVolumeFamily.nonempty K
  let G := h.model
  let c := h.normalizingFactor
  let L : GlobalLattices G := h.localLattices
  obtain ⟨η, price, additive, invariant⟩ := L.exists_invariant_height h.hadamardBound
  have steps (𝔭 ζ a) : (L 𝔭).lattice ((G.filtration (.ofCoeffs ζ)).step a) =
      (h.Δ 𝔭).stepLattice (Gaussian.frame 1 (c • ζ, -a)) := by
    simpa [Gaussian.frame, PartitionProfile.ofCoeffs_smul] using!
      congrArg (·.1) (h.localLattices_step 𝔭 (c • .ofCoeffs ζ, -a))
  exact ⟨{
    toGaussianModel := G
    dense := h.dense_isDefinableFrom
    dist_truncate_sq_le x := h.dist_truncate_sq_le (c • x)
    lattices := L
    lattice_step_mem_uIcc 𝔭 ξ ζ a b := by
      simp only [steps, smul_add, neg_add]
      exact (h.Δ 𝔭).stepLattice_add_mem_uIcc 1 (c • ξ, -a) (c • ζ, -b) 1
    η
    η_add := additive
    η_infKer_add_le A _ _ p s n := by linarith [price _ _ _ (.infKer p s n)]
    η_smul := invariant }⟩
end

-- New.Lift.FiltrationCone.Defs
section
open Filter ParabolicBundle CatZeroCone
open scoped NNReal
noncomputable section
instance (k : ℕ) : NeZero k.factorial := ⟨k.factorial_ne_zero⟩
theorem NNReal.factorial_pos (k : ℕ) : 0 < (k.factorial : ℝ≥0) := NeZero.pos _
theorem tendsto_factorial_hyperfilter :
    Tendsto (fun k : ℕ => (k.factorial : ℝ)) (hyperfilter ℕ) atTop :=
  (tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop).mono_left Nat.hyperfilter_le_atTop
namespace ParabolicBundle
open RealFiltration (IsIntegralApproximation)
variable {K : Type} [Field K] {M : RankModule K}
instance : WeightCone K M (Ultrapower M.Filtration) where
  scale k := k.factorial
  scale_pos := NNReal.factorial_pos
  tendsto_scale := tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop
  toUltralimit := id
  isConeEmbedding_toUltralimit := ⟨fun _ _ => rfl⟩
variable [Infinite K]
theorem LimitBundleFiltration.fibre_eq_limitFibre
    (ω : LimitBundleFiltration (Ultrapower M.Filtration)) (s : OnePoint K) :
    ω.fibre s = ω.limitFibre s :=
  LimitBundleFiltration.fibre_eq_of_limitFibre_eq rfl
theorem LimitBundleFiltration.norm_fibre
    (ω : LimitBundleFiltration (Ultrapower M.Filtration)) (s : OnePoint K) : ‖ω.fibre s‖ = ‖ω‖ := by
  rw [fibre_eq_limitFibre, norm_limitFibre]
theorem isIntegralApproximation_fibre_hnFiltration {ι : Type} [Fintype ι] (ν : ι ↪ OnePoint K) (s)
    {ξ : ι → Ultrapower M.Filtration} {w R : ι → _}
    (h : ∀ i, IsIntegralApproximation (·.factorial) (ξ i) (w i) (R i)) :
    IsIntegralApproximation (·.factorial) ((hnFiltration ν ξ).fibre s)
      (fun k => (harderNarasimhanFiltration ν (w · k)).fibre s) (∑ i, R i ·) := by
  rw [LimitBundleFiltration.fibre_eq_limitFibre]
  exact isIntegralApproximation_limitFibre ν s (z := ξ) h
end ParabolicBundle
variable {F : Type} [Field F] [NumberField F]
variable (F) in
structure FiltrationCone extends AdelicModel F
instance : CoeSort (FiltrationCone F) (Type 1) := ⟨(Ultrapower ·.M.Filtration)⟩
end
end

-- New.Lift.FiltrationCone.GenericReduction
section
open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit Filter Topology
  ParabolicBundle
open scoped NNReal
noncomputable section
open IsDedekindDomain HeightOneSpectrum
variable {F : Type} [Field F] [NumberField F]
namespace FiltrationCone
variable (F) in
abbrev Stage : Type := ℕ × PadicIntPoint F
variable (F) in
def stageUltrafilter : Ultrafilter (Stage F) :=
  (hyperfilter ℕ).bind fun k => (Ultrafilter.of (atTop.comap (·.p))).map (k, ·)
theorem eventually_stageUltrafilter {P : ℕ → HeightOneSpectrum (𝓞 F) → Prop}
    (h : ∀ k, ∀ᶠ 𝔭 in cofinite, P k 𝔭) : ∀ᶠ q : Stage F in stageUltrafilter F, P q.1 q.2.ideal :=
  have large : Tendsto (PadicIntPoint.ideal (F := F)) (atTop.comap (·.p)) cofinite :=
    .mono_right (tendsto_comap_iff.2 tendsto_comap) comap_p_atTop_le
  eventually_curry_iff.2 (.of_forall fun k => Ultrafilter.of_le _ (large (h k)))
theorem eventually_le_prime (u : ℕ → ℝ) : ∀ᶠ q : Stage F in stageUltrafilter F, u q.1 ≤ q.2.p :=
  eventually_curry_iff.2 <| .of_forall fun k => Ultrafilter.of_le _
    ((tendsto_natCast_atTop_atTop.comp tendsto_comap).eventually_ge_atTop (u k))
theorem eventually_isUnit {a : 𝓞 F} (ha : a ≠ 0) :
    ∀ᶠ q : Stage F in stageUltrafilter F, IsUnit (q.2.toPadicInt a) := by
  simpa only [PadicIntPoint.isUnit_toPadicInt_iff] using
    eventually_stageUltrafilter fun _ => eventually_notMem ha
theorem tendsto_fst_stageUltrafilter :
    Tendsto Prod.fst (stageUltrafilter F).toFilter (hyperfilter ℕ).toFilter :=
  tendsto_fst.mono_left curry_le_prod
theorem tendsto_factorial_stageUltrafilter :
    Tendsto (fun q : Stage F => (q.1.factorial : ℝ)) (stageUltrafilter F) atTop :=
  tendsto_factorial_hyperfilter.comp tendsto_fst_stageUltrafilter
open AdelicModel RealFiltration
variable {A : FiltrationCone F} {ι : Type} [Fintype ι]
variable (A)
abbrev FiltrationsModP : Type 1 := ∀ q : Stage F, (A.fibre q.2.ideal).M.Filtration
abbrev residues (x : ℕ → A.M.Filtration) : A.FiltrationsModP :=
  fun q => (x q.1).map (A.reductionAt q.2.ideal).subspaceHom
abbrev LimitFiltrationModP :=
  Ultralimit (stageUltrafilter F) fun q => (A.fibre q.2.ideal).M.Filtration
def reduce (ξ : A) : A.LimitFiltrationModP :=
  ofFamily _ (A.residues ξ.out)
variable {A} {x : ℕ → A.M.Filtration} {ξ : A}
theorem represents_reduce (hx : Represents x ξ) : Represents (A.residues x) (A.reduce ξ) := by
  have chosen : Represents (A.residues ξ.out) (A.reduce ξ) := by
    refine ⟨?_, rfl⟩
    simpa only [RealFiltration.norm_map] using!
      tendsto_fst_stageUltrafilter.isBoundedUnder_comp ξ.represents_out.bounded
  have near : Tendsto (fun k => dist (ξ.out k) (x k)) (hyperfilter ℕ) (𝓝 0) := by
    simpa using ξ.represents_out.tendsto_dist hx
  exact chosen.congr_dist (.of_forall fun _ => dist_map_le ..)
    (near.comp tendsto_fst_stageUltrafilter)
theorem reduce_symmetry_smul (g : PartitionProfile.Symmetry) (ξ) :
    A.reduce (g • ξ) = g • A.reduce ξ :=
  (represents_reduce (ξ.represents_out.group_smul g)).unique
    ((represents_reduce ξ.represents_out).group_smul g) fun _ => A.map_symmetry_smul ..
theorem reduce_smul (g : LocalPerm) (ξ : A) : A.reduce (g • ξ) = g • A.reduce ξ :=
  reduce_symmetry_smul (.ofLocalPerm g) ξ
section Pencil
variable {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F}
  (hν : ∀ i, ν i = (node i).map (algebraMap (𝓞 F) F))
include hν
theorem exists_reduced_markedPoints :
    ∃ ν' : ∀ q : Stage F, ι ↪ OnePoint (AlgebraicClosure (ZMod q.2.p)),
    ∀ᶠ q in stageUltrafilter F, ∀ i, ν' q i = (node i).map q.2.toResidue := by
  have anyPoints (K : Type) [Infinite K] : Nonempty (ι ↪ K) :=
    (nonempty_embedding_nat ι).map (·.trans (Infinite.natEmbedding K))
  have apart (x y : OnePoint (𝓞 F)) : ∀ᶠ 𝔭 : HeightOneSpectrum (𝓞 F) in cofinite,
      x.map 𝔭.toResidue = y.map 𝔭.toResidue → x = y := by
    cases x <;> cases y <;> simp [eventually_eq_of_toResidue_eq, -eventually_cofinite]
  refine (Filter.skolem (P := fun (q : Stage F) (ν' : ι ↪ _) =>
    ∀ i, ν' i = (node i).map q.2.toResidue)).1 ?_
  filter_upwards [eventually_stageUltrafilter fun _ =>
    eventually_all.2 fun i => eventually_all.2 fun j => apart (node i) (node j)] with q apart
  have distinct : Function.Injective fun i => (node i).map q.2.toResidue :=
    fun i j eq => ν.injective (by rw [hν, hν, apart i j eq])
  exact ⟨⟨_, distinct⟩, fun _ => rfl⟩
variable {ν' : ∀ q : Stage F, ι ↪ OnePoint (AlgebraicClosure (ZMod q.2.p))}
  (nodes : ∀ᶠ q in stageUltrafilter F, ∀ i, ν' q i = (node i).map q.2.toResidue)
  {s : OnePoint F} {b : OnePoint (𝓞 F)} (hs : s = b.map (algebraMap _ F)) (off : s ∉ Set.range ν)
  (ξ : ι → A)
include nodes hs off
theorem exists_dist_reduce_fibre_hnFiltration_le {z : ι → A.FiltrationsModP}
    {η : ι → A.LimitFiltrationModP} (hz : ∀ i, Represents (z i) (η i)) :
    ∃ τ, Represents (fun q => hnFibreInUnit q.1.factorial (ν' q) (z · q) (b.map q.2.toResidue)) τ ∧
      dist (A.reduce ((hnFiltration ν ξ).fibre s)) τ ≤ ∑ i, dist (A.reduce (ξ i)) (η i) := by
  choose y R model using fun i => WeightCone.exists_isIntegralApproximation (ξ i)
  let u (k) := (harderNarasimhanFiltration ν (y · k)).fibre s
  have good : ∀ᶠ q in stageUltrafilter F, dist (A.residues u q)
      ((hnFiltration (ν' q) (fun i => A.residues (y i) q)).fibre (b.map q.2.toResidue)) ≤ 1 := by
    filter_upwards [nodes, eventually_stageUltrafilter fun k =>
      eventually_dist_fibre_harderNarasimhanFiltration_le (model · |>.hasIntegerJumps k) hν hs off]
      with q nodes reduces using reduces nodes
  let x (i) := A.residues fun k => (k.factorial : ℝ≥0)⁻¹ • y i k
  have weights (i) : Represents (x i) (A.reduce (ξ i)) := represents_reduce (model i).represents
  have scaled : Represents (A.residues fun k => (k.factorial : ℝ≥0)⁻¹ • u k)
      (A.reduce ((hnFiltration ν ξ).fibre s)) :=
    represents_reduce (isIntegralApproximation_fibre_hnFiltration ν _ model).represents
  let t (x : ι → A.FiltrationsModP) (q : Stage F) :=
    hnFibreInUnit q.1.factorial (ν' q) (x · q) (b.map q.2.toResidue)
  have fibres : Represents (t x) (A.reduce ((hnFiltration ν ξ).fibre s)) :=
    scaled.inv_smul_of_dist_smul_le tendsto_factorial_stageUltrafilter
      (by simpa [x, residues, RealFiltration.map_smul, NeZero.ne] using good)
  have lipschitz (q) : dist (t x q) (t z q) ≤ ∑ i, dist (x i q) (z i q) := dist_hnFibreInUnit_le ..
  have error : Tendsto (fun q => ∑ i, dist (x i q) (z i q)) (stageUltrafilter F)
      (𝓝 (∑ i, dist (A.reduce (ξ i)) (η i))) :=
    tendsto_finsetSum _ fun i _ => (weights i).tendsto_dist (hz i)
  exact ⟨_, fibres.dist_ofFamily_le (.of_forall lipschitz) error⟩
end Pencil
open OnePoint nonZeroDivisors in
theorem exists_smul_eq_map_integer [DecidableEq F] {κ : Type} [Finite κ] (x : κ → OnePoint F) :
    ∃ (γ : GL (Fin 2) F) (a : κ → OnePoint (𝓞 F)),
      ∀ i, γ • x i = (a i).map (algebraMap _ F) := by
  obtain ⟨N, multiples⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (𝓞 F)⁰ (x · |>.elim 0 id)
  choose a ha using multiples
  let γ : GL (Fin 2) F := .mkOfDetNeZero !![N.1, 0; 0, 1] (by simp)
  refine ⟨γ, fun i => (x i).map fun _ => a i, fun i => ?_⟩
  cases eq : x i <;> simp [γ, smul_infty_eq_ite, smul_some_eq_ite, eq, ha, Algebra.smul_def]
theorem exists_represents_fibre_hnFiltration {ν : ι ↪ OnePoint F} {s} (off : s ∉ Set.range ν) :
    ∃ (ν' : ∀ q : Stage F, ι ↪ OnePoint (AlgebraicClosure (ZMod q.2.p))) (s' : ∀ _, OnePoint _),
      ∀ {ξ : ι → _} {z : ι → A.FiltrationsModP}, (∀ i, Represents (z i) (A.reduce (ξ i))) →
        Represents (fun q => hnFibreInUnit q.1.factorial (ν' q) (z · q) (s' q))
          (A.reduce ((hnFiltration ν ξ).fibre s)) := by
  classical
  obtain ⟨γ, a, eq⟩ := exists_smul_eq_map_integer (ν.optionElim s off)
  let μ := ν.trans (MulAction.toPerm γ).toEmbedding
  have integral (i) : μ i = (a i).map (algebraMap _ F) := eq i
  have moved : γ • s = (a none).map (algebraMap _ F) := eq none
  have off' : γ • s ∉ Set.range μ := by simpa [μ] using off
  obtain ⟨ν', nodes⟩ := exists_reduced_markedPoints integral
  refine ⟨ν', ((a none).map ·.2.toResidue), fun {ξ _} hz => ?_⟩
  obtain ⟨τ, limit, near⟩ := exists_dist_reduce_fibre_hnFiltration_le integral nodes moved off' ξ hz
  obtain rfl : A.reduce ((hnFiltration ν ξ).fibre s) = τ := by
    simpa [fibre_hnFiltration_mobius μ ξ s γ fun _ => rfl] using near
  exact limit
variable (A) in
theorem isConeEmbedding_reduce : IsConeEmbedding A.reduce where
  map_inner ξ η := by
    have limit (ζ : A) : Represents (A.residues ζ.out) (A.reduce ζ) :=
      represents_reduce ζ.represents_out
    obtain ⟨_, _, fibres⟩ := exists_represents_fibre_hnFiltration (A := A) (s := (1 : F))
      (ν := ⟨![(0 : F), .infty], by simp⟩) (by simp)
    have sums : Represents (fun q => (ConeAdd.coneAdd (A.residues ξ.out q) (A.residues η.out q)))
        (A.reduce ((ConeAdd.coneAdd ξ η))) := by
      simpa [hnFibreInUnit, hnFiltration_fin_two, ← smul_coneAdd, NeZero.ne] using
        fibres (ξ := ![ξ, η]) fun _ => limit _
    have additive : A.reduce ((ConeAdd.coneAdd ξ η)) = (ConeAdd.coneAdd (A.reduce ξ) (A.reduce η)) :=
      sums.unique ((limit ξ).coneAdd (limit η)) fun _ => rfl
    have norm_eq (ξ) : ‖A.reduce ξ‖ = ‖ξ‖ := by
      refine tendsto_nhds_unique (limit ξ).tendsto_norm ?_
      simpa only [RealFiltration.norm_map] using! ξ.represents_out.tendsto_norm.comp
        tendsto_fst_stageUltrafilter
    have sum : ‖(ConeAdd.coneAdd (A.reduce ξ) (A.reduce η))‖ ^ 2 = ‖(ConeAdd.coneAdd ξ η)‖ ^ 2 := by rw [← additive, norm_eq]
    simpa [norm_coneAdd_sq, norm_eq] using sum
end FiltrationCone
end
end

-- New.Lift.FiltrationCone.CenteredPoints
section
open Discrete CatZeroCone CatZeroCone.Ultralimit ModP ParabolicBundle
  PartitionProfile
open scoped NNReal
noncomputable section
namespace FiltrationCone
variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}
theorem isSymmetryAction_ofConst : IsSymmetryAction (ofConst _ <| G.filtration · : _ → G) where
  ray g u := by
    rw [G.filtration_smul]
    exact (ofConst_group_smul ..).symm
  fibre g _ _ ν ξ s := by
    have converges : (hnFiltration ν ξ).fibre s = (hnFiltration ν ξ).limitFibre s :=
      LimitBundleFiltration.fibre_eq_limitFibre ..
    exact (fibre_hnFiltration_map ξ s (G.action g) (induced := fun _ => rfl) converges.symm).symm
theorem reduce_point (u) :
    Represents (fun _ => EntropyCone.point _ u) (G.reduce (ofConst _ (G.filtration u))) := by
  simpa only [EntropyCone.point, ← G.map_filtration] using
    represents_reduce (A := G) (.const _)
section Generated
variable {ξ : G} (mem : ξ ∈ centeredPoints (ofConst _ <| G.filtration · : _ → G))
include mem
theorem exists_isCentered_represents :
    ∃ u : G.FiltrationsModP, Represents u (G.reduce ξ) ∧ ∀ q, IsCentered (u q) := by
  let S := {τ : G.LimitFiltrationModP | ∃ u, Represents u τ ∧ ∀ q, IsCentered (u q)}
  have closed : IsClosed S := by
    have pairs := isClosed_setOf_exists_represents (𝒰 := stageUltrafilter F)
      (X := fun q => (G.fibre q.2.ideal).M.Filtration) (E := Unit) (S := fun _ u _ => IsCentered u)
      (tendsto_fst_stageUltrafilter.mono_right Nat.hyperfilter_le_atTop)
    simpa [S] using pairs.preimage (Continuous.prodMk_left ())
  have embeds := G.isConeEmbedding_reduce
  refine closure_minimal ?_ (closed.preimage embeds.isometry.continuous) mem
  rintro _ ⟨x, hx, rfl⟩
  show G.reduce (x 1) ∈ S
  induction hx with
  | ray u => exact ⟨_, by simpa only [one_smul] using reduce_point u, inferInstance⟩
  | smul c _ ih =>
    obtain ⟨u, limit, centered⟩ := ih
    rw [Pi.smul_apply, embeds.map_smul]
    exact ⟨_, limit.smul c, inferInstance⟩
  | fibre off _ ih =>
    obtain ⟨_, _, fibres⟩ := exists_represents_fibre_hnFiltration (A := G) off
    choose u limit centered using ih
    exact ⟨_, fibres limit, inferInstance⟩
theorem exists_represents_copy (a) : ∃ u : G.FiltrationsModP,
    Represents (Symmetry.copy a • u ·) (G.reduce (Symmetry.copy a • ξ)) ∧
      ∀ q, IsCentered (u q) := by
  rw [reduce_symmetry_smul]
  exact (exists_isCentered_represents mem).imp fun _ => .imp_left (·.group_smul _)
end Generated
instance : EntropyCone G :=
  have const : IsConeEmbedding (ofConst _ : _ → G) := isConeEmbedding_ofConst
  isSymmetryAction_ofConst.entropyCone
    (add := fun _ _ => by rw [G.filtration_ofCoeffs_add, const.map_coneAdd])
    (bit := by rw [const.norm_map, G.norm_sq_eq])
    (copies := fun ξ mem η mem' => by
      obtain ⟨u, limit, hu⟩ := exists_represents_copy mem 0
      obtain ⟨u', limit', hu'⟩ := exists_represents_copy mem' 1
      simpa [G.isConeEmbedding_reduce.map_inner,
        inner_copy_zero_copy_one_eq_zero (hu _).mem (hu' _).mem,
        eq_comm] using limit.tendsto_inner limit')
section Fibres
variable {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint F} {s : OnePoint F} (off : s ∉ Set.range ν)
  {z z' : ι → G} [∀ i, IsCentered (z i)] [∀ i, IsCentered (z' i)]
include off
theorem isCentered_fibre_hnFiltration : IsCentered ((hnFiltration ν z).fibre s) :=
  ⟨fibre_hnFiltration_mem_centeredPoints_of_notMem off fun _ => IsCentered.mem⟩
theorem fibre_hnFiltration_coneAdd {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β}
    (h : Independent Z Z') (hz : ∀ i, DependsOnVar (z i) Z)
    (hz' : ∀ i, DependsOnVar (z' i) Z') :
    (hnFiltration ν fun i => (ConeAdd.coneAdd (z i) (z' i))).fibre s =
      (ConeAdd.coneAdd ((hnFiltration ν z).fibre s) ((hnFiltration ν z').fibre s)) := by
  have embeds := G.isConeEmbedding_reduce
  refine isSymmetryAction_ofConst.fibre_hnFiltration_coneAdd h (⟨IsCentered.mem, hz ·⟩)
    (⟨IsCentered.mem, hz' ·⟩) (embeds.isometry.injective ?_)
  choose u limit _ using fun i => exists_represents_copy (ξ := z i) IsCentered.mem 0
  choose u' limit' _ using fun i => exists_represents_copy (ξ := z' i) IsCentered.mem 1
  let x (i q) := Symmetry.copy 0 • u i q
  let x' (i q) := Symmetry.copy 1 • u' i q
  have sums (i) : Represents (fun q => (ConeAdd.coneAdd (x i q) (x' i q)))
      (G.reduce ((ConeAdd.coneAdd (Symmetry.copy 0 • z i) (Symmetry.copy 1 • z' i)))) :=
    embeds.map_coneAdd .. ▸ (limit i).coneAdd (limit' i)
  obtain ⟨ν', s', fibres⟩ := exists_represents_fibre_hnFiltration (A := G) off
  let fibre (x : ι → G.FiltrationsModP) (q : Stage F) :=
    hnFibreInUnit q.1.factorial (ν' q) (x · q) (s' q)
  have add (q) : fibre (fun i q => (ConeAdd.coneAdd (x i q) (x' i q))) q = (ConeAdd.coneAdd (fibre x q) (fibre x' q)) := by
    simp only [fibre, hnFibreInUnit, x, x', smul_coneAdd, ← smul_comm _ (q.1.factorial : ℝ≥0),
      fibre_hnFiltration_copy_coneAdd]
  rw [embeds.map_coneAdd]
  exact (fibres sums).unique ((fibres limit).coneAdd (fibres limit')) add
end Fibres
open EntropyCone
instance : CatZeroCone (centered G) := isSubcone_centered.catZeroCone
instance (ξ : centered G) : IsCentered ξ.1 := ⟨ξ.2⟩
variable (G) in
theorem isConeEmbedding_reduce_centered : IsConeEmbedding fun ξ : centered G => G.reduce ξ.1 :=
  ⟨fun _ _ => G.isConeEmbedding_reduce.map_inner ..⟩
variable (G) in
def nearestLift (τ : G.LimitFiltrationModP) : G := (G.isConeEmbedding_reduce_centered.nearest τ).1
theorem nearestLift_reduce (x : G) [IsCentered x] : G.nearestLift (G.reduce x) = x :=
  (have eqStep1 := G.isConeEmbedding_reduce_centered.nearest_apply ⟨x, IsCentered.mem⟩; congr(($eqStep1).1))
theorem dist_nearestLift_le (τ τ') : dist (G.nearestLift τ) (G.nearestLift τ') ≤ dist τ τ' :=
  G.isConeEmbedding_reduce_centered.dist_nearest_le ..
end FiltrationCone
end
end

-- New.Lift.FiltrationCone.LocalPairing
section
open Function NumberField IsDedekindDomain Discrete CatZeroCone
  CatZeroCone.Ultralimit ModP Filter Topology ParabolicBundle FiltrationCone
  MetricLatticeHom
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {L α β : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  (P : HeightOneSpectrum (𝓞 L)) {x x' y z z' : X} {Z : SampleSpace → α} {Z' : SampleSpace → β}
variable (X) in
abbrev FiltrationCone.LimitFibre : Type 1 := Ultrapower (X.fibre P).M.Filtration
namespace IsDedekindDomain.HeightOneSpectrum
def red (x : X) : X.LimitFibre P := (X.reductionAt P).subspaceHom.mapUltralimit x
theorem represents_red {u} (hu : Represents u x) :
    Represents (fun k => (u k).map (X.reductionAt P).subspaceHom) (P.red x) :=
  represents_mapUltralimit _ hu
theorem isNormPreservingContraction : IsNormPreservingContraction (P.red (X := X)) :=
  isNormPreservingContraction_mapUltralimit _
theorem continuous_red : Continuous (P.red (X := X)) :=
  (LipschitzWith.mk_one P.isNormPreservingContraction.dist_le).continuous
theorem norm_red (x : X) : ‖P.red x‖ = ‖x‖ := P.isNormPreservingContraction.map_norm x
theorem inner_le_inner_red (x z : X) :
    ⟪x, z⟫ ≤ ⟪P.red x, P.red z⟫ := P.isNormPreservingContraction.inner_le_inner_map x z
@[simp] theorem red_zero : P.red (0 : X) = 0 := by simpa using P.norm_red (0 : X)
theorem red_smul (t : ℝ≥0) (x : X) :
    P.red (t • x) = t • P.red x := P.isNormPreservingContraction.map_smul t x
theorem red_localPerm (g : LocalPerm) (x : X) : P.red (g • x) = g • P.red x :=
  (P.represents_red (x.represents_out.group_smul g)).unique
    ((P.represents_red x.represents_out).group_smul g) fun _ =>
      X.map_symmetry_smul P (.ofLocalPerm g) _
theorem red_point (u : PartitionProfile) :
    P.red (EntropyCone.point X u) = ofConst _ (EntropyCone.point _ u) :=
  (P.represents_red (.const _)).unique (.const _) fun _ =>
    X.map_filtration P u
theorem red_info (hZ : Uniform Z) : P.red (info X Z) = ofConst _ (info _ Z) := by
  obtain ⟨g, I, reads⟩ := hZ.exists_ker_eq_ker_smul
  rw [info_eq_point reads, info_eq_point reads, red_point]
theorem red_info_pair (joint : Uniform (pair Z Z')) :
    P.red (info X (pair Z Z')) = (ConeAdd.coneAdd (P.red (info X Z)) (P.red (info X Z'))) := by
  rw [P.red_info joint, P.red_info joint.fst, P.red_info joint.snd, info_pair joint.independent,
    isConeEmbedding_ofConst.map_coneAdd]
theorem red_info_tuple {σ : Type} [Fintype σ] {α : σ → Type} {Z : SampleSpace → ∀ i, α i}
    (joint : Uniform Z) : P.red (info X Z) = coneSum .univ fun i => P.red (info X (Z · i)) := by
  simp only [P.red_info (joint.apply _)]
  rw [P.red_info joint, info_tuple joint,
    map_coneSum isConeEmbedding_ofConst.map_zero isConeEmbedding_ofConst.map_coneAdd]
theorem isOpposite_red (hZ : Uniform Z) :
    IsOpposite (P.red (info X Z)) (P.red (oppositeInfo X Z)) := by
  rw [P.red_info hZ, oppositeInfo, red_point]
  exact isConeEmbedding_ofConst.isOpposite hZ.isOpposite_oppositeInfo
def PreservesInner (x z : X) : Prop := ⟪P.red x, P.red z⟫ ≤ ⟪x, z⟫
variable {P}
theorem PreservesInner.symm (h : P.PreservesInner x z) : P.PreservesInner z x := by
  rwa [PreservesInner, inner_comm, inner_comm z]
theorem PreservesInner.inner_red_eq (h : P.PreservesInner x z) : ⟪P.red x, P.red z⟫ = ⟪x, z⟫ :=
  le_antisymm h (P.inner_le_inner_red x z)
theorem PreservesInner.red_coneAdd (h : P.PreservesInner x z) : P.red ((ConeAdd.coneAdd x z)) = (ConeAdd.coneAdd (P.red x) (P.red z)) :=
  P.isNormPreservingContraction.map_coneAdd_of_inner_le h
theorem isOpposite_of_red (h : IsOpposite (P.red z) (P.red z')) : IsOpposite z z' := by
  have short : ‖(ConeAdd.coneAdd z z')‖ ^ 2 ≤ ‖(ConeAdd.coneAdd (P.red z) (P.red z'))‖ ^ 2 := by
    grw [norm_coneAdd_sq, norm_coneAdd_sq, P.norm_red, P.norm_red, P.inner_le_inner_red]
  simpa [IsOpposite, show (ConeAdd.coneAdd (P.red z) (P.red z')) = 0 from h] using short
theorem preservesInner_of_splits (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) :
    P.PreservesInner x z :=
  calc ⟪P.red x, P.red z⟫ ≤ -⟪P.red x, P.red z'⟫ :=
        le_neg_iff_add_nonpos_right.2 (opposite.inner_add_inner_nonpos _)
    _ ≤ ⟪x, z⟫ := by
        grw [← P.inner_le_inner_red, hx.inner_eq_neg (isOpposite_of_red opposite), neg_neg]
theorem splits_red (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) :
    Splits (P.red z) (P.red z') (P.red x) := by
  refine opposite.splits_of_nonneg ?_
  grw [← P.inner_le_inner_red, ← P.inner_le_inner_red,
    hx.inner_eq_neg (isOpposite_of_red opposite), add_neg_cancel]
theorem isOpposite_red_coneAdd (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x)
    (hy : Splits z z' y) (sum : (ConeAdd.coneAdd (P.red x) (P.red y)) = P.red z) :
    IsOpposite (P.red x) (P.red ((ConeAdd.coneAdd y z'))) := by
  rw [(preservesInner_of_splits opposite.symm hy.symm).red_coneAdd]
  exact (splits_red opposite hx).isOpposite_coneAdd opposite (splits_red opposite hy) sum
variable (P) (joint : Uniform (pair Z Z'))
include joint
theorem red_info_coneAdd : P.red ((ConeAdd.coneAdd (info X Z') (oppositeInfo X (pair Z Z')))) = (ConeAdd.coneAdd (P.red (info X Z')) (P.red (oppositeInfo X (pair Z Z')))) :=
  (preservesInner_of_splits (P.isOpposite_red joint).symm
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_right Z)).symm).red_coneAdd
theorem isOpposite_red_info : IsOpposite (P.red (info X Z)) (P.red ((ConeAdd.coneAdd (info X Z') (oppositeInfo X (pair Z Z'))))) :=
  isOpposite_red_coneAdd (P.isOpposite_red joint)
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_left Z'))
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_right Z)) (P.red_info_pair joint).symm
theorem red_coneAdd_info_coneAdd [IsCentered x] (hx : DependsOnVar x Z') :
    (ConeAdd.coneAdd (P.red ((ConeAdd.coneAdd x (info X Z)))) (P.red ((ConeAdd.coneAdd (info X Z') (oppositeInfo X (pair Z Z')))))) = P.red x := by
  have opposite := P.isOpposite_red_info (X := X) joint
  have unseen : ⟪x, info X Z⟫ = 0 := joint.independent.symm.inner_eq_zero hx dependsOnVar_info
  have splits : Splits (info X Z) ((ConeAdd.coneAdd (info X Z') (oppositeInfo X (pair Z Z')))) x :=
    (isOpposite_of_red opposite).splits_of_nonneg
      (add_nonneg unseen.ge (hx.inner_info_coneAdd_nonneg joint.snd.dependsOnFinite))
  rw [(preservesInner_of_splits opposite splits).red_coneAdd,
    (splits_red opposite splits).coneAdd_coneAdd_eq_self opposite]
end IsDedekindDomain.HeightOneSpectrum
namespace CatZeroCone.BusemannPairing
variable {Y : Type*} [CatZeroCone Y] (B : BusemannPairing Y 1) {x x' z : Y}
theorem inner_le_pairing (y x : Y) : ⟪y, x⟫ ≤ B.pair y x := by simpa using B.inner_le y x
theorem le_pairing_coneAdd_right (y : Y) (exact : B.pair z x ≤ ⟪z, x⟫) :
    B.pair y x + ⟪y, z⟫ ≤ B.pair y ((ConeAdd.coneAdd x z)) := by
  simpa [inner_comm z] using
    B.pair_add_inner_le_pair_coneAdd_of_pair_le y (exact.trans_eq (one_mul _).symm)
def SamePairing (x x' : Y) : Prop := ∀ y, B.pair y x = B.pair y x'
theorem samePairing_of_norm_sq_add_le (h : ‖x‖ ^ 2 + ‖x'‖ ^ 2 ≤ 2 * B.pair x x') :
    B.SamePairing x x' :=
  fun y => B.pair_eq_of_defect_nonpos y (sub_nonpos.2 (by linarith))
theorem samePairing_of_norm_sq_le (h : ‖x‖ ^ 2 ≤ B.pair x x') (h' : ‖x'‖ ^ 2 ≤ B.pair x' x) :
    B.SamePairing x x' := by
  have short : ‖x'‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [B.pair_le_mul_sq_add_sq x' x]
  exact B.samePairing_of_norm_sq_add_le (by linarith)
namespace SamePairing
variable {B} (h : B.SamePairing x x')
include h
theorem symm : B.SamePairing x' x := fun y => (h y).symm
omit h in
instance : Trans B.SamePairing B.SamePairing B.SamePairing where
  trans h h' y := (h y).trans (h' y)
theorem coneAdd (exact : B.pair z x ≤ ⟪z, x⟫) (exact' : B.pair z x' ≤ ⟪z, x'⟫) :
    B.SamePairing ((ConeAdd.coneAdd x z)) ((ConeAdd.coneAdd x' z)) := by
  have full {x x'} (h : B.SamePairing x x') (exact : B.pair z x' ≤ ⟪z, x'⟫) :=
    calc ‖(ConeAdd.coneAdd x z)‖ ^ 2 = ⟪(ConeAdd.coneAdd x z), x⟫ + ⟪(ConeAdd.coneAdd x z), z⟫ := norm_coneAdd_sq_eq_inner_add_inner x z
      _ ≤ B.pair ((ConeAdd.coneAdd x z)) x' + ⟪(ConeAdd.coneAdd x z), z⟫ := by grw [← h ((ConeAdd.coneAdd x z)), B.inner_le_pairing]
      _ ≤ B.pair ((ConeAdd.coneAdd x z)) ((ConeAdd.coneAdd x' z)) := B.le_pairing_coneAdd_right _ exact
  exact B.samePairing_of_norm_sq_le (full h exact') (full h.symm exact)
end SamePairing
end CatZeroCone.BusemannPairing
section
namespace IsDedekindDomain.HeightOneSpectrum
end IsDedekindDomain.HeightOneSpectrum
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
def IsDedekindDomain.HeightOneSpectrum.pairing : BusemannPairing X 1 := (X.lattices P).pairing.atScales NNReal.factorial_pos
theorem IsDedekindDomain.HeightOneSpectrum.pairing_le_inner_red (y x : X) : P.pairing.pair y x ≤ ⟪P.red y, P.red x⟫ := by
  let Λ := X.lattices P
  let bar (u : X.M.Filtration) := u.map (X.reductionAt P).subspaceHom
  have finite (u v) {q : ℝ≥0} (pos : 0 < q) : Λ.pairing.pair u (q • v) / q ≤ ⟪bar u, bar v⟫ := by
    rw [div_le_iff₀' (mod_cast pos), ← CatZeroCone.inner_smul_right, ← RealFiltration.map_smul]
    exact Λ.pairing_le_inner_reduction _ u (q • v)
  have out (x : X) := x.represents_out
  exact le_of_tendsto_of_tendsto' (Λ.pairing.tendsto_atScales NNReal.factorial_pos (out y) (out x))
    ((P.represents_red (out y)).tendsto_inner (P.represents_red (out x)))
    fun k => finite (y.out k) (x.out k) (NNReal.factorial_pos k)
theorem FiltrationCone.pairing_localPerm_smul (g : LocalPerm) (y x : X) :
    P.pairing.pair (g • y) (g • x) = P.pairing.pair y x := by
  let Λ := X.lattices P
  have terms (u v : X.M.Filtration) : Λ.pairing.pair (g • u) (g • v) = Λ.pairing.pair u v :=
    Λ.pairing_action (Λ.isEquivariant (.ofLocalPerm g)) u v
  exact FiltrationPairing.atScales_mapUltralimit NNReal.factorial_pos terms y x
def IsDedekindDomain.HeightOneSpectrum.IsLocalPairing (B : X → X → ℝ) : Prop :=
  ∀ y ⦃x z⦄, P.PreservesInner x z → B y x + ⟪y, z⟫ ≤ B y ((ConeAdd.coneAdd x z))
variable {P} in
theorem IsDedekindDomain.HeightOneSpectrum.PreservesInner.pairing_le_inner (kept : P.PreservesInner x z) :
    P.pairing.pair z x ≤ ⟪z, x⟫ :=
  (P.pairing_le_inner_red z x).trans kept.symm
theorem IsDedekindDomain.HeightOneSpectrum.isLocalPairing_pairing : P.IsLocalPairing (P.pairing (X := X)).pair :=
  fun y _ _ kept => P.pairing.le_pairing_coneAdd_right y kept.pairing_le_inner
theorem IsDedekindDomain.HeightOneSpectrum.isLocalPairing_inner_red : P.IsLocalPairing fun y x : X => ⟪P.red y, P.red x⟫ :=
  fun y x z kept => calc ⟪P.red y, P.red x⟫ + ⟪y, z⟫
    _ ≤ ⟪P.red y, (ConeAdd.coneAdd (P.red x) (P.red z))⟫ := by grw [P.inner_le_inner_red y z, inner_add_inner_le]
    _ = ⟪P.red y, P.red ((ConeAdd.coneAdd x z))⟫ := by rw [kept.red_coneAdd]
variable {P}
theorem IsDedekindDomain.HeightOneSpectrum.PreservesInner.pairing_le_pairing_coneAdd (kept : P.PreservesInner x z)
    (acute : 0 ≤ ⟪z, y⟫) : P.pairing.pair y x ≤ P.pairing.pair y ((ConeAdd.coneAdd x z)) := by
  grw [← P.isLocalPairing_pairing y kept, inner_comm, ← acute, add_zero]
theorem IsDedekindDomain.HeightOneSpectrum.IsLocalPairing.apply_coneAdd {B : X → X → ℝ} (hB : P.IsLocalPairing B)
    (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) (hy : Splits z z' y) :
    B y ((ConeAdd.coneAdd x z)) = B y x + ⟪y, z⟫ := by
  have line : IsOpposite z z' := isOpposite_of_red opposite
  refine (hB y (preservesInner_of_splits opposite hx)).antisymm' (sub_le_iff_le_add.1 ?_)
  calc B y ((ConeAdd.coneAdd x z)) - ⟪y, z⟫ = B y ((ConeAdd.coneAdd x z)) + ⟪y, z'⟫ := by rw [hy.inner_eq_neg line, sub_eq_add_neg]
    _ ≤ B y ((ConeAdd.coneAdd (ConeAdd.coneAdd x z) z')) :=
        hB y (preservesInner_of_splits opposite.symm (hx.coneAdd line (splits_left ..)).symm)
    _ = B y x := by rw [hx.coneAdd_coneAdd_eq_self line]
end
end
end

-- New.Lift.Pencil.Reduction
section
open ParabolicBundle LimitBundleFiltration CatZeroCone CatZeroCone.Ultralimit
  NumberField Filter FiltrationCone MetricLatticeHom
open scoped NNReal RealInnerProductSpace Topology
noncomputable section
variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}
  (P : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {ι : Type} [Fintype ι]
omit [Fintype ι] in
abbrev FiltrationCone.markedPointEmbedding {s : ι → OnePoint (𝓞 F)} (apart : s.Injective) :
    ι ↪ OnePoint F :=
  ⟨_, (Option.map_injective RingOfIntegers.coe_injective).comp apart⟩
omit [NumberField F] [Fintype ι] in
theorem FiltrationCone.notMem_range_markedPointEmbedding {s : ι → OnePoint (𝓞 F)}
    (apart : s.Injective) {u : 𝓞 F} (off : ∀ i, s i ≠ u) :
    ↑(u : F) ∉ Set.range (markedPointEmbedding apart) :=
  fun ⟨i, eq⟩ => off i (Option.map_injective RingOfIntegers.coe_injective eq)
namespace IsDedekindDomain.HeightOneSpectrum
def redBundleFiltration (ω : LimitBundleFiltration G) : LimitBundleFiltration (G.LimitFibre P) :=
  mapUltralimit (G.reductionAt P).subbundleHom ω
variable (ω : LimitBundleFiltration G)
theorem norm_redBundleFiltration : ‖P.redBundleFiltration ω‖ = ‖ω‖ :=
  (isNormPreservingContraction_mapUltralimit _).map_norm _
theorem redBundleFiltration_const (y : G) : P.redBundleFiltration (const y) = const (P.red y) := by
  let r := G.reductionAt P
  obtain ⟨u, hu⟩ : ∃ u, Represents u y := ⟨_, y.represents_out⟩
  have left := represents_mapUltralimit r.subbundleHom
    (represents_mapUltralimit (Subbundle.const _) hu)
  have right := represents_mapUltralimit (Subbundle.const _) (P.represents_red hu)
  exact left.unique right fun _ => RealFiltration.ext fun _ => r.subbundleHom_const _
theorem inner_const_le_redBundleFiltration (y : G) :
    ⟪ω, const y⟫ ≤ ⟪P.redBundleFiltration ω, const (P.red y)⟫ := by
  rw [← redBundleFiltration_const]
  exact (isNormPreservingContraction_mapUltralimit _).inner_le_inner_map ..
theorem dist_fibre_redBundleFiltration_le (y : G) (s) :
    dist ((P.redBundleFiltration ω).fibre s) (P.red y) ≤ dist ω (const y) := by
  grw [← fibre_const s (P.red y), dist_fibre_le, ← redBundleFiltration_const]
  exact (isNormPreservingContraction_mapUltralimit _).dist_le ..
variable {ω}
theorem parabolicDegree_le_redBundleFiltration (finite : ω.HasFiniteDegree)
    {s : ι → OnePoint (𝓞 F)} (apart : Function.Injective fun w => (s w).map P.toResidue)
    (z : ι → G) : (P.redBundleFiltration ω).HasFiniteDegree ∧
      parabolicDegree (markedPointEmbedding (.of_comp apart)) z ω ≤
        parabolicDegree ⟨_, apart⟩ (P.red ∘ z) (P.redBundleFiltration ω) := by
  let r := G.reductionAt P
  let ν := markedPointEmbedding (.of_comp apart)
  let x : ι ↪ OnePoint (AlgebraicClosure (ZMod P.p)) := ⟨_, apart⟩
  choose y R model using fun w => WeightCone.exists_isIntegralApproximation (z w)
  obtain ⟨ζ, c, hζ, limit : Tendsto c _ (𝓝 (parabolicDegree ν z ω)), bound⟩ :=
    (le_parabolicDegree_iff_exists_represents ν model).1 ⟨finite, le_rfl⟩
  let ζ' (k) : BundleFiltration (G.fibre P).M := (ζ k).map r.subbundleHom
  have kept (k) : c k ≤
      (ζ' k).parabolicDegree x (y · k |>.map r.subspaceHom) / WeightCone.scale G k := by
    grw [(bound k).2]
    gcongr
    exact r.parabolicDegree_le_parabolicDegree_map (fun _ => rfl) (fun _ => rfl)
      (model · |>.hasIntegerJumps k) (bound k).1
  exact (le_parabolicDegree_iff_exists_represents x fun w => (model w).map _).2
    ⟨ζ', c, represents_mapUltralimit _ hζ, limit,
      fun k => ⟨r.hasFiniteDegreeSteps_map_subbundleHom (bound k).1, kept k⟩⟩
def discPairing (s : 𝓞 F) : BusemannPairing (LimitBundleFiltration G) 1 :=
  (G.discPairing P s).atScales NNReal.factorial_pos
variable {s t : 𝓞 F} {y : G}
theorem discPairing_congr (congr : P.toResidue s = P.toResidue t) :
    P.discPairing (G := G) t = P.discPairing s := by
  rw [discPairing, G.discPairing_congr P congr, discPairing]
theorem discPairing_const (η : G) :
    (P.discPairing s).pair (const η) (const y) = P.pairing.pair η y :=
  FiltrationPairing.atScales_mapUltralimit NNReal.factorial_pos (fun _ _ => jetPairing_const ..) η y
theorem localParabolicDegree_add_degree_le (finite : ω.HasFiniteDegree) :
    localParabolicDegree (s : F) y ω + (P.redBundleFiltration ω).degree ≤
      (P.discPairing s).pair ω (const y) + ω.degree := by
  obtain ⟨ζ, D, hζ, limit, bound⟩ := finite.degreeLE
  obtain ⟨z, R, model⟩ := WeightCone.exists_isIntegralApproximation y
  let reduced (k) : BundleFiltration (G.fibre P).M :=
    (ζ k).map (G.reductionAt P).subbundleHom
  let pair (k) := (G.discPairing P s).pair (ζ k) ((z k).map (Subbundle.const _))
  have pairs : Tendsto (fun k => pair k / k.factorial) (hyperfilter ℕ)
      (𝓝 ((P.discPairing s).pair ω (const y))) := by
    simpa [WeightCone.scale, NeZero.ne] using!
      FiltrationPairing.tendsto_atScales _ NNReal.factorial_pos hζ (model.map _).represents
  have rigid (k) : (ζ k).localDegree (s : F) (z k) + (reduced k).quotientDegree ≤
      pair k + (ζ k).quotientDegree :=
    G.localDegree_add_quotientDegree_le P _ _ (bound k).1
  have stage (k) : (reduced k).quotientDegree / k.factorial ≤
      D k - ((ζ k).localDegree (s : F) (z k) / k.factorial - pair k / k.factorial) := by
    have bounded : (ζ k).quotientDegree / k.factorial ≤ D k := (bound k).2
    linear_combination rigid k / (k.factorial : ℝ) + bounded
  have bounded : (P.redBundleFiltration ω).DegreeLE
      (ω.degree - (localParabolicDegree (s : F) y ω - (P.discPairing s).pair ω (const y))) :=
    ⟨reduced, _, represents_mapUltralimit _ hζ,
      limit.sub ((tendsto_localDegree_div_scale _ model.represents hζ).sub pairs),
      fun k => ⟨(G.reductionAt P).hasFiniteDegreeSteps_map_subbundleHom (bound k).1, stage k⟩⟩
  linarith [bounded.degree_le]
end IsDedekindDomain.HeightOneSpectrum
end
end

-- New.Lift.Height.Limit
section
open NumberField IsDedekindDomain Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  Filter RankModule ValuedModule Topology ParabolicBundle
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}
namespace FiltrationCone
variable {ξ η : A} {R R' : ℕ} {c : ℝ} {w w' : ℕ → A.M.Filtration}
theorem norm_truncate_le (ξ : A) (R : ℝ≥0) : ‖ξ.truncate R‖ ≤ R :=
  le_of_tendsto' (ξ.represents_out.truncate R).tendsto_norm fun k => by
    simpa using ((ξ.out k).isBounded_truncate R).norm_le R.2
structure IsDefinableApproximation (R : ℕ) (ξ : A) (w : ℕ → A.M.Filtration) : Prop
    extends RealFiltration.IsIntegralApproximation (·.factorial) ξ w (·.factorial * R) where
  stepsIn k : (w k).StepsIn {U | IsDefinableFrom A.steps U}
namespace IsDefinableApproximation
protected theorem fibre_hnFiltration {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint F} {s}
    (off : s ∉ Set.range ν) {z : ι → A} {R : ι → ℕ} {w : ι → ℕ → A.M.Filtration}
    (h : ∀ v, IsDefinableApproximation (R v) (z v) (w v)) :
    IsDefinableApproximation (∑ v, R v) ((hnFiltration ν z).fibre s)
      fun k => (harderNarasimhanFiltration ν (w · k)).fibre s where
  toIsIntegralApproximation := by
    simpa only [Finset.mul_sum] using
      isIntegralApproximation_fibre_hnFiltration ν s (h · |>.toIsIntegralApproximation)
  stepsIn k :=
    stepsIn_fibre_harderNarasimhanFiltration_of_notMem (h · |>.hasIntegerJumps k)
      (h · |>.stepsIn k) off
variable (h : IsDefinableApproximation R ξ w)
include h
theorem mono (le : R ≤ R') : IsDefinableApproximation R' ξ w :=
  { h with hasIntegerJumps k := (h.hasIntegerJumps k).mono (by gcongr) }
theorem inf (h' : IsDefinableApproximation R η w') :
    IsDefinableApproximation R (ξ ⊓ η) fun k => w k ⊓ w' k where
  hasIntegerJumps k := (h.hasIntegerJumps k).inf (h'.hasIntegerJumps k)
  represents := by simpa only [RealFiltration.smul_inf] using h.represents.inf h'.represents
  stepsIn k a := (h.stepsIn k a).inf (h'.stepsIn k a)
theorem sup (h' : IsDefinableApproximation R η w') :
    IsDefinableApproximation R (ξ ⊔ η) fun k => w k ⊔ w' k where
  hasIntegerJumps k := (h.hasIntegerJumps k).sup (h'.hasIntegerJumps k)
  represents := by simpa only [RealFiltration.smul_sup] using h.represents.sup h'.represents
  stepsIn k a := (h.stepsIn k a).sup (h'.stepsIn k a)
open RealFiltration in
theorem truncate (R' : ℕ) :
    IsDefinableApproximation R' (ξ.truncate R')
      fun k : ℕ => (w k).truncate (k.factorial * R' : ℕ) where
  hasIntegerJumps k := (h.hasIntegerJumps k).truncate _
  represents := by
    simpa [RealFiltration.truncate, RealFiltration.smul_sup, RealFiltration.smul_inf, smul_const,
      NeZero.ne] using h.represents.truncate R'
  stepsIn k := (h.stepsIn k).truncate .top .bot _
theorem eventually_height_truncate_le (R' : ℕ) {c'} (lt : c < c')
    (low : ∀ᶠ k in hyperfilter ℕ, A.height (w k) / k.factorial ^ 2 ≤ c) : ∀ᶠ k in hyperfilter ℕ,
      A.height ((w k).truncate (k.factorial * R' : ℕ)) / k.factorial ^ 2 ≤ c' := by
  obtain ⟨C, le⟩ := A.exists_height_truncate_le
  have small : ∀ᶠ k : ℕ in hyperfilter ℕ, C * (R + R') / k.factorial ≤ c' - c :=
    (tendsto_factorial_hyperfilter.const_div_atTop _).eventually_le_const (sub_pos.2 lt)
  filter_upwards [low, small] with k low small
  grw [le (h.hasIntegerJumps k), add_div, low, ← le_sub_iff_add_le', ← small]
  simp [field]
theorem tendsto_pair {ν} (P : FiltrationPairing _ ν) {x : ℕ → A.M.Filtration}
    (hx : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • x k) η) :
    Tendsto (fun k => P.pair (w k) (x k) / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 ((P.atScales NNReal.factorial_pos).pair ξ η)) := by
  simpa [BusemannPairing.smul_left, inv_mul_eq_div, div_div, sq, NeZero.ne] using!
    P.tendsto_atScales NNReal.factorial_pos h.represents hx
theorem tendsto_norm_sq :
    Tendsto (fun k => ‖w k‖ ^ 2 / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 (‖ξ‖ ^ 2)) := by
  simpa [CatZeroCone.norm_smul, inv_mul_eq_div, div_pow] using h.represents.tendsto_norm.pow 2
end IsDefinableApproximation
variable (A) in
def heightWitnesses : Set (A × ℝ) :=
  {q | ∃ R w, IsDefinableApproximation R q.1 w ∧
    ∀ᶠ k in hyperfilter ℕ, A.height (w k) / k.factorial ^ 2 ≤ q.2}
open RealFiltration in
theorem nonneg_of_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) : 0 ≤ c := by
  obtain ⟨R, w, h, low⟩ := mem
  exact le_of_forall_gt_imp_ge_of_dense fun c' lt => by
    simpa [truncate_zero] using h.eventually_height_truncate_le 0 lt low
theorem mem_heightWitnesses_of_represents {y : ℕ → A.M.Filtration} {R : ℝ}
    (hy : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • y k) ξ) (finite : ∀ k, (y k).IsFinite)
    (bounded : ∀ k, (y k).IsBounded (k.factorial * R))
    (steps : ∀ k, (y k).StepsIn {U | IsDefinableFrom A.steps U})
    (low : ∀ᶠ k in hyperfilter ℕ, A.height (y k) / k.factorial ^ 2 ≤ c) :
    (ξ, c) ∈ heightWitnesses A := by
  have range (k : ℕ) : (y k).IsBounded (k.factorial * ⌈R⌉₊ : ℕ) :=
    (bounded k).mono (by simp [Nat.le_ceil, Nat.factorial_pos])
  have round (k : ℕ) : ∃ z : A.M.Filtration, z.HasIntegerJumps (k.factorial * ⌈R⌉₊) ∧
      z.StepsIn {U | IsDefinableFrom A.steps U} ∧ A.height z ≤ A.height (y k) ∧
      dist (y k) z ≤ 1 := by
    simpa [AdelicModel.height] using
      (finite k).exists_hasIntegerJumps_lovasz_le (range k) (steps k) (A.boxDeg 0)
  choose w jumps definable lower near using round
  have limit : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • w k) ξ :=
    hy.inv_smul_of_dist_smul_le tendsto_factorial_hyperfilter
      (.of_forall fun k => by simpa [NeZero.ne] using near k)
  exact ⟨⌈R⌉₊, w, ⟨⟨jumps, limit⟩, definable⟩, low.mono fun k low => by grw [lower, low]⟩
theorem zero_mem_heightWitnesses : (0, 0) ∈ heightWitnesses A :=
  have approx : IsDefinableApproximation 0 (0 : A) 0 :=
    { hasIntegerJumps _ := .zero
      represents := by simpa using .zero
      stepsIn _ := RealFiltration.stepsIn_zero .top .bot }
  ⟨0, 0, approx, by simp⟩
theorem smul_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) (t : ℝ≥0) :
    (t • ξ, t * c) ∈ heightWitnesses A := by
  obtain ⟨R, w, ⟨⟨jumps, hw⟩, steps⟩, low⟩ := mem
  have limit : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • t • w k) (t • ξ) := by
    simpa only [smul_comm t] using hw.smul t
  have bounded (k : ℕ) : (t • w k).IsBounded (k.factorial * (t * R)) :=
    ((jumps k).isBounded.smul t).mono (by simp [field])
  refine mem_heightWitnesses_of_represents limit (fun k => (jumps k).isFinite.smul t) bounded
    (fun k => ?_) (low.mono fun k low => ?_)
  ·
    exact (steps k).smul .top .bot t
  · grw [A.height_smul, mul_div_assoc, low]
theorem localPerm_smul_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) (g : LocalPerm) :
    (g • ξ, c) ∈ heightWitnesses A := by
  obtain ⟨R, w, h, low⟩ := mem
  have approx : IsDefinableApproximation R (g • ξ) fun k => g • w k :=
    ⟨h.toIsIntegralApproximation.map _, fun k a => A.isDefinableFrom_smul g (h.stepsIn k a)⟩
  exact ⟨R, _, approx, by simpa only [A.height_localPerm_smul] using low⟩
class IsLocalSum (G : ℝ≥0) (T : A → ℝ) : Prop where
  exists_eq_sum : ∃ (s : Finset (HeightOneSpectrum (𝓞 F))) (x : _ → A),
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * ‖x 𝔭‖ ≤ G ∧
      T = (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.pair · (x 𝔭))
instance (G) : IsLocalSum (A := A) G 0 := ⟨∅, 0, G.coe_nonneg, rfl⟩
instance {Λ G : ℝ≥0} {T : A → ℝ} [hT : IsLocalSum G T] : IsLocalSum (Λ + G) T :=
  let ⟨s, x, le, eq⟩ := hT
  ⟨s, x, le.trans (by simp), eq⟩
namespace IsLocalSum
variable {G : ℝ≥0} {T : A → ℝ} (hT : IsLocalSum G T)
include hT
theorem lipschitzWith : LipschitzWith G T := .of_le_add_mul G fun ξ η => by
  obtain ⟨s, x, le, rfl⟩ := hT
  grw [← sub_le_iff_le_add', ← le, Finset.sum_mul, ← Finset.sum_sub_distrib]
  gcongr with 𝔭
  have pos := 𝔭.normalizedLogNorm_pos
  grw [← mul_sub, BusemannPairing.pair_sub_pair_le_mul_dist_left, one_mul, mul_assoc]
theorem map_smul (t : ℝ≥0) (ξ) : T (t • ξ) = t * T ξ := by
  obtain ⟨s, x, -, rfl⟩ := hT
  simp [BusemannPairing.smul_left, Finset.mul_sum, mul_left_comm]
theorem exists_tendsto : ∃ (s : Finset _) (x : ℕ → _), ∀ {R ξ w}, IsDefinableApproximation R ξ w →
    Tendsto (fun k => A.lattices.pair s (w k) (x k) / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (T ξ)) := by
  obtain ⟨s, x, -, rfl⟩ := hT
  let y (k : ℕ) (𝔭) := (k.factorial : ℝ≥0) • (x 𝔭).out k
  have hy (𝔭) : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • y k 𝔭) (x 𝔭) := by
    simpa [y, NeZero.ne] using (x 𝔭).represents_out
  refine ⟨s, y, fun hw => ?_⟩
  simp only [GlobalLattices.pair, RankModule.Filtration.pow_unit, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum s fun 𝔭 _ => (hw.tendsto_pair _ (hy 𝔭)).const_mul _
end IsLocalSum
end FiltrationCone
end
end

-- New.Lift.Height.Lipschitz
section
open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset
open ValuedModule (IsDefinableFrom)
open scoped NNReal RealInnerProductSpace House
noncomputable section
namespace FiltrationCone
variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {c c' : ℝ} {Λ Λ' G : ℝ≥0}
  {T : A → ℝ} {x y ξ : A} {ι : Type} [Fintype ι] {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F}
  {ν : ι ↪ OnePoint F} (integral : ∀ v, ν v = (b v).map (algebraMap _ F))
  (off : ↑(s : F) ∉ Set.range ν)
instance : Nonempty (heightWitnesses A) := ⟨_, zero_mem_heightWitnesses⟩
variable (Λ x) in
def lipschitzHeight (T : A → ℝ := 0) : ℝ :=
  ⨅ q : heightWitnesses A, q.1.2 - T q.1.1 + Λ * dist q.1.1 x
theorem IsLocalSum.neg_le_of_mem (hT : IsLocalSum Λ T) (mem : (ξ, c) ∈ heightWitnesses A) :
    -T x ≤ c - T ξ + Λ * dist ξ x := by
  linarith [nonneg_of_mem_heightWitnesses mem, hT.lipschitzWith.le_add_mul ξ x]
theorem lipschitzHeight_nonneg : 0 ≤ (@lipschitzHeight _ _ _ _) Λ x :=
  le_ciInf fun q => by simpa using IsLocalSum.neg_le_of_mem (T := 0) inferInstance q.2
theorem lipschitzHeight_le [hT : IsLocalSum Λ T] (mem : (ξ, c) ∈ heightWitnesses A) :
    (@lipschitzHeight _ _ _ _) Λ x T ≤ c - T ξ + Λ * dist ξ x :=
  ciInf_le ⟨-T x, Set.forall_mem_range.2 fun q => hT.neg_le_of_mem q.2⟩
    (⟨_, mem⟩ : heightWitnesses A)
theorem lipschitzHeight_le_of_mem [IsLocalSum Λ T] (mem : (ξ, c) ∈ heightWitnesses A) :
    (@lipschitzHeight _ _ _ _) Λ ξ T ≤ c - T ξ := by
  simpa using lipschitzHeight_le (x := ξ) mem
theorem lipschitzHeight_zero [hT : IsLocalSum Λ T] : (@lipschitzHeight _ _ _ _) Λ (0 : A) T = 0 := by
  have zero : T 0 = 0 := by simpa using hT.map_smul 0 0
  refine le_antisymm ?_ (le_ciInf fun q => ?_)
  · simpa [zero] using lipschitzHeight_le_of_mem (T := T) zero_mem_heightWitnesses
  · simpa [zero] using hT.neg_le_of_mem (x := 0) q.2
theorem lipschitzHeight_le_add_dist [IsLocalSum Λ T] : (@lipschitzHeight _ _ _ _) Λ x T ≤ (@lipschitzHeight _ _ _ _) Λ y T + Λ * dist x y :=
  le_ciInf_add fun q => by
    grw [lipschitzHeight_le q.2, dist_triangle_right _ x y, mul_add, add_assoc]
theorem continuous_lipschitzHeight [IsLocalSum Λ T] : Continuous fun x : A => (@lipschitzHeight _ _ _ _) Λ x T :=
  (LipschitzWith.of_le_add_mul Λ fun x y =>
    lipschitzHeight_le_add_dist (x := x) (y := y) (T := T)).continuous
theorem le_mul_lipschitzHeight {t : ℝ≥0}
    (le : ∀ ξ c, (ξ, c) ∈ heightWitnesses A → c' ≤ t * (c - T ξ + Λ * dist ξ x)) :
    c' ≤ t * (@lipschitzHeight _ _ _ _) Λ x T :=
  (le_ciInf fun q => le _ _ q.2).trans_eq (Real.mul_iInf_of_nonneg t.coe_nonneg _).symm
theorem lipschitzHeight_smul [hT : IsLocalSum Λ T] (t : ℝ≥0) : (@lipschitzHeight _ _ _ _) Λ (t • x) T = t * (@lipschitzHeight _ _ _ _) Λ x T := by
  have le (t : ℝ≥0) (x : A) : (@lipschitzHeight _ _ _ _) Λ (t • x) T ≤ t * (@lipschitzHeight _ _ _ _) Λ x T :=
    le_mul_lipschitzHeight fun ξ c mem => by
      grw [lipschitzHeight_le (smul_mem_heightWitnesses mem t), dist_smul_smul, hT.map_smul]
      exact le_of_eq (by ring)
  obtain rfl | pos := eq_zero_or_pos t
  · simp [lipschitzHeight_zero]
  refine (le t x).antisymm ?_
  calc t * (@lipschitzHeight _ _ _ _) Λ x T = t * (@lipschitzHeight _ _ _ _) Λ (t⁻¹ • t • x) T := by rw [inv_smul_smul₀ pos.ne']
    _ ≤ t * (t⁻¹ * (@lipschitzHeight _ _ _ _) Λ (t • x) T) := by grw [le t⁻¹]
    _ = (@lipschitzHeight _ _ _ _) Λ (t • x) T := by simp [pos.ne']
theorem lipschitzHeight_localPerm_smul_le [IsLocalSum Λ T] {g : LocalPerm}
    (invariant : ∀ ξ, T (g • ξ) = T ξ) : (@lipschitzHeight _ _ _ _) Λ (g • x) T ≤ (@lipschitzHeight _ _ _ _) Λ x T :=
  le_ciInf fun q => by
    grw [lipschitzHeight_le (localPerm_smul_mem_heightWitnesses q.2 g), dist_smul, invariant]
theorem IsLocalSum.sub_le_lipschitzHeight (hT : IsLocalSum G T) : (@lipschitzHeight _ _ _ _) Λ x - T x ≤ (@lipschitzHeight _ _ _ _) (Λ + G) x T :=
  le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => by
    grw [lipschitzHeight_le mem]
    push_cast [Pi.zero_apply]
    linarith [hT.lipschitzWith.le_add_mul ξ x]
theorem IsLocalSum.lipschitzHeight_le_sub (hT : IsLocalSum G T) :
    (@lipschitzHeight _ _ _ _) (Λ + G) x T ≤ (@lipschitzHeight _ _ _ _) (Λ + 2 * G) x - T x :=
  le_sub_iff_add_le.2 <| le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => by
    grw [lipschitzHeight_le mem]
    push_cast [Pi.zero_apply, dist_comm ξ]
    linarith [hT.lipschitzWith.le_add_mul x ξ]
theorem lipschitzHeight_le_mul {t : ℝ≥0} (one_le : 1 ≤ t) (le : Λ' ≤ t * Λ) :
    (@lipschitzHeight _ _ _ _) Λ' x ≤ t * (@lipschitzHeight _ _ _ _) Λ x := le_mul_lipschitzHeight fun ξ c mem => by
  grw [lipschitzHeight_le mem, le]
  simpa [mul_add, mul_assoc] using
    le_mul_of_one_le_left (nonneg_of_mem_heightWitnesses mem) one_le
theorem lipschitzHeight_mono (le : Λ ≤ Λ') : (@lipschitzHeight _ _ _ _) Λ x ≤ (@lipschitzHeight _ _ _ _) Λ' x := by
  simpa using lipschitzHeight_le_mul le_rfl (by simpa)
theorem lipschitzHeight_add_le_two_mul {Λ₁ Λ₂ : ℝ≥0} (mean : (Λ₁ + Λ₂ : ℝ) = 2 * Λ) :
    (@lipschitzHeight _ _ _ _) Λ₁ x + (@lipschitzHeight _ _ _ _) Λ₂ x ≤ 2 * (@lipschitzHeight _ _ _ _) Λ x := le_mul_lipschitzHeight (t := 2) fun ξ c mem => by
  grw [lipschitzHeight_le mem, lipschitzHeight_le mem]
  push_cast
  linear_combination dist ξ x * mean
theorem IsDefinableApproximation.eventually_lt_height {R w}
    (h : IsDefinableApproximation R ξ w) (lt : c < (@lipschitzHeight _ _ _ _) Λ ξ) :
    ∀ᶠ k in hyperfilter ℕ, c < A.height (w k) / k.factorial ^ 2 := by
  by_contra! low
  exact lt.not_ge ((lipschitzHeight_le_of_mem ⟨R, w, h, low⟩).trans_eq (sub_zero c))
theorem IsDefinableApproximation.lipschitzHeight_le_sum_add [IsLocalSum Λ T] {R w}
    (h : IsDefinableApproximation R ξ w) {a : ι → ℕ → ℝ} {e : ι → ℝ} {g : ℕ → ℝ}
    (low : ∀ i, ∀ᶠ k in hyperfilter ℕ, a i k / k.factorial ^ 2 ≤ e i)
    (law : ∀ k, A.height (w k) ≤ ∑ i, a i k + g k)
    (limit : Tendsto (fun k => g k / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 c)) :
    (@lipschitzHeight _ _ _ _) Λ ξ T ≤ ∑ i, e i + c - T ξ := by
  refine le_sub_iff_add_le.2 <| le_of_forall_gt_imp_ge_of_dense fun c' lt =>
    le_sub_iff_add_le.1 (lipschitzHeight_le_of_mem ⟨R, w, h, ?_⟩)
  filter_upwards [(limit.const_add _).eventually_le_const lt, eventually_all.2 low] with k le low
  grw [law, add_div, sum_div, low, le]
theorem exists_mem_heightWitnesses_of_lt (lt : (@lipschitzHeight _ _ _ _) Λ x < c') :
    ∃ ξ c, (ξ, c) ∈ heightWitnesses A ∧ ‖ξ‖ ≤ 2 * ‖x‖ ∧ c + Λ * dist ξ x < c' := by
  obtain ⟨⟨⟨ξ, c⟩, mem⟩, witness⟩ := exists_lt_of_ciInf_lt lt
  rw [Pi.zero_apply, sub_zero] at witness
  obtain near | far := le_total (dist ξ x) (dist 0 x)
  · refine ⟨ξ, c, mem, ?_, witness⟩
    grw [norm_def, dist_triangle _ x, near, dist_comm, ← norm_def, two_mul]
  · refine ⟨0, 0, zero_mem_heightWitnesses, by simp [CatZeroCone.norm_nonneg], ?_⟩
    grw [far, nonneg_of_mem_heightWitnesses mem]
    exact witness
theorem le_sum_lipschitzHeight_add {x : ι → A}
    (le : ∀ (ξ : ι → A) (e : ι → ℝ), (∀ i, (ξ i, e i) ∈ heightWitnesses A) →
      (∀ i, ‖ξ i‖ ≤ 2 * ‖x i‖) → c ≤ ∑ i, (e i + Λ * dist (ξ i) (x i)) + c') :
    c ≤ ∑ i, (@lipschitzHeight _ _ _ _) Λ (x i) + c' := by
  have near (ε) (pos : ε > 0) : c ≤ ∑ i, ((@lipschitzHeight _ _ _ _) Λ (x i) + ε) + c' := by
    choose ξ e mem short lt using fun i =>
      exists_mem_heightWitnesses_of_lt (lt_add_of_pos_right ((@lipschitzHeight _ _ _ _) Λ (x i)) pos)
    grw [le ξ e mem short, lt]
  simpa only [add_zero] using le_apply_zero near
theorem mem_closure_heightWitnesses (le : ∀ Λ, (@lipschitzHeight _ _ _ _) Λ x ≤ c) :
    (x, c) ∈ closure (heightWitnesses A) := by
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε pos => ?_
  obtain ⟨Λ, large⟩ : ∃ Λ : ℕ, c + ε ≤ Λ * ε := by simpa using Archimedean.arch (c + ε) pos
  have lt : (@lipschitzHeight _ _ _ _) Λ x < c + ε := (le Λ).trans_lt (by simpa)
  obtain ⟨ξ, e, mem, -, witness : e + Λ * dist ξ x < c + ε⟩ := exists_mem_heightWitnesses_of_lt lt
  have nonneg : 0 ≤ e := nonneg_of_mem_heightWitnesses mem
  have near : dist ξ x < ε := lt_of_mul_lt_mul_left (by linarith) Λ.cast_nonneg
  have low : e < c + ε := witness.trans_le' (le_add_of_nonneg_right (by positivity))
  have raised : (ξ, c + ε) ∈ heightWitnesses A :=
    let ⟨R, w, approx, le⟩ := mem
    ⟨R, w, approx, le.mono fun _ => low.le.trans'⟩
  exact ⟨_, raised, max_le near.le (by simp [abs_of_pos pos])⟩
theorem tendsto_mul_add_log_div_factorial_sq (e C : ℝ) :
    Tendsto (fun k : ℕ => e * k.factorial * (C + Real.log (e * k.factorial)) / k.factorial ^ 2)
      (hyperfilter ℕ) (𝓝 0) := by
  have eq (k : ℕ) : e * k.factorial * (C + Real.log (e * k.factorial)) / k.factorial ^ 2 =
      e * ((C + Real.log (e * k.factorial)) / k.factorial) := by
    field [NeZero.ne]
  have small : (fun t => C + Real.log (e * t)) =o[atTop] id :=
    (Asymptotics.isLittleO_const_id_atTop C).add
      ((Real.isBigO_log_const_mul_log_atTop e).trans_isLittleO Real.isLittleO_log_id_atTop)
  simpa only [eq, mul_zero] using!
    (small.tendsto_div_nhds_zero.const_mul e).comp tendsto_factorial_hyperfilter
include integral in
theorem lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs [hT : IsLocalSum Λ T]
    {r : Option ι → ℝ≥0} (discs : PoleDiscs (Option.elim · (.some s) b) r) {z : ι → A} {c : ι → ℝ}
    (hz : ∀ v, (z v, c v) ∈ heightWitnesses A) :
    letI h := (hnFiltration ν z).fibre (s : F)
    (@lipschitzHeight _ _ _ _) Λ h T ≤ ∑ v : ι, (c v - T (z v) - Real.log (r v) / 2 * ‖z v‖ ^ 2) -
      Real.log (r none) / 2 * ‖h‖ ^ 2 := by
  have off : ↑(s : F) ∉ Set.range ν := fun ⟨v, eq⟩ => Option.some_ne_none v <| discs.injective <|
    Option.map_injective RingOfIntegers.coe_injective ((integral v).symm.trans eq)
  choose R w approx low using hz
  set h := (hnFiltration ν z).fibre (s : F)
  let y (k) := (harderNarasimhanFiltration ν (w · k)).fibre (s : F)
  have fibres : IsDefinableApproximation _ h y := .fibre_hnFiltration off approx
  obtain ⟨I, x, pairings⟩ := hT.exists_tendsto
  obtain ⟨C, le⟩ :=
    discs.exists_height_fibre_harderNarasimhanFiltration_le A.toAdelicModel integral off
  let term (a : ℝ) (u : ℕ → A.M.Filtration) (k) := A.lattices.pair I (u k) (x k) + a * ‖u k‖ ^ 2
  let Φ (a : ℝ) (ξ) := T ξ + a * ‖ξ‖ ^ 2
  have at_disc (a) {R ξ u} (hu : IsDefinableApproximation R ξ u) :
      Tendsto (fun k => term a u k / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 (Φ a ξ)) := by
    simpa only [term, add_div, mul_div_assoc] using
      (pairings hu).add (hu.tendsto_norm_sq.const_mul a)
  let γ (v) := Real.log (r v) / 2
  let e : ℝ := Fintype.card (Option ι) * ∑ v, (R v : ℝ)
  let g (k : ℕ) := term (-γ none) y k - ∑ v : ι, term (γ v) (w v) k +
    e * k.factorial * (C + Real.log (e * k.factorial))
  have law (k) : A.height (y k) ≤ ∑ v, A.height (w v k) + g k := by
    have bound := le (approx · |>.hasIntegerJumps k) (approx · |>.stepsIn k) I (x k)
    have range : Fintype.card (Option ι) * (∑ v, k.factorial * R v :) = e * k.factorial := by
      simp only [e, ← mul_sum]
      push_cast
      ring
    simp only [range, sum_sub_distrib] at bound
    simp only [g, term, γ, y, sum_add_distrib]
    linarith
  have limit : Tendsto (fun k => g k / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (Φ (-γ none) h - ∑ v : ι, Φ (γ v) (z v))) := by
    simpa only [g, add_div, sub_div, sum_div, add_zero] using
      ((at_disc (-γ none) fibres).sub
        (tendsto_finsetSum _ fun (v : ι) _ => at_disc (γ v) (approx v))).add
        (tendsto_mul_add_log_div_factorial_sq e C)
  calc (@lipschitzHeight _ _ _ _) Λ h T
    _ ≤ ∑ v, c v + (Φ (-γ none) h - ∑ v : ι, Φ (γ v) (z v)) - T h :=
      fibres.lipschitzHeight_le_sum_add low law limit
    _ = ∑ v : ι, (c v - T (z v) - γ v * ‖z v‖ ^ 2) - γ none * ‖h‖ ^ 2 := by
      simp only [Φ, sum_add_distrib, sum_sub_distrib]
      ring
include integral in
theorem lipschitzHeight_fibre_hnFiltration_le_of_forall_le {r : Option ι → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) r) {z : ι → A} {c : ι → ℝ}
    (hz : ∀ v M, (@lipschitzHeight _ _ _ _) M (z v) ≤ c v) :
    letI h := (hnFiltration ν z).fibre (s : F)
    (@lipschitzHeight _ _ _ _) Λ h ≤ ∑ v : ι, (c v - Real.log (r v) / 2 * ‖z v‖ ^ 2) - Real.log (r none) / 2 * ‖h‖ ^ 2 := by
  let Φ (q : ι → A × ℝ) := (hnFiltration ν (q · |>.1)).fibre (s : F)
  let f (q) := ∑ v : ι, ((q v).2 - Real.log (r v) / 2 * dist (q v).1 0 ^ 2) -
    Real.log (r none) / 2 * dist (Φ q) 0 ^ 2
  have witnesses (q) (hq : q ∈ Set.univ.pi fun _ => heightWitnesses A) : (@lipschitzHeight _ _ _ _) Λ (Φ q) ≤ f q := by
    simpa [f, norm_def] using lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (T := 0)
      integral discs (hq · trivial)
  have hz' : Continuous fun q : ι → A × ℝ => fun i => (q i).1 :=
    continuous_pi fun i => (continuous_apply i).fst
  have hΦ : Continuous Φ :=
    (ParabolicBundle.LimitBundleFiltration.continuous_fibre (K := F) (X := A) (s := ↑(s : F))).comp
      ((ParabolicBundle.continuous_hnFiltration ν).comp hz')
  exact le_on_closure witnesses (continuous_lipschitzHeight.comp hΦ).continuousOn
    (Continuous.continuousOn (by unfold f; fun_prop)) (x := fun v => (z v, c v))
    (mem_closure_pi.2 fun v _ => mem_closure_heightWitnesses (hz v))
include integral off in
theorem lipschitzHeight_fibre_hnFiltration_le {N : ℝ≥0} (one_le : 1 ≤ N)
    (le : ∀ v : Option ι, ‖(v.elim (.some s) b).elim 0 id‖₊ ≤ N) {z : ι → A} {n r : ℝ}
    (few : Fintype.card ι ≤ n) (total : ∑ v, ‖z v‖ ≤ r) :
    (@lipschitzHeight _ _ _ _) Λ ((hnFiltration ν z).fibre (s : F)) ≤
      ∑ v, (@lipschitzHeight _ _ _ _) Λ (z v) + 4 * (n + 1) ^ 2 * Real.log (2 * N) * r ^ 2 := by
  have injective : Function.Injective (Option.elim · (.some s) b) := by
    refine .of_comp (f := OnePoint.map (algebraMap _ F)) (Option.injective_iff.2 ?_)
    simpa [Function.comp_def, ← integral] using And.intro ν.injective off
  obtain ⟨discs⟩ := PoleDiscs.nonempty_of_injective injective one_le le
  set σ := (2 * N) ^ Fintype.card (Option ι) ^ 2
  have log_nonneg : 0 ≤ Real.log (2 * N) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two one_le)
  have log_le : Real.log σ ≤ (n + 1) ^ 2 * Real.log (2 * N) := by
    grw [← few]
    simp [σ]
  refine le_sum_lipschitzHeight_add fun ξ c mem short => ?_
  set h := (hnFiltration ν ξ).fibre (s : F)
  have law : (@lipschitzHeight _ _ _ _) Λ h ≤ ∑ v, c v + Real.log σ / 2 * (∑ v, ‖ξ v‖ ^ 2 + ‖h‖ ^ 2) := by
    simpa [sum_add_distrib, add_assoc, neg_div, mul_add, mul_sum] using
      lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (T := 0) integral discs mem
  have fibre_le : ‖h‖ ≤ ∑ v, ‖ξ v‖ := norm_fibre_hnFiltration_le ..
  have bounded : ∑ v, ‖ξ v‖ ≤ 2 * r := by grw [short, ← mul_sum, total]
  have norms : ∑ v, ‖ξ v‖ ^ 2 + ‖h‖ ^ 2 ≤ 2 * (2 * r) ^ 2 := by
    grw [sum_sq_le_sq_sum_of_nonneg fun _ _ => CatZeroCone.norm_nonneg _, fibre_le, ← two_mul,
      bounded]
    · exact (CatZeroCone.norm_nonneg h).trans fibre_le
    · exact CatZeroCone.norm_nonneg h
  calc (@lipschitzHeight _ _ _ _) Λ ((hnFiltration ν z).fibre (s : F))
    _ ≤ (@lipschitzHeight _ _ _ _) Λ h + Λ * ∑ v, dist (ξ v) (z v) := by
      grw [lipschitzHeight_le_add_dist (y := h), dist_comm, dist_fibre_hnFiltration_le]
    _ ≤ ∑ v, c v + (n + 1) ^ 2 * Real.log (2 * N) / 2 * (2 * (2 * r) ^ 2) +
        Λ * ∑ v, dist (ξ v) (z v) := by grw [law, log_le, norms]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum]
      ring
theorem lipschitzHeight_coneAdd_le [hT : IsLocalSum Λ T] : (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd x y)) T ≤ (@lipschitzHeight _ _ _ _) Λ x T + (@lipschitzHeight _ _ _ _) Λ y T := by
  refine le_ciInf_add_ciInf fun ⟨⟨ξ, c⟩, hξ⟩ ⟨⟨η, c'⟩, hη⟩ => ?_
  suffices (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd ξ η)) T ≤ c - T ξ + (c' - T η) by
    grw [lipschitzHeight_le_add_dist (y := (ConeAdd.coneAdd ξ η)), this, dist_comm, dist_coneAdd_coneAdd_le]
    linarith
  obtain ⟨r, ⟨discs⟩⟩ :
      ∃ r, Nonempty (PoleDiscs (K := F) (Option.elim · (.some 1) ![.some 0, .infty]) r) :=
    ⟨_, PoleDiscs.nonempty_of_injective (by simp [Function.Injective, Option.forall]) le_rfl
      (by simp [Option.forall, house])⟩
  let E := Real.log (r (some 0)) * ‖ξ‖ ^ 2 + Real.log (r (some 1)) * ‖η‖ ^ 2 +
    Real.log (r none) * ‖(ConeAdd.coneAdd ξ η)‖ ^ 2
  have pencil (t : ℝ≥0) :
      t * (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd ξ η)) T ≤ t * (c - T ξ + (c' - T η)) - E / 2 * t ^ 2 := by
    have law := lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (Λ := Λ) (T := T)
      (ν := ⟨![.some 0, .infty], by simp⟩) (by simp) discs (z := ![t • ξ, t • η])
      (c := ![t * c, t * c']) (by simp [smul_mem_heightWitnesses, hξ, hη])
    simp [hnFiltration_fin_two, ← smul_coneAdd, lipschitzHeight_smul, hT.map_smul,
      CatZeroCone.norm_smul] at law
    linear_combination law
  have divided (t) (pos : t > 0) : (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd ξ η)) T ≤ c - T ξ + (c' - T η) - E / 2 * t := by
    lift t to ℝ≥0 using pos.le
    exact le_of_mul_le_mul_left (by linear_combination pencil t) pos
  simpa using le_apply_zero divided
theorem lipschitzHeight_coneSum_le [IsLocalSum Λ T] {κ : Type} (I : Finset κ) (z : κ → A) :
    (@lipschitzHeight _ _ _ _) Λ (coneSum I z) T ≤ ∑ i ∈ I, (@lipschitzHeight _ _ _ _) Λ (z i) T :=
  coneSum_induction_on (P := fun t u => (@lipschitzHeight _ _ _ _) Λ u T ≤ ∑ i ∈ t, (@lipschitzHeight _ _ _ _) Λ (z i) T) _ lipschitzHeight_zero.le
    fun _ _ _ _ _ ih => by grw [lipschitzHeight_coneAdd_le, ih, sum_cons]
theorem IsLocalSum.lipschitzHeight_coneAdd_sub_le (hT : IsLocalSum G T) :
    (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd x y)) - T ((ConeAdd.coneAdd x y)) ≤ (@lipschitzHeight _ _ _ _) (Λ + 2 * G) x - T x + ((@lipschitzHeight _ _ _ _) (Λ + 2 * G) y - T y) := by
  grw [hT.sub_le_lipschitzHeight, lipschitzHeight_coneAdd_le, hT.lipschitzHeight_le_sub,
    hT.lipschitzHeight_le_sub]
theorem lipschitzHeight_condProj_le [IsLocalSum Λ T] {Z : SampleSpace → α} (y : A)
    (invariant : ∀ g : LocalPerm, g • Z = Z → ∀ ξ, T (g • ξ) = T ξ := by simp) :
    (@lipschitzHeight _ _ _ _) Λ (condProj Z y) T ≤ (@lipschitzHeight _ _ _ _) Λ y T := by
  have convex : IsConvex {ζ | (@lipschitzHeight _ _ _ _) Λ ζ T ≤ (@lipschitzHeight _ _ _ _) Λ y T} :=
    fun ζ (hζ : (@lipschitzHeight _ _ _ _) Λ ζ T ≤ _) ζ' (hζ' : (@lipschitzHeight _ _ _ _) Λ ζ' T ≤ _) a b hab =>
      calc (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd (a • ζ) (b • ζ'))) T
        _ ≤ a * (@lipschitzHeight _ _ _ _) Λ y T + b * (@lipschitzHeight _ _ _ _) Λ y T := by
          grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, lipschitzHeight_smul, hζ, hζ']
        _ = (@lipschitzHeight _ _ _ _) Λ y T := by rw [← add_mul, ← NNReal.coe_add, hab, NNReal.coe_one, one_mul]
  exact condProj_mem convex (isClosed_le continuous_lipschitzHeight continuous_const)
    (fun g hg ζ hζ => (lipschitzHeight_localPerm_smul_le (invariant g hg)).trans hζ)
    (le_refl ((@lipschitzHeight _ _ _ _) Λ y T))
theorem lipschitzHeight_inf_add_sup_le_of_mem [hT : IsLocalSum G T] {η : A}
    (hξ : (ξ, c) ∈ heightWitnesses A) (hη : (η, c') ∈ heightWitnesses A) :
    (@lipschitzHeight _ _ _ _) Λ (ξ ⊓ η) + (@lipschitzHeight _ _ _ _) Λ' (ξ ⊔ η) + submodularGap T ξ η ≤ c + c' := by
  obtain ⟨R₁, w, hw, low⟩ := hξ
  obtain ⟨R₂, w', hw', low'⟩ := hη
  obtain ⟨R, le, le'⟩ := exists_ge_ge R₁ R₂
  replace hw := hw.mono le
  replace hw' := hw'.mono le'
  obtain ⟨s, x, pairings⟩ := hT.exists_tendsto
  let ht (k : ℕ) (u : A.M.Filtration) := A.height u / k.factorial ^ 2
  let gap (k) := submodularGap (A.lattices.pair s · (x k)) (w k) (w' k) / k.factorial ^ 2
  have law (k) : ht k (w k ⊔ w' k) + ht k (w k ⊓ w' k) + gap k ≤
      ht k (w k) + ht k (w' k) + 2 * R / k.factorial := by
    simp only [ht, gap, ← add_div]
    grw [A.height_sup_add_height_inf_le (hw.hasIntegerJumps k) (hw'.hasIntegerJumps k)
      (hw.stepsIn k) (hw'.stepsIn k)]
    simp [field]
  have gaps : Tendsto gap (hyperfilter ℕ) (𝓝 (submodularGap T ξ η)) := by
    simpa only [← add_div, ← sub_div] using! (((pairings hw).add (pairings hw')).sub
      (pairings (hw.sup hw'))).sub (pairings (hw.inf hw'))
  have error : Tendsto (fun k : ℕ => (2 * R / k.factorial : ℝ)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_factorial_hyperfilter.const_div_atTop _
  refine le_sub_iff_add_le.1 (add_le_of_forall_lt fun a lt a' lt' => ?_)
  have almost_all : ∀ᶠ k in hyperfilter ℕ,
      a + a' + gap k ≤ c + c' + 2 * R / k.factorial := by
    filter_upwards [(hw.inf hw').eventually_lt_height lt, (hw.sup hw').eventually_lt_height lt',
      low, low'] with k meet join low low'
    linarith [law k]
  have limit : a + a' + submodularGap T ξ η ≤ c + c' + 0 :=
    le_of_tendsto_of_tendsto (gaps.const_add _) (error.const_add _) almost_all
  linarith
variable (Λ Λ' G T) in
theorem lipschitzHeight_inf_add_sup_le [hT : IsLocalSum G T] :
    (@lipschitzHeight _ _ _ _) Λ (x ⊓ y) + (@lipschitzHeight _ _ _ _) Λ' (x ⊔ y) + submodularGap T x y ≤
      (@lipschitzHeight _ _ _ _) (Λ + Λ' + 3 * G) x + (@lipschitzHeight _ _ _ _) (Λ + Λ' + 3 * G) y := by
  refine le_ciInf_add_ciInf fun ⟨⟨ξ, c⟩, hξ⟩ ⟨⟨η, c'⟩, hη⟩ => ?_
  let D := dist ξ x + dist η y
  have meet : dist (ξ ⊓ η) (x ⊓ y) ≤ D := IsSortingLattice.dist_inf_le ..
  have join : dist (ξ ⊔ η) (x ⊔ y) ≤ D := IsSortingLattice.dist_sup_le ..
  have gain : submodularGap T x y ≤ submodularGap T ξ η + 3 * G * D := by
    have le := hT.lipschitzWith.le_add_mul
    unfold submodularGap
    grw [le x ξ, le y η, le (ξ ⊔ η) (x ⊔ y), le (ξ ⊓ η) (x ⊓ y), meet, join]
    simp only [dist_comm x, dist_comm y]
    linarith
  grw [lipschitzHeight_le_add_dist (y := ξ ⊓ η), lipschitzHeight_le_add_dist (Λ := Λ') (y := ξ ⊔ η),
    dist_comm (x ⊓ y), dist_comm (x ⊔ y), meet, join, gain]
  push_cast [Pi.zero_apply]
  linarith [lipschitzHeight_inf_add_sup_le_of_mem (hT := hT) (Λ := Λ) (Λ' := Λ') hξ hη]
theorem lipschitzHeight_inf_le : (@lipschitzHeight _ _ _ _) Λ (x ⊓ y) ≤ (@lipschitzHeight _ _ _ _) Λ x + (@lipschitzHeight _ _ _ _) Λ y :=
  (le_add_of_nonneg_right lipschitzHeight_nonneg).trans <| by
    simpa [submodularGap] using lipschitzHeight_inf_add_sup_le Λ 0 0 0
theorem lipschitzHeight_sup_le : (@lipschitzHeight _ _ _ _) Λ (x ⊔ y) ≤ (@lipschitzHeight _ _ _ _) Λ x + (@lipschitzHeight _ _ _ _) Λ y :=
  (le_add_of_nonneg_left lipschitzHeight_nonneg).trans <| by
    simpa [submodularGap] using lipschitzHeight_inf_add_sup_le 0 Λ 0 0
theorem lipschitzHeight_ofConst {y : A.M.Filtration}
    (steps : y.StepsIn {U | IsDefinableFrom A.steps U}) : (@lipschitzHeight _ _ _ _) Λ (ofConst _ y) = 0 := by
  refine Set.EqOn.closure ?_
    (continuous_lipschitzHeight.comp isConeEmbedding_ofConst.isometry.continuous) continuous_zero
    (steps.mem_closure .top .bot)
  intro y ⟨finite, steps, R, bounded⟩
  let w k := (Nat.factorial k : ℝ≥0) • y
  have heights : Tendsto (fun k => A.height (w k) / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 0) := by
    simpa [w, A.height_smul, sq, mul_div_mul_left, NeZero.ne] using
      tendsto_factorial_hyperfilter.const_div_atTop _
  have witness ε (pos : 0 < ε) : (ofConst _ y, ε) ∈ heightWitnesses A :=
    mem_heightWitnesses_of_represents (y := w) (by simpa [w, NeZero.ne] using .const y)
      (fun _ => finite.smul _) (fun _ => bounded.smul _) (fun _ => steps.smul .top .bot _)
      (heights.eventually_le_const pos)
  exact lipschitzHeight_nonneg.antisymm' <| le_of_forall_gt_imp_ge_of_dense fun ε pos =>
    (lipschitzHeight_le_of_mem (witness ε pos)).trans_eq (sub_zero ε)
theorem lipschitzHeight_shift_le (c : ℝ) : (@lipschitzHeight _ _ _ _) Λ (x.shift c) ≤ (@lipschitzHeight _ _ _ _) Λ x :=
  lipschitzHeight_coneAdd_le.trans_eq <| add_eq_left.2 <|
    lipschitzHeight_ofConst (.shift (by exact RealFiltration.stepsIn_zero .top .bot) c)
theorem lipschitzHeight_point (u : PartitionProfile) : (@lipschitzHeight _ _ _ _) Λ (EntropyCone.point A u) = 0 :=
  lipschitzHeight_ofConst fun a => .of_mem ⟨(u, a), rfl⟩
theorem lipschitzHeight_info (Z : SampleSpace → α) : (@lipschitzHeight _ _ _ _) Λ (info A Z) = 0 :=
  lipschitzHeight_nonneg.antisymm' <|
    (lipschitzHeight_condProj_le _).trans_eq (lipschitzHeight_point _)
theorem lipschitzHeight_oppositeInfo (Z : SampleSpace → α) : (@lipschitzHeight _ _ _ _) Λ (oppositeInfo A Z) = 0 :=
  lipschitzHeight_point _
theorem lipschitzHeight_le_coneAdd_smul_info {E : SampleSpace → α} [IsCentered x] (hE : Uniform E)
    (hx : DependsOnVar x E) (θ : ℝ≥0) : (@lipschitzHeight _ _ _ _) Λ x ≤ (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd x (θ • info A E))) := by
  calc (@lipschitzHeight _ _ _ _) Λ x = (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd (ConeAdd.coneAdd x (θ • info A E)) (θ • oppositeInfo A E))) := by
        rw [hE.coneAdd_smul_info_coneAdd_smul_oppositeInfo hx]
    _ ≤ (@lipschitzHeight _ _ _ _) Λ ((ConeAdd.coneAdd x (θ • info A E))) := by
        grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, lipschitzHeight_oppositeInfo]
        simp
end FiltrationCone
end
end
