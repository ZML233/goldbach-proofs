import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M054

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- New.ModP.SpectralMeasure.Laws
section
open Function Discrete CatZeroCone MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace ModP.Indicator
noncomputable section
namespace ModP
namespace SpectralMeasure
open DigitProfile CenteredFamily IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0}
  (S : SpectralMeasure W 𝔥) {k n : ℕ} {a c : DigitProfile} {E : SampleSpace → ZMod (p ^ n)}
  {ϱ θ : ℝ≥0}
theorem filtration_leAlong_pow_mul (h : ∀ i, i + k < n → a (i + k) ≤ c i) :
    ((S.filtration n) a).LeAlong ((p : ZMod (p ^ n)) ^ k * ·) ((S.filtration n) c) := by
  refine (leAlong_of_step (g := (nsmulAddMonoidHom (p ^ k))) fun θ _ => ?_).congr (by simp)
  simp only [step_filtration, le_digitPart_iff]
  intro i
  rw [Indicator.restrict_nsmul_restrict_nsmul, ← pow_add, add_comm]
  obtain lt | ge := lt_or_ge (i + k) n
  · exact S.restrict_digitPart_le (Profile.superlevel_mono (h i lt) le_rfl)
  · exact (Indicator.restrict_pow_eq_bot ge).trans_le bot_le
theorem filtration_mono (h : ∀ i < n, a i ≤ c i) : (S.filtration n) a ≤ (S.filtration n) c :=
  (S.filtration_leAlong_pow_mul (k := 0) h).congr (by simp)
theorem step_filtration_onAllDigits (γ : Profile) :
    ((S.filtration n) (onAllDigits γ)).step θ = S.part n (γ.superlevel θ) := by
  rw [step_filtration]
  exact (S.digitPart_le_part le_rfl).antisymm
    (S.le_digitPart_iff.2 fun _ => Indicator.restrict_nsmul_le _)
theorem filtration_one : (S.filtration n) 1 = 1 := by
  refine eq_of_step fun θ _ => (S.step_filtration_onAllDigits 1).trans ?_
  show S.part n (Profile.superlevel 1 θ) = step 1 θ
  obtain le | lt := le_or_gt θ 1
  · calc _ = ⊤ := by rw [Profile.superlevel_eq_top fun _ => le, map_top]
      _ = _ := (le_step_iff.2 (by
        rw [Indicator.family_top]
        simpa only [one_smul] using CenteredFamily.smul_mono le
          (show (1 : CenteredFamily W.M.Filtration (ZMod (p ^ n))) ≤ 1 from le_self))).antisymm le_top
  · calc _ = ⊥ := by rw [Profile.superlevel_eq_bot fun _ => lt, map_bot]
      _ = _ := (step_eq_bot (by rw [one_smul]; exact le_self) lt).symm
theorem filtration_onLowDigits_le (γ : Profile) : (S.filtration n) (onLowDigits k γ) ≤ (S.filtration n) (onAllDigits γ) :=
  S.filtration_mono fun i _ => onLowDigits_le_onAllDigits _ k i
theorem filtration_onLowDigits_self (γ : Profile) : (S.filtration n) (onLowDigits n γ) = (S.filtration n) (onAllDigits γ) :=
  eq_of_le_of_ge (S.filtration_onLowDigits_le γ) (S.filtration_mono (by simp +contextual))
theorem kernel_pow {γ : Profile} (eq : ∀ i < k, a i = γ) :
    ((S.filtration n) a).kernel ((nsmulAddMonoidHom (p ^ k))) = (S.filtration n) (onLowDigits k γ) := by
  refine eq_of_step fun θ pos => eq_of_forall_le_iff fun e => ?_
  have agree (zero : (ModP.Indicator.restrict e (nsmulAddMonoidHom (p ^ k))) = ⊥) : e ≤ ((S.filtration n) a).step θ ↔ e ≤ ((S.filtration n) (onLowDigits k γ)).step θ := by
    simp only [step_filtration, S.le_digitPart_iff_of_killed zero]
    exact forall₂_congr fun i lt => by simp [eq, lt]
  have killed (le : e ≤ ((S.filtration n) (onLowDigits k γ)).step θ) : (ModP.Indicator.restrict e (nsmulAddMonoidHom (p ^ k))) = ⊥ := by
    have none : Profile.superlevel 0 θ = ⊥ := Profile.superlevel_eq_bot fun _ => pos
    rw [step_filtration, le_digitPart_iff] at le
    simpa [none] using le k
  rw [step_kernel pos, Indicator.le_kernel_iff]
  exact (and_congr_left agree).trans (and_iff_left_of_imp killed)
theorem step_filtration_onLowDigits (γ : Profile) (pos : 0 < θ) :
    ((S.filtration n) (onLowDigits k γ)).step θ = (S.part n (γ.superlevel θ)).kernel ((nsmulAddMonoidHom (p ^ k))) := by
  rw [← step_filtration_onAllDigits, ← step_kernel pos, S.kernel_pow fun _ _ => rfl]
theorem filtration_onLowDigits_apply (hk : k ≤ n) (γ : Profile) (hE : Uniform E) :
    (S.filtration n) (onLowDigits k γ) E = S.filtration k (onAllDigits γ) (ZMod.cast ∘ E) := by
  have pullback : (S.filtration n) (onLowDigits k γ) =
      (S.filtration k (onAllDigits γ)).comap _ (isBalanced_reduction hk) :=
        eq_of_step fun θ pos => by
    rw [S.step_filtration_onLowDigits γ pos, ← restrict_eq_comap, step_restrict pos,
      step_filtration_onAllDigits, S.kernel_part hk]
  rw [pullback]
  exact comap_apply _ _ _ hE
theorem restrict_filtration_onLowDigits {j : ℕ} (le : j + k ≤ n) (γ : Profile) :
    ((S.filtration n) (onLowDigits (j + k) γ)).restrict ((nsmulAddMonoidHom (p ^ j))) = (S.filtration n) (onLowDigits k γ) :=
  eq_of_step fun θ pos => by
    simp only [step_restrict pos, S.step_filtration_onLowDigits γ pos, S.restrict_part_pow le]
theorem filtration_add_mul_coneAdd (γ : Profile) {V} (hEV : Uniform (pair E V)) (z) :
    (ConeAdd.coneAdd ((S.filtration n) (onLowDigits k γ) (fun ω => E ω + z * V ω)) ((S.filtration n) (onAllDigits γ) V)) =
      (ConeAdd.coneAdd ((S.filtration n) (onLowDigits k γ) E) ((S.filtration n) (onAllDigits γ) V)) :=
  (leAlong_const_mul_of_le (S.filtration_onLowDigits_le γ) z).eq hEV
theorem leastSaturating_filtration_leAlong {γ : Profile}
    (full : ∀ μ, γ μ = 0 ∨ (γ μ : ℝ) = 𝔥 * μ) :
    ((S.filtration n) (onAllDigits γ)).leastSaturating.LeAlong (AddMonoidHom.mulLeft ((p : ZMod (p ^ n)) ^ (n - 1))) ((S.filtration n) (onAllDigits γ)) := by
  let U : {U // MeasurableSet U} := ⟨_, measurableSet_support γ.measurable⟩
  let Y := (S.part n U).kernel ((nsmulAddMonoidHom (p ^ 1)))
  let c := (S.filtration n) (onLowDigits 1 γ)
  have killed : (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) = ⊥ := by simp [Y]
  have least : Y.family.leastSaturating = c := eq_of_step fun θ pos => by
    have sets : ⟨{μ | θ ≤ 𝔥 * μ}, by measurability⟩ ⊓ U = γ.superlevel θ := by
      ext μ
      suffices θ ≤ 𝔥 * μ ∧ γ μ ≠ 0 ↔ θ ≤ γ μ by simpa [U, Profile.superlevel]
      obtain zero | value := full μ
      · simp [zero, pos.ne']
      · simpa [← value] using fun le => (pos.trans_le le).ne'
    rw [S.step_leastSaturating pos killed, S.step_filtration_onLowDigits γ pos, ← inf_assoc,
      ← map_inf, sets]
  have idem : c.leastSaturating = c :=
    least ▸ leastSaturating_idem (congrArg Indicator.family killed)
  have below : ((S.filtration n) (onAllDigits γ)).LeAlong (AddMonoidHom.mulLeft ((p : ZMod (p ^ n)) ^ (n - 1))) c :=
    S.filtration_leAlong_pow_mul fun i lt => by simp [show i < 1 by omega]
  have rounded : ((S.filtration n) (onAllDigits γ)).leastSaturating.LeAlong (AddMonoidHom.mulLeft ((p : ZMod (p ^ n)) ^ (n - 1))) c :=
    idem ▸ below.leastSaturating
  exact rounded.trans (S.filtration_onLowDigits_le γ)
variable (n) in
theorem inner_filtration (a b : DigitProfile) :
    ⟪(S.filtration n) a, (S.filtration n) b⟫ = ∑ i ∈ .range n, ∫ μ, (a i μ * b i μ : ℝ) ∂periodMeasure p 𝔥 := by
  rw [inner_eq_integral, ← Profile.integral_integral_sum_superlevel]
  congr! 4 with t t'
  rw [step_filtration, step_filtration, ← digitPart_inf]
  exact S.val_digitPart n (.inf (a.antitone_superlevel _) (b.antitone_superlevel _))
theorem inner_filtration_add (a b c : DigitProfile) :
    ⟪(S.filtration n) a, (S.filtration n) (b + c)⟫ = ⟪(S.filtration n) a, (S.filtration n) b⟫ + ⟪(S.filtration n) a, (S.filtration n) c⟫ := by
  simp [inner_filtration, mul_add, integral_add, Profile.integrable_mul, Finset.sum_add_distrib]
theorem filtration_add : (S.filtration n) (a + c) = (ConeAdd.coneAdd ((S.filtration n) a) ((S.filtration n) c)) := by
  apply eq_coneAdd_of_inner_eq_add <;> apply inner_filtration_add
theorem filtration_smul : (S.filtration n) (ϱ • a) = ϱ • (S.filtration n) a := by
  have inner_eq (c) : ⟪(S.filtration n) (ϱ • a), (S.filtration n) c⟫ = ϱ * ⟪(S.filtration n) a, (S.filtration n) c⟫ := by
    simp [inner_filtration, mul_assoc, integral_const_mul, Finset.mul_sum]
  apply eq_of_inner_self_le <;> simp only [CatZeroCone.inner_smul_left,
    CatZeroCone.inner_smul_right, inner_comm ((S.filtration n) a), inner_eq, le_refl]
theorem filtration_zero : (S.filtration n) 0 = 0 := by
  simpa using S.filtration_smul (ϱ := 0) (a := 0)
theorem inner_filtration_onLowDigits {j : ℕ} (le : k ≤ j) (hk : k ≤ n) (γ : Profile) :
    ⟪(S.filtration n) (onLowDigits j γ), (S.filtration n) (onLowDigits k γ)⟫ = k * ‖S.filtration 1 (onAllDigits γ)‖ ^ 2 := by
  rw [inner_filtration, ← Finset.sum_subset (Finset.range_mono hk) (by simp +contextual [not_lt.2])]
  simp +contextual [Finset.mem_range.1, le.trans_lt', ← inner_self, inner_filtration]
end SpectralMeasure
end ModP
end
end

-- New.ModP.SpectralMeasure.Vector
section
open Function Discrete CatZeroCone Matrix
open scoped NNReal RealInnerProductSpace
noncomputable section
open Classical in
@[simp] def DependsOnHeavier {R σ τ ω : Type} [CommRing R] [Fintype σ] [LE ω]
    (g : (σ → R) →ₗ[R] τ → R) (d : τ → ω) (a : σ → ω) : Prop :=
  ∀ i j, g.toMatrix' i j ≠ 0 → d i ≤ a j
section
namespace ModP.SpectralMeasure
end ModP.SpectralMeasure
open ModP ModP.SpectralMeasure
open DigitProfile CenteredFamily IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0}
  (S : SpectralMeasure W 𝔥) {n : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {A A' : σ → DigitProfile}
  {E : SampleSpace → σ → ZMod (p ^ n)} {ϱ : ℝ≥0}
theorem ModP.SpectralMeasure.inner_piFiltration (A A' : σ → DigitProfile) : ⟪S.piFiltration n A, S.piFiltration n A'⟫ =
    ∑ α, ⟪S.filtration n (A α), S.filtration n (A' α)⟫ := by
  have hE := uniform_uniformVariable (σ → ZMod (p ^ n))
  rw [← inner_coneSum_apply hE, ← S.piFiltration_eq_coneSum _ _ hE,
    ← S.piFiltration_eq_coneSum _ _ hE, inner_apply]
theorem ModP.SpectralMeasure.inner_piFiltration_add (B A A' : σ → DigitProfile) :
    ⟪S.piFiltration n B, S.piFiltration n (A + A')⟫ =
      ⟪S.piFiltration n B, S.piFiltration n A⟫ + ⟪S.piFiltration n B, S.piFiltration n A'⟫ := by
  simp [inner_piFiltration, inner_filtration_add, Finset.sum_add_distrib]
theorem ModP.SpectralMeasure.piFiltration_add (A A' : σ → DigitProfile) :
    S.piFiltration n (A + A') = (ConeAdd.coneAdd (S.piFiltration n A) (S.piFiltration n A')) := by
  apply eq_coneAdd_of_inner_eq_add <;> apply inner_piFiltration_add
theorem ModP.SpectralMeasure.piFiltration_smul (t : ℝ≥0) (A : σ → DigitProfile) :
    S.piFiltration n (t • A) = t • S.piFiltration n A := by
  simp [piFiltration, filtration_smul, map_coneSum _ (smul_coneAdd t)]
theorem ModP.SpectralMeasure.piFiltration_zero : S.piFiltration (σ := σ) n 0 = 0 := by
  simpa using S.piFiltration_smul (σ := σ) 0 0
variable (E) in
theorem ModP.SpectralMeasure.isFlat_range_piFiltration : IsFlat (Set.range (S.piFiltration n · E)) :=
  isFlat_range ⟨0, by simp [piFiltration_zero]⟩ (· + ·) fun _ _ _ => by
    simp only [inner_apply, inner_piFiltration_add]
theorem ModP.SpectralMeasure.piFiltration_one_eq : S.piFiltration (σ := σ) n 1 = 1 := CenteredFamily.ext fun E hE => by
  simp [S.piFiltration_eq_coneSum _ _ hE, filtration_one, hE, hE.apply, info_tuple hE]
theorem ModP.SpectralMeasure.piFiltration_eq_filtration (α : σ) (zero : ∀ β ≠ α, A β = 0) (hE : Uniform E) :
    S.piFiltration n A E = S.filtration n (A α) (E · α) := by
  rw [S.piFiltration_eq_coneSum _ _ hE, coneSum_eq_single (Finset.mem_univ α)]
  simp +contextual [zero, filtration_zero]
section Join
variable {S} {Θ : Type} [Finite Θ] [Nonempty Θ] {y : CenteredFamily W.M.Filtration Θ}
theorem ModP.CenteredFamily.LeAlong.piFiltration {Γ : Type} [Finite Γ] [AddCommGroup Γ]
    {z : CenteredFamily W.M.Filtration Γ} {f : ZMod (p ^ n) → Γ} {α : σ}
    (h : LeAlong f z (S.filtration n (A α))) :
    LeAlong (fun v => f (v α)) z (S.piFiltration n A) := by
  classical
  rw [← coneSum_single α z]
  refine .coneSum_coneSum _ fun β => ?_
  obtain rfl | ne := eq_or_ne β α
  · simpa using! h.comap_right (isBalanced_eval β)
  · simpa [ne] using .zero_left
theorem ModP.CenteredFamily.LeAlong.single_piFiltration [DecidableEq σ]
    {g : Θ → ZMod (p ^ n)} {α : σ} (h : LeAlong g (S.filtration n (A α)) y) :
    LeAlong (fun d => Pi.single α (g d)) (S.piFiltration n A) y := by
  rw [← coneSum_single α y]
  refine .coneSum_coneSum _ fun β => ?_
  refine .comap_left ?_ (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) β) _ rfl
  obtain rfl | ne := eq_or_ne β α
  · simpa [comp_def] using h
  · exact LeAlong.zero.congr (by simp [ne])
theorem ModP.SpectralMeasure.piFiltration_leAlong_iff {f : Θ → σ → ZMod (p ^ n)} :
    LeAlong f (S.piFiltration n A) y ↔ ∀ α, LeAlong (f · α) (S.filtration n (A α)) y := by
  constructor
  · intro h α
    have hproj := LeAlong.piFiltration (S := S) (A := A) (n := n)
      (α := α) (f := id) le_self
    exact LeAlong.trans (g := Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)
      (x := S.filtration n (A α)) (y := S.piFiltration n A) (z := y) (f := f) hproj h
  intro h
  classical
  exact .congr (.sum fun α => (h α).single_piFiltration) (by simp [Finset.univ_sum_single])
theorem ModP.CenteredFamily.LeAlong.piFiltration_of_forall_eq {f : Θ → σ → ZMod (p ^ n)}
    {g : Θ → τ → ZMod (p ^ n)} {B : τ → DigitProfile} (h : LeAlong f (S.piFiltration n A) y)
    (among : ∀ t, B t ≠ 0 → ∃ s, B t = A s ∧ ∀ d, f d s = g d t) :
    LeAlong g (S.piFiltration n B) y := by
  refine piFiltration_leAlong_iff.2 fun t => ?_
  by_cases zero : B t = 0
  · simpa [zero, filtration_zero] using .zero_left
  · obtain ⟨s, weight, entry⟩ := among t zero
    exact weight ▸ (piFiltration_leAlong_iff.1 h s).congr entry
end Join
theorem ModP.SpectralMeasure.piFiltration_mono (h : A ≤ A') : S.piFiltration n A ≤ S.piFiltration n A' :=
  piFiltration_leAlong_iff.2 fun α =>
    LeAlong.piFiltration (f := id) (S.filtration_mono fun i _ => h α i)
theorem ModP.SpectralMeasure.piFiltration_le_smul_one (h : A ≤ ϱ • 1) : S.piFiltration n A ≤ ϱ • 1 := by
  simpa only [piFiltration_smul, piFiltration_one_eq] using S.piFiltration_mono (n := n) h
instance ModP.SpectralMeasure.isSelfAbsorbing_piFiltration (A : σ → DigitProfile) :
    (S.piFiltration n A).IsSelfAbsorbing :=
  ⟨S.piFiltration_mono le_rfl, (exists_le_smul_one A).imp fun _ => S.piFiltration_le_smul_one⟩
variable {S} in
theorem ModP.SpectralMeasure.piFiltration_leAlong {A' : τ → DigitProfile}
    (T : (σ → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] τ → ZMod (p ^ n))
    (le : DependsOnHeavier T A' A) :
    (S.piFiltration n A').LeAlong T (S.piFiltration n A) := by
  classical
  refine piFiltration_leAlong_iff.2 fun t =>
    .congr (.sum (f := fun s v => T.toMatrix' t s * v s) fun s => ?_) fun v => ?_
  · by_cases zero : T.toMatrix' t s = 0
    · simpa only [zero, zero_mul] using! LeAlong.zero
    · exact (leAlong_const_mul_of_le (S.filtration_mono fun i _ => le t s zero i) _).piFiltration
  · rw [← LinearMap.toMatrix'_mulVec, Finset.sum_apply, mulVec, dotProduct]
theorem ModP.SpectralMeasure.piFiltration_comp_comap (i : τ ↪ σ) (zero : ∀ s ∉ Set.range i, A s = 0) :
    (S.piFiltration n (A ∘ i)).comap (· ∘ i) (isBalanced_restrict i.injective) =
      S.piFiltration n A := by
  refine eq_of_le_of_ge ?_ ?_
  · have terms : LeAlong (· ∘ i) (S.piFiltration n (A ∘ i)) (S.piFiltration n A) :=
      le_self.piFiltration_of_forall_eq fun t _ => ⟨i t, rfl, fun _ => rfl⟩
    exact terms.comap_left (LinearMap.funLeft ℕ _ i).toAddMonoidHom _ rfl
  · refine (le_self.comap_right (π := (· ∘ i)) _).piFiltration_of_forall_eq fun s ne => ?_
    obtain ⟨t, rfl⟩ := not_imp_comm.1 (zero s) ne
    exact ⟨t, rfl, fun _ => rfl⟩
end
end
end

-- New.ModP.SpectralMeasure.Orbit.Characters
section
abbrev sourceTypeUp0935.{u} {α : Sort u} (_ : α) : Sort u := α
open Function Discrete CatZeroCone Matrix ValuedModule MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
section
namespace ModP
end ModP
open ModP
open CenteredFamily IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (S n δ σ) in
structure ModP.FamilyBelow where
  family : CenteredFamily W.M.Filtration (σ → (ZMod (p ^ n)))
  [isSelfAbsorbing : family.IsSelfAbsorbing]
  le : family ≤ (S.piFiltration n fun _ => DigitProfile.onAllDigits δ)
theorem ModP.FamilyBelow.ext  {x y : FamilyBelow S n δ σ}
    (hp0 : x.family = y.family) : x = y := by
  cases x
  cases y
  cases hp0
  rfl
instance ModP.srcUp09351 : sourceTypeUp0935 (@FamilyBelow.isSelfAbsorbing) := @FamilyBelow.isSelfAbsorbing
def ModP.FamilyBelow.hom (x : FamilyBelow S n δ σ) (y : FamilyBelow S n δ τ) :
    Submodule (ZMod (p ^ n)) (Matrix τ σ (ZMod (p ^ n))) := AddSubgroup.toZModSubmodule _
  { carrier := {M | LeAlong M.vecMulLinear x.family y.family}
    zero_mem' := LeAlong.zero.congr (by simp), add_mem' hM hN := (LeAlong.add hM hN).congr (by simp)
    neg_mem' hM := (LeAlong.neg hM).congr (by simp) }
theorem ModP.FamilyBelow.mem_hom_iff {x : FamilyBelow S n δ σ} {y : FamilyBelow S n δ τ}
    {M : Matrix τ σ (ZMod (p ^ n))} : M ∈ x.hom y ↔ LeAlong M.vecMulLinear.toAddMonoidHom x.family y.family :=
  .rfl
variable (S n δ) in
def ModP.SpectralMeasure.characters : ValuedModule (ZMod (p ^ n)) where
  Obj ι _ := FamilyBelow S n δ ι
  hom := FamilyBelow.hom
  mapSup x M y := ⟨x.family.joinAlong y.family M.vecMulLinear.toAddMonoidHom, by
    have top : ((S.piFiltration n fun _ => DigitProfile.onAllDigits δ)).LeAlong M.vecMulLinear (S.piFiltration n fun _ => DigitProfile.onAllDigits δ) := S.piFiltration_leAlong _ fun _ _ _ => le_rfl
    exact joinAlong_leAlong (.of_le_left x.le top) y.le⟩
  infComap x M y := ⟨x.family.meetAlong y.family M.vecMulLinear.toAddMonoidHom, meetAlong_le x.le⟩
  val x := ⟪x.family, 1⟫
  nonempty _ _ := ⟨⟨0, zero_le _⟩⟩
  one_mem x := LeAlong.congr le_self (by simp)
  mul_mem hN hM := (LeAlong.trans (FamilyBelow.mem_hom_iff.1 hM) hN).congr (by simp)
  mem_mapSup := joinAlong_leAlong_iff.trans
    (by simp [FamilyBelow.hom, comp_def, funext (vecMulLinear_apply _)])
  mem_infComap := FamilyBelow.mem_hom_iff.trans <| leAlong_meetAlong_iff.trans
    (by simp [FamilyBelow.hom, comp_def, funext (vecMulLinear_apply _)])
  modular x M y := (add_comm ..).trans (mass_meetAlong_add_mass_joinAlong x.family y.family _)
  eq_of_val_le h le := FamilyBelow.ext (eq_of_le_of_inner_one_le (LeAlong.congr h (by simp)) le)
variable {x x' : (S.characters n δ).Sub σ} {y : (S.characters n δ).Sub τ}
  {M : Matrix τ σ (ZMod (p ^ n))}
variable (x) in
def ValuedModule.Sub.family : CenteredFamily W.M.Filtration (σ → (ZMod (p ^ n))) := FamilyBelow.family x
instance : x.family.IsSelfAbsorbing := FamilyBelow.isSelfAbsorbing x
theorem ModP.family_le : x.family ≤ (S.piFiltration n fun _ => DigitProfile.onAllDigits δ) := FamilyBelow.le x
theorem ModP.family_injective : Injective (Sub.family : (S.characters n δ).Sub σ → _) :=
  fun _ _ => FamilyBelow.ext
theorem ModP.exists_family_eq {u : CenteredFamily W.M.Filtration (σ → (ZMod (p ^ n)))} [u.IsSelfAbsorbing]
    (le : u ≤ (S.piFiltration n fun _ => DigitProfile.onAllDigits δ)) : ∃ x : (S.characters n δ).Sub σ, x.family = u := ⟨FamilyBelow.mk u le, rfl⟩
theorem ModP.mem_hom_iff_leAlong : M ∈ x.hom y ↔ LeAlong M.vecMulLinear x.family y.family :=
  .rfl
theorem ModP.le_iff_family_le : x ≤ x' ↔ x.family ≤ x'.family := by
  classical
  rw [← Sub.one_mem_hom_iff_le, mem_hom_iff_leAlong]
  exact ⟨(·.congr (by simp)), (·.congr (by simp))⟩
instance (ι) [Fintype ι] : BoundedOrder ((S.characters n δ).Sub ι) where
  top := FamilyBelow.mk _ le_self
  le_top _ := le_iff_family_le.2 family_le
  bot := FamilyBelow.mk 0 (zero_le _)
  bot_le _ := le_iff_family_le.2 (zero_le _)
theorem ModP.val_eq : val x = ⟪x.family, 1⟫ := rfl
theorem ModP.family_bot : (⊥ : (S.characters n δ).Sub σ).family = 0 := rfl
theorem ModP.family_top : (⊤ : (S.characters n δ).Sub σ).family = (S.piFiltration n fun _ => DigitProfile.onAllDigits δ) := rfl
theorem ModP.family_map_eq_comap (hM : IsBalanced M.vecMulLinear.toAddMonoidHom) :
    (x.map M).family = x.family.comap _ hM :=
  restrict_eq_comap (x := x.family) hM
end
end
end

-- New.ModP.SpectralMeasure.Orbit.Subspaces
section
open Function Set Discrete CatZeroCone ParabolicBundle RealFiltration MeasureTheory
open scoped NNReal RealInnerProductSpace
namespace Matrix
variable {R σ τ α : Type} [CommRing R] {w : σ → α} {v : τ → α}
def IsGraded (M : Matrix σ τ R) (w : σ → α) (v : τ → α) : Prop := ∀ i k, M i k ≠ 0 → w i = v k
theorem isGraded_selectionMatrix (f : σ → τ) (eq : ∀ i, w i = v (f i)) :
    (selectionMatrix R f).IsGraded w v := by
  simp +contextual [IsGraded, selectionMatrix, eq]
end Matrix
noncomputable section
namespace ModP
open CenteredFamily
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {ϱ : ℝ≥0}
  {s t : (AlgebraicClosure (ZMod p))ˣ}
namespace SpectralMeasure
open DigitProfile Matrix IsSelfAbsorbing ValuedModule MetricLattice
variable {𝔥 : ℝ≥0} {S : SpectralMeasure W 𝔥} {n : ℕ} {σ τ : Type}
  {a : σ → Profile} {b : τ → Profile}
variable [Fintype σ] [Fintype τ] {M : Matrix τ σ (ZMod (p ^ n))}
  {E : SampleSpace → σ → ZMod (p ^ n)}
theorem piFiltration_coneAdd_sub (le : ∀ s μ, a s μ ≤ ϱ) : (ConeAdd.coneAdd (S.piFiltration n (onAllDigits ∘ a)) (S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - a s)))) = ϱ • 1 := by
  have weights : onAllDigits ∘ a + onAllDigits ∘ (ϱ • 1 - a ·) = ϱ • 1 := by
    funext i
    apply DigitProfile.ext
    intro j
    apply Profile.ext
    intro μ
    simp [le]
  rw [← piFiltration_add, weights, piFiltration_smul, piFiltration_one_eq]
theorem piFiltration_onAllDigits_leAlong (le : ∀ j i, M j i ≠ 0 → a i ≤ b j) :
    ((S.piFiltration n (onAllDigits ∘ a))).LeAlong M.vecMulLinear ((S.piFiltration n (onAllDigits ∘ b))) := by
  classical
  exact piFiltration_leAlong _ fun i j ne _ => le j i (by simpa using ne)
variable {δ : Profile} {w w' : σ → ℕ} {v : τ → ℕ}
section Splitting
variable (hE : Uniform E)
include hE in
theorem splits_apply (x : CenteredFamily W.M.Filtration _) : Splits (ϱ • info _ E) (ϱ • (oppositeInfo W.M.Filtration E)) (x E) :=
  (hE.splits_oppositeInfo (x.dependsOnVar hE)).smul_pair ϱ ϱ
include hE in
theorem isOpposite_piFiltration (le : ∀ s μ, a s μ ≤ ϱ) :
    IsOpposite (((S.piFiltration n (onAllDigits ∘ a))) E) ((ConeAdd.coneAdd (((S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - a s)))) E) (ϱ • (oppositeInfo W.M.Filtration E)))) :=
  (splits_apply hE _).isOpposite_coneAdd (hE.isOpposite_oppositeInfo.smul ϱ) (splits_apply hE _)
    (by simpa [hE] using (have eqStep1 := piFiltration_coneAdd_sub le; congr(($eqStep1) E)))
variable (S δ w) in
def splitting : Splitting (W.M.Sub Unit) :=
  have bounded := Profile.exists_uniform_bound_of_finite (w · • δ)
  { up := ((S.piFiltration n (onAllDigits ∘ (w · • δ)))) E
    down := (ConeAdd.coneAdd (((S.piFiltration n (onAllDigits ∘ (fun s => bounded.choose • 1 - (w · • δ) s)))) E) (bounded.choose • (oppositeInfo W.M.Filtration E)))
    isOpposite := isOpposite_piFiltration hE bounded.choose_spec }
variable (S n E) in
def signedFiltrations : Set W.M.Filtration :=
  {(ConeAdd.coneAdd x (ϱ • (oppositeInfo W.M.Filtration E))) | (x ∈ range (S.piFiltration n · E)) (ϱ : ℝ≥0)}
include hE in
theorem isFlat_signedFiltrations : IsFlat (S.signedFiltrations n E) := by
  have splits (A) : Splits (oppositeInfo W.M.Filtration E) (info _ E) (S.piFiltration n A E) :=
    (hE.splits_oppositeInfo (dependsOnVar _ hE)).symm
  refine (S.isFlat_range_piFiltration E).adjoin ?_
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact (splits A).of_isOpposite hE.isOpposite_oppositeInfo.symm (splits B)
theorem piFiltration_mem (A) : S.piFiltration n A E ∈ S.signedFiltrations n E :=
  ⟨_, ⟨A, rfl⟩, 0, by simp⟩
theorem down_mem : ((S.splitting δ w hE)).down ∈ S.signedFiltrations n E := ⟨_, ⟨_, rfl⟩, _, rfl⟩
theorem splits_of_mem {z} (mem : z ∈ S.signedFiltrations n E) : ((S.splitting δ w hE)).Splits z :=
  (isFlat_signedFiltrations hE).additive mem (piFiltration_mem ..) (down_mem hE)
theorem splits_piFiltration (A) : ((S.splitting δ w hE)).Splits (S.piFiltration n A E) :=
  splits_of_mem hE (piFiltration_mem ..)
theorem splits_down : ((S.splitting δ w hE)).Splits ((S.splitting δ w' hE)).down := splits_of_mem hE (down_mem hE)
theorem splitting_down (le : ∀ s μ, (w s • δ) μ ≤ ϱ) : ((S.splitting δ w hE)).down = (ConeAdd.coneAdd (((S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - (w · • δ) s)))) E) (ϱ • (oppositeInfo W.M.Filtration E))) :=
  (splits_of_mem hE ⟨_, ⟨_, rfl⟩, ϱ, rfl⟩).eq_of_isOpposite ((S.splitting δ w hE)).isOpposite
    (isOpposite_piFiltration hE le)
theorem up_add : ((S.splitting δ (w + w') hE)).up = (ConeAdd.coneAdd (((S.splitting δ w hE)).up) (((S.splitting δ w' hE)).up)) := by
  simp only [splitting, Pi.add_apply, add_smul, ← CenteredFamily.add_apply, ← piFiltration_add]
  rfl
theorem down_add : ((S.splitting δ (w + w') hE)).down = (ConeAdd.coneAdd (((S.splitting δ w hE)).down) (((S.splitting δ w' hE)).down)) := by
  have additive (v) :
      ⟪((S.splitting δ v hE)).down, ((S.splitting δ (w + w') hE)).down⟫ = ⟪((S.splitting δ v hE)).down, ((S.splitting δ w hE)).down⟫ + ⟪((S.splitting δ v hE)).down, ((S.splitting δ w' hE)).down⟫ := by
    have upper : Splits ((S.splitting δ w hE)).up ((S.splitting δ w' hE)).up ((S.splitting δ v hE)).down :=
      (isFlat_signedFiltrations hE).additive (down_mem hE) (piFiltration_mem ..)
        (piFiltration_mem ..)
    simp only [(splits_down hE).inner_eq_neg (Splitting.isOpposite _), up_add, upper, neg_add]
  apply eq_coneAdd_of_inner_eq_add <;> apply additive
theorem splitting_smul (k : ℕ) : (S.splitting δ (k • w) hE) = (k : ℝ≥0) • (S.splitting δ w hE) := by
  have up : ((S.splitting δ (k • w) hE)).up = (k : ℝ≥0) • ((S.splitting δ w hE)).up := by
    simp only [splitting, Pi.smul_apply, smul_assoc, ← nnreal_smul_apply, ← piFiltration_smul,
      Nat.cast_smul_eq_nsmul]
    rfl
  have down : ((S.splitting δ (k • w) hE)).down = (k : ℝ≥0) • ((S.splitting δ w hE)).down :=
    ((splits_down ..).smul k).eq_of_isOpposite ((S.splitting δ (k • w) hE)).isOpposite
      (up ▸ ((S.splitting δ w hE)).isOpposite.smul k)
  exact Splitting.ext up down
theorem apply_eq_orbitMap (le : ∀ s μ, (w s • δ) μ ≤ ϱ) {x y}
    (sum : (ConeAdd.coneAdd y (ϱ • 1)) = (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) (![(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - (w · • δ) s))), x, (S.piFiltration n (onAllDigits ∘ (w · • δ)))])) (t : (AlgebraicClosure (ZMod p))))) : y E = ((S.splitting δ w hE)).orbitMap t (x E) := by
  let Z := ![(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - (w · • δ) s))), x, (S.piFiltration n (onAllDigits ∘ (w · • δ)))]
  let z := ![((S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - (w · • δ) s)))) E, x E, ((S.piFiltration n (onAllDigits ∘ (w · • δ)))) E]
  have value : ((LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) Z) (t : (AlgebraicClosure (ZMod p))))) E = (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) z) (t : (AlgebraicClosure (ZMod p)))) :=
    (fibre_hnFiltration_apply _ _ _ hE).trans (congrArg (fun Z => LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) Z) (t : (AlgebraicClosure (ZMod p)))) (funext fun | 0 | 1 | 2 => rfl))
  have cancel : (ConeAdd.coneAdd (ϱ • info _ E) (ϱ • (oppositeInfo W.M.Filtration E))) = 0 := hE.isOpposite_oppositeInfo.smul ϱ
  have splits : ∀ v, Splits (ϱ • info _ E) (ϱ • (oppositeInfo W.M.Filtration E)) (z v) | 0 | 1 | 2 => splits_apply hE _
  calc _ = (ConeAdd.coneAdd (ConeAdd.coneAdd (y E) (ϱ • info _ E)) (ϱ • (oppositeInfo W.M.Filtration E))) :=
        (hE.coneAdd_smul_info_coneAdd_smul_oppositeInfo (y.dependsOnVar hE) ϱ).symm
    _ = (ConeAdd.coneAdd (((LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) Z) (t : (AlgebraicClosure (ZMod p))))) E) (ϱ • (oppositeInfo W.M.Filtration E))) := by simp [Z, ← sum, hE, -nsmul_eq_mul]
    _ = (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) (![(ConeAdd.coneAdd (((S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - (w · • δ) s)))) E) (ϱ • (oppositeInfo W.M.Filtration E))), x E, ((S.piFiltration n (onAllDigits ∘ (w · • δ)))) E])) (t : (AlgebraicClosure (ZMod p)))) := by
        rw [value, fibre_hnFiltration_triple_coneAdd splits (by simp [cancel])]
    _ = (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) (![((S.splitting δ w hE)).down, x E, ((S.splitting δ w hE)).up])) (t : (AlgebraicClosure (ZMod p)))) := by rw [splitting_down hE le, splitting]
end Splitting
variable (S t) in
theorem exists_coneAdd_eq_fibre_hnFiltration (le : ∀ s μ, a s μ ≤ ϱ) (x) :
    ∃ y, (ConeAdd.coneAdd y (ϱ • 1)) = (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) (![(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - a s))), x, (S.piFiltration n (onAllDigits ∘ a))])) (t : (AlgebraicClosure (ZMod p)))) := by
  have outer : (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) (![(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - a s))), 0, (S.piFiltration n (onAllDigits ∘ a))])) (t : (AlgebraicClosure (ZMod p)))) = ϱ • 1 := by
    simp [hnFiltration_triple_zero, coneAdd_comm, piFiltration_coneAdd_sub le]
  have above : (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) (![(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - a s))), 0, (S.piFiltration n (onAllDigits ∘ a))])) (t : (AlgebraicClosure (ZMod p)))) ≤ (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) (![(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - a s))), x, (S.piFiltration n (onAllDigits ∘ a))])) (t : (AlgebraicClosure (ZMod p)))) :=
    .fibre_hnFiltration _ _ fun
      | 0 | 2 => (S.isSelfAbsorbing_piFiltration _).le_self
      | 1 => .zero_left
  exact exists_coneAdd_smul_one_eq (outer ▸ above)
variable {x x' y y' : (S.characters n δ).Sub σ} {z z' : (S.characters n δ).Sub τ}
variable (t w x) in
theorem exists_family_apply_eq_orbitMap : ∃ y : (S.characters n δ).Sub σ,
    ∀ E (hE : Uniform E), y.family E = (S.splitting δ w hE).orbitMap t (x.family E) := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (w · • δ)
  choose N sum using S.exists_coneAdd_eq_fibre_hnFiltration t le
  have mono {y} (below : x.family ≤ y) : N x.family ≤ N y := by
    refine .of_add_smul_one (θ := ϱ) ?_
    rw [sum, sum]
    exact .fibre_hnFiltration _ _ fun
      | 0 | 2 => (S.isSelfAbsorbing_piFiltration _).le_self
      | 1 => below
  let T := (S.piFiltration n (onAllDigits ∘ (fun _ : σ => δ)))
  have fixed : N T = T := ext fun E hE => (apply_eq_orbitMap hE le (sum T)).trans
    (Splitting.orbitMap_eq_of_splits (splits_piFiltration ..) t)
  have bounded : N x.family ≤ T := (mono family_le).trans_eq fixed
  have : (N x.family).IsSelfAbsorbing := .of_le (mono le_self) bounded
  obtain ⟨y, eq⟩ := exists_family_eq bounded
  exact ⟨y, fun E hE => eq ▸ apply_eq_orbitMap hE le (sum _)⟩
def orbitMap (w : σ → ℕ) (t : (AlgebraicClosure (ZMod p))ˣ) (x : (S.characters n δ).Sub σ) : (S.characters n δ).Sub σ :=
  (exists_family_apply_eq_orbitMap t w x).choose
theorem family_orbitMap_apply (hE : Uniform E) :
    (orbitMap w t x).family E = (S.splitting δ w hE).orbitMap t (x.family E) :=
  (exists_family_apply_eq_orbitMap ..).choose_spec E hE
theorem family_orbitMap_coneAdd (le : ∀ s μ, (w s • δ) μ ≤ ϱ) :
    (ConeAdd.coneAdd ((orbitMap w t x).family) (ϱ • 1)) = (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) (![(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - (w · • δ) s))), x.family, (S.piFiltration n (onAllDigits ∘ (w · • δ)))])) (t : (AlgebraicClosure (ZMod p)))) := by
  obtain ⟨y, sum⟩ := S.exists_coneAdd_eq_fibre_hnFiltration t le x.family
  have same : (orbitMap w t x).family = y :=
    ext fun _ hE => (family_orbitMap_apply hE).trans (apply_eq_orbitMap hE le sum).symm
  rwa [same]
theorem orbitMap_eq
    (h : ∀ E (hE : Uniform E), (S.splitting δ w hE).orbitMap t (x.family E) = y.family E) :
    orbitMap w t x = y :=
  family_injective (ext fun E hE => (family_orbitMap_apply hE).trans (h E hE))
theorem mem_hom_orbitMap (graded : M.IsGraded v w) (maps : M ∈ x.hom z) :
    M ∈ (orbitMap w t x).hom (orbitMap v t z) := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (Sum.elim w v · • δ)
  refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
  rw [family_orbitMap_coneAdd (w := w) (le <| .inl ·),
    family_orbitMap_coneAdd (w := v) (le <| .inr ·)]
  exact .fibre_hnFiltration _ _ fun
    | 0 | 2 => piFiltration_onAllDigits_leAlong fun j i ne => by simp only [graded j i ne, le_rfl]
    | 1 => mem_hom_iff_leAlong.1 maps
theorem orbitMap_mono (le : x ≤ y) : orbitMap w t x ≤ orbitMap w t y := by
  classical
  rw [← Sub.one_mem_hom_iff_le] at le ⊢
  exact mem_hom_orbitMap (by simp +contextual [IsGraded, Matrix.one_apply]) le
theorem val_orbitMap : val (orbitMap w t x) = val x := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (w · • δ)
  have mass := calc val (orbitMap w t x) + (⟪(S.piFiltration n (onAllDigits ∘ (w · • δ))), 1⟫ + ⟪(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - (w · • δ) s))), 1⟫)
    _ = ⟪(ConeAdd.coneAdd ((orbitMap w t x).family) (ϱ • 1)), 1⟫ := by
        rw [← S.piFiltration_coneAdd_sub le, inner_coneAdd_one, inner_coneAdd_one, val_eq]
    _ = ⟪(S.piFiltration n (onAllDigits ∘ (fun s => ϱ • 1 - (w · • δ) s))), 1⟫ + val x + ⟪(S.piFiltration n (onAllDigits ∘ (w · • δ))), 1⟫ := by
        rw [family_orbitMap_coneAdd le, inner_fibre_hnFiltration_one, val_eq]
        exact Fin.sum_univ_three _
  linarith
theorem orbitMap_of_family_eq {A} (eq : x.family = S.piFiltration n A) : orbitMap w t x = x :=
  orbitMap_eq fun _ _ => Splitting.orbitMap_eq_of_splits (eq ▸ splits_piFiltration ..) t
set_option maxHeartbeats 1000000 in
theorem orbitMap_zero : orbitMap 0 t x = x :=
  orbitMap_eq (w := 0) (x := x) (y := x) fun _ _ => Splitting.orbitMap_eq_of_splits (t := t) <| by
    rw [show (0 : σ → ℕ) = (0 : ℕ) • (0 : σ → ℕ) by simp, splitting_smul]
    simp [Splitting.Splits, Splits]
structure IsTranslate (w : σ → ℕ) (t : (AlgebraicClosure (ZMod p))ˣ) (x y : (S.characters n δ).Sub σ) : Prop where
  forth : orbitMap w t x = y
  back : orbitMap w t⁻¹ y = x
namespace IsTranslate
theorem of_le (forth : orbitMap w t x ≤ y) (back : orbitMap w t⁻¹ y ≤ x) : IsTranslate w t x y :=
  ⟨eq_of_le_of_val_le forth (by simpa only [val_orbitMap] using val_mono back),
    eq_of_le_of_val_le back (by simpa only [val_orbitMap] using val_mono forth)⟩
theorem of_ge (forth : y ≤ orbitMap w t x) (back : x ≤ orbitMap w t⁻¹ y) : IsTranslate w t x y :=
  ⟨(eq_of_le_of_val_le forth (by simpa only [val_orbitMap] using val_mono back)).symm,
    (eq_of_le_of_val_le back (by simpa only [val_orbitMap] using val_mono forth)).symm⟩
theorem zero : IsTranslate 0 t x x := ⟨orbitMap_zero, orbitMap_zero⟩
theorem map (h : IsTranslate w t x y) (graded : M.IsGraded v w) :
    IsTranslate v t (x.map M) (y.map M) :=
  have le (t x) : (orbitMap w t x).map M ≤ orbitMap v t (x.map M) :=
    Sub.map_le_iff_mem_hom.2 (mem_hom_orbitMap graded (x.mem_hom_mapSup M ⊥))
  of_ge (h.forth ▸ le t x) (h.back ▸ le t⁻¹ y)
theorem comap (h : IsTranslate v t z z') (graded : M.IsGraded v w) :
    IsTranslate w t (z.comap M) (z'.comap M) :=
  have le (t z) : orbitMap w t (z.comap M) ≤ (orbitMap v t z).comap M :=
    Sub.le_infComap_iff.2 ⟨le_top, mem_hom_orbitMap graded (Sub.mem_hom_infComap ⊤ M z)⟩
  of_le (h.forth ▸ le t z) (h.back ▸ le t⁻¹ z')
theorem inf (h : IsTranslate w t x y) (h' : IsTranslate w t x' y') :
    IsTranslate w t (x ⊓ x') (y ⊓ y') :=
  have le (t x x') : orbitMap w t (x ⊓ x') ≤ orbitMap w t x ⊓ orbitMap w t x' :=
    Monotone.map_inf_le (fun _ _ => orbitMap_mono) x x'
  of_le (h.forth ▸ h'.forth ▸ le t x x') (h.back ▸ h'.back ▸ le t⁻¹ y y')
theorem finset_inf {ι : Type} {x y : ι → (S.characters n δ).Sub σ} {I : Finset ι}
    (h : ∀ i ∈ I, IsTranslate w t (x i) (y i)) : IsTranslate w t (I.inf x) (I.inf y) :=
  of_le (Finset.le_inf fun i mem => (orbitMap_mono (Finset.inf_le mem)).trans_eq (h i mem).forth)
    (Finset.le_inf fun i mem => (orbitMap_mono (Finset.inf_le mem)).trans_eq (h i mem).back)
end IsTranslate
abbrev HasOrbit (x : (S.characters n δ).Sub σ) (w : σ → ℕ) : Prop := IsTranslate w 1 x x
namespace HasOrbit
variable (h : HasOrbit x w)
include h
theorem splitting (hE : Uniform E) : (S.splitting δ w hE).HasOrbit (x.family E) := by
  rw [Splitting.HasOrbit, ← family_orbitMap_apply, h.forth]
theorem add (h' : HasOrbit x w') : HasOrbit x (w + w') :=
  have fixed : orbitMap (w + w') 1 x = x := orbitMap_eq fun _ hE => (h.splitting hE).coneAdd_of_commute
    (h'.splitting hE) (splits_piFiltration ..) (splits_down ..) (up_add hE) (down_add hE)
  ⟨fixed, by simpa⟩
theorem orbitMap_orbitMap (k : ℕ) : orbitMap (k • w) s (orbitMap w t x) = orbitMap w (t * s ^ k) x := by
  refine orbitMap_eq fun _ hE => ?_
  simp only [family_orbitMap_apply hE, splitting_smul]
  exact (h.splitting hE).orbitMap_orbitMap _ s t
theorem isTranslate (k : ℕ) : IsTranslate (k • w) t x (orbitMap w (t ^ k) x) where
  forth := calc
    _ = orbitMap (k • w) t (orbitMap w 1 x) := by rw [h.forth]
    _ = _ := by rw [h.orbitMap_orbitMap, one_mul]
  back := calc
    _ = orbitMap w 1 x := by rw [h.orbitMap_orbitMap, inv_pow, mul_inv_cancel]
    _ = x := h.forth
end HasOrbit
end SpectralMeasure
end ModP
end
end

-- New.ModP.SpectralMeasure.Orbit.Lines
section
open Function Discrete CatZeroCone ParabolicBundle RealFiltration ModP.DigitProfile
  MeasureTheory
open scoped NNReal RealInnerProductSpace
noncomputable section
section
namespace ModP.SpectralMeasure
end ModP.SpectralMeasure
open ModP ModP.SpectralMeasure
open CenteredFamily
variable {p n : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {δ : Profile}
theorem ParabolicBundle.fibre_hnFiltration_swap {Y : Type*} [CatZeroCone Y]
    [WeightCone (AlgebraicClosure (ZMod p)) W.M Y] (x y z : Y) {s t : (AlgebraicClosure (ZMod p))} (sum : s + t = 1) :
    (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![y, x, z]).fibre t =
      (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![x, y, z]).fibre s := by
  have data : ![y, x, z] = (![x, y, z] <| Equiv.swap 0 1 ·) :=
    (Matrix.cons_cons_comp_swap_zero_one ..).symm
  have point : -1 * t + 1 = s := by linear_combination -sum
  rw [data, fibre_hnFiltration_comp_equiv _ _ (neg_ne_zero.2 one_ne_zero) 1, point]
  simp [Fin.forall_fin_succ, coe_zeroOneInfty, Equiv.swap_apply_def]
open Matrix ValuedModule MetricLattice IsSelfAbsorbing
variable {c : ZMod (p ^ n)} {ϱ : ℝ≥0} {s t : (AlgebraicClosure (ZMod p))ˣ}
omit [Fact p.Prime] in
theorem ModP.SpectralMeasure.isBalanced_vecMul_col (c : (ZMod (p ^ n))) :
    IsBalanced (replicateCol Unit ![1, c]).vecMulLinear.toAddMonoidHom :=
  .of_surjective_addMonoidHom _ fun v => ⟨![v (), 0], by simp [funext_iff, vecHead]⟩
variable (S δ c) in
def ModP.SpectralMeasure.line : (S.characters n δ).Sub (Fin 2) := .map (replicateCol Unit ![1, c]) ⊤
@[simp] theorem ModP.SpectralMeasure.mem_line {a} : a ∈ S.line δ c ↔ c • a 0 = a 1 := by
  trans ∃ u, u = a 0 ∧ c • u = a 1
  · simp [line, Sub.mem_map, funext_iff, onTuples_apply, (Equiv.funUnique ..).exists_congr_left]
  · exact exists_eq_left
theorem ModP.SpectralMeasure.family_line : (Sub.family (S.line δ c)) = ((S.piFiltration n (onAllDigits ∘ (fun _ => δ)))).comap _ (isBalanced_vecMul_col c) := by
  rw [line, family_map_eq_comap, family_top]
  rfl
theorem ModP.SpectralMeasure.line_leAlong_iff {Θ : Type} [Finite Θ] [Nonempty Θ] {f : Θ → Fin 2 → (ZMod (p ^ n))}
    {y : CenteredFamily W.M.Filtration Θ} :
    ((Sub.family (S.line δ c))).LeAlong f y ↔ LeAlong (fun d => f d 0 + c * f d 1) (S.filtration n (onAllDigits δ)) y := by
  rw [family_line, ← restrict_eq_comap, restrict_leAlong_iff, piFiltration_leAlong_iff]
  simp [vecMul, dotProduct, mul_comm]
theorem ModP.SpectralMeasure.family_line_zero : (Sub.family (S.line δ 0)) = (S.piFiltration n (onAllDigits ∘ (![δ, 0]))) := by
  rw [family_line, ← S.piFiltration_comp_comap (σ := Fin 2) (.punit 0)
    (by simp [Embedding.punit, DigitProfile.ext_iff])]
  congr 1
  ext
  simp [Embedding.punit, vecMul, dotProduct]
variable (le : ∀ μ, δ μ ≤ ϱ)
include le
theorem ModP.SpectralMeasure.splits_line : Splits (S.piFiltration n (onAllDigits ∘ (fun _ => δ))) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ))) ((Sub.family (S.line δ c))) := by
  let U := (S.piFiltration n (onAllDigits ∘ (fun _ : Unit => δ)))
  have seen (γ) : ⟪U, (S.piFiltration n (onAllDigits ∘ (fun _ => γ)))⟫ ≤ ⟪(Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (fun _ => γ)))⟫ := by
    rw [family_line]
    exact (piFiltration_onAllDigits_leAlong (by simp)).inner_le_inner_comap le_self _
  exact .of_le <| calc ⟪(Sub.family (S.line δ c)), (ConeAdd.coneAdd (S.piFiltration n (onAllDigits ∘ (fun _ => δ))) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ))))⟫
    _ = ⟪U, (ConeAdd.coneAdd (S.piFiltration n (onAllDigits ∘ (fun _ => δ))) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ))))⟫ := by
        simp [piFiltration_coneAdd_sub, le, family_line, U, CatZeroCone.inner_smul_right]
    _ = ⟪U, (S.piFiltration n (onAllDigits ∘ (fun _ => δ)))⟫ + ⟪U, (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ)))⟫ := by rw [← piFiltration_add, inner_piFiltration_add]
    _ ≤ ⟪(Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (fun _ => δ)))⟫ + ⟪(Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ)))⟫ := add_le_add (seen _) (seen _)
theorem ModP.SpectralMeasure.family_orbitMap_line : (ConeAdd.coneAdd (((orbitMap ![0, 1]) t (S.line δ c)).family) (ϱ • 1)) = (ConeAdd.coneAdd (LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![(Sub.family (S.line δ 0)), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))]) (t : (AlgebraicClosure (ZMod p)))) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ)))) := by
  let z := ![(Sub.family (S.line δ 0)), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))]
  have splits : ∀ v, Splits (S.piFiltration n (onAllDigits ∘ (fun _ => δ))) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ))) (z v)
    | 0 | 1 => splits_line le
    | 2 => by simp [z, Splits, ← piFiltration_add, inner_piFiltration_add]
  have masses : ⟪(LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![(Sub.family (S.line δ 0)), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))]) (t : (AlgebraicClosure (ZMod p)))), (ConeAdd.coneAdd (S.piFiltration n (onAllDigits ∘ (fun _ => δ))) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ))))⟫ = ∑ v, ⟪z v, (ConeAdd.coneAdd (S.piFiltration n (onAllDigits ∘ (fun _ => δ))) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ))))⟫ := by
    simp only [piFiltration_coneAdd_sub fun _ => le, CatZeroCone.inner_smul_right, z,
      inner_fibre_hnFiltration_one, Finset.mul_sum]
  have bound : ∀ i μ, (![0, 1] i • δ) μ ≤ ϱ := by simp [le]
  have weights (i) : ![0, 1] i • δ = ![0, δ] i := by fin_cases i <;> simp
  have first : ((S.piFiltration n (onAllDigits ∘ (fun i => ϱ • 1 - ![0, δ] i)))) = (ConeAdd.coneAdd (Sub.family (S.line δ 0)) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ)))) := by
    rw [family_line_zero, ← piFiltration_add]
    congr 1 with i
    apply DigitProfile.ext
    intro j
    apply Profile.ext
    intro μ
    fin_cases i <;> simp [le]
  calc _ = (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![(ConeAdd.coneAdd (Sub.family (S.line δ 0)) (S.piFiltration n (onAllDigits ∘ (fun _ => ϱ • 1 - δ)))), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))]).fibre (t : (AlgebraicClosure (ZMod p))) := by
        simp only [family_orbitMap_coneAdd bound, weights, first]
    _ = _ := fibre_hnFiltration_triple_coneAdd splits masses
omit le
theorem ModP.SpectralMeasure.reflection_mem_hom (sum : (s : (AlgebraicClosure (ZMod p))) + t = 1) :
    !![1, 0; c, -1] ∈ ((orbitMap ![0, 1]) t (S.line δ c)).hom ((orbitMap ![0, 1]) s (S.line δ c)) := by
  obtain ⟨ϱ, le⟩ := δ.exists_upper_bound
  have fibres : ((LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![(Sub.family (S.line δ 0)), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))]) (t : (AlgebraicClosure (ZMod p))))).LeAlong !![1, 0; c, -1].vecMulLinear ((LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![(Sub.family (S.line δ 0)), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))]) (s : (AlgebraicClosure (ZMod p))))) := by
    rw [← fibre_hnFiltration_swap _ _ _ sum]
    exact .fibre_hnFiltration _ _ fun
      | 0 | 1 => mem_hom_iff_leAlong.1 <| Sub.mem_hom.2 fun a mem => by
        simp [onTuples_apply, ← mem_line.1 mem]
      | 2 => piFiltration_onAllDigits_leAlong fun i j _ μ => by
        fin_cases i <;> fin_cases j <;> simp_all
  refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
  rw [family_orbitMap_line le, family_orbitMap_line le]
  exact fibres.leAlong_coneAdd (piFiltration_onAllDigits_leAlong (by simp))
theorem ModP.SpectralMeasure.fibre_one_leAlong (rounded : (leastSaturating (S.filtration n (onAllDigits δ))).LeAlong (AddMonoidHom.mulLeft c) (S.filtration n (onAllDigits δ))) :
    ((LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![(Sub.family (S.line δ 0)), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))]) ((1 : (AlgebraicClosure (ZMod p))ˣ) : (AlgebraicClosure (ZMod p))))).LeAlong (fun d => ![-c * d, d]) (S.filtration n (onAllDigits δ)) := by
  have saturates : Saturates (OnePoint.primeFieldPoint p) (multiples p (.mulLeft c)) (S.filtration n (onAllDigits δ)) (S.filtration n (onAllDigits δ)) :=
    saturates_leastSaturating.mono_right rounded
  let y := translates (multiples p (.mulLeft c)) (S.filtration n (onAllDigits δ)) 0 (S.filtration n (onAllDigits δ))
  let e : (ZMod (p ^ n)) × (ZMod (p ^ n)) →+ Fin 2 → (ZMod (p ^ n)) := .pi ![.fst (ZMod (p ^ n)) (ZMod (p ^ n)), .snd (ZMod (p ^ n)) (ZMod (p ^ n))]
  have line (a : ZMod p) : ((Sub.family (S.line δ (a.val • c)))).LeAlong e (y a) :=
    line_leAlong_iff.2 (le_self.shear_right .zero (by simp [e, mul_assoc]))
  have among : ∀ k, (![(Sub.family (S.line δ 0)), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))] k).LeAlong e (y (zeroOneInfty (ZMod p) k))
    | 0 => by simpa using! line 0
    | 1 => by simpa [ZMod.val_one] using! line 1
    | 2 => piFiltration_leAlong_iff.2 fun
      | 0 => S.filtration_zero ▸ .zero_left
      | 1 => le_self.prod_snd
  have fewer : ((LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty (AlgebraicClosure (ZMod p))) ![(Sub.family (S.line δ 0)), (Sub.family (S.line δ c)), (S.piFiltration n (onAllDigits ∘ (![0, δ])))]) ((1 : (AlgebraicClosure (ZMod p))ˣ) : (AlgebraicClosure (ZMod p))))).LeAlong e ((hnFiltration (OnePoint.primeFieldPoint p) y).fibre ((OnePoint.primeFieldPoint p) (.some 1))) := by
    have nodes : zeroOneInfty (AlgebraicClosure (ZMod p)) = (zeroOneInfty (ZMod p)).trans (OnePoint.primeFieldPoint p) :=
      DFunLike.ext _ _ fun k => (map_zeroOneInfty (ZMod.castHom (dvd_refl p) (AlgebraicClosure (ZMod p))) k).symm
    have one : (OnePoint.primeFieldPoint p) (.some 1) = .some 1 := (DFunLike.congr_fun nodes 1).symm
    rw [one, nodes]
    exact .fibre_hnFiltration_of_embedding _ _ _ among
  have graph : ((hnFiltration (OnePoint.primeFieldPoint p) y).fibre ((OnePoint.primeFieldPoint p) (.some 1))).LeAlong (fun d => (-c * d, d)) (S.filtration n (onAllDigits δ)) := by
    rw [saturates.fibre_hnFiltration_eq]
    exact LeAlong.zero.shear_left le_self (by simp [ZMod.val_one])
  exact (fewer.trans graph).congr (by simp [e, funext_iff])
set_option maxHeartbeats 800000 in
theorem ModP.SpectralMeasure.leAlong_row_of_graph
    {z : CenteredFamily W.M.Filtration (Fin 2 → ZMod (p ^ n))}
    (h : z.LeAlong (fun d : ZMod (p ^ n) => ![-c * d, d]) (S.filtration n (onAllDigits δ))) :
    z.LeAlong (of (fun _ : Unit => ![-c, 1]) : Matrix Unit (Fin 2) (ZMod (p ^ n))).vecMulLinear
      (S.piFiltration n (onAllDigits ∘ (fun _ : Unit => δ))) := by
  have base := ModP.CenteredFamily.LeAlong.piFiltration (S := S) (n := n) (α := ())
    (A := onAllDigits ∘ (fun _ : Unit => δ)) (z := z)
    (f := fun d : ZMod (p ^ n) => ![-c * d, d]) h
  refine base.congr ?_
  simp [funext_iff, vecMul, dotProduct, mul_comm]
set_option maxHeartbeats 800000 in
theorem ModP.SpectralMeasure.orbitMap_line_mem_hom (rounded : (leastSaturating (S.filtration n (onAllDigits δ))).LeAlong (AddMonoidHom.mulLeft c) (S.filtration n (onAllDigits δ))) :
    (of (fun _ : Unit => ![-c, 1]) : Matrix Unit (Fin 2) (ZMod (p ^ n))) ∈
      ((orbitMap ![0, 1]) 1 (S.line δ c)).hom ⊥ := by
  let J : Matrix Unit (Fin 2) (ZMod (p ^ n)) := of fun _ => ![-c, 1]
  have along := leAlong_row_of_graph (S := S) (δ := δ) (c := c) (fibre_one_leAlong rounded)
  obtain ⟨ϱ, le⟩ := δ.exists_upper_bound
  have killed : J ∈ ((orbitMap ![0, 1]) 1 (S.line δ c)).hom ⊥ := by
    refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
    rw [family_orbitMap_line le, family_bot, zero_coneAdd, ← piFiltration_coneAdd_sub fun _ => le]
    exact along.leAlong_coneAdd (piFiltration_onAllDigits_leAlong (by simp))
  exact killed
set_option maxHeartbeats 800000 in
theorem ModP.SpectralMeasure.hasOrbit_line (rounded : (leastSaturating (S.filtration n (onAllDigits δ))).LeAlong (AddMonoidHom.mulLeft c) (S.filtration n (onAllDigits δ))) :
    HasOrbit (S.line δ c) ![0, 1] := by
  let J : Matrix Unit (Fin 2) (ZMod (p ^ n)) := of fun _ => ![-c, 1]
  have killed : J ∈ ((orbitMap ![0, 1]) 1 (S.line δ c)).hom ⊥ :=
    orbitMap_line_mem_hom rounded
  have below : (orbitMap ![0, 1]) 1 (S.line δ c) ≤ S.line δ c := Sub.le_def.2 fun a mem => mem_line.2 <| by
    simpa [J, funext_iff, onTuples_apply, neg_add_eq_zero] using Sub.mem_hom.1 killed a mem
  exact IsTranslate.of_le (w := ![0, 1]) (t := 1) below (by rw [inv_one]; exact below)
end
end
end


-- New.ModP.SpectralMeasure.Orbit.Diagonal
section
open Matrix ValuedModule MeasureTheory
noncomputable section
namespace ModP.SpectralMeasure
open CenteredFamily IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : NNReal}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile}
def torsionDiagonal (d : ℕ) : (ValuedModule.Sub (S.characters n δ)) (Fin 2) := .comap !![1, -1; p ^ d, 0] ⊥
@[simp] theorem mem_torsionDiagonal {d} {a : Fin 2 → (ValuedModule.Carrier (S.characters n δ))} :
    a ∈ (torsionDiagonal d : (ValuedModule.Sub (S.characters n δ)) (Fin 2)) ↔ a 0 = a 1 ∧ (p : (ZMod (p ^ n))) ^ d • a 0 = 0 := by
  simp [torsionDiagonal, funext_iff, onTuples_apply, add_neg_eq_zero]
theorem HasOrbit.ker {d q : ℕ} (h : HasOrbit ((torsionDiagonal d : (ValuedModule.Sub (S.characters n δ)) (Fin 2))) ![0, q]) {σ τ : Type} [Fintype σ] [Fintype τ]
    [DecidableEq σ] {C : Matrix τ σ (ZMod (p ^ n))} {T : Finset σ}
    (killed : ∀ a ∈ (.comap C ⊥ : (ValuedModule.Sub (S.characters n δ)) σ), ∀ r, (p : (ZMod (p ^ n))) ^ d • ∑ k ∈ T, C r k • a k = 0) :
    HasOrbit (.comap C ⊥ : (ValuedModule.Sub (S.characters n δ)) σ) (if · ∈ T then 0 else q) := by
  let sides (r) : Matrix (Fin 2) σ (ZMod (p ^ n)) :=
    of ![fun k => if k ∈ T then C r k else 0, fun k => if k ∈ Tᶜ then -C r k else 0]
  have same : .comap C ⊥ = Finset.univ.inf fun r => ((torsionDiagonal d : (ValuedModule.Sub (S.characters n δ)) (Fin 2))).comap (sides r) := Sub.ext fun a =>
    calc _ ↔ ∀ r, ∑ k, C r k • a k = 0 ∧ (p : (ZMod (p ^ n))) ^ d • ∑ k ∈ T, C r k • a k = 0 := by
          simpa [onTuples_apply, funext_iff, forall_and] using killed a
      _ ↔ _ := by
          simp [sides, Sub.mem_finset_inf, onTuples_apply, -Finset.mem_compl,
            eq_neg_iff_add_eq_zero, Finset.sum_add_sum_compl]
  exact same ▸ .finset_inf fun r _ => h.comap (by simp +contextual [IsGraded, sides])
theorem HasOrbit.torsionDiagonal_succ {d q : ℕ} (h : HasOrbit ((torsionDiagonal (d + 1) : (ValuedModule.Sub (S.characters n δ)) (Fin 2))) ![0, q]) :
    HasOrbit ((torsionDiagonal (d + 2) : (ValuedModule.Sub (S.characters n δ)) (Fin 2))) ![0, p * q] := by
  let C : Matrix (Fin 2 ⊕ Fin (p + 1)) (Option (Fin (p + 1))) (ZMod (p ^ n)) := of <| Sum.elim
    ![(·.elim (p ^ (d + 1) * p) 0), (·.elim (p + 1) (-1))]
    fun j => (·.elim p (-Pi.single j p))
  let y : (ValuedModule.Sub (S.characters n δ)) _ := .comap C ⊥
  have mem (a) : a ∈ y ↔ (p : (ZMod (p ^ n))) ^ (d + 1) • (p : (ZMod (p ^ n))) • a none = 0 ∧
      (p : (ZMod (p ^ n))) • a none + a none = ∑ j, a (some j) ∧
      ∀ j, (p : (ZMod (p ^ n))) • a none = (p : (ZMod (p ^ n))) • a (some j) := by
    simp [y, C, funext_iff, onTuples_apply, Pi.single_apply, add_smul, mul_smul, add_neg_eq_zero,
      and_assoc]
  let w (i : Fin (p + 1)) (k) := if k ∈ ({none, some i} : Finset _) then 0 else q
  have orbit (i) : HasOrbit y (w i) := h.ker fun a ha r => by
    obtain ⟨torsion, -, multiple⟩ := (mem a).1 ha
    have close : (p : (ZMod (p ^ n))) ^ (d + 1) • a i = (p : (ZMod (p ^ n))) ^ (d + 1) • a none := by
      simp only [pow_succ, mul_smul, multiple i]
    obtain ⟨c, hc⟩ : (p : (ZMod (p ^ n))) ∣ C r none + C r i := by
      obtain r | j := r
      · fin_cases r <;> simp [C]
      · simp [C, Pi.single_apply, apply_ite]
    calc _ = (C r none + C r i) • (p : (ZMod (p ^ n))) ^ (d + 1) • a none := by
          simp [smul_comm ((p : (ZMod (p ^ n))) ^ (d + 1)), add_smul, close]
      _ = 0 := by rw [hc, mul_comm, mul_smul, smul_comm (p : (ZMod (p ^ n))), torsion, smul_zero]
  have total : HasOrbit y (∑ i, w i) :=
    Finset.sum_induction w _ (fun _ _ => HasOrbit.add) .zero fun i _ => orbit i
  have weights (k) : (∑ i, w i) k = ![0, p * q] (k.elim 0 1) := by
    cases k <;> simp [w, Finset.sum_ite, Finset.filter_ne]
  have preimage : y.comap (selectionMatrix (ZMod (p ^ n)) (·.elim 0 1)) = (torsionDiagonal (d + 2) : (ValuedModule.Sub (S.characters n δ)) (Fin 2)) := Sub.ext fun a =>
    calc _ ↔ (p : (ZMod (p ^ n))) ^ (d + 2) • a 0 = 0 ∧
          (p : (ZMod (p ^ n))) • a 0 + a 0 = (p : (ZMod (p ^ n))) • a 1 + a 1 ∧ (p : (ZMod (p ^ n))) • a 0 = (p : (ZMod (p ^ n))) • a 1 := by
          simp [mem, add_smul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ n)), pow_succ, mul_smul]
      _ ↔ _ := by grind [mem_torsionDiagonal]
  exact preimage ▸ total.comap (isGraded_selectionMatrix _ weights)
set_option maxHeartbeats 420000 in
theorem torsion_family_below (kernel : (ValuedModule.Sub (S.characters n δ)) Unit)
    (maps : ((p : ZMod (p ^ n)) • 1 : Matrix Unit Unit (ZMod (p ^ n))) ∈ kernel.hom ⊥) :
    kernel.family.LeAlong (Pi.constAddMonoidHom Unit (ZMod (p ^ n)))
      ((S.filtration n (.onAllDigits δ)).kernel (nsmulAddMonoidHom (p ^ 1))) := by
  let V := S.filtration n (.onAllDigits δ)
  let tuple := Pi.constAddMonoidHom Unit (ZMod (p ^ n))
  let scale (c : (ZMod (p ^ n))) := DistribSMul.toAddMonoidHom (Unit → (ZMod (p ^ n))) c
  have along {c : (ZMod (p ^ n))} {x y : (ValuedModule.Sub (S.characters n δ)) Unit} (maps : c • 1 ∈ x.hom y) :
      x.family.LeAlong (scale c) y.family :=
    (mem_hom_iff_leAlong.1 maps).congr (by simp [scale])
  have inside : kernel.family.LeAlong tuple V :=
    .of_le_left family_le (piFiltration_leAlong_iff.2 fun _ => le_self)
  have killed : kernel.family.LeAlong (scale p ∘ tuple) 0 :=
    (along maps).trans (by simp [family_bot, LeAlong.zero_left])
  have commute : scale p ∘ tuple = tuple ∘ (nsmulAddMonoidHom (p ^ 1)) := by simp [scale, tuple, funext_iff]
  exact leAlong_meetAlong inside (commute ▸ killed)
set_option maxHeartbeats 420000 in
theorem torsion_family_above (image : (ValuedModule.Sub (S.characters n δ)) Unit)
    (maps : (((p : ZMod (p ^ n)) ^ (n - 1)) • 1 : Matrix Unit Unit (ZMod (p ^ n))) ∈ (⊤ : (ValuedModule.Sub (S.characters n δ)) Unit).hom image) :
    ((S.filtration n (.onAllDigits δ)).restrict (nsmulAddMonoidHom (p ^ (n - 1)))).LeAlong
      (· ()) image.family := by
  let V := S.filtration n (.onAllDigits δ)
  let scale (c : (ZMod (p ^ n))) := DistribSMul.toAddMonoidHom (Unit → (ZMod (p ^ n))) c
  have along {c : (ZMod (p ^ n))} {x y : (ValuedModule.Sub (S.characters n δ)) Unit} (maps : c • 1 ∈ x.hom y) :
      x.family.LeAlong (scale c) y.family :=
    (mem_hom_iff_leAlong.1 maps).congr (by simp [scale])
  have whole : (⊤ : (ValuedModule.Sub (S.characters n δ)) Unit).family.LeAlong (scale ((p : (ZMod (p ^ n))) ^ (n - 1))) image.family :=
    along maps
  have entry : V.LeAlong (fun u => scale ((p : (ZMod (p ^ n))) ^ (n - 1)) u ()) image.family :=
    by
      rw [family_top] at whole
      have along_all := piFiltration_leAlong_iff.1 whole
      exact along_all ()
  exact restrict_leAlong_iff.2 (entry.congr (by simp [scale]))
variable [NeZero n]
omit [Fact p.Prime] in
theorem torsion_criterion (M : ValuedModule (ZMod (p ^ n))) [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]
    (hle : ∀ kernel image : M.Sub Unit,
      ((p : ZMod (p ^ n)) • 1 : Matrix Unit Unit (ZMod (p ^ n))) ∈ kernel.hom ⊥ →
      (((p : ZMod (p ^ n)) ^ (n - 1)) • 1 : Matrix Unit Unit (ZMod (p ^ n))) ∈
        (⊤ : M.Sub Unit).hom image → kernel ≤ image)
    {a : M.Carrier} : (p : ZMod (p ^ n)) • a = 0 ↔
      ∃ u, ((p : ZMod (p ^ n)) ^ (n - 1)) • u = a := by
  refine ⟨fun zero => ?_, fun ⟨u, eq⟩ => by
    simp [← eq, smul_smul, mul_pow_sub_one (NeZero.ne n), ZMod.natCast_pow_eq_zero_of_le]⟩
  let kernel : (ValuedModule.Sub M) Unit := .comap ((p : (ZMod (p ^ n))) • 1 : Matrix Unit Unit (ZMod (p ^ n))) ⊥
  let image : M.Sub Unit := .map (((p : ZMod (p ^ n)) ^ (n - 1)) • 1 : Matrix Unit Unit (ZMod (p ^ n))) ⊤
  have le := hle kernel image (Sub.mem_hom_infComap ⊤ _ ⊥) (Sub.mem_hom_mapSup ⊤ _ ⊥)
  have mem : (fun _ => a) ∈ kernel := by simpa [kernel, funext_iff]
  obtain ⟨u, -, eq⟩ := Sub.mem_map.1 (le mem)
  exact ⟨u (), by simpa using congrFun eq ()⟩
set_option maxHeartbeats 420000 in
theorem torsion_family_free :
    (S.filtration n (.onAllDigits δ)).kernel (nsmulAddMonoidHom (p ^ 1)) =
    (S.filtration n (.onAllDigits δ)).restrict (nsmulAddMonoidHom (p ^ (n - 1))) := by
  let V := S.filtration n (.onAllDigits δ)
  have free : V.kernel ((nsmulAddMonoidHom (p ^ 1))) = V.restrict ((nsmulAddMonoidHom (p ^ (n - 1)))) := by
    have digits : n - 1 + 1 = n := Nat.sub_add_cancel NeZero.one_le
    rw [S.kernel_pow fun _ _ => rfl, ← S.restrict_filtration_onLowDigits digits.le, digits,
      filtration_onLowDigits_self]
  exact free
set_option maxHeartbeats 420000 in
theorem torsion_family_le (kernel image : (S.characters n δ).Sub Unit)
    (h1 : ((p : ZMod (p ^ n)) • 1 : Matrix Unit Unit (ZMod (p ^ n))) ∈ kernel.hom ⊥)
    (h2 : (((p : ZMod (p ^ n)) ^ (n - 1)) • 1 : Matrix Unit Unit (ZMod (p ^ n))) ∈
      (⊤ : (S.characters n δ).Sub Unit).hom image) : kernel ≤ image := by
  have below := torsion_family_below kernel h1
  have above := torsion_family_above image h2
  rw [← torsion_family_free] at above
  apply le_iff_family_le.2
  refine (below.trans above).congr (f' := AddMonoidHom.id (Unit → ZMod (p ^ n))) ?_
  intro u
  funext j
  cases j
  rfl
set_option maxHeartbeats 420000 in
theorem smul_eq_zero_iff_exists {a : (ValuedModule.Carrier (S.characters n δ))} : (p : (ZMod (p ^ n))) • a = 0 ↔ ∃ u, ((p : (ZMod (p ^ n))) ^ (n - 1)) • u = a := by
  exact torsion_criterion (p := p) (n := n) (S.characters n δ) torsion_family_le
theorem hasOrbit_diagonal (base : HasOrbit (S.line δ ((p : (ZMod (p ^ n))) ^ (n - 1))) ![0, 1]) :
    HasOrbit (S.line δ (1 : (ZMod (p ^ n)))) ![0, p ^ n] := by
  have image : (torsionDiagonal 1 : (ValuedModule.Sub (S.characters n δ)) (Fin 2)) = (S.line δ ((p : (ZMod (p ^ n))) ^ (n - 1))).map !![((p : (ZMod (p ^ n))) ^ (n - 1)), 0; 0, 1] := Sub.ext fun a =>
    calc _ ↔ ∃ u, ((p : (ZMod (p ^ n))) ^ (n - 1)) • u = a 0 ∧ ((p : (ZMod (p ^ n))) ^ (n - 1)) • u = a 1 := by
          grind [mem_torsionDiagonal, pow_one, smul_eq_zero_iff_exists]
      _ ↔ _ := by simp [Sub.mem_map, Fin.exists_fin_succ_pi, funext_iff, onTuples_apply]
  have all (d) : HasOrbit ((torsionDiagonal (d + 1) : (ValuedModule.Sub (S.characters n δ)) (Fin 2))) ![0, p ^ d] := by
    induction d with
    | zero => exact image ▸ base.map (by simp [IsGraded])
    | succ d ih => exact pow_succ' p d ▸ ih.torsionDiagonal_succ
  have diagonal : S.line δ 1 = (torsionDiagonal (n + 1) : (ValuedModule.Sub (S.characters n δ)) (Fin 2)) := by simp [Sub.ext_iff, ZMod.natCast_pow_eq_zero_of_le]
  exact diagonal ▸ all n
end ModP.SpectralMeasure
end
end

-- New.ModP.SpectralMeasure.Orbit.Scalars
section
open ValuedModule Matrix Matrix.Module WittVector MeasureTheory
open scoped NNReal Pointwise
noncomputable section
namespace ModP.SpectralMeasure
open CenteredFamily IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile} {σ : Type} [Fintype σ]
  {x y : (S.characters n δ).Sub σ}
variable (S n δ) in
structure IsTeichmullerAction [Module (WittVector p (AlgebraicClosure (ZMod p))) (ValuedModule.Carrier (S.characters n δ))] : Prop where
  coe_orbitMap {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (t : (AlgebraicClosure (ZMod p))ˣ) (x : (ValuedModule.Sub (S.characters n δ)) σ) :
    orbitMap (p ^ n • w) t x = diagonal ((teichmuller p (t : (AlgebraicClosure (ZMod p)))) ^ w ·) • (x : Set (σ → (ValuedModule.Carrier (S.characters n δ))))
section Existence
theorem mem_orbitMap_iff_exists_related (orbit : HasOrbit (S.line δ (1 : (ZMod (p ^ n)))) ![0, p ^ n]) {w : σ → ℕ} {t : (AlgebraicClosure (ZMod p))ˣ} {b} :
    b ∈ orbitMap (p ^ n • w) t x ↔ ∃ a ∈ x, ∀ i, ![a i, b i] ∈ (orbitMap ![0, p ^ n] (t ^ w i) (S.line δ (1 : (ZMod (p ^ n))))) := by
  let P (Γ : σ → (ValuedModule.Sub (S.characters n δ)) (Fin 2)) : (ValuedModule.Sub (S.characters n δ)) (σ ⊕ σ) := x.comap (selectionMatrix (ZMod (p ^ n)) .inl) ⊓
    Finset.univ.inf fun i => (Γ i).comap (selectionMatrix (ZMod (p ^ n)) ![.inl i, .inr i])
  let D (Γ) := (P Γ).map (selectionMatrix (ZMod (p ^ n)) .inr)
  have mem (Γ b) : b ∈ D Γ ↔ ∃ a ∈ x, ∀ i, ![a i, b i] ∈ Γ i := by
    have row (a i) : Sum.elim a b ∘ ![.inl i, .inr i] = ![a i, b i] := by simp [funext_iff]
    simp [D, P, Sub.mem_map_selectionMatrix, Sum.exists_fun_iff_exists_elim, Sub.mem_finset_inf,
      row]
  have row (i) : IsTranslate ![0, p ^ n * w i] t (S.line δ (1 : (ZMod (p ^ n)))) ((orbitMap ![0, p ^ n] (t ^ w i) (S.line δ (1 : (ZMod (p ^ n)))))) := by
    simpa [mul_comm (w i)] using orbit.isTranslate (w i)
  have pairs : IsTranslate (Sum.elim 0 (p ^ n • w)) t (P fun _ => (S.line δ (1 : (ZMod (p ^ n))))) (P fun i => (orbitMap ![0, p ^ n] (t ^ w i) (S.line δ (1 : (ZMod (p ^ n)))))) :=
    .inf (.comap .zero (isGraded_selectionMatrix _ fun _ => rfl))
      (.finset_inf fun i _ => (row i).comap (isGraded_selectionMatrix _ (by simp)))
  have moved : IsTranslate (p ^ n • w) t (D fun _ => (S.line δ (1 : (ZMod (p ^ n))))) (D fun i => (orbitMap ![0, p ^ n] (t ^ w i) (S.line δ (1 : (ZMod (p ^ n)))))) :=
    pairs.map (isGraded_selectionMatrix _ fun _ => rfl)
  have same : D (fun _ => (S.line δ (1 : (ZMod (p ^ n))))) = x := Sub.ext (by simp [mem, ← funext_iff])
  rw [← mem, ← moved.forth, same]
theorem exists_monoidHom_graph (orbit : HasOrbit (S.line δ (1 : (ZMod (p ^ n)))) ![0, p ^ n]) :
    ∃ f : (AlgebraicClosure (ZMod p))ˣ →* Module.End (ZMod (p ^ n)) (ValuedModule.Carrier (S.characters n δ)), ∀ t a b, ![a, b] ∈ (orbitMap ![0, p ^ n] t (S.line δ (1 : (ZMod (p ^ n))))) ↔ f t • a = b := by
  have unit (a b : (ValuedModule.Carrier (S.characters n δ))) : ![a, b] ∈ (orbitMap ![0, p ^ n] 1 (S.line δ (1 : (ZMod (p ^ n))))) ↔ a = b := by simp [orbit.forth]
  have comp (s t) (a c : (ValuedModule.Carrier (S.characters n δ))) : ![a, c] ∈ (orbitMap ![0, p ^ n] (s * t) (S.line δ (1 : (ZMod (p ^ n))))) ↔ ∃ b, ![a, b] ∈ (orbitMap ![0, p ^ n] t (S.line δ (1 : (ZMod (p ^ n))))) ∧ ![b, c] ∈ (orbitMap ![0, p ^ n] s (S.line δ (1 : (ZMod (p ^ n))))) := by
    have law : orbitMap (p ^ n • ![0, 1]) s ((orbitMap ![0, p ^ n] t (S.line δ (1 : (ZMod (p ^ n)))))) = (orbitMap ![0, p ^ n] (s * t) (S.line δ (1 : (ZMod (p ^ n))))) := by
      simpa [mul_comm s] using orbit.orbitMap_orbitMap 1
    rw [← law, mem_orbitMap_iff_exists_related orbit]
    simp [Fin.exists_fin_succ_pi, unit]
  choose g forth back using fun t a => (comp t⁻¹ t a a).1 (by simp [unit])
  have graph (t a b) : ![a, b] ∈ (orbitMap ![0, p ^ n] t (S.line δ (1 : (ZMod (p ^ n))))) ↔ g t a = b := by
    refine ⟨fun mem => ?_, fun eq => by simpa only [eq] using forth t a⟩
    simpa [unit] using (comp t t⁻¹ ..).2 ⟨a, back t a, mem⟩
  have add (t a b) : g t (a + b) = g t a + g t b := by
    simpa [graph] using add_mem (forth t a) (forth t b)
  let f (t) : Module.End (ZMod (p ^ n)) (ValuedModule.Carrier (S.characters n δ)) := (AddMonoidHom.mk' (g t) (add t)).toZModLinearMap _
  have one : f 1 = 1 := LinearMap.ext fun a => (graph ..).1 ((unit a a).2 rfl)
  have mul (s t) : f (s * t) = f s * f t :=
    LinearMap.ext fun a => (graph ..).1 ((comp ..).2 ⟨_, forth t a, forth s _⟩)
  exact ⟨⟨⟨f, one⟩, mul⟩, graph⟩
variable [NeZero n]
theorem pow_eq_zero_of_add_eq_one (base : HasOrbit (S.line δ ((p : (ZMod (p ^ n))) ^ (n - 1))) ![0, 1])
    {f : (AlgebraicClosure (ZMod p))ˣ →* Module.End (ZMod (p ^ n)) (ValuedModule.Carrier (S.characters n δ))} (graph : ∀ t a b, ![a, b] ∈ (orbitMap ![0, p ^ n] t (S.line δ (1 : (ZMod (p ^ n))))) ↔ f t • a = b)
    (s t : (AlgebraicClosure (ZMod p))ˣ) (sum : (s + t : (AlgebraicClosure (ZMod p))) = 1) : (f s + f t - 1) ^ n = 0 := by
  have point (t b) : b ∈ orbitMap ![0, 1] (t ^ p ^ n) (S.line δ ((p : (ZMod (p ^ n))) ^ (n - 1))) ↔ f t • ((p : (ZMod (p ^ n))) ^ (n - 1)) • b 0 = b 1 := by
    rw [← (base.isTranslate _).forth, mem_orbitMap_iff_exists_related (hasOrbit_diagonal base)]
    simp [graph, Fin.exists_fin_succ_pi]
  set g := f s + f t - 1
  have killed (a : (ValuedModule.Carrier (S.characters n δ))) : g • ((p : (ZMod (p ^ n))) ^ (n - 1)) • a = 0 := by
    have powers : ((s ^ p ^ n : (AlgebraicClosure (ZMod p))ˣ) + (t ^ p ^ n : (AlgebraicClosure (ZMod p))ˣ) : (AlgebraicClosure (ZMod p))) = 1 := by
      simp [← add_pow_char_pow, sum]
    have reflected : f s • ((p : (ZMod (p ^ n))) ^ (n - 1)) • a = ((p : (ZMod (p ^ n))) ^ (n - 1)) • a - f t • ((p : (ZMod (p ^ n))) ^ (n - 1)) • a := by
      simpa [point, onTuples_apply, sub_eq_add_neg] using
        Sub.mem_hom.1 (reflection_mem_hom powers) _ ((point t ![a, f t • ((p : (ZMod (p ^ n))) ^ (n - 1)) • a]).2 rfl)
    simp [g, sub_smul, add_smul, reflected]
  have power (k) (a : (ValuedModule.Carrier (S.characters n δ))) (zero : (p : (ZMod (p ^ n))) ^ k • a = 0) : g ^ k • a = 0 := by
    induction k generalizing a with
    | zero => simpa using zero
    | succ k ih =>
      obtain ⟨b, eq⟩ := smul_eq_zero_iff_exists.1 (by rwa [pow_succ', mul_smul] at zero)
      rw [pow_succ, mul_smul, ih _ (by simpa [eq, smul_comm g] using killed b)]
  exact eq_of_smul_eq_smul fun a : (ValuedModule.Carrier (S.characters n δ)) => by simp [power n a, ZMod.natCast_pow_eq_zero_of_le]
variable (S n) in
theorem exists_isTeichmullerAction {k : ℕ} {m : Profile} (multiple : p ^ k • δ = m)
    (full : ∀ μ, m μ = 0 ∨ (m μ : ℝ) = 𝔥 * μ) :
    ∃ _ : Module (WittVector p (AlgebraicClosure (ZMod p))) (ValuedModule.Carrier (S.characters n δ)), S.IsTeichmullerAction n δ := by
  let V := S.filtration n (.onAllDigits δ)
  let q := (p : ℝ≥0) ^ k
  have scaled : S.filtration n (.onAllDigits m) = q • V := by
    rw [← multiple, ← filtration_smul, ← Nat.cast_smul_eq_nsmul ℝ≥0, Nat.cast_pow]
    rfl
  have rounded : (q • V.leastSaturating).LeAlong (AddMonoidHom.mulLeft ((p : (ZMod (p ^ n))) ^ (n - 1))) (q • V) := by
    rw [← leastSaturating_pow_smul, ← scaled]
    exact S.leastSaturating_filtration_leAlong full
  have base : HasOrbit (S.line δ ((p : (ZMod (p ^ n))) ^ (n - 1))) ![0, 1] :=
    hasOrbit_line (by simpa [q, NeZero.ne p] using rounded.smul q⁻¹)
  have orbit := hasOrbit_diagonal base
  obtain ⟨f, graph⟩ := exists_monoidHom_graph orbit
  have torsion : (p : Module.End (ZMod (p ^ n)) (ValuedModule.Carrier (S.characters n δ))) ^ n = 0 := by
    simpa using (have eqStep1 := ZMod.natCast_pow_eq_zero_of_le p le_rfl; congr(algebraMap (ZMod (p ^ n)) (Module.End (ZMod (p ^ n)) (ValuedModule.Carrier (S.characters n δ))) ($eqStep1)))
  obtain ⟨φ, value⟩ := exists_ringHom_teichmuller torsion f (pow_eq_zero_of_add_eq_one base graph)
  let action := Module.compHom (ValuedModule.Carrier (S.characters n δ)) φ
  have scalar (χ : (WittVector p (AlgebraicClosure (ZMod p)))) (a : (ValuedModule.Carrier (S.characters n δ))) : χ • a = φ χ • a := rfl
  refine ⟨action, ⟨fun w t x => Set.ext fun b => ?_⟩⟩
  simp [mem_orbitMap_iff_exists_related orbit, graph, Set.mem_smul_set, diagonal_apply, funext_iff,
    scalar ((teichmuller p (t : (AlgebraicClosure (ZMod p)))) ^ _), value, -nsmul_eq_mul]
end Existence
variable [Module (WittVector p (AlgebraicClosure (ZMod p))) (S.characters n δ).Carrier]
theorem pow_smul_eq_zero (a : (ValuedModule.Carrier (S.characters n δ))) : (p : (WittVector p (AlgebraicClosure (ZMod p)))) ^ n • a = 0 := mod_cast ZModModule.char_nsmul_eq_zero _ a
namespace IsTeichmullerAction
variable [DecidableEq σ] (h : S.IsTeichmullerAction n δ)
include h
theorem hasOrbit (w : σ → ℕ) : HasOrbit x (p ^ n • w) := by
  constructor <;> simp [← SetLike.coe_set_eq, h.coe_orbitMap, -nsmul_eq_mul]
theorem smul_mem {B} (hy : y.family = S.piFiltration n B) (χ : (WittVector p (AlgebraicClosure (ZMod p)))) {b} (mem : b ∈ y) :
    χ • b ∈ y := by
  refine induction_on_teichmuller (n := n) (P := fun χ => χ • b ∈ y)
    (fun χ => ?multiple) (fun t => ?unit) (fun χ ψ hχ hψ => ?add) χ
  case multiple => simp [mul_smul, Pi.smul_def, pow_smul_eq_zero, ← Pi.zero_def]
  case unit =>
    rw [← orbitMap_of_family_eq hy, ← SetLike.mem_coe, h.coe_orbitMap 1 t]
    exact ⟨b, mem, by simp⟩
  case add => simpa [add_smul] using add_mem hχ hψ
theorem exists_graph (χ : (WittVector p (AlgebraicClosure (ZMod p)))) : ∃ Γ : (ValuedModule.Sub (S.characters n δ)) (Fin 2), ∀ a, a ∈ Γ ↔ χ • a 0 = a 1 := by
  refine induction_on_teichmuller (n := n)
    (P := fun χ => ∃ Γ : (ValuedModule.Sub (S.characters n δ)) (Fin 2),
      ∀ a, a ∈ Γ ↔ χ • a 0 = a 1)
    (fun χ => ?multiple) (fun t => ?unit) (fun χ ψ ⟨Γ, memΓ⟩ ⟨Λ, memΛ⟩ => ?add) χ
  case multiple =>
    exact ⟨S.line δ 0, by simp [mul_smul, pow_smul_eq_zero]⟩
  case unit =>
    refine ⟨orbitMap (p ^ n • ![0, 1]) t (S.line δ 1), fun a => ?_⟩
    rw [← SetLike.mem_coe, h.coe_orbitMap]
    simp [Set.mem_smul_set, Fin.exists_fin_succ_pi, funext_iff]
  case add =>
    let triples : (ValuedModule.Sub (S.characters n δ)) (Fin 3) :=
      Γ.comap (selectionMatrix (ZMod (p ^ n)) ![0, 1]) ⊓ Λ.comap (selectionMatrix (ZMod (p ^ n)) ![0, 2])
    refine ⟨triples.map !![1, 0, 0; 0, 1, 1], ?_⟩
    simp [triples, Sub.mem_map, memΓ, memΛ, Fin.exists_fin_succ_pi, funext_iff, onTuples_apply,
      Fin.sum_univ_three, add_smul]
theorem smul_subset {A B}
    (hx : x.family = S.piFiltration n A) (hy : y.family = S.piFiltration n B) {G : Matrix σ σ (WittVector p (AlgebraicClosure (ZMod p)))}
    (entries : ∀ j i, G j i ≠ 0 → ∃ k : ℕ, (p : (WittVector p (AlgebraicClosure (ZMod p)))) ^ k ∣ G j i ∧ ∀ l, A i (l + k) ≤ B j l) :
    G • (x : Set (σ → (ValuedModule.Carrier (S.characters n δ)))) ⊆ y := by
  rintro _ ⟨a, ha, rfl⟩
  rw [matrix_eq_sum_single G]
  simp only [Finset.sum_smul, single_smul]
  refine sum_mem fun j _ => sum_mem fun i _ => ?_
  obtain zero | ⟨k, ⟨χ, eq⟩, le⟩ := or_iff_not_imp_left.2 (entries j i)
  · simp [zero]
  have shear : single j i ((p : (ZMod (p ^ n))) ^ k) ∈ x.hom y := by
    rw [mem_hom_iff_leAlong, hx, hy]
    exact (S.filtration_leAlong_pow_mul fun l _ => le l).piFiltration.single_piFiltration.congr
      (by simp [← mulVec_transpose, single_mulVec_eq, ← Pi.single_smul])
  have value : Pi.single j (G j i • a i) = χ • single j i ((p : (ZMod (p ^ n))) ^ k) • a := by
    rw_mod_cast [eq, mul_comm, mul_smul, single_smul, Pi.single_smul]
  exact value ▸ h.smul_mem hy χ (Sub.mem_hom.1 shear a ha)
end IsTeichmullerAction
end ModP.SpectralMeasure
end
end


-- New.ModP.SpectralMeasure.OsculatingCurve
section
open Function Set Discrete CatZeroCone ParabolicBundle LimitBundleFiltration
  MeasureTheory RealFiltration ModP
open DigitProfile FiltrationCone
open scoped NNReal RealInnerProductSpace
noncomputable section
variable {p : ℕ} {𝔥 : ℝ≥0} {n : ℕ}
namespace ModP.SpectralMeasure
open CenteredFamily
variable (p 𝔥 n) in
abbrev IsInRange (θ : DigitProfile) : Prop := θ.IsSupportedIn (window n (1 / 𝔥) (p / 𝔥))
variable (p 𝔥) in
def parameter : Profile := (Profile.ramp (p / 𝔥)).indicator (Ioc (1 / 𝔥) (p / 𝔥))
theorem parameter_apply {μ : ℝ} (mem : μ ∈ Ioc (1 / 𝔥 : ℝ) (p / 𝔥)) :
    (parameter p 𝔥 μ : ℝ) = μ := by
  have nonneg : 0 ≤ μ := mem.1.le.trans' (by positivity)
  simp [parameter, Profile.ramp, mem, mem.2, nonneg, -mem_Ioc, -one_div]
theorem IsInRange.le_add {c c' : DigitProfile} (hc : IsInRange p 𝔥 n c)
    (le : ∀ j, ∀ μ > (0 : ℝ), (c j μ : ℝ) ≤ c' j μ + μ) :
    c ≤ c' + onAllDigits (parameter p 𝔥) :=
  le_of_forall_ne_zero fun j μ ne =>
    have mem := (hc.mem_box ne).2
    calc (c j μ : ℝ) ≤ c' j μ + μ := le j μ (mem.1.trans_le' (by positivity))
      _ = c' j μ + parameter p 𝔥 μ := by rw [parameter_apply mem]
variable [Fact p.Prime] {W : GaussianModel (AlgebraicClosure (ZMod p))} {S : SpectralMeasure W 𝔥}
  {σ : Type} [Fintype σ] {a d A : σ → DigitProfile} {E : SampleSpace → σ → ZMod (p ^ n)}
theorem inner_piFiltration_eq (h : ∀ x, IsInRange p 𝔥 n (A x)) :
    ⟪(S.piFiltration n) A, (S.piFiltration n) a⟫ = profileInner A a := by
  simp only [inner_piFiltration, inner_filtration, profileInner, (h _).logInner_eq_sum]
theorem norm_piFiltration_eq (h : ∀ x, IsInRange p 𝔥 n (A x)) :
    ‖(S.piFiltration n) A‖ = profileNorm A := by
  rw [← Real.sqrt_sq (CatZeroCone.norm_nonneg _), ← inner_self, inner_piFiltration_eq h]
namespace PolynomialCoords
variable {P : PolynomialCoords σ} {C : σ → DigitProfile} {β : ℝ}
section Weights
section Order
omit [Fintype σ]
variable (P)
theorem apply_add_sub_le_of_interlaced (h : P.IsChain Interlaced a) (b)
    (l m : Fin (P.r + 1)) (i) : a (P.coord (b, l)) (i + (m - l)) ≤ a (P.coord (b, m)) i := by
  obtain low | high := le_or_gt m l
  · have antitone : Antitone fun m => a (P.coord (b, m)) :=
      Fin.antitone_iff_succ_le.2 fun m => (h (b, m)).le
    simpa [Nat.sub_eq_zero_of_le low] using antitone low i
  obtain ⟨m, rfl⟩ := m.eq_succ_of_ne_zero high.ne_bot
  calc _ = a (P.coord (b, l)) (i + 1 + (m.castSucc - l)) := congrArg _ (by grind)
    _ ≤ a (P.coord (b, m.castSucc)) (i + 1) := apply_add_sub_le_of_interlaced h b l m.castSucc _
    _ ≤ _ := (h (b, m)).succ_le i
end Order
variable (P C) in
def HasSmallGaps : Prop := P.IsChain (fun c c' => ∀ j, ∀ μ > (0 : ℝ), (c j μ : ℝ) ≤ c' j μ + μ) C
variable (P a C β) in
def ForcesLocalParabolicDegree : Prop :=
  ∃ C' D,
    C = C' + D ∘ P.rev ∧
    P.HasSmallGaps C' ∧
    P.IsChain (· ≤ ·) D ∧
    β ≤ profileInner a C' + profileInner a D
theorem HasSmallGaps.forcesLocalParabolicDegree (h : P.HasSmallGaps C) :
    P.ForcesLocalParabolicDegree a C (profileInner a C) :=
  ⟨C, 0, by simp, h, fun _ => le_rfl, by simp⟩
theorem ForcesLocalParabolicDegree.smul (h : P.ForcesLocalParabolicDegree a C β) (c : ℝ≥0) :
    P.ForcesLocalParabolicDegree (c • a) C (c * β) :=
  let ⟨C', D, split, gaps, rises, le⟩ := h
  ⟨C', D, split, gaps, rises, by
    grw [le, profileInner_smul_left, profileInner_smul_left, mul_add]⟩
variable (P a) in
def orbitDegreeBound : ℝ := ∑ x, (P.order (P.rev x) - P.order x) * lebesgueWeight (a x)
omit [Fact p.Prime] in
theorem orbitDegreeBound_smul (c : ℝ≥0) :
    P.orbitDegreeBound (c • a) = c * P.orbitDegreeBound a := by
  simp [orbitDegreeBound, lebesgueWeight, tsum_mul_left, MeasureTheory.integral_const_mul,
    Finset.mul_sum, mul_left_comm (c : ℝ)]
theorem orbitDegreeBound_eq {ω : DigitProfile} (eq : ∀ x j μ, a x j μ ≠ 0 → (ω j μ : ℝ) = μ) :
    P.orbitDegreeBound a = profileInner a (fun x => (P.order (P.rev x) : ℝ≥0) • ω) -
      profileInner a fun x => (P.order x : ℝ≥0) • ω := by
  simp [orbitDegreeBound, profileInner, logInner_smul_right, logInner_eq_lebesgueWeight (eq _),
    sub_mul]
end Weights
variable (S P) in
abbrev taylorFlag (A : σ → DigitProfile) (s : OnePoint (ZMod (p ^ n))) :=
  ((S.piFiltration n) A).comap (P.chart s) (.of_bijective (P.chart s).bijective)
theorem taylorFlag_zero : P.taylorFlag S A (.some 0) = (S.piFiltration n) A :=
  ext fun E hE => by simp [hE, comp_def, chart_zero]
theorem taylorFlag_infty : P.taylorFlag S A .infty = (S.piFiltration n) (A ∘ P.rev) := by
  rw [← S.piFiltration_comp_comap P.rev.toEmbedding (by simp)]
  exact ext fun E hE => by simp [hE, comp_def]
open Classical in
theorem inner_taylorFlag_of_le (ha : P.IsChain (· ≤ ·) a) (s : ZMod (p ^ n)) :
    ⟪P.taylorFlag S A s, (S.piFiltration n) a⟫ = ⟪(S.piFiltration n) A, (S.piFiltration n) a⟫ := by
  have fixed : P.taylorFlag S a s = (S.piFiltration n) a := IsSelfAbsorbing.comap_eq_self_of_leAlong
    (piFiltration_leAlong (P.chart _).toLinearMap (P.le_of_chart_ne_zero s ha)) _
  nth_rw 1 [← fixed]
  exact inner_comap ..
open ValuedModule Matrix Matrix.Module WittVector Classical Pointwise
variable {t t' : (AlgebraicClosure (ZMod p))ˣ} (interlaced : P.IsChain Interlaced A)
  (s : OnePoint (ZMod (p ^ n))) (hE : Uniform E)
section Points
variable {δ : Profile} {Z : (S.characters n δ).Sub σ}
variable (P Z) in
theorem family_map_chart :
    (Z.map ((P.formAction (Units.val (frame s))))).family = Z.family.comap (P.chart s) (.of_bijective (P.chart s).bijective) := by
  have same : ⇑(P.chart s) = ((P.formAction (Units.val (frame s)))).vecMulLinear.toAddMonoidHom := funext (by simp [chart_apply])
  simp only [same, ← family_map_eq_comap]
variable [Module (WittVector p (AlgebraicClosure (ZMod p))) (S.characters n δ).Carrier]
variable (P Z) in
theorem coe_map_chart (s : OnePoint ℤ) :
    Z.map ((P.formAction (Units.val (frame (s.map (Int.castRingHom _)))))) = (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) ((frame (s.map (Int.castRingHom _))).1) • SetLike.coe Z) := by
  simp [← map_frame, ← formAction_map, Set.ext_iff, Sub.mem_map, Set.mem_smul_set, funext_iff,
    onTuples_apply, Int.cast_smul_eq_zsmul, -Int.coe_castRingHom]
variable (h : S.IsTeichmullerAction n δ) (hZ : Z.family = S.piFiltration n A)
include h hZ
theorem coe_orbitMap_map_chart : (orbitMap (p ^ n • P.order)) t (Z.map ((P.formAction (Units.val (frame (OnePoint.some 1)))))) = (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) ((frame (.some ((teichmuller p (t : (AlgebraicClosure (ZMod p))))))).1) • SetLike.coe Z) := by
  let D := !![(teichmuller p (t : (AlgebraicClosure (ZMod p)))), 0; 0, 1]
  have scale (x : (S.characters n δ).Sub σ) : (orbitMap (p ^ n • P.order)) t x = (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) D • SetLike.coe x) := by
    simp [h.coe_orbitMap, D, formAction_diagonal, -nsmul_eq_mul]
  have one : (Z.map ((P.formAction (Units.val (frame (OnePoint.some 1)))))) = (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) ((frame (.some 1)).1) • SetLike.coe Z) := by simpa using P.coe_map_chart Z (.some 1)
  have swap : D * (frame (.some 1)).1 = (frame (.some ((teichmuller p (t : (AlgebraicClosure (ZMod p))))))).1 * D := by simp [D, val_frame]
  rw [scale, one, smul_smul, ← map_mul, swap, map_mul, mul_smul, ← scale, orbitMap_of_family_eq hZ]
include interlaced
theorem formAction_smul_subset {g g' : GL (Fin 2) (WittVector p (AlgebraicClosure (ZMod p)))}
    (eq : (GeneralLinearGroup.map constantCoeff) g • ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) = (GeneralLinearGroup.map constantCoeff) g' • ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p)))) :
    (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) g.1 • SetLike.coe Z) ⊆ (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) g'.1 • SetLike.coe Z) := by
  obtain ⟨u, rfl⟩ : ∃ u, g = g' * u := ⟨_, (mul_inv_cancel_left g' g).symm⟩
  have fixes : (GeneralLinearGroup.map constantCoeff) u • ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) = (0 : (AlgebraicClosure (ZMod p))) := by
    rwa [map_mul, mul_smul, smul_left_cancel_iff] at eq
  have dvd : ↑p ∣ u.1 0 1 := by
    rw [OnePoint.smul_some_eq_ite] at fixes
    rw [natCast_dvd_iff_coeff_zero_eq_zero]
    split_ifs at fixes <;> simp_all
  have keeps : (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) u.1 • SetLike.coe Z) ⊆ Z := by
    refine h.smul_subset hZ hZ (P.coord.surjective.forall₂.2 fun (b, m) (b', l) ne => ?_)
    obtain rfl : b' = b := by_contra fun apart => ne (by simp [formAction_coord, apart])
    exact ⟨m - l, by simpa [formAction_coord] using pow_sub_dvd_substMatrix dvd l m,
      P.apply_add_sub_le_of_interlaced interlaced _ l m⟩
  grw [Units.val_mul, map_mul, mul_smul, keeps]
theorem map_chart_orbitMap
    (eq : frame (s.map ZMod.cast : OnePoint (AlgebraicClosure (ZMod p))) • ((t : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) = (t' : (AlgebraicClosure (ZMod p)))) :
    ((orbitMap (p ^ n • P.order)) t (Z.map ((P.formAction (Units.val (frame (OnePoint.some 1))))))).map ((P.formAction (Units.val (frame s)))) = (orbitMap (p ^ n • P.order)) t' (Z.map ((P.formAction (Units.val (frame (OnePoint.some 1)))))) := by
  let k := s.map fun c => (c.val : ℤ)
  let F := frame (k.map (Int.castRingHom (WittVector p (AlgebraicClosure (ZMod p)))))
  let α (t : (AlgebraicClosure (ZMod p))ˣ) := frame (.some ((teichmuller p (t : (AlgebraicClosure (ZMod p))))))
  have lift : s = k.map (Int.castRingHom _) := by cases s <;> simp [k]
  have residue (w : OnePoint (WittVector p (AlgebraicClosure (ZMod p)))) : (GeneralLinearGroup.map constantCoeff) (frame w) = frame (w.map constantCoeff) :=
    Units.ext (map_frame ..)
  have res_F : (GeneralLinearGroup.map constantCoeff) F = frame (s.map ZMod.cast) := by
    cases s <;> simp [F, k, residue, ← ZMod.natCast_val]
  have res_α (t : (AlgebraicClosure (ZMod p))ˣ) : (GeneralLinearGroup.map constantCoeff) (α t) • ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) = (t : (AlgebraicClosure (ZMod p))) := by
    simp [α, residue, frame_smul_zero, teichmuller_coeff_zero]
  have same : (GeneralLinearGroup.map constantCoeff) (F * α t) • ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) = (GeneralLinearGroup.map constantCoeff) (α t') • ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) := by
    rw [map_mul, mul_smul, res_α, res_α, res_F, eq]
  have left : ((orbitMap (p ^ n • P.order)) t (Z.map ((P.formAction (Units.val (frame (OnePoint.some 1))))))).map ((P.formAction (Units.val (frame s)))) = (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) ((F * α t).1) • SetLike.coe Z) := by
    rw [lift, coe_map_chart, coe_orbitMap_map_chart h hZ, smul_smul, ← map_mul, Units.val_mul]
  have right : (orbitMap (p ^ n • P.order)) t' (Z.map ((P.formAction (Units.val (frame (OnePoint.some 1)))))) = (P.formAction (R := WittVector p (AlgebraicClosure (ZMod p))) ((α t').1) • SetLike.coe Z) := coe_orbitMap_map_chart h hZ
  rw [← SetLike.coe_set_eq, left, right]
  exact (formAction_smul_subset interlaced h hZ same).antisymm
    (formAction_smul_subset interlaced h hZ same.symm)
end Points
theorem pow_smul_unit : p ^ n • ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) = 𝔥 • parameter p 𝔥 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, Nat.cast_pow, smul_smul, mul_div_cancel₀ _ (NeZero.ne _)]
variable (S n) in
theorem exists_isTeichmullerAction_unit [NeZero n] :
    ∃ _ : Module (WittVector p (AlgebraicClosure (ZMod p))) (S.characters n ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥)).Carrier, S.IsTeichmullerAction n ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) := by
  refine S.exists_isTeichmullerAction n pow_smul_unit fun μ => ?_
  show 𝔥 * parameter p 𝔥 μ = 0 ∨ (𝔥 * parameter p 𝔥 μ : ℝ) = 𝔥 * μ
  by_cases mem : μ ∈ Ioc (1 / 𝔥 : ℝ) (p / 𝔥)
  · exact .inr (by rw [parameter_apply mem])
  · exact .inl (by simp [parameter, mem, -mem_Ioc, -one_div])
theorem exists_smul_le_unit [NeZero 𝔥] (hA : ∀ x, IsInRange p 𝔥 n (A x)) :
    ∃ c > (0 : ℝ≥0), ∀ x, (c • A) x ≤ onAllDigits ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) := by
  obtain ⟨r, r_pos, le⟩ := exists_smul_le ⟨one_div_pos.2 (NeZero.pos 𝔥), hA⟩
  have below (x) : r • A x ≤ onAllDigits (parameter p 𝔥) := by
    simpa using IsInRange.le_add (c' := 0) ((hA x).smul r) (by simpa using le x)
  let ε := 𝔥 / (p : ℝ≥0) ^ n
  refine ⟨ε * r, by positivity [NeZero.pos 𝔥, NeZero.pos p], fun x => ?_⟩
  calc (ε * r) • A x = ε • r • A x := mul_smul ..
    _ ≤ ε • onAllDigits (parameter p 𝔥) := by grw [below]
    _ = onAllDigits ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) := rfl
section Orbit
theorem splitting_up : ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE).up = ((S.piFiltration n) fun x => (P.order x : ℝ≥0) • (𝔥 • onAllDigits (parameter p 𝔥))) E := by
  simp only [splitting, Pi.smul_apply, smul_eq_mul, mul_comm (p ^ n), mul_smul, pow_smul_unit,
    Nat.cast_smul_eq_nsmul]
  rfl
variable [NeZero n] (small : ∀ x, A x ≤ onAllDigits ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥))
include small
theorem hasOrbit : ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE).HasOrbit ((P.taylorFlag S) A (.some 1) E) := by
  obtain ⟨Z, hZ⟩ := exists_family_eq (S.piFiltration_mono (n := n) small)
  obtain ⟨_, h⟩ := exists_isTeichmullerAction_unit n S
  rw [taylorFlag, ← hZ, ← family_map_chart]
  exact (h.hasOrbit _).splitting hE
include interlaced
theorem orbitMap_chart
    (eq : frame (s.map ZMod.cast : OnePoint (AlgebraicClosure (ZMod p))) • ((t : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p))) = (t' : (AlgebraicClosure (ZMod p)))) :
    ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) (hE.comp_equiv (P.chart s))).orbitMap t ((P.taylorFlag S) A (.some 1) (P.chart s ∘ E)) =
      ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE).orbitMap t' ((P.taylorFlag S) A (.some 1) E) := by
  obtain ⟨Z, hZ⟩ := exists_family_eq (S.piFiltration_mono (n := n) small)
  obtain ⟨_, h⟩ := exists_isTeichmullerAction_unit n S
  let Z₁ := Z.map (P.formAction (frame (.some 1)).val)
  let N (t) := orbitMap (p ^ n • P.order) t Z₁
  have flag : (P.taylorFlag S) A (.some 1) = Z₁.family := by rw [family_map_chart, hZ]
  have moved : (N t).map (P.formAction (frame s).val) = N t' :=
    map_chart_orbitMap interlaced s h hZ eq
  calc _ = (N t).family (P.chart s ∘ E) := by rw [flag, family_orbitMap_apply]
    _ = (N t').family E := by rw [← moved, family_map_chart, comap_apply _ _ _ hE]
    _ = _ := by rw [flag, family_orbitMap_apply]
theorem inner_le_inner_taylorFlag_one (ha : P.IsChain (· ≤ ·) a) (hd : P.IsChain (· ≤ ·) d) :
    ⟪(S.piFiltration n) A, (S.piFiltration n) (a + d)⟫ ≤ ⟪(P.taylorFlag S) A (.some 1), (S.piFiltration n) (a + d ∘ P.rev)⟫ := by
  set y := (P.taylorFlag S) A (.some 1)
  have fixed : y.comap (P.chart .infty) (.of_bijective (P.chart _).bijective) = y :=
    ext fun E hE => by
      rw [comap_apply _ _ _ hE, ← hasOrbit hE small, ← hasOrbit (hE.comp_equiv _) small]
      exact orbitMap_chart interlaced .infty hE small
        (by simp [OnePoint.smul_some_eq_ite, val_frame])
  have reversed : ⟪y, (S.piFiltration n) (d ∘ P.rev)⟫ = ⟪y, (S.piFiltration n) d⟫ := by
    nth_rw 1 [← fixed, ← taylorFlag_infty]
    exact inner_comap ..
  calc _ = ⟪y, (S.piFiltration n) a⟫ + ⟪y, (S.piFiltration n) (d ∘ P.rev)⟫ := by
        rw [reversed, inner_taylorFlag_of_le ha, inner_taylorFlag_of_le hd, inner_piFiltration_add]
    _ ≤ _ := by grw [inner_add_inner_le, piFiltration_add]
theorem le_localParabolicDegree_orbitHNFiltration (ha : P.IsChain (· ≤ · + (𝔥 • onAllDigits (parameter p 𝔥))) a)
    (hd : P.IsChain (· ≤ ·) d) :
    ⟪(S.piFiltration n) A, (S.piFiltration n) (a + d)⟫ ≤ localParabolicDegree (s.map ZMod.cast) ((P.taylorFlag S) (a + d ∘ P.rev) s E) (Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E)) := by
  set b := fun x => (P.order x : ℝ≥0) • (𝔥 • onAllDigits (parameter p 𝔥))
  have rise (c) (l : Fin P.r) : b (P.coord (c, l.succ)) = b (P.coord (c, l.castSucc)) + (𝔥 • onAllDigits (parameter p 𝔥)) := by
    simp [b, add_smul]
  have hb : P.IsChain (· ≤ ·) b := fun i => by simp [rise]
  have increasing : P.IsChain (· ≤ ·) (a + b) := fun i =>
    (add_le_add (ha i) le_rfl).trans_eq (by rw [Pi.add_apply, rise, add_assoc, add_comm (b _)])
  let L := P.chart s ∘ E
  have hL : Uniform L := hE.comp_equiv _
  set c := a + d ∘ P.rev
  set y := (P.taylorFlag S) A (.some 1)
  let g := frame (s.map ZMod.cast : OnePoint (AlgebraicClosure (ZMod p)))
  calc _ = ⟪(S.piFiltration n) A, (S.piFiltration n) (a + b + d)⟫ - ⟪(S.piFiltration n) A, (S.piFiltration n) b⟫ := by simp [inner_piFiltration_add, add_right_comm]
    _ ≤ ⟪y, (S.piFiltration n) (c + b)⟫ - ⟪y, (S.piFiltration n) b⟫ := by
        grw [inner_le_inner_taylorFlag_one interlaced small increasing hd, add_right_comm,
          inner_taylorFlag_of_le hb]
    _ = ⟪(ConeAdd.coneAdd ((S.piFiltration n) c L) (((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hL).up)), y L⟫ - ⟪((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hL).up, y L⟫ := by
        rw [splitting_up, ← CenteredFamily.add_apply, inner_apply, inner_apply, piFiltration_add,
          inner_comm y, inner_comm y]
    _ ≤ localParabolicDegree (g • ((0 : (AlgebraicClosure (ZMod p))) : OnePoint (AlgebraicClosure (ZMod p)))) ((S.piFiltration n) c L) (Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E)) :=
        (hasOrbit hL small).inner_sub_inner_le_localParabolicDegree _
          (fun _ _ => orbitMap_chart interlaced s hE small) (splits_piFiltration ..)
    _ = _ := by
        simp [g, frame_smul_zero, L, y, hE]
theorem ForcesLocalParabolicDegree.mul_le_localParabolicDegree
    (touches : P.ForcesLocalParabolicDegree A C β) (hA : ∀ x, IsInRange p 𝔥 n (A x))
    (hC : ∀ x, IsInRange p 𝔥 n (C x)) :
    𝔥 * β ≤ localParabolicDegree (s.map ZMod.cast) ((𝔥 • (P.taylorFlag S) C s) E) (Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E)) := by
  obtain ⟨C', D, rfl, gaps, rises, le⟩ := touches
  have inside (x) : IsInRange p 𝔥 n (C' x) := (hC x).of_le (by simp)
  have drops : P.IsChain (· ≤ · + (𝔥 • onAllDigits (parameter p 𝔥))) (𝔥 • C') := fun i =>
    (smul_le_smul_of_nonneg_left ((inside _).le_add (gaps i)) zero_le).trans_eq (smul_add ..)
  have grows : P.IsChain (· ≤ ·) (𝔥 • D) := fun i j μ => mul_le_mul_right (rises i j μ) _
  calc _ ≤ 𝔥 * (⟪(S.piFiltration n) A, (S.piFiltration n) C'⟫ + ⟪(S.piFiltration n) A, (S.piFiltration n) D⟫) := by
        grw [le, inner_piFiltration_eq hA, inner_piFiltration_eq hA]
    _ = ⟪(S.piFiltration n) A, (S.piFiltration n) (𝔥 • C' + 𝔥 • D)⟫ := by
        rw [← smul_add, piFiltration_smul, CatZeroCone.inner_smul_right, inner_piFiltration_add]
    _ ≤ localParabolicDegree (s.map ZMod.cast) ((P.taylorFlag S) (𝔥 • C' + (𝔥 • D) ∘ P.rev) s E) (Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E)) :=
        le_localParabolicDegree_orbitHNFiltration interlaced s hE small drops grows
    _ = _ := by rw [Pi.smul_comp, ← smul_add, taylorFlag, piFiltration_smul, comap_smul]
theorem fibre_orbitHNFiltration : ((Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E))).fibre (s.map ZMod.cast) = (P.taylorFlag S) A s E := by
  have low (x j μ) : A x j μ ≤ (𝔥 • parameter p 𝔥) μ :=
    calc _ ≤ (((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥)) μ := small x j μ
      _ ≤ (p ^ n • ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥)) μ := le_self_nsmul zero_le (NeZero.ne (p ^ n))
      _ = _ := by rw [pow_smul_unit]
  have gaps : P.IsChain (· ≤ · + (𝔥 • onAllDigits (parameter p 𝔥))) A := fun _ j μ => (low _ j μ).trans le_add_self
  have full : ⟪(S.piFiltration n) A, (S.piFiltration n) A⟫ ≤ localParabolicDegree (s.map ZMod.cast) ((P.taylorFlag S) A s E) (Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E)) := by
    simpa using le_localParabolicDegree_orbitHNFiltration interlaced s hE small gaps (d := 0)
      fun _ => le_rfl
  have length (t) : ‖(P.taylorFlag S) A t E‖ = ‖(S.piFiltration n) A‖ := by rw [norm_apply, norm_comap]
  have short : ‖(Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E))‖ ≤ ‖(P.taylorFlag S) A s E‖ := by grw [Splitting.norm_orbitHNFiltration_le, length, length]
  exact fibre_eq_of_le_localParabolicDegree short (by rwa [length, ← inner_self])
theorem degree_orbitHNFiltration_le (hA : ∀ x, IsInRange p 𝔥 n (A x)) :
    ((Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E))).degree ≤ 𝔥 * P.orbitDegreeBound A := by
  let ω := onAllDigits (parameter p 𝔥)
  let b (x) := (P.order x : ℝ≥0) • ω
  have linear (x j μ) (ne : A x j μ ≠ 0) : (ω j μ : ℝ) = μ := parameter_apply ((hA x).mem_box ne).2
  have bound : P.orbitDegreeBound A = profileInner (A ∘ P.rev) b - profileInner A b := by
    rw [orbitDegreeBound_eq linear, profileInner, ← Equiv.sum_comp P.rev]
    simp [profileInner, b]
  have at_zero : ((Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E))).fibre (0 : (AlgebraicClosure (ZMod p))) = (S.piFiltration n) A E := by
    simpa [taylorFlag_zero] using fibre_orbitHNFiltration interlaced (.some 0) hE small
  have at_infty : ((Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E))).fibre .infty = (S.piFiltration n) (A ∘ P.rev) E := by
    simpa [taylorFlag_infty] using fibre_orbitHNFiltration interlaced .infty hE small
  calc _ ≤ localParabolicDegree (0 : (AlgebraicClosure (ZMod p))) ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE).down (Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E)) + localParabolicDegree .infty ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE).up (Splitting.orbitHNFiltration ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE) ((P.taylorFlag S) A (OnePoint.some 1) E)) :=
        (Splitting.degreeLE_add_localParabolicDegree (hasOrbit hE small)).degree_le
    _ ≤ -⟪(S.piFiltration n) A E, ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE).up⟫ + ⟪(S.piFiltration n) (A ∘ P.rev) E, ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE).up⟫ := by
        grw [localParabolicDegree_le_inner_fibre, localParabolicDegree_le_inner_fibre, at_zero,
          at_infty, (splits_piFiltration hE A).inner_eq_neg ((S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order)) hE).isOpposite]
    _ = ⟪(S.piFiltration n) (A ∘ P.rev), (S.piFiltration n) (𝔥 • b)⟫ - ⟪(S.piFiltration n) A, (S.piFiltration n) (𝔥 • b)⟫ := by
        simp only [splitting_up, inner_apply, neg_add_eq_sub, smul_comm _ 𝔥]
        rfl
    _ = _ := by
        rw [inner_piFiltration_eq hA, inner_piFiltration_eq (A := A ∘ P.rev) fun _ => hA _,
          profileInner_smul_right, profileInner_smul_right, bound, mul_sub]
end Orbit
theorem le_inner_taylorFlag_fibre_hnFiltration [NeZero n] [NeZero 𝔥]
    (interlaced : P.IsChain Interlaced A)
    (hA : ∀ x, IsInRange p 𝔥 n (A x)) {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint (AlgebraicClosure (ZMod p))}
    {s : ι → OnePoint (ZMod (p ^ n))} (nodes : ∀ i, ν i = (s i).map ZMod.cast) {C b : ι → _}
    (touches : ∀ i, P.ForcesLocalParabolicDegree A (C i) (b i))
    (hC : ∀ i x, IsInRange p 𝔥 n (C i x)) (t) :
    ∑ i, b i - P.orbitDegreeBound A ≤ ⟪P.taylorFlag S A t,
      hnFibreInUnit 𝔥 ν (fun i => P.taylorFlag S (C i) (s i)) (t.map ZMod.cast)⟫ := by
  wlog small : ∀ x, A x ≤ onAllDigits ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) generalizing A b with claim
  · obtain ⟨c, c_pos, scaled_small⟩ := exists_smul_le_unit hA
    set y := hnFibreInUnit 𝔥 ν (fun i => P.taylorFlag S (C i) (s i)) (t.map ZMod.cast)
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 c_pos)
    calc _ = ∑ i, c * b i - P.orbitDegreeBound (c • A) := by
          rw [orbitDegreeBound_smul, mul_sub, Finset.mul_sum]
      _ ≤ ⟪P.taylorFlag S (c • A) t, y⟫ :=
          claim (fun i => (interlaced i).smul c) (fun x => (hA x).smul c)
            (fun i => (touches i).smul c) scaled_small
      _ = c * ⟪P.taylorFlag S A t, y⟫ := by
          rw [taylorFlag, piFiltration_smul, comap_smul, CatZeroCone.inner_smul_left]
  rw [CatZeroCone.inner_smul_right, NNReal.coe_inv, le_inv_mul_iff₀ (mod_cast NeZero.pos 𝔥)]
  let E := uniformVariable (σ → ZMod (p ^ n))
  have hE : Uniform E := uniform_uniformVariable _
  let grading := S.splitting ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥) (p ^ n • P.order) hE
  let η := grading.orbitHNFiltration (P.taylorFlag S A (.some 1) E)
  set m := fun i => 𝔥 • P.taylorFlag S (C i) (s i)
  have contacts (i) : 𝔥 * b i ≤ localParabolicDegree (ν i) (m i E) η :=
    nodes i ▸ (touches i).mul_le_localParabolicDegree interlaced (s i) hE small hA (hC i)
  have degree : η.degree ≤ 𝔥 * P.orbitDegreeBound A :=
    degree_orbitHNFiltration_le interlaced hE small hA
  calc 𝔥 * (∑ i, b i - P.orbitDegreeBound A) ≤ parabolicDegree ν (m · E) η := by
        grw [parabolicDegree, ← contacts, degree, ← Finset.mul_sum, mul_sub]
    _ ≤ ⟪η, hnFiltration ν (m · E)⟫ :=
        parabolicDegree_le_inner_hnFiltration _ _ (isGradientOn_hnFiltration _ _).mem
    _ ≤ ⟪η.fibre (t.map ZMod.cast), (hnFiltration ν (m · E)).fibre (t.map ZMod.cast)⟫ := by
        grw [inner_hnFiltration_le_inner_fibre]
    _ = _ := by
        rw [fibre_orbitHNFiltration interlaced t hE small, ← fibre_hnFiltration_apply _ _ _ hE,
          inner_apply]
end PolynomialCoords
end ModP.SpectralMeasure
end
end

-- New.ModP.Arc.KeepArc
section
open CatZeroCone
open scoped NNReal
noncomputable section
namespace ModP.Indicator
open CenteredFamily IsSelfAbsorbing
variable {p : ℕ} [Fact p.Prime] {G : GaussianModel (AlgebraicClosure (ZMod p))} {Γ Δ : Type}
  [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {r s s' t t' : ℝ}
theorem rpow_le_rpow (le : s ≤ t) : ((p : ℝ≥0) ^ (s : ℝ)) ≤ ((p : ℝ≥0) ^ (t : ℝ)) :=
  NNReal.rpow_le_rpow_of_exponent_le (mod_cast NeZero.one_le) le
theorem rpow_pos : 0 < ((p : ℝ≥0) ^ (s : ℝ)) := NNReal.rpow_pos (NeZero.pos _)
theorem rpow_add_one : ((p : ℝ≥0) ^ ((s + 1) : ℝ)) = p * ((p : ℝ≥0) ^ (s : ℝ)) := by
  rw [NNReal.rpow_add_one (NeZero.ne _), mul_comm]
variable (s t) in
def keepArc (Y : Indicator G.M.Filtration Γ) : Indicator G.M.Filtration Γ :=
  (leastSaturating (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family)).step ((p : ℝ≥0) ^ (s : ℝ))
variable {Y Z : Indicator G.M.Filtration Γ}
theorem leastSaturating_rpow_le : leastSaturating (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family) ≤ ((p : ℝ≥0) ^ (t : ℝ)) • Y.family := by
  simpa only [smul_smul, ← rpow_add_one, sub_add_cancel] using
    leastSaturating_le (f := ((p : ℝ≥0) ^ (t - 1)) • Y.family)
theorem keepArc_le : keepArc s t Y ≤ Y :=
  step_le_of_le_coneAdd (leastSaturating_rpow_le.coneAdd_right _) rpow_pos
theorem keepArc_eq_self (long : s + 1 ≤ t) : keepArc s t Y = Y :=
  keepArc_le.antisymm <| le_step_iff.2 <| by
    refine CenteredFamily.le_trans ?_ le_leastSaturating
    exact smul_mono (rpow_le_rpow (le_sub_iff_add_le.mpr long)) (family_mono (le_refl Y))
theorem keepArc_eq_bot (lt : t < s) : keepArc s t Y = ⊥ :=
  step_eq_bot (CenteredFamily.le_trans leastSaturating_rpow_le (smul_mono le_rfl Y.le_one))
    (NNReal.rpow_lt_rpow_of_exponent_lt (mod_cast (Fact.out : p.Prime).one_lt) lt)
theorem keepArc_add_one : keepArc (s + 1) (t + 1) Y = keepArc s t Y := by
  rw [keepArc, add_sub_right_comm, rpow_add_one, rpow_add_one, mul_smul, ← pow_one (p : ℝ≥0),
    leastSaturating_pow_smul, step_smul (NeZero.ne _), pow_one, keepArc]
theorem keepArc_le_keepArc (left : s' ≤ s) (right : t ≤ t') (le : Y ≤ Z) :
    keepArc s t Y ≤ keepArc s' t' Z := by
  have weights : ((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family ≤ ((p : ℝ≥0) ^ ((t' - 1) : ℝ)) • Z.family :=
    smul_mono (rpow_le_rpow (sub_le_sub_right right 1)) (family_mono le)
  exact step_le_step weights.leastSaturating (rpow_le_rpow left)
theorem restrict_le_keepArc (kept : Y ≤ keepArc s t Y) (φ : Δ →+ Γ) :
    Y.restrict φ ≤ keepArc s t (Y.restrict φ) := by
  have weights : LeAlong φ (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family) (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • (Y.restrict φ).family) :=
    (restrict_le_iff.1 le_rfl).smul _
  exact (restrict_mono kept).trans (weights.leastSaturating.step _)
theorem step_pencil_mono (left : s' ≤ s) (right : t ≤ t') : (step ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ (s : ℝ))) ≤ (step ((pencilFibre (((p : ℝ≥0) ^ ((t' - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ (s' : ℝ))) :=
  step_le_step (pencilFibre_mono (smul_mono (rpow_le_rpow (sub_le_sub_right right 1)) (family_mono (le_refl Y)))) (rpow_le_rpow left)
theorem restrict_step_pencil_le : ((step ((pencilFibre (((p : ℝ≥0) ^ (((t + 1) - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ ((s + 1) : ℝ)))).restrict (shearHom (.id _)) ≤ (step ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ (s : ℝ))) := by
  have frobenius : LeAlong (shearHom (.id _)) ((pencilFibre (((p : ℝ≥0) ^ (((t + 1) - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) • (pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))) := by
    simpa only [add_sub_right_comm, rpow_add_one, mul_smul] using pencilFibre_smul_leAlong
  grw [frobenius.step, rpow_add_one, step_smul (NeZero.ne _)]
theorem keepArc_le_im_step_pencil : keepArc s t Y ≤ ((step ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ ((s + 1) : ℝ)))).im :=
  calc keepArc s t Y
    _ = step ((p : ℝ≥0) • leastSaturating (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family)) (p * ((p : ℝ≥0) ^ (s : ℝ))) :=
      (step_smul (NeZero.ne _)).symm
    _ ≤ ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))).im.step ((p : ℝ≥0) ^ ((s + 1) : ℝ)) := step_le_step smul_leastSaturating_le_im rpow_add_one.le
    _ = _ := step_restrict rpow_pos
theorem ker_step_pencil_le : ((step ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ (s : ℝ)))).ker ≤ keepArc s t Y ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := by
  have kernel : ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))).ker ≤
      (ConeAdd.coneAdd (leastSaturating (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family)) ((p * (p * ((p : ℝ≥0) ^ ((t - 1) : ℝ)))) • family ((ModP.Indicator.restrict Y (nsmulAddMonoidHom p))))) := by
    simpa [restrict, smul_joinAlong, mul_smul] using ker_pencilFibre_le (f := ((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family)
  exact (ker_step_le rpow_pos).trans
    ((step_le_step kernel le_rfl).trans (step_coneAdd_smul_le rpow_pos))
theorem keepArc_inf_keepArc_le_sup :
    keepArc s t Y ⊓ keepArc s' t' Y ≤ keepArc s' t Y ⊔ keepArc (s + 1) t' Y ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := by
  obtain le | left := le_total s' s
  · exact ((inf_le_left.trans (keepArc_le_keepArc le le_rfl le_rfl)).trans le_sup_left).trans le_sup_left
  obtain le | left' := le_total (s + 1) s'
  · exact ((inf_le_right.trans (keepArc_le_keepArc le le_rfl le_rfl)).trans le_sup_right).trans le_sup_left
  obtain le | right := le_total t' t
  · exact ((inf_le_right.trans (keepArc_le_keepArc le_rfl le le_rfl)).trans le_sup_left).trans le_sup_left
  obtain le | right' := le_total (t + 1) t'
  · exact ((inf_le_left.trans (keepArc_add_one.ge.trans (keepArc_le_keepArc le_rfl le le_rfl))).trans
      le_sup_right).trans le_sup_left
  have frobenius : ((step ((pencilFibre (((p : ℝ≥0) ^ ((t' - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ ((s' + 1) : ℝ)))).restrict (shearHom (.id _)) ≤ (step ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ (s' : ℝ))) :=
    (restrict_mono (step_pencil_mono le_rfl right')).trans restrict_step_pencil_le
  calc keepArc s t Y ⊓ keepArc s' t' Y
    _ ≤ ((step ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ ((s + 1) : ℝ)))).im ⊓ ((step ((pencilFibre (((p : ℝ≥0) ^ ((t' - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ ((s' + 1) : ℝ)))).im :=
      inf_le_inf keepArc_le_im_step_pencil keepArc_le_im_step_pencil
    _ ≤ ((step ((pencilFibre (((p : ℝ≥0) ^ ((t - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ (s' : ℝ)))).ker ⊔ ((step ((pencilFibre (((p : ℝ≥0) ^ ((t' - 1) : ℝ)) • Y.family))) ((p : ℝ≥0) ^ ((s + 1) : ℝ)))).ker :=
      im_inf_im_le_ker_sup_ker (step_pencil_mono left' le_rfl) (step_pencil_mono le_rfl right)
        frobenius (step_pencil_mono (by grw [left]) le_rfl)
    _ ≤ (keepArc s' t Y ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p))) ⊔ (keepArc (s + 1) t' Y ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p))) :=
      sup_le_sup ker_step_pencil_le ker_step_pencil_le
    _ = _ := (sup_sup_distrib_right ..).symm
theorem keepArc_le_sup (s) : keepArc r t Y ≤ keepArc r s Y ⊔ keepArc s t Y ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := by
  have meet : keepArc (s - 1) s Y ⊓ keepArc r t Y ≤ keepArc r s Y ⊔ keepArc (s - 1 + 1) t Y ⊔ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) :=
    keepArc_inf_keepArc_le_sup
  simpa [keepArc_eq_self, keepArc_le] using meet
theorem keepArc_inf_keepArc_le (left : t < s') (right : t' < s + 1) :
    keepArc s t Y ⊓ keepArc s' t' Y ≤ (ModP.Indicator.restrict Y (nsmulAddMonoidHom p)) := by
  grw [keepArc_inf_keepArc_le_sup, keepArc_eq_bot left, keepArc_eq_bot right, sup_idem, bot_sup_eq]
end ModP.Indicator
end
end

-- New.Lift.FibreHeight.Main
section
open NumberField ParabolicBundle ValuedModule RankModule Finset
open scoped NNReal
variable {F : Type} [Field F] [NumberField F]
theorem PoleDiscs.exists_height_fibre_harderNarasimhanFiltration_le {ι : Type} [Fintype ι]
    {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F} {r : Option ι → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) r) (A : AdelicModel F) {ν : ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (b v).map (algebraMap _ F)) (off : ↑(s : F) ∉ Set.range ν) :
    ∃ C : ℝ, ∀ {z : ι → A.M.Filtration} {R : ι → ℕ},
      (∀ v, (z v).HasIntegerJumps (R v)) →
      (∀ v, (z v).StepsIn {U | IsDefinableFrom A.steps U}) → ∀ I η,
      letI y := (harderNarasimhanFiltration ν z).fibre (s : F)
      letI ht (u) := A.height u - A.lattices.pair I u η
      letI E : ℝ := Fintype.card (Option ι) * (∑ v, R v :)
      ht y ≤ ∑ v : ι, (ht (z v) - Real.log (r v) / 2 * ‖z v‖ ^ 2) -
        Real.log (r none) / 2 * ‖y‖ ^ 2 + E * (C + Real.log E) := by
  obtain ⟨a, small⟩ := discs.exists_isSmallOnDisc
  let n := Fintype.card (Option ι)
  refine ⟨a + 3, fun {z R} jumps stepsIn I η => ?_⟩
  set ρ := ∑ v, R v
  set y := (harderNarasimhanFiltration ν z).fibre (s : F)
  let γ (v) := Real.log (r v)
  let w (k : Option ι × Fin ρ) := a - (k.2 + 1 / 2) * γ k.1
  have orders (m : ℕ) : ∑ j : Fin m, (j + 1 / 2 : ℝ) = m ^ 2 / 2 := by
    induction m <;> simp_all [Fin.sum_univ_castSucc]
    ring
  have sizes : ∑ k, w k = n * (ρ * a) - ρ ^ 2 / 2 * (γ none + ∑ v : ι, γ v) := by
    simp only [w, Fintype.sum_prod_type, sum_sub_distrib, ← sum_mul, orders]
    simp [n, ← mul_sum, mul_add]
  obtain ⟨B, inverse⟩ := discs.exists_inverse_coeffMatrix ρ
  have jump_le (v) : R v ≤ ρ := single_le_sum_of_canonicallyOrdered (mem_univ v)
  have rank_eq : n * ρ = ∑ _ : ι, ρ + ρ := by simp [n, add_mul]
  have small_marked (v : ι) : ∃ g, IsSmallOnDisc (discs.principalPart ρ) (ν v) (r v)
      (w · + (ρ - 1 / 2) * γ v) g :=
    integral v ▸ small ρ v
  obtain ⟨g, small_centre⟩ : ∃ g, IsSmallOnDisc (discs.principalPart ρ) (s : F) (r none)
      (w · + (ρ - 1 / 2) * γ none) g :=
    small ρ none
  let β (u : A.M.Filtration) (c) := A.lattices.pair I (u.shift c) η
  have capacity : A.height y - β y ρ ≤
      ∑ v : ι, (A.height (z v) - β (z v) (R v) - γ v / 2 * (‖z v‖ ^ 2 - ρ ^ 2)) -
        γ none / 2 * (‖y‖ ^ 2 - ρ ^ 2) + ∑ k, w k + ↑(n * ρ) * (3 + Real.log ↑(n * ρ)) := by
    refine A.capacity_bound discs.isSection_principalPart (card := by simp) inverse jumps stepsIn
      jump_le rank_eq small_marked off (d := 0) (capacity := by simp [γ]) small_centre ?_
    intro _ _ _ i _
    simp [(η i).shift_zero, (A.lattices i).mem_reesHom_self]
  have shifts : ∑ v, β (z v) (R v) - β y ρ =
      ∑ v, A.lattices.pair I (z v) η - A.lattices.pair I y η := by
    simp [β, ρ, A.lattices.pair_shift, sum_add_distrib, ← sum_mul]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← sum_div, sizes, Nat.cast_mul, γ, n]
    at capacity ⊢
  linear_combination capacity - shifts
end
