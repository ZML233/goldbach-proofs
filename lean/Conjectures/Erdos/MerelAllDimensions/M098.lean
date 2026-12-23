import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M095
import Conjectures.Erdos.MerelAllDimensions.M096

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Theta.NullCone.Frame
section
open Matrix Real
open scoped Matrix.Norms.Frobenius
noncomputable section
section
namespace SiegelSpace
end SiegelSpace
open SiegelSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] {M : ℕ} [NeZero M]
theorem SiegelSpace.exists_bergmanDensity_le {N : ℕ} [NeZero N] (even : Even N) (dvd : 2 * N ∣ M) :
    ∃ C ≥ 0, ∀ (τ : SiegelSpace ι) (B : σ → Sym2 ι → ℂ),
      τ.bergmanDensity B * ‖τ.thetaNull M‖ ^ (4 * (Fintype.card ι) * (Fintype.card σ) + 8) ≤
        C * exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) N) ^ (8 * ((Fintype.card ι) * (Fintype.card σ) + 1)) *
          ‖frameMinor (τ.thetaNull M) (τ.thetaNullDeriv M <| B ·)‖ ^ (2 * (Fintype.card ι)) := by
  let n : ℝ := Fintype.card (ThetaChar ι N)
  obtain ⟨C, C_nonneg, metric_le⟩ := exists_norm_bergmanCoord_le (ι := ι) even dvd
  refine ⟨C ^ (2 * (Fintype.card ι) * (Fintype.card σ)) * n ^ 4, by positivity, fun τ B ↦ ?_⟩
  set S := τ.thetaMax
  set Λ := exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) N)
  set J := ‖frameMinor (τ.thetaNull M) (τ.thetaNullDeriv M <| B ·)‖
  have S_pos : 0 < S := τ.thetaMax_pos
  have det_le : τ.imPart.det ≤ (n * Λ ^ 2) ^ 2 / S ^ 4 :=
    (le_div_iff₀' (by positivity)).2 (τ.thetaMax_pow_four_mul_det_imPart_le even)
  let K := C * Λ ^ 4 / S ^ 2
  have length_le (c : σ → ℂ) :
      ‖∑ s, c s • τ.bergmanCoord (B s)‖ ≤ K * ‖∑ s, c s • τ.thetaNullWedge M (B s)‖ := by
    simpa using metric_le τ (∑ s, c s • B s)
  have volume_le : (gramDet fun s ↦ τ.bergmanCoord (B s)) ≤ (K ^ (Fintype.card σ) * J) ^ 2 :=
    gramDet_le_mul_norm_maximalMinor (by positivity) length_le
  calc τ.bergmanDensity B * ‖τ.thetaNull M‖ ^ (4 * (Fintype.card ι) * (Fintype.card σ) + 8)
      ≤ ((K ^ (Fintype.card σ) * J) ^ 2) ^ (Fintype.card ι) * ((n * Λ ^ 2) ^ 2 / S ^ 4) ^ 2 * S ^ (4 * (Fintype.card ι) * (Fintype.card σ) + 8) := by
        rw [bergmanDensity]
        gcongr
        · exact gramDet_nonneg _
        · exact τ.posDef_im.det_pos.le
        · exact τ.norm_thetaNull_le_thetaMax ..
    _ = _ := by
        simp only [K, div_pow, mul_pow]
        field
theorem SiegelSpace.exists_bergmanDensity_pow_mul_prod_le {n : ℕ} (large : largeThetaLevel ((Fintype.card ι) + n) ∣ M)
    (m_le : (Fintype.card σ) ≤ (Fintype.card ι) ^ 2) {d : _ → ThetaChar ι 4} (parity : ∀ s, (d s).parity = s) :
    letI q := 4 ^ (Fintype.card ι) * (n + 1)
    letI b := 2 * (Fintype.card ι) * (n + 1) * (2 * (Fintype.card σ)) + (8 * n + 7)
    ∃ C : ℝ, ∀ (τ : SiegelSpace ι) (B : σ → Sym2 ι → ℂ),
      ‖τ.bergmanDensity B ^ q • ∏ s, τ.thetaNull 4 (d s)‖ * ‖τ.thetaNull M‖ ^ (4 ^ (Fintype.card ι) * b) ≤
        C * ‖frameMinor (τ.thetaNull M) (τ.thetaNullDeriv M <| B ·)‖ ^ (2 * (Fintype.card ι) * q) := by
  set q := 4 ^ (Fintype.card ι) * (n + 1)
  let k := 2 * (Fintype.card ι) + (Fintype.card σ) + n + 2
  let e := 8 * ((Fintype.card ι) * (Fintype.card σ) + 1) * q
  have succ_le (x : ℕ) : x + 1 ≤ 4 ^ x := Nat.lt_pow_self (by norm_num)
  have e_le : 2 * e ≤ 4 ^ k := calc
    _ ≤ 16 * (((Fintype.card ι) + 1) * ((Fintype.card σ) + 1)) * (4 ^ (Fintype.card ι) * (n + 1)) := by lia
    _ ≤ 16 * (4 ^ (Fintype.card ι) * 4 ^ (Fintype.card σ)) * (4 ^ (Fintype.card ι) * 4 ^ n) := by grw [succ_le, succ_le, succ_le]
    _ = 4 ^ k := by ring
  have dvd : 2 * 2 ^ (k + 1) ∣ M :=
    pow_succ' 2 _ ▸ two_pow_dvd_of_largeThetaLevel_dvd large (by lia)
  obtain ⟨C, C_nonneg, growth⟩ :=
    exists_bergmanDensity_le (ι := ι) (σ := σ) (by simp [parity_simps]) dvd
  refine ⟨C ^ q * exp ((e + 2) * (Fintype.card ι)), fun τ B ↦ ?_⟩
  have nonneg : 0 ≤ τ.bergmanDensity B := by
    unfold bergmanDensity gramDet
    positivity
  set J := frameMinor (τ.thetaNull M) (τ.thetaNullDeriv M <| B ·)
  let r := ‖∏ s, τ.thetaNull 4 (d s)‖ / ‖τ.thetaNull M‖ ^ 4 ^ (Fintype.card ι)
  set Λ := exp (τ.localHeightError (NormedField.toAbsoluteValue ℂ) (2 ^ (k + 1)))
  have paid : r * Λ ^ e ≤ exp ((e + 2) * (Fintype.card ι)) :=
    norm_prod_thetaNull_mul_pow_le (four_dvd_of_largeThetaLevel_dvd large) parity e_le
  calc _ = r * (τ.bergmanDensity B * ‖τ.thetaNull M‖ ^ (4 * (Fintype.card ι) * (Fintype.card σ) + 8)) ^ q := by
        have null_ne := τ.thetaNull_ne_zero large
        rw [norm_smul_of_nonneg (by positivity)]
        unfold r q
        field [norm_ne_zero_iff.2 null_ne]
    _ ≤ r * (C * Λ ^ (8 * ((Fintype.card ι) * (Fintype.card σ) + 1)) * ‖J‖ ^ (2 * (Fintype.card ι))) ^ q := by
        grw [growth τ B]
    _ = C ^ q * (r * Λ ^ e) * ‖J‖ ^ (2 * (Fintype.card ι) * q) := by ring
    _ ≤ _ := by grw [paid]
variable {X : Type} [TopologicalSpace X] {p : RiemannDomain X (σ → ℂ)}
theorem RiemannDomain.frameMinor_smul {κ : Type} [Fintype κ] {c : X → ℂ} {y : X → κ → ℂ}
    (hc : p.Holomorphic c) (hy : p.Holomorphic y) (x : X) :
    frameMinor (c x • y x) ((fun s ↦ RiemannDomain.fderiv p ℂ (fun x ↦ c x • y x) x (Pi.single s 1))) =
      (c x ^ 2) ^ (Fintype.card σ) • frameMinor (y x) ((fun s ↦ RiemannDomain.fderiv p ℂ y x (Pi.single s 1))) := by
  have product_rule (v) : p.fderiv ℂ (fun x ↦ c x • y x) x v =
      c x • p.fderiv ℂ y x v + p.fderiv ℂ c x v • y x := by
    simpa using! (have eqStep1 := fderiv_fun_smul (hc x).differentiableAt (hy x).differentiableAt; congr(($eqStep1) v))
  have rows (v) : wedge (c x • y x) (p.fderiv ℂ (fun x ↦ c x • y x) x v) =
      c x ^ 2 • wedge (y x) (p.fderiv ℂ y x v) := by
    simp [product_rule, smul_smul, sq]
  simp only [frameMinor, rows]
  exact maximalMinor_smul ..
theorem SiegelSpace.exists_plurisubharmonic_mul_norm_le {τ : X → SiegelSpace ι}
    (hτ : p.Holomorphic (fun x ↦ (τ x).coord)) {n : ℕ}
    (large : largeThetaLevel ((Fintype.card ι) + n) ∣ M) :
    letI θ x := (τ x).thetaNull M
    letI J x := frameMinor (θ x) ((fun s ↦ RiemannDomain.fderiv p ℂ θ x (Pi.single s 1)))
    letI q := 4 ^ (Fintype.card ι) * (n + 1)
    letI b := 2 * (Fintype.card ι) * (n + 1) * (2 * (Fintype.card σ)) + (8 * n + 7)
    ∀ x₀, J x₀ ≠ 0 → ∃ (F : X → ℂ) (C : ℝ),
      p.Plurisubharmonic (fun x ↦ ENNReal.log ‖F x‖ₑ) ∧ F x₀ ≠ 0 ∧
        ∀ x, ‖F x‖ * ‖θ x‖ ^ (4 ^ (Fintype.card ι) * b) ≤ C * ‖J x‖ ^ (2 * (Fintype.card ι) * q) := by
  have chain (x v) : p.fderiv ℂ (fun x ↦ (τ x).thetaNull M) x v =
      (τ x).thetaNullDeriv M (p.fderiv ℂ (fun x ↦ (τ x).coord) x v) := by
    simpa [Function.comp_def] using! (have eqStep1 := fderiv_comp (p x) (analyticAt_thetaNull (M := M) _).differentiableAt (hτ x).differentiableAt; congr(($eqStep1) v))
  simp only [chain]
  intro x₀ ne
  let B (x) := (fun s ↦ RiemannDomain.fderiv p ℂ (fun x ↦ (τ x).coord) x (Pi.single s 1))
  let ρ (x) := (τ x).bergmanDensity (B x)
  have independent : LinearIndependent ℂ fun s ↦ (τ x₀).bergmanCoord (B x₀ s) :=
    .map' (.of_comp ((τ x₀).thetaNullWedge M) (maximalMinor_ne_zero_iff.1 ne)) _
      (LinearMap.ker_eq_bot.2 (τ x₀).bergmanCoord_injective)
  have m_le : (Fintype.card σ) ≤ (Fintype.card ι) ^ 2 := by
    simpa [sq, Module.finrank_matrix] using independent.fintype_card_le_finrank
  have ρ_pos : 0 < ρ x₀ :=
    mul_pos (pow_pos (gramDet_pos_iff.2 independent) _) (pow_pos (τ x₀).posDef_im.det_pos 2)
  choose d parity d_ne using (τ x₀).exists_parity_eq_thetaNull_ne_zero
  obtain ⟨C, growth⟩ := exists_bergmanDensity_pow_mul_prod_le large m_le parity
  let F (x) := ρ x ^ (4 ^ (Fintype.card ι) * (n + 1)) • ∏ s, (τ x).thetaNull 4 (d s)
  refine ⟨F, C, ?_, by simp [F, ρ_pos.ne', Finset.prod_eq_zero_iff, d_ne], fun x ↦ growth ..⟩
  simp only [F, eNorm_smul, eNorm_pow, ENNReal.log_mul_add, ENNReal.log_pow]
  have power := (plurisubharmonic_log_bergmanDensity hτ).const_mul (4 ^ (Fintype.card ι) * (n + 1)).cast_nonneg
  exact fun x ↦ (power x).add_log_enorm
    (Finset.analyticAt_fun_prod _ fun s _ ↦ analyticAt_pi_iff.1 (hτ.thetaNull 4 x) (d s))
end
end
end

-- Lib.Theta.LineBundle.Point
section
open Complex Matrix Heisenberg
open scoped Real
noncomputable section
namespace SiegelSpace
structure HeisenbergGroup (ι R : Type) {A : Type} (c : A) where
  vector : ι ⊕ ι → R
  central : A
theorem HeisenbergGroup.ext {ι R A : Type} {c : A} {x y : HeisenbergGroup ι R c}
    (hp0 : x.vector = y.vector) (hp1 : x.central = y.central) : x = y := by
  cases x
  cases y
  cases hp0
  cases hp1
  rfl
namespace HeisenbergGroup
variable {ι R A : Type} [CommRing R] [CommRing A] [Algebra R A] {c : A}
instance : One (HeisenbergGroup ι R c) := ⟨⟨0, 0⟩⟩
@[simp] theorem one_vector : (1 : HeisenbergGroup ι R c).vector = 0 := rfl
@[simp] theorem one_central : (1 : HeisenbergGroup ι R c).central = 0 := rfl
instance : Inv (HeisenbergGroup ι R c) where
  inv P := ⟨-P.vector, -P.central⟩
@[simp] theorem inv_vector (P : HeisenbergGroup ι R c) : (P⁻¹).vector = -P.vector := rfl
@[simp] theorem inv_central (P : HeisenbergGroup ι R c) : (P⁻¹).central = -P.central := rfl
variable [Fintype ι] [DecidableEq ι]
instance : Mul (HeisenbergGroup ι R c) where
  mul P Q := ⟨P.vector + Q.vector,
    P.central + Q.central + c * algebraMap R A (bilinForm (-J ι ℤ) P.vector Q.vector)⟩
@[simp] theorem mul_vector (P Q : HeisenbergGroup ι R c) :
    (P * Q).vector = P.vector + Q.vector := rfl
@[simp] theorem mul_central (P Q : HeisenbergGroup ι R c) :
    (P * Q).central =
      P.central + Q.central + c * algebraMap R A (bilinForm (-J ι ℤ) P.vector Q.vector) := rfl
instance : Group (HeisenbergGroup ι R c) := .ofLeftAxioms
  (fun _ _ _ => by apply HeisenbergGroup.ext <;> (try ext) <;> simp <;> ring)
  (fun _ => by apply HeisenbergGroup.ext <;> (try ext) <;> simp)
  (fun _ => by apply HeisenbergGroup.ext <;> (try ext) <;> simp [↓bilinForm_neg_J, Pi.neg_comp, dotProduct_comm])
end HeisenbergGroup
abbrev BundlePoint (ι : Type) : Type := HeisenbergGroup ι ℝ (16 * π * I)
abbrev BundlePeriod (ι : Type) : Type := HeisenbergGroup ι ℤ (8 : ℤ)
variable {ι O : Type} (r : ℕ) (s t : ℝ) (a : ℂ) (c k : O → BundlePeriod ι)
  (η P Q : O → BundlePoint ι)
def commonScalar (_ : O) : BundlePoint ι := ⟨0, a⟩
variable [Fintype ι] [DecidableEq ι] (τ : SiegelSpace ι)
@[simp] theorem commonScalar_mul (o : O) (x : BundlePoint ι) :
    commonScalar a o * x = ⟨x.vector, a + x.central⟩ := by
  apply HeisenbergGroup.ext <;> (try ext) <;> simp [commonScalar]
def multiple : (O → BundlePoint ι) →* O → BundlePoint ι :=
  .mk' (fun P o => ⟨t • (P o).vector, t ^ 2 * (P o).central⟩) fun _ _ => by
    funext pointArg
    apply HeisenbergGroup.ext <;> (try ext) <;> simp <;> ring
@[simp] theorem multiple_one : multiple 1 P = P := by
  funext pointArg
  apply HeisenbergGroup.ext <;> (try ext) <;> simp [multiple]
@[simp] theorem multiple_multiple : multiple s (multiple t P) = multiple (s * t) P := by
  funext pointArg
  apply HeisenbergGroup.ext <;> (try ext) <;> simp [multiple, mul_pow, mul_assoc]
@[simp] theorem multiple_commonScalar :
    multiple t (commonScalar a : O → BundlePoint ι) = commonScalar (t ^ 2 * a) := by
  funext pointArg
  apply HeisenbergGroup.ext <;> (try ext) <;> simp [multiple, commonScalar]
theorem vector_multiple (n : ℕ) (o : O) : (multiple n P o).vector = n • (P o).vector :=
  Nat.cast_smul_eq_nsmul ..
theorem exp_central_multiple (n : ℕ) (o : O) :
    exp (multiple n P o).central = exp (P o).central ^ n ^ 2 := by
  simp [multiple, ← exp_nat_mul]
def period : (O → BundlePeriod ι) →* O → BundlePoint ι :=
  .mk' (fun c o => ⟨(↑) ∘ (c o).vector, (c o).central * (2 * π * I)⟩) fun _ _ => by
    funext pointArg
    apply HeisenbergGroup.ext <;> (try ext) <;> simp [bilinForm_intCast]
    ring
abbrev divisionPoint : O → BundlePoint ι := multiple (r : ℝ)⁻¹ (period c * P)
def bundleCoord (P : O → BundlePoint ι) (i : O × ThetaChar ι 4) : ℂ :=
  exp (P i.1).central * τ.thetaBasis 4 (P i.1).vector i.2
abbrev IsConjugateBundlePoint (σ : ℂ ≃+* ℂ) (τ τ' : SiegelSpace ι) (P P' : O → BundlePoint ι) :
    Prop :=
  Proportional (σ ∘ τ.bundleCoord P) (τ'.bundleCoord P')
theorem proportional_bundleCoord (o : O) :
    Proportional (τ.thetaBasis 4 (P o).vector) ((bundleCoord τ) P ⟨o, ·⟩) :=
  ⟨exp (P o).central, exp_ne_zero _, rfl⟩
variable {τ P Q} in
theorem IsConjugateBundlePoint.thetaBasis {σ τ'} (carries : IsConjugateBundlePoint σ τ τ' P Q) (o) :
    Proportional (σ ∘ τ.thetaBasis 4 (P o).vector) (τ'.thetaBasis 4 (Q o).vector) :=
  (((τ.proportional_bundleCoord P o).map σ).trans (carries.comp (o, ·))).trans
    (τ'.proportional_bundleCoord Q o).symm
theorem bundleCoord_mul (o i) : (bundleCoord τ) (η * P) (o, i) =
    exp (η o).central * (exp (P o).central *
      twistedTranslation (4 ^ 2 • -J ι ℤ) (η o).vector (τ.thetaBasis 4 · i) (P o).vector) := by
  rw [twistedTranslation_apply, map_nsmul]
  simp [bundleCoord, exp_add, add_comm (η o).vector]
  ring_nf
@[simp] theorem bundleCoord_commonScalar_mul : (bundleCoord τ) (commonScalar a * P) = exp a • (bundleCoord τ) P := by
  ext
  simp [bundleCoord, exp_add, mul_assoc]
theorem bundleCoord_one (i) : (bundleCoord τ) (1 : O → _) i = τ.thetaNull 4 i.2 := by
  simp [bundleCoord, thetaBasis]
theorem exists_bundleCoord_ne_zero (o : O) : ∃ i, (bundleCoord τ) P (o, i) ≠ 0 :=
  Function.ne_iff.1 ((τ.proportional_bundleCoord P o).ne_zero (τ.thetaBasis_four_ne_zero _))
variable {η} in
theorem bundleCoord_mul_of_mem_intVectors {o} (mem : (η o).vector ∈ intVectors _) (i) :
    (bundleCoord τ) (η * P) (o, i) = exp (η o).central * (bundleCoord τ) P (o, i) := by
  obtain ⟨z, eq : (↑) ∘ z = (η o).vector⟩ := mem
  rw [bundleCoord_mul, ← eq, bundleCoord,
    twistedTranslation_eq_self (thetaBasis_mem_thetaFunctions (by decide) i)]
@[simp] theorem bundleCoord_period_mul : (bundleCoord τ) (period c * P) = (bundleCoord τ) P := by
  ext ⟨o, i⟩
  rw [τ.bundleCoord_mul_of_mem_intVectors P ⟨_, rfl⟩]
  simp [period]
variable {τ P Q} in
theorem proportional_bundleCoord_iff :
    Proportional ((bundleCoord τ) P) ((bundleCoord τ) Q) ↔ ∃ a c, Q = commonScalar a * period c * P := by
  constructor
  ·
    intro same
    obtain ⟨η, rfl⟩ := mul_right_surjective P Q
    have torus (o) : (η o).vector ∈ intVectors _ := by
      simpa [proportional_thetaBasis_iff] using IsConjugateBundlePoint.thetaBasis (σ := 1) same o
    obtain ⟨μ, ne, eq⟩ := same
    have scale (o) : ∃ m : ℤ, (η o).central = log μ + m * (2 * π * I) := by
      obtain ⟨i, i_ne⟩ := τ.exists_bundleCoord_ne_zero P o
      rw [← exp_eq_exp_iff_exists_int, exp_log ne, ← mul_left_inj' i_ne,
        ← τ.bundleCoord_mul_of_mem_intVectors P (torus o)]
      exact congrFun eq (o, i)
    choose z torus using torus
    choose m scale using scale
    refine ⟨log μ, fun o => ⟨z o, m o⟩, congrArg (· * P) ?_⟩
    funext pointArg
    apply HeisenbergGroup.ext <;> (try ext) <;> simp [period, ← torus, scale]
  · rintro ⟨a, c, rfl⟩
    exact ⟨exp a, exp_ne_zero a, by simp [mul_assoc]⟩
variable (ι O) in
abbrev DivisionClass : Type := Quotient (α := O → BundlePeriod ι)
  { r c k := ∀ (τ : SiegelSpace ι) P,
      Proportional (τ.bundleCoord (divisionPoint r c P)) (τ.bundleCoord (divisionPoint r k P))
    iseqv :=
      ⟨fun _ _ _ => .rfl, fun h τ P => (h τ P).symm, fun h h' τ P => (h τ P).trans (h' τ P)⟩ }
variable {τ r c k P} in
theorem DivisionClass.mk_eq_mk : (⟦c⟧ : DivisionClass ι O r) = ⟦k⟧ ↔
    Proportional ((bundleCoord τ) (divisionPoint r c P)) ((bundleCoord τ) (divisionPoint r k P)) := by
  refine ⟨fun eq => Quotient.exact eq τ P, fun same => Quotient.sound fun τ' P' => ?_⟩
  simpa only [proportional_bundleCoord_iff, divisionPoint, map_mul, ← mul_assoc, mul_left_inj]
    using same
variable {r} in
def DivisionClass.divide (a : DivisionClass ι O r) (P : O → BundlePoint ι) : O → BundlePoint ι :=
  divisionPoint r a.out P
variable {r P} in
theorem bundleCoord_multiple_divide [NeZero r] (a : DivisionClass ι O r) :
    (bundleCoord τ) (multiple r (a.divide P)) = (bundleCoord τ) P := by
  simp [DivisionClass.divide, NeZero.ne]
theorem proportional_divisionPoint_out :
    Proportional ((bundleCoord τ) (DivisionClass.divide (r := r) ⟦c⟧ P)) ((bundleCoord τ) (divisionPoint r c P)) :=
  DivisionClass.mk_eq_mk.1 (Quotient.out_eq _)
end SiegelSpace
end
end

-- Lib.Lie.Root.Frame
section
open Matrix Module Submodule
noncomputable section
namespace LieLattice
variable {n : ℕ} (L : LieLattice n) (K : Type) [Field K]
structure Frame (𝔥 : Submodule K (Fin n → K) := ⊤) (m : ℕ := n) where
  H : ChevalleyLattice m
  φ : Matrix (Fin n) (Fin m) K
  isHom : H.IsHom L φ
  injective : Function.Injective φ.mulVec
  range_eq : φ.mulVecLin.range = 𝔥
variable {L K} {m : ℕ} {𝔥 𝔰 V : Submodule K (Fin n → K)} {s x y : Fin n → K} {g : GL (Fin n) K}
namespace Frame
variable (F : L.Frame K 𝔥 m)
def cartan : Submodule K (Fin n → K) := (F.H.weightSpace K {0}).map F.φ.mulVecLin
def coweight : (Fin F.H.rank → ℤ) →+ (Fin n → K) :=
  F.φ.mulVecLin.toAddMonoidHom.comp (F.H.coweight K)
variable {F} {i : Fin m} {ν : Fin F.H.rank → ℤ}
theorem mulVec_eq_sum (a : Fin m → K) : F.φ *ᵥ a = ∑ k, a k • F.φ.col k :=
  (Matrix.mulVec_eq_sum ..).trans (by simp [col])
theorem dim_le (F : L.Frame K 𝔥 m) : m ≤ n := by
  simpa using F.φ.mulVecLin.finrank_le_finrank_of_injective F.injective
theorem mulVec_mem (a : Fin m → K) : F.φ *ᵥ a ∈ 𝔥 := F.range_eq.le ⟨a, rfl⟩
theorem col_mem_range (i : Fin m) : F.φ.col i ∈ 𝔥 := mulVec_single_one F.φ i ▸ F.mulVec_mem _
theorem col_ne_zero (i : Fin m) : F.φ.col i ≠ 0 := (mulVec_injective_iff.1 F.injective).ne_zero i
theorem le_iff : 𝔥 ≤ V ↔ ∀ i, F.φ.col i ∈ V := by
  simp [← congr($F.range_eq ≤ V), range_mulVecLin, Submodule.span_le, Set.range_subset_iff]
theorem mulVec_mem_of_col_mem {a} (mem : ∀ i, a i ≠ 0 → F.φ.col i ∈ V) : F.φ *ᵥ a ∈ V := by
  refine mulVec_eq_sum a ▸ sum_mem fun i _ ↦ ?_
  obtain zero | ne := eq_or_ne (a i) 0
  · simp [zero]
  · exact V.smul_mem _ (mem i ne)
theorem col_mem_cartan_iff : F.φ.col i ∈ F.cartan ↔ F.H.wt i = 0 := by
  rw [← mulVec_single_one F.φ]
  refine F.injective.mem_set_image.trans ?_
  simp [F.H.mem_weightSpace_iff, Pi.single_apply, not_imp_not]
theorem coweight_apply (ν : Fin F.H.rank → ℤ) : F.coweight ν = F.φ *ᵥ F.H.coweight K ν := rfl
theorem coweight_mem_cartan (ν : Fin F.H.rank → ℤ) : F.coweight ν ∈ F.cartan :=
  Submodule.mem_map_of_mem (F.H.coweight_mem_weightSpace_zero ν)
theorem col_mem_degreePart : F.φ.col i ∈ L.degreePart (F.coweight ν) (F.H.degree ν i) := by
  simpa using! F.isHom.mulVec_mem_degrees (mem_degreePart.2 (F.H.coweight_lie_single ν i))
theorem le_degrees_coweight (ν : Fin F.H.rank → ℤ) : 𝔥 ≤ L.degrees (F.coweight ν) .univ :=
  F.le_iff.2 fun _ ↦ mem_degrees_of_subset col_mem_degreePart
theorem coweight_lie_col (ν : Fin F.H.rank → ℤ) (i : Fin m) :
    ⁅F.coweight ν, F.φ.col i⁆ = (F.H.degree ν i : K) • F.φ.col i :=
  mem_degreePart.1 col_mem_degreePart
theorem col_lie_opposite (i : Fin m) :
    ⁅F.φ.col i, F.φ.col (F.H.oppositeRoot i)⁆ = F.coweight (F.H.coroot i) := by
  simp only [coweight_apply, ← F.H.single_lie_opposite, F.isHom.mulVec_lie, mulVec_single_one]
theorem isNeutral_coroot (root : F.H.wt i ≠ 0) :
    L.IsNeutral (F.φ.col i) (F.coweight (F.H.coroot i)) :=
  ⟨⟨_, col_lie_opposite i⟩, by simp [coweight_lie_col, F.H.degree_coroot_self root]⟩
theorem exists_mem_autGroup_restrict (F : L.Frame K 𝔥 m) (hg : g ∈ L.autGroup K)
    (stable : ∀ x ∈ 𝔥, g.1 *ᵥ x ∈ 𝔥) : ∃ g' ∈ F.H.autGroup K, g.1 * F.φ = F.φ * g'.1 := by
  obtain ⟨C, eq⟩ : ∃ C, F.φ * C = g.1 * F.φ := exists_mul_eq_of_range_mulVecLin_le <| by
    rwa [mulVecLin_mul, LinearMap.range_comp, map_le_iff_le_comap, F.range_eq]
  have acts (x) : F.φ *ᵥ C *ᵥ x = g.1 *ᵥ F.φ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, eq]
  obtain ⟨g', rfl⟩ : IsUnit C := mulVec_injective_iff_isUnit.1 fun x y same ↦
    F.injective (mulVec_injective_iff_isUnit.2 g.isUnit (by rw [← acts, ← acts, same]))
  refine ⟨g', isHom_iff_mulVec.2 fun x y ↦ F.injective ?_, eq.symm⟩
  have aut : L.IsHom L g.1 := hg
  simp only [acts, F.isHom.mulVec_lie, aut.mulVec_lie]
theorem col_mem_degreePart_of_sub_mem {η}
    (acts : x - F.coweight η ∈ 𝔥.centralizer) (i) : F.φ.col i ∈ L.degreePart x (F.H.degree η i) :=
  mem_degreePart.2 <| (lie_eq_of_sub_mem_centralizer acts (F.col_mem_range i)).trans
    (F.coweight_lie_col η i)
variable [CharZero K]
theorem isBoundedGrading_coroot (i : Fin m) : L.IsBoundedGrading n (F.coweight (F.H.coroot i)) := by
  obtain zero | root := eq_or_ne (F.H.wt i) 0
  · exact IsNeutral.isBoundedGrading (e := 0) (by constructor <;> simp [F.H.coroot_eq_zero zero])
  · exact (isNeutral_coroot root).isBoundedGrading
theorem isSemisimpleSubalgebra (F : L.Frame K 𝔥 m) : L.IsSemisimpleSubalgebra 𝔥 := by
  simpa only [Submodule.map_top, F.range_eq] using
    F.H.isKilling.isSemisimpleSubalgebra_top.map F.isHom
abbrev conj (hg : g ∈ L.elementaryGroup 𝔥) : L.Frame K 𝔥 m :=
  { F with
    φ := g.1 * F.φ
    isHom := IsHom.mul (elementaryGroup_le_autGroup hg) F.isHom
    injective := by
      simpa [Function.comp_def] using (mulVec_injective_of_isUnit g.isUnit).comp F.injective
    range_eq := by
      rw [mulVecLin_mul, LinearMap.range_comp, F.range_eq,
        map_eq_of_mem_elementaryGroup hg F.isSemisimpleSubalgebra.ad_mem] }
theorem exists_isRetract (F : L.Frame K 𝔥 m) : ∃ π, L.IsRetract 𝔥 F.H.toLieLattice π F.φ := by
  have perfect := F.isSemisimpleSubalgebra.nondegenerate
  obtain ⟨π, eq⟩ :=
    exists_mul_eq_of_range_mulVecLin_le (perfect.range_orthogonalProj.trans F.range_eq.symm).le
  refine ⟨π, F.isSemisimpleSubalgebra, F.isHom, ext_iff_mulVec.2 fun x ↦ F.injective ?_, eq⟩
  rw [← mulVec_mulVec, mulVec_mulVec _ F.φ, eq, one_mulVec]
  exact perfect.orthogonalProj_eq_self_iff.2 (F.mulVec_mem x)
theorem isGradingElement_of_sub_mem_centralizer {S a} (graded : 𝔥 ≤ L.degrees x S)
    (acts : x - F.φ *ᵥ a ∈ 𝔥.centralizer) : F.H.IsGradingElement a S := by
  obtain ⟨π, retract⟩ := F.exists_isRetract
  have normal : x ∈ 𝔥.normalizer :=
    mem_transporter_of_sub_mem_centralizer acts le_rfl (retract.ad_mem _ (F.mulVec_mem a))
  have image : π *ᵥ x = a := by
    simpa only [mulVec_sub, retract.mulVec_mulVec_eq, sub_eq_zero] using retract.mulVec_eq_zero acts
  have intertwines : π * L.ad K x = F.H.ad K a * π :=
    ext_iff_mulVec.2 fun z ↦ by simpa [← mulVec_mulVec, image] using retract.mulVec_lie normal z
  exact top_unique fun v _ ↦
    retract.mulVec_mulVec_eq v ▸ mulVec_mem_degrees intertwines (graded (F.mulVec_mem v))
theorem exists_eq_coweight_of_le_degrees {S} (mem : s ∈ F.cartan) (graded : 𝔥 ≤ L.degrees s S) :
    ∃ ν, s = F.coweight ν := by
  obtain ⟨t, ht, rfl : F.φ *ᵥ t = s⟩ := mem
  have grading : F.H.IsGradingElement t S :=
    F.isGradingElement_of_sub_mem_centralizer graded (by simp)
  obtain ⟨ν, rfl⟩ := F.H.exists_eq_coweight ht grading
  exact ⟨ν, rfl⟩
theorem exists_eq_coweight {S} (mem : s ∈ F.cartan) (grading : L.IsGradingElement s S) :
    ∃ ν, s = F.coweight ν :=
  exists_eq_coweight_of_le_degrees mem (le_top.trans grading.ge)
theorem cartan_eq_span : F.cartan = span K (.range fun i ↦ F.coweight (F.H.coroot i)) := by
  rw [cartan, F.H.isLargeCharacteristic_of_charZero.weightSpace_zero_eq_span, map_span,
    ← Set.range_comp]
  rfl
theorem cartan_le_of_coroot (mem : ∀ i, F.coweight (F.H.coroot i) ∈ V) : F.cartan ≤ V :=
  cartan_eq_span.trans_le (span_le.2 (Set.range_subset_iff.2 mem))
theorem coweight_injective : Function.Injective F.coweight :=
  F.injective.comp F.H.coweight_injective
theorem abs_degree_le {c η} (graded : L.IsBoundedGrading c x)
    (acts : x - F.coweight η ∈ 𝔥.centralizer) (i) : |F.H.degree η i| ≤ c :=
  abs_le.2 (graded.mem_of_mem_degreePart (F.col_ne_zero i) (F.col_mem_degreePart_of_sub_mem acts i))
theorem degreeProj_mulVec (η) (j : ℤ) (a : Fin m → K) : L.degreeProj (F.coweight η) j *ᵥ F.φ *ᵥ a =
    F.φ *ᵥ fun i ↦ if F.H.degree η i = j then a i else 0 := by
  simp [F.mulVec_eq_sum, mulVec_sum, mulVec_smul,
    LieLattice.degreeProj_mulVec F.col_mem_degreePart, -mulVec_mulVec]
theorem degreeProj_mulVec_eq {η} (acts : x - F.coweight η ∈ 𝔥.centralizer) (hy : y ∈ 𝔥) (j : ℤ) :
    L.degreeProj x j *ᵥ y = L.degreeProj (F.coweight η) j *ᵥ y := by
  obtain ⟨a, rfl : F.φ *ᵥ a = y⟩ := F.range_eq.ge hy
  simp [F.mulVec_eq_sum, mulVec_sum, mulVec_smul, -mulVec_mulVec,
    LieLattice.degreeProj_mulVec (F.col_mem_degreePart_of_sub_mem acts _),
    LieLattice.degreeProj_mulVec F.col_mem_degreePart]
theorem mulVec_mem_degrees_iff {η S a} :
    F.φ *ᵥ a ∈ L.degrees (F.coweight η) S ↔ ∀ i, F.H.degree η i ∉ S → a i = 0 := by
  constructor
  ·
    intro mem i notMem
    have zero : L.degreeProj (F.coweight η) (F.H.degree η i) *ᵥ F.φ *ᵥ a = F.φ *ᵥ 0 :=
      (degreeProj_mulVec_eq_zero mem notMem).trans (mulVec_zero _).symm
    rw [F.degreeProj_mulVec] at zero
    simpa using congrFun (F.injective zero) i
  ·
    refine fun zero ↦ mulVec_mem_of_col_mem fun i ne ↦ ?_
    have degree : F.H.degree η i ∈ S := by_contra (ne <| zero i ·)
    exact mem_degrees_of_subset F.col_mem_degreePart
theorem inf_degrees_coweight (η S) :
    𝔥 ⊓ L.degrees (F.coweight η) S = (F.H.weightSpace K {α | α ⬝ᵥ η ∈ S}).map F.φ.mulVecLin := by
  have coordinates : (L.degrees (F.coweight η) S).comap F.φ.mulVecLin =
      F.H.weightSpace K {α | α ⬝ᵥ η ∈ S} := Submodule.ext fun _ ↦ mulVec_mem_degrees_iff
  rw [← coordinates, map_comap_eq, F.range_eq]
theorem isRegular_iff {η} : F.H.IsRegular η ↔ 𝔥 ⊓ L.kerAd (F.coweight η) = F.cartan := by
  have zero : L.kerAd (F.coweight η) = L.degreePart (F.coweight η) 0 :=
    Submodule.ext fun _ ↦ mem_degreePart_zero.symm
  rw [zero]
  constructor
  ·
    intro regular
    have weights : F.H.weightSpace K {α | α ⬝ᵥ η ∈ ({0} : Set ℤ)} = F.H.weightSpace K {0} :=
      le_antisymm (fun _ ha i root ↦ ha i (regular i root)) (F.H.weightSpace_mono (by simp))
    rw [inf_degrees_coweight, weights, cartan]
  ·
    intro eq i root degree
    exact root (col_mem_cartan_iff.1 (eq.le ⟨col_mem_range i, degree ▸ col_mem_degreePart⟩))
theorem isCartanIn : L.IsCartanIn 𝔥 F.cartan := by
  have commute : F.cartan ≤ F.cartan.centralizer :=
    (map_mono fun _ hx _ ↦ F.H.lie_eq_zero_of_mem_cartan hx).trans F.isHom.map_centralizer_le
  have eq : 𝔥 ⊓ L.kerAd (F.coweight 1) = F.cartan := isRegular_iff.1 F.H.isRegular_one
  have self : 𝔥 ⊓ F.cartan.centralizer = F.cartan := le_antisymm
    ((inf_le_inf_left 𝔥 (centralizer_le_kerAd (coweight_mem_cartan 1))).trans_eq eq)
    (le_inf (eq.ge.trans inf_le_left) commute)
  exact .of_span cartan_eq_span.symm self
    (Set.forall_mem_range.2 fun i ↦ (isBoundedGrading_coroot i).isSemisimple_ad)
theorem exists_ad_mul_eq (normal : x ∈ 𝔥.normalizer) : ∃ a, L.ad K x * F.φ = F.φ * F.H.ad K a :=
  have ⟨π, retract⟩ := F.exists_isRetract
  ⟨π *ᵥ x, ext_iff_mulVec.2 fun z ↦ by simpa [← mulVec_mulVec] using retract.lie_mulVec normal z⟩
theorem exists_restrict_mem_elementaryGroup (hg : g ∈ L.elementaryGroup 𝔥.normalizer) :
    ∃ s ∈ F.H.elementaryGroup (R := K) ⊤, g.1 * F.φ = F.φ * s.1 := by
  refine elementaryGroup_induction (motive := fun g =>
    ∃ s ∈ F.H.elementaryGroup (R := K) ⊤, g.1 * F.φ = F.φ * s.1)
    (fun x hx nilpotent ↦ ?_) ⟨1, one_mem _, by simp⟩ ?_ hg
  ·
    obtain ⟨a, acts⟩ := F.exists_ad_mul_eq hx
    have nilpotent' : IsNilpotent (F.H.ad K a) := nilpotent.imp fun N hN ↦
      ext_iff_mulVec.2 fun v ↦ F.injective (by simp [← pow_mul_eq_mul_pow_of_mul_eq_mul acts, hN])
    exact ⟨_, expAdUnit_mem_elementaryGroup mem_top,
      expAdUnit_mul_eq_mul nilpotent nilpotent' acts⟩
  · rintro g k ⟨s, s_mem, g_eq⟩ ⟨t, t_mem, k_eq⟩
    exact ⟨_, mul_mem s_mem t_mem, by simp [← Matrix.mul_assoc F.φ, ← g_eq, Matrix.mul_assoc, k_eq]⟩
theorem exists_elementary {g' : GL (Fin m) K} (hg' : g' ∈ F.H.elementaryGroup ⊤) :
    ∃ g ∈ L.elementaryGroup 𝔥, g.1 * F.φ = F.φ * g'.1 := by
  simpa only [Submodule.map_top, F.range_eq] using
    F.isHom.exists_mem_elementaryGroup F.H.isKilling hg'
theorem exists_mem_elementaryGroup (w : F.H.weylGroup) :
    ∃ g ∈ L.elementaryGroup 𝔥, ∀ ν, g.1 *ᵥ F.coweight ν = F.coweight (w ν) := by
  have good : F.H.IsLargeCharacteristic K := F.H.isLargeCharacteristic_of_charZero
  obtain ⟨s, hs, induces : F.H.Induces s w⟩ := good.exists_induces_weylGroup w
  obtain ⟨g, hg, eq : g.1 * F.φ = F.φ * s.1⟩ := F.exists_elementary hs
  refine ⟨g, hg, fun ν ↦ ?_⟩
  rw [coweight_apply, mulVec_mulVec, eq, ← mulVec_mulVec, induces.mulVec_coweight good,
    coweight_apply]
theorem exists_eq_conj_coweight {S} (mem : s ∈ 𝔥) (grading : L.IsGradingElement x S)
    (acts : x - s ∈ 𝔥.centralizer) :
    ∃ g, ∃ hg : g ∈ L.elementaryGroup 𝔥, ∃ η, s = (F.conj hg).coweight η := by
  obtain ⟨a, rfl : F.φ *ᵥ a = s⟩ := F.range_eq.ge mem
  have graded : F.H.IsGradingElement a S :=
    F.isGradingElement_of_sub_mem_centralizer (le_top.trans grading.ge) acts
  obtain ⟨g', hg', η, rfl : g'.1 *ᵥ F.H.coweight K η = a⟩ := F.H.exists_mulVec_coweight_eq graded
  obtain ⟨g, hg, lifts : g.1 * F.φ = F.φ * g'.1⟩ := F.exists_elementary hg'
  exact ⟨g, hg, η, by simp [coweight_apply, lifts]⟩
variable [IsAlgClosed K]
theorem exists_conj_cartan_le_kerAd (normal : x ∈ 𝔥.normalizer)
    (semisimple : Module.End.IsSemisimple (L.ad K x).mulVecLin) :
    ∃ g, ∃ hg : g ∈ L.elementaryGroup 𝔥, (F.conj hg).cartan ≤ L.kerAd x := by
  obtain ⟨a, acts⟩ := F.exists_ad_mul_eq normal
  obtain ⟨s, hs, zero : ∀ t ∈ F.H.weightSpace K {0}, F.H.ad K a *ᵥ s.1 *ᵥ t = 0⟩ :=
    F.H.exists_lie_mulVec_eq_zero_of_isSemisimple
      (isSemisimple_of_mul_eq_mul F.injective acts semisimple)
  obtain ⟨g, hg, lifts⟩ := F.exists_elementary hs
  refine ⟨g, hg, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  calc L.ad K x *ᵥ (g.1 * F.φ) *ᵥ t = F.φ *ᵥ F.H.ad K a *ᵥ s.1 *ᵥ t := by
        simp only [lifts, mulVec_mulVec, ← Matrix.mul_assoc, acts]
    _ = 0 := by rw [zero t ht, mulVec_zero]
theorem exists_conj_cartan_eq (h𝔰 : L.IsCartanIn 𝔥 𝔰) :
    ∃ g, ∃ hg : g ∈ L.elementaryGroup 𝔥, (F.conj hg).cartan = 𝔰 := by
  obtain ⟨x, hx, eq : L.kerAd x = 𝔰.centralizer⟩ := h𝔰.exists_kerAd_eq
  obtain ⟨g, hg, central⟩ := F.exists_conj_cartan_le_kerAd
    (F.isSemisimpleSubalgebra.ad_mem x (h𝔰.le hx)) (h𝔰.isSemisimple x hx)
  have le : (F.conj hg).cartan ≤ 𝔰 :=
    (le_inf isCartanIn.le (central.trans_eq eq)).trans_eq h𝔰.inf_centralizer
  exact ⟨g, hg, isCartanIn.eq_of_le h𝔰.le h𝔰.le_centralizer le⟩
end Frame
abbrev IsHom.frame {H : ChevalleyLattice n} {P : GL (Fin n) K} (hom : H.IsHom L P.1) :
    L.Frame K :=
  ⟨H, P.1, hom, mulVec_injective_of_isUnit P.isUnit,
    P.1.mulVecLin.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 P.isUnit)⟩
abbrev Frame.P (F : L.Frame K) : GL (Fin n) K :=
  { (mulVec_injective_iff_isUnit.1 F.injective).unit with val := F.φ }
theorem Frame.isGradingElement_coweight {F : L.Frame K} (ν : Fin F.H.rank → ℤ) :
    L.IsGradingElement (F.coweight ν) :=
  top_unique (le_degrees_coweight ν)
variable [CharZero K]
theorem Frame.gradingCocharacter_coweight {F : L.Frame K} (ν : Fin F.H.rank → ℤ) (u : Kˣ) :
    L.gradingCocharacter (F.coweight ν) u = F.P * F.H.cocharacter ν u * F.P⁻¹ := by
  have scaled (i) : (L.gradingCocharacter (F.coweight ν) u).1 *ᵥ F.P.1.col i =
      u.1 ^ F.H.degree ν i • F.P.1.col i :=
    gradingCocharacter_mulVec (isGradingElement_coweight ν) col_mem_degreePart
  exact Units.ext
    ((eq_conjDiagonal scaled).trans (by simp [conjDiagonal_apply, F.H.val_cocharacter]))
variable [IsAlgClosed K]
theorem IsSemisimpleSubalgebra.nonempty_frame (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (rank : finrank K 𝔥 = m := by rfl) : Nonempty (L.Frame K 𝔥 m) := by
  have := h𝔥.isKilling
  obtain ⟨H, ⟨e⟩⟩ :=
    LieAlgebra.IsKilling.exists_chevalleyLattice K h𝔥.ad_mem.toLieSubalgebra rank
  let f := h𝔥.ad_mem.toLieSubalgebra.incl.comp e.toLieHom
  let φ := LinearMap.toMatrix' f.toLinearMap
  have φ_eq : φ.mulVec = f := funext fun x ↦ by simp [φ]
  have hom : H.IsHom L φ := isHom_iff_mulVec.2 (by simp [φ_eq])
  have injective : Function.Injective φ.mulVec := φ_eq ▸ Subtype.val_injective.comp e.injective
  have range_eq : φ.mulVecLin.range = 𝔥 := by
    rw [← toLin'_apply', toLin'_toMatrix']
    exact (e.toLinearEquiv.range_comp _).trans 𝔥.range_subtype
  exact ⟨H, φ, hom, injective, range_eq⟩
theorem IsSemisimpleSubalgebra.exists_eq_coweight (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) {S s}
    (mem : s ∈ 𝔥) (grading : L.IsGradingElement x S) (acts : x - s ∈ 𝔥.centralizer := by simp) :
    ∃ F : L.Frame K 𝔥 (finrank K 𝔥), ∃ η, s = F.coweight η :=
  have ⟨F⟩ := h𝔥.nonempty_frame
  have ⟨_, hg, eq⟩ := F.exists_eq_conj_coweight mem grading acts
  ⟨F.conj hg, eq⟩
theorem IsSemisimpleSubalgebra.exists_mem_centralizer_cartan (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (normal : x ∈ 𝔥.normalizer) (semisimple : Module.End.IsSemisimple (L.ad K x).mulVecLin) :
    ∃ F : L.Frame K 𝔥 (finrank K 𝔥), x ∈ F.cartan.centralizer :=
  have ⟨F⟩ := h𝔥.nonempty_frame
  have ⟨_, hg, central⟩ := F.exists_conj_cartan_le_kerAd normal semisimple
  ⟨F.conj hg, central⟩
theorem IsSemisimpleSubalgebra.exists_mem_cartan (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (mem : x ∈ 𝔥) (semisimple : Module.End.IsSemisimple (L.ad K x).mulVecLin) :
    ∃ F : L.Frame K 𝔥 (finrank K 𝔥), x ∈ F.cartan :=
  have ⟨F, central⟩ := h𝔥.exists_mem_centralizer_cartan (h𝔥.ad_mem x mem) semisimple
  ⟨F, F.isCartanIn.inf_centralizer.le ⟨mem, central⟩⟩
theorem IsCartanIn.exists_cartan_eq (h𝔰 : L.IsCartanIn 𝔥 𝔰) (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (rank : finrank K 𝔥 = m := by rfl) : ∃ F : L.Frame K 𝔥 m, F.cartan = 𝔰 :=
  have ⟨F⟩ := h𝔥.nonempty_frame rank
  have ⟨_, hg, eq⟩ := F.exists_conj_cartan_eq h𝔰
  ⟨F.conj hg, eq⟩
theorem IsCartanIn.exists_map_eq {𝔱} (h𝔰 : L.IsCartanIn 𝔥 𝔰) (h𝔱 : L.IsCartanIn 𝔥 𝔱)
    (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) : ∃ g ∈ L.elementaryGroup 𝔥, 𝔰.map g.1.mulVecLin = 𝔱 := by
  obtain ⟨F, rfl⟩ := h𝔰.exists_cartan_eq h𝔥
  obtain ⟨g, hg, rfl⟩ := F.exists_conj_cartan_eq h𝔱
  exact ⟨g, hg, by simp [Frame.cartan, Submodule.map_comp]⟩
theorem IsCartanIn.exists_mulVec_mem (h𝔰 : L.IsCartanIn 𝔥 𝔰) (h𝔥 : L.IsSemisimpleSubalgebra 𝔥)
    (mem : x ∈ 𝔥) (semisimple : Module.End.IsSemisimple (L.ad K x).mulVecLin) :
    ∃ g ∈ L.elementaryGroup 𝔥, g.1 *ᵥ x ∈ 𝔰 := by
  obtain ⟨F, toral⟩ := h𝔥.exists_mem_cartan mem semisimple
  obtain ⟨g, hg, rfl⟩ := F.isCartanIn.exists_map_eq h𝔰 h𝔥
  exact ⟨g, hg, x, toral, rfl⟩
theorem IsSemisimpleSubalgebra.isCartanIn_inf_ker (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) {a : Fin n → K}
    (semisimple : Module.End.IsSemisimple (L.ad K a).mulVecLin) (normal : a ∈ 𝔥.normalizer)
    (commute : 𝔥 ⊓ L.kerAd a ≤ (𝔥 ⊓ L.kerAd a).centralizer) : L.IsCartanIn 𝔥 (𝔥 ⊓ L.kerAd a) := by
  obtain ⟨F, central⟩ := h𝔥.exists_mem_centralizer_cartan normal semisimple
  have eq : F.cartan = 𝔥 ⊓ L.kerAd a :=
    F.isCartanIn.eq_of_le inf_le_left commute (le_inf F.isCartanIn.le central)
  exact eq ▸ F.isCartanIn
theorem IsRegularIn.isCartanIn_of_isIdeal (regular : L.IsRegularIn V x)
    (h𝔥 : L.IsSemisimpleSubalgebra 𝔥) (ideal : 𝔥.IsIdeal V) : L.IsCartanIn 𝔥 (𝔥 ⊓ L.kerAd x) :=
  h𝔥.isCartanIn_inf_ker regular.isSemisimple (ideal.normalizes regular.mem)
    (inf_le_right.trans (regular.kerAd_le_centralizer ideal.le))
end LieLattice
end
end

-- New.Shimura.GaloisOrbit.Families.SmallVarietyThrough
section
open Set MvPolynomial IntermediateField Ramification
noncomputable section
namespace Size
structure SmallVarietyThrough {κ : Type} (S : κ → ℂ) (d X Z : ℕ) where
  t : Fin d → ℂ
  ξ : κ → ℂ
  disc : MvPolynomial (Fin d) ℤ
  place : FunctionField.PlaceOver AlgebraicNumber ℂ ℂ
  algebraicIndependent : AlgebraicIndependent ℚ t
  finrank_le : Module.finrank (adjoin ℚ (range t)) (adjoin (adjoin ℚ (range t)) (range ξ)) ≤ X
  t_mem_smallPolyRoots : ∀ j, t j ∈ smallPolyRoots X (range ξ)
  isDiscriminant : IsDiscriminant t ξ disc X
  isGenericUpTo : place.toSpecialization.IsGenericUpTo (Z + 1) (range t ∪ range ξ)
  toSpecialization_ξ : ∀ i, place.toSpecialization (ξ i) = S i
  toSpecialization_disc_ne_zero : place.toSpecialization (aeval t disc) ≠ 0
namespace SmallVarietyThrough
variable {κ : Type} {d X Z : ℕ} {S : κ → ℂ} (𝓜 : SmallVarietyThrough S d X Z)
def image (j : Fin d) : ℂ := 𝓜.place.toSpecialization (𝓜.t j)
theorem image_mem_smallPolyRoots {σ : GrowthScale} {r s : ℕ} (𝓜 : SmallVarietyThrough S d X (σ s))
    (hX : X ≤ σ r) (lt : r < s) (j : Fin d) : 𝓜.image j ∈ smallPolyRoots (σ r) (range S) := by
  simpa only [image, ← range_comp, Function.comp_def, 𝓜.toSpecialization_ξ] using
    (𝓜.isGenericUpTo.mono le_self_add subset_union_right).val_mem_smallPolyRoots
      (smallPolyRoots_mono hX subset_rfl (𝓜.t_mem_smallPolyRoots j))
theorem disc_ne_zero : 𝓜.disc ≠ 0 := ne_zero_of_map 𝓜.isDiscriminant.ne
theorem ξ_mem_integralOver (i : κ) : 𝓜.ξ i ∈ integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc) :=
  𝓜.isDiscriminant.mem_integralOver subset_rfl (𝓜.isDiscriminant.mul i)
theorem integralOver_subset_ring :
    (integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc) : Set ℂ) ⊆ 𝓜.place.ring :=
  integralOver_subset <| insert_subset (𝓜.place.inv_mem 𝓜.toSpecialization_disc_ne_zero)
    fun _ mem ↦ 𝓜.isGenericUpTo (mem_smallPolyRoots_self Z.succ_pos (.inl mem))
abbrev baseField : IntermediateField ℚ ℂ := adjoin ℚ (range 𝓜.t)
theorem finiteDimensional_adjoin_range {ι : Type} [Finite ι] {p : ι → ℂ}
    (regular : ∀ i, p i ∈ integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc)) :
    FiniteDimensional 𝓜.baseField (adjoin 𝓜.baseField (range p)) :=
  finiteDimensional_adjoin <| forall_mem_range.2 fun i ↦ isIntegral_of_mem_integralOver
    (intCast_mem _) (coordinatesOff_subset (subset_adjoin ℚ _)) (regular i)
instance [Finite κ] : FiniteDimensional 𝓜.baseField (adjoin 𝓜.baseField (range 𝓜.ξ)) :=
  𝓜.finiteDimensional_adjoin_range 𝓜.ξ_mem_integralOver
abbrev ring : Subalgebra AlgebraicNumber ℂ := regularOff AlgebraicNumber 𝓜.t 𝓜.disc 𝓜.ξ
abbrev base : Fin d → 𝓜.ring := regularOff.base
abbrev coord : κ → 𝓜.ring := regularOff.coord
abbrev Point : Type := ComplexPoint AlgebraicNumber 𝓜.ring
def pointOn {ι : Type} {p : ι → ℂ}
    (regular : ∀ i, p i ∈ integralOver ℤ (coordinatesOff 𝓜.t 𝓜.disc)) :
    ComplexPoint AlgebraicNumber (regularOff AlgebraicNumber 𝓜.t 𝓜.disc p) :=
  have le : regularOff AlgebraicNumber 𝓜.t 𝓜.disc p ≤ 𝓜.place.isAlgHomOn.subalgebra :=
    Algebra.adjoin_le <| (union_subset subset_integralOver (range_subset_iff.2 regular)).trans
      𝓜.integralOver_subset_ring
  𝓜.place.isAlgHomOn.toAlgHom le
def point : 𝓜.Point := 𝓜.pointOn 𝓜.ξ_mem_integralOver
theorem point_comp_coord : 𝓜.point ∘ 𝓜.coord = S := funext 𝓜.toSpecialization_ξ
variable [Fintype κ]
theorem finiteEtaleAway :
    Algebra.FiniteEtaleAway 𝓜.base (𝓜.disc.map (Int.castRingHom AlgebraicNumber)) :=
  (𝓜.isDiscriminant.isUnramified Algebra.subset_adjoin).finiteEtaleAway 𝓜.isDiscriminant.ne
    𝓜.algebraicIndependent.algebraicClosure
theorem isUnit_coord {i : κ} {z : 𝓜.Point} (ne : z (𝓜.coord i) ≠ 0) : IsUnit (𝓜.coord i) :=
  have inv_mem : (𝓜.ξ i)⁻¹ ∈ 𝓜.ring :=
    regularOff.mem_of_mem_adjoin_of_mem_integralOver 𝓜.finiteEtaleAway.etale
      (inv_mem (subset_adjoin _ _ (.inr ⟨i, rfl⟩)))
      (𝓜.isDiscriminant.mem_integralOver subset_rfl (𝓜.isDiscriminant.mul_inv i))
  Submonoid.isUnit_iff_and.2 ⟨mod_cast ne_zero_of_map ne, inv_mem⟩
theorem ncard_fiber_le : {z : 𝓜.Point | z ∘ 𝓜.base = 𝓜.t}.ncard ≤ X := by
  have count := finrank_adjoin_eq_ncard_orbit 𝓜.baseField Gal(ℂ/𝓜.baseField) 𝓜.ξ
  have conjugate (z : 𝓜.Point) (above : z ∘ 𝓜.base = 𝓜.t) :
      z ∘ 𝓜.coord ∈ MulAction.orbit Gal(ℂ/𝓜.baseField) 𝓜.ξ :=
    regularOff.exists_conjugate_eq_comp_coord 𝓜.finiteEtaleAway.etale above
  calc _ ≤ (MulAction.orbit Gal(ℂ/𝓜.baseField) 𝓜.ξ).ncard := ncard_le_ncard_of_injOn _ conjugate
        (fun _ hz _ hz' ↦ regularOff.point_ext 𝓜.isDiscriminant.ne (Eq.trans hz (Eq.symm hz')))
        (finite_of_ncard_pos (Module.finrank_pos.trans_eq count))
    _ ≤ X := count ▸ 𝓜.finrank_le
end SmallVarietyThrough
end Size
end
end

-- New.Shimura.GaloisOrbit.Families.NearlySuperharmonic
section
open InnerProductSpace MeasureTheory Metric MvPolynomial Real Set SeveralVariables
variable {ι : Type} [Fintype ι] {σ : GrowthScale} {s t : ℕ}
namespace UniversalCover
variable {p : UniversalCover ι} {G : Subgroup (deck p)} {x y : p.Y} {a b : ι → ℂ}
theorem sublevelSet_mono (le : s ≤ t) : p.sublevelSet (σ s) ⊆ p.sublevelSet (σ t) := fun _ ↦
  .imp_right (·.trans (pow_le_pow_right₀ one_le_two (σ.mono le)))
variable (p) in
structure IsDiscBelow (T : ℕ) (c : ℂ → p.Y) : Prop where
  isHolomorphicAt : ∀ u ∈ ball 0 1, p.IsHolomorphicAt c u
  mapsTo : MapsTo (p ∘ c) (ball 0 1) (p.sublevelSet T)
theorem IsDiscBelow.smul {T : ℕ} {c : ℂ → p.Y} (hc : p.IsDiscBelow T c) (γ : deck p) :
    p.IsDiscBelow T (γ • c ·) :=
  have same : p ∘ (γ • c ·) = p ∘ c := funext fun _ ↦ deck.proj_smul ..
  { isHolomorphicAt u hu := ⟨(hc.isHolomorphicAt u hu).continuousAt.const_smul γ,
      same ▸ (hc.isHolomorphicAt u hu).analyticAt⟩
    mapsTo := same ▸ hc.mapsTo }
theorem IsDiscBelow.const {T : ℕ} (hx : p x ∈ p.sublevelSet T) : p.IsDiscBelow T fun _ ↦ x :=
  ⟨fun _ _ ↦ ⟨continuousAt_const, analyticAt_const⟩, fun _ _ ↦ hx⟩
variable (p) in
def IsNearlySuperharmonicBelow (T : ℕ) (f : p.Y → ℝ) : Prop :=
  ∀ c, p.IsDiscBelow T c → IsNearlySuperharmonic (T : ℝ)⁻¹ (f ∘ c)
variable (bounded : p.discr ∈ Size.smallPolysOver (σ s) ∅ ι)
include bounded
theorem ball_subset_sublevelSet (ha : a ∈ p.sublevelSet (σ s)) (ht : s + 2 ≤ t) :
    ball a (2 ^ σ (s + 4))⁻¹ ⊆ p.sublevelSet (σ t) := fun ξ hξ ↦ by
  obtain ⟨off, doubles : p.discr.exhaustion ξ ≤ 2 * 2 ^ σ s⟩ :=
    Size.exhaustion_le_of_mem_closedBall bounded ha.1 ha.2 (ball_subset_closedBall hξ)
  refine sublevelSet_mono ht ⟨off, doubles.trans ?_⟩
  exact_mod_cast (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)))) : 2 * 2 ^ σ s ≤ 2 ^ σ (s + 2))
theorem add_exhaustion_le_pow_div (off : aeval a p.discr ≠ 0) {r} (le : 2 ^ σ s ≤ r)
    (norm_le : ‖a‖ ≤ r) : r + p.discr.exhaustion a ≤ r ^ (σ s + 3) / ‖aeval a p.discr‖ := by
  let q := r ^ (σ s + 2) / ‖aeval a p.discr‖
  have four_le : 2 ^ 2 ≤ r := le.trans' (pow_le_pow_right₀ one_le_two (σ.two_le s))
  have Δ_le : ‖aeval a p.discr‖ ≤ r ^ (σ s + 1) := by
    grw [bounded.norm_aeval_le (by linarith) norm_le, pow_succ', ← le]
    simp
  have r_le : r ≤ q := by grw [le_div_iff₀ (norm_pos_iff.2 off), Δ_le, ← pow_succ']
  have inv_le : ‖aeval a p.discr‖⁻¹ ≤ q := by
    unfold q
    grw [← one_le_pow₀ (show 1 ≤ r by linarith), one_div]
  calc r + (2 + ‖a‖ + ‖aeval a p.discr‖⁻¹) ≤ 2 ^ 2 * q := by linarith
    _ ≤ r * q := by gcongr
    _ = _ := by ring
theorem harnack_of_mem_sublevelSet {h : (ι → ℂ) → ℝ} (mem : ∀ ξ, h ξ ∈ Icc 0 (σ s : ℝ))
    (along : ∀ g, AnalyticOnNhd ℂ g (ball 0 1) → MapsTo g (ball 0 1) (p.sublevelSet (σ (s + 30))) →
      IsNearlySuperharmonic (σ (s + 30) : ℝ)⁻¹ (h ∘ g))
    (ha : a ∈ p.sublevelSet (σ s)) (hb : b ∈ p.sublevelSet (σ s)) : h a ≤ h b + 3 := by
  let w : ℂ := 2 ^ σ (s + 12)
  let ℓ (v : ℂ) := a + v • w⁻¹ • (b - a)
  obtain ⟨ℓ_zero, ℓ_eq⟩ : ℓ 0 = a ∧ ℓ w = b := by simp [ℓ, w]
  have line (v) : AnalyticAt ℂ ℓ v := by fun_prop
  have norm_w : ‖w‖ = 2 ^ σ (s + 12) := by simp [w]
  have a_le : 1 + ‖a‖ ≤ 2 ^ σ s := (p.discr.one_add_norm_le_exhaustion a).trans ha.2
  have b_le : 1 + ‖b‖ ≤ 2 ^ σ s := (p.discr.one_add_norm_le_exhaustion b).trans hb.2
  have speed : ‖w⁻¹ • (b - a)‖ ≤ (2 ^ σ (s + 10))⁻¹ := by
    grw [norm_smul, norm_inv, norm_w, show ‖b - a‖ ≤ 2 * 2 ^ σ s by linarith [norm_sub_le b a]]
    field_simp
    exact_mod_cast (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)))))
  have slow (v e) : dist (ℓ v) (ℓ e) ≤ dist v e * (2 ^ σ (s + 10))⁻¹ := by
    grw [← speed, dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, dist_eq_norm]
  have dist_le (v e) : dist (ℓ v) (ℓ e) ≤ dist v e :=
    (slow v e).trans (mul_le_of_le_one_right dist_nonneg (by bound))
  let U := ℓ ⁻¹' p.sublevelSet (σ (s + 30))
  have centre : ball 0 (3 * σ s) ⊆ U := fun v hv ↦ by
    refine ball_subset_sublevelSet bounded ha (by omega) (mem_ball.2 ?_)
    grw [← ℓ_zero, slow, mem_ball.1 hv]
    field_simp
    exact_mod_cast (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; apply GrowthScale.le_two_pow_of_le; (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)))))
  let G (v) := (2 ^ σ s * v) ^ (σ s + 3) / aeval (ℓ v) p.discr
  have hG : AnalyticOnNhd ℂ G U := fun v hv ↦
    .div (by fun_prop) ((AnalyticOnNhd.eval_mvPolynomial _ _ trivial).comp (line v)) hv.1
  have large (v) (hv : v ∈ U \ ball 0 1) :
      ‖v‖ ≤ ‖G v‖ ∧ (‖G v‖ ≤ 2 ^ σ (s + 20) → ball v (2 ^ σ (s + 24))⁻¹ ⊆ U) := by
    have far : 1 ≤ ‖v‖ := by simpa using hv.2
    have norm_le : ‖ℓ v‖ ≤ ‖a‖ + ‖v‖ :=
      norm_le_norm_add_const_of_dist_le (by simpa [ℓ_zero] using dist_le v 0)
    have le_r : ‖a‖ + ‖v‖ ≤ 2 ^ σ s * ‖v‖ := by linear_combination ‖a‖ * far + a_le * ‖v‖
    have le_G : 2 ^ σ s * ‖v‖ + p.discr.exhaustion (ℓ v) ≤ ‖G v‖ := by
      simpa [G] using add_exhaustion_le_pow_div bounded hv.1.1 (by simpa) (norm_le.trans le_r)
    have := norm_nonneg a
    refine ⟨by linarith [p.discr.exhaustion_pos (ℓ v)], fun G_le e he ↦ ?_⟩
    have low : ℓ v ∈ p.sublevelSet (σ (s + 20)) := ⟨hv.1.1, by linarith⟩
    exact ball_subset_sublevelSet (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) low (by omega) ((dist_le e v).trans_lt he)
  have small : ‖G w‖ ^ σ s ≤ 2 ^ σ (s + 20) := by
    grw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_two, norm_w, ℓ_eq, div_eq_mul_inv,
      (p.discr.inv_norm_aeval_le_exhaustion b).trans hb.2]
    exact_mod_cast (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)))))
  have error : (σ (s + 30) : ℝ)⁻¹ * σ s *
      (64 * (log (2 ^ σ (s + 20) / (2 ^ σ (s + 24))⁻¹) + 2) ^ 2 + 1) ≤ 1 := by
    grw [div_inv_eq_mul, ← pow_add, log_pow, log_two_le_one, mul_one, mul_assoc]
    exact inv_mul_le_one_of_le₀ (σ.le_cast_size_of_level_le (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.pow_le_cast); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.add_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; exact GrowthScale.le_dim_of_le_add_two (by omega); positivity; positivity; (with_reducible exact GrowthScale.one_le_cast _ _); positivity))) le_rfl) (by positivity)
  have w_mem : w ∈ U \ ball 0 1 :=
    ⟨sublevelSet_mono le_self_add (ℓ_eq ▸ hb), by simpa [norm_w] using by bound⟩
  simpa [ℓ_zero, ℓ_eq] using IsNearlySuperharmonic.harnack (F := h ∘ ℓ) (U := U)
    (fun g hg ↦ along _ fun z hz ↦ (line _).comp (hg z hz)) (σ.two_le s)
    (inv_pos.2 (σ.cast_pos _)) (fun _ ↦ mem _) centre hG
    (one_lt_pow₀ one_lt_two (Nat.ne_zero_of_lt (σ.two_le _))) ⟨by positivity, by bound⟩
    large error w_mem small
theorem harnack_of_invariant {f : p.Y → ℝ} (invariant : ∀ (γ : deck p) y, f (γ • y) = f y)
    (mem : ∀ y, f y ∈ Icc 0 (σ s : ℝ))
    (superharmonic : p.IsNearlySuperharmonicBelow (σ (s + 30)) f)
    (hx : p x ∈ p.sublevelSet (σ s)) (hy : p y ∈ p.sublevelSet (σ s)) : f x ≤ f y + 3 := by
  have := Nonempty.intro x
  let h := f ∘ p.toFun.invFun
  have h_eq (y) : h (p y) = f y := by
    obtain ⟨γ, moves⟩ := p.exists_smul_eq (Function.invFun_eq ⟨y, rfl⟩)
    exact (congrArg f moves).symm.trans (invariant γ y)
  rw [← h_eq, ← h_eq]
  refine harnack_of_mem_sublevelSet bounded (fun _ ↦ mem _) (fun β hβ low ↦ ?_) hx hy
  have centre : (0 : ℂ) ∈ ball 0 1 := mem_ball_self one_pos
  obtain ⟨z, hz⟩ := p.range_eq.ge (low centre).1
  obtain ⟨c, hc, above, -⟩ :=
    exists_lift isOpen_ball (convex_ball 0 1) hβ (fun u hu ↦ (low hu).1) centre hz
  have lifts {u} (hu : u ∈ closedBall 0 2⁻¹) : h (β u) = f (c u) :=
    above (closedBall_subset_ball (by norm_num) hu) ▸ h_eq _
  exact (superharmonic c ⟨hc, low.congr above.symm⟩).of_le_add (by positivity) le_rfl
    (fun u hu ↦ by simp [lifts hu]) (by simp [lifts])
theorem joinedIn_sublevelSet (card : Fintype.card ι ≤ σ.dim s)
    (hx : p x ∈ p.sublevelSet (σ s)) (hy : p y ∈ p.sublevelSet (σ s)) :
    JoinedIn (p ⁻¹' p.sublevelSet (σ (s + 28))) x y := by
  have low {ξ} (hξ : ξ ∈ p.sublevelSet (σ s)) :
      p.discr.smoothExhaustion ξ ≤ 2 ^ σ (s + 22) := by
    grw [smoothExhaustion_le, hξ.2]
    · exact_mod_cast (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_two_pow); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl)))
    · exact (exhaustion_pos ..).le
  have joined : JoinedIn {z | p.discr.smoothExhaustion (p z) ≤ 2 ^ σ (s + 22)} x y :=
    p.isQuotientCoveringMap.isCoveringMap.joinedIn_sublevel
      (smooth := p.discr.contDiffOn_smoothExhaustion) (isOpen := p.discr.isOpen_eval_ne_zero)
      (critical := fun _ ↦ Size.smoothExhaustion_lt_of_critical bounded card)
      (proper := p.discr.isCompact_smoothExhaustion_le) (low hx) (low hy)
  refine joined.mono fun z hz ↦ ⟨p.eval_discr_ne_zero z, ?_⟩
  obtain ⟨inv_le, norm_le⟩ := norm_le_of_smoothExhaustion_le (by bound) hz
  show 2 + ‖p z‖ + ‖eval (p z) p.discr‖⁻¹ ≤ _
  grw [inv_le, norm_le]
  exact_mod_cast (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_two_pow); (with_reducible apply GrowthScale.add_le_two_pow); apply GrowthScale.le_two_pow_of_le; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)); (with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)))))
theorem exists_abs_sub_translate_lt [G.FiniteIndex] (degree_le : G.index ≤ σ s)
    {F : p.Y → ℝ} (nonneg : ∀ y, 0 ≤ F y) (invariant : ∀ (γ : G) y, F (γ • y) = F y)
    (superharmonic : p.IsNearlySuperharmonicBelow (σ (s + 40)) F)
    (hx : p x ∈ p.sublevelSet (σ s)) (hy : p y ∈ p.sublevelSet (σ s))
    (range : F y ∈ Icc 25 (σ s : ℝ)) : ∃ z : (deck p ⧸ G), |F y - translate F z x| < 25 := by
  have := Fintype.ofFinite (deck p ⧸ G)
  set a := F y
  let h (m : ℝ) (y) := ∑ z : (deck p ⧸ G), min (translate F z y) m
  have close (m) (hm : |m - a| ≤ 25) {u v} (hu : p u ∈ p.sublevelSet (σ s))
      (hv : p v ∈ p.sublevelSet (σ s)) : h m u ≤ h m v + 3 := by
    obtain ⟨m_nonneg, m_le⟩ : 0 ≤ m ∧ m ≤ σ s + 25 := by grind
    have permutes (γ : deck p) (y) : h m (γ • y) = h m y :=
      (Fintype.sum_equiv (MulAction.toPerm γ) _ _ (by simp [translate_smul invariant])).symm
    have mem (y) : h m y ∈ Icc 0 (σ (s + 10) : ℝ) := by
      refine ⟨Finset.sum_nonneg fun _ _ ↦ le_min (nonneg _) m_nonneg, ?_⟩
      calc h m y ≤ ∑ _z : (deck p ⧸ G), m := Finset.sum_le_sum fun _ _ ↦ min_le_right ..
        _ = G.index * m := by simp [Subgroup.index_eq_card]
        _ ≤ σ s * (σ s + 25) := by gcongr
        _ ≤ σ (s + 10) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; positivity))
    have along : p.IsNearlySuperharmonicBelow (σ (s + 40)) (h m) := fun c hc ↦
      .sum fun z _ ↦ (superharmonic _ (hc.smul _)).min_const (by positivity) m_nonneg
    exact harnack_of_invariant (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) permutes mem along
      (sublevelSet_mono le_self_add hu) (sublevelSet_mono le_self_add hv)
  let tent (v : ℝ) := 2 * min v a - min v (a - 25) - min v (a + 25)
  have tent_eq (v) : tent v = max 0 (25 - |a - v|) := by grind
  let S (y) := ∑ z : (deck p ⧸ G), tent (translate F z y)
  have sum_eq (u) : S u = 2 * h a u - h (a - 25) u - h (a + 25) u := by
    simp [S, tent, h, Finset.mul_sum]
  have peak : 25 ≤ S y := calc
    25 = tent (translate F ((1 : deck p) : (deck p ⧸ G)) y) := by
      simp [tent_eq, translate_mk invariant, a]
    _ ≤ S y := Finset.single_le_sum (f := fun z ↦ tent (translate F z y))
      (fun _ _ ↦ by simp [tent_eq]) (Finset.mem_univ _)
  by_contra! far
  have zero : S x = 0 := by simp [S, tent_eq, far]
  linarith [sum_eq x, sum_eq y, close a (by simp) hy hx, close (a - 25) (by simp) hx hy,
    close (a + 25) (by simp) hx hy]
theorem inv_le_of_isNearlySuperharmonic [G.FiniteIndex] (card : Fintype.card ι ≤ σ.dim s)
    (degree_le : G.index ≤ σ s) {g : p.Y → ℝ} (nonneg : ∀ y, 0 ≤ g y)
    (continuous : Continuous g) (superharmonic : p.IsNearlySuperharmonicBelow (σ (s + 68)) g)
    (preserves : ∀ (γ : G) y, p y ∈ p.sublevelSet (σ (s + 68)) →
      (σ (s + 68) : ℝ)⁻¹ ≤ g y → (σ (s + 68) : ℝ)⁻¹ ≤ g (γ • y) → ∀ z, g (γ • z) = g z)
    (hx : p x ∈ p.sublevelSet (σ s)) (hy : p y ∈ p.sublevelSet (σ s)) (large : σ (s + 68) ≤ g x) :
    (σ (s + 68) : ℝ)⁻¹ ≤ g y := by
  let F (y) := (⨆ γ : G, g (γ • y)) + 3
  have η_le : (σ (s + 68) : ℝ)⁻¹ ≤ 1 := Nat.cast_inv_le_one _
  have F_nonneg (y) : 0 ≤ F y := add_nonneg (iSup_nonneg fun _ ↦ nonneg _) zero_le_three
  have invariant (γ : G) (y) : F (γ • y) = F y := by
    simpa [F, mul_smul] using (mul_right_surjective γ).iSup_comp fun δ ↦ g (δ • y)
  have along : p.IsNearlySuperharmonicBelow (σ (s + 68)) F := fun c hc ↦ by
    refine .iSup_add_three (fun γ : G ↦ superharmonic _ (hc.smul γ)) ⟨by positivity, η_le⟩
      (fun _ _ ↦ nonneg _) fun γ δ le le' u ↦ ?_
    have moves (y : p.Y) : (γ * δ⁻¹) • δ • y = γ • y := by simp [mul_smul]
    have equal : g ((γ * δ⁻¹) • δ • c u) = g (δ • c u) :=
      preserves _ (δ • c 0) ((hc.smul δ).mapsTo (by simp)) le' (by rwa [moves]) _
    rwa [moves] at equal
  have attains (y) (low : p y ∈ p.sublevelSet (σ (s + 28))) (le : (σ (s + 68) : ℝ)⁻¹ ≤ g y) :
      F y = g y + 3 := by
    have greatest (γ : G) : g (γ • y) ≤ g y := le_of_not_gt fun lt ↦ lt.ne' <|
      preserves γ y (sublevelSet_mono (by omega) low) le (le.trans lt.le) y
    exact congrArg (· + 3) (IsGreatest.csSup_eq ⟨⟨1, by simp⟩, forall_mem_range.2 greatest⟩)
  by_contra! lt
  obtain ⟨β, low⟩ := joinedIn_sublevelSet bounded card hy hx
  have le_g : σ (s + 28) ≤ g x := le_trans (by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.cast_le); (with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega))))) large
  have covers : Icc (25 : ℝ) (σ (s + 28)) ⊆ ⋃ z : (deck p ⧸ G), ball (translate F z x) 25 := by
    intro a ⟨le_a, a_le⟩
    obtain ⟨v, value⟩ : ∃ v, g (β v) = a - 3 :=
      intermediate_value_univ 0 1 (continuous.comp β.continuous)
        ⟨by simpa using by linarith, by simpa using by linarith⟩
    obtain rfl : F (β v) = a := by linarith [attains _ (low v) (by linarith)]
    exact mem_iUnion.2 <| exists_abs_sub_translate_lt (bounded := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply mem_smallPolyValues_of_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))) (degree_le := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)))
      F_nonneg invariant along (sublevelSet_mono le_self_add hx) (low v) ⟨le_a, a_le⟩
  have := Fintype.ofFinite (deck p ⧸ G)
  have length := calc ENNReal.ofReal (σ (s + 28) - 25)
    _ ≤ ∑ z : (deck p ⧸ G), volume (ball (translate F z x) 25) := by
      grw [← volume_Icc, covers, measure_iUnion_fintype_le]
    _ = .ofReal (G.index * (2 * 25)) := by simp [G.index_eq_card, ENNReal.ofReal_mul]
  have long : G.index * (2 * 25 : ℝ) + 26 ≤ σ (s + 28) := by (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le_cast); (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.cast_le); (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.mul_le_cast); (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; positivity; positivity; (with_reducible apply GrowthScale.ofNat_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num))
  linarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 length]
end UniversalCover
end

-- Lib.Abelian.Galois.Conjugation
section
open Matrix ProfiniteInt Heisenberg
noncomputable section
namespace SiegelSpace
variable {κ κ' ι ι' : Type} [Fintype κ] [Fintype κ'] [Fintype ι] [DecidableEq ι] [Fintype ι']
  [DecidableEq ι'] {σ : ℂ ≃+* ℂ} {τ τ' : SiegelSpace ι} {τ₁ τ₁' : SiegelSpace ι'}
  {u : Matrix (ι ⊕ ι) (ι ⊕ ι) ProfiniteInt} {u₁ : Matrix (ι' ⊕ ι') (ι' ⊕ ι') ProfiniteInt}
open MvPolynomial in
theorem IsMarking.exists_isComplexTorusHom_conjugate_of_proportional
    (hu : IsMarking σ τ τ' u) [DecidableEq κ] [DecidableEq κ']
    {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {χ : (κ → ℤ) → Circle}
    {j' : Matrix κ' κ' ℝ} {E' : Matrix κ' κ' ℤ} {χ' : (κ' → ℤ) → Circle}
    {β : Type} [Fintype β] {g : (κ → ℝ) → β → ℂ} {g' : (κ' → ℝ) → β → ℂ}
    (hg : IsAmpleFamily j E g χ) (hg' : IsAmpleFamily j' E' g' χ')
    (moves : ∀ w, (∀ t : ℝ, Proportional (g' 0) (g' (t • w))) → w = 0)
    (s : (κ → ℝ) ⧸ intVectors κ →+ (κ' → ℝ) ⧸ intVectors κ')
    (along : ∀ (y : κ → ℝ) (y' : κ' → ℝ), s y = y' → Proportional (g' y') (σ ∘ g y))
    {φ : Matrix κ (ι ⊕ ι) ℤ} (hφ : IsComplexTorusHom τ.complexStructure j φ) :
    ∃ φ' : Matrix κ' (ι ⊕ ι) ℤ, IsComplexTorusHom τ'.complexStructure j' φ' ∧
      ∀ ⦃x x'⦄, IsConjugatePoint σ τ τ' u x x' → s ↑(φ.map (↑) *ᵥ x) = ↑(φ'.map (↑) *ᵥ x') := by
  obtain ⟨r, r_eq : ∀ x x' : ι ⊕ ι → ℝ,
      r x = x' ↔ IsConjugatePoint σ τ τ' u x x'⟩ := hu.exists_addEquiv
  let Φ := QuotientAddGroup.map (intVectors _) (intVectors _)
    (φ.map Int.cast).mulVecLin.toAddMonoidHom fun _ => mulVec_mem_intVectors φ
  let c := (s.comp Φ).comp r.symm.toAddMonoidHom
  have c_eq {x x'} (hx : IsConjugatePoint σ τ τ' u x x') : c x' = s ↑(φ.map (↑) *ᵥ x) :=
    congrArg (s ∘ Φ) (r.symm_apply_eq.2 ((r_eq x x').2 hx).symm)
  let θ := τ.thetaBasis 4
  obtain ⟨θ', hθ', -, conj_iff : ∀ x x', IsConjugatePoint σ τ τ' u x x' ↔
      Proportional (θ' x') (σ ∘ θ x)⟩ := hu.exists_isConjugatePoint_iff_proportional dvd_rfl
  have conjugate {x x'} {y' : κ' → ℝ} (hx : IsConjugatePoint σ τ τ' u x x') (image : c x' = y') :
      Proportional (g' y') (σ ∘ g (φ.map (↑) *ᵥ x)) := along _ _ ((c_eq hx).symm.trans image)
  let P (z : _ ⊕ _ → ℝ) := segreProduct (θ' (z ∘ .inl)) (g' (z ∘ .inr))
  let p (x) := segreProduct (σ ∘ θ x) (σ ∘ g (φ.map (↑) *ᵥ x))
  have pair (z : _ ⊕ κ' → ℝ) (image : c ↑(z ∘ Sum.inl) = ↑(z ∘ Sum.inr)) :
      ∃ x, Proportional (P z) (p x) :=
    (hu.exists_isConjugatePoint_left _).imp fun x hx =>
      ((conj_iff x _).1 hx).segreProduct (conjugate hx image)
  have fibre (y') (mem : P (0 ⊕ᵥ y') ∈ zeroLocus ℂ (vanishingIdeal ℂ (coneOver p .univ))) :
      Proportional (g' 0) (g' y') := by
    have graph := τ.isAmpleFamily_thetaBasis_four.segreProduct_comp hg hφ
    obtain ⟨x, both⟩ := graph.exists_proportional_of_mem_zeroLocus σ
      (segreProduct_ne_zero.2 ⟨hθ'.ne_zero 0, hg'.ne_zero y'⟩)
      (by simpa only [comp_segreProduct] using! mem)
    obtain ⟨source : Proportional (θ' 0) (σ ∘ θ x),
        target : Proportional (g' y') (σ ∘ g (φ.map (↑) *ᵥ x))⟩ := by
      rwa [comp_segreProduct, proportional_segreProduct_iff (hθ'.ne_zero _) (hg'.ne_zero _)] at both
    have origin : Proportional (g' 0) (σ ∘ g (φ.map (↑) *ᵥ x)) :=
      conjugate ((conj_iff x 0).2 source) (by simp)
    exact origin.trans target.symm
  obtain ⟨φ', hφ', graph⟩ : ∃ φ', IsComplexTorusHom τ'.complexStructure j' φ' ∧
      ∀ x' : ι ⊕ ι → ℝ, c x' = ↑(φ'.map (↑) *ᵥ x') := by
    refine c.exists_isComplexTorusHom_of_graph fun w line => moves w fun t =>
      fibre _ (mem_zeroLocus_vanishingIdeal_coneOver_iff.2 fun d Q form zero => ?_)
    have theta := eval_mem_thetaFunctions (g := P)
      (fun i => mul_mem_thetaFunctions_fromBlocks (hθ'.mem i.1) (hg'.mem i.2)) form
    have on_graph (z image) : Q.eval (P z) = 0 :=
      have ⟨x, same⟩ := pair z image
      (same.eval_eq_zero_iff form).2 (zero x trivial)
    exact line _ _ _ theta on_graph t
  exact ⟨φ', hφ', fun x x' hx => (c_eq hx).symm.trans (graph x')⟩
theorem IsMarking.exists_isComplexTorusHom_conjugate (hu : IsMarking σ τ τ' u)
    (hu₁ : IsMarking σ τ₁ τ₁' u₁)
    {φ} (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ) :
    ∃ φ', IsComplexTorusHom τ'.complexStructure τ₁'.complexStructure φ' ∧
      u₁ * φ.map (Int.cast : ℤ → ProfiniteInt) = φ'.map (Int.cast : ℤ → ProfiniteInt) * u := by
  let g := τ₁.thetaBasis 4
  obtain ⟨g', hg', -, conj_iff : ∀ y y', IsConjugatePoint σ τ₁ τ₁' u₁ y y' ↔
      Proportional (g' y') (σ ∘ g y)⟩ := hu₁.exists_isConjugatePoint_iff_proportional dvd_rfl
  obtain ⟨s, s_eq : ∀ y y' : ι' ⊕ ι' → ℝ,
      s y = y' ↔ IsConjugatePoint σ τ₁ τ₁' u₁ y y'⟩ := hu₁.exists_addEquiv
  have along (y y' : ι' ⊕ ι' → ℝ) (image : s y = y') : Proportional (g' y') (σ ∘ g y) :=
    (conj_iff y y').1 ((s_eq y y').1 image)
  have origin : Proportional (g' 0) (σ ∘ g 0) := (conj_iff 0 0).1 isConjugatePoint_zero
  have moves (w) (same : ∀ t : ℝ, Proportional (g' 0) (g' (t • w))) : w = 0 := by
    refine eq_zero_of_forall_smul_mem_intVectors fun t => ?_
    have conj : IsConjugatePoint σ τ₁ τ₁' u₁ 0 (t • w) :=
      (conj_iff 0 _).2 ((same t).symm.trans origin)
    rwa [isConjugatePoint_zero.iff_sub_mem_intVectors hu₁, sub_zero] at conj
  obtain ⟨φ', hφ', image⟩ := hu.exists_isComplexTorusHom_conjugate_of_proportional
    τ₁.isAmpleFamily_thetaBasis_four hg' moves s.toAddMonoidHom along hφ
  have conj {x x'} (hx : IsConjugatePoint σ τ τ' u x x') :
      IsConjugatePoint σ τ₁ τ₁' u₁ (φ.map (↑) *ᵥ x) (φ'.map (↑) *ᵥ x') := (s_eq _ _).1 (image hx)
  refine ⟨φ', hφ', mul_eq_mul_iff_forall_mulVecModEq.2 fun N _ a a' lifts => ?_⟩
  have torsion : IsConjugatePoint σ τ₁ τ₁' u₁ ((φ *ᵥ a) · / N) ((φ' *ᵥ a') · / N) := by
    simpa only [map_intCast_mulVec_div] using conj (hu.isConjugatePoint_div_iff.2 lifts)
  exact hu₁.isConjugatePoint_div_iff.1 torsion
theorem IsMarking.symplecticAdjoint_mul_eq (hu : IsMarking σ τ τ' u) :
    (SiegelSpace.symplecticAdjoint u) * u = cyclotomic σ • 1 := by
  simp [symplecticAdjoint_mul_self, hu.similitude, J_squared]
theorem IsMarking.intertwines_of_reduce_eq_one (hu : IsMarking σ τ τ u)
    (hu₁ : IsMarking σ τ₁ τ₁ u₁) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (congr : u.map (reduce n) = 1) (congr₁ : u₁.map (reduce n) = 1)
    {φ} (hφ : IsComplexTorusHom τ.complexStructure τ₁.complexStructure φ) :
    u₁ * φ.map (Int.cast : ℤ → ProfiniteInt) = φ.map (Int.cast : ℤ → ProfiniteInt) * u := by
  let e := Int.castRingHom ProfiniteInt
  let norm {R : Type} [CommRing R] (a : Matrix (ι' ⊕ ι') (ι ⊕ ι) R) := ((SiegelSpace.symplecticAdjoint a) * a).trace
  have cast (a) : e (norm a) = norm (a.map e) := by
    simp [norm, e, ← map_intCast_symplecticAdjoint, ← map_mul_intCast, trace]
  have left (A) : norm (u₁ * A) = cyclotomic σ * norm A := by
    simp [norm, symplecticAdjoint_mul, Matrix.mul_assoc _ ((SiegelSpace.symplecticAdjoint u₁)), ← Matrix.mul_assoc ((SiegelSpace.symplecticAdjoint u₁)),
      hu₁.symplecticAdjoint_mul_eq]
  have flip : u * (SiegelSpace.symplecticAdjoint u) = cyclotomic σ • 1 :=
    hu.isUnit.mul_right_cancel (by simp [mul_assoc, hu.symplecticAdjoint_mul_eq])
  have right (B) : norm (B * u) = cyclotomic σ * norm B := by
    simp only [norm, symplecticAdjoint_mul, Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp [Matrix.mul_assoc, flip]
  let S := {a | IsComplexTorusHom τ.complexStructure τ₁.complexStructure a ∧ norm a = norm φ}
  have finite : S.Finite := τ.finite_setOf_isComplexTorusHom_trace_eq τ₁ (norm φ)
  have stable : ∀ a : S, ∃ b : S, u₁ * a.1.map e = b.1.map e * u := by
    intro ⟨a, ha⟩
    obtain ⟨b, hb, comm : u₁ * a.map e = b.map e * u⟩ :=
      hu.exists_isComplexTorusHom_conjugate hu₁ ha.1
    have scaled : cyclotomic σ * e (norm b) = cyclotomic σ * e (norm a) := by
      rw [cast, cast, ← right, ← left, comm]
    have same : norm b = norm a := e.injective_int ((isUnit_cyclotomic σ).mul_left_cancel scaled)
    exact ⟨⟨b, hb, same.trans ha.2⟩, comm⟩
  choose f image using stable
  let X (k) := (f^[k] ⟨φ, hφ, rfl⟩).1
  have orbit (k) : u₁ * (X k).map e = (X (k + 1)).map e * u := by
    simp only [X, f.iterate_succ_apply', image]
  have fixed : X 1 = φ := eq_of_finite_orbit hn (reduce n) congr₁ congr
    (finite.subset (Set.range_subset_iff.2 fun _ => Subtype.mem _)) orbit 1
  simpa only [zero_add, fixed] using! orbit 0
theorem IsMarking.commute_of_reduce_eq_one (hu : IsMarking σ τ τ u) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (congr : u.map (reduce n) = 1) {φ : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ}
    (hφ : IsComplexTorusHom τ.complexStructure τ.complexStructure φ) : Commute u (φ.map Int.cast) :=
  hu.intertwines_of_reduce_eq_one hu hn congr congr hφ
def negConj (τ : SiegelSpace ι) : SiegelSpace ι where
  val := -τ.val.map (starRingEnd ℂ)
  isSymm := (τ.isSymm.map _).neg
  posDef_im := by
    convert τ.posDef_im using 1
    ext i j
    simp
theorem isComplexTorusHom_negConj (τ : SiegelSpace ι) :
    IsComplexTorusHom τ.negConj.complexStructure (-τ.complexStructure) (fromBlocks 1 0 0 (-1)) := by
  rw [IsComplexTorusHom, τ.complexStructure_eq_fromBlocks rfl rfl,
    τ.negConj.complexStructure_eq_fromBlocks
    (X := -τ.val.map Complex.re) (Y := τ.imPart) (Matrix.ext (by simp [negConj]))
    (Matrix.ext (by simp [negConj, imPart]))]
  simp [fromBlocks_map, fromBlocks_neg, fromBlocks_multiply, Matrix.map_neg]
theorem isMarking_conj (τ : SiegelSpace ι) :
    IsMarking starRingAut τ τ.negConj ((fromBlocks 1 0 0 (-1) : Matrix _ _ ℤ).map (↑)) := by
  simpa [IsMarking, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg] using!
    τ.isMarking_one.conj_left.comap (isComplexTorusHom_one _) τ.isComplexTorusHom_negConj
      (by simp [← map_mul_intCast, fromBlocks_multiply])
theorem isConjugatePoint_conj (τ : SiegelSpace ι) (x : ι ⊕ ι → ℝ) :
    letI γ : Matrix _ _ ℤ := fromBlocks 1 0 0 (-1)
    IsConjugatePoint starRingAut τ τ.negConj (γ.map (↑)) x (γ.map (↑) *ᵥ x) :=
  isConjugatePoint_of_forall_map_eq fun _ _ hf hf' conj => conj.map_eq_of_continuous hf.star hf' x
end SiegelSpace
end
end

-- Lib.Padic.Place.Integers
section
open IsLocalRing Filter
noncomputable section
namespace PadicPlace
variable {p : ℕ} [Fact p.Prime] (v : PadicPlace p)
variable {v} in
theorem residue_eq_zero_iff_abs_lt_one {a : v.ring} : residue v.ring a = 0 ↔ v.abs a < 1 := by
  simpa using residue_eq_residue_iff (a := a) (b := 0)
variable {v} in
theorem dvd_iff_abs_le {a b : v.ring} : a ∣ b ↔ v.abs b ≤ v.abs a :=
  v.ring.dvd_iff_valuation_le.trans ring_valuation_le_iff
instance : IsPadicRing p v.ring where
  toIsAdicComplete := by
    let e := v.restrict v.ring (NormedField.unitBall ℂ_[p]) fun _ ↦ v.mem_ring_iff
    rw [← IsAdicComplete.congr_ringEquiv _ e, Ideal.map_span, Set.image_singleton]
    exact NormedField.isAdicComplete_span v.isPadic_abs.apply_prime_lt_one
variable {v} in
theorem tendsto_abs_pow_factorial_sub {φ : ℂ ≃+* ℂ} (hφ : φ ∈ v.decompositionGroup) (z : ℂ) :
    Tendsto (fun m : ℕ ↦ v.abs ((φ ^ m.factorial) z - z)) atTop (nhds 0) := by
  refine Metric.tendsto_nhds.2 fun r pos ↦ ?_
  obtain ⟨y, algebraic, close⟩ := v.exists_isIntegral_abs_sub_lt z pos
  let S := MulAction.stabilizer (ℂ ≃+* ℂ) y
  have : S.FiniteIndex := MulAction.finite_orbit_iff.1 (algebraic.isAlgebraic.finite_orbit _)
  filter_upwards [eventually_ge_atTop S.index] with m large
  have fixed : (φ ^ m.factorial) y = y := S.pow_mem_of_index_ne_zero_of_dvd S.index_ne_zero φ
    fun k pos le ↦ Nat.dvd_factorial pos (le.trans large)
  have moved : v.abs ((φ ^ m.factorial) z - y) < r := by
    simpa only [map_sub, fixed] using (pow_mem hφ m.factorial (z - y)).trans_lt close
  simpa using v.isPadic_abs.isNonarchimedean.abs_sub_lt moved close
theorem exists_pow_eq_self (a : v.Residue) : ∃ f : ℕ, 0 < f ∧ a ^ p ^ f = a := by
  obtain ⟨b, rfl⟩ := residue_surjective a
  obtain ⟨φ, hφ⟩ := v.exists_isFrobenius
  obtain ⟨m, close⟩ :=
    ((tendsto_abs_pow_factorial_sub hφ.abs_map b).eventually_lt_const one_pos).exists
  have power := (hφ.pow m.factorial).residue_ringHom b
  exact ⟨_, by positivity, power.symm.trans (residue_eq_residue_iff.2 close)⟩
section Root
variable {ε : ℕ} {ϖ : ℂ} (hϖ : ϖ ^ ε = p)
include hϖ
theorem pos_of_pow_eq_prime : 0 < ε :=
  Nat.pos_of_ne_zero fun zero ↦ (Fact.out : p.Prime).ne_one (by simpa [zero] using hϖ.symm)
theorem ne_zero_of_pow_eq_prime : ϖ ≠ 0 :=
  ne_zero_pow (pos_of_pow_eq_prime hϖ).ne' (hϖ.trans_ne (NeZero.ne _))
theorem abs_mem_Ioo_of_pow_eq_prime : v.abs ϖ ∈ Set.Ioo 0 1 := by
  refine ⟨v.abs.pos (ne_zero_of_pow_eq_prime hϖ),
    (pow_lt_one_iff_of_nonneg (v.abs.nonneg ϖ) (pos_of_pow_eq_prime hϖ).ne').1 ?_⟩
  rw [← map_pow, hϖ]
  exact v.isPadic_abs.apply_prime_lt_one
variable {v}
theorem mem_of_pow_eq_prime : ϖ ∈ v.ring := (v.abs_mem_Ioo_of_pow_eq_prime hϖ).2.le
theorem strictAnti_abs_zpow : StrictAnti fun r : ℤ ↦ v.abs ϖ ^ r :=
  have ⟨pos, lt⟩ := v.abs_mem_Ioo_of_pow_eq_prime hϖ
  zpow_right_strictAnti₀ pos lt
end Root
variable (p) in
theorem exists_pow_eq_prime {ε : ℕ} (ne : ε ≠ 0) : ∃ ϖ : ℂˣ, (ϖ : ℂ) ^ ε = p :=
  have ⟨_, root⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) ne.pos
  ⟨.mk0 _ (ne_zero_of_pow_eq_prime root), root⟩
theorem exists_pow_eq_natCast {ε : ℕ} (ne : ε ≠ 0) : ∃ ϖ : v.ring, ϖ ^ ε = p :=
  have ⟨ϖ, root⟩ := exists_pow_eq_prime p ne
  ⟨⟨ϖ, mem_of_pow_eq_prime root⟩, Subtype.ext root⟩
variable {v} in
theorem dvd_iff_natCast_dvd_pow {ε : ℕ} {ϖ a : v.ring} (root : ϖ ^ ε = p) :
    ϖ ∣ a ↔ ↑p ∣ a ^ ε := by
  have hϖ : ϖ.1 ^ ε = p := congr(($root).1)
  rw [← root, IsIntegrallyClosed.pow_dvd_pow_iff (pos_of_pow_eq_prime hϖ).ne']
def dividedPowerRoot : v.ring := (v.exists_pow_eq_natCast (p - 3).succ_ne_zero).choose
theorem dividedPowerRoot_pow : v.dividedPowerRoot ^ (p - 3 + 1) = p :=
  (v.exists_pow_eq_natCast (p - 3).succ_ne_zero).choose_spec
def dividedPowerIdeal : Ideal v.ring := .span {v.dividedPowerRoot}
variable {v} in
theorem mem_dividedPowerIdeal_iff {a : v.ring} :
    a ∈ v.dividedPowerIdeal ↔ ↑p ∣ a ^ (p - 3 + 1) :=
  Ideal.mem_span_singleton.trans (dvd_iff_natCast_dvd_pow v.dividedPowerRoot_pow)
instance : NilpotentDividedPowers p v.dividedPowerIdeal :=
  .span_singleton_of_dvd_of_dvd_pow le_rfl
    ((dvd_pow_self _ (by omega)).trans v.dividedPowerRoot_pow.dvd) v.dividedPowerRoot_pow.symm.dvd
theorem le_comap_dividedPowerIdeal {A : Type} [CommRing A] {I : Ideal A}
    [ConvergentDividedPowers p I] (s : A →+* v.ring) : I ≤ v.dividedPowerIdeal.comap s :=
  fun _ mem ↦ mem_dividedPowerIdeal_iff.2 <| by
    simpa using map_dvd s
      (Ideal.mem_span_singleton.1 (ConvergentDividedPowers.pow_le (Ideal.pow_mem_pow mem _)))
theorem dividedPowerRoot_mem : v.dividedPowerRoot ∈ v.dividedPowerIdeal :=
  Ideal.mem_span_singleton_self _
theorem natCast_mem_span_dividedPowerRoot_pow :
    ↑p ∈ Ideal.span {v.dividedPowerRoot ^ (p - 4)} :=
  Ideal.mem_span_singleton.2 ((pow_dvd_pow _ (by omega)).trans v.dividedPowerRoot_pow.dvd)
end PadicPlace
end
end
