import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M037
import Conjectures.Erdos.MerelAllDimensions.M047

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Polynomial.ProjectiveLine.JetMatrix
alias Up0650_smul_pow := smul_pow
section
open Polynomial OnePoint
open MvPolynomial (bind₁)
namespace ParabolicBundle
variable {A B κ ρ : Type} [CommRing A] [CommRing B]
noncomputable def formRows (ℓ : ρ → (MvPolynomial (Fin 2) A) →ₗ[A] A) (e : ℕ) : Matrix ρ (Fin e) A :=
  .of fun r i => ℓ r (monomials e i)
noncomputable def jetAt (γ : Matrix (Fin 2) (Fin 2) A) (j : ℕ) : (MvPolynomial (Fin 2) A) →ₗ[A] A :=
  lcoeff A j ∘ₗ (expansion γ).toLinearMap
noncomputable def coeffMatrix (e : ℕ) (F : κ → (MvPolynomial (Fin 2) A)) : Matrix (Fin e) κ A :=
  .of fun j k => jetAt 1 j (F k)
noncomputable def formMatrix (T : (MvPolynomial (Fin 2) A) →ₗ[A] (MvPolynomial (Fin 2) A)) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  formRows (fun j : Fin e' => jetAt 1 j ∘ₗ T) e
noncomputable def mulMatrix (Q : (MvPolynomial (Fin 2) A)) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  formMatrix (.mulLeft A Q) e e'
noncomputable def substMatrix (γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  formRows (fun j : Fin e => jetAt γ j) e
noncomputable def jetMatrix (s : OnePoint A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  substMatrix (frame s) e
noncomputable def jointJetMatrix {ι : Type} (ν : ι → OnePoint A) (q : ι → ℕ) (e : ℕ) :
    Matrix (Σ v, Fin (q v)) (Fin e) A :=
  formRows (fun r => jetAt (frame (ν r.1)) r.2) e
noncomputable def jetRow (s : OnePoint A) (e j : ℕ) : Matrix Unit (Fin e) A :=
  formRows (fun _ => jetAt (frame s) j) e
noncomputable abbrev moduleJet {T : Type*} [AddCommGroup T] [Module A T] (s : OnePoint A) {e : ℕ}
    (x : Fin e → T) (j : ℕ) : T :=
  (jetRow s e j).onTuples x ()
noncomputable def homogeneousEvalMatrix (s Q : A) (e : ℕ) : Matrix Unit (Fin e) A :=
  formRows (fun _ => (MvPolynomial.aeval ![s, Q]).toLinearMap) e
variable {s : OnePoint A} {γ δ : Matrix (Fin 2) (Fin 2) A} {e e' k : ℕ} {F : κ → (MvPolynomial (Fin 2) A)}
  {P Q : (MvPolynomial (Fin 2) A)} (ℓ : ρ → (MvPolynomial (Fin 2) A) →ₗ[A] A)
theorem jetAt_frame (j : ℕ) : jetAt (frame s) j P = (localExpansion s P).coeff j := rfl
theorem jetMatrix_apply (j i : Fin e) : jetMatrix s e j i = jetRow s e j () i := rfl
theorem map_jetAt (f : A →+* B) (j : ℕ) : f (jetAt γ j P) = jetAt (γ.map f) j (P.map f) := by
  have expansion_map : (expansion γ P).map f = expansion (γ.map f) (P.map f) := by
    induction P using MvPolynomial.induction_on <;> simp_all [expansion]
  simp [jetAt, ← expansion_map]
theorem formRows_mul_coeffMatrix (hF : ∀ k, IsSection e (F k)) :
    formRows ℓ e * coeffMatrix e F = .of fun r k => ℓ r (F k) := by
  ext r k
  simpa [formRows, coeffMatrix, jetAt, Matrix.mul_apply, mul_comm] using
    (have eqStep1 := (hF k).eq_sum_monomials; congr(ℓ r ($eqStep1))).symm
theorem formRows_mul_formMatrix {T : (MvPolynomial (Fin 2) A) →ₗ[A] (MvPolynomial (Fin 2) A)}
    (hT : ∀ P, IsSection e P → IsSection e' (T P)) :
    formRows ℓ e' * formMatrix T e e' = formRows (ℓ · ∘ₗ T) e :=
  formRows_mul_coeffMatrix ℓ fun i => hT _ (isSection_monomials i)
theorem formRows_mul_mulMatrix (hQ : Q.IsHomogeneous k) (degree : e + k = e') :
    formRows ℓ e' * mulMatrix Q e e' = formRows (ℓ · ∘ₗ .mulLeft A Q) e :=
  formRows_mul_formMatrix ℓ fun _ hF => hF.mul hQ degree
theorem formRows_mul_substMatrix :
    formRows ℓ e * substMatrix γ e = formRows
      (ℓ · ∘ₗ (bind₁ γ.toMvPolynomial).toLinearMap) e := by
  rw [← formRows_mul_formMatrix ℓ fun _ hP => hP.bind₁ γ]
  simp [substMatrix, formRows, formMatrix, jetAt, expansion_bind₁, -expansion_one]
theorem substMatrix_mul_substMatrix :
    substMatrix δ e * substMatrix γ e = substMatrix (γ * δ) e := by
  rw [substMatrix, formRows_mul_substMatrix]
  simp [substMatrix, formRows, jetAt, expansion_bind₁]
theorem substMatrix_apply (l m : Fin e) : substMatrix γ e l m =
    ((C (γ 0 1) + γ 0 0 • X) ^ (m : ℕ) * (C (γ 1 1) + γ 1 0 • X) ^ (e - 1 - m) : A[X]).coeff l := by
  simp [substMatrix, formRows, jetAt, monomials, expansion]
theorem substMatrix_diagonal (a d : A) :
    substMatrix !![a, 0; 0, d] e = .diagonal fun l => a ^ (l : ℕ) * d ^ (e - 1 - l) := by
  ext l m
  simp +contextual [substMatrix_apply, Up0650_smul_pow, ← C_pow, Matrix.diagonal_apply, Fin.ext_iff,
    -map_pow]
theorem substMatrix_one : substMatrix (1 : Matrix _ _ A) e = 1 := by
  simp [Matrix.one_fin_two, substMatrix_diagonal]
theorem substMatrix_mul_eq_one (inverse : γ * δ = 1) :
    substMatrix δ e * substMatrix γ e = 1 := by
  rw [substMatrix_mul_substMatrix, inverse, substMatrix_one]
theorem pow_sub_dvd_substMatrix {π : A} (fixes : π ∣ γ 0 1) (l m : Fin e) :
    π ^ (m - l : ℕ) ∣ substMatrix γ e l m := by
  rw [substMatrix_apply]
  exact pow_sub_dvd_coeff (by simpa) ..
theorem substMatrix_map (f : A →+* B) : (substMatrix γ e).map f = substMatrix (γ.map f) e := by
  ext
  simp [substMatrix, formRows, monomials, map_jetAt]
theorem isUnit_jetMatrix (s : OnePoint A) (e : ℕ) : IsUnit (jetMatrix s e) :=
  .of_mul_eq_one _ (substMatrix_mul_eq_one (frame s).inv_mul)
variable (s) in
theorem formRows_eq_sum (φ : (MvPolynomial (Fin 2) A) →ₗ[A] A) : formRows (fun _ : Unit => φ) e = ∑ j : Fin e,
    φ (localParameter s ^ (j : ℕ) * localUnit s ^ (e - 1 - j)) • jetRow s e j := by
  let row := formRows (fun _ : Unit => φ) e * substMatrix (frame s)⁻¹.1 e
  have entry (j : Fin e) :
      row () j = φ (localParameter s ^ (j : ℕ) * localUnit s ^ (e - 1 - j)) := by
    simp only [row, formRows_mul_substMatrix, toMvPolynomial_inv_frame]
    simp [formRows, monomials]
  calc _ = row * jetMatrix s e := by
        rw [Matrix.mul_assoc, jetMatrix, substMatrix_mul_eq_one (frame s).mul_inv, Matrix.mul_one]
    _ = _ := by
        ext
        simp [Matrix.mul_apply, Matrix.sum_apply, entry, jetMatrix_apply]
theorem jetMatrix_zero : jetMatrix ((0 : A) : OnePoint A) e = 1 := by
  simp [jetMatrix, val_frame, substMatrix_diagonal]
theorem jetRow_apply (j : ℕ) (u) (i : Fin e) :
    jetRow s e j u i = (s.elim (X ^ (e - 1 - i)) fun c => (X + C c) ^ (i : ℕ)).coeff j := by
  cases s <;> simp [jetRow, formRows, jetAt, monomials, expansion, val_frame, add_comm]
theorem jetMatrix_map (f : A →+* B) (s : OnePoint A) (e : ℕ) :
    (jetMatrix s e).map f = jetMatrix (s.map f) e := by
  rw [jetMatrix, substMatrix_map, map_frame, jetMatrix]
theorem jetRow_map (f : A →+* B) (s : OnePoint A) (e j : ℕ) :
    (jetRow s e j).map f = jetRow (s.map f) e j := by
  ext
  simp [jetRow, formRows, monomials, map_jetAt, map_frame]
theorem jetRow_eq_zero {j : ℕ} (le : e ≤ j) : jetRow s e j = 0 := by
  ext _ i
  obtain ⟨n, rfl, form⟩ := isSection_monomials (A := A) i
  exact coeff_eq_zero_of_natDegree_lt <|
    ((MvPolynomial.natDegree_onLine_le ..).trans form.totalDegree_le).trans_lt le
theorem jetMatrix_coe_apply (c : A) (j i : Fin e) :
    jetMatrix (c : OnePoint A) e j i = c ^ (i - j : ℕ) * (i : ℕ).choose j := by
  simp [jetMatrix_apply, jetRow_apply, coeff_X_add_C_pow]
theorem jetMatrix_infty_apply (j i : Fin e) :
    jetMatrix (∞ : OnePoint A) e j i = if i = j.rev then 1 else 0 := by
  have index_iff : j = e - 1 - i ↔ i = j.rev := by grind
  simp [jetMatrix_apply, jetRow_apply, index_iff]
theorem mulMatrix_one : mulMatrix (1 : (MvPolynomial (Fin 2) A)) e e = 1 := by
  simpa [mulMatrix, formMatrix] using! substMatrix_one
theorem mulMatrix_C_mul (c : A) (P : (MvPolynomial (Fin 2) A)) :
    mulMatrix (.C c * P) e e' = c • mulMatrix P e e' := by
  ext
  simp [mulMatrix, formMatrix, formRows, MvPolynomial.C_mul']
theorem mulMatrix_map (f : A →+* B) (Q : (MvPolynomial (Fin 2) A)) (e e' : ℕ) :
    (mulMatrix Q e e').map f = mulMatrix (Q.map f) e e' := by
  ext
  simp [mulMatrix, formMatrix, formRows, monomials, map_jetAt]
theorem mulMatrix_mul_mulMatrix (hQ : Q.IsHomogeneous k) :
    mulMatrix P (e + k) e' * mulMatrix Q e (e + k) = mulMatrix (P * Q) e e' :=
  (formRows_mul_mulMatrix _ hQ rfl).trans (by simp [mulMatrix, formMatrix, LinearMap.comp_assoc])
theorem jetRow_mul_mulMatrix_eq_sum (hQ : Q.IsHomogeneous k) (j : ℕ) :
    jetRow s (e + k) j * mulMatrix Q e (e + k) =
      ∑ i ∈ .range (j + 1), (localExpansion s Q).coeff (j - i) • jetRow s e i := by
  rw [jetRow, formRows_mul_mulMatrix _ hQ rfl]
  ext _ m
  simpa [jetRow, formRows, jetAt_frame, Matrix.sum_apply, mul_comm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
    coeff_mul (localExpansion s (monomials e m)) (localExpansion s Q) j
variable (s) in
theorem jetRow_mul_mulMatrix {n : ℕ} (degree : e + n = e') (j : ℕ) :
    jetRow s e' j * mulMatrix (localParameter s ^ n) e e' =
      if n ≤ j then jetRow s e (j - n) else 0 := by
  rw [jetRow, formRows_mul_mulMatrix _ ((isHomogeneous_localParameter s).pow n) (by omega)]
  ext _ i
  split_ifs <;> simp [coeff_X_pow_mul', jetRow, formRows, jetAt_frame, *]
open MvPolynomial (isHomogeneous_C_mul_X) in
theorem exists_mul_mulMatrix_pow_eq_one_of_isCoprime {s Q : A} (coprime : IsCoprime s Q)
    {e n E : ℕ} (eq : e + n = E) :
    ∃ w : Matrix (Fin e) (Fin E) A, w * mulMatrix ((.C Q * .X 0 - .C s * .X 1) ^ n) e E = 1 := by
  obtain ⟨γ, rfl, rfl⟩ := coprime.exists_SL2_col 1
  set t : (MvPolynomial (Fin 2) A) := .C (γ 1 1) * .X 0 - .C (γ 0 1) * .X 1
  have coordinate : expansion γ.1 t = X := by
    have line : expansion γ.1 t = γ.1.det • X := by
      simp [t, expansion, smul_eq_C_mul, Matrix.det_fin_two, -Matrix.SpecialLinearGroup.det_coe]
      ring
    rw [line, γ.det_coe, one_smul]
  have linear : t.IsHomogeneous 1 := .sub (isHomogeneous_C_mul_X ..) (isHomogeneous_C_mul_X ..)
  let shift := formRows (fun j : Fin e => jetAt γ.1 (j + n)) E
  have shifts : shift * mulMatrix (t ^ n) e E = substMatrix γ.1 e := by
    rw [formRows_mul_mulMatrix _ (linear.pow n) (by omega)]
    simp [formRows, jetAt, substMatrix, coordinate]
  use substMatrix γ⁻¹.1 e * shift
  rw [Matrix.mul_assoc, shifts, substMatrix_mul_eq_one (have eqStep1 := mul_inv_cancel γ; congr(($eqStep1).1))]
theorem det_jets_ne_zero [IsDomain A] [Fintype κ] [DecidableEq κ] {s : κ → OnePoint A} {n : κ → ℕ}
    (exact : ∀ k, ∃ G, F k = localParameter (s k) ^ n k * G ∧ valueAt (s k) G ≠ 0)
    (higher : ∀ i k, k ≠ i → n i ≤ n k → localParameter (s i) ^ (n i + 1) ∣ F k) :
    (Matrix.of fun i k => jetAt (frame (s i)) (n i) (F k)).det ≠ 0 := by
  rw [Matrix.det_eq_prod_diag_of_triangular n, Finset.prod_ne_zero_iff]
  · intro i _
    obtain ⟨G, eq, value⟩ := exact i
    simpa [jetAt_frame, eq, coeff_X_pow_mul'] using value
  · intro i k ne
    by_contra! lower
    have vanishes : X ^ (n i + 1) ∣ localExpansion (s i) (F k) := by
      simpa using map_dvd (localExpansion (s i)) (higher i k lower.1.symm lower.2)
    exact ne (X_pow_dvd_iff.1 vanishes _ (lt_add_one _))
theorem exists_jointJetMatrix_mul_eq_one {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι]
    (ν : ι ↪ OnePoint K) {m : ι → ℕ} {n : ℕ} (hn : ∑ v, m v ≤ n) :
    ∃ w : Matrix (Fin n) (Σ v, Fin (m v)) K, jointJetMatrix ν m n * w = 1 := by
  let order (c : Σ v, Fin (m v)) := Function.update m c.1 c.2
  let F (c) :=
    (∏ w, localParameter (ν w) ^ order c w) * localUnit (ν c.1) ^ (n - 1 - ∑ w, order c w)
  have isSection (c) : IsSection n (F c) :=
    have lt : ∑ w, order c w < ∑ w, m w := Fintype.sum_strictMono (update_lt_self_iff.2 c.2.isLt)
    ⟨_, by omega, (isHomogeneous_prod_localParameter ..).mul ((isHomogeneous_localUnit _).pow _)⟩
  have exact (c) : ∃ G, F c = localParameter (ν c.1) ^ (c.2 : ℕ) * G ∧ valueAt (ν c.1) G ≠ 0 := by
    simp only [F, order, Fintype.prod_eq_mul_prod_compl c.1, Function.update_self, mul_assoc]
    exact ⟨_, rfl, by simp +contextual [Finset.prod_eq_zero_iff, eq_comm (a := c.1)]⟩
  have higher (r c : Σ v, Fin (m v)) (ne : c ≠ r) (le : (r.2 : ℕ) ≤ c.2) :
      localParameter (ν r.1) ^ (r.2 + 1 : ℕ) ∣ F c :=
    have lt : r.2 < order c r.1 := by grind [Sigma.ext_iff, Fin.heq_ext_iff]
    (pow_dvd_pow _ lt).trans (.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ r.1)) _)
  have unit : IsUnit (jointJetMatrix ν m n * coeffMatrix n F) := by
    rw [jointJetMatrix, formRows_mul_coeffMatrix _ isSection, Matrix.isUnit_iff_isUnit_det]
    exact (det_jets_ne_zero exact higher).isUnit
  obtain ⟨w, inverse⟩ := unit.exists_right_inv
  exact ⟨coeffMatrix n F * w, by rwa [← Matrix.mul_assoc]⟩
end ParabolicBundle
end

-- Lib.Polynomial.ProjectiveLine.RationalMap
alias Up0652_funext := funext
section
open Polynomial OnePoint
open MvPolynomial (bind₁ isHomogeneous_X_pow isHomogeneous_C_mul_X)
namespace ParabolicBundle
variable {K : Type} [Field K]
variable (K) in
structure RationalMap where
  degree : ℕ
  degree_pos : 0 < degree
  coord : Fin 2 → (MvPolynomial (Fin 2) K)
  isHomogeneous (i) : (coord i).IsHomogeneous degree
  valueAt_ne_zero (s) : valueAt s (coord 0) ≠ 0 ∨ valueAt s (coord 1) ≠ 0
namespace RationalMap
variable (φ : RationalMap K)
open Classical in
noncomputable def toFun (s : OnePoint K) : OnePoint K :=
  if valueAt s (φ.coord 1) = 0 then ∞ else ↑(valueAt s (φ.coord 0) / valueAt s (φ.coord 1))
noncomputable instance : CoeFun (RationalMap K) fun _ => OnePoint K → OnePoint K := ⟨toFun⟩
noncomputable def substitutionMatrix (e : ℕ) : Matrix (Fin (φ.degree * (e - 1) + 1)) (Fin e) K :=
  formMatrix (bind₁ φ.coord).toLinearMap e _
noncomputable def multiplicity (s b : OnePoint K) : ℕ∞ :=
  emultiplicity X (localExpansion s (bind₁ φ.coord (localParameter b)))
theorem isSection_bind₁ {e : ℕ} (F : (MvPolynomial (Fin 2) K)) (hF : IsSection e F) :
    IsSection (φ.degree * (e - 1) + 1) (bind₁ φ.coord F) := by
  obtain ⟨n, rfl, hF⟩ := hF
  exact ⟨_, rfl, hF.aeval _ φ.isHomogeneous⟩
variable {φ} {m : ℕ} {s b : OnePoint K}
variable (φ s) in
theorem exists_valueAt_bind₁ : ∃ c ≠ (0 : K), ∀ {n} {F : (MvPolynomial (Fin 2) K)}, F.IsHomogeneous n →
    valueAt s (bind₁ φ.coord F) = c ^ n * valueAt (φ s) F := by
  let v : Fin 2 → K := (frame (φ s) · 1)
  obtain ⟨c, ne, proportional⟩ : ∃ c ≠ (0 : K), (fun i => valueAt s (φ.coord i)) = c • v := by
    obtain pole | finite := eq_or_ne (valueAt s (φ.coord 1)) 0
    · use valueAt s (φ.coord 0)
      simpa [v, toFun, pole, val_frame, funext_iff] using φ.valueAt_ne_zero s
    · use valueAt s (φ.coord 1), finite
      simp [v, toFun, finite, val_frame, funext_iff, mul_div_cancel₀]
  refine ⟨c, ne, fun {n F} hF => ?_⟩
  calc valueAt s (bind₁ φ.coord F) = F.aeval (c • v) := by
        rw [bind₁, MvPolynomial.comp_aeval_apply, proportional]
    _ = c ^ n * valueAt (φ s) F := hF.aeval_smul_eq_pow_mul ..
theorem le_multiplicity_iff :
    m ≤ φ.multiplicity s b ↔ X ^ m ∣ localExpansion s (bind₁ φ.coord (localParameter b)) :=
  pow_dvd_iff_le_emultiplicity.symm
theorem apply_eq_iff_one_le_multiplicity : φ s = b ↔ 1 ≤ φ.multiplicity s b := by
  obtain ⟨c, ne, value⟩ := φ.exists_valueAt_bind₁ s
  rw [← Nat.cast_one, le_multiplicity_iff, pow_one, X_dvd_iff, coeff_zero_localExpansion,
    value (isHomogeneous_localParameter b)]
  simp [ne]
theorem apply_eq_of_le_multiplicity (hm : m ≠ 0) (le : m ≤ φ.multiplicity s b) : φ s = b :=
  apply_eq_iff_one_le_multiplicity.2 (le.trans' (mod_cast hm.pos))
variable (φ)
open Classical in
structure HasFibres {ι κ : Type} [Fintype κ] (ν' : κ → OnePoint K) (ν : ι → OnePoint K)
    (j : κ → ι) (m : κ → ℕ) : Prop where
  eventually_notMem : ∀ᶠ s in Filter.cofinite, φ s ∉ Set.range ν
  le_multiplicity (w) : m w ≤ φ.multiplicity (ν' w) (ν (j w))
  sum_fibre (v) : ∑ w with j w = v, m w = φ.degree
variable {φ} in
theorem HasFibres.sum_eq {ι κ : Type} [Fintype ι] [Fintype κ] {ν' ν m} {j : κ → ι}
    (cover : φ.HasFibres ν' ν j m) (r : ι → ℝ) :
    ∑ w, m w * r (j w) = φ.degree * ∑ v, r v := by
  classical
  calc _ = ∑ v, (∑ w with j w = v, m w : ℕ) * r v := by
        simp [Finset.sum_mul, Finset.sum_filter, Finset.sum_comm (γ := ι)]
    _ = _ := by simp only [cover.sum_fibre, Finset.mul_sum]
variable {ι : Type} [Fintype ι] {ν' ν : ι → OnePoint K}
variable {φ} in
theorem hasFibres_of_injective (injective : Function.Injective φ)
    (ramified : ∀ v, φ.degree ≤ φ.multiplicity (ν' v) (ν v)) :
    φ.HasFibres ν' ν id fun _ => φ.degree where
  eventually_notMem :=
    injective.tendsto_cofinite.eventually (Set.finite_range ν).eventually_cofinite_notMem
  le_multiplicity := ramified
  sum_fibre v := Finset.sum_eq_single_of_mem v (by simp) (by simp)
theorem jetRow_zero_mul_substitutionMatrix (s : OnePoint K) (e : ℕ) :
    ∃ c ≠ (0 : K), jetRow s (φ.degree * (e - 1) + 1) 0 * φ.substitutionMatrix e =
      c • jetRow (φ s) e 0 := by
  obtain ⟨c, ne, value⟩ := φ.exists_valueAt_bind₁ s
  use c ^ (e - 1), pow_ne_zero _ ne
  refine (formRows_mul_formMatrix _ φ.isSection_bind₁).trans (Matrix.ext fun _ i => ?_)
  obtain ⟨n, rfl, form⟩ := isSection_monomials (A := K) i
  simp [jetRow, formRows, jetAt_frame, value form]
theorem exists_of_eval_ne_zero {N D : K[X]} (values : ∀ c, N.eval c ≠ 0 ∨ D.eval c ≠ 0)
    (pos : 0 < m) (le : D.natDegree + m ≤ N.natDegree) :
    ∃ φ : RationalMap K, φ.degree = N.natDegree ∧ m ≤ φ.multiplicity ∞ ∞ ∧
      (∀ c b : K, φ c = b ↔ N.eval c = b * D.eval c) ∧
      ∀ (c b : K) (k : ℕ), k ≤ φ.multiplicity c b ↔ (X - C c) ^ k ∣ N - b • D := by
  set n := N.natDegree
  let G := ![N.homogenize n, D.homogenize n]
  have finite {P : K[X]} (le : P.natDegree ≤ n) (c : K) :
      localExpansion (.some c) (P.homogenize n) = P.comp (X + C c) := by
    rw [localExpansion_coe, aeval_homogenize_of_eq_one le _ rfl]
    rfl
  have infinite (P : K[X]) {j} (le : j ≤ n) :
      (localExpansion ∞ (P.homogenize n)).coeff j = P.coeff (n - j) := by
    rw [homogenize, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, coeff_X_pow, le]
  have D_le : D.natDegree ≤ n := le_of_add_le_left le
  have apart : ∀ s, valueAt s (N.homogenize n) ≠ 0 ∨ valueAt s (D.homogenize n) ≠ 0
    | ∞ => .inl <| by
      rw [← coeff_zero_localExpansion, infinite N n.zero_le]
      exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by omega))
    | .some c => by
      simpa only [← coeff_zero_localExpansion, finite le_rfl, finite D_le, ← taylor_apply,
        taylor_coeff_zero] using values c
  let φ : RationalMap K :=
    { degree := n
      degree_pos := by omega
      coord := G
      isHomogeneous := Fin.forall_fin_two.2 ⟨isHomogeneous_homogenize N, isHomogeneous_homogenize D⟩
      valueAt_ne_zero := apart }
  have pole : bind₁ G (localParameter ∞) = D.homogenize n := by
    simp [localParameter, G]
  have fibre (b : K) : bind₁ G (localParameter b) = (N - b • D).homogenize n := by
    simp [localParameter, G, MvPolynomial.C_mul']
  have order (c b : K) (k : ℕ) : k ≤ φ.multiplicity c b ↔ (X - C c) ^ k ∣ N - b • D := by
    rw [le_multiplicity_iff, fibre, finite (by compute_degree; omega), X_sub_C_pow_dvd_iff]
  refine ⟨φ, rfl, le_multiplicity_iff.2 (X_pow_dvd_iff.2 fun j lt => ?_), fun c b => ?_, order⟩
  · rw [pole, infinite D (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · simpa [apply_eq_iff_one_le_multiplicity, dvd_iff_isRoot, sub_eq_zero] using order c b 1
variable (K) in
noncomputable def pow (k : ℕ) [NeZero k] : RationalMap K where
  degree := k
  degree_pos := NeZero.pos k
  coord i := .X i ^ k
  isHomogeneous _ := isHomogeneous_X_pow ..
  valueAt_ne_zero s := by cases s <;> simp
variable (K) in
@[simp] theorem pow_degree (k : ℕ) [NeZero k] : (pow K k).degree = k := rfl
theorem pow_apply (k : ℕ) [NeZero k] (s : OnePoint K) : pow K k s = s.map (· ^ k) := by
  cases s <;> simp [toFun, pow, NeZero.ne k]
theorem le_multiplicity_pow_char {p f : ℕ} [ExpChar K p] [NeZero p] (root : s.map (· ^ p ^ f) = b) :
    (p ^ f : ℕ) ≤ (pow K (p ^ f)).multiplicity s b := by
  rw [← root, le_multiplicity_iff]
  cases s <;> simp [localParameter, pow, add_pow_expChar_pow]
theorem hasFibres_pow_char {p f : ℕ} [ExpChar K p] [NeZero p]
    (hν : ∀ v, (ν' v).map (· ^ p ^ f) = ν v) :
    (pow K (p ^ f)).HasFibres ν' ν id fun _ => p ^ f := by
  have injective : Function.Injective (pow K (p ^ f)) := by
    rw [Up0652_funext (pow_apply _)]
    exact Option.map_injective (iterateFrobenius_inj K p f)
  exact hasFibres_of_injective injective fun v => le_multiplicity_pow_char (hν v)
variable (γ : GL (Fin 2) K)
noncomputable def mobius : RationalMap K where
  degree := 1
  degree_pos := one_pos
  coord i := .C (γ i 0) * .X 0 + .C (γ i 1) * .X 1
  isHomogeneous := by simp [isHomogeneous_C_mul_X, MvPolynomial.IsHomogeneous.add]
  valueAt_ne_zero s := by
    have det := Matrix.det_fin_two γ.1 ▸ γ.det_ne_zero
    cases s <;> simp <;> grind
@[simp] theorem mobius_degree : (mobius γ).degree = 1 := rfl
variable [DecidableEq K]
@[simp] theorem mobius_apply (s : OnePoint K) : mobius γ s = γ • s := by
  cases s <;> simp [toFun, mobius, smul_infty_eq_ite, smul_some_eq_ite]
theorem hasFibres_mobius (hν : ∀ v, γ • ν' v = ν v) : (mobius γ).HasFibres ν' ν id 1 :=
  hasFibres_of_injective (fun _ _ => by simp)
    fun v => apply_eq_iff_one_le_multiplicity.1 (by simp [hν])
end RationalMap
end ParabolicBundle
end

-- Lib.Polynomial.ProjectiveLine.JetFamily
section
open Function ParabolicBundle Matrix
open scoped Kronecker
noncomputable section
variable {σ R R' : Type} [CommRing R] [CommRing R'] {β : Type} {r : ℕ}
section
namespace ModP.SpectralMeasure
end ModP.SpectralMeasure
open ModP.SpectralMeasure
variable (σ) in
structure ModP.SpectralMeasure.PolynomialCoords where
  β : Type
  r : ℕ
  coord : β × Fin (r + 1) ≃ σ
namespace ModP.SpectralMeasure.PolynomialCoords
variable (P : PolynomialCoords σ) (x : σ) (s : R) (v : σ → R)
def IsChain {α : Type*} (rel : α → α → Prop) (a : σ → α) : Prop :=
  ∀ i : P.β × Fin P.r, rel (a (P.coord (i.1, i.2.castSucc))) (a (P.coord (i.1, i.2.succ)))
def order : ℕ := (P.coord.symm x).2
def rev : Equiv.Perm σ := P.coord.permCongr (.prodCongr (.refl _) Fin.revPerm)
@[simp] theorem order_coord (y) : P.order (P.coord y) = y.2 := by simp [order]
@[simp] theorem rev_coord (y) : P.rev (P.coord y) = P.coord (y.1, y.2.rev) := by
  simp [rev, Prod.map]
@[simp] theorem rev_rev : P.rev (P.rev x) = x := by simp [rev, Prod.map]
variable [Fintype σ]
instance : Fintype P.β := .ofInjective (P.coord <| .mk · 0) fun _ _ => by simp
section Representation
variable [DecidableEq σ]
open Classical in
def formAction : Matrix (Fin 2) (Fin 2) R →* Matrix σ σ R where
  toFun γ := reindex P.coord P.coord (1 ⊗ₖ (substMatrix γ (P.r + 1))ᵀ)
  map_one' := by simp [substMatrix_one]
  map_mul' γ δ := by simp [← mul_kronecker_mul, ← transpose_mul, substMatrix_mul_substMatrix]
variable (γ : Matrix (Fin 2) (Fin 2) R)
open Classical in
theorem formAction_coord (y y') : P.formAction γ (P.coord y) (P.coord y') =
    if y'.1 = y.1 then substMatrix γ _ y'.2 y.2 else 0 := by
  simp [formAction, Matrix.one_apply, eq_comm]
theorem formAction_map (f : R →+* R') : (P.formAction γ).map f = P.formAction (γ.map f) := by
  simp [formAction, ← Matrix.ext_iff, Matrix.one_apply, ← substMatrix_map, apply_ite f]
theorem formAction_diagonal (a d : R) :
    P.formAction !![a, 0; 0, d] = diagonal fun x => a ^ P.order x * d ^ P.order (P.rev x) := by
  simp [formAction, substMatrix_diagonal, ← diagonal_one, diagonal_kronecker_diagonal, order, rev,
    comp_def]
end Representation
open Classical in
def chart (s : OnePoint R) : (σ → R) ≃ₗ[R] σ → R :=
  let u := Units.map P.formAction (frame s)
  toLinearEquivRight'OfInv u.inv_val u.val_inv
theorem chart_apply [DecidableEq σ] (s : OnePoint R) :
    P.chart s v = v ᵥ* P.formAction (frame s).1 := by
  unfold chart
  rfl
theorem chart_coord (s : OnePoint R) (b l) :
    P.chart s v (P.coord (b, l)) = ∑ m, jetMatrix s _ l m * v (P.coord (b, m)) := by
  classical simp [chart_apply, vecMul, dotProduct, ← P.coord.sum_comp, Fintype.sum_prod_type,
    formAction_coord, jetMatrix, mul_comm]
theorem chart_coe_coord (b l) : P.chart (.some s) v (P.coord (b, l)) =
    ∑ m : Fin (P.r + 1), (m : ℕ).choose l * s ^ (m - l : ℕ) * v (P.coord (b, m)) := by
  simp [chart_coord, jetMatrix_coe_apply, mul_comm (s ^ _)]
theorem map_chart (f : R →+* R') (s : OnePoint R) :
    f ∘ P.chart s v = P.chart (s.map f) (f ∘ v) := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, ← jetMatrix_map]
theorem chart_zero : P.chart (.some 0) v = v := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, jetMatrix_zero, Matrix.one_apply]
@[simp] theorem chart_infty : P.chart .infty v = v ∘ P.rev := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, jetMatrix_infty_apply]
open Classical in
theorem le_of_chart_ne_zero {α : Type*} [Preorder α] {a : σ → α} (le : P.IsChain (· ≤ ·) a) :
    ∀ x y, (P.chart (.some s)).toMatrix' x y ≠ 0 → a x ≤ a y := by
  refine P.coord.surjective.forall₂.2 fun (b, l) (b', m) ne => ?_
  obtain ⟨rfl, entry⟩ : b = b' ∧ jetMatrix (.some s) _ l m ≠ 0 := by
    simpa [chart_apply, formAction_coord] using! ne
  have higher : l ≤ m := le_of_not_gt fun lower =>
    entry (by simp [jetMatrix_coe_apply, Nat.choose_eq_zero_of_lt lower])
  have monotone : Monotone fun m => a (P.coord (b, m)) :=
    Fin.monotone_iff_le_succ.2 fun m => le (b, m)
  exact monotone higher
end ModP.SpectralMeasure.PolynomialCoords
variable (β r) in
abbrev ModP.SpectralMeasure.stdPolynomialCoords : PolynomialCoords (β × Fin (r + 1)) := ⟨β, r, .refl _⟩
abbrev ParabolicBundle.jet [Fintype β] (s : OnePoint R) :=
  (stdPolynomialCoords β r).chart s
open Polynomial in
theorem ParabolicBundle.jet_coeff [Fintype β] (s : R) {f : β → R[X]}
    (degree : ∀ b, (f b).degree < (r + 1 : ℕ)) (b) (l : Fin (r + 1)) :
    jet (.some s) (fun k => (f k.1).coeff k.2) (b, l) = (taylor s (f b)).coeff l := by
  rw [taylor_coeff, hasseDeriv_apply, ← sum_fin _ (by simp) (degree b)]
  simpa [eval_finsetSum, mul_right_comm] using! (stdPolynomialCoords β r).chart_coe_coord s _ b l
variable (β) in
def ModP.SpectralMeasure.linearPolynomialCoords : PolynomialCoords (β ⊕ β) :=
  ⟨β, 1, (Equiv.prodComm ..).trans ((finTwoEquiv.prodCongr (.refl β)).trans (.boolProdEquivSum β))⟩
@[simp] theorem ModP.SpectralMeasure.linearPolynomialCoords_order (x) :
    (linearPolynomialCoords β).order x = x.elim (fun _ => 0) fun _ => 1 := by
  cases x <;> rfl
@[simp] theorem ModP.SpectralMeasure.linearPolynomialCoords_rev (x) : (linearPolynomialCoords β).rev x = x.swap := by
  cases x <;> rfl
theorem ModP.SpectralMeasure.PolynomialCoords.IsChain.linear {α : Type*} {rel : α → α → Prop} {a : β ⊕ β → α}
    (h : ∀ b, rel (a (.inl b)) (a (.inr b))) : (linearPolynomialCoords β).IsChain rel a :=
  fun (b, ⟨0, _⟩) => h b
@[simp] theorem ModP.SpectralMeasure.linearPolynomialCoords_chart_some [Fintype β] (s : R) (v : β ⊕ β → R) :
    (linearPolynomialCoords β).chart (.some s) v =
      Sum.elim (v ∘ .inl + s • v ∘ .inr) (v ∘ .inr) := by
  let P := linearPolynomialCoords β
  ext (b | b)
  · simpa using! (P.chart_coe_coord s v b 0).trans (Fin.sum_univ_two _)
  · simpa [P, linearPolynomialCoords] using! (P.chart_coe_coord s v b 1).trans (Fin.sum_univ_two _)
end
end
end

-- New.Foundations.Sections.Saturated
section
open Polynomial RankModule ValuedModule
section
namespace ParabolicBundle
end ParabolicBundle
open ParabolicBundle
variable {K : Type} [Field K] {M N : RankModule K}
section Counts
variable {e : ℕ}
noncomputable abbrev ValuedModule.Sub.valuesAt (A : M.Sub (Fin e)) (s : OnePoint K) :
    M.Sub Unit :=
  A.map (jetRow s e 0)
theorem ParabolicBundle.valuesAt_mono {A B : M.Sub (Fin e)} (le : A ≤ B) (s) :
    A.valuesAt s ≤ B.valuesAt s :=
  Sub.map_mono _ le
noncomputable abbrev ParabolicBundle.mulLocalParameter (s : OnePoint K) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) K :=
  mulMatrix (localParameter s) e (e + 1)
theorem ParabolicBundle.moduleJet_mul_localParameter (s : OnePoint K) (x : Fin e → M.Carrier) :
    letI y := (mulLocalParameter s e).onTuples x
    moduleJet s y 0 = 0 ∧ ∀ j, moduleJet s y (j + 1) = moduleJet s x j := by
  have shift (j) : jetRow s (e + 1) j * mulLocalParameter s e =
      if 1 ≤ j then jetRow s e (j - 1) else 0 := by
    simpa using jetRow_mul_mulMatrix s (n := 1) rfl j
  simp [moduleJet, ← Matrix.onTuples_mul, shift]
open scoped Matrix.Module in
theorem ParabolicBundle.bijective_moduleJet (s : OnePoint K) :
    Function.Bijective fun (x : Fin e → M.Carrier) (j : Fin e) => moduleJet s x j :=
  (isUnit_jetMatrix s e).smul_bijective (β := Fin e → M.Carrier)
theorem ParabolicBundle.eq_zero_of_moduleJet_eq_zero (s : OnePoint K) {x : Fin e → M.Carrier}
    (zero : ∀ j < e, moduleJet s x j = 0) : x = 0 :=
  (bijective_moduleJet s).1 (funext fun j => by simpa [moduleJet] using zero j j.2)
theorem ParabolicBundle.dim_map_localParameter (s : OnePoint K) (A : M.Sub (Fin e)) :
    dim (A.map (mulLocalParameter s e)) = dim A := by
  have injective : A.infKer (mulLocalParameter s e) = ⊥ := by
    refine bot_unique fun x hx => Sub.mem_bot.2 (eq_zero_of_moduleJet_eq_zero s fun j _ => ?_)
    simp [← (moduleJet_mul_localParameter s x).2, (Sub.mem_infKer.1 hx).2, moduleJet]
  rw [← dim_map_add_dim_infKer (mulLocalParameter s e) A, injective, dim_bot, add_zero]
theorem ParabolicBundle.infKer_jetRow_zero_eq_map_comap (s : OnePoint K) (S : M.Sub (Fin (e + 1))) :
    S.infKer (jetRow s _ 0) = (S.comap (mulLocalParameter s e)).map (mulLocalParameter s e) := by
  apply ValuedModule.Sub.ext
  intro x
  rw [Sub.mem_infKer, Sub.mem_map]
  refine ⟨fun ⟨hx, zero⟩ => ?_, ?_⟩
  ·
    obtain ⟨y, jets⟩ := (bijective_moduleJet s).2 fun j : Fin e => moduleJet s x (j + 1)
    obtain rfl : (mulLocalParameter s e).onTuples y = x := by
      apply (bijective_moduleJet s).1
      simpa [funext_iff, Fin.forall_fin_succ, moduleJet_mul_localParameter] using!
        ⟨(congrFun zero ()).symm, congrFun jets⟩
    exact ⟨y, Sub.mem_comap.2 hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨Sub.mem_comap.1 hy, funext fun _ => (moduleJet_mul_localParameter s y).1⟩
theorem ParabolicBundle.dim_eq_dim_comap_add_dim_valuesAt (s : OnePoint K) (A : M.Sub (Fin (e + 1))) :
    dim A = dim (A.comap (mulLocalParameter s e)) + dim (A.valuesAt s) := by
  rw [← dim_map_add_dim_infKer (jetRow s _ 0) A, infKer_jetRow_zero_eq_map_comap, add_comm,
    dim_map_localParameter]
end Counts
theorem ParabolicBundle.valuesAt_map_localParameter {s t : OnePoint K} (ne : t ≠ s) {e : ℕ} (A : M.Sub (Fin e)) :
    (A.map (mulLocalParameter s e)).valuesAt t = A.valuesAt t := by
  rw [Sub.valuesAt, Sub.map_map, jetRow_mul_mulMatrix_eq_sum (isHomogeneous_localParameter s),
    Finset.sum_range_one, Sub.map_smul_of_isUnit (by simpa)]
theorem ParabolicBundle.valuesAt_map_substitutionMatrix (φ : RationalMap K) (s : OnePoint K) {m : ℕ}
    (A : M.Sub (Fin m)) :
    (A.map (φ.substitutionMatrix m)).valuesAt s = A.valuesAt (φ s) := by
  obtain ⟨c, hc, mul_eq⟩ := φ.jetRow_zero_mul_substitutionMatrix s m
  rw [Sub.valuesAt, Sub.map_map, mul_eq, Sub.map_smul_of_isUnit hc.isUnit]
theorem ParabolicBundle.valuesAt_pow_one (S : M.Sub Unit) (s : OnePoint K) : (S.pow (Fin 1)).valuesAt s = S :=
  MetricLattice.eq_of_le_of_val_le ((Sub.map_pow_le ..).trans_eq S.pow_unit) <| by
    simpa [dim_of_isEmpty, dim_pow] using
      (dim_eq_dim_comap_add_dim_valuesAt s (S.pow (Fin 1))).le
def ParabolicBundle.IsSaturatedAt (c : ∀ e, M.Sub (Fin e)) (s : OnePoint K) : Prop :=
  ∀ e, (c (e + 1)).comap (mulLocalParameter s e) = c e
variable {c c' : ∀ e, M.Sub (Fin e)}
namespace ParabolicBundle.IsSaturatedAt
variable {s t : OnePoint K}
theorem iInf {I : Sort*} {c : I → ∀ e, M.Sub (Fin e)} (hc : ∀ v, IsSaturatedAt (c v) s) :
    IsSaturatedAt (fun e => ⨅ v, c v e) s := fun e =>
  (GaloisConnection.u_iInf fun _ _ => Sub.map_le_iff_le_comap).trans (iInf_congr (hc · e))
variable (hc : IsSaturatedAt c s)
include hc
theorem inf (hc' : IsSaturatedAt c' s) : IsSaturatedAt (c ⊓ c') s :=
  fun e => (Sub.comap_inf ..).trans (congrArg₂ (· ⊓ ·) (hc e) (hc' e))
theorem dim_valuesAt (e : ℕ) : dim ((c e).valuesAt s) = dim (c e) - dim (c (e - 1)) := by
  cases e with
  | zero => simp [Subsingleton.elim (c 0) ⊥, dim_bot]
  | succ e => simp [dim_eq_dim_comap_add_dim_valuesAt s (c _), hc e]
theorem exists_moduleJet_add_eq {e j : ℕ} {x} (hx : x ∈ c (e + j + 1))
    (vanish : ∀ i < j, moduleJet s x i = 0) :
    ∃ y ∈ c (e + 1), ∀ k, moduleJet s x (k + j) = moduleJet s y k := by
  induction j with
  | zero => exact ⟨x, hx, fun _ => rfl⟩
  | succ j ih =>
    have zero : x ∈ (c _).infKer (jetRow s _ 0) :=
      Sub.mem_infKer.2 ⟨hx, funext fun _ => vanish 0 j.succ_pos⟩
    rw [infKer_jetRow_zero_eq_map_comap, hc] at zero
    obtain ⟨y, hy, rfl⟩ := Sub.mem_map.1 zero
    simp only [Nat.forall_lt_succ_left, ← add_assoc, moduleJet_mul_localParameter s y] at vanish ⊢
    exact ih hy vanish.2
theorem monotone_valuesAt (ne : t ≠ s) : Monotone fun e => (c e).valuesAt t :=
  monotone_nat_of_le_succ fun e => (valuesAt_map_localParameter ne _).ge.trans
    (valuesAt_mono (Sub.map_le_iff_le_comap.2 (hc e).ge) t)
end ParabolicBundle.IsSaturatedAt
end
end

-- New.Foundations.Sections.Parabolic
section
open Polynomial Filter Topology RankModule RealFiltration ValuedModule
open scoped NNReal
section
namespace ParabolicBundle
end ParabolicBundle
open ParabolicBundle
section Ring
variable {A : Type} [CommRing A] {M : RankModule A} (s : OnePoint A) (e : ℕ) (z : M.Filtration)
noncomputable def ParabolicBundle.expansionHom : MetricLatticeHom (M.Sub (Fin e)) (M.Sub (Fin e)) where
  toFun U := U.comap (jetMatrix s e)
  monotone' _ _ := Sub.comap_mono _
  val_map := by simp [dim_comap_of_right_inverse (isUnit_jetMatrix s e).exists_right_inv]
  map_top' := Sub.comap_top _
noncomputable def ParabolicBundle.jetFiltration : RealFiltration (M.Sub (Fin e)) :=
  (Filtration.box fun j : Fin e => z.shift j).map (expansionHom s e)
theorem ParabolicBundle.step_jetFiltration (a : ℝ) : (jetFiltration s e z).step a =
    (Sub.box fun j : Fin e => z.step (a - j)).comap (jetMatrix s e) :=
  rfl
theorem ParabolicBundle.mean_jetFiltration : (jetFiltration s e z).mean = e * z.mean + ∑ j : Fin e, (j : ℝ) := by
  simp [jetFiltration, mean_map, Filtration.mean_pi, mean_shift, Finset.sum_add_distrib]
end Ring
variable {K : Type} [Field K] {M : RankModule K} {e e' : ℕ}
section Point
variable {s s' : OnePoint K} {z z' : M.Filtration} {a a' : ℝ} {m : ℕ}
theorem ParabolicBundle.mem_step_jetFiltration {x : Fin e → M.Carrier} :
    x ∈ (jetFiltration s e z).step a ↔
      ∀ j : ℕ, moduleJet s x j ∈ (z.step (a - j)).toSubmodule := by
  refine Sub.mem_comap.trans (Sub.mem_box.trans ⟨fun hx j => ?_, fun hx j => hx j⟩)
  obtain lt | le := lt_or_ge j e
  · exact hx ⟨j, lt⟩
  · simp [moduleJet, jetRow_eq_zero le]
theorem ParabolicBundle.map_jetRow_step_jetFiltration_le (j : ℕ) :
    ((jetFiltration s e z).step a).map (jetRow s e j) ≤ z.step (a - j) :=
  Sub.map_le_iff_forall_onTuples_mem.2 fun _ hx => mem_step_jetFiltration.1 hx j
theorem ParabolicBundle.mem_step_jetFiltration_of_step_eq_top (top : z.step (a - m) = ⊤) {x : Fin e → M.Carrier} :
    x ∈ (jetFiltration s e z).step a ↔
      ∀ j < m, moduleJet s x j ∈ (z.step (a - j)).toSubmodule := by
  refine mem_step_jetFiltration.trans ⟨fun hx j _ => hx j, fun hx j => ?_⟩
  obtain lt | le := lt_or_ge j m
  · exact hx j lt
  · exact z.antitone_step (by gcongr) (top.ge (Sub.mem_top _))
theorem ParabolicBundle.step_jetFiltration_eq_top_of_step_eq_top (top : z.step a = ⊤) :
    (jetFiltration s e z).step a = ⊤ :=
  top_unique fun _ _ => (mem_step_jetFiltration_of_step_eq_top (m := 0) (by simpa)).2 nofun
theorem ValuedModule.Reduction.map_jetFiltration {O k : Type} [CommRing O] [Algebra O K]
    [CommRing k] {σ : O →+* k} {N : RankModule k} (r : M.Reduction σ N) (b : OnePoint O) (e z) :
    (jetFiltration (b.map (algebraMap O K)) e z).map r.subspaceHom =
      jetFiltration (b.map σ) e (z.map r.subspaceHom) := by
  refine eq_of_le_of_mean_le (fun a => ?_) (by simp [mean_map, mean_jetFiltration])
  simp only [step_map, step_jetFiltration, ← jetMatrix_map]
  exact (r.app_comap_le _ _).trans_eq (congrArg _ (r.isLax.map_box _))
theorem ParabolicBundle.map_formMatrix_step_jetFiltration_le {T : (MvPolynomial (Fin 2) K) →ₗ[K] (MvPolynomial (Fin 2) K)} {f : ℕ → ℕ}
    (hT : ∀ F, IsSection e F → IsSection e' (T F))
    (order : ∀ (j : ℕ) F, X ^ f j ∣ localExpansion s' (T (localParameter s ^ j * F)))
    (steps : ∀ j : ℕ, z.step (a - j) ≤ z'.step (a' - f j)) :
    ((jetFiltration s e z).step a).map (formMatrix T e e') ≤ (jetFiltration s' e' z').step a' := by
  refine Sub.map_le_iff_forall_onTuples_mem.2 fun x hx => mem_step_jetFiltration.2 fun i => ?_
  rw [moduleJet, ← Matrix.onTuples_mul, jetRow, formRows_mul_formMatrix _ hT,
    formRows_eq_sum s]
  simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  obtain le | lt := le_or_gt (f j) i
  · have lower : z.step (a - j) ≤ z'.step (a' - i) := (steps j).trans (z'.antitone_step (by gcongr))
    exact lower (Submodule.smul_mem _ _ (mem_step_jetFiltration.1 hx j))
  · simp [jetAt_frame, X_pow_dvd_iff.1 (order ..) i lt]
theorem ParabolicBundle.comap_localParameter_step_jetFiltration :
    ((jetFiltration s (e + 1) z).step a).comap (mulLocalParameter s e) =
      (jetFiltration s e z).step (a - 1) := by
  apply ValuedModule.Sub.ext
  intro x
  rw [Sub.mem_comap, mem_step_jetFiltration, ← Nat.and_forall_add_one]
  simp [-Sub.mem_toSubmodule, mem_step_jetFiltration, moduleJet_mul_localParameter,
    sub_add_eq_sub_sub_swap]
theorem ParabolicBundle.isSaturatedAt_step_jetFiltration (ne : s ≠ s') :
    IsSaturatedAt (fun e => (jetFiltration s e z).step a) s' := by
  intro e
  apply ValuedModule.Sub.ext
  intro x
  rw [Sub.mem_comap]
  set y := (mulLocalParameter s' e).onTuples x
  let c := (localExpansion s (localParameter s')).coeff
  let S (j : ℕ) := (z.step (a - j)).toSubmodule
  have value_ne : c 0 ≠ 0 := by simpa [c]
  have step (j) (below : ∀ i < j, moduleJet s x i ∈ S i) :
      moduleJet s y j ∈ S j ↔ moduleJet s x j ∈ S j := by
    have lower : ∑ i ∈ .range j, c (j - i) • moduleJet s x i ∈ S j := sum_mem fun i hi =>
      have lt := Finset.mem_range.1 hi
      Submodule.smul_mem _ _ (z.antitone_step (by gcongr) (below i lt))
    have leibniz : moduleJet s y j = ∑ i ∈ .range (j + 1), c (j - i) • moduleJet s x i := by
      simp [y, c, moduleJet, ← Matrix.onTuples_mul,
        jetRow_mul_mulMatrix_eq_sum (isHomogeneous_localParameter s')]
    rw [leibniz, Finset.sum_range_succ, Submodule.add_mem_iff_right _ lower, Nat.sub_self,
      Submodule.smul_mem_iff _ value_ne]
  simp only [mem_step_jetFiltration]
  exact ⟨fun hy j => j.strong_induction_on fun j ih => (step j ih).1 (hy j),
    fun hx j => (step j fun i _ => hx i).2 (hx j)⟩
theorem ParabolicBundle.map_substitutionMatrix_step_jetFiltration_le (φ : RationalMap K)
    (ramified : m ≤ φ.multiplicity s' s) :
    ((jetFiltration s e z).step a).map (φ.substitutionMatrix e) ≤
      (jetFiltration s' _ ((m : ℝ≥0) • z)).step (m * a) := by
  have steps (j : ℕ) : z.step (a - j) ≤ ((m : ℝ≥0) • z).step (m * a - (m * j : ℕ)) := by
    simpa [mul_sub] using step_le_step_smul m z (a - j)
  refine map_formMatrix_step_jetFiltration_le φ.isSection_bind₁ (fun j F => ?_) steps
  simpa only [pow_mul, AlgHom.toLinearMap_apply, map_mul, map_pow] using!
    (pow_dvd_pow_of_dvd (φ.le_multiplicity_iff.1 ramified) j).mul_right _
end Point
variable {ι : Type} {ν : ι → OnePoint K} {z : ι → M.Filtration} {r : ι → ℝ}
variable (ν z r) in
noncomputable def ParabolicBundle.parabolicSections (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (jetFiltration (ν v) e (z v)).step (r v)
theorem ParabolicBundle.mem_parabolicSections [Finite ι] {x : Fin e → M.Carrier} :
    x ∈ parabolicSections ν z r e ↔
      ∀ v, ∀ j < e, moduleJet (ν v) x j ∈ ((z v).step (r v - j)).toSubmodule :=
  RankModule.mem_iInf.trans <| forall_congr' fun _ =>
    Sub.mem_comap.trans (Sub.mem_box.trans Fin.forall_iff)
theorem ParabolicBundle.parabolicSections_mono {z' : ι → M.Filtration} {r' : ι → ℝ}
    (h : ∀ v (j : ℕ), (z v).step (r v - j) ≤ (z' v).step (r' v - j)) :
    parabolicSections ν z r e ≤ parabolicSections ν z' r' e :=
  iInf_mono fun v => Sub.comap_mono _ (Sub.box_mono fun j => h v j)
theorem ParabolicBundle.isSaturatedAt_parabolicSections {s : OnePoint K} (hs : s ∉ Set.range ν) :
    IsSaturatedAt (parabolicSections ν z r) s :=
  .iInf fun v => isSaturatedAt_step_jetFiltration fun eq => hs ⟨v, eq⟩
theorem ParabolicBundle.eventually_isSaturatedAt_parabolicSections [Finite ι] :
    ∀ᶠ s in cofinite, IsSaturatedAt (parabolicSections ν z r) s :=
  (Set.finite_range ν).eventually_cofinite_notMem.mono fun _ => isSaturatedAt_parabolicSections
theorem ValuedModule.Reduction.app_parabolicSections_le {O k : Type} [CommRing O]
    [Algebra O K] [Field k] {σ : O →+* k} {N : RankModule k} (f : M.Reduction σ N)
    {b : ι → OnePoint O} (hν : ∀ v, ν v = (b v).map (algebraMap O K)) {ν' : ι → OnePoint k}
    (hν' : ∀ v, ν' v = (b v).map σ) :
    f.app (parabolicSections ν z r e) ≤ parabolicSections ν' (z · |>.map f.subspaceHom) r e := by
  refine le_iInf fun v => (f.isLax.monotone (iInf_le _ v)).trans ?_
  simpa only [hν, hν'] using! (f.map_jetFiltration (b v) e (z v)).le (r v)
theorem ParabolicBundle.map_substitutionMatrix_parabolicSections_le {φ : RationalMap K} {κ : Type}
    {ν' : κ → OnePoint K} {j : κ → ι} {m : κ → ℕ}
    (ramified : ∀ w, m w ≤ φ.multiplicity (ν' w) (ν (j w))) :
    (parabolicSections ν z r e).map (φ.substitutionMatrix e) ≤
      parabolicSections ν' (fun w => (m w : ℝ≥0) • z (j w)) (fun w => m w * r (j w)) _ :=
  le_iInf fun w => (Sub.map_mono _ (iInf_le _ (j w))).trans
    (map_substitutionMatrix_step_jetFiltration_le φ (ramified w))
variable [Fintype ι]
theorem ParabolicBundle.parabolicSections_eq_comap {m : ι → ℕ} (top : ∀ v, (z v).step (r v - m v) = ⊤) :
    parabolicSections ν z r e =
      (Sub.box fun c : Σ v, Fin (m v) => (z c.1).step (r c.1 - c.2)).comap
        (jointJetMatrix ν m e) := by
  apply ValuedModule.Sub.ext
  intro x
  rw [Sub.mem_comap, Sub.mem_box, Sigma.forall]
  exact RankModule.mem_iInf.trans <| forall_congr' fun v =>
    (mem_step_jetFiltration_of_step_eq_top (top v)).trans Nat.forall_lt_iff_fin
theorem ParabolicBundle.isDefinableFrom_parabolicSections {𝒰 : Set (M.Sub Unit)}
    (hz : ∀ v, (z v).StepsIn {U | IsDefinableFrom 𝒰 U}) :
    IsDefinableFrom 𝒰 (parabolicSections ν z r e) :=
  .iInf fun v => .comap (.box fun _ => hz v _) _
theorem ParabolicBundle.dim_comap_jointJetMatrix (ν : ι ↪ OnePoint K) {m : ι → ℕ}
    (he : ∑ v, m v ≤ e) (B : M.Sub (Σ v, Fin (m v))) :
    dim (B.comap (jointJetMatrix ν m e)) = e - ∑ v, m v + dim B := by
  classical
  simp [dim_comap_of_right_inverse (exists_jointJetMatrix_mul_eq_one ν he)]
end
end

-- New.Foundations.Sections.Subbundle
section
open Polynomial Filter Topology RankModule ValuedModule MetricLattice CompleteMetricLattice
noncomputable section
theorem Finset.sum_range_mul_div (f : ℕ → ℝ) (m n : ℕ) :
    ∑ i ∈ .range (m * n), f (i / m) = m * ∑ j ∈ .range n, f j := by
  rw [mul_comm m n]
  simpa [sum_range, Fintype.sum_prod_type, mul_sum] using!
    finProdFinEquiv.symm.sum_comp fun p : Fin n × Fin m => f p.1
namespace ParabolicBundle
variable {K : Type} [Field K] {M : RankModule K} [Infinite K] {s : OnePoint K} {e : ℕ}
  {A : M.Sub (Fin e)} {S : M.Sub Unit} {r : ℝ}
def genericDim {ι : Type} [Fintype ι] (y : OnePoint K → M.Sub ι) : ℝ :=
  limUnder (hyperfilter (OnePoint K)) fun s => dim (y s)
theorem tendsto_dim {ι : Type} [Fintype ι] (y : OnePoint K → M.Sub ι) :
    Tendsto (fun s => dim (y s)) (hyperfilter (OnePoint K)) (𝓝 (genericDim y)) :=
  ((hyperfilter (OnePoint K))).tendsto_limUnder_of_norm_le <| .of_forall fun _ =>
    (Real.norm_of_nonneg (val_nonneg _)).trans_le (dim_mono le_top)
variable (M) in
def familyPremodule : Premodule K where
  Obj ι _ := OnePoint K → M.Sub ι
  hom y y' := ⨅ s, (y s).hom (y' s)
  mapSup y t y' s := (y s).mapSup t (y' s)
  infComap y t y' s := (y s).infComap t (y' s)
  val := genericDim
  nonempty _ _ := inferInstance
  one_mem := fun y => (Submodule.mem_iInf _).2 (fun i => M.one_mem (y i))
  mul_mem := by
    simp only [Submodule.mem_iInf]
    exact fun h h' s => M.mul_mem (h s) (h' s)
  mem_mapSup := by
    intros
    simp only [Submodule.mem_iInf]
    exact ⟨fun h => ⟨fun i => (M.mem_mapSup.1 (h i)).1, fun i => (M.mem_mapSup.1 (h i)).2⟩,
      fun h i => M.mem_mapSup.2 ⟨h.1 i, h.2 i⟩⟩
  mem_infComap := by
    intros
    simp only [Submodule.mem_iInf]
    exact ⟨fun h => ⟨fun i => (M.mem_infComap.1 (h i)).1, fun i => (M.mem_infComap.1 (h i)).2⟩,
      fun h i => M.mem_infComap.2 ⟨h.1 i, h.2 i⟩⟩
  val_mono le := le_of_tendsto_of_tendsto' (tendsto_dim _) (tendsto_dim _) fun s =>
    M.val_mono ((Submodule.mem_iInf _).1 le s)
  modular y t y' := tendsto_nhds_unique ((tendsto_dim _).add (tendsto_dim _))
    (((tendsto_dim y).add (tendsto_dim y')).congr fun s => (M.modular (y s) t (y' s)).symm)
variable (M) in
abbrev GenericFibre : Type 1 := (familyPremodule M).completion.Sub Unit
def germ : LatticeHom (OnePoint K → M.Sub Unit) (GenericFibre M) where
  toFun := (familyPremodule M).toSub
  map_sup' y y' := by simpa [familyPremodule] using! (familyPremodule M).toSub_mapSup y y' 1
  map_inf' y y' := by simpa [familyPremodule] using! (familyPremodule M).toSub_infComap y y' 1
theorem tendsto_val_germ (y : _ → M.Sub Unit) :
    Tendsto (fun s => dim (y s)) (hyperfilter (OnePoint K)) (𝓝 (val (germ y))) :=
  (tendsto_dim y).trans_eq (congrArg 𝓝 ((familyPremodule M).val_toSub y).symm)
theorem tendsto_dist_germ (y y' : _ → M.Sub Unit) :
    Tendsto (fun s => dist (y s) (y' s)) (hyperfilter (OnePoint K)) (𝓝 (dist (germ y) (germ y'))) := by
  simp only [MetricLattice.dist_eq, ← SupHomClass.map_sup, ← InfHomClass.map_inf]
  exact (tendsto_val_germ (y ⊔ y')).sub (tendsto_val_germ (y ⊓ y'))
theorem germ_congr {y y' : _ → M.Sub Unit} (eq : y =ᶠ[cofinite] y') : germ y = germ y' :=
  dist_eq_zero.1 <| tendsto_nhds_unique (tendsto_dist_germ y y') <|
    tendsto_nhds_of_eventually_eq (hyperfilter_le_cofinite (eq.mono fun _ => dist_eq_zero.2))
theorem val_germ {y : _ → M.Sub Unit} (eq : ∀ᶠ s in cofinite, dim (y s) = r) : val (germ y) = r :=
  tendsto_nhds_unique (tendsto_val_germ y)
    (tendsto_nhds_of_eventually_eq (hyperfilter_le_cofinite eq))
instance : CompleteMetricLattice (GenericFibre M) :=
  have dense : DenseRange germ := (familyPremodule M).denseRange_toSub Unit
  { top := germ ⊤
    bot := germ ⊥
    le_top x := dense.induction_on x isClosed_Iic fun _ => OrderHomClass.mono germ le_top
    bot_le x := dense.induction_on x isClosed_Ici fun _ => OrderHomClass.mono germ bot_le
    val_bot := val_germ (y := ⊥) (by simp [dim_bot]) }
variable (M) in
def Subbundle : Type 1 :=
  closure (latticeClosure {germ A.valuesAt | (e : ℕ) (A : M.Sub (Fin e))})
namespace Subbundle
instance : CompleteMetricLattice (Subbundle M) :=
  .ofClosure ⟨1, .pow ⊥ _, congrArg germ (funext (valuesAt_pow_one ⊥))⟩
    ⟨1, .pow ⊤ _, congrArg germ (funext (valuesAt_pow_one ⊤))⟩
theorem val_top_eq_one : val (⊤ : Subbundle M) = 1 := val_germ (y := ⊤) (by simp [dim_top])
variable (A) in
def span : Subbundle M := ⟨_, subset_closure (subset_latticeClosure ⟨e, A, rfl⟩)⟩
variable {n : ℕ} {B : M.Sub (Fin n)} (x : Subbundle M) {x' : Subbundle M}
variable (A) in
theorem tendsto_val_span : Tendsto (fun s => dim (A.valuesAt s)) (hyperfilter (OnePoint K)) (𝓝 (val (span A))) :=
  tendsto_val_germ _
theorem span_le_span (le : ∀ᶠ s in cofinite, A.valuesAt s ≤ B.valuesAt s) : span A ≤ span B :=
  le_of_inf_eq (α := GenericFibre M) <|
    (germ.map_inf' ..).symm.trans (germ_congr (le.mono fun _ => inf_eq_left.2))
theorem span_congr (eq : ∀ᶠ s in cofinite, A.valuesAt s = B.valuesAt s) : span A = span B :=
  Subtype.ext (germ_congr eq)
theorem span_mono {A' : M.Sub (Fin e)} (le : A ≤ A') : span A ≤ span A' :=
  span_le_span (.of_forall fun _ => Sub.map_mono _ le)
variable (s A) in
theorem span_map_localParameter :
    span (A.map (mulLocalParameter s e)) = span A :=
  span_congr ((eventually_cofinite_ne s).mono fun _ ne => valuesAt_map_localParameter ne A)
section Saturated
variable {c : ∀ e, M.Sub (Fin e)} (hc : ∀ᶠ s in cofinite, IsSaturatedAt c s)
include hc
theorem monotone_span : Monotone fun e => span (c e) := fun _ _ le =>
  let ⟨s, hs⟩ := hc.exists
  span_le_span ((eventually_cofinite_ne s).mono fun _ ne => hs.monotone_valuesAt ne le)
theorem val_span_eq_dim_sub (e : ℕ) : val (span (c e)) = dim (c e) - dim (c (e - 1)) :=
  val_germ (hc.mono fun _ hs => hs.dim_valuesAt e)
theorem dim_eq_sum_val_span (e : ℕ) : dim (c e) = ∑ j ∈ .range e, val (span (c (j + 1))) := by
  simpa [val_span_eq_dim_sub hc, dim_of_isEmpty] using! (Finset.sum_range_sub (dim <| c ·) e).symm
end Saturated
def sections (e : ℕ) : M.Sub (Fin e) := sSup {A | span A ≤ x}
theorem gc_span_sections (e : ℕ) : GaloisConnection span (sections (M := M) · e) := by
  have lipschitz : LipschitzWith 1 (span : M.Sub (Fin e) → _) := .mk_one fun A B =>
    le_of_tendsto' (tendsto_dist_germ _ _) fun _ => RankModule.dist_map_le _ A B
  have sup (A B : M.Sub (Fin e)) : span (A ⊔ B) = span A ⊔ span B := Subtype.ext <|
    (congrArg germ (funext fun _ => (Sub.gc_map_comap _).l_sup)).trans (germ.map_sup' ..)
  have bot : span (⊥ : M.Sub (Fin e)) = ⊥ := eq_bot_of_val_nonpos (val_germ (by simp [dim_bot])).le
  have attained (x : Subbundle M) : span (x.sections e) ≤ x := by
    let S := {A : M.Sub (Fin e) | span A ≤ x}
    have closed : IsClosed S := isClosed_le lipschitz.continuous continuous_const
    have joins : SupClosed S := fun A hA B hB => (sup A B).trans_le (sup_le hA hB)
    have nonempty : S.Nonempty := ⟨⊥, bot.trans_le bot_le⟩
    show sSup S ∈ S
    exact closed.sInf_mem_of_directedOn (L := (M.Sub _)ᵒᵈ) subset_rfl nonempty joins.directedOn
  exact fun A x => ⟨fun le => le_sSup le, fun le => (span_mono le).trans (attained x)⟩
variable (e) in
theorem span_sections_le : span (x.sections e) ≤ x := (gc_span_sections e).l_u_le x
variable (s) in
theorem isSaturatedAt_sections : IsSaturatedAt x.sections s := fun e =>
  eq_of_forall_le_iff fun A => by
    rw [← Sub.map_le_iff_le_comap, ← gc_span_sections, span_map_localParameter, gc_span_sections]
theorem monotone_span_sections : Monotone fun e => span (x.sections e) :=
  monotone_span (.of_forall x.isSaturatedAt_sections)
variable (s) in
theorem monotone_valuesAt_sections : Monotone fun e => (x.sections e).valuesAt s :=
  let ⟨t, ne⟩ := exists_ne s
  (x.isSaturatedAt_sections t).monotone_valuesAt ne.symm
variable (s e) in
theorem dim_valuesAt_sections : dim ((x.sections e).valuesAt s) = val (span (x.sections e)) := by
  rw [val_span_eq_dim_sub (.of_forall x.isSaturatedAt_sections),
    (x.isSaturatedAt_sections s).dim_valuesAt]
def sectionDeficit (e : ℕ) : ℝ := e * val x - dim (x.sections e)
theorem sectionDeficit_eq_sum :
    x.sectionDeficit e = ∑ j ∈ .range e, (val x - val (span (x.sections (j + 1)))) := by
  simp [sectionDeficit, dim_eq_sum_val_span (.of_forall x.isSaturatedAt_sections)]
theorem monotone_sectionDeficit : Monotone x.sectionDeficit := monotone_nat_of_le_succ fun e => by
  simp only [sectionDeficit_eq_sum, Finset.sum_range_succ]
  linarith [val_mono (x.span_sections_le (e + 1))]
theorem sectionDeficit_nonneg : 0 ≤ x.sectionDeficit e := by
  simpa [sectionDeficit_eq_sum (e := 0)] using x.monotone_sectionDeficit e.zero_le
theorem dim_le_mul_val_span : dim A ≤ e * val (span A) :=
  (dim_mono ((gc_span_sections e).le_u_l A)).trans (sub_nonneg.1 (span A).sectionDeficit_nonneg)
theorem sectionDeficit_sup_add_sectionDeficit_inf_le : (x ⊔ x').sectionDeficit e +
    (x ⊓ x').sectionDeficit e ≤ x.sectionDeficit e + x'.sectionDeficit e := by
  have join := dim_mono (M := M) ((gc_span_sections e).monotone_u.le_map_sup x x')
  simp only [sectionDeficit, (gc_span_sections e).u_inf]
  linear_combination join + e * val_sup_add_val_inf x x' -
    val_sup_add_val_inf (x.sections e) (x'.sections e)
variable (M) in
def finiteDegree : Sublattice (Subbundle M) where
  carrier := {x | BddAbove (.range x.sectionDeficit)}
  supClosed' x hx x' hx' := (hx.range_add hx').range_mono _ fun e => by
    grw [← sectionDeficit_sup_add_sectionDeficit_inf_le, ← (x ⊓ x').sectionDeficit_nonneg, add_zero]
  infClosed' x hx x' hx' := (hx.range_add hx').range_mono _ fun e => by
    grw [← sectionDeficit_sup_add_sectionDeficit_inf_le, ← (x ⊔ x').sectionDeficit_nonneg, zero_add]
theorem span_mem : span A ∈ finiteDegree M := by
  set x := span A
  have spans (j) (le : e ≤ j) : span (x.sections (j + 1)) = x :=
    (x.span_sections_le _).antisymm <|
      calc x = span (x.sections e) := ((gc_span_sections e).l_u_l_eq_l A).symm
        _ ≤ _ := x.monotone_span_sections (le.trans j.le_succ)
  refine (tendsto_atTop_of_eventually_const (x := x.sectionDeficit e) (i₀ := e)
    fun n le => ?_).bddAbove_range
  simp only [sectionDeficit_eq_sum]
  exact Finset.eventually_constant_sum (by simp +contextual [spans]) le
theorem dense_finiteDegree : Dense (finiteDegree M : Set (Subbundle M)) := by
  let incl : LatticeHom (Subbundle M) (GenericFibre M) :=
    ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have generated : latticeClosure {germ A.valuesAt | (e : ℕ) (A : M.Sub (Fin e))} ⊆
      (finiteDegree M).map incl :=
    latticeClosure_min (fun _ ⟨_, A, eq⟩ => ⟨span A, span_mem, eq⟩) (Sublattice.isSublattice _)
  exact Subtype.dense_iff.2 (closure_mono generated)
variable (M) in
def const : MetricLatticeHom (M.Sub Unit) (Subbundle M) where
  toFun S := span (S.pow (Fin 1))
  monotone' _ _ le := span_mono (Sub.box_mono fun _ => le)
  val_map _ := val_germ (by simp [valuesAt_pow_one])
  map_top' := Subtype.ext <| congrArg germ <| funext (valuesAt_pow_one ⊤)
theorem const_mem (S : M.Sub Unit) : const M S ∈ finiteDegree M := span_mem
theorem top_mem_finiteDegree : ⊤ ∈ finiteDegree M := (const M).map_top' ▸ const_mem ⊤
theorem bot_mem : ⊥ ∈ finiteDegree M := (const M).map_bot' ▸ const_mem ⊥
theorem sections_const (S : M.Sub Unit) : (const M S).sections e = S.pow (Fin e) := by
  have values : span (S.pow (Fin e)) ≤ const M S := span_le_span <| .of_forall fun s => by
    grw [valuesAt_pow_one, Sub.valuesAt, Sub.map_pow_le, Sub.pow_unit]
  have dim_le : dim ((const M S).sections e) ≤ dim (S.pow (Fin e)) := by
    grw [sub_nonneg.1 (sectionDeficit_nonneg _), MetricLatticeHom.val_map, dim_pow,
      Fintype.card_fin]
  exact (eq_of_le_of_val_le ((gc_span_sections e).le_u values) dim_le).symm
structure PreservesRank {L : Type*} [CompleteMetricLattice L] (g : ∀ e, M.Sub (Fin e) → L) :
    Prop where
  top_le : val (⊤ : L) ≤ 1
  mono e : Monotone (g e)
  grows x : Monotone fun e => g e (sections x e)
  dim_le x e : dim (sections x e) ≤ e * val (g e (sections x e))
  val_le x e : val (g e (sections x e)) ≤ val x
namespace PreservesRank
variable {L : Type*} [CompleteMetricLattice L] {g : ∀ e, M.Sub (Fin e) → L} (hg : PreservesRank g)
include hg
theorem exists_extension : ∃ F : MetricLatticeHom (Subbundle M) L,
    ∀ x ∈ finiteDegree M, F x = ⨆ e, g e (x.sections e) := by
  let join (x) := ⨆ e, g e (sections x e)
  have upper (x) : val (join x) ≤ val x :=
    le_of_tendsto' ((continuous_val.tendsto _).comp (tendsto_atTop_iSup (hg.grows x))) (hg.val_le x)
  have lower (x) (hx : x ∈ finiteDegree M) : val x ≤ val (join x) :=
    le_of_forall_nat_mul_le_add fun e =>
      calc e * val x = dim (x.sections e) + x.sectionDeficit e := (add_sub_cancel ..).symm
        _ ≤ e * val (join x) + ⨆ e, x.sectionDeficit e := by
          grw [hg.dim_le, val_mono (le_iSup (fun e => g e (x.sections e)) e), ← le_ciSup hx e]
  have mono : Monotone join := fun _ _ le =>
    iSup_mono fun e => hg.mono e ((gc_span_sections e).monotone_u le)
  exact MetricLatticeHom.exists_extension_of_dense dense_finiteDegree mono
    (hg.top_le.trans val_top_eq_one.ge) fun x hx => (upper x).antisymm (lower x hx)
def induced : MetricLatticeHom (Subbundle M) L := hg.exists_extension.choose
variable {x} in
theorem induced_eq_iSup (hx : x ∈ finiteDegree M) : hg.induced x = ⨆ e, g e (x.sections e) :=
  hg.exists_extension.choose_spec x hx
variable {x} in
theorem le_induced (le : span A ≤ x) : g e A ≤ hg.induced x :=
  calc g e A ≤ g e ((span A).sections e) := hg.mono e ((gc_span_sections e).le_u_l A)
    _ ≤ hg.induced (span A) := (le_iSup _ e).trans (hg.induced_eq_iSup span_mem).ge
    _ ≤ hg.induced x := hg.induced.mono le
theorem induced_span (large : val (span A) ≤ val (g e A)) : hg.induced (span A) = g e A :=
  (eq_of_le_of_val_le (hg.le_induced le_rfl) (by rwa [hg.induced.val_map])).symm
theorem induced_const (S : M.Sub Unit) : hg.induced (const M S) = g 1 (S.pow (Fin 1)) :=
  have large : dim S ≤ val (g 1 (S.pow (Fin 1))) := by
    simpa [↓sections_const, dim_pow] using hg.dim_le (const M S) 1
  hg.induced_span (((const M).val_map S).trans_le large)
end PreservesRank
variable (M s) in
theorem preservesRank_valuesAt : PreservesRank fun e (A : M.Sub (Fin e)) => A.valuesAt s where
  top_le := by simp
  mono _ _ _ le := valuesAt_mono le s
  grows := monotone_valuesAt_sections s
  dim_le x e := dim_le_mul_val_span.trans_eq (congrArg _ (x.dim_valuesAt_sections s e).symm)
  val_le x e := (x.dim_valuesAt_sections s e).trans_le (val_mono (x.span_sections_le e))
variable (s) in
def fibre : MetricLatticeHom (Subbundle M) (M.Sub Unit) := (preservesRank_valuesAt M s).induced
variable {x} in
theorem valuesAt_le_fibre (le : span A ≤ x) : A.valuesAt s ≤ fibre s x :=
  (preservesRank_valuesAt M s).le_induced le
variable (s e) in
theorem valuesAt_sections_le : (x.sections e).valuesAt s ≤ fibre s x :=
  valuesAt_le_fibre (x.span_sections_le e)
variable {x}
theorem fibre_span : fibre s (span A) = ((span A).sections e).valuesAt s := by
  nth_rw 1 [← (gc_span_sections e).l_u_l_eq_l A]
  exact (preservesRank_valuesAt M s).induced_span (dim_valuesAt_sections ..).ge
theorem fibre_const (S : M.Sub Unit) : fibre s (const M S) = S :=
  ((preservesRank_valuesAt M s).induced_const S).trans (valuesAt_pow_one S s)
variable (φ : RationalMap K)
variable (x e) in
theorem val_span_map_substitutionMatrix :
    val (span ((x.sections e).map (φ.substitutionMatrix e))) = val (span (x.sections e)) :=
  val_germ <| .of_forall fun s => by rw [valuesAt_map_substitutionMatrix, dim_valuesAt_sections]
variable (M) in
theorem preservesRank_substitution :
    PreservesRank fun e (A : M.Sub (Fin e)) => span (A.map (φ.substitutionMatrix e)) where
  top_le := val_top_eq_one.le
  mono _ _ _ le := span_mono (Sub.map_mono _ le)
  grows x _ _ le := span_le_span <| .of_forall fun s => by
    simpa only [valuesAt_map_substitutionMatrix] using x.monotone_valuesAt_sections (φ s) le
  dim_le x e := val_span_map_substitutionMatrix e x φ ▸ dim_le_mul_val_span
  val_le x e := val_span_map_substitutionMatrix e x φ ▸ val_mono (x.span_sections_le e)
def pullback : MetricLatticeHom (Subbundle M) (Subbundle M) :=
  (preservesRank_substitution M φ).induced
variable (x e) in
theorem map_substitutionMatrix_sections_le :
    (x.sections e).map (φ.substitutionMatrix e) ≤ (pullback φ x).sections _ :=
  (gc_span_sections _).le_u ((preservesRank_substitution M φ).le_induced (x.span_sections_le e))
theorem pullback_const : pullback φ (const M S) = const M S :=
  ((preservesRank_substitution M φ).induced_const S).trans <| span_congr <|
    .of_forall fun s => by rw [valuesAt_map_substitutionMatrix, valuesAt_pow_one, valuesAt_pow_one]
theorem fibre_pullback : fibre s (pullback φ x) = fibre (φ s) x := by
  refine dense_finiteDegree.induction (fun x hx => ?_)
    (isClosed_eq ((fibre s).continuous.comp (pullback φ).continuous) (fibre _).continuous) x
  have le : fibre (φ s) x ≤ fibre s (pullback φ x) := by
    refine ((preservesRank_valuesAt M _).induced_eq_iSup hx).trans_le (iSup_le fun e => ?_)
    rw [← valuesAt_map_substitutionMatrix]
    exact (valuesAt_mono (map_substitutionMatrix_sections_le (φ := φ) (x := x) (e := e)) s).trans
      (valuesAt_sections_le ..)
  exact (eq_of_le_of_val_le le (by simp only [MetricLatticeHom.val_map, le_rfl])).symm
variable (x e) in
theorem sectionDeficit_pullback_le :
    (pullback φ x).sectionDeficit e ≤ φ.degree * x.sectionDeficit e := by
  set y := pullback φ x
  set d := φ.degree
  have rank_le (i) : val (span (x.sections (i / d + 1))) ≤ val (span (y.sections (i + 1))) := by
    rw [← val_span_map_substitutionMatrix _ x φ]
    exact val_mono <| (span_mono (map_substitutionMatrix_sections_le ..)).trans <|
      y.monotone_span_sections (Nat.succ_le_succ (Nat.mul_div_le i d))
  calc y.sectionDeficit e ≤ y.sectionDeficit (d * e) :=
        y.monotone_sectionDeficit (Nat.le_mul_of_pos_left e φ.degree_pos)
    _ ≤ ∑ i ∈ .range (d * e), (val x - val (span (x.sections (i / d + 1)))) := by
        grw [sectionDeficit_eq_sum, ← rank_le, MetricLatticeHom.val_map]
    _ = d * x.sectionDeficit e := by rw [sectionDeficit_eq_sum, ← Finset.sum_range_mul_div]
theorem pullback_mem_finiteDegree (hx : x ∈ finiteDegree M) : pullback φ x ∈ finiteDegree M :=
  ⟨_, Set.forall_mem_range.2 fun e => (sectionDeficit_pullback_le ..).trans
    (mul_le_mul_of_nonneg_left (le_ciSup hx e) φ.degree.cast_nonneg)⟩
end Subbundle
variable (M) in
abbrev BundleFiltration : Type 1 := RealFiltration (Subbundle M)
protected noncomputable def BundleFiltration.fibre (ξ : BundleFiltration M) (s : OnePoint K) :
    M.Filtration :=
  ξ.map (Subbundle.fibre s)
end ParabolicBundle
end
end

-- New.Foundations.Sections.BundleFiltration
section
open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace
namespace ParabolicBundle
variable {K : Type} [Field K] [Infinite K] {M : RankModule K}
namespace Subbundle
variable {x : Subbundle M}
variable (x) in
noncomputable def quotientDegree : ℝ := ⨆ e, x.sectionDeficit e
theorem quotientDegree_const (U : M.Sub Unit) : (const M U).quotientDegree = 0 := by
  simp only [quotientDegree, sectionDeficit, sections_const, MetricLatticeHom.val_map]
  simp [dim_pow]
@[simp] theorem quotientDegree_bot :
    quotientDegree (⊥ : Subbundle M) = 0 := (const M).map_bot' ▸ quotientDegree_const ⊥
@[simp] theorem quotientDegree_top :
    quotientDegree (⊤ : Subbundle M) = 0 := (const M).map_top' ▸ quotientDegree_const ⊤
theorem tendsto_sectionDeficit (hx : x ∈ Subbundle.finiteDegree M) :
    Tendsto x.sectionDeficit atTop (𝓝 x.quotientDegree) :=
  tendsto_atTop_ciSup x.monotone_sectionDeficit hx
end Subbundle
namespace BundleFiltration
open Subbundle
variable (ξ : BundleFiltration M) (z : M.Filtration)
noncomputable def quotientDegree : ℝ := lovasz Subbundle.quotientDegree ξ
theorem quotientDegree_nonneg : 0 ≤ ξ.quotientDegree := MeasureTheory.integral_nonneg fun _ => by
  simpa [step_zero, apply_ite Subbundle.quotientDegree] using!
    Real.iSup_nonneg fun _ => Subbundle.sectionDeficit_nonneg _
theorem quotientDegree_smul (c : ℝ≥0) : quotientDegree (c • ξ) = c * ξ.quotientDegree :=
  lovasz_smul ..
theorem quotientDegree_const : quotientDegree (z.map (Subbundle.const M)) = 0 := by
  simp only [quotientDegree, lovasz_map, Subbundle.quotientDegree_const]
  simp [lovasz]
structure HasFiniteDegreeSteps : Prop where
  isFinite : ξ.IsFinite
  stepsIn : ξ.StepsIn (Subbundle.finiteDegree M)
namespace HasFiniteDegreeSteps
variable {ξ z} (hξ : ξ.HasFiniteDegreeSteps)
include hξ in
protected theorem smul (c : ℝ≥0) : HasFiniteDegreeSteps (c • ξ) :=
  ⟨hξ.isFinite.smul c, hξ.stepsIn.smul top_mem_finiteDegree bot_mem c⟩
protected theorem const (finite : z.IsFinite) : HasFiniteDegreeSteps (z.map (Subbundle.const M)) :=
  ⟨finite.map _, fun _ => const_mem _⟩
include hξ in
protected theorem pullback (φ : RationalMap K) : HasFiniteDegreeSteps (ξ.map (pullback φ)) :=
  ⟨hξ.isFinite.map _, fun a => pullback_mem_finiteDegree φ (hξ.stepsIn a)⟩
include hξ in
theorem quotientDegree_pullback_le (φ : RationalMap K) :
    quotientDegree (ξ.map (pullback φ)) ≤ φ.degree * ξ.quotientDegree := by
  rw [quotientDegree, quotientDegree, lovasz_map, ← lovasz_const_mul]
  exact hξ.isFinite.lovasz_mono
    (by simp [BoundedOrderHom.map_bot']) (by simp [BoundedOrderHom.map_top'])
    fun a => ciSup_le fun e => by
      grw [sectionDeficit_pullback_le, le_ciSup (hξ.stepsIn a) e, Subbundle.quotientDegree]
end HasFiniteDegreeSteps
end BundleFiltration
open Subbundle
variable (e : ℕ) (z : M.Filtration) {x : Subbundle M}
variable (x) in
noncomputable def Subbundle.interpolation : M.Sub (Fin e) :=
  (Sub.box fun i : Σ _ : Fin e, Fin 1 => fibre ((Fin.valEmbedding.trans (Infinite.natEmbedding (OnePoint K))) i.1) x).comap (jointJetMatrix (Fin.valEmbedding.trans (Infinite.natEmbedding (OnePoint K))) _ e)
theorem dim_interpolation : dim (x.interpolation e) = e * val x :=
  (dim_comap_jointJetMatrix (Fin.valEmbedding.trans (Infinite.natEmbedding (OnePoint K))) (by simp) _).trans
    (by simp [-OrderHom.toFun_eq_coe, dim_box, MetricLatticeHom.val_map])
theorem sections_le_interpolation : x.sections e ≤ x.interpolation e :=
  fun f hf => Sub.mem_comap.2 <| Sub.mem_box.2 fun ⟨_, 0⟩ =>
    Sub.mem_toSubmodule.2 (valuesAt_sections_le _ e _ (Sub.mem_map.2 ⟨f, hf, rfl⟩))
theorem interpolation_const (S : M.Sub Unit) : (const M S).interpolation e = S.pow (Fin e) := by
  refine .symm (eq_of_le_of_val_le ((sections_const S).ge.trans (sections_le_interpolation e)) ?_)
  simp only [dim_interpolation, MetricLatticeHom.val_map, dim_pow, Fintype.card_fin, le_rfl]
variable {O : Type} [CommRing O] [Algebra O K] {N : RankModule O} (r : M.Reduction (.id O) N)
  (e : ℕ+)
noncomputable def reducedInterpolation :
    MetricLatticeHom (Subbundle M) (Rescaled (N.Sub (Fin e)) e) where
  toFun x := r.subspaceHom (x.interpolation e)
  monotone' _ _ le :=
    r.isLax.monotone (Sub.comap_mono _ (Sub.box_mono fun _ => (fibre _).mono le))
  val_map x := show val (r.subspaceHom _) / _ = _ by
    rw [MetricLatticeHom.val_map]
    simp [dim_interpolation]
  map_top' := by
    rw [← (const M).map_top', interpolation_const, Sub.top_pow]
    exact r.subspaceHom.map_top'
theorem map_const_map_reducedInterpolation : (z.map (const M)).map (reducedInterpolation r e) =
    (Filtration.pow (z.map r.subspaceHom) (Fin e)).rescale e := by
  rw [← r.map_pow]
  exact RealFiltration.ext fun _ => congrArg r.subspaceHom (interpolation_const ..)
end ParabolicBundle
end

-- New.Foundations.Sections.JetFiltration
section
open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace
namespace ParabolicBundle
section Ring
variable {A : Type} [CommRing A] {M : RankModule A} (s : OnePoint A) (e : ℕ) (z z' : M.Filtration)
set_option maxHeartbeats 1200000 in
theorem map_expansionHom_pow : (z.pow (Fin e)).map (expansionHom s e) = z.pow (Fin e) :=
  (eq_of_le_of_mean_le (fun _ => Sub.map_le_iff_le_comap.1 (Sub.map_pow_le ..))
    (mean_map ..).le).symm
theorem inner_pow_jetFiltration :
    ⟪z.pow (Fin e), jetFiltration s e z'⟫ = e * ⟪z, z'⟫ + ∑ j : Fin e, j * z.mean := by
  rw [← map_expansionHom_pow s, jetFiltration, (isConeEmbedding_map _ (Sub.comap_inf _)).map_inner]
  simp [Filtration.inner_pi, inner_shift, Finset.sum_add_distrib]
theorem jetFiltration_coneAdd :
    jetFiltration s e ((ConeAdd.coneAdd z z')) = (ConeAdd.coneAdd (jetFiltration s e z) (z'.pow (Fin e))) := by
  calc jetFiltration s e ((ConeAdd.coneAdd z z'))
    _ = ((ConeAdd.coneAdd (Filtration.box fun j : Fin e => z.shift j) (z'.pow _))).map (expansionHom s e) := by
        simp only [jetFiltration, ← shift_coneAdd, Filtration.pi_coneAdd]
    _ = _ := by
        rw [(isConeEmbedding_map _ (Sub.comap_inf _)).map_coneAdd,
          map_expansionHom_pow, jetFiltration]
end Ring
variable {K : Type} [Field K] {M : RankModule K} {s : OnePoint K} {z : M.Filtration} {e : ℕ}
  {c : ∀ e, M.Sub (Fin e)}
theorem lovasz_dim_valuesAt {R : ℕ} (hz : z.HasIntegerJumps R) (A : M.Sub (Fin e)) :
    letI v (U) := dim ((A ⊓ U).valuesAt s)
    lovasz v (jetFiltration s e z) =
      ∑ j ∈ .range (2 * R), v ((jetFiltration s e z).step (R - j)) - R * v ⊤ := by
  set J := jetFiltration s e z
  let v (U) := dim ((A ⊓ U).valuesAt s)
  have integer (a : ℝ) : J.step ⌈a⌉ = J.step a := by
    simp [J, step_jetFiltration, ← hz.step_ceil (_ - _)]
  have low : const (-R) ≤ J :=
    const_le_iff.2 (step_jetFiltration_eq_top_of_step_eq_top (hz.isBounded.top _ le_rfl))
  have high (a) (lt : a > (R : ℝ)) : v (J.step a) = 0 := by
    have vanish : (A ⊓ J.step a).valuesAt s ≤ ⊥ := by
      refine (valuesAt_mono inf_le_right s).trans ?_
      grw [Sub.valuesAt, map_jetRow_step_jetFiltration_le,
        hz.isBounded.bot _ (by simpa)]
    simp [v, le_bot_iff.1 vanish, dim_bot]
  simpa [lovasz, two_mul, v] using
    integral_mul_sub_eq_sum integer (by simp [v, dim_bot]) low high continuous_one
noncomputable def valuesOfWeight (c : ∀ e, M.Sub (Fin e)) (s : OnePoint K) (z : M.Filtration)
    (a : ℝ) : M.Sub Unit :=
  ⨆ e, (c e ⊓ (jetFiltration s e z).step a).valuesAt s
theorem tendsto_dim_valuesOfWeight [Infinite K] (generic : ∀ᶠ t in cofinite, IsSaturatedAt c t)
    (a : ℝ) :
    Tendsto (fun k => dim ((c (k + 1) ⊓ (jetFiltration s _ z).step a).valuesAt s)) atTop
      (𝓝 (dim (valuesOfWeight c s z a))) :=
  let ⟨_, ht, ne⟩ := (generic.and (eventually_cofinite_ne s)).exists
  have grows := (ht.inf (isSaturatedAt_step_jetFiltration ne.symm)).monotone_valuesAt ne.symm
  (continuous_val.tendsto _).comp ((tendsto_atTop_iSup grows).comp (tendsto_add_atTop_nat 1))
namespace IsSaturatedAt
variable (hc : IsSaturatedAt c s)
include hc
theorem dim_inf_step_jetFiltration_succ (a : ℝ) (e : ℕ) :
    dim (c (e + 1) ⊓ (jetFiltration s _ z).step a) =
      dim (c e ⊓ (jetFiltration s e z).step (a - 1)) +
        dim ((c (e + 1) ⊓ (jetFiltration s _ z).step a).valuesAt s) := by
  rw [dim_eq_dim_comap_add_dim_valuesAt s, Sub.comap_inf, hc,
    comap_localParameter_step_jetFiltration]
theorem inner_jetFiltration (e : ℕ) :
    letI v (k U) := dim ((c (k + 1) ⊓ U).valuesAt s)
    ⟪indicator (c e), jetFiltration s e z⟫ =
      ∑ k ∈ .range e, (dim (c k) + lovasz (v k) (jetFiltration s (k + 1) z)) := by
  induction e with
  | zero => simp [Subsingleton.elim (c 0) ⊥, inner_indicator_bot]
  | succ e ih =>
    let v (U) := dim ((c (e + 1) ⊓ U).valuesAt s)
    let J := jetFiltration s (e + 1) z
    let J' := (jetFiltration s e z).shift 1
    have step (a) : val (c (e + 1) ⊓ J.step a) - val (c e ⊓ J'.step a) = v (J.step a) :=
      sub_eq_of_eq_add' (hc.dim_inf_step_jetFiltration_succ a e)
    have divided : ⟪indicator (c (e + 1)), J⟫ - ⟪indicator (c e), J'⟫ = lovasz v J := by
      simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← MeasureTheory.integral_sub,
        integrable_val_inf_sub]
      congr with a
      rw [sub_sub_sub_comm, step, step_zero, step_zero]
      split_ifs <;> simp [v, hc.dim_valuesAt, dim_bot]
    rw [Finset.sum_range_succ, ← ih, ← divided, inner_shift, mean_indicator]
    ring
theorem inner_jetFiltration_zero (e : ℕ) :
    ⟪indicator (c e), jetFiltration s e 0⟫ = ∑ k ∈ Finset.range e, dim (c k) := by
  simp [hc.inner_jetFiltration, lovasz_dim_valuesAt .zero]
end IsSaturatedAt
end ParabolicBundle
end

-- New.Foundations.Sections.LocalDegree
section
open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace
namespace ParabolicBundle
open Subbundle BundleFiltration FiltrationPairing
variable {K : Type} [Field K] [Infinite K] {M : RankModule K} (s : OnePoint K) (z : M.Filtration)
  {x : Subbundle M} {c : ∀ e, M.Sub (Fin e)}
section Tower
variable {O : Type} [CommRing O] [Algebra O K] {N : ℕ+ → RankModule O}
  (r : ∀ e, M.Reduction (.id O) (N e)) (Θ : ∀ e, (N e).Filtration) (s : OnePoint O)
noncomputable def jetPairing : FiltrationPairing (Subbundle M) 1 :=
  .ofTower (fun e => reducedInterpolation (r e) e) fun e => (jetFiltration s e (Θ e)).rescale e
theorem rescale_jetFiltration_coneAdd {N : RankModule O} (r : M.Reduction (.id O) N) (w) (e : ℕ+) :
    (ConeAdd.coneAdd ((jetFiltration s e w).rescale e) ((z.map (const M)).map (reducedInterpolation r e))) =
      (jetFiltration s e ((ConeAdd.coneAdd w (z.map r.subspaceHom)))).rescale e := by
  rw [map_const_map_reducedInterpolation, jetFiltration_coneAdd, rescale_coneAdd]
theorem tendsto_jetPairing_indicator (le : c ≤ x.sections)
    (bounded : BddAbove (.range fun e : ℕ => e * val x - dim (c e))) :
    letI weight (e : ℕ+) (w) := ⟪indicator ((r e).subspaceHom (c e)), jetFiltration s e w⟫
    Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (weight e ((ConeAdd.coneAdd (Θ e) (z.map (r e).subspaceHom))) - weight e (Θ e)))
      (hyperfilter ℕ+) (𝓝 ((jetPairing r Θ s).pair (indicator x) (z.map (const M)))) := by
  obtain ⟨C, bound⟩ := bounded
  have inside (e) : c e ≤ x.interpolation e := (le e).trans (sections_le_interpolation e)
  let f (e : ℕ+) := (r e).subspaceHom (ι := Fin e)
  have near (e : ℕ+) : e * dist (reducedInterpolation (r e) e x) (f e (c e)) ≤ C := calc
    _ = dist (f e (x.interpolation e)) (f e (c e)) := mul_div_cancel₀ _ (by simp)
    _ ≤ dist (x.interpolation e) (c e) := (r e).dist_app_le ..
    _ = e * val x - dim (c e) := by rw [dist_comm, dist_of_le (inside e), ← dim_interpolation]
    _ ≤ C := bound ⟨e, rfl⟩
  let y (e : ℕ+) := (indicator (f e (c e))).rescale e
  let Ξ (e : ℕ+) := (jetFiltration s e (Θ e)).rescale e
  have limit : Tendsto (fun e : ℕ+ =>
      ⟪y e, (ConeAdd.coneAdd (Ξ e) ((z.map (const M)).map (reducedInterpolation (r e) e)))⟫ - ⟪y e, Ξ e⟫)
      (hyperfilter ℕ+) (𝓝 ((jetPairing r Θ s).pair (indicator x) (z.map (const M)))) :=
    tendsto_ofTower_indicator _ _ near
  simpa only [y, Ξ, rescale_jetFiltration_coneAdd, inner_rescale, mul_sub] using limit
theorem jetPairing_const (η : M.Filtration) :
    (jetPairing r Θ s).pair (η.map (const M)) (z.map (const M)) =
      (ofTower (r · |>.subspaceHom) Θ).pair η z := by
  refine tendsto_nhds_unique ((tendsto_ofTower ..).congr fun e => ?_) (tendsto_ofTower ..)
  rw [rescale_jetFiltration_coneAdd, map_const_map_reducedInterpolation]
  simp [inner_rescale, inner_pow_jetFiltration, ← mul_sub]
end Tower
noncomputable def localPairing : FiltrationPairing (Subbundle M) 1 :=
  jetPairing (fun _ => (1 : M.Hom M).toReduction) 0 s
noncomputable abbrev BundleFiltration.localDegree (ξ : BundleFiltration M) : ℝ :=
  (localPairing s).pair ξ (z.map (Subbundle.const M))
theorem mul_localDegree_le_of_finiteDegree {L : Type*} [CompleteMetricLattice L]
    (f : MetricLatticeHom (Subbundle M) L) (g : RealFiltration L → ℝ) {c : ℝ}
    (continuous : Continuous g) (integral : ∀ {y}, y.IsFinite → g y = lovasz (g <| indicator ·) y)
    (bot : g (indicator ⊥) = 0) (top : g (indicator ⊤) = c * z.mean)
    (le : ∀ x ∈ finiteDegree M, c * localDegree s z (indicator x) ≤ g (indicator (f x))) (ξ) :
    c * localDegree s z ξ ≤ g (ξ.map f) := by
  have hc : Continuous (localDegree s z) :=
    (localPairing s).continuous_pair (z.map (const M))
  have step (x) : c * localDegree s z (indicator x) ≤ g (indicator (f x)) :=
    dense_finiteDegree.induction le (isClosed_le
      (continuous_const.mul (hc.comp RealFiltration.continuous_indicator))
      (continuous.comp (RealFiltration.continuous_indicator.comp f.continuous))) x
  refine dense_isFinite.induction (fun ξ finite => ?_) (isClosed_le
    (continuous_const.mul hc) (continuous.comp (RealFiltration.continuous_map f))) ξ
  rw [localDegree, eq_lovasz _ finite, integral (finite.map f), ← lovasz_const_mul, lovasz_map]
  exact finite.lovasz_mono (by simp [f.map_bot', bot]) (by simp [f.map_top', top, mean_map])
    fun _ => step _
theorem tendsto_localDegree_indicator (le : c ≤ x.sections)
    (bounded : BddAbove (.range fun e : ℕ => e * val x - dim (c e))) :
    letI weight (e : ℕ+) (w) := ⟪indicator (c e), jetFiltration s e w⟫
    Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (weight e z - weight e 0)) (hyperfilter ℕ+)
      (𝓝 (localDegree s z (indicator x))) := by
  simpa only [Pi.zero_apply, zero_coneAdd] using!
    tendsto_jetPairing_indicator z (fun _ => (1 : M.Hom M).toReduction) 0 s le bounded
variable {s z} {R m : ℕ} {φ : RationalMap K} {ξ : BundleFiltration M} (hz : z.HasIntegerJumps R)
include hz
section Saturated
variable {δ : ℝ} (le : c ≤ x.sections)
  (deficit : Tendsto (fun e : ℕ => e * val x - dim (c e)) atTop (𝓝 δ))
  (hc : IsSaturatedAt c s) (generic : ∀ᶠ t in cofinite, IsSaturatedAt c t)
include le deficit hc generic
theorem localDegree_indicator_of_le_sections : localDegree s z (indicator x) =
    ∑ j ∈ .range (2 * R), dim (valuesOfWeight c s z (R - j)) - R * val x := by
  let gain (k) := ∑ j ∈ .range (2 * R),
    dim ((c (k + 1) ⊓ (jetFiltration s _ z).step (R - j)).valuesAt s) -
      R * (dim (c (k + 1)) - dim (c k))
  have total (e) : ⟪indicator (c e), jetFiltration s e z⟫ - ⟪indicator (c e), jetFiltration s e 0⟫ =
      ∑ k ∈ .range e, gain k := by
    rw [hc.inner_jetFiltration_zero, hc.inner_jetFiltration]
    simp [gain, lovasz_dim_valuesAt hz, hc.dim_valuesAt, Finset.sum_add_distrib]
  have rank : Tendsto (fun k => dim (c (k + 1)) - dim (c k)) atTop (𝓝 (val x)) := by
    convert (deficit.sub (deficit.comp (tendsto_add_atTop_nat 1))).add_const (val x) using 2
    · push_cast [Function.comp_apply]
      ring
    · ring
  have means : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * ∑ k ∈ .range e, gain k) (hyperfilter ℕ+)
      (𝓝 (localDegree s z (indicator x))) := by
    simpa only [total] using tendsto_localDegree_indicator s z le deficit.bddAbove_range
  refine tendsto_nhds_unique means ((Tendsto.cesaro ?_).comp PNat.tendsto_hyperfilter_atTop)
  exact (tendsto_finsetSum _ fun j _ => tendsto_dim_valuesOfWeight generic _).sub (rank.const_mul _)
theorem tendsto_sub_dim_inf_step_jetFiltration :
    Tendsto (fun e : ℕ => e * val x - dim (c e ⊓ (jetFiltration s e z).step R)) atTop
      (𝓝 (δ + (R * val x - localDegree s z (indicator x)))) := by
  let D (a) (e : ℕ) := e * val x - dim (c e ⊓ (jetFiltration s e z).step a)
  let cost (a) := val x - dim (valuesOfWeight c s z a)
  have step (a l) (lower : Tendsto (D (a - 1)) atTop (𝓝 l)) :
      Tendsto (D a) atTop (𝓝 (l + cost a)) := by
    refine (tendsto_add_atTop_iff_nat 1).1 <| .congr (fun e => ?_) <|
      lower.add ((tendsto_dim_valuesOfWeight generic a).const_sub (val x))
    simp only [D, hc.dim_inf_step_jetFiltration_succ, Nat.cast_succ]
    ring
  have raise (n : ℕ) (a : ℝ) (top : z.step (a - n) = ⊤) :
      Tendsto (D a) atTop (𝓝 (δ + ∑ j ∈ .range n, cost (a - j))) := by
    induction n generalizing a with
    | zero => simpa [D, step_jetFiltration_eq_top_of_step_eq_top (by simpa using top)]
    | succ n ih =>
      simpa only [Finset.sum_range_succ', add_assoc, Nat.cast_succ, Nat.cast_zero, sub_zero,
        sub_add_eq_sub_sub_swap] using step a _ (ih _ (by simpa [sub_sub, add_comm] using top))
  have total : R * val x - localDegree s z (indicator x) = ∑ j ∈ .range (2 * R), cost (R - j) := by
    simp [cost, localDegree_indicator_of_le_sections hz le deficit hc generic]
    ring
  rw [total]
  exact raise _ R (hz.isBounded.top _ (by simp [two_mul]))
end Saturated
theorem localDegree_indicator (hx : x ∈ finiteDegree M) :
    localDegree s z (indicator x) =
      ∑ j ∈ .range (2 * R), dim (valuesOfWeight x.sections s z (R - j)) - R * val x :=
  localDegree_indicator_of_le_sections hz le_rfl (tendsto_sectionDeficit hx)
    (x.isSaturatedAt_sections s) (.of_forall x.isSaturatedAt_sections)
variable (s ξ)
theorem localDegree_le : localDegree s z ξ ≤ ⟪ξ.fibre s, z⟫ := by
  rw [← one_mul (localDegree s z ξ)]
  refine mul_localDegree_le_of_finiteDegree s z (fibre s) (⟪·, z⟫) (continuous_id.coneInner continuous_const)
    (integral := fun _ => inner_eq_lovasz ..) (bot := inner_indicator_bot _)
    (top := by simp [inner_indicator_top]) (fun x hx => ?_) ξ
  have values_le (a) : valuesOfWeight x.sections s z a ≤ fibre s x ⊓ z.step a :=
    iSup_le fun e => (Sub.map_inf_le ..).trans
      (inf_le_inf (valuesAt_sections_le ..) (by simpa using map_jetRow_step_jetFiltration_le 0))
  calc _ ≤ ∑ j ∈ .range (2 * R), dim (fibre s x ⊓ z.step (R - j)) - R * val x := by
        rw [one_mul, localDegree_indicator hz hx]
        exact sub_le_sub (Finset.sum_le_sum fun _ _ => dim_mono (values_le _)) le_rfl
    _ = _ := by
        rw [inner_indicator_eq_sum hz.step_ceil hz.isBounded, MetricLatticeHom.val_map, two_mul]
theorem mul_localDegree_le (ramified : m ≤ φ.multiplicity s (φ s)) :
    m * localDegree (φ s) z ξ ≤ localDegree s ((m : ℝ≥0) • z) (ξ.map (Subbundle.pullback φ)) := by
  refine mul_localDegree_le_of_finiteDegree (φ s) z (pullback φ) (localDegree s ((m : ℝ≥0) • z))
    ((localPairing s).continuous_pair _) (integral := (eq_lovasz _ · _)) (bot := pair_indicator_bot ..)
    (top := by simp [mean_map, mean_smul]) (fun x hx => ?_) ξ
  let values := valuesOfWeight x.sections (φ s) z
  let pulled := valuesOfWeight (Subbundle.pullback φ x).sections s ((m : ℝ≥0) • z)
  have values_le (i : ℕ) : values (R - (i / m : ℕ)) ≤ pulled (m * R - i) := iSup_le fun e => by
    have level : (m * R - i : ℝ) ≤ m * (R - (i / m : ℕ)) := by
      grw [mul_sub, ← Nat.cast_mul m (i / m), Nat.mul_div_le]
    have pull : (x.sections e ⊓ (jetFiltration (φ s) e z).step (R - (i / m : ℕ))).map
        (φ.substitutionMatrix e) ≤ (Subbundle.pullback φ x).sections _ ⊓
          (jetFiltration s _ ((m : ℝ≥0) • z)).step (m * R - i) := by
      grw [Sub.map_inf_le, map_substitutionMatrix_sections_le,
        map_substitutionMatrix_step_jetFiltration_le φ ramified, antitone_step _ level]
    rw [← valuesAt_map_substitutionMatrix]
    exact le_iSup_of_le _ (Sub.map_mono _ pull)
  calc m * localDegree (φ s) z (indicator x)
    _ = ∑ i ∈ .range (2 * (m * R)), dim (values (R - (i / m : ℕ))) - m * R * val x := by
      rw [localDegree_indicator hz hx, mul_sub, ← Finset.sum_range_mul_div, mul_left_comm,
        mul_assoc]
    _ ≤ ∑ i ∈ .range (2 * (m * R)), dim (pulled (m * R - i)) - m * R * val x := by
      exact sub_le_sub (Finset.sum_le_sum fun _ _ => dim_mono (values_le _)) le_rfl
    _ = _ := by
      rw [localDegree_indicator (hz.natCast_smul m) (pullback_mem_finiteDegree φ hx),
        MetricLatticeHom.val_map, Nat.cast_mul]
end ParabolicBundle
end

-- New.Foundations.Sections.HarderNarasimhan
section
open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace
namespace ParabolicBundle
open Subbundle BundleFiltration
variable {K : Type} [Field K] [Infinite K] {M N : RankModule K} {ι : Type} [Fintype ι]
  (ν : ι ↪ OnePoint K) (z : ι → M.Filtration) {R : ι → ℕ} {ξ : BundleFiltration M}
  {x : Subbundle M}
noncomputable def BundleFiltration.parabolicDegree (ξ : BundleFiltration M) : ℝ :=
  ∑ v, ξ.localDegree (ν v) (z v) - ξ.quotientDegree
noncomputable def harderNarasimhanFiltration : BundleFiltration M :=
  gradientOn {ξ | ξ.HasFiniteDegreeSteps} (parabolicDegree ν z)
theorem parabolicDegree_smul (t : ℝ≥0) :
    parabolicDegree ν z (t • ξ) = t * parabolicDegree ν z ξ := by
  simp [parabolicDegree, localDegree, BusemannPairing.smul_left, ξ.quotientDegree_smul,
    ← Finset.mul_sum, mul_sub]
theorem parabolicDegree_indicator : parabolicDegree ν z (indicator x) =
    ∑ v, localDegree (ν v) (z v) (indicator x) - x.quotientDegree := by
  simp [parabolicDegree, BundleFiltration.quotientDegree, lovasz_indicator]
theorem parabolicDegree_eq_lovasz (finite : ξ.IsFinite) :
    parabolicDegree ν z ξ = lovasz (parabolicDegree ν z <| indicator ·) ξ := by
  rw [parabolicDegree, BundleFiltration.quotientDegree, sub_eq_iff_eq_add, ← finite.lovasz_add]
  simp [parabolicDegree_indicator, (localPairing _).eq_lovasz finite, Pi.add_def, finite.lovasz_sum]
variable {ν z} {r : ι → ℝ}
theorem fibre_span_parabolicSections {s : OnePoint K} (hs : s ∉ Set.range ν) (e : ℕ) :
    fibre s (span (parabolicSections ν z r e)) = (parabolicSections ν z r e).valuesAt s := by
  refine (preservesRank_valuesAt M s).induced_span ?_
  rw [val_span_eq_dim_sub eventually_isSaturatedAt_parabolicSections]
  exact ((isSaturatedAt_parabolicSections hs).dim_valuesAt e).ge
variable (hz : ∀ v, (z v).HasIntegerJumps (R v))
variable (x) in
theorem eventually_isSaturatedAt_inf {ν : ι → OnePoint K} :
    ∀ᶠ s in cofinite, IsSaturatedAt (x.sections ⊓ parabolicSections ν z r) s :=
  eventually_isSaturatedAt_parabolicSections.mono fun s => (x.isSaturatedAt_sections s).inf
include hz
theorem span_parabolicSections_eq_top {e} (lt : 2 * (∑ v, R v : ℕ) < e) : span ((parabolicSections ν z (R ·)) e) = ⊤ := by
  let B : M.Sub (Σ v, Fin (2 * R v)) := .box fun c => (z c.1).step (R c.1 - c.2)
  have count {e} (le : 2 * (∑ v, R v : ℕ) ≤ e) : dim ((parabolicSections ν z (R ·)) e) = e - ∑ v, 2 * R v + dim B := by
    rw [parabolicSections_eq_comap (m := (2 * R ·))
        fun v => (hz v).isBounded.top _ (by simp [two_mul]),
      dim_comap_jointJetMatrix _ ((Finset.mul_sum ..).ge.trans le)]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero lt.ne_bot
  have rank := calc val (span ((parabolicSections ν z (R ·)) (e + 1)))
    _ = dim ((parabolicSections ν z (R ·)) (e + 1)) - dim ((parabolicSections ν z (R ·)) e) :=
      val_span_eq_dim_sub eventually_isSaturatedAt_parabolicSections _
    _ = 1 := by simp [count lt.le, count (Nat.le_of_lt_succ lt)]
  exact CompleteMetricLattice.eq_top_of_val_top_le (by rw [rank, Subbundle.val_top_eq_one])
variable (ν) in
noncomputable def sectionFiltration : BundleFiltration M :=
  ofInt (m := -(∑ v, R v : ℕ)) (n := (∑ v, R v : ℕ) + 1) (s := fun c => span ((parabolicSections ν z (R ·)) ((∑ v, R v : ℕ) - c + 1).toNat))
    (anti := fun _ _ _ => monotone_span eventually_isSaturatedAt_parabolicSections (by omega))
    (top := span_parabolicSections_eq_top hz (by omega))
    (bot := by
      rw [show ((∑ v, R v : ℕ) - ((∑ v, R v : ℕ) + 1) + 1 : ℤ).toNat = 0 by omega, Subsingleton.elim ((parabolicSections ν z (R ·)) 0) ⊥,
        (gc_span_sections 0).l_bot])
theorem hasIntegerJumps_sectionFiltration : (sectionFiltration ν hz).HasIntegerJumps (∑ v, R v : ℕ) :=
  hasIntegerJumps_ofInt ..
theorem step_sectionFiltration (j : ℕ) :
    (sectionFiltration ν hz).step ((∑ v, R v : ℕ) - j) = span ((parabolicSections ν z (R ·)) (j + 1)) :=
  congrArg (fun e => span ((parabolicSections ν z (R ·)) e)) (by simp [-Nat.cast_sum])
variable (x) in
theorem hasSum_relVal_span : HasSum (fun j => relVal x (span ((parabolicSections ν z (R ·)) (j + 1))))
    ((∑ v, R v : ℕ) * val x - ⟪indicator x, sectionFiltration ν hz⟫) := by
  have jumps := hasIntegerJumps_sectionFiltration (ν := ν) hz
  have first : (∑ v, R v : ℕ) * val x - ⟪indicator x, sectionFiltration ν hz⟫ =
      ∑ j ∈ .range ((∑ v, R v : ℕ) + (∑ v, R v : ℕ)), relVal x (span ((parabolicSections ν z (R ·)) (j + 1))) := by
    simp [-Nat.cast_sum, inner_indicator_eq_sum jumps.step_ceil jumps.isBounded,
      step_sectionFiltration hz, relVal]
    ring
  rw [first]
  exact hasSum_sum_of_ne_finset_zero fun j far =>
    relVal_of_le (le_top.trans (span_parabolicSections_eq_top hz (by grind)).ge)
section FiniteDegree
variable (hx : x ∈ finiteDegree M)
include hx
theorem tendsto_sub_dim_inf_sections :
    Tendsto (fun e : ℕ => e * val x - dim (x.sections e ⊓ (parabolicSections ν z (R ·)) e)) atTop
      (𝓝 ((∑ v, R v : ℕ) * val x - (parabolicDegree ν z) (indicator x))) := by
  classical
  let Γ' (T : Finset ι) := parabolicSections (fun v : T => ν v) (z ·) (R ·)
  let cost (v) := R v * val x - localDegree (ν v) (z v) (indicator x)
  suffices ∀ T, Tendsto (fun e : ℕ => e * val x - dim (x.sections e ⊓ Γ' T e)) atTop
      (𝓝 (x.quotientDegree + ∑ v ∈ T, cost v)) by
    have total : x.quotientDegree + ∑ v, cost v = (∑ v, R v : ℕ) * val x - (parabolicDegree ν z) (indicator x) := by
      simp [cost, parabolicDegree_indicator, Finset.sum_mul]
      ring
    simpa [Γ', parabolicSections, iInf_subtype, total] using! this .univ
  intro T
  induction T using Finset.induction with
  | empty =>
    simpa [Γ', parabolicSections] using! tendsto_sectionDeficit hx
  | insert w T new ih =>
    let condition (e) := (jetFiltration (ν w) e (z w)).step (R w)
    have split (e) : Γ' (insert w T) e = Γ' T e ⊓ condition e := by
      simp [Γ', condition, parabolicSections, iInf_subtype, iInf_or, iInf_inf_eq, inf_comm]
    have here : IsSaturatedAt (x.sections ⊓ Γ' T) (ν w) :=
      (x.isSaturatedAt_sections _).inf (isSaturatedAt_parabolicSections (by simpa using new))
    have step : Tendsto (fun e : ℕ => e * val x - dim (x.sections e ⊓ Γ' T e ⊓ condition e)) atTop
        (𝓝 (x.quotientDegree + ∑ v ∈ T, cost v + cost w)) :=
      tendsto_sub_dim_inf_step_jetFiltration (hz w) inf_le_left ih here
        (eventually_isSaturatedAt_inf x)
    simpa [split, inf_assoc, new, add_comm, add_left_comm] using step
theorem hasSum_relVal_span_inf :
    HasSum (fun j => relVal x (span ((x.sections ⊓ (parabolicSections ν z (R ·))) (j + 1))))
      ((∑ v, R v : ℕ) * val x - (parabolicDegree ν z) (indicator x)) := by
  have inside (e) : span ((x.sections ⊓ (parabolicSections ν z (R ·))) e) ≤ x := (gc_span_sections e).l_le inf_le_left
  have partial_sum (e) : ∑ j ∈ .range e, relVal x (span ((x.sections ⊓ (parabolicSections ν z (R ·))) (j + 1))) =
      e * val x - dim ((x.sections ⊓ (parabolicSections ν z (R ·))) e) := by
    simp only [relVal_of_ge (inside _), dim_eq_sum_val_span (eventually_isSaturatedAt_inf x)]
    simp
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => relVal_nonneg ..]
  simpa only [partial_sum] using! tendsto_sub_dim_inf_sections hz hx
theorem parabolicDegree_indicator_le_inner :
    (parabolicDegree ν z) (indicator x) ≤ ⟪indicator x, sectionFiltration ν hz⟫ :=
  (sub_le_sub_iff_left _).1 <| hasSum_le (fun _ => relVal_mono le_rfl (span_mono inf_le_right))
    (hasSum_relVal_span x hz) (hasSum_relVal_span_inf hz hx)
end FiniteDegree
theorem parabolicDegree_indicator_span (n : ℕ) : (parabolicDegree ν z) (indicator (span ((parabolicSections ν z (R ·)) n))) =
    ⟪indicator (span ((parabolicSections ν z (R ·)) n)), sectionFiltration ν hz⟫ := by
  set x := span ((parabolicSections ν z (R ·)) n)
  have grows : Monotone fun e => span ((parabolicSections ν z (R ·)) e) :=
    monotone_span eventually_isSaturatedAt_parabolicSections
  have corank_le (e) : relVal x (span ((x.sections ⊓ (parabolicSections ν z (R ·))) e)) ≤ relVal x (span ((parabolicSections ν z (R ·)) e)) :=
    relVal_le_of_inf_le <| calc x ⊓ span ((parabolicSections ν z (R ·)) e)
      _ = span ((parabolicSections ν z (R ·)) (min n e)) := grows.map_inf .. |>.symm
      _ ≤ span ((x.sections ⊓ (parabolicSections ν z (R ·))) (min n e)) :=
        span_mono (le_inf ((gc_span_sections _).le_u (grows (min_le_left ..))) le_rfl)
      _ ≤ _ := monotone_span (eventually_isSaturatedAt_inf x) (min_le_right ..)
  exact (parabolicDegree_indicator_le_inner hz span_mem).antisymm ((sub_le_sub_iff_left _).1 <|
    hasSum_le (fun _ => corank_le _) (hasSum_relVal_span_inf hz span_mem) (hasSum_relVal_span x hz))
theorem isGradientOn_sectionFiltration :
    IsGradientOn {ξ | ξ.HasFiniteDegreeSteps} (parabolicDegree ν z) (sectionFiltration ν hz) := by
  set h := sectionFiltration ν hz
  have integral : h.HasIntegerJumps (∑ v, R v : ℕ) := hasIntegerJumps_sectionFiltration hz
  have step (a) : (parabolicDegree ν z) (indicator (h.step a)) = ⟪indicator (h.step a), h⟫ :=
    parabolicDegree_indicator_span hz _
  have bot : (parabolicDegree ν z) (indicator ⊥) = ⟪indicator ⊥, h⟫ :=
    integral.isBounded.bot _ (lt_add_one _) ▸ step _
  have top : (parabolicDegree ν z) (indicator ⊤) = ⟪indicator ⊤, h⟫ :=
    integral.isBounded.top _ le_rfl ▸ step _
  refine ⟨⟨integral.isFinite, fun _ => span_mem⟩, fun ξ hξ => ?bound, ?attained⟩
  case bound =>
    rw [parabolicDegree_eq_lovasz ν z hξ.isFinite, inner_comm, inner_eq_lovasz]
    exact hξ.isFinite.lovasz_mono bot top
      fun a => parabolicDegree_indicator_le_inner hz (hξ.stepsIn a)
  case attained =>
    rw [parabolicDegree_eq_lovasz ν z integral.isFinite, ← inner_self, inner_eq_lovasz]
    exact integral.isFinite.lovasz_mono bot.symm top.symm fun a => (step a).ge
theorem harderNarasimhanFiltration_eq : harderNarasimhanFiltration ν z = sectionFiltration ν hz :=
  (isGradientOn_sectionFiltration hz).gradientOn_eq
theorem isGradientOn_harderNarasimhanFiltration :
    IsGradientOn {ξ | ξ.HasFiniteDegreeSteps} (parabolicDegree ν z) (harderNarasimhanFiltration ν z) :=
  harderNarasimhanFiltration_eq hz ▸ isGradientOn_sectionFiltration hz
theorem norm_harderNarasimhanFiltration_le : ‖harderNarasimhanFiltration ν z‖ ≤ ∑ v, ‖z v‖ := by
  refine (isGradientOn_harderNarasimhanFiltration hz).norm_le ?_
    (Finset.sum_nonneg fun _ _ => CatZeroCone.norm_nonneg _)
  grw [parabolicDegree, ← quotientDegree_nonneg, sub_zero, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  grw [localDegree, le_of_abs_le (BusemannPairing.abs_pair_le ..), RealFiltration.norm_map, one_mul]
theorem hasIntegerJumps_harderNarasimhanFiltration :
    (harderNarasimhanFiltration ν z).HasIntegerJumps (∑ v, R v : ℕ) :=
  harderNarasimhanFiltration_eq hz ▸ hasIntegerJumps_sectionFiltration hz
variable (s : OnePoint K)
theorem hasIntegerJumps_fibre_harderNarasimhanFiltration :
    ((harderNarasimhanFiltration ν z).fibre s).HasIntegerJumps (∑ v, R v : ℕ) :=
  (hasIntegerJumps_harderNarasimhanFiltration hz).map _
theorem step_fibre_harderNarasimhanFiltration (j : ℕ) :
    ((harderNarasimhanFiltration ν z).fibre s).step ((∑ v, R v : ℕ) - j) = fibre s (span ((parabolicSections ν z (R ·)) (j + 1))) := by
  rw [BundleFiltration.fibre, step_map, harderNarasimhanFiltration_eq hz, step_sectionFiltration]
variable {s} in
theorem step_fibre_harderNarasimhanFiltration_of_notMem (off : s ∉ Set.range ν) (j : ℕ) :
    ((harderNarasimhanFiltration ν z).fibre s).step ((∑ v, R v : ℕ) - j) = ((parabolicSections ν z (R ·)) (j + 1)).valuesAt s := by
  rw [step_fibre_harderNarasimhanFiltration hz, fibre_span_parabolicSections off]
theorem dim_parabolicSections_eq_sum (e : ℕ) :
    dim ((parabolicSections ν z (R ·)) e) = ∑ j ∈ .range e, dim (((harderNarasimhanFiltration ν z).fibre s).step ((∑ v, R v : ℕ) - j)) := by
  simp only [step_fibre_harderNarasimhanFiltration hz, MetricLatticeHom.val_map,
    dim_eq_sum_val_span eventually_isSaturatedAt_parabolicSections]
theorem mean_fibre_harderNarasimhanFiltration :
    ((harderNarasimhanFiltration ν z).fibre s).mean = ∑ v, (z v).mean := by
  have top : span ((parabolicSections ν z (R ·)) (2 * (∑ v, R v : ℕ) + 1)) = ⊤ := span_parabolicSections_eq_top hz (lt_add_one _)
  calc _ = ⟪indicator ⊤, sectionFiltration ν hz⟫ := by
        rw [BundleFiltration.fibre, mean_map, harderNarasimhanFiltration_eq, inner_indicator_top]
    _ = (parabolicDegree ν z) (indicator ⊤) := top ▸ (parabolicDegree_indicator_span hz _).symm
    _ = ∑ v, (z v).mean := by simp [parabolicDegree_indicator, mean_map]
theorem fibre_harderNarasimhanFiltration_mono {z' : ι → M.Filtration}
    (hz' : ∀ v, (z' v).HasIntegerJumps (R v)) (le : ∀ v, z v ≤ z' v) :
    (harderNarasimhanFiltration ν z).fibre s ≤ (harderNarasimhanFiltration ν z').fibre s := by
  simp only [BundleFiltration.fibre, harderNarasimhanFiltration_eq hz,
    harderNarasimhanFiltration_eq hz']
  exact fun _ => (fibre s).mono
    (span_mono (parabolicSections_mono fun v _ => le v _))
variable {s} in
theorem stepsIn_fibre_harderNarasimhanFiltration_of_notMem {𝒰 : Set (M.Sub Unit)}
    (steps : ∀ v, (z v).StepsIn {U | IsDefinableFrom 𝒰 U}) (off : s ∉ Set.range ν) :
    ((harderNarasimhanFiltration ν z).fibre s).StepsIn {U | IsDefinableFrom 𝒰 U} := by
  intro a
  rw [BundleFiltration.fibre, harderNarasimhanFiltration_eq hz]
  change fibre s (span _) ∈ _
  rw [fibre_span_parabolicSections off]
  exact (isDefinableFrom_parabolicSections steps).map _
theorem fibre_harderNarasimhanFiltration_naturality {κ : Type} [Fintype κ] (f : M.Hom N)
    {φ : RationalMap K} {ν' : κ ↪ OnePoint K} {j : κ → ι} {m : κ → ℕ}
    (cover : φ.HasFibres ν' ν j m) :
    (harderNarasimhanFiltration ν' (fun w => (m w : ℝ≥0) • (z (j w)).map f.subspaceHom)).fibre s =
      (φ.degree : ℝ≥0) • ((harderNarasimhanFiltration ν z).fibre (φ s)).map f.subspaceHom := by
  set z' := fun w => (m w : ℝ≥0) • (z (j w)).map f.subspaceHom
  have hz' (w) : (z' w).HasIntegerJumps (m w * R (j w)) := ((hz _).map _).natCast_smul _
  let h := ((harderNarasimhanFiltration ν z).fibre (φ s)).map f.subspaceHom
  let h' := (harderNarasimhanFiltration ν' z').fibre s
  have integral : h.HasIntegerJumps (∑ v, R v : ℕ) :=
    (hasIntegerJumps_fibre_harderNarasimhanFiltration hz _).map _
  have means : h'.mean = φ.degree * h.mean := by
    rw [mean_map, mean_fibre_harderNarasimhanFiltration hz,
      mean_fibre_harderNarasimhanFiltration hz']
    simp [z', mean_smul, mean_map, ← cover.sum_eq]
  suffices ∀ i : ℕ, h.step ((∑ v, R v : ℕ) - i) ≤ h'.step (φ.degree * ((∑ v, R v : ℕ) - i)) from
    integral.eq_smul (by simp [φ.degree_pos.ne']) means this
  intro i
  let g (A : M.Sub (Fin (i + 1))) := (f.app A).map (φ.substitutionMatrix _)
  have values (A t) : (g A).valuesAt t = f.app (A.valuesAt (φ t)) := by
    rw [valuesAt_map_substitutionMatrix, f.app_map]
  let B := (span ((parabolicSections ν z (R ·)) (i + 1))).sections (i + 1)
  have span_le : span (g B) ≤ span (g ((parabolicSections ν z (R ·)) (i + 1))) :=
    span_le_span <| cover.eventually_notMem.mono fun t off => by
      rw [values, values, ← fibre_span, fibre_span_parabolicSections off]
  let Γ' := parabolicSections ν' z' fun w => (m w * R (j w) : ℕ)
  have parabolic := calc g ((parabolicSections ν z (R ·)) (i + 1))
    _ ≤ (parabolicSections ν (z · |>.map f.subspaceHom) (R ·) _).map (φ.substitutionMatrix _) :=
        Sub.map_mono _ (f.app_parabolicSections_le (b := ν) (by simp) (by simp))
    _ ≤ Γ' (φ.degree * i + 1) := by
        simpa [Γ'] using! map_substitutionMatrix_parabolicSections_le cover.le_multiplicity
  have level : φ.degree * ((∑ v, R v : ℕ) - i : ℝ) = (∑ w, m w * R (j w) : ℕ) - (φ.degree * i : ℕ) := by
    simp [cover.sum_eq (R ·), mul_sub]
  calc f.app (((harderNarasimhanFiltration ν z).fibre (φ s)).step ((∑ v, R v : ℕ) - i))
    _ = (g B).valuesAt s := by rw [values, step_fibre_harderNarasimhanFiltration hz, fibre_span]
    _ ≤ fibre s (span (g ((parabolicSections ν z (R ·)) (i + 1)))) := valuesAt_le_fibre span_le
    _ ≤ fibre s (span (Γ' (φ.degree * i + 1))) := (fibre s).mono (span_mono parabolic)
    _ = h'.step (φ.degree * ((∑ v, R v : ℕ) - i)) := by rw [level, step_fibre_harderNarasimhanFiltration hz']
end ParabolicBundle
end

-- New.Lift.Pencil.JetCongruence
section
open ParabolicBundle RankModule ValuedModule RealFiltration PlaceModule CatZeroCone
open scoped NNReal
noncomputable section
variable {O : Type} [CommRing O] {s t : O}
theorem ParabolicBundle.jetFiltration_eq_of_map_step_le (d : ℕ) {N : RankModule O}
    {E : N.Filtration} (raises : ∀ (n : ℕ) a, (E.step a).map ((s - t) ^ n • 1) ≤ E.step (a + n)) :
    jetFiltration (t : OnePoint O) d E = jetFiltration (s : OnePoint O) d E := by
  refine eq_of_le_of_mean_le (fun a v hv => ?_) (by simp [mean_jetFiltration])
  have powers (n : ℕ) {c v} (hv : v ∈ (E.step c).toSubmodule) :
      (s - t) ^ n • v ∈ (E.step (c + n)).toSubmodule := by
    simpa using! Sub.map_le_iff_forall_onTuples_mem.1 (raises n c) _ hv
  have shift : jetMatrix (s : OnePoint O) d = jetMatrix ↑(s - t) d * jetMatrix ↑t d := by
    simp [jetMatrix, substMatrix_mul_substMatrix, val_frame]
  refine Sub.mem_comap.2 (Sub.mem_box.2 fun j => ?_)
  rw [shift, Matrix.onTuples_mul, Matrix.onTuples_apply]
  refine sum_mem fun i _ => ?_
  have order_le : (i : ℝ) ≤ j + (i - j : ℕ) := mod_cast le_add_tsub
  have steps : E.step (a - i + (i - j : ℕ)) ≤ E.step (a - j) := E.antitone_step (by linarith)
  rw [jetMatrix_coe_apply, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (steps (powers _ (Sub.mem_box.1 (Sub.mem_comap.1 hv) i)))
end
end
