import Mathlib
import Conjectures.Erdos.MerelAllDimensions.M084

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Anthropic, PBC
Adapted for the uniform torsion theorem from lsernau/abc-lean
at 6b1a33c1a32933e35fb9584b09ac00f74f4eea16, from Alpöge et al.
Files grouped, scopes adjusted and automation replaced by ordinary proofs.
See the root file for credits and notices.
-/

-- Lib.Chevalley.RootSys.Basic
alias Up0117_zpow_add := zpow_add
alias Up0117_zpow_mul := zpow_mul
section
open Matrix LieLattice
theorem Matrix.mulVec_indicator {m n R : Type*} [Fintype n] [CommRing R]
    {M : Matrix m n R} (s : Set m) {t : Set n} (block : ∀ i j, M i j ≠ 0 → (i ∈ s ↔ j ∈ t))
    (x : n → R) : M *ᵥ t.indicator x = s.indicator (M *ᵥ x) := by
  classical
  ext i
  simp only [mulVec, dotProduct, Set.indicator_apply, Finset.ite_sum_zero]
  exact Finset.sum_congr rfl (by grind)
theorem Finset.prod_zpow_eq_zpow_sum {A ι : Type*} [CommGroup A] (s : Finset ι) (a : ι → ℤ)
    (x : A) : ∏ i ∈ s, x ^ a i = x ^ ∑ i ∈ s, a i := by
  induction s using Finset.cons_induction <;> simp [Up0117_zpow_add, *]
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {R : Type} [CommRing R]
  {i j k : Fin n} {ν μ τ : Fin H.rank → ℤ}
theorem IsLargeCharacteristic.map {S : Type} [CommRing S] (hR : H.IsLargeCharacteristic R)
    (f : R →+* S) : H.IsLargeCharacteristic S := by
  simpa [IsLargeCharacteristic] using IsUnit.map f hR
variable (H) in
theorem isLargeCharacteristic_of_charZero [Algebra ℚ R] : H.IsLargeCharacteristic R :=
  .natCast_factorial_of_algebra ℚ _
theorem IsLargeCharacteristic.isUnit_intCast (hR : H.IsLargeCharacteristic R) {m : ℤ} (ne : m ≠ 0)
    (le : m.natAbs ≤ H.characteristicBound) :
    IsUnit (m : R) := by
  have dvd : m ∣ H.characteristicBound.factorial :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) le)
  exact isUnit_of_dvd_unit (by simpa using Int.cast_dvd_cast (α := R) _ _ dvd) hR
theorem IsLargeCharacteristic.isUnit_two (hR : H.IsLargeCharacteristic R) : IsUnit (2 : R) := by
  simpa using hR.isUnit_intCast (m := 2) (by simp) (by grind [characteristicBound])
theorem IsLargeCharacteristic.isUnit_killing (hR : H.IsLargeCharacteristic R) :
    IsUnit (H.killing R) := by
  rw [isUnit_iff_isUnit_det, ← H.map_killing (Int.castRingHom R), Int.coe_castRingHom,
    ← Int.cast_det]
  exact hR.isUnit_intCast H.isKilling (by grind [characteristicBound])
theorem IsLargeCharacteristic.inv_eq_adjoint (hR : H.IsLargeCharacteristic R) {S : Type}
    [CommRing S] (f : R →+* S) {g : GL (Fin n) S}
    (isometry : g.1ᵀ * H.killing S * g.1 = H.killing S) :
    g⁻¹.1 = (H.killing R)⁻¹.map f * g.1ᵀ * (H.killing R).map f := by
  refine Units.inv_eq_of_mul_eq_one_left ?_
  rw [mul_assoc _ g.1ᵀ, mul_assoc, H.map_killing, isometry, ← H.map_killing f, ← Matrix.map_mul,
    nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hR.isUnit_killing)]
  exact f.mapMatrix.map_one
theorem mem_weightSpace_iff {Ψ : Set (Fin H.rank → ℤ)} {x : Fin n → R} :
    x ∈ H.weightSpace R Ψ ↔ ∀ i, H.wt i ∉ Ψ → x i = 0 := Iff.rfl
theorem weightSpace_eq_spanSubset (Ψ : Set (Fin H.rank → ℤ)) :
    H.weightSpace R Ψ = Pi.spanSubset R {i | H.wt i ∈ Ψ} :=
  Submodule.ext fun _ ↦ by simp [mem_weightSpace_iff, Pi.mem_spanSubset_iff]
theorem finrank_weightSpace (K : Type) [Field K] (Ψ : Set (Fin H.rank → ℤ)) :
    Module.finrank K (H.weightSpace K Ψ) = Nat.card {i // H.wt i ∈ Ψ} := by
  rw [weightSpace_eq_spanSubset]
  exact Pi.dim_spanSubset
theorem single_mem_weightSpace {Ψ : Set (Fin H.rank → ℤ)} (hi : H.wt i ∈ Ψ) (a : R) :
    Pi.single i a ∈ H.weightSpace R Ψ :=
  mem_weightSpace_iff.2 fun j hj ↦ by simp [show j ≠ i by grind]
theorem weightSpace_mono {Φ Ψ : Set (Fin H.rank → ℤ)} (subset : Φ ⊆ Ψ) :
    H.weightSpace R Φ ≤ H.weightSpace R Ψ :=
  fun _ hx ↦ mem_weightSpace_iff.2 fun i hi ↦ mem_weightSpace_iff.1 hx i fun mem ↦ hi (subset mem)
theorem weightSpace_le_of_single_mem {Ψ : Set (Fin H.rank → ℤ)} {V : Submodule R (Fin n → R)}
    (single_mem : ∀ i, H.wt i ∈ Ψ → Pi.single i 1 ∈ V) : H.weightSpace R Ψ ≤ V := by
  simpa [weightSpace_eq_spanSubset, Pi.spanSubset, Submodule.span_le, Set.image_subset_iff]
theorem mem_centralizer_weightSpace_iff {Ψ : Set (Fin H.rank → ℤ)} {x : Fin n → R} :
    x ∈ (H.weightSpace R Ψ).centralizer ↔ ∀ i, H.wt i ∈ Ψ → ⁅x, (Pi.single i 1 : Fin n → R)⁆ = 0 :=
  Submodule.mem_centralizer_iff'.trans ⟨fun zero _ hi ↦ zero _ (single_mem_weightSpace hi 1),
    fun zero ↦ weightSpace_le_of_single_mem (V := (H.ad R x).mulVecLin.ker) zero⟩
theorem eq_smul_single_of_mem_weightSpace {x : Fin n → R} (root : H.wt i ≠ 0)
    (hx : x ∈ H.weightSpace R {H.wt i}) : x = x i • Pi.single i 1 := by
  ext k
  rcases eq_or_ne k i with rfl | ne
  · simp
  · simp [ne, mem_weightSpace_iff.1 hx k fun eq => ne (H.eq_of_wt_eq i k eq.symm root).symm]
theorem mulVec_mem_weightSpace_of_apply_eq_zero {Φ Ψ : Set (Fin H.rank → ℤ)}
    {M : Matrix (Fin n) (Fin n) R}
    (eq_zero : ∀ i j, H.wt i ∉ Ψ → H.wt j ∈ Φ → M i j = 0) {x : Fin n → R}
    (hx : x ∈ H.weightSpace R Φ) : M *ᵥ x ∈ H.weightSpace R Ψ :=
  weightSpace_le_of_single_mem (V := (H.weightSpace R Ψ).comap M.mulVecLin)
    (fun j hj i hi ↦ by simpa using eq_zero i j hi hj) hx
theorem ad_apply_eq_zero {x : Fin n → R} (hx : ∀ i, H.c i k j ≠ 0 → x i = 0) :
    H.ad R x k j = 0 := by
  rw [ad_apply]
  exact Finset.sum_eq_zero fun i _ ↦ by by_cases zero : H.c i k j = 0 <;> simp [*]
theorem lie_mem_weightSpace {Φ Ψ Ω : Set (Fin H.rank → ℤ)} (add_mem : ∀ α ∈ Φ, ∀ β ∈ Ψ, α + β ∈ Ω)
    {x y : Fin n → R} (hx : x ∈ H.weightSpace R Φ) (hy : y ∈ H.weightSpace R Ψ) :
    ⁅x, y⁆ ∈ H.weightSpace R Ω :=
  mulVec_mem_weightSpace_of_apply_eq_zero (fun k j hk hj ↦ ad_apply_eq_zero fun i occurs ↦
    hx i fun hi ↦ hk (H.wt_eq_add i j k occurs ▸ add_mem _ hi _ hj)) hy
variable (R i j) in
theorem single_lie_single_mem :
    ⁅(Pi.single i 1 : _ → R), Pi.single j 1⁆ ∈ H.weightSpace R {H.wt i + H.wt j} :=
  lie_mem_weightSpace (Φ := {_}) (Ψ := {_}) (by simp) (single_mem_weightSpace rfl 1)
    (single_mem_weightSpace rfl 1)
theorem killing_eq_zero (ne : H.wt i + H.wt j ≠ 0) : H.killing R i j = 0 := by
  have term_eq_zero (a b : Fin n) : H.c i a b * H.c j b a = 0 := by
    by_contra! nonzero
    have wt_a : H.wt a = H.wt i + H.wt b := H.wt_eq_add i b a (left_ne_zero_of_mul nonzero)
    have wt_b : H.wt b = H.wt j + H.wt a := H.wt_eq_add j a b (right_ne_zero_of_mul nonzero)
    exact ne (by linear_combination -wt_a - wt_b)
  simp [LieLattice.killing, Matrix.trace, Matrix.mul_apply, term_eq_zero, -Int.cast_sum]
@[simp] theorem degree_oppositeRoot : H.degree ν (H.oppositeRoot i) = -H.degree ν i := by
  simp [degree]
theorem degree_neg : H.degree (-ν) i = -H.degree ν i := by simp
theorem degree_add_degree (sum : H.wt i = H.wt j + H.wt k) :
    H.degree ν i = H.degree ν j + H.degree ν k := by
  simp only [degree_eq, sum, add_dotProduct]
theorem wt_ne_zero_of_degree_ne_zero (h : H.degree ν i ≠ 0) : H.wt i ≠ 0 :=
  fun zero ↦ h (by simp [degree, zero])
theorem IsLargeCharacteristic.killing_mulVec_mem_weightSpace_iff (hR : H.IsLargeCharacteristic R)
    {Ψ : Set (Fin H.rank → ℤ)} {x : Fin n → R} :
    H.killing R *ᵥ x ∈ H.weightSpace R {v | -v ∈ Ψ} ↔ x ∈ H.weightSpace R Ψ := by
  have part : H.killing R *ᵥ {j | H.wt j ∉ Ψ}.indicator x =
      {i | -H.wt i ∉ Ψ}.indicator (H.killing R *ᵥ x) :=
    mulVec_indicator _ (fun i j ne ↦ by
      simp [neg_eq_of_add_eq_zero_right (not_imp_comm.1 killing_eq_zero ne)]) x
  calc _ ↔ H.killing R *ᵥ {j | H.wt j ∉ Ψ}.indicator x = 0 := by
        simp [part, funext_iff, mem_weightSpace_iff]
    _ ↔ {j | H.wt j ∉ Ψ}.indicator x = 0 :=
        (mulVec_injective_of_isUnit hR.isUnit_killing).eq_iff' (mulVec_zero _)
    _ ↔ _ := by simp [funext_iff, mem_weightSpace_iff]
theorem ad_eq_diagonal {h : Fin n → R} (hh : h ∈ H.weightSpace R {0}) :
    H.ad R h = diagonal fun i => ((↑) ∘ H.wt i) ⬝ᵥ (h ∘ H.ω) := by
  have vanishes (i) (hi : i ∉ Set.range H.ω) : h i = 0 := hh i ((H.wt_eq_zero_iff i).not.2 hi)
  have sum : H.ad R h = ∑ a, h (H.ω a) • (H.c (H.ω a)).map Int.cast :=
    (Fintype.sum_of_injective _ H.ω_injective _ _ (by simp +contextual [vanishes, -Set.mem_range])
      fun _ => rfl).symm
  ext i j
  by_cases eq : i = j <;> simp [sum, H.c_ω, Matrix.sum_apply, eq, dotProduct, mul_comm]
theorem isDiag_ad {h : Fin n → R} (hh : h ∈ H.weightSpace R {0}) : (H.ad R h).IsDiag :=
  ad_eq_diagonal hh ▸ isDiag_diagonal _
theorem lie_eq_zero_of_mem_cartan {h z : Fin n → R} (hh : h ∈ H.weightSpace R {0})
    (hz : z ∈ H.weightSpace R {0}) : ⁅h, z⁆ = 0 :=
  mem_centralizer_weightSpace_iff.2
    (fun j (zero : H.wt j = 0) ↦ by simp [← ad_mulVec, ad_eq_diagonal hh, zero, dotProduct]) z hz
theorem eq_of_apply_ω_eq {h z : Fin n → R} (hh : h ∈ H.weightSpace R {0})
    (hz : z ∈ H.weightSpace R {0})
    (eq : ∀ a, h (H.ω a) = z (H.ω a)) : h = z := funext fun i ↦ by
  obtain root | ⟨a, rfl⟩ := (ne_or_eq (H.wt i) 0).imp_right (H.wt_eq_zero_iff i).1
  · exact (hh i root).trans (hz i root).symm
  · exact eq a
section Coweight
variable {K : Type} [CommRing K]
variable (H K) in
noncomputable def coweight : (Fin H.rank → ℤ) →+ Fin n → K :=
  (Function.ExtendByZero.hom K H.ω).comp ((Int.castAddHom K).compLeft _)
@[simp]
theorem coweight_apply_ω (ν : Fin H.rank → ℤ) (a : Fin H.rank) : H.coweight K ν (H.ω a) = ν a :=
  H.ω_injective.extend_apply _ _ a
theorem coweight_injective [CharZero K] : Function.Injective (H.coweight K) :=
  fun _ _ eq ↦ funext fun a ↦ by simpa using congrFun eq (H.ω a)
theorem coweight_apply_eq_zero {ν i} (root : H.wt i ≠ 0) : H.coweight K ν i = 0 :=
  Function.extend_apply' _ _ _ ((H.wt_eq_zero_iff i).not.1 root)
theorem coweight_mem_weightSpace_zero (ν : Fin H.rank → ℤ) : H.coweight K ν ∈ H.weightSpace K {0} :=
  fun _ ↦ coweight_apply_eq_zero
theorem ad_coweight (ν : Fin H.rank → ℤ) :
    H.ad K (H.coweight K ν) = diagonal fun i => (H.degree ν i : K) := by
  simp [ad_eq_diagonal (coweight_mem_weightSpace_zero ν), degree, dotProduct]
theorem coweight_lie_apply (ν : Fin H.rank → ℤ) (x : Fin n → K) (i : Fin n) :
    ⁅H.coweight K ν, x⁆ i = H.degree ν i * x i := by
  rw [← ad_mulVec, ad_coweight, mulVec_diagonal]
theorem single_ω (a : Fin H.rank) : Pi.single (H.ω a) 1 = H.coweight R (Pi.single a 1) :=
  eq_of_apply_ω_eq (single_mem_weightSpace (by simp) 1) (coweight_mem_weightSpace_zero _)
    (by simp [Pi.single_apply, H.ω_injective.eq_iff])
theorem comp_coweight (f : R →+* K) (ν : Fin H.rank → ℤ) :
    f ∘ H.coweight R ν = H.coweight K ν := funext fun i ↦ by
  simp [coweight, Function.extend_def, apply_dite f]
theorem comp_mulVec_coweight (f : R →+* K) (g : GL (Fin n) R) (ν : Fin H.rank → ℤ) :
    f ∘ (g.1 *ᵥ H.coweight R ν) = (g.map f).1 *ᵥ H.coweight K ν := by
  rw [f.comp_mulVec, comp_coweight, GeneralLinearGroup.val_map_apply]
theorem coweight_apply_mem {S : Type} [SetLike S K] [SubringClass S K] (A : S) (ν : Fin H.rank → ℤ)
    (i : Fin n) : H.coweight K ν i ∈ A :=
  comp_coweight (Int.castRingHom K) ν ▸ intCast_mem A _
theorem natAbs_coweight_le {c : ℕ} (le : ∀ a, |ν a| ≤ c) (i : Fin n) :
    (H.coweight ℤ ν i).natAbs ≤ c := by
  by_cases zero : H.wt i = 0
  · obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff i).1 zero
    zify
    simpa [coweight_apply_ω] using le a
  · simp [coweight_apply_eq_zero zero]
theorem coweight_lie_single (ν : Fin H.rank → ℤ) (i : Fin n) (c : K := 1) :
    ⁅H.coweight K ν, Pi.single i c⁆ = (H.degree ν i : K) • Pi.single i c := by
  simp [ad_coweight, ← Pi.single_smul, ← ad_mulVec]
theorem coweight_lie_eq_zero_iff [IsDomain K] [CharZero K] {x : Fin n → K} :
    ⁅H.coweight K ν, x⁆ = 0 ↔ x ∈ H.weightSpace K (AddSubgroup.perp ν) := by
  simp [funext_iff, coweight_lie_apply, mem_weightSpace_iff, AddSubgroup.mem_perp, degree,
    or_iff_not_imp_left]
end Coweight
variable (H) in
def form : LinearMap.BilinForm ℤ (Fin H.rank → ℤ) := (dotProductBilin ℤ ℤ).compl₁₂ H.degree H.degree
theorem form_apply : H.form ν τ = ∑ a, H.degree ν a * H.degree τ a := rfl
theorem form_comm (ν τ : Fin H.rank → ℤ) : H.form ν τ = H.form τ ν :=
  dotProduct_comm (H.degree ν) (H.degree τ)
theorem form_self_nonneg (ν : Fin H.rank → ℤ) : 0 ≤ H.form ν ν :=
  dotProduct_self_star_nonneg (H.degree ν)
theorem form_self_pos (ne : ν ≠ 0) : 0 < H.form ν ν :=
  dotProduct_self_star_pos_iff.2 ((map_ne_zero_iff _ H.degree_injective).2 ne)
theorem eq_of_form_sub_self_nonpos (le : H.form (ν - τ) (ν - τ) ≤ 0) : ν = τ :=
  by_contra fun ne ↦ le.not_gt (form_self_pos (sub_ne_zero.2 ne))
variable (R) in
theorem single_lie_opposite (i : Fin n) :
    ⁅(Pi.single i 1 : _ → R), Pi.single (H.oppositeRoot i) 1⁆ = H.coweight R (H.coroot i) :=
  eq_of_apply_ω_eq (by simpa using H.single_lie_single_mem R i (H.oppositeRoot i))
    (coweight_mem_weightSpace_zero _) (by simp [H.c_oppositeRoot, H.ad_single, ← ad_mulVec])
theorem coroot_eq_zero (zero : H.wt i = 0) : H.coroot i = 0 := by
  obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff i).1 zero
  ext b
  simp [← H.c_oppositeRoot, H.c_ω, diagonal_apply]
theorem degree_coroot_self (root : H.wt i ≠ 0) : H.degree (H.coroot i) i = 2 :=
  H.wt_dotProduct_coroot_self i root
theorem abs_degree_coroot_le_three (i k : Fin n) : |H.degree (H.coroot i) k| ≤ 3 :=
  H.abs_wt_dotProduct_coroot_le i k
theorem coroot_oppositeRoot (i : Fin n) : H.coroot (H.oppositeRoot i) = -H.coroot i :=
  funext fun a ↦ by
  rw [← H.c_oppositeRoot, H.oppositeRoot_involutive, H.alt, H.c_oppositeRoot]
  rfl
theorem coroot_ne_zero (root : H.wt i ≠ 0) : H.coroot i ≠ 0 := fun zero ↦ by
  simpa [zero, degree] using degree_coroot_self root
theorem form_coroot_pos (root : H.wt i ≠ 0) : 0 < H.form (H.coroot i) (H.coroot i) :=
  form_self_pos (coroot_ne_zero root)
theorem isNeutral_coroot {K : Type} [Field K] (root : H.wt i ≠ 0) :
    H.IsNeutral (Pi.single i 1) (H.coweight K (H.coroot i)) :=
  ⟨⟨_, single_lie_opposite K i⟩, by
    rw [coweight_lie_single, degree_coroot_self root, Int.cast_ofNat]⟩
theorem exists_wt_eq_add_of_degree_coroot_pos (acute : 0 < H.degree (H.coroot i) k) :
    ∃ p, H.wt i = H.wt k + H.wt p := by
  have root : H.wt i ≠ 0 := fun zero ↦ by simp [coroot_eq_zero zero, degree] at acute
  let f : Fin n → ℚ := Pi.single (H.oppositeRoot k) 1
  have negative : f ∈ H.degreePart (H.coweight ℚ (H.coroot i)) (-H.degree (H.coroot i) k) := by
    simp [f, mem_degreePart, coweight_lie_single]
  have ne : ⁅Pi.single i 1, f⁆ ≠ 0 :=
    mt ((isNeutral_coroot root).eq_zero_of_neg · negative (neg_neg_of_pos acute)) (by simp [f])
  obtain ⟨p, occurs⟩ : ∃ p, H.c i p (H.oppositeRoot k) ≠ 0 := by
    simpa [f, funext_iff, H.ad_single, ← ad_mulVec] using ne
  exact ⟨p, by simp [H.wt_eq_add _ _ _ occurs]⟩
@[simp] theorem degree_simpleRoot (a : Fin H.rank) : H.degree ν (H.simpleRoot a) = ν a := by
  simp [degree]
theorem wt_mem_uIcc_degree_one (i : Fin n) (a : Fin H.rank) :
    H.wt i a ∈ Set.uIcc 0 (H.degree 1 i) := by
  rw [degree_eq, dotProduct_one]
  obtain nonneg | nonpos := H.nonneg_or_nonpos i
  · exact Set.mem_uIcc_of_le (nonneg a) (Finset.single_le_sum (fun b _ ↦ nonneg b) (by simp))
  · exact Set.mem_uIcc_of_ge (Finset.single_le_sum (N := ℤᵒᵈ) (fun b _ ↦ nonpos b) (by simp))
      (nonpos a)
theorem exists_wt_eq_simple_add (root : H.wt i ≠ 0) :
    ∃ j, (H.degree 1 i).natAbs = (H.degree 1 j).natAbs + 1 ∧
      ∃ a, ∃ s ∈ ({H.simpleRoot a, H.oppositeRoot (H.simpleRoot a)} : Set _),
        H.wt i = H.wt s + H.wt j := by
  have two : ∑ a, H.wt i a * H.coroot i a = 2 := degree_coroot_self root
  obtain ⟨a, -, same_sign⟩ : ∃ a ∈ Finset.univ, 0 < H.wt i a * H.coroot i a :=
    Finset.exists_lt_of_sum_lt (by simp [two])
  obtain ⟨s, simple, acute, closer⟩ :
      ∃ s ∈ ({H.simpleRoot a, H.oppositeRoot (H.simpleRoot a)} : Set _),
        0 < H.degree (H.coroot i) s ∧
        (H.degree 1 i).natAbs = (H.degree 1 i - H.degree 1 s).natAbs + 1 := by
    have between := Set.mem_uIcc.1 (H.wt_mem_uIcc_degree_one i a)
    obtain ⟨pos, acute⟩ | ⟨neg, obtuse⟩ := mul_pos_iff.1 same_sign
    · exact ⟨_, .inl rfl, by simpa, by simp; omega⟩
    · exact ⟨_, .inr rfl, by simpa, by simp; omega⟩
  obtain ⟨j, sum⟩ := exists_wt_eq_add_of_degree_coroot_pos acute
  exact ⟨j, by simpa [degree_add_degree sum] using closer, a, s, simple, sum⟩
theorem abs_degree_one_lt_dim (i : Fin n) : |H.degree 1 i| < n := by
  have heights : Finset.Iic (H.degree 1 i).natAbs ⊆
      Finset.univ.image fun j ↦ (H.degree 1 j).natAbs := by
    simp only [Finset.subset_iff, Finset.mem_Iic, Finset.mem_image, Finset.mem_univ, true_and]
    intro d le
    induction le using Nat.decreasingInduction with
    | self => exact ⟨i, rfl⟩
    | of_succ d _ ih =>
      obtain ⟨j, eq⟩ := ih
      have root : H.wt j ≠ 0 := wt_ne_zero_of_degree_ne_zero (ν := 1) (by omega)
      obtain ⟨k, height, -⟩ := exists_wt_eq_simple_add root
      exact ⟨k, by omega⟩
  have card := (Finset.card_le_card heights).trans Finset.card_image_le
  grind [Nat.card_Iic, Finset.card_fin]
theorem abs_wt_lt_dim (i : Fin n) (a : Fin H.rank) : |H.wt i a| < n :=
  calc |H.wt i a| ≤ |H.degree 1 i| := by
        simpa using Set.abs_sub_left_of_mem_uIcc (H.wt_mem_uIcc_degree_one i a)
    _ < n := H.abs_degree_one_lt_dim i
variable (H) in
theorem sizeLE_dim_add_three : H.SizeLE (n + 3) := by
  have coweights {i} (zero : H.wt i = 0) (k j) : (H.c i k j).natAbs ≤ n + 3 := by
    obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff i).1 zero
    rw [H.c_ω, diagonal_apply]
    grind [H.abs_wt_lt_dim k a]
  refine ⟨by omega, fun i k j ↦ ?_⟩
  by_cases hi : H.wt i = 0
  · exact coweights hi k j
  by_cases hj : H.wt j = 0
  · simpa [H.alt i] using coweights hj k i
  obtain zero | ne := eq_or_ne (H.c i k j) 0
  · simp [zero]
  have sum : H.wt k = H.wt i + H.wt j := H.wt_eq_add i j k ne
  by_cases! hk : H.wt k ≠ 0
  · exact le_add_left (H.natAbs_c_mem i j k hi hj hk sum).2
  obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff k).1 hk
  obtain rfl : j = H.oppositeRoot i :=
    H.eq_of_wt_eq _ _ (by simpa [eq_neg_iff_add_eq_zero, add_comm] using sum.symm) hj
  have le : |H.coroot i a| ≤ 3 := by simpa using H.abs_degree_coroot_le_three i (H.simpleRoot a)
  rw [H.c_oppositeRoot]
  grind
variable (H) in
theorem characteristicBound_le_of_le_dim {σ : GrowthScale} {s : ℕ} (hn : n ≤ σ.dim s) :
    H.characteristicBound ≤ σ (s + 11) := by
  have size : H.SizeLE (σ (s + 2)) := H.sizeLE_dim_add_three.mono (by (focus (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl))
  have det_le : (H.killing ℤ).det.natAbs ≤ σ (s + 7) :=
    GrowthScale.natAbs_det_le (s := s + 5) (by (focus simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun, Fintype.card_unit, Nat.card_eq_fintype_card]; (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega)) size.natAbs_killing_le
  unfold characteristicBound
  (focus open Size in ((try unfold smallPolysOver at *); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.mul_le); refine GrowthScale.le_size_of_le_dim ?_ le_rfl; (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow); norm_num; (with_reducible apply GrowthScale.add_le); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.mul_le); exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl; (with_reducible apply GrowthScale.pow_le_size_succ_of_le_dim); (with_reducible apply GrowthScale.le_size_of_le_dim); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; exact GrowthScale.le_dim_of_le_add_two (by omega); (with_reducible apply GrowthScale.factorial_le); (with_reducible apply GrowthScale.le_dim_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega; (with_reducible apply GrowthScale.le_size_of_level_le); ((apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption); omega))
theorem rank_le_dim (H : ChevalleyLattice n) : H.rank ≤ n := by
  simpa using Fintype.card_le_of_injective _ H.ω_injective
theorem natAbs_degree_le {N : ℕ} (le : ∀ a, (ν a).natAbs ≤ N) (i : Fin n) :
    (H.degree ν i).natAbs ≤ n ^ 2 * N := by
  have wt_le (a) : (H.wt i a).natAbs ≤ n := by grind [H.abs_wt_lt_dim i a]
  calc _ ≤ ∑ a, (H.wt i a * ν a).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _a : Fin H.rank, n * N := by
      gcongr with a
      grw [Int.natAbs_mul, wt_le, le]
    _ ≤ n ^ 2 * N := by grw [Fin.sum_const, smul_eq_mul, H.rank_le_dim, sq, mul_assoc]
theorem val_torusPoint (u : Fin H.rank → Rˣ) :
    (H.torusPoint u).1 = diagonal fun i ↦ ↑(∏ a, u a ^ H.wt i a) := rfl
theorem torusPoint_mem {u : Fin H.rank → Rˣ} : H.torusPoint u ∈ H.torus R := by
  let d (i) : R := ↑(∏ a, u a ^ H.wt i a)
  have term (i j k) : d k * H.c i k j = d i * d j * H.c i k j := by
    by_cases zero : H.c i k j = 0
    · simp [zero]
    · simp [d, H.wt_eq_add i j k zero, Up0117_zpow_add, Finset.prod_mul_distrib]
  refine ⟨fun x ↦ Matrix.ext fun k j ↦ ?_, fun i j ne ↦ ?_⟩
  · simp only [val_torusPoint, diagonal_mul, mul_diagonal, ad_apply, mulVec_diagonal,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by linear_combination x i * term i j k
  · exact diagonal_apply_ne d fun same ↦ by simp [same] at ne
theorem apply_eq_zero_of_mem_torus {t : GL (Fin n) R} (ht : t ∈ H.torus R)
    (ne : H.wt i ≠ H.wt j) : t.1 i j = 0 :=
  ht.2 i j (by simpa [sub_eq_zero] using ne)
theorem cocharacter_mem_torus (u : Rˣ) : H.cocharacter ν u ∈ H.torus R := torusPoint_mem
theorem cocharacter_mem_gradedAut {Λ} {u : Rˣ} : H.cocharacter ν u ∈ H.gradedAut R Λ :=
  gradedAut_mono bot_le (cocharacter_mem_torus u)
theorem val_cocharacter (u : Rˣ) :
    (H.cocharacter ν u).1 = diagonal fun i ↦ ↑(u ^ H.degree ν i) := by
  simp [cocharacter, val_torusPoint, ← Up0117_zpow_mul, Finset.prod_zpow_eq_zpow_sum, degree,
    dotProduct, mul_comm, -Units.coe_prod]
theorem cocharacter_mul_apply (u : Rˣ) (g : GL (Fin n) R) (i j : Fin n) :
    (H.cocharacter ν u * g).1 i j = ↑(u ^ H.degree ν i) * g.1 i j := by
  simp [val_cocharacter]
theorem mul_cocharacter_apply (u : Rˣ) (g : GL (Fin n) R) (i j : Fin n) :
    (g * H.cocharacter ν u).1 i j = g.1 i j * ↑(u ^ H.degree ν j) := by
  simp [val_cocharacter]
theorem cocharacter_add (ν ν' : Fin H.rank → ℤ) (u : Rˣ) :
    H.cocharacter (ν + ν') u = H.cocharacter ν u * H.cocharacter ν' u :=
  Units.ext (by simp [val_cocharacter, Up0117_zpow_add])
theorem cocharacter_neg (ν : Fin H.rank → ℤ) (u : Rˣ) :
    H.cocharacter (-ν) u = (H.cocharacter ν u)⁻¹ :=
  Units.ext (by simp [← map_inv, val_cocharacter])
theorem cocharacter_smul (s : ℤ) (ν : Fin H.rank → ℤ) (u : Rˣ) :
    H.cocharacter (s • ν) u = H.cocharacter ν (u ^ s) :=
  Units.ext (by simp [val_cocharacter, ← Up0117_zpow_mul, -zsmul_eq_mul, -map_zpow])
end ChevalleyLattice
end

-- Lib.Chevalley.RootSys.Weyl
section
open Matrix
namespace ChevalleyLattice
variable {n : ℕ} (H : ChevalleyLattice n)
def IsRegular (ν : Fin H.rank → ℤ) : Prop := ∀ i, H.wt i ≠ 0 → H.degree ν i ≠ 0
def SameSide (ν μ : Fin H.rank → ℤ) (T : Set (Fin n) := .univ) : Prop :=
  ∀ i ∈ T, 0 < H.degree ν i → 0 ≤ H.degree μ i
variable {H} {i : Fin n} {ν μ : Fin H.rank → ℤ}
theorem isRegular_one : H.IsRegular 1 := fun i root zero ↦
  root (funext fun a ↦ by simpa [zero] using H.wt_mem_uIcc_degree_one i a)
theorem SameSide.symm (side : H.SameSide ν μ) : H.SameSide μ ν := fun i _ pos ↦ by
  simpa [pos] using mt (side (H.oppositeRoot i) trivial)
theorem SameSide.neg (side : H.SameSide ν μ) : H.SameSide (-ν) (-μ) := fun i _ ↦ by
  simpa using side (H.oppositeRoot i) trivial
variable (H) in
noncomputable def weylGroup : Subgroup ((Fin H.rank → ℤ) ≃ₗ[ℤ] (Fin H.rank → ℤ)) :=
  .closure {s | ∃ i, ∀ ν, s ν = ν - H.degree ν i • H.coroot i}
instance : CoeFun H.weylGroup fun _ ↦ (Fin H.rank → ℤ) → Fin H.rank → ℤ := ⟨fun w ↦ w.1⟩
variable (H) in
noncomputable def reflection (i : Fin n) : H.weylGroup where
  val := .ofInvolutive (Module.preReflection (H.coroot i) (.proj i ∘ₗ H.degree)) <| by
    obtain zero | root := eq_or_ne (H.wt i) 0
    · simp [Function.Involutive, Module.preReflection_apply, degree_eq, zero]
    · exact Module.involutive_preReflection (degree_coroot_self root)
  property := Subgroup.subset_closure ⟨i, fun _ ↦ rfl⟩
theorem reflection_apply (i : Fin n) (ν : Fin H.rank → ℤ) :
    H.reflection i ν = ν - H.degree ν i • H.coroot i := rfl
theorem reflection_inv (i : Fin n) : (H.reflection i)⁻¹ = H.reflection i := rfl
theorem reflection_eq_one (zero : H.wt i = 0) : H.reflection i = 1 := by
  ext
  simp [reflection_apply, coroot_eq_zero zero]
theorem reflection_coroot (i : Fin n) : H.reflection i (H.coroot i) = -H.coroot i := by
  obtain zero | root := eq_or_ne (H.wt i) 0
  · simp [coroot_eq_zero zero]
  · exact Module.preReflection_apply_self (degree_coroot_self root)
theorem degree_reflection (i : Fin n) (ν : Fin H.rank → ℤ) (k : Fin n) :
    H.degree (H.reflection i ν) k = H.degree ν k - H.degree (H.coroot i) k * H.degree ν i := by
  simp [reflection_apply, mul_comm, -zsmul_eq_mul]
theorem degree_reflection_self (i : Fin n) (ν : Fin H.rank → ℤ) :
    H.degree (H.reflection i ν) i = -H.degree ν i := by
  obtain zero | root := eq_or_ne (H.wt i) 0
  · simp [degree_eq, zero]
  rw [degree_reflection, degree_coroot_self root]
  ring
theorem degree_reflection_ne_zero {k} (oblique : H.degree (H.coroot i) k ≠ 0)
    (zero : H.degree ν k = 0) (moves : H.degree ν i ≠ 0) : H.degree (H.reflection i ν) k ≠ 0 := by
  simp [degree_reflection, *]
theorem two_mul_coroot_of_invariant {B : LinearMap.BilinForm ℤ (Fin H.rank → ℤ)}
    (invariant : ∀ (w : H.weylGroup) ν μ, B (w ν) (w μ) = B ν μ) (i ν) :
    2 * B (H.coroot i) ν = B (H.coroot i) (H.coroot i) * H.degree ν i := by
  set h := H.coroot i
  have expand : H.degree ν i * B h h - B h ν = B h ν := by
    simpa [h, reflection_coroot, reflection_apply i ν, -zsmul_eq_mul] using
      invariant (H.reflection i) h ν
  linarith
variable (H) in
noncomputable def reflectionGroup (T : Set (Fin n)) : Subgroup H.weylGroup :=
  .closure (H.reflection '' T)
variable {T : Set (Fin n)} {w : H.weylGroup}
theorem reflection_mem (mem : i ∈ T) : H.reflection i ∈ H.reflectionGroup T :=
  Subgroup.subset_closure ⟨i, mem, rfl⟩
theorem reflectionGroup_mono : Monotone H.reflectionGroup := fun _ _ le ↦
  Subgroup.closure_mono (Set.image_mono le)
theorem mem_reflectionGroup_univ (w : H.weylGroup) : w ∈ H.reflectionGroup .univ := by
  refine Subgroup.closure_mono ?_ (Subgroup.closure_closure_coe_preimage.ge trivial)
  exact fun _ ⟨i, eq⟩ ↦ ⟨i, trivial, Subtype.ext (LinearEquiv.ext eq).symm⟩
theorem reflection_induction {P : H.weylGroup → Prop} (hw : w ∈ H.reflectionGroup T) (one : P 1)
    (mul : ∀ w ∈ H.reflectionGroup T, ∀ i ∈ T, H.wt i ≠ 0 → P w → P (H.reflection i * w)) :
    P w := by
  induction hw using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left s hs u hu ih | inv_mul_cancel s hs u hu ih =>
    obtain ⟨i, mem, rfl⟩ := hs
    obtain zero | root := eq_or_ne (H.wt i) 0
    · simpa [reflection_eq_one zero]
    · exact mul u hu i mem root ih
theorem apply_eq_self_of_degree_eq_zero (hw : w ∈ H.reflectionGroup T)
    (zero : ∀ i ∈ T, H.degree ν i = 0) : w ν = ν :=
  reflection_induction (P := fun u => u ν = ν) hw rfl fun w _ i mem _ fixed ↦ by
    simp [fixed, reflection_apply, zero i mem]
end ChevalleyLattice
end

-- Lib.Chevalley.Group.Unipotent
alias Up0114_smul_pow := smul_pow
section
open Matrix
open Polynomial in
theorem Matrix.charpoly_eq_prod_of_raises_degree {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (w : ι → ℤ) {A : Matrix ι ι R} (hA : ∀ i j, i ≠ j → w i ≤ w j → A i j = 0) :
    A.charpoly = ∏ i, (X - C (A i i)) := by
  simp [charpoly, det_eq_prod_diag_of_triangular (t := A.charmatrix) w
    (by grind [charmatrix_apply_ne])]
def Matrix.principalMinor {ι R : Type} [DecidableEq ι] [CommRing R] (M : Matrix ι ι R)
    (S : Finset ι) : R := (M.submatrix (↑) (↑) : Matrix S S R).det
theorem Matrix.principalMinor_mul {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    {M N : Matrix ι ι R} {S : Finset ι} (zero : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∉ S, M i k * N k j = 0) :
    (M * N).principalMinor S = M.principalMinor S * N.principalMinor S := by
  have entry (i j : S) : ∑ k : S, M i k * N k j = ∑ k, M i k * N k j := by
    rw [S.sum_coe_sort fun k ↦ M i k * N k j]
    exact S.sum_subset S.subset_univ fun k _ ↦ zero i i.2 j j.2 k
  simp only [principalMinor, ← det_mul]
  congr 1
  ext i j
  exact (entry i j).symm
open Polynomial in
@[simp] theorem Matrix.GeneralLinearGroup.map_evalRingHom_map_C {n : ℕ} {R : Type} [CommRing R]
    (t : R) (g : GL (Fin n) R) : (g.map C).map (evalRingHom t) = g :=
  Units.ext (Matrix.ext fun _ _ ↦ eval_C)
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {R S : Type} [CommRing R] [CommRing S] {i j : Fin n}
  {ν ρ : Fin H.rank → ℤ} {Λ : AddSubgroup (Fin H.rank → ℤ)} {g : GL (Fin n) R} {h x : Fin n → R}
variable (H R Λ ν) in
abbrev nilradical : Submodule R (Fin n → R) := H.weightSpace R {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}
variable (H R Λ ν) in
noncomputable abbrev unipotentRadical : Subgroup (GL (Fin n) R) :=
  H.elementaryGroup (H.nilradical R ν Λ)
@[simp]
theorem weightSpace_univ : H.weightSpace R .univ = ⊤ :=
  eq_top_iff.2 fun _ _ ↦ mem_weightSpace_iff.2 (by simp)
theorem map_mem_weightSpace (f : R →+* S) {Ψ : Set (Fin H.rank → ℤ)} (hx : x ∈ H.weightSpace R Ψ) :
    f ∘ x ∈ H.weightSpace S Ψ :=
  mem_weightSpace_iff.2 fun i hi ↦ by simp [mem_weightSpace_iff.1 hx i hi]
theorem single_mem_nilradical (mem : H.wt i ∈ Λ) (pos : 0 < H.degree ν i) (a : R) :
    Pi.single i a ∈ H.nilradical R ν Λ :=
  single_mem_weightSpace (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) ⟨mem, pos⟩ a
theorem lie_mem_nilradical (hx : x ∈ H.nilradical R ν Λ)
    (hh : h ∈ H.weightSpace R {v | v ∈ Λ ∧ 0 ≤ v ⬝ᵥ ν}) : ⁅x, h⁆ ∈ H.nilradical R ν Λ :=
  lie_mem_weightSpace (by grind [add_dotProduct, AddSubgroup.add_mem]) hx hh
theorem IsLargeCharacteristic.isUnit_factorial_two_mul (hR : H.IsLargeCharacteristic R) :
    IsUnit ((2 * n).factorial : R) :=
  .natCast_factorial_of_le hR (by unfold characteristicBound; omega)
theorem ad_apply_eq_zero_of_degree {k : Fin n}
    (hx : ∀ i, H.degree ν k = H.degree ν i + H.degree ν j → x i = 0) : H.ad R x k j = 0 :=
  ad_apply_eq_zero fun i occurs ↦ hx i (degree_add_degree (H.wt_eq_add i j k occurs))
theorem ad_pow_eq_zero_of_mem_nilradical (hx : x ∈ H.nilradical R ν Λ) : H.ad R x ^ n = 0 := by
  have raises (i j) (le : H.degree ν i ≤ H.degree ν j) : H.ad R x i j = 0 :=
    ad_apply_eq_zero_of_degree (ν := ν) fun k eq ↦ hx k fun mem ↦ by grind [degree_eq]
  have power : (H.ad R x).charpoly = .X ^ n := by
    simp [charpoly_eq_prod_of_raises_degree _ fun i j _ ↦ raises i j, raises]
  simpa [power] using (H.ad R x).aeval_self_charpoly
theorem apply_eq_zero_of_mem_elementaryGroup {Φ} (hg : g ∈ H.elementaryGroup (H.weightSpace R Φ))
    (Ψ : Set (Fin H.rank → ℤ)) (closed : ∀ α ∈ Φ, ∀ β ∈ Ψ, α + β ∈ Ψ)
    (hi : H.wt i ∉ Ψ) (hj : H.wt j ∈ Ψ) : g.1 i j = 0 := by
  simpa using H.mulVec_mem_of_mem_elementaryGroup (fun _ ha _ ↦ lie_mem_weightSpace closed ha) hg _
    (single_mem_weightSpace hj 1) i hi
theorem elementaryGroup_le_gradedAut : H.elementaryGroup (H.weightSpace R Λ) ≤ H.gradedAut R Λ :=
  fun _ hg ↦ ⟨H.elementaryGroup_le_autGroup hg, fun _ j notMem ↦
    apply_eq_zero_of_mem_elementaryGroup hg {v | v - H.wt j ∈ Λ}
      (fun _ hα _ hβ ↦ by simpa [add_sub_assoc] using Λ.add_mem hα hβ) notMem (by simp)⟩
theorem conj_mem_elementaryGroup_of_mem_gradedAut (hg : g ∈ H.gradedAut R Λ) {e}
    (he : e ∈ H.elementaryGroup (H.weightSpace R Λ)) :
    g * e * g⁻¹ ∈ H.elementaryGroup (H.weightSpace R Λ) :=
  H.conj_mem_elementaryGroup hg.1 (fun _ ↦ mulVec_mem_weightSpace_of_apply_eq_zero
    fun i j hi hj ↦ hg.2 i j fun mem ↦ hi (by simpa using Λ.add_mem mem hj)) he
theorem elementaryGroup_le_parabolic :
    H.elementaryGroup (H.weightSpace R {v | 0 ≤ v ⬝ᵥ ν}) ≤ H.parabolic R ν :=
  fun _ hg ↦ ⟨H.elementaryGroup_le_autGroup hg, fun _ j lt ↦
    apply_eq_zero_of_mem_elementaryGroup hg {v | H.degree ν j ≤ v ⬝ᵥ ν}
      (by grind [add_dotProduct]) lt.not_ge (by simp [degree])⟩
open Polynomial in
theorem exists_polynomial_path_of_mem_elementaryGroup {Ψ : Set (Fin H.rank → ℤ)}
    (hg : g ∈ H.elementaryGroup (H.weightSpace R Ψ)) :
    ∃ B ∈ H.elementaryGroup (H.weightSpace R[X] Ψ),
      B.map (evalRingHom 0) = 1 ∧ B.map (evalRingHom 1) = g := by
  refine H.elementaryGroup_induction (motive := fun g =>
    ∃ B ∈ H.elementaryGroup (H.weightSpace R[X] Ψ),
      B.map (evalRingHom 0) = 1 ∧ B.map (evalRingHom 1) = g)
    (fun x hx _ ↦ ?exp) ⟨1, one_mem _, by simp⟩ ?mul hg
  case mul =>
    rintro _ _ ⟨B, hB, start, rfl⟩ ⟨B', hB', start', rfl⟩
    exact ⟨B * B', mul_mem hB hB', by simp [start, start']⟩
  obtain one | ⟨unit, nilpotent⟩ := H.expAdUnit_eq_one_or x
  · exact ⟨1, one_mem _, by simp [one]⟩
  let y : Fin n → R[X] := (X : R[X]) • C ∘ x
  have hy : y ∈ H.weightSpace R[X] Ψ := Submodule.smul_mem _ _ (map_mem_weightSpace C hx)
  have pow_eq_zero : H.ad R[X] y ^ n = 0 := by
    simp [y, Up0114_smul_pow, ← H.map_ad, ← Matrix.map_pow, nilpotent]
  have value (t : R) : (H.expAdUnit y).map (evalRingHom t) = H.expAdUnit (t • x) := by
    have eval_y : evalRingHom t ∘ y = t • x := funext fun i ↦ (eval_mul ..).trans (by simp)
    rw [H.map_expAdUnit_of_pow_eq_zero (by simpa using unit.map C) pow_eq_zero, eval_y]
  exact ⟨_, H.expAdUnit_mem_elementaryGroup hy, by simp [value]⟩
open Polynomial IsLocalRing in
theorem exists_isUnit_principalMinor [IsLocalRing R] [Infinite (ResidueField R)]
    (hg : g ∈ H.elementaryGroup (H.weightSpace R Λ)) : ∃ x ∈ H.gradedAut R Λ,
      ∀ S, IsUnit (x.1.principalMinor S) ∧ IsUnit ((x * g).1.principalMinor S) := by
  obtain ⟨s, hs⟩ := (residue_surjective (R := R)).hasRightInverse
  have generic (B : GL (Fin n) R[X]) (t₀) (one : B.map (evalRingHom t₀) = 1) (S) :
      ∀ᶠ r in .cofinite, IsUnit ((B.map (evalRingHom (s r))).1.principalMinor S) := by
    let P := (B.1.principalMinor S).map (residue R)
    have value (t) :
        P.eval (residue R t) = residue R ((B.map (evalRingHom t)).1.principalMinor S) :=
      (eval_map_apply ..).trans (congrArg _ ((evalRingHom t).map_det _))
    have ne : P ≠ 0 := fun zero ↦ by simpa [zero, one, principalMinor, submatrix_one] using value t₀
    filter_upwards [eventually_eval_ne_zero_cofinite ne] with r nonzero
    rwa [← hs r, value, residue_ne_zero_iff_isUnit] at nonzero
  obtain ⟨γ, hγ, start, stop⟩ := exists_polynomial_path_of_mem_elementaryGroup (inv_mem hg)
  obtain ⟨r, units⟩ := (Filter.eventually_all.2 fun S ↦
    (generic γ 0 start S).and (generic (γ * g.map C) 1 (by simp [stop]) S)).exists
  exact ⟨_, map_mem_gradedAut (evalRingHom (s r)) (elementaryGroup_le_gradedAut hγ),
    by simpa using units⟩
variable (H R Λ) in
def classStabilizer : Subgroup (GL (Fin n) R) where
  carrier := {g ∈ H.autGroup R | ∀ (k : Type) [Field k] (f : R →+* k),
    g.map f ∈ H.elementaryGroup ⊤ ⊔ H.gradedAut k Λ}
  mul_mem' hg hg' := ⟨mul_mem hg.1 hg'.1, fun k _ f ↦ by simpa using mul_mem (hg.2 k f) (hg'.2 k f)⟩
  one_mem' := ⟨one_mem _, fun _ _ _ ↦ by simp⟩
  inv_mem' hg := ⟨inv_mem hg.1, fun k _ f ↦ by simpa using hg.2 k f⟩
theorem exists_mul_eq_of_mem_sup (mem : g ∈ H.elementaryGroup ⊤ ⊔ H.gradedAut R Λ) :
    ∃ e ∈ H.elementaryGroup ⊤, ∃ t ∈ H.gradedAut R Λ, e * t = g :=
  have normalizes : H.gradedAut R Λ ≤ .normalizer (H.elementaryGroup (R := R) ⊤) :=
    Subgroup.le_normalizer_iff.2 fun _ ht _ ↦ H.conj_mem_elementaryGroup ht.1 (by simp)
  (Subgroup.coe_mul_of_right_le_normalizer_left _ _ normalizes).le mem
variable (H R) in
abbrev identityComponent : Subgroup (GL (Fin n) R) := H.classStabilizer R ⊥
theorem identityComponent_le_classStabilizer : H.identityComponent R ≤ H.classStabilizer R Λ :=
  fun _ ↦ .imp_right fun mem k _ f ↦ sup_le_sup_left (gradedAut_mono bot_le) _ (mem k f)
theorem gradedAut_le_classStabilizer : H.gradedAut R Λ ≤ H.classStabilizer R Λ :=
  fun _ ht ↦ ⟨ht.1, fun _ _ f ↦ Subgroup.mem_sup_right (map_mem_gradedAut f ht)⟩
theorem torus_le_identityComponent : H.torus R ≤ H.identityComponent R :=
  gradedAut_le_classStabilizer
theorem map_mem_classStabilizer (f : R →+* S) (hg : g ∈ H.classStabilizer R Λ) :
    GeneralLinearGroup.map f g ∈ H.classStabilizer S Λ :=
  ⟨hg.1.map f, fun k _ π ↦ hg.2 k (π.comp f)⟩
theorem map_mem_identityComponent (f : R →+* S) (hg : g ∈ H.identityComponent R) :
    GeneralLinearGroup.map f g ∈ H.identityComponent S :=
  map_mem_classStabilizer f hg
theorem map_mem_inf (f : R →+* S) (hg : g ∈ H.identityComponent R ⊓ H.gradedAut R Λ) :
    g.map f ∈ H.identityComponent S ⊓ H.gradedAut S Λ :=
  ⟨map_mem_identityComponent f hg.1, map_mem_gradedAut f hg.2⟩
variable (H) in
theorem elementaryGroup_le_identityComponent {V : Submodule R (Fin n → R)} :
    H.elementaryGroup V ≤ H.identityComponent R := fun _ hg ↦
  ⟨H.elementaryGroup_le_autGroup hg, fun _ _ f ↦
    Subgroup.mem_sup_left (H.map_mem_elementaryGroup f (by simp) hg)⟩
theorem unipotentRadical_le_elementaryGroup :
    H.unipotentRadical R ν Λ ≤ H.elementaryGroup (H.weightSpace R Λ) :=
  H.elementaryGroup_mono (weightSpace_mono fun _ ↦ And.left)
theorem unipotentRadical_le_gradedAut :
    H.unipotentRadical R ν Λ ≤ H.gradedAut R Λ :=
  unipotentRadical_le_elementaryGroup.trans elementaryGroup_le_gradedAut
theorem unipotentRadical_le_parabolic (side : H.SameSide ρ ν) :
    H.unipotentRadical R ρ Λ ≤ H.parabolic R ν :=
  elementaryGroup_le_parabolic.trans' <| H.elementaryGroup_mono fun _ hx i neg ↦
    hx i fun ⟨_, pos⟩ ↦ neg (side i trivial pos)
theorem IsLargeCharacteristic.unipotentRadical_le_map (hR : H.IsLargeCharacteristic R)
    {f : R →+* S} (surjective : Function.Surjective f) :
    H.unipotentRadical S ν Λ ≤ (H.unipotentRadical R ν Λ).map (GeneralLinearGroup.map f) := by
  refine H.elementaryGroup_le_of_expAdUnit_mem fun y hy _ ↦ ?_
  obtain ⟨s, hs⟩ := surjective.hasRightInverse
  let x (i) := s (y i) - s 0
  have hx : x ∈ H.nilradical R ν Λ := fun i hi ↦ sub_eq_zero.2 (congrArg s (hy i hi))
  rw [← show f ∘ x = y from funext fun i ↦ by simp [x, hs _]]
  exact ⟨_, H.expAdUnit_mem_elementaryGroup hx, H.map_expAdUnit_of_pow_eq_zero
    hR.isUnit_factorial_two_mul (ad_pow_eq_zero_of_mem_nilradical hx) f⟩
theorem IsLargeCharacteristic.exists_isUnit_degree_sub (hR : H.IsLargeCharacteristic R)
    (ne : H.wt i ≠ H.wt j) : ∃ ν, IsUnit (H.degree ν i - H.degree ν j : R) := by
  obtain ⟨b, differ⟩ := Function.ne_iff.1 ne
  have small : (H.wt i b - H.wt j b).natAbs ≤ H.characteristicBound := by
    grind [characteristicBound, H.abs_wt_lt_dim i b, H.abs_wt_lt_dim j b]
  exact ⟨Pi.single b 1, by simpa [degree] using hR.isUnit_intCast (sub_ne_zero.2 differ) small⟩
theorem IsLargeCharacteristic.isUnit_degree_one (hR : H.IsLargeCharacteristic R)
    (root : H.wt i ≠ 0) : IsUnit (H.degree 1 i : R) :=
  hR.isUnit_intCast (isRegular_one i root)
    (by grind [characteristicBound, H.abs_degree_one_lt_dim i])
theorem IsLargeCharacteristic.mulVec_eq_iff_of_mem_cartan (hR : H.IsLargeCharacteristic R)
    (hg : g ∈ H.autGroup R) (hh : h ∈ H.weightSpace R {0}) (hx : x ∈ H.weightSpace R {0}) :
    g.1 *ᵥ h = x ↔ ∀ i j, H.ad R x i i * g.1 i j = H.ad R h j j * g.1 i j := by
  rw [← (H.ad_injective (mulVec_injective_of_isUnit hR.isUnit_killing)).eq_iff, ← g.mul_left_inj,
    ← hg h, ← (isDiag_ad hh).diagonal_diag, ← (isDiag_ad hx).diagonal_diag]
  simp [← Matrix.ext_iff, mul_comm, eq_comm]
theorem IsLargeCharacteristic.mulVec_coweight_eq_iff (hR : H.IsLargeCharacteristic R)
    (hg : g ∈ H.autGroup R) : g.1 *ᵥ H.coweight R ν = H.coweight R ρ ↔
      ∀ i j, H.degree ρ i * g.1 i j = H.degree ν j * g.1 i j := by
  simp [hR.mulVec_eq_iff_of_mem_cartan hg, coweight_mem_weightSpace_zero, ad_coweight]
section Component
variable [Algebra S R] {M : Submodule S (Fin n → R)} (N : Set (Fin H.rank → ℤ)) (α : Fin H.rank → ℤ)
  (stable : ∀ ν ∈ N, ∀ y ∈ M, ⁅H.coweight R ν, y⁆ ∈ M)
  (unit : ∀ i, H.wt i ≠ α → ∃ ν ∈ N, IsUnit (H.degree ν i - ↑(α ⬝ᵥ ν) : S))
include stable unit
theorem sub_indicator_mem (weight : ∀ ν ∈ N, ⁅H.coweight R ν, x⁆ - (α ⬝ᵥ ν) • x ∈ M) :
    x - {i | H.wt i = α}.indicator x ∈ M := by
  let s : Finset (Fin n) := {i | H.wt i ≠ α}
  obtain ⟨y, hy, keeps, clears⟩ :
      ∃ y, x - y ∈ M ∧ (∀ i, H.wt i = α → y i = x i) ∧ ∀ i ∈ s, y i = 0 := by
    refine Finset.induction_on' s ⟨x, by simp⟩ fun {j _} hj _ _ ⟨y, hy, keeps, clears⟩ ↦ ?_
    obtain ⟨ν, hν, u, hu⟩ := unit j (by simpa [s] using hj)
    let T (z : Fin n → R) := ⁅H.coweight R ν, z⁆ - (α ⬝ᵥ ν) • z
    have entry (i) : T y i = (H.degree ν i - ↑(α ⬝ᵥ ν) : S) • y i := by
      simp [T, coweight_lie_apply, sub_smul, Int.cast_smul_eq_zsmul]
    have mem : T y ∈ M := by
      convert sub_mem (weight ν hν) (sub_mem (stable ν hν _ hy) (zsmul_mem hy (α ⬝ᵥ ν))) using 1
      simp only [T, lie_sub, smul_sub]
      abel
    refine ⟨y - u⁻¹.1 • T y, ?_, fun i same ↦ ?_, ?_⟩
    · simpa only [sub_add] using add_mem hy (M.smul_mem _ mem)
    · simp [entry, degree, same, keeps i same]
    · simp +contextual [entry, ← hu, smul_smul, clears]
  convert hy
  ext i
  by_cases same : H.wt i = α <;> simp [s, same, keeps, clears]
theorem indicator_mem (hx : x ∈ M) : {i | H.wt i = α}.indicator x ∈ M :=
  (M.sub_mem_iff_right hx).1 <| sub_indicator_mem N α stable unit
    fun ν hν ↦ sub_mem (stable ν hν x hx) (zsmul_mem hx _)
end Component
theorem mem_weightSpace_zero_of_lie_eq_zero
    (regular : ∀ i, H.wt i ≠ 0 → IsUnit (H.degree ν i : R)) (commute : ⁅H.coweight R ν, x⁆ = 0) :
    x ∈ H.weightSpace R {0} := fun i root ↦ by
  simpa [coweight_lie_apply, (regular i root).mul_right_eq_zero] using congr($commute i)
theorem exists_add_mem_cartan (regular : ∀ i, H.wt i ≠ 0 → IsUnit (H.degree ν i : R))
    {M : Submodule R (Fin n → R)} (stable : ∀ y ∈ M, ⁅H.coweight R ν, y⁆ ∈ M)
    (mem : ⁅H.coweight R ν, x⁆ ∈ M) : ∃ m ∈ M, x + m ∈ H.weightSpace R {0} := by
  have roots : x - {i | H.wt i = 0}.indicator x ∈ M :=
    H.sub_indicator_mem {ν} 0 (by simpa) (by simpa) (by simpa)
  exact ⟨_, neg_mem roots, fun i (root : _ ≠ _) ↦ by simp [root]⟩
theorem mulVec_sub_mem_nilradical (hg : g ∈ H.unipotentRadical R ν Λ)
    (hh : h ∈ H.weightSpace R {0}) :
    g.1 *ᵥ h - h ∈ H.nilradical R ν Λ :=
  H.mulVec_sub_mem_of_mem_elementaryGroup hg (weightSpace_mono (by grind))
    (fun _ hx _ ↦ lie_mem_nilradical hx) h (weightSpace_mono (by simp) hh)
theorem torus_le_parabolic : H.torus R ≤ H.parabolic R ν :=
  fun _ ht => ⟨ht.1, fun _ _ lt =>
    apply_eq_zero_of_mem_torus ht fun eq => lt.ne (by rw [degree_eq, eq, degree_eq])⟩
theorem IsLargeCharacteristic.exists_mulVec_coweight_one_eq (hR : H.IsLargeCharacteristic R)
    (hx : x ∈ H.nilradical R ν Λ) :
    ∃ u ∈ H.unipotentRadical R ν Λ, u.1 *ᵥ H.coweight R 1 = H.coweight R 1 + x := by
  set h := H.coweight R 1
  let W (d : ℕ) := H.weightSpace R {v | v ∈ Λ ∧ d < v ⬝ᵥ ν}
  have anti : Antitone W := fun _ _ _ ↦ weightSpace_mono (by grind)
  obtain ⟨c, large⟩ := Finite.exists_le fun i ↦ (H.degree ν i).toNat
  have bot : W c = ⊥ := eq_bot_iff.2 fun z hz ↦
    funext fun i ↦ hz i fun mem ↦ mem.2.not_ge (Int.toNat_le.1 (large i))
  have raises (y) (hy : y ∈ W 0) (d w) (hw : w ∈ W d) : ⁅y, w⁆ ∈ W (d + 1) :=
    lie_mem_weightSpace (by grind [add_dotProduct, AddSubgroup.add_mem]) hy hw
  have nilpotent (y) (hy : y ∈ W 0) : H.ad R y ^ n = 0 := ad_pow_eq_zero_of_mem_nilradical hy
  have onto : W 0 ≤ (W 0).map (H.ad R h).mulVecLin := weightSpace_le_of_single_mem fun i hi ↦ by
    have height : IsUnit (H.degree 1 i : R) :=
      hR.isUnit_degree_one (wt_ne_zero_of_degree_ne_zero hi.2.ne')
    have eigen : H.ad R h *ᵥ Pi.single i 1 = (H.degree 1 i : R) • Pi.single i 1 :=
      coweight_lie_single 1 i
    rw [← Submodule.smul_mem_iff_of_isUnit _ height]
    exact ⟨_, single_mem_weightSpace hi 1, eigen⟩
  exact H.exists_mem_elementaryGroup_mulVec_eq_add (F := W) hR.isUnit_factorial_two_mul anti bot
    nilpotent raises onto hx
end ChevalleyLattice
end

-- Lib.Chevalley.Group.Normalizer
section
open Matrix
theorem Matrix.GeneralLinearGroup.exists_perm_ne_zero {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Nontrivial R] (g : GL ι R) : ∃ σ : Equiv.Perm ι, ∀ j, g.1 (σ j) j ≠ 0 := by
  obtain ⟨σ, -, ne⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero ((det_apply' g.1).symm.trans_ne g.det_ne_zero)
  exact ⟨σ, fun j zero ↦ right_ne_zero_of_mul ne (Finset.prod_eq_zero (Finset.mem_univ j) zero)⟩
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {R S : Type} [CommRing R] [CommRing S]
  {ν : Fin H.rank → ℤ} {Λ : AddSubgroup (Fin H.rank → ℤ)} {i j : Fin n} {g g' : GL (Fin n) R}
  {w w' : (Fin H.rank → ℤ) ≃ₗ[ℤ] (Fin H.rank → ℤ)}
theorem MapsFiltration.map {μ J} (hg : H.MapsFiltration ν μ g J) (f : R →+* S) (J' : Ideal S := ⊥)
    (le : J ≤ J'.comap f := by exact bot_le) : H.MapsFiltration ν μ (g.map f) J' :=
  fun i j lt ↦ le (hg i j lt)
theorem mapsFiltration_map_iff {μ J} {f : R →+* S} (ker : RingHom.ker f = J) :
    H.MapsFiltration ν μ (g.map f) ↔ H.MapsFiltration ν μ g J :=
  ker ▸ Iff.rfl
theorem map_mem_parabolic (f : R →+* S) {J} (hg : g ∈ H.parabolic R ν J) (J' : Ideal S := ⊥)
    (le : J ≤ J'.comap f := by exact bot_le) : g.map f ∈ H.parabolic S ν J' :=
  ⟨LieLattice.IsHom.map hg.1 f, hg.2.map f J' le⟩
theorem parabolic_bot_le {J} : H.parabolic R ν ≤ H.parabolic R ν J :=
  fun _ hg ↦ map_mem_parabolic (.id R) hg J
theorem map_mem_parabolic_iff {f : R →+* S} {J} (ker : RingHom.ker f = J) (hg : g ∈ H.autGroup R) :
    g.map f ∈ H.parabolic S ν ↔ g ∈ H.parabolic R ν J :=
  and_congr (iff_of_true (hg.map f) hg) (mapsFiltration_map_iff ker)
theorem map_torusPoint (f : R →+* S) (u : Fin H.rank → Rˣ) :
    (H.torusPoint u).map f = H.torusPoint fun a ↦ (u a).map f.toMonoidHom := by
  simp [Units.ext_iff, val_torusPoint, diagonal_map, ← map_zpow]
theorem map_cocharacter (f : R →+* S) (ν : Fin H.rank → ℤ) (u : Rˣ) :
    GeneralLinearGroup.map f (H.cocharacter ν u) = H.cocharacter ν (Units.map f.toMonoidHom u) :=
  (map_torusPoint f _).trans (congrArg _ (funext fun _ ↦ map_zpow ..))
variable (H) in
structure Induces (g : GL (Fin n) R) (w : (Fin H.rank → ℤ) ≃ₗ[ℤ] (Fin H.rank → ℤ)) : Prop where
  mem : g ∈ H.autGroup R
  degree_eq_of_apply_ne_zero : ∀ {i j}, g.1 i j ≠ 0 → ∀ ν, H.degree (w ν) i = H.degree ν j
theorem Induces.mapsFiltration (hg : H.Induces g w) (ν) : H.MapsFiltration ν (w ν) g :=
  fun _ _ lt ↦ by_contra fun ne ↦ lt.ne (hg.degree_eq_of_apply_ne_zero ne ν)
theorem Induces.mul_diagonal (hg : H.Induces g w) (ν : Fin H.rank → ℤ) (f : ℤ → R) :
    g.1 * diagonal (fun i => f (H.degree ν i)) =
      diagonal (fun i => f (H.degree (w ν) i)) * g.1 := by
  ext i j
  by_cases zero : g.1 i j = 0
  · simp [zero]
  · simp [hg.degree_eq_of_apply_ne_zero zero, mul_comm]
theorem Induces.mul_cocharacter (hg : H.Induces g w) (u : Rˣ) :
    g * H.cocharacter ν u = H.cocharacter (w ν) u * g :=
  Units.ext (by simpa [val_cocharacter] using hg.mul_diagonal ν fun d : ℤ ↦ ↑(u ^ d))
theorem Induces.mul (hg : H.Induces g w) (hg' : H.Induces g' w') : H.Induces (g * g') (w * w') where
  mem := mul_mem hg.mem hg'.mem
  degree_eq_of_apply_ne_zero {i j} (ne : ∑ k, g.1 i k * g'.1 k j ≠ 0) ν := by
    obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    exact (hg.degree_eq_of_apply_ne_zero (left_ne_zero_of_mul ne) _).trans
      (hg'.degree_eq_of_apply_ne_zero (right_ne_zero_of_mul ne) ν)
theorem Induces.inv (hg : H.Induces g w) : H.Induces g⁻¹ w⁻¹ := by
  refine ⟨inv_mem hg.mem, fun {i j} ne ν ↦ ?_⟩
  obtain ⟨μ, rfl⟩ := w.surjective ν
  have intertwines := SemiconjBy.units_inv_symm_left
    (hg.mul_diagonal μ fun d => if d = H.degree (w μ) j then 1 else 0)
  have entry : (if H.degree μ i = H.degree (w μ) j then (g⁻¹).1 i j else 0) = (g⁻¹).1 i j := by
    simpa using congr($intertwines.eq i j).symm
  simpa [ne.symm, -coe_units_inv] using entry
theorem Induces.map (hg : H.Induces g w) (f : R →+* S) :
    H.Induces (GeneralLinearGroup.map f g) w where
  mem := LieLattice.IsHom.map hg.mem f
  degree_eq_of_apply_ne_zero ne := hg.degree_eq_of_apply_ne_zero (ne_zero_of_map (f := f) ne)
theorem induces_one_iff : H.Induces g 1 ↔ g ∈ H.torus R := by
  constructor
  · exact fun hg ↦ ⟨hg.mem, fun i j ↦ not_imp_comm.1 fun ne ↦
      sub_eq_zero.2 (dotProduct_eq _ _ (hg.degree_eq_of_apply_ne_zero ne))⟩
  · exact fun hg ↦ ⟨hg.1, fun ne ν ↦
      congrArg (· ⬝ᵥ ν) (not_imp_comm.1 (apply_eq_zero_of_mem_torus hg) ne)⟩
theorem Induces.inv_mul_mem_torus (hg : H.Induces g w) (hg' : H.Induces g' w) :
    g⁻¹ * g' ∈ H.torus R :=
  induces_one_iff.1 (inv_mul_cancel w ▸ hg.inv.mul hg')
theorem commute_cocharacter_of_mem_torus {t : GL (Fin n) R}
    (ht : t ∈ H.torus R) (ν : Fin H.rank → ℤ) (u : Rˣ) : Commute t (H.cocharacter ν u) :=
  (induces_one_iff.2 ht).mul_cocharacter u
theorem Induces.exists_perm [Nontrivial R] (hg : H.Induces g w) (graded : g ∈ H.gradedAut R Λ) :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ i, H.wt i - H.wt (σ i) ∈ Λ ∧ ∀ ν, H.degree (w ν) i = H.degree ν (σ i) := by
  obtain ⟨σ, ne⟩ := g.exists_perm_ne_zero
  have row (i) : g.1 i (σ⁻¹ i) ≠ 0 := by simpa using ne (σ⁻¹ i)
  exact ⟨σ⁻¹, fun i ↦
    ⟨not_imp_comm.1 (graded.2 i _) (row i), hg.degree_eq_of_apply_ne_zero (row i)⟩⟩
theorem Induces.unique [Nontrivial R] (hg : H.Induces g w) (hg' : H.Induces g w') : w = w' := by
  have one : H.Induces (1 : GL (Fin n) R) (w⁻¹ * w') := inv_mul_cancel g ▸ hg.inv.mul hg'
  exact inv_mul_eq_one.1 <| LinearEquiv.ext fun ν ↦ H.degree_injective <|
    funext fun i ↦ one.degree_eq_of_apply_ne_zero (by simp) ν
theorem IsLargeCharacteristic.degree_eq_of_mulVec_coweight (hR : H.IsLargeCharacteristic R)
    (hg : g ∈ H.autGroup R) (f : (Fin H.rank → ℤ) →ₗ[ℤ] (Fin H.rank → ℤ))
    (maps : ∀ ν, g.1 *ᵥ H.coweight R ν = H.coweight R (f ν))
    (small : ∀ b a, (f (Pi.single b 1) a).natAbs ≤ 2 * n ^ 2) (ne : g.1 i j ≠ 0) (ν) :
    H.degree (f ν) i = H.degree ν j := by
  suffices .proj i ∘ₗ H.degree ∘ₗ f = .proj j ∘ₗ H.degree from congr($this ν)
  refine LinearMap.pi_ext' fun b ↦ LinearMap.ext_ring ?_
  change H.degree (f (Pi.single b 1)) i = H.degree (Pi.single b 1) j
  have near : (H.degree (f (Pi.single b 1)) i - H.degree (Pi.single b 1) j).natAbs ≤
      H.characteristicBound := by
    grw [Int.natAbs_sub_le, H.natAbs_degree_le (small b)]
    grind [characteristicBound, degree_eq, dotProduct_single, H.abs_wt_lt_dim j b]
  contrapose! ne
  rw [← (hR.isUnit_intCast (sub_ne_zero.2 ne) near).mul_right_eq_zero, Int.cast_sub, sub_mul,
    (hR.mulVec_coweight_eq_iff hg).1 (maps _), sub_self]
theorem IsLargeCharacteristic.exists_induces_of_mulVec_eq [IsLocalRing R]
    (hR : H.IsLargeCharacteristic R) (hg : g ∈ H.autGroup R) {z h : Fin n → R}
    (hz : z ∈ H.weightSpace R {0}) (regular : ∀ x, ⁅h, x⁆ = 0 → x ∈ H.weightSpace R {0})
    (eq : g.1 *ᵥ z = h) : ∃ w, H.Induces g w := by
  have toral (ν) : g.1 *ᵥ H.coweight R ν ∈ H.weightSpace R {0} := regular _ <| by
    simp [← eq, ← hg.mulVec_lie, lie_eq_zero_of_mem_cartan hz, coweight_mem_weightSpace_zero]
  obtain ⟨σ, unit⟩ : ∃ σ : Equiv.Perm (Fin n), ∀ j, IsUnit (g.1 (σ j) j) := by
    simpa using (g.map (IsLocalRing.residue R)).exists_perm_ne_zero
  have value (ν j) : H.ad R (g.1 *ᵥ H.coweight R ν) (σ j) (σ j) = H.degree ν j := by
    have entry : H.ad R (g.1 *ᵥ H.coweight R ν) (σ j) (σ j) * g.1 (σ j) j =
        H.ad R (H.coweight R ν) j j * g.1 (σ j) j :=
      (hR.mulVec_eq_iff_of_mem_cartan hg (coweight_mem_weightSpace_zero ν) (toral ν)).1 rfl ..
    rw [(unit j).mul_right_cancel entry, ad_coweight, diagonal_apply_eq]
  let f (τ : Equiv.Perm (Fin n)) := LinearMap.funLeft ℤ ℤ (τ ∘ H.simpleRoot) ∘ₗ H.degree
  have maps (ν) : g.1 *ᵥ H.coweight R ν = H.coweight R (f σ⁻¹ ν) :=
    eq_of_apply_ω_eq (toral ν) (coweight_mem_weightSpace_zero _) fun a ↦ by
      simp [f, ← value, ad_eq_diagonal (toral ν), dotProduct, Pi.single_apply]
  have small (b a) : (f σ⁻¹ (Pi.single b 1) a).natAbs ≤ 2 * n ^ 2 := by
    have entry : f σ⁻¹ (Pi.single b 1) a = H.wt (σ⁻¹ (H.simpleRoot a)) b := by simp [f, degree_eq]
    grind [H.abs_wt_lt_dim (σ⁻¹ (H.simpleRoot a)) b, Nat.le_self_pow two_ne_zero n]
  have same {i j} : g.1 i j ≠ 0 → ∀ ν, H.degree (f σ⁻¹ ν) i = H.degree ν j :=
    hR.degree_eq_of_mulVec_coweight hg (f σ⁻¹) maps small
  have inverse : f σ * f σ⁻¹ = 1 := LinearMap.ext fun ν ↦ funext fun a ↦
    calc f σ (f σ⁻¹ ν) a = H.degree (f σ⁻¹ ν) (σ (H.simpleRoot a)) := rfl
      _ = H.degree ν (H.simpleRoot a) := same (unit _).ne_zero ν
      _ = ν a := degree_simpleRoot a
  exact ⟨.ofLinearMap _ _ (mul_eq_one_comm.1 inverse) inverse, hg, same⟩
end ChevalleyLattice
end

-- Lib.Chevalley.Group.WeylGroup
section
open Matrix
theorem LieLattice.expAdUnit_mul_mul_mulVec {n : ℕ} {L : LieLattice n} {R : Type} [CommRing R]
    {e f z u : Fin n → R} (unit : IsUnit ((2 * n).factorial : R)) (two : IsUnit (2 : R))
    (he : L.ad R e ^ n = 0) (hf : L.ad R f ^ n = 0) (eq : ⁅f, ⁅e, z⁆⁆ = u)
    (top : ⁅e, ⁅e, z⁆⁆ = 0) (raise : ⁅e, u⁆ = (2 : R) • ⁅e, z⁆)
    (bottom : ⁅f, ⁅f, z⁆⁆ = 0) (lower : ⁅f, u⁆ = (2 : R) • ⁅f, z⁆) :
    (L.expAdUnit e * L.expAdUnit (-f) * L.expAdUnit e).1 *ᵥ z = z - u := by
  have first : (L.expAdUnit e).1 *ᵥ z = z + ⁅e, z⁆ := by
    simp [expAdUnit_mulVec_of_cube unit he, top]
  have second : (L.expAdUnit (-f)).1 *ᵥ (z + ⁅e, z⁆) = z + ⁅e, z⁆ - u := by
    have nilpotent : L.ad R (-f) ^ n = 0 := by simp [neg_pow (L.ad R f), hf]
    simp [expAdUnit_mulVec_of_cube unit nilpotent, bottom, eq, lower, smul_smul,
      Ring.inverse_mul_cancel _ two, -lie_skew]
    abel
  have third : (L.expAdUnit e).1 *ᵥ (z + ⁅e, z⁆ - u) = z - u := by
    simp [expAdUnit_mulVec_of_cube unit he, top, raise, two_smul, -lie_skew]
    abel
  simp only [Units.val_mul, ← mulVec_mulVec, first, second, third]
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {R : Type} [CommRing R]
  {Λ : AddSubgroup (Fin H.rank → ℤ)} {i : Fin n}
namespace IsLargeCharacteristic
variable (hR : H.IsLargeCharacteristic R)
include hR
theorem induces_reflection_of_mulVec_coweight {g} (hg : g ∈ H.autGroup R)
    (reflects : ∀ ν, g.1 *ᵥ H.coweight R ν = H.coweight R (H.reflection i ν)) :
    H.Induces g (H.reflection i) := by
  refine ⟨hg, hR.degree_eq_of_mulVec_coweight hg (H.reflection i) reflects fun b a ↦ ?_⟩
  rw [LinearEquiv.coe_coe, ← degree_simpleRoot (ν := H.reflection i _), degree_reflection]
  zify
  grw [abs_sub, abs_mul, abs_degree_coroot_le_three]
  simp only [degree_eq, dotProduct_single, mul_one]
  nlinarith [H.abs_wt_lt_dim i b, H.abs_wt_lt_dim (H.simpleRoot a) b]
theorem induces_reflection (root : H.wt i ≠ 0) {a b : R} (inverse : a * b = 1) :
    H.Induces (H.expAdUnit (Pi.single i a) * H.expAdUnit (-Pi.single (H.oppositeRoot i) b) *
      H.expAdUnit (Pi.single i a)) (H.reflection i) := by
  refine hR.induces_reflection_of_mulVec_coweight
    (by apply_rules [mul_mem, H.expAdUnit_mem_autGroup]) fun ν ↦ ?_
  set h := H.coweight R
  have scale (k) (c : R) : Pi.single k c = c • (Pi.single k 1 : Fin n → R) := by
    simp [← Pi.single_smul]
  have eigen (μ k c) : ⁅Pi.single k c, h μ⁆ = -(H.degree μ k : R) • Pi.single k c := by
    rw [← lie_skew, coweight_lie_single μ k c, neg_smul]
  have bracket : ⁅Pi.single (H.oppositeRoot i) b, Pi.single i a⁆ = -h (H.coroot i) := by
    rw [← lie_skew, scale, scale _ b, smul_lie, lie_smul, smul_smul, inverse, one_smul,
      single_lie_opposite]
  have nilpotent {k} (root : H.wt k ≠ 0) (c) : H.ad R (Pi.single k c) ^ n = 0 :=
    ad_pow_eq_zero_of_mem_nilradical (single_mem_nilradical (ν := H.coroot k) (Λ := ⊤) trivial
      (by simp [degree_coroot_self root]) c)
  let u := (H.degree ν i : R) • h (H.coroot i)
  have u_eq : ⁅Pi.single (H.oppositeRoot i) b, ⁅Pi.single i a, h ν⁆⁆ = u := by
    simp [u, eigen, bracket]
  have twice (k : Fin n) (c : R) : ⁅(Pi.single k c : Fin n → R), ⁅(Pi.single k c : Fin n → R), h ν⁆⁆ = 0 := by simp [eigen]
  have double (k) (hk : k = i ∨ k = H.oppositeRoot i) (c) :
      ⁅Pi.single k c, u⁆ = (2 : R) • ⁅Pi.single k c, h ν⁆ := by
    obtain rfl | rfl := hk <;> simp [u, eigen, degree_coroot_self root, smul_comm (2 : R)]
  calc _ = h ν - u := H.expAdUnit_mul_mul_mulVec hR.isUnit_factorial_two_mul hR.isUnit_two
        (nilpotent root a) (nilpotent (by simpa) b) u_eq
        (twice ..) (double _ (.inl rfl) a) (twice ..) (double _ (.inr rfl) b)
    _ = _ := by simp [u, reflection_apply, Int.cast_smul_eq_zsmul, -zsmul_eq_mul]
end IsLargeCharacteristic
theorem IsLargeCharacteristic.exists_induces_of_mem_reflectionGroup
    (hR : H.IsLargeCharacteristic R) {w} (hw : w ∈ H.reflectionGroup (H.wt ⁻¹' Λ)) :
    ∃ g ∈ H.elementaryGroup (H.weightSpace R Λ), H.Induces g w := by
  refine reflection_induction
    (P := fun u => ∃ g ∈ H.elementaryGroup (H.weightSpace R Λ), H.Induces g u)
    hw ⟨1, one_mem _, induces_one_iff.2 (one_mem _)⟩ ?_
  rintro w - i (mem : H.wt i ∈ Λ) root ⟨g, hg, induces⟩
  have opposite : H.wt (H.oppositeRoot i) ∈ Λ := by simpa
  refine ⟨_, mul_mem ?_ hg, (hR.induces_reflection root (mul_one 1)).mul induces⟩
  apply_rules [mul_mem, H.expAdUnit_mem_elementaryGroup, neg_mem, single_mem_weightSpace]
theorem IsLargeCharacteristic.exists_induces_weylGroup (hR : H.IsLargeCharacteristic R)
    (w : H.weylGroup) : ∃ g ∈ H.elementaryGroup (⊤ : Submodule R _), H.Induces g w := by
  simpa using hR.exists_induces_of_mem_reflectionGroup (Λ := ⊤) (mem_reflectionGroup_univ w)
theorem existsUnique_degree_apply_eq (w : H.weylGroup) (i : Fin n) :
    ∃! k, (∀ ν, H.degree (w ν) k = H.degree ν i) ∧ (H.wt i = 0 → k = i) := by
  obtain zero | root := eq_or_ne (H.wt i) 0
  · exact ⟨i, by simp [degree, zero], fun _ spec ↦ spec.2 zero⟩
  obtain ⟨g, -, induces⟩ :=
    H.isLargeCharacteristic_of_charZero.exists_induces_weylGroup (R := ℚ) w
  obtain ⟨σ, ne⟩ := g.exists_perm_ne_zero
  have carries := induces.degree_eq_of_apply_ne_zero (ne i)
  refine ⟨σ i, ⟨carries, root.elim⟩, fun k ⟨eq, _⟩ ↦ ?_⟩
  have same : H.wt k = H.wt (σ i) :=
    dotProduct_eq _ _ (w.1.surjective.forall.2 fun ν ↦ (eq ν).trans (carries ν).symm)
  exact H.eq_of_wt_eq _ _ same
    (wt_ne_zero_of_degree_ne_zero (ν := w (H.coroot i)) (by simp [eq, degree_coroot_self root]))
noncomputable instance : SMul H.weylGroup (Fin n) :=
  ⟨fun w i ↦ (existsUnique_degree_apply_eq w i).choose⟩
theorem smul_eq_iff {w : H.weylGroup} {k} :
    w • i = k ↔ (∀ ν, H.degree (w ν) k = H.degree ν i) ∧ (H.wt i = 0 → k = i) :=
  (existsUnique_degree_apply_eq w i).choose_eq_iff
@[simp] theorem degree_apply_smul (w : H.weylGroup) (ν i) :
    H.degree (w ν) (w • i) = H.degree ν i :=
  (smul_eq_iff.1 rfl).1 ν
@[simp] theorem wt_smul_eq_zero {w : H.weylGroup} : H.wt (w • i) = 0 ↔ H.wt i = 0 := by
  rw [← dotProduct_eq_zero_iff, ← dotProduct_eq_zero_iff, w.1.surjective.forall]
  exact forall_congr' fun ν ↦ (degree_apply_smul w ν i).congr_left
theorem smul_of_wt_eq_zero (w : H.weylGroup) (zero : H.wt i = 0) : w • i = i :=
  (smul_eq_iff.1 rfl).2 zero
noncomputable instance : MulAction H.weylGroup (Fin n) where
  one_smul _ := smul_eq_iff.2 (by simp)
  mul_smul _ _ _ := smul_eq_iff.2 (by simp +contextual [smul_of_wt_eq_zero])
theorem degree_apply (w : H.weylGroup) (ν i) : H.degree (w ν) i = H.degree ν (w⁻¹ • i) := by
  rw [← degree_apply_smul w ν, smul_inv_smul]
instance : FaithfulSMul H.weylGroup (Fin n) where
  eq_of_smul_eq_smul {u w} eq := Subtype.ext <| LinearEquiv.ext fun ν ↦
    H.degree_injective <| funext fun i ↦ by
      rw [degree_apply u, ← degree_apply_smul w, ← eq, smul_inv_smul]
instance : Finite H.weylGroup := .of_injective _ (MulAction.toPerm_injective (β := Fin n))
theorem card_weylGroup_le : Nat.card H.weylGroup ≤ n.factorial := by
  simpa [Fintype.card_perm] using
    Nat.card_le_card_of_injective _ (MulAction.toPerm_injective (α := H.weylGroup) (β := Fin n))
theorem form_map_map (w : H.weylGroup) (ν μ : Fin H.rank → ℤ) :
    H.form (w ν) (w μ) = H.form ν μ := by
  simp only [form_apply, degree_apply]
  exact Equiv.sum_comp (MulAction.toPerm w⁻¹) fun i ↦ H.degree ν i * H.degree μ i
theorem two_mul_form_coroot (i : Fin n) (ν : Fin H.rank → ℤ) :
    2 * H.form (H.coroot i) ν = H.form (H.coroot i) (H.coroot i) * H.degree ν i :=
  two_mul_coroot_of_invariant form_map_map i ν
theorem form_coroot_pos_iff {ν} : 0 < H.form (H.coroot i) ν ↔ 0 < H.degree ν i := by
  obtain zero | root := eq_or_ne (H.wt i) 0
  · simp [coroot_eq_zero zero, degree, zero]
  rw [← mul_pos_iff_of_pos_left two_pos, two_mul_form_coroot,
    mul_pos_iff_of_pos_left (form_coroot_pos root)]
theorem form_mul_degree_coroot_comm (i k : Fin n) :
    H.form (H.coroot i) (H.coroot i) * H.degree (H.coroot k) i =
      H.form (H.coroot k) (H.coroot k) * H.degree (H.coroot i) k := by
  rw [← two_mul_form_coroot, ← two_mul_form_coroot, form_comm]
theorem form_lt_form_reflection {ν μ} (pos : 0 < H.degree μ i) (neg : H.degree ν i < 0) :
    H.form ν μ < H.form (H.reflection i ν) μ := by
  simpa [reflection_apply, lt_sub_iff_add_lt, -zsmul_eq_mul] using
    mul_neg_of_neg_of_pos neg (form_coroot_pos_iff.2 pos)
theorem exists_mem_reflectionGroup_sameSide (ν μ : Fin H.rank → ℤ) (T : Set (Fin n) := .univ) :
    ∃ w ∈ H.reflectionGroup T, H.SameSide μ (w ν) T := by
  obtain ⟨⟨w, hw⟩, nearest⟩ := Finite.exists_max fun w : H.reflectionGroup T ↦ H.form (w.1 ν) μ
  refine ⟨w, hw, fun i mem pos ↦ not_lt.1 fun neg ↦ ?_⟩
  exact (form_lt_form_reflection pos neg).not_ge (nearest ⟨_, mul_mem (reflection_mem mem) hw⟩)
theorem isRegular_apply_one (w : H.weylGroup) : H.IsRegular (w 1) :=
  fun i root ↦ degree_apply w 1 i ▸ isRegular_one _ (by simpa)
theorem exists_isRegular_sameSide (ν : Fin H.rank → ℤ) : ∃ ρ, H.IsRegular ρ ∧ H.SameSide ρ ν := by
  obtain ⟨w, -, side : H.SameSide ν (w 1)⟩ := H.exists_mem_reflectionGroup_sameSide 1 ν
  exact ⟨w 1, isRegular_apply_one w, side.symm⟩
theorem SameSide.exists_isRegular {ν μ} (side : H.SameSide ν μ) :
    ∃ ρ, H.IsRegular ρ ∧ H.SameSide ρ ν ∧ H.SameSide ρ μ := by
  obtain ⟨ρ, hρ, sum : H.SameSide ρ (ν + μ)⟩ := H.exists_isRegular_sameSide (ν + μ)
  have add (i) : H.degree (ν + μ) i = H.degree ν i + H.degree μ i := by simp
  exact ⟨ρ, hρ, .symm fun i mem pos ↦ sum.symm i mem (by linarith [add i, side i mem pos]),
    .symm fun i mem pos ↦ sum.symm i mem (by linarith [add i, side.symm i mem pos])⟩
end ChevalleyLattice
end

-- Lib.Chevalley.RootSys.Coroot
section
open Matrix
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {ν q : Fin H.rank → ℤ} {i k : Fin n}
variable (H) in
def minuscule : Set (Fin H.rank → ℤ) := {ν | ∀ i, |H.degree ν i| ≤ 1}
theorem mem_minuscule_of_degree_le_one (le : ∀ i, H.degree ν i ≤ 1) : ν ∈ H.minuscule :=
  fun i ↦ by
    have h := le (H.oppositeRoot i)
    rw [degree_oppositeRoot] at h
    exact abs_le.2 ⟨by omega, le i⟩
theorem neg_mem_minuscule (hν : ν ∈ H.minuscule) : -ν ∈ H.minuscule := by
  simpa [minuscule] using hν
theorem apply_mem_minuscule (w : H.weylGroup) (hν : ν ∈ H.minuscule) :
    w ν ∈ H.minuscule :=
  fun i ↦ degree_apply w ν i ▸ hν _
variable (H) in
noncomputable def corootLattice : AddSubgroup (Fin H.rank → ℤ) := .closure (Set.range H.coroot)
theorem coroot_mem_corootLattice : H.coroot i ∈ H.corootLattice :=
  AddSubgroup.subset_closure ⟨i, rfl⟩
open Pointwise in
theorem eq_zero_of_mem_corootLattice_of_mem_minuscule (hq : q ∈ H.corootLattice)
    (minuscule : q ∈ H.minuscule) : q = 0 := by
  have symm : -Set.range H.coroot ⊆ Set.range H.coroot := fun _ ⟨i, eq⟩ ↦
    ⟨H.oppositeRoot i, by simp [coroot_oppositeRoot, eq]⟩
  rw [corootLattice, ← AddSubgroup.mem_toAddSubmonoid, AddSubgroup.closure_toAddSubmonoid,
    Set.union_eq_left.2 symm] at hq
  obtain ⟨s, coroots, rfl⟩ := AddSubmonoid.exists_multiset_of_mem_closure hq
  clear hq
  induction s using Multiset.strongInductionOn with | ih s ih => ?_
  by_contra ne
  obtain ⟨x, mem, acute⟩ : ∃ x ∈ s, 0 < H.form s.sum x := by
    by_contra! nonpos
    exact (H.form_self_pos ne).not_ge
      (by simpa [map_multiset_sum (H.form _)] using Multiset.sum_map_le_sum_map _ 0 nonpos)
  obtain ⟨i, rfl⟩ := coroots x mem
  have one : H.degree s.sum i = 1 :=
    (le_of_abs_le (minuscule i)).antisymm (form_coroot_pos_iff.1 (by rwa [form_comm]))
  have rest : H.reflection i s.sum = (s.erase (H.coroot i)).sum := by
    rw [reflection_apply, one, one_smul, ← Multiset.sum_erase mem, add_sub_cancel_left]
  have zero : H.reflection i s.sum = 0 := rest.trans <| ih _ (Multiset.erase_lt.2 mem)
    (fun x hx ↦ coroots x (Multiset.mem_of_mem_erase hx)) (rest ▸ apply_mem_minuscule _ minuscule)
  exact ne (by simpa using zero)
theorem apply_sub_mem_closure {T w} (hw : w ∈ H.reflectionGroup T) (ν : Fin H.rank → ℤ) :
    w ν - ν ∈ AddSubgroup.closure (H.coroot '' T) := by
  refine reflection_induction
    (P := fun u => u ν - ν ∈ AddSubgroup.closure (H.coroot '' T))
    hw (by simp) fun w _ i hi _ ih ↦ ?_
  have step : (H.reflection i * w) ν - ν = (w ν - ν) - H.degree (w ν) i • H.coroot i :=
    sub_right_comm ..
  rw [step]
  exact sub_mem ih (zsmul_mem (AddSubgroup.subset_closure (Set.mem_image_of_mem _ hi)) _)
theorem apply_sub_mem_corootLattice (w : H.weylGroup) (ν : Fin H.rank → ℤ) :
    w ν - ν ∈ H.corootLattice := by
  simpa using! apply_sub_mem_closure (mem_reflectionGroup_univ w) ν
theorem exists_mul_form_coroot_eq {M : ℕ} (large : 9 * n ≤ M) : ∃ r : Fin n → ℤ,
    (∀ k, r k ∈ Set.Icc (0 : ℤ) (2 * M.factorial)) ∧
      ∀ k τ, r k * H.form (H.coroot k) τ = M.factorial * H.degree τ k := by
  set N := M.factorial
  let c (k) := H.form (H.coroot k) (H.coroot k)
  refine ⟨fun k ↦ 2 * (N / c k), fun k ↦ ?_, fun k τ ↦ ?_⟩
  · simp [Int.ediv_nonneg, Int.ediv_le_self, c, form_self_nonneg]
  obtain zero | root := eq_or_ne (H.wt k) 0
  · simp [coroot_eq_zero zero, degree, zero]
  have pos : 0 < c k := form_coroot_pos root
  have le : c k ≤ 9 * n := by
    calc c k = ∑ i, H.degree (H.coroot k) i ^ 2 := by simp [c, form_apply, sq]
      _ ≤ ∑ _ : Fin n, 3 ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        grw [← sq_abs, H.abs_degree_coroot_le_three]
      _ = 9 * n := by simp [mul_comm]
  have divides : c k ∣ N := Int.dvd_natCast.2 (Nat.dvd_factorial (by omega) (by omega))
  calc _ = N / c k * c k * H.degree τ k := by linear_combination N / c k * two_mul_form_coroot k τ
    _ = N * H.degree τ k := by rw [Int.ediv_mul_cancel divides]
theorem exists_nsmul_eq_sum_coroot {M : ℕ} (large : 9 * n ≤ M) : ∃ r : Fin n → ℤ,
    (∀ k, |r k| ≤ 2 * M.factorial) ∧
      ∀ ν, M.factorial • ν = ∑ k, (H.degree ν k * r k) • H.coroot k := by
  obtain ⟨r, small, dual⟩ := H.exists_mul_form_coroot_eq large
  refine ⟨r, fun k ↦ (abs_of_nonneg (small k).1).trans_le (small k).2, fun ν ↦ ?_⟩
  refine H.eq_of_form_sub_self_nonpos (le_of_eq ?_)
  simp only [LinearMap.map_sub₂, LinearMap.map_sum₂, LinearMap.map_smul₂, smul_eq_mul, mul_assoc,
    dual, ← natCast_zsmul ν]
  simp [form_apply, Finset.mul_sum, mul_left_comm]
end ChevalleyLattice
end

-- Lib.Chevalley.Group.Levi
section
open Matrix
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {R : Type} [CommRing R] {i j : Fin n}
  {ν : Fin H.rank → ℤ} {g : GL (Fin n) R}
theorem wt_sub_wt_mem_perp {A} :
    H.wt i - H.wt j ∈ AddSubgroup.perp ν A ↔ H.degree ν i - H.degree ν j ∈ A := by
  simp [AddSubgroup.perp, degree]
theorem gradedAut_inf {Λ Λ'} : H.gradedAut R (Λ ⊓ Λ') = H.gradedAut R Λ ⊓ H.gradedAut R Λ' :=
  le_antisymm (le_inf (gradedAut_mono inf_le_left) (gradedAut_mono inf_le_right))
    fun _ ⟨hg, hg'⟩ ↦ ⟨hg.1, fun i j out ↦ (not_and_or.1 out).elim (hg.2 i j) (hg'.2 i j)⟩
theorem mem_gradedAut_perp_iff : g ∈ H.levi R ν ↔
    g ∈ H.autGroup R ∧ ∀ i j, g.1 i j ≠ 0 → H.degree ν i = H.degree ν j :=
  and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦
    not_imp_comm.trans (imp_congr_right fun _ ↦ wt_sub_wt_mem_perp.trans sub_eq_zero)
theorem Induces.mem_gradedAut_iff_apply_eq [Nontrivial R] {w} (hg : H.Induces g w) :
    g ∈ H.levi R ν ↔ w ν = ν := by
  constructor
  ·
    refine fun levi ↦ H.degree_injective (funext fun i ↦ ?_)
    obtain ⟨σ, perm⟩ := hg.exists_perm levi
    have same : H.degree ν i = H.degree ν (σ i) :=
      sub_eq_zero.1 (wt_sub_wt_mem_perp.1 (perm i).1)
    rw [(perm i).2, same]
  ·
    refine fun fixed ↦ mem_gradedAut_perp_iff.2 ⟨hg.mem, fun i j ne ↦ ?_⟩
    rw [← hg.degree_eq_of_apply_ne_zero ne ν, fixed]
theorem parabolic_inf_parabolic_neg :
    H.parabolic R ν ⊓ H.parabolic R (-ν) = H.levi R ν := by
  ext g
  change (g ∈ H.autGroup R ∧ H.MapsFiltration ν ν g) ∧
    g ∈ H.autGroup R ∧ H.MapsFiltration (-ν) (-ν) g ↔ _
  grind [mem_gradedAut_perp_iff, degree_neg, Ideal.mem_bot]
theorem levi_le_parabolic : H.levi R ν ≤ H.parabolic R ν :=
  parabolic_inf_parabolic_neg.ge.trans inf_le_left
theorem levi_le_parabolic_neg : H.levi R ν ≤ H.parabolic R (-ν) :=
  parabolic_inf_parabolic_neg.ge.trans inf_le_right
theorem commute_cocharacter_of_mem_gradedAut (levi : g ∈ H.levi R ν) (t : Rˣ) :
    Commute (H.cocharacter ν t) g := by
  ext i j
  rw [cocharacter_mul_apply, mul_cocharacter_apply]
  by_cases zero : g.1 i j = 0
  · simp [zero]
  · rw [(mem_gradedAut_perp_iff.1 levi).2 i j zero, mul_comm]
theorem mulVec_coweight_eq_iff_apply_eq_zero {K : Type} [Field K] [CharZero K] {g : GL (Fin n) K}
    {μ} (hg : g ∈ H.autGroup K) : g.1 *ᵥ H.coweight K ν = H.coweight K μ ↔
      ∀ i j, H.degree μ i ≠ H.degree ν j → g.1 i j = 0 := by
  simp [H.isLargeCharacteristic_of_charZero.mulVec_coweight_eq_iff hg, or_iff_not_imp_left]
theorem mem_levi_iff {K : Type} [Field K] [CharZero K] {g : GL (Fin n) K} :
    g ∈ H.levi K ν ↔ g ∈ H.autGroup K ∧ g.1 *ᵥ H.coweight K ν = H.coweight K ν :=
  mem_gradedAut_perp_iff.trans <| and_congr_right fun hg ↦ by
    simp only [mulVec_coweight_eq_iff_apply_eq_zero hg, not_imp_comm]
theorem Induces.mulVec_coweight {w} (hg : H.Induces g w) (hR : H.IsLargeCharacteristic R)
    (ν : Fin H.rank → ℤ) : g.1 *ᵥ H.coweight R ν = H.coweight R (w ν) := by
  refine (hR.mulVec_coweight_eq_iff hg.mem).2 fun i j ↦ ?_
  simpa [mul_comm] using (have eqStep1 := hg.mul_diagonal ν Int.cast; congr(($eqStep1) i j)).symm
theorem IsLargeCharacteristic.pow_dvd_of_minuscule (hR : H.IsLargeCharacteristic R) {μ}
    (hν : ν ∈ H.minuscule) (hμ : μ ∈ H.minuscule) {a : R} (hg : g ∈ H.autGroup R)
    (dvd : H.MapsFiltration ν μ g (.span {a})) (i j : Fin n) :
    a ^ (H.degree ν j - H.degree μ i).toNat ∣ g.1 i j := by
  simp only [MapsFiltration, Ideal.mem_span_singleton] at dvd
  obtain le | one | ⟨hi, hj⟩ : H.degree ν j - H.degree μ i ≤ 0 ∨ H.degree ν j - H.degree μ i = 1 ∨
      H.degree μ i = -1 ∧ H.degree ν j = 1 := by grind [hμ i, hν j]
  · simp [Int.toNat_of_nonpos le]
  · simpa [one] using dvd i j (by omega)
  let A := H.ad R (g.1 *ᵥ H.coweight R ν - H.coweight R μ)
  have commutator (k) : (A * g.1) i k = (H.degree ν k - H.degree μ i : ℤ) * g.1 i k := by
    simp [A, sub_mul, ← hg _, ad_coweight, mul_comm (g.1 i k)]
  have row (m : Fin n) : a ∣ A i m := by
    rw [← g.mul_inv_cancel_right A, Matrix.mul_apply]
    refine Finset.dvd_sum fun k _ ↦ .mul_right ?_ _
    rw [commutator]
    obtain least | lt : H.degree ν k = -1 ∨ H.degree μ i < H.degree ν k := by grind [hν k]
    · simp [least, hi]
    · exact (dvd i k lt).mul_left _
  have product : a * a ∣ (A * g.1) i j := by
    rw [Matrix.mul_apply]
    refine Finset.dvd_sum fun m _ ↦ ?_
    obtain lt | ge := lt_or_ge (H.degree μ m) (H.degree ν j)
    · exact mul_dvd_mul (row m) (dvd m j lt)
    · simp [show A i m = 0 from ad_apply_eq_zero_of_degree (ν := μ) fun k _ ↦ by grind [hμ k]]
  simpa [commutator, hi, hj, sq, one_add_one_eq_two, hR.isUnit_two.dvd_mul_left]
    using product
theorem IsLargeCharacteristic.weightSpace_zero_eq_span (hR : H.IsLargeCharacteristic R) :
    H.weightSpace R {0} = Submodule.span R (Set.range fun i ↦ H.coweight R (H.coroot i)) := by
  refine le_antisymm (weightSpace_le_of_single_mem fun i zero ↦ ?_) (Submodule.span_le.2 ?_)
  ·
    obtain ⟨a, rfl⟩ := (H.wt_eq_zero_iff i).1 zero
    obtain ⟨r, -, eq⟩ := H.exists_nsmul_eq_sum_coroot (M := H.characteristicBound)
      (by grind [characteristicBound])
    rw [← Submodule.smul_mem_iff_of_isUnit _ hR, Nat.cast_smul_eq_nsmul, single_ω, ← map_nsmul, eq]
    simp only [map_sum, map_zsmul]
    exact sum_mem fun k _ ↦ zsmul_mem (Submodule.subset_span (Set.mem_range_self k)) _
  · simp [Set.range_subset_iff, coweight_mem_weightSpace_zero]
variable {M : Submodule R (Fin n → R)}
theorem IsLargeCharacteristic.single_mem_of_wt_eq_add (hR : H.IsLargeCharacteristic R)
    (hM : M.IsSubalgebra) {k} (hi : H.wt i ≠ 0) (hj : H.wt j ≠ 0) (hk : H.wt k ≠ 0)
    (sum : H.wt i = H.wt j + H.wt k) (left : Pi.single j 1 ∈ M) (right : Pi.single k 1 ∈ M) :
    Pi.single i 1 ∈ M := by
  have bracket : ⁅(Pi.single j 1 : _ → R), Pi.single k 1⁆ = (H.c j i k : R) • Pi.single i 1 := by
    have weight := H.single_lie_single_mem R j k
    rw [← sum] at weight
    simpa [LieLattice.ad_single, ← ad_mulVec] using eq_smul_single_of_mem_weightSpace hi weight
  have ⟨pos, le⟩ := H.natAbs_c_mem j k i hj hk hi sum
  have unit : IsUnit (H.c j i k : R) :=
    hR.isUnit_intCast (Int.natAbs_pos.1 pos) (by grind [characteristicBound, i.pos])
  rw [← M.smul_mem_iff_of_isUnit unit, ← bracket]
  exact hM _ left _ right
theorem IsLargeCharacteristic.eq_top_of_simple_mem (hR : H.IsLargeCharacteristic R)
    (hM : M.IsSubalgebra) (simple : ∀ a,
      Pi.single (H.simpleRoot a) 1 ∈ M ∧ Pi.single (H.oppositeRoot (H.simpleRoot a)) 1 ∈ M) :
    M = ⊤ := by
  have root_mem {i} (root : H.wt i ≠ 0) : Pi.single i 1 ∈ M := by
    induction i using (measure fun i ↦ (H.degree 1 i).natAbs).wf.induction with | _ i lower
    obtain ⟨j, height, a, s, hs, sum⟩ := exists_wt_eq_simple_add root
    obtain ⟨base, root_s⟩ : Pi.single s 1 ∈ M ∧ H.wt s ≠ 0 := by
      obtain rfl | rfl := hs <;> simp [simple]
    obtain zero | root_j := eq_or_ne (H.wt j) 0
    · rwa [H.eq_of_wt_eq i s (by simp [sum, zero]) root]
    · exact hR.single_mem_of_wt_eq_add hM root root_s root_j sum base (lower j height.ge root_j)
  have cartan : H.weightSpace R {0} ≤ M := by
    rw [hR.weightSpace_zero_eq_span, Submodule.span_le, Set.range_subset_iff]
    intro k
    obtain zero | root := eq_or_ne (H.wt k) 0
    · simp [coroot_eq_zero zero]
    · exact single_lie_opposite R k ▸ hM _ (root_mem root) _ (root_mem (by simpa))
  refine (M.eq_top_iff_forall_basis_mem (Pi.basisFun R _)).2 fun i ↦ ?_
  rw [Pi.basisFun_apply]
  exact (ne_or_eq (H.wt i) 0).elim root_mem fun zero ↦ cartan (single_mem_weightSpace zero 1)
theorem IsLargeCharacteristic.mulVec_eq_self_of_mem_torus (hR : H.IsLargeCharacteristic R)
    {t : GL (Fin n) R} (ht : t ∈ H.torus R) {h : Fin n → R} (hh : h ∈ H.weightSpace R {0}) :
    t.1 *ᵥ h = h := by
  refine (hR.mulVec_eq_iff_of_mem_cartan ht.1 hh hh).2 fun i j ↦ ?_
  by_cases eq : H.wt i = H.wt j
  · simp [ad_eq_diagonal hh, eq]
  · simp [apply_eq_zero_of_mem_torus ht eq]
theorem IsLargeCharacteristic.mem_torus_iff (hR : H.IsLargeCharacteristic R) {t : GL (Fin n) R} :
    t ∈ H.torus R ↔ ∃ u, t = H.torusPoint u := by
  refine ⟨fun ht ↦ ?_, fun ⟨u, eq⟩ ↦ eq ▸ torusPoint_mem⟩
  have eigen {i} (root : H.wt i ≠ 0) : t.1 *ᵥ Pi.single i 1 = t.1 i i • Pi.single i 1 := by
    simpa using eq_smul_single_of_mem_weightSpace root (x := t.1.col i)
      fun _ ↦ apply_eq_zero_of_mem_torus ht
  have inverse {i} (root : H.wt i ≠ 0) : t.1 i i *
      t.1 (H.oppositeRoot i) (H.oppositeRoot i) = 1 := by
    set c := t.1 i i * t.1 (H.oppositeRoot i) (H.oppositeRoot i)
    let h := H.coweight R (H.coroot i)
    have fixed : c • h = h := by
      have image := ht.1.mulVec_lie (Pi.single i 1) (Pi.single (H.oppositeRoot i) 1)
      rwa [eigen root, eigen (by simpa), smul_lie, lie_smul, smul_smul, single_lie_opposite,
        hR.mulVec_eq_self_of_mem_torus ht (coweight_mem_weightSpace_zero _), eq_comm] at image
    have value : c * 2 = 2 := by
      simpa [h, ad_coweight, degree_coroot_self root] using congr(H.ad R $fixed i i)
    exact hR.isUnit_two.mul_eq_right.1 value
  let u (a) : Rˣ := .mkOfMulEqOne _ _ (inverse (i := H.simpleRoot a) (by simp))
  let M := t.1.toLin'.eqLocus (H.torusPoint u).1.toLin'
  have subalgebra : M.IsSubalgebra := fun x hx y hy ↦ by
    simpa [M, ht.1.mulVec_lie, torusPoint_mem.1.mulVec_lie] using congr(⁅$hx, $hy⁆)
  have top : M = ⊤ := hR.eq_top_of_simple_mem subalgebra fun a ↦ by
    simp [M, ↓eigen, val_torusPoint, u, Pi.single_apply, ← Pi.single_smul, Units.mkOfMulEqOne,
      -Units.coe_prod]
  exact ⟨u, Units.ext (toLin'.injective (LinearMap.eqLocus_eq_top.1 top))⟩
theorem IsLargeCharacteristic.commute_of_mem_torus (hR : H.IsLargeCharacteristic R)
    {s t : GL (Fin n) R} (hs : s ∈ H.torus R) (ht : t ∈ H.torus R) : Commute s t := by
  obtain ⟨u, rfl⟩ := hR.mem_torus_iff.1 hs
  obtain ⟨u', rfl⟩ := hR.mem_torus_iff.1 ht
  exact (Commute.all u u').map _
theorem IsLargeCharacteristic.exists_eq_diagonal_of_mem_torus (hR : H.IsLargeCharacteristic R)
    {t : GL (Fin n) R} (ht : t ∈ H.torus R) :
    ∃ d : Fin n → Rˣ, t.1 = diagonal fun i ↦ ↑(d i) :=
  (hR.mem_torus_iff.1 ht).elim fun u eq ↦ ⟨_, eq ▸ val_torusPoint u⟩
theorem IsLargeCharacteristic.exists_mem_autGroup_map_eq {A B : Type} [CommRing A] [CommRing B]
    (hA : H.IsLargeCharacteristic A)
    {f : A →+* B} (injective : Function.Injective f) {u : GL (Fin n) B} (hu : u ∈ H.autGroup B)
    (mem : ∀ i j, u.1 i j ∈ f.range) : ∃ g ∈ H.autGroup A, g.map f = u := by
  have lie : u • (H.table A).map f = (H.table A).map f := by
    rwa [LieLattice.map_table, LieLattice.smul_table_eq_iff]
  obtain ⟨g, rfl⟩ :=
    StructureConstants.exists_map_eq injective lie (by simpa using hA.isUnit_killing) mem
  exact ⟨g, .of_map hu injective, rfl⟩
end ChevalleyLattice
end

-- Lib.Chevalley.RootSys.CartanIntegers
section
open Matrix
namespace ChevalleyLattice
variable {n : ℕ} {H : ChevalleyLattice n} {i k : Fin n} {ν μ : Fin H.rank → ℤ}
theorem form_add_self (ν μ : Fin H.rank → ℤ) :
    H.form (ν + μ) (ν + μ) = H.form ν ν + 2 * H.form ν μ + H.form μ μ := by
  simp only [map_add, LinearMap.add_apply, H.form_comm μ ν]
  ring
theorem form_sub_self (ν μ : Fin H.rank → ℤ) :
    H.form (ν - μ) (ν - μ) = H.form ν ν - 2 * H.form ν μ + H.form μ μ := by
  simpa [sub_eq_add_neg] using H.form_add_self ν (-μ)
theorem form_sub_smul_coroot (ν) (a : ℤ) (i) : H.form (ν - a • H.coroot i) (ν - a • H.coroot i) =
    H.form ν ν - a * (H.degree ν i - a) * H.form (H.coroot i) (H.coroot i) := by
  simp only [form_sub_self ν, map_smul, LinearMap.smul_apply, smul_eq_mul, H.form_comm ν]
  linear_combination -a * H.two_mul_form_coroot i ν
theorem form_coroot_eq_zero_iff : H.form (H.coroot i) ν = 0 ↔ H.degree ν i = 0 := by
  have pos : 0 < H.form (H.coroot i) ν ↔ 0 < H.degree ν i := form_coroot_pos_iff
  have neg : H.form (H.coroot i) ν < 0 ↔ H.degree ν i < 0 := by
    simpa using form_coroot_pos_iff (i := i) (ν := -ν)
  omega
theorem degree_coroot_ne_zero_symm (ne : H.degree (H.coroot i) k ≠ 0) :
    H.degree (H.coroot k) i ≠ 0 := by
  rwa [Ne, ← form_coroot_eq_zero_iff, form_comm, form_coroot_eq_zero_iff]
theorem degree_coroot_le_one (ne : k ≠ i)
    (le : H.form (H.coroot i) (H.coroot i) ≤ H.form (H.coroot k) (H.coroot k)) :
    H.degree (H.coroot i) k ≤ 1 := by
  by_contra! large
  have root : H.wt k ≠ 0 := wt_ne_zero_of_degree_ne_zero (one_pos.trans large).ne'
  have pos : 0 < H.form (H.coroot k) (H.coroot k) := form_coroot_pos root
  have same : H.coroot k = H.coroot i := H.eq_of_form_sub_self_nonpos <| by
    rw [form_sub_self, two_mul_form_coroot]
    nlinarith [mul_le_mul_of_nonneg_left large.le pos.le]
  have degree_eq (ν) : H.degree ν k = H.degree ν i := mul_left_cancel₀ pos.ne' <| by
    rw [← two_mul_form_coroot, same, two_mul_form_coroot]
  exact ne (H.eq_of_wt_eq k i (dotProduct_eq _ _ degree_eq) root)
theorem mul_wt_nonneg (i a b) : 0 ≤ H.wt i a * H.wt i b :=
  mul_nonneg_iff.2 ((H.nonneg_or_nonpos i).imp (fun le ↦ ⟨le a, le b⟩) fun le ↦ ⟨le a, le b⟩)
theorem coroot_simpleRoot_nonpos {a b} (ne : a ≠ b) : H.coroot (H.simpleRoot a) b ≤ 0 := by
  by_contra! acute
  obtain ⟨k, sum⟩ :=
    H.exists_wt_eq_add_of_degree_coroot_pos (i := H.simpleRoot a) (k := H.simpleRoot b) (by simpa)
  simpa [← sub_eq_of_eq_add' sum, ne, ne.symm] using H.mul_wt_nonneg k a b
theorem exists_mul_dotProduct_coroot_pos {β : Fin H.rank → ℤ} (ne : β ≠ 0) :
    ∃ a, 0 < β a * β ⬝ᵥ H.coroot (H.simpleRoot a) := by
  by_contra! obtuse
  obtain ⟨r, small, dual⟩ := H.exists_mul_form_coroot_eq le_rfl
  have pos := (9 * n).factorial_pos
  let t := ∑ a, (β a * r (H.simpleRoot a)) • H.coroot (H.simpleRoot a)
  replace dual (ν) : H.form t ν = (9 * n).factorial * β ⬝ᵥ ν := by
    simp [t, mul_assoc, dual, dotProduct, Finset.mul_sum, mul_left_comm (β _), -zsmul_eq_mul]
  have t_ne : t ≠ 0 := fun zero ↦ ne (by simpa [zero, pos.ne'] using dual β)
  have nonpos : β ⬝ᵥ t ≤ 0 := by
    simp only [t, dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_right_comm _ (r _)]
    exact Finset.sum_nonpos fun a _ ↦ mul_nonpos_of_nonpos_of_nonneg (obtuse a) (small _).1
  nlinarith [dual t, H.form_self_pos t_ne]
theorem det_cartanMatrix_ne_zero : (of fun a b ↦ H.coroot (H.simpleRoot b) a).det ≠ 0 := by
  intro zero
  obtain ⟨β, ne, relation⟩ := exists_vecMul_eq_zero_iff.2 zero
  obtain ⟨a, pos⟩ := H.exists_mul_dotProduct_coroot_pos ne
  exact right_ne_zero_of_mul pos.ne' (congrFun relation a)
theorem smul_oppositeRoot (w : H.weylGroup) (i : Fin n) :
    w • H.oppositeRoot i = H.oppositeRoot (w • i) :=
  smul_eq_iff.2 ⟨by simp, fun zero ↦ by rw [smul_of_wt_eq_zero w (by simpa using zero)]⟩
theorem degree_reflection_smul (i k : Fin n) (ν : Fin H.rank → ℤ) :
    H.degree ν (H.reflection i • k) = H.degree ν k - H.degree (H.coroot i) k * H.degree ν i := by
  rw [← degree_reflection, degree_apply, reflection_inv]
@[simp] theorem coroot_smul (w : H.weylGroup) (i : Fin n) :
    H.coroot (w • i) = w (H.coroot i) := by
  by_cases root : H.wt i = 0
  · simp [coroot_eq_zero, root]
  set x := H.coroot (w • i)
  set y := w (H.coroot i)
  have dual : ∀ ν, 2 * H.form y ν = H.form y y * H.degree ν (w • i) :=
    w.1.surjective.forall.2 fun ν ↦ by simp [y, form_map_map, two_mul_form_coroot]
  have left : H.form x y = H.form x x := by
    simpa [y, degree_coroot_self root, mul_comm] using H.two_mul_form_coroot (w • i) y
  have right : H.form y x = H.form y y := by
    simpa [x, degree_coroot_self, root, mul_comm] using dual x
  exact H.eq_of_form_sub_self_nonpos (by simp [left, right])
theorem abs_degree_sub_degree_coroot_le_one (hν : ν ∈ H.minuscule) (one : H.degree ν i = 1)
    (k : Fin n) :
    |H.degree ν k - H.degree (H.coroot i) k| ≤ 1 := by
  simpa only [degree_reflection, one, mul_one] using apply_mem_minuscule (H.reflection i) hν k
end ChevalleyLattice
end
