import Mathlib
import Conjectures.LonelyRunner.EqualResidueSafeMeasure
import Conjectures.LonelyRunner.TwentyRunnersEightDivisibleReducedPrimeThreshold

open MeasureTheory Matrix
open scoped BigOperators

namespace RunnerPrimeCorank

noncomputable section

private def gap (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

/- Determinant and Gram estimates adapted from LargePrimeCommonShiftMeasure.Part4.
   The twenty-runner branches use EqualResidueSafeMeasure and
   TwentyRunnersEightDivisibleReducedPrimeThreshold. -/

private def cofactor {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) S) (j : Fin (n + 1)) : S :=
  (-1 : S) ^ j.val * (A.submatrix id j.succAbove).det

private def consRow {S : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) S) (v : Fin m → S) :
    Matrix (Fin (n + 1)) (Fin m) S :=
  Matrix.of (Fin.cons v (fun i j => A i j))

private theorem consRow_zero {S : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) S) (v : Fin m → S) (j : Fin m) :
    consRow A v 0 j = v j := rfl

private theorem consRow_succ {S : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) S) (v : Fin m → S) (i : Fin n)
    (j : Fin m) :
    consRow A v i.succ j = A i j := rfl

private theorem det_consRow {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) S) (v : Fin (n + 1) → S) :
    (consRow A v).det =
      ∑ j, v j * cofactor A j := by
  rw [Matrix.det_succ_row_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hsub : (consRow A v).submatrix Fin.succ j.succAbove =
      A.submatrix id j.succAbove := rfl
  rw [consRow_zero, hsub, cofactor, mul_comm ((-1 : S) ^ j.val) (v j), mul_assoc]

private theorem cofactor_kernel {S : Type*} [CommRing S] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) S) (i : Fin n) :
    ∑ j, A i j * cofactor A j = 0 := by
  rw [← det_consRow]
  exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by funext j; rfl)


private theorem map_cofactor {S T : Type*} [CommRing S] [CommRing T] {n : ℕ}
    (f : S →+* T) (A : Matrix (Fin n) (Fin (n + 1)) S) (j : Fin (n + 1)) :
    f (cofactor A j) = cofactor (A.map f) j := by
  rw [cofactor, cofactor, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

private theorem cofactorUnit {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin (n + 1)) K) (u : Fin (n + 1) → K)
    (k₀ : Fin (n + 1)) (hA : LinearIndependent K (fun i j => A i j)) (hu : u k₀ ≠ 0)
    (hAu : ∀ i, ∑ j, A i j * u j = 0) :
    cofactor A k₀ ≠ 0 ∧ ∃ U : K, U ≠ 0 ∧ ∀ j, u j = cofactor A j * U := by
  classical
  let e : Fin (n + 1) → K := Pi.single k₀ 1
  let L : (Fin (n + 1) → K) →ₗ[K] K :=
    ∑ j : Fin (n + 1), u j • LinearMap.proj j
  have hL (v : Fin (n + 1) → K) : L v = ∑ j, v j * u j := by
    simp [L, mul_comm]
  have hsingle (v : Fin (n + 1) → K) : (∑ j, e j * v j) = v k₀ := by
    rw [Finset.sum_eq_single k₀]
    · simp [e]
    · intro j _ hj
      simp [e, Pi.single_eq_of_ne hj]
    · simp
  have hLe : L e = u k₀ := (hL e).trans (hsingle u)
  have hspan : Submodule.span K (Set.range (fun i j => A i j)) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact LinearMap.mem_ker.mpr ((hL _).trans (hAu i))
  have he : e ∉ Submodule.span K (Set.range (fun i j => A i j)) := by
    intro hm
    have hh := LinearMap.mem_ker.mp (hspan hm)
    exact hu (hLe.symm.trans hh)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := consRow A e
  have hM : IsUnit M := Matrix.linearIndependent_row_iff_isUnit.mp (hA.finCons he)
  have hdet : M.det = cofactor A k₀ := by
    dsimp only [M]
    exact (det_consRow A e).trans (hsingle (cofactor A))
  have hd : cofactor A k₀ ≠ 0 := hdet ▸ ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero
  let U := u k₀ / cofactor A k₀
  refine ⟨hd, U, div_ne_zero hu hd, ?_⟩
  have hvec : M *ᵥ u = M *ᵥ (fun j => cofactor A j * U) := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [M, Matrix.mulVec, dotProduct, consRow_zero, hsingle]
      exact (mul_div_cancel₀ (u k₀) hd).symm
    · simp only [M, Matrix.mulVec, dotProduct, consRow_succ, hAu]
      simp_rw [← mul_assoc, ← Finset.sum_mul, cofactor_kernel, zero_mul]
  exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hM hvec)

private theorem cofactorGram {n : ℕ} (A : Matrix (Fin n) (Fin (n + 1)) ℤ)
    (h : cofactor A 0 ≠ 0) :
    (∑ j, (cofactor A j)^2) = (A * Aᵀ).det := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := consRow A (cofactor A)
  let d := ∑ j, (cofactor A j)^2
  have hdpos : 0 < d := by
    have hle : (cofactor A 0)^2 ≤ d :=
      Finset.single_le_sum (f := fun j => (cofactor A j)^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ 0)
    exact (sq_pos_of_ne_zero h).trans_le hle
  have hdet : B.det = d := by
    dsimp only [B]
    rw [det_consRow]
    simp [d, pow_two]
  have h00 : (B * Bᵀ) 0 0 = d := by
    simp [d, B, Matrix.mul_apply, consRow_zero, pow_two]
  have h0 (j : Fin n) : (B * Bᵀ) 0 j.succ = 0 := by
    simp [B, Matrix.mul_apply, consRow_zero, consRow_succ, mul_comm (cofactor A _), cofactor_kernel]
  have hm : (B * Bᵀ).submatrix Fin.succ (Fin.succAbove 0) = A * Aᵀ := by
    ext i j
    simp [B, Matrix.mul_apply, consRow_succ]
  have hblock : (B * Bᵀ).det = d * (A * Aᵀ).det := by
    rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
    · rw [h00, hm]
      simp
    · intro j _ hj
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
      simp [h0]
    · simp
  have hsq : d * d = d * (A * Aᵀ).det := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, hdet] using hblock
  exact mul_left_cancel₀ hdpos.ne' hsq


open scoped ComplexOrder
open Complex Finset

/- Adapted from the Gram determinant estimates in the GRH toolkit. -/
section
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem one_le_re_of_mem_roots_charpoly_inv_mul {Θ H : Matrix n n ℂ} (hH : H.PosDef)
    (h_sub : (Θ + Θᴴ - H).PosSemidef) {l : ℂ} (hl : l ∈ (H⁻¹ * (Θ + Θ)).charpoly.roots) :
    1 ≤ l.re := by
  -- For an eigenvector `v`, `l.re * vᴴ H v = vᴴ (Θ + Θᴴ) v ≥ vᴴ H v > 0`.
  obtain ⟨v, hv_ne, hv⟩ : ∃ v : n → ℂ, v ≠ 0 ∧ l • v = (H⁻¹ * (Θ + Θ)) *ᵥ v := by
    simpa [eval_charpoly, ← exists_mulVec_eq_zero_iff, sub_mulVec, sub_eq_zero] using
      Polynomial.isRoot_of_mem_roots hl
  have h_eigen : l • H *ᵥ v = Θ *ᵥ v + Θ *ᵥ v := by
    simp [← mulVec_smul, hv, ← add_mulVec, hH.det_pos.ne']
  obtain ⟨h_pos, h_im⟩ : 0 < (star v ⬝ᵥ H *ᵥ v).re ∧ 0 = (star v ⬝ᵥ H *ᵥ v).im :=
    Complex.pos_iff.1 (hH.dotProduct_mulVec_pos hv_ne)
  have h_re : l.re * (star v ⬝ᵥ H *ᵥ v).re = 2 * (star v ⬝ᵥ Θ *ᵥ v).re := by
    simpa [← h_im, two_mul] using congrArg (fun w : n → ℂ ↦ (star v ⬝ᵥ w).re) h_eigen
  have h_le : (star v ⬝ᵥ H *ᵥ v).re ≤ 2 * (star v ⬝ᵥ Θ *ᵥ v).re := by
    simpa [add_mulVec, sub_mulVec, mulVec_conjTranspose, dotProduct_star, ← dotProduct_mulVec,
      two_mul] using h_sub.re_dotProduct_nonneg v
  exact le_of_mul_le_mul_right (by rwa [one_mul, h_re]) h_pos

/-- Ostrowski–Taussky inequality: if `H` and `Θ + Θᴴ - H` are positive semidefinite complex matrices
indexed by `n`, then `|det H| ≤ 2 ^ Fintype.card n |det Θ|`. -/
private theorem ostrowski_taussky {Θ H : Matrix n n ℂ} (hH : H.PosSemidef)
    (h_sub : (Θ + Θᴴ - H).PosSemidef) : ‖H.det‖ ≤ 2 ^ Fintype.card n * ‖Θ.det‖ := by
  by_cases h_det : H.det = 0
  · simp [h_det]
  set M : Matrix n n ℂ := H⁻¹ * (Θ + Θ)
  have h_root (l : ℂ) (hl : l ∈ M.charpoly.roots) : 1 ≤ ‖l‖ :=
    (one_le_re_of_mem_roots_charpoly_inv_mul (hH.posDef_iff_det_ne_zero.2 h_det) h_sub hl).trans
      l.re_le_norm
  -- The determinant of `M` is the product of its eigenvalues.
  have h_prod : 1 ≤ ‖M.det‖ := by
    rw [det_eq_prod_roots_charpoly]
    exact Multiset.prod_induction (1 ≤ ‖·‖) _
      (fun a b ha hb ↦ by simpa using one_le_mul_of_one_le_of_one_le ha hb) norm_one.ge h_root
  have h_norm : ‖M.det‖ = 2 ^ Fintype.card n * ‖Θ.det‖ / ‖H.det‖ := by simp [M, ← two_smul ℂ, field]
  rwa [h_norm, one_le_div (norm_pos_iff.2 h_det)] at h_prod

end

-- Fischer's inequality, using the Ostrowski–Taussky estimate on the block
-- upper triangular matrix whose Hermitian part equals the given matrix.
private theorem fischer {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {z : Matrix (m ⊕ n) (m ⊕ n) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ‖z.toBlocks₁₁.det‖ * ‖z.toBlocks₂₂.det‖ := by
  let Θ := fromBlocks z.toBlocks₁₁ (z.toBlocks₁₂ + z.toBlocks₁₂) 0 z.toBlocks₂₂
  have hΘ_add : Θ + Θᴴ = z + z := by
    ext (i | i) (j | j) <;> simp [Θ, hz.1.apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₂]
  have hb : ‖(z + z).det‖ ≤ 2 ^ Fintype.card (m ⊕ n) * ‖Θ.det‖ :=
    ostrowski_taussky (hz.add hz) (by simp [hΘ_add, PosSemidef.zero])
  simpa [← two_smul ℂ z, Θ] using hb

private theorem gramHadamard {k : ℕ} {z : Matrix (Fin k) (Fin k) ℂ} (hz : z.PosSemidef) :
    ‖z.det‖ ≤ ∏ i : Fin k, ‖z i i‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    let z' : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) ℂ :=
      z.submatrix finSumFinEquiv finSumFinEquiv
    have h_last : z'.toBlocks₂₂.det = z (Fin.last k) (Fin.last k) := det_unique _
    calc
      ‖z.det‖ = ‖z'.det‖ := by rw [det_submatrix_equiv_self]
      _ ≤ ‖z'.toBlocks₁₁.det‖ * ‖z'.toBlocks₂₂.det‖ := fischer (hz.submatrix _)
      _ ≤ (∏ i : Fin k, ‖z i.castSucc i.castSucc‖) * ‖z (Fin.last k) (Fin.last k)‖ := by
        rw [h_last]
        gcongr
        exact ih (hz.submatrix Fin.castSucc)
      _ = ∏ i : Fin (k + 1), ‖z i i‖ := (Fin.prod_univ_castSucc fun i ↦ ‖z i i‖).symm

private theorem gramIntBound {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    (A * Aᵀ).det ≤ ∏ i, ∑ j, (A i j)^2 := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  let B := A.map f
  have hG : (A * Aᵀ).map f = B * Bᴴ := by
    rw [Matrix.map_mul]
    congr 1
  have h := gramHadamard (Matrix.posSemidef_self_mul_conjTranspose B)
  have hdet : (B * Bᴴ).det = ((A * Aᵀ).det : ℂ) := by
    rw [← hG]
    exact (f.map_det (A * Aᵀ)).symm
  have hdiag (i : Fin m) : (B * Bᴴ) i i = ((∑ j, (A i j)^2 : ℤ) : ℂ) := by
    simp [B, f, Matrix.mul_apply, pow_two]
  rw [hdet] at h
  simp_rw [hdiag, Complex.norm_intCast] at h
  have hdiagabs (i : Fin m) :
      |((∑ j, (A i j)^2 : ℤ) : ℝ)| = ((∑ j, (A i j)^2 : ℤ) : ℝ) := by
    exact abs_of_nonneg (by exact_mod_cast Finset.sum_nonneg fun j _ => sq_nonneg (A i j))
  simp_rw [hdiagabs] at h
  exact_mod_cast (le_abs_self ((A * Aᵀ).det : ℝ)).trans h



private theorem rowBound {m H : ℕ} (r : Fin m → ℤ)
    (hs : (Finset.univ.filter (fun j => r j ≠ 0)).card ≤ 3)
    (hH : ∀ j, (r j).natAbs ≤ H) :
    ∑ j, (r j)^2 ≤ 3 * (H : ℤ)^2 := by
  classical
  have hNat : (∑ j, (r j).natAbs^2) ≤ 3 * H^2 := by
    have hf : (∑ j ∈ Finset.univ.filter (fun j => r j ≠ 0), (r j).natAbs^2) =
        ∑ j, (r j).natAbs^2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : r j = 0 <;> simp [hj]
    rw [← hf]
    calc
      _ ≤ ∑ _ ∈ Finset.univ.filter (fun j => r j ≠ 0), H^2 :=
        Finset.sum_le_sum fun j _ => Nat.pow_le_pow_left (hH j) _
      _ ≤ _ := by simpa using Nat.mul_le_mul_right (H^2) hs
  have ht : ((∑ j, (r j).natAbs^2 : ℕ) : ℤ) ≤ (3 * H^2 : ℕ) := by exact_mod_cast hNat
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Int.natAbs_pow_two] at ht
  exact ht

private def shortRelations {m p : ℕ} (H : ℕ) (r : Fin m → ZMod p) :
    Set (Fin m → ZMod p) :=
  {y | ∃ h : Fin m → ℤ,
    (Finset.univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
    (∀ j, (h j).natAbs ≤ H) ∧
    (∑ j, (h j : ZMod p) * r j) = 0 ∧
    ∀ j, y j = (h j : ZMod p)}

private theorem shortUnit {n p H : ℕ} [Fact p.Prime] (r : Fin (n + 1) → ZMod p)
    (hr : ∀ j, r j ≠ 0)
    (hdim : Module.finrank (ZMod p) (Submodule.span (ZMod p) (shortRelations H r)) = n) :
    ∃ (U : ZMod p) (d : Fin (n + 1) → ℤ), U ≠ 0 ∧
      (∀ j, d j ≠ 0 ∧ r j = (d j : ZMod p) * U) ∧
      (∑ j, (d j) ^ 2) ≤ (3 * (H : ℤ) ^ 2) ^ n := by
  classical
  let K := ZMod p
  obtain ⟨S, hS, hspan, hli⟩ := exists_linearIndependent K (shortRelations H r)
  let : Fintype S := S.toFinite.fintype
  have hcard : Fintype.card S = n := by
    have hb := Module.finrank_eq_card_basis (Module.Basis.span hli)
    rw [Subtype.range_val, hspan, hdim] at hb
    exact hb.symm
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq hcard).symm
  have hdata (i : Fin n) : ∃ h : Fin (n + 1) → ℤ,
      (Finset.univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
      (∀ j, (h j).natAbs ≤ H) ∧
      (∑ j, (h j : ZMod p) * r j) = 0 ∧
      ∀ j, (e i).val j = (h j : ZMod p) := hS (e i).property
  choose a ha hH horth hrepr using hdata
  let A : Matrix (Fin n) (Fin (n + 1)) ℤ := Matrix.of a
  let f : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  have hA : LinearIndependent K (fun i j => A.map f i j) := by
    have he : (fun i j => A.map f i j) = (fun i => (e i).val) := by
      funext i j
      exact (hrepr i j).symm
    rw [he]
    exact hli.comp (fun i => e i) e.injective
  obtain ⟨hd, U, hU, hUeq⟩ := cofactorUnit (A.map f) r 0 hA (hr 0) horth
  let d := cofactor A
  have hd0 : d 0 ≠ 0 := by
    intro he
    exact hd (by rw [← map_cofactor, ← show d 0 = cofactor A 0 from rfl, he, map_zero])
  refine ⟨U, d, hU, ?_, ?_⟩
  · intro j
    have hrep : r j = (d j : ZMod p) * U := by
      change r j = f (cofactor A j) * U
      rw [map_cofactor]
      exact hUeq j
    refine ⟨?_, hrep⟩
    intro he
    exact hr j (by simpa [he] using hrep)
  · calc
      (∑ j, (d j) ^ 2) = (A * Aᵀ).det := cofactorGram A hd0
      _ ≤ ∏ i, ∑ j, (A i j)^2 := gramIntBound A
      _ ≤ ∏ _ : Fin n, 3 * (H : ℤ)^2 := by
        exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (A i j))
          fun i _ => rowBound (a i) (ha i) (hH i)
      _ = _ := by simp

private theorem equalResidueTime (p : ℕ) (hp : p.Prime) (hp400 : 400 < p)
    (v : Fin 19 → ℕ) (hv : ∀ i, 0 < v i)
    (hcard : (Finset.univ.filter (fun i => p ∣ v i)).card = 8)
    (u : ZMod p) (hu : u ≠ 0)
    (hsign : ∀ i, ¬ p ∣ v i → (v i : ZMod p) = u ∨ (v i : ZMod p) = -u) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (20 : ℝ) ≤ gap ((v i : ℝ) * t) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let S₀ : Finset (Fin 19) := Finset.univ.filter (fun i => p ∣ v i)
  let S₁ : Finset (Fin 19) := Finset.univ.filter (fun i => ¬ p ∣ v i)
  have hS₀ : S₀.card = 8 := hcard
  have hS₁ : S₁.card = 11 := by
    have h := (Finset.univ : Finset (Fin 19)).card_filter_add_card_filter_not
      (fun i => p ∣ v i)
    change S₀.card + S₁.card = _ at h
    norm_num [hS₀] at h
    omega
  let e₀ : Fin 8 ≃ ↥S₀ := (Fintype.equivFinOfCardEq (by simp [hS₀])).symm
  let e₁ : Fin 11 ≃ ↥S₁ := (Fintype.equivFinOfCardEq (by simp [hS₁])).symm
  let a : Fin 8 → ℤ := fun i => (v (e₀ i).val / p : ℕ)
  let b : Fin 11 → ℤ := fun i => v (e₁ i).val
  have hmul (i : Fin 8) : p * (v (e₀ i).val / p) = v (e₀ i).val :=
    Nat.mul_div_cancel' (Finset.mem_filter.mp (e₀ i).property).2
  have ha (i : Fin 8) : a i ≠ 0 := by
    intro hz
    change ((v (e₀ i).val / p : ℕ) : ℤ) = 0 at hz
    have h0 : v (e₀ i).val / p = 0 := by exact_mod_cast hz
    have ht := hmul i
    simp only [h0, mul_zero] at ht
    exact (hv (e₀ i).val).ne' ht.symm
  have hb (i : Fin 11) : b i ≠ 0 := by
    change ((v (e₁ i).val : ℕ) : ℤ) ≠ 0
    exact_mod_cast (hv (e₁ i).val).ne'
  have hull : u.val ≠ 0 := by
    intro h
    have he := ZMod.natCast_zmod_val u
    rw [h, Nat.cast_zero] at he
    exact hu he.symm
  have hcop : p.Coprime u.val := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hull) (ZMod.val_lt u))
  have hD : 20 ^ 2 ≤ p / Nat.gcd p (u.val : ℤ).natAbs := by
    rw [Int.natAbs_natCast, hcop.gcd_eq_one, Nat.div_one]
    omega
  have hh (i : Fin 11) :
      (p : ℤ) ∣ b i - (u.val : ℤ) ∨ (p : ℤ) ∣ b i + (u.val : ℤ) := by
    have hi := hsign (e₁ i).val (Finset.mem_filter.mp (e₁ i).property).2
    rcases hi with h | h
    · left
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      dsimp [b]
      simp [Int.cast_sub, ZMod.natCast_zmod_val, h]
    · right
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      dsimp [b]
      simp [Int.cast_add, ZMod.natCast_zmod_val, h]
  have h := Conjectures.LonelyRunner.EqualResidueSafeMeasure 20 p (u.val : ℤ)
    (by omega) hp.two_le hD a b ha hb hh
  have hη : (0 : ℝ) <
      (if 20 % 2 = 0 then 2 * ((20 : ℝ) - 6) / ((20 : ℝ)^2 * ((20 : ℝ) + 2))
        else (5 * (20 : ℝ) + 1) / ((20 : ℝ)^2 * ((20 : ℝ) + 1))) / (2 * (20 : ℝ)^2) := by
    norm_num
  obtain ⟨t, ht⟩ := nonempty_of_measureReal_ne_zero (hη.trans_le (h.1.trans h.2)).ne'
  change (0 < t ∧ t < 1) ∧
    (∀ j, 1 / (20 : ℝ) < gap ((p : ℝ) * (a j : ℝ) * t)) ∧
    (∀ j, 1 / (20 : ℝ) < gap ((b j : ℝ) * t)) at ht
  refine ⟨t, ht.1.1, ?_⟩
  intro i
  by_cases hi : p ∣ v i
  · let j := e₀.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hej : (e₀ j).val = i := by simp [j]
    have hj : (p : ℝ) * (a j : ℝ) = (v i : ℝ) := by
      have hh₀ := hmul j
      change (p : ℝ) * (((v (e₀ j).val / p : ℕ) : ℤ) : ℝ) = (v i : ℝ)
      rw [Int.cast_natCast, ← hej]
      exact_mod_cast hh₀
    have hsafe := ht.2.1 j
    rw [hj] at hsafe
    exact hsafe.le
  · let j := e₁.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hej : (e₁ j).val = i := by simp [j]
    have hsafe := ht.2.2 j
    simp only [b, Int.cast_natCast, hej] at hsafe
    exact hsafe.le

end

end RunnerPrimeCorank

open RunnerPrimeCorank in
theorem Conjectures.LonelyRunner.PrimeBlockCorankOneUnitCofactorAndTwentyPeel : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  exact
    (∀ (m p H : ℕ) (hp : p.Prime), 2 ≤ m → 1 ≤ H → H < p →
      haveI : Fact p.Prime := ⟨hp⟩
      let W : (Fin m → ZMod p) → Submodule (ZMod p) (Fin m → ZMod p) := fun r =>
        Submodule.span (ZMod p) {y : Fin m → ZMod p | ∃ h : Fin m → ℤ,
          (Finset.univ.filter (fun j => h j ≠ 0)).card ≤ 3 ∧
          (∀ j, (h j).natAbs ≤ H) ∧
          (∑ j, (h j : ZMod p) * r j) = 0 ∧
          ∀ j, y j = (h j : ZMod p)}
      ∀ r : Fin m → ZMod p, (∀ j, r j ≠ 0) →
        Module.finrank (ZMod p) (W r) = m - 1 →
        ∃ (U : ZMod p) (d : Fin m → ℤ), U ≠ 0 ∧
          (∀ j, d j ≠ 0 ∧ r j = (d j : ZMod p) * U) ∧
          (∑ j : Fin m, (d j) ^ 2) ≤ (3 * (H : ℤ) ^ 2) ^ (m - 1)) ∧
    (∀ (p : ℕ) (hp : p.Prime), 400 < p →
      haveI : Fact p.Prime := ⟨hp⟩
      ∀ v : Fin 19 → ℕ, Function.Injective v → (∀ i, 0 < v i) →
        (Finset.univ.filter (fun i => p ∣ v i)).card = 8 →
        (2390413893210433 ≤ p ∨
          ∃ u : ZMod p, u ≠ 0 ∧ ∀ i, ¬ p ∣ v i →
            ((v i : ZMod p) = u ∨ (v i : ZMod p) = -u)) →
        ∃ t : ℝ, 0 < t ∧ ∀ i, 1 / (20 : ℝ) ≤ ρ ((v i : ℝ) * t))) := by
  classical
  intro ρ
  constructor
  · intro m p H hp hm hH hpH W r hr hdim
    have : Fact p.Prime := ⟨hp⟩
    cases m with
    | zero => omega
    | succ n =>
      exact shortUnit r hr hdim
  · intro p hp hp400 v hv hpos hcard hsplit
    rcases hsplit with hbig | ⟨u, hu, hsign⟩
    · have ht := Conjectures.LonelyRunner.TwentyRunnersEightDivisibleReducedPrimeThreshold
        p hp hbig v hv hpos hcard
      have hP : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hpos' : (0 : ℝ) < 1 / (100 * (p : ℝ)) := by positivity
      obtain ⟨t, ht⟩ := nonempty_of_measureReal_ne_zero (hpos'.trans_le ht).ne'
      exact ⟨t, ht.1.1, fun i => (ht.2 i).le⟩
    · exact equalResidueTime p hp hp400 v hpos hcard u hu hsign

