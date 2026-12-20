import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.BaseRingAndMonic
import Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112.InterpolationWeights

/-!
# Interpolation Polynomials `P_H` in Characteristic Two

Original formalization of the Vandermonde binomial determinant identity, the
block-lower-triangular linear equation over the discrete valuation ring `A`,
the univariate-to-homogeneous divisibility criterion, and the construction of
the cyclically invariant interpolation polynomials `P_H` in `A[x, y, z]`.

Mathematical source (CC BY 4.0):
Section 4 (`Interpolation polynomials`: `prop:system`, `lem:divisibility`,
and `prop:PH`) of *Weakly F-regular local domains that are not strongly
F-regular* by Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra,
and Tomoya Kobayashi (December 2026), specialized to characteristic `p = 2`.
-/

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-! ## Part 1: Vandermonde Binomial Determinant Lemma -/

/-- Shifted binomial matrix with `(h, k)` entry `Nat.choose (k₀ + k) h`. -/
def binomMat (R : Type*) [CommRing R] (k₀ d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  fun h k => (Nat.choose (k₀ + k.1) h.1 : R)

/-- Lower-triangular Vandermonde factor with `(h, r)` entry `Nat.choose k₀ (h - r)`. -/
private def binomLower (R : Type*) [CommRing R] (k₀ d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  fun h r => if r.1 ≤ h.1 then (Nat.choose k₀ (h.1 - r.1) : R) else 0

/-- Upper-triangular Vandermonde factor with `(r, k)` entry `Nat.choose k r`. -/
private def binomUpper (R : Type*) [CommRing R] (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  fun r k => (Nat.choose k.1 r.1 : R)

private theorem binomLower_isLowerTriangular (R : Type*) [CommRing R] (k₀ d : ℕ) :
    (binomLower R k₀ d).IsLowerTriangular := by
  intro i j hij
  have hlt : i.1 < j.1 := hij
  have hnot : ¬ j.1 ≤ i.1 := by omega
  simp [binomLower, hnot]

private theorem binomUpper_isUpperTriangular (R : Type*) [CommRing R] (d : ℕ) :
    (binomUpper R d).IsUpperTriangular := by
  intro i j hij
  have hlt : j.1 < i.1 := hij
  simp [binomUpper, Nat.choose_eq_zero_of_lt hlt]

private theorem binomMat_eq_mul (R : Type*) [CommRing R] (k₀ d : ℕ) :
    binomMat R k₀ d = binomLower R k₀ d * binomUpper R d := by
  ext h k
  rw [Matrix.mul_apply]
  unfold binomMat binomLower binomUpper
  have hfilter :
      ∑ r : Fin (d + 1),
          (if r.1 ≤ h.1 then (Nat.choose k₀ (h.1 - r.1) : R) else 0) * (Nat.choose k.1 r.1 : R) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 1) => r.1 ≤ h.1),
          (Nat.choose k₀ (h.1 - r.1) : R) * (Nat.choose k.1 r.1 : R) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hfilter]
  have hnat :
      ∑ r ∈ Finset.univ.filter (fun r : Fin (d + 1) => r.1 ≤ h.1),
          Nat.choose k₀ (h.1 - r.1) * Nat.choose k.1 r.1 =
        Nat.choose (k₀ + k.1) h.1 := by
    rw [Nat.add_choose_eq]
    refine Finset.sum_bij (fun r _ => (h.1 - r.1, r.1)) ?_ ?_ ?_ ?_
    · intro r hr
      have hle : r.1 ≤ h.1 := (Finset.mem_filter.mp hr).2
      rw [Finset.mem_antidiagonal]
      omega
    · intro r₁ _ r₂ _ heq
      have h2 : r₁.1 = r₂.1 := congrArg Prod.snd heq
      exact Fin.ext h2
    · intro ab hab
      have hsum : ab.1 + ab.2 = h.1 := Finset.mem_antidiagonal.mp hab
      have hbd : ab.2 < d + 1 := by omega
      refine ⟨⟨ab.2, hbd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      exact Prod.ext (by dsimp; omega) rfl
    · intro r _
      rfl
  rw [← hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Nat.cast_mul]

/-- The shifted binomial matrix `(h, k) ↦ choose (k₀ + k) h` has determinant `1`. -/
theorem det_binomMat (R : Type*) [CommRing R] (k₀ d : ℕ) :
    (binomMat R k₀ d).det = 1 := by
  rw [binomMat_eq_mul, Matrix.det_mul,
    Matrix.det_of_isLowerTriangular _ (binomLower_isLowerTriangular R k₀ d),
    Matrix.det_of_isUpperTriangular (binomUpper_isUpperTriangular R d)]
  have hL : ∀ i : Fin (d + 1), binomLower R k₀ d i i = 1 := by
    intro i
    simp [binomLower]
  have hU : ∀ i : Fin (d + 1), binomUpper R d i i = 1 := by
    intro i
    simp [binomUpper]
  simp [hL, hU]

/-! ## Part 2: Finite Index Type, Block-Triangular Matrix, and Unique Solution (`prop:system`) -/

/-- Encoding of coordinate directions `x, y, z` into `Fin 3`. -/
def dirToFin3 : Dir → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

/-- Inverse decoding from `Fin 3` to `Dir`. -/
def fin3ToDir : Fin 3 → Dir
  | ⟨0, _⟩ => .x
  | ⟨1, _⟩ => .y
  | ⟨2, _⟩ => .z

/-- Equivalence `Dir ≃ Fin 3`. -/
def dirEquivFin3 : Dir ≃ Fin 3 where
  toFun := dirToFin3
  invFun := fin3ToDir
  left_inv σ := by cases σ <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintypeDir : Fintype Dir :=
  Fintype.ofEquiv (Fin 3) dirEquivFin3.symm

/-- Numerical code `0, 1, 2` of a direction. -/
def dirCode (σ : Dir) : ℕ := (dirToFin3 σ).1

theorem dirCode_lt_three (σ : Dir) : dirCode σ < 3 := (dirToFin3 σ).2

theorem dirCode_injective : Function.Injective dirCode := by
  intro σ₁ σ₂ h
  cases σ₁ <;> cases σ₂ <;> simp [dirCode, dirToFin3] at h ⊢

/-- Index type for the `(3n + 1)` unknowns and equations on rows `0 ≤ n ≤ T_{H-1}`
in all three directions. -/
abbrev IdxH (H : ℕ) : Type :=
  Σ (n : Fin (tri (H - 1) + 1)), Dir × Fin (3 * n.1 + 1)

/-- Lattice point associated to an index `idx : IdxH H`. -/
def ptOfIdx {H : ℕ} (idx : IdxH H) : ℤ × ℤ × ℤ :=
  lambdaOfIdx idx.2.1 idx.1.1 idx.2.2.1

/-- Weight `w_lambda` associated to an index `idx : IdxH H`. -/
def weightOfIdx {H : ℕ} (idx : IdxH H) : ℕ :=
  weightLambda idx.1.1 (coordOfIdx idx.1.1 idx.2.2.1)

theorem inLambdaDir_ptOfIdx {H : ℕ} (idx : IdxH H) :
    inLambdaDir idx.2.1 idx.1.1 (ptOfIdx idx) :=
  (inLambdaDir_lambdaOfIdx_iff idx.2.1 idx.1.1 idx.2.2.1).mpr (Nat.lt_succ_iff.mp idx.2.2.2)

theorem inLambda_ptOfIdx {H : ℕ} (idx : IdxH H) :
    inLambda H (ptOfIdx idx) :=
  ⟨idx.2.1, idx.1.1, Nat.lt_succ_iff.mp idx.1.2, inLambdaDir_ptOfIdx idx⟩

theorem rowCoord_ptOfIdx {H : ℕ} (idx : IdxH H) :
    rowCoord idx.2.1 (ptOfIdx idx) = coordOfIdx idx.1.1 idx.2.2.1 :=
  rowCoord_lambdaPt idx.2.1 idx.1.1 (coordOfIdx idx.1.1 idx.2.2.1)

theorem weightOfIdx_eq {H : ℕ} (idx : IdxH H) :
    weightOfIdx idx = weightLambda idx.1.1 (rowCoord idx.2.1 (ptOfIdx idx)) := by
  rw [rowCoord_ptOfIdx]
  rfl

theorem weightOfIdx_pos {H : ℕ} (idx : IdxH H) : 1 ≤ weightOfIdx idx := by
  rw [weightOfIdx_eq]
  exact weightLambda_pos (inLambdaDir_ptOfIdx idx).2

/-- Cyclic successor on `IdxH H`. -/
def idxNext {H : ℕ} (idx : IdxH H) : IdxH H :=
  ⟨idx.1, idx.2.1.next, idx.2.2⟩

/-- Cyclic predecessor on `IdxH H`. -/
def idxPrev {H : ℕ} (idx : IdxH H) : IdxH H :=
  ⟨idx.1, idx.2.1.prev, idx.2.2⟩

/-- Cyclic equivalence `idxNext` on `IdxH H`. -/
def idxNextEquiv (H : ℕ) : IdxH H ≃ IdxH H where
  toFun := idxNext
  invFun := idxPrev
  left_inv idx := by
    rcases idx with ⟨n, σ, k⟩
    simp [idxNext, idxPrev]
  right_inv idx := by
    rcases idx with ⟨n, σ, k⟩
    simp [idxNext, idxPrev]

@[simp]
theorem ptOfIdx_idxNext {H : ℕ} (idx : IdxH H) :
    ptOfIdx (idxNext idx) = tau (ptOfIdx idx) := by
  rcases idx with ⟨n, σ, k⟩
  exact (tau_lambdaPt σ n.1 (coordOfIdx n.1 k.1)).symm

@[simp]
theorem weightOfIdx_idxNext {H : ℕ} (idx : IdxH H) :
    weightOfIdx (idxNext idx) = weightOfIdx idx := rfl

/-- Coefficient matrix of the linear equations `eq:system` over `A`. -/
noncomputable def sysMat (H : ℕ) : Matrix (IdxH H) (IdxH H) A :=
  fun row col =>
    if onRow row.2.1 row.1.1 (ptOfIdx col) then
      (Nat.choose ((tri H : ℤ) + rowCoord row.2.1 (ptOfIdx col)).toNat row.2.2.1 : A) *
        tA ^ (rowEps row.2.1 row.1.1 (ptOfIdx col) (weightOfIdx col))
    else 0

/-- Right-hand side vector of the linear equations `eq:system` over `A`. -/
noncomputable def sysRhs (H : ℕ) (row : IdxH H) : A :=
  if row.1.1 = 0 then (-1 : A) else 0

theorem sysMat_idxNext (H : ℕ) (row col : IdxH H) :
    sysMat H (idxNext row) (idxNext col) = sysMat H row col := by
  unfold sysMat
  rw [ptOfIdx_idxNext, weightOfIdx_idxNext]
  dsimp only [idxNext]
  simp only [onRow_tau, rowCoord_tau, rowEps_tau]

theorem sysRhs_idxNext (H : ℕ) (row : IdxH H) :
    sysRhs H (idxNext row) = sysRhs H row := rfl

/-- Block key `(row, dir)` for the block-lower-triangular decomposition of `sysMat H mod t`. -/
structure BlockKey (H : ℕ) where
  row : Fin (tri (H - 1) + 1)
  dir : Dir
  deriving DecidableEq

/-- Lexicographic integer code `3 * row + dirCode dir` on `BlockKey H`. -/
def BlockKey.code {H : ℕ} (bk : BlockKey H) : ℕ :=
  3 * bk.row.1 + dirCode bk.dir

theorem BlockKey.code_injective (H : ℕ) : Function.Injective (BlockKey.code (H := H)) := by
  intro a b h
  unfold BlockKey.code at h
  have ha := dirCode_lt_three a.dir
  have hb := dirCode_lt_three b.dir
  have hrow : a.row = b.row := Fin.ext (by omega)
  have hdir : a.dir = b.dir := dirCode_injective (by omega)
  cases a
  cases b
  dsimp at hrow hdir
  subst hrow
  subst hdir
  rfl

noncomputable instance instLinearOrderBlockKey (H : ℕ) : LinearOrder (BlockKey H) :=
  LinearOrder.lift' (BlockKey.code (H := H)) (BlockKey.code_injective H)

/-- Equivalence `BlockKey H ≃ Fin (tri (H - 1) + 1) × Dir`. -/
def blockKeyEquivProd (H : ℕ) : BlockKey H ≃ Fin (tri (H - 1) + 1) × Dir where
  toFun bk := (bk.row, bk.dir)
  invFun p := ⟨p.1, p.2⟩
  left_inv bk := by cases bk; rfl
  right_inv p := by cases p; rfl

instance instFintypeBlockKey (H : ℕ) : Fintype (BlockKey H) :=
  Fintype.ofEquiv (Fin (tri (H - 1) + 1) × Dir) (blockKeyEquivProd H).symm

/-- Projection from `IdxH H` to its block `(n, sigma)`. -/
def blockOfIdx {H : ℕ} (idx : IdxH H) : BlockKey H :=
  ⟨idx.1, idx.2.1⟩

/-- Equivalence between the indices in block `bk` and `Fin (3 * bk.row + 1)`. -/
def blockFiberEquiv {H : ℕ} (bk : BlockKey H) :
    { idx : IdxH H // blockOfIdx idx = bk } ≃ Fin (3 * bk.row.1 + 1) where
  toFun x := x.1.2.2.cast (by
    have hrow : x.1.1 = bk.row := congrArg BlockKey.row x.2
    rw [hrow])
  invFun k := ⟨⟨bk.row, bk.dir, k⟩, rfl⟩
  left_inv x := by
    rcases x with ⟨⟨n, σ, k⟩, h⟩
    have hrow : n = bk.row := congrArg BlockKey.row h
    have hdir : σ = bk.dir := congrArg BlockKey.dir h
    subst hrow
    subst hdir
    rfl
  right_inv k := rfl

private theorem ev0_sysMat_eq_zero_of_block_lt {H : ℕ} {row col : IdxH H}
    (hlt : blockOfIdx row < blockOfIdx col) :
    ev0 (sysMat H row col) = 0 := by
  unfold sysMat
  split_ifs with hrow
  · have hcode : BlockKey.code (blockOfIdx row) < BlockKey.code (blockOfIdx col) := hlt
    unfold BlockKey.code blockOfIdx at hcode
    dsimp at hcode
    have hd1 := dirCode_lt_three row.2.1
    have hd2 := dirCode_lt_three col.2.1
    have hle : row.1.1 ≤ col.1.1 := by omega
    by_cases hdir : col.2.1 = row.2.1
    · have hrow_lt : row.1.1 < col.1.1 := by
        rw [hdir] at hcode
        omega
      have h1 : rowComp col.2.1 (ptOfIdx col) = -(col.1.1 : ℤ) :=
        (inLambdaDir_ptOfIdx col).1.2
      have h2 : rowComp row.2.1 (ptOfIdx col) = -(row.1.1 : ℤ) := hrow.2
      rw [hdir] at h1
      omega
    · have heps :
          1 ≤ rowEps row.2.1 row.1.1 (ptOfIdx col) (weightOfIdx col) := by
        rw [weightOfIdx_eq col]
        exact rowEps_pos_of_ne_of_le hdir (inLambdaDir_ptOfIdx col) hrow hle
      have hne0 : rowEps row.2.1 row.1.1 (ptOfIdx col) (weightOfIdx col) ≠ 0 := by omega
      rw [map_mul, map_pow, ev0_tA, zero_pow hne0, mul_zero]
  · exact map_zero ev0

private theorem ev0_sysMat_transpose_blockTriangular (H : ℕ) :
    (ev0.mapMatrix (sysMat H)).transpose.BlockTriangular (blockOfIdx (H := H)) := by
  intro i j hlt
  change ev0 (sysMat H j i) = 0
  exact ev0_sysMat_eq_zero_of_block_lt hlt

private theorem ev0_sysMat_diag_block {H : ℕ} (hH : 1 ≤ H) (bk : BlockKey H) :
    Matrix.reindex (blockFiberEquiv bk) (blockFiberEquiv bk)
        (((ev0.mapMatrix (sysMat H)).transpose).toSquareBlock (blockOfIdx (H := H)) bk) =
      (binomMat (ZMod 2) (tri H - bk.row.1 - kappa bk.row.1) (3 * bk.row.1)).transpose := by
  ext k₁ k₂
  change ev0 (sysMat H ⟨bk.row, bk.dir, k₂⟩ ⟨bk.row, bk.dir, k₁⟩) =
    (Nat.choose ((tri H - bk.row.1 - kappa bk.row.1) + k₁.1) k₂.1 : ZMod 2)
  set col : IdxH H := ⟨bk.row, bk.dir, k₁⟩
  have hcol_in : inLambdaDir bk.dir bk.row.1 (ptOfIdx col) := inLambdaDir_ptOfIdx col
  have hrow : onRow bk.dir bk.row.1 (ptOfIdx col) := hcol_in.1
  have hcoord : rowCoord bk.dir (ptOfIdx col) = coordOfIdx bk.row.1 k₁.1 := rowCoord_ptOfIdx col
  have heps : rowEps bk.dir bk.row.1 (ptOfIdx col) (weightOfIdx col) = 0 := by
    rw [weightOfIdx_eq col]
    exact rowEps_self_eq_zero hcol_in
  have hshift :
      ((tri H : ℤ) + coordOfIdx bk.row.1 k₁.1).toNat =
        (tri H - bk.row.1 - kappa bk.row.1) + k₁.1 :=
    shift_coordOfIdx_eq hH (Nat.lt_succ_iff.mp bk.row.2)
  unfold sysMat
  simp only [hrow, ite_true, hcoord, heps, hshift, pow_zero, mul_one, map_natCast]

/-- Modulo `t`, the determinant of the linear equation matrix is `1`. -/
theorem ev0_det_sysMat (H : ℕ) (hH : 1 ≤ H) :
    ev0 (sysMat H).det = 1 := by
  rw [RingHom.map_det, ← Matrix.det_transpose]
  rw [(ev0_sysMat_transpose_blockTriangular H).det_fintype]
  refine Finset.prod_eq_one fun bk _ => ?_
  rw [← Matrix.det_reindex_self (blockFiberEquiv bk), ev0_sysMat_diag_block hH bk,
    Matrix.det_transpose, det_binomMat]

/-- Proposition `prop:system` (invertibility): `det (sysMat H)` is a unit in `A`. -/
theorem isUnit_det_sysMat (H : ℕ) (hH : 1 ≤ H) :
    IsUnit (sysMat H).det := by
  rw [isUnit_iff_ev0_ne_zero, ev0_det_sysMat H hH]
  exact one_ne_zero

/-- Unique solution vector `b_lambda` of `eq:system` over `A`. -/
noncomputable def solVec (H : ℕ) : IdxH H → A :=
  (sysMat H)⁻¹.mulVec (sysRhs H)

/-- Proposition `prop:system` (existence): `sysMat H *ᵥ solVec H = sysRhs H`. -/
theorem sysMat_mulVec_solVec (H : ℕ) (hH : 1 ≤ H) :
    (sysMat H).mulVec (solVec H) = sysRhs H := by
  unfold solVec
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_sysMat H hH), Matrix.one_mulVec]

/-- Proposition `prop:system` (uniqueness): any solution equals `solVec H`. -/
theorem solVec_unique (H : ℕ) (hH : 1 ≤ H) (v : IdxH H → A)
    (hv : (sysMat H).mulVec v = sysRhs H) :
    v = solVec H := by
  calc
    v = (1 : Matrix (IdxH H) (IdxH H) A).mulVec v := (Matrix.one_mulVec v).symm
    _ = ((sysMat H)⁻¹ * sysMat H).mulVec v := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_det_sysMat H hH)]
    _ = (sysMat H)⁻¹.mulVec ((sysMat H).mulVec v) := (Matrix.mulVec_mulVec v _ _).symm
    _ = solVec H := by rw [hv]; rfl

/-- Cyclic invariance of the unique solution `solVec H`. -/
theorem solVec_idxNext (H : ℕ) (hH : 1 ≤ H) (idx : IdxH H) :
    solVec H (idxNext idx) = solVec H idx := by
  have hv : (sysMat H).mulVec (fun col => solVec H (idxNext col)) = sysRhs H := by
    ext row
    change ∑ col : IdxH H, sysMat H row col * solVec H (idxNext col) = sysRhs H row
    have hcongr :
        ∑ col : IdxH H, sysMat H row col * solVec H (idxNext col) =
          ∑ col : IdxH H, sysMat H (idxNext row) (idxNext col) * solVec H (idxNext col) := by
      refine Finset.sum_congr rfl fun col _ => ?_
      rw [sysMat_idxNext]
    rw [hcongr]
    have hsum :
        ∑ col : IdxH H, sysMat H (idxNext row) (idxNext col) * solVec H (idxNext col) =
          ∑ col' : IdxH H, sysMat H (idxNext row) col' * solVec H col' :=
      Equiv.sum_comp (idxNextEquiv H) (fun col' => sysMat H (idxNext row) col' * solVec H col')
    rw [hsum]
    have hsol := congrFun (sysMat_mulVec_solVec H hH) (idxNext row)
    rw [sysRhs_idxNext] at hsol
    exact hsol
  exact congrFun (solVec_unique H hH (fun col => solVec H (idxNext col)) hv) idx

/-! ## Part 3: Divisibility Lemma (`lem:divisibility`) -/

private theorem two_eq_zero_A : (2 : A) = 0 := CharP.cast_eq_zero A 2

private theorem char2_add_self_A (a : A) : a + a = 0 := by
  have h2 := two_eq_zero_A
  calc
    a + a = (2 : A) * a := by ring
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

private theorem shift_poly_self_inv :
    (Polynomial.X + Polynomial.C tA).comp (Polynomial.X + Polynomial.C tA) =
      (Polynomial.X : Polynomial A) := by
  rw [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, add_assoc, ← Polynomial.C_add,
    char2_add_self_A, map_zero, add_zero]

/-- Characteristic-2 univariate divisibility criterion: if `(f.comp (X + C tA)).coeff h = 0`
for all `h ≤ m`, then `(X + C tA) ^ (m + 1) ∣ f`. -/
theorem divisibility_poly (f : Polynomial A) (m : ℕ)
    (hcoeff : ∀ h ≤ m, (f.comp (Polynomial.X + Polynomial.C tA)).coeff h = 0) :
    (Polynomial.X + Polynomial.C tA) ^ (m + 1) ∣ f := by
  set s : Polynomial A := Polynomial.X + Polynomial.C tA
  have hdvd : Polynomial.X ^ (m + 1) ∣ f.comp s := by
    rw [Polynomial.X_pow_dvd_iff]
    intro h hh
    exact hcoeff h (Nat.lt_succ_iff.mp hh)
  rcases hdvd with ⟨q, hq⟩
  refine ⟨q.comp s, ?_⟩
  have hcomp := congrArg (fun p : Polynomial A => p.comp s) hq
  rw [Polynomial.comp_assoc, shift_poly_self_inv, Polynomial.comp_X,
    Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
  exact hcomp

private theorem coeff_X_add_C_pow (c : A) (k h : ℕ) :
    ((Polynomial.X + Polynomial.C c) ^ k).coeff h = (Nat.choose k h : A) * c ^ (k - h) := by
  rw [add_pow]
  rw [Polynomial.finsetSum_coeff]
  by_cases hh : h ≤ k
  · rw [Finset.sum_eq_single h]
    · rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        mul_comm (Polynomial.X ^ h), Polynomial.coeff_C_mul_X_pow]
      simp [mul_comm]
    · intro b _ hbh
      rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
        mul_comm (Polynomial.X ^ b), Polynomial.coeff_C_mul_X_pow]
      simp [Ne.symm hbh]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hh)) hnot
  · have hlt : k < h := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hbh : b ≠ h := by
      have hbk : b < k + 1 := Finset.mem_range.mp hb
      omega
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      mul_comm (Polynomial.X ^ b), Polynomial.coeff_C_mul_X_pow]
    simp [Ne.symm hbh]

/-- Degree-`D` homogenization `p(xi) ↦ sum_{k ≤ D} coeff_k(p) * y^(3k) * z^(3(D - k))` in `P3 A`. -/
noncomputable def homog3 (D : ℕ) (p : Polynomial A) : P3 A :=
  ∑ k ∈ Finset.range (D + 1),
    MvPolynomial.C (p.coeff k) * yVar ^ (3 * k) * zVar ^ (3 * (D - k))

theorem homog3_zero (D : ℕ) : homog3 D 0 = 0 := by
  simp [homog3]

theorem homog3_add (D : ℕ) (p q : Polynomial A) :
    homog3 D (p + q) = homog3 D p + homog3 D q := by
  unfold homog3
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_add, map_add]
  ring

theorem homog3_sum {ι : Type*} (D : ℕ) (s : Finset ι) (f : ι → Polynomial A) :
    homog3 D (∑ i ∈ s, f i) = ∑ i ∈ s, homog3 D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [homog3_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, homog3_add, ih, Finset.sum_insert ha]

theorem homog3_C_mul_X_pow {D k : ℕ} (hk : k ≤ D) (c : A) :
    homog3 D (Polynomial.C c * Polynomial.X ^ k) =
      MvPolynomial.C c * yVar ^ (3 * k) * zVar ^ (3 * (D - k)) := by
  unfold homog3
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hbk
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right hbk, map_zero, zero_mul, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot

theorem homog3_mul {d₁ d₂ : ℕ} {p q : Polynomial A}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    homog3 (d₁ + d₂) (p * q) = homog3 d₁ p * homog3 d₂ q := by
  unfold homog3
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (d₁ + 1), ∀ k ∈ Finset.range (d₂ + 1),
      (MvPolynomial.C (p.coeff j) * yVar ^ (3 * j) * zVar ^ (3 * (d₁ - j))) *
        (MvPolynomial.C (q.coeff k) * yVar ^ (3 * k) * zVar ^ (3 * (d₂ - k))) =
        MvPolynomial.C (p.coeff j * q.coeff k) *
          yVar ^ (3 * (j + k)) * zVar ^ (3 * (d₁ + d₂ - (j + k))) := by
    intro j hj k hk
    have hjle : j ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkle : k ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : 3 * (d₁ - j) + 3 * (d₂ - k) = 3 * (d₁ + d₂ - (j + k)) := by omega
    have hadd : 3 * j + 3 * k = 3 * (j + k) := by omega
    rw [map_mul]
    calc
      (MvPolynomial.C (p.coeff j) * yVar ^ (3 * j) * zVar ^ (3 * (d₁ - j))) *
          (MvPolynomial.C (q.coeff k) * yVar ^ (3 * k) * zVar ^ (3 * (d₂ - k)))
        = (MvPolynomial.C (p.coeff j) * MvPolynomial.C (q.coeff k)) *
            (yVar ^ (3 * j) * yVar ^ (3 * k)) *
            (zVar ^ (3 * (d₁ - j)) * zVar ^ (3 * (d₂ - k))) := by ring
      _ = (MvPolynomial.C (p.coeff j) * MvPolynomial.C (q.coeff k)) *
            yVar ^ (3 * (j + k)) * zVar ^ (3 * (d₁ + d₂ - (j + k))) := by
          rw [← pow_add, ← pow_add, hadd, hsub]
  have hrhs_eq :
      ∑ j ∈ Finset.range (d₁ + 1), ∑ k ∈ Finset.range (d₂ + 1),
          (MvPolynomial.C (p.coeff j) * yVar ^ (3 * j) * zVar ^ (3 * (d₁ - j))) *
            (MvPolynomial.C (q.coeff k) * yVar ^ (3 * k) * zVar ^ (3 * (d₂ - k))) =
        ∑ jk ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
          MvPolynomial.C (p.coeff jk.1 * q.coeff jk.2) *
            yVar ^ (3 * (jk.1 + jk.2)) * zVar ^ (3 * (d₁ + d₂ - (jk.1 + jk.2))) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hterm j hj k hk
  rw [hrhs_eq]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun jk : ℕ × ℕ => jk.1 + jk.2)
    (t := Finset.range (d₁ + d₂ + 1)) (by
      intro jk hjk
      have h1 : jk.1 ≤ d₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hjk).1)
      have h2 : jk.2 ≤ d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hjk).2)
      exact Finset.mem_range.mpr (by omega))]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ d₁ + d₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hconst :
      ∑ jk ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun jk => jk.1 + jk.2 = r),
          MvPolynomial.C (p.coeff jk.1 * q.coeff jk.2) *
            yVar ^ (3 * (jk.1 + jk.2)) * zVar ^ (3 * (d₁ + d₂ - (jk.1 + jk.2))) =
        MvPolynomial.C (∑ jk ∈
            (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun jk => jk.1 + jk.2 = r),
            p.coeff jk.1 * q.coeff jk.2) *
          yVar ^ (3 * r) * zVar ^ (3 * (d₁ + d₂ - r)) := by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun jk hjk => ?_
    have hsum : jk.1 + jk.2 = r := (Finset.mem_filter.mp hjk).2
    rw [hsum]
  rw [hconst]
  have hcoeff :
      ∑ jk ∈ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun jk => jk.1 + jk.2 = r),
          p.coeff jk.1 * q.coeff jk.2 =
        (p * q).coeff r := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_subset ?_ ?_
    · intro jk hjk
      exact Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hjk).2
    · intro jk hjk hnot
      have hsum : jk.1 + jk.2 = r := Finset.mem_antidiagonal.mp hjk
      by_cases h1 : jk.1 ≤ d₁
      · have h2 : d₂ < jk.2 := by
          by_contra hle
          apply hnot
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩, hsum⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
      · have h1gt : d₁ < jk.1 := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1gt), zero_mul]
  rw [hcoeff]

private theorem homog3_one_X_add_C_tA :
    homog3 1 (Polynomial.X + Polynomial.C tA) = Dx tA := by
  unfold homog3 Dx
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add,
    Polynomial.coeff_X_one, Polynomial.coeff_C_succ, add_zero, map_one, one_mul, pow_zero, mul_one,
    mul_zero, Nat.sub_zero, Nat.sub_self, mul_one]
  ring

private theorem homog3_X_add_C_tA_pow (k : ℕ) :
    homog3 k ((Polynomial.X + Polynomial.C tA) ^ k) = Dx tA ^ k := by
  induction k with
  | zero =>
    simp [homog3]
  | succ k ih =>
    have hdeg1 : ((Polynomial.X + Polynomial.C tA) ^ k).natDegree ≤ k := by
      have hm : (Polynomial.X + Polynomial.C tA).Monic := Polynomial.monic_X_add_C tA
      rw [hm.natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hdeg2 : (Polynomial.X + Polynomial.C tA).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_X_add_C]
    rw [pow_succ, homog3_mul hdeg1 hdeg2, ih, homog3_one_X_add_C_tA, pow_succ]

/-- Lemma `lem:divisibility`: if the shifted Taylor coefficients of `sum_i gamma_i * xi^(a_i)`
at `tA` vanish up to order `m`, then `Dx tA ^ (m + 1)` divides the homogenized polynomial
`sum_i gamma_i * y^(3 * a_i) * z^(3 * (D - a_i))` in `P3 A`. -/
theorem divisibility_Dx_pow {ι : Type*} (s : Finset ι) (D m : ℕ)
    (a : ι → ℕ) (ha : ∀ i ∈ s, a i ≤ D) (γ : ι → A)
    (hvanish : ∀ h ≤ m, ∑ i ∈ s, (Nat.choose (a i) h : A) * tA ^ (a i - h) * γ i = 0) :
    Dx tA ^ (m + 1) ∣
      ∑ i ∈ s, MvPolynomial.C (γ i) * yVar ^ (3 * a i) * zVar ^ (3 * (D - a i)) := by
  set f : Polynomial A := ∑ i ∈ s, Polynomial.C (γ i) * Polynomial.X ^ (a i)
  have hhom_f :
      homog3 D f = ∑ i ∈ s, MvPolynomial.C (γ i) * yVar ^ (3 * a i) * zVar ^ (3 * (D - a i)) := by
    rw [homog3_sum]
    refine Finset.sum_congr rfl fun i hi => homog3_C_mul_X_pow (ha i hi) (γ i)
  rw [← hhom_f]
  have hf_deg : f.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    have hai : a i ≤ D := ha i hi
    have hne : k ≠ a i := by omega
    simp [hne]
  have hf_coeff : ∀ h ≤ m, (f.comp (Polynomial.X + Polynomial.C tA)).coeff h = 0 := by
    intro h hh
    have hcomp_f :
        f.comp (Polynomial.X + Polynomial.C tA) =
          ∑ i ∈ s, Polynomial.C (γ i) * (Polynomial.X + Polynomial.C tA) ^ (a i) := by
      dsimp only [f]
      rw [Polynomial.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    rw [hcomp_f, Polynomial.finsetSum_coeff]
    have hsum_eq :
        ∑ i ∈ s, (Polynomial.C (γ i) * (Polynomial.X + Polynomial.C tA) ^ (a i)).coeff h =
          ∑ i ∈ s, (Nat.choose (a i) h : A) * tA ^ (a i - h) * γ i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.coeff_C_mul, coeff_X_add_C_pow, mul_comm]
    rw [hsum_eq]
    exact hvanish h hh
  obtain ⟨g, hg⟩ := divisibility_poly f m hf_coeff
  by_cases hg0 : g = 0
  · subst hg0
    rw [mul_zero] at hg
    rw [hg, homog3_zero]
    exact dvd_zero _
  · set p : Polynomial A := (Polynomial.X + Polynomial.C tA) ^ (m + 1)
    have hp_monic : p.Monic := (Polynomial.monic_X_add_C tA).pow (m + 1)
    have hp_deg : p.natDegree = m + 1 := by
      rw [(Polynomial.monic_X_add_C tA).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
    have hmul_deg : f.natDegree = (m + 1) + g.natDegree := by
      rw [hg, hp_monic.natDegree_mul' hg0, hp_deg]
    have hm_le_D : m + 1 ≤ D := by omega
    have hg_deg : g.natDegree ≤ D - (m + 1) := by omega
    have hD_eq : (m + 1) + (D - (m + 1)) = D := Nat.add_sub_of_le hm_le_D
    refine ⟨homog3 (D - (m + 1)) g, ?_⟩
    conv_lhs => rw [hg, ← hD_eq, homog3_mul (le_of_eq hp_deg) hg_deg, homog3_X_add_C_tA_pow]

/-! ## Part 4: Interpolation Polynomial `PH` and Proposition `prop:PH` -/

/-- Monomial `x^(3(L + i)) * y^(3(L + j)) * z^(3(L + l))` associated to a lattice point. -/
noncomputable def monomOfPt (L : ℕ) (p : ℤ × ℤ × ℤ) : P3 A :=
  let e := shiftExp L p
  xVar ^ (3 * e.1) * yVar ^ (3 * e.2.1) * zVar ^ (3 * e.2.2)

/-- Single summand `b_lambda * t^(w_lambda) * monomOfPt (tri H) lambda` of `PH`. -/
noncomputable def termOfIdx (H : ℕ) (idx : IdxH H) : P3 A :=
  MvPolynomial.C (solVec H idx * tA ^ (weightOfIdx idx)) * monomOfPt (tri H) (ptOfIdx idx)

/-- The interpolation polynomial `P_H` of Proposition `prop:PH` in characteristic `2`. -/
noncomputable def PH (H : ℕ) (_hH : 3 ≤ H) : P3 A :=
  deltaVar ^ (3 * tri H) + ∑ idx : IdxH H, termOfIdx H idx

private theorem cyc_C (r : A) : cyc A (MvPolynomial.C r) = MvPolynomial.C r := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]

private theorem cyc_monomOfPt (L : ℕ) (p : ℤ × ℤ × ℤ) :
    cyc A (monomOfPt L p) = monomOfPt L (tau p) := by
  unfold monomOfPt
  rw [shiftExp_tau]
  simp only [map_mul, map_pow, cyc_xVar, cyc_yVar, cyc_zVar]
  ring

private theorem cyc_termOfIdx (H : ℕ) (hH : 1 ≤ H) (idx : IdxH H) :
    cyc A (termOfIdx H idx) = termOfIdx H (idxNext idx) := by
  unfold termOfIdx
  rw [map_mul, cyc_C, cyc_monomOfPt,
    ← ptOfIdx_idxNext, ← weightOfIdx_idxNext, solVec_idxNext H hH idx]

/-- Cyclic invariance of `PH H hH` under `x -> y -> z -> x`. -/
theorem cyc_PH (H : ℕ) (hH : 3 ≤ H) : cyc A (PH H hH) = PH H hH := by
  have hH1 : 1 ≤ H := by omega
  unfold PH
  rw [map_add, map_pow, cyc_deltaVar, map_sum]
  have hstep :
      ∑ idx : IdxH H, cyc A (termOfIdx H idx) =
        ∑ idx : IdxH H, termOfIdx H (idxNext idx) :=
    Finset.sum_congr rfl fun idx _ => cyc_termOfIdx H hH1 idx
  have hcomp :
      ∑ idx : IdxH H, termOfIdx H (idxNext idx) = ∑ idx : IdxH H, termOfIdx H idx :=
    Equiv.sum_comp (idxNextEquiv H) (termOfIdx H)
  rw [hstep, hcomp]

private theorem isHomogeneous_deltaVar : (deltaVar : P3 A).IsHomogeneous 3 := by
  unfold deltaVar xVar yVar zVar
  have hx := MvPolynomial.isHomogeneous_X A (0 : Fin 3)
  have hy := MvPolynomial.isHomogeneous_X A (1 : Fin 3)
  have hz := MvPolynomial.isHomogeneous_X A (2 : Fin 3)
  simpa using (hx.mul hy).mul hz

private theorem isHomogeneous_monomOfPt {H : ℕ} (hH : 1 ≤ H) {p : ℤ × ℤ × ℤ}
    (hp : inLambda H p) :
    (monomOfPt (tri H) p).IsHomogeneous (9 * tri H) := by
  unfold monomOfPt
  set e := shiftExp (tri H) p
  have hsum : e.1 + e.2.1 + e.2.2 = 3 * tri H := shiftExp_sum_of_inLambda hH hp
  have hx : (xVar ^ (3 * e.1) : P3 A).IsHomogeneous (3 * e.1) := by
    simpa [xVar] using (MvPolynomial.isHomogeneous_X A (0 : Fin 3)).pow (3 * e.1)
  have hy : (yVar ^ (3 * e.2.1) : P3 A).IsHomogeneous (3 * e.2.1) := by
    simpa [yVar] using (MvPolynomial.isHomogeneous_X A (1 : Fin 3)).pow (3 * e.2.1)
  have hz : (zVar ^ (3 * e.2.2) : P3 A).IsHomogeneous (3 * e.2.2) := by
    simpa [zVar] using (MvPolynomial.isHomogeneous_X A (2 : Fin 3)).pow (3 * e.2.2)
  have hdeg : 3 * e.1 + 3 * e.2.1 + 3 * e.2.2 = 9 * tri H := by omega
  simpa [hdeg] using (hx.mul hy).mul hz

/-- Proposition `prop:PH` (homogeneity): `PH H hH` is homogeneous of degree `9 * tri H`. -/
theorem PH_isHomogeneous (H : ℕ) (hH : 3 ≤ H) :
    (PH H hH).IsHomogeneous (9 * tri H) := by
  have hH1 : 1 ≤ H := by omega
  unfold PH
  refine MvPolynomial.IsHomogeneous.add ?_ ?_
  · have hdeg : 3 * (3 * tri H) = 9 * tri H := by omega
    simpa [hdeg] using isHomogeneous_deltaVar.pow (3 * tri H)
  · refine MvPolynomial.IsHomogeneous.sum Finset.univ (termOfIdx H) (9 * tri H) fun idx _ => ?_
    unfold termOfIdx
    have hC := MvPolynomial.isHomogeneous_C (Fin 3) (solVec H idx * tA ^ weightOfIdx idx)
    have hm := isHomogeneous_monomOfPt hH1 (inLambda_ptOfIdx idx)
    simpa using hC.mul hm

/-- Proposition `prop:PH` (congruence mod `t`): `PH H hH ≡ deltaVar ^ (3 * tri H) (mod t)`. -/
theorem PH_mod_tA (H : ℕ) (hH : 3 ≤ H) :
    ∃ Q : P3 A, PH H hH = deltaVar ^ (3 * tri H) + MvPolynomial.C tA * Q := by
  refine ⟨∑ idx : IdxH H,
    MvPolynomial.C (solVec H idx * tA ^ (weightOfIdx idx - 1)) * monomOfPt (tri H) (ptOfIdx idx),
    ?_⟩
  unfold PH
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun idx _ => ?_
  unfold termOfIdx
  have hw : 1 ≤ weightOfIdx idx := weightOfIdx_pos idx
  have hpow : tA ^ (weightOfIdx idx) = tA * tA ^ (weightOfIdx idx - 1) := by
    have h1 : weightOfIdx idx = 1 + (weightOfIdx idx - 1) := by omega
    conv_lhs => rw [h1, pow_add, pow_one]
  rw [hpow, ← mul_assoc, mul_comm (solVec H idx) tA, mul_assoc, map_mul, mul_assoc]

private theorem term_mem_Jx_of_pos {H : ℕ} {idx : IdxH H} (hpos : 1 ≤ (ptOfIdx idx).1) :
    termOfIdx H idx ∈ Jx tA ^ (3 * tri H + 1) := by
  unfold termOfIdx monomOfPt
  set e := shiftExp (tri H) (ptOfIdx idx)
  have hge : 3 * tri H + 1 ≤ 3 * e.1 := by
    have h3 : 3 * tri H + 3 ≤ 3 * e.1 := shiftExp_x_ge_of_pos (L := tri H) hpos
    omega
  have hxmem : xVar ∈ Jx tA := Ideal.subset_span (by simp)
  have hpow : xVar ^ (3 * e.1) ∈ Jx tA ^ (3 * tri H + 1) := by
    have hxe : (xVar : P3 A) ^ (3 * e.1) =
        xVar ^ (3 * tri H + 1) * xVar ^ (3 * e.1 - (3 * tri H + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hge]
    rw [hxe]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hxmem (3 * tri H + 1))
  have hre :
      MvPolynomial.C (solVec H idx * tA ^ weightOfIdx idx) *
          (xVar ^ (3 * e.1) * yVar ^ (3 * e.2.1) * zVar ^ (3 * e.2.2)) =
        xVar ^ (3 * e.1) *
          (MvPolynomial.C (solVec H idx * tA ^ weightOfIdx idx) *
            yVar ^ (3 * e.2.1) * zVar ^ (3 * e.2.2)) := by ring
  rw [hre]
  exact Ideal.mul_mem_right _ _ hpow

private theorem term_mem_span_tA_Gamma_of_lt {H : ℕ} (hH : 1 ≤ H) {idx : IdxH H}
    (hlt : (ptOfIdx idx).1 < -(tri (H - 1) : ℤ)) :
    termOfIdx H idx ∈ Ideal.span ({MvPolynomial.C (tA ^ Gamma H)} : Set (P3 A)) := by
  set p := ptOfIdx idx
  set n : ℕ := (-p.1).toNat
  have hrow : onRow .x n p := by
    refine ⟨(inLambdaDir_ptOfIdx idx).1.1, ?_⟩
    dsimp [rowComp, n]
    omega
  have hngt : tri (H - 1) < n := by
    dsimp [n]
    omega
  have hgamma : Gamma H ≤ weightOfIdx idx := by
    rw [weightOfIdx_eq idx]
    exact Gamma_le_weight_of_gt_tri_pred hH (Nat.lt_succ_iff.mp idx.1.2) hngt
      (inLambdaDir_ptOfIdx idx) hrow
  have hpow : tA ^ weightOfIdx idx = tA ^ Gamma H * tA ^ (weightOfIdx idx - Gamma H) := by
    rw [← pow_add, Nat.add_sub_of_le hgamma]
  rw [Ideal.mem_span_singleton]
  refine ⟨MvPolynomial.C (solVec H idx * tA ^ (weightOfIdx idx - Gamma H)) *
      monomOfPt (tri H) p, ?_⟩
  unfold termOfIdx
  rw [hpow, ← mul_assoc, mul_comm (solVec H idx) (tA ^ Gamma H), mul_assoc, map_mul, mul_assoc]

private theorem row_sum_mem_Jx_pow (H : ℕ) (hH : 1 ≤ H) (n : Fin (tri (H - 1) + 1)) :
    (if n.1 = 0 then (deltaVar : P3 A) ^ (3 * tri H) else 0) +
        ∑ idx ∈ Finset.univ.filter (fun idx : IdxH H => onRow .x n.1 (ptOfIdx idx)),
          termOfIdx H idx ∈
      Jx tA ^ (3 * tri H + 1) := by
  set L := tri H
  set rowSet : Finset (IdxH H) :=
    Finset.univ.filter (fun idx : IdxH H => onRow .x n.1 (ptOfIdx idx))
  have hnN : n.1 ≤ tri (H - 1) := Nat.lt_succ_iff.mp n.2
  have hnL : n.1 ≤ L := hnN.trans (tri_mono (Nat.sub_le H 1))
  set D : ℕ := 2 * L + n.1
  set sOpt : Finset (Option (IdxH H)) :=
    (if n.1 = 0 then {none} else ∅) ∪ rowSet.image some
  let aOpt : Option (IdxH H) → ℕ
    | none => L
    | some idx => ((L : ℤ) + rowCoord .x (ptOfIdx idx)).toNat
  let γOpt : Option (IdxH H) → A
    | none => 1
    | some idx => solVec H idx * tA ^ (weightOfIdx idx)
  set Q : P3 A :=
    ∑ o ∈ sOpt, MvPolynomial.C (γOpt o) * yVar ^ (3 * aOpt o) * zVar ^ (3 * (D - aOpt o))
  have ha_le : ∀ o ∈ sOpt, aOpt o ≤ D := by
    intro o ho
    rcases Finset.mem_union.mp ho with hnone | hsome
    · split_ifs at hnone with hn0
      · have ho_eq : o = none := Finset.mem_singleton.mp hnone
        subst ho_eq
        dsimp [aOpt, D]
        omega
      · simp at hnone
    · rcases Finset.mem_image.mp hsome with ⟨idx, hidx, rfl⟩
      have hrow : onRow .x n.1 (ptOfIdx idx) := (Finset.mem_filter.mp hidx).2
      have hcomp := inLambda_comp_ge_neg_tri hH (inLambda_ptOfIdx idx)
      have hse := shiftExp_row_x hrow hnL hcomp.2.1 hcomp.2.2
      dsimp [aOpt, D, shiftExp, rowCoord] at hse ⊢
      omega
  have hQ_eq :
      (if n.1 = 0 then (deltaVar : P3 A) ^ (3 * L) else 0) +
          ∑ idx ∈ rowSet, termOfIdx H idx =
        xVar ^ (3 * (L - n.1)) * Q := by
    have hdisj : Disjoint (if n.1 = 0 then ({none} : Finset (Option (IdxH H))) else ∅)
        (rowSet.image some) := by
      rw [Finset.disjoint_left]
      intro o ho1 ho2
      rcases Finset.mem_image.mp ho2 with ⟨idx, _, rfl⟩
      split_ifs at ho1 <;> simp at ho1
    have hQ_split :
        Q = (if n.1 = 0 then yVar ^ (3 * L) * zVar ^ (3 * L) else 0) +
            ∑ idx ∈ rowSet,
              MvPolynomial.C (solVec H idx * tA ^ weightOfIdx idx) *
                yVar ^ (3 * ((L : ℤ) + rowCoord .x (ptOfIdx idx)).toNat) *
                zVar ^ (3 * (D - ((L : ℤ) + rowCoord .x (ptOfIdx idx)).toNat)) := by
      dsimp only [Q, sOpt]
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
      congr 1
      split_ifs with hn0
      · simp only [Finset.sum_singleton, aOpt, γOpt, map_one, one_mul, D, hn0, add_zero]
        have hsub : 2 * L - L = L := by omega
        rw [hsub]
      · simp
    rw [hQ_split, mul_add, Finset.mul_sum]
    have hpart1 :
        (if n.1 = 0 then (deltaVar : P3 A) ^ (3 * L) else 0) =
          xVar ^ (3 * (L - n.1)) * (if n.1 = 0 then yVar ^ (3 * L) * zVar ^ (3 * L) else 0) := by
      split_ifs with hn0
      · rw [hn0, Nat.sub_zero, deltaVar, mul_pow, mul_pow]
        ring
      · rw [mul_zero]
    have hpart2 :
        ∑ idx ∈ rowSet, termOfIdx H idx =
          ∑ idx ∈ rowSet,
            xVar ^ (3 * (L - n.1)) *
              (MvPolynomial.C (solVec H idx * tA ^ weightOfIdx idx) *
                yVar ^ (3 * ((L : ℤ) + rowCoord .x (ptOfIdx idx)).toNat) *
                zVar ^ (3 * (D - ((L : ℤ) + rowCoord .x (ptOfIdx idx)).toNat))) := by
      refine Finset.sum_congr rfl fun idx hidx => ?_
      have hrow : onRow .x n.1 (ptOfIdx idx) := (Finset.mem_filter.mp hidx).2
      have hcomp := inLambda_comp_ge_neg_tri hH (inLambda_ptOfIdx idx)
      have hse := shiftExp_row_x hrow hnL hcomp.2.1 hcomp.2.2
      unfold termOfIdx monomOfPt
      dsimp only
      have h1 : (shiftExp (tri H) (ptOfIdx idx)).1 = L - n.1 := hse.1
      have h2 : (shiftExp (tri H) (ptOfIdx idx)).2.1 =
          ((L : ℤ) + rowCoord .x (ptOfIdx idx)).toNat := rfl
      have h3 : (shiftExp (tri H) (ptOfIdx idx)).2.2 =
          D - ((L : ℤ) + rowCoord .x (ptOfIdx idx)).toNat := by
        have := hse.2
        dsimp [D, L] at *
        omega
      rw [h1, h2, h3]
      ring
    exact congrArg₂ (· + ·) hpart1 hpart2
  have hvanish : ∀ h ≤ 3 * n.1,
      ∑ o ∈ sOpt, (Nat.choose (aOpt o) h : A) * tA ^ (aOpt o - h) * γOpt o = 0 := by
    intro h hh
    set hFin : Fin (3 * n.1 + 1) := ⟨h, Nat.lt_succ_of_le hh⟩
    set rowIdx : IdxH H := ⟨n, .x, hFin⟩
    have hsys := congrFun (sysMat_mulVec_solVec H hH) rowIdx
    change ∑ col : IdxH H, sysMat H rowIdx col * solVec H col =
      (if n.1 = 0 then (-1 : A) else 0) at hsys
    have hsys_filter :
        ∑ col ∈ rowSet,
            (Nat.choose ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat h : A) *
              tA ^ (rowEps .x n.1 (ptOfIdx col) (weightOfIdx col)) * solVec H col =
          if n.1 = 0 then (-1 : A) else 0 := by
      rw [← hsys]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun col _ => ?_
      unfold sysMat
      split_ifs with hrow
      · rfl
      · simp
    have hsys_zero :
        (if n.1 = 0 then (1 : A) else 0) +
          ∑ col ∈ rowSet,
            (Nat.choose ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat h : A) *
              tA ^ (rowEps .x n.1 (ptOfIdx col) (weightOfIdx col)) * solVec H col = 0 := by
      rw [hsys_filter]
      split_ifs <;> ring
    have hmul_zero :
        tA ^ (L + muWeight n.1 - h) *
          ((if n.1 = 0 then (1 : A) else 0) +
            ∑ col ∈ rowSet,
              (Nat.choose ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat h : A) *
                tA ^ (rowEps .x n.1 (ptOfIdx col) (weightOfIdx col)) * solVec H col) = 0 := by
      rw [hsys_zero, mul_zero]
    have hdisj : Disjoint (if n.1 = 0 then ({none} : Finset (Option (IdxH H))) else ∅)
        (rowSet.image some) := by
      rw [Finset.disjoint_left]
      intro o ho1 ho2
      rcases Finset.mem_image.mp ho2 with ⟨idx, _, rfl⟩
      split_ifs at ho1 <;> simp at ho1
    dsimp only [sOpt]
    rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ heq => Option.some.inj heq)]
    rw [← hmul_zero, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs with hn0
      · have hh0 : h = 0 := by omega
        subst hh0
        simp [aOpt, γOpt, hn0]
      · simp
    · refine Finset.sum_congr rfl fun col hcol => ?_
      have hrow : onRow .x n.1 (ptOfIdx col) := (Finset.mem_filter.mp hcol).2
      dsimp only [aOpt, γOpt]
      by_cases hhu : h ≤ ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat
      · have hexp :
            weightOfIdx col + (((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat - h) =
              (L + muWeight n.1 - h) + rowEps .x n.1 (ptOfIdx col) (weightOfIdx col) := by
          rw [weightOfIdx_eq col]
          exact weight_add_shift_sub_eq hH hnN (Nat.lt_succ_iff.mp col.1.2) hh
            (inLambdaDir_ptOfIdx col) hrow hhu
        calc
          (Nat.choose ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat h : A) *
              tA ^ (((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat - h) *
              (solVec H col * tA ^ weightOfIdx col)
            = (Nat.choose ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat h : A) *
                (tA ^ weightOfIdx col * tA ^ (((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat - h)) *
                solVec H col := by ring
          _ = (Nat.choose ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat h : A) *
                tA ^ (weightOfIdx col + (((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat - h)) *
                solVec H col := by rw [← pow_add]
          _ = (Nat.choose ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat h : A) *
                tA ^ ((L + muWeight n.1 - h) +
                  rowEps .x n.1 (ptOfIdx col) (weightOfIdx col)) *
                solVec H col := by rw [hexp]
          _ = tA ^ (L + muWeight n.1 - h) *
                ((Nat.choose ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat h : A) *
                  tA ^ (rowEps .x n.1 (ptOfIdx col) (weightOfIdx col)) * solVec H col) := by
              rw [pow_add]
              ring
      · have hlt : ((L : ℤ) + rowCoord .x (ptOfIdx col)).toNat < h := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
        ring
  obtain ⟨q, hq⟩ := divisibility_Dx_pow sOpt D (3 * n.1) aOpt ha_le γOpt hvanish
  change Q = Dx tA ^ (3 * n.1 + 1) * q at hq
  rw [hQ_eq, hq, ← mul_assoc]
  have hxmem : xVar ∈ Jx tA := Ideal.subset_span (by simp)
  have hdxmem : Dx tA ∈ Jx tA := Ideal.subset_span (by simp)
  have hpow : xVar ^ (3 * (L - n.1)) * Dx tA ^ (3 * n.1 + 1) ∈ Jx tA ^ (3 * L + 1) := by
    have h1 : xVar ^ (3 * (L - n.1)) ∈ Jx tA ^ (3 * (L - n.1)) := Ideal.pow_mem_pow hxmem _
    have h2 : Dx tA ^ (3 * n.1 + 1) ∈ Jx tA ^ (3 * n.1 + 1) := Ideal.pow_mem_pow hdxmem _
    have h3 : xVar ^ (3 * (L - n.1)) * Dx tA ^ (3 * n.1 + 1) ∈
        Jx tA ^ (3 * (L - n.1)) * Jx tA ^ (3 * n.1 + 1) := Ideal.mul_mem_mul h1 h2
    have hsum_exp : 3 * (L - n.1) + (3 * n.1 + 1) = 3 * L + 1 := by omega
    rwa [← pow_add, hsum_exp] at h3
  exact Ideal.mul_mem_right q _ hpow

/-- Proposition `prop:PH` (`x` direction):
`PH H hH ∈ Jx tA ^ (3 * tri H + 1) + (tA ^ Gamma H)`. -/
theorem PH_mem_Jx_sup_tA (H : ℕ) (hH : 3 ≤ H) :
    PH H hH ∈ Jx tA ^ (3 * tri H + 1) ⊔ Ideal.span {MvPolynomial.C (tA ^ Gamma H)} := by
  have hH1 : 1 ≤ H := by omega
  set I : Ideal (P3 A) := Jx tA ^ (3 * tri H + 1) ⊔ Ideal.span {MvPolynomial.C (tA ^ Gamma H)}
  set partPos : Finset (IdxH H) :=
    Finset.univ.filter (fun idx : IdxH H => (1 : ℤ) ≤ (ptOfIdx idx).1)
  set partNeg : Finset (IdxH H) :=
    Finset.univ.filter (fun idx : IdxH H => (ptOfIdx idx).1 < -(tri (H - 1) : ℤ))
  set partMid : Finset (IdxH H) :=
    Finset.univ.filter (fun idx : IdxH H =>
      -(tri (H - 1) : ℤ) ≤ (ptOfIdx idx).1 ∧ (ptOfIdx idx).1 ≤ 0)
  have hdisj1 : Disjoint partPos partNeg := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2
    omega
  have hdisj2 : Disjoint (partPos ∪ partNeg) partMid := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    have a2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hpos | hneg
    · have a1 := (Finset.mem_filter.mp hpos).2
      omega
    · have a1 := (Finset.mem_filter.mp hneg).2
      omega
  have huniv : (partPos ∪ partNeg) ∪ partMid = Finset.univ := by
    ext idx
    simp only [partPos, partNeg, partMid, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    omega
  have hsum_split :
      ∑ idx : IdxH H, termOfIdx H idx =
        (∑ idx ∈ partPos, termOfIdx H idx) +
          (∑ idx ∈ partNeg, termOfIdx H idx) +
          (∑ idx ∈ partMid, termOfIdx H idx) := by
    conv_lhs => rw [← huniv]
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hpos_mem : ∑ idx ∈ partPos, termOfIdx H idx ∈ I := by
    refine Ideal.sum_mem I fun idx hidx => ?_
    exact Ideal.mem_sup_left (term_mem_Jx_of_pos (Finset.mem_filter.mp hidx).2)
  have hneg_mem : ∑ idx ∈ partNeg, termOfIdx H idx ∈ I := by
    refine Ideal.sum_mem I fun idx hidx => ?_
    exact Ideal.mem_sup_right (term_mem_span_tA_Gamma_of_lt hH1 (Finset.mem_filter.mp hidx).2)
  set rowSet : Fin (tri (H - 1) + 1) → Finset (IdxH H) :=
    fun n => Finset.univ.filter (fun idx : IdxH H => onRow .x n.1 (ptOfIdx idx))
  have hrow_disj :
      Set.PairwiseDisjoint (Finset.univ : Finset (Fin (tri (H - 1) + 1))) rowSet := by
    intro n₁ _ n₂ _ hne
    change Disjoint (rowSet n₁) (rowSet n₂)
    rw [Finset.disjoint_left]
    intro idx h1 h2
    have r1 : (ptOfIdx idx).1 = -(n₁.1 : ℤ) := (Finset.mem_filter.mp h1).2.2
    have r2 : (ptOfIdx idx).1 = -(n₂.1 : ℤ) := (Finset.mem_filter.mp h2).2.2
    exact hne (Fin.ext (by omega))
  have hrow_union : Finset.univ.biUnion rowSet = partMid := by
    ext idx
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, rowSet, partMid, Finset.mem_filter]
    constructor
    · rintro ⟨n, hrow⟩
      have h1 : (ptOfIdx idx).1 = -(n.1 : ℤ) := hrow.2
      have h2 : n.1 ≤ tri (H - 1) := Nat.lt_succ_iff.mp n.2
      omega
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨(-(ptOfIdx idx).1).toNat, by omega⟩, (inLambdaDir_ptOfIdx idx).1.1, ?_⟩
      dsimp [rowComp]
      omega
  have hmid_eq :
      deltaVar ^ (3 * tri H) + ∑ idx ∈ partMid, termOfIdx H idx =
        ∑ n : Fin (tri (H - 1) + 1),
          ((if n.1 = 0 then (deltaVar : P3 A) ^ (3 * tri H) else 0) +
            ∑ idx ∈ rowSet n, termOfIdx H idx) := by
    rw [Finset.sum_add_distrib, ← hrow_union, Finset.sum_biUnion hrow_disj]
    congr 1
    rw [Finset.sum_eq_single (0 : Fin (tri (H - 1) + 1))]
    · simp
    · intro n _ hn0
      have hne : n.1 ≠ 0 := fun h => hn0 (Fin.ext h)
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  have hmid_mem : deltaVar ^ (3 * tri H) + ∑ idx ∈ partMid, termOfIdx H idx ∈ I := by
    rw [hmid_eq]
    refine Ideal.sum_mem I fun n _ => ?_
    exact Ideal.mem_sup_left (row_sum_mem_Jx_pow H hH1 n)
  have hPH_eq :
      PH H hH =
        (deltaVar ^ (3 * tri H) + ∑ idx ∈ partMid, termOfIdx H idx) +
          (∑ idx ∈ partPos, termOfIdx H idx) +
          (∑ idx ∈ partNeg, termOfIdx H idx) := by
    unfold PH
    rw [hsum_split]
    ring
  rw [hPH_eq]
  exact Ideal.add_mem I (Ideal.add_mem I hmid_mem hpos_mem) hneg_mem

private theorem cyc_mem_span_C (r : A) {v : P3 A}
    (hv : v ∈ Ideal.span ({MvPolynomial.C r} : Set (P3 A))) :
    cyc A v ∈ Ideal.span ({MvPolynomial.C r} : Set (P3 A)) := by
  rw [Ideal.mem_span_singleton] at hv ⊢
  rcases hv with ⟨q, rfl⟩
  refine ⟨cyc A q, ?_⟩
  rw [map_mul, cyc_C]

/-- Proposition `prop:PH` (`y` direction):
`PH H hH ∈ Jy tA ^ (3 * tri H + 1) + (tA ^ Gamma H)`. -/
theorem PH_mem_Jy_sup_tA (H : ℕ) (hH : 3 ≤ H) :
    PH H hH ∈ Jy tA ^ (3 * tri H + 1) ⊔ Ideal.span {MvPolynomial.C (tA ^ Gamma H)} := by
  rcases Submodule.mem_sup.mp (PH_mem_Jx_sup_tA H hH) with ⟨u, hu, v, hv, huv⟩
  rw [← cyc_PH H hH, ← huv, map_add]
  refine Submodule.mem_sup.mpr ⟨cyc A u, ?_, cyc A v, cyc_mem_span_C (tA ^ Gamma H) hv, rfl⟩
  rw [← cyc_map_Jx_pow]
  exact Ideal.mem_map_of_mem (cyc A).toRingHom hu

/-- Proposition `prop:PH` (`z` direction):
`PH H hH ∈ Jz tA ^ (3 * tri H + 1) + (tA ^ Gamma H)`. -/
theorem PH_mem_Jz_sup_tA (H : ℕ) (hH : 3 ≤ H) :
    PH H hH ∈ Jz tA ^ (3 * tri H + 1) ⊔ Ideal.span {MvPolynomial.C (tA ^ Gamma H)} := by
  rcases Submodule.mem_sup.mp (PH_mem_Jy_sup_tA H hH) with ⟨u, hu, v, hv, huv⟩
  rw [← cyc_PH H hH, ← huv, map_add]
  refine Submodule.mem_sup.mpr ⟨cyc A u, ?_, cyc A v, cyc_mem_span_C (tA ^ Gamma H) hv, rfl⟩
  rw [← cyc_map_Jy_pow]
  exact Ideal.mem_map_of_mem (cyc A).toRingHom hu

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
