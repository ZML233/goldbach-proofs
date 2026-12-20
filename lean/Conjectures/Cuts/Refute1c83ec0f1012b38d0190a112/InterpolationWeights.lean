import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Interpolation Weights and Lattice Combinatorics

Purely combinatorial formalization of the triangular-number weight functions,
lattice row sets, cyclic symmetry, disjointness, block-triangular row comparisons,
remainder weight bounds, and elementary parameter selection used in the
construction of the interpolation polynomials `P_H`.

Mathematical source (CC BY 4.0):
Section 4 (`Interpolation polynomials`) and Section 5 (`thm:weak`) of
*Weakly F-regular local domains that are not strongly F-regular*
by Claude Fable 5.2, ChatGPT-6 Pro, GPT-6.2 Astra, GPT-6.3 Astra,
and Tomoya Kobayashi (December 2026).
-/

namespace Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112

/-! ## Section 1: Triangular numbers, `Gamma`, `kappa`, and weight functions -/

/-- The `j`-th triangular number `T_j = j * (j + 1) / 2`. -/
def tri (j : ℕ) : ℕ := j * (j + 1) / 2

@[simp]
theorem tri_zero : tri 0 = 0 := rfl

@[simp]
theorem tri_one : tri 1 = 1 := rfl

theorem two_mul_tri (j : ℕ) : 2 * tri j = j * (j + 1) := by
  unfold tri
  have heven : 2 ∣ j * (j + 1) := Nat.even_mul_succ_self j |>.two_dvd
  exact Nat.mul_div_cancel' heven

theorem tri_succ (j : ℕ) : tri (j + 1) = tri j + (j + 1) := by
  have h1 := two_mul_tri (j + 1)
  have h0 := two_mul_tri j
  nlinarith

theorem tri_pred_add {H : ℕ} (hH : 1 ≤ H) : tri (H - 1) + H = tri H := by
  cases H with
  | zero => omega
  | succ k => exact (tri_succ k).symm

theorem tri_strictMono : StrictMono tri := by
  refine strictMono_nat_of_lt_succ ?_
  intro j
  rw [tri_succ]
  omega

theorem tri_mono : Monotone tri := tri_strictMono.monotone

theorem le_tri (j : ℕ) : j ≤ tri j := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [tri_succ]
    omega

/-- The precision bound `Gamma_H = 3 * Nat.choose H 3`. -/
def Gamma (H : ℕ) : ℕ := 3 * Nat.choose H 3

@[simp]
theorem Gamma_zero : Gamma 0 = 0 := rfl

@[simp]
theorem Gamma_one : Gamma 1 = 0 := rfl

@[simp]
theorem Gamma_two : Gamma 2 = 0 := rfl

@[simp]
theorem Gamma_three : Gamma 3 = 3 := rfl

theorem choose_two_eq_tri_pred (H : ℕ) : Nat.choose H 2 = tri (H - 1) := by
  cases H with
  | zero => rfl
  | succ k =>
    rw [Nat.choose_two_right]
    simp only [tri, Nat.add_sub_cancel]
    rw [Nat.mul_comm]

theorem Gamma_succ (H : ℕ) : Gamma (H + 1) = Gamma H + 3 * tri (H - 1) := by
  have h : Nat.choose (H + 1) 3 = Nat.choose H 2 + Nat.choose H 3 := Nat.choose_succ_succ H 2
  unfold Gamma
  rw [h, choose_two_eq_tri_pred]
  omega

theorem Gamma_mono : Monotone Gamma := by
  refine monotone_nat_of_le_succ ?_
  intro H
  rw [Gamma_succ]
  omega

theorem two_mul_Gamma (H : ℕ) : 2 * Gamma H = H * (H - 1) * (H - 2) := by
  induction H with
  | zero => rfl
  | succ n ih =>
    rw [Gamma_succ, Nat.mul_add, ih]
    cases n with
    | zero => rfl
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have htri : 2 * tri m = m * (m + 1) := two_mul_tri m
      have h3 : 2 * (3 * tri m) = 3 * (m * (m + 1)) := by omega
      rw [h3]
      cases m with
      | zero => rfl
      | succ k =>
        have hk2 : k + 1 + 1 - 2 = k := by omega
        have hk3 : k + 1 + 1 + 1 - 2 = k + 1 := by omega
        rw [hk2, hk3]
        nlinarith

theorem Gamma_eq (H : ℕ) : Gamma H = H * (H - 1) * (H - 2) / 2 := by
  have h := two_mul_Gamma H
  omega

/-- Auxiliary computable search for `kappa`. -/
private def kappaAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, k => k
  | fuel + 1, n, k => if n < tri k then k else kappaAux fuel n (k + 1)

private theorem kappaAux_spec (fuel n k : ℕ) (hk : 1 ≤ k)
    (hlo : tri (k - 1) ≤ n) (hhi : n < tri (k + fuel)) :
    1 ≤ kappaAux fuel n k ∧ tri (kappaAux fuel n k - 1) ≤ n ∧ n < tri (kappaAux fuel n k) := by
  induction fuel generalizing k with
  | zero =>
    simpa [kappaAux] using ⟨hk, hlo, hhi⟩
  | succ f ih =>
    simp only [kappaAux]
    split_ifs with h
    · exact ⟨hk, hlo, h⟩
    · apply ih (k + 1) (by omega)
      · simp only [Nat.add_sub_cancel]
        omega
      · have heq : k + 1 + f = k + (f + 1) := by omega
        rw [heq]
        exact hhi

/-- The unique positive integer `kappa n` satisfying `tri (kappa n - 1) ≤ n < tri (kappa n)`. -/
def kappa (n : ℕ) : ℕ := kappaAux (n + 1) n 1

theorem kappa_spec (n : ℕ) :
    1 ≤ kappa n ∧ tri (kappa n - 1) ≤ n ∧ n < tri (kappa n) := by
  apply kappaAux_spec (n + 1) n 1 (le_refl 1) (by simp)
  have h1 : 1 + (n + 1) ≤ tri (1 + (n + 1)) := le_tri (1 + (n + 1))
  omega

theorem kappa_pos (n : ℕ) : 1 ≤ kappa n := (kappa_spec n).1

theorem tri_kappa_pred_le (n : ℕ) : tri (kappa n - 1) ≤ n := (kappa_spec n).2.1

theorem lt_tri_kappa (n : ℕ) : n < tri (kappa n) := (kappa_spec n).2.2

theorem kappa_unique {n j : ℕ} (hj : 1 ≤ j) (hlo : tri (j - 1) ≤ n) (hhi : n < tri j) :
    kappa n = j := by
  have hk := kappa_spec n
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : kappa n ≤ j - 1 := by omega
    have h1 : tri (kappa n) ≤ tri (j - 1) := tri_mono hle
    omega
  · have hle : j ≤ kappa n - 1 := by omega
    have h1 : tri j ≤ tri (kappa n - 1) := tri_mono hle
    omega

@[simp]
theorem kappa_zero : kappa 0 = 1 := rfl

theorem kappa_tri (j : ℕ) : kappa (tri j) = j + 1 := by
  apply kappa_unique (by omega)
  · simp
  · rw [tri_succ]
    omega

theorem kappa_tri_pred {H : ℕ} (hH : 1 ≤ H) : kappa (tri (H - 1)) = H := by
  rw [kappa_tri]
  omega

theorem kappa_mono : Monotone kappa := by
  intro m n hmn
  by_contra hlt
  have h1 : kappa n ≤ kappa m - 1 := by omega
  have h2 : tri (kappa n) ≤ tri (kappa m - 1) := tri_mono h1
  have h3 := lt_tri_kappa n
  have h4 := tri_kappa_pred_le m
  omega

/-- Remainder `r(n) = n - T_{kappa(n) - 1}` along the triangular interval. -/
def remTri (n : ℕ) : ℕ := n - tri (kappa n - 1)

theorem tri_add_remTri (n : ℕ) : tri (kappa n - 1) + remTri n = n := by
  unfold remTri
  have h := tri_kappa_pred_le n
  omega

theorem remTri_lt (n : ℕ) : remTri n < kappa n := by
  have h1 := tri_add_remTri n
  have h2 := lt_tri_kappa n
  have h3 := tri_pred_add (kappa_pos n)
  omega

@[simp]
theorem remTri_zero : remTri 0 = 0 := rfl

theorem remTri_tri (j : ℕ) : remTri (tri j) = 0 := by
  unfold remTri
  rw [kappa_tri]
  simp

theorem remTri_tri_pred (H : ℕ) : remTri (tri (H - 1)) = 0 := by
  rw [remTri_tri]

theorem kappa_add_kappa (n : ℕ) : kappa (n + kappa n) = kappa n + 1 := by
  have hk := kappa_pos n
  have hr := remTri_lt n
  have hdecomp := tri_add_remTri n
  have htri := tri_pred_add hk
  have hlo : tri (kappa n) ≤ n + kappa n := by omega
  have hhi : n + kappa n < tri (kappa n + 1) := by
    rw [tri_succ]
    omega
  exact kappa_unique (by omega) (by simpa using hlo) hhi

theorem remTri_add_kappa (n : ℕ) : remTri (n + kappa n) = remTri n := by
  unfold remTri
  rw [kappa_add_kappa]
  simp only [Nat.add_sub_cancel]
  have h1 := tri_add_remTri n
  have h2 := tri_pred_add (kappa_pos n)
  omega

theorem kappa_add_kappa_succ (n : ℕ) : kappa (n + kappa n + 1) = kappa n + 1 := by
  have hk := kappa_pos n
  have hr := remTri_lt n
  have hdecomp := tri_add_remTri n
  have htri := tri_pred_add hk
  have hlo : tri (kappa n) ≤ n + kappa n + 1 := by omega
  have hhi : n + kappa n + 1 < tri (kappa n + 1) := by
    rw [tri_succ]
    omega
  exact kappa_unique (by omega) (by simpa using hlo) hhi

theorem remTri_add_kappa_succ (n : ℕ) : remTri (n + kappa n + 1) = remTri n + 1 := by
  unfold remTri
  rw [kappa_add_kappa_succ]
  simp only [Nat.add_sub_cancel]
  have h1 := tri_add_remTri n
  have h2 := tri_pred_add (kappa_pos n)
  omega

/-- Precision weight `g(n) = 3 * choose (kappa n) 3 + floor(3 * r(n) * (kappa n - 1) / 2)`. -/
def gWeight (n : ℕ) : ℕ :=
  Gamma (kappa n) + 3 * remTri n * (kappa n - 1) / 2

/-- Row-base weight `mu(n) = g(n) + 2n`. -/
def muWeight (n : ℕ) : ℕ := gWeight n + 2 * n

/-- Comparison weight `phi(n) = g(n) + 3n`. -/
def phiWeight (n : ℕ) : ℕ := gWeight n + 3 * n

@[simp]
theorem gWeight_zero : gWeight 0 = 0 := rfl

@[simp]
theorem muWeight_zero : muWeight 0 = 0 := rfl

@[simp]
theorem phiWeight_zero : phiWeight 0 = 0 := rfl

theorem gWeight_tri (j : ℕ) : gWeight (tri j) = Gamma (j + 1) := by
  unfold gWeight
  rw [kappa_tri, remTri_tri]
  simp

/-- Lemma `lem:weights` (part 1b): `g(T_{H-1}) = Gamma_H` for `H ≥ 1`. -/
theorem gWeight_tri_pred (H : ℕ) (hH : 1 ≤ H) : gWeight (tri (H - 1)) = Gamma H := by
  rw [gWeight_tri]
  have h : H - 1 + 1 = H := by omega
  rw [h]

/-- Lemma `lem:weights` (part 1a): `g` is nondecreasing. -/
theorem gWeight_mono : Monotone gWeight := by
  refine monotone_nat_of_le_succ ?_
  intro n
  have hk := kappa_pos n
  have hr := remTri_lt n
  have hdecomp := tri_add_remTri n
  have htri := tri_pred_add hk
  by_cases hlast : remTri n + 1 < kappa n
  · have hkn1 : kappa (n + 1) = kappa n := by
      apply kappa_unique hk
      · omega
      · omega
    have hrn1 : remTri (n + 1) = remTri n + 1 := by
      unfold remTri
      rw [hkn1]
      omega
    unfold gWeight
    rw [hkn1, hrn1]
    have hmul : 3 * remTri n * (kappa n - 1) ≤ 3 * (remTri n + 1) * (kappa n - 1) := by
      nlinarith
    omega
  · have heq : n + 1 = tri (kappa n) := by omega
    rw [heq, gWeight_tri, Gamma_succ]
    unfold gWeight
    have htwo : 2 * tri (kappa n - 1) = (kappa n - 1) * kappa n := by
      have h := two_mul_tri (kappa n - 1)
      have h1 : kappa n - 1 + 1 = kappa n := by omega
      rw [h1] at h
      exact h
    have hbound : 3 * remTri n * (kappa n - 1) ≤ 2 * (3 * tri (kappa n - 1)) := by
      have hle : remTri n ≤ kappa n - 1 := by omega
      nlinarith
    omega

theorem muWeight_mono : Monotone muWeight := by
  intro m n hmn
  unfold muWeight
  have hg := gWeight_mono hmn
  omega

theorem phiWeight_mono : Monotone phiWeight := by
  intro m n hmn
  unfold phiWeight
  have hg := gWeight_mono hmn
  omega

/-- Lemma `lem:weights` (part 2, lower inequality): `g(n + kappa n) ≤ phi(n)`. -/
theorem gWeight_add_kappa_le_phi (n : ℕ) : gWeight (n + kappa n) ≤ phiWeight n := by
  have hk := kappa_pos n
  have hdecomp := tri_add_remTri n
  unfold phiWeight gWeight
  rw [kappa_add_kappa, remTri_add_kappa, Gamma_succ]
  simp only [Nat.add_sub_cancel]
  have hlin : 3 * remTri n * (kappa n - 1) + 6 * remTri n = 3 * remTri n * (kappa n + 1) := by
    cases h : kappa n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  have hle : 3 * remTri n * kappa n ≤ 3 * remTri n * (kappa n + 1) := by nlinarith
  omega

/-- Lemma `lem:weights` (part 2, strict upper inequality): `phi(n) < g(n + kappa n + 1)`. -/
theorem phi_lt_gWeight_add_kappa_succ (n : ℕ) : phiWeight n < gWeight (n + kappa n + 1) := by
  have hk := kappa_pos n
  have hr := remTri_lt n
  have hdecomp := tri_add_remTri n
  unfold phiWeight gWeight
  rw [kappa_add_kappa_succ, remTri_add_kappa_succ, Gamma_succ]
  simp only [Nat.add_sub_cancel]
  have hgap :
      3 * remTri n * (kappa n - 1) + 6 * remTri n + 2 ≤ 3 * (remTri n + 1) * kappa n := by
    cases h : kappa n with
    | zero => omega
    | succ m =>
      simp only [Nat.add_sub_cancel]
      nlinarith
  omega

/-! ## Section 2: Lattice directions, cyclic shift `tau`, `Lambda_sigma(n)`, and weights -/

/-- The three coordinate directions `x`, `y`, `z`. -/
inductive Dir : Type
  | x
  | y
  | z
  deriving DecidableEq, Repr

/-- Cyclic successor `x -> y -> z -> x`. -/
def Dir.next : Dir → Dir
  | .x => .y
  | .y => .z
  | .z => .x

/-- Cyclic predecessor `x -> z -> y -> x`. -/
def Dir.prev : Dir → Dir
  | .x => .z
  | .y => .x
  | .z => .y

@[simp]
theorem Dir.next_x : Dir.x.next = .y := rfl

@[simp]
theorem Dir.next_y : Dir.y.next = .z := rfl

@[simp]
theorem Dir.next_z : Dir.z.next = .x := rfl

@[simp]
theorem Dir.prev_x : Dir.x.prev = .z := rfl

@[simp]
theorem Dir.prev_y : Dir.y.prev = .x := rfl

@[simp]
theorem Dir.prev_z : Dir.z.prev = .y := rfl

@[simp]
theorem Dir.next_prev (σ : Dir) : σ.prev.next = σ := by
  cases σ <;> rfl

@[simp]
theorem Dir.prev_next (σ : Dir) : σ.next.prev = σ := by
  cases σ <;> rfl

@[simp]
theorem Dir.next_next_next (σ : Dir) : σ.next.next.next = σ := by
  cases σ <;> rfl

/-- The lattice plane `Pi = {(i, j, l) in Z^3 : i + j + l = 0}`. -/
def onPlane (p : ℤ × ℤ × ℤ) : Prop := p.1 + p.2.1 + p.2.2 = 0

instance (p : ℤ × ℤ × ℤ) : Decidable (onPlane p) := by
  unfold onPlane
  infer_instance

/-- Cyclic shift `tau (i, j, l) = (l, i, j)` corresponding to `x -> y -> z -> x`. -/
def tau (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.2, p.1, p.2.1)

/-- Inverse cyclic shift `tauInv (i, j, l) = (j, l, i)`. -/
def tauInv (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (p.2.1, p.2.2, p.1)

@[simp]
theorem tau_tauInv (p : ℤ × ℤ × ℤ) : tau (tauInv p) = p := by
  rcases p with ⟨i, j, l⟩
  rfl

@[simp]
theorem tauInv_tau (p : ℤ × ℤ × ℤ) : tauInv (tau p) = p := by
  rcases p with ⟨i, j, l⟩
  rfl

@[simp]
theorem tau_tau_tau (p : ℤ × ℤ × ℤ) : tau (tau (tau p)) = p := by
  rcases p with ⟨i, j, l⟩
  rfl

theorem tau_injective : Function.Injective tau := by
  intro p q h
  have := congrArg tauInv h
  simpa using this

@[simp]
theorem onPlane_tau (p : ℤ × ℤ × ℤ) : onPlane (tau p) ↔ onPlane p := by
  rcases p with ⟨i, j, l⟩
  dsimp [onPlane, tau]
  omega

@[simp]
theorem onPlane_tauInv (p : ℤ × ℤ × ℤ) : onPlane (tauInv p) ↔ onPlane p := by
  rcases p with ⟨i, j, l⟩
  dsimp [onPlane, tauInv]
  omega

/-- The component of `p` fixed to `-n` on row `n` in direction `sigma`. -/
def rowComp : Dir → ℤ × ℤ × ℤ → ℤ
  | .x, p => p.1
  | .y, p => p.2.1
  | .z, p => p.2.2

/-- The coordinate `s` along a row in direction `sigma`: `j` for `x`, `l` for `y`, `i` for `z`. -/
def rowCoord : Dir → ℤ × ℤ × ℤ → ℤ
  | .x, p => p.2.1
  | .y, p => p.2.2
  | .z, p => p.1

/-- The third component of `p` relative to direction `sigma`. -/
def thirdComp : Dir → ℤ × ℤ × ℤ → ℤ
  | .x, p => p.2.2
  | .y, p => p.1
  | .z, p => p.2.1

@[simp]
theorem rowComp_tau (σ : Dir) (p : ℤ × ℤ × ℤ) : rowComp σ.next (tau p) = rowComp σ p := by
  cases σ <;> rcases p with ⟨i, j, l⟩ <;> rfl

@[simp]
theorem rowCoord_tau (σ : Dir) (p : ℤ × ℤ × ℤ) : rowCoord σ.next (tau p) = rowCoord σ p := by
  cases σ <;> rcases p with ⟨i, j, l⟩ <;> rfl

@[simp]
theorem thirdComp_tau (σ : Dir) (p : ℤ × ℤ × ℤ) : thirdComp σ.next (tau p) = thirdComp σ p := by
  cases σ <;> rcases p with ⟨i, j, l⟩ <;> rfl

/-- Predicate that `p` lies on row `n` in direction `sigma` inside `Pi`. -/
def onRow (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) : Prop :=
  onPlane p ∧ rowComp σ p = -(n : ℤ)

instance (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) : Decidable (onRow σ n p) := by
  unfold onRow
  infer_instance

@[simp]
theorem onRow_tau (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) :
    onRow σ.next n (tau p) ↔ onRow σ n p := by
  unfold onRow
  rw [onPlane_tau, rowComp_tau]

@[simp]
theorem onRow_origin_iff (σ : Dir) (n : ℕ) : onRow σ n (0, 0, 0) ↔ n = 0 := by
  cases σ <;> dsimp [onRow, onPlane, rowComp] <;> omega

/-- Valid coordinate range `-n - kappa n ≤ s ≤ 2n - kappa n` for `Lambda_sigma(n)`. -/
def validCoord (n : ℕ) (s : ℤ) : Prop :=
  -(n : ℤ) - (kappa n : ℤ) ≤ s ∧ s ≤ 2 * (n : ℤ) - (kappa n : ℤ)

instance (n : ℕ) (s : ℤ) : Decidable (validCoord n s) := by
  unfold validCoord
  infer_instance

/-- Zero-based index parametrization `k ↦ k - n - kappa n` of the `3n + 1` coordinates. -/
def coordOfIdx (n k : ℕ) : ℤ := (k : ℤ) - (n : ℤ) - (kappa n : ℤ)

theorem validCoord_coordOfIdx_iff (n k : ℕ) : validCoord n (coordOfIdx n k) ↔ k ≤ 3 * n := by
  unfold validCoord coordOfIdx
  omega

theorem exists_idx_of_validCoord {n : ℕ} {s : ℤ} (hs : validCoord n s) :
    ∃ k : ℕ, k ≤ 3 * n ∧ coordOfIdx n k = s := by
  unfold validCoord at hs
  refine ⟨(s + (n : ℤ) + (kappa n : ℤ)).toNat, by omega, ?_⟩
  unfold coordOfIdx
  omega

/-- Parametrized lattice point on row `n` in the `x` direction with coordinate `s`. -/
def lambdaX (n : ℕ) (s : ℤ) : ℤ × ℤ × ℤ := (-(n : ℤ), s, (n : ℤ) - s)

/-- Parametrized lattice point on row `n` in the `y` direction with coordinate `s`. -/
def lambdaY (n : ℕ) (s : ℤ) : ℤ × ℤ × ℤ := ((n : ℤ) - s, -(n : ℤ), s)

/-- Parametrized lattice point on row `n` in the `z` direction with coordinate `s`. -/
def lambdaZ (n : ℕ) (s : ℤ) : ℤ × ℤ × ℤ := (s, (n : ℤ) - s, -(n : ℤ))

/-- Parametrized lattice point on row `n` in direction `sigma` with coordinate `s`. -/
def lambdaPt : Dir → ℕ → ℤ → ℤ × ℤ × ℤ
  | .x, n, s => lambdaX n s
  | .y, n, s => lambdaY n s
  | .z, n, s => lambdaZ n s

/-- Parametrized lattice point on row `n` in direction `sigma` at index `k ∈ {0, ..., 3n}`. -/
def lambdaOfIdx (σ : Dir) (n k : ℕ) : ℤ × ℤ × ℤ :=
  lambdaPt σ n (coordOfIdx n k)

@[simp]
theorem tau_lambdaX (n : ℕ) (s : ℤ) : tau (lambdaX n s) = lambdaY n s := rfl

@[simp]
theorem tau_lambdaY (n : ℕ) (s : ℤ) : tau (lambdaY n s) = lambdaZ n s := rfl

@[simp]
theorem tau_lambdaZ (n : ℕ) (s : ℤ) : tau (lambdaZ n s) = lambdaX n s := rfl

@[simp]
theorem tau_lambdaPt (σ : Dir) (n : ℕ) (s : ℤ) :
    tau (lambdaPt σ n s) = lambdaPt σ.next n s := by
  cases σ <;> rfl

@[simp]
theorem onPlane_lambdaPt (σ : Dir) (n : ℕ) (s : ℤ) : onPlane (lambdaPt σ n s) := by
  cases σ <;> dsimp [lambdaPt, lambdaX, lambdaY, lambdaZ, onPlane] <;> omega

@[simp]
theorem rowComp_lambdaPt (σ : Dir) (n : ℕ) (s : ℤ) : rowComp σ (lambdaPt σ n s) = -(n : ℤ) := by
  cases σ <;> rfl

@[simp]
theorem rowCoord_lambdaPt (σ : Dir) (n : ℕ) (s : ℤ) : rowCoord σ (lambdaPt σ n s) = s := by
  cases σ <;> rfl

@[simp]
theorem onRow_lambdaPt (σ : Dir) (n : ℕ) (s : ℤ) : onRow σ n (lambdaPt σ n s) :=
  ⟨onPlane_lambdaPt σ n s, rowComp_lambdaPt σ n s⟩

theorem eq_lambdaPt_of_onRow {σ : Dir} {n : ℕ} {p : ℤ × ℤ × ℤ} (hp : onRow σ n p) :
    p = lambdaPt σ n (rowCoord σ p) := by
  rcases p with ⟨i, j, l⟩
  cases σ <;>
  · dsimp [onRow, onPlane, rowComp] at hp
    dsimp [lambdaPt, lambdaX, lambdaY, lambdaZ, rowCoord]
    ext <;> dsimp <;> omega

/-- Membership predicate for `Lambda_sigma(n)`. -/
def inLambdaDir (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) : Prop :=
  onRow σ n p ∧ validCoord n (rowCoord σ p)

instance (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) : Decidable (inLambdaDir σ n p) := by
  unfold inLambdaDir
  infer_instance

/-- Membership predicate for `Lambda_x(n)`. -/
def inLambdaX (n : ℕ) (p : ℤ × ℤ × ℤ) : Prop := inLambdaDir .x n p

/-- Membership predicate for `Lambda_y(n)`. -/
def inLambdaY (n : ℕ) (p : ℤ × ℤ × ℤ) : Prop := inLambdaDir .y n p

/-- Membership predicate for `Lambda_z(n)`. -/
def inLambdaZ (n : ℕ) (p : ℤ × ℤ × ℤ) : Prop := inLambdaDir .z n p

/-- Membership predicate for the full selected set `Lambda = ⋃_{sigma, n ≤ T_{H-1}} Lambda_sigma(n)`. -/
def inLambda (H : ℕ) (p : ℤ × ℤ × ℤ) : Prop :=
  ∃ σ : Dir, ∃ n ≤ tri (H - 1), inLambdaDir σ n p

@[simp]
theorem inLambdaDir_tau (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) :
    inLambdaDir σ.next n (tau p) ↔ inLambdaDir σ n p := by
  unfold inLambdaDir
  rw [onRow_tau, rowCoord_tau]

theorem inLambda_tau (H : ℕ) (p : ℤ × ℤ × ℤ) : inLambda H (tau p) ↔ inLambda H p := by
  constructor
  · rintro ⟨σ, n, hn, hp⟩
    refine ⟨σ.prev, n, hn, ?_⟩
    have h := (inLambdaDir_tau σ.prev n p).mp
    rw [Dir.next_prev] at h
    exact h hp
  · rintro ⟨σ, n, hn, hp⟩
    exact ⟨σ.next, n, hn, (inLambdaDir_tau σ n p).mpr hp⟩

theorem inLambdaDir_lambdaPt_iff (σ : Dir) (n : ℕ) (s : ℤ) :
    inLambdaDir σ n (lambdaPt σ n s) ↔ validCoord n s := by
  unfold inLambdaDir
  simp

theorem inLambdaDir_lambdaOfIdx_iff (σ : Dir) (n k : ℕ) :
    inLambdaDir σ n (lambdaOfIdx σ n k) ↔ k ≤ 3 * n := by
  unfold lambdaOfIdx
  rw [inLambdaDir_lambdaPt_iff, validCoord_coordOfIdx_iff]

theorem inLambdaDir_iff_exists_s (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) :
    inLambdaDir σ n p ↔ ∃ s : ℤ, validCoord n s ∧ p = lambdaPt σ n s := by
  constructor
  · intro hp
    exact ⟨rowCoord σ p, hp.2, eq_lambdaPt_of_onRow hp.1⟩
  · rintro ⟨s, hs, rfl⟩
    exact (inLambdaDir_lambdaPt_iff σ n s).mpr hs

theorem inLambdaDir_iff_exists_idx (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) :
    inLambdaDir σ n p ↔ ∃ k : ℕ, k ≤ 3 * n ∧ p = lambdaOfIdx σ n k := by
  rw [inLambdaDir_iff_exists_s]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨k, hk, rfl⟩ := exists_idx_of_validCoord hs
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨coordOfIdx n k, (validCoord_coordOfIdx_iff n k).mpr hk, rfl⟩

/-- Integer weight `mu(n) - s` of a point on row `n` with coordinate `s`. -/
def weightLambdaZ (n : ℕ) (s : ℤ) : ℤ := (muWeight n : ℤ) - s

/-- Natural-number weight `w_lambda = mu(n) - s` of a point in `Lambda_sigma(n)`. -/
def weightLambda (n : ℕ) (s : ℤ) : ℕ := ((muWeight n : ℤ) - s).toNat

theorem weightLambdaZ_ge {n : ℕ} {s : ℤ} (hs : validCoord n s) :
    (gWeight n + kappa n : ℤ) ≤ weightLambdaZ n s := by
  unfold weightLambdaZ muWeight
  unfold validCoord at hs
  omega

theorem weightLambdaZ_pos {n : ℕ} {s : ℤ} (hs : validCoord n s) :
    1 ≤ weightLambdaZ n s := by
  have h1 := weightLambdaZ_ge hs
  have hk := kappa_pos n
  omega

theorem coe_weightLambda {n : ℕ} {s : ℤ} (hs : validCoord n s) :
    (weightLambda n s : ℤ) = (muWeight n : ℤ) - s := by
  have hpos := weightLambdaZ_pos hs
  unfold weightLambda weightLambdaZ at *
  omega

/-- Lemma `lem:rows` (part 1a): `w_lambda ≥ g(n) + kappa(n)`. -/
theorem weightLambda_ge {n : ℕ} {s : ℤ} (hs : validCoord n s) :
    gWeight n + kappa n ≤ weightLambda n s := by
  have h1 := weightLambdaZ_ge hs
  have h2 := coe_weightLambda hs
  unfold weightLambdaZ at h1
  omega

/-- Lemma `lem:rows` (part 1a): `w_lambda ≥ 1`. -/
theorem weightLambda_pos {n : ℕ} {s : ℤ} (hs : validCoord n s) :
    1 ≤ weightLambda n s := by
  have h1 := weightLambda_ge hs
  have hk := kappa_pos n
  omega

theorem weightLambda_coordOfIdx {n k : ℕ} (hk : k ≤ 3 * n) :
    weightLambda n (coordOfIdx n k) = gWeight n + 3 * n + kappa n - k := by
  have hs : validCoord n (coordOfIdx n k) := (validCoord_coordOfIdx_iff n k).mpr hk
  have hcoe := coe_weightLambda hs
  have hrhs : (muWeight n : ℤ) - coordOfIdx n k =
      ((gWeight n : ℤ) + 2 * (n : ℤ)) - ((k : ℤ) - (n : ℤ) - (kappa n : ℤ)) := by
    rfl
  omega

/-! ## Section 3: Lemma `lem:rows`, shifted exponents, and Corollary `cor:disjoint` -/

theorem row_add_kappa_le_tri {H n : ℕ} (hH : 1 ≤ H) (hn : n ≤ tri (H - 1)) :
    n + kappa n ≤ tri H := by
  have hk : kappa n ≤ H := by
    calc kappa n ≤ kappa (tri (H - 1)) := kappa_mono hn
      _ = H := kappa_tri_pred hH
  have htri := tri_pred_add hH
  omega

/-- Lemma `lem:rows` (part 1b): for `n ≤ T_{H-1}`, all components of `lambdaX n s` are `≥ -T_H`. -/
theorem lambdaX_comp_ge_neg_tri {H n : ℕ} {s : ℤ}
    (hH : 1 ≤ H) (hn : n ≤ tri (H - 1)) (hs : validCoord n s) :
    -(tri H : ℤ) ≤ (lambdaX n s).1 ∧
    -(tri H : ℤ) ≤ (lambdaX n s).2.1 ∧
    -(tri H : ℤ) ≤ (lambdaX n s).2.2 := by
  have hnk := row_add_kappa_le_tri hH hn
  have htri := tri_pred_add hH
  have hkpos := kappa_pos n
  unfold validCoord at hs
  unfold lambdaX
  refine ⟨?_, ?_, ?_⟩ <;> dsimp <;> omega

/-- Lemma `lem:rows` (part 1b) in any direction `sigma`: all components are `≥ -T_H`. -/
theorem inLambdaDir_comp_ge_neg_tri {H n : ℕ} {σ : Dir} {p : ℤ × ℤ × ℤ}
    (hH : 1 ≤ H) (hn : n ≤ tri (H - 1)) (hp : inLambdaDir σ n p) :
    -(tri H : ℤ) ≤ p.1 ∧ -(tri H : ℤ) ≤ p.2.1 ∧ -(tri H : ℤ) ≤ p.2.2 := by
  have hp' := eq_lambdaPt_of_onRow hp.1
  rw [hp']
  have hx := lambdaX_comp_ge_neg_tri hH hn hp.2
  cases σ
  · exact hx
  · unfold lambdaPt lambdaY
    unfold lambdaX at hx
    exact ⟨hx.2.2, hx.1, hx.2.1⟩
  · unfold lambdaPt lambdaZ
    unfold lambdaX at hx
    exact ⟨hx.2.1, hx.2.2, hx.1⟩

theorem inLambda_comp_ge_neg_tri {H : ℕ} {p : ℤ × ℤ × ℤ}
    (hH : 1 ≤ H) (hp : inLambda H p) :
    -(tri H : ℤ) ≤ p.1 ∧ -(tri H : ℤ) ≤ p.2.1 ∧ -(tri H : ℤ) ≤ p.2.2 := by
  rcases hp with ⟨σ, n, hn, hdir⟩
  exact inLambdaDir_comp_ge_neg_tri hH hn hdir

theorem row_le_tri_of_inLambda {H n : ℕ} {σ : Dir} {p : ℤ × ℤ × ℤ}
    (hH : 1 ≤ H) (hp : inLambda H p) (hrow : onRow σ n p) :
    n ≤ tri H := by
  have hc := inLambda_comp_ge_neg_tri hH hp
  cases σ <;> dsimp [onRow, rowComp] at hrow <;> omega

/-- Nonnegative shifted monomial exponent triple `(L + i, L + j, L + l)`. -/
def shiftExp (L : ℕ) (p : ℤ × ℤ × ℤ) : ℕ × ℕ × ℕ :=
  (((L : ℤ) + p.1).toNat, ((L : ℤ) + p.2.1).toNat, ((L : ℤ) + p.2.2).toNat)

@[simp]
theorem shiftExp_origin (L : ℕ) : shiftExp L (0, 0, 0) = (L, L, L) := by
  unfold shiftExp
  simp

theorem shiftExp_tau (L : ℕ) (p : ℤ × ℤ × ℤ) :
    shiftExp L (tau p) = ((shiftExp L p).2.2, (shiftExp L p).1, (shiftExp L p).2.1) := by
  rcases p with ⟨i, j, l⟩
  rfl

theorem shiftExp_sum {L : ℕ} {p : ℤ × ℤ × ℤ}
    (hplane : onPlane p) (h1 : -(L : ℤ) ≤ p.1) (h2 : -(L : ℤ) ≤ p.2.1) (h3 : -(L : ℤ) ≤ p.2.2) :
    (shiftExp L p).1 + (shiftExp L p).2.1 + (shiftExp L p).2.2 = 3 * L := by
  unfold shiftExp
  unfold onPlane at hplane
  dsimp
  omega

theorem shiftExp_sum_of_inLambda {H : ℕ} {p : ℤ × ℤ × ℤ}
    (hH : 1 ≤ H) (hp : inLambda H p) :
    (shiftExp (tri H) p).1 + (shiftExp (tri H) p).2.1 + (shiftExp (tri H) p).2.2 = 3 * tri H := by
  rcases hp with ⟨σ, n, hn, hdir⟩
  have hc := inLambdaDir_comp_ge_neg_tri hH hn hdir
  exact shiftExp_sum hdir.1.1 hc.1 hc.2.1 hc.2.2

theorem shiftExp_row_x {L n : ℕ} {p : ℤ × ℤ × ℤ}
    (hrow : onRow .x n p) (hn : n ≤ L) (h2 : -(L : ℤ) ≤ p.2.1) (h3 : -(L : ℤ) ≤ p.2.2) :
    (shiftExp L p).1 = L - n ∧
    (shiftExp L p).2.1 + (shiftExp L p).2.2 = 2 * L + n := by
  dsimp [onRow, onPlane, rowComp] at hrow
  dsimp [shiftExp]
  omega

theorem shiftExp_x_ge_of_pos {L : ℕ} {p : ℤ × ℤ × ℤ} (hp : 1 ≤ p.1) :
    3 * L + 3 ≤ 3 * (shiftExp L p).1 := by
  dsimp [shiftExp]
  omega

/-- Lemma `lem:rows` (part 2): characterization of `lambdaX n s` lying on row `m` in direction `y`. -/
theorem lambdaX_onRow_y_iff (n m : ℕ) (s : ℤ) :
    onRow .y m (lambdaX n s) ↔ s = -(m : ℤ) := by
  unfold onRow onPlane rowComp lambdaX
  dsimp
  omega

theorem lambdaX_row_y_bound {n m : ℕ} {s : ℤ}
    (hs : validCoord n s) (hy : onRow .y m (lambdaX n s)) :
    m ≤ n + kappa n := by
  rw [lambdaX_onRow_y_iff] at hy
  unfold validCoord at hs
  omega

theorem lambdaX_row_y_coord {n m : ℕ} {s : ℤ} (hy : onRow .y m (lambdaX n s)) :
    rowCoord .y (lambdaX n s) = (n : ℤ) + (m : ℤ) := by
  rw [lambdaX_onRow_y_iff] at hy
  unfold rowCoord lambdaX
  dsimp
  omega

theorem lambdaX_row_y_weight_eq {n m : ℕ} {s : ℤ}
    (hs : validCoord n s) (hy : onRow .y m (lambdaX n s)) :
    (weightLambda n s : ℤ) + rowCoord .y (lambdaX n s) - (muWeight m : ℤ) =
      (phiWeight n : ℤ) - (gWeight m : ℤ) := by
  have hcoe := coe_weightLambda hs
  have hcoord := lambdaX_row_y_coord hy
  rw [lambdaX_onRow_y_iff] at hy
  unfold phiWeight muWeight at *
  omega

theorem lambdaX_row_y_weight_nonneg {n m : ℕ} {s : ℤ}
    (hs : validCoord n s) (hy : onRow .y m (lambdaX n s)) :
    0 ≤ (weightLambda n s : ℤ) + rowCoord .y (lambdaX n s) - (muWeight m : ℤ) := by
  rw [lambdaX_row_y_weight_eq hs hy]
  have hm := lambdaX_row_y_bound hs hy
  have h1 : gWeight m ≤ gWeight (n + kappa n) := gWeight_mono hm
  have h2 : gWeight (n + kappa n) ≤ phiWeight n := gWeight_add_kappa_le_phi n
  omega

theorem lambdaX_row_y_weight_pos_of_le {n m : ℕ} {s : ℤ}
    (hs : validCoord n s) (hy : onRow .y m (lambdaX n s)) (hmn : m ≤ n) :
    0 < (weightLambda n s : ℤ) + rowCoord .y (lambdaX n s) - (muWeight m : ℤ) := by
  rw [lambdaX_row_y_weight_eq hs hy]
  cases n with
  | zero =>
    rw [lambdaX_onRow_y_iff] at hy
    unfold validCoord at hs
    simp only [kappa_zero] at hs
    omega
  | succ k =>
    have h1 : gWeight m ≤ gWeight (k + 1) := gWeight_mono hmn
    unfold phiWeight
    omega

/-- Lemma `lem:rows` (part 3): characterization of `lambdaX n s` lying on row `m` in direction `z`. -/
theorem lambdaX_onRow_z_iff (n m : ℕ) (s : ℤ) :
    onRow .z m (lambdaX n s) ↔ s = (n : ℤ) + (m : ℤ) := by
  unfold onRow onPlane rowComp lambdaX
  dsimp
  omega

theorem lambdaX_row_z_bound {n m : ℕ} {s : ℤ}
    (hs : validCoord n s) (hz : onRow .z m (lambdaX n s)) :
    m + kappa n ≤ n := by
  rw [lambdaX_onRow_z_iff] at hz
  unfold validCoord at hs
  omega

theorem lambdaX_row_z_coord (n : ℕ) (s : ℤ) :
    rowCoord .z (lambdaX n s) = -(n : ℤ) := rfl

theorem lambdaX_row_z_weight_eq {n m : ℕ} {s : ℤ}
    (hs : validCoord n s) (hz : onRow .z m (lambdaX n s)) :
    (weightLambda n s : ℤ) + rowCoord .z (lambdaX n s) - (muWeight m : ℤ) =
      (gWeight n : ℤ) - (phiWeight m : ℤ) := by
  have hcoe := coe_weightLambda hs
  rw [lambdaX_onRow_z_iff] at hz
  unfold rowCoord lambdaX phiWeight muWeight at *
  dsimp at *
  omega

theorem lambdaX_row_z_weight_pos {n m : ℕ} {s : ℤ}
    (hs : validCoord n s) (hz : onRow .z m (lambdaX n s)) :
    0 < (weightLambda n s : ℤ) + rowCoord .z (lambdaX n s) - (muWeight m : ℤ) := by
  rw [lambdaX_row_z_weight_eq hs hz]
  have hmb := lambdaX_row_z_bound hs hz
  have hdecomp := tri_add_remTri n
  have hr := remTri_lt n
  have hk := kappa_pos n
  have hmlt : m < tri (kappa n - 1) := by omega
  have hkm : kappa m ≤ kappa n - 1 := by
    by_contra hgt
    have hle : kappa n - 1 ≤ kappa m - 1 := by omega
    have h1 : tri (kappa n - 1) ≤ tri (kappa m - 1) := tri_mono hle
    have h2 := tri_kappa_pred_le m
    omega
  have hstep : m + kappa m + 1 ≤ n := by omega
  have hphi : phiWeight m < gWeight (m + kappa m + 1) := phi_lt_gWeight_add_kappa_succ m
  have hg : gWeight (m + kappa m + 1) ≤ gWeight n := gWeight_mono hstep
  omega

/-- The linear-system exponent `epsilon_{sigma, n}(p) = w + rowCoord sigma p - mu(n)` in `Z`. -/
def rowEpsZ (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) (w : ℕ) : ℤ :=
  (w : ℤ) + rowCoord σ p - (muWeight n : ℤ)

/-- Natural-number version of `epsilon_{sigma, n}(p)`. -/
def rowEps (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) (w : ℕ) : ℕ :=
  (rowEpsZ σ n p w).toNat

@[simp]
theorem rowEpsZ_tau (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) (w : ℕ) :
    rowEpsZ σ.next n (tau p) w = rowEpsZ σ n p w := by
  unfold rowEpsZ
  rw [rowCoord_tau]

@[simp]
theorem rowEps_tau (σ : Dir) (n : ℕ) (p : ℤ × ℤ × ℤ) (w : ℕ) :
    rowEps σ.next n (tau p) w = rowEps σ n p w := by
  unfold rowEps
  rw [rowEpsZ_tau]

@[simp]
theorem rowEpsZ_origin (σ : Dir) : rowEpsZ σ 0 (0, 0, 0) 0 = 0 := by
  cases σ <;> rfl

@[simp]
theorem rowEps_origin (σ : Dir) : rowEps σ 0 (0, 0, 0) 0 = 0 := by
  cases σ <;> rfl

theorem rowEpsZ_self_eq_zero {σ : Dir} {n : ℕ} {p : ℤ × ℤ × ℤ} (hp : inLambdaDir σ n p) :
    rowEpsZ σ n p (weightLambda n (rowCoord σ p)) = 0 := by
  unfold rowEpsZ
  rw [coe_weightLambda hp.2]
  omega

theorem rowEps_self_eq_zero {σ : Dir} {n : ℕ} {p : ℤ × ℤ × ℤ} (hp : inLambdaDir σ n p) :
    rowEps σ n p (weightLambda n (rowCoord σ p)) = 0 := by
  unfold rowEps
  rw [rowEpsZ_self_eq_zero hp]
  rfl

private theorem rowEpsZ_from_x {σ' : Dir} {n m : ℕ} {p : ℤ × ℤ × ℤ}
    (hne : Dir.x ≠ σ') (hp : inLambdaDir .x n p) (hrow : onRow σ' m p) :
    0 ≤ rowEpsZ σ' m p (weightLambda n (rowCoord .x p)) ∧
    (m ≤ n → 0 < rowEpsZ σ' m p (weightLambda n (rowCoord .x p))) := by
  have hpeq := eq_lambdaPt_of_onRow hp.1
  change p = lambdaX n (rowCoord .x p) at hpeq
  set s := rowCoord .x p
  rw [hpeq] at hrow ⊢
  cases σ' with
  | x => exact absurd rfl hne
  | y =>
    exact ⟨lambdaX_row_y_weight_nonneg hp.2 hrow, lambdaX_row_y_weight_pos_of_le hp.2 hrow⟩
  | z =>
    have hpos := lambdaX_row_z_weight_pos hp.2 hrow
    exact ⟨le_of_lt hpos, fun _ => hpos⟩

/-- Equation `eq:row-comparison`: for `p in Lambda_sigma(n)` on row `m` in a different direction
`sigma'`, `w_p + s' - mu(m) ≥ 0`, with strict positivity whenever `m ≤ n`. -/
theorem row_comparison {σ σ' : Dir} {n m : ℕ} {p : ℤ × ℤ × ℤ}
    (hne : σ ≠ σ') (hp : inLambdaDir σ n p) (hrow : onRow σ' m p) :
    0 ≤ rowEpsZ σ' m p (weightLambda n (rowCoord σ p)) ∧
    (m ≤ n → 0 < rowEpsZ σ' m p (weightLambda n (rowCoord σ p))) := by
  cases σ with
  | x => exact rowEpsZ_from_x hne hp hrow
  | y =>
    have hne' : Dir.x ≠ σ'.prev := by
      intro h
      apply hne
      have := congrArg Dir.next h
      simpa using this
    have hp' : inLambdaDir .x n (tauInv p) := by
      have h := (inLambdaDir_tau .x n (tauInv p)).mp
      rw [Dir.next_x, tau_tauInv] at h
      exact h hp
    have hrow' : onRow σ'.prev m (tauInv p) := by
      have h := (onRow_tau σ'.prev m (tauInv p)).mp
      rw [Dir.next_prev, tau_tauInv] at h
      exact h hrow
    have hc : rowCoord .x (tauInv p) = rowCoord .y p := by
      have h := rowCoord_tau .x (tauInv p)
      simpa using h.symm
    have heps :
        rowEpsZ σ'.prev m (tauInv p) (weightLambda n (rowCoord .x (tauInv p))) =
        rowEpsZ σ' m p (weightLambda n (rowCoord .y p)) := by
      rw [hc]
      have h := rowEpsZ_tau σ'.prev m (tauInv p) (weightLambda n (rowCoord .y p))
      simpa using h.symm
    rw [← heps]
    exact rowEpsZ_from_x hne' hp' hrow'
  | z =>
    have hne' : Dir.x ≠ σ'.next := by
      intro h
      apply hne
      have := congrArg Dir.prev h
      simpa using this
    have hp' : inLambdaDir .x n (tau p) := by
      have h := (inLambdaDir_tau .z n p).mpr hp
      simpa [Dir.next] using h
    have hrow' : onRow σ'.next m (tau p) := (onRow_tau σ' m p).mpr hrow
    have hc : rowCoord .x (tau p) = rowCoord .z p := by
      simpa [Dir.next] using rowCoord_tau .z p
    have heps :
        rowEpsZ σ'.next m (tau p) (weightLambda n (rowCoord .x (tau p))) =
        rowEpsZ σ' m p (weightLambda n (rowCoord .z p)) := by
      rw [hc]
      exact rowEpsZ_tau σ' m p (weightLambda n (rowCoord .z p))
    rw [← heps]
    exact rowEpsZ_from_x hne' hp' hrow'

theorem rowEpsZ_nonneg {σ σ' : Dir} {n m : ℕ} {p : ℤ × ℤ × ℤ}
    (hp : inLambdaDir σ' m p) (hrow : onRow σ n p) :
    0 ≤ rowEpsZ σ n p (weightLambda m (rowCoord σ' p)) := by
  by_cases hdir : σ' = σ
  · subst hdir
    have hnm : m = n := by
      have h1 := hp.1.2
      have h2 := hrow.2
      omega
    subst hnm
    rw [rowEpsZ_self_eq_zero hp]
  · exact (row_comparison hdir hp hrow).1

theorem coe_rowEps {σ σ' : Dir} {n m : ℕ} {p : ℤ × ℤ × ℤ}
    (hp : inLambdaDir σ' m p) (hrow : onRow σ n p) :
    (rowEps σ n p (weightLambda m (rowCoord σ' p)) : ℤ) =
      rowEpsZ σ n p (weightLambda m (rowCoord σ' p)) := by
  have hnn := rowEpsZ_nonneg hp hrow
  unfold rowEps
  omega

/-- Block-lower-triangularity criterion for `prop:system`:
if an unknown `p in Lambda_{sigma'}(m)` occurs on row `n` in direction `sigma`,
and either `n < m` or (`n = m` and `sigma ≠ sigma'`), then `epsilon_{sigma, n}(p) ≥ 1`. -/
theorem rowEps_pos_of_ne_of_le {σ σ' : Dir} {n m : ℕ} {p : ℤ × ℤ × ℤ}
    (hne : σ' ≠ σ) (hp : inLambdaDir σ' m p) (hrow : onRow σ n p) (hnm : n ≤ m) :
    1 ≤ rowEps σ n p (weightLambda m (rowCoord σ' p)) := by
  have hpos := (row_comparison hne hp hrow).2 hnm
  have hcoe := coe_rowEps hp hrow
  omega

theorem rowEps_pos_of_lt {σ σ' : Dir} {n m : ℕ} {p : ℤ × ℤ × ℤ}
    (hp : inLambdaDir σ' m p) (hrow : onRow σ n p) (hnm : n < m) :
    1 ≤ rowEps σ n p (weightLambda m (rowCoord σ' p)) := by
  have hne : σ' ≠ σ := by
    intro heq
    subst heq
    have h1 := hp.1.2
    have h2 := hrow.2
    omega
  exact rowEps_pos_of_ne_of_le hne hp hrow (le_of_lt hnm)

theorem lt_of_rowEps_eq_zero_of_ne {σ σ' : Dir} {n m : ℕ} {p : ℤ × ℤ × ℤ}
    (hne : σ' ≠ σ) (hp : inLambdaDir σ' m p) (hrow : onRow σ n p)
    (hzero : rowEps σ n p (weightLambda m (rowCoord σ' p)) = 0) :
    m < n := by
  by_contra hle
  have hpos := rowEps_pos_of_ne_of_le hne hp hrow (by omega)
  omega

/-- Diagonal-block shifted binomial upper parameter `L + s = (L - n - kappa n) + k`. -/
theorem shift_coordOfIdx_eq {H n k : ℕ} (hH : 1 ≤ H) (hn : n ≤ tri (H - 1)) :
    ((tri H : ℤ) + coordOfIdx n k).toNat = (tri H - n - kappa n) + k := by
  have hnk := row_add_kappa_le_tri hH hn
  unfold coordOfIdx
  omega

/-- Corollary `cor:disjoint` (part 1): the sets `Lambda_sigma(n)` are pairwise disjoint. -/
theorem lambdaDir_disjoint {σ σ' : Dir} {n m : ℕ} {p : ℤ × ℤ × ℤ}
    (h1 : inLambdaDir σ n p) (h2 : inLambdaDir σ' m p) :
    σ = σ' ∧ n = m := by
  by_cases hdir : σ = σ'
  · subst hdir
    have hcomp1 := h1.1.2
    have hcomp2 := h2.1.2
    exact ⟨rfl, by omega⟩
  · exfalso
    have hc1 := row_comparison hdir h1 h2.1
    have hc2 := row_comparison (Ne.symm hdir) h2 h1.1
    have hw1 := coe_weightLambda h1.2
    have hw2 := coe_weightLambda h2.2
    unfold rowEpsZ at hc1 hc2
    have heq : (muWeight n : ℤ) - rowCoord σ p = (muWeight m : ℤ) - rowCoord σ' p := by omega
    by_cases hmn : m ≤ n
    · have hpos := hc1.2 hmn
      omega
    · have hpos := hc2.2 (by omega)
      omega

/-- Corollary `cor:disjoint` (part 2): `Lambda_sigma(n)` omits the origin `(0, 0, 0)`. -/
theorem origin_not_inLambdaDir (σ : Dir) (n : ℕ) : ¬ inLambdaDir σ n (0, 0, 0) := by
  intro hp
  have hn : n = 0 := (onRow_origin_iff σ n).mp hp.1
  subst hn
  have hvc := hp.2
  cases σ <;> unfold validCoord rowCoord at hvc <;> simp only [kappa_zero] at hvc <;> omega

theorem origin_not_inLambda (H : ℕ) : ¬ inLambda H (0, 0, 0) := by
  rintro ⟨σ, n, _, hp⟩
  exact origin_not_inLambdaDir σ n hp

theorem lambdaOfIdx_inj {σ σ' : Dir} {n m k k' : ℕ}
    (hk : k ≤ 3 * n) (hk' : k' ≤ 3 * m)
    (heq : lambdaOfIdx σ n k = lambdaOfIdx σ' m k') :
    σ = σ' ∧ n = m ∧ k = k' := by
  have h1 : inLambdaDir σ n (lambdaOfIdx σ n k) :=
    (inLambdaDir_lambdaOfIdx_iff σ n k).mpr hk
  have h2 : inLambdaDir σ' m (lambdaOfIdx σ n k) := by
    rw [heq]
    exact (inLambdaDir_lambdaOfIdx_iff σ' m k').mpr hk'
  obtain ⟨rfl, rfl⟩ := lambdaDir_disjoint h1 h2
  have hcoord := congrArg (rowCoord σ) heq
  simp only [lambdaOfIdx, rowCoord_lambdaPt] at hcoord
  unfold coordOfIdx at hcoord
  exact ⟨rfl, rfl, by omega⟩

theorem lambdaOfIdx_ne_origin {σ : Dir} {n k : ℕ} (hk : k ≤ 3 * n) :
    lambdaOfIdx σ n k ≠ (0, 0, 0) := by
  intro h
  have h1 := (inLambdaDir_lambdaOfIdx_iff σ n k).mpr hk
  rw [h] at h1
  exact origin_not_inLambdaDir σ n h1

/-! ## Section 4: Exponent and remainder bounds for `prop:PH` -/

/-- Strict positivity of `L + mu(n) - h` for `n ≤ T_{H-1}` and `h ≤ 3n` (`prop:PH`). -/
theorem three_mul_lt_tri_add_muWeight {H n : ℕ} (hH : 1 ≤ H) (hn : n ≤ tri (H - 1)) :
    3 * n < tri H + muWeight n := by
  have htri := tri_pred_add hH
  unfold muWeight
  omega

/-- Exact natural-number exponent split `w + (u - h) = (L + mu(n) - h) + epsilon_{sigma, n}(p)`
used to factor `t^{L + mu(n) - h}` out of the divisibility sum in `prop:PH`. -/
theorem weight_add_shift_sub_eq {H n m h : ℕ} {σ σ' : Dir} {p : ℤ × ℤ × ℤ}
    (hH : 1 ≤ H) (hn : n ≤ tri (H - 1)) (hm : m ≤ tri (H - 1)) (hh : h ≤ 3 * n)
    (hp : inLambdaDir σ' m p) (hrow : onRow σ n p)
    (hhu : h ≤ ((tri H : ℤ) + rowCoord σ p).toNat) :
    weightLambda m (rowCoord σ' p) + (((tri H : ℤ) + rowCoord σ p).toNat - h) =
      (tri H + muWeight n - h) + rowEps σ n p (weightLambda m (rowCoord σ' p)) := by
  have hc := inLambdaDir_comp_ge_neg_tri hH hm hp
  have hcoord_ge : -(tri H : ℤ) ≤ rowCoord σ p := by
    cases σ <;> unfold rowCoord <;> [exact hc.2.1; exact hc.2.2; exact hc.1]
  have hlt := three_mul_lt_tri_add_muWeight hH hn
  have hcoe := coe_rowEps hp hrow
  unfold rowEpsZ at hcoe
  omega

/-- Origin case of the natural-number exponent split in `prop:PH` (`n = 0, h = 0`). -/
theorem origin_shift_eq (σ : Dir) (H : ℕ) :
    0 + (((tri H : ℤ) + rowCoord σ (0, 0, 0)).toNat - 0) =
      (tri H + muWeight 0 - 0) + rowEps σ 0 (0, 0, 0) 0 := by
  cases σ <;> simp [rowCoord]

private theorem rowCoord_le_two_mul_from_x {σ : Dir} {m n : ℕ} {p : ℤ × ℤ × ℤ}
    (hne : Dir.x ≠ σ) (hp : inLambdaDir .x m p) (hrow : onRow σ n p) (hmn : m ≤ n) :
    rowCoord σ p ≤ 2 * (n : ℤ) := by
  have hpeq := eq_lambdaPt_of_onRow hp.1
  change p = lambdaX m (rowCoord .x p) at hpeq
  rw [hpeq] at hrow ⊢
  cases σ with
  | x => exact absurd rfl hne
  | y =>
    rw [lambdaX_row_y_coord hrow]
    omega
  | z =>
    rw [lambdaX_row_z_coord]
    omega

/-- For `p in Lambda_{sigma'}(m)` on row `n ≥ m` in a different direction `sigma`,
its coordinate on that row is at most `2n`. -/
theorem rowCoord_le_two_mul_of_ne_of_le {σ σ' : Dir} {m n : ℕ} {p : ℤ × ℤ × ℤ}
    (hne : σ' ≠ σ) (hp : inLambdaDir σ' m p) (hrow : onRow σ n p) (hmn : m ≤ n) :
    rowCoord σ p ≤ 2 * (n : ℤ) := by
  cases σ' with
  | x => exact rowCoord_le_two_mul_from_x hne hp hrow hmn
  | y =>
    have hne' : Dir.x ≠ σ.prev := by
      intro h
      apply hne
      have := congrArg Dir.next h
      simpa using this
    have hp' : inLambdaDir .x m (tauInv p) := by
      have h := (inLambdaDir_tau .x m (tauInv p)).mp
      rw [Dir.next_x, tau_tauInv] at h
      exact h hp
    have hrow' : onRow σ.prev n (tauInv p) := by
      have h := (onRow_tau σ.prev n (tauInv p)).mp
      rw [Dir.next_prev, tau_tauInv] at h
      exact h hrow
    have hc : rowCoord σ.prev (tauInv p) = rowCoord σ p := by
      have h := rowCoord_tau σ.prev (tauInv p)
      simpa using h.symm
    rw [← hc]
    exact rowCoord_le_two_mul_from_x hne' hp' hrow' hmn
  | z =>
    have hne' : Dir.x ≠ σ.next := by
      intro h
      apply hne
      have := congrArg Dir.prev h
      simpa using this
    have hp' : inLambdaDir .x m (tau p) := by
      have h := (inLambdaDir_tau .z m p).mpr hp
      simpa [Dir.next] using h
    have hrow' : onRow σ.next n (tau p) := (onRow_tau σ n p).mpr hrow
    have hc : rowCoord σ.next (tau p) = rowCoord σ p := rowCoord_tau σ p
    rw [← hc]
    exact rowCoord_le_two_mul_from_x hne' hp' hrow' hmn

/-- Remainder row weight bound (`prop:PH`): `w_p ≥ g(n)` for `p in Lambda_{sigma'}(m)`
on row `n ≥ m` in a different direction `sigma`. -/
theorem gWeight_le_weight_of_ne_of_le {σ σ' : Dir} {m n : ℕ} {p : ℤ × ℤ × ℤ}
    (hne : σ' ≠ σ) (hp : inLambdaDir σ' m p) (hrow : onRow σ n p) (hmn : m ≤ n) :
    gWeight n ≤ weightLambda m (rowCoord σ' p) := by
  have hrc := (row_comparison hne hp hrow).1
  have hbd := rowCoord_le_two_mul_of_ne_of_le hne hp hrow hmn
  unfold rowEpsZ muWeight at hrc
  omega

/-- Remainder precision bound (`prop:PH`): every point of `Lambda` on row `n > T_{H-1}`
in any direction `sigma` has weight at least `Gamma_H`. -/
theorem Gamma_le_weight_of_gt_tri_pred {H m n : ℕ} {σ σ' : Dir} {p : ℤ × ℤ × ℤ}
    (hH : 1 ≤ H) (hm : m ≤ tri (H - 1)) (hn : tri (H - 1) < n)
    (hp : inLambdaDir σ' m p) (hrow : onRow σ n p) :
    Gamma H ≤ weightLambda m (rowCoord σ' p) := by
  have hne : σ' ≠ σ := by
    intro heq
    subst heq
    have h1 := hp.1.2
    have h2 := hrow.2
    omega
  have hg1 : Gamma H = gWeight (tri (H - 1)) := (gWeight_tri_pred H hH).symm
  have hg2 : gWeight (tri (H - 1)) ≤ gWeight n := gWeight_mono (le_of_lt hn)
  have hg3 : gWeight n ≤ weightLambda m (rowCoord σ' p) :=
    gWeight_le_weight_of_ne_of_le hne hp hrow (by omega)
  omega

/-! ## Section 5: Elementary parameter choice for `thm:weak` -/

private theorem exists_pow_bounds {p T : ℕ} (hp : 2 ≤ p) (hT : 2 ≤ T) :
    ∃ e : ℕ, 1 ≤ e ∧ T ≤ p ^ e ∧ p ^ (e - 1) < T := by
  induction T with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · refine ⟨1, le_refl 1, ?_, ?_⟩
      · simp
        omega
      · simp
        omega
    · obtain ⟨e, he, hle, hlt⟩ := ih (by omega)
      by_cases h : m + 1 ≤ p ^ e
      · exact ⟨e, he, h, by omega⟩
      · refine ⟨e + 1, by omega, ?_, by simp only [Nat.add_sub_cancel]; omega⟩
        have hpeq : p ^ e = m := by omega
        calc
          m + 1 ≤ p ^ e + p ^ e := by omega
          _ = 2 * p ^ e := by omega
          _ ≤ p * p ^ e := Nat.mul_le_mul_right (p ^ e) hp
          _ = p ^ (e + 1) := by rw [pow_succ']

private theorem lt_of_pow_lt_pow {p a b : ℕ} (hp : 2 ≤ p) (h : p ^ a < p ^ b) : a < b := by
  by_contra hle
  have hba : b ≤ a := by omega
  have hpow : p ^ b ≤ p ^ a := Nat.pow_le_pow_right (by omega) hba
  omega

/-- Elementary parameter selection for `prop:map` and `thm:weak` in arbitrary prime-power base
`p ≥ 2`, using only natural-number arithmetic. -/
theorem exists_params_for_weak_base (p ell M E : ℕ)
    (hp : 2 ≤ p) (hell : 1 ≤ ell) (hM : 1 ≤ M) :
    ∃ H e : ℕ, 3 ≤ H ∧ E ≤ e ∧
      ell * (3 * tri H + 4) ≤ p ^ e - 1 ∧
      M * p ^ e ≤ Gamma H := by
  have _ := hM
  let K : ℕ := M * p * ell
  let H : ℕ := max (p ^ E + 4) (4 * K + 10)
  have hH1 : p ^ E + 4 ≤ H := le_max_left _ _
  have hH2 : 4 * K + 10 ≤ H := le_max_right _ _
  have hHge10 : 10 ≤ H := by omega
  have hHge3 : 3 ≤ H := by omega
  let T : ℕ := ell * (3 * tri H + 4) + 1
  have htriH : H ≤ tri H := le_tri H
  have hTge2 : 2 ≤ T := by
    have : 1 * (3 * tri H + 4) ≤ ell * (3 * tri H + 4) := Nat.mul_le_mul_right _ hell
    omega
  obtain ⟨e, he1, hTle, hltT⟩ := exists_pow_bounds hp hTge2
  refine ⟨H, e, hHge3, ?_, ?_, ?_⟩
  · have hpElt : p ^ E < p ^ e := by
      have h1 : 1 * (3 * tri H + 4) ≤ ell * (3 * tri H + 4) := Nat.mul_le_mul_right _ hell
      omega
    exact le_of_lt (lt_of_pow_lt_pow hp hpElt)
  · omega
  · have hpred_le : p ^ (e - 1) ≤ ell * (3 * tri H + 4) := by omega
    have hpe_le : p ^ e ≤ p * (ell * (3 * tri H + 4)) := by
      have hpow : p ^ e = p * p ^ (e - 1) := by
        cases e with
        | zero => omega
        | succ d => rw [pow_succ']; simp
      rw [hpow]
      exact Nat.mul_le_mul_left p hpred_le
    have hMpe : M * p ^ e ≤ K * (3 * tri H + 4) := by
      calc
        M * p ^ e ≤ M * (p * (ell * (3 * tri H + 4))) := Nat.mul_le_mul_left M hpe_le
        _ = K * (3 * tri H + 4) := by
          dsimp [K]
          rw [Nat.mul_assoc, Nat.mul_assoc]
    have htwo_tri : 2 * tri H = H * (H + 1) := two_mul_tri H
    have htwo_Gamma : 2 * Gamma H = H * (H - 1) * (H - 2) := two_mul_Gamma H
    have h2lhs : 2 * (M * p ^ e) ≤ K * (3 * H * (H + 1) + 8) := by
      calc
        2 * (M * p ^ e) ≤ 2 * (K * (3 * tri H + 4)) := Nat.mul_le_mul_left 2 hMpe
        _ = K * (3 * (2 * tri H) + 8) := by nlinarith
        _ = K * (3 * H * (H + 1) + 8) := by rw [htwo_tri, ← Nat.mul_assoc 3 H (H + 1)]
    have hquad : 3 * H * (H + 1) + 8 ≤ 4 * H * (H - 1) := by
      cases hH : H with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        nlinarith
    have h2bound : K * (3 * H * (H + 1) + 8) ≤ 2 * Gamma H := by
      rw [htwo_Gamma]
      have hstep1 : K * (3 * H * (H + 1) + 8) ≤ K * (4 * H * (H - 1)) :=
        Nat.mul_le_mul_left K hquad
      have hstep2 : 4 * K ≤ H - 2 := by omega
      have hstep3 : (4 * K) * (H * (H - 1)) ≤ (H - 2) * (H * (H - 1)) :=
        Nat.mul_le_mul_right (H * (H - 1)) hstep2
      have hre1 : K * (4 * H * (H - 1)) = (4 * K) * (H * (H - 1)) := by nlinarith
      have hre2 : (H - 2) * (H * (H - 1)) = H * (H - 1) * (H - 2) := by nlinarith
      omega
    omega

/-- Elementary parameter selection for `thm:weak` in characteristic `2` (`q = 2^e`). -/
theorem exists_params_for_weak (ell M E : ℕ) (hell : 1 ≤ ell) (hM : 1 ≤ M) :
    ∃ H e : ℕ, 3 ≤ H ∧ E ≤ e ∧
      ell * (3 * tri H + 4) ≤ 2 ^ e - 1 ∧
      M * 2 ^ e ≤ Gamma H :=
  exists_params_for_weak_base 2 ell M E (by omega) hell hM

end Conjectures.Cuts.Refute1c83ec0f1012b38d0190a112
