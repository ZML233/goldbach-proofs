import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.Cones

/- SPDX-License-Identifier: Apache-2.0
Projective arithmetic for the simplex upper bounds. Coordinates are in
millionths. The auxiliary positive roots are rounded down at scale 10^13.
All sums of reciprocals share the denominator feeMod.
-/
open Finset
noncomputable section
namespace EXBrick.SW613.Cones

def feeSum : (k : ℕ) → (Fin k → ℕ) → ℕ :=
  Nat.rec (motive := fun k => (Fin k → ℕ) → ℕ) (fun _ => 0)
    (fun k s f => s (fun i => f i.castSucc) + f (Fin.last k))

def feeProd : (k : ℕ) → (Fin k → ℕ) → ℕ :=
  Nat.rec (motive := fun k => (Fin k → ℕ) → ℕ) (fun _ => 1)
    (fun k s f => s (fun i => f i.castSucc) * f (Fin.last k))

theorem feeSum_eq (k : ℕ) (f : Fin k → ℕ) : feeSum k f = ∑ i, f i := by
  induction k with
  | zero => simp [feeSum]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← ih]
    rfl

theorem feeProd_eq (k : ℕ) (f : Fin k → ℕ) : feeProd k f = ∏ i, f i := by
  induction k with
  | zero => simp [feeProd]
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, ← ih]
    rfl

def feeTotal (n p : ℕ) : ℕ :=
  feeSum n (fun i => numer n p i.val) + 2 * numer n p 0

def feeGap (n p : ℕ) : ℕ := 613000 * denom n p - feeTotal n p

def feeX (n p : ℕ) : ℕ := 10000 * feeGap n p
def feeY (n p : ℕ) : ℕ := 10000 * numer n p 0 + denom n p

def dataOK (n p root : ℕ) : Bool :=
  decide (0 < root) && decide (feeTotal n p ≤ 613000 * denom n p) &&
  decide ((root * denom n p)^(n+2) ≤
    10000000^(n+2) * numer n p 0 ^ 2 * feeProd n (fun i => numer n p i.val))

def feeZ (n p root : ℕ) : ℕ := denom n p * root

def feeMod (n : ℕ) (ps roots : Fin (n+1) → ℕ) : ℕ :=
  feeProd (n+1) (fun i => feeZ n (ps i) (roots i))

def feeSumTop (n : ℕ) (ps roots : Fin (n+1) → ℕ) (top : ℕ → ℕ → ℕ) : ℕ :=
  let M := feeMod n ps roots
  feeSum (n+1) (fun i => top n (ps i) * (M / feeZ n (ps i) (roots i)))

def feeNear (n : ℕ) (ps : Fin (n+1) → ℕ) : Bool :=
  decide (feeSum (n+1) (fun i =>
    if 100 * feeGap n (ps i) ≤ 99 * numer n (ps i) 0 then 0 else 1) = 0)

def feeDen (b : Bool) (x y : ℕ) : ℕ := if b then x+y else 1

def feeLin (b : Bool) (x y : ℕ) : ℕ :=
  if b then (4010*x+9*(x+y))*y else 4010*x+9*y

def feeNum (b : Bool) (x y : ℕ) : ℕ :=
  min (feeLin b x y) (2252*y*feeDen b x y)

def feeRound (n det M top bot : ℕ) : ℕ :=
  (top * det * 10000000000000^(n+1) * 1000000000000000000) /
    (bot * 2 * M^2 * 1000000^n * (n+1).factorial) + 1

def feeWord (n : ℕ) (ps roots : Fin (n+1) → ℕ) (det : ℕ) : ℕ :=
  let x := feeSumTop n ps roots feeX
  let y := feeSumTop n ps roots feeY
  let b := feeNear n ps
  feeRound n det (feeMod n ps roots) (feeNum b x y) (feeDen b x y)

variable {n p r : ℕ}

theorem dataOK_spec (hd : dataOK n p r = true) :
    0 < r ∧ feeTotal n p ≤ 613000 * denom n p ∧
      (r * denom n p)^(n+2) ≤
        10000000^(n+2) * numer n p 0 ^ 2 * ∏ j : Fin n, numer n p j.val := by
  simp only [dataOK, Bool.and_eq_true, decide_eq_true_eq, feeProd_eq] at hd
  exact ⟨hd.1.1,hd.1.2,hd.2⟩

theorem feeNear_spec {ps : Fin (n+1) → ℕ} (h : feeNear n ps = true) (i : Fin (n+1)) :
    100 * feeGap n (ps i) ≤ 99 * numer n (ps i) 0 := by
  simp only [feeNear, decide_eq_true_eq, feeSum_eq, Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => Nat.zero_le _)] at h
  by_contra ht
  simpa [ht] using h i (mem_univ _)

theorem feeMod_pos {ps roots : Fin (n+1) → ℕ} (hp : ∀ i, pointOK n (ps i) = true)
    (hd : ∀ i, dataOK n (ps i) (roots i) = true) : 0 < feeMod n ps roots := by
  rw [feeMod, feeProd_eq]
  exact Finset.prod_pos fun i _ =>
    Nat.mul_pos (by exact_mod_cast denom_pos (hp i)) (dataOK_spec (hd i)).1

theorem feeZ_dvd (ps roots : Fin (n+1) → ℕ) (i : Fin (n+1)) :
    feeZ n (ps i) (roots i) ∣ feeMod n ps roots := by
  rw [feeMod, feeProd_eq]
  exact Finset.dvd_prod_of_mem _ (mem_univ i)

theorem feeY_pos {ps roots : Fin (n+1) → ℕ} (hp : ∀ i, pointOK n (ps i) = true)
    (hd : ∀ i, dataOK n (ps i) (roots i) = true) :
    0 < feeSumTop n ps roots feeY := by
  rw [feeSumTop, feeSum_eq]
  apply Finset.sum_pos
  · intro i _
    apply Nat.mul_pos
    · exact Nat.add_pos_right _ (by exact_mod_cast denom_pos (hp i))
    · have h := feeMod_pos hp hd
      have hh := Nat.mul_div_cancel' (feeZ_dvd ps roots i)
      rw [← hh] at h
      exact Nat.pos_of_mul_pos_left h
  · exact univ_nonempty

end EXBrick.SW613.Cones
end

