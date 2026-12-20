import Conjectures.Goldbach.BuchstabD1aMultibandL2c.Switch.FeeData

/- SPDX-License-Identifier: Apache-2.0
Accumulate the two numerators over a common denominator as the vertices
of a simplex are chosen. Shared initial vertices are evaluated once. The
recursion uses neither subtraction between rational terms nor division
by the individual vertex factors.
-/
open Finset
namespace EXBrick.SW613.Cones

structure Tally where
  m : ℕ
  x : ℕ
  y : ℕ
  near : Bool

namespace Tally

def start : Tally := ⟨1,0,0,true⟩

def push (s : Tally) (n p root : ℕ) : Tally :=
  let z := feeZ n p root
  ⟨s.m * z, s.x * z + s.m * feeX n p, s.y * z + s.m * feeY n p,
    s.near && decide (100 * feeGap n p ≤ 99 * numer n p 0)⟩

def charge (s : Tally) (n det : ℕ) : ℕ :=
  feeRound n det s.m (feeNum s.near s.x s.y) (feeDen s.near s.x s.y)

def consume (s : Tally) (n : ℕ) {k : ℕ} (ps roots : Fin k → ℕ) : Tally :=
  Nat.rec (motive := fun k => Tally → (Fin k → ℕ) → (Fin k → ℕ) → Tally)
    (fun s _ _ => s)
    (fun _ f t p r => f (t.push n (p 0) (r 0)) (fun i => p i.succ) (fun i => r i.succ))
    k s ps roots

theorem consume_zero (s : Tally) (n : ℕ) (ps roots : Fin 0 → ℕ) :
    s.consume n ps roots = s := rfl

theorem consume_step (s : Tally) (n : ℕ) {k : ℕ} (ps roots : Fin (k+1) → ℕ) :
    s.consume n ps roots = (s.push n (ps 0) (roots 0)).consume n
      (fun i => ps i.succ) (fun i => roots i.succ) := rfl

theorem consume_cons (s : Tally) (n p root : ℕ) {k : ℕ} (ps roots : Fin k → ℕ) :
    s.consume n (Fin.cons p ps) (Fin.cons root roots) = (s.push n p root).consume n ps roots := by
  rw [consume_step]
  simp only [Fin.cons_zero,Fin.cons_succ]

private theorem split_sum {k : ℕ} (z a : Fin (k+1) → ℕ) (h : 0 < z 0) :
    (∑ i, a i * ((∏ j, z j) / z i)) =
      a 0 * (∏ j : Fin k, z j.succ) +
      z 0 * ∑ i : Fin k, a i.succ * ((∏ j : Fin k, z j.succ) / z i.succ) := by
  rw [Fin.sum_univ_succ,Fin.prod_univ_succ,Nat.mul_div_cancel_left _ h,mul_sum]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hd : z i.succ ∣ ∏ j : Fin k, z j.succ := dvd_prod_of_mem _ hi
  rw [Nat.mul_div_assoc _ hd,mul_left_comm]

private theorem near_step (s : Bool) (x y m : ℕ) :
    (s && decide ((if x ≤ y then 0 else 1) + m = 0)) =
      ((s && decide (x ≤ y)) && decide (m = 0)) := by
  by_cases h : x ≤ y
  · simp [h]
  simp [h,Nat.add_eq_zero_iff]

private theorem consume_eq (n : ℕ) {k : ℕ} (s : Tally) (ps roots : Fin k → ℕ)
    (hz : ∀ i, 0 < feeZ n (ps i) (roots i)) :
    let M := ∏ i, feeZ n (ps i) (roots i)
    s.consume n ps roots =
      ⟨s.m * M, s.x * M + s.m * ∑ i, feeX n (ps i) * (M / feeZ n (ps i) (roots i)),
        s.y * M + s.m * ∑ i, feeY n (ps i) * (M / feeZ n (ps i) (roots i)),
        s.near && decide ((∑ i, if 100 * feeGap n (ps i) ≤ 99 * numer n (ps i) 0 then 0 else 1) =
          (0 : ℕ))⟩ := by
  induction k generalizing s with
  | zero =>
    simp [consume_zero]
  | succ k ih =>
    let z i := feeZ n (ps i) (roots i)
    have hx := split_sum z (fun i => feeX n (ps i)) (hz 0)
    have hy := split_sum z (fun i => feeY n (ps i)) (hz 0)
    dsimp only [z] at hx hy
    rw [consume_step,ih _ _ _ (fun i => hz i.succ)]
    dsimp only [push]
    rw [hx,hy,Fin.prod_univ_succ,Fin.sum_univ_succ (n := k),near_step]
    congr 1 <;> ring

theorem consume_charge (n det : ℕ) (ps roots : Fin (n+1) → ℕ)
    (hp : ∀ i, pointOK n (ps i) = true) (hd : ∀ i, dataOK n (ps i) (roots i) = true) :
    (Tally.start.consume n ps roots).charge n det = feeWord n ps roots det := by
  have hz (i : Fin (n+1)) : 0 < feeZ n (ps i) (roots i) :=
    Nat.mul_pos (by exact_mod_cast denom_pos (hp i)) (dataOK_spec (hd i)).1
  rw [consume_eq n _ ps roots hz]
  simp only [start,charge,feeWord,feeMod,feeSumTop,feeNear,feeProd_eq,feeSum_eq,
    one_mul,zero_mul,zero_add,Bool.true_and]

end Tally
end EXBrick.SW613.Cones
