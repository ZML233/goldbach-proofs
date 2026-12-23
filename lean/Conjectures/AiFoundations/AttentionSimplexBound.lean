import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Simplexbound
variable {d : ℕ}
abbrev V (d : ℕ) := Fin d → ℝ
def dot (x y : V d) := ∑ i, x i * y i

theorem comm (x y : V d) : dot x y = dot y x := by
  simp only [dot, mul_comm]

@[simp] theorem plus_l (x y z : V d) : dot (x+y) z = dot x z + dot y z := by
  simp [dot, add_mul, Finset.sum_add_distrib]
@[simp] theorem plus_r (x y z : V d) : dot x (y+z) = dot x y + dot x z := by
  simp [dot, mul_add, Finset.sum_add_distrib]
@[simp] theorem minus_l (x y z : V d) : dot (x-y) z = dot x z - dot y z := by
  simp [dot, sub_mul, Finset.sum_sub_distrib]
@[simp] theorem minus_r (x y z : V d) : dot x (y-z) = dot x y - dot x z := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]
@[simp] theorem sm_l (c : ℝ) (x y : V d) : dot (c • x) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]
@[simp] theorem sm_r (c : ℝ) (x y : V d) : dot x (c • y) = c * dot x y := by
  rw [comm, sm_l, comm y]

theorem cauchy {x y : V d} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : dot x x = r^2) (hy : dot y y = s^2) : dot x y ≤ r*s := by
  have h : dot x y ^ 2 ≤ dot x x * dot y y := by
    simpa only [dot, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [hx, hy, ← mul_pow] at h
  exact le_of_sq_le_sq h (mul_nonneg hr hs)

theorem unit_le {x y : V d} (hx : dot x x = 1) (hy : dot y y = 1) : dot x y ≤ 1 := by
  simpa using cauchy (r:=1) (s:=1) (x:=x) (y:=y) (by norm_num) (by norm_num)
    (by simpa using hx) (by simpa using hy)

theorem nonneg (x : V d) : 0 ≤ dot x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _
theorem centered {n : ℕ} (P : Fin n → V d) : 0 ≤ ∑ i, ∑ j, dot (P i) (P j) := by
  let c := fun l => ∑ i, P i l
  have h : (∑ i, ∑ j, dot (P i) (P j)) = dot c c := by
    unfold dot c
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm (f:=fun l i => ∑ j, P i l * P j l)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [h]
  exact nonneg _

variable {n : ℕ}
def cap (g : ℝ) (i j : Fin n) : ℝ := 4*(1-g) + if i = j then 4*g else 0

theorem capsum (n : ℕ) (g : ℝ) :
    (∑ i : Fin n, ∑ j, cap g i j) = 4*n*((n:ℝ)-g*(n-1)) := by
  simp [cap,Finset.sum_add_distrib]
  ring

theorem point {Q K : Fin n → V d} {g : ℝ}
    (hq : ∀ i, dot (Q i) (Q i) = 1) (hk : ∀ i, dot (K i) (K i) = 1)
    (gap : ∀ i j, i ≠ j → g ≤ dot (Q i) (K i) - dot (Q i) (K j))
    (i j : Fin n) : dot (Q i + K i) (Q j + K j) ≤ cap g i j := by
  have bi := unit_le (hq i) (hk i)
  unfold cap
  split
  · subst j
    simp only [plus_l,plus_r,hq,hk,comm (K i) (Q i)]
    linarith
  · rename_i h
    have bj := unit_le (hq j) (hk j)
    have hs := nonneg ((Q i - K i) - (Q j - K j))
    simp only [minus_l,minus_r,plus_l,plus_r,hq,hk] at hs ⊢
    linarith only [hs,bi,bj,gap i j h,gap j i (Ne.symm h),
      comm (Q i) (K i),comm (Q j) (K j),comm (Q i) (K j),comm (Q j) (K i),
      comm (Q i) (Q j),comm (K i) (K j)]
end Simplexbound
open Simplexbound

theorem Conjectures.AiFoundations.AttentionSimplexBound : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    g * ((n : ℝ) - 1) ≤ n) := by
  intro n d hn _ Q K g
  dsimp only
  intro hq hk gap
  let U := fun i => Q i + K i
  have h : ∀ i j, dot (U i) (U j) ≤ cap g i j := point (Q:=Q) (K:=K) hq hk gap
  have row : ∀ i, (∑ j, dot (U i) (U j)) ≤ ∑ j, cap g i j :=
    fun i => Finset.sum_le_sum fun j _ => h i j
  have total := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row i
  have hs := (centered U).trans total
  rw [capsum] at hs
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs (by positivity))
