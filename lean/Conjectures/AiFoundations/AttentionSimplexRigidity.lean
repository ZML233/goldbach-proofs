import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Simplexrigidity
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
end Simplexrigidity
open Simplexrigidity

theorem Conjectures.AiFoundations.AttentionSimplexRigidity : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    g * ((n : ℝ) - 1) = n →
    (∀ i, Q i = K i) ∧ (∀ i j, i ≠ j → D (K i) (K j) = 1 - g)) := by
  intro n d hn _ Q K g
  dsimp only
  intro hq hk gap
  let U := fun i => Q i + K i
  have h : ∀ i j, dot (U i) (U j) ≤ cap g i j := point (Q:=Q) (K:=K) hq hk gap
  have row : ∀ i, (∑ j, dot (U i) (U j)) ≤ ∑ j, cap g i j :=
    fun i => Finset.sum_le_sum fun j _ => h i j
  have total := Finset.sum_le_sum (s:=Finset.univ) fun i _ => row i
  intro tight
  have he : (∑ i, ∑ j, dot (U i) (U j)) = ∑ i : Fin n, ∑ j, cap g i j := by
    refine le_antisymm total ?_
    rw [capsum,tight,sub_self,mul_zero]
    exact centered U
  have eq : ∀ i j, dot (U i) (U j) = cap g i j := by
    intro i j
    have eri := (Finset.sum_eq_sum_iff_of_le (fun i _ => row i)).mp he i (Finset.mem_univ _)
    exact (Finset.sum_eq_sum_iff_of_le (fun j _ => h i j)).mp eri j (Finset.mem_univ _)
  change ∀ i, dot (Q i) (Q i) = 1 at hq
  change ∀ i, dot (K i) (K i) = 1 at hk
  have same : ∀ i, Q i = K i := by
    intro i
    have edi := eq i i
    simp only [U,cap,ite_true,plus_l,plus_r,hq,hk] at edi
    have hz : dot (Q i-K i) (Q i-K i) = 0 := by
      simp only [minus_l,minus_r,hq,hk]
      linarith
    have hnz : ∀ l ∈ Finset.univ, 0 ≤ (Q i-K i) l * (Q i-K i) l :=
      fun _ _ => mul_self_nonneg _
    funext l
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnz).mp hz l (Finset.mem_univ _)
    exact sub_eq_zero.mp (mul_self_eq_zero.mp hzero)
  refine ⟨same, ?_⟩
  intro i j hij
  have eij := eq i j
  simp only [U,cap,hij,↓reduceIte,same,plus_l,plus_r] at eij
  change dot (K i) (K j) = 1-g
  linarith
