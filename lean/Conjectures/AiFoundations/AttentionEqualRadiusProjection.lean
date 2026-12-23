import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace EqualProjection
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
end EqualProjection
open EqualProjection

theorem Conjectures.AiFoundations.AttentionEqualRadiusProjection : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∀ a : ℝ, 0 < a → (∀ i, (∑ l, ((Q i l + K i l)/2)^2) = a^2) →
    ∃ X : Fin n → Fin d → ℝ, (∀ i, D (X i) (X i) = 1) ∧
    ∀ i j, i ≠ j → g ≤ 1 - D (X i) (X j)) := by
  intro n d hn _ Q K g
  dsimp only
  intro hq hk gap a ha hr
  change ∀ i, dot (Q i) (Q i) = 1 at hq
  change ∀ i, dot (K i) (K i) = 1 at hk
  let U := fun i => Q i + K i
  have hu : ∀ i, dot (U i) (U i) = (2*a)^2 := by
    intro i
    have h : (∑ l, ((Q i l + K i l)/2)^2) = dot (U i) (U i) / 4 := by
      simp only [U,dot,Pi.add_apply,div_eq_mul_inv,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intros
      ring
    linarith [hr i]
  have bound : (2*a)^2 ≤ 4 := by
    let i : Fin n := ⟨0, by omega⟩
    rw [← hu i]
    simp only [U,plus_l,plus_r,comm (K i) (Q i)]
    linarith [unit_le (x:=Q i) (y:=K i) (hq i) (hk i), hq i, hk i]
  by_cases hg : 0 ≤ g
  · refine ⟨fun i => (2*a)⁻¹ • U i, ?_, ?_⟩
    · intro i
      change dot ((2*a)⁻¹ • U i) ((2*a)⁻¹ • U i) = 1
      rw [sm_l,sm_r,hu]
      field_simp
    · intro i j hij
      have hs := nonneg ((Q i - K i) - (Q j - K j))
      have e := hu i
      have f := hu j
      have target : dot (U i) (U j) ≤ (1-g)*(2*a)^2 := by
        simp only [U,minus_l,minus_r,plus_l,plus_r] at hs e f ⊢
        change ∀ i j, i ≠ j → g ≤ dot (Q i) (K i) - dot (Q i) (K j) at gap
        linarith only [hs,e,f,gap i j hij,gap j i hij.symm,mul_le_mul_of_nonneg_left bound hg,
          comm (Q i) (K i),comm (Q j) (K j),comm (Q i) (K j),comm (Q j) (K i),
          comm (Q i) (Q j),comm (K i) (K j)]
      change g ≤ 1 - dot ((2*a)⁻¹ • U i) ((2*a)⁻¹ • U j)
      rw [sm_l, sm_r, ← mul_assoc, ← mul_inv, ← sq, le_sub_comm,
        inv_mul_le_iff₀ (by positivity), mul_comm ((2*a)^2)]
      exact target
  · refine ⟨K,hk,fun i j _ => ?_⟩
    exact (le_of_not_ge hg).trans (sub_nonneg.mpr (unit_le (x:=K i) (y:=K j) (hk i) (hk j)))
