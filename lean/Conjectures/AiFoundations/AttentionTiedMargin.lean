import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace TiedMargin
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

-- Reflection across the hyperplane orthogonal to the paired key can only
-- increase the margin when the original paired inner product is negative.
theorem orient {n : ℕ} (Q K : Fin n → V d) (g : ℝ)
    (hq : ∀ i, dot (Q i) (Q i) = 1) (hk : ∀ i, dot (K i) (K i) = 1)
    (gap : ∀ i j, i ≠ j → g ≤ dot (Q i) (K i) - dot (Q i) (K j)) :
    ∃ P : Fin n → V d, (∀ i, dot (P i) (P i) = 1) ∧ (∀ i, 0 ≤ dot (P i) (K i)) ∧
      ∀ i j, i ≠ j → g ≤ dot (P i) (K i) - dot (P i) (K j) := by
  refine ⟨fun i => if 0 ≤ dot (Q i) (K i) then Q i else
      Q i - (2 * dot (Q i) (K i)) • K i, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hq i
    · simp only [minus_l,minus_r,sm_l,sm_r,hq,hk,comm (K i) (Q i)]
      ring
  · intro i
    dsimp only
    split
    · assumption
    · simp only [minus_l,sm_l,hk]
      linarith
  · intro i j hij
    dsimp only
    split
    · exact gap i j hij
    · rename_i neg
      simp only [minus_l,sm_l,hk]
      nlinarith [gap i j hij, unit_le (hk i) (hk j)]

-- r and t are the lengths of the sums, s and u the lengths of the differences.
theorem radii {a b r s t u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 < r) (ht : 0 < t) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hr' : r^2 = 2+2*a) (ht' : t^2 = 2+2*b)
    (hs' : s^2 = 2-2*a) (hu' : u^2 = 2-2*b) :
    r*t ≤ 4 ∧ 2*(a+b)+s*u ≤ r*t := by
  have hsum : r*t+s*u ≤ 4 := by nlinarith [sq_nonneg (r-t), sq_nonneg (s-u)]
  refine ⟨by linarith [mul_nonneg hs hu], ?_⟩
  have h : (r*t-s*u)*(r*t+s*u) = 8*(a+b) := by
    rw [mul_comm (r*t-s*u), ← sq_sub_sq, mul_pow, mul_pow, hr', ht', hs', hu']
    ring
  have hpos : 0 < r*t+s*u := add_pos_of_pos_of_nonneg (mul_pos hr ht) (mul_nonneg hs hu)
  apply le_of_mul_le_mul_right _ hpos
  linarith only [h, mul_le_mul_of_nonneg_left hsum (add_nonneg ha hb)]

noncomputable def R (x y : V d) := Real.sqrt (2 + 2*dot x y)
noncomputable def S (x y : V d) := Real.sqrt (2 - 2*dot x y)
noncomputable def X (x y : V d) := (R x y)⁻¹ • (x+y)

theorem rpos {x y : V d} (a : 0 ≤ dot x y) : 0 < R x y :=
  Real.sqrt_pos_of_pos (by linarith)
theorem rsq {x y : V d} (a : 0 ≤ dot x y) : (R x y)^2 = 2+2*dot x y :=
  Real.sq_sqrt (by linarith)
theorem ssq {x y : V d} (hx : dot x x = 1) (hy : dot y y = 1) :
    (S x y)^2 = 2-2*dot x y :=
  Real.sq_sqrt (by linarith [unit_le hx hy])
theorem diffsq {x y : V d} (hx : dot x x = 1) (hy : dot y y = 1) :
    dot (x-y) (x-y) = (S x y)^2 := by
  simp only [minus_l,minus_r,hx,hy,comm y x,ssq hx hy]
  ring

theorem Xunit {x y : V d} (hx : dot x x = 1) (hy : dot y y = 1)
    (a : 0 ≤ dot x y) : dot (X x y) (X x y) = 1 := by
  have h : dot (x+y) (x+y) = (R x y)^2 := by
    simp only [plus_l,plus_r,hx,hy,comm y x,rsq a]
    ring
  have hp := rpos a
  rw [X, sm_l, sm_r, h]
  field_simp

theorem Xgap {x y u v : V d} {g : ℝ} (hg : 0 ≤ g)
    (hx : dot x x = 1) (hy : dot y y = 1) (hu : dot u u = 1) (hv : dot v v = 1)
    (a : 0 ≤ dot x y) (b : 0 ≤ dot u v)
    (hi : g ≤ dot x y - dot x v) (hj : g ≤ dot u v - dot u y) :
    g ≤ 1 - dot (X x y) (X u v) := by
  have hp := rpos a
  have hq := rpos b
  have hs : 0 ≤ S x y := Real.sqrt_nonneg _
  have ht : 0 ≤ S u v := Real.sqrt_nonneg _
  obtain ⟨bd,gap⟩ := radii a b hp hq hs ht (rsq a) (rsq b) (ssq hx hy) (ssq hu hv)
  have hdiff := cauchy hs ht (diffsq hx hy) (diffsq hu hv)
  have hsum : dot (x+y) (u+v) ≤ (1-g)*(R x y * R u v) := by
    simp only [minus_l,minus_r,plus_l,plus_r] at hdiff ⊢
    linarith only [comm y u,hi,hj,gap,hdiff,mul_le_mul_of_nonneg_left bd hg]
  rw [X, X, sm_l, sm_r, ← mul_assoc, ← mul_inv]
  rw [le_sub_comm, inv_mul_le_iff₀ (mul_pos hp hq), mul_comm (R x y * R u v)]
  exact hsum
end TiedMargin
open TiedMargin

theorem Conjectures.AiFoundations.AttentionTiedMargin : (by
  classical
  exact
    ∀ n d : ℕ, 2 ≤ n → 0 < d →
    ∀ Q K : Fin n → Fin d → ℝ, ∀ g : ℝ,
    let D := fun x y : Fin d → ℝ => ∑ l, x l * y l
    (∀ i, D (Q i) (Q i) = 1) → (∀ i, D (K i) (K i) = 1) →
    (∀ i j, i ≠ j → g ≤ D (Q i) (K i) - D (Q i) (K j)) →
    ∃ X : Fin n → Fin d → ℝ, (∀ i, D (X i) (X i) = 1) ∧
    ∀ i j, i ≠ j → g ≤ 1 - D (X i) (X j)) := by
  intro n d _ _ Q K g
  dsimp only
  intro hq hk gap
  by_cases hg : 0 ≤ g
  · obtain ⟨P,hp,a,sep⟩ := orient Q K g hq hk gap
    refine ⟨fun i => X (P i) (K i), fun i => Xunit (hp i) (hk i) (a i), ?_⟩
    intro i j hij
    exact Xgap hg (hp i) (hk i) (hp j) (hk j) (a i) (a j) (sep i j hij) (sep j i hij.symm)
  · refine ⟨K,hk,?_⟩
    intro i j _
    exact (le_of_not_ge hg).trans (sub_nonneg.mpr (unit_le (x:=K i) (y:=K j) (hk i) (hk j)))
