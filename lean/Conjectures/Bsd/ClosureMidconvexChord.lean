import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

private lemma discreteSecant23 (F : ℕ → ℝ)
    (h : ∀ i : ℕ, F (i+1) + F (i+1) ≤ F i + F (i+1+1)) (m n : ℕ) (hmn : m ≤ n) :
    (n:ℝ) * (F m - F 0) ≤ (m:ℝ) * (F n - F 0) := by
  have hd : Monotone (fun i => F (i+1) - F i) := by
    apply monotone_nat_of_le_succ
    intro i
    linarith [h i]
  have hb (j r : ℕ) (hr : r ≤ j) :
      F r - F 0 ≤ (r:ℝ) * (F (j+1) - F j) := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h₁ := ih (Nat.le_of_succ_le hr)
      have h₂ : F (r+1) - F r ≤ F (j+1) - F j := hd (Nat.le_of_succ_le hr)
      rw [Nat.cast_succ]
      linarith
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    rw [Nat.cast_succ]
    linarith [hb j m hj]

theorem Conjectures.Bsd.ClosureMidconvexChord : (by classical exact ∀ {a x y z : ℚ} {f : ℚ → ℝ} (h : ∀ ⦃u t : ℚ⦄, a ≤ u → 0 < t → f (u + t) + f (u + t) ≤ f u + f (u + t + t)) (hx : a ≤ x) (hxy : x ≤ y) (hyz : y ≤ z), (z - (x : ℝ)) * (f y - f x) ≤ (y - (x : ℝ)) * (f z - f x)) := by
  intro a x y z f h hx hxy hyz
  rcases lt_or_eq_of_le (hxy.trans hyz) with hzx | hzx
  · let q : ℚ := (y-x)/(z-x)
    have hd : 0 < z-x := sub_pos.mpr hzx
    have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxy) hd.le
    have hq₁ : q ≤ 1 := (div_le_one hd).mpr (sub_le_sub hyz (le_refl x))
    let m := q.num.toNat
    let n := q.den
    have hn : 0 < (n:ℚ) := Nat.cast_pos.mpr q.den_pos
    have hm : (m:ℚ) = (q.num:ℚ) := by
      have e : (m:ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
      exact_mod_cast e
    have he : (m:ℚ) / n = q := by rw [hm]; exact q.num_div_den
    have hmn : m ≤ n := by
      have hh : (m:ℚ) ≤ n := (div_le_one hn).mp (he.le.trans hq₁)
      exact_mod_cast hh
    let t : ℚ := (z-x)/n
    have ht : 0 < t := div_pos hd hn
    have hmt : (m:ℚ)*t = y-x := by
      calc
        _ = (m:ℚ)/n * (z-x) := by unfold t; ring
        _ = _ := by rw [he]; exact div_mul_cancel₀ _ hd.ne'
    have hnt : (n:ℚ)*t = z-x := by unfold t; field_simp
    let F := fun i : ℕ => f (x + i*t)
    have step (i : ℕ) : F (i+1)+F (i+1) ≤ F i+F (i+1+1) := by
      have h₁ (j : ℕ) : x + ((j+1:ℕ):ℚ)*t = x+j*t+t := by push_cast; ring
      have hu : a ≤ x+i*t := hx.trans (le_add_of_nonneg_right (by positivity))
      simp only [F,h₁]
      exact h hu ht
    have hF := mul_le_mul_of_nonneg_right (discreteSecant23 F step m n hmn)
      (show 0 ≤ (t:ℝ) by exact_mod_cast ht.le)
    have hm' : (m:ℝ)*(t:ℝ) = (y:ℝ)-x := by exact_mod_cast hmt
    have hn' : (n:ℝ)*(t:ℝ) = (z:ℝ)-x := by exact_mod_cast hnt
    have hmF : F m = f y := by simp [F,hmt]
    have hnF : F n = f z := by simp [F,hnt]
    have hzF : F 0 = f x := by simp [F]
    rw [hmF,hnF,hzF] at hF
    rw [← hm',← hn']
    linarith
  · have hxy' : x = y := le_antisymm hxy (hyz.trans hzx.ge)
    subst y
    subst z
    simp
