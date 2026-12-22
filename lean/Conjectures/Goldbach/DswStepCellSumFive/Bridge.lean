import Conjectures.Goldbach.DswStepCellSumFive.Range
namespace FiveGrid
open Finset
def B (i d : ℕ) : ℚ :=
  if i+1 ≤ 2*d then 7200/(i : ℚ) else max (7200/(i : ℚ)) (71*7200/(125*(d : ℚ)))
def corner (i j s t : ℕ) :=
  let u := (s : ℚ)/7200
  let v := (t : ℚ)/7200
  |u*v-c*(u+v)+r-g i*(v-1/3)-g j*(u-1/3)|
def W (j i : ℕ) :=
  let d := 7200 - 2*(j+1)
  let b := 7200 - 2*(i+1)
  let F := corner i j
  ⌈(10:ℚ)^23 * 6*71 * B i d * B j b * (F i j + F (i+1) j + F i (j+1) + F (i+1) (j+1)) /
    (125 * (d:ℚ)^2 * (if i=j then 2 else 1))⌉₊

lemma Bval {i d : ℕ} (hi : 0 < i) (hd : 0 < d) :
    B i d = 7200 * num i d / (den i d : ℚ) := by
  have hip : (0:ℚ) < i := by positivity
  have hdp : (0:ℚ) < d := by positivity
  unfold B num den
  split
  · simp
  split
  next h =>
    rw [max_eq_left]
    · simp
    rw [div_le_div_iff₀ (by positivity) hip]
    have h' : 71*(i:ℚ) ≤ 125*d := by exact_mod_cast h
    linarith
  next h =>
    rw [max_eq_right]
    · push_cast; ring
    rw [div_le_div_iff₀ hip (by positivity)]
    have h' : 125*(d:ℚ) < 71*i := by exact_mod_cast lt_of_not_ge h
    linarith

lemma denpos {i d : ℕ} (hi : 0 < i) (hd : 0 < d) : 0 < den i d := by
  unfold den; split_ifs <;> omega

lemma absval (x y : ℕ) : (absDiff x y : ℚ) = |(x:ℚ)-y| := by
  unfold absDiff
  rcases le_total x y with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

lemma corn {i j : ℕ} (hi : 2699 ≤ i) (hj : 2540 ≤ j) (hj' : j < 2835)
    (s t : ℕ) (hs : 2400 ≤ s) :
    corner i j s t = (J (G j) s t : ℚ) / (10000000 * 7200^2) := by
  have hi0 : g i = 0 := by unfold g; dsimp only; rw [if_neg (by omega)]
  unfold corner J
  dsimp only
  rw [hi0, valid_aux 2540 295 j correct hj hj',absval, ← abs_of_pos
    (by norm_num : (0:ℚ) < 10000000 * 7200^2), ← abs_div]
  congr 1
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs]
  unfold c r
  push_cast
  ring

lemma round_up (p q : ℕ) (hq : 0 < q) : ⌈(p:ℚ)/q⌉₊ ≤ (p+q-1)/q := by
  rw [Nat.ceil_le, div_le_iff₀ (by positivity : (0:ℚ) < q)]
  have h := Nat.mod_add_div (p+q-1) q
  have hm := Nat.mod_lt (p+q-1) hq
  have hle : p ≤ (p+q-1)/q * q := by rw [Nat.mul_comm]; omega
  exact_mod_cast hle
end FiveGrid
