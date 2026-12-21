import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Steps
import Conjectures.TwinPrimes.OddtwinHatSquareTransfer.Square

namespace Hat
open Finset
open scoped Classical
noncomputable section

private lemma average_sub {m : ℕ} (alpha : Fin m → ℝ) (ha : (∑ r, alpha r) = 1)
    (A : ℝ) (B : Fin m → Fin m → ℝ) :
    A - (∑ r, ∑ t, alpha r * alpha t * B r t) =
      ∑ r, ∑ t, alpha r * alpha t * (A - B r t) := by
  have hnorm : (∑ r, ∑ t, alpha r * alpha t * A) = A := by
    simp only [← sum_mul, ← mul_sum, ha, mul_one, one_mul]
  simp only [mul_sub, sum_sub_distrib, hnorm]

private lemma joint_sum {F : Type} [Field F] [Fintype F] {m : ℕ}
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (f : Fin m → Multiset ℕ → Multiset ℕ → ℝ) :
    joint κ n s h (fun x y => ∑ r, f r x y) = ∑ r, joint κ n s h (f r) := by
  unfold joint
  rw [← mul_sum]
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  split <;> simp_all

private lemma joint_scale {F : Type} [Field F] [Fintype F]
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F)
    (c : ℝ) (f g : Multiset ℕ → ℝ) :
    joint κ n s h (fun x y => c * (f x * g y)) = c * emp κ n s h f g := by
  unfold joint emp
  rw [mul_left_comm c]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  split <;> simp_all

private lemma expansion {F : Type} [Field F] [Fintype F]
    (i j a b : ℕ) (cutX cutY gap : ℝ) {m : ℕ} (height d alpha : Fin m → ℝ)
    (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :
    joint κ n s h (signed i j a b cutX cutY gap height d alpha n) =
      ∑ r, ∑ t, alpha r * alpha t *
        emp κ n s h (keep (max (d r) (d t)) (plain i a cutX) n)
          (piece j b cutY (height r) (height t) gap n) := by
  let G (r t : Fin m) (x y : Multiset ℕ) := alpha r * alpha t *
    (keep (max (d r) (d t)) (plain i a cutX) n x * piece j b cutY (height r) (height t) gap n y)
  have heq : signed i j a b cutX cutY gap height d alpha n =
      fun x y => ∑ r, ∑ t, G r t x y := by
    funext x y
    exact signed_eq i j a b cutX cutY gap height d alpha n x y
  rw [heq, joint_sum κ n s h (fun r x y => ∑ t, G r t x y)]
  refine sum_congr rfl fun r _ => ?_
  rw [joint_sum κ n s h (G r)]
  refine sum_congr rfl fun t _ => ?_
  exact joint_scale κ n s h (alpha r * alpha t) _ _

set_option maxHeartbeats 900000 in
lemma sum_steps (F : Type) [Field F] [Fintype F] (h2 : (2:F) ≠ 0)
    (i j a b : ℕ) (cutX cutY gap : ℝ) {m : ℕ} (height d alpha : Fin m → ℝ)
    (hx : 0 < cutX) (hy : 0 < cutY) (hg : 0 < gap)
    (hxl : cutX < (j:ℝ)/7200) (hxe : cutX + 2*(((j:ℝ)+1)/7200) < 1)
    (hyl : cutY < (i:ℝ)/7200) (hye : cutY + 2*(((i:ℝ)+1)/7200) < 1)
    (hheight : ∀ r, gap ≤ height r ∧ height r < cutY)
    (ha : (∑ r, alpha r) = 1)
    (hd : ∀ r t, 0 < max (d r) (d t) ∧ max (d r) (d t) < (j:ℝ)/7200 ∧
      max (d r) (d t) + 2*(((j:ℝ)+1)/7200+height r+height t) < 1) :
    Vanish (F:=F) (fun κ n s h =>
      emp κ n s h (plain i a 0 n) (plain j b 0 n) -
        joint κ n s h (signed i j a b cutX cutY gap height d alpha n)) := by
  let B (r t : Fin m) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
    emp κ n s h (keep (max (d r) (d t)) (plain i a cutX) n)
      (piece j b cutY (height r) (height t) gap n)
  let E (r t : Fin m) (κ : ℝ) (n : ℕ) (s : Fˣ) (h : Polynomial F) :=
    alpha r * alpha t * (emp κ n s h (plain i a 0 n) (plain j b 0 n) - B r t κ n s h)
  have hev (r t : Fin m) : Vanish (E r t) :=
    van_mul (alpha r * alpha t)
      (steps F h2 i j a b cutX cutY gap (height r) (height t) (max (d r) (d t))
        hx hy hg hxl hxe hyl hye (hheight r).1 (hheight t).1 (hheight r).2 (hheight t).2
        (hd r t).1 (hd r t).2.1 (hd r t).2.2)
  have hs := van_sum (F:=F) (fun r κ n s h => ∑ t, E r t κ n s h)
    (fun r => van_sum (E r) (hev r))
  have heq : (fun κ n (s : Fˣ) h => emp κ n s h (plain i a 0 n) (plain j b 0 n) -
      joint κ n s h (signed i j a b cutX cutY gap height d alpha n)) =
      fun κ n s h => ∑ r, ∑ t, E r t κ n s h := by
    funext κ n s h
    rw [expansion]
    exact average_sub alpha ha _ (fun r t => B r t κ n s h)
  rw [heq]
  exact hs

end
end Hat
