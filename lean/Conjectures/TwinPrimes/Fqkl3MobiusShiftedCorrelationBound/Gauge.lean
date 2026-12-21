import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Ring.Commute

/- Formal projection algebra. D acts as t d/dt plus the linear companion,
T acts as multiplication by gamma^3 t. E has image spanned by e0 over constants. -/
namespace Kl3Mill
variable {R : Type*} [Ring R]
def fall (D : R) : ℕ → R
  | 0 => 1
  | n+1 => (D - n) * fall D n

lemma fall_comm (D X : R) (h : Commute D X) (n : ℕ) : Commute D (fall X n) := by
  induction n with
  | zero => exact Commute.one_right _
  | succ n ih => exact (h.sub_right (Nat.cast_commute n D).symm).mul_right ih

lemma fall_split (D : R) (n : ℕ) : fall D (n+1) = fall (D-1) n * D := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall, ih, fall, Nat.cast_succ,
      show D-((n:R)+1) = D-1-n by noncomm_ring, mul_assoc]

lemma fall_slide (D T : R) (h : D*T = T*(D+1)) (n : ℕ) :
    fall (D-1) n * T = T * fall D n := by
  induction n with
  | zero => simp [fall]
  | succ n ih =>
    rw [fall, mul_assoc, ih, ← mul_assoc, fall, ← mul_assoc]
    rw [sub_mul _ _ T,sub_mul _ _ T,h,(Nat.cast_commute n T).eq]
    noncomm_ring

theorem projection_parameter (D T E : R) (h : D*T = T*(D+1)) (he : D^3*E = T*E)
    (i j k : ℕ) :
    fall D (i+1) * fall D (j+1) * fall D (k+1) * E =
      T * (fall D i * fall D j * fall D k * E) := by
  have hc := fall_comm D (D-1) ((Commute.refl D).sub_right (Commute.one_right D))
  have h2 := ((hc k).pow_left 2).eq
  rw [fall_split,fall_split,fall_split]
  rw [mul_assoc (fall (D-1) i) D, ← mul_assoc D, (hc j).eq,
    mul_assoc (fall (D-1) j) D, ← sq D, ← mul_assoc (fall (D-1) i),
    mul_assoc _ (D^2), ← mul_assoc (D^2), h2, mul_assoc _ (D^2), ← pow_succ,
    mul_assoc _ _ E, mul_assoc _ (D^3), he]
  simp only [← mul_assoc]
  rw [mul_assoc _ (fall (D-1) k) T, fall_slide D T h k, ← mul_assoc,
    mul_assoc _ (fall (D-1) j) T, fall_slide D T h j, ← mul_assoc, fall_slide D T h i]
end Kl3Mill
