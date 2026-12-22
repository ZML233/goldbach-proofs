import Conjectures.TriangleLogSaving.J05.Packets

namespace JFive
def dot (a b : V) := a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3

def minorV (x y z : V) (i j k : Fin 4) :=
  x i * (y j * z k - y k * z j) + x j * (y k * z i - y i * z k) +
  x k * (y i * z j - y j * z i)

def perpendicular (x y z : V) : V :=
  mkV (-(minorV x y z 1 2 3)) (minorV x y z 0 2 3)
    (-(minorV x y z 0 1 3)) (minorV x y z 0 1 2)

def vol (a b c d : V) : ℤ := dot (perpendicular a b c) d

lemma dot_shift (x y z : V) (r : ℤ) :
    dot x (y + r • z) = dot x y + r * dot x z := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma dot_sub (x y z : V) : dot (x-y) z = dot x z - dot y z := by
  simp only [dot,Pi.sub_apply]
  ring

lemma roll (a b c d : V) : vol b c d a = -vol a b c d := by
  simp [vol,dot,perpendicular,mkV,minorV]
  ring

lemma vol_equal (a b c : V) : vol a b c a = 0 ∧ vol a b c b = 0 ∧ vol a b c c = 0 := by
  simp [vol,dot,perpendicular,mkV,minorV]
  constructor
  · ring
  constructor <;> ring

lemma eq12 (a b c : V) : vol a a b c = 0 := by
  have h := roll a a b c
  rw [(vol_equal a b c).1] at h
  omega
lemma eq13 (a b c : V) : vol a b a c = 0 := by
  have h := roll a b a c
  rw [(vol_equal b a c).2.1] at h
  omega
lemma eq14 (a b c : V) : vol a b c a = 0 := (vol_equal a b c).1
lemma eq23 (a b c : V) : vol a b b c = 0 := by
  have h := roll a b b c
  rw [eq12] at h
  omega
lemma eq24 (a b c : V) : vol a b c b = 0 := (vol_equal a b c).2.1
lemma eq34 (a b c : V) : vol a b c c = 0 := (vol_equal a b c).2.2

lemma v4 (a b c d u : V) (r : ℤ) :
    vol a b c (d+r • u) = vol a b c d + r * vol a b c u := dot_shift _ _ _ _
lemma v1 (a b c d u : V) (r : ℤ) :
    vol (a+r • u) b c d = vol a b c d + r * vol u b c d := by
  have h := roll (a+r • u) b c d
  rw [v4,roll a b c d, roll u b c d] at h
  linear_combination h
lemma v2 (a b c d u : V) (r : ℤ) :
    vol a (b+r • u) c d = vol a b c d + r * vol a u c d := by
  have h := roll a (b+r • u) c d
  rw [v1,roll a b c d,roll a u c d] at h
  linear_combination h
lemma v3 (a b c d u : V) (r : ℤ) :
    vol a b (c+r • u) d = vol a b c d + r * vol a b u d := by
  have h := roll a b (c+r • u) d
  rw [v2,roll a b c d,roll a b u d] at h
  linear_combination h

def shear (a b c d u : V) (r s t w : ℤ) : ℤ :=
  r * vol u b c d + s * vol a u c d + t * vol a b u d + w * vol a b c u

lemma vol_move (a b c d u : V) (r s t w : ℤ) :
    vol (a+r • u) (b+s • u) (c+t • u) (d+w • u) =
      vol a b c d + shear a b c d u r s t w := by
  simp only [v1,v2,v3,v4,eq12,eq13,eq14,eq23,eq24,eq34,shear]
  ring

lemma dot_real_zero {a b c d : V} {x y z w : ℝ}
    (h : ∀ i, (a i:ℝ)*x+(b i:ℝ)*y+(c i:ℝ)*z+(d i:ℝ)*w = 0)
    (u : V) : (dot u a:ℝ)*x+(dot u b:ℝ)*y+(dot u c:ℝ)*z+(dot u d:ℝ)*w = 0 := by
  unfold dot
  push_cast
  linear_combination (u 0:ℝ) * h 0 + (u 1:ℝ) * h 1 + (u 2:ℝ) * h 2 + (u 3:ℝ)*h 3

lemma free_of_vol {a b c d : V} (ne : vol a b c d ≠ 0) : Free a b c d := by
  intro x y z w h
  have last {a b c d : V} {x y z w : ℝ} (n : vol a b c d ≠ 0)
      (f : ∀ i, (a i:ℝ)*x+(b i:ℝ)*y+(c i:ℝ)*z+(d i:ℝ)*w = 0) : w = 0 := by
    have q := dot_real_zero f (perpendicular a b c)
    change (vol a b c a : ℝ)*x+(vol a b c b:ℝ)*y+(vol a b c c:ℝ)*z+(vol a b c d:ℝ)*w=0 at q
    rw [eq14,eq24,eq34] at q
    have f0 : (vol a b c d:ℝ) ≠ 0 := by exact_mod_cast n
    simpa [f0,n] using q
  have t1 : vol b c d a ≠ 0 := by rw [roll a b c d];exact neg_ne_zero.mpr ne
  have t2 : vol c d a b ≠ 0 := by rw [roll b c d a];exact neg_ne_zero.mpr t1
  have t3 : vol d a b c ≠ 0 := by rw [roll c d a b];exact neg_ne_zero.mpr t2
  refine ⟨last (x:=y) (y:=z) (z:=w) t1 ?_,last (x:=z) (y:=w) (z:=x) t2 ?_,
    last (x:=w) (y:=x) (z:=y) t3 ?_,last ne h⟩ <;> intro i <;> linarith [h i]

lemma vol_smul (a b c d : V) (z : ℤ) :
    vol (z • a) (z • b) (z • c) (z • d) = z^4 * vol a b c d := by
  simp [vol,dot,perpendicular,mkV,minorV]
  ring

lemma shear_add (a b c d u v : V) (r s t w k : ℤ) :
    shear a b c d (u+k • v) r s t w =
      shear a b c d u r s t w + k * shear a b c d v r s t w := by
  unfold shear
  rw [v1,v2,v3,v4]
  ring

lemma shear_trans (a b c d u : V) (r s t w i j k l : ℤ) :
    shear (a+i • u) (b+j • u) (c+k • u) (d+l • u) u r s t w = shear a b c d u r s t w := by
  simp only [shear,v1,v2,v3,v4,eq12,eq13,eq14,eq23,eq24,eq34,mul_zero,add_zero]

lemma shear_smul (a b c d v : V) (r s t w z : ℤ) :
    shear (z • a) (z • b) (z • c) (z • d) v r s t w = z^3 * shear a b c d v r s t w := by
  have f (x y u : V) : vol (z • x) (z • y) (z • u) v = z^3 * vol x y u v := by
    simp [vol,dot,perpendicular,mkV,minorV]
    ring
  unfold shear
  have g (x y u : V) : vol v (z • x) (z • y) (z • u) = z^3 * vol v x y u := by
    have h := roll v (z • x) (z • y) (z • u)
    rw [f,roll v x y u] at h
    linear_combination h
  have h (x y u : V) : vol (z • x) v (z • y) (z • u) = z^3 * vol x v y u := by
    have hh := roll (z • x) v (z • y) (z • u)
    rw [g,roll x v y u] at hh
    linear_combination hh
  have l (x y u : V) : vol (z • x) (z • y) v (z • u) = z^3 * vol x y v u := by
    have hh := roll (z • x) (z • y) v (z • u)
    rw [h,roll x y v u] at hh
    linear_combination hh
  rw [g,h,l,f]
  ring
end JFive
