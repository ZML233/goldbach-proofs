import Conjectures.TriangleLogSaving.J05.GuardSound
import Conjectures.TriangleLogSaving.J05.Gap

/- A four by four determinant here has only two variable columns of
coefficients. All changes along the growing layers are parallel. -/
namespace JFive

def totalShift (s t : ℕ) : V :=
  constantVec s + (3*(t:ℤ)) • drift + (remSum s * (16:ℤ)^t) • direction

def signedV (s t : ℕ) (x : V) (w : ℤ) : V := (519:ℤ) • x + (-w) • totalShift s t

def Three.actual (a : Three) (s t : ℕ) (x : Item) (u : ℤ) : V :=
  signedV s t (a.atV x u) x.w

def totalVol (a : Three) (s t : ℕ) (u : ℤ) (v : V) :=
  vol (a.actual s t a.x u) (a.actual s t a.y u) (a.actual s t a.z u) v

def plainVol (a : Three) (u : ℤ) (v : V) := valF (a.flat u) v 0

def changeVol (a : Three) (u : ℤ) (v : V) (r : ℤ) (w : V) := valF (a.der u w) v r

def deltaFlat (a : Three) (v : V) := plainVol a 1 v - plainVol a 0 v
def deltaMove (a : Three) (v : V) (r : ℤ) (w : V) :=
  changeVol a 1 v r w - changeVol a 0 v r w

lemma shift_eq (a : Three) (u : ℤ) (v : V) (r : ℤ) (w : V) :
    changeVol a u v r w =
      shear (a.atV a.x u) (a.atV a.y u) (a.atV a.z u) v w a.x.w a.y.w a.z.w r := by
  let x := a.atV a.x u
  let y := a.atV a.y u
  let z := a.atV a.z u
  have h := vol_move x y z v w a.x.w a.y.w a.z.w 0
  rw [zero_smul,add_zero] at h
  simp only [changeVol,valF,Three.der,Three.normal,dot_sub]
  unfold shear vol at h ⊢
  unfold x y z at h
  linear_combination h

lemma plain_eq (a : Three) (u : ℤ) (v : V) :
    plainVol a u v = vol (a.atV a.x u) (a.atV a.y u) (a.atV a.z u) v := by
  simp only [plainVol,valF,Three.flat,Three.normal,mul_zero,add_zero,vol]

lemma all_shift (a : Three) (u : ℤ) (v : V) (r : ℤ) (w : V) :
    vol (a.atV a.x u + a.x.w • w) (a.atV a.y u + a.y.w • w)
      (a.atV a.z u + a.z.w • w) (v + r • w) =
      plainVol a u v + changeVol a u v r w := by
  rw [plain_eq,shift_eq,vol_move]

lemma parallel (x y z v t : V) (i j k u w : ℤ) :
    vol (x + (u*i) • t) (y + (u*j) • t) (z + (u*k) • t) (v + w • t) =
      vol x y z v +
        u * (vol (x+i • t) (y+j • t) (z+k • t) v - vol x y z v) +
        w * vol x y z t := by
  rw [vol_move, v1 x _ _ v t, v2, v3]
  simp only [v2,v3,eq12,eq13,eq23,shear]
  ring

lemma atV_zero (a : Three) (i : Item) : a.atV i 0 = i.v := by simp [Three.atV]

lemma flat_move (a : Three) (u : ℤ) (v : V) (w : ℤ) :
    plainVol a u (v+w • direction) =
      plainVol a 0 v + u * deltaFlat a v + w * line (a.flat 0) := by
  have hl : line (a.flat 0) = plainVol a 0 direction := by simp [line,plainVol,valF]
  rw [hl,deltaFlat]
  simp only [plain_eq,Three.atV,one_mul,zero_mul,zero_smul,add_zero]
  exact parallel ..

lemma line_flat (a : Three) (u : ℤ) : line (a.flat u) = line (a.flat 0) := by
  have eq := flat_move a u 0 1
  have v0 (k) : plainVol a k 0 = 0 := by simp [plainVol,valF,dot]
  simp only [deltaFlat,v0,sub_zero,mul_zero,zero_add,one_smul,one_mul] at eq
  simpa only [line,plainVol,valF,mul_zero,add_zero] using eq

lemma move_move (a : Three) (u : ℤ) (v : V) (r : ℤ) (w : V) (l : ℤ) :
    changeVol a u (v+l • direction) r w =
      changeVol a 0 v r w + u * deltaMove a v r w + l * line (a.der 0 w) := by
  let Q (k : ℤ) (d : V) := vol (a.atV a.x k + a.x.w • w)
    (a.atV a.y k + a.y.w • w) (a.atV a.z k + a.z.w • w) (d+r • w)
  have q (k : ℤ) (d : V) : Q k d = plainVol a k d + changeVol a k d r w :=
    all_shift _ _ _ _ _
  have el : vol (a.x.v+a.x.w • w) (a.y.v+a.y.w • w)
      (a.z.v+a.z.w • w) direction = line (a.flat 0) + line (a.der 0 w) := by
    have h := all_shift a 0 direction 0 w
    simpa only [atV_zero,zero_smul,add_zero,plainVol,changeVol,valF,mul_zero,line] using h
  have pt : Q u (v+l • direction) = Q 0 v + u*(Q 1 v-Q 0 v) +
      l * (line (a.flat 0)+line (a.der 0 w)) := by
    rw [←el]
    simp only [Q,Three.atV,one_mul,zero_mul,zero_smul,add_zero]
    have hh := parallel (a.x.v+a.x.w • w) (a.y.v+a.y.w • w)
      (a.z.v+a.z.w • w) (v+r • w) direction (a.speed a.x) (a.speed a.y) (a.speed a.z) u l
    rw [add_right_comm a.x.v (a.x.w • w), add_right_comm a.y.v (a.y.w • w)] at hh
    rw [add_right_comm a.z.v (a.z.w • w), add_right_comm v (r • w)] at hh
    rw [add_right_comm a.x.v (a.x.w • w), add_right_comm a.y.v (a.y.w • w)] at hh
    rw [add_right_comm a.z.v (a.z.w • w)] at hh
    exact hh
  rw [q,q,q,flat_move] at pt
  unfold deltaMove
  unfold deltaFlat at pt
  linear_combination pt

lemma unchanged (a : Three) (u : ℤ) (v : V) (r l : ℤ) :
    changeVol a u (v+l • direction) r direction = changeVol a 0 v r direction := by
  simp only [shift_eq,Three.atV,zero_mul,zero_smul,add_zero]
  exact shear_trans ..

lemma total_eq (a : Three) (s t : ℕ) (u : ℤ) (v : V) (r : ℤ) :
    totalVol a s t u (signedV s t v r) =
      519^4 * plainVol a u v -
        519^3 * (changeVol a u v r (constantVec s) +
        3*(t:ℤ)*changeVol a u v r drift + remSum s * 16^t * changeVol a u v r direction) := by
  unfold totalVol Three.actual signedV
  rw [vol_move,vol_smul,shear_smul,totalShift,shear_add,shear_add]
  simp only [plain_eq,shift_eq,shear]
  ring

end JFive
