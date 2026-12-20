import Mathlib

/- Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676, Apache-2.0.
   Core23 with modifications for Goldbach, version 4.36 and the indicated heights. -/
section
section
section

namespace Direct.Mordell23

structure Cubic (R : Type*) where
  a : R
  b : R
  c : R
  d : R
  B : R

variable {R : Type*} [CommRing R]

def det (p q : R × R) : R := p.1 * q.2 - p.2 * q.1

def combo (p q t : R × R) : R × R :=
  (p.1 * t.1 + q.1 * t.2, p.2 * t.1 + q.2 * t.2)

namespace Cubic

variable (f : Cubic R)

def Valid := 2 * f.B = f.b * f.c - f.a * f.d

variable (hf : f.Valid) (p q t : R × R)

def F (p : R × R) : R :=
  f.a * p.1 ^ 3 + 3 * f.b * p.1 ^ 2 * p.2 + 3 * f.c * p.1 * p.2 ^ 2 + f.d * p.2 ^ 3

def A := f.b ^ 2 - f.a * f.c
def C := f.c ^ 2 - f.b * f.d

def disc := f.B ^ 2 - f.A * f.C

def h (p q : R × R) :=
  f.A * p.1 * q.1 + f.B * (p.1 * q.2 + p.2 * q.1) + f.C * p.2 * q.2

def H (p : R × R) := f.h p p

def adj (p : R × R) : R × R :=
  (f.b * p.1 ^ 2 + 2 * f.c * p.1 * p.2 + f.d * p.2 ^ 2,
    -(f.a * p.1 ^ 2 + 2 * f.b * p.1 * p.2 + f.c * p.2 ^ 2))

def G (p : R × R) := f.h (f.adj p) p

theorem polar :
    f.H t * f.h p q = f.h p t * f.h q t - f.disc * det p t * det q t := by
  unfold H h disc det
  grobner

theorem dot_sq :
    f.h p q ^ 2 = f.H p * f.H q + f.disc * det p q ^ 2 := by
  have := f.polar p p q
  unfold H at *
  grobner

namespace Valid
variable {f}
include hf

theorem bracket :
    f.F q * f.G p - f.F p * f.G q =
      det p q * (3 * f.H p * f.H q + 4 * f.disc * det p q ^ 2) := by
  unfold F G H h adj disc A C det
  unfold Valid at hf
  grobner

theorem syzygy :
    f.G p ^ 2 = f.H p ^ 3 + f.disc * f.F p ^ 2 := by
  unfold F G H h adj disc A C
  unfold Valid at hf
  grobner

end Valid

def g := f.b * f.A - f.a * f.B

theorem F_one : f.F (1, 0) = f.a := by unfold F; grobner
theorem H_one : f.H (1, 0) = f.A := by simp [H, h]
theorem G_one : f.G (1, 0) = f.g := by unfold G g h adj; grobner

def trans (p q : R × R) : Cubic R where
  a := f.F p
  b := det (f.adj p) q
  c := det (f.adj q) p
  d := f.F q
  B := det p q ^ 2 * f.h p q

theorem trans_a : (f.trans p q).a = f.F p := rfl
theorem trans_B : (f.trans p q).B = det p q ^ 2 * f.h p q := rfl

theorem trans_F : (f.trans p q).F t = f.F (combo p q t) := by
  unfold trans combo F det adj
  grobner

namespace Valid
variable {f}
include hf

theorem trans_valid : (f.trans p q).Valid := by
  unfold Valid at *
  unfold trans det adj F h A C
  grobner

theorem trans_A : (f.trans p q).A = det p q ^ 2 * f.H p := by
  unfold Valid at hf
  unfold A trans det adj F H h A C
  grobner

theorem trans_C : (f.trans p q).C = det p q ^ 2 * f.H q := by
  unfold Valid at hf
  unfold C trans det adj F H h A C
  grobner

theorem trans_H : (f.trans p q).H t = det p q ^ 2 * f.H (combo p q t) := by
  rw [H, h, hf.trans_A, trans_B, hf.trans_C]
  unfold H h combo
  grobner

theorem trans_disc : (f.trans p q).disc = (det p q ^ 2) ^ 3 * f.disc := by
  rw [disc, hf.trans_A, trans_B, hf.trans_C]
  have := f.dot_sq p q
  grobner

theorem trans_g : (f.trans p q).g = det p q ^ 3 * f.G p := by
  rw [g, hf.trans_A, trans_B, trans_a]
  have hh : f.F p = det (f.adj p) p := by unfold F det adj; grobner
  rw [hh]
  unfold G trans H h det
  grobner

end Valid

theorem trans_shear_b (k : R) :
    (f.trans p (combo p q (k, 1))).b = (f.trans p q).b + k * (f.trans p q).a := by
  unfold trans det adj F combo
  grobner

theorem trans_shear_c (k : R) :
    (f.trans p (combo p q (k, 1))).c =
      (f.trans p q).c + k * (2 * (f.trans p q).b) + k ^ 2 * (f.trans p q).a := by
  unfold trans det adj F combo
  grobner

end Cubic

end Direct.Mordell23

end
end

section
section

namespace Direct.Mordell23

def Problem : Prop :=
  ∀ {x y z : ℤ} {m : ℕ}, 2 ≤ |z| → m = 11 →
    |z| ^ (2 * m + 1) ≤ 2 ^ 444 → x ≤ 2 ^ 166 →
    IsCoprime x z → y ^ 2 = x ^ 3 + z ^ (2 * m + 1) → False

structure Cubic.Normal (f : Cubic ℤ) : Prop where
  ga : 0 ≤ f.g
  shortH : 3 * f.A ^ 2 ≤ 4 * |f.disc|
  shortF : 27 * f.a ^ 4 ≤ 256 * |f.disc|
  shear : (0 ≤ f.b ∧ f.b < f.a) ∨
    (f.a = 0 ∧ 0 ≤ f.c ∧ f.c < 2 * f.b)

structure Case (f : Cubic ℤ) (m : ℕ) (t : ℤ × ℤ) : Prop where
  valid : f.Valid
  normal : f.Normal
  two : 2 ≤ |f.disc|
  fixed : m = 11
  small : |f.disc| ^ (2 * m + 1) ≤ 2 ^ 444
  prim : IsCoprime t.1 t.2
  value : f.F t = |f.disc| ^ m
  upper : f.H t ≤ 2 ^ 166
  cop : IsCoprime (f.H t) f.disc

def Exclusion : Prop := ∀ {f m t}, ¬Case f m t

end Direct.Mordell23

end
end

section
section

namespace Direct.Mordell23.Cubic

def score (f : Cubic ℤ) (p : ℤ × ℤ) :=
  f.H p ^ 3 + (f.disc + |f.disc|) * f.F p ^ 2

def Far (f : Cubic ℤ) (t p : ℤ × ℤ) : Prop :=
  f.h p t ^ 2 < -f.disc * det p t ^ 2

namespace Valid

variable {f : Cubic ℤ} (hf : f.Valid) {p t : ℤ × ℤ}
include hf

theorem score_eq :
    f.score p = f.G p ^ 2 + |f.disc| * f.F p ^ 2 := by
  rw [score, hf.syzygy]
  grobner

theorem score_nonneg : 0 ≤ f.score p := by
  rw [hf.score_eq]
  positivity

theorem score_bound :
    (|f.disc| * det p t ^ 2) ^ 3 ≤ f.score p * f.score t := by
  rcases le_total f.disc 0 with hz|hz
  · rw [score, score, abs_of_nonpos hz, add_neg_cancel, zero_mul, add_zero, zero_mul,
      (add_zero), ← mul_pow]
    exact (show Odd 3 by decide).pow_le_pow.mpr
      (by linarith only [f.dot_sq p t, sq_nonneg (f.h p t)])
  · rw [hf.score_eq, hf.score_eq, abs_of_nonneg hz]
    calc
      _ = (f.disc * det p t ^ 2) * (f.disc * det p t ^ 2) ^ 2 := by grobner
      _ ≤ (f.disc * det p t ^ 2) * (3 * f.H p * f.H t + 4 * f.disc * det p t ^ 2) ^ 2 := by
        gcongr
        linarith only [f.dot_sq p t, sq_nonneg (f.h p t)]
      _ = f.disc * (f.F t * f.G p - f.F p * f.G t) ^ 2 := by rw [hf.bracket]; grobner
      _ ≤ _ := by
        linarith only [sq_nonneg (f.G p * f.G t + f.disc * f.F p * f.F t)]

omit hf in
private theorem det_bound {M : ℕ} (hd : M ≤ (det p t).natAbs) :
    (M : ℤ) ^ 2 ≤ det p t ^ 2 := by
  have hx : (M : ℤ) ≤ |det p t| := Int.ofNat_le.mpr hd |>.trans (by simp)
  simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hx 2

theorem radial {B : ℤ} {M : ℕ} (hd : M ≤ (det p t).natAbs)
    (h : f.score p * (B ^ 3 + (f.disc + |f.disc|) * f.F t ^ 2) <
      (|f.disc| * (M : ℤ) ^ 2) ^ 3) :
    B < f.H t := by
  by_contra! hx
  apply h.not_ge
  calc
    _ ≤ (|f.disc| * det p t ^ 2) ^ 3 := by
      gcongr ?_ ^ _
      exact mul_le_mul_of_nonneg_left (det_bound hd) (abs_nonneg _)
    _ ≤ _ := hf.score_bound
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_left ((show Odd 3 by decide).pow_le_pow.mpr hx) _) hf.score_nonneg

private theorem angular_lower (hc : ¬f.Far t p) {M : ℕ} (hd : M ≤ (det p t).natAbs) :
    (M:ℤ) ^ 2 * (f.H p * f.H t) ^ 2 ≤
      2 * (f.H t ^ 3 * f.F p ^ 2 + f.F t ^ 2 * f.score p) := by
  unfold Far at hc
  calc
    _ ≤ det p t ^ 2 * (3 * f.H p * f.H t + 4 * f.disc * det p t ^ 2) ^ 2 := by
      apply mul_le_mul (det_bound hd) _ (sq_nonneg _) (sq_nonneg _)
      rw [mul_assoc, ← sub_eq_iff_eq_add.mpr (f.dot_sq p t)]
      linarith only [mul_le_mul_of_nonneg_left (not_lt.mp hc) (sq_nonneg (f.h p t))]
    _ ≤ 2 * (f.F t ^ 2 * f.G p ^ 2 + f.F p ^ 2 * f.G t ^ 2) := by
      rw [← mul_pow, ← hf.bracket]
      linarith only [sq_nonneg (f.F t * f.G p + f.F p * f.G t)]
    _ ≤ _ := by
      rw [hf.score_eq, hf.syzygy t]
      linarith only [mul_le_mul_of_nonneg_right (le_abs_self f.disc)
        (sq_nonneg (f.F p * f.F t))]

theorem angular {L U : ℤ} (hL : 0 ≤ L) (lo : L < f.H t) (hi : f.H t ≤ U)
    {M : ℕ} (hd : M ≤ (det p t).natAbs)
    (h : 2 * (L ^ 2 * U * f.F p ^ 2 + f.F t ^ 2 * f.score p) < ((M : ℤ) * L * f.H p) ^ 2) :
    f.Far t p := by
  by_contra hc
  have ht := sq_pos_of_pos (hL.trans_lt lo)
  linarith only [
    mul_lt_mul_of_pos_left h ht,
    mul_le_mul_of_nonneg_left (hf.angular_lower hc hd) (sq_nonneg L),
    mul_le_mul_of_nonneg_left hi (sq_nonneg (f.H t * L * f.F p)),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL lo.le 2)
      (mul_nonneg (sq_nonneg (f.F t)) (hf.score_nonneg (p := p)))]
end Valid

namespace Far

variable {f : Cubic ℤ} {p q r t : ℤ × ℤ}

theorem neg (hp : f.Far t p) : f.disc < 0 := by
  by_contra! h
  exact (not_lt_of_ge (le_trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h) (sq_nonneg _)) (sq_nonneg _))) hp

private theorem pair (hp : f.Far t p) (hq : f.Far t q) :
    0 < (f.H t * f.h p q) * (-f.disc * det p t * det q t) := by
  rw [f.polar]
  unfold Far at hp hq
  have h := mul_lt_mul_of_nonneg hp hq (sq_nonneg _) (sq_nonneg _)
  linarith only [h,
    sq_nonneg (f.h p t * f.h q t - f.disc * det p t * det q t)]

theorem triple (hp : f.Far t p) (hq : f.Far t q) (hr : f.Far t r) (ht : 0 ≤ f.H t) :
    0 < f.h p q * f.h q r * f.h r p := by
  by_contra! h
  linarith only [
    mul_pos (mul_pos (hp.pair hq) (hq.pair hr)) (hr.pair hp),
    mul_nonpos_of_nonpos_of_nonneg h
      (mul_nonneg (pow_nonneg (mul_nonneg ht (neg_nonneg.mpr hp.neg.le)) 3)
        (sq_nonneg (det p t * det q t * det r t)))]

end Far
end Direct.Mordell23.Cubic

end
end

section
section
noncomputable section

namespace Direct.Mordell23.Check

def eq (x y : ℕ) := x ^^^ y
def le (x y : ℕ) := x - y
def lt (x y : ℕ) := x + 1 - y
def neg (x : ℕ) := 1 - x

@[simp] theorem eq_ok (x y : ℕ) : eq x y = 0 ↔ x = y := by
  constructor
  · intro h
    simpa [Nat.xor_assoc] using congrArg (· ^^^ y) (show x ^^^ y = 0 from h)
  · rintro rfl; exact Nat.xor_self _
@[simp] theorem le_ok (x y : ℕ) : le x y = 0 ↔ x ≤ y := Nat.sub_eq_zero_iff_le
@[simp] theorem lt_ok (x y : ℕ) : lt x y = 0 ↔ x < y := Nat.sub_eq_zero_iff_le
@[simp] theorem neg_ok (x : ℕ) : neg x = 0 ↔ x ≠ 0 := by unfold neg; omega

variable {α : Type}

def branch (c : ℕ) (yes no : α) : α :=
  Nat.rec (motive := fun _ => α) yes (fun _ _ => no) c

theorem branch_eq (c : ℕ) (yes no : α) :
    branch c yes no = if c = 0 then yes else no := by
  cases c <;> rfl

structure Z where
  plus : ℕ
  minus : ℕ

namespace Z

def val (x : Z) : ℤ := x.plus - (x.minus : ℤ)

def nat (n : ℕ) : Z := ⟨n, 0⟩

instance : Zero Z := ⟨nat 0⟩
instance : One Z := ⟨nat 1⟩
instance : Neg Z := ⟨fun x => ⟨x.minus, x.plus⟩⟩
instance : Add Z := ⟨fun x y => ⟨x.plus + y.plus, x.minus + y.minus⟩⟩
instance : Sub Z := ⟨fun x y => x + -y⟩
instance : Mul Z :=
  ⟨fun x y => ⟨x.plus * y.plus + x.minus * y.minus, x.plus * y.minus + x.minus * y.plus⟩⟩

def scale (n : ℕ) (x : Z) : Z :=
  ⟨n * x.plus, n * x.minus⟩

def toNat (x : Z) := x.plus - x.minus
def abs (x : Z) := x.toNat + (-x).toNat
def sq (x : Z) : ℕ := x.abs ^ 2

def half (x : Z) : Z :=
  ⟨x.plus / 2, x.minus / 2⟩

def even (x : Z) := (x.plus + x.minus) % 2

def zero (x : Z) := eq x.plus x.minus
def negative (x : Z) := lt x.plus x.minus
def le (x y : Z) := (x - y).toNat

variable (x y : Z) (n : ℕ)

@[simp] theorem val_nat : (nat n).val = n := by simp [val, nat]

@[simp] theorem val_zero : (0:Z).val = 0 := rfl
@[simp] theorem val_one : (1:Z).val = 1 := rfl

@[simp] theorem val_neg : (-x).val = -x.val := by
  unfold val
  rw [neg_sub]
  rfl
@[simp] theorem val_add : (x + y).val = x.val + y.val := by
  unfold val
  change ↑(x.plus + y.plus) - (↑(x.minus + y.minus):ℤ) = _
  omega
@[simp] theorem val_sub : (x - y).val = x.val - y.val := by
  change (x + -y).val = _
  rw [val_add, val_neg, sub_eq_add_neg]

@[simp] theorem val_mul : (x * y).val = x.val * y.val := by
  unfold val
  change ↑(x.plus * y.plus + x.minus * y.minus) - (↑(x.plus * y.minus + x.minus * y.plus):ℤ) = _
  simp only [Nat.cast_add, Nat.cast_mul]
  grobner

@[simp] theorem val_scale : (scale n x).val = n * x.val := by
  simp [val, scale, mul_sub]

@[simp] theorem toNat_val : x.toNat = x.val.toNat := by unfold val toNat; omega

@[simp] theorem abs_val : x.abs = x.val.natAbs := by
  simp only [abs, toNat_val, val_neg]
  omega

@[simp] theorem sq_val : (x.sq : ℤ) = x.val ^ 2 := by simp [sq]

@[simp] theorem zero_ok : x.zero = 0 ↔ x.val = 0 := by simp [zero, val, sub_eq_zero]

@[simp] theorem negative_ok : x.negative = 0 ↔ x.val < 0 := by simp [negative, val]

@[simp] theorem le_ok : x.le y = 0 ↔ x.val ≤ y.val := by simp [le]

theorem even_ok {n : ℤ} (h : 2 * n = x.val) :
    x.even = 0 ∧ x.half.val = n := by
  dsimp [even, half, val]
  unfold val at h
  omega

end Z

abbrev Test := ℕ → ℕ

section

def reject : Test := fun _ => 0
def done : Test := fun tape => tape
def need (c : ℕ) (k : Test) : Test := branch c k reject
def ifNeeded (c : ℕ) (k : Test) : Test := branch c k done

def both (f g : Test) : Test := fun tape =>
  Nat.rec (motive := fun _ => ℕ) 0 (fun i _ => g (i + 1)) (f tape)

def field (bits : ℕ) (k : ℕ → Test) : Test := fun tape =>
  k (tape % 2 ^ bits) (tape >>> bits)

def loop (body : ℕ → Test) (n : ℕ) : Test :=
  Nat.rec (motive := fun _ => Test) done (fun i rest => both (body i) rest) n

end

def Pass (f : Test) : Prop := ∃ tape, f tape ≠ 0

variable {c : ℕ} {f g : Test}

theorem noPass : ¬Pass reject := by simp [Pass, reject]

theorem Pass.need (h : Pass (need c f)) : c = 0 ∧ Pass f := by
  rw [Check.need, branch_eq] at h
  split at h
  · exact ⟨by assumption, h⟩
  · exact False.elim (noPass h)

theorem Pass.ifNeeded (h : Pass (ifNeeded c f)) (hc : c = 0) : Pass f := by
  rwa [Check.ifNeeded, branch_eq, ite_eq_left hc] at h

theorem Pass.both (h : Pass (both f g)) : Pass f ∧ Pass g := by
  obtain ⟨tape, h⟩ := h
  unfold Check.both at h
  cases he : f tape with
  | zero => rw [he] at h; exact False.elim (h rfl)
  | succ i =>
    rw [he] at h
    exact ⟨⟨tape, by simp [he]⟩, i + 1, h⟩

theorem Pass.field {bits : ℕ} {k : ℕ → Test} (h : Pass (field bits k)) :
    ∃ n, Pass (k n) := by
  obtain ⟨_, h⟩ := h
  unfold Check.field at h
  exact ⟨_, _, h⟩

theorem Pass.loop {body : ℕ → Test} {n : ℕ} (h : Pass (loop body n))
    (i : ℕ) (hi : i < n) : Pass (body i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨hl, hr⟩ := Pass.both
      (show Pass (Check.both (body n) (Check.loop body n)) from h)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact ih hr lt
    · exact hl

end Direct.Mordell23.Check

end
end
end

section
section

namespace Direct.Mordell23

open Direct.Mordell23.Cubic

def gap (T m F H k : ℕ) : ℕ :=
  let n := T.gcd F
  n / n.gcd (3 * (k * H) ^ m)

namespace Case

variable {f : Cubic ℤ} {m : ℕ} {t p : ℤ × ℤ}

private theorem collinear_dvd (hp : IsCoprime p.1 p.2) (hd : det p t = 0) :
    (f.F p).natAbs ∣ (f.F t).natAbs := by
  obtain ⟨a, b, h⟩ := hp
  let c := a * t.1 + b * t.2
  have ht : t = (c * p.1, c * p.2) := by
    unfold det at hd
    dsimp only [c]
    ext <;> grobner
  rw [ht, Int.natAbs_dvd_natAbs]
  refine ⟨c ^ 3, ?_⟩
  unfold F
  grobner

private theorem pow_cancel {D n a b : ℤ} (ha : n ∣ D * (a - b)) (hb : n ∣ b ^ m) :
    n ∣ D * a ^ m := by
  rw [← sub_add_cancel (a ^ m) (b ^ m), mul_add]
  exact dvd_add (ha.trans (mul_dvd_mul_left _ (sub_dvd_pow_sub_pow a b m)))
    (dvd_mul_of_dvd_right hb _)

theorem det_congruence (h : Case f m t) {n k : ℤ}
    (hnt : n ∣ f.F t) (hnp : n ∣ f.F p) (hk : 3 ∣ k * det p t) :
    n ∣ 3 * (k * f.H p) ^ m * det p t := by
  let D := det p t
  obtain ⟨u, hu⟩ := hk
  have hz : n ∣ f.disc ^ m := by
    rwa [h.value, ← abs_pow, dvd_abs] at hnt

  have hc : IsCoprime n (f.H t ^ m) :=
    h.cop.symm.pow.of_isCoprime_of_dvd_left hz
  apply hc.dvd_of_dvd_mul_right
  rw [show 3 * _ * D * _ = 3 * D * (k * f.H p * f.H t) ^ m by
        rw [mul_pow (k * f.H p)]
        grobner]
  apply pow_cancel (b := f.disc * (-4 * D * u))
  · rw [show 3 * D * _ = k * (f.F t * f.G p - f.F p * f.G t) by
          rw [h.valid.bracket p t]
          dsimp only [D]
          grobner]
    exact dvd_mul_of_dvd_right
      (dvd_sub (dvd_mul_of_dvd_left hnt _) (dvd_mul_of_dvd_left hnp _)) _
  · rw [mul_pow]
    exact dvd_mul_of_dvd_left hz _

theorem det_lower (h : Case f m t) {k : ℕ}
    (hp : IsCoprime p.1 p.2) (hne : (f.F p).natAbs ≠ (f.F t).natAbs)
    (hk : (3:ℤ) ∣ k * det p t) :
    gap (f.F t).natAbs m (f.F p).natAbs (f.H p).natAbs k ≤ (det p t).natAbs := by
  have hd : det p t ≠ 0 := by
    intro he
    have he' : det t p = 0 := by unfold det at *; grobner
    exact hne (Nat.dvd_antisymm (collinear_dvd hp he) (collinear_dvd h.prim he'))
  have ht : 0 < (f.F t).natAbs := by
    rw [h.value, Int.natAbs_pos]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le (by decide) h.two))
  apply Nat.div_le_of_le_mul
  apply Nat.le_of_dvd
  · exact mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ht))
      (Int.natAbs_pos.mpr hd)
  rw [Nat.dvd_gcd_mul_iff_dvd_mul]
  have hdvd := h.det_congruence (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) hk
  rw [Int.natCast_dvd] at hdvd
  simpa [Int.gcd, Int.natAbs_mul, Int.natAbs_pow] using hdvd

theorem content (h : Case f m t) :
    (f.A.natAbs.gcd f.B.natAbs).gcd f.C.natAbs = 1 := by
  rw [Nat.gcd_eq_one_iff]
  intro n hn hc
  obtain ⟨ha, hb⟩ := Nat.dvd_gcd_iff.mp hn
  rw [← Int.natCast_dvd] at ha hb hc
  have hu : IsUnit (n:ℤ) := by
    apply h.cop.isUnit_of_dvd'
    · exact dvd_add (dvd_add
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _)
        (dvd_mul_of_dvd_left hb _))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)
    · rw [disc, sq]
      exact dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_left ha _)
  rw [← Nat.dvd_one, ← Int.ofNat_dvd, Int.natCast_one]
  exact hu.dvd

end Case

def Line (t r : ℤ × ℤ) : Prop :=
  (3 ∣ t.1 - r.1 ∧ 3 ∣ t.2 - r.2) ∨ (3 ∣ t.1 + r.1 ∧ 3 ∣ t.2 + r.2)

variable {f : Cubic ℤ} {m : ℕ} {t r : ℤ × ℤ}

theorem Case.lines (h : Case f m t) :
    Line t (1, 0) ∨ Line t (0, 1) ∨ Line t (1, 1) ∨ Line t (1, -1) := by
  have hn : 3 ∣ t.1 → ¬3 ∣ t.2 :=
    fun h₁ h₂ => (by decide : ¬(3:ℤ) ∣ 1) (h.prim.isUnit_of_dvd' h₁ h₂).dvd
  unfold Line
  grind

private theorem Line.repr (hl : Line t r) :
    ∃ s q, (s = 1 ∨ s = -1) ∧ t = combo r q (s, 3) := by
  rcases hl with ⟨⟨x, hx⟩, ⟨y, hy⟩⟩|⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exact ⟨1, (x, y), .inl rfl, by unfold combo; ext <;> grobner⟩
  · exact ⟨-1, (x, y), .inr rfl, by unfold combo; ext <;> grobner⟩

theorem Line.det_dvd (hl : Line t r) {p : ℤ × ℤ} (hd : 3 ∣ det p r) :
    3 ∣ det p t := by
  obtain ⟨s, q, -, rfl⟩ := hl.repr
  rw [show det _ _ = det p r * s + 3 * det p q by unfold det combo; grobner]
  exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right ..)

theorem Line.mod9 (hl : Line t r) :
    (f.F r).natAbs % 9 = (f.F t).natAbs % 9 ∨
    (f.F r).natAbs % 9 + (f.F t).natAbs % 9 = 9 := by
  obtain ⟨s, q, hs, ht⟩ := hl.repr
  have hd : 9 ∣ f.F t - f.F r * s ^ 3 := by
    rw [ht, ← trans_F, ← trans_a f r q]
    let g := f.trans r q
    change 9 ∣ g.F (s, 3) - g.a * _
    refine ⟨g.b * s ^ 2 + 3 * g.c * s + 3 * g.d, ?_⟩
    unfold F
    grobner
  rcases hs with rfl|rfl
  · simp at hd
    omega
  · rw [show (-1:ℤ) ^ 3 = -1 by decide] at hd
    omega

theorem Case.mod3 (h : Case f m t) (hl : Line t r) (hz : 3 ∣ f.disc) :
    ¬3 ∣ f.H r := by
  intro hd
  obtain ⟨s, q, -, ht⟩ := hl.repr
  have h3 : 3 ∣ f.H t := by
    rw [ht, show f.H (combo _ _ _) = f.H r * s ^ 2 + 3 * (2 * f.h r q * s + 3 * f.H q)
      by unfold H Cubic.h combo; grobner]
    exact dvd_add (dvd_mul_of_dvd_left hd _) (dvd_mul_right ..)
  exact (by decide : ¬(3:ℤ) ∣ 1) (h.cop.isUnit_of_dvd' h3 hz).dvd

end Direct.Mordell23

end
end

section
namespace Direct.Mordell23

open Direct.Mordell23.Cubic

variable {f : Cubic ℤ} {m : ℕ} {t : ℤ × ℤ}

private theorem score_upper (h : Case f m t) :
    f.score t < (2 ^ 167) ^ 3 := by
  have he : |f.disc| * (f.F t) ^ 2 ≤ 2 ^ 444 := by
    rw [h.value, ← pow_mul, ← pow_succ', mul_comm m]
    exact h.small
  rw [score]
  calc
    _ ≤ (2 ^ 166) ^ 3 + (|f.disc| + |f.disc|) * (f.F t) ^ 2 :=
      (add_le_add) ((show Odd 3 by decide).pow_le_pow.mpr h.upper)
        (mul_le_mul_of_nonneg_right (add_le_add_left (le_abs_self _) _) (sq_nonneg _))
    _ < _ := by rw [add_mul]; omega

theorem Case.axis (h : Case f m t) (ha : f.a = 0) :
    |f.disc| ≤ 768 * f.b ^ 2 := by
  have he : f.A = f.b ^ 2 := by simp [A, ha]
  rw [← he]
  have hb : 0 < f.b := by have := h.normal.shear; omega
  have hp : 0 < f.A := he.symm ▸ by positivity
  have hv : 0 < f.F t := by rw [h.value]; exact pow_pos (by have := h.two; omega) _

  by_contra! big
  let D := det (1, 0) t
  have hd : D ≠ 0 := by
    intro hz
    have : t.2 = 0 := by simpa [D, det] using hz
    exact hv.ne' (by simp [F, this, ha])

  have hdet : 256 ^ 11 ≤ 3 * |D| := by
    apply (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 256) (le_of_eq h.fixed.symm)).trans
    apply le_of_mul_le_mul_right _ (show 0 < (3 * f.A) ^ m from by positivity)
    calc
      _ = (768 * f.A) ^ m := by rw [← mul_pow, ← mul_assoc]; rfl
      _ ≤ f.F t := h.value.symm ▸ pow_le_pow_left₀ (by positivity) big.le _
      _ ≤ _ := by
        apply Int.le_of_dvd (by positivity)
        rw [mul_right_comm, ← abs_of_pos (by positivity : 0 < 3 * (3 * f.A) ^ m), ← abs_mul, dvd_abs]
        have hdiv := h.det_congruence (p := (1, 0)) dvd_rfl (by simp [F_one, ha]) (dvd_mul_right ..)
        rwa [H_one] at hdiv

  exact lt_irrefl _ (calc
    (f.A * 2 ^ 167) ^ 3 ≤ (|f.disc| * D ^ 2) ^ 3 := by
      have hd2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 77371252455336267181195264) (show _ ≤ |D| by omega) 2
      rw [sq_abs] at hd2
      gcongr ?_ ^ _
      exact (show _ ≤ (768 * f.A) * 77371252455336267181195264 ^ 2 by omega).trans (by gcongr)
    _ ≤ _ := h.valid.score_bound
    _ < _ := by
      rw [show f.score (1, 0) = f.A ^ 3 by simp [score, F_one, H_one, ha], mul_pow]
      exact mul_lt_mul_of_pos_left (score_upper h) (by positivity))

end Direct.Mordell23

end
end
