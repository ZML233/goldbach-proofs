import Conjectures.Erdos.P114.M0097
open Set
namespace EHP.Certificates
structure HeightSextic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  e : ℤ
  g : ℤ
namespace HeightSextic
def value {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.a + t*(p.b + t*(p.c + t*(p.d + t*(p.e + t^2*p.g))))
def first {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  p.b + t*(2*p.c + t*(3*p.d + t*(4*p.e + 6*t^2*p.g)))
def second {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  2*p.c + t*(6*p.d + t*(12*p.e + 30*t^2*p.g))
def third {R : Type*} [Ring R] (p : HeightSextic) (t : R) : R :=
  6*p.d + t*(24*p.e + 120*t^2*p.g)
structure Controls (R : Type*) where
  b₀ : R
  b₁ : R
  b₂ : R
  b₃ : R
  b₄ : R
  b₅ : R
  b₆ : R
def controls {R : Type*} [Ring R] (p : HeightSextic) (l u : R) : Controls R :=
  let w := u-l
  let L := 120*p.value l
  let U := 120*p.value u
  let dL := w*p.first l
  let dU := w*p.first u
  let sL := w^2*p.second l
  let sU := w^2*p.second u
  ⟨L, L+20*dL, L+40*dL+4*sL, L+60*dL+12*sL+w^3*p.third l,
    U-40*dU+4*sU, U-20*dU, U⟩
def Controls.Positive {R : Type*} [Zero R] [LT R] (B : Controls R) : Prop :=
  0<B.b₀ ∧ 0<B.b₁ ∧ 0<B.b₂ ∧ 0<B.b₃ ∧ 0<B.b₄ ∧ 0<B.b₅ ∧ 0<B.b₆
instance {R : Type*} [Zero R] [LT R] [DecidableLT R] (B : Controls R) : Decidable B.Positive :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))
private def ok (p : HeightSextic) (b c d e g : ℕ) : Bool :=
  decide (120 * (-p.a).toNat + b * (-p.b).toNat + c * (-p.c).toNat + d * (-p.d).toNat +
    e * (-p.e).toNat + g * (-p.g).toNat <
    120 * p.a.toNat + b * p.b.toNat + c * p.c.toNat + d * p.d.toNat +
    e * p.e.toNat + g * p.g.toNat)
private def lin (p : HeightSextic) (b c d e g : ℕ) : ℤ :=
  120 * p.a + b * p.b + c * p.c + d * p.d + e * p.e + g * p.g
private theorem parts (x : ℤ) : (x.toNat:ℤ) - ((-x).toNat:ℤ) = x := by omega
private theorem ok_spec (p : HeightSextic) (b c d e g : ℕ) :
    ok p b c d e g = true ↔ 0 < lin p b c d e g := by
  unfold ok lin
  rw [decide_eq_true_eq, ← Int.ofNat_lt]
  push_cast
  rw [← sub_pos]
  apply iff_of_eq
  congr 1
  linear_combination 120 * parts p.a + (b:ℤ) * parts p.b + (c:ℤ) * parts p.c +
    (d:ℤ) * parts p.d + (e:ℤ) * parts p.e + (g:ℤ) * parts p.g
def positive (p : HeightSextic) (w : QuinticPaired.Band) : Bool :=
  let l := w.lo
  let u := w.hi
  if l = 0 then
    ok p (0) (0) (0) (0) (0) &&
    ok p (20*u) (0) (0) (0) (0) &&
    ok p (40*u) (8*u*u) (0) (0) (0) &&
    ok p (60*u) (24*u*u) (6*u*u*u) (0) (0) &&
    ok p (80*u) (48*u*u) (24*u*u*u) (8*u*u*u*u) (0) &&
    ok p (100*u) (80*u*u) (60*u*u*u) (40*u*u*u*u) (0) &&
    ok p (120*u) (120*u*u) (120*u*u*u) (120*u*u*u*u) (120*u*u*u*u*u*u)
  else
    ok p (120*l) (120*l*l) (120*l*l*l) (120*l*l*l*l) (120*l*l*l*l*l*l) &&
    ok p (100*l+20*u) (80*l*l+40*l*u) (60*l*l*l+60*l*l*u) (40*l*l*l*l+80*l*l*l*u) (120*l*l*l*l*l*u) &&
    ok p (80*l+40*u) (48*l*l+64*l*u+8*u*u) (24*l*l*l+72*l*l*u+24*l*u*u) (8*l*l*l*l+64*l*l*l*u+48*l*l*u*u) (120*l*l*l*l*u*u) &&
    ok p (60*l+60*u) (24*l*l+72*l*u+24*u*u) (6*l*l*l+54*l*l*u+54*l*u*u+6*u*u*u) (24*l*l*l*u+72*l*l*u*u+24*l*u*u*u) (120*l*l*l*u*u*u) &&
    ok p (40*l+80*u) (8*l*l+64*l*u+48*u*u) (24*l*l*u+72*l*u*u+24*u*u*u) (48*l*l*u*u+64*l*u*u*u+8*u*u*u*u) (120*l*l*u*u*u*u) &&
    ok p (20*l+100*u) (40*l*u+80*u*u) (60*l*u*u+60*u*u*u) (80*l*u*u*u+40*u*u*u*u) (120*l*u*u*u*u*u) &&
    ok p (120*u) (120*u*u) (120*u*u*u) (120*u*u*u*u) (120*u*u*u*u*u*u)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem positive_spec (p : HeightSextic) (w : QuinticPaired.Band) :
    p.positive w = true ↔ (p.controls (w.lo:ℤ) w.hi).Positive := by
  dsimp only [positive]
  split
  · rename_i hl
    rw [hl]
    simp only [Controls.Positive,controls,value,first,second,third,Bool.and_eq_true,
      ok_spec,lin,and_assoc]
    push_cast
    ring_nf
  · simp only [Controls.Positive,controls,value,first,second,third,Bool.and_eq_true,
      ok_spec,lin,and_assoc]
    push_cast
    ring_nf
set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
private theorem expansion (p : HeightSextic) (l u x : ℝ) :
    let B := p.controls l u
    120*(u-l)^6*p.value x =
      B.b₀*(u-x)^6 + 6*B.b₁*(u-x)^5*(x-l) + 15*B.b₂*(u-x)^4*(x-l)^2 +
      20*B.b₃*(u-x)^3*(x-l)^3 + 15*B.b₄*(u-x)^2*(x-l)^4 +
      6*B.b₅*(u-x)*(x-l)^5 + B.b₆*(x-l)^6 := by
  dsimp only [controls,value,first,second,third]
  ring
set_option maxRecDepth 16000 in
theorem positive_sound {p : HeightSextic} {w : QuinticPaired.Band}
    (hw : w.lo<w.hi) (hc : p.positive w=true) {x : ℝ}
    (hx : x ∈ Icc (w.lo:ℝ) w.hi) : 0 < p.value x := by
  have hz : (p.controls (w.lo:ℤ) w.hi).Positive := (positive_spec p w).mp hc
  have hr : (p.controls (w.lo:ℝ) w.hi).Positive := by
    dsimp only [Controls.Positive,controls,value,first,second,third] at hz ⊢
    exact_mod_cast hz
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hr
  have hL := sub_nonneg.mpr hx.1
  have hU := sub_nonneg.mpr hx.2
  have hwidth : (w.lo:ℝ)<w.hi := by exact_mod_cast hw
  have H := expansion p (w.lo:ℝ) w.hi x
  dsimp only at H
  have pos : 0 < 120*((w.hi:ℝ)-w.lo)^6*p.value x := by
    rw [H]
    rcases lt_or_ge x (w.hi:ℝ) with h|h
    · have hU' := sub_pos.mpr h
      positivity
    · have hL' := sub_pos.mpr (hwidth.trans_le h)
      positivity
  exact pos_of_mul_pos_right pos (by positivity)
end HeightSextic
end EHP.Certificates
