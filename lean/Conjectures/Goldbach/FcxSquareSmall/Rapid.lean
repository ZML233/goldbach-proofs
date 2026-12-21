import Conjectures.Goldbach.FcxSquareSmall.Ledger

/-
SPDX-License-Identifier: Apache-2.0
Evaluate each signed polynomial as the difference of two naturals.
-/

namespace SquareSmall.Verify

def delta (u v : ℕ) := (u-v)+(v-u)

lemma delta_eq {u v : ℕ} {x : ℤ} (h : x = (u:ℤ)-v) : delta u v = x.natAbs := by
  unfold delta
  omega

structure Raw where
  a : ℕ
  b : ℕ
  p : ℕ
  q : ℕ
  t : ℕ
  w : ℕ

namespace Raw

def ap (x : Raw) := x.b^2+x.a*x.q
def am (x : Raw) := x.a*x.p
def bp (x : Raw) := x.b*x.p + x.a*x.w
def bm (x : Raw) := x.b*x.q + x.a*x.t
def cp (x : Raw) := x.p^2+x.q^2+x.b*x.w
def cm (x : Raw) := 2*x.p*x.q+x.b*x.t

def mid (x : Raw) := delta x.bp x.bm
def mag (x : Raw) :=
  delta (x.ap*x.cp+x.am*x.cm) ((x.mid / 2)^2+x.ap*x.cm+x.am*x.cp)

def valF (x : Raw) (r s m : ℕ) :=
  let v := (delta s m)^2
  delta (x.a*r^3 + 3*x.b*r^2*s + (3*x.p*r+x.t*s+x.w*m)*v)
    (3*x.b*r^2*m + (3*x.q*r+x.w*s+x.t*m)*v)

def valH (x : Raw) (r s m : ℕ) :=
  let v := (delta s m)^2
  delta (x.ap*r^2 + (x.bp*s+x.bm*m)*r + x.cp*v)
    (x.am*r^2 + (x.bm*s+x.bp*m)*r + x.cm*v)

structure Fits (x : Raw) (g : Form) : Prop where
  a : g.a = x.a
  b : g.b = x.b
  c : g.c = (x.p:ℤ)-x.q
  e : g.e = (x.t:ℤ)-x.w
  good : g.good

variable {x : Raw} {g : Form}

lemma Fits.A (h : x.Fits g) : g.A = (x.ap:ℤ)-x.am := by
  rw [Form.A,h.a,h.b,h.c]
  unfold ap am
  push_cast
  ring

lemma Fits.B (h : x.Fits g) : 2*g.B = (x.bp:ℤ)-x.bm := by
  rw [show 2*g.B = _ from h.good,h.a,h.b,h.c,h.e]
  unfold bp bm
  push_cast
  ring

lemma Fits.C (h : x.Fits g) : g.C = (x.cp:ℤ)-x.cm := by
  rw [Form.C,h.b,h.c,h.e]
  unfold cp cm
  push_cast
  ring

lemma Fits.mid (h : x.Fits g) : x.mid = 2*g.B.natAbs := by
  rw [Raw.mid,delta_eq h.B,Int.natAbs_mul]
  rfl

lemma Fits.mag (h : x.Fits g) : x.mag = g.disc.natAbs := by
  rw [Raw.mag,h.mid,show 2*g.B.natAbs/2 = g.B.natAbs by omega,← Int.natAbs_neg g.disc]
  apply delta_eq
  rw [Form.disc,h.A,h.C]
  push_cast
  rw [sq_abs]
  ring

lemma cast_delta_sq (s m : ℕ) : ((delta s m:ℕ):ℤ)^2 = ((s:ℤ)-m)^2 := by
  rw [delta_eq (show (s:ℤ)-m = (s:ℤ)-m from rfl),Int.natCast_natAbs,sq_abs]

lemma Fits.valF (h : x.Fits g) (r s m : ℕ) :
    x.valF r s m = (g.F r ((s:ℤ)-m)).natAbs := by
  unfold Raw.valF
  apply delta_eq
  rw [Form.F,h.a,h.b,h.c,h.e]
  push_cast
  rw [cast_delta_sq]
  ring

lemma Fits.valH (h : x.Fits g) (r s m : ℕ) :
    x.valH r s m = (g.H r ((s:ℤ)-m)).natAbs := by
  unfold Raw.valH
  apply delta_eq
  rw [Form.H,h.A,h.B,h.C]
  push_cast
  rw [cast_delta_sq]
  ring

def tryOne (neg : Bool) (z D : ℕ) (x : Raw) (data : ℕ) : ℕ :=
  let r := data % 4503599627370496
  let s := data / 4503599627370496 % 281474976710656
  let m := 140737488355328
  let F := x.valF r s m
  if Nat.gcd r (delta s m) == 1 && F != D && quick neg z D F (x.valH r s m)
  then data / 1267650600228229401496703205376 else 0

lemma Fits.probe (h : x.Fits g) (neg : Bool) (z D data : ℕ) :
    tryOne neg z D x data = Verify.probe neg z D g data := by
  simp only [tryOne,Verify.probe,test,h.valF,h.valH,Int.natAbs_natCast,
    show ∀ s : ℕ, delta s 140737488355328 = ((s:ℤ)-140737488355328).natAbs from
      fun s => delta_eq (by norm_num)]
  rfl

def run (neg : Bool) (z : ℕ) (x : Raw) (data : ℕ) : ℕ :=
  (indices z).foldl (fun d k =>
    if d == 0 then 0 else
    let D := z^k
    if limit neg z D ≤ top then d else tryOne neg z D x d) data

lemma Fits.run (h : x.Fits g) (neg : Bool) (z data : ℕ) :
    Raw.run neg z x data = powers neg z g (indices z) data := by
  simp only [Raw.run,powers,single,h.probe]

def prefilter (neg : Bool) (x : Raw) (z : ℕ) : Bool :=
  safeBase neg z &&
    (z % 3 != 0 || (x.a % 3 == 0 && delta x.t x.w % 3 == 0)) &&
    Nat.gcd (Nat.gcd (delta x.ap x.am) (x.mid/2)) (delta x.cp x.cm) == 1

lemma Fits.prefilter (h : x.Fits g) (neg : Bool) (z : ℕ) :
    Raw.prefilter neg x z = select neg z g := by
  rw [Raw.prefilter,select,h.mid,delta_eq h.A,delta_eq h.C,
    delta_eq h.e,h.a,Int.natAbs_natCast,show 2*g.B.natAbs/2 = g.B.natAbs by omega]

def check (neg : Bool) (x : Raw) (data : ℕ) : ℕ :=
  if x.mid % 2 == 0 then
    let z := x.mag
    if prefilter neg x z then run neg z x data else data
  else data

lemma Fits.check (h : x.Fits g) (neg : Bool) (data : ℕ) :
    Raw.check neg x data = handle neg g data := by
  have he : x.mid % 2 = 0 := by rw [h.mid]; omega
  simp only [Raw.check,he,beq_self_eq_true,ite_true,h.mag,h.prefilter,h.run,handle]

end Raw
end SquareSmall.Verify
