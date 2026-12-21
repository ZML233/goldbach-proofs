import Conjectures.Goldbach.FcxSquareSum.PositiveRead

/-
SPDX-License-Identifier: Apache-2.0
Natural number operations for kernel reduction of the certificate.
The closed tests are definitionally equal to the tests on forms.
-/
namespace PositiveGrid.Verify.Fast
open SquareSmall.Verify (Raw)
open EndGrid.Read (bundle direct)

def subabs (u v : ℕ) := Nat.add (Nat.sub u v) (Nat.sub v u)

def residual (d m n : ℕ) :=
  Nat.beq (Nat.mod (Nat.add m d) 9) (Nat.mod n 9) ||
    Nat.beq (Nat.mod m 9) (Nat.mod (Nat.add n d) 9)

def check9 (x : Raw) (D : ℕ) :=
  let d := Nat.mod D 9
  residual d x.a 0 || residual d x.t x.w ||
    residual d (Nat.add (Nat.add x.a (Nat.mul 3 (Nat.add x.b x.p))) x.t)
      (Nat.add (Nat.mul 3 x.q) x.w) ||
    residual d (Nat.add (Nat.add x.a (Nat.mul 3 x.p)) x.w)
      (Nat.add (Nat.mul 3 (Nat.add x.b x.q)) x.t)

def fits (z D n F H : ℕ) :=
  let A := Nat.mul (Nat.mul 2 (Nat.pow D 2)) (Nat.pow H 3)
  let B := Nat.mul (Nat.pow z 2) (Nat.pow n 6)
  let C := Nat.pow F 2
  decide (Nat.add A (Nat.mul (Nat.mul 6 (Nat.pow 2 210)) C) < B) ||
    (decide (A ≤ B) && decide
      (Nat.mul (Nat.mul (Nat.pow (Nat.mul 6 C) 3) 16)
        (Nat.pow (Nat.mul z (Nat.pow D 2)) 4) < Nat.pow (Nat.sub B A) 3))

def single (z D : ℕ) (x : Raw) (a : ℕ) :=
  let r := Nat.mod a 1125899906842624
  let s := Nat.mod (Nat.div a 1125899906842624) 1125899906842624
  let m := 562949953421312
  let v := Nat.pow (subabs s m) 2
  let rr := Nat.pow r 2
  let F := subabs (Nat.add
    (Nat.add (Nat.mul x.a (Nat.pow r 3)) (Nat.mul (Nat.mul (Nat.mul 3 x.b) rr) s))
    (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul 3 x.p) r) (Nat.mul x.t s)) (Nat.mul x.w m)) v))
    (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 x.b) rr) m)
      (Nat.mul (Nat.add (Nat.add (Nat.mul (Nat.mul 3 x.q) r) (Nat.mul x.w s)) (Nat.mul x.t m)) v))
  let ap := Nat.add (Nat.pow x.b 2) (Nat.mul x.a x.q)
  let am := Nat.mul x.a x.p
  let bp := Nat.add (Nat.mul x.b x.p) (Nat.mul x.a x.w)
  let bm := Nat.add (Nat.mul x.b x.q) (Nat.mul x.a x.t)
  let cp := Nat.add (Nat.add (Nat.pow x.p 2) (Nat.pow x.q 2)) (Nat.mul x.b x.w)
  let cm := Nat.add (Nat.mul (Nat.mul 2 x.p) x.q) (Nat.mul x.b x.t)
  let H := subabs
    (Nat.add (Nat.add (Nat.mul ap rr) (Nat.mul (Nat.add (Nat.mul bp s) (Nat.mul bm m)) r)) (Nat.mul cp v))
    (Nat.add (Nat.add (Nat.mul am rr) (Nat.mul (Nat.add (Nat.mul bm s) (Nat.mul bp m)) r)) (Nat.mul cm v))
  let n := Nat.gcd D F
  if Nat.beq (Nat.gcd n (Nat.mul 3 H)) 1 then
    Nat.beq (Nat.gcd r (subabs s m)) 1 && F != D && fits z D n F H
  else direct false z D x a

theorem single_eq (z D : ℕ) (x : Raw) (a : ℕ) : single z D x a = Verify.single z D x a := by
  rfl

def test (z D : ℕ) (x : Raw) (a : ℕ) : ℕ :=
  if Nat.beq x.a 0 && direct false z D x 633825300114114700748351602689 then a else
  if Nat.beq (Nat.mod a 2) 0 then
    if single z D x (Nat.div a 2) then Nat.div a 2535301200456458802993406410752 else 0
  else if bundle false z D x (Nat.div a 2) then Nat.div a 5164499756173817179311838344006023748659411585658447025661318713081295244033682389259290706560275662871806343945494986752 else 0

def pass (z : ℕ) (x : Raw) (l : List ℕ) (data : ℕ) :=
  l.foldl (fun d k => if Nat.beq d 0 then 0 else
    let D := Nat.pow z k
    if 34359738368 < Nat.mul z (Nat.pow D 2) ∧
       (k=5 ∨ Nat.mul z (Nat.pow D 2) < 191561942608236107294793378393788647952342390272950272) ∧ check9 x D then
      test z D x d else d) data

theorem pass_eq (z : ℕ) (x : Raw) (l : List ℕ) (data : ℕ) :
    pass z x l data = Verify.run z x l data := by rfl

def check (x : Raw) (data : ℕ) : ℕ :=
  let ap := Nat.add (Nat.pow x.b 2) (Nat.mul x.a x.q)
  let am := Nat.mul x.a x.p
  let bp := Nat.add (Nat.mul x.b x.p) (Nat.mul x.a x.w)
  let bm := Nat.add (Nat.mul x.b x.q) (Nat.mul x.a x.t)
  let cp := Nat.add (Nat.add (Nat.pow x.p 2) (Nat.pow x.q 2)) (Nat.mul x.b x.w)
  let cm := Nat.add (Nat.mul (Nat.mul 2 x.p) x.q) (Nat.mul x.b x.t)
  let mid := subabs bp bm
  if Nat.beq (Nat.mod mid 2) 0 = true then
    let z :=
      subabs (Nat.add (Nat.mul ap cp) (Nat.mul am cm))
        (Nat.add (Nat.add (Nat.pow (Nat.div mid 2) 2) (Nat.mul ap cm)) (Nat.mul am cp))
    if (decide (1 < z) && decide (z ≤ 225000) && true &&
        (Nat.mod z 3 != 0 || Nat.beq (Nat.mod x.a 3) 0 && Nat.beq (Nat.mod (subabs x.t x.w) 3) 0) &&
        Nat.beq (Nat.gcd (Nat.gcd (subabs ap am) (Nat.div mid 2)) (subabs cp cm)) 1) then
      pass z x (EndGrid.indices z) data else data
  else data

theorem check_eq (x : Raw) (a : ℕ) : check x a = Verify.check x a := by rfl

end PositiveGrid.Verify.Fast
