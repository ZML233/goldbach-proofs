import Conjectures.Goldbach.FcxSquareSmall.Nine

/-
SPDX-License-Identifier: Apache-2.0
Specialization of the integer certificate test to kernel natural arithmetic.
Each specialization is proved equal to the corresponding signed test.
-/

namespace SquareSmall.Verify.Fast

def delta (u v : ℕ) := Nat.add (Nat.sub u v) (Nat.sub v u)

def cut (neg : Bool) (z D n F H : ℕ) : Bool :=
  decide
    (Nat.mul (Nat.mul 2 (Nat.pow D 2))
        (Nat.add (Nat.pow H 3) (if neg = true then 0 else Nat.mul (Nat.mul 2 z) (Nat.pow F 2))) <
      Nat.mul (Nat.pow z 2) (Nat.pow n 6))

def tryMod (neg : Bool) (z D n F H : ℕ) : Bool :=
  (Nat.beq (Nat.mod D n) 0 && Nat.beq (Nat.mod F n) 0 && Nat.beq (Nat.gcd n (Nat.mul 3 H)) 1 ||
      Nat.beq (Nat.mod z 9) 0 && Nat.beq (Nat.mod D (Nat.mul 3 n)) 0 && Nat.beq (Nat.mod F (Nat.mul 3 n)) 0 &&
        Nat.beq (Nat.gcd n H) 1) &&
    cut neg z D n F H

def fallback (m H z : ℕ) : ℕ :=
  let v := Nat.div m (Nat.gcd m (Nat.pow (Nat.gcd m H) 128))
  if Nat.beq (Nat.mod v 3) 0 = true then
    if Nat.beq (Nat.mod z 9) 0 = true then Nat.div v 3 else Nat.div v (Nat.gcd v (Nat.pow 3 64))
  else v

def quick (neg : Bool) (z D F H : ℕ) : Bool :=
  let m := Nat.gcd D F
  if Nat.beq (Nat.gcd m (Nat.mul 3 H)) 1 = true then cut neg z D m F H
  else tryMod neg z D (fallback m H z) F H

def allowance (neg : Bool) (z : ℕ) : ℕ :=
  if Nat.beq (Nat.mod z 3) 0 = true then
    if Nat.beq (Nat.mod z 2) 0 = true then if neg = true then 3736 else 287 else if neg = true then 9246 else 711
  else if Nat.beq (Nat.mod z 2) 0 = true then if neg = true then 165322 else 12714 else cap neg

def limit (neg : Bool) (z D : ℕ) := Nat.mul (Nat.mul (if neg = true then 2 else 1) z) (Nat.pow D 2)

def safeBase (neg : Bool) (z : ℕ) : Bool := decide (1 < z) && z != 3 && decide (z ≤ allowance neg z)

def nine (x : Raw) (z : ℕ) : Bool :=
  if z ≤ 2123 then true
  else
    let d := Nat.mod (Nat.pow z 10) 9
    Nat.beq d 0 || Nat.beq d (Nat.mod (Nat.pow x.a 2) 9) ||
          Nat.beq d (Nat.mod (Nat.pow (delta x.t x.w) 2) 9) ||
        Nat.beq d
          (Nat.mod
            (Nat.pow
              (delta (Nat.add (Nat.add (Nat.add x.a (Nat.mul 3 x.b)) (Nat.mul 3 x.p)) x.t)
                (Nat.add (Nat.mul 3 x.q) x.w))
              2)
            9) ||
      Nat.beq d
        (Nat.mod
          (Nat.pow
            (delta (Nat.add (Nat.add x.a (Nat.mul 3 x.p)) x.w)
              (Nat.add (Nat.add (Nat.mul 3 x.b) (Nat.mul 3 x.q)) x.t))
            2)
          9)

def check (neg : Bool) (x : Raw) (data : ℕ) : ℕ :=
  let ap := Nat.add (Nat.pow x.b 2) (Nat.mul x.a x.q)
  let am := Nat.mul x.a x.p
  let bp := Nat.add (Nat.mul x.b x.p) (Nat.mul x.a x.w)
  let bm := Nat.add (Nat.mul x.b x.q) (Nat.mul x.a x.t)
  let cp := Nat.add (Nat.add (Nat.pow x.p 2) (Nat.pow x.q 2)) (Nat.mul x.b x.w)
  let cm := Nat.add (Nat.mul (Nat.mul 2 x.p) x.q) (Nat.mul x.b x.t)
  let mid := delta bp bm
  if Nat.beq (Nat.mod mid 2) 0 = true then
    let z :=
      delta (Nat.add (Nat.mul ap cp) (Nat.mul am cm))
        (Nat.add (Nat.add (Nat.pow (Nat.div mid 2) 2) (Nat.mul ap cm)) (Nat.mul am cp))
    if
        (safeBase neg z &&
                (Nat.mod z 3 != 0 ||
                  Nat.beq (Nat.mod x.a 3) 0 && Nat.beq (Nat.mod (delta x.t x.w) 3) 0) &&
              Nat.beq (Nat.gcd (Nat.gcd (delta ap am) (Nat.div mid 2)) (delta cp cm)) 1 &&
            nine x z) =
          true then
      List.foldl
        (fun (d : ℕ) (k : ℕ) =>
          if Nat.beq d 0 = true then 0
          else
            let D := Nat.pow z k
            if limit neg z D ≤ top then d
            else
              let r := Nat.mod d 4503599627370496
              let s := Nat.mod (Nat.div d 4503599627370496) 281474976710656
              let m := 140737488355328
              let v := Nat.pow (delta s m) 2
              let F :=
                delta
                  (Nat.add
                    (Nat.add (Nat.mul x.a (Nat.pow r 3))
                      (Nat.mul (Nat.mul (Nat.mul 3 x.b) (Nat.pow r 2)) s))
                    (Nat.mul
                      (Nat.add (Nat.add (Nat.mul (Nat.mul 3 x.p) r) (Nat.mul x.t s)) (Nat.mul x.w m))
                      v))
                  (Nat.add (Nat.mul (Nat.mul (Nat.mul 3 x.b) (Nat.pow r 2)) m)
                    (Nat.mul
                      (Nat.add (Nat.add (Nat.mul (Nat.mul 3 x.q) r) (Nat.mul x.w s)) (Nat.mul x.t m))
                      v))
              let H :=
                delta
                  (Nat.add (Nat.add (Nat.mul ap (Nat.pow r 2)) (Nat.mul (Nat.add (Nat.mul bp s) (Nat.mul bm m)) r))
                    (Nat.mul cp v))
                  (Nat.add (Nat.add (Nat.mul am (Nat.pow r 2)) (Nat.mul (Nat.add (Nat.mul bm s) (Nat.mul bp m)) r))
                    (Nat.mul cm v))
              if (Nat.beq (Nat.gcd r (delta s m)) 1 && F != D && quick neg z D F H) = true then
                Nat.div d 1267650600228229401496703205376
              else 0)
        data (indices z)
    else data
  else data

def guarded (neg : Bool) (x : Raw) (data : ℕ) : ℕ :=
  if x.mid % 2 == 0 then
    let z := x.mag
    if Raw.prefilter neg x z && x.nine z then Raw.run neg z x data else data
  else data

theorem check_eq (neg : Bool) (x : Raw) (data : ℕ) :
    check neg x data = guarded neg x data := by rfl

theorem sound {neg : Bool} {x : Raw} {g : Form} {data z : ℕ}
    (h : check neg x data ≠ 0) (hf : x.Fits g) (hz : Base neg z) (hg : Reduced neg z g) :
    Excluded neg z g := by
  intro k hk hl hr
  have h₁ : x.mid % 2 = 0 := by rw [hf.mid]; omega
  have h₂ : x.mag = z := by rw [hf.mag,hg.hd]; split <;> simp
  have h₃ := hf.nine_ok hk hr
  simp only [check_eq,guarded,h₁,h₂,beq_self_eq_true,ite_true,hf.prefilter,select_ok hz hg,
    h₃,Bool.and_true,hf.run] at h
  exact (powers_ok h).2 k hk hl hr

end SquareSmall.Verify.Fast
