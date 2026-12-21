import Conjectures.Goldbach.FctBalanced.ShortLedger

/-
SPDX-License-Identifier: Apache-2.0
Evaluate each signed polynomial as the difference of two naturals.
-/

namespace ShortGrid.Verify
open SquareSmall (Form)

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
end ShortGrid.Verify

/-
SPDX-License-Identifier: Apache-2.0
The image modulo 9 of a binary cubic with binomial coefficients.
-/

namespace ShortGrid.Verify
open SquareSmall (Form)

variable {neg : Bool} {z D : ℕ} {g : Form} {x : Raw}

private lemma third (a : ℤ) :
    ∃ i k : ℤ, (i = 0 ∨ i = 1 ∨ i = -1) ∧ a = i + 3*k := by
  rcases (show a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 by omega) with h|h|h
  · exact ⟨0,a/3,by omega,by omega⟩
  · exact ⟨1,a/3,by omega,by omega⟩
  exact ⟨-1,a/3+1,by omega,by omega⟩

private lemma periodic (g : Form) (i j k l : ℤ) :
    g.F i j ≡ g.F (i+3*k) (j+3*l) [ZMOD 9] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨g.a*(i^2*k+3*i*k^2+3*k^3) +
      g.b*(i^2*l+2*i*k*j+6*i*k*l+3*k^2*j+9*k^2*l) +
      g.c*(j^2*k+2*j*l*i+6*j*l*k+3*l^2*i+9*l^2*k) +
      g.e*(j^2*l+3*j*l^2+3*l^3),?_⟩
  unfold Form.F
  ring

private lemma image (hr : Represents neg z (↑D) g) :
    (D^2 % 9 = 0) ∨ D^2 % 9 = g.a.natAbs^2 % 9 ∨ D^2 % 9 = g.e.natAbs^2 % 9 ∨
    D^2 % 9 = (g.a+3*g.b+3*g.c+g.e).natAbs^2 % 9 ∨
    D^2 % 9 = (g.a-3*g.b+3*g.c-g.e).natAbs^2 % 9 := by
  have hdir : ∃ r s : ℤ, (g.F r s)^2 = (D:ℤ)^2 := by
    obtain ⟨f,u,v,r,s,hi,hd,rfl⟩ := hr
    refine ⟨s,-v,?_⟩
    rw [Form.move_F,show u*s+r*(-v)=u*s-v*r by ring,show v*s+s*(-v)=0 by ring]
    simp only [Form.F,hi.ha,mul_zero,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    rw [mul_pow,← pow_mul,mul_comm (3:ℕ),pow_mul,hd]
    ring
  obtain ⟨r,s,hr⟩ := hdir
  obtain ⟨i,k,hi,rfl⟩ := third r
  obtain ⟨j,l,hj,rfl⟩ := third s
  have he := ((periodic g i j k l).pow 2).symm
  rw [hr] at he
  have aux (u : ℤ) (h : (g.F i j)^2 = u^2) : D^2 % 9 = u.natAbs^2 % 9 := by
    apply Int.natCast_modEq_iff.mp
    rw [Int.natCast_pow,Int.natCast_pow,Int.natAbs_sq,← h]
    exact he
  rcases hi with hi|hi|hi <;> rcases hj with hj|hj|hj <;> subst i j
  · left
    simpa using aux 0 (by unfold Form.F; ring)
  · exact Or.inr (Or.inr (Or.inl (aux _ (by unfold Form.F; ring))))
  · exact Or.inr (Or.inr (Or.inl (aux _ (by unfold Form.F; ring))))
  · exact Or.inr (Or.inl (aux _ (by unfold Form.F; ring)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (aux _ (by unfold Form.F; ring)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (aux _ (by unfold Form.F; ring)))))
  · exact Or.inr (Or.inl (aux _ (by unfold Form.F; ring)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (aux _ (by unfold Form.F; ring)))))
  exact Or.inr (Or.inr (Or.inr (Or.inl (aux _ (by unfold Form.F; ring)))))

def Raw.nine (x : Raw) (z : ℕ) : Bool :=
  if z ≤ 2123 then true else
  let d := z^10 % 9
  d == 0 || d == x.a^2 % 9 || d == (delta x.t x.w)^2 % 9 ||
    d == (delta (x.a+3*x.b+3*x.p+x.t) (3*x.q+x.w))^2 % 9 ||
    d == (delta (x.a+3*x.p+x.w) (3*x.b+3*x.q+x.t))^2 % 9

lemma Raw.Fits.nine_ok (hf : x.Fits g) {k : ℕ} (hk : k ∈ indices z)
    (hr : Represents neg z (↑(z^k:ℕ)) g) : x.nine z = true := by
  by_cases hz : z ≤ 2123
  · rw [Raw.nine,ite_eq_left hz]
  have h₅ : k = 5 := by simpa [indices,lt_of_not_ge hz] using hk
  subst k
  have hp : g.a+3*g.b+3*g.c+g.e =
      ((x.a+3*x.b+3*x.p+x.t:ℕ):ℤ) - (↑(3*x.q+x.w:ℕ):ℤ) := by
    rw [hf.a,hf.b,hf.c,hf.e]; push_cast; ring
  have hm : g.a-3*g.b+3*g.c-g.e =
      ((x.a+3*x.p+x.w:ℕ):ℤ) - (↑(3*x.b+3*x.q+x.t:ℕ):ℤ) := by
    rw [hf.a,hf.b,hf.c,hf.e]; push_cast; ring
  have hh := image hr
  rw [← pow_mul] at hh
  rw [Raw.nine,ite_eq_right hz]
  simp only [delta_eq hf.e,delta_eq hp,delta_eq hm,Bool.or_eq_true,beq_iff_eq,or_assoc]
  rw [← show g.a.natAbs = x.a by rw [hf.a,Int.natAbs_natCast]]
  exact hh

end ShortGrid.Verify

/-
SPDX-License-Identifier: Apache-2.0
Specialization of the integer certificate test to kernel natural arithmetic.
Each specialization is proved equal to the corresponding signed test.
-/

namespace ShortGrid.Verify.Fast
open SquareSmall (Form)

def delta (u v : ℕ) := Nat.add (Nat.sub u v) (Nat.sub v u)

def cut (neg : Bool) (z D n F H : ℕ) : Bool :=
  decide
    (Nat.mul (Nat.mul 2 (Nat.pow D 2))
        (Nat.add (Nat.pow H 3) (if neg = true then 0 else Nat.mul (Nat.mul 3 z) (Nat.pow F 2))) <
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
    if Nat.beq (Nat.mod z 2) 0 = true then if neg = true then 3736 else 100 else if neg = true then 9246 else 100
  else if Nat.beq (Nat.mod z 2) 0 = true then if neg = true then 165322 else 3000 else cap neg

def limit (neg : Bool) (z D : ℕ) := Nat.mul (Nat.mul (if neg = true then 2 else 2) z) (Nat.pow D 2)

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

end ShortGrid.Verify.Fast

/-
SPDX-License-Identifier: Apache-2.0
Cover the last coefficient by intervals on either side of the vertex.
The two boundary comparisons certify each pair of integer endpoints.
-/

namespace ShortGrid.Verify
open SquareSmall (Form)

def sweep (n : ℕ) (f : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) t (fun i r => if r == 0 then 0 else f i r) n

lemma sweep_ok {n t : ℕ} {f : ℕ → ℕ → ℕ} (h : sweep n f t ≠ 0) :
    t ≠ 0 ∧ ∀ i < n, ∃ data, f i data ≠ 0 := by
  induction n with
  | zero => exact ⟨h,by simp⟩
  | succ n ih =>
    change (if sweep n f t == 0 then 0 else f n (sweep n f t)) ≠ 0 at h
    split at h
    · contradiction
    rename_i hn
    obtain ⟨ht,hh⟩ := ih (by simpa using hn)
    refine ⟨ht,fun i hi => ?_⟩
    by_cases he : i = n
    · exact ⟨_,he.symm ▸ h⟩
    exact hh i (by omega)

def least (neg : Bool) (a A : ℤ) : ℤ :=
  max 2 (max ((3*A^2+3)/4) (if neg then 0 else (27*a^4+255)/256))

def lo (neg : Bool) (a A : ℤ) : ℤ :=
  4*(A^3+(if neg then -((cap neg):ℤ) else least neg a A)*a^2)

def hi (neg : Bool) (a A : ℤ) : ℤ :=
  4*(A^3+(if neg then -(least neg a A) else ((cap neg):ℤ))*a^2)

def flip (rev : Bool) (x : ℤ) := if rev then -x else x
def offset (_a b A : ℤ) := 3*b*A-b^3

variable {neg rev : Bool} {z : ℕ} {g : Form} {a b c e B : ℤ} {n data : ℕ}

lemma lower (hz : Base neg z) (hg : Reduced neg z g) : least neg g.a g.A ≤ (z:ℤ) := by
  have h₀ := hz.1
  have h₁ := hg.hA
  have h₂ := hg.ha
  unfold least
  split at h₂ <;> simp only [*,ite_true] <;> omega

lemma band (hz : Base neg z) (hg : Reduced neg z g) :
    lo neg g.a g.A ≤ (2*g.J)^2 ∧ (2*g.J)^2 ≤ hi neg g.a g.A := by
  have he := Form.square hg.good
  rw [hg.hd] at he
  have hb := mul_le_mul_of_nonneg_right (lower hz hg) (sq_nonneg g.a)
  have hc := mul_le_mul_of_nonneg_right
    (show (z:ℤ) ≤ cap neg by exact_mod_cast hz.le) (sq_nonneg g.a)
  unfold lo hi
  split_ifs at he ⊢ <;> constructor <;> linarith only [hb,hc,he]

lemma key (hg : g.good) : 2*g.J = offset g.a g.b g.A + g.a^2*g.e := by
  unfold Form.good at hg
  unfold Form.J offset Form.A
  linear_combination -g.a * hg

/-- j(i) = q + m i for m ≥ 0. The lower endpoint (exclusive) is
below the vertex or below the lower square bound. -/
def ends (m q l h s : ℤ) (n : ℕ) : Bool :=
  let x := q+m*(s-1)
  let y := q+m*(s+n)
  (decide (x < 0) || decide (x^2 < l)) && decide (0 ≤ y) && decide (h < y^2)

lemma ends_ok {m q l h s u : ℤ} (h₀ : 0 ≤ m) (he : ends m q l h s n = true)
    (hp : 0 ≤ q + m*u) (hl : l ≤ (q + m*u)^2) (hh : (q + m*u)^2 ≤ h) :
    s ≤ u ∧ u < s+n := by
  simp only [ends,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  constructor
  · by_contra! hu
    have h₁ := add_le_add_right (mul_le_mul_of_nonneg_left
      (show u ≤ s-1 by omega) h₀) q
    rcases he.1.1 with h|h
    · linarith
    exact (not_lt_of_ge (hl.trans (pow_le_pow_left₀ hp (by linarith) 2))) h
  by_contra! hu
  have h₁ := add_le_add_right (mul_le_mul_of_nonneg_left hu h₀) q
  exact (not_lt_of_ge ((pow_le_pow_left₀ he.1.2 (by linarith) 2).trans hh)) he.2


def rawEntry (a b c : ℤ) (rev : Bool) (s : ℤ) (i : ℕ) : Raw :=
  ⟨a.toNat,b.toNat,c.toNat,(-c).toNat,
   if rev then (-s).toNat else s.toNat+i,
   if rev then s.toNat+i else (-s).toNat⟩

lemma entry_fit (hg : Reduced neg z g) (s : ℤ) (i : ℕ) (he : flip rev (s+i) = g.e) :
    (rawEntry g.a g.b g.c rev s i).Fits g := by
  have h := hg.hn
  unfold Form.normal at h
  refine ⟨?_,?_,?_,?_,hg.good⟩ <;> simp only [rawEntry]
  · omega
  · omega
  · omega
  unfold flip at he
  split_ifs at * <;> omega

def strip (neg : Bool) (a b c : ℤ) (rev : Bool) (data : ℕ) : ℕ :=
  let A := b^2-a*c
  let q := flip rev (offset a b A)
  let s : ℤ := ((data % 131072:ℕ):ℤ) - 65536
  let n := data / 131072 % 16384
  if ends (a^2) q (lo neg a A) (hi neg a A) s n then
    sweep n (fun i => Fast.check neg (rawEntry a b c rev s i)) (data / 2147483648)
  else 0

lemma strip_ok (hs : strip neg g.a g.b g.c rev data ≠ 0)
    (h₀ : 0 ≤ flip rev (2*g.J)) (hz : Base neg z) (hg : Reduced neg z g) :
    Excluded neg z g := by
  let s : ℤ := ((data % 131072:ℕ):ℤ) - 65536
  let n := data / 131072 % 16384
  let q := flip rev (offset g.a g.b g.A)
  let f : ℕ → ℕ → ℕ := fun i => Fast.check neg (rawEntry g.a g.b g.c rev s i)
  change (if ends (g.a^2) q (lo neg g.a g.A) (hi neg g.a g.A) s n then
    sweep n f (data / 2147483648) else 0) ≠ 0 at hs
  split at hs
  · rename_i he
    have hj : q + g.a^2*flip rev g.e = flip rev (2*g.J) := by
      rw [key hg.good]
      unfold q flip
      split <;> ring
    have hb := band hz hg
    have h₂ : (q+g.a^2*flip rev g.e)^2 = (2*g.J)^2 := by
      rw [hj]; unfold flip; split <;> simp
    obtain ⟨hL,hU⟩ := ends_ok (sq_nonneg _) he (hj.symm ▸ h₀)
      (by rw [h₂]; exact hb.1) (by rw [h₂]; exact hb.2)
    let i := (flip rev g.e - s).toNat
    obtain ⟨t,ht⟩ := (sweep_ok hs).2 i (by unfold i; omega)
    have hi : flip rev (s+i) = g.e := by
      have : s+(i:ℤ) = flip rev g.e := by unfold i; omega
      rw [this]
      unfold flip
      split <;> simp
    unfold f at ht
    exact Fast.sound ht (entry_fit hg s i hi) hz hg
  contradiction

def row (neg : Bool) (a b c : ℤ) (data : ℕ) : ℕ :=
  let d := strip neg a b c false data
  if d == 0 then 0 else strip neg a b c true d

lemma row_ok (hs : row neg g.a g.b g.c data ≠ 0) : Clear neg g := by
  simp only [row] at hs
  split at hs
  · contradiction
  rename_i h
  intro z hz hg
  rcases le_total 0 (2*g.J) with hj|hj
  · exact strip_ok (rev:=false) (data:=data) (by simpa using h) hj hz hg
  exact strip_ok hs (by simp [flip]; omega) hz hg

end ShortGrid.Verify

/-
SPDX-License-Identifier: Apache-2.0
The remaining coefficient intervals for nonzero leading coefficient.
-/

namespace ShortGrid.Verify
open SquareSmall (Form)

def maxA (neg : Bool) : ℤ := if neg then 738 else 63
def maxLead (neg : Bool) : ℕ := if neg then 31 else 12

def lowerC (neg : Bool) (a b : ℕ) : ℤ :=
  -((maxA neg - (b:ℤ)^2) / (a:ℤ))

def upperC (neg : Bool) (a b : ℕ) : ℤ :=
  ((b:ℤ)^2 - if neg then 1 else -(maxA neg)) / (a:ℤ) + 1

def Chunk (neg : Bool) (a b : ℕ) (l u : ℤ) : Prop :=
  ∀ g : Form, g.a = a → g.b = b → l ≤ g.c → g.c < u → Clear neg g

def Column (neg : Bool) (a b : ℕ) := Chunk neg a b (lowerC neg a b) (upperC neg a b)

def Cover (P : ℕ → Prop) (l u : ℕ) : Prop := ∀ i, l ≤ i → i < u → P i

def Level (neg : Bool) (a : ℕ) := Cover (Column neg a) 0 (a/2+1)
def Complete (neg : Bool) := Cover (Level neg) 1 (maxLead neg + 1)

def scan (neg : Bool) (a b : ℕ) (l u : ℤ) (data : ℕ) : ℕ :=
  sweep (u-l).toNat (fun i => row neg a b (l+i)) data

variable {neg : Bool} {a b data i j k : ℕ} {l m u : ℤ} {P : ℕ → Prop}

theorem scan_ok (data : ℕ) (h : scan neg a b l u data = 1) : Chunk neg a b l u := by
  intro g ha hb hl hu
  have h₁ : scan neg a b l u data ≠ 0 := h.symm ▸ one_ne_zero
  obtain ⟨d,hd⟩ := (sweep_ok h₁).2 (g.c-l).toNat (by omega)
  apply row_ok (data:=d)
  rw [ha,hb,show l+((g.c-l).toNat:ℤ) = g.c by omega] at *; assumption

theorem join (h : Chunk neg a b l m) (h' : Chunk neg a b m u) : Chunk neg a b l u := by
  intro g ha hb hl hu
  rcases lt_or_ge g.c m with hx|hx
  · exact h _ ha hb hl hx
  exact h' _ ha hb hx hu

theorem start {v w : ℤ} (h : Chunk neg a b v w)
    (hl : v = lowerC neg a b) (hu : w = upperC neg a b) : Column neg a b := by
  rwa [hl,hu] at h

theorem first (h : P i) : Cover P i (i+1) := by
  intro j hj hj'
  rwa [show j=i by omega]

theorem together (h : Cover P i j) (h' : Cover P j k) : Cover P i k := by
  intro x hx hy
  rcases lt_or_ge x j with h₁|h₁
  · exact h _ hx h₁
  exact h' _ h₁ hy

lemma abs_le_of_scaled_sq {x m : ℤ} (h : 3*x^2 < 3*(m+1)^2) (hm : 0 ≤ m) :
    -m ≤ x ∧ x ≤ m := by
  constructor
  · by_contra! h₀
    have := pow_le_pow_left₀ (by omega : 0 ≤ m+1) (show m+1 ≤ -x by omega) 2
    nlinarith
  by_contra! h₀
  have := pow_le_pow_left₀ (by omega : 0 ≤ m+1) (show m+1 ≤ x by omega) 2
  nlinarith

variable {z : ℕ} {g : Form}

lemma A_range (hz : Base neg z) (hg : Reduced neg z g) :
    (if neg then 1 else -(maxA neg)) ≤ g.A ∧ g.A ≤ maxA neg := by
  have h : (z:ℤ) ≤ cap neg := by exact_mod_cast hz.le
  have h₁ := hg.hA
  have h₂ : 3*g.A^2 < 3*(maxA neg+1)^2 := by
    have hm : 4*((cap neg):ℤ) < 3*(maxA neg+1)^2 := by cases neg <;> decide
    omega
  obtain ⟨ha,hb⟩ := abs_le_of_scaled_sq h₂ (by cases neg <;> decide)
  refine ⟨?_,hb⟩
  split
  · have hx := hg.ha
    split at hx <;> grind
  exact ha

lemma a_range (hz : Base neg z) (hg : Reduced neg z g) :
    g.a ≤ (maxLead neg:ℤ) := by
  have h : (z:ℤ) ≤ cap neg := by exact_mod_cast hz.le
  have h₁ := (A_range hz hg).2
  have h₂ := hg.ha
  cases neg
  · by_contra! h₀
    have h₃ : 13 ≤ g.a := by norm_num [maxLead] at h₀; omega
    have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 13) h₃ 4
    norm_num [cap] at h h₂
    omega
  by_contra! h₀
  have h₃ : 32 ≤ g.a := by norm_num [maxLead] at h₀; omega
  have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 32) h₃ 2
  norm_num [maxA] at h₁ h₂
  omega

theorem Complete.elim (h : Complete neg) (hz : Base neg z) (hg : Reduced neg z g)
    (ha : 0 < g.a) (hb : 0 ≤ g.b) (hab : 2*g.b ≤ g.a) : Excluded neg z g := by
  have h₁ := a_range hz hg
  have h₂ := A_range hz hg
  unfold Form.A at h₂
  have hv := h g.a.toNat (by omega) (by omega) g.b.toNat (by omega) (by omega)
  refine hv g (by omega) (by omega) ?_ ?_ z hz hg
  · rw [lowerC,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,neg_le,
      Int.le_ediv_iff_mul_le ha]
    linarith only [h₂.2]
  rw [upperC,Int.toNat_of_nonneg ha.le,Int.toNat_of_nonneg hb,Int.lt_add_one_iff,
    Int.le_ediv_iff_mul_le ha]
  linarith only [h₂.1]

end ShortGrid.Verify
