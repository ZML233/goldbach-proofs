import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted for the Erdős 931 task from Xiru An with Claude and OpenAI Codex,
with the proof and finite identity data of Peilin Liu.
https://github.com/dawncx0825/erdos-931-palomar/tree/291365a98bee2671e0d6733ca752fce9498cce63
https://github.com/peilinliu66-dev/number-theory-notes/tree/1cc7ace8ca2f4c33eba378d5360543f47472cc1d/Erdos-931
OpenAI math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1. Mathlib contributors.
Related Vojta work by Alpöge et al., Anthropic, PBC and Luke Sernau with Claude.
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Changes include proofs, certificate computations, coefficients and rearranged dependencies.
Apache License, Version 2.0. The entry file contains the full license and notices.
-/

/- Comp -/
section
namespace JSP773.Comp

def slotMask (S T : Nat) : Nat := (2 ^ (S - T) - 1) <<< T

def mask (S T : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => mask S T r ||| (slotMask S T <<< (S * r))

def dig (S n j : Nat) : Nat := (n >>> (S * j)) % 2 ^ S

def digOk (S T r n : Nat) : Bool := (n >>> (S * r) == 0) && (n &&& mask S T r == 0)

def P : Nat := 100003
def binom (n k : Nat) : Nat := (List.range k).foldl (fun acc i => acc * (n - i) / (i + 1)) 1
def pw (b e : Nat) : Nat := b ^ e % P

structure Rec where
  k : Nat
  l : Nat
  Ln : Nat
  Ld : Nat
  op : Bool
  Hn : Nat
  Hd : Nat
  w : Nat
  x : Nat
  y : Nat
  u : Nat
  v : Nat
  I : Int
  J : Int

def stepList (s : Nat) (hi : Int) : List Nat :=
  if hi < (s : Int) then [] else (List.range ((hi - s).toNat / 2 + 1)).map (fun t => s + 2 * t)

def cols (R : Rec) : List (Nat × Nat × Nat) :=
  let A : Int := (R.k : Int) - 1
  let B : Int := (R.l : Int) - 1
  (List.range (R.w + 1)).flatMap fun (d : Nat) =>
    let c : Int := ((d : Int) - R.x) * A - R.x - R.I
    let e : Int := ((R.w : Int) - d - R.y) * B - R.y - R.J
    let h0 : Nat := (((R.v : Int) - B * ((R.w : Int) - d)) % 2).toNat
    (stepList h0 (e + max c 0)).flatMap fun (h : Nat) =>
      let eh : Int := e - h
      let gmax : Int := min (c + (eh * R.Ln) / R.Ld) (c + (eh * R.Hn) / R.Hd)
      let g0 : Nat := (((R.u : Int) - A * d) % 2).toNat
      (stepList g0 gmax).filterMap fun (g : Nat) =>
        let lf : Int := (c - g) * R.Ld + eh * R.Ln
        let rt : Int := (c - g) * R.Hd + eh * R.Hn
        if decide (0 ≤ lf) && decide (0 ≤ rt) && decide (0 < lf * R.Hd + rt * R.Ld) && (R.op || decide (0 < lf))
        then some (d, g, h) else none

def coprimePairs (w : Nat) : List (Nat × Nat) :=
  (List.range w).flatMap fun a => (List.range w).filterMap fun b =>
    if 1 ≤ a ∧ 1 ≤ b ∧ Nat.gcd a b = 1 then some (a, b) else none

inductive Kind
  | cons (uu vv hh : Nat)
  | cap (r : Nat)

def consRows (w x y i j : Nat) : List Kind :=
  let t := (coprimePairs w).flatMap fun pr =>
    (List.range (w - (x + i) * pr.1 - (y + j) * pr.2)).map fun hh => Kind.cons pr.1 pr.2 hh
  if w < t.length then (List.range (w + 1)).map Kind.cap else t

def kap (w : Nat) : Kind → Nat → Nat
  | .cons uu vv hh, d => binom d hh * pw uu d * pw vv (w - d) % P
  | .cap r, d => if d = r then 1 else 0

def Xn (K t : Nat) : Nat := (2 * t + P - K) % P
def Wn (K t : Nat) : Nat := if t % 2 = 1 then (P - binom K t % P) % P else binom K t % P

def sideX (K i t : Nat) (cl : List (Nat × Nat × Nat)) : List Nat :=
  cl.map fun p => pw (Wn K t) p.1 * pw (Xn K t) (p.2.1 - i) * binom p.2.1 i % P

def sideY (L w j s : Nat) (cl : List (Nat × Nat × Nat)) : List Nat :=
  cl.map fun p => pw (Wn L s) (w - p.1) * pw (Xn L s) (p.2.2 - j) * binom p.2.2 j % P

def zip3 : List Nat → List Nat → List Nat → List Nat
  | a :: as, b :: bs, c :: cs => (a * b % P * c % P) :: zip3 as bs cs
  | _, _, _ => []

def rowsFlat (R : Rec) : List (List Nat) :=
  let cl := cols R
  let K := R.k - 1
  let L := R.l - 1
  let n := R.w - R.x - R.y
  (List.range n).flatMap fun i =>
    let Rs := (List.range ((K + 2 - (R.u + i) % 2) / 2)).map fun t => sideX K i t cl
    (List.range (n - i)).flatMap fun j =>
      let Ss := (List.range ((L + 2 - (R.v + j) % 2) / 2)).map fun s => sideY L R.w j s cl
      (consRows R.w R.x R.y i j).flatMap fun κ =>
        let cd := cl.map fun p => kap R.w κ p.1
        Rs.flatMap fun ra => Ss.map fun sb => zip3 ra sb cd

def dot : List Nat → List Nat → Nat
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0

def chk (S U r : Nat) (np : List Nat) : List (List Nat) → List Nat → Nat → Bool
  | row :: rs, q :: qs, i =>
      (dot row np == 2 ^ (S * i) + P * q) && digOk S U r q && chk S U r np rs qs (i + 1)
  | [], [], _ => true
  | _, _, _ => false

def certOk (R : Rec) (S : Nat) (np qp : List Nat) : Bool :=
  let rows := rowsFlat R
  let r := qp.length
  let c := (cols R).length
  decide (c * 2 ^ (17 + 17) ≤ 2 ^ S) && decide (P * 2 ^ (S - 17) < 2 ^ S) &&
    np.length == c && np.all (digOk S 17 r) && chk S (S - 17) r np rows qp 0

def descs (R : Rec) : List (Nat × Nat × Kind × Nat × Nat) :=
  let K := R.k - 1
  let L := R.l - 1
  let n := R.w - R.x - R.y
  (List.range n).flatMap fun i =>
    (List.range (n - i)).flatMap fun j =>
      (consRows R.w R.x R.y i j).flatMap fun κ =>
        (List.range ((K + 2 - (R.u + i) % 2) / 2)).flatMap fun t =>
          (List.range ((L + 2 - (R.v + j) % 2) / 2)).map fun s => (i, j, κ, t, s)

def entN (R : Rec) (D : Nat × Nat × Kind × Nat × Nat) (p : Nat × Nat × Nat) : Nat :=
  (pw (Wn (R.k - 1) D.2.2.2.1) p.1 * pw (Xn (R.k - 1) D.2.2.2.1) (p.2.1 - D.1) * binom p.2.1 D.1 % P) *
    (pw (Wn (R.l - 1) D.2.2.2.2) (R.w - p.1) * pw (Xn (R.l - 1) D.2.2.2.2) (p.2.2 - D.2.1) *
      binom p.2.2 D.2.1 % P) % P * kap R.w D.2.2.1 p.1 % P

def dD : Nat × Nat × Kind × Nat × Nat := (0, 0, .cap 0, 0, 0)

def rowAt (R : Rec) (idx : Nat) : List Nat := (cols R).map (entN R ((descs R).getD idx dD))

def rowChk (R : Rec) (S U r : Nat) (np : List Nat) (qp : List Nat) (i : Nat) : Bool :=
  (dot (rowAt R i) np == 2 ^ (S * i) + P * qp.getD i 0) && digOk S U r (qp.getD i 0)

def blockChk (R : Rec) (S U r : Nat) (np qp : List Nat) (lo n : Nat) : Bool :=
  (List.range' lo n).all (rowChk R S U r np qp)

def headChk (R : Rec) (S : Nat) (np qp : List Nat) : Bool :=
  let r := qp.length
  let c := (cols R).length
  decide (c * 2 ^ (17 + 17) ≤ 2 ^ S) && decide (P * 2 ^ (S - 17) < 2 ^ S) &&
    np.length == c && np.all (digOk S 17 r) && (descs R).length == r

def rowOf (R : Rec) (D : Nat × Nat × Kind × Nat × Nat) : List Nat :=
  let cl := cols R
  zip3 (sideX (R.k - 1) D.1 D.2.2.2.1 cl) (sideY (R.l - 1) R.w D.2.1 D.2.2.2.2 cl)
    (cl.map fun p => kap R.w D.2.2.1 p.1)

def blockRows (R : Rec) (lo n : Nat) : List (List Nat) :=
  (((descs R).drop lo).take n).map (rowOf R)

def chk2 (S U r : Nat) (np qp : List Nat) : List (List Nat) → Nat → Bool
  | row :: rs, i =>
      (dot row np == 2 ^ (S * i) + P * qp.getD i 0) && digOk S U r (qp.getD i 0) &&
        chk2 S U r np qp rs (i + 1)
  | [], _ => true

def blockChk2 (R : Rec) (S U r : Nat) (np qp : List Nat) (lo n : Nat) : Bool :=
  chk2 S U r np qp (((rowsFlat R).drop lo).take n) lo

end JSP773.Comp
end

/- KryCore -/
section
namespace JSP773.Kry
open JSP773.Comp

def prime : ℕ := 131071
def width : ℕ := 51
def bmask (n : ℕ) := (1 <<< (width*n)) - 1
def reps (n : ℕ) := bmask n / bmask 1
def band (m x : ℕ) := (m &&& x) + (m &&& (x >>> 17)) + (m &&& (x >>> 34))
def norm (n x : ℕ) := band (prime * reps n) x
def sqSum (x y : ℕ) := (x*y) % prime
def xval (K t : ℕ) : ℕ := (2*t + prime - K) % prime
def wval (K t : ℕ) : ℕ :=
  if t % 2 = 1 then (prime - binom K t % prime) % prime else binom K t % prime

def colK (w : ℕ) : Kind → ℕ → ℕ
  | .cons a b c, r => binom r c * a^r * b^(w-r) % prime
  | .cap e, r => if r=e then 1 else 0

structure Power where
  r : ℕ
  a : ℕ
  b : ℕ
  n : ℕ

abbrev Desc := ℕ × ℕ × Kind × ℕ × ℕ

def slotSum (x a i : ℕ) := binom a i * x^(a-i) % prime

def geom (x a : ℕ) : ℕ → ℕ → ℕ
  | 0, i => slotSum x a i
  | t+1, i =>
    let n := 2^t
    let z := ((List.range (i+1)).map fun j =>
       slotSum x (2*n) (i-j) * geom x a t j).sum
    geom x a t i + (norm n z <<< (width*n))

def layerK (R : Rec) (d : Desc) (v : Power) : ℕ :=
  let j := d.2.1
  let s := d.2.2.2.2
  let L := R.l-1
  wval L s ^ (R.w-v.r) * slotSum (xval L s) v.b j * colK R.w d.2.2.1 v.r % prime

def layerV (R : Rec) (d : Desc) (v : Power) : ℕ :=
  wval (R.k-1) d.2.2.2.1 ^ v.r * layerK R d v % prime

def packedRow (R : Rec) (d : Desc) (height : ℕ) : List Power → ℕ
  | [] => 0
  | v :: vs =>
    let x := xval (R.k-1) d.2.2.2.1
    let a := (geom x v.a height d.1) &&& bmask v.n
    layerV R d v * a + (packedRow R d height vs <<< (width*v.n))

def seed (n : ℕ) : List Power → ℕ
  | [] => 0
  | v :: vs =>
    let s := seed n vs
    let e := 1 <<< (width*(n-1))
    e + (s <<< (width*(n-v.n)))

def borders (n : ℕ) : List Power → ℕ
  | [] => 0
  | v :: vs => (1 <<< (width*(n-v.n))) + borders (n-v.n) vs

def value (n m : ℕ) (state row : ℕ) := band (prime*m) ((state*row) >>> (width*(n-1)))

def takeSlot (n v j : ℕ) := (v >>> (width*n*j)) &&& bmask n

def update (n d m br state row pivot θ : ℕ) : ℕ × Bool :=
  let vals := value n m state row
  let block := pivot / 2
  let carry := pivot % 2 == 1
  let cp := takeSlot n state block
  let a := takeSlot n vals block
  let z := (a * state + (4*prime * m - vals) * cp)
  let legal := (cp &&& (bmask 1 * br)) == prime * ((((cp + 3*br) >>> 17)) &&& (3*br))
  let out := if carry then z +
      (((cp >>> width) + (prime - θ)*cp) <<< (width*n*block))
    else z
  (norm (n*d) out, decide (block<d) && !(a % prime == 0) && (!carry || legal))

def checkFrom (R : Rec) (ls : List Power) (n d m br height : ℕ) :
    List Desc → ℕ → ℕ → Bool
  | [], _, _ => true
  | t :: ts, state, pivots =>
    let row := norm n (packedRow R t height ls)
    let θ := xval (R.k-1) t.2.2.2.1 ^ 2 % prime
    let r := update n d m br state row (pivots % 128) θ
    r.2 && checkFrom R ls n d m br height ts r.1 (pivots / 128)

def checkAll (R : Rec) (ls : List Power) (height pivots : ℕ) : Bool :=
  let n := (ls.map Power.n).sum
  let d := ls.length
  let m := bmask (n*d) / bmask n
  checkFrom R ls n d m (borders n ls) height (descs R) (seed n ls) pivots

end JSP773.Kry
end

/- KryQuick -/
section
namespace JSP773.Kry
open JSP773.Comp

def bc (K : ℕ) : ℕ → ℕ
 | 0 => 1
 | i+1 => bc K i * (K-i) / (i+1)

def qw (K t : ℕ) : ℕ :=
  if t % 2 = 1 then (prime - bc K t % prime) % prime else bc K t % prime

def geo0 (x : ℕ) : ℕ → ℕ
 | 0 => 1
 | t+1 =>
   let n:=2^t
   let u:=geo0 x t
   u + (norm n (x^(2*n) % prime * u) <<< (width*n))

def geo1 (x : ℕ) : ℕ → ℕ
 | 0 => 0
 | t+1 =>
   let n:=2^t
   let u:=geo1 x t
   u + (norm n (x^(2*n) % prime * u + (2*n*x^(2*n-1) % prime) * geo0 x t) <<< (width*n))

def qgeo (x a h i : ℕ) : ℕ :=
  if a=0 then
    if i=0 then geo0 x h
    else if i=1 then geo1 x h
    else geom x a h i
  else if a=1 then
    if i=0 then norm (2^h) (x * geo0 x h)
    else if i=1 then norm (2^h) (geo0 x h + x * geo1 x h)
    else geom x a h i
  else geom x a h i

def layerW (L w j s : ℕ) (d : Kind) (b r : ℕ) : ℕ :=
  qw L s ^ (w-r) * slotSum (xval L s) b j * colK w d r % prime

def rowAux (K L w height i j t s : ℕ) (d : Kind) : List Power → ℕ
  | [] => 0
  | ⟨r,a,b,n⟩ :: vs =>
    let x := xval K t
    let y := (qgeo x a height i) &&& bmask n
    let e := qw K t ^ r * layerW L w j s d b r % prime
    e * y + (rowAux K L w height i j t s d vs <<< (width*n))

def qrow (R : Rec) (height : ℕ) (vs : List Power) : Desc → ℕ
 | (i,j,κ,t,s) => rowAux (R.k-1) (R.l-1) R.w height i j t s κ vs

def quickFrom (R : Rec) (ls : List Power) (n d m br height : ℕ) :
    List Desc → ℕ → ℕ → Bool
  | [], _, _ => true
  | t :: ts, state, pivots =>
    let row := norm n (qrow R height ls t)
    let θ := xval (R.k-1) t.2.2.2.1 ^ 2 % prime
    let r := update n d m br state row (pivots % 128) θ
    r.2 && quickFrom R ls n d m br height ts r.1 (pivots / 128)

def quickAll (R : Rec) (ls : List Power) (height pivots : ℕ) : Bool :=
  let n := (ls.map Power.n).sum
  let d := ls.length
  let m := bmask (n*d) / bmask n
  quickFrom R ls n d m (borders n ls) height (descs R) (norm (n*d) (seed n ls)) pivots

end JSP773.Kry
end

/- DPack -/
section
namespace JSP773.DPack

open Finset JSP773.Comp

lemma testBit_slotMask (S T b : ℕ) : (slotMask S T).testBit b = decide (T ≤ b ∧ b < S) := by
  rw [slotMask, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
  by_cases h : T ≤ b <;> simp [h] <;> omega

lemma testBit_mask {S T : ℕ} (r b : ℕ) :
    (mask S T r).testBit b = true ↔ ∃ j < r, S * j + T ≤ b ∧ b < S * j + S := by
  induction r with
  | zero => simp [mask]
  | succ r ih =>
    rw [mask, Nat.testBit_lor, Bool.or_eq_true, ih, Nat.testBit_shiftLeft, testBit_slotMask]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨r, by omega, by omega, by omega⟩
    · rintro ⟨j, hj, h⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | rfl
      · exact Or.inl ⟨j, hj', h⟩
      · right; simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq]; omega

lemma dig_lt {S T r n : ℕ} (h : n &&& mask S T r = 0) {j : ℕ} (hj : j < r) : dig S n j < 2 ^ T := by
  refine Nat.lt_pow_two_of_testBit _ fun b hb => ?_
  rw [dig, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hbS : b < S
  · have hm : (mask S T r).testBit (S * j + b) = true := (testBit_mask r _).2 ⟨j, hj, by omega, by omega⟩
    have h0 := congrArg (fun z => z.testBit (S * j + b)) h
    simp only [Nat.testBit_land, hm, Bool.and_true, Nat.zero_testBit] at h0
    simp [h0]
  · simp [hbS]

lemma dig_zero (S n : ℕ) : dig S n 0 = n % 2 ^ S := by simp [dig]

lemma dig_succ (S n j : ℕ) : dig S n (j + 1) = dig S (n / 2 ^ S) j := by
  simp only [dig, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 3; ring

lemma eq_sum_dig {S : ℕ} (r : ℕ) {n : ℕ} (h : n >>> (S * r) = 0) :
    n = ∑ j ∈ range r, dig S n j * 2 ^ (S * j) := by
  induction r generalizing n with
  | zero => simpa using h
  | succ r ih =>
    have h' : (n / 2 ^ S) >>> (S * r) = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, ← Nat.shiftRight_eq_div_pow]
      rw [show S + S * r = S * (r + 1) by ring]; exact h
    rw [sum_range_succ', dig_zero, mul_zero, pow_zero, mul_one]
    simp_rw [dig_succ, show ∀ j, S * (j + 1) = S + S * j from fun j => by ring, pow_add, ← mul_assoc,
      mul_comm _ (2 ^ S), mul_assoc, ← mul_sum, ← ih h']
    exact (Nat.mod_add_div n (2 ^ S)).symm.trans (add_comm _ _)

lemma digits_unique {S : ℕ} (r : ℕ) {a b : ℕ → ℕ} (ha : ∀ j < r, a j < 2 ^ S) (hb : ∀ j < r, b j < 2 ^ S)
    (h : ∑ j ∈ range r, a j * 2 ^ (S * j) = ∑ j ∈ range r, b j * 2 ^ (S * j)) :
    ∀ j < r, a j = b j := by
  induction r generalizing a b with
  | zero => intro j hj; omega
  | succ r ih =>
    have split : ∀ f : ℕ → ℕ, ∑ j ∈ range (r + 1), f j * 2 ^ (S * j) =
        f 0 + 2 ^ S * ∑ j ∈ range r, f (j + 1) * 2 ^ (S * j) := fun f => by
      rw [sum_range_succ', mul_sum, add_comm]; congr 1
      · simp
      · refine sum_congr rfl fun j _ => ?_; rw [show S * (j + 1) = S + S * j by ring, pow_add]; ring
    rw [split, split] at h
    have h0 : a 0 = b 0 := by
      have := congrArg (· % 2 ^ S) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0 (by omega)),
        Nat.mod_eq_of_lt (hb 0 (by omega))] using this
    have hpos : 0 < 2 ^ S := by positivity
    have hrest := ih (a := fun j => a (j + 1)) (b := fun j => b (j + 1))
      (fun j hj => ha _ (by omega)) (fun j hj => hb _ (by omega))
      (by rw [h0] at h; exact Nat.eq_of_mul_eq_mul_left hpos (by omega))
    intro j hj
    rcases j with _ | j
    · exact h0
    · exact hrest j (by omega)

theorem packed_row {S A T U r c P : ℕ} {M np : ℕ → ℕ} {q i : ℕ} (hi : i < r)
    (hM : ∀ k < c, M k < 2 ^ A) (hnp : ∀ k < c, digOk S T r (np k) = true)
    (hq : digOk S U r q = true) (hP1 : 1 ≤ P) (hc : c * 2 ^ (A + T) ≤ 2 ^ S) (hP : P * 2 ^ U < 2 ^ S)
    (h : ∑ k ∈ range c, M k * np k = 2 ^ (S * i) + P * q) :
    ∀ j < r, ∑ k ∈ range c, M k * dig S (np k) j = (if j = i then 1 else 0) + P * dig S q j := by
  simp only [digOk, Bool.and_eq_true, beq_iff_eq] at hnp hq
  have hexp : ∀ k < c, np k = ∑ j ∈ range r, dig S (np k) j * 2 ^ (S * j) :=
    fun k hk => eq_sum_dig r (hnp k hk).1
  have hq' := eq_sum_dig (S := S) r hq.1
  refine digits_unique (S := S) r (a := fun j => ∑ k ∈ range c, M k * dig S (np k) j)
    (b := fun j => (if j = i then 1 else 0) + P * dig S q j) ?_ ?_ ?_
  · intro j hj
    calc ∑ k ∈ range c, M k * dig S (np k) j ≤ ∑ k ∈ range c, (2 ^ A - 1) * (2 ^ T - 1) := by
          refine sum_le_sum fun k hk => Nat.mul_le_mul ?_ ?_
          · have := hM k (mem_range.1 hk); omega
          · have := dig_lt (hnp k (mem_range.1 hk)).2 hj; omega
      _ < 2 ^ S := by
          rw [sum_const, card_range, smul_eq_mul]
          have h1 : 1 ≤ 2 ^ A := Nat.one_le_two_pow
          have h2 : 1 ≤ 2 ^ T := Nat.one_le_two_pow
          have : (2 ^ A - 1) * (2 ^ T - 1) < 2 ^ (A + T) := by
            rw [pow_add]
            calc (2 ^ A - 1) * (2 ^ T - 1) ≤ (2 ^ A - 1) * 2 ^ T := Nat.mul_le_mul_left _ (by omega)
              _ < 2 ^ A * 2 ^ T := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
          rcases Nat.eq_zero_or_pos c with hc0 | hc0
          · subst hc0; simp
          · calc c * ((2 ^ A - 1) * (2 ^ T - 1)) < c * 2 ^ (A + T) := Nat.mul_lt_mul_of_pos_left this hc0
              _ ≤ 2 ^ S := hc
  · intro j hj
    have hd := dig_lt hq.2 hj
    have : P * dig S q j + 1 ≤ P * 2 ^ U := by
      have : P * dig S q j < P * 2 ^ U := Nat.mul_lt_mul_of_pos_left hd hP1
      omega
    split_ifs <;> omega
  · have L : ∑ j ∈ range r, (∑ k ∈ range c, M k * dig S (np k) j) * 2 ^ (S * j) =
        ∑ k ∈ range c, M k * np k := by
      simp_rw [sum_mul]; rw [sum_comm]; refine sum_congr rfl fun k hk => ?_
      conv_rhs => rw [hexp k (mem_range.1 hk)]
      rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
    have R : ∑ j ∈ range r, ((if j = i then 1 else 0) + P * dig S q j) * 2 ^ (S * j) =
        2 ^ (S * i) + P * q := by
      simp_rw [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range,
        if_pos hi]
      conv_rhs => rw [hq']
      rw [mul_sum]; congr 1; refine sum_congr rfl fun j _ => ?_; ring
    exact L.trans (h.trans R.symm)

end JSP773.DPack
end

/- KryNat -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

def baseN : ℕ := 2^width
def cell (x i : ℕ) : ℕ := x / baseN ^ i % baseN
def series (n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ range n, f i * baseN ^ i

variable {n x y a b d : ℕ}

theorem base_pos : 0 < baseN := by decide
theorem base_two : 2 ≤ baseN := by decide

lemma base_exp (n : ℕ) : baseN ^ n = 2 ^ (width * n) := by rw [baseN,pow_mul]

lemma mask_as (n : ℕ) : bmask n = baseN^n-1 := by rw [bmask,Nat.shiftLeft_eq,one_mul,base_exp]

lemma cell_zero (x : ℕ) : cell x 0 = x % baseN := by simp [cell]

lemma cell_succ (x i : ℕ) : cell x (i+1) = cell (x/baseN) i := by
  rw [cell,cell,Nat.div_div_eq_div_mul,pow_succ']

lemma cell_bound (x i : ℕ) : cell x i < baseN := Nat.mod_lt _ base_pos

lemma cell_tail (hx : x < baseN^n) (j : ℕ) (hj : n ≤ j) : cell x j = 0 := by
  rw [cell,Nat.div_eq_of_lt (hx.trans_le (Nat.pow_le_pow_right base_pos hj)),Nat.zero_mod]

lemma base_gt (x : ℕ) : x < baseN^x :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left base_two _)

lemma expand (hx : x < baseN^n) : x = series n (cell x) := by
  have H : x >>> (width*n) = 0 := by
    rw [Nat.shiftRight_eq_div_pow,← base_exp];exact Nat.div_eq_of_lt hx
  have h' := JSP773.DPack.eq_sum_dig n H
  simpa only [series,cell,baseN,← pow_mul,dig,Nat.shiftRight_eq_div_pow] using h'

lemma cell_eq {x y : ℕ} (he : ∀ i, cell x i = cell y i) : x = y := by
  let n := x+y+1
  have h : x+y < baseN^n := (base_gt (x+y)).trans_le (Nat.pow_le_pow_right base_pos (by omega))
  exact (expand (x:=x) (n:=n) (by omega)).trans
    ((congrArg (series n) (funext he)).trans (expand (x:=y) (n:=n) (by omega)).symm)

lemma empty_bound {x : ℕ} (h : ∀ i ≥ n, cell x i = 0) : x < baseN ^ n := by
  have he : x = x % baseN^n := by
    apply cell_eq
    intro i
    by_cases hi : i < n
    · have dv := Nat.pow_dvd_pow baseN hi
      rw [pow_succ] at dv
      obtain ⟨k,hk⟩ := dv
      rw [cell,cell,hk,mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
    · rw [h i (by omega),cell_tail (Nat.mod_lt _ (pow_pos base_pos _)) i (by omega)]
  exact he ▸ Nat.mod_lt x (pow_pos base_pos n)

lemma series_bound {f : ℕ → ℕ} (hf : ∀ j < n, f j < baseN) : series n f < baseN^n := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    specialize ih fun i hi => hf i (by omega)
    rw [series,sum_range_succ,pow_succ']
    rw [series] at ih
    exact (Nat.add_lt_add_right ih _).trans_le (by
      rw [← one_add_mul]
      exact Nat.mul_le_mul_right _ (by have := hf n (by omega); omega))

lemma cell_series {f : ℕ → ℕ} (hf : ∀ j < n, f j < baseN) {i : ℕ} (hi : i < n) :
    cell (series n f) i = f i := by
  have hb := series_bound hf
  have he : (∑ j ∈ range n, cell (series n f) j * 2^(width*j)) =
      ∑ j ∈ range n, f j * 2^(width*j) := by
    simp only [←base_exp]
    exact (expand hb).symm
  exact JSP773.DPack.digits_unique n (fun j _ => cell_bound _ _) hf he _ hi

lemma cell_sum (s : Finset ℕ) (f : ℕ → ℕ)
    (h : ∀ i, ∑ j ∈ s, cell (f j) i < baseN) (i : ℕ) :
    cell (∑ j ∈ s, f j) i = ∑ j ∈ s, cell (f j) i := by
  let n := (∑ j ∈ s, f j)+i+1
  have hn : (∑ j ∈ s, f j) < baseN^n :=
    (base_gt _).trans_le
      (Nat.pow_le_pow_right base_pos (by unfold n; omega))
  have hs : (∑ j ∈ s, f j) = series n (fun i => ∑ j ∈ s, cell (f j) i) := by
    simp only [series,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl (fun j hj => expand (lt_of_le_of_lt (single_le_sum (f:=f) (by simp) hj) hn))
  rw [hs]
  exact cell_series (fun j _ => h j) (by unfold n; omega)

lemma cell_add (h : ∀ i, cell x i + cell y i < baseN) (i : ℕ) :
    cell (x+y) i = cell x i + cell y i := by
  let f : ℕ → ℕ := fun j => if j = 0 then x else y
  simpa [f,sum_range_succ] using cell_sum (range 2) f (fun j => by simpa [f,sum_range_succ] using h j) i

lemma cell_scale (h : ∀ i, a * cell x i < baseN) (i : ℕ) : cell (a*x) i = a * cell x i := by
  simpa using cell_sum (range a) (fun _ => x) (by simpa using h) i

lemma cell_sub (h : ∀ i, cell y i ≤ cell x i) (i : ℕ) :
    cell (x-y) i = cell x i - cell y i := by
  let n := x+y+i+1
  have hx : x < baseN^n :=
    (base_gt x).trans_le
      (Nat.pow_le_pow_right base_pos (by unfold n; omega))
  have hy : y < baseN^n :=
    (base_gt y).trans_le
      (Nat.pow_le_pow_right base_pos (by unfold n; omega))
  have hs : x-y = series n (fun k => cell x k - cell y k) := by
    conv_lhs => rw [expand hx,expand hy]
    simp only [series]
    simp only [Nat.sub_mul]
    rw [Finset.sum_tsub_distrib (range n) (fun j _ => Nat.mul_le_mul_right (baseN^j) (h j))]
  rw [hs]
  exact cell_series (fun j _ => lt_of_le_of_lt (Nat.sub_le _ _) (cell_bound _ _)) (by unfold n; omega)

lemma cell_shift (x k i : ℕ) :
    cell (x*baseN^k) i = if k ≤ i then cell x (i-k) else 0 := by
  rw [cell]
  split
  · next h =>
    rw [show baseN^i = baseN^k*baseN^(i-k) by rw [←pow_add,Nat.add_sub_of_le h],
      ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (pow_pos base_pos _)]
    rfl
  · next h =>
    obtain ⟨e,he⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ k by omega)
    rw [he,show x * baseN ^ (i+1+e) = (x * baseN ^ e * baseN) * baseN ^ i by
      rw [pow_add,pow_succ];ring,Nat.mul_div_cancel _ (pow_pos base_pos _),Nat.mul_mod_left]

end JSP773.Kry
end

/- KryBits -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

abbrev F := ZMod prime
def readF (x i : ℕ) : F := cell x i
def Tiny (x : ℕ) : Prop := ∀ i, cell x i ≤ 3 * prime

variable {m n a b d x y i : ℕ}

lemma cell_shr (x n i : ℕ) : cell (x >>> (width*n)) i = cell x (n+i) := by
  rw [cell,cell,Nat.shiftRight_eq_div_pow,←base_exp,Nat.div_div_eq_div_mul,pow_add]

lemma cell_and (x y i : ℕ) : cell (x &&& y) i = cell x i &&& cell y i := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp only [cell,base_exp,baseN,←pow_mul,←Nat.shiftRight_eq_div_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,Nat.testBit_and]
  cases (decide (t < width)) <;> simp

lemma cell_shr_and (x a i : ℕ) (ha : a+17 ≤ width) :
    prime &&& cell (x >>> a) i = cell x i / 2^a % 2^17 := by
  rw [Nat.and_comm,show prime=2^17-1 by decide,Nat.and_two_pow_sub_one_eq_mod,cell,cell,
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,mul_comm (2^a),← Nat.div_div_eq_div_mul]
  rw [Nat.mod_mod_of_dvd _ (show 2^17 ∣ baseN by exact Nat.pow_dvd_pow _ (by decide : 17 ≤ width))]
  have e : baseN = 2^a * (2^17 * 2^(width-(a+17))) := by
    rw [←mul_assoc,←pow_add,←pow_add,Nat.add_sub_of_le ha,baseN]
  rw [e,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

def mix (x : ℕ) := x % 2^17 + x / 2^17 % 2^17 + x / 2^34 % 2^17

lemma mix_bound (x : ℕ) : mix x ≤ 3*prime := by
  unfold mix prime
  omega

lemma mix_read {x : ℕ} (hx : x < baseN) : (mix x : F) = (x : F) := by
  have he : x = x % 2^17 + 2^17*(x / 2^17 % 2^17) + 2^34*(x / 2^34 % 2^17) := by
    unfold baseN width at hx
    omega
  have hz : (2:F)^17 = 1 := by
    have e : 2^17 = prime+1 := by decide
    exact_mod_cast (show ((2^17:ℕ):F)=1 by rw [e,Nat.cast_add,ZMod.natCast_self,Nat.cast_one,zero_add])
  have hz' : (2:F)^34 = 1 := by rw [show 34 = 17+17 by decide,pow_add,hz,one_mul]
  have e := congrArg (fun n : ℕ => (n:F)) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hz,hz',one_mul] at e
  simp only [mix,Nat.cast_add]
  exact e.symm

lemma band_cell (hm : ∀ j, cell m j ≤ prime) (x i : ℕ) :
    cell (band m x) i = (cell m i &&& cell x i) +
      (cell m i &&& cell (x >>> 17) i) + (cell m i &&& cell (x >>> 34) i) := by
  have hu (y j : ℕ) : cell (m &&& y) j ≤ prime := by rw [cell_and];exact Nat.and_le_left.trans (hm _)
  have hb : ∀ j, cell (m &&& x) j + cell (m &&& (x >>> 17)) j < baseN :=
    fun j => lt_of_le_of_lt (Nat.add_le_add (hu _ _) (hu _ _)) (by decide)
  rw [band,cell_add,cell_add hb,cell_and,cell_and,cell_and]
  intro j
  rw [cell_add hb]
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (hu _ _) (hu _ _)) (hu _ _)) (by decide)

lemma band_one (hm : ∀ j, cell m j ≤ prime) (hi : cell m i = prime) (x : ℕ) :
    cell (band m x) i = mix (cell x i) := by
  rw [band_cell hm,hi,cell_shr_and x 17 i (by decide),cell_shr_and x 34 i (by decide)]
  rw [Nat.and_comm,show prime=2^17-1 by decide,Nat.and_two_pow_sub_one_eq_mod,mix]

lemma band_zero (hm : ∀ j, cell m j ≤ prime) (hi : cell m i = 0) (x : ℕ) :
    cell (band m x) i = 0 := by simp only [band_cell hm,hi,Nat.zero_and,zero_add]

lemma reps_eq (n : ℕ) : reps n = series n (fun _ => 1) := by
  simp only [reps,mask_as,series,one_mul,pow_one,Nat.geomSum_eq base_two]

lemma cell_reps (n i : ℕ) : cell (reps n) i = if i<n then 1 else 0 := by
  rw [reps_eq]
  have h : ∀ j < n, 1 < baseN := fun _ _ => base_two
  split
  · next hi => exact cell_series h hi
  · next hi => exact cell_tail (series_bound h) _ (by omega)

lemma reps_mask (n : ℕ) (k : ℕ) (hk : k < baseN) (i : ℕ) :
    cell (k * reps n) i = if i<n then k else 0 := by
  rw [cell_scale,cell_reps]
  · split <;> simp
  · intro j;rw [cell_reps];split <;> simp [hk,base_pos]

lemma norm_eq (n x i : ℕ) : cell (norm n x) i = if i<n then mix (cell x i) else 0 := by
  have h := reps_mask n prime (by decide)
  have hu (j : ℕ) : cell (prime * reps n) j ≤ prime := by rw [h];split <;> simp
  rw [norm]
  split
  · next hi => exact band_one hu (by rw [h,if_pos hi]) _
  · next hi => exact band_zero hu (by rw [h,if_neg hi]) _

lemma norm_tiny (n x : ℕ) : Tiny (norm n x) := by
  intro i
  rw [norm_eq]
  split
  · exact mix_bound _
  · exact Nat.zero_le _

lemma norm_bound (n x : ℕ) : norm n x < baseN^n := by
  apply empty_bound
  intro i hi
  rw [norm_eq,if_neg (by omega)]

lemma read_norm (hi : i<n) (x : ℕ) : readF (norm n x) i = readF x i := by
  rw [readF,readF,norm_eq,if_pos hi,mix_read (cell_bound x i)]

lemma cell_mod (x n i : ℕ) (hi : i < n) :
    cell (x % baseN^n) i = cell x i := by
  have dv := Nat.pow_dvd_pow baseN hi
  rw [pow_succ] at dv
  obtain ⟨k,hk⟩ := dv
  rw [cell,cell,hk,mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

lemma cell_take (x n j i : ℕ) :
    cell (takeSlot n x j) i = if i<n then cell x (n*j+i) else 0 := by
  rw [takeSlot,bmask,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
    ←base_exp,mul_assoc width]
  split
  · next hi => rw [cell_mod _ _ _ hi,cell_shr]
  · next hi => exact cell_tail (Nat.mod_lt _ (pow_pos base_pos _)) _ (by omega)

lemma take_tiny (ht : Tiny x) (n j : ℕ) : Tiny (takeSlot n x j) := by
  intro i;rw [cell_take];split
  · exact ht _
  · exact Nat.zero_le _

lemma take_bound (x n j : ℕ) : takeSlot n x j < baseN^n := by
  apply empty_bound
  intro i hi;rw [cell_take,if_neg (by omega)]

end JSP773.Kry
end

/- KryConv -/
section
namespace JSP773.Kry
open JSP773.Comp Finset

def AtMost (x b : ℕ) := ∀ i, cell x i ≤ b

variable {n x y b a i j : ℕ}

lemma cell_shift_bits (x k i : ℕ) :
    cell (x <<< (width*k)) i = if k ≤ i then cell x (i-k) else 0 := by
  rw [Nat.shiftLeft_eq,←base_exp,cell_shift]

lemma cell_single (k i : ℕ) :
    cell (baseN^k) i = if i=k then 1 else 0 := by
  conv_lhs => rw [← one_mul (baseN^k),cell_shift]
  rcases lt_trichotomy i k with h | rfl | h
  · rw [if_neg (by omega),if_neg (by omega)]
  · rw [if_pos le_rfl,if_pos rfl,Nat.sub_self,cell_zero,Nat.mod_eq_of_lt (by decide)]
  · rw [if_pos (by omega),if_neg (by omega)]
    exact cell_tail (show 1 < baseN^1 by decide) _ (by omega)

lemma cell_pair (hx : AtMost x a) (hy : AtMost y b) (hc : a+b<baseN) (i : ℕ) :
    cell (x+y) i = cell x i + cell y i :=
  cell_add (fun j => lt_of_le_of_lt (Nat.add_le_add (hx j) (hy j)) hc) i

lemma AtMost.add (hx : AtMost x a) (hy : AtMost y b) (hc : a+b<baseN) : AtMost (x+y) (a+b) := by
  intro i
  rw [cell_pair hx hy hc]
  exact Nat.add_le_add (hx i) (hy i)

lemma AtMost.mono (hx : AtMost x a) (ha : a ≤ b) : AtMost x b :=
  fun i => (hx i).trans ha

lemma cell_times {v : ℕ} (hv : v ≤ a) (hx : AtMost x b) (hc : a*b<baseN) (i : ℕ) :
    cell (v*x) i = v * cell x i :=
  cell_scale (fun j => lt_of_le_of_lt (Nat.mul_le_mul hv (hx j)) hc) i

lemma AtMost.scale {v : ℕ} (hx : AtMost x b) (hv : v ≤ a) (hc : a*b<baseN) :
    AtMost (v*x) (a*b) := by
  intro i;rw [cell_times hv hx hc]
  exact Nat.mul_le_mul hv (hx i)

lemma AtMost.shl (hx : AtMost x b) (k : ℕ) : AtMost (x <<< (width*k)) b := by
  intro i;rw [cell_shift_bits];split
  · exact hx _
  · exact Nat.zero_le _

lemma AtMost.shr (hx : AtMost x b) (k : ℕ) : AtMost (x >>> (width*k)) b :=
  fun i => by rw [cell_shr];exact hx _

lemma Tiny.bnd (hx : Tiny x) : AtMost x (3*prime) := hx
lemma Tiny.four (hx : Tiny x) : AtMost x (4*prime) := hx.bnd.mono (by decide)

def cellConv (n x y i : ℕ) :=
  ∑ j ∈ range n, if j ≤ i then cell y j * cell x (i-j) else 0

lemma conv_bound (hn : n ≤ 4096) (hx : AtMost x (4*prime)) (hy : AtMost y (4*prime)) (i : ℕ) :
    cellConv n x y i ≤ 4096*(4*prime*(4*prime)) := by
  have h : ∀ j ∈ range n, (if j ≤ i then cell y j * cell x (i-j) else 0) ≤ 4*prime*(4*prime) := by
    intro j _
    split
    · exact Nat.mul_le_mul (hy _) (hx _)
    · exact Nat.zero_le _
  refine (sum_le_sum h).trans ?_
  simpa only [sum_const,card_range,smul_eq_mul] using
    (show (∑ _ ∈ range n, 4*prime*(4*prime)) ≤ 4096*(4*prime*(4*prime)) by
      rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hn)

lemma conv_eq (hn : n ≤ 4096) (hx : AtMost x (4*prime)) (hy : AtMost y (4*prime))
    (hs : y < baseN^n) (i : ℕ) :
    cell (x*y) i = cellConv n x y i := by
  let f := fun j => cell y j * x * baseN^j
  have hf (i : ℕ) : (∑ j ∈ range n, cell (f j) i) = cellConv n x y i := by
    apply sum_congr rfl
    intro j _
    dsimp [f]
    rw [cell_shift,cell_times (hy j) hx (by decide)]
  have he : x*y = ∑ j ∈ range n, f j := by
    conv_lhs => rw [expand hs,series,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [f]
    ring
  rw [he,cell_sum,hf]
  intro j
  rw [hf]
  exact lt_of_le_of_lt (conv_bound hn hx hy j) (by decide)

def dotF (n x y j : ℕ) : F := ∑ k ∈ range n, readF y k * readF x (n*j+(n-1-k))

lemma dot_read (hn : n ≤ 4096) (hx : Tiny x) (hy : Tiny y) (hs : y < baseN^n) (j : ℕ) :
    readF (x*y) (n-1+n*j) = dotF n x y j := by
  rw [readF,conv_eq hn hx.four hy.four hs,cellConv,Nat.cast_sum,dotF]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  rw [if_pos (by omega),show n-1+n*j-k=n*j+(n-1-k) by omega,Nat.cast_mul]
  rfl

end JSP773.Kry
end

/- DCheck -/
section
namespace JSP773.DCheck

open JSP773.Comp

end JSP773.DCheck
end

/- DCheckSound -/
section
namespace JSP773.DCheck

open JSP773.Comp

open Finset

lemma chk_sound {S U r : ℕ} {np : List ℕ} :
    ∀ (rows : List (List ℕ)) (qs : List ℕ) (i0 : ℕ), chk S U r np rows qs i0 = true →
      rows.length = qs.length ∧ ∀ idx (h : idx < rows.length) (hq : idx < qs.length),
        dot rows[idx] np = 2 ^ (S * (i0 + idx)) + P * qs[idx] ∧ digOk S U r qs[idx] = true
  | [], [], _, _ => ⟨rfl, fun idx h => by simp at h⟩
  | [], _ :: _, _, h => by simp [chk] at h
  | _ :: _, [], _, h => by simp [chk] at h
  | row :: rs, q :: qs, i0, h => by
    simp only [chk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hl, hrest⟩ := chk_sound rs qs (i0 + 1) h3
    refine ⟨by simp [hl], fun idx hidx hq => ?_⟩
    rcases idx with _ | idx
    · simpa using ⟨h1, h2⟩
    · have := hrest idx (by simpa using hidx) (by simpa using hq)
      simp only [List.getElem_cons_succ]
      rw [show i0 + (idx + 1) = i0 + 1 + idx by ring]; exact this

lemma dot_eq_sum : ∀ (a b : List ℕ), a.length = b.length →
    dot a b = ∑ k ∈ range a.length, a.getD k 0 * b.getD k 0
  | [], [], _ => by simp [dot]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [dot, dot_eq_sum xs ys h, List.length_cons, sum_range_succ']
    simp [add_comm]

lemma zip3_map {α : Type*} (f g h : α → ℕ) :
    ∀ l : List α, zip3 (l.map f) (l.map g) (l.map h) = l.map fun p => f p * g p % P * h p % P
  | [] => rfl
  | x :: xs => by simp [zip3, zip3_map f g h xs]

theorem rowsFlat_eq (R : Rec) : rowsFlat R = (descs R).map fun D => (cols R).map (entN R D) := by
  simp only [rowsFlat, descs, List.map_flatMap, List.flatMap_map, List.map_map, sideX, sideY,
    Function.comp_def, zip3_map]
  rfl

lemma entN_lt (R : Rec) (D : ℕ × ℕ × Kind × ℕ × ℕ) (p : ℕ × ℕ × ℕ) : entN R D p < 2 ^ 17 := by
  have : entN R D p < P := by unfold entN; exact Nat.mod_lt _ (by decide)
  exact this.trans (by decide)

theorem certOk_sound {R : Rec} {S : ℕ} {np qp : List ℕ} (h : certOk R S np qp = true) :
    (descs R).length = qp.length ∧ np.length = (cols R).length ∧
    ∀ idx < qp.length, ∀ j < qp.length,
      ∑ k ∈ range (cols R).length,
          entN R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)) * dig S (np.getD k 0) j =
        (if j = idx then 1 else 0) + P * dig S (qp.getD idx 0) j := by
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hP⟩, hnl⟩, hnp⟩, hchk⟩ := h
  obtain ⟨hlen, hrow⟩ := chk_sound _ _ _ hchk
  have hlenD : (descs R).length = qp.length := by rw [← hlen, rowsFlat_eq, List.length_map]
  refine ⟨hlenD, hnl, fun idx hidx j hj => ?_⟩
  have hidx' : idx < (rowsFlat R).length := by rw [hlen]; exact hidx
  obtain ⟨hdot, hq⟩ := hrow idx hidx' hidx
  have hrowEq : (rowsFlat R)[idx] = (cols R).map (entN R ((descs R).getD idx dD)) := by
    simp only [rowsFlat_eq, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by rw [hlenD]; exact hidx)]
  rw [hrowEq, dot_eq_sum _ _ (by rw [List.length_map, hnl]), List.length_map, zero_add] at hdot
  have key := DPack.packed_row (S := S) (A := 17) (T := 17) (U := S - 17) (r := qp.length)
    (c := (cols R).length) (P := P)
    (M := fun k => entN R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)))
    (np := fun k => np.getD k 0) (q := qp[idx]) hidx (fun k _ => entN_lt _ _ _)
    (fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [hnl]; exact hk)]
      exact hnp _ (List.getElem_mem _))
    hq (by decide) hc hP
    (by
      rw [← hdot]; refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [List.getD_eq_getElem (l := List.map _ _) _ (by rw [List.length_map]; exact hk'),
        List.getElem_map, List.getD_eq_getElem (l := cols R) _ hk']) j hj
  rw [List.getD_eq_getElem _ _ hidx]
  exact key

structure CertOK (R : Rec) (S : ℕ) (np qp : List ℕ) : Prop where
  head : headChk R S np qp = true
  rows : ∀ idx < qp.length, rowChk R S (S - 17) qp.length np qp idx = true

theorem certOK_sound {R : Rec} {S : ℕ} {np qp : List ℕ} (h : CertOK R S np qp) :
    (descs R).length = qp.length ∧ np.length = (cols R).length ∧
    ∀ idx < qp.length, ∀ j < qp.length,
      ∑ k ∈ range (cols R).length,
          entN R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)) * dig S (np.getD k 0) j =
        (if j = idx then 1 else 0) + P * dig S (qp.getD idx 0) j := by
  obtain ⟨hh, hrows⟩ := h
  simp only [headChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hh
  obtain ⟨⟨⟨⟨hc, hP⟩, hnl⟩, hnp⟩, hlenD⟩ := hh
  refine ⟨hlenD, hnl, fun idx hidx j hj => ?_⟩
  have hrow := hrows idx hidx
  simp only [rowChk, Bool.and_eq_true, beq_iff_eq] at hrow
  obtain ⟨hdot, hq⟩ := hrow
  rw [rowAt, dot_eq_sum _ _ (by rw [List.length_map, hnl]), List.length_map] at hdot
  exact DPack.packed_row (S := S) (A := 17) (T := 17) (U := S - 17) (r := qp.length)
    (c := (cols R).length) (P := P)
    (M := fun k => entN R ((descs R).getD idx dD) ((cols R).getD k (0, 0, 0)))
    (np := fun k => np.getD k 0) (q := qp.getD idx 0) hidx (fun k _ => entN_lt _ _ _)
    (fun k hk => by
      rw [List.getD_eq_getElem _ _ (by rw [hnl]; exact hk)]
      exact hnp _ (List.getElem_mem _))
    hq (by decide) hc hP
    (by
      rw [← hdot]; refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [List.getD_eq_getElem (l := List.map _ _) _ (by rw [List.length_map]; exact hk'),
        List.getElem_map, List.getD_eq_getElem (l := cols R) _ hk']) j hj

lemma blockChk_rows {R : Rec} {S U r : ℕ} {np qp : List ℕ} {lo n : ℕ}
    (h : blockChk R S U r np qp lo n = true) : ∀ i, lo ≤ i → i < lo + n → rowChk R S U r np qp i = true := by
  simp only [blockChk, List.all_eq_true, List.mem_range'_1] at h
  exact fun i h1 h2 => h i ⟨h1, h2⟩

theorem CertOK.of_certOk {R : Rec} {S : ℕ} {np qp : List ℕ} (h : certOk R S np qp = true) :
    CertOK R S np qp := by
  obtain ⟨hlenD, hnl, -⟩ := certOk_sound h
  simp only [certOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hc, hP⟩, -⟩, hnp⟩, hchk⟩ := h
  refine ⟨?_, fun idx hidx => ?_⟩
  · simp only [headChk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨hc, hP⟩, hnl⟩, hnp⟩, hlenD⟩
  · obtain ⟨hlen, hrow⟩ := chk_sound _ _ _ hchk
    have hidx' : idx < (rowsFlat R).length := by rw [hlen]; exact hidx
    obtain ⟨hdot, hq⟩ := hrow idx hidx' hidx
    have hrowEq : (rowsFlat R)[idx] = rowAt R idx := by
      simp only [rowsFlat_eq, List.getElem_map, rowAt]
      rw [List.getD_eq_getElem _ _ (by rw [hlenD]; exact hidx)]
    rw [hrowEq, zero_add] at hdot
    simp only [rowChk, Bool.and_eq_true, beq_iff_eq]
    rw [List.getD_eq_getElem _ _ hidx]
    exact ⟨hdot, hq⟩

lemma cover_step {f : ℕ → Bool} {lo n hi : ℕ} (he : lo + n = hi)
    (h1 : ∀ i < lo, f i = true) (h2 : (List.range' lo n).all f = true) : ∀ i < hi, f i = true := by
  simp only [List.all_eq_true, List.mem_range'_1] at h2
  intro i hi'
  by_cases h : i < lo
  · exact h1 i h
  · exact h2 i ⟨by omega, by omega⟩

lemma cover_nil {f : ℕ → Bool} : ∀ i < 0, f i = true := by omega

lemma chk2_sound {S U r : ℕ} {np qp : List ℕ} :
    ∀ (l : List (List ℕ)) (i : ℕ), chk2 S U r np qp l i = true →
      ∀ k, (hk : k < l.length) →
        dot l[k] np = 2 ^ (S * (i + k)) + P * qp.getD (i + k) 0 ∧
          digOk S U r (qp.getD (i + k) 0) = true := by
  intro l
  induction l with
  | nil => intro i _ k hk; simp at hk
  | cons row rs ih =>
      intro i h k hk
      simp only [chk2, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hd, hq⟩, hrest⟩ := h
      cases k with
      | zero => simpa using ⟨hd, hq⟩
      | succ k' =>
          have hk' : k' < rs.length := by simpa using hk
          have := ih (i + 1) hrest k' hk'
          have he : i + 1 + k' = i + (k' + 1) := by omega
          rw [he] at this
          simpa using this

lemma blockChk2_rows {R : Rec} {S U r : ℕ} {np qp : List ℕ} {lo n : ℕ}
    (hr : lo + n ≤ (descs R).length) (h : blockChk2 R S U r np qp lo n = true) :
    ∀ i, lo ≤ i → i < lo + n → rowChk R S U r np qp i = true := by
  have hlenF : (rowsFlat R).length = (descs R).length := by rw [rowsFlat_eq, List.length_map]
  intro i h1 h2
  obtain ⟨k, rfl⟩ : ∃ k, i = lo + k := ⟨i - lo, by omega⟩
  have hk : k < (((rowsFlat R).drop lo).take n).length := by
    simp only [List.length_take, List.length_drop, hlenF, lt_min_iff]
    omega
  obtain ⟨hd, hq⟩ := chk2_sound (S := S) (U := U) (r := r) (np := np) (qp := qp) _ lo h k hk
  have hidx : lo + k < (rowsFlat R).length := by rw [hlenF]; omega
  have hget : (((rowsFlat R).drop lo).take n)[k] = rowAt R (lo + k) := by
    rw [List.getElem_take, List.getElem_drop]
    simp only [rowsFlat_eq, List.getElem_map, rowAt]
    rw [List.getD_eq_getElem _ _ (by rw [← hlenF]; exact hidx)]
  rw [hget] at hd
  simp only [rowChk, Bool.and_eq_true, beq_iff_eq]
  exact ⟨hd, hq⟩

lemma cover_step' {f : ℕ → Bool} {lo n hi : ℕ} (he : lo + n = hi)
    (h1 : ∀ i < lo, f i = true) (h2 : ∀ i, lo ≤ i → i < lo + n → f i = true) :
    ∀ i < hi, f i = true := by
  intro i hi'
  by_cases h : i < lo
  · exact h1 i h
  · exact h2 i (by omega) (by omega)

end JSP773.DCheck
end

/- FibreSum -/
section
noncomputable section

namespace JSP773.Fibre

open Polynomial

variable {k : Type*} [Field k]

def prodX (s : Multiset k) : k[X] := (s.map fun t => X - C t).prod

lemma prodX_cons (t : k) (s : Multiset k) : prodX (t ::ₘ s) = (X - C t) * prodX s := by
  simp [prodX]

lemma prodX_monic (s : Multiset k) : (prodX s).Monic :=
  monic_multiset_prod_of_monic _ _ fun t _ => monic_X_sub_C t

lemma prodX_natDegree (s : Multiset k) : (prodX s).natDegree = Multiset.card s :=
  natDegree_multiset_prod_X_sub_C_eq_card s

theorem residue (c : k[X]) (s : Multiset k) :
    ∃ Q R : k[X], c * derivative (prodX s) = Q * prodX s + R ∧
      (∀ i, Multiset.card s ≤ i → R.coeff i = 0) ∧
      R.coeff (Multiset.card s - 1) = (s.map fun t => c.eval t).sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp [prodX], by simp, by simp⟩
  | cons t s ih =>
    obtain ⟨Q, R, hQR, hRv, hRc⟩ := ih
    set P := prodX s
    have hdiv : c = (X - C t) * (c /ₘ (X - C t)) + C (c.eval t) := by
      have := modByMonic_add_div c (X - C t)
      rw [modByMonic_X_sub_C_eq_C_eval] at this
      linear_combination -this
    refine ⟨c /ₘ (X - C t) + Q, C (c.eval t) * P + R * (X - C t), ?_, ?_, ?_⟩
    · rw [prodX_cons, derivative_mul]
      simp only [derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
      linear_combination (prodX s) * hdiv + (X - C t) * hQR
    · intro i hi
      simp only [Multiset.card_cons] at hi
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [coeff_add, coeff_C_mul, coeff_mul_X_sub_C, hRv j (by omega), hRv (j + 1) (by omega),
        coeff_eq_zero_of_natDegree_lt (by rw [prodX_natDegree]; omega)]
      ring
    · simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | hpos
      · have hR : R = 0 := by
          ext i; rw [hRv i (by rw [h0]; omega), coeff_zero]
        have hs : s = 0 := Multiset.card_eq_zero.mp h0
        subst hs
        simp [hR, P, prodX]
      · obtain ⟨j, hj⟩ : ∃ j, Multiset.card s = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
        rw [hj, coeff_add, coeff_C_mul, coeff_mul_X_sub_C, hRv (j + 1) (by omega)]
        have h1 : P.coeff (j + 1) = 1 := by
          rw [← hj, ← prodX_natDegree]; exact (prodX_monic s).coeff_natDegree
        rw [h1, ← hRc, hj]
        simp

def fsum (f h : k[X]) (x : k) : k := ((f - C x).roots.map fun t => h.eval t).sum

variable [IsAlgClosed k]

lemma fiber_factor {f : k[X]} (hf : 1 ≤ f.natDegree) (x : k) :
    C f.leadingCoeff * prodX (f - C x).roots = f - C x ∧
      Multiset.card (f - C x).roots = f.natDegree := by
  have hdeg : (C x).degree < f.degree :=
    degree_C_le.trans_lt (by
      rw [degree_eq_natDegree (by rintro rfl; simp at hf)]; exact_mod_cast hf)
  have hlc : (f - C x).leadingCoeff = f.leadingCoeff := leadingCoeff_sub_of_degree_lt hdeg
  have hcard : Multiset.card (f - C x).roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_sub_C]
  refine ⟨?_, hcard⟩
  have := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f - C x)
    (by rw [hcard, natDegree_sub_C])
  rw [hlc] at this
  exact this

lemma fiber_residue {f : k[X]} (hf : 1 ≤ f.natDegree) (c : k[X]) (hc : c.natDegree < f.natDegree)
    (x : k) :
    ∃ Q R : k[X], c * derivative f = Q * (f - C x) + C f.leadingCoeff * R ∧
      (∀ i, f.natDegree ≤ i → R.coeff i = 0) ∧ R.coeff (f.natDegree - 1) = fsum f c x ∧
      (Q = 0 ∨ Q.natDegree + 2 ≤ f.natDegree) := by
  obtain ⟨hfac, hcard⟩ := fiber_factor hf x
  obtain ⟨Q, R, hQR, hRv, hRc⟩ := residue c (f - C x).roots
  rw [hcard] at hRv hRc
  have hder : derivative f = C f.leadingCoeff * derivative (prodX (f - C x).roots) := by
    rw [← derivative_C_mul, hfac, derivative_sub, derivative_C, sub_zero]
  have hE : c * derivative f = Q * (f - C x) + C f.leadingCoeff * R := by
    rw [hder]; linear_combination (C f.leadingCoeff) * hQR + Q * hfac
  refine ⟨Q, R, hE, hRv, hRc, ?_⟩
  by_cases hQ : Q = 0
  · exact Or.inl hQ
  right
  have hf0 : f - C x ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  have hR : R.natDegree ≤ f.natDegree - 1 :=
    natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hRv N (by omega)
  have h1 : (Q * (f - C x)).natDegree ≤ max (c.natDegree + (f.natDegree - 1)) (f.natDegree - 1) := by
    have : Q * (f - C x) = c * derivative f - C f.leadingCoeff * R := by rw [hE]; ring
    rw [this]
    refine (natDegree_sub_le _ _).trans (max_le_max ?_ ?_)
    · exact natDegree_mul_le.trans (add_le_add le_rfl (natDegree_derivative_le f))
    · exact (natDegree_C_mul_le _ _).trans hR
  rw [natDegree_mul hQ hf0, natDegree_sub_C] at h1
  omega

theorem fsum_const {f c : k[X]} (hf : 1 ≤ f.natDegree) (hc : c.natDegree < f.natDegree)
    (x x' : k) : fsum f c x = fsum f c x' := by
  obtain ⟨Q, R, hE, hRv, hRc, hQ⟩ := fiber_residue hf c hc x
  obtain ⟨Q', R', hE', hRv', hRc', hQ'⟩ := fiber_residue hf c hc x'
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have hbd : ∀ (P : k[X]) (a : k), (P = 0 ∨ P.natDegree + 2 ≤ f.natDegree) →
      (P * C a).natDegree ≤ f.natDegree - 1 := by
    intro P a h
    rcases h with rfl | h
    · simp
    · exact (natDegree_mul_C_le _ _).trans (by omega)
  have hRd : ∀ S : k[X], (∀ i, f.natDegree ≤ i → S.coeff i = 0) → S.natDegree ≤ f.natDegree - 1 :=
    fun S hS => natDegree_le_iff_coeff_eq_zero.mpr fun N hN => hS N (by omega)
  have hQQ : Q = Q' := by
    by_contra hne
    have hD : Q - Q' ≠ 0 := sub_ne_zero.mpr hne
    have hEq : (Q - Q') * f = Q * C x - Q' * C x' + C f.leadingCoeff * (R' - R) := by
      linear_combination hE' - hE
    have h1 := congrArg natDegree hEq
    rw [natDegree_mul hD hf0] at h1
    have h2 : (Q * C x - Q' * C x' + C f.leadingCoeff * (R' - R)).natDegree ≤ f.natDegree - 1 := by
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le (hbd Q x hQ) (hbd Q' x' hQ'))) ((natDegree_C_mul_le _ _).trans ?_))
      exact (natDegree_sub_le _ _).trans (max_le (hRd R' hRv') (hRd R hRv))
    omega
  subst hQQ
  have hE2 : Q * (C x' - C x) + C f.leadingCoeff * R = C f.leadingCoeff * R' := by
    linear_combination hE' - hE
  have hc2 := congrArg (fun P => P.coeff (f.natDegree - 1)) hE2
  simp only [coeff_add, coeff_C_mul, ← C_sub, coeff_mul_C] at hc2
  have hQc : Q.coeff (f.natDegree - 1) = 0 := by
    rcases hQ with rfl | h
    · simp
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [hQc, zero_mul, zero_add, hRc, hRc'] at hc2
  exact mul_left_cancel₀ hℓ hc2

lemma eval_of_mem_roots {f : k[X]} (hf : 1 ≤ f.natDegree) {x t : k} (ht : t ∈ (f - C x).roots) :
    f.eval t = x := by
  have hf0 : f - C x ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  have := (mem_roots hf0).mp ht
  simpa [sub_eq_zero] using this

lemma fsum_add (f h₁ h₂ : k[X]) (x : k) : fsum f (h₁ + h₂) x = fsum f h₁ x + fsum f h₂ x := by
  simp [fsum, Multiset.sum_map_add]

lemma fsum_mul_self {f : k[X]} (hf : 1 ≤ f.natDegree) (q : k[X]) (x : k) :
    fsum f (f * q) x = x * fsum f q x := by
  unfold fsum
  rw [Multiset.sum_map_mul_left.symm]
  congr 1
  refine Multiset.map_congr rfl fun t ht => ?_
  rw [eval_mul, eval_of_mem_roots hf ht]

lemma fsum_C {f : k[X]} (hf : 1 ≤ f.natDegree) (a : k) (x : k) :
    fsum f (C a) x = f.natDegree * a := by
  simp [fsum, (fiber_factor hf x).2]

theorem fsum_poly {f : k[X]} (hf : 1 ≤ f.natDegree) (h : k[X]) :
    ∃ T : k[X], T.natDegree ≤ h.natDegree / f.natDegree ∧ (∀ x, fsum f h x = T.eval x) ∧
      (f.natDegree ∣ h.natDegree → T.coeff (h.natDegree / f.natDegree) =
        f.natDegree * h.leadingCoeff / f.leadingCoeff ^ (h.natDegree / f.natDegree)) := by
  set d := f.natDegree with hd
  have hf0 : f ≠ 0 := by rintro rfl; simp [d] at hf
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  induction hn : h.natDegree using Nat.strong_induction_on generalizing h with
  | _ n ih =>
  rcases lt_or_ge n d with hlt | hge
  · refine ⟨C (fsum f h 0), by simp, fun x => ?_, fun hdv => ?_⟩
    · rw [eval_C]; exact fsum_const hf (by omega) x 0
    · have hn0 : n = 0 := Nat.eq_zero_of_dvd_of_lt hdv hlt
      subst hn0
      rw [eq_C_of_natDegree_eq_zero hn]
      simp [fsum_C hf, d]
  · set f₀ := f * C f.leadingCoeff⁻¹ with hf₀
    have hm : f₀.Monic := monic_mul_leadingCoeff_inv hf0
    have hd₀ : f₀.natDegree = d := by rw [hf₀, natDegree_mul_C (inv_ne_zero hℓ)]
    have hne1 : f₀ ≠ 1 := by intro e; rw [e, natDegree_one] at hd₀; omega
    set r := h %ₘ f₀
    set q := C f.leadingCoeff⁻¹ * (h /ₘ f₀)
    have hr : r.natDegree < d := hd₀ ▸ natDegree_modByMonic_lt h hm hne1
    have hdecomp : h = r + f * q := by
      have := modByMonic_add_div h f₀
      rw [← this, hf₀]; ring
    have hq0 : (h /ₘ f₀).natDegree = n - d := by rw [natDegree_divByMonic h hm, hn, hd₀]
    have hqd : q.natDegree = n - d := by rw [natDegree_C_mul (inv_ne_zero hℓ), hq0]
    obtain ⟨Tq, hTd, hTe, hTc⟩ := ih (n - d) (by omega) q hqd
    have hdiv : n / d = (n - d) / d + 1 := Nat.div_eq_sub_div (by omega) hge
    refine ⟨C (fsum f r 0) + X * Tq, ?_, fun x => ?_, fun hdv => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      rw [hdiv]
      refine natDegree_mul_le.trans ?_
      simp only [natDegree_X]
      omega
    · conv_lhs => rw [hdecomp]
      rw [fsum_add, fsum_mul_self hf, hTe, fsum_const hf hr x 0]
      simp
    · rw [hdiv, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, hTc (Nat.dvd_sub hdv dvd_rfl)]
      have hlq : q.leadingCoeff = f.leadingCoeff⁻¹ * h.leadingCoeff := by
        rw [leadingCoeff_mul, leadingCoeff_C,
          leadingCoeff_divByMonic_of_monic hm (by
            rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree (by rintro rfl; simp at hn; omega),
              hd₀, hn]; exact_mod_cast hge)]
      rw [hlq, pow_succ]
      field_simp

end JSP773.Fibre
end
end

/- DistinctBound -/
section
noncomputable section

namespace JSP773.Fibre

open Polynomial

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [DecidableEq k]

def pts (f : k[X]) (v : k) : Finset k := (f - C v).roots.toFinset

lemma mem_pts {f : k[X]} (hf : 1 ≤ f.natDegree) {v t : k} : t ∈ pts f v ↔ f.eval t = v := by
  have hf0 : f - C v ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  simp [pts, Multiset.mem_toFinset, mem_roots hf0, sub_eq_zero]

lemma sum_count_le (s : Multiset k) (T : Finset k) : ∑ t ∈ T, s.count t ≤ Multiset.card s := by
  rw [← Multiset.toFinset_sum_count_eq s]
  calc ∑ t ∈ T, s.count t = ∑ t ∈ T.filter (· ∈ s.toFinset), s.count t := by
        rw [Finset.sum_filter_of_ne]
        intro t _ h
        simpa [Multiset.mem_toFinset] using Multiset.count_ne_zero.mp h
    _ ≤ ∑ t ∈ s.toFinset, s.count t :=
        Finset.sum_le_sum_of_subset (fun t ht => (Finset.mem_filter.mp ht).2)

lemma level_count {f : k[X]} (hf : 1 ≤ f.natDegree) (v : k) :
    f.natDegree = (pts f v).card + ∑ t ∈ pts f v, (derivative f).rootMultiplicity t := by
  have hf0 : f - C v ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  have hcard := (fiber_factor hf v).2
  rw [← hcard, ← Multiset.toFinset_sum_count_eq, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [count_roots]
  have hroot : (f - C v).IsRoot t := by
    have := Multiset.mem_toFinset.mp ht
    exact (mem_roots hf0).mp this
  have h1 := derivative_rootMultiplicity_of_root hroot
  rw [derivative_sub, derivative_C, sub_zero] at h1
  have h2 : 0 < (f - C v).rootMultiplicity t := (rootMultiplicity_pos hf0).mpr hroot
  omega

lemma pts_disjoint (f : k[X]) (hf : 1 ≤ f.natDegree) (S : Finset k) :
    (S : Set k).PairwiseDisjoint (pts f) := by
  intro v _ w _ hvw
  refine Finset.disjoint_left.mpr fun t h1 h2 => hvw ?_
  rw [mem_pts hf] at h1 h2
  rw [← h1, ← h2]

theorem distinct_bound {f : k[X]} (hf : 1 ≤ f.natDegree) (S : Finset k) :
    S.card * f.natDegree ≤ (S.biUnion (pts f)).card + (f.natDegree - 1) := by
  have hsum : S.card * f.natDegree = (S.biUnion (pts f)).card +
      ∑ t ∈ S.biUnion (pts f), (derivative f).rootMultiplicity t := by
    rw [Finset.card_biUnion (pts_disjoint f hf S), Finset.sum_biUnion (pts_disjoint f hf S),
      ← Finset.sum_add_distrib, Finset.card_eq_sum_ones S, Finset.sum_mul, one_mul]
    exact Finset.sum_congr rfl fun v _ => level_count hf v
  have hder : derivative f ≠ 0 := by
    intro h
    have := natDegree_eq_zero_of_derivative_eq_zero h
    omega
  have hle : ∑ t ∈ S.biUnion (pts f), (derivative f).rootMultiplicity t ≤ f.natDegree - 1 := by
    calc _ = ∑ t ∈ S.biUnion (pts f), (derivative f).roots.count t :=
          Finset.sum_congr rfl fun t _ => (count_roots _).symm
      _ ≤ Multiset.card (derivative f).roots := sum_count_le _ _
      _ ≤ (derivative f).natDegree := card_roots' _
      _ ≤ f.natDegree - 1 := natDegree_derivative_le f
  omega

theorem affine_of_two_levels {f g : k[X]} (hf : 1 ≤ f.natDegree) (hg : g.natDegree ≤ f.natDegree)
    (a b v w : k) (hvw : v ≠ w)
    (h : ∀ t, f.eval t = v ∨ f.eval t = w → g.eval t = a * f.eval t + b) :
    g = C a * f + C b := by
  by_contra hne
  have h0 : g - (C a * f + C b) ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (g - (C a * f + C b)).natDegree ≤ f.natDegree :=
    (natDegree_sub_le _ _).trans (max_le hg ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _)) (by simp))))
  have hb := distinct_bound hf {v, w}
  rw [Finset.card_pair hvw] at hb
  have hsub : ({v, w} : Finset k).biUnion (pts f) ⊆ (g - (C a * f + C b)).roots.toFinset := by
    intro t ht
    obtain ⟨u, hu, htu⟩ := Finset.mem_biUnion.mp ht
    rw [mem_pts hf] at htu
    rw [Multiset.mem_toFinset, mem_roots h0]
    have : f.eval t = v ∨ f.eval t = w := by
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact Or.inl htu
      · exact Or.inr (by rw [Finset.mem_singleton.mp hu] at htu; exact htu)
    simp [IsRoot, h t this]
  have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  omega

end JSP773.Fibre
end
end

/- TraceIdentity -/
section
noncomputable section

namespace JSP773.Fibre

open Polynomial Finset

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

def gridB (L j : ℕ) : k[X] := Lagrange.basis (range (L + 1)) (fun n : ℕ => (n : k)) j

lemma grid_inj (L : ℕ) : Set.InjOn (fun n : ℕ => (n : k)) (range (L + 1) : Set ℕ) :=
  fun a _ b _ h => by simp only at h; exact_mod_cast h

lemma gridB_natDegree (L j : ℕ) (hj : j ≤ L) : (gridB (k := k) L j).natDegree = L := by
  rw [gridB, Lagrange.natDegree_basis (grid_inj L) (by simp; omega)]; simp

lemma gridB_eval (L j i : ℕ) (hj : j ≤ L) (hi : i ≤ L) :
    (gridB (k := k) L j).eval (i : k) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self (grid_inj L) (by simp; omega)
  · exact Lagrange.eval_basis_of_ne (v := fun n : ℕ => (n : k)) (Ne.symm h) (by simp; omega)

lemma sum_gridB_coeff (L r s : ℕ) (hs : s ≤ L) :
    ∑ j ∈ range (L + 1), (gridB (k := k) L j).coeff r * (j : k) ^ s = if r = s then 1 else 0 := by
  have h := Lagrange.eq_interpolate (s := range (L + 1)) (grid_inj (k := k) L)
    (f := (X : k[X]) ^ s) (by
      rw [degree_X_pow, card_range]; exact_mod_cast Nat.lt_succ_of_le hs)
  have h2 := congrArg (fun p => p.coeff r) h
  simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, coeff_X_pow, eval_pow,
    eval_X] at h2
  unfold gridB
  rw [h2]
  exact sum_congr rfl fun j _ => mul_comm _ _

lemma fsum_sum {ι : Type*} (s : Finset ι) (f : k[X]) (h : ι → k[X]) (x : k) :
    fsum f (∑ i ∈ s, h i) x = ∑ i ∈ s, fsum f (h i) x := by
  unfold fsum
  simp only [eval_finsetSum]
  exact Multiset.sum_map_sum_map _ _

lemma fsum_C_mul (f h : k[X]) (c x : k) : fsum f (C c * h) x = c * fsum f h x := by
  unfold fsum
  simp only [eval_mul, eval_C]
  exact Multiset.sum_map_mul_left

lemma fsum_comp (f g p : k[X]) (n : ℕ) (hp : p.natDegree < n) (y : k) :
    fsum g (p.comp f) y = ∑ r ∈ range n, p.coeff r * fsum g (f ^ r) y := by
  have : p.comp f = ∑ r ∈ range n, C (p.coeff r) * f ^ r := by
    conv_lhs => rw [as_sum_range' p n hp]
    rw [Polynomial.sum_comp]
    refine sum_congr rfl fun r _ => ?_
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp]
  rw [this, fsum_sum]
  exact sum_congr rfl fun r _ => fsum_C_mul _ _ _ _

theorem trace_identity {f g : k[X]} (hg : 1 ≤ g.natDegree) (hfg : f.natDegree = g.natDegree)
    (L : ℕ) :
    ∑ j ∈ range (L + 1), fsum g ((gridB L j).comp f) j =
      g.natDegree * ∑ r ∈ range (L + 1), (f.leadingCoeff / g.leadingCoeff) ^ r := by
  set d := g.natDegree
  choose T hTd hTe hTc using fun r : ℕ => fsum_poly hg (f ^ r)
  have hdeg : ∀ r, (f ^ r).natDegree = r * d := fun r => by rw [natDegree_pow, hfg]
  have hTd' : ∀ r, (T r).natDegree ≤ r := fun r => by
    have := hTd r; rwa [hdeg, Nat.mul_div_cancel _ (by omega)] at this
  have hTc' : ∀ r, (T r).coeff r = d * (f.leadingCoeff / g.leadingCoeff) ^ r := fun r => by
    have := hTc r (by rw [hdeg]; exact dvd_mul_left _ _)
    rw [hdeg, Nat.mul_div_cancel _ (by omega), leadingCoeff_pow] at this
    rw [this, div_pow]; ring
  have step1 : ∀ j ∈ range (L + 1), fsum g ((gridB L j).comp f) j =
      ∑ r ∈ range (L + 1), (gridB (k := k) L j).coeff r *
        ∑ s ∈ range (L + 1), (T r).coeff s * (j : k) ^ s := by
    intro j hj
    rw [fsum_comp f g _ (L + 1) (by rw [gridB_natDegree L j (by simp at hj; omega)]; omega)]
    refine sum_congr rfl fun r hr => ?_
    rw [hTe, eval_eq_sum_range' (n := L + 1) (by have := hTd' r; simp at hr; omega)]
  rw [sum_congr rfl step1, sum_comm]
  calc _ = ∑ r ∈ range (L + 1), ∑ s ∈ range (L + 1), (T r).coeff s *
        ∑ j ∈ range (L + 1), (gridB (k := k) L j).coeff r * (j : k) ^ s := by
          refine sum_congr rfl fun r _ => ?_
          calc _ = ∑ j ∈ range (L + 1), ∑ s ∈ range (L + 1),
                (gridB (k := k) L j).coeff r * ((T r).coeff s * (j : k) ^ s) :=
                sum_congr rfl fun j _ => mul_sum _ _ _
            _ = ∑ s ∈ range (L + 1), ∑ j ∈ range (L + 1),
                (gridB (k := k) L j).coeff r * ((T r).coeff s * (j : k) ^ s) := sum_comm
            _ = _ := by
                refine sum_congr rfl fun s _ => ?_
                rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring
    _ = ∑ r ∈ range (L + 1), (T r).coeff r := by
          refine sum_congr rfl fun r hr => ?_
          rw [sum_congr rfl fun s hs => by rw [sum_gridB_coeff L r s (by simp at hs; omega)]]
          simp_rw [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq, if_pos hr]
    _ = _ := by rw [mul_sum]; exact sum_congr rfl fun r _ => hTc' r

end JSP773.Fibre
end
end

/- PowerSep -/
section
noncomputable section

namespace JSP773.Fibre

open Polynomial Finset

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [DecidableEq k]

def inG (n : ℕ) (z : k) : Prop := ∃ i < n, z = (i : k)

lemma grid_sum (n : ℕ) (s : Multiset k) (φ : k → k) (hs : ∀ t ∈ s, inG n (φ t)) :
    ∃ N : ℕ, (s.map φ).sum = N ∧ N ≤ Multiset.card s * (n - 1) ∧
      (N = 0 → ∀ t ∈ s, φ t = 0) ∧
      (N = Multiset.card s * (n - 1) → ∀ t ∈ s, φ t = ((n - 1 : ℕ) : k)) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | cons t s ih =>
    obtain ⟨N, hN, hle, h0, hmax⟩ := ih fun u hu => hs u (Multiset.mem_cons_of_mem hu)
    obtain ⟨i, hi, hti⟩ := hs t (Multiset.mem_cons_self _ _)
    refine ⟨i + N, by simp [hN, hti], ?_, ?_, ?_⟩
    · rw [Multiset.card_cons, Nat.succ_mul]; omega
    · intro h u hu
      rcases Multiset.mem_cons.mp hu with rfl | hu
      · rw [hti]; simp; omega
      · exact h0 (by omega) u hu
    · intro h u hu
      rw [Multiset.card_cons, Nat.succ_mul] at h
      rcases Multiset.mem_cons.mp hu with rfl | hu
      · rw [hti]; congr 1; omega
      · exact hmax (by omega) u hu

def Matched (f g : k[X]) (n : ℕ) (i : k) : Prop := ∀ t, f.eval t = i → inG n (g.eval t)

lemma matched_sum {f g : k[X]} (hf : 1 ≤ f.natDegree) {n : ℕ} {i : k} (hm : Matched f g n i) :
    ∃ N : ℕ, fsum f g i = N ∧ N ≤ f.natDegree * (n - 1) ∧
      (N = 0 → ∀ t, f.eval t = i → g.eval t = 0) ∧
      (N = f.natDegree * (n - 1) → ∀ t, f.eval t = i → g.eval t = ((n - 1 : ℕ) : k)) := by
  have hf0 : f - C i ≠ 0 := by
    intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega
  have hmem : ∀ t, f.eval t = i → t ∈ (f - C i).roots := fun t ht => by
    rw [mem_roots hf0]; simp [IsRoot, ht]
  obtain ⟨N, hN, hle, h0, hmax⟩ := grid_sum n (f - C i).roots g.eval
    (fun t ht => hm t (eval_of_mem_roots hf ht))
  rw [(fiber_factor hf i).2] at hle hmax
  exact ⟨N, hN, hle, fun h t ht => h0 h t (hmem t ht), fun h t ht => hmax h t (hmem t ht)⟩

lemma fsum_affine {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) :
    ∃ c₀ : k, ∀ x, fsum f g x = c₀ + f.natDegree * (g.leadingCoeff / f.leadingCoeff) * x := by
  obtain ⟨T, hTd, hTe, hTc⟩ := fsum_poly hf g
  rw [hdeg, Nat.div_self (by omega)] at hTd hTc
  refine ⟨T.coeff 0, fun x => ?_⟩
  rw [hTe, eval_eq_sum_range' (n := 2) (by omega), sum_range_succ, sum_range_one,
    hTc dvd_rfl]
  ring

lemma affine_of_const_levels {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    {v w c₁ c₂ : k} (hvw : v ≠ w) (h₁ : ∀ t, f.eval t = v → g.eval t = c₁)
    (h₂ : ∀ t, f.eval t = w → g.eval t = c₂) : ∃ α β : k, g = C α * f + C β := by
  have hne : w - v ≠ 0 := sub_ne_zero.mpr hvw.symm
  refine ⟨(c₂ - c₁) / (w - v), c₁ - (c₂ - c₁) / (w - v) * v,
    affine_of_two_levels hf hdeg.le _ _ v w hvw fun t ht => ?_⟩
  rcases ht with ht | ht
  · rw [h₁ t ht, ht]; ring
  · rw [h₂ t ht, ht]; field_simp; ring

lemma width {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree) {n : ℕ}
    {i₁ i₂ : ℕ} (hi : i₁ < i₂) (hm₁ : Matched f g n (i₁ : k)) (hm₂ : Matched f g n (i₂ : k))
    (hna : ¬ ∃ α β : k, g = C α * f + C β) :
    ∃ q : ℚ, (q : k) * f.leadingCoeff = g.leadingCoeff ∧ q * (i₂ - i₁ : ℚ) < n - 1 := by
  set d := f.natDegree
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp [d] at hf)
  obtain ⟨c₀, hc⟩ := fsum_affine hf hdeg
  obtain ⟨N₁, hN₁, hle₁, h0₁, -⟩ := matched_sum hf hm₁
  obtain ⟨N₂, hN₂, hle₂, -, hmax₂⟩ := matched_sum hf hm₂
  have hd0 : (d : k) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hdi : ((i₂ : k) - i₁) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hi.ne'
  set q : ℚ := ((N₂ : ℚ) - N₁) / (d * ((i₂ : ℚ) - i₁))
  have hdiff : (N₂ : k) - N₁ = d * (g.leadingCoeff / f.leadingCoeff) * ((i₂ : k) - i₁) := by
    rw [← hN₁, ← hN₂, hc, hc]; ring
  have hq : (q : k) * f.leadingCoeff = g.leadingCoeff := by
    simp only [q]
    push_cast
    rw [hdiff]
    field_simp
  refine ⟨q, hq, ?_⟩
  have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hiq : ((i₂ : ℚ) - i₁) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hi.ne'
  have hkey : q * ((i₂ : ℚ) - i₁) = ((N₂ : ℚ) - N₁) / d := by
    simp only [q]; field_simp
  rw [hkey]
  have hn1 : 1 ≤ n := by
    by_contra h
    obtain ⟨j, hj, -⟩ := hm₁ (Classical.choose (IsAlgClosed.exists_root (f - C (i₁ : k)) (by
      rw [degree_sub_C (by rw [degree_eq_natDegree (by rintro rfl; simp [d] at hf)]; exact_mod_cast hf)]
      rw [degree_eq_natDegree (by rintro rfl; simp [d] at hf)]; exact_mod_cast (show d ≠ 0 by omega))))
      (by
        have := Classical.choose_spec (IsAlgClosed.exists_root (f - C (i₁ : k)) (by
          rw [degree_sub_C (by rw [degree_eq_natDegree (by rintro rfl; simp [d] at hf)]; exact_mod_cast hf)]
          rw [degree_eq_natDegree (by rintro rfl; simp [d] at hf)]; exact_mod_cast (show d ≠ 0 by omega)))
        simpa [IsRoot, sub_eq_zero] using this)
    omega
  rw [div_lt_iff₀ (by positivity)]
  have hle₂' : (N₂ : ℚ) ≤ d * (n - 1) := by
    have : (N₂ : ℚ) ≤ ((d * (n - 1) : ℕ) : ℚ) := by exact_mod_cast hle₂
    push_cast [Nat.cast_sub hn1] at this; linarith
  rcases (Nat.eq_zero_or_pos N₁) with h1 | h1
  · rcases lt_or_eq_of_le hle₂ with h2 | h2
    · have : (N₂ : ℚ) < d * (n - 1) := by
        have : (N₂ : ℚ) < ((d * (n - 1) : ℕ) : ℚ) := by exact_mod_cast h2
        push_cast [Nat.cast_sub hn1] at this; linarith
      rw [h1]; push_cast; linarith
    · exact absurd (affine_of_const_levels hf hdeg (by exact_mod_cast hi.ne)
        (h0₁ h1) (hmax₂ h2)) hna
  · have : (1 : ℚ) ≤ N₁ := by exact_mod_cast h1
    linarith

lemma sum_map_indicator (s : Multiset k) (p : k → Prop) [DecidablePred p] :
    (s.map fun t => if p t then (1 : k) else 0).sum = ((s.filter p).card : k) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons t s ih =>
    by_cases h : p t
    · simp [h, ih, Multiset.filter_cons_of_pos _ h]; ring
    · simp [h, ih, Multiset.filter_cons_of_neg _ h]

theorem diag_bound {f g : k[X]} (hg : 1 ≤ g.natDegree) (hfg : f.natDegree = g.natDegree)
    (hne : f ≠ g) (L : ℕ) (hm : ∀ j ≤ L, Matched g f (L + 1) (j : k)) :
    ∃ D : ℕ, (D : k) = g.natDegree * ∑ r ∈ range (L + 1), (f.leadingCoeff / g.leadingCoeff) ^ r ∧
      D + 1 ≤ 2 * g.natDegree := by
  set d := g.natDegree
  let Dj : ℕ → ℕ := fun j => ((g - C (j : k)).roots.filter fun t => f.eval t = j).card
  have hDj : ∀ j ∈ range (L + 1), fsum g ((gridB L j).comp f) j = (Dj j : k) := by
    intro j hj
    have hjL : j ≤ L := by simp at hj; omega
    unfold fsum
    rw [← sum_map_indicator]
    congr 1
    refine Multiset.map_congr rfl fun t ht => ?_
    have hgt := eval_of_mem_roots hg ht
    obtain ⟨i, hi, hfi⟩ := hm j hjL t hgt
    rw [eval_comp, hfi, gridB_eval L j i hjL (by omega)]
    simp only [Nat.cast_inj]
  refine ⟨∑ j ∈ range (L + 1), Dj j, ?_, ?_⟩
  · rw [← trace_identity hg hfg L, Nat.cast_sum]
    exact (sum_congr rfl hDj).symm

  set S : Finset k := (range (L + 1)).image (fun n : ℕ => (n : k))
  have hS : S.card = L + 1 := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hdb := distinct_bound hg S
  rw [hS] at hdb

  have hlev : ∀ j ∈ range (L + 1), Dj j + ((pts g (j : k)).filter fun t => f.eval t ≠ j).card ≤ d := by
    intro j _
    have hsplit := Multiset.filter_add_not (fun t => f.eval t = (j : k)) (g - C (j : k)).roots
    have hcard := (fiber_factor hg (j : k)).2
    have h1 : ((pts g (j : k)).filter fun t => f.eval t ≠ j) ⊆
        ((g - C (j : k)).roots.filter fun t => ¬ f.eval t = j).toFinset := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨Multiset.mem_toFinset.mp ht.1, ht.2⟩
    have h2 := (Finset.card_le_card h1).trans (Multiset.toFinset_card_le _)
    have h3 := congrArg Multiset.card hsplit
    rw [Multiset.card_add] at h3
    simp only [Dj]
    omega

  have hfg0 : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdiag : ∑ j ∈ range (L + 1), ((pts g (j : k)).filter fun t => f.eval t = j).card ≤ d := by
    have hdisj : ((range (L + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j => (pts g (j : k)).filter fun t => f.eval t = j) := by
      intro a _ b _ hab
      refine Finset.disjoint_left.mpr fun t h1 h2 => hab ?_
      rw [Finset.mem_filter] at h1 h2
      exact_mod_cast h1.2.symm.trans h2.2
    rw [← card_biUnion hdisj]
    have hsub : (range (L + 1)).biUnion (fun j => (pts g (j : k)).filter fun t => f.eval t = j) ⊆
        (f - g).roots.toFinset := by
      intro t ht
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
      rw [Finset.mem_filter, mem_pts hg] at hj
      rw [Multiset.mem_toFinset, mem_roots hfg0]
      simp [IsRoot, hj.1, hj.2]
    refine (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans ((natDegree_sub_le _ _).trans ?_)))
    rw [hfg, max_self]

  have hunion : (S.biUnion (pts g)).card =
      ∑ j ∈ range (L + 1), (pts g (j : k)).card := by
    rw [card_biUnion (pts_disjoint g hg S), sum_image (fun a _ b _ h => Nat.cast_injective h)]
  have hsplit2 : ∀ j ∈ range (L + 1), (pts g (j : k)).card =
      ((pts g (j : k)).filter fun t => f.eval t = j).card +
        ((pts g (j : k)).filter fun t => f.eval t ≠ j).card := fun j _ =>
    (card_filter_add_card_filter_not _).symm
  rw [sum_congr rfl hsplit2, sum_add_distrib] at hunion
  have hsumlev := sum_le_sum hlev
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at hsumlev
  change (L + 1) * d ≤ _ + (d - 1) at hdb
  generalize (L + 1) * d = P at *
  omega

def Bad (kk ll : ℕ) (f g : k[X]) (t : k) : Prop :=
  (inG kk (f.eval t) ∧ ¬ inG ll (g.eval t)) ∨ (¬ inG kk (f.eval t) ∧ inG ll (g.eval t))

lemma nat_inG {n i : ℕ} (hi : i < n) : inG n ((i : ℕ) : k) := ⟨i, hi, rfl⟩

lemma inv_ratio {f g : k[X]} (hf : 1 ≤ f.natDegree) {q : ℚ}
    (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) (hq0 : q ≠ 0) :
    f.leadingCoeff / g.leadingCoeff = ((1 / q : ℚ) : k) := by
  have hℓ : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (by rintro rfl; simp at hf)
  have : (q : k) ≠ 0 := by exact_mod_cast hq0
  rw [← hq]; push_cast; field_simp

lemma geom_lt_two {f g : k[X]} (hf : 1 ≤ f.natDegree) (hdeg : g.natDegree = f.natDegree)
    (hne : f ≠ g) (L : ℕ) (hm : ∀ j ≤ L, Matched g f (L + 1) (j : k)) {q : ℚ}
    (hq : (q : k) * f.leadingCoeff = g.leadingCoeff) (hq0 : q ≠ 0) :
    ∑ r ∈ range (L + 1), (1 / q) ^ r < 2 := by
  obtain ⟨D, hD, hD2⟩ := diag_bound (hdeg ▸ hf) hdeg.symm hne L hm
  rw [inv_ratio hf hq hq0] at hD
  have hD' : (D : ℚ) = g.natDegree * ∑ r ∈ range (L + 1), (1 / q) ^ r := by
    apply Rat.cast_injective (α := k)
    push_cast
    rw [hD]
    push_cast
    ring
  have hd : (1 : ℚ) ≤ g.natDegree := by exact_mod_cast (hdeg ▸ hf)
  have hD2' : (D : ℚ) + 1 ≤ 2 * g.natDegree := by exact_mod_cast hD2
  by_contra h
  push Not at h
  nlinarith

end JSP773.Fibre
end
end

/- StrictBound -/
section
noncomputable section

namespace JSP773.Strict

open Polynomial Finset JSP773.Fibre

def dP {K : Type*} [Field K] (n i : ℕ) : K := ∏ i' ∈ (range n).erase i, ((i : K) - i')

lemma dP_cast {K : Type*} [Field K] [CharZero K] (n i : ℕ) : ((dP n i : ℚ) : K) = dP n i := by
  simp [dP]

lemma dP_succ {K : Type*} [Field K] {n i : ℕ} (h : i < n) :
    (dP (n + 1) i : K) = dP n i * ((i : K) - n) := by
  have hne : n ≠ i := by omega
  have : (range (n + 1)).erase i = insert n ((range n).erase i) := by
    rw [range_add_one, erase_insert_of_ne hne]
  rw [dP, this, prod_insert (by simp), dP, mul_comm]

lemma prod_sub_range (i : ℕ) : ∏ a ∈ range i, ((i : ℚ) - a) = i.factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prod_range_succ', Nat.factorial_succ]
    push_cast
    rw [← ih, prod_congr rfl fun (a : ℕ) _ => show (i : ℚ) + 1 - ((a : ℚ) + 1) = (i : ℚ) - a by ring]
    ring

lemma dP_self (i : ℕ) : (dP (i + 1) i : ℚ) = i.factorial := by
  rw [dP, range_add_one, erase_insert (by simp), prod_sub_range]

lemma abs_dP_aux (i d : ℕ) : |(dP (i + 1 + d) i : ℚ)| = i.factorial * d.factorial := by
  induction d with
  | zero => simp [dP_self]
  | succ d ih =>
    rw [← add_assoc, dP_succ (by omega), abs_mul, ih, Nat.factorial_succ]
    have : |((i : ℚ) - ((i + 1 + d : ℕ) : ℚ))| = d + 1 := by
      push_cast
      rw [show (i : ℚ) - (i + 1 + d) = -(d + 1) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [this]; push_cast; ring

theorem abs_dP {n i : ℕ} (h : i < n) :
    |(dP n i : ℚ)| = i.factorial * (n - 1 - i).factorial := by
  obtain ⟨d, rfl⟩ : ∃ d, n = i + 1 + d := ⟨n - 1 - i, by omega⟩
  rw [abs_dP_aux, show i + 1 + d - 1 - i = d by omega]

lemma dP_ne_zero {n i : ℕ} (h : i < n) : (dP n i : ℚ) ≠ 0 := by
  intro h0; have := abs_dP h; rw [h0, abs_zero] at this
  exact absurd this.symm (by positivity)

theorem sum_inv_abs_dP (N : ℕ) :
    ∑ i ∈ range (N + 1), 1 / |(dP (N + 1) i : ℚ)| = 2 ^ N / N.factorial := by
  have hN : (N.factorial : ℚ) ≠ 0 := by positivity
  rw [sum_congr rfl fun i hi => by rw [abs_dP (mem_range.mp hi)]]
  have : ∀ i ∈ range (N + 1), (1 : ℚ) / (i.factorial * (N + 1 - 1 - i).factorial) =
      (N.choose i : ℚ) / N.factorial := by
    intro i hi
    have hi' : i ≤ N := by have := mem_range.mp hi; omega
    rw [Nat.cast_choose ℚ hi', show N + 1 - 1 - i = N - i by omega]
    field_simp
  rw [sum_congr rfl this, ← sum_div]
  congr 1
  exact_mod_cast Nat.sum_range_choose N

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def gridF (f : 𝕜[X]) (k : ℕ) : 𝕜[X] := ∏ i ∈ range k, (f - C (i : 𝕜))

def lev (k : ℕ) : Finset 𝕜 := (range k).image fun i : ℕ => (i : 𝕜)

lemma lev_card (k : ℕ) : (lev (𝕜 := 𝕜) k).card = k := by
  rw [lev, card_image_of_injective _ Nat.cast_injective, card_range]

def marks (f : 𝕜[X]) (k : ℕ) : Finset 𝕜 := (lev k).biUnion (pts f)

lemma sub_C_ne_zero {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (v : 𝕜) : f - C v ≠ 0 := by
  intro h; have := congrArg natDegree h; rw [natDegree_sub_C] at this; simp at this; omega

lemma mem_marks {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) {k : ℕ} {t : 𝕜} :
    t ∈ marks f k ↔ ∃ i < k, f.eval t = (i : 𝕜) := by
  simp only [marks, mem_biUnion, lev, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, ht⟩; exact ⟨i, hi, (mem_pts hf).mp ht⟩
  · rintro ⟨i, hi, ht⟩; exact ⟨_, ⟨i, hi, rfl⟩, (mem_pts hf).mpr ht⟩

lemma gridF_ne_zero {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) : gridF f k ≠ 0 :=
  prod_ne_zero_iff.mpr fun i _ => sub_C_ne_zero hf _

lemma mult_sub_C {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (v t : 𝕜) :
    rootMultiplicity t (f - C v) =
      if f.eval t = v then rootMultiplicity t (derivative f) + 1 else 0 := by
  split_ifs with h
  · have hroot : (f - C v).IsRoot t := by simp [IsRoot, h]
    have h1 := derivative_rootMultiplicity_of_root hroot
    rw [derivative_sub, derivative_C, sub_zero] at h1
    have h2 : 0 < (f - C v).rootMultiplicity t := (rootMultiplicity_pos (sub_C_ne_zero hf v)).mpr hroot
    omega
  · exact rootMultiplicity_eq_zero (by simp [IsRoot, sub_eq_zero, h])

lemma mult_gridF_sum {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) (t : 𝕜) :
    rootMultiplicity t (gridF f k) = ∑ i ∈ range k, rootMultiplicity t (f - C (i : 𝕜)) := by
  induction k with
  | zero => simp [gridF]
  | succ k ih =>
    rw [sum_range_succ, ← ih, gridF, prod_range_succ, rootMultiplicity_mul]
    · rfl
    · exact mul_ne_zero (gridF_ne_zero hf k) (sub_C_ne_zero hf _)

theorem mult_gridF {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) (t : 𝕜) :
    rootMultiplicity t (gridF f k) =
      if t ∈ marks f k then rootMultiplicity t (derivative f) + 1 else 0 := by
  rw [mult_gridF_sum hf]
  simp_rw [mult_sub_C hf]
  split_ifs with hm
  · obtain ⟨i, hi, hti⟩ := (mem_marks hf).mp hm
    rw [sum_eq_single i]
    · simp [hti]
    · intro b _ hb
      rw [if_neg]
      rw [hti]; exact fun h => hb (Nat.cast_injective h).symm
    · intro h; exact absurd (mem_range.mpr hi) h
  · refine sum_eq_zero fun i hi => ?_
    rw [if_neg]
    exact fun h => hm ((mem_marks hf).mpr ⟨i, mem_range.mp hi, h⟩)

theorem marks_count {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) :
    k * f.natDegree = (marks f k).card + ∑ t ∈ marks f k, rootMultiplicity t (derivative f) := by
  have hd := pts_disjoint f hf (lev k)
  rw [marks, card_biUnion hd, sum_biUnion hd, ← sum_add_distrib]
  calc k * f.natDegree = (lev (𝕜 := 𝕜) k).card * f.natDegree := by rw [lev_card]
    _ = ∑ v ∈ lev k, f.natDegree := by rw [card_eq_sum_ones, sum_mul, one_mul]
    _ = _ := sum_congr rfl fun v _ => level_count hf v

lemma sum_ord_le {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (T : Finset 𝕜) :
    ∑ t ∈ T, rootMultiplicity t (derivative f) ≤ f.natDegree - 1 := by
  calc _ = ∑ t ∈ T, (derivative f).roots.count t := sum_congr rfl fun t _ => (count_roots _).symm
    _ ≤ Multiset.card (derivative f).roots := sum_count_le _ _
    _ ≤ (derivative f).natDegree := card_roots' _
    _ ≤ f.natDegree - 1 := natDegree_derivative_le f

lemma ord_zero_off {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (T : Finset 𝕜)
    (h : ∑ t ∈ T, rootMultiplicity t (derivative f) = f.natDegree - 1) {s : 𝕜} (hs : s ∉ T) :
    rootMultiplicity s (derivative f) = 0 := by
  have := sum_ord_le hf (insert s T)
  rw [sum_insert hs, h] at this
  omega

structure Extremal (f g : 𝕜[X]) (k ℓ : ℕ) (t₀ : 𝕜) : Prop where
  not_mem : t₀ ∉ marks f k
  marks_eq : marks g ℓ = insert t₀ (marks f k)
  simple : ∀ t ∈ marks f k, rootMultiplicity t (derivative f) = 0
  crit : ∀ s ∉ marks g ℓ, rootMultiplicity s (derivative g) = 0
  deg_eq : (ℓ - 1) * g.natDegree = k * f.natDegree

lemma card_symm_split (A B : Finset 𝕜) :
    ((A \ B) ∪ (B \ A)).card = (A \ B).card + (B \ A).card := by
  refine card_union_of_disjoint (disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)

theorem extremal_of_le {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hℓ : 1 ≤ ℓ)
    (hsym : ((marks f k \ marks g ℓ) ∪ (marks g ℓ \ marks f k)).card ≤ 1)
    (hle : k * f.natDegree ≤ (ℓ - 1) * g.natDegree) :
    ∃ t₀, Extremal f g k ℓ t₀ := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hle ⊢
  have hf1 := marks_count hf k
  have hg1 := marks_count hg (ℓ' + 1)
  have hSg := sum_ord_le hg (marks g (ℓ' + 1))
  rw [card_symm_split] at hsym
  have hBA := card_sdiff_add_card_inter (marks g (ℓ' + 1)) (marks f k)
  have hAB := card_sdiff_add_card_inter (marks f k) (marks g (ℓ' + 1))
  have hinter : (marks g (ℓ' + 1) ∩ marks f k).card = (marks f k ∩ marks g (ℓ' + 1)).card := by
    rw [inter_comm]
  have hmul : (ℓ' + 1) * g.natDegree = ℓ' * g.natDegree + g.natDegree := by ring
  rw [hmul] at hg1
  set A := marks f k
  set B := marks g (ℓ' + 1)
  set sA := ∑ t ∈ A, rootMultiplicity t (derivative f) with hsA
  set sB := ∑ t ∈ B, rootMultiplicity t (derivative g) with hsB
  generalize hX : k * f.natDegree = X at *
  generalize hY : ℓ' * g.natDegree = Y at *
  have hBcard : (B \ A).card = 1 := by omega
  have hAB0 : (A \ B).card = 0 := by omega
  have hsub : A ⊆ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hAB0)
  obtain ⟨t₀, ht₀⟩ := card_eq_one.mp hBcard
  have ht₀B : t₀ ∈ B \ A := by rw [ht₀]; exact mem_singleton_self _
  have hSf0 : sA = 0 := by omega
  have hSgv : sB = g.natDegree - 1 := by omega
  have hXY : Y = X := by omega
  refine ⟨t₀, ⟨(mem_sdiff.mp ht₀B).2, ?_, fun t ht => (sum_eq_zero_iff.mp hSf0) t ht,
    fun s hs => ord_zero_off hg B hSgv hs, by rw [Nat.add_sub_cancel, hX, hY]; exact hXY⟩⟩
  ext t
  rw [mem_insert]
  constructor
  · intro ht
    by_cases htA : t ∈ A
    · exact Or.inr htA
    · left
      have : t ∈ B \ A := mem_sdiff.mpr ⟨ht, htA⟩
      rw [ht₀] at this; exact mem_singleton.mp this
  · rintro (rfl | ht)
    · exact (mem_sdiff.mp ht₀B).1
    · exact hsub ht

lemma eq_C_mul_of_mult {p q : 𝕜[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : ∀ t, rootMultiplicity t p = rootMultiplicity t q) :
    p = C (p.leadingCoeff / q.leadingCoeff) * q := by
  have hr : p.roots = q.roots := Multiset.ext.mpr fun t => by rw [count_roots, count_roots, h]
  have ep := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := p) IsAlgClosed.card_roots_eq_natDegree
  have eq := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := q) IsAlgClosed.card_roots_eq_natDegree
  have hlq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  calc p = C p.leadingCoeff * (q.roots.map fun a => X - C a).prod := by rw [← hr]; exact ep.symm
    _ = C (p.leadingCoeff / q.leadingCoeff) * (C q.leadingCoeff * (q.roots.map fun a => X - C a).prod) := by
        rw [← mul_assoc, ← C_mul, div_mul_cancel₀ _ hlq]
    _ = _ := by rw [eq]

lemma derivative_ne_zero' {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) : derivative f ≠ 0 := by
  intro h; have := natDegree_eq_zero_of_derivative_eq_zero h; omega

theorem gridF_identity {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    {t₀ : 𝕜} (hE : Extremal f g k ℓ t₀) :
    ∃ c : 𝕜, c ≠ 0 ∧ gridF g ℓ = C c * ((X - C t₀) * gridF f k * derivative g) := by
  have h1 : X - C t₀ ≠ 0 := X_sub_C_ne_zero t₀
  have h2 := gridF_ne_zero hf (k := k)
  have h3 := derivative_ne_zero' hg
  have hR : (X - C t₀) * gridF f k * derivative g ≠ 0 := mul_ne_zero (mul_ne_zero h1 h2) h3
  have hL := gridF_ne_zero hg (k := ℓ)
  refine ⟨_, div_ne_zero (leadingCoeff_ne_zero.mpr hL) (leadingCoeff_ne_zero.mpr hR),
    eq_C_mul_of_mult hL hR fun t => ?_⟩
  rw [rootMultiplicity_mul hR, rootMultiplicity_mul (mul_ne_zero h1 h2), rootMultiplicity_X_sub_C,
    mult_gridF hf, mult_gridF hg]
  by_cases ht : t = t₀
  · subst ht; simp [hE.marks_eq, hE.not_mem]; omega
  · by_cases hA : t ∈ marks f k
    · simp [hE.marks_eq, ht, hA, hE.simple t hA]; omega
    · have hB : t ∉ marks g ℓ := by rw [hE.marks_eq, mem_insert]; tauto
      simp [hE.marks_eq, ht, hA, hE.crit t hB]

lemma gridF_split {f : 𝕜[X]} {k i : ℕ} (hi : i < k) :
    gridF f k = (f - C (i : 𝕜)) * ∏ i' ∈ (range k).erase i, (f - C (i' : 𝕜)) :=
  (mul_prod_erase _ (fun i' : ℕ => f - C (i' : 𝕜)) (mem_range.mpr hi)).symm

lemma eval_rest {f : 𝕜[X]} {k i : ℕ} {t : 𝕜} (h : f.eval t = i) :
    (∏ i' ∈ (range k).erase i, (f - C (i' : 𝕜))).eval t = dP k i := by
  rw [eval_prod, dP]; simp [h]

theorem local_value {f g : 𝕜[X]} {k ℓ : ℕ} {t₀ c : 𝕜}
    (hid : gridF g ℓ = C c * ((X - C t₀) * gridF f k * derivative g))
    {t : 𝕜} {i j : ℕ} (hi : i < k) (hj : j < ℓ) (hfi : f.eval t = i)
    {q : ℕ} {u : 𝕜[X]} (hu : g - C (j : 𝕜) = (X - C t) ^ (q + 1) * u) (hut : u.eval t ≠ 0) :
    dP ℓ j = c * (t - t₀) * (derivative f).eval t * dP k i * (q + 1) := by
  set w := (f - C (i : 𝕜)) /ₘ (X - C t)
  have hw : (X - C t) * w = f - C (i : 𝕜) :=
    mul_divByMonic_eq_iff_isRoot.mpr (by simp [IsRoot, hfi])
  have hwt : w.eval t = (derivative f).eval t := by
    have := congrArg derivative hw
    rw [derivative_mul, derivative_sub, derivative_C, sub_zero, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul] at this
    have := congrArg (eval t) this
    simpa using this
  have hgt : g.eval t = j := by
    have := congrArg (eval t) hu; simpa [sub_eq_zero] using this
  have hg : g = (X - C t) ^ (q + 1) * u + C (j : 𝕜) := by rw [← hu]; ring
  have hdg : derivative g = (X - C t) ^ q * (C ((q : 𝕜) + 1) * u + (X - C t) * derivative u) := by
    rw [hg, derivative_add, derivative_C, add_zero, derivative_mul, derivative_pow,
      derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
    simp only [map_add, map_natCast, C_1, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    ring
  set Rg := ∏ j' ∈ (range ℓ).erase j, (g - C (j' : 𝕜))
  set Sf := ∏ i' ∈ (range k).erase i, (f - C (i' : 𝕜))
  have key : (X - C t) ^ (q + 1) * (u * Rg) =
      (X - C t) ^ (q + 1) * (C c * (X - C t₀) * w * Sf * (C ((q : 𝕜) + 1) * u + (X - C t) * derivative u)) := by
    have e1 := hid
    rw [gridF_split hj, gridF_split hi, hu, ← hw, hdg] at e1
    rw [show (X - C t) ^ (q + 1) * (u * Rg) = (X - C t) ^ (q + 1) * u * Rg by ring, e1]
    ring
  have key2 := mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero t)) key
  have key3 := congrArg (eval t) key2
  simp only [eval_mul, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero, eval_add] at key3
  rw [eval_rest hgt, eval_rest hfi, hwt] at key3
  apply mul_left_cancel₀ hut
  rw [key3]; ring

lemma cast_msum (φ : 𝕜 → ℚ) (s : Multiset 𝕜) :
    (((s.map φ).sum : ℚ) : 𝕜) = (s.map fun t => (φ t : 𝕜)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]

theorem trace_convex {f H : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hH : H.natDegree = f.natDegree)
    {N : ℕ} (hN : 1 ≤ N) (r : 𝕜 → ℚ)
    (hr : ∀ i ≤ N, ∀ t ∈ (f - C (i : 𝕜)).roots, H.eval t = r t) {i : ℕ} (hi : i ≤ N) :
    (N : ℚ) * ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
      (N - i) * ((f - C ((0 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum +
        i * ((f - C (N : 𝕜)).roots.map fun t => r t ^ 2).sum := by
  set m := f.natDegree
  set s1 : ℕ → ℚ := fun i => ((f - C (i : 𝕜)).roots.map fun t => r t).sum with hs1
  set s2 : ℕ → ℚ := fun i => ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum with hs2
  have hc1 : ∀ i ≤ N, ((s1 i : ℚ) : 𝕜) = fsum f H i := by
    intro i hi
    rw [hs1, cast_msum, fsum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => (hr i hi t ht).symm)
  have hc2 : ∀ i ≤ N, ((s2 i : ℚ) : 𝕜) = fsum f (H ^ 2) i := by
    intro i hi
    rw [hs2, cast_msum, fsum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => by
      rw [eval_pow, hr i hi t ht]; push_cast; rfl)
  obtain ⟨c0, hc⟩ := fsum_affine hf hH
  set σ := H.leadingCoeff / f.leadingCoeff
  have hm0 : (m : 𝕜) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  set σq : ℚ := (s1 1 - s1 0) / m
  have hσ : ((σq : ℚ) : 𝕜) = σ := by
    have e1 := hc1 1 hN
    have e0 := hc1 0 (Nat.zero_le _)
    rw [hc] at e1 e0
    simp only [σq]; push_cast
    rw [e1, e0]; field_simp; ring
  obtain ⟨T, hTd, hTe, hTc⟩ := fsum_poly hf (H ^ 2)
  have hdeg2 : (H ^ 2).natDegree = 2 * m := by rw [natDegree_pow, hH]
  have hdiv : (H ^ 2).natDegree / m = 2 := by
    rw [hdeg2, Nat.mul_div_cancel _ (by omega)]
  rw [hdiv] at hTd hTc
  have hT2 : T.coeff 2 = m * σ ^ 2 := by
    rw [hTc (by rw [hdeg2]; exact dvd_mul_left _ _), leadingCoeff_pow]
    simp only [σ]; rw [div_pow]; ring
  have hTeval : ∀ x, T.eval x = T.coeff 0 + T.coeff 1 * x + T.coeff 2 * x ^ 2 := by
    intro x
    rw [eval_eq_sum_range' (n := 3) (by omega)]
    simp [sum_range_succ]
  have key : (((N : ℚ) * s2 i + m * σq ^ 2 * N * i * (N - i) : ℚ) : 𝕜) =
      (((N - i) * s2 0 + i * s2 N : ℚ) : 𝕜) := by
    push_cast
    rw [hc2 i hi, hc2 0 (Nat.zero_le _), hc2 N le_rfl, hTe, hTe, hTe, hTeval, hTeval, hTeval,
      hσ, hT2]
    push_cast; ring
  have key' := Rat.cast_injective key
  have hnn : (0 : ℚ) ≤ m * σq ^ 2 * N * i * (N - i) := by
    have : (i : ℚ) ≤ N := by exact_mod_cast hi
    have : (0 : ℚ) ≤ N - i := by linarith
    positivity
  change (N : ℚ) * s2 i ≤ (N - i) * s2 0 + i * s2 N
  linarith

lemma sum_marks {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) (φ : 𝕜 → ℚ) :
    ∑ t ∈ marks f k, φ t = ∑ i ∈ range k, ∑ t ∈ pts f (i : 𝕜), φ t := by
  rw [marks, sum_biUnion (pts_disjoint f hf _), lev,
    sum_image fun a _ b _ h => Nat.cast_injective h]

lemma sum_pts_roots {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) {v : 𝕜}
    (hs : ∀ t, f.eval t = v → rootMultiplicity t (derivative f) = 0) (φ : 𝕜 → ℚ) :
    ∑ t ∈ pts f v, φ t = ((f - C v).roots.map φ).sum := by
  have hnd : (f - C v).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro t
    rw [count_roots, mult_sub_C hf]
    split_ifs with h
    · rw [hs t h]
    · omega
  rw [sum_eq_multiset_sum, pts, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd]

lemma inv_abs_ge {x B : ℚ} (hx : x ≠ 0) (hB : 0 < B) :
    3 / (2 * B) - x ^ 2 / (2 * B ^ 3) ≤ 1 / |x| := by
  have ha : 0 < |x| := abs_pos.mpr hx
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx2]
  have key : 1 / |x| - (3 / (2 * B) - |x| ^ 2 / (2 * B ^ 3)) =
      (|x| - B) ^ 2 * (|x| + 2 * B) / (2 * B ^ 3 * |x|) := by
    field_simp; ring
  have : 0 ≤ (|x| - B) ^ 2 * (|x| + 2 * B) / (2 * B ^ 3 * |x|) := by positivity
  linarith

lemma msum_amgm (s : Multiset 𝕜) (r : 𝕜 → ℚ) {B : ℚ} (hB : 0 < B) (hr : ∀ t ∈ s, r t ≠ 0) :
    (Multiset.card s : ℚ) * (3 / (2 * B)) - (s.map fun t => r t ^ 2).sum / (2 * B ^ 3) ≤
      (s.map fun t => 1 / |r t|).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := inv_abs_ge (hr a (Multiset.mem_cons_self _ _)) hB
    have h2 := ih fun t ht => hr t (Multiset.mem_cons_of_mem ht)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
      Nat.cast_one]
    have : (r a ^ 2 + (s.map fun t => r t ^ 2).sum) / (2 * B ^ 3) =
        r a ^ 2 / (2 * B ^ 3) + (s.map fun t => r t ^ 2).sum / (2 * B ^ 3) := add_div _ _ _
    rw [this]
    linarith

lemma pow_ineq {ℓ d : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d) : ℓ + d ≤ (ℓ - 1) * 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · simp; omega
    · have := ih hd'
      rw [pow_succ]
      nlinarith

lemma fact_mul_le {N j : ℕ} (h : j ≤ N) : j.factorial * (N - j).factorial ≤ N.factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial h)

lemma final_arith {k ℓ m n : ℕ} (hℓ : 3 ≤ ℓ) (hkl : ℓ < k) (hm : 1 ≤ m)
    (hdeg : (ℓ - 1) * n = k * m) (hlt : m * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1)) : False := by
  have hpow := pow_ineq (d := k - ℓ) hℓ (by omega)
  rw [show ℓ + (k - ℓ) = k by omega] at hpow
  rw [show k - 1 = (k - ℓ) + (ℓ - 1) by omega, pow_add] at hlt
  set P := 2 ^ (k - ℓ)
  set Q := 2 ^ (ℓ - 1)
  have hl1 : 0 < ℓ - 1 := by omega
  have h1 : (ℓ - 1) * (m * (P * Q)) < (ℓ - 1) * (n * Q) := Nat.mul_lt_mul_of_pos_left hlt hl1
  have h2 : (ℓ - 1) * (n * Q) = k * m * Q := by rw [← mul_assoc, hdeg]
  have h3 : k * m * Q ≤ (ℓ - 1) * P * m * Q :=
    Nat.mul_le_mul_right Q (Nat.mul_le_mul_right m hpow)
  have h4 : (ℓ - 1) * P * m * Q = (ℓ - 1) * (m * (P * Q)) := by ring
  omega

theorem strict_bound {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hℓ : 3 ≤ ℓ) (hkl : ℓ < k)
    (hsym : ((marks f k \ marks g ℓ) ∪ (marks g ℓ \ marks f k)).card ≤ 1) :
    (ℓ - 1) * g.natDegree < k * f.natDegree := by
  classical
  by_contra hcon
  push_neg at hcon
  obtain ⟨t₀, hE⟩ := extremal_of_le hf hg (by omega) hsym hcon
  obtain ⟨c, hc, hid⟩ := gridF_identity hf hg hE
  set m := f.natDegree with hm
  set n := g.natDegree with hn

  let J : 𝕜 → ℕ := fun t =>
    if h : ∃ j, j < ℓ ∧ g.eval t = (j : 𝕜) then Classical.choose h else 0
  let I : 𝕜 → ℕ := fun t =>
    if h : ∃ i, i < k ∧ f.eval t = (i : 𝕜) then Classical.choose h else 0
  have hJ : ∀ t j, j < ℓ → g.eval t = (j : 𝕜) → J t = j := by
    intro t j hj ht
    have h : ∃ j, j < ℓ ∧ g.eval t = (j : 𝕜) := ⟨j, hj, ht⟩
    simp only [J, dif_pos h]
    exact Nat.cast_injective ((Classical.choose_spec h).2.symm.trans ht)
  have hI : ∀ t i, i < k → f.eval t = (i : 𝕜) → I t = i := by
    intro t i hi ht
    have h : ∃ i, i < k ∧ f.eval t = (i : 𝕜) := ⟨i, hi, ht⟩
    simp only [I, dif_pos h]
    exact Nat.cast_injective ((Classical.choose_spec h).2.symm.trans ht)
  set ord : 𝕜 → ℕ := fun t => rootMultiplicity t (derivative g) with hord
  set r : 𝕜 → ℚ := fun t => dP ℓ (J t) / (dP k (I t) * ((ord t : ℚ) + 1)) with hr
  set H : 𝕜[X] := C c * (X - C t₀) * derivative f with hH
  have hHdeg : H.natDegree = m := by
    rw [hH, natDegree_mul (mul_ne_zero (C_ne_zero.mpr hc) (X_sub_C_ne_zero _))
      (derivative_ne_zero' hf), natDegree_C_mul hc, natDegree_X_sub_C, natDegree_derivative]
    omega
  have hfib : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → ∃ j < ℓ, g.eval t = (j : 𝕜) := by
    intro i hi t ht
    have h1 : t ∈ marks f k := (mem_marks hf).mpr ⟨i, hi, ht⟩
    have h2 : t ∈ marks g ℓ := by rw [hE.marks_eq]; exact mem_insert_of_mem h1
    exact (mem_marks hg).mp h2
  have hsimple : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → rootMultiplicity t (derivative f) = 0 :=
    fun i hi t ht => hE.simple t ((mem_marks hf).mpr ⟨i, hi, ht⟩)

  have hval : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → H.eval t = ((r t : ℚ) : 𝕜) := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    obtain ⟨u, hu, hnd⟩ :=
      exists_eq_pow_rootMultiplicity_mul_and_not_dvd (g - C (j : 𝕜)) (sub_C_ne_zero hg _) t
    rw [mult_sub_C hg, if_pos hgt] at hu
    have hut : u.eval t ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
    have hlv := local_value hid hi hj ht hu hut
    have hdk : (dP k i : 𝕜) ≠ 0 := by rw [← dP_cast]; exact_mod_cast dP_ne_zero hi
    have hq : ((rootMultiplicity t (derivative g) : 𝕜) + 1) ≠ 0 := by
      have := (Nat.cast_ne_zero (R := 𝕜)).mpr (Nat.succ_ne_zero (rootMultiplicity t (derivative g)))
      push_cast at this; exact this
    simp only [hr, hord, hJ t j hj hgt, hI t i hi ht]
    push_cast
    rw [dP_cast, dP_cast, hlv, eq_div_iff (mul_ne_zero hdk hq)]
    simp only [hH, eval_mul, eval_C, eval_sub, eval_X]
    ring
  have hrne : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → r t ≠ 0 := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    simp only [hr, hJ t j hj hgt, hI t i hi ht]
    exact div_ne_zero (dP_ne_zero hj) (mul_ne_zero (dP_ne_zero hi) (by positivity))
  set B : ℚ := ((ℓ - 1).factorial : ℚ) / (k - 1).factorial with hB
  have hBpos : 0 < B := by positivity
  have habs : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) →
      |r t| = |(dP ℓ (J t) : ℚ)| / (|(dP k i : ℚ)| * ((ord t : ℚ) + 1)) := by
    intro i hi t ht
    simp only [hr, hI t i hi ht]
    rw [abs_div, abs_mul, abs_of_pos (show (0 : ℚ) < (ord t : ℚ) + 1 by positivity)]

  have hend : ∀ i, (i = 0 ∨ i = k - 1) → ∀ t, f.eval t = (i : 𝕜) → r t ^ 2 ≤ B ^ 2 := by
    intro i hi0 t ht
    have hi : i < k := by omega
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    have hD : (i.factorial * (k - 1 - i).factorial : ℚ) = (k - 1).factorial := by
      rcases hi0 with rfl | rfl <;> simp
    have hA : (j.factorial * (ℓ - 1 - j).factorial : ℚ) ≤ (ℓ - 1).factorial := by
      exact_mod_cast fact_mul_le (by omega)
    have h1 : |r t| ≤ B := by
      rw [habs i hi t ht, hJ t j hj hgt, abs_dP hj, abs_dP hi, hD, hB,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : (1 : ℚ) ≤ (ord t : ℚ) + 1 := by have := (ord t).cast_nonneg (α := ℚ); linarith
      have hk : (0 : ℚ) < (k - 1).factorial := by positivity
      have hjj : (0 : ℚ) ≤ (j.factorial * (ℓ - 1 - j).factorial : ℚ) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hA hk.le, mul_le_mul_of_nonneg_left this
        (show (0 : ℚ) ≤ (ℓ - 1).factorial * (k - 1).factorial by positivity)]
    nlinarith [abs_nonneg (r t), sq_abs (r t)]

  have hroots : ∀ i < k, ∀ t ∈ (f - C (i : 𝕜)).roots, f.eval t = (i : 𝕜) :=
    fun i _ t ht => eval_of_mem_roots hf ht
  have hcard : ∀ x : 𝕜, Multiset.card (f - C x).roots = m := fun x => (fiber_factor hf x).2
  have hs2end : ∀ i, (i = 0 ∨ i = k - 1) →
      ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤ m * B ^ 2 := by
    intro i hi0
    have := Multiset.sum_le_card_nsmul ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2) (B ^ 2)
      (by
        intro x hx
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
        exact hend i hi0 t (hroots i (by omega) t ht))
    rwa [Multiset.card_map, hcard, nsmul_eq_mul] at this
  have hN : 1 ≤ k - 1 := by omega
  have hrN : ∀ i ≤ k - 1, ∀ t ∈ (f - C (i : 𝕜)).roots, H.eval t = r t :=
    fun i hi t ht => hval i (by omega) t (hroots i (by omega) t ht)
  have hs2 : ∀ i < k, ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤ m * B ^ 2 := by
    intro i hi
    have hc := trace_convex hf hHdeg hN r hrN (i := i) (by omega)
    have e0 := hs2end 0 (Or.inl rfl)
    have eN := hs2end (k - 1) (Or.inr rfl)
    have hiN : (i : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show i ≤ k - 1 by omega)
    have hNpos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have h1 : (((k - 1 : ℕ) : ℚ) - i) * ((f - C ((0 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (((k - 1 : ℕ) : ℚ) - i) * (m * B ^ 2) := mul_le_mul_of_nonneg_left e0 (by linarith)
    have h2 : (i : ℚ) * ((f - C ((k - 1 : ℕ) : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        (i : ℚ) * (m * B ^ 2) := mul_le_mul_of_nonneg_left eN (by positivity)
    have h3 : ((k - 1 : ℕ) : ℚ) * ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum ≤
        ((k - 1 : ℕ) : ℚ) * (m * B ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left h3 hNpos

  have hfiber : ∀ i < k, (m : ℚ) / B ≤ ((f - C (i : 𝕜)).roots.map fun t => 1 / |r t|).sum := by
    intro i hi
    have h := msum_amgm (f - C (i : 𝕜)).roots r hBpos
      (fun t ht => hrne i hi t (hroots i hi t ht))
    rw [hcard] at h
    have h2 : ((f - C (i : 𝕜)).roots.map fun t => r t ^ 2).sum / (2 * B ^ 3) ≤
        (m * B ^ 2) / (2 * B ^ 3) := div_le_div_of_nonneg_right (hs2 i hi) (by positivity)
    have h3 : (m : ℚ) * (3 / (2 * B)) - (m * B ^ 2) / (2 * B ^ 3) = m / B := by
      field_simp; ring
    linarith

  set φ : 𝕜 → ℚ := fun t => ((ord t : ℚ) + 1) / |(dP ℓ (J t) : ℚ)| with hφ
  have hφf : ∀ i < k, ∀ t, f.eval t = (i : 𝕜) → φ t = 1 / |(dP k i : ℚ)| * (1 / |r t|) := by
    intro i hi t ht
    obtain ⟨j, hj, hgt⟩ := hfib i hi t ht
    rw [habs i hi t ht, hφ]
    simp only [hJ t j hj hgt]
    have h1 : |(dP ℓ j : ℚ)| ≠ 0 := abs_ne_zero.mpr (dP_ne_zero hj)
    have h2 : |(dP k i : ℚ)| ≠ 0 := abs_ne_zero.mpr (dP_ne_zero hi)
    have h3 : (ord t : ℚ) + 1 ≠ 0 := by positivity
    field_simp
  have hsumk : ∑ i ∈ range k, 1 / |(dP k i : ℚ)| = 2 ^ (k - 1) / (k - 1).factorial := by
    have := sum_inv_abs_dP (k - 1); rwa [Nat.sub_add_cancel (by omega)] at this
  have hsuml : ∑ j ∈ range ℓ, 1 / |(dP ℓ j : ℚ)| = 2 ^ (ℓ - 1) / (ℓ - 1).factorial := by
    have := sum_inv_abs_dP (ℓ - 1); rwa [Nat.sub_add_cancel (by omega)] at this

  have hWf : (m : ℚ) / B * (2 ^ (k - 1) / (k - 1).factorial) ≤ ∑ t ∈ marks f k, φ t := by
    rw [sum_marks hf, ← hsumk, mul_sum]
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    rw [sum_pts_roots hf (fun t ht => hsimple i hi' t ht),
      Multiset.map_congr rfl fun t ht => hφf i hi' t (hroots i hi' t ht), Multiset.sum_map_mul_left]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hfiber i hi') (by positivity)

  have hWg : ∑ t ∈ marks g ℓ, φ t = n * (2 ^ (ℓ - 1) / (ℓ - 1).factorial) := by
    rw [sum_marks hg, ← hsuml, mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    have : ∀ t ∈ pts g (j : 𝕜), φ t = ((ord t : ℚ) + 1) * (1 / |(dP ℓ j : ℚ)|) := by
      intro t ht
      rw [hφ]; simp only [hJ t j hj' ((mem_pts hg).mp ht)]; ring
    rw [sum_congr rfl this, ← sum_mul]
    congr 1
    have hl := level_count hg (j : 𝕜)
    have : (n : ℚ) = ((pts g (j : 𝕜)).card + ∑ t ∈ pts g (j : 𝕜), ord t : ℕ) := by
      exact_mod_cast hl
    rw [this]; push_cast
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]; ring
  have hφ0 : 0 < φ t₀ := by
    have ht : t₀ ∈ marks g ℓ := by rw [hE.marks_eq]; exact mem_insert_self _ _
    obtain ⟨j, hj, hgt⟩ := (mem_marks hg).mp ht
    rw [hφ]; simp only [hJ t₀ j hj hgt]
    have := dP_ne_zero (n := ℓ) hj
    positivity
  have hsplit : ∑ t ∈ marks g ℓ, φ t = φ t₀ + ∑ t ∈ marks f k, φ t := by
    rw [hE.marks_eq, sum_insert hE.not_mem]
  have hlt : (m : ℚ) / B * (2 ^ (k - 1) / (k - 1).factorial) <
      n * (2 ^ (ℓ - 1) / (ℓ - 1).factorial) := by linarith
  have hlt' : (m : ℚ) * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1) := by
    have hL : (0 : ℚ) < (ℓ - 1).factorial := by positivity
    have hK : (0 : ℚ) < (k - 1).factorial := by positivity
    have e : (m : ℚ) / B * (2 ^ (k - 1) / (k - 1).factorial) = m * 2 ^ (k - 1) / (ℓ - 1).factorial := by
      rw [hB]; field_simp
    rw [e, mul_div_assoc'] at hlt
    exact (div_lt_div_iff_of_pos_right hL).mp hlt
  have hltN : m * 2 ^ (k - 1) < n * 2 ^ (ℓ - 1) := by exact_mod_cast hlt'
  exact final_arith hℓ hkl hf hE.deg_eq.symm.symm hltN

theorem lower_bound {f g : 𝕜[X]} (hf : 1 ≤ f.natDegree) (hg : 1 ≤ g.natDegree) {k ℓ : ℕ}
    (hsym : ((marks f k \ marks g ℓ) ∪ (marks g ℓ \ marks f k)).card ≤ 1) :
    (k - 1) * f.natDegree ≤ ℓ * g.natDegree := by
  have hf1 := marks_count hf k
  have hg1 := marks_count hg ℓ
  have hSf := sum_ord_le hf (marks f k)
  rw [card_symm_split] at hsym
  have hAB := card_sdiff_add_card_inter (marks f k) (marks g ℓ)
  have hle : (marks f k ∩ marks g ℓ).card ≤ (marks g ℓ).card := card_le_card inter_subset_right
  have hmul : (k - 1) * f.natDegree + f.natDegree = k * f.natDegree ∨ k = 0 := by
    rcases Nat.eq_zero_or_pos k with h | h
    · exact Or.inr h
    · left; obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [Nat.succ_mul]
  rcases hmul with hmul | rfl
  · generalize (k - 1) * f.natDegree = X at *
    generalize k * f.natDegree = Y at *
    generalize ℓ * g.natDegree = Z at *
    omega
  · simp

end JSP773.Strict
end
end

/- DLocal -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset

variable {𝕜 : Type*} [Field 𝕜]

def hom (k : ℕ) (S : 𝕜[X]) (α β : 𝕜[X]) : 𝕜[X] :=
  MvPolynomial.aeval ![α, β] (S.homogenize k)

lemma hom_mul {A B : 𝕜[X]} {k₁ k₂ : ℕ} (hA : A.natDegree ≤ k₁) (hB : B.natDegree ≤ k₂) (α β : 𝕜[X]) :
    hom (k₁ + k₂) (A * B) α β = hom k₁ A α β * hom k₂ B α β := by
  simp [hom, homogenize_mul _ _ hA hB]

lemma hom_add (k : ℕ) (A B α β : 𝕜[X]) : hom k (A + B) α β = hom k A α β + hom k B α β := by
  simp [hom]

lemma hom_C_mul (k : ℕ) (c : 𝕜) (A α β : 𝕜[X]) : hom k (C c * A) α β = C c * hom k A α β := by
  simp [hom, homogenize_C_mul]

lemma hom_sum {ι : Type*} (s : Finset ι) (k : ℕ) (c : ι → 𝕜) (A : ι → 𝕜[X]) (α β : 𝕜[X]) :
    hom k (∑ i ∈ s, C (c i) * A i) α β = ∑ i ∈ s, C (c i) * hom k (A i) α β := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hom]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hom_add, hom_C_mul, ih]

lemma hom_zero (k : ℕ) (α β : 𝕜[X]) : hom k (0 : 𝕜[X]) α β = 0 := by simp [hom]

lemma hom_lin (μ : 𝕜) (α β : 𝕜[X]) : hom 1 (X - C μ) α β = α - C μ * β := by
  simp [hom, homogenize_sub, homogenize_X, homogenize_C]

lemma hom_lin_pow (μ : 𝕜) (α β : 𝕜[X]) (N : ℕ) :
    hom N ((X - C μ) ^ N) α β = (α - C μ * β) ^ N := by
  induction N with
  | zero => simp [hom]
  | succ N ih =>
    rw [pow_succ, hom_mul (natDegree_pow_le.trans (by simp)) (by simp), ih, hom_lin, pow_succ]

lemma hom_eq_sum (k : ℕ) (S α β : 𝕜[X]) :
    hom k S α β = ∑ kl ∈ antidiagonal k, C (S.coeff kl.1) * α ^ kl.1 * β ^ kl.2 := by
  simp only [hom, homogenize, map_sum, MvPolynomial.aeval_monomial]
  refine sum_congr rfl fun kl _ => ?_
  rw [Finsupp.prod_pow]
  simp [Fin.prod_univ_two, algebraMap_eq, mul_assoc]

lemma hom_finsum {ι : Type*} (s : Finset ι) (k : ℕ) (A : ι → 𝕜[X]) (α β : 𝕜[X]) :
    hom k (∑ i ∈ s, A i) α β = ∑ i ∈ s, hom k (A i) α β := by
  simp [hom, homogenize_finsetSum]

lemma hom_dvd_pow {P α β : 𝕜[X]} {s : ℕ} (hα : P ^ s ∣ α) (hβ : P ^ s ∣ β) (k : ℕ) (S : 𝕜[X]) :
    P ^ (s * k) ∣ hom k S α β := by
  rw [hom_eq_sum]
  refine dvd_sum fun kl hkl => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hkl
  have : s * k = s * kl.1 + s * kl.2 := by rw [← hkl]; ring
  rw [this, pow_add, pow_mul, pow_mul, mul_assoc]
  exact Dvd.dvd.mul_left (mul_dvd_mul (pow_dvd_pow_of_dvd hα _) (pow_dvd_pow_of_dvd hβ _)) _

lemma hom_factor (μ : 𝕜) {S : 𝕜[X]} {k : ℕ} (hS : S.natDegree ≤ k) (N : ℕ) (α β : 𝕜[X]) :
    hom (N + k) ((X - C μ) ^ N * S) α β = (α - C μ * β) ^ N * hom k S α β := by
  rw [hom_mul (natDegree_pow_le.trans (by simp)) hS, hom_lin_pow]

lemma pow_expand (u : 𝕜[X]) (t : 𝕜) {a A : ℕ} (ha : a < A) :
    (u + C t) ^ a = ∑ a' ∈ range A, C ((a.choose a' : 𝕜) * t ^ (a - a')) * u ^ a' := by
  rw [add_pow]
  rw [Finset.sum_subset (range_subset_range.mpr (by omega : a + 1 ≤ A))]
  · refine sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_pow, map_natCast]; ring
  · intro m _ hm
    have : a < m := by simpa using hm
    simp [Nat.choose_eq_zero_of_lt this]

def shift (R : ℕ → ℕ → 𝕜[X]) (t₁ t₂ : 𝕜) (A B a' b' : ℕ) : 𝕜[X] :=
  ∑ a ∈ range A, ∑ b ∈ range B,
    C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) * R a b

def Phi (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (f g α β : 𝕜[X]) : 𝕜[X] :=
  ∑ a ∈ range A, ∑ b ∈ range B, f ^ a * g ^ b * hom w (R a b) α β

lemma Phi_expand (R : ℕ → ℕ → 𝕜[X]) (A B w : ℕ) (u v : 𝕜[X]) (t₁ t₂ : 𝕜) (α β : 𝕜[X]) :
    Phi R A B w (u + C t₁) (v + C t₂) α β =
      ∑ a' ∈ range A, ∑ b' ∈ range B, u ^ a' * v ^ b' * hom w (shift R t₁ t₂ A B a' b') α β := by
  unfold Phi shift
  simp only [hom_finsum, hom_C_mul, Finset.mul_sum]
  have e1 : ∀ a ∈ range A, ∀ b ∈ range B, (u + C t₁) ^ a * (v + C t₂) ^ b * hom w (R a b) α β =
      ∑ a' ∈ range A, ∑ b' ∈ range B, u ^ a' * v ^ b' *
        (C ((a.choose a' : 𝕜) * t₁ ^ (a - a') * ((b.choose b' : 𝕜) * t₂ ^ (b - b'))) *
          hom w (R a b) α β) := by
    intro a ha b hb
    rw [pow_expand u t₁ (mem_range.mp ha), pow_expand v t₂ (mem_range.mp hb), sum_mul, sum_mul]
    refine sum_congr rfl fun a' _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun b' _ => ?_
    simp only [map_mul]; ring
  rw [sum_congr rfl fun a ha => sum_congr rfl fun b hb => e1 a ha b hb]
  conv_lhs =>
    arg 2; ext a
    rw [Finset.sum_comm]
    arg 2; ext a'
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_comm]

lemma shift_natDegree_le {R : ℕ → ℕ → 𝕜[X]} {w : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    (t₁ t₂ : 𝕜) (A B a' b' : ℕ) : (shift R t₁ t₂ A B a' b').natDegree ≤ w := by
  unfold shift
  refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
  exact (natDegree_C_mul_le _ _).trans (hR a b)

theorem local_dvd {R : ℕ → ℕ → 𝕜[X]} {A B w : ℕ} (hR : ∀ a b, (R a b).natDegree ≤ w)
    {P u v α β α' β' : 𝕜[X]} {t₁ t₂ μ : 𝕜} {e d s x y : ℕ}
    (hu : P ^ e ∣ u) (hv : P ^ d ∣ v) (hα : α = P ^ s * α') (hβ : β = P ^ s * β')
    (hμ : P ∣ α' - C μ * β')
    (hT : ∀ a' < A, ∀ b' < B,
      (X - C μ) ^ (w - (e * (x + a') + d * (y + b'))) ∣ shift R t₁ t₂ A B a' b') :
    P ^ (s * w + (w - (e * x + d * y))) ∣ Phi R A B w (u + C t₁) (v + C t₂) α β := by
  rw [Phi_expand]
  refine dvd_sum fun a' ha' => dvd_sum fun b' hb' => ?_
  rw [mem_range] at ha' hb'
  set Sh := shift R t₁ t₂ A B a' b' with hSh
  set N := w - (e * (x + a') + d * (y + b')) with hN
  obtain ⟨S, hS⟩ := hT a' ha' b' hb'
  rw [← hSh, ← hN] at hS
  by_cases h0 : Sh = 0
  · rw [h0, hom_zero, mul_zero]; exact dvd_zero _
  have hS0 : S ≠ 0 := by rintro rfl; simp [hS] at h0
  have hdeg : Sh.natDegree = N + S.natDegree := by
    rw [hS, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero μ)) hS0, natDegree_pow, natDegree_X_sub_C,
      mul_one]
  have hShw := shift_natDegree_le hR t₁ t₂ A B a' b'
  rw [← hSh] at hShw
  have hNw : N ≤ w := by omega
  have hSd : S.natDegree ≤ w - N := by omega
  have hw : w = N + (w - N) := by omega
  have hhom : hom w Sh α β = (α - C μ * β) ^ N * hom (w - N) S α β := by
    rw [hS, ← hom_factor μ hSd N α β, ← hw]
  rw [hhom]
  have hlin : P ^ (s + 1) ∣ α - C μ * β := by
    rw [hα, hβ, show P ^ s * α' - C μ * (P ^ s * β') = P ^ s * (α' - C μ * β') by ring, pow_succ]
    exact mul_dvd_mul_left _ hμ
  have h1 : P ^ (e * a') ∣ u ^ a' := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hu _
  have h2 : P ^ (d * b') ∣ v ^ b' := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hv _
  have h3 : P ^ ((s + 1) * N) ∣ (α - C μ * β) ^ N := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hlin _
  have h4 : P ^ (s * (w - N)) ∣ hom (w - N) S α β :=
    hom_dvd_pow (hα ▸ dvd_mul_right _ _) (hβ ▸ dvd_mul_right _ _) _ _
  have htot := mul_dvd_mul (mul_dvd_mul h1 h2) (mul_dvd_mul h3 h4)
  rw [← pow_add, ← pow_add, ← pow_add] at htot
  refine (pow_dvd_pow P ?_).trans htot
  have k1 : s * (w - N) + s * N = s * w := by rw [← mul_add, Nat.sub_add_cancel hNw]
  have k2 : (s + 1) * N = s * N + N := by ring
  have k3 : e * (x + a') = e * x + e * a' := by ring
  have k4 : d * (y + b') = d * y + d * b' := by ring
  rw [k2]; rw [k3, k4] at hN
  generalize s * (w - N) = p1 at *
  generalize s * N = p2 at *
  generalize s * w = p3 at *
  omega

end JSP773.DSec1
end
end

/- DGrid -/
section
noncomputable section

namespace JSP773.DSec1

open Polynomial Finset JSP773.Fibre JSP773.Strict

variable {𝕜 : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [DecidableEq 𝕜]

def gridP (xs : ℕ → 𝕜) (f : 𝕜[X]) (k : ℕ) : 𝕜[X] := ∏ i ∈ range k, (f - C (xs i))

def marksP (xs : ℕ → 𝕜) (f : 𝕜[X]) (k : ℕ) : Finset 𝕜 := ((range k).image xs).biUnion (pts f)

def dPg (xs : ℕ → 𝕜) (k i : ℕ) : 𝕜 := ∏ i' ∈ (range k).erase i, (xs i - xs i')

lemma mem_marksP {xs : ℕ → 𝕜} {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) {k : ℕ} {t : 𝕜} :
    t ∈ marksP xs f k ↔ ∃ i < k, f.eval t = xs i := by
  simp only [marksP, mem_biUnion, mem_image, mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, ht⟩; exact ⟨i, hi, (mem_pts hf).mp ht⟩
  · rintro ⟨i, hi, ht⟩; exact ⟨_, ⟨i, hi, rfl⟩, (mem_pts hf).mpr ht⟩

lemma gridP_ne_zero {xs : ℕ → 𝕜} {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) : gridP xs f k ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => sub_C_ne_zero hf _

lemma mult_gridP_sum {xs : ℕ → 𝕜} {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) (t : 𝕜) :
    rootMultiplicity t (gridP xs f k) = ∑ i ∈ range k, rootMultiplicity t (f - C (xs i)) := by
  induction k with
  | zero => simp [gridP]
  | succ k ih =>
    rw [sum_range_succ, ← ih, gridP, prod_range_succ, rootMultiplicity_mul]
    · rfl
    · exact mul_ne_zero (gridP_ne_zero hf k) (sub_C_ne_zero hf _)

theorem mult_gridP {xs : ℕ → 𝕜} {k : ℕ} (hxs : Set.InjOn xs (range k : Set ℕ)) {f : 𝕜[X]}
    (hf : 1 ≤ f.natDegree) (t : 𝕜) :
    rootMultiplicity t (gridP xs f k) =
      if t ∈ marksP xs f k then rootMultiplicity t (derivative f) + 1 else 0 := by
  rw [mult_gridP_sum hf]
  simp_rw [mult_sub_C hf]
  split_ifs with hm
  · obtain ⟨i, hi, hti⟩ := (mem_marksP hf).mp hm
    rw [sum_eq_single i]
    · simp [hti]
    · intro b hb hbi
      rw [if_neg]
      rw [hti]; intro h
      exact hbi (hxs (by simpa using hb) (by simpa using hi) h.symm)
    · intro h; exact absurd (mem_range.mpr hi) h
  · refine sum_eq_zero fun i hi => ?_
    rw [if_neg]
    exact fun h => hm ((mem_marksP hf).mpr ⟨i, mem_range.mp hi, h⟩)

lemma natDegree_gridP {xs : ℕ → 𝕜} {f : 𝕜[X]} (hf : 1 ≤ f.natDegree) (k : ℕ) :
    (gridP xs f k).natDegree = k * f.natDegree := by
  rw [gridP, natDegree_prod _ _ fun i _ => sub_C_ne_zero hf _]
  simp only [natDegree_sub_C, sum_const, card_range, smul_eq_mul]

lemma gridP_split {xs : ℕ → 𝕜} {f : 𝕜[X]} {k i : ℕ} (hi : i < k) :
    gridP xs f k = (f - C (xs i)) * ∏ i' ∈ (range k).erase i, (f - C (xs i')) :=
  (mul_prod_erase _ (fun i' : ℕ => f - C (xs i')) (mem_range.mpr hi)).symm

lemma eval_restP {xs : ℕ → 𝕜} {f : 𝕜[X]} {k i : ℕ} {t : 𝕜} (h : f.eval t = xs i) :
    (∏ i' ∈ (range k).erase i, (f - C (xs i'))).eval t = dPg xs k i := by
  rw [eval_prod, dPg]; simp [h]

lemma dPg_ne_zero {xs : ℕ → 𝕜} {k i : ℕ} (hxs : Set.InjOn xs (range k : Set ℕ)) (hi : i < k) :
    dPg xs k i ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i' hi' => sub_ne_zero.mpr fun h => ?_
  obtain ⟨hne, hi'k⟩ := mem_erase.mp hi'
  exact hne (hxs (by simpa using hi'k) (by simpa using hi) h.symm)

end JSP773.DSec1
end
end
