import Conjectures.Cuts.Refute0a4b01de0dd7c530b244b99b.Tests

/-
SPDX-License-Identifier: Apache-2.0
-/

/-
Rectangular verification of factored integers d * t^3 * x^2.
In long rows the possible x are first filtered in a small quotient ring.
-/
namespace Neighbours.Sieve
open Check
def channel (r : ℕ → Bool) (a q b lo n : ℕ) : Bool :=
  allBelow (fun i => r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo i))) 2))) n

def ribbon (r : ℕ → Bool) (a q b lo : ℕ) : Bool :=
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 63))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 62))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 61))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 60))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 59))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 58))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 57))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 56))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 55))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 54))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 53))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 52))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 51))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 50))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 49))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 48))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 47))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 46))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 45))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 44))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 43))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 42))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 41))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 40))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 39))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 38))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 37))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 36))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 35))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 34))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 33))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 32))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 31))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 30))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 29))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 28))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 27))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 26))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 25))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 24))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 23))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 22))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 21))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 20))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 19))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 18))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 17))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 16))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 15))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 14))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 13))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 12))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 11))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 10))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 9))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 8))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 7))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 6))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 5))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 4))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 3))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 2))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 1))) 2)) &&
  (r (Nat.mul a (Nat.pow (Nat.add b (Nat.mul q (Nat.add lo 0))) 2)) &&
  true))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def channel64 (r : ℕ → Bool) (a q b lo n : ℕ) : Bool :=
  allBelow (fun i => ribbon r a q b (Nat.add lo (Nat.mul 64 i))) n

def inLane (a q mask b : ℕ) : Bool := hit (Nat.mul a (Nat.pow b 2)) q mask

def passage (r : ℕ → Bool) (a q mask lo n : ℕ) : Bool :=
  allBelow (fun i =>
    let b := Nat.add i 1
    cond (inLane a q mask b) (channel r a q b lo n) true) q

def passage64 (r : ℕ → Bool) (a q mask lo n : ℕ) : Bool :=
  allBelow (fun i =>
    let b := Nat.add i 1
    cond (inLane a q mask b) (channel64 r a q b lo n) true) q

def matchTest (r : ℕ → Bool) (q mask m : ℕ) : Bool :=
  cond (hit m q mask) (r m) true

def aterm (d t : ℕ) := Nat.mul d (Nat.pow t 3)

def filtered (r : ℕ → Bool) (d q mask t nt n : ℕ) : Bool :=
  allBelow (fun i => passage r (aterm d (Nat.add t i)) q mask 0 n) nt

def plain (r : ℕ → Bool) (d q mask t nt n : ℕ) : Bool :=
  allBelow (fun i => channel (matchTest r q mask) (aterm d (Nat.add t i)) 1 1 0 n) nt

def Span (r : ℕ → Bool) (a q mask lo hi : ℕ) : Prop :=
  ∀ x, lo*q < x → x ≤ hi*q → hit (a*x^2) q mask = true → r (a*x^2) = true

def Rows (r : ℕ → Bool) (d m q mask t t' : ℕ) : Prop :=
  ∀ u x, t ≤ u → u < t' → 0 < x → aterm d u*x^2 < m →
    hit (aterm d u*x^2) q mask = true → r (aterm d u*x^2) = true

def Sweep (r : ℕ → Bool) (d m q mask : ℕ) : Prop :=
  ∀ u x, 0 < u → 0 < x → d*u^3*x^2 < m →
    hit (d*u^3*x^2) q mask = true → r (d*u^3*x^2) = true

end Neighbours.Sieve

/-
Soundness of a block of square tests and of filtering by residue.
-/
namespace Neighbours.Sieve
open Check
variable {r : ℕ → Bool} {a d q mask b lo hi n m k i : ℕ}

lemma channel_ok (h : channel r a q b lo n = true) (hl : lo ≤ i) (hu : i < lo+n) :
    r (a*(b+q*i)^2) = true := by
  have hh := allBelow_ok h (show i-lo < n by omega)
  change r (a*(b+q*(lo+(i-lo)))^2) = true at hh
  rwa [Nat.add_sub_of_le hl] at hh

lemma ribbon_ok (h : ribbon r a q b lo = true) (hl : lo ≤ i) (hu : i < lo+64) :
    r (a*(b+q*i)^2) = true := by
  have hh : channel r a q b lo 64 = true := h
  exact channel_ok hh hl hu

lemma channel64_ok (h : channel64 r a q b lo n = true) (hl : lo ≤ i) (hu : i < lo+64*n) :
    r (a*(b+q*i)^2) = true := by
  have hh := allBelow_ok h (show (i-lo)/64 < n by omega)
  change ribbon r a q b (lo+64*((i-lo)/64)) = true at hh
  apply ribbon_ok hh <;> omega

lemma toSpan (hq : 0 < q)
    (h : ∀ j, j < q → inLane a q mask (j+1) = true →
      ∀ i, lo ≤ i → i < hi → r (a*((j+1)+q*i)^2) = true) :
    Span r a q mask lo hi := by
  intro x hl hu hm
  let j := (x-1) % q
  let i := (x-1)/q
  have hj : j < q := Nat.mod_lt _ hq
  have he : j+1+q*i = x := by
    unfold j i
    have := Nat.mod_add_div (x-1) q
    omega
  have hi₁ : lo ≤ i := (Nat.le_div_iff_mul_le hq).mpr (by omega)
  have hi₂ : i < hi := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
  have hz : inLane a q mask (j+1) = true := by
    have hx : (a*(j+1)^2) % q = (a*x^2) % q := by
      rw [← he,Nat.mul_mod,Nat.mul_mod a ((_+q*i)^2),Nat.pow_mod,Nat.pow_mod (_+q*i),
        Nat.add_mul_mod_self_left]
    change Nat.beq (Nat.land 1 (Nat.shiftRight mask ((a*(j+1)^2) % q))) 1 = true
    rw [hx]
    exact hm
  simpa only [he] using h j hj hz i hi₁ hi₂

lemma passage_ok (hq : 0 < q) (h : passage r a q mask lo n = true) :
    Span r a q mask lo (lo+n) := by
  apply toSpan hq
  intro j hj he i hl hu
  have hh := allBelow_ok h hj
  change cond (inLane a q mask (j+1)) (channel r a q (j+1) lo n) true = true at hh
  rw [he,Bool.cond_true] at hh
  exact channel_ok hh hl hu

lemma passage64_ok (hq : 0 < q) (h : passage64 r a q mask lo n = true) :
    Span r a q mask lo (lo+64*n) := by
  apply toSpan hq
  intro j hj he i hl hu
  have hh := allBelow_ok h hj
  change cond (inLane a q mask (j+1)) (channel64 r a q (j+1) lo n) true = true at hh
  rw [he,Bool.cond_true] at hh
  exact channel64_ok hh hl hu

lemma Span.join (hl : Span r a q mask lo m) (hh : Span r a q mask m hi) :
    Span r a q mask lo hi := by
  intro x hx hx' hv
  rcases le_or_gt x (m*q) with h|h
  · exact hl x hx h hv
  exact hh x h hx' hv

end Neighbours.Sieve

/-
A lower bound on the cube fixes a sufficient range of square tests.
-/
namespace Neighbours.Sieve
open Check
variable {r : ℕ → Bool} {a d q mask u t nt v b lo hi n m k i x : ℕ}

lemma aterm_le (d : ℕ) (ht : t ≤ u) : aterm d t ≤ aterm d u :=
  Nat.mul_le_mul_left d (Nat.pow_le_pow_left ht 3)

lemma end_ok (hs : m ≤ aterm d t*(n+1)^2) (ht : t ≤ u)
    (hx : aterm d u*x^2 < m) : x ≤ n := by
  by_contra! h
  exact (not_le.mpr hx) (hs.trans (Nat.mul_le_mul (aterm_le d ht)
    (Nat.pow_le_pow_left h 2)))

lemma row_ok (h : Span r (aterm d t) q mask 0 n) (hs : m ≤ aterm d t*(n*q+1)^2) :
    Rows r d m q mask t (t+1) := by
  intro u x hl hu hx hm he
  have : u=t := by omega
  subst u
  exact h x (by simpa) (end_ok hs hl hm) he

lemma filtered_ok (hq : 0 < q) (h : filtered r d q mask t nt n = true)
    (hs : m ≤ aterm d t*(n*q+1)^2) :
    Rows r d m q mask t (t+nt) := by
  intro u x hl hu hx hm he
  have hh := allBelow_ok h (show u-t < nt by omega)
  change passage r (aterm d (t+(u-t))) q mask 0 n = true at hh
  rw [Nat.add_sub_of_le hl] at hh
  have hp := passage_ok hq hh
  rw [zero_add] at hp
  exact hp x (by simpa) (end_ok hs hl hm) he

lemma plain_ok (h : plain r d q mask t nt n = true) (hs : m ≤ aterm d t*(n+1)^2) :
    Rows r d m q mask t (t+nt) := by
  intro u x hl hu hx hm he
  have hh := allBelow_ok h (show u-t < nt by omega)
  change channel (matchTest r q mask) (aterm d (t+(u-t))) 1 1 0 n = true at hh
  rw [Nat.add_sub_of_le hl] at hh
  have hu' := end_ok hs hl hm
  have h' := channel_ok hh (Nat.zero_le (x-1)) (by omega)
  rwa [one_mul,show 1+(x-1)=x by omega,matchTest,he,Bool.cond_true] at h'

lemma Rows.join (hl : Rows r d m q mask t u) (hh : Rows r d m q mask u v) :
    Rows r d m q mask t v := by
  intro w x hw hw'
  rcases lt_or_ge w u with h|h
  · exact hl _ _ hw h
  exact hh _ _ h hw'

lemma swept (h : Rows r d m q mask 1 t) (hs : m ≤ aterm d t) : Sweep r d m q mask := by
  intro u x hu hx hm ht
  have hl : u < t := by
    by_contra! hv
    have hw : aterm d u ≤ aterm d u*x^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hx)
    exact (not_le.mpr hm) (hs.trans ((aterm_le d hv).trans hw))
  exact h _ _ hu hl hx hm ht

end Neighbours.Sieve

/-
First remove a prime dividing exactly one of the neighbours
to exponent one. The full neighbour tests handle the survivors.
-/
namespace Neighbours.Sieve
open Check

def nearby (n : ℕ) : Bool :=
  Nat.ble n 1000 || trial (Nat.mul 36 (Nat.sub n 1)) || trial (Nat.mul 36 (Nat.add n 1))

def rapid (n : ℕ) : Bool :=
  let z := Nat.mul 36 (Nat.sub (Nat.mul n n) 1)
  let g := Nat.gcd z first
  cond (Nat.beq (Nat.mod z (Nat.mul g g)) 0) (nearby n) true

def evenMask : ℕ := 1427247692727058657730696592856260565733998608
def oddMask : ℕ := 680564733841876926926749214863569977344

end Neighbours.Sieve

/-
For lengths 19 to 28 the positions 11 through 16 are private
to any prime at least 17. Multiply each by the square of 30030
to allow arbitrary multiplicities of the small primes.
-/
namespace Neighbours.Sieve
open Check

def midTerm (v : ℕ) := trial (Nat.mul 901800900 v)

def midTest (n : ℕ) : Bool :=
  Nat.ble n 524288 || midTerm (Nat.sub n 1) || midTerm (Nat.add n 1) ||
    midTerm (Nat.sub n 2) || midTerm (Nat.add n 2) || midTerm (Nat.add n 3)

end Neighbours.Sieve

/-
A small certificate of arithmetic progressions within short intervals.
Each byte gives the last index and the common difference of a triple.
Its validity at width K also certifies every width down to that last
index plus one. The next byte treats the remaining shorter intervals.
-/
namespace Neighbours.Sieve
open Check

def far (k i p : ℕ) : Bool := Nat.ble (Nat.add i 1) p && Nat.ble k (Nat.add i p)

def freeAt (r k i p : ℕ) : Bool :=
  far k i p || !(Nat.beq (Nat.mod (Nat.add r i) p) 0)

def inner (r k i : ℕ) : Bool :=
  freeAt r k i 7 && freeAt r k i 11 && freeAt r k i 13 && far k i 17

def taggedAt (r i d : ℕ) : Bool :=
  let u := Nat.div (Nat.add r i) d
  Nat.beq (Nat.mod 60060 (Nat.mul d 154)) 0 &&
    cond (Nat.beq (Nat.mod u 2) 0) (hit u 154 evenMask) (hit u 154 oddMask)

def slot (r k j d : ℕ) : Bool :=
  let i := Nat.sub j d
  Nat.ble 1 d && Nat.beq (Nat.mod 12 d) 0 &&
    Nat.ble (Nat.mul 2 d) j && Nat.ble (Nat.add j 1) k &&
    Nat.beq (Nat.mod (Nat.add r i) d) 0 &&
    inner r k j && freeAt r k j 5 &&
    inner r k (Nat.sub i d) && freeAt r k (Nat.sub i d) 5 &&
    inner r k i && (freeAt r k i 5 || taggedAt r i d)

def ladder (r k w : ℕ) : ℕ → Bool
  | 0 => Nat.ble k 2
  | n+1 =>
    let j := Nat.land w 31
    let d := Nat.land (Nat.shiftRight w 5) 7
    Nat.ble k 2 || (slot r k j d && ladder r j (Nat.shiftRight w 8) n)

def checkSlots (l w n : ℕ) : Bool :=
  allBelow (fun i => ladder (Nat.add l i) 18 (Nat.shiftRight w (Nat.mul 32 i)) 4) n

def Progression (r k : ℕ) : Prop :=
  ∃ K j d, k ≤ K ∧ K ≤ 18 ∧ j < k ∧ slot r K j d = true

def ShortRange (l h : ℕ) : Prop :=
  ∀ r, l ≤ r → r < h → ∀ k, 3 ≤ k → k ≤ 18 → Progression r k

lemma ladder_ok {r k w n b : ℕ} (h : ladder r k w n = true) (hk : k ≤ 18)
    (hb : 3 ≤ b) (hl : b ≤ k) : Progression r b := by
  induction n generalizing k w with
  | zero =>
    have := Nat.le_of_ble_eq_true h
    omega
  | succ n ih =>
    simp only [ladder,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with he|⟨hs,hh⟩
    · have := Nat.le_of_ble_eq_true he
      omega
    rcases lt_or_ge (Nat.land w 31) b with he|he
    · exact ⟨_,_,_,hl,hk,he,hs⟩
    have hj : Nat.land w 31 < k := by
      simp only [slot,Bool.and_eq_true] at hs
      exact Nat.le_of_ble_eq_true hs.1.1.1.1.1.1.1.2
    exact ih hh (by omega) he

lemma slots_ok {l n : ℕ} (w : ℕ) (h : checkSlots l w n = true) : ShortRange l (l+n) := by
  intro r hl hr k hk hk'
  have hh := allBelow_ok h (show r-l < n by omega)
  change ladder (l+(r-l)) 18 _ 4 = true at hh
  rw [Nat.add_sub_of_le hl] at hh
  exact ladder_ok hh le_rfl hk hk'

lemma ShortRange.join {l m n : ℕ} (h : ShortRange l m) (g : ShortRange m n) :
    ShortRange l n := by
  intro r hl hr
  rcases lt_or_ge r m with h'|h'
  · exact h r hl h'
  exact g r h' hr

end Neighbours.Sieve

/-
Direct test on consecutive products for small starting points.
-/
namespace Neighbours.Sieve
open Check

def sequence (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => Nat.mul (sequence a k) (Nat.add a k)

def allLengths (a : ℕ) : Bool :=
  allBelow (fun i => trial (sequence a (Nat.add i 3))) 16

def direct (a n : ℕ) : Bool := allBelow (fun i => allLengths (Nat.add a i)) n

def Direct (l h : ℕ) : Prop := ∀ a, l ≤ a → a < h → allLengths a = true

lemma direct_ok {a n : ℕ} (h : direct a n = true) : Direct a (a+n) := by
  intro b hb hb'
  have hh := allBelow_ok h (show b-a < n by omega)
  change allLengths (a+(b-a)) = true at hh
  rwa [Nat.add_sub_of_le hb] at hh

lemma Direct.join {a b c : ℕ} (hl : Direct a b) (hh : Direct b c) : Direct a c := by
  intro i hi hi'
  rcases lt_or_ge i b with h|h
  · exact hl i hi h
  exact hh i h hi'

end Neighbours.Sieve

/-
Kernel checks up to 12000.
-/
namespace Neighbours.Sieve

lemma direct1 : Direct 1 251 := direct_ok (n:=250) (by decide +kernel)
lemma direct251 : Direct 251 501 := direct_ok (n:=250) (by decide +kernel)
lemma direct501 : Direct 501 751 := direct_ok (n:=250) (by decide +kernel)
lemma direct751 : Direct 751 1001 := direct_ok (n:=250) (by decide +kernel)
lemma direct1001 : Direct 1001 1251 := direct_ok (n:=250) (by decide +kernel)
lemma direct1251 : Direct 1251 1501 := direct_ok (n:=250) (by decide +kernel)
lemma direct1501 : Direct 1501 1751 := direct_ok (n:=250) (by decide +kernel)
lemma direct1751 : Direct 1751 2001 := direct_ok (n:=250) (by decide +kernel)
lemma direct2001 : Direct 2001 2251 := direct_ok (n:=250) (by decide +kernel)
lemma direct2251 : Direct 2251 2501 := direct_ok (n:=250) (by decide +kernel)
lemma direct2501 : Direct 2501 2751 := direct_ok (n:=250) (by decide +kernel)
lemma direct2751 : Direct 2751 3001 := direct_ok (n:=250) (by decide +kernel)
lemma direct3001 : Direct 3001 3251 := direct_ok (n:=250) (by decide +kernel)
lemma direct3251 : Direct 3251 3501 := direct_ok (n:=250) (by decide +kernel)
lemma direct3501 : Direct 3501 3751 := direct_ok (n:=250) (by decide +kernel)
lemma direct3751 : Direct 3751 4001 := direct_ok (n:=250) (by decide +kernel)
lemma direct4001 : Direct 4001 4251 := direct_ok (n:=250) (by decide +kernel)
lemma direct4251 : Direct 4251 4501 := direct_ok (n:=250) (by decide +kernel)
lemma direct4501 : Direct 4501 4751 := direct_ok (n:=250) (by decide +kernel)
lemma direct4751 : Direct 4751 5001 := direct_ok (n:=250) (by decide +kernel)
lemma direct5001 : Direct 5001 5251 := direct_ok (n:=250) (by decide +kernel)
lemma direct5251 : Direct 5251 5501 := direct_ok (n:=250) (by decide +kernel)
lemma direct5501 : Direct 5501 5751 := direct_ok (n:=250) (by decide +kernel)
lemma direct5751 : Direct 5751 6001 := direct_ok (n:=250) (by decide +kernel)
lemma direct6001 : Direct 6001 6251 := direct_ok (n:=250) (by decide +kernel)
lemma direct6251 : Direct 6251 6501 := direct_ok (n:=250) (by decide +kernel)
lemma direct6501 : Direct 6501 6751 := direct_ok (n:=250) (by decide +kernel)
lemma direct6751 : Direct 6751 7001 := direct_ok (n:=250) (by decide +kernel)
lemma direct7001 : Direct 7001 7251 := direct_ok (n:=250) (by decide +kernel)
lemma direct7251 : Direct 7251 7501 := direct_ok (n:=250) (by decide +kernel)
lemma direct7501 : Direct 7501 7751 := direct_ok (n:=250) (by decide +kernel)
lemma direct7751 : Direct 7751 8001 := direct_ok (n:=250) (by decide +kernel)
lemma direct8001 : Direct 8001 8251 := direct_ok (n:=250) (by decide +kernel)
lemma direct8251 : Direct 8251 8501 := direct_ok (n:=250) (by decide +kernel)
lemma direct8501 : Direct 8501 8751 := direct_ok (n:=250) (by decide +kernel)
lemma direct8751 : Direct 8751 9001 := direct_ok (n:=250) (by decide +kernel)
lemma direct9001 : Direct 9001 9251 := direct_ok (n:=250) (by decide +kernel)
lemma direct9251 : Direct 9251 9501 := direct_ok (n:=250) (by decide +kernel)
lemma direct9501 : Direct 9501 9751 := direct_ok (n:=250) (by decide +kernel)
lemma direct9751 : Direct 9751 10001 := direct_ok (n:=250) (by decide +kernel)
lemma direct10001 : Direct 10001 10251 := direct_ok (n:=250) (by decide +kernel)
lemma direct10251 : Direct 10251 10501 := direct_ok (n:=250) (by decide +kernel)
lemma direct10501 : Direct 10501 10751 := direct_ok (n:=250) (by decide +kernel)
lemma direct10751 : Direct 10751 11001 := direct_ok (n:=250) (by decide +kernel)
lemma direct11001 : Direct 11001 11251 := direct_ok (n:=250) (by decide +kernel)
lemma direct11251 : Direct 11251 11501 := direct_ok (n:=250) (by decide +kernel)
lemma direct11501 : Direct 11501 11751 := direct_ok (n:=250) (by decide +kernel)
lemma direct11751 : Direct 11751 12001 := direct_ok (n:=250) (by decide +kernel)

lemma directAll : Direct 1 12001 :=
  (Direct.join (Direct.join (Direct.join (Direct.join (Direct.join direct1 (Direct.join direct251 direct501)) (Direct.join direct751 (Direct.join direct1001 direct1251))) (Direct.join (Direct.join direct1501 (Direct.join direct1751 direct2001)) (Direct.join direct2251 (Direct.join direct2501 direct2751)))) (Direct.join (Direct.join (Direct.join direct3001 (Direct.join direct3251 direct3501)) (Direct.join direct3751 (Direct.join direct4001 direct4251))) (Direct.join (Direct.join direct4501 (Direct.join direct4751 direct5001)) (Direct.join direct5251 (Direct.join direct5501 direct5751))))) (Direct.join (Direct.join (Direct.join (Direct.join direct6001 (Direct.join direct6251 direct6501)) (Direct.join direct6751 (Direct.join direct7001 direct7251))) (Direct.join (Direct.join direct7501 (Direct.join direct7751 direct8001)) (Direct.join direct8251 (Direct.join direct8501 direct8751)))) (Direct.join (Direct.join (Direct.join direct9001 (Direct.join direct9251 direct9501)) (Direct.join direct9751 (Direct.join direct10001 direct10251))) (Direct.join (Direct.join direct10501 (Direct.join direct10751 direct11001)) (Direct.join direct11251 (Direct.join direct11501 direct11751))))))

end Neighbours.Sieve
