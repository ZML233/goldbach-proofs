import Conjectures.Oeis.A160324Goal1.Foundation

-- SPDX-License-Identifier: Apache-2.0

section
/-! The finite sieve starts with a mixed-radix system. Each digit
represents one of the permitted residues at a prime. -/

namespace Polygonal456.Wheel
open Wire

def clear (n : ℕ) (ps : List ℕ) := ∀ p ∈ ps, Sieve.NoSplit (6*n+1) p

def strike (p t : ℕ) :=
  let a := ((p*p+12*p-(t*t+2))*((1+(12-p % 12)*p)/12)) % p
  if (t*t+2*(6*a+1)) % p == 0 && (6*a+1) % p != 0 then 1 <<< a else 0

def ban (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => strike p t ||| ban p t

def allowed (p : ℕ) := low p ^^^ ban p p

variable {n p r t i j x y : ℕ}

lemma strike_out (hs : Sieve.NoSplit (6*n+1) p) : ¬ hit (strike p t) (n % p) := by
  intro h
  unfold strike at h
  dsimp only at h
  split at h
  · rename_i ha
    simp only [hit,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq] at h
    simp only [h,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ha
    have he : 6*(n % p)+1 ≡ 6*n+1 [MOD p] :=
      ((show n % p ≡ n [MOD p] from Nat.mod_mod n p).mul_left 6).add_right 1
    have hd := ((he.mul_left 2).add_left (t*t)).symm.trans
      (show t*t+2*(6*(n % p)+1) ≡ 0 [MOD p] by simpa [Nat.ModEq] using ha.1)
    have hk : Polygonal456.Frame.picked (6*n+1) p := by
      refine ⟨(t:ℤ),?_⟩
      rw [sq]
      exact_mod_cast Nat.modEq_zero_iff_dvd.mp hd
    have hm := he.trans (Nat.modEq_zero_iff_dvd.mpr (hs hk))
    exact ha.2 (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp hm))
  · simp [hit] at h

lemma allowed_in (hs : Sieve.NoSplit (6*n+1) p) (hp : 0 < p) :
    hit (allowed p) (n % p) := by
  have h (k : ℕ) : ¬hit (ban p k) (n % p) := by
    induction k with
    | zero => simp [hit,ban]
    | succ k ih =>
      rw [ban,or_iff]
      exact not_or.mpr ⟨strike_out hs,ih⟩
  have hh := h p
  unfold hit at hh
  have ht := low_iff.mpr (Nat.mod_lt n hp)
  rw [hit,allowed,Nat.testBit_xor,show (low p).testBit (n % p) = true from ht,
    Bool.eq_false_iff.mpr hh]
  rfl

structure Axis where
  prime : ℕ
  vals : List ℕ

abbrev Basis := List Axis

def primes (b : Basis) := b.map Axis.prime

def scale : Basis → ℕ
  | [] => 1
  | a::b => a.prime*scale b

def width : Basis → ℕ
  | [] => 1
  | a::b => width b*a.vals.length

def raw : Basis → ℕ → ℕ
  | [],_ => 0
  | a::b,k => a.vals.getD (k / width b) 0 + raw b (k % width b)

def multiple (p : ℕ) (b : Basis) :=
  b.all fun a => a.vals.all fun v => v % p == 0

def valid : Basis → Bool
  | [] => true
  | a::b => valid b && 0 < a.prime && Nat.gcd a.prime (scale b) == 1 &&
    multiple a.prime b && (a.vals.all fun v => v % scale b == 0) &&
    (List.range a.prime).all fun r =>
      !(allowed a.prime).testBit r || a.vals.any fun v => v % a.prime == r

variable {a : Axis} {b c : Basis}

lemma slot (hi : i < width b) (hj : j < a.vals.length) :
    width b*j+i < width (a::b) := by
  rw [width]
  exact lt_of_lt_of_le (by simpa [Nat.mul_succ] using Nat.add_lt_add_left hi (width b*j) :
    width b*j+i < width b*(j+1)) (Nat.mul_le_mul_left _ hj)

lemma place (hi : i < width b) (hj : j < a.vals.length) :
    raw (a::b) (width b*j+i) = a.vals[j]+raw b i := by
  rw [raw,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hi,add_zero,
    List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]
  rfl

lemma split_index (h : i < width (a::b)) :
    ∃ j k, k < width b ∧ j < a.vals.length ∧ i = width b*j+k := by
  rw [width] at h
  have hw : 0 < width b := Nat.pos_of_mul_pos_right (by omega : 0 < width b*a.vals.length)
  exact ⟨_,_,Nat.mod_lt i hw,(Nat.div_lt_iff_lt_mul hw).mpr (by rwa [mul_comm]),(Nat.div_add_mod ..).symm⟩

lemma multiple_raw (hm : multiple p b = true) (hi : i < width b) : p ∣ raw b i := by
  induction b generalizing i with
  | nil => simp [raw]
  | cons a b ih =>
    obtain ⟨j,k,hk,hj,rfl⟩ := split_index hi
    simp only [multiple,List.all_cons,Bool.and_eq_true] at hm
    rw [place hk hj]
    exact dvd_add (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp
      (List.all_eq_true.mp hm.1 _ (List.getElem_mem hj)))) (ih hm.2 hk)

lemma select (hv : valid b = true) (hs : clear n (primes b)) :
    ∃ i < width b, raw b i ≡ n [MOD scale b] := by
  induction b with
  | nil => exact ⟨0,by decide,by simp [Nat.ModEq,scale,Nat.mod_one]⟩
  | cons a b ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hv
    obtain ⟨⟨⟨⟨⟨ht,hp⟩,hc⟩,hm⟩,hd⟩,ha⟩ := hv
    obtain ⟨i,hi,he⟩ := ih ht (fun p h => hs p (List.mem_cons_of_mem _ h))
    have hj := List.all_eq_true.mp ha _ (List.mem_range.mpr (Nat.mod_lt n hp))
    have hf := allowed_in (hs _ List.mem_cons_self) hp
    rw [show (allowed a.prime).testBit (n % a.prime) = true from hf] at hj
    simp only [Bool.not_true,Bool.false_or,List.any_eq_true,beq_iff_eq] at hj
    obtain ⟨x,hx,hv⟩ := hj
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    refine ⟨_,slot (a:=a) hi hj,?_⟩
    rw [place hi hj,scale,← Nat.modEq_and_modEq_iff_modEq_mul (show a.prime.Coprime (scale b) from hc)]
    have hh := Nat.modEq_zero_iff_dvd.mpr (multiple_raw hm hi)
    have hl := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero
      (beq_iff_eq.mp (List.all_eq_true.mp hd _ (List.getElem_mem hj))))
    exact ⟨by simpa using (show a.vals[j] ≡ n [MOD a.prime] from hv).add hh,
      by simpa using hl.add he⟩

def linked (b c : Basis) :=
  valid b && valid c && multiple (scale b) c && multiple (scale c) b &&
    Nat.gcd (scale b) (scale c) == 1

lemma coordinates (h : linked b c = true) (hs : clear n (primes b ++ primes c)) :
    ∃ i < width b, ∃ j < width c, raw b i + raw c j ≡ n [MOD scale b*scale c] := by
  simp only [linked,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hb,hc⟩,hm⟩,hl⟩,hg⟩ := h
  obtain ⟨i,hi,he⟩ := select hb (fun p hp => hs p (List.mem_append_left _ hp))
  obtain ⟨j,hj,hf⟩ := select hc (fun p hp => hs p (List.mem_append_right _ hp))
  refine ⟨i,hi,j,hj,(Nat.modEq_and_modEq_iff_modEq_mul (show (scale b).Coprime (scale c) from hg)).mp ?_⟩
  exact ⟨by simpa using he.add (Nat.modEq_zero_iff_dvd.mpr (multiple_raw hm hj)),
    by simpa using (Nat.modEq_zero_iff_dvd.mpr (multiple_raw hl hi)).add hf⟩

end Polygonal456.Wheel
end

section
/-! Changing the stride of an array of bit sets. At stage k the
displacement has been applied for the first k bits of each index.
The masks selecting each next bit pass through the same stages. -/

namespace Polygonal456.Wire

def place (n k i : ℕ) := i+(n-1)*(i % 2^k)
def flag (d m k b : ℕ) :=
  let w := d*2^k
  rep (w*2) (m/2^(k+1)+1) (low w <<< (w*b))

def spread (d m n : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x =>
    let f := spread d m n k
    let y := f x
    (y &&& f (flag d m k 0)) ||| ((y &&& f (flag d m k 1)) <<< (d*(n-1)*2^k))

def gather (d m n : ℕ) : ℕ → ℕ → ℕ
  | 0,x => x
  | k+1,x =>
    let f := spread d m n k
    let y := (x &&& f (flag d m k 0)) ||| ((x >>> (d*(n-1)*2^k)) &&& f (flag d m k 1))
    gather d m n k y

def up (d m n x : ℕ) := spread d m n (m.log2+1) x
def down (d m n x : ℕ) := gather d m n (m.log2+1) x

variable {d m n k i j x : ℕ}

lemma pos_split (n k i : ℕ) :
    place n (k+1) i = place n k i+(n-1)*2^k*(i/2^k % 2) := by
  rw [place,place,pow_succ,Nat.mod_mul];ring

lemma index_split (i k : ℕ) :
    i = (2^k*2)*(i/2^(k+1))+2^k*(i/2^k % 2)+i % 2^k := by
  have h := Nat.mod_add_div i (2^(k+1))
  rw [pow_succ] at h ⊢;rw [Nat.mod_mul] at h
  omega

lemma flag_get (hi : i < m) (hj : j < d) (k : ℕ) :
    hit (flag d m k (i/2^k % 2)) (d*i+j) := by
  have hl : d*(i % 2^k)+j < d*2^k :=
    (Nat.add_lt_add_left hj _).trans_le (by
      rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ (Nat.mod_lt i (Nat.two_pow_pos k)))
  have ht := (low_iff.mpr hl).shift (d*2^k*(i/2^k % 2))
  have hr : i/2^(k+1) < m/2^(k+1)+1 :=
    Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
  convert ht.rep (d*2^k*2) hr using 1
  · rfl
  calc
    _ = d*((2^k*2)*(i/2^(k+1))+2^k*(i/2^k % 2)+i % 2^k)+j := by rw [← index_split]
    _ = _ := by ring

lemma spread_get (hi : i < m) (hj : j < d) (n k : ℕ) (hx : hit x (d*i+j)) :
    hit (spread d m n k x) (d*place n k i+j) := by
  induction k generalizing x with
  | zero => simpa [place,spread,Nat.mod_one] using hx
  | succ k ih =>
    have h := (ih hx).and (ih (flag_get hi hj k))
    rw [spread,pos_split]
    rcases Nat.mod_two_eq_zero_or_one (i/2^k) with ha|ha
    · rw [ha] at h ⊢
      rw [mul_zero,add_zero]
      exact h.left _
    · rw [ha] at h ⊢
      exact (h.lshift (by ring)).right _

lemma gather_get (hi : i < m) (hj : j < d) (hx : hit x (d*place n k i+j)) :
    hit (gather d m n k x) (d*i+j) := by
  induction k generalizing x with
  | zero => simpa [place,gather,Nat.mod_one] using hx
  | succ k ih =>
    have h := spread_get hi hj n k (flag_get hi hj k)
    rw [gather]
    apply ih
    rw [pos_split] at hx
    rcases Nat.mod_two_eq_zero_or_one (i/2^k) with ha|ha
    · rw [ha] at h hx
      rw [mul_zero,add_zero] at hx
      exact (hx.and h).left _
    · rw [ha] at h hx
      exact ((hx.rshift (by ring)).and h).right _

lemma place_final (hi : i < m) (hn : 0 < n) : place n (m.log2+1) i = n*i := by
  rw [place,Nat.mod_eq_of_lt (hi.trans Nat.lt_log2_self),Nat.sub_mul,one_mul,
    Nat.add_sub_of_le (Nat.le_mul_of_pos_left i hn)]

lemma hit.up (hx : hit x (d*i+j)) (hi : i < m) (hj : j < d) (hn : 0 < n) :
    hit (Wire.up d m n x) (d*(n*i)+j) := by
  rw [← place_final hi hn];exact spread_get hi hj _ _ hx

lemma hit.down (hx : hit x (d*(n*i)+j)) (hi : i < m) (hj : j < d) (hn : 0 < n) :
    hit (Wire.down d m n x) (d*i+j) := by
  rw [← place_final hi hn] at hx;exact gather_get hi hj hx

end Polygonal456.Wire
end

section
/-! Evaluation of signed polynomials at powers of two. Bounds on
coefficients are needed only when taking the digits of the result. -/

namespace Polygonal456.Radix
open Wire Finset

def val (d n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ i ∈ range n, f i * 2^(d*i)
def good (d n : ℕ) (f : ℕ → ℤ) := ∀ i, i < n → 0 ≤ f i ∧ f i < 2^d
def ones (d n : ℕ) := low (d*n) / low d

variable {d n k i j : ℕ} {f g : ℕ → ℤ}

lemma zero (d : ℕ) (f : ℕ → ℤ) : val d 0 f = 0 := by simp [val]
lemma succ (d n : ℕ) (f : ℕ → ℤ) :
    val d (n+1) f = val d n f + f n * 2^(d*n) := sum_range_succ ..
lemma plus (d n : ℕ) (f g : ℕ → ℤ) :
    val d n f + val d n g = val d n fun i => f i+g i := by
  simp only [val,add_mul,sum_add_distrib]
lemma minus (d n : ℕ) (f g : ℕ → ℤ) :
    val d n f - val d n g = val d n fun i => f i-g i := by
  simp only [val,sub_mul,sum_sub_distrib]
lemma mul (d n : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    a * val d n f = val d n fun i => a*f i := by
  simp only [val,mul_sum,mul_assoc]
lemma eqv (h : ∀ i, i < n → f i = g i) : val d n f = val d n g :=
  sum_congr rfl fun i hi => congrArg (· * 2^(d*i)) (h _ (mem_range.mp hi))

lemma cut (d n m : ℕ) (f : ℕ → ℤ) :
    val d (n+m) f = val d n f + val d m (fun i => f (n+i)) * 2^(d*n) := by
  unfold val
  rw [sum_range_add,sum_mul]
  simp only [mul_add,pow_add]
  congr 1
  apply sum_congr rfl
  intros;ring

lemma blocks (d m n : ℕ) (f : ℕ → ℤ) :
    val (d*m) n (fun i => val d m (fun j => f (m*i+j))) = val d (m*n) f := by
  induction n with
  | zero => simp [zero]
  | succ n ih => rw [succ,ih,Nat.mul_succ,cut d (m*n),mul_assoc]

lemma repunit (hd : 0 < d) (n : ℕ) : (ones d n:ℤ) = val d n (fun _ => 1) := by
  have hh : (val d n (fun _ => 1)) * (2^d-1) = 2^(d*n)-1 := by
    induction n with
    | zero => simp [zero]
    | succ n ih =>
      rw [succ,add_mul,ih,Nat.mul_succ,pow_add];ring
  have hn : 0 < (2:ℤ)^d-1 := sub_pos.mpr (one_lt_pow₀ (by decide) hd.ne')
  unfold ones low
  rw [Nat.one_shiftLeft,Nat.one_shiftLeft,Int.natCast_ediv,
    Nat.cast_sub (Nat.two_pow_pos _),Nat.cast_sub (Nat.two_pow_pos _)]
  push_cast
  rw [← hh,Int.mul_ediv_cancel _ hn.ne']

lemma good.mono (h : good d n f) (hk : k ≤ n) : good d k f :=
  fun i hi => h i (hi.trans_le hk)

lemma bounds (h : good d n f) : 0 ≤ val d n f ∧ val d n f < 2^(d*n) := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    have h' := ih (h.mono (by omega))
    have hl := h n (by omega)
    rw [succ,Nat.mul_succ,pow_add]
    refine ⟨add_nonneg h'.1 (mul_nonneg hl.1 (by positivity)),?_⟩
    have := mul_le_mul_of_nonneg_right (show f n+1 ≤ 2^d by omega)
      (show (0:ℤ) ≤ 2^(d*n) by positivity)
    linarith only [this,h'.2]

lemma digit (h : good d n f) (hi : i < n) :
    (val d n f).toNat / 2^(d*i) % 2^d = (f i).toNat := by
  let r := n-(i+1)
  let u := val d r (fun j => f (i+1+j))
  have hu : 0 ≤ u := (bounds (d:=d) (n:=r) (f:=fun j => f (i+1+j))
    (fun j hj => h _ (by unfold r at hj;omega))).1
  have hl := bounds (h.mono hi.le)
  have hm := h i hi
  have he : (val d n f).toNat =
      (val d i f).toNat + 2^(d*i)*((f i).toNat+2^d*u.toNat) := by
    apply Int.ofNat_inj.mp
    simp only [Int.toNat_of_nonneg (bounds h).1,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,
      Int.toNat_of_nonneg hu,Int.toNat_of_nonneg hl.1,Int.toNat_of_nonneg hm.1]
    have hh := cut d (i+1) r f
    rw [show i+1+r=n by unfold r;omega,succ,Nat.mul_succ,pow_add] at hh
    rw [hh];unfold u;push_cast;ring
  have lt : (val d i f).toNat < 2^(d*i) := by
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg hl.1];exact_mod_cast hl.2
  have lt' : (f i).toNat < 2^d := by
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg hm.1];exact_mod_cast hm.2
  rw [he,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt lt,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt']

lemma bit (h : good d n f) (hi : i < n) (hj : j < d) :
    ((val d n f).toNat).testBit (d*i+j) = (f i).toNat.testBit j := by
  rw [← digit h hi,Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
    ← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight]

lemma high (h : good (d+1) n f) (hi : i < n) (hl : 2^d ≤ f i) :
    hit (val (d+1) n f).toNat ((d+1)*i+d) := by
  rw [hit,bit h hi (by omega),Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  have eq : (f i).toNat / 2^d = 1 := by
    have h' := (h i hi).2
    rw [pow_succ] at h'
    apply Nat.div_eq_of_lt_le
    · rw [one_mul]
      apply Int.ofNat_le.mp
      rw [Int.toNat_of_nonneg (h i hi).1];exact_mod_cast hl
    · apply Int.ofNat_lt.mp
      rw [Int.toNat_of_nonneg (h i hi).1,mul_comm];exact_mod_cast h'
  rw [eq]

end Polygonal456.Radix
end

section
/-! Add all the digit sums in parallel. The comparison bits in the
resulting array specify the carry when we choose a representative of
each residue class in an interval of length P. -/

namespace Polygonal456.Wheel
open Wire Radix

def roof : Basis → ℕ
  | [] => 0
  | a::b => a.vals.foldr max 0 + roof b

def appendAt (w : ℕ) (g : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => g x + (appendAt w g xs <<< w)

def array : Basis → ℕ
  | [] => 0
  | a::b => appendAt (53*width b) (fun x => x*ones 53 (width b)+array b) a.vals

def mark (b : Basis) (L v : ℕ) :=
  array b + (2^52+L-v)*ones 53 (width b)

def carries (b : Basis) (P L j : ℕ) :=
  down 1 (width b) 53 ((mark b L (j*P) ^^^ mark b L ((j+1)*P)) >>> 52)

variable {b : Basis} {x y i j P L v w : ℕ} {xs : List ℕ}

lemma le_max (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma raw_le (hi : i < width b) : raw b i ≤ roof b := by
  induction b generalizing i with
  | nil => simp [raw]
  | cons a b ih =>
    obtain ⟨j,k,hk,hj,rfl⟩ := split_index hi
    rw [place hk hj,roof]
    exact Nat.add_le_add (le_max (List.getElem_mem hj)) (ih hk)

lemma append_eq (g : ℕ → ℕ) (w : ℕ) (xs : List ℕ) :
    (appendAt w g xs:ℤ) = val w xs.length (fun i => g (xs.getD i 0)) := by
  induction xs with
  | nil => simp [appendAt,zero]
  | cons x xs ih =>
    rw [appendAt,Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,ih,List.length_cons]
    rw [Nat.cast_pow,Nat.cast_ofNat]
    conv_rhs =>
      rw [Nat.add_comm xs.length 1,cut,show 1=Nat.succ 0 from rfl,succ,zero]
    simp only [Nat.succ_eq_add_one,mul_zero,mul_one,pow_zero,zero_add,Nat.one_add, List.getD_eq_getElem?_getD,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]

lemma array_eq (b : Basis) : (array b:ℤ) = val 53 (width b) (fun i => raw b i) := by
  induction b with
  | nil => simp [array,width,succ,zero,raw]
  | cons a b ih =>
    rw [array,append_eq,width,← blocks]
    refine eqv fun i hi => ?_
    rw [Nat.cast_add,Nat.cast_mul,ih,repunit (by decide),mul,plus]
    refine eqv fun j hj => ?_
    rw [place hj hi,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some,
      mul_one,Nat.cast_add]

lemma mark_eq (b : Basis) (L v : ℕ) :
    (mark b L v:ℤ) = val 53 (width b) (fun i => ((raw b i + (2^52+L-v):ℕ):ℤ)) := by
  rw [mark,Nat.cast_add,Nat.cast_mul,array_eq,repunit (by decide),mul,plus]
  exact eqv fun _ _ => by rw [mul_one,Nat.cast_add]

lemma mark_bit (hs : roof b + L < 2^52) (hv : v ≤ 2^52)
    (hi : i < width b) :
    (mark b L v).testBit (53*i+52) = decide (v ≤ raw b i + L) := by
  have h : good 53 (width b) (fun k => ((raw b k + (2^52+L-v):ℕ):ℤ)) := by
    intro k hk
    have := raw_le hk
    constructor <;> norm_num <;> omega
  have he := bit h hi (by decide : 52 < 53)
  rw [← mark_eq,Int.toNat_natCast,Int.toNat_natCast] at he
  rw [he,Nat.testBit_eq_decide_div_mod_eq]
  have := raw_le hi
  norm_num
  omega

lemma carries_get (hs : roof b + L < 2^52) (hv : (j+1)*P ≤ 2^52)
    (hi : i < width b) (hl : j*P ≤ raw b i + L) (hh : raw b i + L < (j+1)*P) :
    hit (carries b P L j) i := by
  have h₁ := mark_bit hs ((Nat.mul_le_mul_right P (Nat.le_succ j)).trans hv) hi
  have h₂ := mark_bit hs hv hi
  have hx : hit ((mark b L (j*P) ^^^ mark b L ((j+1)*P)) >>> 52) (1*(53*i)+0) := by
    rw [right_iff,one_mul,add_zero,add_comm 52,hit,Nat.testBit_xor,h₁,h₂,
      decide_eq_true hl,decide_eq_false hh.not_ge]
    rfl
  simpa only [carries,one_mul,add_zero] using hx.down hi (by decide : 0 < 1) (by decide : 0 < 53)

end Polygonal456.Wheel
end

section
/-! Assemble one bit per inner coordinate. The offsets at each stage
are taken modulo the prime so that equal subarrays can be shared. -/

namespace Polygonal456.Wheel
open Wire

def cache (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k+1 => f (k+1)

def join (w : ℕ) (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => Nat.lor (f x) (Nat.shiftLeft (join w f xs) w)

def build (p : ℕ) : Basis → ℕ → ℕ
  | [],r => Nat.land (Nat.shiftRight (allowed p) r) 1
  | a::b,r => join (width b) (fun x => cache (build p b) (Nat.mod (Nat.add r x) p)) a.vals

def offset (P k p : ℕ) :=
  Nat.mod (Nat.mul (Nat.mul k P) (Nat.sub p 1)) p

def patches (b : Basis) (P L p r : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => Nat.lor
    (Nat.land (carries b P L k)
      (cache (build p b) (Nat.mod (Nat.add r (offset P k p)) p)))
    (patches b P L p r k)

def sieve (b : Basis) (P L m p : ℕ) : ℕ → ℕ → ℕ
  | 0,x => Nat.land (patches b P L p 0 m) x
  | r+1,x => Nat.land (patches b P L p (r+1) m) x

def row (b : Basis) (P L m z : ℕ) : List ℕ → ℕ
  | [] => low (width b)
  | p::ps => sieve b P L m p (Nat.mod z p) (row b P L m z ps)

variable {b : Basis} {i j k n r p m P L z : ℕ} {xs : List ℕ} {ps : List ℕ}

lemma cache_eq (f : ℕ → ℕ) (k : ℕ) : cache f k = f k := by cases k <;> rfl

lemma join_get {f : ℕ → ℕ} (hj : j < xs.length) (h : hit (f xs[j]) i) (w : ℕ) :
    hit (join w f xs) (w*j+i) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    change hit (f (x::xs)[j]) i at h
    rw [join]
    cases j with
    | zero => rw [mul_zero,zero_add];exact h.left (join w f xs <<< w)
    | succ j =>
      have ht := ih (j:=j) (by simpa using hj) (by simpa using h)
      rw [Nat.mul_succ,Nat.add_comm (w*j),Nat.add_assoc]
      exact (ht.shift w).right _

lemma build_get (hs : Sieve.NoSplit (6*n+1) p) (hp : 0 < p)
    (hi : i < width b) (hr : r < p) (he : r + raw b i ≡ n [MOD p]) : hit (build p b r) i := by
  induction b generalizing r i with
  | nil =>
    have h : r = n % p := by simpa only [raw,add_zero,Nat.ModEq,Nat.mod_eq_of_lt hr] using he
    have h0 : i=0 := by rw [width] at hi;omega
    subst i
    rw [build]
    refine and_iff.mpr ⟨right_iff.mpr ?_,by unfold hit;decide⟩
    rw [h,add_zero]
    exact allowed_in hs hp
  | cons a b ih =>
    obtain ⟨j,k,hk,hj,rfl⟩ := split_index hi
    rw [place hk hj,← Nat.add_assoc] at he
    rw [build]
    apply join_get hj
    rw [cache_eq]
    exact ih hk (Nat.mod_lt _ hp)
      (((show (r+a.vals[j]) % p ≡ r+a.vals[j] [MOD p] from Nat.mod_mod ..).add_right _).trans he)

lemma patches_get (hs : Sieve.NoSplit (6*n+1) p) (hp : 0 < p)
    (hb : roof b + L < 2^52) (hm : m*P ≤ 2^52) (hk : k < m)
    (hi : i < width b) (hl : k*P ≤ raw b i + L) (hh : raw b i + L < (k+1)*P)
    (he : raw b i + z = n + k*P) :
    hit (patches b P L p (z % p) m) i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [patches]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with h|rfl
    · exact (ih ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hm) h).right _
    refine (and_iff.mpr ⟨carries_get hb hm hi hl hh,?_⟩).left _
    rw [cache_eq]
    apply build_get hs hp hi (Nat.mod_lt _ hp)
    change (z % p+((k*P)*(p-1)) % p) % p + raw b i ≡ n [MOD p]
    have hx : (z % p+((k*P)*(p-1)) % p) % p ≡ z+(k*P)*(p-1) [MOD p] := by
      rw [← Nat.add_mod]
      exact Nat.mod_mod ..
    apply (hx.add_right _).trans
    rw [show z+k*P*(p-1)+raw b i = n+k*P*p by
      rw [Nat.mul_sub,Nat.mul_one];have := Nat.mul_le_mul_left (k*P) hp;omega]
    simp [Nat.ModEq]

lemma sieve_get (b : Basis) (P L m p r x : ℕ) :
    sieve b P L m p r x = patches b P L p r m &&& x := by cases r <;> rfl

lemma row_get (hs : clear n ps) (hp : ∀ p ∈ ps, 0 < p)
    (hb : roof b + L < 2^52) (hm : m*P ≤ 2^52) (hk : k < m)
    (hi : i < width b) (hl : k*P ≤ raw b i + L) (hh : raw b i + L < (k+1)*P)
    (he : raw b i + z = n + k*P) :
    hit (row b P L m z ps) i := by
  induction ps with
  | nil => rw [row];exact low_iff.mpr hi
  | cons p ps ih =>
    rw [row,sieve_get]
    exact (patches_get (hs p List.mem_cons_self) (hp p List.mem_cons_self)
      hb hm hk hi hl hh he).and (ih (fun q h => hs q (List.mem_cons_of_mem _ h))
        (fun q h => hp q (List.mem_cons_of_mem _ h)))

end Polygonal456.Wheel
end

section
/-! Decoding witnesses. A nonzero last digit signals success. The
search for the top bit is used only to choose an index. Checking that
no bits remain proves coverage independently of this choice. -/

namespace Polygonal456.Wheel
open Wire

def seek : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x =>
    let h := Nat.shiftLeft 1 k
    let y := Nat.shiftRight x h
    if y == 0 then seek k x else Nat.add h (seek k y)

def offer (n d : ℕ) :=
  let k := d % 32768
  let j := (d >>> 15) % 32768
  let a := poly 5 k + poly 6 j
  let i := Nat.sqrt (n-a)
  i*i+a == n

def readBits (b : Basis) (P B z : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,x,d => if x == 0 then d else 0
  | t+1,x,d =>
    if x == 0 then d else
    let i := seek 22 x
    let n := (raw b i + z) % P
    let rest := x ^^^ (1 <<< i)
    if B ≤ n then readBits b P B z t rest d
    else if offer n d then readBits b P B z t rest (d >>> 30)
    else 0

variable {b : Basis} {P B z n i x t d : ℕ}

lemma offer_ok (h : offer n d = true) : Has n := by
  unfold offer at h
  dsimp only at h
  rw [beq_iff_eq] at h
  exact ⟨_,_,_,by rw [sq,add_assoc];exact h⟩

lemma no_bit : ¬hit 0 i := by simp [hit]

lemma keep (h : hit x i) (he : i ≠ n) : hit (x ^^^ (1 <<< n)) i := by
  unfold hit at *
  rw [Nat.testBit_xor,h,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_false (Ne.symm he)]
  rfl

lemma read_ok (h : readBits b P B z t x d ≠ 0) :
    d ≠ 0 ∧ ∀ i, hit x i → (raw b i + z) % P < B → Has ((raw b i + z) % P) := by
  induction t generalizing x d with
  | zero =>
    rw [readBits] at h
    split at h
    · rename_i he;rw [beq_iff_eq] at he;subst x
      exact ⟨h,fun _ hh => (no_bit hh).elim⟩
    · contradiction
  | succ t ih =>
    rw [readBits] at h
    split at h
    · rename_i he;rw [beq_iff_eq] at he;subst x
      exact ⟨h,fun _ hh => (no_bit hh).elim⟩
    dsimp only at h
    split at h
    · rename_i hn
      obtain ⟨hd,hh⟩ := ih h
      refine ⟨hd,fun i hi hu => hh _ (keep hi ?_) hu⟩
      exact fun e => hu.not_ge (e.symm ▸ hn)
    split at h
    · rename_i hn
      obtain ⟨hd,hh⟩ := ih h
      constructor
      · intro he;subst d;exact hd (by decide)
      intro i hi hu
      by_cases he : i = seek 22 x
      · rw [he];exact offer_ok hn
      exact hh _ (keep hi he) hu
    contradiction

end Polygonal456.Wheel
end

section
/-! If z lies just below L, shifting the entire inner array by L
makes n + L - z lie in [0,P). This permits sharing one set of masks
for a whole interval of outer coordinates. -/

namespace Polygonal456.Wheel
open Wire

structure Test where
  b : Basis
  P : ℕ
  B : ℕ
  m : ℕ
  ps : List ℕ
  w : ℕ

namespace Test

def check (f : Test) :=
  decide (0 < f.w ∧ f.B+f.w ≤ f.P ∧ f.m*f.P ≤ 2^52 ∧
    roof f.b+f.P < 2^52 ∧ roof f.b+f.P < f.m*f.P) && f.ps.all (fun p => 0 < p)

def edge (f : Test) (j : ℕ) := min ((j+1)*f.w) f.P

def call (f : Test) (j z d : ℕ) :=
  if (z % f.P)/f.w == j then
    readBits f.b f.P f.B (z % f.P) 11 (row f.b f.P (f.edge j) f.m (z % f.P) f.ps) d
  else d

def sweep (f : Test) (j : ℕ) : Basis → ℕ → ℕ → ℕ
  | [],z,d => f.call j z d
  | a::b,z,d => a.vals.foldl (fun t v => f.sweep j b (z+v) t) d

def task (f : Test) (j : ℕ) (rest pre : Basis) : List ℕ → ℕ → Bool
  | [],_ => false
  | x::xs,k =>
    (f.sweep j rest (raw pre k) x == 1) &&
      (if k+1 < width pre then f.task j rest pre xs (k+1) else true)

variable {f : Test} {j z d n i k u v : ℕ} {b c : Basis} {ds : List ℕ}

lemma valid (h : f.check = true) :
    0 < f.w ∧ f.B+f.w ≤ f.P ∧ f.m*f.P ≤ 2^52 ∧ roof f.b+f.P < 2^52 ∧
    roof f.b+f.P < f.m*f.P ∧ ∀ p ∈ f.ps, 0 < p := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] using h

lemma unroll (h : f.check = true) (hi : i < width f.b) (hn : n < f.B)
    (he : raw f.b i + z ≡ n [MOD f.P]) (hj : (z % f.P)/f.w = j) :
    ∃ k < f.m, k*f.P ≤ raw f.b i + f.edge j ∧ raw f.b i + f.edge j < (k+1)*f.P ∧
      raw f.b i + z % f.P = n+k*f.P := by
  obtain ⟨hw,hP,_,_,hm,_⟩ := valid h
  have hp : 0 < f.P := by omega
  have hz := Nat.mod_lt z hp
  have hu : j*f.w ≤ z % f.P ∧ z % f.P < (j+1)*f.w :=
    ⟨(Nat.le_div_iff_mul_le hw).mp hj.ge,(Nat.div_lt_iff_lt_mul hw).mp (by omega)⟩
  rw [Nat.add_mul,one_mul] at hu
  have hl : z % f.P ≤ f.edge j ∧ f.edge j ≤ z % f.P + f.w := by
    rw [edge,Nat.add_mul,one_mul];omega
  have he' := ((show z % f.P ≡ z [MOD f.P] from Nat.mod_mod ..).add_left (raw f.b i)).trans he
  have hx : (raw f.b i + z % f.P) % f.P=n := Eq.trans he' (Nat.mod_eq_of_lt (by omega : n < f.P))
  let k := (raw f.b i + z % f.P)/f.P
  have hk : k < f.m := (Nat.div_lt_iff_lt_mul hp).mpr (by have := raw_le hi;omega)
  have ha : raw f.b i + z % f.P = n+k*f.P := by
    rw [mul_comm,← hx]
    exact (Nat.mod_add_div ..).symm
  exact ⟨k,hk,by omega,by rw [Nat.add_mul,one_mul];omega,ha⟩

def Served (f : Test) (j z : ℕ) :=
  ∀ n i, i < width f.b → n < f.B → clear n f.ps →
    raw f.b i + z ≡ n [MOD f.P] → (z % f.P)/f.w = j → Has n

lemma call_ok (h : f.check = true) (ha : f.call j z d ≠ 0) :
    d ≠ 0 ∧ f.Served j z := by
  rw [call] at ha
  split at ha
  · obtain ⟨hd,hr⟩ := read_ok ha
    refine ⟨hd,?_⟩
    intro n i hi hn hs he hj
    obtain ⟨k,hk,hl,hh,hk'⟩ := unroll h hi hn he hj
    obtain ⟨hw,hP,hm,hb,_,hp⟩ := valid h
    have ht := row_get hs hp (show roof f.b + f.edge j < 2^52 by unfold edge;omega)
      hm hk hi hl hh hk'
    have hr' := hr i ht
    rw [hk',Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (by omega : n < f.P)] at hr'
    exact hr' hn
  · rename_i hx
    exact ⟨ha,fun _ _ _ _ _ _ hj => False.elim (hx (beq_iff_eq.mpr hj))⟩

lemma fold_ok {g : ℕ → ℕ → ℕ} {Q : ℕ → Prop}
    (hg : ∀ x y, g x y ≠ 0 → x ≠ 0 ∧ Q y) (l : List ℕ) (hh : l.foldl g d ≠ 0) :
    d ≠ 0 ∧ ∀ x ∈ l, Q x := by
  induction l generalizing d with
  | nil => exact ⟨hh,by simp⟩
  | cons a l ih =>
    obtain ⟨hd,hl⟩ := ih hh
    obtain ⟨hd,ha⟩ := hg _ _ hd
    exact ⟨hd,by simpa using And.intro ha hl⟩

lemma sweep_ok (h : f.check = true) (ha : f.sweep j b z d ≠ 0) :
    d ≠ 0 ∧ ∀ i < width b, f.Served j (z+raw b i) := by
  induction b generalizing z d with
  | nil =>
    rw [sweep] at ha
    exact ⟨(call_ok h ha).1,fun i _ => by rw [raw,add_zero];exact (call_ok h ha).2⟩
  | cons a b ih =>
    rw [sweep] at ha
    obtain ⟨hd,hl⟩ := fold_ok (Q:=fun x => ∀ i < width b, f.Served j (z+x+raw b i))
      (fun _ _ => ih) _ ha
    refine ⟨hd,fun i hi => ?_⟩
    obtain ⟨u,v,hv,hu,rfl⟩ := split_index hi
    rw [place hv hu,← add_assoc]
    exact hl _ (List.getElem_mem hu) _ hv

lemma task_ok (h : f.check = true) (ha : f.task j b c ds k = true)
    (h₀ : k ≤ u) (hu : u < width c) (hv : v < width b) :
    f.Served j (raw c u + raw b v) := by
  induction ds generalizing k with
  | nil => simp [task] at ha
  | cons x xs ih =>
    rw [task,Bool.and_eq_true,beq_iff_eq] at ha
    rcases h₀.eq_or_lt with rfl|hl
    · exact (sweep_ok h (ha.1 ▸ Nat.one_ne_zero : f.sweep j b (raw c k) x ≠ 0)).2 _ hv
    exact ih (by rw [ite_eq_left (by omega : k+1 < width c)] at ha;exact ha.2) hl

end Test

lemma raw_append {b c : Basis} {i : ℕ} (hi : i < width (b++c)) :
    ∃ u < width b, ∃ v < width c, raw (b++c) i = raw b u + raw c v := by
  induction b generalizing i with
  | nil => exact ⟨0,by decide,i,hi,by simp [raw]⟩
  | cons a b ih =>
    rw [List.cons_append] at hi ⊢
    obtain ⟨j,k,hk,hj,rfl⟩ := split_index hi
    obtain ⟨u,hu,v,hv,he⟩ := ih hk
    exact ⟨_,slot (a:=a) hu hj,v,hv,by rw [place hk hj,place hu hj,he,add_assoc]⟩

theorem finish {f : Test} {b c : Basis} {n T : ℕ}
    (hc : f.check = true) (hp : scale f.b*scale (c++b) = f.P)
    (hl : linked f.b (c++b) = true) (ht : f.P ≤ T*f.w)
    (hr : ∀ j < T, ∃ ds, f.task j b c ds 0 = true)
    (hs : clear n (primes f.b ++ primes (c++b) ++ f.ps)) (hn : n < f.B) :
    Has n := by
  obtain ⟨i,hi,l,hx,he⟩ := coordinates hl (n:=n) (fun p h => hs p (List.mem_append_left _ h))
  obtain ⟨u,hu,v,hv,huv⟩ := raw_append hx
  rw [huv,hp] at he
  obtain ⟨hw,hh,_⟩ := Test.valid hc
  let z := raw c u + raw b v
  have hj : (z % f.P)/f.w < T :=
    (Nat.div_lt_iff_lt_mul hw).mpr ((Nat.mod_lt _ (by omega : 0 < f.P)).trans_le ht)
  obtain ⟨ds,hd⟩ := hr _ hj
  exact Test.task_ok hc hd (Nat.zero_le _) hu hv _ _ hi hn
    (fun p h => hs p (List.mem_append_right _ h)) he rfl

end Polygonal456.Wheel
end

section
namespace Polygonal456.Wheel.Close

def cols : Basis := [⟨19,[5337723921530, 8006585882295, 13344309803825, 16013171764590, 24019757646885, 26688619607650, 29357481568415, 32026343529180, 37364067450710, 42701791372240]⟩,
   ⟨29,[0, 3497129465830, 5245694198745, 6994258931660, 8742823664575, 13988517863320, 15737082596235, 17485647329150, 22731341527895, 24479906260810, 26228470993725, 27977035726640, 31474165192470, 38468424124130, 43714118322875]⟩,
   ⟨31,[0, 1635754104985, 3271508209970, 6543016419940, 8178770524925, 11450278734895, 13086032839880, 14721786944865, 19629049259820, 24536311574775, 32715082099700, 34350836204685, 35986590309670, 39258098519640, 42529606729610, 49072623149550]⟩,
   ⟨37,[0, 6852483412775, 12334470142995, 13704966825550, 15075463508105, 16445960190660, 19186953555770, 23298443603435, 24668940285990, 27409933651100, 28780430333655, 30150927016210, 32891920381320, 34262417063875, 38373907111540, 41114900476650, 42485397159205, 43855893841760, 45226390524315]⟩,
   ⟨41,[1236789689135, 2473579378270, 3710369067405, 11131107202215, 13604686580485, 16078265958755, 17315055647890, 19788635026160, 22262214404430, 29682952539240, 30919742228375, 32156531917510, 35866900984915, 37103690674050, 39577270052320, 40814059741455, 42050849430590, 43287639119725, 44524428808860, 46998008187130, 48234797876265]⟩]
def pre : Basis := [⟨5,[0, 20283350901814, 40566701803628]⟩,
   ⟨7,[0, 14488107787010, 21732161680515, 28976215574020]⟩]
def rest : Basis := [⟨11,[13829557433055, 23049262388425, 27659114866110, 36878819821480, 41488672299165, 46098524776850]⟩,
   ⟨13,[0, 19503222020975, 23403866425170, 31205155233560, 35105799637755, 39006444041950, 46807732850340]⟩,
   ⟨17,[5965691441710, 11931382883420, 14914228604275, 17897074325130, 20879920045985, 23862765766840, 29828457208550, 41759840091970, 44742685812825]⟩,
   ⟨23,[0, 6614136163635, 11023560272725, 22047120545450, 24251832599995, 26456544654540, 28661256709085, 30865968763630, 35275392872720, 39684816981810, 41889529036355, 48503665199990]⟩]
def design : Test := ⟨cols,50708377254535,33805584836356,6,[43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157],16902792418179⟩

/-! Balanced concatenations reduce the number of large shifts in the
evaluation of a column. Each layer is checked against the generic build. -/

lemma raw_or (x y : ℕ) : Nat.lor x y = x ||| y := rfl
lemma raw_sh (x y : ℕ) : Nat.shiftLeft x y = x <<< y := rfl

def layer0 : Basis := []
def block0 (p x : Nat) := Nat.land (Nat.shiftRight (allowed p) x) 1
def tmp0 (p : Nat) : Nat → Nat
  | 0 => block0 p 0
  | a+1 => block0 p (a+1)
lemma tmp0_eq (p : ℕ) : tmp0 p = cache (build p layer0) := by
  funext x
  cases x <;> rfl

def layer1 : Basis := ⟨41,[1236789689135, 2473579378270, 3710369067405, 11131107202215, 13604686580485, 16078265958755, 17315055647890, 19788635026160, 22262214404430, 29682952539240, 30919742228375, 32156531917510, 35866900984915, 37103690674050, 39577270052320, 40814059741455, 42050849430590, 43287639119725, 44524428808860, 46998008187130, 48234797876265]⟩ :: layer0
def tab1 (f : ℕ → ℕ) := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (f 1236789689135) (Nat.shiftLeft (f 2473579378270) 1)) (Nat.shiftLeft (Nat.lor (f 3710369067405) (Nat.shiftLeft (Nat.lor (f 11131107202215) (Nat.shiftLeft (f 13604686580485) 1)) 1)) 2)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 16078265958755) (Nat.shiftLeft (f 17315055647890) 1)) (Nat.shiftLeft (Nat.lor (f 19788635026160) (Nat.shiftLeft (Nat.lor (f 22262214404430) (Nat.shiftLeft (f 29682952539240) 1)) 1)) 2)) 5)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (f 30919742228375) (Nat.shiftLeft (f 32156531917510) 1)) (Nat.shiftLeft (Nat.lor (f 35866900984915) (Nat.shiftLeft (Nat.lor (f 37103690674050) (Nat.shiftLeft (f 39577270052320) 1)) 1)) 2)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 40814059741455) (Nat.shiftLeft (Nat.lor (f 42050849430590) (Nat.shiftLeft (f 43287639119725) 1)) 1)) (Nat.shiftLeft (Nat.lor (f 44524428808860) (Nat.shiftLeft (Nat.lor (f 46998008187130) (Nat.shiftLeft (f 48234797876265) 1)) 1)) 3)) 5)) 10))

lemma tab1_eq (f : ℕ → ℕ) : tab1 f = join 1 f [1236789689135, 2473579378270, 3710369067405, 11131107202215, 13604686580485, 16078265958755, 17315055647890, 19788635026160, 22262214404430, 29682952539240, 30919742228375, 32156531917510, 35866900984915, 37103690674050, 39577270052320, 40814059741455, 42050849430590, 43287639119725, 44524428808860, 46998008187130, 48234797876265] := by
  simp only [tab1,join,raw_or,raw_sh,Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add,Nat.or_assoc,Nat.zero_shiftLeft,Nat.or_zero]

def block1 (p x : ℕ) := tab1 fun v => tmp0 p (Nat.mod (Nat.add x v) p)
def tmp1 (p : Nat) := cache (block1 p)

lemma block1_eq (p : ℕ) : block1 p = build p layer1 := by
  funext x
  simp only [block1,tab1_eq,tmp0_eq,layer1,build,show width layer0 = 1 by rfl]

lemma tmp1_eq (p : ℕ) : tmp1 p = cache (build p layer1) := by
  exact congrArg cache (block1_eq p)

def layer2 : Basis := ⟨37,[0, 6852483412775, 12334470142995, 13704966825550, 15075463508105, 16445960190660, 19186953555770, 23298443603435, 24668940285990, 27409933651100, 28780430333655, 30150927016210, 32891920381320, 34262417063875, 38373907111540, 41114900476650, 42485397159205, 43855893841760, 45226390524315]⟩ :: layer1
def tab2 (f : ℕ → ℕ) := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (f 0) (Nat.shiftLeft (f 6852483412775) 21)) (Nat.shiftLeft (Nat.lor (f 12334470142995) (Nat.shiftLeft (f 13704966825550) 21)) 42)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 15075463508105) (Nat.shiftLeft (f 16445960190660) 21)) (Nat.shiftLeft (Nat.lor (f 19186953555770) (Nat.shiftLeft (Nat.lor (f 23298443603435) (Nat.shiftLeft (f 24668940285990) 21)) 21)) 42)) 84)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (f 27409933651100) (Nat.shiftLeft (f 28780430333655) 21)) (Nat.shiftLeft (Nat.lor (f 30150927016210) (Nat.shiftLeft (Nat.lor (f 32891920381320) (Nat.shiftLeft (f 34262417063875) 21)) 21)) 42)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 38373907111540) (Nat.shiftLeft (f 41114900476650) 21)) (Nat.shiftLeft (Nat.lor (f 42485397159205) (Nat.shiftLeft (Nat.lor (f 43855893841760) (Nat.shiftLeft (f 45226390524315) 21)) 21)) 42)) 105)) 189))

lemma tab2_eq (f : ℕ → ℕ) : tab2 f = join 21 f [0, 6852483412775, 12334470142995, 13704966825550, 15075463508105, 16445960190660, 19186953555770, 23298443603435, 24668940285990, 27409933651100, 28780430333655, 30150927016210, 32891920381320, 34262417063875, 38373907111540, 41114900476650, 42485397159205, 43855893841760, 45226390524315] := by
  simp only [tab2,join,raw_or,raw_sh,Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add,Nat.or_assoc,Nat.zero_shiftLeft,Nat.or_zero]

def block2 (p x : ℕ) := tab2 fun v => tmp1 p (Nat.mod (Nat.add x v) p)
def tmp2 (p : Nat) := cache (block2 p)

lemma block2_eq (p : ℕ) : block2 p = build p layer2 := by
  funext x
  simp only [block2,tab2_eq,tmp1_eq,layer2,build,show width layer1 = 21 by rfl]

lemma tmp2_eq (p : ℕ) : tmp2 p = cache (build p layer2) := by
  exact congrArg cache (block2_eq p)

def layer3 : Basis := ⟨31,[0, 1635754104985, 3271508209970, 6543016419940, 8178770524925, 11450278734895, 13086032839880, 14721786944865, 19629049259820, 24536311574775, 32715082099700, 34350836204685, 35986590309670, 39258098519640, 42529606729610, 49072623149550]⟩ :: layer2
def tab3 (f : ℕ → ℕ) := (Nat.lor (Nat.lor (Nat.lor (Nat.lor (f 0) (Nat.shiftLeft (f 1635754104985) 399)) (Nat.shiftLeft (Nat.lor (f 3271508209970) (Nat.shiftLeft (f 6543016419940) 399)) 798)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 8178770524925) (Nat.shiftLeft (f 11450278734895) 399)) (Nat.shiftLeft (Nat.lor (f 13086032839880) (Nat.shiftLeft (f 14721786944865) 399)) 798)) 1596)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (f 19629049259820) (Nat.shiftLeft (f 24536311574775) 399)) (Nat.shiftLeft (Nat.lor (f 32715082099700) (Nat.shiftLeft (f 34350836204685) 399)) 798)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 35986590309670) (Nat.shiftLeft (f 39258098519640) 399)) (Nat.shiftLeft (Nat.lor (f 42529606729610) (Nat.shiftLeft (f 49072623149550) 399)) 798)) 1596)) 3192))

lemma tab3_eq (f : ℕ → ℕ) : tab3 f = join 399 f [0, 1635754104985, 3271508209970, 6543016419940, 8178770524925, 11450278734895, 13086032839880, 14721786944865, 19629049259820, 24536311574775, 32715082099700, 34350836204685, 35986590309670, 39258098519640, 42529606729610, 49072623149550] := by
  simp only [tab3,join,raw_or,raw_sh,Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add,Nat.or_assoc,Nat.zero_shiftLeft,Nat.or_zero]

def block3 (p x : ℕ) := tab3 fun v => tmp2 p (Nat.mod (Nat.add x v) p)
def tmp3 (p : Nat) := cache (block3 p)

lemma block3_eq (p : ℕ) : block3 p = build p layer3 := by
  funext x
  simp only [block3,tab3_eq,tmp2_eq,layer3,build,show width layer2 = 399 by rfl]

lemma tmp3_eq (p : ℕ) : tmp3 p = cache (build p layer3) := by
  exact congrArg cache (block3_eq p)

def layer4 : Basis := ⟨29,[0, 3497129465830, 5245694198745, 6994258931660, 8742823664575, 13988517863320, 15737082596235, 17485647329150, 22731341527895, 24479906260810, 26228470993725, 27977035726640, 31474165192470, 38468424124130, 43714118322875]⟩ :: layer3
def tab4 (f : ℕ → ℕ) := (Nat.lor (Nat.lor (Nat.lor (f 0) (Nat.shiftLeft (Nat.lor (f 3497129465830) (Nat.shiftLeft (f 5245694198745) 6384)) 6384)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 6994258931660) (Nat.shiftLeft (f 8742823664575) 6384)) (Nat.shiftLeft (Nat.lor (f 13988517863320) (Nat.shiftLeft (f 15737082596235) 6384)) 12768)) 19152)) (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.lor (f 17485647329150) (Nat.shiftLeft (f 22731341527895) 6384)) (Nat.shiftLeft (Nat.lor (f 24479906260810) (Nat.shiftLeft (f 26228470993725) 6384)) 12768)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 27977035726640) (Nat.shiftLeft (f 31474165192470) 6384)) (Nat.shiftLeft (Nat.lor (f 38468424124130) (Nat.shiftLeft (f 43714118322875) 6384)) 12768)) 25536)) 44688))

lemma tab4_eq (f : ℕ → ℕ) : tab4 f = join 6384 f [0, 3497129465830, 5245694198745, 6994258931660, 8742823664575, 13988517863320, 15737082596235, 17485647329150, 22731341527895, 24479906260810, 26228470993725, 27977035726640, 31474165192470, 38468424124130, 43714118322875] := by
  simp only [tab4,join,raw_or,raw_sh,Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add,Nat.or_assoc,Nat.zero_shiftLeft,Nat.or_zero]

def block4 (p x : ℕ) := tab4 fun v => tmp3 p (Nat.mod (Nat.add x v) p)
def tmp4 (p : Nat) := cache (block4 p)

lemma block4_eq (p : ℕ) : block4 p = build p layer4 := by
  funext x
  simp only [block4,tab4_eq,tmp3_eq,layer4,build,show width layer3 = 6384 by rfl]

lemma tmp4_eq (p : ℕ) : tmp4 p = cache (build p layer4) := by
  exact congrArg cache (block4_eq p)

def layer5 : Basis := ⟨19,[5337723921530, 8006585882295, 13344309803825, 16013171764590, 24019757646885, 26688619607650, 29357481568415, 32026343529180, 37364067450710, 42701791372240]⟩ :: layer4
def tab5 (f : ℕ → ℕ) := (Nat.lor (Nat.lor (Nat.lor (f 5337723921530) (Nat.shiftLeft (f 8006585882295) 95760)) (Nat.shiftLeft (Nat.lor (f 13344309803825) (Nat.shiftLeft (Nat.lor (f 16013171764590) (Nat.shiftLeft (f 24019757646885) 95760)) 95760)) 191520)) (Nat.shiftLeft (Nat.lor (Nat.lor (f 26688619607650) (Nat.shiftLeft (f 29357481568415) 95760)) (Nat.shiftLeft (Nat.lor (f 32026343529180) (Nat.shiftLeft (Nat.lor (f 37364067450710) (Nat.shiftLeft (f 42701791372240) 95760)) 95760)) 191520)) 478800))

lemma tab5_eq (f : ℕ → ℕ) : tab5 f = join 95760 f [5337723921530, 8006585882295, 13344309803825, 16013171764590, 24019757646885, 26688619607650, 29357481568415, 32026343529180, 37364067450710, 42701791372240] := by
  simp only [tab5,join,raw_or,raw_sh,Nat.shiftLeft_or_distrib,
    ← Nat.shiftLeft_add,Nat.or_assoc,Nat.zero_shiftLeft,Nat.or_zero]

def block5 (p x : ℕ) := tab5 fun v => tmp4 p (Nat.mod (Nat.add x v) p)
def tmp5 (p : Nat) := cache (block5 p)

lemma block5_eq (p : ℕ) : block5 p = build p layer5 := by
  funext x
  simp only [block5,tab5_eq,tmp4_eq,layer5,build,show width layer4 = 95760 by rfl]

lemma tmp5_eq (p : ℕ) : tmp5 p = cache (build p layer5) := by
  exact congrArg cache (block5_eq p)

def base (L p x : Nat) := Nat.lor (Nat.land (carries cols 50708377254535 L 5) (tmp5 p (Nat.mod (Nat.add x (offset 50708377254535 5 p)) p))) (Nat.lor (Nat.land (carries cols 50708377254535 L 4) (tmp5 p (Nat.mod (Nat.add x (offset 50708377254535 4 p)) p))) (Nat.lor (Nat.land (carries cols 50708377254535 L 3) (tmp5 p (Nat.mod (Nat.add x (offset 50708377254535 3 p)) p))) (Nat.lor (Nat.land (carries cols 50708377254535 L 2) (tmp5 p (Nat.mod (Nat.add x (offset 50708377254535 2 p)) p))) (Nat.lor (Nat.land (carries cols 50708377254535 L 1) (tmp5 p (Nat.mod (Nat.add x (offset 50708377254535 1 p)) p))) (Nat.lor (Nat.land (carries cols 50708377254535 L 0) (tmp5 p (Nat.mod (Nat.add x (offset 50708377254535 0 p)) p))) (0))))))
def applyC (L p : Nat) : Nat → Nat → Nat
  | 0,a => Nat.land (base L p 0) a
  | k+1,a => Nat.land (base L p (k+1)) a

def rowC (L r : Nat) := (applyC L 43 (Nat.mod r 43) (applyC L 47 (Nat.mod r 47) (applyC L 53 (Nat.mod r 53) (applyC L 59 (Nat.mod r 59) (applyC L 61 (Nat.mod r 61) (applyC L 67 (Nat.mod r 67) (applyC L 71 (Nat.mod r 71) (applyC L 73 (Nat.mod r 73) (applyC L 79 (Nat.mod r 79) (applyC L 83 (Nat.mod r 83) (applyC L 89 (Nat.mod r 89) (applyC L 97 (Nat.mod r 97) (applyC L 101 (Nat.mod r 101) (applyC L 103 (Nat.mod r 103) (applyC L 107 (Nat.mod r 107) (applyC L 109 (Nat.mod r 109) (applyC L 113 (Nat.mod r 113) (applyC L 127 (Nat.mod r 127) (applyC L 131 (Nat.mod r 131) (applyC L 137 (Nat.mod r 137) (applyC L 139 (Nat.mod r 139) (applyC L 149 (Nat.mod r 149) (applyC L 151 (Nat.mod r 151) (applyC L 157 (Nat.mod r 157) (Wire.low 957600)))))))))))))))))))))))))

lemma base_eq (L p x : ℕ) : base L p x = patches cols 50708377254535 L p x 6 := by
  simp only [base,tmp5_eq,show layer5 = cols by rfl,patches]

lemma apply_eq (L p x a : ℕ) : applyC L p x a = sieve cols 50708377254535 L 6 p x a := by
  cases x <;> simp only [applyC,base_eq,sieve]

lemma row_eq (L r : ℕ) : rowC L r = row cols 50708377254535 L 6 r [43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157] := by
  simp only [rowC,apply_eq,row,show width cols = 957600 by rfl]

def runC (j z d : Nat) :=
  let r := Nat.mod z 50708377254535
  if Nat.beq (Nat.div r 16902792418179) j then
    readBits cols 50708377254535 33805584836356 r 11 (rowC (design.edge j) r) d
  else d
def goC (j : ℕ) : Basis → Nat → Nat → Nat
  | [],z,d => runC j z d
  | a::b,z,d => a.vals.foldl (fun t v => goC j b (Nat.add z v) t) d
def actC (j : ℕ) : List Nat → Nat → Bool
  | [],_ => false
  | x::xs,k =>
    (goC j rest (raw pre k) x == 1) &&
      (if k+1 < width pre then actC j xs (k+1) else true)

lemma run_eq (j z d : ℕ) : runC j z d = design.call j z d := by
  simp only [runC,row_eq]
  rfl

lemma go_eq (j : ℕ) (b : Basis) : goC j b = design.sweep j b := by
  induction b with
  | nil => exact funext fun z => funext fun d => run_eq j z d
  | cons a b ih =>
    funext z d
    rw [goC,Test.sweep,ih]
    rfl

lemma act_eq (j : ℕ) (l : List ℕ) (k : ℕ) : actC j l k = design.task j rest pre l k := by
  induction l generalizing k with
  | nil => rfl
  | cons x l ih => simp only [actC,Test.task,go_eq,ih]

theorem small {n : ℕ} (h : ∀ j < 3, ∃ l, actC j l 0 = true)
    (hs : clear n (primes cols ++ primes (pre ++ rest) ++ design.ps))
    (hn : 6*n+1 < 202000000000000) : Has n := by
  refine finish (f:=design) (b:=rest) (c:=pre) (T:=3)
    (by decide +kernel) (by decide +kernel) ?_ (by decide +kernel) ?_ hs ?_
  · decide +kernel
  · intro j hj
    obtain ⟨l,hl⟩ := h j hj
    exact ⟨l,(act_eq ..).symm.trans hl⟩
  · change n < 33805584836356
    omega

end Polygonal456.Wheel.Close
end

section
/-! A fixed inner product with the endpoints of a common itinerary
distinguished. There is no cost for the known power of three. -/

namespace Polygonal456.Frame
open Polygonal345 Plane Route Finset

def oddDiv (d : ℕ) := d.divisors.filter fun q => ¬ 2 ∣ q

variable {ι : Type*} {n j d h : ℕ} {v w u t : V}

lemma strip {b : ℤ} (hb : 0 < b) (p : ℕ) (hp : 1 < p) :
    ∃ e : ℕ, ∃ a : ℤ, 0 < a ∧ ¬(p:ℤ) ∣ a ∧ b = (p:ℤ)^e * a := by
  by_cases h : (p:ℤ) ∣ b
  · obtain ⟨x,hx⟩ := h
    have hz : 0 < x := pos_of_mul_pos_right (hx ▸ hb) (by omega : (0:ℤ) ≤ p)
    obtain ⟨e,a,ha,hm,he⟩ := strip hz p hp
    exact ⟨e+1,a,ha,hm,by rw [hx,he,pow_succ',mul_assoc]⟩
  · exact ⟨0,b,hb,h,by simp⟩
termination_by b.toNat
decreasing_by
  have : x < b := by rw [hx]; nlinarith
  omega

lemma four_even (x : ℤ) : x^2 % 4 = x % 2 := by
  have he := Int.emod_add_mul_ediv x 2
  rcases show x % 2 = 0 ∨ x % 2 = 1 by omega with h|h
  · have hh : x^2 = 4 * (x/2)^2 := by
      exact (congrArg (fun a : ℤ => a^2) (show x=2*(x/2) by omega)).trans (by ring)
    omega
  · have hh : x^2 = 4 * ((x/2)^2 + (x/2)) + 1 := by
      have hx : x = 2*(x/2)+1 := by omega
      exact (congrArg (fun a : ℤ => a^2) hx).trans (by ring)
    omega

lemma four_halves (ht : (4:ℤ) ∣ eu t) : ∃ w, t = V.scale 2 w := by
  rw [eu_eq] at ht
  have := four_even t.x
  have := four_even t.b
  have := four_even t.y
  exact ⟨⟨t.x/2,t.b/2,t.y/2⟩,(V.mk.injEq ..).mpr ⟨by dsimp only; omega,
    by dsimp only; omega,by dsimp only; omega⟩⟩

lemma unscale {e : ℕ} {b : ℤ} (ht : eu t = 4^e * b) : ∃ w, t = V.scale (2^e) w ∧ eu w = b := by
  induction e generalizing t with
  | zero =>
    simp only [pow_zero,one_mul] at ht
    exact ⟨t,by simp [V.scale],ht⟩
  | succ e ih =>
    rw [pow_succ',mul_assoc] at ht
    obtain ⟨u,hu⟩ := four_halves (t := t) ⟨_,ht⟩
    rw [hu,eu_scale] at ht
    obtain ⟨w,hw,he⟩ := ih (t := u) (mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0) ht)
    exact ⟨w,by rw [hu,hw,pow_succ']; simp only [V.scale,mul_assoc],he⟩

def backward (v : V) : ℤ := (v.b - v.y) % 3

lemma y_parity (hv : Point n v) (hw : Point n w) (hx : v.x % 2=w.x % 2)
    (hb : v.b % 2=w.b % 2) : v.y % 2=w.y % 2 := by
  have hm : (4:ℤ) ∣ 6*(v.y^2-w.y^2) := by
    have hh : 6*(v.y^2-w.y^2) = w.x^2-v.x^2+3*(w.b^2-v.b^2) := by
      have he := hv.1.trans hw.1.symm
      unfold Q at he
      linear_combination he
    rw [hh]
    apply dvd_add
    · exact Int.modEq_iff_dvd.mp (show v.x^2 % 4 = w.x^2 % 4 by rw [four_even,four_even,hx])
    · exact dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp
        (show v.b^2 % 4 = w.b^2 % 4 by rw [four_even,four_even,hb])) _
  have hq : (v.y^2-w.y^2) % 2 = 0 := by omega
  have := four_even v.y
  have := four_even w.y
  omega

lemma where_pair {s : State} (hv : Point n v) (hw : Point n w)
    (hs : residue v s) (ht : residue w s) (hd : backward v ≠ backward w)
    (he : lift (Grid.K v) = u.plus t) (hf : lift (Grid.K w) = u.plus (V.scale (-1) t)) :
    Positioned u t := by
  have hh : v.x % 2 = w.x % 2 ∧ (v.x+v.b) % 4 = (w.x+w.b) % 4 := by
    cases s <;> simp only [residue] at hs ht <;> omega
  have hy := y_parity hv hw hh.1 (by omega)
  have h₃ := (parity hv.1).1
  have h₄ := hv.2
  have h₅ := hw.2
  simp only [backward,lift,Grid.K,V.scale,V.plus,V.mk.injEq] at he hf hd
  constructor <;> omega

lemma Positioned.shrink {e : ℕ} (h : Positioned u (V.scale (2^e) t)) :
    Positioned u t := by
  have hc : IsCoprime (3:ℤ) (2^e) := (primeToThree (by decide : (2:ℤ) % 3 ≠ 0)).pow_right
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  simp only [V.scale,← mul_add,← mul_sub] at h₆ h₇ h₈
  rw [← Int.dvd_iff_emod_eq_zero] at h₆ h₇
  refine ⟨h₁,h₂,h₃,h₄,h₅,Int.emod_eq_zero_of_dvd (hc.dvd_of_dvd_mul_left h₆),
    Int.emod_eq_zero_of_dvd (hc.dvd_of_dvd_mul_left h₇),?_⟩
  exact fun h => h₈ (Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_right (Int.dvd_of_emod_eq_zero h) _))


lemma card_odds [Fintype ι] (U T : ι → V) {A B : ℤ} (ha : 0 < A) (hb : 0 < B)
    (h₄ : ¬(4:ℤ) ∣ A) (k₄ : ¬(4:ℤ) ∣ B)
    (hu : ∀ i, eu (U i) = A) (ht : ∀ i, eu (T i) = B)
    (ho : ∀ i, (U i).dot (T i) = 0) (hp : ∀ i, Positioned (U i) (T i))
    (hs : ∀ z : ℤ, z ∣ A → z ∣ B → Squarefree z)
    (hi : ∀ i j, U i = U j → T i = T j → i = j)
    (hh : 0 < h) (hd : 0 < d) (he : A = 2*h) (hf : B ∣ 3^j * (d:ℤ)) :
    Fintype.card ι ≤ 2 * (oddDiv h).card * (oddDiv d).card := by
  classical
  obtain ⟨F,G,hm,hin⟩ := bind U T ha hb h₄ k₄ hu ht ho hp hs
  let fn (i : ι) := (decide ((T i).y % 3 = 1),(F i).natAbs,(G i).natAbs)
  have mem {a : ℤ} {b : ℕ} (h₁ : a ∣ (b:ℤ)) (h₂ : ¬(2:ℤ) ∣ a) (h₃ : 0 < b) :
      a.natAbs ∈ oddDiv b := by
    have hh' : a.natAbs ∣ b := by simpa using Int.natAbs_dvd_natAbs.mpr h₁
    have he' : ¬2 ∣ a.natAbs := by omega
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hh',h₃.ne'⟩,he'⟩
  rw [← card_univ]
  calc
    _ ≤ ((univ : Finset Bool) ×ˢ oddDiv h ×ˢ oddDiv d).card := by
      refine card_le_card_of_injOn fn ?_ ?_
      · intro i _
        obtain ⟨_,_,hF,hG,h₂,k₂,h₃,_⟩ := hm i
        rw [he] at hF
        have hm₂ := (Int.prime_two.coprime_iff_not_dvd.mpr h₂).symm
        have hm₃ := (Int.prime_three.coprime_iff_not_dvd.mpr h₃).symm
        exact mem_product.mpr ⟨mem_univ _,mem_product.mpr
          ⟨mem (hm₂.dvd_of_dvd_mul_left hF) h₂ hh,
           mem (hm₃.pow_right.dvd_of_dvd_mul_left (hG.trans hf)) k₂ hd⟩⟩
      · intro i _ l _ h'
        have hi₁ := (hm i).1
        have hi₂ := (hm i).2.1
        have hl₁ := (hm l).1
        have hl₂ := (hm l).2.1
        simp only [fn,Prod.mk.injEq] at h'
        obtain ⟨h₁,h₂⟩ := hin i l (by omega) (by omega) h'.1
        exact hi i l h₁ h₂
    _ = _ := by rw [card_product,card_product,card_univ,Fintype.card_bool,mul_assoc]

/-- For the first disagreement in reverse time at most two choices remain
per divisor of each of the displayed numbers. -/
theorem fixed [Fintype ι] (v w : ι → V) (hs : Squarefree (6*n+1))
    (h1 : ∀ i, Point n (v i)) (h2 : ∀ i, Point n (w i))
    (hh : 0 < h) (hd : 0 < d) (hn : 6*n+1 = h + 6*3^j*d)
    (hr : ∀ i, ∃ s, residue (v i) s ∧ residue (w i) s)
    (hb : ∀ i, backward (v i) ≠ backward (w i))
    (hx : ∀ i, 6*(n:ℤ)+1 - innerQ (v i) (w i) = 12*3^j*d)
    (hi : ∀ i l, v i = v l → w i = w l → i = l) :
    Fintype.card ι ≤ 2 * (oddDiv h).card * (oddDiv d).card := by
  have hn' : 6*(n:ℤ)+1 = h + 6*3^j*d := by exact_mod_cast hn
  obtain ⟨e,a,ha,h4,he⟩ := strip (b := (d:ℤ)) (by omega) 4 (by decide)
  norm_num at he h4
  let A : ℤ := 2*h
  let B : ℤ := 3^(j+1)*a
  have hB : 0 < B := by unfold B; positivity
  have hb4 : ¬(4:ℤ) ∣ B := fun h => h4 ((show IsCoprime (4:ℤ) (3^(j+1)) from
    (show IsCoprime (4:ℤ) 3 from ⟨1,-1,by decide⟩).pow_right).dvd_of_dvd_mul_left h)
  have heq : A + 4^(e+1)*B = 2*(6*(n:ℤ)+1) := by
    unfold A B
    rw [hn',he,pow_succ,pow_succ]
    ring
  have hs' : ∀ z : ℤ, z ∣ A → z ∣ B → Squarefree z := by
    intro z hz hy r t
    apply squarefree_twice hs r
    rw [← heq]
    exact t.trans (dvd_add hz (dvd_mul_of_dvd_right hy _))
  have ha4 : ¬(4:ℤ) ∣ A := by
    have hodd : ¬(2:ℤ) ∣ (h:ℤ) := by
      rw [show (h:ℤ) = 6*(n:ℤ)+1-6*3^j*d by omega,mul_assoc 6 (3^j : ℤ)]
      omega
    exact fun hl => hodd ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hl)
  have hl (i : ι) := Grid.pointK (h1 i)
  have hk (i : ι) := Grid.pointK (h2 i)
  choose u z hu hz using fun i => decompose (hl i) (hk i)
  have key (i : ι) : eu (u i) = A ∧ eu (z i) = 4^(e+1)*B ∧ (u i).dot (z i) = 0 := by
    have H := lengths (hl i) (hk i) (hu i) (hz i)
    rw [show innerQ (Grid.K (v i)) (Grid.K (w i)) = innerQ (v i) (w i) by
      simp only [innerQ,Grid.K]; ring] at H
    have hh' := hx i
    have hh'' : A = 2*h := rfl
    have e₁ : eu (u i) = A := by linear_combination H.1 + 2*hn' - hh' - hh''
    exact ⟨e₁,by omega,H.2.2⟩
  choose t ht ht' using fun i => unscale (key i).2.1
  refine card_odds (j := j+1) u t (by unfold A; positivity : 0 < A) hB ha4 hb4
    (fun i => (key i).1) ht' ?_ ?_ hs' ?_ hh hd rfl ?_
  · intro i
    have hi' := (key i).2.2
    rw [ht i,V.dot_scale] at hi'
    exact (mul_eq_zero.mp hi').resolve_left (by positivity)
  · intro i
    obtain ⟨s,hi,hj⟩ := hr i
    have H := where_pair (h1 i) (h2 i) hi hj (hb i) (hu i) (hz i)
    rw [ht i] at H
    exact H.shrink
  · intro i l h₁ h₂
    have inv (p q : V) (e : lift (Grid.K p) = lift (Grid.K q)) : p = q := by
      have := congrArg Grid.K (lift_inj e)
      simpa only [Grid.K,neg_neg] using this
    exact hi i l (inv _ _ (by rw [hu,hu,h₁,ht,ht,h₂])) (inv _ _ (by rw [hz,hz,h₁,ht,ht,h₂]))
  · rw [he]
    exact mul_dvd_mul_left _ (dvd_mul_left _ _)

end Polygonal456.Frame
end

section
/-! Moving to the first disagreement without increasing the divisor
bound. One factor of the divisor count records the possible positions
of the first disagreement. -/

namespace Polygonal456.Grid
open Polygonal345 Plane Route Route.Move Polygonal456.Frame Finset

variable {n k : ℕ} {v w u z : V} {a b : Move} {l : List Move}

def digit : Move → ℤ
  | Z => 0
  | U => 2
  | W => 1

lemma letter (hv : Point n v) (h : (turn a).act v = V.scale 3 w) :
    (v.b + v.y) % 3 = digit a := by
  have := hv.2
  cases a <;> simp only [turn,mat,M.act,V.dot,V.scale,V.mk.injEq,digit] at * <;> omega

lemma determined (hv : Point n v) (h : (turn a).act v = V.scale 3 w)
    (g : (turn b).act v = V.scale 3 z) : a = b ∧ w = z := by
  have he := (letter hv h).symm.trans (letter hv g)
  have hab : a = b := by cases a <;> cases b <;> simp_all only [digit] <;> omega
  subst b
  exact ⟨rfl,scale_cancel (by decide) (h.symm.trans g)⟩

lemma reverse_letter (hv : Point n v) (h : (turn a).act w = V.scale 3 v) :
    (-backward v) % 3 = digit a := by
  have ht := letter (pointK hv) (reverse h)
  simp only [backward,K] at ht ⊢
  omega

lemma turn_inner (h : (turn a).act v = V.scale 3 w)
    (g : (turn a).act u = V.scale 3 z) : innerQ v u = innerQ w z := by
  have ht : innerQ ((turn a).act v) ((turn a).act u) = 9 * innerQ v u := by
    cases a <;> simp only [turn,mat,M.act,V.dot,innerQ] <;> ring
  rw [h,g] at ht
  simp only [V.scale,innerQ] at ht ⊢
  apply mul_left_cancel₀ (by decide : (9:ℤ) ≠ 0)
  linear_combination -ht

lemma extend_back (hv : Walk n v l) (hw : Walk n w l)
    (h : ∃ s, residue v s ∧ residue w s) (he : backward v = backward w) :
    ∃ u z a, (turn a).act u = V.scale 3 v ∧ (turn a).act z = V.scale 3 w ∧
      (∃ r, residue u r ∧ residue z r) ∧ Walk n u (a::l) ∧ Walk n z (a::l) := by
  obtain ⟨a,u,hu,htu⟩ := prev hv.source
  obtain ⟨b,z,hz,htz⟩ := prev hw.source
  have hh := reverse_letter hv.source hu
  rw [he,reverse_letter hw.source hz] at hh
  have hb : b = a := by cases a <;> cases b <;> simp only [digit] at hh <;> first | rfl | omega
  subst b
  obtain ⟨s,hs,ht⟩ := h
  obtain ⟨r,hr⟩ := initial htu
  obtain ⟨t,ht'⟩ := initial htz
  have : r = t := by
    rw [← Site.prior_advance r a,← Site.prior_advance t a,
      stated (advance_ok hr hu) hs,stated (advance_ok ht' hz) ht]
  subst t
  exact ⟨u,z,a,hu,hz,⟨r,hr,ht'⟩,⟨htu,v,hu,hv⟩,⟨htz,w,hz,hw⟩⟩

def endRow : List Move → V
  | [] => ⟨0,0,1⟩
  | m::l => (endRow l).row (turn m)

lemma end_props (l : List Move) : dual (endRow l) = ((3:ℤ)^l.length)^2 ∧
    (endRow l).y % 3 ≠ 0 ∧ ((endRow l).b+(endRow l).y) % 3 ≠ 0 := by
  induction l with
  | nil => decide
  | cons a l ih =>
    rw [endRow]
    exact ⟨by rw [coeff,ih.1,List.length_cons,pow_succ]; ring,unit a _ ih.2⟩

lemma Walk.dvd (h : Walk n v l) : (3:ℤ)^l.length ∣ (endRow l).dot v := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    obtain ⟨_,u,he,hu⟩ := h
    rw [endRow,List.length_cons,pow_succ',V.dot_row,he,V.dot_scale]
    exact mul_dvd_mul_left _ (ih hu)

lemma Walk.close (hv : Walk n v l) (hw : Walk n w l) :
    (3:ℤ)^(l.length+1) ∣ 6*(n:ℤ)+1-innerQ v w := by
  have h := cross_dvd hv.dvd hw.dvd (end_props l).2.1 (end_props l).1
  have h₁ := mul_dvd_mul_left (3:ℤ) h
  rw [← pow_succ',← gram_cross,hv.source.1,hw.source.1,← sq,sq_sub_sq] at h₁
  have h₂ : (6 * (n:ℤ)+1 + innerQ v w) % 3 ≠ 0 := by have := inner_mod hv.source hw.source; omega
  exact (primeToThree h₂).pow_left.dvd_of_dvd_mul_left h₁

lemma four_near (hv : Point n v) (hw : Point n w)
    (hs : ∃ s, residue v s ∧ residue w s) : (4:ℤ) ∣ 6*(n:ℤ)+1-innerQ v w := by
  obtain ⟨s,ha,hb⟩ := hs
  have h : v.x % 2 = w.x % 2 ∧ (v.x+v.b) % 4 = (w.x+w.b) % 4 := by
    cases s <;> simp only [residue] at ha hb <;> omega
  have hy := y_parity hv hw h.1 (by omega)
  obtain ⟨u,t,he,hf⟩ := decompose hv hw
  rw [← (lengths hv hw he hf).2.1]
  have hx : (2:ℤ) ∣ t.x ∧ (2:ℤ) ∣ t.b ∧ (2:ℤ) ∣ t.y := by
    simp only [lift,V.plus,V.scale,V.mk.injEq] at he hf
    omega
  obtain ⟨u',hu⟩ := scale_iff.mp hx
  rw [hu,eu_scale]
  exact dvd_mul_right _ _

def Match (n k : ℕ) (v w : V) :=
  (∃ s, residue v s ∧ residue w s) ∧
    ∃ l : List Move, l.length = k ∧ Walk n v l ∧ Walk n w l

lemma Match.left (h : Match n k v w) : Point n v := by
  obtain ⟨_,l,_,hv,_⟩ := h
  exact hv.source

lemma Match.right (h : Match n k v w) : Point n w := by
  obtain ⟨_,l,_,_,hw⟩ := h
  exact hw.source

lemma Match.multiple (h : Match n k v w) :
    (12:ℤ)*3^k ∣ 6*(n:ℤ)+1-innerQ v w := by
  obtain ⟨hs,l,rfl,hv,hw⟩ := h
  rw [show (12:ℤ)*3^l.length = 4*3^(l.length+1) by rw [pow_succ]; ring]
  exact (show IsCoprime (4:ℤ) 3 from ⟨1,-1,by decide⟩).pow_right.mul_dvd
    (four_near hv.source hw.source hs) (hv.close hw)

lemma Match.lift (h : Match n k v w) (hb : backward v = backward w) :
    ∃ u z, Match n (k+1) u z ∧ innerQ u z = innerQ v w ∧
      (∃ a, (turn a).act u = V.scale 3 v) ∧ ∃ b, (turn b).act z = V.scale 3 w := by
  obtain ⟨hs,l,rfl,hv,hw⟩ := h
  obtain ⟨u,z,a,hu,hz,h₀,hm,hn⟩ := extend_back hv hw hs hb
  exact ⟨u,z,⟨h₀,a::l,rfl,hm,hn⟩,turn_inner hu hz,⟨a,hu⟩,a,hz⟩


variable {ι : Type*} {h d j : ℕ}

theorem by_length [Fintype ι] (v w : ι → V) (hs : Squarefree (6*n+1))
    (hh : 0 < h) (hd : 0 < d) (hn : 6*n+1 = h + 6*3^j*d) (h₃ : ¬3 ∣ d)
    (hm : ∀ i, Match n k (v i) (w i))
    (hx : ∀ i, 6*(n:ℤ)+1 - innerQ (v i) (w i) = 12*3^j*d)
    (hi : ∀ i l, v i = v l → w i = w l → i = l) (L : ℕ) (hl : k + L = j+1) :
    Fintype.card ι ≤ L * (2 * (oddDiv h).card * (oddDiv d).card) := by
  classical
  induction L generalizing k ι with
  | zero =>
    rw [zero_mul,Nat.le_zero]
    refine Fintype.card_eq_zero_iff.mpr ⟨fun i => ?_⟩
    have he := (hm i).multiple
    rw [hx,show k = j+1 by omega,pow_succ,← mul_assoc] at he
    have ht : (3:ℤ) ∣ d := (mul_dvd_mul_iff_left (by positivity : (12:ℤ)*3^j ≠ 0)).mp he
    exact h₃ (by exact_mod_cast ht)
  | succ L ih =>
    let P (i : ι) := backward (v i) = backward (w i)
    have hneq : Fintype.card {i // ¬P i} ≤ 2 * (oddDiv h).card * (oddDiv d).card := by
      exact fixed (fun i : {i // ¬P i} => v i.val) (fun i => w i.val) hs
        (fun i => (hm _).left) (fun i => (hm _).right) hh hd hn (fun i => (hm _).1)
        (fun i => i.property) (fun i => hx _) (fun i l h t => Subtype.ext (hi _ _ h t))
    choose u z hmatch hinner hu hz using fun i : {i // P i} => (hm i.val).lift i.property
    have helper {f t : {i // P i} → V} (hf : ∀ i, Point n (f i))
        (ht : ∀ i, ∃ a, (turn a).act (f i) = V.scale 3 (t i))
        (i r : {i // P i}) (hir : f i = f r) : t i = t r := by
      obtain ⟨_,he⟩ := ht i
      obtain ⟨_,hg⟩ := ht r
      rw [hir] at he
      exact (determined (hf r) he hg).2
    have heq : Fintype.card {i // P i} ≤ L * (2 * (oddDiv h).card * (oddDiv d).card) := by
      refine ih u z hmatch (fun i => by rw [hinner]; exact hx _) ?_ (by omega)
      intro i r a b
      exact Subtype.ext (hi _ _ (helper (fun i => (hmatch i).left) hu i r a)
        (helper (fun i => (hmatch i).right) hz i r b))
    rw [Fintype.card_subtype_compl] at hneq
    rw [Nat.succ_mul]
    omega

lemma divide_pow (x y a b : ℕ) (hx : ¬3 ∣ x) (hy : ¬3 ∣ y)
    (he : 3^a*x = 3^b*y) : a = b ∧ x = y := by
  have side {x y a b : ℕ} (h : ¬3 ∣ x) (he : 3^a*x = 3^b*y) : b ≤ a := by
    by_contra! lt
    have hr : 3^(a+1) ∣ 3^a*x := by
      rw [he]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ lt) _
    rw [pow_succ] at hr
    exact h ((mul_dvd_mul_iff_left (by positivity : (3:ℕ)^a ≠ 0)).mp hr)
  have h := Nat.le_antisymm (side hy he.symm) (side hx he)
  subst b
  exact ⟨rfl,mul_left_cancel₀ (by positivity) he⟩

lemma oddDiv_mul (e : ℕ) (hd : 0 < d) (hn : ¬3 ∣ d) :
    (e+1)*(oddDiv d).card ≤ (oddDiv (3^e*d)).card := by
  let f (u : ℕ × ℕ) := 3^u.1 * u.2
  have h (z : ℕ × ℕ) (hz : z ∈ range (e+1) ×ˢ oddDiv d) :
      z.1 ≤ e ∧ z.2 ∣ d ∧ ¬2 ∣ z.2 ∧ ¬3 ∣ z.2 := by
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    obtain ⟨hh,he⟩ := mem_filter.mp hr
    have h₀ := Nat.dvd_of_mem_divisors hh
    exact ⟨Nat.le_of_lt_succ (mem_range.mp hl),h₀,he,fun t => hn (t.trans h₀)⟩
  rw [← card_range (e+1),← card_product]
  apply card_le_card_of_injOn f
  · intro z hz
    obtain ⟨h₁,h₂,h₃,_⟩ := h z hz
    apply mem_filter.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul (pow_dvd_pow 3 h₁) h₂,by positivity⟩,?_⟩
    exact fun hh => (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow
      ((Nat.prime_two.dvd_mul.mp hh).resolve_right h₃))
  · intro z hz t ht he
    exact Prod.ext (divide_pow z.2 t.2 z.1 t.1 (h z hz).2.2.2 (h t ht).2.2.2 he).1
      (divide_pow z.2 t.2 z.1 t.1 (h z hz).2.2.2 (h t ht).2.2.2 he).2

theorem path_pair_bound [Fintype ι] (v w : ι → V) (hs : Squarefree (6*n+1))
    (hh : 0 < h) (hd : 0 < d) (hn : 6*n+1 = h + 6*3^k*d)
    (hm : ∀ i, Match n k (v i) (w i))
    (hx : ∀ i, 6*(n:ℤ)+1 - innerQ (v i) (w i) = 12*3^k*d)
    (hi : ∀ i l, v i = v l → w i = w l → i = l) :
    Fintype.card ι ≤ 2 * (oddDiv h).card * (oddDiv d).card := by
  obtain ⟨e,a,h₃,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd.ne' 3 (by decide)
  have ha : 0 < a := by by_contra! le; rw [he,show a=0 by omega,mul_zero] at hd; omega
  have h₁ : 6*n+1 = h + 6*3^(k+e)*a := by rw [hn,he,pow_add]; ring
  have h₂ (i : ι) : 6*(n:ℤ)+1 - innerQ (v i) (w i) = 12*3^(k+e)*a := by
    rw [hx,he,pow_add]; push_cast; ring
  apply (by_length v w hs hh ha h₁ h₃ hm h₂ hi (e+1) (by omega)).trans
  rw [mul_left_comm,he]
  exact Nat.mul_le_mul_left _ (oddDiv_mul _ ha h₃)

end Polygonal456.Grid
end

section
/-! Two-sided words viewed from a point half way along a walk. -/

namespace Polygonal456.Sky
open Polygonal345 Plane Grid Route Move State

def swap : State → State
  | A => A
  | C => C
  | B => D
  | D => B

def conjugate : Move → Move
  | Z => Z
  | U => W
  | W => U

lemma swap_swap (s : State) : swap (swap s) = s := by cases s <;> rfl

lemma conjugate_inj : Function.Injective conjugate := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

lemma K_K (v : V) : K (K v) = v := by simp [K]
lemma J_J (v : V) : J (J v) = v := by simp [J]

variable {n i j : ℕ} {v w x y : V} {s : State} {l r : List Move}

lemma stateK (h : residue v s) : residue (K v) (swap s) := by
  cases s <;> simp only [K,residue,swap] at * <;> omega

lemma stateJ (h : residue v s) : residue (J v) (swap s) := by
  cases s <;> simp only [J,residue,swap] at * <;> omega

lemma walkJ (h : Walk n v l) : Walk n (J v) (l.map conjugate) := by
  induction l generalizing v with
  | nil => exact pointJ h
  | cons a l ih =>
    obtain ⟨hv,z,he,hz⟩ := h
    refine ⟨pointJ hv,J z,?_,ih hz⟩
    cases a <;> simp only [turn,conjugate,mat,M.act,V.dot,V.scale,J,V.mk.injEq] at * <;> omega

def Line (n : ℕ) (v : V) : List Move → V → Prop
  | [],w => Point n v ∧ v = w
  | a::l,w => Point n v ∧ ∃ z, (turn a).act v = V.scale 3 z ∧ Line n z l w

lemma Line.start (h : Line n v l w) : Point n v := by cases l <;> exact h.1

lemma Line.finish (h : Line n v l w) : Point n w := by
  induction l generalizing v with
  | nil => exact h.2 ▸ h.1
  | cons _ _ ih => obtain ⟨_,_,_,h'⟩ := h;exact ih h'

lemma line_of (h : Walk n v l) : ∃ w, Line n v l w := by
  induction l generalizing v with
  | nil => exact ⟨v,h,rfl⟩
  | cons _ _ ih =>
    obtain ⟨hv,z,he,hz⟩ := h
    obtain ⟨w,hw⟩ := ih hz
    exact ⟨w,hv,z,he,hw⟩

lemma Line.chain (h : Line n v l w) (hh : Walk n w r) : Walk n v (l++r) := by
  induction l generalizing v with
  | nil => rw [List.nil_append,h.2];exact hh
  | cons _ _ ih =>
    obtain ⟨hv,z,he,hz⟩ := h
    exact ⟨hv,z,he,ih hz⟩

lemma Line.back (h : Line n v l w) : Walk n (K w) l.reverse := by
  suffices ∀ r, Walk n (K v) r → Walk n (K w) (l.reverse ++ r) by
    simpa using this [] (pointK h.start)
  induction l generalizing v with
  | nil => intro r hh;rw [List.reverse_nil,List.nil_append,← h.2];exact hh
  | cons a l ih =>
    intro r hh
    obtain ⟨_,z,he,hz⟩ := h
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih hz _ ⟨pointK hz.start,K v,Grid.reverse he,hh⟩

lemma Line.agree (h : Line n v l w) (g : Line n x l y)
    (hh : ∃ s, residue w s ∧ residue y s) :
    (∃ s, residue v s ∧ residue x s) ∧ innerQ v x = innerQ w y := by
  induction l generalizing v x with
  | nil => rw [h.2,g.2];exact ⟨hh,rfl⟩
  | cons a l ih =>
    obtain ⟨hv,z,he,hz⟩ := h
    obtain ⟨hx,t,hf,ht⟩ := g
    obtain ⟨⟨s,hs,hs'⟩,hi⟩ := ih hz ht
    obtain ⟨i,hi'⟩ := initial hv
    obtain ⟨j,hj'⟩ := initial hx
    have hij : i = j := by
      rw [← Site.prior_advance i a,← Site.prior_advance j a,
        stated (advance_ok hi' he) hs,stated (advance_ok hj' hf) hs']
    subst j
    exact ⟨⟨i,hi',hj'⟩,(turn_inner he hf).trans hi⟩

end Polygonal456.Sky
end

section
/-! Two neighbors above a split prime. Parametrize the isotropic
conic in the three-square coordinates, using a solution to
r² + t² = −1 in the residue field. -/

namespace Polygonal456.PlaneTest
open Polygonal345 Plane Grid Polygonal456.Frame Sieve

def form (p i : ℕ) (a b c : ℤ) :=
  if i = p then a else a*i^2 + 2*b*i + c

variable {p i n : ℕ} {r t a b c d : ℤ} {v : V}

lemma root_at {p : ℕ} [Fact p.Prime] {y : ZMod p}
    (he : a*y^2+2*b*y+c = (0:ZMod p)) : (p:ℤ) ∣ form p y.val a b c := by
  rw [form,ite_eq_right (ZMod.val_lt y).ne,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rwa [ZMod.natCast_zmod_val]

lemma roots (hp : p.Prime) (h₂ : 2 < p) (hd : ¬(p:ℤ) ∣ d)
    (he : (p:ℤ) ∣ b^2-a*c-d^2) :
    ∃ i j, i ≤ p ∧ j ≤ p ∧ i ≠ j ∧ (p:ℤ) ∣ form p i a b c ∧ (p:ℤ) ∣ form p j a b c := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd he
  push_cast at he
  have h2 : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp
      (Nat.not_dvd_of_pos_of_lt (by decide) h₂))
  by_cases ha : (a:ZMod p) = 0
  · have hb : (b:ZMod p) ≠ 0 := by
      intro h
      apply (pow_ne_zero 2 hd)
      linear_combination (norm:=ring) -he - (c:ZMod p)*ha + (b:ZMod p)*h
    let y := -(c:ZMod p)/(2*b)
    refine ⟨p,y.val,le_rfl,(ZMod.val_lt y).le,(ZMod.val_lt y).ne',?_,root_at ?_⟩
    · simpa [form] using (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    · rw [ha,zero_mul,zero_add]
      unfold y
      field_simp
      ring
  · let x := ((d:ZMod p)-b)/a
    let y := (-(d:ZMod p)-b)/a
    refine ⟨x.val,y.val,(ZMod.val_lt _).le,(ZMod.val_lt _).le,?_,root_at ?_,root_at ?_⟩
    · intro hh
      have h := ZMod.val_injective p hh
      unfold x y at h
      field_simp at h
      apply mul_ne_zero h2 hd
      linear_combination h
    · unfold x
      field_simp
      linear_combination -he
    · unfold y
      field_simp
      linear_combination -he

def standard : M := ⟨⟨1,-1,2⟩,⟨1,1,-2⟩,⟨0,-2,-2⟩⟩

def normal (p : ℕ) (r t : ℤ) (i : ℕ) : V :=
  (V.mk (form p i (-r) (-t) r) (form p i (-t) r t) (form p i 1 0 1)).row standard

lemma normal_dot (p i : ℕ) (r t : ℤ) (v : V) :
    let x := (lift v).x
    let y := (lift v).b
    let z := (lift v).y
    (normal p r t i).dot v =
      form p i (z-r*x-t*y) (r*y-t*x) (z+r*x+t*y) := by
  have hl : standard.act v = lift v := by
    simp only [M.act,standard,lift,V.mk.injEq,V.dot]
    exact ⟨by ring,by ring,by ring⟩
  dsimp only
  rw [normal,V.dot_row,hl,V.dot]
  unfold form
  split <;> ring

lemma two_planes (hp : p.Prime) (h₂ : 2 < p) (ht : (p:ℤ) ∣ r^2+t^2+1)
    (hs : ¬NoSplit (6*n+1) p) (hv : Point n v) :
    ∃ i j, i ≤ p ∧ j ≤ p ∧ i ≠ j ∧
      (p:ℤ) ∣ (normal p r t i).dot v ∧ (p:ℤ) ∣ (normal p r t j).dot v := by
  obtain ⟨⟨d,hd⟩,hn⟩ := not_imp.mp hs
  have h₀ : ¬(p:ℤ) ∣ d := by
    intro h
    have hh := dvd_sub hd (dvd_pow h (by decide : (2:ℕ) ≠ 0))
    rw [add_sub_cancel_left] at hh
    have : p ∣ 2*(6*n+1) := by exact_mod_cast hh
    exact hn ((hp.dvd_mul.mp this).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) h₂))
  simp only [normal_dot]
  apply roots hp h₂ h₀
  have hl : (lift v).dot (lift v) = 2*((6*n+1:ℕ):ℤ) := by
    rw [lift_dot]
    push_cast
    rw [← hv.1]
    simp only [innerQ,Q,sq,mul_assoc]
  obtain ⟨u,hu⟩ := ht
  obtain ⟨w,hw⟩ := hd
  unfold V.dot at hl
  refine ⟨u*((lift v).x^2+(lift v).b^2)-w,?_⟩
  linear_combination ((lift v).x^2+(lift v).b^2)*hu - hl - hw

end Polygonal456.PlaneTest
end

section
/-! Exact certificates of emptiness for intersections of unions of sectors.
A terminal instruction gives four row indices. The signed minors of those
rows provide a nonzero, nonnegative linear dependence. Three coordinate
rows may be used for padding with coefficient zero. -/

namespace Polygonal456.Grid
open Polygonal345 Plane Route Route.Move Route.State

abbrev Wall := V × V
abbrev Gate := Wall × Wall

def Wall.meets (v : V) (a : Wall) := 0 < a.1.dot v ∧ 0 < a.2.dot v
def Gate.meets (v : V) (f : Gate) := Wall.meets v f.1 ∨ Wall.meets v f.2

def walls : State → Gate
  | A => ((⟨1,1,0⟩,⟨1,1,0⟩),(⟨1,-1,0⟩,⟨1,-1,0⟩))
  | C => ((⟨1,3,0⟩,⟨1,-3,0⟩),(⟨-1,-1,0⟩,⟨-1,1,0⟩))
  | B => ((⟨1,3,0⟩,⟨1,1,0⟩),(⟨1,-3,0⟩,⟨-1,1,0⟩))
  | D => ((⟨1,-3,0⟩,⟨1,-1,0⟩),(⟨1,3,0⟩,⟨-1,-1,0⟩))

def project (m : M) (f : Gate) : Gate :=
  ((f.1.1.row m,f.1.2.row m),(f.2.1.row m,f.2.2.row m))

def gates (s : State) (m : M) : List Move → List Gate
  | [] => [project m (walls s)]
  | t::l => project m (walls s) :: gates (advance s t) ((turn t).prod m) l

variable {v w : V} {n : ℕ} {s : State} {m : M} {d : ℤ} {l : List Move}
  {g : Scheme} {z : Site} {f : Gate}

lemma project_meets (hs : sector w s) (he : m.act v = V.scale d w) (hd : 0 < d) :
    Gate.meets v (project m (walls s)) := by
  simp only [Gate.meets,Wall.meets,project,V.dot_row,he,V.dot_scale,mul_pos_iff_of_pos_left hd]
  cases s <;> simp only [walls,sector,V.dot] at hs ⊢ <;> omega

lemma gates_meet (hn : ¬Has n) (hw : Walk n w l) (hs : residue w s)
    (he : m.act v = V.scale d w) (hd : 0 < d) (hf : f ∈ gates s m l) :
    Gate.meets v f := by
  induction l generalizing w s m d with
  | nil =>
    rw [gates,List.mem_singleton] at hf
    exact hf.symm ▸ project_meets (confined hn hw.source hs) he hd
  | cons t l ih =>
    rw [gates,List.mem_cons] at hf
    rcases hf with rfl|hf
    · exact project_meets (confined hn hw.source hs) he hd
    obtain ⟨_,u,ht,hu⟩ := hw
    have he' : ((turn t).prod m).act v = V.scale (d*3) u := by
      rw [prod_act,he,act_scale,ht]
      simp only [V.scale,mul_assoc]
    exact ih hu (advance_ok hs ht) he' (by positivity) hf

def obstruction (g : Scheme) (z : Site) :=
  gates z.s (scalar 1) z.w ++
    (gates (g.side z.i z.s) (g.M z.i) (g.converted z.i z.w) ++
     gates (g.side z.j z.s) (g.M z.j) (g.converted z.j z.w))

lemma obstruction_meets (hn : ¬Has n) (hg : g.Laws) (hv : Site.TrueAt g n v z)
    (hf : f ∈ obstruction g z) : Gate.meets v f := by
  have aux (i : ℕ) (hi : i < g.κ) (h : g.Touch v i)
      (he : f ∈ gates (g.side i z.s) (g.M i) (g.converted i z.w)) : Gate.meets v f := by
    obtain ⟨u,hu⟩ := scale_iff.mp h
    exact gates_meet hn (hg.convert (by omega) hv.1 hu) (hg.sides _ hi _ _ _ hv.2.1 hu)
      hu hg.pos he
  simp only [obstruction,List.mem_append] at hf
  rcases hf with hf|hf|hf
  · exact gates_meet hn hv.1 hv.2.1 (scalar_act 1 v) (by decide) hf
  · exact aux _ (Scheme.order hv.2.2) hv.2.2.2.2.1 hf
  · exact aux _ hv.2.2.2.1 hv.2.2.2.2.2 hf

def det (x y z : V) := (cross x y).dot z

lemma dependence (x y z t u : V) :
    det y z t * x.dot u + det z x t * y.dot u + det x y t * z.dot u +
    det y x z * t.dot u = 0 := by
  simp only [det,cross,V.dot]
  ring

def pickRow (rs : List V) (i : ℕ) : V :=
  if i = 0 then ⟨1,0,0⟩ else if i = 1 then ⟨0,1,0⟩ else if i = 2 then ⟨0,0,1⟩
  else rs[i-3]?.getD ⟨0,0,0⟩

def okPos (rs : List V) (a : ℕ) (d : ℤ) : Bool :=
  decide (0 < d ∧ 3 ≤ a ∧ a < rs.length + 3)

def okNonneg (rs : List V) (a : ℕ) (d : ℤ) : Bool := (d == 0) || okPos rs a d

def finish (rs : List V) (a b c d : ℕ) : Bool :=
  let x := pickRow rs a
  let y := pickRow rs b
  let z := pickRow rs c
  let t := pickRow rs d
  okPos rs a (det y z t) && okNonneg rs b (det z x t) &&
    okNonneg rs c (det x y t) && okNonneg rs d (det y x z)

def interior (rs : List V) (v : V) := ∀ r ∈ rs, 0 < r.dot v

variable {rs : List V} {a b c e : ℕ}

lemma pos_part (hr : interior rs v) (hp : okPos rs a d = true) :
    0 < d * (pickRow rs a).dot v := by
  obtain ⟨hd,ha,hb⟩ := of_decide_eq_true hp
  have h : a-3 < rs.length := by omega
  apply mul_pos hd
  simp only [pickRow,ite_eq_right (show a ≠ 0 by omega),ite_eq_right (show a ≠ 1 by omega),
    ite_eq_right (show a ≠ 2 by omega),List.getElem?_eq_getElem h,Option.getD_some]
  exact hr _ (List.getElem_mem _)

lemma nn_part (hr : interior rs v) (hp : okNonneg rs a d = true) :
    0 ≤ d * (pickRow rs a).dot v := by
  rw [okNonneg,Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with rfl|hp
  · simp
  · exact (pos_part hr hp).le

lemma finish_false (hr : interior rs v) : finish rs a b c e = false := by
  by_contra! h
  have hp : finish rs a b c e = true := by simpa only [Bool.not_eq_false] using h
  simp only [finish,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hp
  have h := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (pos_part hr h₁) (nn_part hr h₂)) (nn_part hr h₃)) (nn_part hr h₄)
  rw [dependence] at h
  exact h.false


def attach (r : Wall) (rs : List V) := r.1::r.2::rs

lemma inside (hr : interior rs v) {w : Wall} (hw : Wall.meets v w) :
    interior (attach w rs) v := by
  intro r h
  simp only [attach,List.mem_cons] at h
  rcases h with rfl|rfl|h
  · exact hw.1
  · exact hw.2
  · exact hr _ h

/-- Read a tree in preorder from the low bits. Zero denotes a leaf followed
by the four row indices. A positive instruction splits on the two sectors
of the specified gate. -/
def readTree (L : List Gate) : ℕ → List V → ℕ → Option ℕ
  | 0,_,_ => none
  | h+1,rs,u =>
    if u % 32 = 0 then
      if finish rs (u >>> 5 % 32) (u >>> 10 % 32) (u >>> 15 % 32) (u >>> 20 % 32)
      then some (u >>> 25) else none
    else
      match L[u % 32-1]? with
      | none => none
      | some f =>
        match readTree L h (attach f.1 rs) (u >>> 5) with
        | none => none
        | some y => readTree L h (attach f.2 rs) y

lemma readTree_false {L : List Gate} (hl : ∀ f ∈ L, Gate.meets v f)
    (h : ℕ) (u : ℕ) (hr : interior rs v) : readTree L h rs u = none := by
  induction h generalizing rs u with
  | zero => rfl
  | succ h ih =>
    rw [readTree]
    split
    · rw [finish_false hr]
      rfl
    · split
      · rfl
      · rename_i f he
        rcases hl f (List.mem_of_getElem? he) with hf|hf
        · rw [ih _ (inside hr hf)]
        · split
          · rfl
          · exact ih _ (inside hr hf)

def closed (g : Scheme) (z : Site) (u : ℕ) : Bool :=
  (readTree (obstruction g z) 16 [] u).isSome

theorem not_closed (hn : ¬Has n) (hg : g.Laws) (hz : Site.Realized g n z) (u : ℕ) :
    closed g z u = false := by
  obtain ⟨v,hv⟩ := hz
  unfold closed
  rw [readTree_false (v := v) (fun _ h => obstruction_meets hn hg hv h) _ _
    (by intro r hr; simp at hr)]
  rfl

end Polygonal456.Grid
end

section
/-! A finite verification for simultaneous trajectories.
A positive rank at a site means that it cannot occur. Either this
follows from the angular inequalities, or some other site of strictly
larger rank would have to occur. On surviving full words the certificate
supplies a short integral trajectory with the same letters. -/

namespace Polygonal456.Grid
open Polygonal345 Plane Route Route.Move Route.State

def moves (P : Move → Bool) := P Z && P U && P W
lemma moves_ok {P : Move → Bool} (h : moves P = true) (a : Move) : P a = true := by
  simp only [moves,Bool.and_eq_true] at h
  cases a
  · exact h.1.1
  · exact h.1.2
  · exact h.2

def states (P : State → Bool) := P A && P C && P B && P D
lemma states_ok {P : State → Bool} (h : states P = true) (a : State) : P a = true := by
  simp only [states,Bool.and_eq_true] at h
  cases a
  · exact h.1.1.1
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

def Site.cut (z : Site) : Site := { z with w := z.w.dropLast }
def Site.shifted (g : Scheme) (z : Site) : Site := { z.forward g Z with w := z.w.tail }

lemma Site.TrueAt.cut {g : Scheme} {n : ℕ} {v : V} {z : Site} (h : TrueAt g n v z) :
    TrueAt g n v z.cut := by
  refine ⟨?_,h.2⟩
  simp only [Site.cut,List.dropLast_eq_take]
  exact h.1.take _

lemma Site.TrueAt.shifted {g : Scheme} {n : ℕ} {v : V} {z : Site} (h : TrueAt g n v z)
    (hg : g.Laws) (hw : z.w ≠ []) : Realized g n (z.shifted g) := by
  obtain ⟨s,i,j,w⟩ := z
  cases w with
  | nil => exact (hw rfl).elim
  | cons a l =>
    obtain ⟨⟨_,u,he,hu⟩,hs,hp⟩ := h
    exact ⟨u,hu,advance_ok hs he,hg.pair hp he⟩

def eqV (x y : V) := (x.x == y.x) && (x.b == y.b) && (x.y == y.y)

lemma eqV_ok {x y : V} (h : eqV x y = true) : x = y := by
  cases x; cases y
  simp only [eqV,Bool.and_eq_true,beq_iff_eq,V.mk.injEq] at *
  exact ⟨h.1.1,h.1.2,h.2⟩

structure Certificate where
  depth : ℕ
  bound : ℤ
  pull : ℕ → Move → ℕ
  code : Site → ℕ
  tree : ℕ → ℕ
  axis : ℕ → V

namespace Certificate

def rank (c : Certificate) (z : Site) := c.code z % 256
def mode (c : Certificate) (z : Site) := (c.code z >>> 8) % 8
def payload (c : Certificate) (z : Site) := c.code z >>> 11
def val (c : Certificate) (z : Site) := c.axis (c.payload z)
def higher (c : Certificate) (z y : Site) := decide (c.rank z < c.rank y)
def byPartner (c : Certificate) (g : Scheme) (z : Site) (i : ℕ) :=
  (List.range g.κ).all fun j => j == g.inv i % g.κ || c.higher z (z.neighbor g i j)

def lose (c : Certificate) (g : Scheme) (z : Site) : Bool :=
  match c.mode z with
  | 1 => c.higher z z.cut
  | 2 => !z.w.isEmpty && c.higher z (z.shifted g)
  | 3 => closed g z (c.tree (c.payload z))
  | 4 => !z.w.isEmpty && moves fun a => c.higher z (z.forward g a)
  | 5 => !z.w.isEmpty && moves fun a => c.higher z (z.previous c.pull a)
  | 6 => c.byPartner g z z.i
  | 7 => c.byPartner g z z.j
  | _ => false

def keep (c : Certificate) (g : Scheme) (z : Site) : Bool :=
  (z.w.length != c.depth) ||
    (let v := c.val z
     let q := Q v.x v.b v.y
     decide (0 < q ∧ q < c.bound) &&
       moves fun a => let y := z.forward g a
                      (c.rank y != 0) || eqV ((turn (z.w.headD Z)).act v) (V.scale 3 (c.val y)))

def check (c : Certificate) (g : Scheme) (z : Site) : Bool :=
  if c.rank z = 0 then c.keep g z else c.lose g z

def words (P : List Move → Bool) (r : List Move → ℕ) : ℕ → List Move → Bool
  | 0,l => P l
  | d+1,l => P l && ((r l != 0) || moves fun a => words P r d (l ++ [a]))

lemma words_ok {P : List Move → Bool} {d : ℕ} {l : List Move}
    {r : List Move → ℕ} (hr : ∀ a b, r a ≠ 0 → r (a++b) = r a)
    (h : words P r d l = true) (w : List Move) (hw : w.length ≤ d) :
    ∃ u, u <+: l++w ∧ P u = true ∧ r (l++w) = r u ∧ (r u = 0 → u = l++w) := by
  induction d generalizing l w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    rw [List.append_nil]
    exact ⟨_,List.prefix_refl _,h,rfl,fun _ => rfl⟩
  | succ d ih =>
    rw [words,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne] at h
    rcases h with ⟨hp,hn|ht⟩
    · exact ⟨l,⟨w,rfl⟩,hp,hr _ _ hn,fun h => (hn h).elim⟩
    cases w with
    | nil =>
      rw [List.append_nil]
      exact ⟨_,List.prefix_refl _,hp,rfl,fun _ => rfl⟩
    | cons a w =>
      have := ih (moves_ok ht a) w (by simpa using hw)
      simpa only [List.append_assoc,List.singleton_append] using this

def row (c : Certificate) (g : Scheme) (s : State) (i j : ℕ) : Bool :=
  words (fun w => c.check g ⟨s,i,j,w⟩) (fun w => c.rank ⟨s,i,j,w⟩) c.depth []

def verify (c : Certificate) (g : Scheme) : Bool :=
  states fun s => (List.range g.κ).all fun j => (List.range j).all fun i => c.row g s i j

variable {n : ℕ} {g : Scheme} {c : Certificate} {z : Site} {v : V}

def Inverse (c : Certificate) (g : Scheme) :=
  ∀ i, i < g.κ → ∀ t, c.pull (g.succ i t) t = i

def Stable (c : Certificate) :=
  ∀ s i j a b, c.rank ⟨s,i,j,a⟩ ≠ 0 → c.rank ⟨s,i,j,a++b⟩ = c.rank ⟨s,i,j,a⟩

def locate (read : ℕ → Move → ℕ) : ℕ → List Move → ℕ
  | u, [] => u
  | u, a::w => if u % 256 = 0 then locate read (read (u >>> 11) a) w else u

lemma locate_eq (read : ℕ → Move → ℕ) (u : ℕ) (a b : List Move)
    (h : locate read u a % 256 ≠ 0) :
    locate read u (a++b) % 256 = locate read u a % 256 := by
  induction a generalizing u with
  | nil =>
    cases b with
    | nil => rfl
    | cons t l =>
      change u % 256 ≠ 0 at h
      simp only [List.nil_append,locate,ite_eq_right h]
  | cons t a ih =>
    rw [List.cons_append,locate,locate]
    rw [locate] at h
    split at h <;> rename_i hu
    · rw [ite_eq_left hu,ite_eq_left hu]
      exact ih _ h
    · rw [ite_eq_right hu,ite_eq_right hu]

lemma valid (hc : c.Stable ∧ c.verify g = true) (hz : Site.Realized g n z)
    (h : z.w.length ≤ c.depth) :
    ∃ y, Site.Realized g n y ∧ y.w.length ≤ c.depth ∧ c.check g y = true ∧
      c.rank z = c.rank y ∧ (c.rank y = 0 → y = z) := by
  obtain ⟨v,hv⟩ := hz
  have h₁ := List.all_eq_true.mp (states_ok hc.2 z.s) z.j (List.mem_range.mpr hv.2.2.2.1)
  have h₂ := List.all_eq_true.mp h₁ z.i (List.mem_range.mpr hv.2.2.1)
  unfold row at h₂
  obtain ⟨u,hu,hp,he,hh⟩ := words_ok (hc.1 z.s z.i z.j) h₂ z.w h
  rw [List.nil_append] at hu he hh
  have ht : Walk n v u := by
    have h' := hv.1.take u.length
    obtain ⟨l,hl⟩ := hu
    rw [← hl,List.take_left] at h'
    exact h'
  exact ⟨⟨z.s,z.i,z.j,u⟩,⟨v,ht,hv.2⟩,hu.length_le.trans h,hp,he,
    fun h => by rw [hh h]⟩

def Greater (c : Certificate) (g : Scheme) (n : ℕ) (z : Site) :=
  ∃ y, Site.Realized g n y ∧ y.w.length ≤ z.w.length ∧ c.rank z < c.rank y

lemma viaPartner (hg : g.Laws) (hr : g.Regular n) (hv : Site.TrueAt g n v z)
    {i : ℕ} (hi : i = z.i ∨ i = z.j) (h : c.byPartner g z i = true) :
    c.Greater g n z := by
  obtain ⟨j,hj,hh,hz⟩ := hv.neighbor hg hr i hi
  have ht := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  rw [Bool.or_eq_true,beq_iff_eq] at ht
  exact ⟨_,hz,(g.converted_length i _).le,of_decide_eq_true (ht.resolve_left hh)⟩

lemma rises (hg : g.Laws) (hr : g.Regular n) (hi : c.Inverse g) (hn : ¬Has n)
    (hz : Site.Realized g n z) (h : c.lose g z = true) : c.Greater g n z := by
  obtain ⟨v,hv⟩ := hz
  unfold lose at h
  split at h
  · exact ⟨_,⟨v,hv.cut⟩,by simp [Site.cut],of_decide_eq_true h⟩
  · simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
    exact ⟨_,hv.shifted hg h.1,by simp [Site.shifted],of_decide_eq_true h.2⟩
  · rw [not_closed hn hg ⟨v,hv⟩] at h
    contradiction
  · simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
    obtain ⟨u,t,_,hu⟩ := hv.forward hg h.1
    have := List.length_pos_iff.mpr h.1
    exact ⟨_,⟨u,hu⟩,by simp only [Site.forward,List.length_append,List.length_tail,
      List.length_singleton]; omega,of_decide_eq_true (moves_ok h.2 t)⟩
  · simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h
    obtain ⟨t,hu⟩ := hv.previous hg hr hi
    have := List.length_pos_iff.mpr h.1
    exact ⟨_,hu,by simp only [Site.previous,List.length_cons,List.length_dropLast]; omega,
      of_decide_eq_true (moves_ok h.2 t)⟩
  · exact viaPartner hg hr hv (.inl rfl) h
  · exact viaPartner hg hr hv (.inr rfl) h
  · contradiction

lemma live {z : Site} (hg : g.Laws) (hr : g.Regular n) (hi : c.Inverse g) (hn : ¬Has n)
    (hc : c.Stable ∧ c.verify g = true) (hz : Site.Realized g n z) (hw : z.w.length ≤ c.depth) :
    c.rank z = 0 := by
  by_contra h
  obtain ⟨y,hy,hl,hcheck,he,_⟩ := valid hc hz hw
  rw [check,ite_eq_right (he ▸ h : c.rank y ≠ 0)] at hcheck
  obtain ⟨u,hu,hu',hu₀⟩ := rises hg hr hi hn hy hcheck
  rw [← he] at hu₀
  exact (lt_of_le_of_lt (Nat.zero_le _) hu₀).ne'
    (live hg hr hi hn hc hu (hu'.trans hl))
termination_by 256 - c.rank z
decreasing_by
  unfold rank at *
  omega

def relation (c : Certificate) (g : Scheme) (n : ℕ) (x y : V) :=
  ∃ r : Site, Site.TrueAt g n x r ∧ r.w.length = c.depth ∧ y = c.val r

lemma parallel (hg : g.Laws) (hr : g.Regular n) (hi : c.Inverse g) (hn : ¬Has n)
    (hc : c.Stable ∧ c.verify g = true) (hd : 0 < c.depth) (hv : Site.TrueAt g n v z)
    (hw : z.w.length = c.depth) :
    (0 < Q (c.val z).x (c.val z).b (c.val z).y ∧ Q (c.val z).x (c.val z).b (c.val z).y < c.bound) ∧
    ∃ i : Move, ∃ x y : V, (turn i).act v = V.scale 3 x ∧
      (turn i).act (c.val z) = V.scale 3 y ∧ c.relation g n x y := by
  have hz : Site.Realized g n z := ⟨v,hv⟩
  obtain ⟨u,_,_,hp,he,hh⟩ := valid hc hz hw.le
  have hrank := live hg hr hi hn hc hz hw.le
  rw [hh (he.symm.trans hrank),check,ite_eq_left hrank,keep] at hp
  simp only [hw,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hh : 0 < z.w.length := hw ▸ hd
  obtain ⟨x,a,he,hx⟩ := hv.forward hg (List.length_pos_iff.mp hh)
  have hu : (z.forward g a).w.length = c.depth := by
    simp only [Site.forward,List.length_append,List.length_singleton,List.length_tail]
    omega
  have ha := moves_ok hp.2 a
  have hl := live hg hr hi hn hc ⟨_,hx⟩ hu.le
  simp only [hl,bne_self_eq_false,Bool.false_or] at ha
  exact ⟨hp.1,_,_,_,he,eqV_ok ha,_,hx,hu,rfl⟩

theorem covers (hg : g.Laws) (hr : g.Regular n) (hi : c.Inverse g) (hc : c.Stable ∧ c.verify g = true)
    (hd : 0 < c.depth) (hs : Squarefree (6*n+1)) (hb : c.bound ≤ 6*(n:ℤ)+1) : Has n := by
  by_contra hn
  have hh : ParallelWalk (c.relation g n) := by
    rintro x _ ⟨z,hz,hw,rfl⟩
    exact (parallel hg hr hi hn hc hd hz hw).2
  obtain ⟨x,b,y,h⟩ := sol_exists n
  let v : V := ⟨x,b,y⟩
  have hv : Point n v := h
  obtain ⟨s,hr'⟩ := initial hv
  obtain ⟨i,j,hp,_⟩ := hr v hv
  obtain ⟨w,hw,ht⟩ := Walk.exists hv c.depth
  let z : Site := ⟨s,i,j,w⟩
  have hz : Site.TrueAt g n v z := ⟨ht,hr',hp⟩
  have hh' := (parallel hg hr hi hn hc hd hz hw).1
  exact no_short hh ⟨z,hz,hw,rfl⟩ hv hs hh'.1 (lt_of_lt_of_le hh'.2 hb)

end Certificate
end Polygonal456.Grid
end

section
/-! A signed count at the prime two. In each exact valuation, two classes
are accepted and their translates by four are rejected. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

structure Lanes where
  a : ℕ → ℕ
  b : ℕ → ℕ
  odd₁ : ∀ j, a j % 2 = 1
  odd₂ : ∀ j, b j % 2 = 1
  sep : ∀ j, a j % 4 ≠ b j % 4

variable {m q r j e d w : ℕ}

def delta (j w d : ℕ) := hit (2^j*8) (2^j*w) d - hit (2^j*8) (2^j*(w+4)) d

def sign (l : Lanes) (j d : ℕ) := delta j (l.a j) d + delta j (l.b j) d

def layer (l : Lanes) (d : ℕ) := (1 + sign l (d.factorization 2) d)/2

lemma delta_off (hw : w % 2=1) (hj : d.factorization 2 ≠ j) : delta j w d = 0 := by
  have aux {x : ℕ} (h : x % 2=1) : ¬d ≡ 2^j*x [MOD 2^j*8] := by
    intro he
    have h₁ := he.of_dvd (show 2^(j+1) ∣ 2^j*8 by rw [pow_succ]; exact mul_dvd_mul_left _ (by decide))
    have hn : ¬2^(j+1) ∣ d := by
      rw [h₁.dvd_iff dvd_rfl,pow_succ,mul_dvd_mul_iff_left (by positivity)]
      omega
    have hd : d ≠ 0 := fun h => hn (h.symm ▸ dvd_zero _)
    have ht : 2^j ∣ d := (he.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hd] at hn ht
    omega
  simp only [delta,hit,ite_eq_right (aux hw),ite_eq_right (aux (x := w+4) (by omega)),sub_self]

lemma delta_eq (j w c : ℕ) :
    delta j w (2^j*c) =
      (if c % 8=w % 8 then 1 else 0) - (if c % 8=(w+4) % 8 then 1 else 0) := by
  have h (x : ℕ) : 2^j*c ≡ 2^j*x [MOD 2^j*8] ↔ c % 8=x % 8 := by
    unfold Nat.ModEq
    rw [Nat.mul_mod_mul_left,Nat.mul_mod_mul_left]
    exact mul_left_cancel_iff_of_pos (by positivity)
  simp only [delta,hit,h]

variable {l : Lanes}

lemma sign_off (l : Lanes) (h : d.factorization 2 ≠ j) : sign l j d = 0 := by
  rw [sign,delta_off (l.odd₁ _) h,delta_off (l.odd₂ _) h,zero_add]

lemma sign_bound (l : Lanes) (d : ℕ) : |sign l (d.factorization 2) d| ≤ 1 := by
  have hh (j c : ℕ) : |sign l j (2^j*c)| ≤ 1 := by
    rw [sign,delta_eq,delta_eq,abs_le]
    have := l.sep j
    split_ifs <;> norm_num
    all_goals omega
  obtain ⟨c,hc⟩ := Nat.ordProj_dvd d 2
  conv_lhs => arg 1;arg 3;rw [hc]
  exact hh _ _

lemma layer_range (l : Lanes) (d : ℕ) : 0 ≤ layer l d ∧ layer l d ≤ 1 := by
  have := abs_le.mp (sign_bound l d)
  unfold layer
  constructor <;> linarith

lemma layer_one (l : Lanes) {c : ℕ} (h : d=2^e*c) (hc : c % 2=1)
    (hl : c % 8 = l.a e % 8 ∨ c % 8 = l.b e % 8) : layer l d = 1 := by
  have he : d.factorization 2 = e := by
    rw [h,Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ c),Nat.prime_two.factorization_pow]
    simp
  rw [layer,he,h,sign,delta_eq,delta_eq]
  have := l.sep e
  split_ifs <;> norm_num
  all_goals omega

lemma part_error (l : Lanes) (d t : ℕ) (hd : 0 < d) :
    |sign l (d.factorization 2) d - ∑ j ∈ range t, sign l j d| ≤ hit (2^t) 0 d := by
  by_cases h : d.factorization 2 < t
  · have he : ∑ j ∈ range t, sign l j d = sign l (d.factorization 2) d :=
      sum_eq_single_of_mem _ (mem_range.mpr h) (fun i _ hi => sign_off l (Ne.symm hi))
    rw [he,sub_self,abs_zero]
    unfold hit
    split <;> norm_num
  have hh : 2^t ∣ d := (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mpr (by omega)
  have he : ∑ j ∈ range t, sign l j d = 0 :=
    sum_eq_zero (fun i hi => sign_off l (by have := mem_range.mp hi;omega))
  have hm : d ≡ 0 [MOD 2^t] := Nat.modEq_zero_iff_dvd.mpr hh
  rw [he,sub_zero,hit,ite_eq_left hm]
  exact sign_bound l d

end Polygonal456.Sieve
end
end

section
noncomputable section
namespace Polygonal456.Sieve
open Finset

variable {m q r j e d w : ℕ}

lemma bound_delta (m r j w : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |mass m q r (delta j w)| ≤ 1 := by
  have h8 : q.Coprime 8 := hc.pow_right 3
  simpa only [mass,delta,sum_sub_distrib] using
    same_period m r (2^j*w) (2^j*(w+4)) hq (by positivity) ((hc.pow_right j).mul_right h8)

lemma bound_sign (l : Lanes) (m r j : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |mass m q r (sign l j)| ≤ 2 := by
  have h := (abs_add_le (mass m q r (delta j (l.a j))) (mass m q r (delta j (l.b j)))).trans
    (add_le_add (bound_delta m r j _ hq hc) (bound_delta m r j _ hq hc))
  simpa only [mass,sign,sum_add_distrib,one_add_one_eq_two] using h

lemma tail_mass (m r t : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    mass m q r (hit (2^t) 0) ≤ (m:ℝ)/q/2^t+1 := by
  rw [mass_hit _ _ _ (hc.pow_right t)]
  have h := mass_one m (Nat.chineseRemainder (hc.pow_right t) r 0).val (mul_pos hq (Nat.two_pow_pos t))
  rw [mass_const,mul_one,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,show (m:ℝ)/((q:ℝ)*2^t)=(m:ℝ)/q/2^t by ring] at h
  linarith [abs_le.mp h]

lemma signs_mass (l : Lanes) (m r t : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |mass m q r (fun i => sign l (i.factorization 2) i)| ≤
      (m:ℝ)/q/2^t+1 + t*2 := by
  let u := cell m q r
  let g (i : ℕ) := ∑ j ∈ range t,sign l j i
  have h₁ : |∑ i ∈ u,(sign l (i.factorization 2) i - g i)| ≤ (m:ℝ)/q/2^t+1 :=
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i hi =>
      part_error l i t (mem_cell.mp hi).1).trans (tail_mass m r t hq hc))
  have h₂ : |∑ i ∈ u,g i| ≤ (t:ℝ)*2 := by
    unfold g
    rw [sum_comm]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,card_range,nsmul_eq_mul,mass,u] using
      sum_le_sum (s := range t) (fun j _ => bound_sign l m r j hq hc)
  rw [sum_sub_distrib] at h₁
  have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  rw [sub_add_cancel] at h
  exact h

theorem binary_mass (l : Lanes) (m r t : ℕ) (hq : 0 < q) (hc : q.Coprime 2) :
    |mass m q r (layer l) - (m:ℝ)/q/2| ≤ ((m:ℝ)/q/2^t)/2 + t + 1 := by
  have h := abs_le.mp (signs_mass l m r t hq hc)
  have h₁ := abs_le.mp (mass_one m r hq)
  simp only [mass,layer,← sum_div,sum_add_distrib,abs_le] at *
  constructor <;> linarith

end Polygonal456.Sieve
end
end

section
/-! Samples with a controlled error from summation by parts. The
extra factors allow a small linear adjustment in the distance. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

variable {M m q r : ℕ} {X α β : ℝ}

def tot (m : ℕ) (g : ℕ → ℝ) := ∑ i ∈ Ioc 0 m, g i

lemma tot_succ (m : ℕ) (g : ℕ → ℝ) :
    tot (m+1) g = tot m g + g (m+1) := by
  have he : Ioc 0 (m+1) = insert (m+1) (Ioc 0 m) := by
    ext i
    simp only [mem_Ioc,mem_insert];omega
  rw [tot,he,sum_insert (by simp),add_comm]
  rfl

lemma tot_zero (g : ℕ → ℝ) : tot 0 g = 0 := by simp [tot]

structure Sample (M : ℕ) (X : ℝ) where
  w : ℕ → ℝ
  nonneg : ∀ i, 0 ≤ w i
  bound : ∀ i, i ≤ M → w i ≤ 1
  total : tot M w = X
  control : ∀ (g : ℕ → ℝ) (b c : ℝ), 0 ≤ b → 0 ≤ c →
    (∀ m : ℕ, |tot m g| ≤ b*m+c) →
    tot M (fun i => w i*g i) ≤ (19*b*X+18*c)/17

def tilt (X : ℝ) (i : ℕ) := (16+((i:ℝ)-1)/X)/17

lemma tilt_positive (hX : 0 < X) {i : ℕ} (hi : 0 < i) : 0 < tilt X i := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have := sub_nonneg.mpr hi'
  unfold tilt
  positivity

def load (S : Sample M X) (q r : ℕ) (g : ℕ → ℝ) := mass M q r (fun i => S.w i*g i)

lemma sample_load (S : Sample M X) (q r : ℕ) (g : ℕ → ℝ)
    {v b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ m, |mass m q r g - v*m| ≤ b*m+c) :
    |load S q r g - v*X| ≤ (19*b*X+18*c)/17 := by
  let f i := (if i ≡ r [MOD q] then g i else 0) - v
  have hf (m : ℕ) : |tot m f| ≤ b*m+c := by
    simpa only [tot,f,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.card_Ioc,
      Nat.sub_zero,mass,cell,mul_comm v] using h m
  have hh := S.control f b c hb hc hf
  have hl := S.control (fun i => -f i) b c hb hc
    (fun m => by simpa only [tot,sum_neg_distrib,abs_neg] using hf m)
  have he : tot M (fun i => S.w i*f i) = load S q r g - v*X := by
    have ht := S.total
    unfold tot at ht
    simp only [tot,f,mul_sub,mul_ite,mul_zero,← sum_filter,sum_sub_distrib,← sum_mul,
      ht,load,mass,cell,mul_comm v]
  simp only [tot,mul_neg,sum_neg_distrib] at hl
  rw [← he,abs_le]
  exact ⟨neg_le.mp hl,hh⟩

lemma load_hit (S : Sample M X) (r s : ℕ) {p : ℕ} (hc : q.Coprime p) (f : ℕ → ℝ) :
    load S q r (fun i => hit p s i * f i) =
      load S (q*p) (Nat.chineseRemainder hc r s).val f := by
  simp only [load,mul_left_comm (S.w _) (hit _ _ _)]
  exact hits M r s hc _

end Polygonal456.Sieve
end
end

section
/-! Summation by parts for a linearly tilted decreasing weight. -/

noncomputable section
namespace Polygonal456.Sieve
open Finset

variable {M m : ℕ} {X b c : ℝ} {f g : ℕ → ℝ}

lemma by_parts (M : ℕ) (hd : Antitone f) (hn : ∀ i, 0 ≤ f i) (hb : f 0 ≤ 1)
    (hc : 0 ≤ c) (h : ∀ m : ℕ, tot m g ≤ c) :
    tot M (fun i => f i * g i) ≤ c := by
  have aux (m : ℕ) :
      tot m (fun i => f i * g i) + f m * (c-tot m g) ≤ c := by
    induction m with
    | zero => simpa only [tot_zero,zero_add,sub_zero] using mul_le_of_le_one_left hc hb
    | succ m ih =>
      rw [tot_succ,tot_succ]
      linarith only [ih, mul_le_mul_of_nonneg_right
        (hd (Nat.le_succ m)) (sub_nonneg.mpr (h m))]
  exact (le_add_of_nonneg_right (mul_nonneg (hn M) (sub_nonneg.mpr (h M)))).trans (aux M)

lemma slope_control (m : ℕ) (hc : 0 ≤ c)
    (h : ∀ m : ℕ, |tot m g| ≤ b*m+c) :
    tot m (fun i => ((i:ℝ)-1)*(g i-3*b)-2*c) ≤ 0 := by
  have aux (n : ℕ) : tot n (fun i => ((i:ℝ)-1)*(g i-3*b)-2*c) ≤
      ((n:ℝ)-1)*(tot n g-(b*n+c)) := by
    induction n with
    | zero => simpa only [tot_zero,Nat.cast_zero,mul_zero,zero_add,zero_sub,neg_mul,one_mul,
        neg_neg] using hc
    | succ n ih =>
      rw [tot_succ,tot_succ,Nat.cast_succ]
      linarith only [ih,(abs_le.mp (h n)).1]
  cases m with
  | zero => exact le_of_eq (tot_zero _)
  | succ m =>
    apply (aux _).trans
    exact mul_nonpos_of_nonneg_of_nonpos (by push_cast;linarith)
      (sub_nonpos.mpr (abs_le.mp (h _)).2)

lemma tilt_control (hx : 0 < X) (hd : Antitone f) (hn : ∀ i, 0 ≤ f i) (hf : f 0 ≤ 1)
    (ha : tot M f ≤ X) (hw : tot M (fun i => ((i:ℝ)-1)*f i) ≤ X^2)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (h : ∀ m : ℕ, |tot m g| ≤ b*m+c) :
    tot M (fun i => (tilt X i*f i)*g i) ≤
      b*tot M (fun i => tilt X i*f i) + (2*b*X+18*c)/17 := by
  have h₁ := by_parts M hd hn hf (show 0 ≤ c from hc)
    (g:=fun i => g i-b) (fun m => by
      have hh := (abs_le.mp (h m)).2
      simpa only [tot,sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero] using
        (show tot m g - (m:ℝ)*b ≤ c from by linarith))
  have h₂ := by_parts M hd hn hf le_rfl (fun m => slope_control m hc h)
  have he : 17*X*(tot M (fun i => (tilt X i*f i)*g i) -
      b*tot M (fun i => tilt X i*f i)) =
      16*X*tot M (fun i => f i*(g i-b)) +
      tot M (fun i => f i*(((i:ℝ)-1)*(g i-3*b)-2*c)) +
      2*b*tot M (fun i => ((i:ℝ)-1)*f i) + 2*c*tot M f := by
    simp only [tot,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold tilt
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hx
  linarith only [he,h₂,mul_le_mul_of_nonneg_left h₁ hx.le,mul_le_mul_of_nonneg_left ha hc,
    mul_le_mul_of_nonneg_left hw hb]

lemma tilt_total (hx : 0 < X) (ha : tot M f ≤ X)
    (hw : tot M (fun i => ((i:ℝ)-1)*f i) ≤ X^2) :
    tot M (fun i => tilt X i*f i) ≤ X := by
  have he : 17*X*tot M (fun i => tilt X i*f i) =
      16*X*tot M f + tot M (fun i => ((i:ℝ)-1)*f i) := by
    simp only [tot,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold tilt
    field_simp
  apply le_of_mul_le_mul_left _ hx
  linarith only [he,hw,mul_le_mul_of_nonneg_left ha hx.le]

end Polygonal456.Sieve
end
end

section
namespace Polygonal456.Wheel.Close

def answers0 : List ℕ := [
  0x11568205c6ef872801483bb40e98f7a04ea1f08e6f0bf94f160fa051385061bf407605a687f908584fc804404d305a8839cd36931f09984a6824a80790894751c48908950dc817ecbcd81e1028a4b044fd186401d0134cac085660388498c5f20b43376c124cac982942d440fb862203b609cc4fe439c88a0225a0b4047801ab139a4bd497303de0b9811187210569309448bc04a0a75120e24f484b00de085ea5140af03fe1e184d7453c0f0137062b246ae01830fd86a3007b07dc652a5430ac90e5b15bc56fd345123906a826285ea93f50cb20a7c4a6088b07807804388940301101e3ce9c83d929f2879033b8d7a25940824345883f031a36cc43986f5456c051486987f301acc1f816281d5078006800d88070193406200a7a530114412284898227048e184c34381014c54046007380501a8e633c59184212abe204c69c174e,
  0x105541cac54a8887047c1904224087a0aee00e1c5c849e279c42bc1630663429838c476086880a7e7aad4340dc91d58277c8248650243a00f046b828107fa4824e8f009a0aa227546cc82e11d7e22d87180fc5195860585279a070e6247345d80f1e077295cce141cc221822d5c37083db218c42c9257935b179a15c09c1062d17c222b01cc06323b0a6700326021c0858197c54601002c245b6cf140d214142159065d02d511d60210225999f10e0013090f07f52598864c01d0ea215f643d01fa0e1c1f7823f04c20f0a055c26b4de70f47,
  0x10eaa21c096683f3191a0adc63e084829ae39e475b1dd80c785b983e6876c1d1e274d199150f109817882c7a19e196216c864f002417f20c0c3d7017403522cdc25f0b69090c382c7e582db3a923e60661060e072007a82f7816e210c204c62a81c207e44d30a6e066e1d604bbc8ac0098202622c43eb905b15c61edc1d5838f1c821aa809d83162a3e446409107402ffc29b8396982123b0053c7f221c602d242c091d81154976035c0d7817918bc0b7cf84065546fa59281380cde4a804b959f197e50b9c341d0f6159604208c902160852132e0ec84e68d2808c07d1c23b8d760ae80cecba712a21e8e2e5c87687d5238c015894b0b871e92213c05b86ae18d462e88bb01330dde3d309f5022c04340f7c6f683ad1fd2333476780a7247a02708958ec103886f549058d0f314a8c40155112d0e1427545f5065012ce87081ef005c30a238a89a4086642027ff43fc95330c004680464a75c19961cdc6fc0bfb035e682c2830659,
  0x41c9989d25f4575c0f2831704c258ec006828f350ca058505943927a60ec894989ab1f2e16e4a8c9371190a28bc4808da805249370066850c004a11241e88ed310cc1d2ca92064a4364112484a85dd070e0054ea61a6d11144e0c54713b71eb802887df98442b2c0cd8655144109904b9855d06fb3916592d33500a929ce41140f685ce1a4e0e901a88e8120ee28e06af14de298c26c8582072604927c8c6f415e54bb407e4d8b00e7018c11944b59e0220f04d38b5c86243fca2458307811f0e8655c00d1118b202c1a1c0d003c22bd234f4676a8790562299c82a8f051bc8aa2829e9f1f08b04fa40a59621019a15847861a8322c016c05d6a7520a0666203d401a414be1c000970a431cc865a820f0254128843881cf86290f4038aca6c0a8906b4001c085060922ae01c823310c410e00da01f41f5e29c416442d689fc28b42b0022e879b06627ad839284b62ed6281c0e505a510400dd405f9a5106ea02bc3ab129527fe5b1c11ca16f,
  0x10c9a04a440a9ca107160d44317812203d0133804b920a4b3425b82210c00257c05f097103c207bc136812e10e31fee154c1b708d11e30317c56f12d20602124405481d70d880a0c44c090d037c1ed86669eb705344b84258149d02bc0d9820901e82f6a2f1ccc4826022c80f203400e5b10f0580c52c96803e38585850988ed17cc05acfef802525ac3d7802a068e25100f8069b09be2ba607dc95d84f601103bd00810c4e04da049491685ed0d4c0e6c7ef0e77187c05087b9856608c63be0094811b2ba44e046190ec71fb44dbc5cf079915ce18948248a6e10cea6b4b668a5d0bc248304ce1bb908124b785200d561eb40c9c44f0ff314b00a3c0d692f7054c187c306867b07ce13fc6588596058c3bec8590007043e1e280da823d3d48501097a87be1fac0df064200070bd61cc0c1b807a271e0b8c4d00379318e4090291933014c0437876e094f,
  0x101dc164c0e18d0121461c80a0c1029157e293c9190179067800595b507280f8802304de051c35e2405c7038059048a011025a122e23844a482dd10b611da13a44ad086b06040d3c3119e1800de3cecbaf8758058a68840222a4628264ccc31a81c0182c0c4008e150710fc46347370a252a2a67cc41b877d0b0835588410229036e591c25e00df08ca265c3d81842095805c485f0567315e4b009210a8c24fa1e8003596ba2d7625b037c07460f70162886a84512f5ec544b4f216b0eae3b0407617140fbc16dc0758ed8059041e852104141b6a1a4809a807f0170ba2c02c0b4a031c2e702558052149e03245ae83f605da31fc5698deb258a04b04f8008d0bca0504532993a0a400b3814487190dc4433c2c3018e0986ad9068c99a513740baca7481400d7808783ba968d0a8001f0edd0bdb11a263bc2bf046e0b160c8c3ec03d107dc0f9c01684a328801a3ca8b82f8331a0d954b585ca0d5417f494c845f1ff2374c56b9491,
  0x4cf794fd0882038849d8d4d2abc99e817b8c100b121bf078d0f591ab61d7c21a00b70b260b78610850701e01944966053602c645251cc02bb0efe796c45e059f11b2571cd4e120f02fa2ac87c7051721b477ccbca942b0de80d502b6962e14a8291438a018017c2023ceb6097803741f380b70ce3170c126446b02701f4a71fc4b202d4268a4acc4b283c50a725a984370188067a292838d03ae33680bcc6ce0c3f08747d1055ea0530b001a849ef004947be1d392f1839b0c3c4a086c801ed27c201b08178ca808d841c0012810d1120304400692900fee1d902f298ba13740cec63d01a40b5c5020248871b216425e099f09bd1dfa035892e89e5091829b47d710a345c00b48248808121d65b740940e18,
  0x107e2456071304f51690120079f18c22b0a1db428414a5059c265c61d89cd07a63b9013f09240b8220ec47d0b6d1174094c24b0e1915ac2f9447b147602180334427930514a8224c6540c4113d41be403919ef12f220300d1860c0aa8783886b81933e9236d4dd611100b7a0e7415f01a2114008dc4fb00691e2608ac1310a4d0060198cb370afe30dc03c02fc0b8b326275ec15600f2107a022831690852af467788be05680b0200702830bdf2b1c02608f68d83162426842320cb5324c310464e85720cd00ce4339019a10620efc366127a231201801b98bc70c060c6886311870b1612dc8d294800888602484a00b917fa1b9c7708a87046415ec4fc037e212017782e98e8c14a80400064883c2ce246643a801a7132c10d85018d4830741bc85118a281e8a02bc04790d313c402d01588fe6,
  0x42a90f0138ec719c16108da14a22ec41700c3822b223b0b6b0aef1d502624477820607d841a81d685dd112025fc840953f0242422c2448d5d1a1633e4935182b117c52c888707a10ca023a415f82c5063227200c582c5187e215487180622b320f6494005dd1ec60f509c8c5a70dc85ad00bb00e200f84f1409693e82e042e4c1f8878b1b2604f80dc0d7912ba363cb2104ff075230a84fb9d75240c343476008170a5255f42708b9b1e3648d4028067a09fc206809e90351f300f7028b1b6f09a8154415a187f0d3c56d0c2c15c50038330057e1c6200ba0394a110e750f5e089429788671e902974a2b14f128c42be468f1abc0a1409c0c1d8aef04d6418c2b486350a2a609441b1abc08c40b5891606f510a00b4c5921bfc296a32389cd81b91cfc0f34967166323462b941630cc424d017900a1013206927e2477e886f074e007049d8e310daa568036e0ff803daabdc61802b5084e3c750438e4d17d2322c7f60c09,
  0x115367a683241c1a27e40a7474d0afd2ef054940b691f63332064c331128001c82334ffa8849197e0ad85d39ad002ec199431389b439000c344b497ee19120e1044003f516de0d1c981845a124854ac851871d200418bc287806703c25cd43ec051d07c43f8858c840502e40f9c96985af0ea83918064977b176209bc0bc8599114a64e83280060185e299013b0f3b1efe0b1c2b7966a0a8e01890520ced1d2649949a78c6b07c26a9cea508691d3e343c7a5076d02183fe435f152a04dc14900db854c0c4837344280a1d11280c404eb222c069e0264bc0a065052a03ec0c481172060076c3d726c6179a184811a8193065e15101bd80f90020395c85e05242e6e01504b28ca1125c04e404e0086381047281018059215ea0b0b138ce00bc20c3c30b87f5188e2004d0791e0093403044e8870c31761f601f1004c0ad01cd43139c4b22ba6eac3970ec23b0e05944fe0d6701e00358334809227281cc44288b09,
  0x427199790e680c3495311864cca0154860822302fe39f434890e115e06f2816483f10dac51501d20d852084280454803e44c2643f010b114b0b342e81114028f1a3e95a47460e251e441d2857ba47d2b6203188f80bf50faa6960580105f0d9a61fc46f9b8426c60ef8a30993807d6242488d05b80c6661fc6cc0c7a135a07dc8150c430daa52342de0e272e7a83d0110813a2be22cc811da9262d800d10976852c05f227fc3f502d40f660edc7cd05ba08b81c043b916a741c85d6c5c50d53012020343ca94fe1ab85b241ad053f0bfc90f4f0599352ca0372d4cc847f1dac59d50a380140c2e610827a029d29700b2ce3a84d108363f60fba8e4a07ac188c18b07ac0e601d0c246044d190662d0f9280f4021863ac601858f13603dd82dd83ec18900da070a8a63082e00e8d72902f054408493a1031f018639a06a1989f338631ac45f0b8e0de07264b5909cd13285fd841080ea06ca07488858080,
  0x114320020524199c135e292c18702722cc22f10273129a006638445e68907099c26f44bc184d4bc200987e007750f185a4c3fb0d150f522c8c4858293075c3fa83418ea4218434682a703100c1a1f9486496041a6418d469080d01b8607c8678815730fc1398ad88d4b1ad033f8926100b0d9e21cc8ee028d13d6239050188373be87a8c1360a9530523f8051a861b118810d04188f4002822438b2f8fad10e860bc1028e8105ec145c4d987f1035e16a4880063933ba1c5847d06da0e4c710484708ff133821b8013829e176c116826211f7200209145ff098b06b60f441130c84238e20dc2ae0522096c346485d83fb0472066d19289cf2d920c8c6c919e121a603bc05187f11862017844c81d71894243c85b94780cbc03f8c2f070c245a15ec97e0513019833a881e853509445ff4ad9a13708740b6453b07a1]
set_option maxRecDepth 65535 in
theorem part0 : actC 0 answers0 0 = true := by decide +kernel
end Polygonal456.Wheel.Close
end

