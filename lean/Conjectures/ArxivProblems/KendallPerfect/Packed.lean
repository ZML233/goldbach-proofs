import Conjectures.ArxivProblems.KendallPerfect.Fine
open Equiv Function Finset
namespace Kendall.Profile.Pack
noncomputable section
variable {n : ℕ}

abbrev radix : ℕ := 1461501637330902918203684832716283019655932542976
abbrev R : ℕ := 5708990770823839524233143877797980545530986496
abbrev U : ℕ := 1393796574908163946345982392040522594123776
abbrev C : ℕ := 340282366920938463463374607431768211456
abbrev mask : ℕ := 5708990770823839524233143877797980545530986495


def digit (v i : ℕ) := (v / 1461501637330902918203684832716283019655932542976^i) % 1461501637330902918203684832716283019655932542976
def rep := (1461501637330902918203684832716283019655932542976^128 - 1) / 1461501637330902918203684832716283019655932542975
def bounded (v r : ℕ) : Bool := v &&& (r*rep) == v

lemma digit_and (x y i : ℕ) :
    digit (x &&& y) i = digit x i &&& digit y i := by
  have e (z : ℕ) : digit z i = (z >>> (160*i)) % 2^160 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl
  rw [e,e,e,←Nat.and_mod_two_pow]
  congr 1
  exact Nat.eq_of_testBit_eq fun j => by simp only [Nat.testBit_shiftRight,Nat.testBit_and]

lemma digit_or (x y i : ℕ) :
    digit (x ||| y) i = digit x i ||| digit y i := by
  have e (z : ℕ) : digit z i = (z >>> (160*i)) % 2^160 := by
    rw [Nat.shiftRight_eq_div_pow,pow_mul]; rfl
  rw [e,e,e,←Nat.or_mod_two_pow]
  congr 1
  exact Nat.eq_of_testBit_eq fun j => by simp only [Nat.testBit_shiftRight,Nat.testBit_or]

lemma full_digit (x i : ℕ) : digit x i &&& 1461501637330902918203684832716283019655932542975 = digit x i := by
  change digit x i &&& (2^160 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod _ _

lemma digit_right (x i k : ℕ) :
    digit (x / 1461501637330902918203684832716283019655932542976^k) i = digit x (k+i) := by
  rw [digit,digit,pow_add,Nat.div_div_eq_div_mul]

lemma digit_left (x i k : ℕ) :
    digit (x * 1461501637330902918203684832716283019655932542976^k) (i+k) = digit x i := by
  rw [digit,digit,add_comm i,pow_add,mul_comm x,Nat.mul_div_mul_left _ _
    (Nat.pow_pos (by decide))]

def stripe : ℕ → ℕ
  | 0 => 0
  | k+1 => 1 + 1461501637330902918203684832716283019655932542976 * stripe k

lemma stripe_ok (k : ℕ) : 1461501637330902918203684832716283019655932542975 * stripe k + 1 = 1461501637330902918203684832716283019655932542976^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stripe,pow_succ,←ih]; ring

lemma rep_eq : rep = stripe 128 := by
  unfold rep
  rw [←stripe_ok,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

lemma stripe_digits (r : ℕ) (hr : r < 1461501637330902918203684832716283019655932542976) (k i : ℕ) :
    digit (r * stripe k) i ≤ r := by
  induction k generalizing i with
  | zero => simp [stripe,digit]
  | succ k ih =>
    rw [stripe,show r*(1+1461501637330902918203684832716283019655932542976*stripe k)=r+1461501637330902918203684832716283019655932542976*(r*stripe k) by ring]
    cases i with
    | zero => simp [digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    | succ i =>
      rw [add_comm i 1,←digit_right,pow_one,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hr,zero_add]
      exact ih _

lemma capped {x r : ℕ} (h : bounded x r = true) (hr : r < 1461501637330902918203684832716283019655932542976) (i : ℕ) :
    digit x i ≤ r := by
  rw [bounded,beq_iff_eq,rep_eq] at h
  rw [←h,digit_and]
  exact Nat.and_le_right.trans (stripe_digits _ hr _ _)

lemma digit_add (x y : ℕ) (h : ∀ i, digit x i + digit y i < 1461501637330902918203684832716283019655932542976) (i : ℕ) :
    digit (x+y) i = digit x i + digit y i := by
  have e (j : ℕ) : (x+y)/1461501637330902918203684832716283019655932542976^j = x/1461501637330902918203684832716283019655932542976^j + y/1461501637330902918203684832716283019655932542976^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul x,
        ←Nat.div_div_eq_div_mul y,ih]
      have g := h j
      unfold digit at g
      omega
  unfold digit
  rw [e]
  have g := h i
  unfold digit at g
  omega

theorem digit_sum (l : List ℕ) (r : ℕ)
    (h : ∀ x ∈ l, ∀ i, digit x i ≤ r) (hL : l.length*r < 1461501637330902918203684832716283019655932542976) (i : ℕ) :
    digit l.sum i = (l.map (fun x => digit x i)).sum ∧ digit l.sum i ≤ l.length*r := by
  induction l generalizing i with
  | nil => simp [digit]
  | cons a l ih =>
    rw [List.length_cons,add_mul,one_mul] at hL ⊢
    have ha := h a List.mem_cons_self
    have g (j : ℕ) := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) (by omega) j
    have e (j : ℕ) : digit a j + digit l.sum j < 1461501637330902918203684832716283019655932542976 := by
      have := ha j
      have := (g j).2
      omega
    rw [List.sum_cons,digit_add _ _ e,List.map_cons,List.sum_cons]
    have := ha i
    have := g i
    omega

lemma digit_mul (x r n : ℕ) (h : ∀ i, digit x i ≤ r) (g : n*r < 1461501637330902918203684832716283019655932542976) (i : ℕ) :
    digit (n*x) i = n*digit x i := by
  have hh := digit_sum (List.replicate n x) r (fun y hy => by
    rw [(List.mem_replicate.mp hy).2]; exact h) (by simpa using g) i
  simpa [List.map_replicate] using hh.1
lemma inside (r : ℕ) (hr : r < radix) (i k : ℕ) (hi : i < k) :
    digit (r * stripe k) i = r := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [stripe,show r*(1+radix*stripe k)=r+radix*(r*stripe k) by ring]
    cases i with
    | zero => simp [digit,radix,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    | succ i =>
      rw [add_comm i 1,←digit_right,pow_one,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt hr,zero_add]
      exact ih i (by omega)


def clip (z : ℕ) := z &&& (mask*rep)
def invRow (z : ℕ) := mask*rep - clip z

lemma uniform {r : ℕ} (hr : r < radix) (i : ℕ) : digit (r*rep) i ≤ r := by
  rw [rep_eq]
  exact stripe_digits r hr _ i

lemma slot {r i : ℕ} (hr : r < radix) (hi : i < 128) : digit (r*rep) i = r := by
  rw [rep_eq]
  exact inside r hr i _ hi

lemma ones (i : ℕ) : digit rep i ≤ 1 := by
  simpa only [one_mul] using uniform (r:=1) (by decide) i

lemma one_slot {i : ℕ} (hi : i < 128) : digit rep i = 1 := by
  simpa only [one_mul] using slot (r:=1) (by decide) hi

lemma clip_raw (z i : ℕ) : digit (clip z) i ≤ digit (mask*rep) i := by
  rw [clip,digit_and]
  exact Nat.and_le_right

lemma clip_le (z i : ℕ) : digit (clip z) i ≤ mask :=
  (clip_raw z i).trans (uniform (by decide) i)

lemma clip_eq (z : ℕ) {i : ℕ} (hi : i < 128) : digit (clip z) i = digit z i % R := by
  rw [clip,digit_and,slot (by decide) hi]
  exact Nat.and_two_pow_sub_one_eq_mod (n:=152) _

lemma inv_eq (z i : ℕ) : digit (invRow z) i = digit (mask*rep) i - digit (clip z) i := by
  have hx : clip z ≤ mask*rep := Nat.and_le_right
  have h (j : ℕ) : invRow z / radix^j = (mask*rep) / radix^j - clip z / radix^j := by
    induction j with
    | zero => simp [invRow]
    | succ j ih =>
      rw [pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul (mask*rep),
        ←Nat.div_div_eq_div_mul (clip z),ih]
      have ht := Nat.div_le_div_right (c:=radix^j) hx
      have hz := clip_raw z j
      unfold digit at hz
      unfold radix at *
      omega
  have ht := Nat.div_le_div_right (c:=radix^i) hx
  have hz := clip_raw z i
  unfold digit at hz ⊢
  rw [h i]
  unfold radix at *
  omega

lemma high (z : ℕ) {i : ℕ} (hi : i < 128) :
    digit ((z/R) &&& rep) i = (digit z i / R) % 2 := by
  rw [digit_and,one_slot hi]
  change (digit (z/R) i &&& (2^1-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold digit
  rw [Nat.mod_mod_of_dvd _ (by decide),Nat.div_div_eq_div_mul,
    mul_comm R,←Nat.div_div_eq_div_mul]
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self (_ % _) R 2,
    Nat.mod_mod_of_dvd _ (by decide)]
def low (z : ℕ) := ∀ i, digit z i ≤ mask

def duel (x y : ℕ) := x + invRow y + rep
def choiceRow (z : ℕ) := mask*((z/R) &&& rep)
def great (x y : ℕ) := let z := duel x y; clip (y+(z &&& choiceRow z))

lemma duel_spec {x y i : ℕ} (hx : low x) (hy : low y) (hi : i < 128) :
    digit (duel x y) i = digit x i + R - digit y i := by
  have h1 (j : ℕ) : digit x j + digit (invRow y) j ≤ mask+mask := by
    rw [inv_eq]
    exact Nat.add_le_add (hx j) ((Nat.sub_le _ _).trans (uniform (by decide) j))
  have h2 (j : ℕ) : digit (x+invRow y) j + digit rep j < radix := by
    rw [digit_add _ _ (fun k => (h1 k).trans_lt (by decide))]
    exact (Nat.add_le_add (h1 j) (ones j)).trans_lt (by decide)
  rw [duel,digit_add _ _ h2,digit_add _ _ (fun k => (h1 k).trans_lt (by decide)),
      inv_eq,slot (by decide) hi,clip_eq _ hi,Nat.mod_eq_of_lt ((hy i).trans_lt (by decide)),one_slot hi]
  have := hy i
  unfold R mask at *
  omega

lemma choice_eq (z j : ℕ) :
    digit (choiceRow z) j = mask * digit ((z/R) &&& rep) j := by
  refine digit_mul _ 1 mask ?_ (by decide) _
  intro u
  rw [digit_and]
  exact Nat.and_le_right.trans (ones u)

lemma choice_le (z : ℕ) : low (choiceRow z) := by
  intro j
  rw [choice_eq,digit_and]
  exact (Nat.mul_le_mul_left mask (Nat.and_le_right.trans (ones j))).trans (by simp)

lemma better {x y i : ℕ} (hx : low x) (hy : low y) (hi : i < 128) :
    digit (great x y) i = max (digit x i) (digit y i) := by
  let z := duel x y
  have h1 (j : ℕ) : digit y j + digit (z &&& choiceRow z) j < radix := by
    rw [digit_and]
    exact (Nat.add_le_add (hy j) (Nat.and_le_right.trans (choice_le z j))).trans_lt (by decide)
  change digit (clip (y+(z &&& choiceRow z))) i = _
  rw [clip_eq _ hi,digit_add _ _ h1,digit_and,choice_eq,high _ hi]
  have ex := hx i
  have ey := hy i
  have hz : digit z i = digit x i + R - digit y i := duel_spec hx hy hi
  by_cases h : digit y i ≤ digit x i
  · rw [show digit z i / R = 1 by unfold mask R at *;omega,show 1 % 2 = 1 by decide,
        mul_one,show mask=2^152-1 by decide,Nat.and_two_pow_sub_one_eq_mod,max_eq_left h]
    change (digit y i + digit z i % R) % R = _
    unfold mask R at *
    omega
  rw [show digit z i / R = 0 by unfold mask R at *;omega,Nat.zero_mod,mul_zero,
    Nat.and_zero,add_zero,Nat.mod_eq_of_lt (ey.trans_lt (by decide)),max_eq_right (by omega)]
def Valid (i d z : ℕ) (v : ℤ) :=
  low z ∧ (digit z i:ℤ) = (U:ℤ)+v ∧ -((d:ℤ)*C) ≤ v ∧ v ≤ (d:ℤ)*C

lemma Valid.incr {i d e z : ℕ} {v : ℤ} (h : Valid i d z v) (he : d ≤ e) :
    Valid i e z v := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨h1,h2,?_⟩
  unfold C at *
  omega

lemma supremum {i d z u : ℕ} {v w : ℤ} (hi : i < 128) (h : Valid i d z v) (g : Valid i d u w) :
    Valid i d (great z u) (max v w) := by
  refine ⟨clip_le _,?_,?_,?_⟩
  · rw [better h.1 g.1 hi]
    have := h.2.1
    have := g.2.1
    omega
  · exact h.2.2.1.trans (le_max_left _ _)
  · exact max_le h.2.2.2 g.2.2.2

def shift (D q a z : ℕ) :=
  clip (a + z + q*D + (R-(U+q*C))*rep)

def stepSpec (i D x : ℕ) :=
  low D ∧ x ≤ C ∧ digit D i = C - x

lemma shift_digit {D a z q i : ℕ} (hD : low D) (ha : low a) (hz : low z) (hq : q ≤ 20)
    (hi : i < 128) :
    digit (shift D q a z) i =
      (digit a i + digit z i + q*digit D i + (R-(U+q*C))) % R := by
  have h0 : q*mask < radix := (Nat.mul_le_mul_right _ hq).trans_lt (by decide)
  have h1 (j : ℕ) : digit a j + digit z j < radix :=
    (Nat.add_le_add (ha j) (hz j)).trans_lt (by decide)
  have h2 (j : ℕ) : digit (a+z) j + digit (q*D) j ≤ mask+mask+20*mask := by
    rw [digit_add _ _ h1,digit_mul _ _ _ hD h0]
    exact Nat.add_le_add (Nat.add_le_add (ha j) (hz j)) (Nat.mul_le_mul hq (hD j))
  have h3 (j : ℕ) : digit (a+z) j + digit (q*D) j < radix :=
    (h2 j).trans_lt (by decide)
  have h4 : R-(U+q*C) < radix := (Nat.sub_le _ _).trans_lt (by decide)
  have h5 (j : ℕ) :
      digit (a+z+q*D) j + digit ((R-(U+q*C))*rep) j < radix := by
    rw [digit_add _ _ h3]
    exact (Nat.add_le_add (h2 j) ((uniform h4 j).trans (Nat.sub_le _ _))).trans_lt (by decide)
  rw [shift,clip_eq _ hi,digit_add _ _ h5,digit_add _ _ h3,
    digit_add _ _ h1,digit_mul _ _ _ hD h0,slot h4 hi]

lemma advance {i D x d a z q : ℕ} {v w : ℤ}
    (hi : i < 128) (hD : stepSpec i D x) (hd : d ≤ 4000)
    (ha : Valid i 1 a v) (hz : Valid i d z w) (hq : q ≤ 20) :
    Valid i (d+21) (shift D q a z) (v - (↑(x*q:ℕ):ℤ) + w) := by
  have hh : x*q ≤ C*20 := Nat.mul_le_mul hD.2.1 hq
  obtain ⟨ha1,ha2,ha3,ha4⟩ := ha
  obtain ⟨hz1,hz2,hz3,hz4⟩ := hz
  rw [Nat.cast_one,one_mul] at ha3 ha4
  refine ⟨clip_le _,?_,?_⟩
  · rw [shift_digit hD.1 ha1 hz1 hq hi,hD.2.2,Nat.mul_sub,mul_comm q x]
    have hx := Nat.mul_le_mul_left q hD.2.1
    rw [mul_comm q x] at hx
    unfold R U C at *
    omega
  unfold C at *
  push_cast
  omega
abbrev Vector := ℕ → ℕ → ℕ → ℕ
abbrev Charges := ℕ → ℕ → ℕ → ℕ → ℕ

def tailMax (P : Charges) (D q : ℕ) (F : Vector) : Vector := fun a b c =>
  great (F a b c) (shift D q (P a b c 0)
    (great (F b c 0) (shift D q (P b c 0 0)
      (great (F c 0 0) (shift D q (P c 0 0 0) (F 0 0 0))))))

def takeMax (P : Charges) (D q : ℕ) (F : ℕ → Vector) (j : ℕ) (c a b d : ℕ) : ℕ :=
  if c=0 then shift D 0 (P a b d 2) (F c b d 2)
  else if c=j+1 then shift D q (P a b d 1) (F (c-1) b d 1)
  else great (shift D 0 (P a b d 2) (F c b d 2)) (shift D q (P a b d 1) (F (c-1) b d 1))

def optimize (r D : ℕ) (P : Charges) : ℕ → ℕ → Vector
  | 0, _ => tailMax P D (r+2) (fun a b c => P a b c 3)
  | j+1, c => tailMax P D (r+2-(j+1)) (takeMax P D (r-(j+1-c)) (optimize r D P j) j c)

def Law (i : ℕ) (A : Charges) (P : Price) := ∀ a b c d, Valid i 1 (A a b c d) (P a b c d)

lemma close_spec {r D x i q : ℕ} {A : Charges} {P : Price} {V : Vector} {F : Tail}
    (hi : i < 128) (hD : stepSpec i D x) (ha : Law i A P)
    (hr : r ≤ 3900) (hq : q ≤ 20)
    (hf : ∀ a b c, Valid i r (V a b c) (F a b c)) (a b c : ℕ) :
    Valid i (r+63) (tailMax A D q V a b c) (close P (x*q:ℕ) F a b c) := by
  have h0 := advance hi hD (by omega) (ha c 0 0 0) (hf 0 0 0) hq
  have g0 := supremum hi ((hf c 0 0).incr (show r ≤ r+21 by omega)) h0
  have h1 := advance hi hD (by omega) (ha b c 0 0) g0 hq
  have g1 := supremum hi ((hf b c 0).incr (show r ≤ r+21+21 by omega)) h1
  have h2 := advance hi hD (by omega) (ha a b c 0) g1 hq
  exact supremum hi ((hf a b c).incr (by omega)) h2

lemma take_spec {r D x i q : ℕ} {A : Charges} {P : Price} {V : ℕ → Vector} {F : ℕ → Tail}
    (hi : i < 128) (hD : stepSpec i D x) (ha : Law i A P)
    (hr : r ≤ 3800) (hq : q ≤ 20)
    (hf : ∀ j a b c, Valid i r (V j a b c) (F j a b c)) (j c a b d : ℕ) :
    Valid i (r+21) (takeMax A D q V j c a b d) (take P (x*q) F j c a b d) := by
  have h0 := advance hi hD (by omega) (ha a b d 2) (hf c b d 2) (show 0 ≤ 20 by omega)
  rw [mul_zero,Nat.cast_zero,sub_zero] at h0
  have h1 := advance hi hD (by omega) (ha a b d 1) (hf (c-1) b d 1) hq
  unfold takeMax take
  split
  · exact h0
  split
  · exact h1
  exact supremum hi h0 h1

theorem packed {r D x i : ℕ} {A : Charges} {P : Price}
    (hi : i < 128) (hD : stepSpec i D x) (ha : Law i A P)
    (hr : r ≤ 18) (j : ℕ) (hj : j ≤ 20) (k a b c : ℕ) :
    Valid i (64+j*84) (optimize r D A j k a b c) (potential r x P j k a b c) := by
  induction j generalizing k a b c with
  | zero =>
    rw [optimize,potential]
    exact close_spec hi hD ha (r:=1) (by omega) (by omega) (fun _ _ _ => ha _ _ _ 3) _ _ _
  | succ j ih =>
    rw [optimize,potential,show 64+(j+1)*84 = (64+j*84+21)+63 by omega]
    apply close_spec hi hD ha (by omega) (by omega)
    intro u v w
    exact take_spec hi hD ha (by omega) (by omega) (ih (by omega)) _ _ _ _ _
structure Packet where
  del : ℕ
  arr : ℕ → ℕ
  out : ℕ

def charge (B : Packet) : Charges := fun a b c d =>
  if b=3 ∨ b=c then U*rep else clip (B.arr (index a b c d))

def computed (r : ℕ) (B : Packet) :=
  optimize r (clip B.del) (charge B) (r+2) 2 3 3 3 = B.out

def checkVal (i z : ℕ) (v : ℤ) : Bool :=
  decide ((digit (clip z) i : ℤ) = (U:ℤ)+v ∧ -(C:ℤ) ≤ v ∧ v ≤ (C:ℤ))

def aligned (B : Packet) (i x : ℕ) (y : ℤ) (v : ℕ → ℕ) : Bool :=
  decide (i < 128 ∧ x ≤ C ∧ digit (clip B.del) i = C-x) &&
   (List.range 10).all (fun j => checkVal i (B.arr j) ((v j : ℤ)-y))

lemma compatible {r i x : ℕ} {y : ℤ} {v : ℕ → ℕ} {B : Packet}
    (hr : r ≤ 18) (ok : computed r B) (h : aligned B i x y v = true) :
    (digit B.out i : ℤ) - U = envelope r x y v := by
  rw [aligned,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hi,hx,hD⟩,h⟩ := h
  have ha : Law i (charge B) (priced v y) := by
    intro a b c d
    unfold charge priced
    split
    · refine ⟨fun j => (uniform (by decide) j).trans (by decide),?_,?_⟩
      · rw [slot (by decide) hi,add_zero]
      simp [C]
    have hu : index a b c d < 10 := by
      have he (u w : ℕ) : flagEq u w ≤ 1 := by unfold flagEq;split <;> decide
      have := he a b
      have := he c d
      unfold index
      split <;> omega
    have e := List.all_eq_true.mp h _ (List.mem_range.mpr hu)
    rw [checkVal,decide_eq_true_eq] at e
    refine ⟨clip_le _,?_⟩
    simpa only [Nat.cast_one,one_mul] using e
  have hg : stepSpec i (clip B.del) x := ⟨clip_le _,hx,hD⟩
  have w := (packed hi hg ha hr (r+2) (by omega) 2 3 3 3).2.1
  unfold computed at ok
  rw [ok] at w
  unfold envelope
  omega

abbrev Column := ℕ × ℕ × ℤ

def test (r H : ℕ) (V : ℕ → ℕ → ℕ) (B : Packet) (k t : ℕ) (q : Column) : Bool :=
  decide (t=0 ∨ cap (2*r+2) H k t ≤ V k t) ||
  let i := q.1
  let x := q.2.1
  let y := q.2.2
  let cost := (digit B.out i : ℤ) - U + (x:ℤ)*k + y*t
  if V k t = 1 then aligned B i x y (fun _ => 0) && decide (cost < 0)
  else aligned B i x y (around V k t) && decide (cost < (↑((2*r+2-t)*V k t):ℤ))

lemma test_spec {r H k t : ℕ} {V : ℕ → ℕ → ℕ} {B : Packet} {q : Column}
    (hr : r ≤ 18) (ok : computed r B) (ht : 0 < t)
    (h : test r H V B k t q = true) : okBound r H V k t := by
  rcases q with ⟨i,x,y⟩
  simp only [test,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (g|g)|g
  · omega
  · exact Or.inl g
  refine Or.inr ⟨x,y,?_⟩
  split at g <;> rw [Bool.and_eq_true,decide_eq_true_eq] at g
  · right
    rw [←compatible hr ok g.1]
    exact g.2
  left
  rw [rowActive,decide_eq_true_eq,←compatible hr ok g.1]
  exact g.2

def rangeTest (r H : ℕ) (V : ℕ → ℕ → ℕ) (B : Packet) (k : ℕ) (l : List Column) : Bool :=
  (List.range (2*r+2)).all fun t => test r H V B k t (l[t]?.getD (0,0,0))

lemma range_spec {r H k : ℕ} {V : ℕ → ℕ → ℕ} {B : Packet} {l : List Column}
    (hr : r ≤ 18) (ok : computed r B) (h : rangeTest r H V B k l = true) :
    GridOK r H V k (k+1) := by
  intro j h1 h2 t ht hu
  rw [show j=k by omega]
  exact test_spec hr ok ht (List.all_eq_true.mp h _ (List.mem_range.mpr hu))
end
end Kendall.Profile.Pack
