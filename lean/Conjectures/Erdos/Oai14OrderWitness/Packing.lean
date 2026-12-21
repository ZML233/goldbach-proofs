import Conjectures.Erdos.Oai14OrderWitness.Methods
import Mathlib
/-
SPDX-License-Identifier: Apache-2.0

Packed arithmetic and checking of one interval.

A genuine equality of positive integers gives a matching position in the
residue tables, then a guard bit in the comparison. Each flag is resolved
by exact arithmetic. The search only eliminates primitive equalities.
-/

/-

Fieldwise collision tests for packed natural numbers.
-/

namespace OrderTriple.Witness.Packed

def field (w i x : ℕ) : ℕ := x / 2^(w*i) % 2^w

variable {w i n a b c : ℕ}

theorem rep_zero (w : ℕ) : rep w 0 = 0 := by simp [rep]

theorem rep_mul (w : ℕ) (n : ℕ) :
    rep w n * (2^w-1) + 1 = 2^(w*n) := by
  have h₂ : 1 ≤ (2:ℕ)^(w*n) := Nat.one_le_pow _ _ (by decide)
  rw [rep,Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul]
  have hd : (2^w-1 : ℕ) ∣ 2^(w*n)-1 := by
    rw [pow_mul]
    simpa using Nat.sub_dvd_pow_sub_pow (2^w) 1 n
  rw [Nat.div_mul_cancel hd]
  omega

theorem rep_succ (hw : 0 < w) (n : ℕ) : rep w (n+1) = 1 + 2^w * rep w n := by
  have h := rep_mul w n
  have g := rep_mul w (n+1)
  rw [mul_add,mul_one,pow_add] at g
  have hp : 1 < (2:ℕ)^w := one_lt_pow₀ (by decide) hw.ne'
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^w-1 by omega)
  rw [add_mul,one_mul,mul_assoc]
  have hb := congrArg (fun q : ℕ => 2^w*q) h
  simp only [mul_add,mul_one] at hb
  rw [mul_comm (2^(w*n))] at g
  omega

lemma field_below (w i a : ℕ) : field w i a < 2^w :=
  Nat.mod_lt _ (by positivity)

lemma field_and (w i a b : ℕ) :
    field w i (a &&& b) = (field w i a &&& field w i b) := by
  rw [field,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  rfl

lemma field_shift (w i j a : ℕ) :
    field w i (a >>> (w*j)) = field w (i+j) a := by
  rw [field,field,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,← pow_add]
  rw [mul_add,add_comm (w*j)]

lemma field_rep (hw : 0 < w) (hi : i < n) (ha : a < 2^w) :
    field w i (rep w n * a) = a := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [rep_succ hw,add_mul,one_mul,mul_assoc]
    cases i with
    | zero =>
      rw [field,mul_zero,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
    | succ i =>
      rw [field,mul_add,mul_one,add_comm (w*i),pow_add,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ha,zero_add]
      exact ih (by omega)

lemma field_add (w i a b : ℕ) :
    ∃ e : ℕ, e ≤ 1 ∧ field w i (a+b) = (field w i a + field w i b + e) % 2^w := by
  let m : ℕ := 2^(w*i)
  let e := if m ≤ a % m + b % m then 1 else 0
  refine ⟨e,by unfold e; split <;> decide,?_⟩
  rw [field,Nat.add_div (by positivity),field,field,add_assoc (_ % _),Nat.mod_add_mod,
    Nat.add_left_comm _ (_ % _) e,Nat.mod_add_mod,add_left_comm _ _ e,← add_assoc _ _ e]

lemma field_three (w i a b c : ℕ) :
    ∃ e : ℕ, e ≤ 2 ∧ field w i (a+b+c) =
      (field w i a + field w i b + field w i c + e) % 2^w := by
  obtain ⟨f,hf,h₁⟩ := field_add w i a b
  obtain ⟨g,hg,h₂⟩ := field_add w i (a+b) c
  refine ⟨f+g,by omega,?_⟩
  rw [h₂,h₁,add_assoc ( _ % _),Nat.mod_add_mod]
  congr 1
  omega

end OrderTriple.Witness.Packed

/-

A guard bit detects matching residues even if two carries enter a field.
-/

namespace OrderTriple.Witness.Packed

variable {w i n a b c : ℕ}

lemma two_val (w : ℕ) : (1:ℕ) <<< w = 2^w := by rw [Nat.shiftLeft_eq,one_mul]

lemma narrow (w : ℕ) : (2:ℕ)^w < 2^(w+1) := by
  rw [pow_succ]
  have := Nat.two_pow_pos w
  omega

lemma wide (hw : 2 ≤ w) : 4 ≤ (2:ℕ)^w :=
  (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) hw)

lemma residue_small (hi : i < n)
    (he : 2^w ∣ a + field (w+1) i b + field (w+1) i c) :
    field (w+1) i (raw w n a b c) % 2^w ≤ 2 := by
  have hf := (Nat.mod_lt a (Nat.two_pow_pos w)).trans (narrow w)
  obtain ⟨e,he',hh⟩ := field_three (w+1) i (rep (w+1) n * (a % 2^w)) b c
  rw [field_rep (by omega) hi hf] at hh
  have hd : 2^w ∣ (2:ℕ)^(w+1) := pow_dvd_pow _ (by omega)
  rw [raw,hh,Nat.mod_mod_of_dvd _ hd,add_assoc (a % _),add_assoc (a % _),Nat.mod_add_mod,
    ← add_assoc,← add_assoc,Nat.add_mod,Nat.mod_eq_zero_of_dvd he,zero_add]
  exact le_trans (Nat.mod_le _ _) (le_trans (Nat.mod_le _ _) he')

lemma guard_clear (hw : 2 ≤ w) (hi : i < n)
    (he : 2^w ∣ a + field (w+1) i b + field (w+1) i c) :
    field (w+1) i (bits w n a b c) < 2^w := by
  have hm : 2^w-1 < (2:ℕ)^(w+1) := by have := narrow w; omega
  have hg : 2^w-4 < (2:ℕ)^(w+1) := by have := narrow w; omega
  let x := raw w n a b c
  let r := rep (w+1) n
  have hs : field (w+1) i (x &&& (r * (2^w-1))) ≤ 2 := by
    rw [field_and,field_rep (by omega) hi hm,Nat.and_two_pow_sub_one_eq_mod]
    exact residue_small hi he
  obtain ⟨e,he',hh⟩ := field_add (w+1) i (x &&& (r * (2^w-1))) (r * (2^w-4))
  rw [field_rep (by omega) hi hg] at hh
  have hb : field (w+1) i ((x &&& (r * (2^w-1))) + r * (2^w-4)) < 2^w := by
    rw [hh]
    apply lt_of_le_of_lt (Nat.mod_le _ _)
    have := wide hw
    omega
  unfold bits
  simp only [two_val]
  rw [field_and]
  exact lt_of_le_of_lt Nat.and_le_left hb

theorem sound (hw : 2 ≤ w) (hi : i < n) (g : good w n a b c = true) :
    ¬2^w ∣ a + field (w+1) i b + field (w+1) i c := by
  intro he
  have h := guard_clear hw hi he
  rw [good,beq_iff_eq,two_val] at g
  rw [g,field_rep (by omega) hi (narrow w)] at h
  exact lt_irrefl _ h

end OrderTriple.Witness.Packed

/-

Cyclically aligning residue classes before the packed comparison.
-/

namespace OrderTriple.Witness.Packed

variable {w i m k n a b c u v : ℕ}

lemma field_mod (ha : i < m) (x : ℕ) :
    field w i (x % 2^(w*m)) = field w i x := by
  have h : 2^(w*i) * 2^w ∣ (2:ℕ)^(w*m) := by
    rw [← pow_add,← Nat.mul_succ]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left _ ha)
  rw [field,field,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ h,
    Nat.mod_mul_right_div_self]

lemma field_copies (hw : 0 < w) (hm : 0 < m) (hs : b < 2^(w*m))
    (hi : i < m*(k+1)) : field w i (copies w m k b) = field w (i % m) b := by
  have he : i / m < k+1 := by
    rw [Nat.div_lt_iff_lt_mul hm,mul_comm]
    exact hi
  let x := copies w m k b
  have hv : field (w*m) (i / m) x = b := field_rep (by positivity) he hs
  conv => rhs; arg 3; rw [← hv,field]
  rw [field_mod (Nat.mod_lt i hm)]
  rw [field,field,Nat.div_div_eq_div_mul,← pow_add, mul_assoc,← mul_add,
    Nat.add_comm (m*(i/m)),Nat.mod_add_div]

lemma align (hm : 0 < m) (h : m ∣ a+b+c) (hl : m ∣ i+c) :
    (i + (m - a % m)) % m = b % m := by
  have hs : m ∣ a - a % m := by
    have he := Nat.mod_add_div a m
    exact ⟨a / m, by omega⟩
  have he : i+(m-a % m)+(a+c) = i+c+m+(a-a % m) := by
    have := Nat.mod_lt a hm
    have := Nat.mod_le a m
    omega
  apply Nat.ModEq.add_right_cancel' (a+c)
  refine Nat.ModEq.trans (b:=0) ?_ ?_
  · rw [Nat.modEq_zero_iff_dvd,he]
    exact dvd_add (dvd_add hl (dvd_refl m)) hs
  · rw [show b+(a+c)=a+b+c by omega]
    exact h.zero_modEq_nat

def memberB (w m b u : ℕ) := field (w+1) (u % m) b = tag w u
def memberC (w m k c v : ℕ) :=
  ∃ i, i < m*k ∧ m ∣ i+v ∧ field (w+1) i c = tag w v

theorem query_sound (hw : 2 ≤ w) (hm : 0 < m) (hs : b < 2^((w+1)*m))
    (hb : memberB w m b u) (hc : memberC w m k c v)
    (g : query w m k b c a = true)
    (h : m ∣ a+u+v) (he : 2^w ∣ 16*(a+u+v)) : False := by
  obtain ⟨i,hi,hv,hf⟩ := hc
  apply sound hw hi g
  rw [field_shift,field_copies (by omega) hm hs (by rw [mul_add,mul_one]; omega),
    align hm h hv,hf,show field _ _ _ = _ from hb]
  rw [tag,tag,Nat.dvd_iff_mod_eq_zero,Nat.add_mod_mod]
  rw [add_right_comm,Nat.add_mod_mod,add_right_comm,← mul_add,← mul_add]
  exact Nat.mod_eq_zero_of_dvd he

end OrderTriple.Witness.Packed

/-
  Preservation lemmas for arithmetic on packed integers.
-/
namespace OrderTriple.Witness.Packed

variable {w n i j x y a b : ℕ}

lemma field_zero (w i : ℕ) : field w i 0 = 0 := by simp [field]

lemma field_initial (w x : ℕ) : field w 0 x = x % 2^w := by simp [field]

lemma field_next (w x i : ℕ) : field w (i+1) x = field w i (x / 2^w) := by
  rw [field,field,mul_add,mul_one,add_comm (w*i),pow_add,Nat.div_div_eq_div_mul]

lemma field_xor (w i x y : ℕ) :
    field w i (x ^^^ y) = field w i x ^^^ field w i y := by
  rw [field,Nat.xor_div_two_pow,Nat.xor_mod_two_pow]
  rfl

lemma field_or (w i x y : ℕ) :
    field w i (x ||| y) = field w i x ||| field w i y := by
  rw [field,Nat.or_div_two_pow,Nat.or_mod_two_pow]
  rfl

lemma left_move (w i j x : ℕ) :
    field w (i+j) (x <<< (w*j)) = field w i x := by
  rw [field,field,mul_add,add_comm (w*i),pow_add,← Nat.div_div_eq_div_mul,
    Nat.shiftLeft_eq,Nat.mul_div_cancel _ (by positivity)]

lemma left_blank (w x : ℕ) (h : i < j) : field w i (x <<< (w*j)) = 0 := by
  rw [field,Nat.shiftLeft_eq,← Nat.mod_mul_right_div_self]
  have hd : 2^(w*i)*2^w ∣ x*2^(w*j) := by
    rw [← pow_add,← Nat.mul_succ]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.mul_le_mul_left _ h)) _
  rw [Nat.mod_eq_zero_of_dvd hd,Nat.zero_div]

lemma left_at (w i j x : ℕ) :
    field w i (x <<< (w*j)) = if i < j then 0 else field w (i-j) x := by
  split
  · exact left_blank w x (by assumption)
  · have hh : i-j+j=i := by omega
    simpa only [hh] using left_move w (i-j) j x

lemma past (h : x < 2^(w*i)) : field w i x = 0 := by
  rw [field,Nat.div_eq_of_lt h,Nat.zero_mod]

lemma field_rep_one (hw : 0 < w) (i n : ℕ) :
    field w i (rep w n) = if i < n then 1 else 0 := by
  split
  · rename_i h
    simpa using field_rep hw h (one_lt_pow₀ (show (1:ℕ)<2 from by decide) hw.ne')
  · apply past
    have hp := one_lt_pow₀ (by decide : (1:ℕ)<2) hw.ne'
    have hl := Nat.le_mul_of_pos_right (rep w n) (show 0 < (2:ℕ)^w-1 by omega)
    have he := rep_mul w n
    apply lt_of_lt_of_le (show rep w n < 2^(w*n) by omega)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

lemma mul_head (h : (x % 2^w)*a < 2^w) : x*a / 2^w = x / 2^w*a := by
  have he : x*a = (x % 2^w)*a + 2^w*(x / 2^w*a) := by
    rw [← mul_assoc,← add_mul]
    exact congrArg (·*a) (Nat.mod_add_div _ _).symm
  rw [he,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add]

lemma scale (h : ∀ k, field w k x * a < 2^w) (i : ℕ) :
    field w i (x*a) = field w i x * a := by
  induction i generalizing x with
  | zero =>
    have hm := h 0
    rw [field_initial] at hm
    rw [field_initial,field_initial,← Nat.mod_mul_mod,Nat.mod_eq_of_lt hm]
  | succ i ih =>
    have hm := h 0
    rw [field_initial] at hm
    rw [field_next,field_next,mul_head hm]
    exact ih (fun k => by rw [← field_next]; exact h _)

lemma uncarry (h : ∀ k, field w k x + field w k y < 2^w) (i : ℕ) :
    field w i (x+y) = field w i x + field w i y := by
  induction i generalizing x y with
  | zero =>
    have hm := h 0
    rw [field_initial,field_initial] at hm
    rw [field_initial,field_initial,field_initial,Nat.add_mod,Nat.mod_eq_of_lt hm]
  | succ i ih =>
    have hm := h 0
    rw [field_initial,field_initial] at hm
    rw [field_next,field_next,field_next,Nat.add_div (by positivity),ite_eq_right (by omega),add_zero]
    exact ih (fun k => by rw [← field_next,← field_next];exact h _)

end OrderTriple.Witness.Packed

/-
  Disjoint exchanges of packed fields preserve all the entries.
-/
namespace OrderTriple.Witness.Packed

variable {w n h i x y t a : ℕ}

def Has (w x a : ℕ) : Prop := ∃ i, field w i x = a

structure Separate (w h t : ℕ) : Prop where
  bounded (i : ℕ) : field w i t ≤ 1
  next (i : ℕ) : field w i t = 1 → field w (i+h) t = 0

lemma trim (ht : ∀ i, field w i t ≤ 1) : Separate w h (firstOnly w h t) := by
  constructor
  · intro i
    have hp := ht i
    have hq : field w i (t <<< (w*h)) ≤ 1 := by
      rw [left_at]
      split
      · decide
      · apply ht
    rw [firstOnly,field_xor,field_and]
    interval_cases field w i t <;> interval_cases field w i (t <<< (w*h)) <;> decide
  intro i he
  rw [firstOnly,field_xor,field_and] at he ⊢
  rw [left_move]
  have h₁ : field w i t = 1 := by
    have hr := ht i
    by_contra hne
    rw [show field w i t=0 by omega,Nat.zero_and,Nat.xor_zero] at he
    contradiction
  rw [h₁]
  have hh := ht (i+h)
  interval_cases field w (i+h) t <;> decide

lemma separated (hw : 0 < w) (h n q : ℕ) : Separate w h (picks w n h q) := by
  apply trim
  intro i
  rw [field_and,field_rep_one hw]
  exact Nat.and_le_right.trans (by split <;> decide)

lemma Separate.change (ht : Separate w h t) (x i : ℕ) :
    field w i (diff w h x t) =
      if field w i t = 1 then field w i x ^^^ field w (i+h) x else 0 := by
  have hm (j : ℕ) : field w j t * (2^w-1) < 2^w := by
    have hj := ht.bounded j
    have hp := Nat.two_pow_pos w
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ hj)
    rw [one_mul]
    omega
  rw [diff,field_and,scale hm i]
  split
  · rename_i he
    rw [he,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (field_below _ _ _),
      field_xor,field_shift]
  · rename_i he
    have hf := ht.bounded i
    rw [show field w i t = 0 by omega,zero_mul,Nat.and_zero]

lemma Separate.moved (ht : Separate w h t) (x : ℕ) (hi : field w i t = 1) :
    field w (i+h) (swap w h x t) = field w i x := by
  rw [swap,field_xor,field_xor,left_move,ht.change,ht.change,ht.next i hi,
    ite_eq_right (by decide),hi,ite_eq_left rfl,Nat.xor_zero]
  rw [Nat.xor_comm (field w i x),← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

lemma Separate.back (ht : Separate w h t) (x : ℕ) (hi : field w i t = 1) :
    field w i (swap w h x t) = field w (i+h) x := by
  have hb : field w i (diff w h x t <<< (w*h)) = 0 := by
    rw [left_at]
    split
    · rfl
    · rw [ht.change,ite_eq_right]
      intro he
      have hg := ht.next _ he
      rw [show i-h+h=i by omega] at hg
      omega
  rw [swap,field_xor,hb,Nat.xor_zero,field_xor,ht.change,hi,ite_eq_left rfl,
    ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

lemma Has.exchanged (ha : Has w x a) (ht : Separate w h t) : Has w (swap w h x t) a := by
  obtain ⟨i,rfl⟩ := ha
  by_cases hi : field w i t = 1
  · exact ⟨_,ht.moved x hi⟩
  by_cases hj : h ≤ i ∧ field w (i-h) t = 1
  · exact ⟨i-h,by rw [ht.back x hj.2,Nat.sub_add_cancel hj.1]⟩
  refine ⟨i,?_⟩
  rw [swap,field_xor,field_xor,ht.change,ite_eq_right hi,Nat.xor_zero,left_at]
  split
  · rw [Nat.xor_zero]
  · rw [ht.change,ite_eq_right (fun e => hj ⟨by omega,e⟩),Nat.xor_zero]

end OrderTriple.Witness.Packed

/-
  A sorting network used only as a permutation. The final table is checked
  separately, so coverage requires no sortedness assumption.
-/
namespace OrderTriple.Witness.Packed

variable {w n k x a : ℕ}

lemma Has.banded (ha : Has w x a) (hw : 0 < w) (n f k : ℕ) : Has w (band w n f k x) a := by
  induction k generalizing x with
  | zero => exact ha
  | succ k ih => exact ih (ha.exchanged (separated hw _ _ _))

lemma Has.staged (ha : Has w x a) (hw : 0 < w) (n k : ℕ) : Has w (stages w n x k) a := by
  induction k with
  | zero => exact ha
  | succ k ih => exact ih.banded hw _ _ _

lemma Has.sorted (ha : Has w x a) (hw : 0 < w) (k : ℕ) :
    Has w (network w k x) a := (ha.staged hw _ _).banded hw _ _ _

end OrderTriple.Witness.Packed

/-

Moving selected digits by a fixed offset. Failure returns a false bit,
including for overlap and for truncation at the lower end.
-/
namespace OrderTriple.Witness.Packed

variable {w n h f x i a t : ℕ} {up : Bool}

lemma flags_cases (hw : 0 < w) (n f i : ℕ) :
    field w i (flags w n f) = 0 ∨ field w i (flags w n f) = 2^w-1 := by
  have hl (j : ℕ) : field w j (f &&& rep w n) ≤ 1 := by
    rw [field_and,field_rep_one hw]
    exact Nat.and_le_right.trans (by split <;> decide)
  have hm (j : ℕ) : field w j (f &&& rep w n)*(2^w-1) < 2^w := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (hl j))
    rw [one_mul]
    have := Nat.two_pow_pos w
    omega
  rw [flags,two_val,scale hm]
  have hb := hl i
  interval_cases field w i (f &&& rep w n) <;> simp

lemma mask_full (he : field w i t = 2^w-1) (x : ℕ) :
    field w i (x &&& t) = field w i x := by
  rw [field_and,he,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (field_below _ _ _)]

lemma Has.split (ha : Has w x a) (hw : 0 < w) (n f : ℕ) :
    Has w (choose w n f x) a ∨ Has w (except w n f x) a := by
  obtain ⟨i,rfl⟩ := ha
  rcases flags_cases hw n f i with h|h
  · right
    exact ⟨i,by rw [except,choose,field_xor,field_and,h,Nat.and_zero,Nat.xor_zero]⟩
  left
  exact ⟨i,mask_full h x⟩

lemma slid_digits (hw : 0 < w) (up : Bool) (h n f i : ℕ) :
    field w i (slide up (w*h) (flags w n f)) = 0 ∨
    field w i (slide up (w*h) (flags w n f)) = 2^w-1 := by
  cases up
  · simp only [slide,Bool.false_eq_true,↓reduceIte,field_shift]
    exact flags_cases hw _ _ _
  simp only [slide,↓reduceIte,left_at]
  split
  · exact .inl rfl
  exact flags_cases hw _ _ _

lemma slide_mask (up : Bool) (d x t : ℕ) :
    slide up d (x &&& t) = slide up d x &&& slide up d t := by
  cases up
  · simp [slide,Nat.shiftRight_eq_div_pow,Nat.and_div_two_pow]
  exact Nat.shiftLeft_and_distrib

lemma clean (hw : 0 < w) (hdis : x &&& slide up (w*h) (flags w n f) = 0)
    (hx : field w i x ≠ 0) (y : ℕ) : field w i (slide up (w*h) (choose w n f y)) = 0 := by
  rcases slid_digits hw up h n f i with h|h
  · rw [choose,slide_mask,field_and,h,Nat.and_zero]
  have hh := mask_full h x
  rw [hdis,field_zero] at hh
  exact (hx hh.symm).elim

lemma Has.flowed (ha : Has w x a) (hw : 0 < w) (hp : a ≠ 0)
    (hok : (flow up w n h f x).1 = true) :
    Has w (flow up w n h f x).2 a := by
  change Has w ((except w n f x) ^^^ slide up (w*h) (choose w n f x)) a
  change ((_ &&& _ == 0) && (up || (slide up (w*h) (choose w n f x)) <<< (w*h) ==
    choose w n f x)) = true at hok
  rw [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,beq_iff_eq] at hok
  have hd : except w n f x &&& slide up (w*h) (flags w n f) = 0 := hok.1
  rcases ha.split hw n f with ⟨i,hi⟩|⟨i,hi⟩
  · have hs : Has w (slide up (w*h) (choose w n f x)) a := by
      rcases hok.2 with h₁|h₁
      · subst up
        exact ⟨i+h,(left_move _ _ _ _).trans hi⟩
      have h₂ := congrArg (field w i) h₁
      rw [left_at,hi] at h₂
      split at h₂
      · exact (hp h₂.symm).elim
      exact ⟨i-h,h₂⟩
    obtain ⟨j,hj⟩ := hs
    refine ⟨j,?_⟩
    have hz : field w j (except w n f x) = 0 := by
      by_contra hne
      exact hp (hj.symm.trans (clean hw hd hne x))
    rw [field_xor,hz,Nat.zero_xor,hj]
  exact ⟨i,by rw [field_xor,clean hw hd (hi ▸ hp) x,Nat.xor_zero,hi]⟩

end OrderTriple.Witness.Packed

/-

Sparse compression and expansion. The routing directions are advice.
Each accepted step is a lossless movement of all nonzero entries.
-/
namespace OrderTriple.Witness.Packed

variable {up : Bool} {w n j k x d f a b m : ℕ}

lemma Has.routed (ha : Has w x a) (hw : 0 < w) (hp : a ≠ 0)
    (h : (route up w n j k x d).1 = true) :
    Has w (route up w n j k x d).2 a := by
  induction k generalizing d x with
  | zero => exact ha
  | succ k ih =>
    rw [route] at h ⊢
    simp only [Bool.and_eq_true] at h
    exact ih (ha.flowed hw hp h.1) h.2

lemma Has.condensed (ha : Has w x a) (hw : 0 < w) (hp : a ≠ 0)
    (h : (condense w n k f x).1 = true) :
    Has w (condense w n k f x).2 a := ha.routed hw hp h

lemma Has.spread_out (ha : Has w x a) (hw : 0 < w) (hp : a ≠ 0)
    (h : (spread w b n m k x).1 = true) :
    Has w (spread w b n m k x).2 a := ha.routed hw hp h

end OrderTriple.Witness.Packed

/-

The residue field of a word is checked by the quotient identity. The
reciprocal approximation only chooses a quotient to try.
-/
namespace OrderTriple.Witness.Packed

variable {n b x i m f a : ℕ}

lemma clipped (hb : b < 96) (n i x : ℕ) : field 96 i (clip n b x) < 2^b := by
  have hr : (2:ℕ)^b-1 < 2^96 := by
    have := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) hb
    omega
  rw [clip,field_and,mask,two_val]
  apply lt_of_le_of_lt Nat.and_le_right
  rw [scale _ _,field_rep_one (by decide : 0 < 96)]
  · have := Nat.two_pow_pos b
    split <;> simp
  intro j
  rw [field_rep_one (by decide : 0 < 96)]
  split
  · rw [one_mul]; exact hr
  rw [zero_mul]; decide

lemma select_digit (h : choose 96 n f x = x) (hi : field 96 i x ≠ 0) :
    field 96 i (f &&& rep 96 n) = 1 := by
  have hb : field 96 i (f &&& rep 96 n) ≤ 1 := by
    rw [field_and,field_rep_one (by decide)]
    exact Nat.and_le_right.trans (by split <;> decide)
  by_contra he
  have hz : field 96 i (f &&& rep 96 n) = 0 := by omega
  have heq := congrArg (field 96 i) h
  rw [choose,field_and,flags,two_val,scale _ _,hz,zero_mul,Nat.and_zero] at heq
  · exact hi heq.symm
  intro j
  have hl : field 96 j (f &&& rep 96 n) ≤ 1 := by
    rw [field_and,field_rep_one (by decide)]
    exact Nat.and_le_right.trans (by split <;> decide)
  omega

lemma stamp_sound (hm : m < 2^24) (hs : (stamp n m x).1 = true)
    (hi : field 96 i x = a) (hp : a ≠ 0) :
    field 96 i (stamp n m x).2 = word m a := by
  let q := clip n 66 (quotient n m x)
  let r := clip n 24 (x - q*m)
  let f := nz 96 n x
  change ((clip n 66 x == x) && (q*m+r == x) && (choose 96 n f x == x) && (belowMask n m r)) = true at hs
  simp only [Bool.and_eq_true,beq_iff_eq] at hs
  have hq (j : ℕ) : field 96 j q*m < 2^90 := by
    have hh := Nat.mul_lt_mul'' (clipped (by decide : 66 < 96) n j (quotient n m x)) hm
    exact hh
  have hq' (j : ℕ) : field 96 j (q*m) = field 96 j q*m :=
    scale (fun l => (hq l).trans (by decide)) _
  have hr (j : ℕ) : field 96 j r < 2^24 := clipped (by decide : 24 < 96) _ _ _
  have hv : field 96 i q*m + field 96 i r = a := by
    have hx := congrArg (field 96 i) hs.1.1.2
    rw [uncarry _ _,hq',hi] at hx
    · exact hx
    intro j
    rw [hq']
    have := hq j
    have := hr j
    omega
  have hx (j : ℕ) : field 96 j x < 2^66 := by
    rw [← hs.1.1.1]
    exact clipped (by decide : 66 < 96) _ _ _
  have hf (j : ℕ) : field 96 j (f &&& rep 96 n) ≤ 1 := by
    rw [field_and,field_rep_one (by decide)]
    exact Nat.and_le_right.trans (by split <;> decide)
  let s := r+(f &&& rep 96 n)
  have hu (j : ℕ) : field 96 j s = field 96 j r + field 96 j (f &&& rep 96 n) :=
    uncarry (fun l => by have := hr l; have := hf l; omega) _
  have hh (j : ℕ) : field 96 j s < 2^24+1 := by
    rw [hu]
    have := hr j
    have := hf j
    omega
  have hz (j : ℕ) : field 96 j (s*2^66) = field 96 j s * 2^66 :=
    scale (fun l => by have := hh l; omega) _
  change field 96 i (x+s*(1 <<< 66)) = _
  rw [two_val,uncarry _ _,hz,hu,hi,select_digit hs.1.2 (hi ▸ hp)]
  · have hrr : field 96 i r < m := by
      have hg := hs.2
      rw [belowMask,two_val] at hg
      simp only [beq_iff_eq] at hg
      have hb := clipped (by decide : 24 < 96) n i (r+rep 96 n*(2^24-m))
      have hi' : i < n := by
        have ht := select_digit hs.1.2 (i := i) (hi ▸ hp)
        rw [field_and,field_rep_one (by decide)] at ht
        split at ht
        · assumption
        simp at ht
      have hl (j : ℕ) : field 96 j (rep 96 n*(2^24-m)) ≤ 2^24 := by
        rw [scale _ _,field_rep_one (by decide)]
        · split <;> simp
        intro l
        rw [field_rep_one (by decide)]
        split <;> simp
        omega
      rw [hg,uncarry _ _,field_rep (by decide) hi' (by omega)] at hb
      · omega
      intro l
      have := hr l
      have := hl l
      omega
    rw [word,← hv,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hrr]
  intro j
  rw [hz]
  have := hx j
  have := hh j
  omega

end OrderTriple.Witness.Packed

/-

Verify the placement of every occupied entry of a residue row.
-/
namespace OrderTriple.Witness.Packed

variable {n i x m f a b : ℕ}

lemma ticks_mul (n : ℕ) :
    ticks n * (2^96-1) + rep 96 (n+1) = (n+1)*2^(96*n) := by
  induction n with
  | zero => norm_num [ticks,rep]
  | succ n ih =>
    have he : (n+1+1)*2^(96*(n+1)) =
        (ticks n + (n+1)*2^(96*n))*(2^96-1) + rep 96 (n+1+1) := by
      rw [rep_succ (by decide) (n+1),show 96*(n+1) = 96*n+96 by omega,pow_add]
      have hr := rep_mul 96 (n+1)
      rw [show 96*(n+1) = 96*n+96 by omega,pow_add] at hr
      rw [add_mul]
      linear_combination -ih - hr
    rw [ticks,Nat.shiftLeft_eq,two_val,he,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by decide)]

lemma ticks_step (n : ℕ) : ticks (n+1) = ticks n + (n+1)*2^(96*n) := by
  have he := ticks_mul (n+1)
  rw [rep_succ (by decide) (n+1),show 96*(n+1) = 96*n+96 by omega,pow_add] at he
  have hr := rep_mul 96 (n+1)
  rw [show 96*(n+1) = 96*n+96 by omega,pow_add] at hr
  have ht := ticks_mul n
  apply Nat.eq_of_mul_eq_mul_right (by decide : (0:ℕ) < 2^96-1)
  linear_combination he - hr - ht

lemma tick_end (hn : n < 2^24) : ticks n < 2^(96*n) := by
  have ht := ticks_mul n
  have hl := Nat.mul_lt_mul_of_pos_right (show n+1 < 2^96-1 by omega)
    (Nat.two_pow_pos (96*n))
  rw [← ht, mul_comm (2^96-1)] at hl
  exact Nat.lt_of_mul_lt_mul_right ((Nat.le_add_right _ _).trans_lt hl)

lemma tick_at (hn : n < 2^24) (hi : i < n) : field 96 i (ticks n) = i+1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hb := tick_end (n:=n) (by omega)
    rw [ticks_step]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst i
      rw [field,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hb,zero_add,
        Nat.mod_eq_of_lt (by omega)]
    rw [← field_mod h,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hb]
    exact ih (by omega) h

lemma bound_at (hi : field 96 i x ≠ 0) (h : x >>> (96*m) = 0) : i < m := by
  by_contra! hn
  apply hi
  apply past
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at h
  replace h := h.resolve_left (by positivity)
  exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn))

lemma clip_field (hi : i < n) (hb : b < 96) (x : ℕ) :
    field 96 i (clip n b x) = field 96 i x % 2^b := by
  have h := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) hb
  rw [clip,mask,two_val,field_and,field_rep (by decide) hi (by omega),
    Nat.and_two_pow_sub_one_eq_mod]

lemma word_nonzero (m a : ℕ) : word m a ≠ 0 := by unfold word; positivity

lemma word_low (ha : a < 2^66) (m : ℕ) : word m a % 2^66 = a := by
  rw [word,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]

lemma aligned_at (hm : m < 2^24) (ha : a < 2^66) (h : aligned m x = true)
    (hi : field 96 i x = word m a) : i = a % m := by
  let f := nz 96 m x
  change ((x >>> (96*m) == 0) && (clip m 66 x + choose 96 m f (ticks m)*(1 <<< 66) == x)) = true at h
  simp only [Bool.and_eq_true,beq_iff_eq,two_val] at h
  have hl := bound_at (show field 96 i x ≠ 0 from hi ▸ word_nonzero _ _) h.1
  let z := choose 96 m f (ticks m)
  have hb (j : ℕ) : field 96 j z < 2^24 := by
    apply lt_of_le_of_lt (show field 96 j z ≤ field 96 j (ticks m) by
      rw [show z = choose 96 m f (ticks m) from rfl,choose,field_and]
      exact Nat.and_le_left)
    by_cases hj : j < m
    · rw [tick_at hm hj]; omega
    rw [past ((tick_end hm).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega : m ≤ j))))]
    decide
  have hz (j : ℕ) : field 96 j (z*2^66) = field 96 j z * 2^66 :=
    scale (fun l => by have := hb l; omega) _
  have hx : field 96 i (clip m 66 x + z*2^66) = word m a := (congrArg (field 96 i) h.2).trans hi
  rw [uncarry _ _,hz,clip_field hl (by decide),hi,word_low ha,word] at hx
  · rcases flags_cases (by decide : 0 < 96) m f i with he|he
    · have ht : field 96 i z = 0 := by rw [show z = choose 96 m f (ticks m) from rfl,choose,field_and,he,Nat.and_zero]
      omega
    have ht : field 96 i z = i+1 := (mask_full he (ticks m)).trans (tick_at hm hl)
    omega
  intro l
  rw [hz]
  have := clipped (by decide : 66 < 96) m l x
  have := hb l
  omega

end OrderTriple.Witness.Packed

/-

The first occurrences of each residue make one row. Keep both a
sequential list for scanning and a table indexed by residue.
-/
namespace OrderTriple.Witness.Packed

def InRow (m : ℕ) (z : Row) (a : ℕ) : Prop :=
  (∃ i, i < z.len ∧ field 96 i z.dense = word m a) ∧ field 96 (a % m) z.slots = word m a

variable {n m k d x f a : ℕ}

lemma stampRow_sound (hm : m < 2^24) (ha : a < 2^66)
    (hx : Has 96 (choose 96 n f x) (word m a))
    (h : (stampRow n m k f x).1 = true) :
    InRow m (stampRow n m k f x).2 a := by
  unfold stampRow at h ⊢
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have hp := word_nonzero m a
  have hd := hx.condensed (by decide) hp h.1.1.1
  have hs := hd.spread_out (by decide) hp h.1.2
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := hs
  exact ⟨⟨i,bound_at (hi ▸ hp) h.1.1.2,hi⟩, (aligned_at hm ha h.2 hj) ▸ hj⟩

lemma peel_sound (hm : m < 2^24) (ha : a < 2^66)
    (hx : Has 96 x (word m a)) (h : (peel n m k d x).1 = true) :
    ∃ z ∈ (peel n m k d x).2, InRow m z a := by
  induction d generalizing x with
  | zero =>
    obtain ⟨i,hi⟩ := hx
    simp only [peel,beq_iff_eq] at h
    rw [h,field_zero] at hi
    exact (word_nonzero _ _ hi.symm).elim
  | succ d ih =>
    rw [peel] at h ⊢
    simp only [Bool.and_eq_true] at h
    rcases hx.split (by decide) n (takeFirst 96 66 n x) with h₁|h₂
    · exact ⟨_,List.mem_cons_self,stampRow_sound hm ha h₁ h.1⟩
    obtain ⟨r,hr,he⟩ := ih h₂ h.2
    exact ⟨r,List.mem_cons_of_mem _ hr,he⟩

theorem rows_sound (hm : m < 2^24) (ha : a < 2^66) (hp : a ≠ 0)
    (hx : Has 96 x a) (h : (buildRows m k d x).1 = true) :
    ∃ z ∈ (buildRows m k d x).2, InRow m z a := by
  obtain ⟨i,hi⟩ := hx
  unfold buildRows at h ⊢
  simp only [Bool.and_eq_true] at h
  have he : Has 96 (stamp (1 <<< k) m x).2 (word m a) := ⟨i,stamp_sound hm h.1 hi hp⟩
  exact peel_sound hm ha (he.sorted (by decide) k) h.2

end OrderTriple.Witness.Packed

/-

Select packed fields from alternating blocks of two vectors.
-/
namespace OrderTriple.Witness.Packed

variable {h n x y i k : ℕ}

lemma low_bits (h i : ℕ) : field 24 i ((1 <<< (24*h))-1) =
    if i < h then 2^24-1 else 0 := by
  rw [two_val]
  split
  · rename_i hi
    have hs := rep_mul 24 h
    have hp := Nat.two_pow_pos (24*h)
    rw [show 2^(24*h)-1=rep 24 h * (2^24-1) by omega]
    exact field_rep (by decide) hi (by decide)
  rename_i hi
  have := Nat.two_pow_pos (24*h)
  exact past ((show 2^(24*h)-1 < 2^(24*h) by omega).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))))

lemma stripe_field (hh : 0 < h) (hi : i < n) :
    field 24 i (stripe n h) = if i % (2*h) < h then 2^24-1 else 0 := by
  have hl : (1:ℕ) <<< (24*h) - 1 < 2^(24*(2*h)) := by
    rw [two_val]
    have := Nat.two_pow_pos (24*h)
    exact lt_of_lt_of_le (show 2^(24*h)-1 < 2^(24*h) by omega)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  have hb : i < 2*h*(n/(2*h)+1) := by
    have ht := Nat.mod_lt n (by omega : 0 < 2*h)
    have := Nat.mod_add_div n (2*h)
    rw [Nat.mul_succ]
    omega
  rw [stripe,field_copies (by decide) (by omega) hl hb,low_bits]

lemma weave_field (hh : 0 < h) (hi : i < n) (x y : ℕ) :
    field 24 i (weave n h x y) =
      if i % (2*h) < h then field 24 i x else field 24 i y := by
  rw [weave,Nat.and_comm,field_xor]
  have hs := stripe_field hh hi
  split at hs
  · rename_i h
    rw [mask_full hs,field_xor,ite_eq_left h,Nat.xor_comm (field 24 i x),
      ← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rename_i h
  rw [field_and,hs,Nat.and_zero,Nat.xor_zero,ite_eq_right h]

lemma loc_step (i : ℕ) (hh : 0 < h) :
    loc i h =
    if loc i (2*h) % (2*h) < h then loc i (2*h) else loc i (2*h) + 3*h := by
  have h₂ : 0 < 2*h := by omega
  have he : loc i (2*h) % (2*h) = i % (2*h) := by
    rw [loc,← mul_assoc,mul_comm 3 (2*h),mul_assoc,Nat.add_mul_mod_self_left]
  rw [he]
  unfold loc
  have hr := Nat.mod_lt i h₂
  have h' := Nat.mod_add_div i (2*h)
  rw [mul_assoc] at h'
  split
  · have hv : i / h = 2*(i/(2*h)) := by
      apply Nat.div_eq_of_lt_le
      · rw [mul_comm _ h,mul_left_comm]; omega
      rw [add_mul,mul_comm _ h,mul_left_comm]
      omega
    rw [hv]
    ring
  have hv : i / h = 2*(i/(2*h))+1 := by
    apply Nat.div_eq_of_lt_le
    · rw [add_mul,mul_comm _ h,mul_left_comm]; omega
    rw [add_mul,add_mul,mul_comm _ h,mul_left_comm]
    omega
  rw [hv]
  ring

lemma flatten_step (hi : i < n) (x k : ℕ) :
    field 24 (loc i (2^k)) (flatten n x k) = field 24 (4*i) x := by
  induction k with
  | zero => rw [flatten,pow_zero,loc,Nat.div_one,one_mul,show i+3*i=4*i by omega]
  | succ k ih =>
    have hh := Nat.two_pow_pos k
    have he := Nat.mod_add_div i (2*2^k)
    have hl : loc i (2*2^k) < 4*n := by unfold loc; omega
    rw [pow_succ',flatten,two_val,weave_field hh hl,field_shift]
    conv => rhs; rw [← ih,loc_step i hh]
    split <;> rfl

lemma flat_field (hi : i < n) (hk : n ≤ 2^k) (x : ℕ) :
    field 24 i (flatten n x k) = field 96 i x % 2^24 := by
  have hh : loc i (2^k) = i := by rw [loc,Nat.div_eq_of_lt (hi.trans_le hk)]; simp
  rw [← hh,flatten_step hi,hh,field,field,Nat.mod_mod_of_dvd _ (by decide : 2^24 ∣ (2:ℕ)^96),
    show 24*(4*i)=96*i by omega]

end OrderTriple.Witness.Packed

/-

Reversing fields for the case in which the scalar is the sum.
-/
namespace OrderTriple.Witness.Packed

variable {b i j k m n h : ℕ}

lemma mod_block (hb : h ∣ b) (hj : b ≤ j) (hp : j < b+h) : j % h = j-b := by
  obtain ⟨a,rfl⟩ := hb
  have he : j = j-h*a+h*a := by omega
  conv => lhs; rw [he,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

lemma mirror_piece (hb : 2^k ∣ b) (hn : b+2^k ≤ n)
    (hi : b ≤ i) (hj : b ≤ j) (he : i+j+1 = 2*b+2^k) (x : ℕ) :
    field 24 i (mirror n k x) = field 24 j x := by
  induction k generalizing b i j x with
  | zero =>
    rw [pow_zero] at he
    rw [mirror,show i=j by omega]
  | succ k ih =>
    rw [pow_succ'] at hb hn he
    have h := Nat.two_pow_pos k
    have hd := dvd_trans (dvd_mul_left (2^k) 2) hb
    rw [mirror,two_val]
    rcases lt_or_ge i (b+2^k) with hi'|hi'
    · have hr := mod_block hb (j:=j-2^k) (by omega) (by omega)
      rw [ih hd (by omega) hi (j:=j-2^k) (by omega) (by omega),
        weave_field h (by omega),hr,ite_eq_left (by omega),field_shift,show j-2^k+2^k=j by omega]
    have hr := mod_block hb (j:=j+2^k) (by omega) (by omega)
    rw [ih (dvd_add hd (dvd_refl _)) (by omega) hi' (j:=j+2^k) (by omega) (by omega),
      weave_field h (by omega),hr,ite_eq_right (by omega),left_move]

lemma backwards_field (hi : i < m) (x : ℕ) :
    field 24 (m-1-i) (backwards m x) = field 24 i x := by
  have hk : m < 2^(m.log2+1) := Nat.lt_log2_self
  simp only [backwards,two_val,field_shift]
  exact mirror_piece (b:=0) (dvd_zero _) (by omega) (by omega) (by omega) (by omega) _

end OrderTriple.Witness.Packed

/-

The low 19 bits of each nonempty slot become a signature. Empty slots
receive a separate signature. Complements implement negative summands.
-/
namespace OrderTriple.Witness.Packed

variable {n m i a b s x y : ℕ}

lemma word_high (hm : m < 2^24) (hm' : 0 < m) (ha : a < 2^66) : word m a < 2^95 := by
  unfold word
  have := Nat.mod_lt a hm'
  omega

lemma shr_top (i x : ℕ) : field 96 i (x >>> 95) % 2 = field 96 i x / 2^95 := by
  rw [field,field,Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,mul_comm (2^95),
    ← Nat.div_div_eq_div_mul,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ (2:ℕ)^96),
    show (2:ℕ)^96=2^95*2 by decide]
  rw [Nat.mod_mul_right_div_self]

lemma nz_word (hm : m < 2^24) (hm' : 0 < m) (ha : a < 2^66) (hi : i < n)
    (hx : field 96 i x = word m a) : field 96 i (nz 96 n x) = 1 := by
  obtain ⟨e,he,hh⟩ := field_add 96 i x (rep 96 n * (2^95-1))
  rw [hx,field_rep (by decide) hi (by decide)] at hh
  rw [nz,two_val,field_and,field_rep_one (by decide),ite_eq_left hi,
    show (1:ℕ)=2^1-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  have hl := word_high hm hm' ha
  have hp := word_nonzero m a
  change field 96 i ((x + rep 96 n * (2^95-1)) >>> 95) % 2 = 1
  rw [shr_top,hh]
  omega

lemma pad_bounded (m x j : ℕ) : field 96 j (rep 96 m ^^^ nz 96 m x) ≤ 1 := by
  have hr : field 96 j (rep 96 m) ≤ 1 := by
    rw [field_rep_one (by decide)]
    split <;> decide
  have hz : field 96 j (nz 96 m x) ≤ 1 := by
    rw [nz,field_and]
    exact Nat.and_le_right.trans hr
  rw [field_xor]
  interval_cases field 96 j (rep 96 m) <;> interval_cases field 96 j (nz 96 m x) <;> decide

lemma labels_bound (m s x : ℕ) : labels m s x < 2^(24*m) := by
  rw [labels,two_val]
  exact Nat.mod_lt _ (by positivity)

lemma labels_field (hm : m < 2^24) (hm' : 0 < m) (ha : a < 2^66) (hi : i < n)
    (hs : s ≤ 8) (hx : field 96 i x = word m a) :
    field 24 i (labels n s x) = a % 2^19 * 16 := by
  let t := rep 96 n ^^^ nz 96 n x
  have hf (j : ℕ) : field 96 j (clip n 19 x * 16) = field 96 j (clip n 19 x) * 16 :=
    scale (fun l => by have := clipped (by decide : 19 < 96) n l x; omega) _
  have ht (j : ℕ) : field 96 j (t*s) = field 96 j t * s :=
    scale (fun l => (Nat.mul_le_mul (pad_bounded n x l) hs).trans_lt (by decide)) _
  have hz : field 96 i t = 0 := by
    unfold t
    rw [field_xor,nz_word hm hm' ha hi hx,field_rep_one (by decide),ite_eq_left hi,Nat.xor_self]
  have hc (j : ℕ) : field 96 j (clip n 19 x * 16) + field 96 j (t*s) < 2^96 := by
    rw [hf,ht]
    have := clipped (by decide : 19 < 96) n j x
    have hh : field 96 j t*s ≤ 1*8 := Nat.mul_le_mul (pad_bounded n x j) hs
    omega
  rw [labels,two_val,field_mod hi,flat_field hi Nat.lt_log2_self.le,padded,uncarry hc,
    hf,ht,hz,zero_mul,add_zero,clip_field hi (by decide),hx,word,Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (by decide : 2^19 ∣ (2:ℕ)^66) _),add_zero,
    Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

lemma complemented (hi : i < m) (hx : x < 2^(24*m)) :
    field 24 i ((1 <<< (24*m))-1-x) + field 24 i x = 2^24-1 := by
  have hd : 2^(24*i) ∣ (2:ℕ)^(24*m) :=
    Nat.pow_dvd_pow 2 (Nat.mul_le_mul_left _ hi.le)
  have hq : (2^(24*m)-1-x) / 2^(24*i) + x / 2^(24*i) = (2^(24*m)-1) / 2^(24*i) := by
    obtain ⟨p,hp⟩ := hd
    rw [hp] at hx ⊢
    rw [Nat.sub_sub,add_comm 1,Nat.mul_sub_div _ _ _ hx]
    have he := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (24*i))).mpr
      (show x < p*2^(24*i) by rw [mul_comm]; exact hx)
    have h₀ := Nat.mul_sub_div 0 _ _ ((Nat.zero_le _).trans_lt hx)
    simp only [Nat.zero_add,Nat.zero_div] at h₀
    rw [h₀]
    exact (show ∀ p q : ℕ, q < p → p-(q+1)+q = p-1 by intro p q h; omega) _ _ he
  have hz := low_bits m i
  rw [ite_eq_left hi,two_val,field,← hq,Nat.add_mod] at hz
  rw [two_val,field,field]
  omega

end OrderTriple.Witness.Packed

/-

Exact inspection of all reported positions. The low bit gives an index
proposal using B^i = 1 + i*(B-1) modulo (B-1)^2. The verifier does not
trust this proposal and accepts only after removing every flag.
-/
namespace OrderTriple.Witness.Packed

variable {x a b c u v i j m n f : ℕ} {test : ℕ → Bool} {rev : Bool}

lemma singleton_off (h : i ≠ j) : field 24 i ((1 <<< 23) <<< (24*j)) = 0 := by
  rw [left_at]
  split
  · rfl
  exact past (by
    rw [two_val]
    apply Nat.pow_lt_pow_right (by decide)
    omega)

lemma inspect_sound (h : inspect test f x = true) (hi : field 24 i x ≠ 0) : test i = true := by
  induction f generalizing x with
  | zero =>
    simp only [inspect,beq_iff_eq] at h
    rw [h,field_zero] at hi
    contradiction
  | succ f ih =>
    simp only [inspect,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with h|h
    · rw [h,field_zero] at hi
      contradiction
    by_cases he : i = locate x
    · rw [he]
      exact h.1
    apply ih h.2
    rwa [field_xor,singleton_off he,Nat.xor_zero]

lemma fetch_word (ha : a < 2^66) (hi : field 96 i x = word m a) : fetch x i = a := by
  have he := congrArg (· % 2^66) hi
  rw [field,Nat.mod_mod_of_dvd _ (by decide : 2^66 ∣ (2:ℕ)^96),word_low ha] at he
  rw [fetch,Nat.shiftRight_eq_div_pow,two_val]
  exact he

def adds (rev : Bool) (a u v : ℕ) : Prop := if rev then a=u+v else a+u=v

lemma exactAt_sound (hu : u < 2^66) (hv : v < 2^66)
    (hb : field 96 ((i+offset rev m a) % m) b = word m u)
    (hc : field 96 (place rev n i) c = word m v)
    (he : adds rev a u v) (hg : a.Coprime u) (h : exactAt rev m n b c a i = true) : False := by
  have h₁ := fetch_word hu hb
  have h₂ := fetch_word hv hc
  simp only [exactAt,h₁,h₂,hg.gcd_eq_one] at h
  cases rev <;> simp only [adds,Bool.false_eq_true,↓reduceIte] at he <;>
    simp [he] at h

lemma off_aligned (hm : 0 < m) (hd : m ∣ n) (hi : i < n) (hr : i % m = v % m)
    (he : adds rev a u v) : (place rev n i + offset rev m a) % m = u % m := by
  have hv : i ≡ v [MOD m] := hr
  cases rev
  · change a+u=v at he
    change (i+(m-a % m)) % m = u % m
    rw [Nat.add_mod,hr,← Nat.add_mod,← he,add_comm a,add_assoc]
    have hz : m ∣ a+(m-a % m) := by
      have := Nat.mod_lt a hm
      have := Nat.mod_add_div a m
      exact ⟨a/m+1,by rw [mul_add,mul_one];omega⟩
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd hz,add_zero,Nat.mod_mod]
  change a=u+v at he
  change (n-1-i+(a+1) % m) % m=u % m
  rw [Nat.add_mod_mod]
  apply Nat.ModEq.add_right_cancel' i
  rw [show n-1-i+(a+1)+i=n+(u+v) by omega]
  exact (hd.modEq_zero_nat.add (Nat.ModEq.refl _)).trans
    (by rw [zero_add]; exact Nat.ModEq.add_left _ hv.symm)

lemma place_involutive (rev : Bool) (h : i < n) :
    place rev n (place rev n i) = i := by
  cases rev <;> simp [place]
  omega

lemma place_lt (rev : Bool) (h : i < n) : place rev n i < n := by
  cases rev <;> simp [place] <;> omega

end OrderTriple.Witness.Packed

/-

A single scan against a cyclic row and a stack of rows. A primitive
solution would produce a flag that fails exact inspection.
-/
namespace OrderTriple.Witness.Packed

variable {m k b c a i u v y z n : ℕ} {rev : Bool}

lemma amount_ok (he : adds rev a u v)
    (hs : if rev then z = v % 2^19*16 else z+v % 2^19*16 = 2^24-1) :
    2^23 ∣ amount rev a + u % 2^19*16 + z := by
  cases rev <;> simp only [amount,adds,Bool.false_eq_true,↓reduceIte] at *
  · omega
  omega

lemma turned_ok (hm : m < 2^24) (hm' : 0 < m) (hv : v < 2^66) (hi : i < n)
    (hc : field 96 i c = word m v) (rev : Bool) :
    let z := field 24 (place rev n i) (turned rev n c)
    if rev then z = v % 2^19*16 else z+v % 2^19*16 = 2^24-1 := by
  have hg := labels_field hm hm' hv hi (by decide : 8 ≤ 8) hc
  cases rev
  · exact (show field 24 i ((1 <<< (24*n))-1-labels n 8 c) + v % 2^19*16 = 2^24-1 by
      rw [← hg];exact complemented hi (labels_bound _ _ _))
  exact (backwards_field hi _).trans hg

lemma offset_le (rev : Bool) (hm : 0 < m) (a : ℕ) : offset rev m a ≤ m := by
  unfold offset
  split
  · exact (Nat.mod_lt _ hm).le
  exact Nat.sub_le _ _

lemma would_flag (hm : m < 2^24) (hm' : 0 < m) (hu : u < 2^66) (hv : v < 2^66)
    (hi : i < m*k) (hr : i % m = v % m)
    (hb : field 96 (u % m) b = word m u)
    (hc : field 96 i c = word m v)
    (he : adds rev a u v) :
    field 24 (place rev (m*k) i) (report rev m k b c a) ≠ 0 := by
  let n := m*k
  let j := place rev n i
  have hj := place_lt rev hi
  let y := copies 24 m k (labels m 4 b) >>> (24*offset rev m a)
  have hy : field 24 j y = u % 2^19*16 := by
    have hp : j+offset rev m a < m*(k+1) := by
      rw [Nat.mul_succ]
      exact add_lt_add_of_lt_of_le hj (offset_le rev hm' _)
    rw [show y = _ >>> _ from rfl,field_shift,field_copies (by decide) hm'
      (labels_bound _ _ _) hp,show j = place rev (m*k) i by rfl,
      off_aligned hm' (dvd_mul_right m k) hi hr he]
    exact labels_field hm hm' hu (Nat.mod_lt _ hm') (by decide) hb
  have hs := amount_ok he (turned_ok hm hm' hv hi hc rev)
  rw [← hy] at hs
  have hf := guard_clear (by decide : 2 ≤ 23) hj hs
  intro hz
  rw [report,field_xor,two_val,field_rep (by decide) hj (by decide),Nat.xor_eq_zero_iff] at hz
  exact (ne_of_lt hf) hz.symm

theorem clear_sound (hm : m < 2^24) (hm' : 0 < m) (hu : u < 2^66) (hv : v < 2^66)
    (hi : i < m*k) (hr : i % m = v % m)
    (hb : field 96 (u % m) b = word m u) (hc : field 96 i c = word m v)
    (he : adds rev a u v) (hg : a.Coprime u) (h : clear rev m k b c a = true) : False := by
  have hf := would_flag hm hm' hu hv hi hr hb hc he
  simp only [clear,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h|h
  · rw [h,field_zero] at hf
    contradiction
  have hp := inspect_sound h hf
  exact exactAt_sound hu hv (by rw [off_aligned hm' (dvd_mul_right m k) hi hr he]; exact hb)
    (by rw [place_involutive _ hi]; exact hc) he hg hp

end OrderTriple.Witness.Packed

/-

Prepare signatures once per row, sharing them between bounded scans.
-/
namespace OrderTriple.Witness.Packed

def LabelAt (rev : Bool) (x a : ℕ) : Prop :=
  if rev then x = a % 2^19*16 else x+a % 2^19*16=2^24-1

structure Carries (pos : Bool) (m : ℕ) (z : Ready) (a : ℕ) : Prop where
  list : ∃ i, i < z.len ∧ field 96 i z.dense = word m a
  table : field 96 (a % m) z.slots = word m a
  size : z.ltag < 2^(24*m)
  primary : pos = true → field 24 (a % m) z.ltag = a % 2^19*16
  secondary : LabelAt pos (field 24 (place pos m (a % m)) z.rtag) a

variable {m k bx cx b c a i u v y z n : ℕ} {rev : Bool} {r : Row}

lemma prep_sound (hm : m < 2^24) (hm' : 0 < m) (ha : a < 2^66)
    (h : InRow m r a) (pos : Bool) : Carries pos m (prep pos m r) a := by
  have hi := Nat.mod_lt a hm'
  refine ⟨h.1,h.2,?_,?_,?_⟩
  · unfold prep
    simp only
    split
    · exact labels_bound _ _ _
    exact Nat.two_pow_pos _
  · intro he
    subst pos
    exact labels_field hm hm' ha hi (by decide) h.2
  · simp only [prep,two_val,field_mod (place_lt pos hi)]
    exact turned_ok hm hm' ha hi h.2 pos

lemma produced (hm' : 0 < m) (hi : i < m*k) (hr : i % m = v % m)
    (hb : bx < 2^(24*m)) (hl : field 24 (u % m) bx = u % 2^19*16)
    (hc : LabelAt rev (field 24 (place rev (m*k) i) cx) v)
    (he : adds rev a u v) :
    field 24 (place rev (m*k) i) (detect rev m k bx cx a) ≠ 0 := by
  let j := place rev (m*k) i
  have hj := place_lt rev hi
  let y := copies 24 m k bx >>> (24*offset rev m a)
  have hy : field 24 j y = u % 2^19*16 := by
    have hp : j+offset rev m a < m*(k+1) := by
      rw [Nat.mul_succ]
      exact add_lt_add_of_lt_of_le hj (offset_le rev hm' _)
    rw [show y = _ >>> _ from rfl,field_shift,field_copies (by decide) hm' hb hp,
      show j = place rev (m*k) i by rfl,off_aligned hm' (dvd_mul_right m k) hi hr he,hl]
  have hs := amount_ok he hc
  rw [← hy] at hs
  have hf := guard_clear (by decide : 2 ≤ 23) hj hs
  intro hz
  rw [detect,field_xor,two_val,field_rep (by decide) hj (by decide),Nat.xor_eq_zero_iff] at hz
  exact (ne_of_lt hf) hz.symm

lemma verifyOne_sound (hm' : 0 < m) (hu : u < 2^66) (hv : v < 2^66)
    (hi : i < m*k) (hr : i % m = v % m)
    (hb : field 96 (u % m) b = word m u) (hc : field 96 i c = word m v)
    (hs : bx < 2^(24*m)) (hl : field 24 (u % m) bx = u % 2^19*16)
    (hx : LabelAt rev (field 24 (place rev (m*k) i) cx) v)
    (he : adds rev a u v) (hg : a.Coprime u) (h : verifyOne rev m k b c bx cx a = true) :
    False := by
  have hf := produced hm' hi hr hs hl hx he
  simp only [verifyOne,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with h|h
  · rw [h,field_zero] at hf
    contradiction
  have hp := inspect_sound h hf
  exact exactAt_sound hu hv (by rw [off_aligned hm' (dvd_mul_right m k) hi hr he]; exact hb)
    (by rw [place_involutive _ hi]; exact hc) he hg hp

end OrderTriple.Witness.Packed

/-

Assembling contiguous stacks of full entries and of their labels.
-/
namespace OrderTriple.Witness.Packed

variable {w x i j m k b c bx cx d a t u v len : ℕ} {rev : Bool}
    {z r s : Ready} {bs cs : List Ready}

lemma mount_left (hi : i < m) (w x y : ℕ) :
    field w i (mount w m x y) = field w i x := by
  rw [mount,two_val,← field_mod hi,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_mod,
    field_mod hi]

lemma mount_right (w m i x y : ℕ) :
    field w (m+i) (mount w m x y) = field w i y := by
  rw [mount,two_val,Nat.shiftLeft_eq,field,mul_add,pow_add,← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),zero_add]
  rfl

lemma sig_head (hi : i < m) (rev : Bool) (s : Ready) (cs : List Ready) :
    field 24 (place rev (m*(cs.length+1)) i) (sigPile rev m (s::cs)) =
      field 24 (place rev m i) s.rtag := by
  cases rev
  · exact mount_left hi _ _ _
  simp only [sigPile,place,↓reduceIte,Nat.mul_succ]
  rw [show m*cs.length+m-1-i=m*cs.length+(m-1-i) by omega,mount_right]

lemma sig_tail (hi : i < m*cs.length) (rev : Bool) (s : Ready) :
    field 24 (place rev (m*(cs.length+1)) (m+i)) (sigPile rev m (s::cs)) =
      field 24 (place rev (m*cs.length) i) (sigPile rev m cs) := by
  cases rev
  · exact mount_right _ _ _ _ _
  simp only [sigPile,place,↓reduceIte,Nat.mul_succ]
  rw [show m*cs.length+m-1-(m+i)=m*cs.length-1-i by omega,mount_left (by omega)]

lemma pile_sound (hm : 0 < m) (hs : s ∈ cs) (h : Carries rev m s v) :
    ∃ i, i < m*cs.length ∧ i % m=v % m ∧ field 96 i (pile m cs) = word m v ∧
      LabelAt rev (field 24 (place rev (m*cs.length) i) (sigPile rev m cs)) v := by
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    rw [List.length_cons,pile]
    rcases List.mem_cons.mp hs with h₁|h₁
    · subst a
      have hr := Nat.mod_lt v hm
      exact ⟨v % m,by rw [Nat.mul_succ];omega,Nat.mod_mod _ _,(mount_left hr _ _ _).trans h.table,
        by rw [sig_head hr]; exact h.secondary⟩
    obtain ⟨j,hj,hg,hv,hw⟩ := ih h₁
    exact ⟨m+j,by rw [Nat.mul_succ];omega,by rw [Nat.add_mod_left,hg],
      (mount_right _ _ _ _ _).trans hv,by rw [sig_tail hj]; exact hw⟩

lemma runLane_at (hi : i < len) (h : runLane rev m k b c bx cx d len = true) :
    verifyOne rev m k b c bx cx (fetch d i) = true := by
  induction len with
  | zero => omega
  | succ len ih =>
    rw [runLane,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with he|he
    · exact he.symm ▸ h.1
    exact ih he h.2

lemma runBox_sound (hm' : 0 < m) (ht : t < 2^66) (hu : u < 2^66) (hv : v < 2^66)
    (hi : a ≤ j) (hj : j < a+len) (hz : field 96 j z.dense = word m t)
    (hr : r ∈ bs) (hs : s ∈ cs) (hb : Carries true m r u) (hc : Carries rev m s v)
    (he : adds rev t u v) (hg : t.Coprime u)
    (h : runBox rev m z a len bs cs = true) : False := by
  obtain ⟨i,h₁,h₂,h₃,h₄⟩ := pile_sound hm' hs hc
  have hp := List.all_eq_true.mp h r hr
  have hd := runLane_at (by omega : j-a < len) hp
  have hy : field 96 (j-a) ((z.dense >>> (96*a)) % (1 <<< (96*len))) = word m t := by
    rw [two_val,field_mod (by omega),field_shift,Nat.sub_add_cancel hi,hz]
  rw [fetch_word ht hy] at hd
  exact verifyOne_sound hm' hu hv h₁ h₂ hb.table h₃ hb.size (hb.primary rfl) h₄ he hg hd

end OrderTriple.Witness.Packed

/-

Assign each triple of rows to the shortest of the three. Equal lengths
are assigned to the first list in the order of the equation.
-/
namespace OrderTriple.Witness.Packed

def primitive (t u v : ℕ) := t < 2^66 ∧ u < 2^66 ∧ v < 2^66 ∧
  t+u=v ∧ t.Coprime u ∧ v.Coprime t ∧ v.Coprime u

def Hit (m : ℕ) (q : Job) (j : ℕ) : Prop :=
  j < q.z.len ∧
  ∃ t u v, t < 2^66 ∧ u < 2^66 ∧ v < 2^66 ∧
    field 96 j q.z.dense = word m t ∧
    (∃ b ∈ q.bs, Carries true m b u) ∧ (∃ c ∈ q.cs, Carries q.rev m c v) ∧
    adds q.rev t u v ∧ t.Coprime u

variable {m j t u v : ℕ} {z r s : Ready} {as bs cs : List Ready} {p : Job}

lemma Hit.box (h : Hit m p j) (hm' : 0 < m) {a l : ℕ}
    (ha : a ≤ j) (hl : j < a+l)
    (hb : runBox p.rev m p.z a l p.bs p.cs = true) : False := by
  obtain ⟨_,_,_,_,ht,hu,hv,hz,⟨_,hr,hr'⟩,⟨_,hs,hs'⟩,he,hg⟩ := h
  exact runBox_sound hm' ht hu hv ha hl hz hr hs hr' hs' he hg hb

lemma long_in (h : r ∈ bs) (hz : z.len < r.len) : r ∈ longer z bs :=
  List.mem_filter.mpr ⟨h,decide_eq_true hz⟩

lemma least_in (h : r ∈ bs) (hz : z.len ≤ r.len) : r ∈ atLeast z bs :=
  List.mem_filter.mpr ⟨h,decide_eq_true hz⟩

theorem jobs_hit (he : primitive t u v)
    (ht : ∃ z ∈ as, Carries true m z t) (hu : ∃ r ∈ bs, Carries true m r u) (hv : ∃ s ∈ cs, Carries false m s v) :
    ∃ q ∈ jobs as bs cs, ∃ j, Hit m q j := by
  obtain ⟨z,hz,hzt⟩ := ht
  obtain ⟨r,hr,hru⟩ := hu
  obtain ⟨s,hs,hsv⟩ := hv
  obtain ⟨h₁,h₂,h₃,he,hg,h₄,h₅⟩ := he
  by_cases h : z.len ≤ r.len ∧ z.len ≤ s.len
  · obtain ⟨j,hj,hq⟩ := hzt.list
    exact ⟨_,List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hz)),
      j,hj,t,u,v,h₁,h₂,h₃,hq,⟨_,least_in hr h.1,hru⟩,⟨_,least_in hs h.2,hsv⟩,he,hg⟩
  by_cases h' : r.len < z.len ∧ r.len ≤ s.len
  · obtain ⟨j,hj,hq⟩ := hru.list
    exact ⟨_,List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hr)),
      j,hj,u,t,v,h₂,h₁,h₃,hq,⟨_,long_in hz h'.1,hzt⟩,⟨_,least_in hs h'.2,hsv⟩,
      (Nat.add_comm u t).trans he,hg.symm⟩
  obtain ⟨j,hj,hq⟩ := hsv.list
  refine ⟨_,List.mem_append_right _ (List.mem_map_of_mem hs),j,?_⟩
  have hz' := long_in (z:=s) hz (by omega)
  have hr' := long_in (z:=s) hr (by omega)
  simp only [pairJob]
  split
  · exact ⟨hj,v,t,u,h₃,h₁,h₂,hq,⟨_,hz',hzt⟩,⟨_,hr',hru⟩,he.symm,h₄⟩
  exact ⟨hj,v,u,t,h₃,h₂,h₁,hq,⟨_,hr',hru⟩,⟨_,hz',hzt⟩,he.symm.trans (Nat.add_comm t u),h₅⟩

end OrderTriple.Witness.Packed

/-

Any half-open intervals whose union covers the running total suffice.
This lets the kernel check short segments independently.
-/
namespace OrderTriple.Witness.Packed

def FoundAt (m : ℕ) : List Job → ℕ → Prop
  | [],_ => False
  | p::ps,x => (∃ j, x = j*stride m p ∧ Hit m p j) ∨
      (∃ y, x = stride m p*p.z.len + y ∧ FoundAt m ps y)

def ClearRange (m : ℕ) (ps : List Job) (lo hi : ℕ) : Prop :=
  ∀ x, lo ≤ x → x < hi → FoundAt m ps x → False

variable {m d x y lo mi hi j : ℕ} {p : Job} {ps : List Job}

lemma Hit.pos (h : Hit m p j) : 0 < stride m p := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨b,hb,_⟩,⟨c,hc,_⟩,_⟩ := h
  have hb' := List.ne_nil_of_mem hb
  have hc' := List.ne_nil_of_mem hc
  simp [stride,hb',hc']

lemma Hit.bound (h : Hit m p j) : j*stride m p < stride m p*p.z.len := by
  rw [mul_comm j]
  exact Nat.mul_lt_mul_of_pos_left h.1 h.pos

lemma round_le (hd : 0 < d) : roundUp x d ≤ j ↔ x ≤ j*d := by
  rw [roundUp,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hd,Nat.succ_mul]
  omega

lemma Hit.section_false (h : Hit m p j) (hm' : 0 < m)
    (h₁ : lo ≤ j*stride m p) (h₂ : j*stride m p < hi)
    (he : sectionOK m lo hi p = true) : False := by
  have h₃ := (round_le h.pos).mpr h₁
  have h₄ : j < min p.z.len (roundUp hi (stride m p)) :=
    lt_min h.1 (lt_of_not_ge fun e => h₂.not_ge ((round_le h.pos).mp e))
  simp only [sectionOK,Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with he|he
  · omega
  exact h.box hm' h₃ (by omega) he

lemma interval_sound (hm' : 0 < m) (h : intervalOK m ps lo hi = true) :
    ClearRange m ps lo hi := by
  induction ps generalizing lo hi with
  | nil => exact fun _ _ _ hh => hh
  | cons p ps ih =>
    intro x hx hx' hh
    simp only [intervalOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    rcases h with h|⟨h,g⟩
    · omega
    rw [FoundAt] at hh
    rcases hh with ⟨j,rfl,hj⟩|⟨y,rfl,hy⟩
    · exact hj.section_false hm' hx hx' (h.resolve_left (not_le.mpr (hx.trans_lt hj.bound)))
    exact ih g y (by omega) (by omega) hy

lemma ClearRange.join (a : ClearRange m ps lo mi) (b : ClearRange m ps mi hi) :
    ClearRange m ps lo hi := by
  intro x hx hx' h
  rcases lt_or_ge x mi with hg|hg
  · exact a x hx hg h
  exact b x hg hx' h

lemma find_spot (hp : p ∈ ps) (hj : Hit m p j) : ∃ x < work m ps, FoundAt m ps x := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    rw [work]
    rcases List.mem_cons.mp hp with h|h
    · subst q
      exact ⟨_,hj.bound.trans_le (Nat.le_add_right _ _),by rw [FoundAt]; exact .inl ⟨j,rfl,hj⟩⟩
    obtain ⟨x,hx,hh⟩ := ih h
    exact ⟨_,Nat.add_lt_add_left hx _,by rw [FoundAt]; exact .inr ⟨x,rfl,hh⟩⟩

theorem rule_out {as bs cs : List Ready} {t u v : ℕ} (he : primitive t u v)
    (ht : ∃ z ∈ as, Carries true m z t) (hu : ∃ r ∈ bs, Carries true m r u) (hv : ∃ s ∈ cs, Carries false m s v)
    (h : ClearRange m (jobs as bs cs) 0 hi)
    (hw : work m (jobs as bs cs) ≤ hi) : False := by
  obtain ⟨q,hq,j,hj⟩ := jobs_hit he ht hu hv
  obtain ⟨x,hx,hx'⟩ := find_spot hq hj
  exact h x (Nat.zero_le _) (hx.trans_le hw) hx'

end OrderTriple.Witness.Packed

/-

A word stream for materializing verified rows once, shared by many
independent interval checks.
-/
namespace OrderTriple.Witness.Packed

variable {b d x y m k n z a : ℕ}

lemma head_eq (h : x < 2^b) (y : ℕ) : headBits b (consBits b x y) = x := by
  rw [headBits,two_val,consBits,Nat.shiftLeft_eq,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]

lemma tail_eq (h : x < 2^b) (y : ℕ) : consBits b x y >>> b = y := by
  rw [consBits,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]

lemma below_of_shift (h : x >>> b = 0) : x < 2^b := by
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_zero_iff] at h
  exact h.resolve_left (by positivity)

lemma parse_emit {zs : List Ready} (h : zs.all (canStore m) = true) :
    parse m zs.length (emit m zs) = zs := by
  induction zs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    have hr := h.1
    simp only [canStore,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hr
    simp only [emit,List.length_cons,parse,head_eq hr.1.1.1.1,tail_eq hr.1.1.1.1,
      head_eq (below_of_shift hr.1.1.2),tail_eq (below_of_shift hr.1.1.2),
      head_eq (below_of_shift hr.1.1.1.2),tail_eq (below_of_shift hr.1.1.1.2),
      head_eq (below_of_shift hr.2),tail_eq (below_of_shift hr.2),
      head_eq (below_of_shift hr.1.2),tail_eq (below_of_shift hr.1.2),ih h.2]

lemma peel_length (n m k d x : ℕ) : (peel n m k d x).2.length = d := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => rw [peel,List.length_cons,ih]

theorem payload_sound {rev : Bool} (hm : m < 2^24) (hm' : 0 < m) (ha : a < 2^66) (hp : a ≠ 0)
    (hx : Has 96 x a) (he : z = make rev m k d x) (hz : z ≠ 0) :
    ∃ r ∈ readRows m d z, Carries rev m r a := by
  subst z
  rw [make] at hz ⊢
  split at hz
  · rename_i h
    rw [ite_eq_left h,readRows,tail_eq (by decide)]
    rw [Bool.and_eq_true] at h
    have hl : (buildRows m k d x).2.length = d := peel_length ..
    have hh := parse_emit h.2
    rw [List.length_map,hl] at hh
    rw [hh]
    obtain ⟨r,hr,he⟩ := rows_sound hm ha hp hx h.1
    exact ⟨_,List.mem_map_of_mem hr,prep_sound hm hm' ha he rev⟩
  contradiction

end OrderTriple.Witness.Packed

/-

Generating a packed finite arithmetic progression of powers by finite
differences. For a polynomial sequence, shifting the series by one
slot replaces its coefficients by first differences and boundary terms.
-/
namespace OrderTriple.Witness.Packed

def series (w : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,p => p 0 + 2^w*series w n (fun i => p (i+1))

def Δseq (p : ℕ → ℕ) := fun i => p (i+1) - p i

def Rises : ℕ → (ℕ → ℕ) → Prop
  | 0,p => ∀ i, p i = p 0
  | k+1,p => (∀ i, p i ≤ p (i+1)) ∧ Rises k (Δseq p)

variable {w n k i r x y z : ℕ} {p q : ℕ → ℕ}

lemma series_step (p : ℕ → ℕ) (w n : ℕ) :
    series w (n+1) p = series w n p + 2^(w*n)*p n := by
  induction n generalizing p with
  | zero => simp [series]
  | succ n ih =>
    rw [series,ih,series,mul_add w n 1,mul_one,pow_add]
    ring

lemma series_const (hw : 0 < w) (n : ℕ) (hp : ∀ i, p i = p 0) :
    series w n p = rep w n * p 0 := by
  have he : p = fun _ => p 0 := funext hp
  generalize hx : p 0 = x at he ⊢
  rw [he]
  induction n with
  | zero => simp [series,rep_zero]
  | succ n ih =>
    rw [series,rep_succ hw,ih]
    ring

lemma series_formula (w : ℕ) (n : ℕ) (hp : ∀ i, p i ≤ p (i+1)) :
    2^(w*n)*p n = p 0 + 2^w*series w n (Δseq p) + series w n p * (2^w-1) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have he : p (n+1) = p n + Δseq p n := by unfold Δseq; have := hp n; omega
    rw [series_step,series_step,mul_add w n 1,mul_one,pow_add,he]
    have hb : 2^w = (2^w-1:ℕ)+1 := by have := Nat.one_le_pow w 2 (by decide); omega
    calc
      _ = 2^(w*n)*p n + (2^(w*n)*p n*(2^w-1) + 2^w*2^(w*n)*Δseq p n) := by
        conv_lhs => rw [hb]
        conv_rhs => rhs; rhs; rw [hb]
        ring
      _ = _ := by
        conv_lhs => lhs; rw [ih]
        ring

theorem dTape_eq (hw : 0 < w) (n : ℕ) (h : Rises k p) : dTape w n k p = series w n p := by
  induction k generalizing p with
  | zero => rw [dTape]; exact (series_const hw n h).symm
  | succ k ih =>
    rw [Rises] at h
    have hb : 0 < (2:ℕ)^w-1 := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hw.ne')
    rw [dTape,Nat.shiftLeft_eq,Nat.shiftLeft_eq,two_val,
      show (fun i => p (i+1)-p i) = Δseq p from rfl,ih h.2,mul_comm (p n),
      series_formula w n h.1,add_assoc (p 0),Nat.add_sub_cancel_left, mul_comm (series w n (Δseq p)),
      Nat.add_sub_cancel_left,Nat.mul_div_cancel _ hb]

theorem series_field (hp : ∀ j < n, p j < 2^w) (i : ℕ) :
    field w i (series w n p) = if i < n then p i else 0 := by
  induction n generalizing i p with
  | zero => simp [series,field_zero]
  | succ n ih =>
    rw [series]
    have h := hp 0 (by omega)
    cases i with
    | zero => rw [field_initial,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h,ite_eq_left (by omega)]
    | succ i =>
      rw [field_next,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,zero_add,
        ih (fun j hj => hp (j+1) (by omega))]
      simp

lemma rises_next (h : ∀ i, p (i+1) = p i + q i) (hq : Rises k q) :
    Rises (k+1) p := by
  rw [Rises]
  refine ⟨fun i => by rw [h]; omega,?_⟩
  rw [show Δseq p = q by ext i; rw [Δseq,h,Nat.add_sub_cancel_left]]
  exact hq

lemma rises3 (r : ℕ) : Rises 3 (fun i => (r+6*i)^3) := by
  apply rises_next (q:=fun i => 216+108*(r+6*i)+18*(r+6*i)^2) (by intro i; ring)
  apply rises_next (q:=fun i => 1296+216*(r+6*i)) (by intro i; ring)
  apply rises_next (q:=fun i => 1296) (by intro i; ring)
  exact fun _ => rfl

lemma rises4 (r : ℕ) : Rises 4 (fun i => (r+6*i)^4) := by
  apply rises_next (q:=fun i => 1296+864*(r+6*i)+216*(r+6*i)^2+24*(r+6*i)^3) (by intro i; ring)
  apply rises_next (q:=fun i => 18144+5184*(r+6*i)+432*(r+6*i)^2) (by intro i; ring)
  apply rises_next (q:=fun i => 46656+5184*(r+6*i)) (by intro i; ring)
  apply rises_next (q:=fun i => 31104) (by intro i; ring)
  exact fun _ => rfl

end OrderTriple.Witness.Packed

/-

In a coefficient table the high bits are a cost, independent of the
perfect power factor. Form all products with a run of powers at once.
-/
namespace OrderTriple.Witness.Packed

variable {w n l i j h r k p c C x y a b : ℕ}

lemma field_group (hi : i < l) (w j x : ℕ) :
    field w (i+l*j) x = field w i (field (w*l) j x) := by
  rw [field,field,field,mul_add,← mul_assoc w l j,add_comm (w*i),pow_add,
    ← Nat.div_div_eq_div_mul]
  have hd : 2^(w*i) * 2^w ∣ (2:ℕ)^(w*l) := by
    rw [← pow_add,← Nat.mul_succ]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left w hi)
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self
    (x / 2^(w*l*j) % 2^(w*l)),Nat.mod_mod_of_dvd _ hd]

lemma index_lt (hx : x < 2^(w*n)) (hf : field w i x ≠ 0) : i < n := by
  by_contra! hc
  exact hf (past (hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc))))

lemma field_clip (hi : i < n) (hh : h < 96) (x : ℕ) :
    field 96 i (clip n h x) = field 96 i x % 2^h := by
  have hm : (2:ℕ)^h-1 < 2^96 := by
    have := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) hh
    omega
  rw [clip,mask,field_and,two_val,field_rep (by decide) hi hm,Nat.and_two_pow_sub_one_eq_mod]

lemma record_low (hc : c < 2^72) (p : ℕ) : record c p % 2^72 = c := by
  rw [record,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hc]

lemma record_high (hc : c < 2^72) (p : ℕ) : record c p / 2^72 = p := by
  rw [record,Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hc,zero_add]

lemma swap_amount (hc : c < 2^72) (ha : a < 2^72) (p : ℕ) :
    a ^^^ (record c p ^^^ c) = record a p := by
  apply Nat.ext_div_mod (n:=2^72)
  · rw [Nat.xor_div_two_pow,Nat.xor_div_two_pow,record_high hc,record_high ha,
      Nat.div_eq_of_lt hc,Nat.div_eq_of_lt ha,Nat.zero_xor,Nat.xor_zero]
  rw [Nat.xor_mod_two_pow,Nat.xor_mod_two_pow,record_low hc,record_low ha,
    Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt ha,Nat.xor_self,Nat.xor_zero]

lemma seqP_field (hw : 0 < w) (hk : k = 3 ∨ k = 4)
    (hn : (r+6*(n-1))^k < 2^w) (j : ℕ) :
    field w j (seqP w n k r) = if j < n then (r+6*j)^k else 0 := by
  unfold seqP
  have hd : Rises k (fun i => (r+6*i)^k) := by
    rcases hk with rfl|rfl
    · exact rises3 r
    · exact rises4 r
  rw [dTape_eq hw n hd]
  apply series_field
  intro i hi
  exact (Nat.pow_le_pow_left (by omega : r+6*i ≤ r+6*(n-1)) k).trans_lt hn

lemma sheet_mul (hl : 0 < l) (hk : k = 3 ∨ k = 4)
    (ht : (r+6*(n-1))^k ≤ 2^72)
    (hb : C*(r+6*(n-1))^k < 2^(96*l)) (hj : j < n) :
    field (96*l) j (seqP (96*l) n k r*C) = C*(r+6*j)^k := by
  have hh : (r+6*(n-1))^k < 2^(96*l) :=
    ht.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [scale _ _,seqP_field (by omega) hk hh,ite_eq_left hj,mul_comm]
  intro i
  rw [seqP_field (by omega) hk hh,mul_comm]
  split
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) hb
  rw [mul_zero]
  positivity

theorem sheet_sound (hk : k = 3 ∨ k = 4) (ht : 0 < r) (hj : j < n)
    (hc : c < 2^72) (hp : c ≠ 0) (ha : Has 96 C (record c p))
    (hs : sheetOK l h r n k C = true) :
    Has 96 (sheet l r n k C) (record (c*(r+6*j)^k) p) := by
  simp only [sheetOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hl,hh⟩,htop⟩,he⟩,hx⟩,hy⟩,hz⟩ := hs
  obtain ⟨i,hi⟩ := ha
  have hi' := index_lt (below_of_shift hx) (show field 96 i C ≠ 0 by rw [hi,record]; omega)
  have hv : field 96 i (clip l 72 C) = c := by
    rw [field_clip hi' (by decide),hi,record_low hc]
  have hu (a : ℕ) : field 96 a (clip l 72 C)*(r+6*j)^k < 2^72 := by
    have hb : field 96 a (clip l 72 C) < 2^h := he ▸ clipped (by omega) l a C
    exact (Nat.mul_lt_mul_of_lt_of_le hb (Nat.pow_le_pow_left (by omega) k)
      (by positivity)).trans_le htop
  have hm : (r+6*(n-1))^k ≤ 2^72 :=
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < (2:ℕ)^h)).trans htop
  have hw := sheet_mul hl hk hm (below_of_shift hz) hj
  have hc' := hu i
  rw [hv] at hc'
  refine ⟨i+l*j,?_⟩
  rw [sheet,field_xor,field_group hi',field_group hi',hw,field_rep (by omega) hj
    (below_of_shift hy),field_xor,hi,hv,scale (fun a => (hu a).trans (by decide)),
    hv,swap_amount hc hc']

end OrderTriple.Witness.Packed

/-

Length-prefixed lists. The zero code propagates an unsuccessful check.
-/
namespace OrderTriple.Witness.Packed

def Listed (p a : ℕ) : Prop := p ≠ 0 → Has 96 (unpack p) a
def Tight (p : ℕ) : Prop := p ≠ 0 → unpack p < 2^(96*count96 p)

variable {p q a b n x y i l h : ℕ}

lemma uncrate (h : crate n x ≠ 0) :
    count96 (crate n x) = n ∧ unpack (crate n x) = x ∧ x < 2^(96*n) := by
  unfold crate at h ⊢
  split at h
  · rename_i e
    rw [ite_eq_left e]
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at e
    rw [count96,head_eq e.1,unpack,tail_eq e.1]
    exact ⟨rfl,rfl,below_of_shift e.2⟩
  contradiction

lemma tight_crate (n x : ℕ) : Tight (crate n x) := by
  intro h
  rw [(uncrate h).1,(uncrate h).2.1]
  exact (uncrate h).2.2

lemma listed_crate (n : ℕ) (h : Has 96 x a) : Listed (crate n x) a := by
  intro hn
  rwa [(uncrate hn).2.1]

lemma tight_glue (p q : ℕ) : Tight (glue p q) := by
  unfold glue
  split
  · exact fun h => (h rfl).elim
  · exact tight_crate _ _

lemma glue_valid (h : glue p q ≠ 0) :
    p ≠ 0 ∧ q ≠ 0 ∧ unpack (glue p q) =
      unpack p ^^^ (unpack q <<< (96*count96 p)) := by
  unfold glue at h ⊢
  split at h
  · contradiction
  rename_i hs
  rw [ite_eq_right hs]
  simp only [Bool.or_eq_true,beq_iff_eq,not_or] at hs
  exact ⟨hs.1,hs.2,(uncrate h).2.1⟩

lemma Listed.left (h : Listed p a) (hp : Tight p) (ha : a ≠ 0) (q : ℕ) :
    Listed (glue p q) a := by
  intro hz
  obtain ⟨hn,_,he⟩ := glue_valid hz
  obtain ⟨i,hi⟩ := h hn
  have hl := index_lt (hp hn) (hi ▸ ha : field 96 i (unpack p) ≠ 0)
  exact ⟨i,by rw [he,field_xor,hi,left_blank _ _ hl,Nat.xor_zero]⟩

lemma Listed.right (h : Listed q a) (hp : Tight p) : Listed (glue p q) a := by
  intro hz
  obtain ⟨hn,hm,he⟩ := glue_valid hz
  obtain ⟨i,hi⟩ := h hm
  have hb : unpack p < 2^(96*(i+count96 p)) :=
    (hp hn).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
  exact ⟨i+count96 p,by rw [he,field_xor,past hb,Nat.zero_xor,left_move,hi]⟩

lemma small_field {w : ℕ} (hi : i < n) (x : ℕ) :
    field w i (x % 2^(w*n)) = field w i x := by
  have hd : 2^(w*i) * 2^w ∣ (2:ℕ)^(w*n) := by
    rw [← pow_add,← Nat.mul_succ]
    exact pow_dvd_pow _ (Nat.mul_le_mul_left w hi)
  rw [field,field,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self x,
    Nat.mod_mod_of_dvd _ hd]

lemma sublist_field (hl : l ≤ i) (hh : i < h) (x : ℕ) :
    field 96 (i-l) (sublist x l (h-l)) = field 96 i x := by
  rw [sublist,two_val,small_field (by omega),field_shift,Nat.sub_add_cancel hl]

end OrderTriple.Witness.Packed

/-

Checking the order of all adjacent pairs with a guard bit.
-/
namespace OrderTriple.Witness.Packed

def ordered (p : ℕ) : Prop :=
  ∀ i j, i ≤ j → j < count96 p →
    field 96 i (unpack p) ≤ field 96 j (unpack p)

variable {n i j x y k p q a : ℕ}

lemma guard_field (hi : i < n) : field 96 i (guards n) = 2^95 :=
  field_rep (by decide) hi (by decide)

lemma add_guard (hx : clip n 95 x = x) (hi : i < n) :
    field 96 i (guards n + x) = 2^95 + field 96 i x := by
  rw [uncarry _ _,guard_field hi]
  intro j
  have h₁ := clipped (by decide : 95 < 96) n j x
  rw [hx] at h₁
  rw [guards,scale _ _,field_rep_one (by decide)]
  · split <;> omega
  intro r
  rw [field_rep_one (by decide)]
  split <;> decide

lemma guard_sub (hx : clip n 95 x = x) (hy : field 96 i y < 2^95)
    (hz : (guards n + x - y) &&& guards n = guards n) (hi : i < n) :
    field 96 i y ≤ field 96 i x := by
  let z := guards n + x - y
  have h₁ : 2^95 ≤ field 96 i z := by
    have he := congrArg (field 96 i) hz
    rw [field_and,guard_field hi] at he
    exact he.ge.trans Nat.and_le_left
  have h₂ : y ≤ guards n + x := by
    by_contra! h
    rw [show z = 0 from Nat.sub_eq_zero_of_le h.le,field_zero] at h₁
    omega
  obtain ⟨e,he,h⟩ := field_add 96 i z y
  rw [show z+y = guards n + x from Nat.sub_add_cancel h₂,add_guard hx hi] at h
  have h₃ := field_below 96 i z
  omega

lemma order_step (h : orderOK n x = true) (hi : i + 1 < n) :
    field 96 i x ≤ field 96 (i+1) x := by
  simp only [orderOK,Bool.and_eq_true,beq_iff_eq] at h
  have he := guard_sub h.1 (clipped (by decide) n (i+1) (x <<< 96)) h.2 hi
  have ha := clipped (by decide : 95 < 96) n i x
  rw [h.1] at ha
  rw [field_clip hi (by decide),show (96:ℕ) = 96*1 from rfl,left_move,
    Nat.mod_eq_of_lt ha] at he
  exact he

lemma order_mono (h : orderOK n x = true) (hj : j < n) (hi : i ≤ j) :
    field 96 i x ≤ field 96 j x := by
  induction j with
  | zero => rw [show i = 0 by omega]
  | succ j ih =>
    obtain rfl|hs := eq_or_lt_of_le hi
    · exact le_rfl
    exact (ih (by omega) (by omega)).trans (order_step h hj)

lemma validate_sorted (n x : ℕ) (h : validate n x ≠ 0) : ordered (validate n x) := by
  unfold validate at h ⊢
  split at h
  · rename_i he
    rw [ite_eq_left he]
    intro i j hi hj
    rw [(uncrate h).1] at hj
    rw [(uncrate h).2.1]
    exact order_mono he hj hi
  contradiction

lemma ordered_arrange (p k : ℕ) (h : arrange k p ≠ 0) : ordered (arrange k p) := by
  unfold arrange at h ⊢
  split at h
  · contradiction
  rename_i he
  rw [ite_eq_right he]
  exact validate_sorted _ _ h

lemma tight_arrange (k p : ℕ) : Tight (arrange k p) := by
  unfold arrange validate
  split_ifs
  · exact fun h => (h rfl).elim
  · exact tight_crate _ _
  · exact fun h => (h rfl).elim

lemma Listed.arrange (h : Listed p a) (k : ℕ) : Listed (arrange k p) a := by
  intro hz
  unfold Packed.arrange validate at hz ⊢
  split at hz
  · contradiction
  rename_i h₁
  rw [ite_eq_right h₁]
  split at hz
  · rename_i h₂
    rw [ite_eq_left h₂,(uncrate hz).2.1]
    exact (h (by simpa using h₁)).sorted (by decide) k
  contradiction

end OrderTriple.Witness.Packed

/-

Selecting a contiguous slice from verified sorted data.
-/
namespace OrderTriple.Witness.Packed

def Canonical (p : ℕ) : Prop := Tight p ∧ (p ≠ 0 → ordered p)

variable {a x p k i j L H l h n : ℕ}

lemma canonical_arrange (k p : ℕ) : Canonical (arrange k p) :=
  ⟨tight_arrange _ _,ordered_arrange _ _⟩

lemma at96_field (p i : ℕ) : at96 p i = field 96 i (unpack p) := by
  rw [at96,headBits,two_val,field,unpack,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.div_div_eq_div_mul,pow_add]

lemma tight_window (p L H l h : ℕ) : Tight (window p L H l h) := by
  unfold window
  split
  · exact tight_crate _ _
  · exact fun h => (h rfl).elim

theorem Listed.window (hc : Canonical p) (h₁ : Listed p a) (ha : a ≠ 0)
    (hL : L ≤ a) (hH : a < H) (l h : ℕ) : Listed (window p L H l h) a := by
  intro hne
  unfold Packed.window at hne ⊢
  split at hne
  · rename_i ht
    rw [ite_eq_left ht,(uncrate hne).2.1]
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,
      at96_field] at ht
    obtain ⟨⟨⟨⟨hp,hlh⟩,hh⟩,h₀⟩,h₂⟩ := ht
    obtain ⟨i,hi⟩ := h₁ hp
    have hi' := index_lt (hc.1 hp) (hi ▸ ha : field 96 i (unpack p) ≠ 0)
    have hlo : l ≤ i := by
      by_contra! he
      have ho := hc.2 hp i (l-1) (by omega) (by omega)
      omega
    have hhi : i < h := by
      by_contra! he
      have ho := hc.2 hp h i he hi'
      omega
    exact ⟨i-l,by rw [sublist_field hlo hhi,hi]⟩
  contradiction

theorem Listed.cleared (hc : Tight p) (h : Listed p a) (ha : a ≠ 0) :
    Listed (clearCost p) (a % 2^66) := by
  intro hz
  unfold clearCost at hz ⊢
  split at hz
  · contradiction
  rename_i he
  rw [ite_eq_right he,(uncrate hz).2.1]
  have hp : p ≠ 0 := by simpa using he
  obtain ⟨i,hi⟩ := h hp
  have hl := index_lt (hc hp) (hi ▸ ha : field 96 i (unpack p) ≠ 0)
  exact ⟨i,by rw [field_clip hl (by decide),hi]⟩

end OrderTriple.Witness.Packed
