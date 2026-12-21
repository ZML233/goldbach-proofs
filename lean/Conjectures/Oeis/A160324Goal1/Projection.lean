import Conjectures.Oeis.A160324Goal1.Dictionary

-- SPDX-License-Identifier: Apache-2.0

section
/-! Running a network on a packed list of consecutive indices computes
its whole permutation. Each index uses ten bits. -/

namespace Polygonal456.Wire.Net

def ramp : ℕ → ℕ
  | 0 => 0
  | i+1 => Nat.lor (ramp i) (Nat.shiftLeft i (Nat.mul 10 i))

def indexTable (n : ℕ) (l : Net) := run 10 n 1 (ramp n) l

def quick (n : ℕ) (l : Net) (i : ℕ) :=
  if n ≤ 1024 ∧ test n l = true ∧ i < n then
    Nat.land 1023 (Nat.shiftRight (indexTable n l) (Nat.mul 10 i))
  else map l i

variable {n i j : ℕ} {l : Net}

lemma ramp_out (hn : n ≤ 1024) (hi : 10*n ≤ i) : (ramp n).testBit i = false := by
  induction n with
  | zero => simp [ramp]
  | succ n ih =>
    change (ramp n ||| n <<< (10*n)).testBit i = false
    have h : n < 2^(i-10*n) := lt_of_lt_of_le (show n < 2^10 by omega)
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_or,ih (by omega) (by omega),Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow h]
    simp

lemma ramp_get (hn : n ≤ 1024) (hi : i < n) (hj : j < 10) :
    (ramp n).testBit (10*i+j) = i.testBit j := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (ramp n ||| n <<< (10*n)).testBit (10*i+j) = _
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · rw [ih (by omega) h,decide_eq_false (by omega : ¬10*n ≤ 10*i+j)]
      simp
    · rw [ramp_out (by omega) (by omega),Nat.add_sub_cancel_left]
      simp

lemma quick_eq (n : ℕ) (l : Net) (i : ℕ) : quick n l i = map l i := by
  unfold quick
  split
  · next h =>
      obtain ⟨hn,ht,hi⟩ := h
      have hm := map_lt ht hi
      change low 10 &&& (indexTable n l >>> (10*i)) = map l i
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and,Nat.testBit_shiftRight]
      by_cases hj : j < 10
      · rw [show (low 10).testBit j = true from low_iff.mpr hj,Bool.true_and]
        have he := get ht (show 0 < 1 by decide) hi hj (ramp n)
        simp only [pos,mul_zero,zero_add] at he
        exact he.trans (ramp_get hn hm hj)
      · have hm' : map l i < 2^j := lt_of_lt_of_le (show map l i < 2^10 by omega)
          (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.testBit_lt_two_pow hm',Nat.testBit_lt_two_pow
          ((low_lt 10).trans_le (Nat.pow_le_pow_right (by decide) (by omega)) : low 10 < 2^j)]
        rfl
  · rfl

end Polygonal456.Wire.Net
end

section
/-! Choose a representative under reflection and reversal of a route.
The book is needed only for these representatives. -/

namespace Polygonal456.Chart
open Polygonal345 Plane Grid Route State Move PlaneTest Sky

def arrival (s : State) : List Move → State
  | [] => s
  | a::l => arrival (advance s a) l

structure Seq where
  s : State
  w : List Move

namespace Seq

def key (z : Seq) := sid z.s*3^z.w.length + number z.w
def address (z : Seq) := z.key+(if z.w.length = 5 then 0 else 972)
def book (z : Seq) := readWord z.address

def reflected (z : Seq) : Seq := ⟨swap z.s,z.w.map conjugate⟩
def reversed (z : Seq) : Seq := ⟨swap (arrival z.s z.w),z.w.reverse⟩
def less (z : Seq) (y : Seq) := decide (z.key < y.key)
def select (z : Seq) :=
  if z.reflected.less z then false
  else if z.reversed.less z then false
  else !z.reversed.reflected.less z

def first (z : Seq) := z.w.take (z.w.length/2)
def left (z : Seq) := z.first.reverse
def right (z : Seq) := z.w.drop (z.w.length/2)
def mid (z : Seq) := arrival z.s z.first
def tests (z : Seq) := survey z.mid z.left z.right
def pass (z : Seq) := !z.select || covered (polygons z.mid z.left z.right) z.book

def check (p : Seq → Bool) : ℕ → List Move → Bool
  | 0,l => states fun s => p ⟨s,l⟩
  | k+1,l => moves fun a => check p k (l++[a])

variable {s : State} {l w : List Move} {k : ℕ} {z : Seq} {v : V}

lemma check_ok {p : Seq → Bool} (h : check p k l = true) (hw : w.length = k) (s : State) :
    p ⟨s,l++w⟩ = true := by
  induction w generalizing k l with
  | nil =>
    rw [← hw,List.length_nil,check] at h
    rw [List.append_nil];exact states_ok h s
  | cons a w ih =>
    rw [← hw,List.length_cons,check] at h
    simpa using ih (moves_ok h a) rfl

lemma complete {p : Seq → Bool} (h : check p k [] = true) (hw : z.w.length = k) :
    p z = true := by simpa using check_ok h hw z.s

lemma left_le (h : z.w.length ≤ 6) : z.left.length ≤ 3 := by
  simp only [left,first,List.length_reverse,List.length_take];omega
lemma right_le (h : z.w.length ≤ 6) : z.right.length ≤ 3 := by
  simp only [right,List.length_drop];omega

lemma pass_holds (hp : z.pass = true) (hs : z.select = true) (h : z.w.length ≤ 6)
    (hm : ∀ t ∈ z.tests, Gate.meets v t.raw) : holds z.book v := by
  rw [pass,hs,Bool.not_true,Bool.false_or] at hp
  exact holds_of hp (polygons_ok (left_le h) (right_le h) hm)

end Seq
end Polygonal456.Chart
end

section
/-! There is one spare bit at the end of every row of the table.
Adding all ones in the other positions carries into it on nonempty rows. -/

namespace Polygonal456.Wire

variable {d m n r i j w x y : ℕ}

lemma hit_le (hh : ∀ i, hit x i → hit y i) : x ≤ y := by
  have he : x &&& y = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases h : x.testBit i with
    | false => rfl
    | true => exact hh i h
  exact he ▸ (Nat.and_le_right : x &&& y ≤ y)

lemma mod_get (h : hit x i) (hi : i < m) : hit (x % 2^m) i := by
  rw [hit,Nat.testBit_mod_two_pow,Bool.and_eq_true]
  exact ⟨decide_eq_true hi,h⟩

lemma row_low (h : ∀ j, i ≤ j → j < m → hit y j) :
    2^m - 2^i ≤ y % 2^m := by
  rcases le_total i m with hi|hi
  · rw [show 2^m - 2^i = low (m-i) <<< i by
      rw [low,Nat.shiftLeft_eq,Nat.one_shiftLeft,Nat.sub_mul,one_mul,← pow_add,Nat.sub_add_cancel hi]]
    apply hit_le
    intro j hj
    obtain ⟨hj,he⟩ := left_iff.mp hj
    have hl : j < m := by have := low_iff.mp he;omega
    exact mod_get (h j hj hl) hl
  · rw [Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by decide) hi)];omega

lemma carry (hi : i < m) (hx : hit x i) (hy : ∀ j, i ≤ j → j < m → hit y j)
    (hz : ¬hit y m) : hit ((x &&& y)+y) m := by
  have hn : ¬hit (x &&& y) m := fun h => hz (and_iff.mp h).2
  have hf := Nat.ge_two_pow_of_testBit (mod_get (hx.and (hy i le_rfl hi)) hi)
  have hh := row_low hy
  have hd : 2^m ≤ (x &&& y) % 2^m + y % 2^m := by omega
  simp only [hit,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hz hn ⊢
  rw [Nat.add_div (Nat.two_pow_pos _),ite_eq_left hd]
  omega

def extract (r w x : ℕ) :=
  let n := r+1
  let g := rep n w (low r)
  down 1 w n ((((x &&& g) + g) >>> r))

lemma extract_get (hi : i < r) (hj : j < w) (hx : hit x ((r+1)*j+i)) :
    hit (extract r w x) j := by
  let g := rep (r+1) w (low r)
  have hg (k : ℕ) (hk : k ≤ r) : hit g ((r+1)*j+k) ↔ k < r :=
    (rep_iff (Nat.lt_succ_of_le hk) hj ((low_lt _).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ r)))).trans low_iff
  have hb : ¬hit g ((r+1)*j+r) := fun hh => (lt_irrefl r) ((hg r le_rfl).mp hh)
  have hl (k : ℕ) (h₁ : (r+1)*j+i ≤ k) (h₂ : k < (r+1)*j+r) : hit g k :=
    ((hg (k-(r+1)*j) (by omega)).mpr (by omega)).change (by omega)
  have hu := carry (by omega : (r+1)*j+i < (r+1)*j+r) hx hl hb
  have hh : hit (((x &&& g)+g) >>> r) (1*((r+1)*j)+0) :=
    hu.rshift (by rw [one_mul,add_zero,add_comm])
  exact (hh.down hj (by decide) (Nat.succ_pos r)).change (by simp)

def along (n w x : ℕ) := rep n n (up n w n x)
def across (n w x : ℕ) := rep 1 n (up 1 (n*w) n x)

lemma along_get (hi : i < n) (hj : j < n) (hl : m < w) (h : hit x (n*m+i)) :
    hit (along n w x) (n*(n*m+j)+i) :=
  ((h.up hl hi (by omega : 0 < n)).rep n hj).change (by ring)

lemma across_get (hi : i < n) (hj : j < n) (hl : m < w) (h : hit x (n*m+j)) :
    hit (across n w x) (n*(n*m+j)+i) := by
  have hh : hit x (1*(n*m+j)+0) := by simpa
  exact ((hh.up (offset_lt hl hj) (by decide) (by omega : 0 < n)).rep 1 hi).change (by ring)

end Polygonal456.Wire
end

section
/-! A neighboring point follows a converted word. The output letter is
determined by the initial word and the plane label. Update the letters in
order from the first letter so that the initial word has already been restored. -/

namespace Polygonal456.PlaneTest
open Polygonal345 Plane Grid Route State Move Sky Wire

def mark (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => if f i then mark f i ||| (1 <<< i) else mark f i

lemma mark_get {f : ℕ → Bool} {d i : ℕ} (hi : i < d) (h : f i = true) :
    hit (mark f d) i := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [mark]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with ht|rfl
    · split
      · exact (ih ht).left _
      · exact ih ht
    rw [ite_eq_left h,or_iff]
    exact .inr (by simp [hit,Nat.one_shiftLeft])

def bump (a b : Move) := code b+2-code a

namespace Circuit

def trace (c : Circuit) (i : ℕ) : List Move → ℕ
  | [] => i
  | a::l => c.trace (c.next i a) l

def basic (c : Circuit) (m : ℕ) (a : Move) :=
  mark (fun i => bump a (c.g.model.move i a) == m) c.g.κ

def tags (c : Circuit) (k m : ℕ) : ℕ → ℕ
  | 0 => join (c.width*3^k) fun a => rep c.width (3^k) (c.basic m a)
  | p+1 =>
    let w := 3^(p+1+k)
    let x := c.tags k m p
    join (c.width*w) fun a => c.single a w x

def changeAt (c : Circuit) (p k x : ℕ) :=
  let d := c.width*3^k
  let f (m : ℕ) := c.tags k m p
  ((x <<< (2*d)) &&& f 0) ||| ((x <<< d) &&& f 1) |||
    (x &&& f 2) ||| ((x >>> d) &&& f 3) ||| ((x >>> (2*d)) &&& f 4)

def rearrange (c : Circuit) (h x : ℕ) : ℕ → ℕ
  | 0 => x
  | k+1 => c.changeAt k (h-(k+1)) (c.rearrange h x k)

variable {n i j p h k x : ℕ} {l r : List Move} {a b : Move} {c : Circuit}

lemma OK.trace_lt (hc : c.OK) (hi : i < c.g.κ) (l : List Move) : c.trace i l < c.g.κ := by
  induction l generalizing i with
  | nil => exact hi
  | cons a l ih => exact ih (hc.goes _ hi _)

lemma trace_end (c : Circuit) (i : ℕ) (l : List Move) (a : Move) :
    c.trace i (l++[a]) = c.next (c.trace i l) a := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih => rw [List.cons_append,trace,trace,ih]

lemma OK.tags_get (hc : c.OK) (hi : i < c.g.κ) (hl : l.length = p) (hr : r.length = k) :
    hit (c.tags k (bump a (c.g.model.move (c.trace i l) a)) p)
      (c.id1 (number (l++a::r)) i) := by
  induction l generalizing i p with
  | nil =>
    simp only [List.length_nil] at hl
    rw [← hl,List.nil_append,number,hr,tags,trace]
    have hh : hit (c.basic (bump a (c.g.model.move i a)) a) i :=
      mark_get hi (beq_iff_eq.mpr rfl)
    have ht := hh.rep c.width (show number r < 3^k by rw [← hr];exact number_lt _)
    rw [id1,mul_add,← mul_assoc,add_assoc]
    exact in_join (a:=a) (f:=fun a' =>
      rep c.width (3^k) (c.basic (bump a (c.g.model.move i a)) a')) ht _
  | cons b l ih =>
    subst p
    rw [List.cons_append,List.length_cons,tags,trace,number,List.length_append,List.length_cons,hr]
    have he : (l++a::r).length = l.length+1+k := by simp only [List.length_append,List.length_cons,hr];omega
    have hw : number (l++a::r) < 3^(l.length+1+k) := by rw [← he];exact number_lt _
    rw [show l.length + (k+1) = l.length+1+k by omega,id1,mul_add,← mul_assoc,add_assoc (_ * code b)]
    apply in_join (a:=b)
    change hit _ (c.id1 (number (l++a::r)) i)
    rw [hit,hc.single hw hi]
    exact ih (hc.goes _ hi _) rfl

lemma changeAt_get
    (ht : hit (c.tags k (bump a b) p) (c.id1 (number (l++a::r)) i))
    (hx : hit x (c.id1 (number (l++b::r)) i)) (hr : r.length = k) :
    hit (c.changeAt p k x) (c.id1 (number (l++a::r)) i) := by
  simp only [number_append,List.length_cons,number,hr,id1] at ht hx
  simp only [changeAt,or_iff,number_append,List.length_cons,number,hr,id1]
  cases a <;> cases b <;> simp only [bump,code,header] at ht hx ⊢
    <;> first
      | exact .inl (.inl (.inl (.inl ((hx.lshift (by ring)).and ht))))
      | exact .inl (.inl (.inl (.inr ((hx.lshift (by ring)).and ht))))
      | exact .inl (.inl (.inr (hx.and ht)))
      | exact .inl (.inr ((hx.rshift (by ring)).and ht))
      | exact .inr ((hx.rshift (by ring)).and ht)

lemma OK.rearrange_get (hc : c.OK) (hi : i < c.g.κ)
    (hh : l.length + r.length = h)
    (hx : hit x (c.id1 (number (c.g.model.converted i (l++r))) i)) :
    hit (c.rearrange h x l.length)
      (c.id1 (number (l ++ c.g.model.converted (c.trace i l) r)) i) := by
  induction l using List.reverseRecOn generalizing r with
  | nil => exact hx
  | append_singleton l a ih =>
    rw [List.length_append,List.length_singleton] at hh ⊢
    rw [List.append_assoc,List.singleton_append] at hx
    have he := ih (r:=a::r) (by rw [List.length_cons];omega) hx
    rw [Scheme.converted] at he
    rw [rearrange,show h-(l.length+1) = r.length by omega,trace_end,List.append_assoc,
      List.singleton_append]
    have ht := hc.tags_get (a:=a) (l:=l) (r:=c.g.model.converted (c.trace i (l++[a])) r)
      hi rfl (Scheme.converted_length ..)
    rw [trace_end] at ht
    exact changeAt_get ht he (Scheme.converted_length ..)

end Circuit
end Polygonal456.PlaneTest
end

section
/-! Simultaneous pruning of every pair of labels. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire

def four (f : Array) := f A ||| f C ||| f B ||| f D
def store (f : Array) : Array
  | A => f A
  | C => f C
  | B => f B
  | D => f D

lemma store_eq (f : Array) : store f = f := funext fun s => by cases s <;> rfl
lemma four_get {f : Array} {s : State} {i : ℕ} (hh : hit (f s) i) : hit (four f) i := by
  rw [four,or_iff,or_iff,or_iff]
  cases s
  · exact .inl (.inl (.inl hh))
  · exact .inl (.inl (.inr hh))
  · exact .inl (.inr hh)
  · exact .inr hh

def sideMask (c : Circuit) (w : ℕ) (s t : State) :=
  rep c.width w (mark (fun i => sid (c.g.model.side i s) == sid t) c.g.κ)

def singles (c : Circuit) (w : ℕ) (x : ℕ) :=
  Net.once c.width w c.inv (extract c.g.κ (c.width*w) x)

def lookup (c : Circuit) (w : ℕ) (E : Array) (s : State) :=
  four fun t => c.singles w (E t) &&& c.sideMask w s t

def peer (c : Circuit) (h : ℕ) (E : Array) (s : State) :=
  c.rearrange h (c.lookup (3^h) E s) h

def both (c : Circuit) (w x : ℕ) := along c.width w x &&& across c.width w x

def horizontal (c : Circuit) (k : ℕ) (E : Array) : Array :=
  store fun s => E s &&& c.both (3^(k+1)) (c.peer (k+1) E s)

def vertical (c : Circuit) (k : ℕ) (E : Array) : Array :=
  let w := 3^k
  let out := store (c.leaving w E)
  store fun s =>
    let f := c.tack w fun a => c.rotate a w (out (advance s a))
    E s &&& f &&& c.needBackward w E s

def step (c : Circuit) (k : ℕ) (E : Array) : Array :=
  c.vertical k (c.horizontal k E)

def loop (c : Circuit) (k : ℕ) (E : Array) : ℕ → Array
  | 0 => E
  | t+1 => c.step k (c.loop k E t)

variable {n i j h k w x r t : ℕ} {l : List Move} {s : State} {c : Circuit} {E : Array}

lemma OK.lookup_get (hc : c.OK) (hi : i < c.g.κ) (hj : j < c.g.κ) (ht : t < w)
    (hh : hit (E (c.g.model.side i s)) (c.idx t j (c.g.model.inv i))) :
    hit (c.lookup w E s) (c.id1 t i) := by
  apply four_get (s:=c.g.model.side i s)
  apply and_iff.mpr
  constructor
  · rw [hit,singles,id1,Net.single hc.I ht (wi hi),hc.back _ hi]
    exact extract_get hj (offset_lt ht (wi (hc.inside _ hi))) hh
  · exact (show hit (mark (fun u => sid (c.g.model.side u s) ==
        sid (c.g.model.side i s)) c.g.κ) i from mark_get hi (beq_iff_eq.mpr rfl)).rep _ ht

lemma peer_get (hc : c.Sound n) (he : c.All n h E) (hl : l.length = h)
    (hh : c.Seen n s l i j) : hit (c.peer h E s) (c.id1 (number l) i) := by
  obtain ⟨b,hb⟩ := hh.peer hc
  have hv := hb.swap
  have hr := (Scheme.converted_length c.g.model i l).trans hl
  have ht : number (c.g.model.converted i l) < 3^h := by rw [← hr];exact number_lt _
  have hu := hc.lookup_get (s:=s) hh.bounds.1 hv.bounds.1 ht (he hr hv)
  have hz := hc.rearrange_get (l:=l) (r:=[]) hh.bounds.1
    (show l.length+([] : List Move).length = h by simp [hl]) (by simpa using hu :
      hit (c.lookup (3^h) E s) (c.id1 (number (c.g.model.converted i (l++[]))) i))
  simpa only [peer,Scheme.converted,List.append_nil,hl] using hz

lemma check_both (hc : c.Sound n) (he : c.All n h E) :
    c.All n h (fun s => c.both (3^h) (c.peer h E s)) := by
  intro s l i j hl hh
  have ht : number l < 3^h := by rw [← hl];exact number_lt _
  have hi := wi hh.bounds.1
  have hj := wi hh.bounds.2.1
  exact (along_get hi hj ht (peer_get hc he hl hh)).and
    (across_get hi hj ht (peer_get hc he hl hh.swap))

lemma check_side (hc : c.Sound n) (he : c.All n (k+1) E) :
    c.All n (k+1) (c.horizontal k E) := by
  simp only [horizontal,store_eq]
  intro s l i j hl hh
  exact (he hl hh).and (check_both hc he hl hh)

lemma check_ends (hc : c.Sound n) (he : c.All n (k+1) E) :
    c.All n (k+1) (c.vertical k E) := by
  simp only [vertical,store_eq]
  intro s l i j hl hh
  exact ((he hl hh).and (check_forward hc he hl hh)).and (check_backward hc he hl hh)

lemma check_step (hc : c.Sound n) (he : c.All n (k+1) E) :
    c.All n (k+1) (c.step k E) := check_ends hc (check_side hc he)

theorem check_loop (hc : c.Sound n) (he : c.All n (k+1) E) (t : ℕ) :
    c.All n (k+1) (c.loop k E t) := by
  induction t with
  | zero => exact he
  | succ t ih => exact check_step hc ih

end Polygonal456.PlaneTest.Circuit
end

section
/-! The angular constraints coming from an actual walk and its two
neighbours in the split-prime direction, based at the midpoint. -/

namespace Polygonal456.Chart
open Polygonal345 Plane Grid Route Move State PlaneTest Sky Wire

def lead (c : Circuit) (b : Bool) (i : ℕ) (a : Move) :=
  if b then Net.map (c.r a) (Net.map c.k i) else c.next i a

def follow (c : Circuit) (b : Bool) (i : ℕ) : List Move → ℕ
  | [] => i
  | a::l => follow c b (lead c b i a) l

def View.label (t : View) (c : Circuit) (i : ℕ) := follow c t.back i t.w
def peer (c : Circuit) (s : State) (i : ℕ) :=
  project (c.g.model.M i) (walls (c.g.model.side i s))
def View.need (t : View) (c : Circuit) (i : ℕ) := project t.mat (peer c t.s (t.label c i))

def Reaches (c : Circuit) (n : ℕ) (v : V) (i j : ℕ) (t : View) (w : V) :=
  Point n w ∧ residue w t.s ∧ c.Link w (t.label c i) (t.label c j) ∧
    ∃ d : ℤ, 0 < d ∧ t.mat.act v = V.scale d w

def Aligned (c : Circuit) (v : V) (i j : ℕ) (t : View) :=
  Gate.meets v t.raw ∧ Gate.meets v (t.need c i) ∧ Gate.meets v (t.need c j)

def Leg (n : ℕ) (b : Bool) (w : V) (l : List Move) :=
  Walk n (if b then K w else w) l

variable {n i j : ℕ} {v w u : V} {s : State} {a : Move} {t q : View} {b : Bool}
  {c : Circuit} {l r : List Move} {z : Chart.Seq}

lemma front (h : Walk n v (l++r)) : ∃ w, Line n v l w ∧ Walk n w r := by
  induction l generalizing v with
  | nil => exact ⟨v,⟨h.source,rfl⟩,h⟩
  | cons a l ih =>
    obtain ⟨hv,u,hu,h⟩ := h
    obtain ⟨w,hw,hr⟩ := ih h
    exact ⟨w,⟨hv,u,hu,hw⟩,hr⟩

lemma along (hc : c.Sound n) (h : Line n v l w) (hs : residue v s) (hi : c.Link v i j) :
    residue w (arrival s l) ∧ c.Link w (c.trace i l) (c.trace j l) := by
  induction l generalizing v i j s with
  | nil => rw [← h.2];exact ⟨hs,hi⟩
  | cons a l ih =>
    obtain ⟨_,u,he,hu⟩ := h
    exact ih hu (advance_ok hs he) (hi.after hc he)

lemma act_k (v : V) : kMat.act v = K v := by simp [kMat,M.act,V.dot,K]

lemma leg_step (hc : c.Sound n) (h : Leg n b v (a::l))
    (hs : residue v s) (hi : c.Link v i j) :
    ∃ w, Leg n b w l ∧ residue w (stage b s a) ∧ c.Link w (lead c b i a) (lead c b j a) ∧
      (spin b a).act v = V.scale 3 w := by
  cases b
  · change Walk n v (a::l) at h
    obtain ⟨_,w,he,hw⟩ := h
    exact ⟨w,hw,advance_ok hs he,hi.after hc he,he⟩
  · change Walk n (K v) (a::l) at h
    obtain ⟨_,w,he,hw⟩ := h
    have hh : (turn a).act (K w) = V.scale 3 v := by
      simpa only [K_K] using Grid.reverse he
    obtain ⟨x,y,hk,rfl,rfl⟩ := hi.before hc hh
    obtain ⟨s',hs'⟩ := Route.initial (pointK hw.source)
    have he' := stated hs (advance_ok hs' hh)
    refine ⟨K w,by simpa [Leg,K_K],?_,?_,?_⟩
    · simpa only [stage,ite_true,he',Site.prior_advance] using
        (show residue (K w) (Site.prior (advance s' a) a) from
          (Site.prior_advance _ _).symm ▸ hs')
    · simp only [lead,ite_true,hc.bwd _ hk.il,hc.bwd _ hk.jl]
      exact hk
    · rw [spin,ite_eq_left rfl,prod_act,act_k,prod_act,act_k,he,Circuit.scaleK]

lemma point_leg (hw : Leg n b w l) : Point n w := by
  cases b
  · exact (show Walk n w l from hw).source
  · simpa only [K_K] using pointK (show Walk n (K w) l from hw).source

lemma follow_end (c : Circuit) (b : Bool) (i : ℕ) (l : List Move) (a : Move) :
    follow c b i (l++[a]) = lead c b (follow c b i l) a := by
  induction l generalizing i with
  | nil => rfl
  | cons t l ih => rw [List.cons_append,follow,follow,ih]

lemma motion_more (t : View) (v : V) (a : Move) :
    (t.more a).mat.act v = (spin t.back a).act (t.mat.act v) := by
  suffices ∀ (l : List Move) (b : Bool) (v : V),
      (motion b (l++[a])).act v = (spin b a).act ((motion b l).act v) from
    this _ _ _
  intro l b v
  induction l generalizing v with
  | nil =>
    simp only [List.nil_append,motion,prod_act,scalar_act,act_scale]
  | cons m l ih =>
    rw [List.cons_append,motion,prod_act,ih,motion,prod_act]

lemma Reaches.step (h : Reaches c n v i j t w) (hc : c.Sound n)
    (hw : Leg n t.back w (a::l)) :
    ∃ u, Reaches c n v i j (t.more a) u ∧ Leg n (t.more a).back u l := by
  obtain ⟨_,hs,hi,d,hd,he⟩ := h
  obtain ⟨u,hu,hs',hi',he'⟩ := leg_step hc hw hs hi
  refine ⟨u,⟨point_leg hu,hs',?_,d*3,by positivity,?_⟩,hu⟩
  · simpa only [View.more,View.label,follow_end] using hi'
  rw [motion_more,he,act_scale,he']
  simp only [V.scale,mul_assoc]

lemma Reaches.aligned (h : Reaches c n v i j t w) (hc : c.Sound n)
    (hn : ¬ Has n) : Aligned c v i j t := by
  obtain ⟨hw,hs,hi,d,hd,he⟩ := h
  have side (k : ℕ) (hk : t.label c k < c.g.κ)
      (ht : c.g.model.Touch w (t.label c k)) : Gate.meets v (t.need c k) := by
    obtain ⟨x,hx⟩ := scale_iff.mp ht
    have hl : t.label c k < 2*c.g.model.κ := by change _ < 2*c.g.κ;omega
    have hp := image_point hc.laws.pos hc.laws.cop (hc.laws.gram _ hl) hw hx
    have h' := project_meets (confined hn hp (hc.laws.sides _ hk _ _ _ hs hx)) hx hc.laws.pos
    simpa only [View.need,peer,Gate.meets,Wall.meets,project,V.dot_row,he,
      V.dot_scale,mul_pos_iff_of_pos_left hd] using h'
  exact ⟨View.allowed hs (confined hn hw hs) he hd,side i hi.il hi.it,side j hi.jl hi.jt⟩

lemma along_leg (hc : c.Sound n) (hn : ¬Has n) (ht : Reaches c n v i j t w)
    (hw : Leg n t.back w l) (hq : q ∈ views t l) : Aligned c v i j q := by
  induction l generalizing t w with
  | nil => contradiction
  | cons a l ih =>
    obtain ⟨u,hu,h⟩ := ht.step hc hw
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hu.aligned hc hn
    exact ih hu h hq

lemma alignment (hc : c.Sound n) (hn : ¬Has n) (hz : c.Seen n z.s z.w i j) :
    ∃ v, ∀ t ∈ z.tests, Aligned c v (c.trace i z.first) (c.trace j z.first) t := by
  obtain ⟨u,hu,hs,hi⟩ := hz
  have he : z.first++z.right = z.w := List.take_append_drop _ _
  rw [← he] at hu
  obtain ⟨v,hv,hw⟩ := front hu
  obtain ⟨hs',hi'⟩ := along hc hv hs hi
  have h (b : Bool) :
      Reaches c n v (c.trace i z.first) (c.trace j z.first) ⟨b,[],z.mid⟩ v :=
    ⟨hv.finish,hs',hi',1,by decide,scalar_act 1 _⟩
  refine ⟨v,?_⟩
  intro t ht
  simp only [Seq.tests,survey,List.mem_cons,List.mem_append] at ht
  rcases ht with rfl|ht|ht
  · exact (h false).aligned hc hn
  · exact along_leg hc hn (h true) hv.back ht
  · exact along_leg hc hn (h false) hw ht

end Polygonal456.Chart
end

section
/-! Four independent 32-bit tests per label. One spare bit per group
gives odd stride for the final change of scale. -/

namespace Polygonal456.Lamps
open Wire Radix

abbrev Data := ℕ → ℕ → ℤ
def pack (n : ℕ) (f : Data) := val 129 n fun i => val 32 4 (f i)
def Fit (n : ℕ) (f : Data) := ∀ i, i < n → good 32 4 (f i)
def ones4 (n : ℕ) := (ones 129 n)*(ones 32 4)

variable {n i j k : ℕ} {x : ℤ} {f g : Data}

lemma outer (h : Fit n f) : good 129 n (fun i => val 32 4 (f i)) := by
  intro i hi
  obtain ⟨hl,hu⟩ := bounds (h i hi)
  exact ⟨hl,hu.trans (by decide)⟩

lemma pack_bounds (h : Fit n f) : 0 ≤ pack n f ∧ pack n f < 2^(129*n) := bounds (outer h)

lemma add (n : ℕ) (f g : Data) : pack n f + pack n g = pack n fun i j => f i j+g i j := by
  simp only [pack,plus]

lemma sub (n : ℕ) (f g : Data) : pack n f - pack n g = pack n fun i j => f i j-g i j := by
  simp only [pack,minus]

lemma scale (n : ℕ) (x : ℤ) (f : Data) : x * pack n f = pack n fun i j => x*f i j := by
  simp only [pack,Radix.mul]

lemma flat (n : ℕ) : (ones4 n : ℤ) = pack n fun _ _ => 1 := by
  rw [ones4,Nat.cast_mul,repunit (by decide),repunit (by decide),mul_comm,Radix.mul]
  simp only [mul_one,pack]

lemma same (h : ∀ i, i < n → ∀ j, j < 4 → f i j = g i j) : pack n f = pack n g :=
  eqv fun i hi => eqv (h i hi)

lemma show_lane (h : Fit n f) (hi : i < n) (hj : j < 129) :
    (pack n f).toNat.testBit (129*i+j) = (val 32 4 (f i)).toNat.testBit j :=
  Radix.bit (outer h) hi hj

lemma show_flag (h : Fit n f) (hi : i < n) (hj : j < 4) (hh : 2^31 ≤ f i j) :
    hit (pack n f).toNat (129*i+(32*j+31)) := by
  rw [hit,show_lane h hi (by omega)]
  exact high (d:=31) (h i hi) hj hh

def perm (n : ℕ) (l : Net) (x : ℕ) := Net.run 129 n 1 x l &&& low (129*n)

lemma perm_ok {l : Net} {a : ℕ} (ht : Net.test n l = true) (hf : Fit n f)
    (ha : (a:ℤ) = pack n f) : (perm n l a:ℤ) = pack n (fun i => f (Net.map l i)) := by
  have hg : Fit n (fun i => f (Net.map l i)) := fun i hi => hf _ (Net.map_lt ht hi)
  have hz := pack_bounds hg
  have eq : perm n l a = (pack n (fun i => f (Net.map l i))).toNat := by
    apply Nat.eq_of_testBit_eq
    intro k
    rcases lt_or_ge k (129*n) with h|h
    · let i := k/129
      let j := k % 129
      have hi : i < n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 129)).mpr
        (by rwa [mul_comm])
      have hj : j < 129 := Nat.mod_lt _ (by decide)
      have he : k = 129*i+j := (Nat.div_add_mod _ _).symm
      have hx := Net.get ht (show 0 < 1 by decide) hi hj a
      simp only [pos,mul_zero,zero_add] at hx
      rw [perm,Nat.testBit_and,low_iff.mpr h,Bool.and_true,he,hx,show_lane hg hi hj,
        show a = (pack n f).toNat by rw [← ha,Int.toNat_natCast],
        show_lane hf (Net.map_lt ht hi) hj]
    · have hl : (pack n (fun i => f (Net.map l i))).toNat < 2^k := by
        apply Int.ofNat_lt.mp
        rw [Int.toNat_of_nonneg hz.1]
        push_cast
        exact hz.2.trans_le (pow_le_pow_right₀ (by decide) h)
      rw [perm,Nat.testBit_and,low,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,
        decide_eq_false (not_lt.mpr h),Bool.and_false,Nat.testBit_lt_two_pow hl]
  rw [eq,Int.toNat_of_nonneg hz.1]

lemma combine {m a b : ℕ} {h : Data} (ha : (a:ℤ) = pack n f) (hb : (b:ℤ) = pack m g)
    (hh : ∀ i, i < n → h i = f i) (ht : ∀ i, i < m → h (n+i) = g i) :
    (↑(a+(b <<< (129*n))) : ℤ) = pack (n+m) h := by
  rw [Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,ha,hb]
  push_cast
  rw [pack,pack,pack,cut 129 n m]
  congr 1
  · exact eqv fun i hi => by rw [hh i hi]
  · exact congrArg (· * 2^(129*n)) (eqv fun i hi => by rw [ht i hi])

end Polygonal456.Lamps
end

section
/-! A screen has one row for each of the four tests on each label.
The dual quadratic form bounds all coefficients throughout the pullback. -/

namespace Polygonal456.Lamps
open Polygonal345 Plane Grid Route State Move PlaneTest Word Wire Chart

abbrev Screen := ℕ → ℕ → V

def gateRow (r : Gate) : ℕ → V
  | 0 => r.1.1
  | 1 => r.1.2
  | 2 => r.2.1
  | _ => r.2.2

def path (c : Circuit) (b : Bool) (a : Move) : Net :=
  if b then c.k ++ c.r a else c.r a ++ c.k

def front (c : Circuit) (s : State) : Screen := fun i j => gateRow (peer c s i) j
def turnRows (b : Bool) (a : Move) (f : Screen) : Screen := fun i j => (f i j).row (spin b a)
def shuffle (l : Net) (f : Screen) : Screen := fun i => f (Net.map l i)
def frame (c : Circuit) (s : State) (b : Bool) : List Move → Screen
  | [] => front c s
  | a::l => shuffle (path c b a) (turnRows b a (frame c s b l))

def Safe (f : Screen) := ∀ i j, limit (f i j) 262144

variable {c : Circuit} {i j : ℕ} {s : State} {a : Move} {b : Bool}
  {t : View} {l : List Move}

lemma net_append (l r : Net) (i : ℕ) : Net.map (l++r) i = Net.map r (Net.map l i) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,Net.map,Net.map,ih]

lemma path_ok (hc : c.OK) (b : Bool) (a : Move) : Net.test c.width (path c b a) = true := by
  have hk := hc.K
  have hr := hc.R a
  unfold Net.test at *
  cases b <;> simp [path,hk,hr]

lemma path_lead (hc : c.OK) (hi : i < c.g.κ) (b : Bool) (a : Move) :
    Net.map (path c b a) i = lead c b i a := by
  cases b <;> simp [path,lead,net_append,hc.fwd i hi]

lemma lead_lt (hc : c.OK) (hi : i < c.g.κ) (b : Bool) (a : Move) :
    lead c b i a < c.g.κ := by
  cases b
  · exact hc.goes _ hi _
  · exact hc.rot _ (hc.pull _ hi) _

lemma spin_dual (v : V) (b : Bool) (a : Move) : dual (v.row (spin b a)) = 9*dual v := by
  cases b <;> cases a <;>
    simp only [Chart.spin,ite_false,ite_true,Bool.false_eq_true,turn,mat,kMat,M.prod,V.row,V.dot,
      dual] <;> ring

lemma base_limit (c : Circuit) (s : State) (i j : ℕ) : limit (front c s i j) 2048 := by
  have h : size (c.g.model.M i) 512 := size_matrix _
  simp only [size,limit,abs_le] at h
  unfold front peer
  generalize c.g.model.side i s = t
  cases t <;> match j with
  | 0 | 1 | 2 | _+3 =>
    simp only [gateRow,walls,project,V.row,V.dot,limit,abs_le];omega

lemma dual_front (c : Circuit) (s : State) (i j : ℕ) : dual (front c s i j) ≤ 37748736 := by
  have aux {x : ℤ} (h : |x| ≤ 2048) : x^2 ≤ 4194304 := by
    rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) h _
  obtain ⟨hx,hb,hy⟩ := base_limit c s i j
  unfold dual
  linarith only [aux hx,aux hb,aux hy]

lemma dual_frame (c : Circuit) (s : State) (b : Bool) (l : List Move) (i j : ℕ) :
    dual (frame c s b l i j) ≤ 9^l.length*37748736 := by
  induction l generalizing i with
  | nil => simpa only [frame,List.length_nil,pow_zero,one_mul] using dual_front c s i j
  | cons a l ih =>
    rw [frame,shuffle,turnRows,spin_dual,List.length_cons,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _) (by decide)

lemma of_dual (v : V) (h : dual v ≤ 9^3*37748736) : limit v 262144 := by
  unfold dual at h
  have aux {x : ℤ} (h : x^2 ≤ 9^3*37748736) : |x| ≤ 262144 := by
    rw [abs_le];constructor <;> nlinarith
  exact ⟨aux (by nlinarith [sq_nonneg v.x,sq_nonneg v.b,sq_nonneg v.y]),
    aux (by nlinarith [sq_nonneg v.x,sq_nonneg v.b,sq_nonneg v.y]),
    aux (by nlinarith [sq_nonneg v.x,sq_nonneg v.b,sq_nonneg v.y])⟩

lemma safe_frame (hl : l.length ≤ 3) : Safe (frame c s b l) := by
  intro i j
  apply of_dual
  exact (dual_frame ..).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by decide) hl) (by decide))

lemma safe_turn (hl : l.length < 3) : Safe (turnRows b a (frame c s b l)) := by
  intro i j
  apply of_dual
  rw [turnRows,spin_dual]
  apply (mul_le_mul_of_nonneg_left (dual_frame ..) (by decide : (0:ℤ) ≤ 9)).trans
  rw [← mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) hl) (by decide)

lemma row_prod (r : V) (m n : M) : r.row (m.prod n) = (r.row m).row n := by
  simp only [V.row,V.dot,M.prod,V.mk.injEq]
  constructor
  · ring
  constructor <;> ring

lemma gate_project (r : Gate) (m : M) (j : ℕ) :
    gateRow (project m r) j = (gateRow r j).row m := by
  match j with
  | 0 | 1 | 2 | _+3 => rfl

lemma frame_row (hc : c.OK) (hi : i < c.g.κ) (s : State) (b : Bool) (l : List Move) (j : ℕ) :
    frame c s b l i j = (gateRow (peer c s (follow c b i l)) j).row (motion b l) := by
  induction l generalizing i with
  | nil => simp [frame,front,follow,motion,scalar,V.row,V.dot]
  | cons a l ih =>
    rw [frame,shuffle,path_lead hc hi,turnRows,ih (lead_lt hc hi _ _),follow,motion,row_prod]

lemma frame_view (hc : c.OK) (hi : i < c.g.κ) (t : View) (j : ℕ) :
    frame c t.s t.back t.w i j = gateRow (t.need c i) j := by
  rw [View.need,gate_project];exact frame_row hc hi _ _ _ _

end Polygonal456.Lamps
end

section
/-! Packed coefficients of the four tests. Pullback by a move acts on
the three arrays of coefficients, then permutes whole groups of digits. -/

namespace Polygonal456.Lamps
open Polygonal345 Plane Grid Route State Move PlaneTest Wire

structure Palette where
  x : ℕ
  b : ℕ
  y : ℕ

def plusB (f : Screen) (r : V → ℤ) : Data := fun i j => r (f i j)+262144
structure Enc (n : ℕ) (f : Screen) (p : Palette) : Prop where
  x : (p.x:ℤ) = pack n (plusB f V.x)
  b : (p.b:ℤ) = pack n (plusB f V.b)
  y : (p.y:ℤ) = pack n (plusB f V.y)

def shuffleP (n : ℕ) (l : Net) (p : Palette) : Palette :=
  ⟨perm n l p.x,perm n l p.b,perm n l p.y⟩
def charge (n : ℕ) := (262144:ℤ)*ones4 n
def unbias (n : ℕ) (p : Palette) : V :=
  ⟨(p.x:ℤ)-charge n,(p.b:ℤ)-charge n,(p.y:ℤ)-charge n⟩
def paint (n : ℕ) (v : V) : Palette :=
  ⟨(v.x+charge n).toNat,(v.b+charge n).toNat,(v.y+charge n).toNat⟩
def tilt (n : ℕ) (b : Bool) (a : Move) (p : Palette) :=
  paint n ((unbias n p).row (Chart.spin b a))

variable {n i j : ℕ} {p : Palette} {f : Screen} {l : Net}
  {c : Circuit} {b : Bool} {a : Move} {s : State} {w : List Move}

lemma fit_coord {r : V → ℤ} (h : ∀ i j, |r (f i j)| ≤ 262144) (n : ℕ) :
    Fit n (plusB f r) := by
  intro i _ j _
  have := abs_le.mp (h i j)
  unfold plusB;omega

lemma Enc.permute (h : Enc n f p) (hf : Safe f) (hl : Net.test n l = true) :
    Enc n (shuffle l f) (shuffleP n l p) :=
  by
  have aux (r : V → ℤ) (a : ℕ) (hx : ∀ i j, |r (f i j)| ≤ 262144)
      (ha : (a:ℤ) = pack n (plusB f r)) :
      (perm n l a:ℤ) = pack n (plusB (shuffle l f) r) := by
    rw [perm_ok hl (fit_coord hx n) ha]
    rfl
  exact ⟨aux V.x _ (fun i j => (hf i j).1) h.x,
    aux V.b _ (fun i j => (hf i j).2.1) h.b,aux V.y _ (fun i j => (hf i j).2.2) h.y⟩

def integral (n : ℕ) (f : Screen) : V :=
  ⟨pack n (fun i j => (f i j).x),pack n (fun i j => (f i j).b),pack n (fun i j => (f i j).y)⟩

lemma biased (n : ℕ) (f : Screen) (r : V → ℤ) :
    pack n (plusB f r) = pack n (fun i j => r (f i j)) + charge n := by
  rw [charge,flat,scale,add]
  simp only [mul_one];rfl

lemma Enc.center (h : Enc n f p) : unbias n p = integral n f := by
  simp only [unbias,h.x,h.b,h.y,biased,add_sub_cancel_right,integral]

lemma encode (hf : Safe f) (n : ℕ) : Enc n f (paint n (integral n f)) := by
  have ok {r : V → ℤ} (h : ∀ i j, |r (f i j)| ≤ 262144) :
      (↑(pack n (fun i j => r (f i j)) + charge n).toNat : ℤ) = pack n (plusB f r) := by
    rw [← biased,Int.toNat_of_nonneg (pack_bounds (fit_coord h n)).1]
  exact ⟨ok (r:=V.x) (fun i j => (hf i j).1),ok (r:=V.b) (fun i j => (hf i j).2.1),
    ok (r:=V.y) (fun i j => (hf i j).2.2)⟩

lemma integral_dot (n : ℕ) (f : Screen) (r : V) :
    (integral n f).dot r = pack n (fun i j => (f i j).dot r) := by
  rw [Chart.commute]
  simp only [integral,V.dot,scale,add]
  apply same
  intro i _ j _
  ring

lemma integral_row (n : ℕ) (f : Screen) (b : Bool) (a : Move) :
    (integral n f).row (Chart.spin b a) = integral n (turnRows b a f) := by
  apply (V.mk.injEq ..).mpr
  exact ⟨integral_dot ..,integral_dot ..,integral_dot ..⟩

lemma Enc.tilt (h : Enc n f p) (hf : Safe (turnRows b a f)) :
    Enc n (turnRows b a f) (Lamps.tilt n b a p) := by
  rw [Lamps.tilt,h.center,integral_row];exact encode hf n

def four (x y z t : ℕ) : ℕ :=
  Nat.add x (Nat.shiftLeft (Nat.add y (Nat.shiftLeft (Nat.add z (Nat.shiftLeft t 32)) 32)) 32)

def fourRows (s : State) (x b : ℕ) :=
  let a := Nat.add 261120 (Nat.add x b)
  let c := Nat.sub (Nat.add 262144 x) b
  let d := Nat.add 260096 (Nat.add x (Nat.mul 3 b))
  let e := Nat.sub (Nat.add 263168 x) (Nat.mul 3 b)
  let g := Nat.sub 263168 (Nat.add x b)
  let h := Nat.sub (Nat.add 262144 b) x
  match s with
  | A => four a a c c
  | C => four d e g h
  | B => four d a e h
  | D => four e c d g

def swatch (c : Circuit) (s : State) (i : ℕ) : Palette :=
  let k := c.g.block i
  let r := c.g.model.side i s
  let f := fun d => fourRows r (PlaneTest.read k d 10) (PlaneTest.read k (d+30) 10)
  ⟨f 0,f 10,f 20⟩

def addP (p q : Palette) (d : ℕ) : Palette :=
  ⟨Nat.add p.x (Nat.shiftLeft q.x d),Nat.add p.b (Nat.shiftLeft q.b d),
    Nat.add p.y (Nat.shiftLeft q.y d)⟩

def build (c : Circuit) (s : State) : ℕ → Palette
  | 0 => ⟨0,0,0⟩
  | i+1 => addP (build c s i) (swatch c s i) (129*i)

def baseP (c : Circuit) : State → Palette
  | A => build c A c.width
  | C => build c C c.width
  | B => build c B c.width
  | D => build c D c.width

def produce (c : Circuit) (s : State) (b : Bool) : List Move → Palette
  | [] => baseP c s
  | a::w => shuffleP c.width (path c b a) (tilt c.width b a (produce c s b w))

end Polygonal456.Lamps
end

section
/-! The initial rows of the packed arrays, directly from the
matrix entries in the prime certificates. -/

namespace Polygonal456.Lamps
open Polygonal345 Plane Grid Route State Move PlaneTest Wire Radix

variable {n i j : ℕ} {c : Circuit} {b : Bool} {a : Move} {s : State} {w : List Move}

lemma four_val (f : ℕ → ℤ) : val 32 4 f =
    f 0 + (f 1 + (f 2 + f 3 * 2^32) * 2^32) * 2^32 := by
  rw [show 4 = 3+1 from rfl,succ,succ,succ,succ,zero]
  ring

lemma four_cast (a b c d : ℕ) : (four a b c d : ℤ) =
    a + ((b:ℤ)+((c:ℤ) + (d:ℤ)*2^32)*2^32)*2^32 := by
  change (↑(a+((b+((c+(d <<< 32)) <<< 32)) <<< 32)) : ℤ) = _
  simp only [Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  push_cast;rfl

lemma four_ok (s : State) (x b : ℕ) (y : ℤ) (hx : x < 2^10) (hb : b < 2^10) :
    (fourRows s x b:ℤ) = val 32 4 fun i =>
      (gateRow (walls s) i).dot ⟨(x:ℤ)-512,(b:ℤ)-512,y⟩+262144 := by
  rw [four_val]
  cases s <;> simp only [fourRows,four_cast,gateRow,walls,V.dot,zero_mul,
    Nat.add_eq,Nat.sub_eq,Nat.mul_eq] <;> omega

lemma swatch_ok (c : Circuit) (s : State) (i : ℕ) :
    ((swatch c s i).x:ℤ) = val 32 4 (plusB (front c s) V.x i) ∧
    ((swatch c s i).b:ℤ) = val 32 4 (plusB (front c s) V.b i) ∧
    ((swatch c s i).y:ℤ) = val 32 4 (plusB (front c s) V.y i) := by
  simp only [swatch]
  let k := c.g.block i
  let r := c.g.model.side i s
  exact ⟨four_ok r _ _ (coord k 60) (Word.read_lt k 0 10) (Word.read_lt k 30 10),
    four_ok r _ _ (coord k 70) (Word.read_lt k 10 10) (Word.read_lt k 40 10),
    four_ok r _ _ (coord k 80) (Word.read_lt k 20 10) (Word.read_lt k 50 10)⟩

lemma pack_step {f : Data} {x y : ℕ} (hx : (x:ℤ) = pack n f)
    (hy : (y:ℤ) = val 32 4 (f n)) :
    (↑(x+(y <<< (129*n))) : ℤ) = pack (n+1) f := by
  rw [Nat.shiftLeft_eq,Nat.cast_add,Nat.cast_mul,hx,hy,pack,pack,succ 129 n]
  push_cast;rfl

lemma build_ok (c : Circuit) (s : State) (n : ℕ) : Enc n (front c s) (build c s n) := by
  induction n with
  | zero =>
    constructor <;> simp [pack,zero,build]
  | succ n ih =>
    obtain ⟨hx,hb,hy⟩ := swatch_ok c s n
    exact ⟨pack_step ih.x hx,pack_step ih.b hb,pack_step ih.y hy⟩

lemma produce_ok (hc : c.OK) (hw : w.length ≤ 3) :
    Enc c.width (frame c s b w) (produce c s b w) := by
  induction w with
  | nil => cases s <;> exact build_ok c _ _
  | cons a w ih =>
    simp only [List.length_cons] at hw
    have ht := safe_turn (c:=c) (s:=s) (b:=b) (a:=a) (l:=w) hw
    rw [produce,frame]
    exact ((ih (by omega)).tilt ht).permute ht (path_ok hc _ _)

end Polygonal456.Lamps
end

section
/-! Put the coefficients for all the steps of a route side by side.
The integer key shares a computed block between different routes. -/

namespace Polygonal456.Lamps
open Polygonal345 Plane Grid Route Move PlaneTest Wire Chart

def enc : List Move → ℕ
  | [] => 0
  | a::l => code a+1+enc l*3
def unpack : ℕ → ℕ → List Move
  | 0,_ => []
  | _+1,0 => []
  | k+1,d+1 => letter (d % 3)::unpack k (d/3)
def ptr (t : View) := (enc t.w*2+t.back.toNat)*4+sid t.s
def retrieve (c : Circuit) := byKey
  (fun k => produce c (phase (k % 4)) ((k/4) % 2 == 1) (unpack 3 (k/8)))
def cached (c : Circuit) (t : View) := retrieve c (ptr t)

def gatherP (c : Circuit) : List View → Palette
  | [] => ⟨0,0,0⟩
  | t::l => addP (cached c t) (gatherP c l) (129*c.width)
def stack (n : ℕ) (f g : Screen) : Screen :=
  fun i => if i < n then f i else g (i-n)
def screens (c : Circuit) : List View → Screen
  | [] => fun _ _ => ⟨0,0,0⟩
  | t::l => stack c.width (frame c t.s t.back t.w) (screens c l)
def small (l : List View) := ∀ t ∈ l, t.w.length ≤ 3

variable {n m i : ℕ} {c : Circuit} {w : List Move} {t : View} {l : List View}
  {p q : Palette} {f g : Screen}

lemma unpacks (hw : w.length ≤ n) : unpack n (enc w) = w := by
  induction n generalizing w with
  | zero => rw [show w = [] from List.eq_nil_of_length_eq_zero (by omega)];rfl
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons a w =>
      have hl := code_lt a
      have ht : letter (code a) = a := by cases a <;> rfl
      rw [enc,show code a+1+enc w*3 = code a+enc w*3+1 by omega,unpack,
        Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hl,ht,Nat.add_mul_div_right _ _ (by decide),
        Nat.div_eq_of_lt hl,zero_add,ih (by simp only [List.length_cons] at hw;omega)]

lemma cache_eq (c : Circuit) (hw : t.w.length ≤ 3) :
    cached c t = produce c t.s t.back t.w := by
  have hs : sid t.s < 4 := by cases t.s <;> decide
  have hb : t.back.toNat < 2 := by cases t.back <;> decide
  have he : ptr t % 4 = sid t.s := by rw [ptr,Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hs]
  have he' : ptr t / 4 % 2 = t.back.toNat := by
    unfold ptr;omega
  have hu : ptr t / 8 = enc t.w := by unfold ptr;omega
  rw [cached,retrieve,byKey_eq,he,he',hu,unpacks hw,
    show phase (sid t.s) = t.s by cases t.s <;> rfl,
    show (t.back.toNat == 1) = t.back by cases t.back <;> rfl]

lemma Enc.stack (hp : Enc n f p) (hq : Enc m g q) :
    Enc (n+m) (Lamps.stack n f g) (addP p q (129*n)) := by
  have aux (r : V → ℤ) {x y : ℕ} (ha : (x:ℤ) = pack n (plusB f r))
      (hb : (y:ℤ) = pack m (plusB g r)) :
      (↑(x+(y <<< (129*n))) : ℤ) = pack (n+m) (plusB (Lamps.stack n f g) r) := by
    apply combine ha hb
    · intro i hi;funext j;simp [plusB,Lamps.stack,hi]
    · intro i _;funext j;simp [plusB,Lamps.stack]
  exact ⟨aux V.x hp.x hq.x,aux V.b hp.b hq.b,aux V.y hp.y hq.y⟩

lemma gather_ok (hc : c.OK) (hl : small l) :
    Enc (c.width*l.length) (screens c l) (gatherP c l) := by
  induction l with
  | nil => constructor <;> simp [gatherP,pack,Radix.zero]
  | cons t l ih =>
    have ht := hl t List.mem_cons_self
    rw [List.length_cons,Nat.mul_succ,add_comm,gatherP,cache_eq c ht,screens]
    exact (produce_ok hc ht).stack (ih (fun s hs => hl _ (List.mem_cons_of_mem _ hs)))

lemma screens_safe (hl : small l) : Safe (screens c l) := by
  induction l with
  | nil => intro i j;simp [screens,Word.limit]
  | cons t l ih =>
    intro i j
    rw [screens,stack]
    split
    · exact safe_frame (hl t List.mem_cons_self) _ _
    exact ih (fun s hs => hl _ (List.mem_cons_of_mem _ hs)) _ _

lemma screens_at (hc : c.OK) (hi : i < c.g.κ) (ht : t ∈ l) :
    ∃ d < l.length, ∀ j, screens c l (c.width*d+i) j = gateRow (t.need c i) j := by
  have hw : i < c.width := Circuit.wi hi
  induction l with
  | nil => contradiction
  | cons s l ih =>
    rcases List.mem_cons.mp ht with rfl|ht
    · refine ⟨0,by simp,fun j => ?_⟩
      rw [screens,stack,mul_zero,zero_add,ite_eq_left hw,frame_view hc hi]
    obtain ⟨d,hd,he⟩ := ih ht
    refine ⟨d+1,by simpa,fun j => ?_⟩
    rw [screens,stack,Nat.mul_succ,ite_eq_right (by omega),
      show c.width*d+c.width+i-c.width=c.width*d+i by omega,he]

end Polygonal456.Lamps
end

section
/-! One scalar product for each of the tests on each of the labels
at every step. The high bit tests strict positivity. -/

namespace Polygonal456.Lamps
open Polygonal345 Plane Grid PlaneTest Wire Chart

def component (k d : ℕ) := Nat.land (Nat.shiftRight (xyz k) d) 4095
def adj (x b y : ℕ) :=
  Nat.sub 3758096383 (Nat.shiftLeft (Nat.add (Nat.add x b) y) 18)
def fee (p : Palette) := Nat.shiftLeft (Nat.add (Nat.add p.x p.b) p.y) 11
def positive (m : ℕ) (p : Palette) (x b y : ℕ) :=
  Nat.add (Nat.add (Nat.add (Nat.mul x p.x) (Nat.mul b p.b)) (Nat.mul y p.y)) (Nat.mul (adj x b y) m)
def lit (m : ℕ) (p : Palette) (k : ℕ) :=
  Nat.sub (positive m p (component k 0) (component k 12) (component k 24)) (fee p)
def unionL (m : ℕ) (p : Palette) : List ℕ → ℕ
  | [] => 0
  | k::l => Nat.lor (lit m p k) (unionL m p l)
def beam (n : ℕ) (p : Palette) (q : ℕ) :=
  let t := unionL (ones4 n) p (members q)
  let a := Nat.land t (Nat.shiftRight t 32)
  Nat.lor a (Nat.shiftRight a 64)

def result (f : Screen) (k : ℕ) : Data :=
  fun i j => (f i j).dot (ray k)+2147483647

variable {n i j k q : ℕ} {r v : V} {p : Palette} {f : Screen} {l : List ℕ}

lemma c_lt (k d : ℕ) : component k d < 4096 :=
  Word.read_lt (xyz k) d 12

lemma ray_eq (k : ℕ) : ray k =
    ⟨(component k 0:ℤ)-2048,(component k 12:ℤ)-2048,(component k 24:ℤ)-2048⟩ := rfl

lemma ray_bound (k : ℕ) : Word.limit (ray k) 2048 := by
  rw [ray_eq]
  have := c_lt k 0
  have := c_lt k 12
  have := c_lt k 24
  simp only [Word.limit,abs_le];omega

lemma result_fit (hf : Safe f) (n k : ℕ) : Fit n (result f k) := by
  intro i _ j _
  have aux {x y : ℤ} (hx : |x| ≤ 262144) (hy : |y| ≤ 2048) :
      -536870912 ≤ x*y ∧ x*y ≤ 536870912 := by
    rw [← abs_le,abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) (by decide)
  obtain ⟨hx,hb,hy⟩ := hf i j
  obtain ⟨ha,hc,hd⟩ := ray_bound k
  have := aux hx ha
  have := aux hb hc
  have := aux hy hd
  unfold result V.dot;omega

lemma adj_cast {x b y : ℕ} (hx : x < 4096) (hb : b < 4096) (hy : y < 4096) :
    (adj x b y:ℤ) = 3758096383 - 262144*((x:ℤ)+b+y) := by
  change (↑(3758096383-((x+b+y) <<< 18):ℕ) : ℤ) = _
  rw [Nat.shiftLeft_eq];omega

lemma fee_cast (p : Palette) : (fee p:ℤ) = 2048*((p.x:ℤ)+p.b+p.y) := by
  change (↑((p.x+p.b+p.y) <<< 11) : ℤ) = _
  rw [Nat.shiftLeft_eq];omega

lemma diff (hp : Enc n f p) (k : ℕ) :
    (positive (ones4 n) p (component k 0) (component k 12) (component k 24) : ℤ) -
    (fee p:ℤ) = pack n (result f k) := by
  simp only [positive,Nat.mul_eq,Nat.add_eq,Nat.cast_add,Nat.cast_mul,fee_cast,
    hp.x,hp.b,hp.y,flat,scale,add,sub]
  apply same
  intro i _ j _
  rw [adj_cast (c_lt ..) (c_lt ..) (c_lt ..)]
  simp only [plusB,result,ray_eq,V.dot]
  ring

lemma lit_eq (hp : Enc n f p) (k : ℕ) :
    lit (ones4 n) p k = (pack n (result f k)).toNat := by
  rw [lit,Nat.sub_eq,← diff hp k,Int.toNat_sub]

lemma lit_get (hp : Enc n f p) (hf : Safe f) (hi : i < n) (hj : j < 4)
    (h : 0 < (f i j).dot (ray k)) :
    hit (lit (ones4 n) p k) (129*i+(32*j+31)) := by
  rw [lit_eq hp]
  exact show_flag (result_fit hf n k) hi hj (by unfold result;omega)

lemma light_get (hp : Enc n f p) (hf : Safe f) (hi : i < n) (hj : j < 4)
    (hv : faces q v) (h : 0 < (f i j).dot v) :
    hit (unionL (ones4 n) p (members q)) (129*i+(32*j+31)) := by
  obtain ⟨k,hk,he⟩ := hv _ h
  suffices ∀ l : List ℕ, k ∈ l → hit (unionL (ones4 n) p l) (129*i+(32*j+31)) from this _ hk
  intro l hl
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [unionL]
    rcases List.mem_cons.mp hl with rfl|hl
    · exact (lit_get hp hf hi hj he).left _
    exact (ih hl).right _

lemma beam_get (hp : Enc n f p) (hf : Safe f) (hi : i < n)
    (hv : faces q v) {g : Gate} (hg : ∀ j, f i j = gateRow g j) (h : Gate.meets v g) :
    hit (beam n p q) (129*i+31) := by
  have get (j : ℕ) (hj : j < 4) (h : 0 < (gateRow g j).dot v) :=
    light_get hp hf hi hj hv (show 0 < (f i j).dot v by rwa [hg])
  rcases h with ⟨ha,hb⟩|⟨hc,hd⟩
  · exact ((get 0 (by decide) ha).and ((get 1 (by decide) hb).rshift (d:=32) (by omega))).left _
  · exact (.right (((get 2 (by decide) hc).and ((get 3 (by decide) hd).rshift
      (d:=32) (by omega))).rshift (d:=64) (by omega)) _)

end Polygonal456.Lamps
end

section
/-! Taking the Cartesian square of one label mask. Repeat the mask
with spacing n, take one diagonal of this array, and multiply by the
original mask with the longer spacing n+1. -/

namespace Polygonal456.Wire
open Radix

def selected (x i : ℕ) : ℤ := if x.testBit i then 1 else 0
def diagonal (n x : ℕ) :=
  Nat.land (Nat.mul x (ones n n)) (ones (n+1) n)
def square (n x : ℕ) := Nat.mul x (diagonal n x)

variable {d n x i j k : ℕ} {f : ℕ → ℤ}

lemma binary (hd : 0 < d) {u : ℤ} (hu : u = 0 ∨ u = 1) : 0 ≤ u ∧ u < 2^d := by
  have : (1:ℤ) < 2^d := one_lt_pow₀ (by decide) hd.ne'
  omega

lemma digit_ext (hd : 0 < d) (hf : good d n f) (hx : x < 2^(d*n))
    (hb : ∀ i, i < n → ∀ j, j < d → x.testBit (d*i+j) = (f i).toNat.testBit j) :
    (x:ℤ) = val d n f := by
  have hz := bounds hf
  have he : x = (val d n f).toNat := by
    apply Nat.eq_of_testBit_eq
    intro k
    rcases lt_or_ge k (d*n) with hk|hk
    · have hi : k/d < n := (Nat.div_lt_iff_lt_mul hd).mpr (by rwa [mul_comm])
      have hj := Nat.mod_lt k hd
      conv => lhs;rw [← Nat.div_add_mod k d]
      rw [hb _ hi _ hj,← Radix.bit hf hi hj,Nat.div_add_mod]
    · have hy : (val d n f).toNat < 2^(d*n) := by
        apply Int.ofNat_lt.mp
        rw [Int.toNat_of_nonneg hz.1];push_cast;exact hz.2
      rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) hk)),
        Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) hk))]
  rw [he,Int.toNat_of_nonneg hz.1]

lemma one_at (hd : 0 < d) (hi : i < n) (hj : j < d) :
    (ones d n).testBit (d*i+j) = decide (j = 0) := by
  have hf : good d n fun _ => 1 := fun _ _ => binary hd (.inr rfl)
  have he := Radix.bit hf hi hj
  rw [← repunit hd,Int.toNat_natCast] at he
  rw [he]
  cases j <;> simp [Nat.testBit_succ]

lemma copy_at (hx : x < 2^d) (hd : 0 < d) (hi : i < n) (hj : j < d) :
    (x*ones d n).testBit (d*i+j) = x.testBit j := by
  have hf : good d n fun _ => (x:ℤ) :=
    fun _ _ => ⟨by positivity,by change (x:ℤ) < 2^d;exact_mod_cast hx⟩
  have he : ((x*ones d n:ℕ):ℤ) = val d n fun _ => x := by
    rw [Nat.cast_mul,repunit hd,Radix.mul];simp only [mul_one]
  simpa only [← he,Int.toNat_natCast] using Radix.bit hf hi hj

lemma diag_value (hx : x < 2^n) (hn : 0 < n) :
    (diagonal n x:ℤ) = val (n+1) n (selected x) := by
  have hn' := Nat.succ_pos n
  have ho : good (n+1) n (fun _ => 1) := fun _ _ => binary hn' (.inr rfl)
  apply digit_ext hn'
  · intro i _
    apply binary hn'
    unfold selected;split <;> simp
  · refine Nat.and_le_right.trans_lt ?_
    apply Int.ofNat_lt.mp
    rw [repunit hn'];push_cast;exact (bounds ho).2
  · intro i hi j hj
    change ((x*ones n n) &&& ones (n+1) n).testBit _ = _
    rw [Nat.testBit_and,one_at hn' hi hj]
    cases j with
    | zero =>
      rw [add_zero,Nat.succ_mul,copy_at hx hn hi hi]
      simp only [selected]
      cases x.testBit i <;> rfl
    | succ j => unfold selected;split <;> simp [Nat.testBit_succ]

lemma square_get (hx : x < 2^n) (hi : i < n) (hj : j < n)
    (ha : hit x i) (hb : hit x j) : hit (square n x) ((n+1)*j+i) := by
  have he : (square n x:ℤ) = val (n+1) n (fun k => (x:ℤ)*selected x k) := by
    rw [square,Nat.mul_eq,Nat.cast_mul,diag_value hx (by omega),Radix.mul]
  have hf : good (n+1) n (fun k => (x:ℤ)*selected x k) := by
    intro k _
    have hl : (x:ℤ) < 2^(n+1) := by
      exact_mod_cast hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    simp only [selected];split <;> simp [hl]
  unfold hit at *
  have h := Radix.bit hf hj (show i < n+1 by omega)
  rw [← he,Int.toNat_natCast,selected,ite_eq_left hb,mul_one,Int.toNat_natCast] at h
  exact h.trans ha

end Polygonal456.Wire
end

section
/-! Use the common initial sequence of consecutive cutting instructions. -/

namespace Polygonal456.Chart
open Polygonal345 Plane Grid Route Move State PlaneTest

def atlas (i : ℕ) : Cut :=
  let x := tags >>> (36*i)
  ⟨PlaneTest.read x 0 9,PlaneTest.read x 9 9,PlaneTest.read x 18 9,PlaneTest.read x 27 9⟩

def gather : List View → List Cell → List Cell
  | [],l => l
  | t::ts,l => byKey (fun i => gather ts (peel (atlas i) l)) t.id

lemma gather_eq (ts : List View) (l : List Cell) : gather ts l = pieces (ts.map View.cut) l := by
  induction ts generalizing l with
  | nil => rfl
  | cons t ts ih =>
    rw [gather,byKey_eq,ih,List.map_cons,pieces]
    rfl

namespace Seq

def batch (z : Seq) := !z.select || covered (gather (survey z.mid z.left z.right) start) z.book

set_option maxRecDepth 65535 in
theorem verifyFast : (check batch 5 [] && check batch 6 []) = true := by decide +kernel

lemma verify : (check pass 5 [] && check pass 6 []) = true := by
  have hb : batch = pass := by
    funext z
    rw [batch,gather_eq]
    rfl
  exact hb ▸ verifyFast

end Seq
end Polygonal456.Chart
end

section
namespace Polygonal456.Chart.Seq

theorem accurate {z : Seq} (h : z.w.length = 5 ∨ z.w.length = 6) : z.pass = true := by
  rcases h with h|h
  · exact complete (Bool.and_eq_true_iff.mp verify).1 h
  · exact complete (Bool.and_eq_true_iff.mp verify).2 h

end Polygonal456.Chart.Seq
end

section
/-! Intersect the tests along a route, take all pairs of labels
at each polygon, then take the union over the polygons. -/

namespace Polygonal456.Lamps
open Polygonal345 Plane Grid Route Move PlaneTest Wire Chart

def window4 (d x : ℕ) :=
  let u := Nat.land x (Nat.shiftRight x d)
  Nat.land u (Nat.shiftRight u (Nat.mul 2 d))

def allWindows (d k x : ℕ) :=
  let f := window4 d x
  Nat.land f (Nat.shiftRight f (Nat.mul d (Nat.sub k 4)))

def labels (c : Circuit) (k : ℕ) (p : Palette) (q : ℕ) :=
  let d := 129*c.width
  let t := allWindows d k (beam (c.width*k) p q)
  let z := Nat.land (low d) (Nat.shiftRight t 31)
  Nat.land (low c.g.κ) (down 1 c.g.κ 129 z)

def paired (c : Circuit) (k : ℕ) (p : Palette) : List ℕ → ℕ
  | [] => 0
  | q::l => Nat.lor (square c.g.κ (labels c k p q)) (paired c k p l)

def projectPairs (c : Circuit) (z : Chart.Seq) :=
  paired c (z.w.length+1) (gatherP c z.tests) z.book

variable {n i j d k x q : ℕ} {c : Circuit} {z : Chart.Seq} {v : V}
  {l : List View} {r : List Move} {t : View}

lemma windows_get (hk : 4 ≤ k) (h : ∀ w, w < k → hit x (d*w+i)) :
    hit (allWindows d k x) i := by
  have two (w : ℕ) (hw : w+2 ≤ k) :
      hit (x &&& (x >>> d)) (d*w+i) :=
    (h w (by omega)).and ((h (w+1) (by omega)).rshift (by ring))
  have four (w : ℕ) (hw : w+4 ≤ k) : hit (window4 d x) (d*w+i) :=
    (two w (by omega)).and ((two (w+2) (by omega)).rshift (by simp only [Nat.mul_eq];ring))
  exact ((four 0 (by omega)).change (by simp)).and
    ((four (k-4) (by omega)).rshift rfl)

lemma screens_get (hc : c.OK) (hi : i < c.g.κ) (hd : d < l.length) :
    ∃ t ∈ l, ∀ j, screens c l (c.width*d+i) j = gateRow (t.need c i) j := by
  have hw : i < c.width := Circuit.wi hi
  induction l generalizing d with
  | nil => contradiction
  | cons t l ih =>
    cases d with
    | zero =>
      refine ⟨t,List.mem_cons_self,fun j => ?_⟩
      rw [screens,stack,mul_zero,zero_add,ite_eq_left hw,frame_view hc hi]
    | succ d =>
      obtain ⟨u,hu,he⟩ := ih (d:=d) (Nat.lt_of_succ_lt_succ hd)
      refine ⟨u,List.mem_cons_of_mem _ hu,fun j => ?_⟩
      rw [screens,stack,Nat.mul_succ,ite_eq_right (by omega),
        show c.width*d+c.width+i-c.width=c.width*d+i by omega,he]

lemma view_length (t : View) (r : List Move) : (views t r).length = r.length := by
  induction r generalizing t with
  | nil => rfl
  | cons a l ih => simp only [views,List.length_cons,ih]

lemma tests_length (z : Chart.Seq) : z.tests.length = z.w.length+1 := by
  simp only [Seq.tests,survey,List.length_cons,List.length_append,view_length,
    Seq.left,Seq.first,Seq.right,List.length_reverse,List.length_take,List.length_drop]
  omega

lemma labels_get (hc : c.OK) (hi : i < c.g.κ) (hl : small l) (hk : 4 ≤ l.length)
    (hv : faces q v) (hh : ∀ t ∈ l, Gate.meets v (t.need c i)) :
    hit (labels c l.length (gatherP c l) q) i := by
  have hd := Circuit.wi hi
  have h := gather_ok hc hl
  have hb := screens_safe (c:=c) hl
  have ht : hit (allWindows (129*c.width) l.length
      (beam (c.width*l.length) (gatherP c l) q)) (129*i+31) := by
    apply windows_get hk
    intro w hw
    obtain ⟨t,ht,he⟩ := screens_get hc hi hw
    exact (beam_get h hb (offset_lt hw hd) hv he (hh _ ht)).change (by ring)
  apply (low_iff.mpr hi).and
  have hh' := (low_iff.mpr (show 1*(129*i)+0 < 129*c.width by omega)).and
    (ht.rshift (d:=31) (by omega))
  exact (hh'.down hi (by decide) (by decide)).change (by simp)

lemma paired_get (hc : c.OK) (hi : i < c.g.κ) (hj : j < c.g.κ)
    (hl : small l) (hk : 4 ≤ l.length) {T : List ℕ} (hv : holds T v)
    (hh : ∀ t ∈ l, Aligned c v i j t) :
    hit (paired c l.length (gatherP c l) T) (c.slot i j) := by
  obtain ⟨q,hq,hv⟩ := hv
  have ha := labels_get hc hi hl hk hv (fun t ht => (hh t ht).2.1)
  have hb := labels_get hc hj hl hk hv (fun t ht => (hh t ht).2.2)
  have hs := square_get (x:=labels c l.length (gatherP c l) q)
    (Nat.and_le_left.trans_lt (low_lt _)) hi hj ha hb
  induction T with
  | nil => contradiction
  | cons r T ih =>
    rw [paired]
    rcases List.mem_cons.mp hq with rfl|ht
    · exact hs.left _
    exact (ih ht).right _

lemma project_get (hc : c.Sound n) (hn : ¬Has n) (hz : c.Seen n z.s z.w i j)
    (hs : z.select = true) (hl : z.w.length = 5 ∨ z.w.length = 6) :
    hit (projectPairs c z) (c.slot (c.trace i z.first) (c.trace j z.first)) := by
  obtain ⟨v,hv⟩ := alignment hc hn hz
  have hh : z.w.length ≤ 6 := by omega
  have hp := Seq.pass_holds (Seq.accurate hl) hs hh (fun t ht => (hv _ ht).1)
  have ht : small z.tests := fun _ h => survey_le (Seq.left_le hh) (Seq.right_le hh) h
  rw [projectPairs,← tests_length]
  exact paired_get hc.toOK (hc.trace_lt hz.bounds.1 _) (hc.trace_lt hz.bounds.2.1 _)
    ht (by rw [tests_length];omega) hp hv

end Polygonal456.Lamps
end

section
/-! The two symmetries on labellings of a route.
Reflection conjugates each move. Reversal changes the base point. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire Chart

def reflM (m : M) : M := ⟨J m.a,opposite (J m.b),opposite (J m.c)⟩
def backM (m : M) : M := ⟨K m.a,opposite (K m.b),K m.c⟩

def symmetric (c : Circuit) (u : Net) :=
  Net.test c.width u && (List.range c.g.κ).all fun i =>
    let j := Net.map u i
    let k := Net.map c.k i
    (decide (j < c.g.κ) && (Net.map u j == i) && (Net.map c.k k == i)) &&
    (eqM (c.g.model.M j) (reflM (c.g.model.M i)) &&
     eqM (c.g.model.M k) (backM (c.g.model.M i))) &&
    moves fun a => c.next j (conjugate a) == Net.map u (c.next i a)

structure Sym (c : Circuit) (u : Net) : Prop where
  test : Net.test c.width u = true
  lt : ∀ i, i < c.g.κ → Net.map u i < c.g.κ
  doubleJ : ∀ i, i < c.g.κ → Net.map u (Net.map u i) = i
  doubleK : ∀ i, i < c.g.κ → Net.map c.k (Net.map c.k i) = i
  Jmat : ∀ i, i < c.g.κ → c.g.model.M (Net.map u i) = reflM (c.g.model.M i)
  Kmat : ∀ i, i < c.g.κ → c.g.model.M (Net.map c.k i) = backM (c.g.model.M i)
  nextJ : ∀ i, i < c.g.κ → ∀ a, c.next (Net.map u i) (conjugate a) = Net.map u (c.next i a)

variable {c : Circuit} {u : Net} {l r : List Move} {i j n : ℕ} {v w : V}
  {z : Chart.Seq} {a : Move} {s : State}

lemma sym (h : c.symmetric u = true) : c.Sym u := by
  simp only [symmetric,Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq,
    beq_iff_eq,moves_iff] at h
  exact ⟨h.1,fun i hi => (h.2 i hi).1.1.1.1,fun i hi => (h.2 i hi).1.1.1.2,
    fun i hi => (h.2 i hi).1.1.2,fun i hi => eqM_ok (h.2 i hi).1.2.1,
    fun i hi => eqM_ok (h.2 i hi).1.2.2,fun i hi => (h.2 i hi).2⟩

lemma J_act (m : M) (v : V) : (reflM m).act (J v) = J (m.act v) := by
  simp only [reflM,opposite,M.act,J,V.dot,V.mk.injEq]
  constructor
  · ring
  constructor <;> ring
lemma K_act (m : M) (v : V) : (backM m).act (K v) = K (m.act v) := by
  simp only [backM,opposite,M.act,K,V.dot,V.mk.injEq]
  constructor
  · ring
  constructor <;> ring

lemma Sym.touchJ (hu : c.Sym u) (hi : i < c.g.κ) (ht : c.g.model.Touch v i) :
    c.g.model.Touch (J v) (Net.map u i) := by
  rw [Scheme.Touch,hu.Jmat _ hi,J_act]
  simpa only [Scheme.Touch,divisible,J,dvd_neg] using ht

lemma Sym.touchK (hu : c.Sym u) (hi : i < c.g.κ) (ht : c.g.model.Touch v i) :
    c.g.model.Touch (K v) (Net.map c.k i) := by
  rw [Scheme.Touch,hu.Kmat _ hi,K_act]
  simpa only [Scheme.Touch,divisible,K,dvd_neg] using ht

lemma Seen.reflect (h : c.Seen n s l i j) (hu : c.Sym u) :
    c.Seen n (Sky.swap s) (l.map conjugate) (Net.map u i) (Net.map u j) := by
  obtain ⟨v,hv,hs,hi⟩ := h
  refine ⟨J v,walkJ hv,stateJ hs,hu.lt _ hi.il,hu.lt _ hi.jl,?_,
    hu.touchJ hi.il hi.it,hu.touchJ hi.jl hi.jt⟩
  intro he
  exact hi.diff (by rw [← hu.doubleJ _ hi.il,he,hu.doubleJ _ hi.jl])

lemma Seen.reverse (h : c.Seen n s l i j) (hc : c.Sound n) (hu : c.Sym u) :
    c.Seen n (Sky.swap (arrival s l)) l.reverse
      (Net.map c.k (c.trace i l)) (Net.map c.k (c.trace j l)) := by
  obtain ⟨v,hv,hs,hi⟩ := h
  obtain ⟨w,hw⟩ := line_of hv
  obtain ⟨hs',hi'⟩ := along hc hw hs hi
  refine ⟨K w,hw.back,stateK hs',hc.pull _ hi'.il,hc.pull _ hi'.jl,?_,
    hu.touchK hi'.il hi'.it,hu.touchK hi'.jl hi'.jt⟩
  intro he
  exact hi'.diff (by rw [← hu.doubleK _ hi'.il,he,hu.doubleK _ hi'.jl])

lemma trace_append (c : Circuit) (i : ℕ) (l r : List Move) :
    c.trace i (l++r) = c.trace (c.trace i l) r := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => rw [List.cons_append,trace,trace,ih]

lemma Sym.traceJ (hu : c.Sym u) (hc : c.OK) (hi : i < c.g.κ) (l : List Move) :
    c.trace (Net.map u i) (l.map conjugate) = Net.map u (c.trace i l) := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,trace,trace,hu.nextJ _ hi,ih (hc.goes _ hi _)]

lemma OK.traceK (hc : c.OK) (hi : i < c.g.κ) (l : List Move) :
    c.trace (Net.map c.k (c.trace i l)) l.reverse = Net.map c.k i := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,trace,trace_end,ih (hc.goes _ hi _),
      ← hc.fwd _ (hc.pull _ (hc.goes _ hi a)) a,hc.bwd _ hi]

def midLabel (c : Circuit) (z : Chart.Seq) (i : ℕ) := c.trace i z.first

lemma Sym.reflect_mid (hu : c.Sym u) (hc : c.OK) (hi : i < c.g.κ) (z : Chart.Seq) :
    c.midLabel z.reflected (Net.map u i) = Net.map u (c.midLabel z i) := by
  simp only [midLabel,Seq.reflected,Seq.first,List.length_map,← List.map_take,hu.traceJ hc hi]

lemma OK.reverse_mid (hc : c.OK) (hi : i < c.g.κ) (z : Chart.Seq) :
    c.midLabel z.reversed (Net.map c.k (c.trace i z.w)) =
      Net.map c.k (c.trace i (z.w.take (z.w.length-z.w.length/2))) := by
  rw [midLabel,Seq.first,Seq.reversed]
  dsimp only
  rw [List.length_reverse,List.take_reverse]
  let d := z.w.length-z.w.length/2
  have hh := (trace_append c i (z.w.take d) (z.w.drop d)).symm
  rw [List.take_append_drop] at hh
  rw [← hh,hc.traceK (hc.trace_lt hi _)]

end Polygonal456.PlaneTest.Circuit
end

section
/-! For odd spacing, the intermediate locations in a scatter are
distinct, so the scatter has exactly the prescribed set of bits. -/

namespace Polygonal456.Wire
open Radix

variable {i j k d n m x b : ℕ}

lemma place_m (hn : 0 < n) (i k : ℕ) : place n k i ≡ n*i [MOD 2^k] := by
  have h : i % 2^k ≡ i [MOD 2^k] := Nat.mod_mod .. 
  have he := (Nat.ModEq.refl i).add (h.mul_left (n-1))
  have hu : i + (n-1)*i = n*i := by
    rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left i hn)]
  rw [hu] at he;exact he

lemma place_inj (hn : Odd n) (e : place n k i = place n k j) : i = j := by
  have hp := show 0 < n by obtain ⟨a,ha⟩ := hn;omega
  have hd : (2^k).gcd n = 1 := ((Nat.coprime_two_right.mpr hn).pow_right k).symm
  have hm : i ≡ j [MOD 2^k] := Nat.ModEq.cancel_left_of_coprime hd
    ((place_m hp i k).symm.trans (e.symm ▸ place_m hp j k))
  change i % 2^k = j % 2^k at hm
  rw [place,place,hm] at e
  omega

lemma flag_out (h : hit (flag 1 m k b) i) (hb : b < 2) : i/2^k % 2 = b := by
  simp only [flag,one_mul] at h
  obtain ⟨t,_,a,ha,rfl⟩ := copies_from h (Nat.succ_pos _)
  obtain ⟨hl,hh⟩ := left_iff.mp ha
  have ha' := low_iff.mp hh
  rw [mul_assoc, Nat.mul_add_div (Nat.two_pow_pos _),Nat.mul_add_mod]
  have hr : a/2^k = b := (Nat.div_mod_unique (Nat.two_pow_pos _)).mpr
    (show (a-2^k*b)+2^k*b=a ∧ a-2^k*b<2^k from ⟨by omega,ha'⟩) |>.1
  rw [hr,Nat.mod_eq_of_lt hb]

lemma spread_out (hn : Odd n) (h : hit (spread 1 m n k x) i) :
    ∃ j, hit x j ∧ i = place n k j := by
  induction k generalizing i x with
  | zero => exact ⟨i,h,by simp [place,Nat.mod_one]⟩
  | succ k ih =>
    have rule {u b} (hb : b < 2)
        (ha : hit (spread 1 m n k x &&& spread 1 m n k (flag 1 m k b)) u) :
        ∃ j, hit x j ∧ u + (n-1)*2^k*b = place n (k+1) j := by
      obtain ⟨hu,hv⟩ := and_iff.mp ha
      obtain ⟨j,hj,rfl⟩ := ih hu
      obtain ⟨l,hl,he⟩ := ih hv
      obtain rfl := place_inj hn he
      exact ⟨_,hj,by rw [pos_split,flag_out hl hb]⟩
    rw [spread] at h
    rcases or_iff.mp h with h|h
    · simpa using rule (by decide : 0 < 2) h
    rw [one_mul] at h
    obtain ⟨hl,hh⟩ := left_iff.mp h
    obtain ⟨j,hj,he⟩ := rule (by decide : 1 < 2) hh
    exact ⟨j,hj,by rw [← he,mul_one,Nat.sub_add_cancel hl]⟩

lemma spacing_out (hn : Odd n) (hx : x < 2^m) (h : hit (up 1 m n x) i) :
    ∃ j < m, hit x j ∧ i = n*j := by
  obtain ⟨j,hj,he⟩ := spread_out hn h
  exact ⟨j,hj.lt hx,hj,he.trans (place_final (hj.lt hx) (show 0 < n by obtain ⟨a,ha⟩ := hn;omega))⟩

lemma spacing_eq (hn : Odd n) (hx : x < 2^m) :
    (up 1 m n x:ℤ) = val n m (selected x) := by
  have hp := show 0 < n by obtain ⟨a,ha⟩ := hn;omega
  apply digit_ext hp
  · intro i _
    apply binary hp
    unfold selected;split <;> simp
  · by_cases h : up 1 m n x = 0
    · rw [h];positivity
    obtain ⟨j,hj,_,he⟩ := spacing_out hn hx (show hit _ _ from Nat.testBit_log2 h)
    have hl : (up 1 m n x).log2 < n*m := he.trans_lt (Nat.mul_lt_mul_of_pos_left hj hp)
    exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hl)
  · intro i hi j hj
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      obtain ⟨r,_,hr,he⟩ := spacing_out hn hx h
      have hh := congrArg (· % n) he
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hj,Nat.mul_mod_right] at hh
      rw [hh,add_zero] at he
      obtain rfl := Nat.eq_of_mul_eq_mul_left hp he
      unfold hit at hr;rw [selected,hh,ite_eq_left hr];rfl
    intro h
    unfold selected at h
    split at h
    · rename_i hb
      have : j = 0 := by
        have ht := hit.lt (show hit (1:ℤ).toNat j from h) (d:=1) (by decide)
        omega
      subst j
      have hh : hit x (1*i+0) := by simpa only [one_mul,add_zero,hit] using hb
      simpa only [hit,one_mul,add_zero] using hh.up hi (by decide) hp
    · exact (show ¬hit 0 j by simp [hit]) h |>.elim

def fill (n m x : ℕ) :=
  let z := up 1 m n x
  Nat.sub (Nat.shiftLeft z n) z

lemma fill_eq (hn : Odd n) (hx : x < 2^m) :
    (fill n m x:ℤ) = val n m (fun i => (low n:ℤ)*selected x i) := by
  change (↑((up 1 m n x <<< n)-up 1 m n x) : ℤ) = _
  rw [Nat.shiftLeft_eq,← Nat.mul_sub_one,mul_comm,Nat.cast_mul,spacing_eq hn hx,
    low,Nat.one_shiftLeft,Radix.mul]


lemma fill_bit (hn : Odd n) (hx : x < 2^m) (hi : i < m) (hj : j < n) :
    (fill n m x).testBit (n*i+j) = x.testBit i := by
  have hf : good n m (fun k => (low n:ℤ)*selected x k) := by
    intro k _
    have hl : (low n:ℤ) < 2^n := by exact_mod_cast low_lt n
    simp only [selected];split <;> simp [hl]
  have he := Radix.bit hf hi hj
  rw [← fill_eq hn hx,Int.toNat_natCast] at he
  rw [he,selected]
  cases x.testBit i
  · simp
  · rw [ite_eq_left rfl,mul_one,Int.toNat_natCast];exact low_iff.mpr hj

lemma fill_small (hn : Odd n) (hx : x < 2^m) : fill n m x < 2^(n*m) := by
  rw [← Int.ofNat_lt,fill_eq hn hx]
  push_cast
  apply (bounds (d:=n) (n:=m) (f:=fun k => (low n:ℤ)*selected x k) _).2
  intro k _
  have hl : (low n:ℤ) < 2^n := by exact_mod_cast low_lt n
  simp only [selected];split <;> simp [hl]

end Polygonal456.Wire
end

section
/-! A switching network on large blocks, using a sparse expansion
to form the block masks. -/

namespace Polygonal456.Wire

variable {n m u x t w j i : ℕ} {l : Net}

lemma fill_lift (hu : Odd u) (hx : x < 2^n) : fill u n x = lift u n 1 x := by
  have hp : 0 < u := by obtain ⟨a,ha⟩ := hu;omega
  have hh (i j : ℕ) (hi : i < n) (hj : j < u) :
      hit (fill u n x) (u*i+j) ↔ hit (lift u n 1 x) (u*i+j) := by
    have he := lift_iff hx (show 0 < 1 by decide) hi hj
    simp only [pos,mul_zero,zero_add] at he
    rw [he,hit,fill_bit hu hx hi hj];rfl
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have hi : k/u < n := (Nat.div_lt_iff_lt_mul hp).mpr (by
      rw [mul_comm];exact (show hit _ _ from h).lt (fill_small hu hx))
    have := hh (k/u) (k % u) hi (Nat.mod_lt _ hp)
    rw [Nat.div_add_mod] at this
    exact this.mp h
  · intro h
    obtain ⟨a,i,j,ha,hi,hj,hx',rfl⟩ := lift_out h (by decide) hx
    simp only [pos,show a = 0 by omega,mul_zero,zero_add] at h ⊢
    exact (hh i j hi hj).mpr h

def Net.wide (u n x : ℕ) : Net → ℕ
  | [] => x
  | s::l =>
    let z := wide u n x l
    let d := Nat.mul u s.d
    let y := Nat.land (Nat.xor z (Nat.shiftRight z d)) (fill u n s.m)
    Nat.xor (Nat.xor z y) (Nat.shiftLeft y d)

lemma Net.wide_eq (hu : Odd u) (ht : test n l = true) (x : ℕ) :
    wide u n x l = run u n 1 x l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [test,List.all_cons,Bool.and_eq_true] at ht
    rw [wide,ih ht.2,fill_lift hu (upper (a.lt ht.1))]
    rfl

lemma Net.wide_get (hu : Odd u) (ht : test n l = true) (hi : i < n) (hj : j < u) (x : ℕ) :
    (wide u n x l).testBit (u*i+j) = x.testBit (u*map l i+j) := by
  rw [wide_eq hu ht]
  simpa only [pos,mul_zero,zero_add] using get ht (show 0 < 1 by decide) hi hj x

end Polygonal456.Wire
end

section
/-! The two permutations of the ternary words for each length.
Check them once, independently of the prime and the block size. -/

namespace Polygonal456.Chart
open Grid Route Move State PlaneTest Wire Sky

def reflect5 : Net := [⟨1,0x1411151511410404411414450411411151410111151414550551511411151⟩,⟨2,0x1311111301331333313113032211311111313333111322303011321311111⟩,⟨4,0xc0d000f040f030f0a01090f090d080d0f0b010d0d0702070507060f090f⟩,⟨8,0xfa00c600c500f800f100f90010001f00f9009f00ff001a009d00ff0063⟩,⟨16,0x70000fc7900000a760000ef1f0000ffff0000ffff0000e79e0000ffff⟩,⟨32,0x7ffff00000000060f3a400000000007893a4000000000f876fdff⟩,⟨64,0x7ffffffffffff0000000000000000ffff3a40f9f6c7bf⟩,⟨128,0xc5bf06093840f87638400180c7bf⟩,⟨64,0x2000000000000000000f87638400180c7bf⟩,⟨32,0x2aa0000000000180c5bf000000000789c7bf00000000f876fd61⟩,⟨16,0x70000f9f6000060930000c5bf0000ffff0000fdff000018ff0000639e⟩,⟨8,0x200e900ef0009009200460038003f00960076001a00e700a500ff0061⟩,⟨4,0x105080d08070f06020c0c0b0805000507020805000a0f0c080a0e080907⟩,⟨2,0x200000031223222012000202300200000012222000133312100330200000⟩,⟨1,0x1001151044145004141001105141001151140101151144145151111001151⟩]
def reverse5 : Net := [⟨1,0x1555555555555555555555555555555555555555555555555555555555555⟩,⟨2,0x1333333333333333333333333333333333333333133333333333333333333⟩,⟨4,0xb0f0f0f0f0f0d0f0f0b0b0f0f0b0f0f0f0f0f0d0d0f0f0b0f0f0b0f0f0f⟩,⟨8,0xff001e00f90079008200fd00bc00e300f2008400f9008600c200fc000e⟩,⟨16,0x70000fdee00009ffb000050f90000cdef00009a680000d5de000073bb⟩,⟨32,0x7ffff00000000a8b796bf00000000b6f0bff700000000fefb8f63⟩,⟨64,0x7ffffffffffff0000000000000000669b767f673dffbd⟩,⟨128,0x71d2d08b64e20dbf2c4abd1786d72⟩,⟨64,0x5ce1ce145a67300000000000000004f9d5f8c47aaa513⟩,⟨32,0x6fc5d00000000c081530f0000000060a6f45500000000f9d78ac1⟩,⟨16,0x50000ad4a0000d47a0000089b0000864e0000d06a0000847e00007aab⟩,⟨8,0xff001e00f10079008000fd00b400e300f0008400f1008600c000fc000e⟩,⟨4,0xb0f0f0f0f0f0d0f0f0b0b0f0f0b0f0f0f0f0f0d0d0f0f0b0f0f0b0f0f0f⟩,⟨2,0x1333333333333333333333333333333333333333133333333333333333333⟩,⟨1,0x1555555555555555555555555555555555555555555555555555555555555⟩]
def reflect6 : Net := [⟨1,0x4411410404444554404415454404411414450411411151511410404411410551510110450511410404411410404444554404511410450445450404444554404511410551414554450414554404415454404411410404444554404⟩,⟨2,0x22233321222332322222322201222233333232233331333333323333323321233321113131301221222233321222332322222333323313333331333332322222323113111313002133302322222311113022233321222332322222⟩,⟨4,0xf0f0d0d0b0104080a040b0b07050f0300030f030f0b0f0f05040b0306090b0c030b09090b0f050b0b090d06060f070a000a0b01040f07070e0f0f0b0b07070b0f0d0602080b070f0f0f0d0f05040f0f010f0b000b0b0a02050d0e⟩,⟨8,0x100ff004f00e400fe000000df000b00e300ff000300ff00b800f100de004300f7003100fe00bd004a0027000900ff00f5004a00be004800ff00bf0047005f007800e8004f008f00cf004000f400cf00f900ff009400ce00ff0039⟩,⟨16,0x1ff0000dfff0000fffb0000ffff00005b68000001fc0000feb70000210c0000fff7000034f4000000f5000009ff0000fe450000b74f0000ff4f0000ffff0000f8c70000af740000cffb000000b0000010b0000094990000ffb9⟩,⟨32,0xfff4fffb00000000ffffa49f000000005bfcffff000000005b0c00b0000000005b0a00f000000000ffffffff000000005bffffff00000000ffff00b00000000017b83004000000001788b04400000000ef7f4fbb⟩,⟨64,0x1ffffff0000000000000000ff0fffffffffffff00000000000000005b0c0000a5ffffff0000000000000000fffffffffffdffff0000000000000000ffff00b0ffffffff000000000000000017b8ff4ff877cffb⟩,⟨128,0x1ffffffffffffffffffffff000000000000000000000000000000005b0c00b0a5ffffffffffffffffffffff00000000000000000000000000000000ffff00b0ffffffffffffffffffffffff⟩,⟨256,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,⟨512,0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,⟨256,0xff4f01ffffffffffffffffffffffffffffffffffffffffffffffffffffff⟩,⟨128,0x1fdffff000400b00002000000000000000000000000000000000000a4f300005bffffff00f00000000000000000000000000000000000000000000017b80000f877cffbf8c7b0f407b87f0f⟩,⟨64,0x1fdffff0000000000000000fffbff4ffffdffff0000000000000000a46300005bffffff0000000000000000ffffffffffffffff00000000000000000000000010000000000000000000000007384f0bf84780f0⟩,⟨32,0xfef5ff0f000000006efecb7b00000000a44748b000000000a4f0000000000000a40b000400000000ffffffff00000000a5ff0600000000005703000000000000e84780f000000000f8c7b0f400000000ef394f2b⟩,⟨16,0x1000000f7fb0000ff0f0000000c000034b6000000470000ffcc000008f30000006000005b64000001b4000021000000fff40000f9ff0000ffff0000ffff0000bf740000f9d600007fbf000000b0000000b000006bb000003990⟩,⟨8,0x100ff00460065006b000100fa00c100bc00c2000800ef000700be0043000400ef008400ff0010000f00ea002100ff0084000f00c1000700fe0028004e0052008f00bf000d00190058000700b70079003b0094007b004b00ff0029⟩,⟨4,0xb0e0c080e0d04060e000b0b080403050c0d0b0c0c0e080b0e040f05080f0e000b0a0f0f0b0d020d0e05030e0e0b060e040e0f0e000b0804030d090d0f09090f0d0b040c040f090f0b0b030b0100030b05010c0e050504060e0d0a⟩,⟨2,0x311303000310100000123331322313310302311313111312320311301303000313312103031003000311303000310100000312320331311112111310100000020332333011222000120100000013331200311303000310100000⟩,⟨1,0x4141005004044144404140101151144141105141001151044145004141005004045445105044145004141005004044144404044145040045445004044144404044145151144141105144144404145444404141005004044144404⟩]
def reverse6 : Net := [⟨1,0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555⟩,⟨2,0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333⟩,⟨4,0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f⟩,⟨8,0x100cc00dd00c9000900a500d500de00af00cb0080007400bf00ed00bd008b00dc00c9001b003b000200be00af00cb00aa00a300ff00c80099008b008000db001b002a0021009000bd00ef00ab0041001200c800dd0089000000a5⟩,⟨16,0x1ff0000f5dd0000afdf00004fd90000f9fd0000f9b5000027df00008dff00008edb0000cb85000012db0000edaf00009c1e000012f70000e1ee0000fddd0000dddd0000acfa0000bcda0000ebe700005eea00008fbf0000cdd8⟩,⟨32,0xfeebdeaf0000000052cc3db100000000fcab070700000000509c0ec7000000001cbb3b13000000009eeff2450000000061dc87b300000000f1380e51000000003cdba873000000003da8576400000000e71e0ec2⟩,⟨64,0x1ffffff0000000000000000efc9eaa7dfa7d2fd0000000000000000f9ef45a8dd73577b0000000000000000ffcfd9fc81da880300000000000000003be7bbf6c964b2c500000000000000009f7efaa44d14c89c⟩,⟨128,0x1ffffffffffffffffffffff00000000000000000000000000000000d0afff7a51e3ff1397778aff90d9ffff00000000000000000000000000000000b953addff4cf7db32ca3c84aeeaa2f1e⟩,⟨256,0x1ffccde81a6a73e3b71f1ff7bff994f6f87fe347efaf5af59dec16d⟩,⟨512,0x1947b6dff7979c7fd9fce2befd276ffbe7bbdcbbfb7de74e6a57fda⟩,⟨256,0x386018dea81154467225f5b09b4c02e0f95c43e7b929819d967a2ed74e0174d⟩,⟨128,0x17121a65e3b8480fb22489d0000000000000000000000000000000062f6502b1cf4311a66dfd673ea48079b00000000000000000000000000000000e97507fa8676d3a9bf60e7348cf6ac5f⟩,⟨64,0x300cc30000000000000000dd1ab817901d27190000000000000000efa61cbdd45da3510000000000000000abd4d0dd396f7f51000000000000000005d4c375c55f12a60000000000000000b926d9d0044a68f9⟩,⟨32,0x8d2bf8bb00000000036f479600000000ab0c20230000000004b921c0000000003f696f62000000009f08f2320000000062eaa1960000000082582406000000003def8f75000000001b9f700600000000e4b924e4⟩,⟨16,0x890000d6ab0000aeab000039ab0000daaa0000dab1000026aa0000888a0000a98e0000b8f20000608e00009ed80000cc1e00006085000092c80000deab0000dcaa00008f8d0000cb8e0000bac0000079cc0000a898000099ae⟩,⟨8,0x1009c00d800990009008200d000dd00ab00b90085005400ee009e00ca00a900dc00990069006b002500ef00aa00b900af00a200fe009d00c900ab008100f90069002f002300c400ca00ba00ab00100061009d00d8008900010082⟩,⟨4,0xd0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d0d⟩,⟨2,0x22222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222222⟩,⟨1,0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555⟩]

def reflectNet (h : ℕ) := if h = 5 then reflect5 else reflect6
def reverseNet (h : ℕ) := if h = 5 then reverse5 else reverse6
def hitRep (z : Seq) := z.select || z.reflected.select
def needs (z : Seq) := hitRep z || hitRep z.reversed

lemma arrival_rev (s : State) (l : List Move) :
    arrival (Sky.swap (arrival s l)) l.reverse = Sky.swap s := by
  have last (u : State) (w : List Move) (b : Move) :
      arrival u (w++[b]) = advance (arrival u w) b := by
    induction w generalizing u with
    | nil => rfl
    | cons a w ih => rw [List.cons_append,arrival,arrival,ih]
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    rw [List.reverse_cons,last,arrival,ih]
    cases s <;> cases a <;> rfl

lemma arrival_swap (s : State) (l : List Move) :
    arrival (Sky.swap s) (l.map conjugate) = Sky.swap (arrival s l) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih =>
    have he : advance (Sky.swap s) (conjugate a) = Sky.swap (advance s a) := by
      cases s <;> cases a <;> rfl
    rw [List.map_cons,arrival,he,arrival,ih]

lemma reflect_twice (z : Seq) : z.reflected.reflected = z := by
  have hi : conjugate ∘ conjugate = id := by funext a;cases a <;> rfl
  simp only [Seq.reflected,Sky.swap_swap,List.map_map,hi,List.map_id]

lemma reverse_twice (z : Seq) : z.reversed.reversed = z := by
  simp only [Seq.reversed,arrival_rev,Sky.swap_swap,List.reverse_reverse]

lemma commute_seq (z : Seq) : z.reflected.reversed = z.reversed.reflected := by
  simp only [Seq.reversed,Seq.reflected,arrival_swap,List.map_reverse]

lemma choose_iff (z : Seq) : z.select = true ↔ z.key ≤ z.reflected.key ∧
    z.key ≤ z.reversed.key ∧ z.key ≤ z.reversed.reflected.key := by
  simp [Seq.select,Seq.less]

lemma orbit (z : Seq) : needs z = true := by
  simp only [needs,hitRep,Bool.or_eq_true,choose_iff,commute_seq,reflect_twice,reverse_twice]
  omega

def ordered (h : ℕ) (w : List Move) :=
  (Net.quick (3^h) (reflectNet h) (number w) == number (w.map conjugate)) &&
    (Net.quick (3^h) (reverseNet h) (number w) == number w.reverse)
def validate (h : ℕ) : ℕ → List Move → Bool
  | 0,l => ordered h l
  | n+1,l => moves fun a => validate h n (a::l)
def configured (h : ℕ) :=
  Net.test (3^h) (reflectNet h) && Net.test (3^h) (reverseNet h) && validate h h []

variable {h : ℕ} {l w : List Move} {z : Seq}

lemma valid_perm {n} (hv : validate h n l = true) (hw : w.length = n) :
    ordered h (w.reverse++l) = true := by
  induction w generalizing n l with
  | nil => rw [← hw,List.length_nil,validate] at hv;exact hv
  | cons a w ih =>
    rw [← hw,List.length_cons,validate] at hv
    simpa using ih (moves_ok hv a) rfl

lemma known (hv : configured h = true) (hw : w.length = h) :
    Net.map (reflectNet h) (number w) = number (w.map conjugate) ∧
    Net.map (reverseNet h) (number w) = number w.reverse ∧
    ∀ s, needs ⟨s,w⟩ = true := by
  have ht := valid_perm (Bool.and_eq_true_iff.mp hv).2
    (show w.reverse.length = h by rwa [List.length_reverse])
  rw [List.reverse_reverse,List.append_nil,ordered,Net.quick_eq,Net.quick_eq,Bool.and_eq_true,
    beq_iff_eq,beq_iff_eq] at ht
  exact ⟨ht.1,ht.2,fun _ => orbit _⟩

set_option maxRecDepth 65535 in
theorem conf5 : configured 5 = true := by decide +kernel

set_option maxRecDepth 65535 in
theorem conf6 : configured 6 = true := by decide +kernel

lemma configuration (hh : h = 5 ∨ h = 6) : configured h = true := by
  rcases hh with rfl|rfl
  · exact conf5
  exact conf6

end Polygonal456.Chart
end

section
/-! The blocks for representative routes, filled out by symmetry.
All pairs are still indexed by labels at the midpoint. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route Move State Sky Wire Chart

def selectedPairs (c : Circuit) (s : State) (w : List Move) :=
  let z := Chart.Seq.mk s w
  Lamps.projectPairs c z
def pages (c : Circuit) (s : State) : ℕ → List Move → ℕ
  | 0,l => c.selectedPairs s l
  | k+1,l => c.tack (3^k) fun a => c.pages s k (l++[a])
def sheets (c : Circuit) (h : ℕ) : Array := store fun s => c.pages s h []
def mirror (c : Circuit) (u : Net) (h : ℕ) (E : Array) :=
  store fun s => E s ||| Net.twice c.width (3^h) u
    (Net.wide c.cell (3^h) (E (Sky.swap s)) (reflectNet h))

def ending (c : Circuit) (t : State) : ℕ → Array
  | 0 => fun s => if sid s == sid t then low c.cell else 0
  | k+1 => store fun s => c.tack (3^k) fun a => c.ending t k (advance s a)

def otherEnd (c : Circuit) (h : ℕ) (E : Array) : Array :=
  let X := store fun s => Net.wide c.cell (3^h) (E (Sky.swap s)) (reverseNet h)
  store fun s => four fun t => X t &&& c.ending t h s

def At (c : Circuit) (E : Array) (s : State) (l : List Move) (i j : ℕ) :=
  hit (E s) (c.idx (number l) i j)
def Mid (c : Circuit) (E : Array) (z : Chart.Seq) (i j : ℕ) :=
  c.At E z.s z.w (c.midLabel z i) (c.midLabel z j)

variable {n i j h k : ℕ} {l r : List Move} {s t : State} {z : Chart.Seq}
  {c : Circuit} {u : Net} {E : Array}

lemma pages_get (hr : r.length = k) (hh : hit (c.selectedPairs s (l++r)) (c.slot i j)) :
    hit (c.pages s k l) (c.idx (number r) i j) := by
  induction r generalizing k l with
  | nil =>
    rw [← hr,List.length_nil,pages,number,idx_cell,mul_zero,zero_add]
    rwa [List.append_nil] at hh
  | cons a r ih =>
    rw [← hr,List.length_cons,pages,number]
    apply tack_get
    apply ih rfl
    simpa using hh

lemma sheets_get (hc : c.Sound n) (hn : ¬Has n) (hz : c.Seen n z.s z.w i j)
    (hs : z.select = true) (hl : z.w.length = h) (hd : h = 5 ∨ h = 6) :
    c.Mid (c.sheets h) z i j := by
  rw [Mid,At,sheets,store_eq]
  apply pages_get hl
  rw [List.nil_append,selectedPairs]
  change hit (Lamps.projectPairs c z) _
  exact Lamps.project_get hc hn hz hs (by omega)

lemma At.reflect (ht : c.At E (Sky.swap s) (l.map conjugate) (Net.map u i) (Net.map u j))
    (hu : c.Sym u) (ho : Odd c.cell) (hk : configured h = true)
    (hl : l.length = h) (hi : i < c.g.κ) (hj : j < c.g.κ) :
    c.At (c.mirror u h E) s l i j := by
  have hw : number l < 3^h := hl ▸ number_lt _
  have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).1).1
  rw [At,mirror,store_eq]
  apply hit.right
  rw [hit,idx,Net.pair hu.test hw (wi hi) (wi hj)]
  change hit (Net.wide _ _ _ _) (c.idx _ _ _)
  rw [hit,idx_cell,Net.wide_get ho hn hw (slot_lt (hu.lt _ hi) (hu.lt _ hj)),(known hk hl).1]
  rwa [At,idx_cell] at ht

lemma mirror_get (hc : c.Sound n) (hu : c.Sym u) (ho : Odd c.cell) (hn : ¬Has n)
    (hz : c.Seen n z.s z.w i j) (hs : hitRep z = true) (hl : z.w.length = h)
    (hd : h = 5 ∨ h = 6) : c.Mid (c.mirror u h (c.sheets h)) z i j := by
  rcases Bool.or_eq_true_iff.mp hs with hs|hs
  · rw [Mid,At,mirror,store_eq]
    exact hit.left (sheets_get hc hn hz hs hl hd) _
  have ht := sheets_get (z:=z.reflected) hc hn (hz.reflect hu) hs
    (by simpa [Seq.reflected]) hd
  rw [Mid,hu.reflect_mid hc.toOK hz.bounds.1,hu.reflect_mid hc.toOK hz.bounds.2.1] at ht
  exact At.reflect ht hu ho (configuration hd) hl
    (hc.trace_lt hz.bounds.1 _) (hc.trace_lt hz.bounds.2.1 _)

lemma ending_get (hi : i < c.g.κ) (hj : j < c.g.κ) (hl : l.length = h) :
    hit (c.ending (arrival s l) h s) (c.idx (number l) i j) := by
  induction l generalizing h s with
  | nil =>
    rw [← hl,List.length_nil,arrival,ending,number,idx_cell,mul_zero,zero_add]
    simp only [beq_self_eq_true,ite_true]
    exact low_iff.mpr (slot_lt hi hj)
  | cons a l ih =>
    rw [← hl,List.length_cons,arrival,ending,store_eq,number]
    exact tack_get (ih rfl)

lemma At.other (ht : c.At E (Sky.swap (arrival s l)) l.reverse i j)
    (ho : Odd c.cell) (hk : configured h = true) (hl : l.length = h)
    (hi : i < c.g.κ) (hj : j < c.g.κ) :
    c.At (c.otherEnd h E) s l i j := by
  have hw : number l < 3^h := hl ▸ number_lt _
  have hn := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hk).1).2
  simp only [At,otherEnd,store_eq]
  apply four_get (s:=arrival s l)
  apply and_iff.mpr
  refine ⟨?_,ending_get hi hj hl⟩
  rw [hit,idx_cell,Net.wide_get ho hn hw (slot_lt hi hj),(known hk hl).2.1]
  rwa [At,idx_cell] at ht

end Polygonal456.PlaneTest.Circuit
end

section
/-! Moving the labels back along the word. On reversing an odd
length word the midpoint moves by one, giving just the small
permutation associated with the middle letter. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire Chart

def trit (c : Circuit) (h d : ℕ) (a : Move) :=
  let u := c.cell*3^(h-(d+1))
  rep (u*3) (3^d) (low u <<< (u*code a))

def pivot (c : Circuit) (h d x : ℕ) :=
  union fun a => c.rotate a (3^h) x &&& c.trit h d a

def combine (c : Circuit) (h : ℕ) (E : Array) : Array :=
  let B := c.otherEnd h E
  store fun s => E s ||| if h = 6 then c.reverse (3^h) (B s) else c.pivot h 2 (B s)

def spreadAll (c : Circuit) (u : Net) (h : ℕ) :=
  c.combine h (c.mirror u h (c.sheets h))

def previous (c : Circuit) (h d : ℕ) (E : Array) : Array :=
  store fun s => c.pivot h d (c.reverse (3^h) (E s))

def rewind (c : Circuit) (h : ℕ) : ℕ → Array → Array
  | 0,E => E
  | d+1,E => c.rewind h d (c.previous h d E)

variable {c : Circuit} {u : Net} {i j h d n x : ℕ} {l r : List Move}
  {s : State} {a : Move} {z : Chart.Seq} {E : Array}

lemma trit_at (hi : i < c.g.κ) (hj : j < c.g.κ) (hl : l.length = h) (hd : d < l.length) :
    hit (c.trit h d l[d]) (c.idx (number l) i j) := by
  let f := l.take d
  let g := l.drop (d+1)
  have he : f ++ l[d]::g = l := by
    unfold f g;rw [← List.drop_eq_getElem_cons hd,List.take_append_drop]
  have hf : number f < 3^d := by
    simpa only [f,List.length_take_of_le hd.le] using number_lt f
  have hg : g.length = h-(d+1) := by simp [g,hl]
  have hh := idx_lt hi hj (number_lt g)
  rw [trit,← hg]
  apply (((low_iff.mpr hh).shift (c.cell*3^g.length*code l[d])).rep _ hf).change
  have hu := congrArg number he
  rw [number_append,number,List.length_cons,pow_succ] at hu
  rw [← hu,idx_cell,idx_cell];ring

lemma pivot_at (hc : c.OK) (hi : i < c.g.κ) (hj : j < c.g.κ)
    (hl : l.length = h) (hd : d < l.length)
    (hx : hit x (c.idx (number l) (Net.map (c.r l[d]) i) (Net.map (c.r l[d]) j))) :
    hit (c.pivot h d x) (c.idx (number l) i j) := by
  have hw : number l < 3^h := hl ▸ number_lt _
  apply in_union (a:=l[d])
  apply and_iff.mpr
  refine ⟨?_,trit_at hi hj hl hd⟩
  rwa [hit,hc.rotate hw hi hj]

lemma Sym.switch (hu : c.Sym u) (hc : c.OK) (hi : i < c.g.κ) (a : Move) :
    Net.map c.k (c.next i a) = Net.map (c.r a) i := by
  rw [← hc.fwd _ hi,hu.doubleK _ (hc.rot _ hi _)]

lemma At.rebase (hc : c.OK) (hi : i < c.g.κ) (hj : j < c.g.κ)
    (hl : l.length = h) (hd : d < l.length)
    (he : c.At E s l (c.next i l[d]) (c.next j l[d])) :
    c.At (c.previous h d E) s l i j := by
  rw [At,previous,store_eq]
  apply pivot_at hc hi hj hl hd
  have hw : number l < 3^h := hl ▸ number_lt _
  rw [hit,hc.reverse hw (hc.rot _ hi _) (hc.rot _ hj _),hc.fwd _ hi,hc.fwd _ hj]
  exact he

lemma Mid.back (hc : c.OK) (hi : i < c.g.κ) (hj : j < c.g.κ)
    (hu : c.Sym u) (ho : Odd c.cell) (hl : z.w.length = h) (hd : h = 5 ∨ h = 6)
    (hb : c.Mid E z.reversed (Net.map c.k (c.trace i z.w)) (Net.map c.k (c.trace j z.w))) :
    c.Mid (c.combine h E) z i j := by
  rw [Mid,hc.reverse_mid hi,hc.reverse_mid hj] at hb
  have hm := At.other (l:=z.w) (s:=z.s) hb ho (configuration hd) hl
    (hc.pull _ (hc.trace_lt hi _)) (hc.pull _ (hc.trace_lt hj _))
  have hw : number z.w < 3^h := hl ▸ number_lt _
  rw [Mid,At,combine,store_eq]
  apply hit.right
  split
  · rename_i hh
    rw [hit,midLabel,midLabel,hc.reverse hw (hc.trace_lt hi _) (hc.trace_lt hj _)]
    rw [show z.w.length-z.w.length/2 = z.w.length/2 by omega] at hm
    exact hm
  · rename_i hh
    have h5 : z.w.length = 5 := by omega
    have hk : 2 < z.w.length := by omega
    rw [show z.w.length-z.w.length/2 = 2+1 by omega,List.take_succ_eq_append_getElem hk,
      trace_end,trace_end,hu.switch hc (hc.trace_lt hi _),hu.switch hc (hc.trace_lt hj _)] at hm
    rw [midLabel,midLabel,Seq.first,show z.w.length/2=2 by omega]
    exact pivot_at hc (hc.trace_lt hi _) (hc.trace_lt hj _) hl hk hm

lemma middle_get (hc : c.Sound n) (hu : c.Sym u) (ho : Odd c.cell) (hn : ¬Has n)
    (hz : c.Seen n z.s z.w i j) (hl : z.w.length = h) (hd : h = 5 ∨ h = 6) :
    c.Mid (c.spreadAll u h) z i j := by
  have ht : needs z = true := (known (configuration hd) hl).2.2 z.s
  rcases Bool.or_eq_true_iff.mp ht with hs|hs
  · rw [Mid,At,spreadAll,combine,store_eq]
    exact (show hit _ _ from mirror_get hc hu ho hn hz hs hl hd).left _
  have hb := mirror_get (z:=z.reversed) hc hu ho hn (hz.reverse hc hu) hs
    (by simpa only [Seq.reversed,List.length_reverse] using hl) hd
  exact Mid.back hc.toOK hz.bounds.1 hz.bounds.2.1 hu ho hl hd hb

lemma rewind_get (hc : c.OK) (hi : i < c.g.κ) (hj : j < c.g.κ)
    (hl : l.length = h) (hd : d ≤ l.length)
    (he : c.At E s l (c.trace i (l.take d)) (c.trace j (l.take d))) :
    c.At (c.rewind h d E) s l i j := by
  induction d generalizing E with
  | zero => exact he
  | succ d ih =>
    rw [List.take_succ_eq_append_getElem hd,trace_end,trace_end] at he
    exact ih (by omega)
      (At.rebase hc (hc.trace_lt hi _) (hc.trace_lt hj _) hl hd he)

end Polygonal456.PlaneTest.Circuit
end

section
/-! All distinct ordered pairs at the source, followed by repeated
applications of the three pruning rules. -/

namespace Polygonal456.PlaneTest.Circuit
open Polygonal345 Plane Grid Route State Move Sky Wire Chart

def off (c : Circuit) := low c.cell ^^^ rep (c.width+1) c.width 1
def source (c : Circuit) (u : Net) (h : ℕ) : Array :=
  let B := c.rewind h (h/2) (c.spreadAll u h)
  store fun s => B s &&& rep c.cell (3^h) c.off

def remaining (c : Circuit) (u : Net) (h t : ℕ) := c.loop (h-1) (c.source u h) t

variable {c : Circuit} {u : Net} {n i j h : ℕ}

lemma off_get (hi : i < c.g.κ) (hj : j < c.g.κ) (hd : i ≠ j) : hit c.off (c.slot i j) := by
  have hp : 0 < c.width := Nat.succ_pos _
  have hn : ¬hit (rep (c.width+1) c.width 1) (c.slot i j) := by
    intro ha
    obtain ⟨t,ht,k,hk,he⟩ := copies_from ha hp
    have hz := hk.lt (d:=1) (by decide)
    rw [slot,add_mul,one_mul,show k=0 by omega,add_zero] at he
    have hm := congrArg (· % c.width) he
    rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt (wi hi),Nat.mod_eq_of_lt ht] at hm
    subst t
    exact hd (Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel he)).symm
  unfold hit at *
  rw [off,Nat.testBit_xor,low_iff.mpr (slot_lt hi hj),Bool.eq_false_iff.mpr hn];rfl

theorem all_source (hc : c.Sound n) (hu : c.Sym u) (ho : Odd c.cell)
    (hn : ¬Has n) (hd : h = 5 ∨ h = 6) : c.All n h (c.source u h) := by
  intro s l i j hl hz
  obtain ⟨hi,hj,he⟩ := hz.bounds
  have hm := middle_get (z:=⟨s,l⟩) hc hu ho hn hz hl hd
  simp only [Mid,midLabel,Seq.first,hl] at hm
  have hw : number l < 3^h := hl ▸ number_lt _
  simp only [source,store_eq]
  apply and_iff.mpr
  refine ⟨rewind_get hc.toOK hi hj hl (by omega) hm,?_⟩
  rw [idx_cell]
  exact (off_get hi hj he).rep _ hw

theorem all_remaining (hc : c.Sound n) (hu : c.Sym u) (ho : Odd c.cell)
    (hn : ¬Has n) (hd : h = 5 ∨ h = 6) (t : ℕ) : c.All n h (c.remaining u h t) := by
  rcases hd with rfl|rfl
  · exact check_loop (k:=4) hc (all_source hc hu ho hn (Or.inl rfl)) t
  · exact check_loop (k:=5) hc (all_source hc hu ho hn (Or.inr rfl)) t

end Polygonal456.PlaneTest.Circuit
end

section
namespace Polygonal456.Wheel.Close

def answers2 : List ℕ := [
  0x1007807709f4837f298c2a7034b03e01e3a22dc73c14923104280c10681b5045c169ccb097982be608b87c400641bb612c83090247261046b419e112618d23640db385d918cc27843dd01ef01ea4b805169f5f201c02fc44f0cb2022e08f8f9a93e8389e1e501081e6b02007c4c0860e931dfe02ac62a8a9802e6239401a01e210140c10741150a1a760ec41c60e93110008dcc66aaa4225431f845183b831de6700473978d01be129806385a1062236f09ba142910fc13789151c932f2602e41f8812803240b5c0da940a3c700e609e182361e8e01c054b14112744251c6f181d31fe224183df80a509bc04682f6a6fc07c89a4c0e30ada13964a2473a804b13be5050a09054340b05468113908b2e4435b47af85510c6839bc6ca80a01a8440dc169313326326880485935c22c05dd40c80921,
  0x485c83a223ec0e91017889402602c7833008db0d36012c0a508a809341e3c3e580921ee017b4a5101fe08e85fd03161c671f66873408781d319a2c9fcbcc81cc0ee87420290885d03d4330c09e8138000424e02460a5e12ae72ec9b38488001223ec997861f344044502360005050a51cc40105bb094635c804f079f0c981a0ce4316cb1f4e6124e880aa0338e1d500458c860228609921c929924761dc49942e9d1b2c213849b1ea005cc2d0806b8e670c3a3bb0c1d9f7d16a207d82d616d2025248949e80426091c003065894f31b26201053b865f422e5a8ceb6014f04fc0608b3c99ec12aa3ce032b8695189a329c7a404d50b8c11843e819c90b661941270836b24ec21282b58203114849f06c880cf0a4056405281a641ba2213459002c30d9c2e0c3e99220323e0ed820c877c27e0084417f0587028287788330093055823748861d9311d201c05348ca905402bc0e450e5b07f0328c1698b1e34ac438099483f4,
  0x511490f612bc2cc426103671d8c10208ec85a10c0e6cdc48a014115b005bc4b50e5b096616ec3b7808923a612b03de9b69165e76104518e2b01300d8c18483bb147c3dacb0a8beb01903a382f3020314ae2da07f001c646786cdc3bb880c09881f6d38795c81350161d0c706f44696b1c009c168023a20d8c85d10ce196aa8d43290232124210cc4e2853920387b38322a0630d806bd467b0aa507a605882a9805f09900bc4078075d26963bdc1fd138311be47e050a87580470221053703b212b445b473809b710423304a75814f0f701d9c990824109961a413090a6e23e625ad22408f703ac3808345855134400d2453f137e3e1a3274cec071e195006a8177808c0d2009c45bd81230d181054b4a033b0730011d3a80f9e15f8a564048935b04342a9c5fc9617179a251c59821e909d066c49b00cf90e441f7c45a802b2686232811500dd17be4b3511a982b0d7e03c921d07ed0c0c9090c4a8b7708740b3443196171b5837b8424a27e08ea943cc099dad,
  0x40ba8b003c4053852b5089e057254743b001a501b21bf866485c9172810b467f1f51204821b477f2dc90c72024c58603770ea42294427287560e639fcc0d84bf21682f4418c84ed37b8bdb84ab18c1105610c01140e5113a00d5e01f8ea817da09287bd84e821de00a45170a8e25841a1819032fc129016086ff84250bee211461008b5102427042748f7a16fa30b543392ae091009541bd0439281c017480d88fd11b2673802d8976184c166c29c910000041ee46a08042005c29c01122045197cca6c0828bbd30f82db8f42855c0f960af01c000690b100974605008e098e9ef005f87c105c2011881109bc04fc1b0c6e5963013b409cc19d9f7e373c03d40d3a17b122201c0a588bd10500ac4c8158daf101436dc92d04da0474e8e8d65a17927a65b1c3068c25156242cc5b50415064c4d087060c2d030e2cb004003e01c96610c1c38e85140a02c42c61555,
  0x13ed00d481db8648047246704fc9074121e0100dec832f028857044ea009506761dbca64843226b40230405878009767cbc1a5997014a63f0c988864e21f256f4aa781ea10ba83388a5023811ea68b8c4ca8582ab004b407080b102d857c448c889d202e607436e15fc1ab69a441268a4e1f9a4f7c44b8a211d4e313029f93fb0f6207a8ccf034f14d609844f001a644a419c05dc8fd508e836042090df130ce0c1418800de0ad4318478e8031057e31408ff82bf2276108c59d122a0bb625c48cf9e4017f06348289921d3aa20be84df844e32444598d48828d14cc2c8449702fa02243fd00e6040b11be32208b9008f131e2f8c012143b03ec0944b3482cf35f614c008702be09560c246d28237084c0344060005d046eb8fc2b88db1052028c471f817a,
  0x105563d70766039d13262d200c2869704c422c479c131d0cf24f987b28522295c058849300df361a290c5c501bf0bb018d45b40d5720245bd832709820280122845215210b3258646ff07a6290c0e882c6191b11ee1bbc388836f4110157064e934b02844f8047687b7189a22142e1081608d8095cc3f8a0e04ba20801a3809f25921c30251938b220211b01340459215462e43460adf2dd418e80bb052303f0303426c0c64030a19e8932981406b24a4896b01ac0f9e092c30c86111ff00fbc747880b295c10e883c26961162145852b014919a4153c0d709f11f82512c30188c7120c494803404e2011e20c41ad98180e24434436a896d115812f04418621468c3c4440a8c38018a3a085e8004d0310109c234948a1316107c16c8f122058226883783b0,
  0x42d381ac1868312455f832832120328496805701fe58c00f3035a089420c4c6c94d005440a344a00a251e5c4548bad84771688227c112975b28ea73746da097e0d98488078e08251244067016a9290036c17c820b8ff3141e93102d20cab041233b081b071920de0124ed50e94071a4e1c3a38d402d84511441607fb0e6a27f42f103a615c43a2c3490635083a84d810b052b19b61cd01bd03570ece10b8a050f4111f879e1c8b0cc617761a2c750037a049a36d019c8aa01d22236c1649ca913c248bc21602a3051c53b409f88c9069c49442fa08ba21ea31e404e06c623cc58cc48f837f29a632b046f86bc006826a41ee24e003d45fbc6a0039b2082b6b430d0b3f15740ea883883d620c47a0410414d214ac163c25c830f1b06036829790d416882d0c2040112062077ed75e03ba224c0940273016e007614d44a890812f7e2ca41c90e492d464bd04f582d2080a03e013a1bfd092c00881350f98,
  0x10874257c41c910a2b381e20e5212a10d0a26a415501ed276e46c41f589011454201828080cb19a825c45e3060b0b7009046b6034c2df2406c38f101b38f200d86d58241298a335072c02b50bf409884a8018d19f41dfc6eb09370486020859d84850a4413181d19b9c088c05009b00e6a177804582ea8cbc05a829981b78c92170a0a088bb90a307a40384da88cbc12ee2f4c64c800f055c3e3c0038bd01ab0355425a025a17f239c4697914b17580f287690c2106e248cc4350876063a1a88312826425961e5c21308742ac00cdc0f9843e090a586c453148e3c1a1a70a43056152c601482ca0a1e16b02554d090c8d11685ac80290da6177804d8146811803b84c8806293e628ec119c14d91f203ae12d000406d8272219983f4804b055e146044e004f20c22808e7d8b101aca0c6c29f160b,
  0x434f89401b4c29fcc4897940f245d8077292b41f6e3fbc20a0ec018301190182135c4f1023385ce87a60fc605c82e5883305362a847530356343e25c0496086f078411fc9c50c6815e404b4b508d7e0bb25cd44971da413e80930a908a460d0a02fd85b0b4d133e052044c0ca707e212dc71d026f15d811fc143808822bc0cac48b0bcd1a5e8cec148809a13721bec9d60ec3153415f82ab94970b14203ca9096cc2f5233dcbb68ce707f002ac57109862e580cad0b807d9241e36d45e4176710e603a4cb803e60ab015ec15982e52d7817b877d82ed11b00e4022b84cf005275fc1fb925b3338372c38d87591f301ab0bb5829834e00fc02558bb20182428c2ce30ee10100c3c1788ad6028a14d442d95e713801cec0080bb21890024808206e3403e11b443283de0cd414892f48d29534e3b48043084407f20cfcb3f1c4b1220450c6de8d530690078c30806ff066814c4d1d082f21344bac5f102450b4e17440be1714055620a010189e123e638245298fbc,
  0x111f815dc40f813341f61a3c183879307560090b06824d0fc413443ac17290fec08687cf1c060bf4116459800fb1336011c643829d3142449445914880dac063c85f879730d81078f3301a507ee4c500b280380f3e8210bfc9f930356205c0b291630b4e19fcbc6111f00e032a4b798da017f2161800d8b2f18143fb85b522ff1282033c7cc8639181e15f811f09201bb254e459a123310fa47b4cf300630cea3e4050903c901b6057cc4308be02c2a9981c688340ef003d857a19dc24b25dd10b5087105580b1cbcc8650146e5a70e4c02ce0cec0e6456a28301fd81f3838f029a0a9051a8306044f059040fc853088825c82afc174019125c20c182970e320e90275441385bd04c813ac1eb0ea2033e2a7cb4605b518f22078e6315eb2a341b7805a0df6318a54145fa8074059a336c23381be072e75487480bd50ab41c050cc095f137613dc5308e370b2a89488ac82c702320b2406f0204,
  0x4b59076506ba04a05f304f410da4ff832a02f10200561ca8d80581a9401e4d45830f17fa1cd4ee306b70e300c98c888cdb3694045115689630620354cc8a8f0d0a983e7035c00ef2d44334853401e61d6422b4d108e33161805741669438092e02787e00ff3125277987150a131a420f5423b918303102c1ca9988da0b1432740b3891b198e0b4c41515bc192c24e402e853b235e034cb089270021a59d86b5111322f029b071c0527110a1bd41cd11f119520a0c04b004a1be01adc86c883d32e6113c31e0cd9162c379c33182d319548bf014e0a76317c228c4640d83228800ec5210e7a15e415d0147928c059a38807da1d5924fa4d3c05f934a002a0d1c3da9ead2cd00d6018a172801d230e40dd04fe090218447aa134d3bfc3ff8ced0c9810904a70de01d8e06ac0dc4201002c037a2bcc70a8a2715de5ea03431ab6080e36f02550c2738243e2c57806300ee2343c3528dfb055461cc01b005121ce04a8251867d,
  0x4814910705a64b38122808a1d70469c95e077709f601f00b296570c4a039042d13c82d4c758c1a8872b0c041bcc00f82d33e1a10cc0f9922b146e177ca2b80dd1590430460fa0a22d4a07406c10be301e2291092b0000058a27102ed097d109c0dd80049db51bde12445b2128a214471b875e9b3323e21de413a907711761a9c35385711d48004c6a48918058c0e5c4a00229340a42086318b913cfa142446b068e21ec3cfd0fc1a551dde48a0678856704f294584cd81362dd620341e90f1c1b1c0cf535e0d35185210b037f00d608ce4828505933744fa034c2ff80fe1cca1f642fc88680c0a188c114812b45d4348c08995a202ec3370a4f8219038a185886281c512740b6c5ce090a15c859c037692ec2fa64b6c005024802ea29ec610a31c1a264a502908daa0a226cf89aa027f225c1244963092019740c694a98d6b07ac20c85a7a18712220fa443e107b16ca4c305a28431147695e03ed8017254407cc9898086]
set_option maxRecDepth 65535 in
theorem part2 : actC 2 answers2 0 = true := by decide +kernel
end Polygonal456.Wheel.Close
end

