import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
-/

/-!
# Certificates for a joint arrival score

A row with disjoint panels needs one proper divisor per position. A multiple of
three on either side is recognized directly, so only other divisors are stored.
For a row with an overlap we instead supply both factorizations up to the first
proper divisor. A possible match at a single position is handled by a case split.
The remaining zero digits in each panel refer to certified primes.
-/

namespace JointArrival

open Mathlib.Tactic.Primality

def Primes : List ℕ → Prop
  | [] => True
  | p :: ps => p.Prime ∧ Primes ps

theorem Primes.get {ps : List ℕ} (hp : Primes ps) {p : ℕ} (hm : p ∈ ps) : p.Prime := by
  induction ps with
  | nil => simp at hm
  | cons q qs ih =>
    rw [Primes] at hp
    rcases List.mem_cons.mp hm with rfl | h
    · exact hp.1
    · exact ih hp.2 h

def PrimeFactors : List (ℕ × ℕ) → Prop
  | [] => True
  | f :: fs => f.1.Prime ∧ PrimeFactors fs

theorem lucas (p a : ℕ) (fs : List (ℕ × ℕ)) (hf : PrimeFactors fs)
    (h : lucasCheck p a fs = true := by decide +kernel) : p.Prime := by
  refine prime_of_lucasCheck ?_ h
  clear h
  induction fs with
  | nil => simp
  | cons f fs ih =>
    intro g hg
    rw [PrimeFactors] at hf
    rcases List.mem_cons.mp hg with rfl | hm
    · exact hf.1
    · exact ih hf.2 g hm

theorem p2 : Nat.Prime 2 := Nat.prime_two

/-- Six bits for the common small divisors, with an escape for larger ones. -/
def digit (z : ℕ) : ℕ := if z % 64 = 63 then z / 64 % 1073741824 else z % 64

def tailCode (z : ℕ) : ℕ := if z % 64 = 63 then z / 68719476736 else z / 64

def proper (x d : ℕ) : Bool := decide (1 < d) && decide (d < x) && x % d == 0

theorem proper_sound {x d : ℕ} (h : proper x d = true) : ¬ x.Prime := by
  simp only [proper, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  intro hp
  have hd := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h.2)
  omega

def validate (ps : List ℕ) (x d : ℕ) : Bool :=
  if d = 0 then ps.contains x else proper x d

theorem validate_sound {ps : List ℕ} (hp : Primes ps) {x d : ℕ}
    (h : validate ps x d = true) : x.Prime ↔ d = 0 := by
  unfold validate at h
  split at h
  · exact iff_of_true (hp.get (List.contains_iff_mem.mp h)) (by assumption)
  · exact iff_of_false (proper_sound h) (by assumption)

def cells (x k : ℕ) : Finset ℕ := (Finset.range k).image (fun i => x - 2 * i)

def automatic (n y : ℕ) : Bool := proper y 3 || proper (n - y) 3

def cover (n x : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | t + 1, z =>
    let y := x - 2 * t
    if automatic n y then cover n x t z
    else
      let w := digit z
      proper (if w % 2 = 0 then y else n - y) (w / 2 * 2 + 1) &&
        cover n x t (tailCode z)

theorem cover_sound {n x k z : ℕ} (h : cover n x k z = true) :
    ∀ y ∈ cells x k, ¬ (y.Prime ∧ (n - y).Prime) := by
  induction k generalizing z with
  | zero => simp [cells]
  | succ t ih =>
    rw [cover] at h
    dsimp only at h
    intro y hy hboth
    rw [cells, Finset.range_add_one, Finset.image_insert, Finset.mem_insert] at hy
    rcases hy with rfl | hmem
    · split at h
      next ha =>
        rw [automatic, Bool.or_eq_true] at ha
        exact ha.elim (fun hl => proper_sound hl hboth.1) (fun hr => proper_sound hr hboth.2)
      next =>
        rw [Bool.and_eq_true] at h
        apply proper_sound h.1
        split
        · exact hboth.1
        · exact hboth.2
    · split at h
      · exact ih h y hmem hboth
      · rw [Bool.and_eq_true] at h
        exact ih h.2 y hmem hboth

def inspectPair (ps : List ℕ) (n x : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t + 1, z, w =>
    let y := x - 2 * t
    validate ps y (digit z) && validate ps (n - y) (digit w) &&
      inspectPair ps n x t (tailCode z) (tailCode w)

def count (f : Bool → Bool → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | t + 1, z, w =>
    count f t (tailCode z) (tailCode w) +
      if f (digit z == 0) (digit w == 0) then 1 else 0

def leftOnly (p q : Bool) : Bool := p && !q
def rightOnly (p q : Bool) : Bool := q && !p
def both (p q : Bool) : Bool := p && q

theorem count_sound {ps : List ℕ} (hp : Primes ps) {n x k z w : ℕ}
    (hx : 2 * k ≤ x) (h : inspectPair ps n x k z w = true)
    (f : Bool → Bool → Bool) (P : ℕ → Prop) [DecidablePred P]
    (hf : ∀ y, P y ↔ f (decide y.Prime) (decide (n - y).Prime) = true) :
    ((cells x k).filter P).card = count f k z w := by
  induction k generalizing z w with
  | zero => simp [cells, count]
  | succ t ih =>
    simp only [inspectPair, Bool.and_eq_true] at h
    have hp₁ := validate_sound hp h.1.1
    have hp₂ := validate_sound hp h.1.2
    have hnew : x - 2 * t ∉ (cells x t).filter P := by
      intro hm
      obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hm).1
      rw [Finset.mem_range] at hi
      omega
    have heq : P (x - 2 * t) ↔ f (digit z == 0) (digit w == 0) = true := by
      rw [hf]
      have e₁ : decide (x - 2 * t).Prime = (digit z == 0) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq, beq_iff_eq] using hp₁
      have e₂ : decide (n - (x - 2 * t)).Prime = (digit w == 0) := by
        apply Bool.eq_iff_iff.mpr
        simpa only [decide_eq_true_eq, beq_iff_eq] using hp₂
      rw [e₁, e₂]
    have ht : cells x (t + 1) = insert (x - 2 * t) (cells x t) := by
      rw [cells, Finset.range_add_one, Finset.image_insert, cells]
    rw [ht, Finset.filter_insert, count, ← ih (by omega) h.2]
    by_cases hy : P (x - 2 * t)
    · rw [ite_eq_left hy, ite_eq_left (heq.mp hy), Finset.card_insert_of_notMem hnew]
    · rw [ite_eq_right hy, ite_eq_right (mt heq.mpr hy), Nat.add_zero]


def scale : ℕ := 10000000000000000000000000

def rate (a b c : ℚ) : ℚ :=
  let l := a + b + c
  c * (c - 1) / (l * (l - 1)) + 2 * a * b * c / (l * (l - 1) * (l - 2))

/-- Check an upper bound without dividing. Small unions use totalized division. -/
def cap (a b c s : ℕ) : Bool :=
  let l := a + b + c
  if l < 3 then decide (c ≠ 2 ∨ scale ≤ s)
  else decide (scale * (c * (c - 1) * (l - 2) + 2 * a * b * c) ≤
    s * (l * (l - 1) * (l - 2)))

theorem cap_sound {a b c s : ℕ} (h : cap a b c s = true) :
    (scale : ℚ) * rate a b c ≤ (s : ℚ) := by
  by_cases hc : c = 0
  · simp [hc, rate]
  simp only [cap] at h
  split at h
  next hl =>
    rw [decide_eq_true_eq] at h
    have hc' : c = 1 ∨ (c = 2 ∧ a = 0 ∧ b = 0) := by omega
    rcases hc' with rfl | ⟨rfl, rfl, rfl⟩
    · have hab : a = 0 ∨ b = 0 := by omega
      rcases hab with rfl | rfl <;> simp [rate]
    · norm_num [rate]
      exact_mod_cast (h.resolve_left (by decide))
  next hl =>
    rw [decide_eq_true_eq] at h
    have hl' : (3 : ℚ) ≤ (a : ℚ) + b + c := by exact_mod_cast Nat.le_of_not_gt hl
    have h' := Nat.cast_le (α := ℚ) |>.mpr h
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ c by omega),
      Nat.cast_sub (show 2 ≤ a + b + c by omega), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ a + b + c by omega),
      Nat.cast_sub (show 2 ≤ a + b + c by omega)] at h'
    push_cast at h'
    let l : ℚ := (a : ℚ) + b + c
    have h0 : 0 < l := by unfold l; linarith
    have h1 : 0 < l - 1 := by unfold l; linarith
    have h2 : 0 < l - 2 := by unfold l; linarith
    change (scale : ℚ) * ((c : ℚ) * (c - 1) / (l * (l - 1)) +
      2 * (a : ℚ) * b * c / (l * (l - 1) * (l - 2))) ≤ (s : ℚ)
    rw [← mul_div_mul_right ((c : ℚ) * (c - 1)) (l * (l - 1)) h2.ne', ← add_div,
      ← mul_div_assoc, div_le_iff₀ (mul_pos (mul_pos h0 h1) h2)]
    exact h'

def score (n x k : ℕ) : ℚ :=
  let T := cells x k
  let A := T.filter Nat.Prime
  let B := T.filter (fun y => Nat.Prime (n - y))
  rate (A \ B).card (B \ A).card (A ∩ B).card

theorem cover_score {n x k z : ℕ} (h : cover n x k z = true) : score n x k = 0 := by
  have hdis : (cells x k).filter Nat.Prime ∩
      (cells x k).filter (fun y => Nat.Prime (n - y)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hy
    exact cover_sound h y (Finset.mem_filter.mp h₁).1
      ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
  simp [score, hdis, rate]

theorem score_sound {ps : List ℕ} (hp : Primes ps) {n x k z w s : ℕ}
    (hx : 2 * k ≤ x) (h : inspectPair ps n x k z w = true)
    (hc : cap (count leftOnly k z w) (count rightOnly k z w) (count both k z w) s = true) :
    (scale : ℚ) * score n x k ≤ (s : ℚ) := by
  let T := cells x k
  let A := T.filter Nat.Prime
  let B := T.filter (fun y => Nat.Prime (n - y))
  have ha : (A \ B).card = count leftOnly k z w := by
    have ha' : A \ B = T.filter (fun y => y.Prime ∧ ¬ (n - y).Prime) := by
      ext y
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [ha']
    exact count_sound hp hx h _ _ (by intro y; simp [leftOnly])
  have hb : (B \ A).card = count rightOnly k z w := by
    have hb' : B \ A = T.filter (fun y => (n - y).Prime ∧ ¬ y.Prime) := by
      ext y
      simp only [A, B, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    rw [hb']
    exact count_sound hp hx h _ _ (by intro y; simp [rightOnly])
  have hab : (A ∩ B).card = count both k z w := by
    have hab' : A ∩ B = T.filter (fun y => y.Prime ∧ (n - y).Prime) := by
      ext y
      simp only [A, B, Finset.mem_inter, Finset.mem_filter]
      tauto
    rw [hab']
    exact count_sound hp hx h _ _ (by intro y; simp [both])
  change (scale : ℚ) * rate (A \ B).card (B \ A).card (A ∩ B).card ≤ (s : ℚ)
  rw [ha, hb, hab]
  exact cap_sound hc

/-- The two lists of divisors have no simultaneous gap except possibly at a. -/
def onlyAt (x a : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | t + 1, z, w =>
    (x - 2 * t == a || digit z != 0 || digit w != 0) &&
      onlyAt x a t (tailCode z) (tailCode w)

theorem no_divisor {ps : List ℕ} {x d : ℕ}
    (h : validate ps x d = true) (hp : x.Prime) : d = 0 := by
  by_contra hd
  rw [validate, ite_eq_right hd] at h
  exact proper_sound h hp

theorem at_overlap {n x k z w a : ℕ} {ps : List ℕ}
    (ha : onlyAt x a k z w = true) (h : inspectPair ps n x k z w = true)
    (y : ℕ) (hy : y ∈ cells x k) (hp : y.Prime) (hq : (n - y).Prime) :
    y = a := by
  induction k generalizing z w with
  | zero => simp [cells] at hy
  | succ t ih =>
    simp only [inspectPair, Bool.and_eq_true] at h
    simp only [onlyAt, Bool.and_eq_true] at ha
    have ht : cells x (t + 1) = insert (x - 2 * t) (cells x t) := by
      rw [cells, Finset.range_add_one, Finset.image_insert, cells]
    rw [ht, Finset.mem_insert] at hy
    rcases hy with rfl | hmem
    · have hz := no_divisor h.1.1 hp
      have hw := no_divisor h.1.2 hq
      simpa [hz, hw] using ha.1
    · exact ih ha.2 h.2 hmem

/-- A single possible match need not be certified prime. If it fails,
the intersection is empty and hence contributes zero. -/
theorem single_sound {ps : List ℕ} (hp : Primes ps) {n x k z w s a : ℕ}
    (hx : 2 * k ≤ x) (ha : onlyAt x a k z w = true)
    (h : inspectPair (a :: (n - a) :: ps) n x k z w = true)
    (hc : cap (count leftOnly k z w) (count rightOnly k z w) (count both k z w) s = true) :
    (scale : ℚ) * score n x k ≤ (s : ℚ) := by
  by_cases hm : a.Prime ∧ (n - a).Prime
  · exact score_sound (ps := a :: (n - a) :: ps) ⟨hm.1, hm.2, hp⟩ hx h hc
  have hdis : (cells x k).filter Nat.Prime ∩
      (cells x k).filter (fun y => Nat.Prime (n - y)) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.mp hy
    obtain ⟨hy', hp'⟩ := Finset.mem_filter.mp h₁
    have hq := (Finset.mem_filter.mp h₂).2
    have he := at_overlap ha h y hy' hp' hq
    exact hm (he ▸ And.intro hp' hq)
  simp [score, hdis, rate]

def high (n : ℕ) : ℕ := 2 * ((n / 2 - 2) / 2) + 1

def start (n k j : ℕ) : ℕ := high n - 2 * (j * k)

def weight (n k j : ℕ) : ℚ := score n (start n k j) k

inductive Row where
  | disjoint (code : ℕ)
  | single (z w a : ℕ) (ps : List ℕ) (s : ℕ)
  | overlap (z w : ℕ) (ps : List ℕ) (s : ℕ)

def Row.bound : Row → ℕ
  | .disjoint _ => 0
  | .single _ _ _ _ s => s
  | .overlap _ _ _ s => s

def Row.ok (n k x : ℕ) : Row → Bool
  | .disjoint z => cover n x k z
  | .single z w a ps s =>
    decide (2 * k ≤ x) && onlyAt x a k z w && inspectPair (a :: (n - a) :: ps) n x k z w &&
      cap (count leftOnly k z w) (count rightOnly k z w) (count both k z w) s
  | .overlap z w ps s =>
    decide (2 * k ≤ x) && inspectPair ps n x k z w &&
      cap (count leftOnly k z w) (count rightOnly k z w) (count both k z w) s

def claims : List Row → Prop
  | [] => True
  | .disjoint _ :: rs => claims rs
  | .single _ _ _ ps _ :: rs => Primes ps ∧ claims rs
  | .overlap _ _ ps _ :: rs => Primes ps ∧ claims rs

def checks (n k : ℕ) : ℕ → List Row → Bool
  | _, [] => true
  | j, r :: rs => r.ok n k (start n k j) && checks n k (j + 1) rs

def cost : List Row → ℕ
  | [] => 0
  | r :: rs => r.bound + cost rs

def Chunk (n k j len s : ℕ) : Prop :=
  (scale : ℚ) * (∑ i ∈ Finset.range len, weight n k (j + i)) ≤ (s : ℚ)

theorem Chunk.append {n k j len s len' s' : ℕ} (h : Chunk n k j len s)
    (h' : Chunk n k (j + len) len' s') : Chunk n k j (len + len') (s + s') := by
  unfold Chunk at *
  rw [Finset.sum_range_add, mul_add, Nat.cast_add]
  apply add_le_add h
  simpa only [Nat.add_assoc] using h'

theorem Chunk.join {n k j len s j' len' s' : ℕ} (h : Chunk n k j len s)
    (h' : Chunk n k j' len' s') (l t : ℕ)
    (hc : ((j + len == j') && (len + len' == l) && (s + s' == t)) = true) :
    Chunk n k j l t := by
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1] at h'
  rw [← hc.1.2, ← hc.2]
  exact h.append h'

theorem checks_sound {n k j : ℕ} {rs : List Row}
    (hp : claims rs) (h : checks n k j rs = true) : Chunk n k j rs.length (cost rs) := by
  induction rs generalizing j with
  | nil => simp [Chunk, cost]
  | cons r rs ih =>
    rw [checks, Bool.and_eq_true] at h
    have h₀ : (scale : ℚ) * weight n k j ≤ (r.bound : ℚ) ∧ claims rs := by
      cases r with
      | disjoint z =>
        have hz : cover n (start n k j) k z = true := h.1
        exact ⟨by simp [weight, cover_score hz, Row.bound], hp⟩
      | single z w a ps s =>
        rw [claims] at hp
        have hh := h.1
        simp only [Row.ok, Bool.and_eq_true, decide_eq_true_eq] at hh
        exact ⟨single_sound hp.1 hh.1.1.1 hh.1.1.2 hh.1.2 hh.2, hp.2⟩
      | overlap z w ps s =>
        rw [claims] at hp
        have hh := h.1
        simp only [Row.ok, Bool.and_eq_true, decide_eq_true_eq] at hh
        exact ⟨score_sound hp.1 hh.1.1 hh.1.2 hh.2, hp.2⟩
    have ht := ih h₀.2 h.2
    unfold Chunk at ht ⊢
    rw [List.length_cons, Finset.sum_range_succ', cost, Nat.cast_add, mul_add,
      Nat.add_zero, add_comm]
    apply add_le_add h₀.1
    simpa only [Nat.add_assoc, Nat.add_comm 1] using ht

theorem verify (n k j len s : ℕ) (rs : List Row) (hp : claims rs)
    (h : (checks n k j rs && (rs.length == len) && (cost rs == s)) = true) :
    Chunk n k j len s := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← h.1.2, ← h.2]
  exact checks_sound hp h.1.1

theorem below {n k s : ℕ} (h : Chunk n k 0 (k ^ 2) s)
    (hs : 4 * s < k * scale) :
    4 * (∑ j ∈ Finset.range (k ^ 2), weight n k j) < (k : ℚ) := by
  have hs' : (4 : ℚ) * (s : ℚ) < (k : ℚ) * scale := by exact_mod_cast hs
  unfold Chunk at h
  simp only [Nat.zero_add] at h
  have hpos : (0 : ℚ) < scale := by norm_num [scale]
  apply lt_of_mul_lt_mul_right _ hpos.le
  linarith only [h, hs']

theorem as_frozen (n k j : ℕ) :
    weight n k j =
    let u := 2*((n/2-2)/2)+1
    let T := (Finset.range k).image (fun i => u-2*(j*k+i))
    let A := T.filter Nat.Prime
    let B := T.filter (fun x => Nat.Prime (n-x))
    let a : ℚ := (A \ B).card
    let b : ℚ := (B \ A).card
    let c : ℚ := (A ∩ B).card
    let l := a+b+c
    c*(c-1)/(l*(l-1)) + 2*a*b*c/(l*(l-1)*(l-2)) := by
  have h : cells (start n k j) k =
      (Finset.range k).image (fun i => high n - 2 * (j * k + i)) := by
    unfold cells start
    simp only [Nat.mul_add, Nat.sub_sub]
  unfold weight score
  rw [h]
  rfl
end JointArrival
