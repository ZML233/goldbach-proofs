import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0

Odd-step residue law data: Chang, https://ar5iv.labs.arxiv.org/html/2603.25753.
The residue splitting and two-tail counting argument is adapted from the
Apache-2.0 verified `Conjectures.Collatz.BurstPairs0000Certificate` by
carl-joseph-lee, merged in `e61beed2d1d552ff3a4b0c49b6f04613f85a4378`.
The helpers are scoped here; only the lemmas needed for this block are retained.
-/

namespace CollatzBurst0124Aux

def half (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else x

def strip (s x : ℕ) : ℕ := Nat.rec x (fun _ y => half y) s

lemma strip_odd {x : ℕ} (hx : x % 2 = 1) (s : ℕ) : strip s x = x := by
  induction s with
  | zero => rfl
  | succ s ih =>
    change half (strip s x) = x
    rw [ih]
    simp [half, hx]

lemma strip_twice (s x : ℕ) : strip (s+1) (2*x) = strip s x := by
  induction s with
  | zero => change half (2*x) = x; simp [half]
  | succ s ih =>
    change half (strip (s+1) (2*x)) = half (strip s x)
    rw [ih]

theorem strip_done (s x : ℕ) (h : 0 < x) (hl : x < 2^(s+1)) :
    strip s x % 2 = 1 := by
  induction s generalizing x with
  | zero =>
    change x % 2 = 1
    norm_num at hl
    omega
  | succ s ih =>
    by_cases hx : x % 2 = 1
    · rw [strip_odd hx, hx]
    · obtain ⟨t, rfl⟩ : ∃ t, x = 2*t := ⟨x / 2, by omega⟩
      rw [strip_twice]
      rw [pow_succ] at hl
      exact ih _ (by omega) (by omega)

def tally (f : ℕ → Bool) (n : ℕ) : ℕ := ((List.range n).filter f).length

lemma tally_next (f : ℕ → Bool) (n : ℕ) :
    tally f (n+1) = tally f n + (f n).toNat := by
  cases hf : f n <;> simp [tally, List.range_succ, hf]

lemma tally_split (f : ℕ → Bool) (n : ℕ) :
    tally f (2*n) = tally (fun i => f (2*i)) n + tally (fun i => f (2*i+1)) n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, tally_next, tally_next, ih, tally_next, tally_next]
    omega

lemma tally_zero (n : ℕ) : tally (fun _ => false) n = 0 := by
  simp [tally]

end CollatzBurst0124Aux

namespace CollatzBurst0124Aux

def hit (s x : ℕ) (b : Bool) : Bool := (strip s x % 4 == 1) == b

lemma alternating (s x : ℕ) (b : Bool) (hx : x % 2 = 1) :
    (hit s x b).toNat + (hit s (x+6) b).toNat = 1 := by
  have hf : (x+6) % 2 = 1 := by omega
  rw [hit, hit, strip_odd hx, strip_odd hf]
  rcases (show x % 4 = 1 ∧ (x+6) % 4 = 3 ∨ x % 4 = 3 ∧ (x+6) % 4 = 1 by omega)
    with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> cases b <;> simp [h₁,h₂]

lemma odd_branch (s x n : ℕ) (b : Bool) (hx : x % 2 = 1) :
    tally (fun i => hit s (x + 6*i) b) (2*n) = n := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, tally_next, tally_next, ih]
    rw [show x + 6*(2*n+1) = x + 6*(2*n)+6 by omega, Nat.add_assoc,
      alternating s _ b (by omega)]

def count (s t k : ℕ) (b : Bool) : ℕ :=
  tally (fun i => hit s (t + 3*i) b) (2^(k+1))

def jump (t : ℕ) : ℕ := if t % 2 = 0 then t / 2 else (t+3) / 2

lemma even_branch (s t k : ℕ) (b : Bool) :
    tally (fun i => hit (s+1) (2*t+6*i) b) (2^(k+1)) = count s t k b := by
  unfold count
  congr 1
  funext i
  rw [show 2*t+6*i = 2*(t+3*i) by omega, hit, strip_twice]
  rfl

theorem count_step (s t k : ℕ) (b : Bool) :
    count (s+1) t (k+1) b = 2^k + count s (jump t) k b := by
  unfold count
  rw [pow_succ' 2 (k+1), tally_split]
  have h₀ : (fun i : ℕ => hit (s+1) (t+3*(2*i)) b) =
      (fun i => hit (s+1) (t+6*i) b) := by funext i; congr 1 <;> omega
  have h₁ : (fun i : ℕ => hit (s+1) (t+3*(2*i+1)) b) =
      (fun i => hit (s+1) (t+3+6*i) b) := by funext i; congr 1 <;> omega
  rw [h₀, h₁]
  by_cases h : t % 2 = 0
  · have odd := odd_branch (s+1) (t+3) (2^k) b (by omega)
    rw [← pow_succ'] at odd
    rw [odd, Nat.add_comm]
    have a := even_branch s (jump t) k b
    rw [show 2*jump t = t by simp [jump,h]; omega] at a
    exact congrArg (2^k + ·) a
  · have odd := odd_branch (s+1) t (2^k) b (by omega)
    rw [← pow_succ'] at odd
    rw [odd]
    have a := even_branch s (jump t) k b
    rw [show 2*jump t = t+3 by simp [jump,h]; omega] at a
    exact congrArg (2^k + ·) a

end CollatzBurst0124Aux

namespace CollatzBurst0124Aux

theorem count_law (s t k : ℕ) (b : Bool) :
    count (s+k) t k b + 1 = 2^k + count s (jump^[k] t) 0 b := by
  induction k generalizing t with
  | zero => simp [Nat.add_comm]
  | succ k ih =>
    rw [Nat.add_succ s k, count_step (s+k) t k b, Nat.add_assoc, ih, pow_succ, Function.iterate_succ_apply]
    omega

def bit (x : ℕ) : Bool := x % 4 == 1
def run (s x : ℕ) : ℕ := strip s (3*x+1)

def freq (s a k : ℕ) (u b : Bool) : ℕ :=
  (((List.range (2^(k+2))).map (fun i => 4*a+1+2*i)).filter
    (fun n => (bit n == u) && (bit (run s n) == b))).length

lemma freq_split (s a k : ℕ) (u b : Bool) :
    freq (s+2) a k u b = if u then count s (3*a+1) k b else 2^k := by
  unfold freq
  rw [List.filter_map, List.length_map, pow_succ' 2 (k+1)]
  let f : ℕ → Bool := fun i =>
    (bit (4*a+1+2*i) == u) && (bit (run (s+2) (4*a+1+2*i)) == b)
  change tally f (2 * 2^(k+1)) = _
  rw [tally_split]
  have e : (fun i => f (2*i)) =
      (fun i => u && hit s (3*a+1+3*i) b) := by
    funext i
    dsimp only [f, bit, run, hit]
    rw [show (4*a+1+2*(2*i)) % 4 = 1 by omega,
      show 3*(4*a+1+2*(2*i))+1 = 2*(2*(3*a+1+3*i)) by omega,
      strip_twice, strip_twice]
    cases u <;> rfl
  have o : (fun i => f (2*i+1)) =
      (fun i => (!u) && hit (s+1) (6*a+5+6*i) b) := by
    funext i
    dsimp only [f, bit, run, hit]
    rw [show (4*a+1+2*(2*i+1)) % 4 = 3 by omega,
      show 3*(4*a+1+2*(2*i+1))+1 = 2*(6*a+5+6*i) by omega,
      strip_twice]
    cases u <;> rfl
  rw [e, o]
  cases u with
  | false =>
    have h := odd_branch (s+1) (6*a+5) (2^k) b (by omega)
    rw [← pow_succ'] at h
    simp only [Bool.not_false, Bool.false_and, Bool.true_and, tally_zero, Nat.zero_add,
      Bool.false_eq_true, if_false]
    exact h
  | true => simp [tally_zero, count]

end CollatzBurst0124Aux

namespace CollatzBurst0124Aux

/-- Only two final residues affect the deviation from equidistribution. -/
theorem freq_exact (s a k : ℕ) (u b : Bool) :
    freq (s+k+2) a k u b + 1 =
      2^k + if u then count s (jump^[k] (3*a+1)) 0 b else 1 := by
  rw [freq_split]
  cases u with
  | false => rfl
  | true => exact count_law s (3*a+1) k b

theorem all_odd (s a k : ℕ) (h : 3*(4*a+1+2*2^(k+2))+1 ≤ 2^(s+1)) :
    ∀ n ∈ (List.range (2^(k+2))).map (fun i => 4*a+1+2*i), run s n % 2 = 1 := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hn
  have := List.mem_range.mp hi
  exact strip_done _ _ (by omega) (by omega)

end CollatzBurst0124Aux

namespace CollatzBurst0124Aux

/-- Certificate for an arbitrary aligned block, with two scalar tests.
The hypothesis on s also ensures that stripping cannot run out of fuel. -/
theorem certify (s a k x y : ℕ)
    (size : 3*(4*a+1+2*2^(k+2))+1 ≤ 2^(s+k+2+1))
    (hx : 2^k + count s (jump^[k] (3*a+1)) 0 true = x+1)
    (hy : 2^k + count s (jump^[k] (3*a+1)) 0 false = y+1) :
    (∀ n ∈ (List.range (2^(k+2))).map (fun i => 4*a+1+2*i), run (s+k+2) n % 2 = 1) ∧
    freq (s+k+2) a k true true = x ∧ freq (s+k+2) a k true false = y ∧
    freq (s+k+2) a k false true = 2^k ∧ freq (s+k+2) a k false false = 2^k := by
  refine ⟨all_odd _ _ _ size, ?_, ?_, ?_, ?_⟩
  · exact Nat.add_right_cancel ((freq_exact s a k true true).trans hx)
  · exact Nat.add_right_cancel ((freq_exact s a k true false).trans hy)
  · exact Nat.add_right_cancel (freq_exact s a k false true)
  · exact Nat.add_right_cancel (freq_exact s a k false false)

end CollatzBurst0124Aux

theorem Conjectures.Collatz.BurstPairs0124Certificate : (by
  exact let S := fun n : Nat => Nat.rec (3*n+1) (fun _ x => if x % 2=0 then x/2 else x) 24; let xs := (List.range 4096).map (fun i => 1015809+2*i); let B := fun n : Nat => n % 4 == 1; let c := fun a b : Bool => (xs.filter (fun n => (B n == a) && (B (S n) == b))).length; (∀ n : Nat, n ∈ xs → S n % 2 = 1) ∧ c true true = 1024 ∧ c true false = 1024 ∧ c false true = 1024 ∧ c false false = 1024) := by
  exact CollatzBurst0124Aux.certify 12 253952 10 1024 1024 (by decide) (by decide) (by decide)
