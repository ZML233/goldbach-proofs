import Mathlib

-- Affine orbit method of Polson and Sokolov, CollatzProved.lean.
-- Independent verification of first descent via an affine pair invariant.
namespace DyadicLift0150

def T (x : Nat) := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2
def F (k x : Nat) : Nat := Nat.rec x (fun _ y => T y) k
def ev (p : Nat × Nat) (q : Nat) := p.1 + p.2 * q
def nextPair (p : Nat × Nat) :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2) else ((3 * p.1 + 1) / 2, 3 * (p.2 / 2))
def pair (k : Nat) (p : Nat × Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) p (fun _ y => nextPair y) k

def checkSteps (a b : Nat) : Nat → Nat × Nat → Bool
  | 0, _ => true
  | k + 1, p =>
      decide (p.2 % 2 = 0) && decide (a ≤ p.1) && decide (b ≤ p.2) &&
      checkSteps a b k (nextPair p)

theorem affine (p : Nat × Nat) (q : Nat) (he : p.2 % 2 = 0) :
    T (ev p q) = ev (nextPair p) q := by
  obtain ⟨a, b⟩ := p
  change b % 2 = 0 at he
  have h : b * q = 2 * (b / 2 * q) := by
    rw [← Nat.mul_assoc, show 2 * (b / 2) = b by omega]
  by_cases ha : a % 2 = 0
  · simp only [ev, nextPair, T, ha, ↓reduceIte, h]
    split <;> omega
  · simp only [ev, nextPair, T, ha, ↓reduceIte, h, Nat.mul_assoc]
    split <;> omega

lemma pair_succ (k : Nat) (p : Nat × Nat) : pair (k + 1) p = pair k (nextPair p) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change nextPair (pair (k + 1) p) = nextPair (pair k (nextPair p))
    rw [ih]

lemma F_succ_shift (k x : Nat) : F (k + 1) x = F k (T x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change T (F (k + 1) x) = T (F k (T x))
    rw [ih]

theorem liftCheck (a b : Nat) : ∀ (k : Nat) (p : Nat × Nat),
    checkSteps a b k p = true → ∀ q : Nat,
    F k (ev p q) = ev (pair k p) q ∧ (∀ i < k, a + b * q ≤ F i (ev p q)) := by
  intro k
  induction k with
  | zero =>
    intro p _ q
    exact ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    intro p h q
    rw [checkSteps] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨heven, hlo⟩, hsl⟩, hrest⟩ := h
    obtain ⟨heq, hpre⟩ := ih (nextPair p) hrest q
    have hstep : T (ev p q) = ev (nextPair p) q := affine p q heven
    constructor
    · rw [F_succ_shift, hstep, heq, pair_succ]
    · intro i hi
      cases i with
      | zero =>
        change a + b * q ≤ p.1 + p.2 * q
        exact Nat.add_le_add hlo (Nat.mul_le_mul_right q hsl)
      | succ i =>
        rw [F_succ_shift, hstep]
        exact hpre i (Nat.lt_of_succ_lt_succ hi)

theorem descend (k a b c d : Nat) (h : checkSteps a b k (a, b) = true)
    (eq : pair k (a, b) = (c, d)) (hc : c < a) (hd : d ≤ b) (q : Nat) :
    F k (a + b * q) = c + d * q ∧ F k (a + b * q) < a + b * q ∧
    (∀ i < k, a + b * q ≤ F i (a + b * q)) := by
  obtain ⟨result, earlier⟩ := liftCheck a b k (a, b) h q
  rw [eq] at result
  change F k (a + b * q) = c + d * q at result
  refine ⟨result, ?_, earlier⟩
  rw [result]
  exact Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right q hd)

end DyadicLift0150

theorem Conjectures.Collatz.DyadicDescent0150Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 2119+32768*q; F 15 n = 1274+19683*q ∧ F 15 n < n ∧ (∀ i : Nat, i < 15 → n ≤ F i n)) := by
  intro T F
  have hF : F = DyadicLift0150.F := rfl
  rw [hF]
  exact DyadicLift0150.descend 15 2119 32768 1274 19683 (by decide) (by decide) (by decide) (by decide)
