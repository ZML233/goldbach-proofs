import Mathlib

-- Affine orbit method of Polson and Sokolov, CollatzProved.lean.
-- Independent verification of first descent via an affine pair invariant.
namespace DyadicLift0129

def T (x : Nat) := if x % 2 = 0 then x/2 else (3*x+1)/2
def F (k x : Nat) : Nat := Nat.rec x (fun _ y => T y) k
def ev (p : Nat × Nat) (q : Nat) := p.1 + p.2*q
def nextPair (p : Nat × Nat) :=
  if p.1 % 2 = 0 then (p.1/2,p.2/2) else ((3*p.1+1)/2,3*(p.2/2))
def pair (k : Nat) (p : Nat × Nat) : Nat × Nat :=
  Nat.rec (motive := fun _ => Nat × Nat) p (fun _ y => nextPair y) k
def valid : Nat → Nat × Nat → Bool
  | 0, _ => true
  | k+1, p => valid k p && (decide ((pair k p).2 % 2 = 0) &&
      (decide (p.1 ≤ (pair k p).1) && decide (p.2 ≤ (pair k p).2)))

theorem affine (p : Nat × Nat) (q : Nat) (he : p.2 % 2 = 0) :
    T (ev p q) = ev (nextPair p) q := by
  obtain ⟨a,b⟩ := p
  change b % 2 = 0 at he
  have h : b*q = 2*(b/2*q) := by
    rw [← Nat.mul_assoc, show 2*(b/2) = b by omega]
  by_cases ha : a % 2 = 0
  · simp only [ev, nextPair, T, ha, ↓reduceIte, h]
    split <;> omega
  · simp only [ev, nextPair, T, ha, ↓reduceIte, h, Nat.mul_assoc]
    split <;> omega

theorem liftValid (k : Nat) (p : Nat × Nat) (h : valid k p = true) (q : Nat) :
    F k (ev p q) = ev (pair k p) q ∧ (∀ i < k, ev p q ≤ F i (ev p q)) := by
  induction k with
  | zero => exact ⟨rfl, by simp⟩
  | succ k ih =>
    rw [valid] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨recH,even,lo,sl⟩ := h
    obtain ⟨eq,pre⟩ := ih recH
    constructor
    · change T (F k (ev p q)) = ev (nextPair (pair k p)) q
      rw [eq,affine _ _ even]
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
      · exact pre i lt
      · rw [eq]
        exact Nat.add_le_add lo (Nat.mul_le_mul_right q sl)

theorem descend (k a b c d : Nat) (h : valid k (a,b) = true)
    (eq : pair k (a,b) = (c,d)) (hc : c < a) (hd : d ≤ b) (q : Nat) :
    F k (a+b*q) = c+d*q ∧ F k (a+b*q) < a+b*q ∧ (∀ i < k, a+b*q ≤ F i (a+b*q)) := by
  obtain ⟨result,earlier⟩ := liftValid k (a,b) h q
  rw [eq] at result
  change F k (a+b*q) = c+d*q at result
  refine ⟨result, ?_, earlier⟩
  rw [result]
  exact Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right q hd)

end DyadicLift0129

theorem Conjectures.Collatz.DyadicDescent0129Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 7259+8192*q; F 13 n = 5815+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  exact DyadicLift0129.descend 13 7259 8192 5815 6561 (by decide +kernel) (by decide +kernel) (by decide) (by decide)
