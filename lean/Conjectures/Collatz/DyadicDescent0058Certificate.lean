import Mathlib

-- Affine orbit method of Polson and Sokolov, CollatzProved.lean.
-- Independent verification of first descent via an affine pair invariant.
namespace DyadicLift0058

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

-- When the step count fits the dyadic spacing, this test is also necessary.
theorem slopeDiv (p : Nat × Nat) (i j : Nat) (hb : 2^(j+i) ∣ p.2) :
    2^j ∣ (pair i p).2 := by
  induction i generalizing j with
  | zero => exact hb
  | succ i ih =>
    obtain ⟨m,hm⟩ := ih (j+1) (by rw [show j+1+i = j+(i+1) by omega]; exact hb)
    have hd : (pair i p).2 / 2 = 2^j*m := by
      rw [hm, pow_succ, show 2^j*2*m = 2^j*m*2 by ring]
      omega
    change 2^j ∣ (nextPair (pair i p)).2
    unfold nextPair
    split
    · exact ⟨m,hd⟩
    · refine ⟨3*m, ?_⟩
      change 3*((pair i p).2/2) = _
      rw [hd]
      ring

theorem compareSlope (p r : Nat × Nat) (h : ∀ q : Nat, ev p q ≤ ev r q) :
    p.2 ≤ r.2 := by
  by_contra! lt
  have b := h (r.1+1)
  unfold ev at b
  have lower := Nat.mul_le_mul_right (r.1+1) (show r.2+1 ≤ p.2 by omega)
  rw [Nat.add_mul, one_mul] at lower
  omega

theorem validIff (k : Nat) (p : Nat × Nat) (hb : 2^k ∣ p.2) :
    valid k p = true ↔ ∀ q i : Nat, i < k → ev p q ≤ F i (ev p q) := by
  constructor
  · exact fun h q => (liftValid k p h q).2
  intro h
  induction k with
  | zero => rfl
  | succ k ih =>
    have div : 2^k ∣ p.2 := dvd_trans (pow_dvd_pow 2 (by omega : k ≤ k+1)) hb
    have pre := ih div (fun q i hi => h q i (by omega))
    have even : 2 ∣ (pair k p).2 := by
      simpa using slopeDiv p k 1 (by rw [Nat.add_comm]; exact hb)
    have cmp : ∀ q, ev p q ≤ ev (pair k p) q := by
      intro q
      rw [← (liftValid k p pre q).1]
      exact h q k (by omega)
    rw [valid]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨pre, Nat.mod_eq_zero_of_dvd even, by simpa [ev] using cmp 0, compareSlope p _ cmp⟩

theorem firstIff (k : Nat) (p : Nat × Nat) (hb : 2^k ∣ p.2) :
    (valid k p = true ∧ (pair k p).1 < p.1 ∧ (pair k p).2 ≤ p.2) ↔
    ∀ q, F k (ev p q) < ev p q ∧ (∀ i < k, ev p q ≤ F i (ev p q)) := by
  constructor
  · rintro ⟨h, hc,hd⟩ q
    obtain ⟨eq,pre⟩ := liftValid k p h q
    rw [eq]
    exact ⟨Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right q hd),pre⟩
  · intro h
    have val := (validIff k p hb).mpr (fun q => (h q).2)
    have lt (q : Nat) : ev (pair k p) q < ev p q := by
      rw [← (liftValid k p val q).1]
      exact (h q).1
    exact ⟨val, by simpa [ev] using lt 0, compareSlope _ _ fun q => (lt q).le⟩

end DyadicLift0058

theorem Conjectures.Collatz.DyadicDescent0058Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 303+8192*q; F 13 n = 244+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  intro T F q n
  have good := (DyadicLift0058.firstIff 13 (303,8192) (by decide)).mp (by decide +kernel) q
  have eq := (DyadicLift0058.liftValid 13 (303,8192) (by decide +kernel) q).1
  rw [show DyadicLift0058.pair 13 (303,8192) = (244,6561) by decide +kernel] at eq
  exact ⟨eq, good⟩
