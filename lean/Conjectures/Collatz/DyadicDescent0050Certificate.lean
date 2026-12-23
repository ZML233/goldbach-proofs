-- Independent affine-orbit verification for L-collatz-dyadic-descent-0050-certificate.
-- Method credited to Polson and Sokolov (CollatzProved.lean, affine remainder propagation).

namespace CollatzDyadic_0050certificate

def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def F (k x : Nat) : Nat := Nat.rec x (fun _ y => T y) k

def stepAff (p : Nat × Nat) : Nat × Nat :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2) else ((3 * p.1 + 1) / 2, 3 * (p.2 / 2))

def iterAff : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | k + 1, p => stepAff (iterAff k p)

def checkPrefix (a0 b0 : Nat) : Nat → Nat × Nat → Bool
  | 0, _ => true
  | k + 1, p =>
      let cur := iterAff k p
      checkPrefix a0 b0 k p &&
        decide (cur.2 % 2 = 0) &&
        decide (a0 ≤ cur.1) &&
        decide (b0 ≤ cur.2)

theorem stepAff_sound (p : Nat × Nat) (q : Nat) (he : p.2 % 2 = 0) :
    T (p.1 + p.2 * q) = (stepAff p).1 + (stepAff p).2 * q := by
  obtain ⟨a, b⟩ := p
  dsimp only at he ⊢
  have hb : b * q = 2 * (b / 2 * q) := by
    have : 2 * (b / 2) = b := by omega
    calc b * q = (2 * (b / 2)) * q := by rw [this]
      _ = 2 * (b / 2 * q) := Nat.mul_assoc 2 (b / 2) q
  by_cases ha : a % 2 = 0
  · have hsum : (a + b * q) % 2 = 0 := by omega
    simp only [T, stepAff, ha, hsum, ↓reduceIte]
    omega
  · have hsum : (a + b * q) % 2 ≠ 0 := by omega
    simp only [T, stepAff, ha, hsum, ↓reduceIte]
    have hmul : 3 * (b / 2) * q = 3 * (b / 2 * q) := Nat.mul_assoc 3 (b / 2) q
    omega

theorem iterAff_sound (a0 b0 : Nat) :
    ∀ k p, checkPrefix a0 b0 k p = true →
      ∀ q, F k (p.1 + p.2 * q) = (iterAff k p).1 + (iterAff k p).2 * q ∧
        (∀ i, i < k → a0 + b0 * q ≤ F i (p.1 + p.2 * q))
  | 0, _, _, _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, p, hchk, q => by
      simp only [checkPrefix, Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hprev, heven⟩, ha⟩, hb⟩ := hchk
      obtain ⟨heq, hpre⟩ := iterAff_sound a0 b0 k p hprev q
      constructor
      · change T (F k (p.1 + p.2 * q)) = (stepAff (iterAff k p)).1 + (stepAff (iterAff k p)).2 * q
        rw [heq]
        exact stepAff_sound (iterAff k p) q heven
      · intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact hpre i hlt
        · rw [heq]
          exact Nat.add_le_add ha (Nat.mul_le_mul_right q hb)

theorem certify (k a0 b0 c d : Nat)
    (hpre : checkPrefix a0 b0 k (a0, b0) = true)
    (hend : iterAff k (a0, b0) = (c, d))
    (hc : c < a0) (hd : d ≤ b0) :
    ∀ q : Nat, let n := a0 + b0 * q
      F k n = c + d * q ∧ F k n < n ∧ (∀ i : Nat, i < k → n ≤ F i n) := by
  intro q
  obtain ⟨heq, hle⟩ := iterAff_sound a0 b0 k (a0, b0) hpre q
  rw [hend] at heq
  refine ⟨heq, ?_, hle⟩
  rw [heq]
  exact Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right q hd)

end CollatzDyadic_0050certificate

theorem Conjectures.Collatz.DyadicDescent0050Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 3295+4096*q; F 12 n = 1760+2187*q ∧ F 12 n < n ∧ (∀ i : Nat, i < 12 → n ≤ F i n)) :=
  CollatzDyadic_0050certificate.certify 12 3295 4096 1760 2187
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)
