import Mathlib

def Tc (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def Fc (k x : Nat) : Nat := Nat.rec x (fun _ y => Tc y) k

set_option maxHeartbeats 2000000 in
theorem Conjectures.Collatz.DyadicDescent0140Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 127+32768*q; F 15 n = 77+19683*q ∧ F 15 n < n ∧ (∀ i : Nat, i < 15 → n ≤ F i n)) := by
  intro T F q
  change Fc 15 (127 + 32768*q) = 77 + 19683*q ∧ Fc 15 (127 + 32768*q) < (127 + 32768*q) ∧ (∀ i : Nat, i < 15 → (127 + 32768*q) ≤ Fc i (127 + 32768*q))
  have h0 : Fc 0 (127 + 32768*q) = 127 + 32768*q := rfl
  have h1 : Fc 1 (127 + 32768*q) = 191 + 49152*q := by
    rw [show Fc 1 (127 + 32768*q) = Tc (Fc 0 (127 + 32768*q)) from rfl, h0]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (127 + 32768*q) % 2 = 0)]
    omega
  have h2 : Fc 2 (127 + 32768*q) = 287 + 73728*q := by
    rw [show Fc 2 (127 + 32768*q) = Tc (Fc 1 (127 + 32768*q)) from rfl, h1]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (191 + 49152*q) % 2 = 0)]
    omega
  have h3 : Fc 3 (127 + 32768*q) = 431 + 110592*q := by
    rw [show Fc 3 (127 + 32768*q) = Tc (Fc 2 (127 + 32768*q)) from rfl, h2]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (287 + 73728*q) % 2 = 0)]
    omega
  have h4 : Fc 4 (127 + 32768*q) = 647 + 165888*q := by
    rw [show Fc 4 (127 + 32768*q) = Tc (Fc 3 (127 + 32768*q)) from rfl, h3]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (431 + 110592*q) % 2 = 0)]
    omega
  have h5 : Fc 5 (127 + 32768*q) = 971 + 248832*q := by
    rw [show Fc 5 (127 + 32768*q) = Tc (Fc 4 (127 + 32768*q)) from rfl, h4]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (647 + 165888*q) % 2 = 0)]
    omega
  have h6 : Fc 6 (127 + 32768*q) = 1457 + 373248*q := by
    rw [show Fc 6 (127 + 32768*q) = Tc (Fc 5 (127 + 32768*q)) from rfl, h5]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (971 + 248832*q) % 2 = 0)]
    omega
  have h7 : Fc 7 (127 + 32768*q) = 2186 + 559872*q := by
    rw [show Fc 7 (127 + 32768*q) = Tc (Fc 6 (127 + 32768*q)) from rfl, h6]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (1457 + 373248*q) % 2 = 0)]
    omega
  have h8 : Fc 8 (127 + 32768*q) = 1093 + 279936*q := by
    rw [show Fc 8 (127 + 32768*q) = Tc (Fc 7 (127 + 32768*q)) from rfl, h7]
    simp only [Tc]
    rw [if_pos (by omega : (2186 + 559872*q) % 2 = 0)]
    omega
  have h9 : Fc 9 (127 + 32768*q) = 1640 + 419904*q := by
    rw [show Fc 9 (127 + 32768*q) = Tc (Fc 8 (127 + 32768*q)) from rfl, h8]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (1093 + 279936*q) % 2 = 0)]
    omega
  have h10 : Fc 10 (127 + 32768*q) = 820 + 209952*q := by
    rw [show Fc 10 (127 + 32768*q) = Tc (Fc 9 (127 + 32768*q)) from rfl, h9]
    simp only [Tc]
    rw [if_pos (by omega : (1640 + 419904*q) % 2 = 0)]
    omega
  have h11 : Fc 11 (127 + 32768*q) = 410 + 104976*q := by
    rw [show Fc 11 (127 + 32768*q) = Tc (Fc 10 (127 + 32768*q)) from rfl, h10]
    simp only [Tc]
    rw [if_pos (by omega : (820 + 209952*q) % 2 = 0)]
    omega
  have h12 : Fc 12 (127 + 32768*q) = 205 + 52488*q := by
    rw [show Fc 12 (127 + 32768*q) = Tc (Fc 11 (127 + 32768*q)) from rfl, h11]
    simp only [Tc]
    rw [if_pos (by omega : (410 + 104976*q) % 2 = 0)]
    omega
  have h13 : Fc 13 (127 + 32768*q) = 308 + 78732*q := by
    rw [show Fc 13 (127 + 32768*q) = Tc (Fc 12 (127 + 32768*q)) from rfl, h12]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (205 + 52488*q) % 2 = 0)]
    omega
  have h14 : Fc 14 (127 + 32768*q) = 154 + 39366*q := by
    rw [show Fc 14 (127 + 32768*q) = Tc (Fc 13 (127 + 32768*q)) from rfl, h13]
    simp only [Tc]
    rw [if_pos (by omega : (308 + 78732*q) % 2 = 0)]
    omega
  have h15 : Fc 15 (127 + 32768*q) = 77 + 19683*q := by
    rw [show Fc 15 (127 + 32768*q) = Tc (Fc 14 (127 + 32768*q)) from rfl, h14]
    simp only [Tc]
    rw [if_pos (by omega : (154 + 39366*q) % 2 = 0)]
    omega
  refine ⟨h15, ?_, ?_⟩
  · rw [h15]; omega
  · intro i hi
    interval_cases i
    · rw [h0]; try omega
    · rw [h1]; try omega
    · rw [h2]; try omega
    · rw [h3]; try omega
    · rw [h4]; try omega
    · rw [h5]; try omega
    · rw [h6]; try omega
    · rw [h7]; try omega
    · rw [h8]; try omega
    · rw [h9]; try omega
    · rw [h10]; try omega
    · rw [h11]; try omega
    · rw [h12]; try omega
    · rw [h13]; try omega
    · rw [h14]; try omega
