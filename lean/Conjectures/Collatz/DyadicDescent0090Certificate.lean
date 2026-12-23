import Mathlib

def Tc (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def Fc (k x : Nat) : Nat := Nat.rec x (fun _ y => Tc y) k

set_option maxHeartbeats 2000000 in
theorem Conjectures.Collatz.DyadicDescent0090Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 3687+8192*q; F 13 n = 2954+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  intro T F q
  change Fc 13 (3687 + 8192*q) = 2954 + 6561*q ∧ Fc 13 (3687 + 8192*q) < (3687 + 8192*q) ∧ (∀ i : Nat, i < 13 → (3687 + 8192*q) ≤ Fc i (3687 + 8192*q))
  have h0 : Fc 0 (3687 + 8192*q) = 3687 + 8192*q := rfl
  have h1 : Fc 1 (3687 + 8192*q) = 5531 + 12288*q := by
    rw [show Fc 1 (3687 + 8192*q) = Tc (Fc 0 (3687 + 8192*q)) from rfl, h0]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (3687 + 8192*q) % 2 = 0)]
    omega
  have h2 : Fc 2 (3687 + 8192*q) = 8297 + 18432*q := by
    rw [show Fc 2 (3687 + 8192*q) = Tc (Fc 1 (3687 + 8192*q)) from rfl, h1]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (5531 + 12288*q) % 2 = 0)]
    omega
  have h3 : Fc 3 (3687 + 8192*q) = 12446 + 27648*q := by
    rw [show Fc 3 (3687 + 8192*q) = Tc (Fc 2 (3687 + 8192*q)) from rfl, h2]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (8297 + 18432*q) % 2 = 0)]
    omega
  have h4 : Fc 4 (3687 + 8192*q) = 6223 + 13824*q := by
    rw [show Fc 4 (3687 + 8192*q) = Tc (Fc 3 (3687 + 8192*q)) from rfl, h3]
    simp only [Tc]
    rw [if_pos (by omega : (12446 + 27648*q) % 2 = 0)]
    omega
  have h5 : Fc 5 (3687 + 8192*q) = 9335 + 20736*q := by
    rw [show Fc 5 (3687 + 8192*q) = Tc (Fc 4 (3687 + 8192*q)) from rfl, h4]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (6223 + 13824*q) % 2 = 0)]
    omega
  have h6 : Fc 6 (3687 + 8192*q) = 14003 + 31104*q := by
    rw [show Fc 6 (3687 + 8192*q) = Tc (Fc 5 (3687 + 8192*q)) from rfl, h5]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (9335 + 20736*q) % 2 = 0)]
    omega
  have h7 : Fc 7 (3687 + 8192*q) = 21005 + 46656*q := by
    rw [show Fc 7 (3687 + 8192*q) = Tc (Fc 6 (3687 + 8192*q)) from rfl, h6]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (14003 + 31104*q) % 2 = 0)]
    omega
  have h8 : Fc 8 (3687 + 8192*q) = 31508 + 69984*q := by
    rw [show Fc 8 (3687 + 8192*q) = Tc (Fc 7 (3687 + 8192*q)) from rfl, h7]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (21005 + 46656*q) % 2 = 0)]
    omega
  have h9 : Fc 9 (3687 + 8192*q) = 15754 + 34992*q := by
    rw [show Fc 9 (3687 + 8192*q) = Tc (Fc 8 (3687 + 8192*q)) from rfl, h8]
    simp only [Tc]
    rw [if_pos (by omega : (31508 + 69984*q) % 2 = 0)]
    omega
  have h10 : Fc 10 (3687 + 8192*q) = 7877 + 17496*q := by
    rw [show Fc 10 (3687 + 8192*q) = Tc (Fc 9 (3687 + 8192*q)) from rfl, h9]
    simp only [Tc]
    rw [if_pos (by omega : (15754 + 34992*q) % 2 = 0)]
    omega
  have h11 : Fc 11 (3687 + 8192*q) = 11816 + 26244*q := by
    rw [show Fc 11 (3687 + 8192*q) = Tc (Fc 10 (3687 + 8192*q)) from rfl, h10]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (7877 + 17496*q) % 2 = 0)]
    omega
  have h12 : Fc 12 (3687 + 8192*q) = 5908 + 13122*q := by
    rw [show Fc 12 (3687 + 8192*q) = Tc (Fc 11 (3687 + 8192*q)) from rfl, h11]
    simp only [Tc]
    rw [if_pos (by omega : (11816 + 26244*q) % 2 = 0)]
    omega
  have h13 : Fc 13 (3687 + 8192*q) = 2954 + 6561*q := by
    rw [show Fc 13 (3687 + 8192*q) = Tc (Fc 12 (3687 + 8192*q)) from rfl, h12]
    simp only [Tc]
    rw [if_pos (by omega : (5908 + 13122*q) % 2 = 0)]
    omega
  refine ⟨h13, ?_, ?_⟩
  · rw [h13]; omega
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
