import Mathlib

def Tc (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def Fc (k x : Nat) : Nat := Nat.rec x (fun _ y => Tc y) k

set_option maxHeartbeats 2000000 in
theorem Conjectures.Collatz.DyadicDescent0115Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 5871+8192*q; F 13 n = 4703+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  intro T F q
  change Fc 13 (5871 + 8192*q) = 4703 + 6561*q ∧ Fc 13 (5871 + 8192*q) < (5871 + 8192*q) ∧ (∀ i : Nat, i < 13 → (5871 + 8192*q) ≤ Fc i (5871 + 8192*q))
  have h0 : Fc 0 (5871 + 8192*q) = 5871 + 8192*q := rfl
  have h1 : Fc 1 (5871 + 8192*q) = 8807 + 12288*q := by
    rw [show Fc 1 (5871 + 8192*q) = Tc (Fc 0 (5871 + 8192*q)) from rfl, h0]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (5871 + 8192*q) % 2 = 0)]
    omega
  have h2 : Fc 2 (5871 + 8192*q) = 13211 + 18432*q := by
    rw [show Fc 2 (5871 + 8192*q) = Tc (Fc 1 (5871 + 8192*q)) from rfl, h1]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (8807 + 12288*q) % 2 = 0)]
    omega
  have h3 : Fc 3 (5871 + 8192*q) = 19817 + 27648*q := by
    rw [show Fc 3 (5871 + 8192*q) = Tc (Fc 2 (5871 + 8192*q)) from rfl, h2]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (13211 + 18432*q) % 2 = 0)]
    omega
  have h4 : Fc 4 (5871 + 8192*q) = 29726 + 41472*q := by
    rw [show Fc 4 (5871 + 8192*q) = Tc (Fc 3 (5871 + 8192*q)) from rfl, h3]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (19817 + 27648*q) % 2 = 0)]
    omega
  have h5 : Fc 5 (5871 + 8192*q) = 14863 + 20736*q := by
    rw [show Fc 5 (5871 + 8192*q) = Tc (Fc 4 (5871 + 8192*q)) from rfl, h4]
    simp only [Tc]
    rw [if_pos (by omega : (29726 + 41472*q) % 2 = 0)]
    omega
  have h6 : Fc 6 (5871 + 8192*q) = 22295 + 31104*q := by
    rw [show Fc 6 (5871 + 8192*q) = Tc (Fc 5 (5871 + 8192*q)) from rfl, h5]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (14863 + 20736*q) % 2 = 0)]
    omega
  have h7 : Fc 7 (5871 + 8192*q) = 33443 + 46656*q := by
    rw [show Fc 7 (5871 + 8192*q) = Tc (Fc 6 (5871 + 8192*q)) from rfl, h6]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (22295 + 31104*q) % 2 = 0)]
    omega
  have h8 : Fc 8 (5871 + 8192*q) = 50165 + 69984*q := by
    rw [show Fc 8 (5871 + 8192*q) = Tc (Fc 7 (5871 + 8192*q)) from rfl, h7]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (33443 + 46656*q) % 2 = 0)]
    omega
  have h9 : Fc 9 (5871 + 8192*q) = 75248 + 104976*q := by
    rw [show Fc 9 (5871 + 8192*q) = Tc (Fc 8 (5871 + 8192*q)) from rfl, h8]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (50165 + 69984*q) % 2 = 0)]
    omega
  have h10 : Fc 10 (5871 + 8192*q) = 37624 + 52488*q := by
    rw [show Fc 10 (5871 + 8192*q) = Tc (Fc 9 (5871 + 8192*q)) from rfl, h9]
    simp only [Tc]
    rw [if_pos (by omega : (75248 + 104976*q) % 2 = 0)]
    omega
  have h11 : Fc 11 (5871 + 8192*q) = 18812 + 26244*q := by
    rw [show Fc 11 (5871 + 8192*q) = Tc (Fc 10 (5871 + 8192*q)) from rfl, h10]
    simp only [Tc]
    rw [if_pos (by omega : (37624 + 52488*q) % 2 = 0)]
    omega
  have h12 : Fc 12 (5871 + 8192*q) = 9406 + 13122*q := by
    rw [show Fc 12 (5871 + 8192*q) = Tc (Fc 11 (5871 + 8192*q)) from rfl, h11]
    simp only [Tc]
    rw [if_pos (by omega : (18812 + 26244*q) % 2 = 0)]
    omega
  have h13 : Fc 13 (5871 + 8192*q) = 4703 + 6561*q := by
    rw [show Fc 13 (5871 + 8192*q) = Tc (Fc 12 (5871 + 8192*q)) from rfl, h12]
    simp only [Tc]
    rw [if_pos (by omega : (9406 + 13122*q) % 2 = 0)]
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
