import Mathlib

def Tc (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def Fc (k x : Nat) : Nat := Nat.rec x (fun _ y => Tc y) k

set_option maxHeartbeats 2000000 in
theorem Conjectures.Collatz.DyadicDescent0052Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 3675+4096*q; F 12 n = 1963+2187*q ∧ F 12 n < n ∧ (∀ i : Nat, i < 12 → n ≤ F i n)) := by
  intro T F q
  change Fc 12 (3675 + 4096*q) = 1963 + 2187*q ∧ Fc 12 (3675 + 4096*q) < (3675 + 4096*q) ∧ (∀ i : Nat, i < 12 → (3675 + 4096*q) ≤ Fc i (3675 + 4096*q))
  have h0 : Fc 0 (3675 + 4096*q) = 3675 + 4096*q := rfl
  have h1 : Fc 1 (3675 + 4096*q) = 5513 + 6144*q := by
    rw [show Fc 1 (3675 + 4096*q) = Tc (Fc 0 (3675 + 4096*q)) from rfl, h0]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (3675 + 4096*q) % 2 = 0)]
    omega
  have h2 : Fc 2 (3675 + 4096*q) = 8270 + 9216*q := by
    rw [show Fc 2 (3675 + 4096*q) = Tc (Fc 1 (3675 + 4096*q)) from rfl, h1]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (5513 + 6144*q) % 2 = 0)]
    omega
  have h3 : Fc 3 (3675 + 4096*q) = 4135 + 4608*q := by
    rw [show Fc 3 (3675 + 4096*q) = Tc (Fc 2 (3675 + 4096*q)) from rfl, h2]
    simp only [Tc]
    rw [if_pos (by omega : (8270 + 9216*q) % 2 = 0)]
    omega
  have h4 : Fc 4 (3675 + 4096*q) = 6203 + 6912*q := by
    rw [show Fc 4 (3675 + 4096*q) = Tc (Fc 3 (3675 + 4096*q)) from rfl, h3]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (4135 + 4608*q) % 2 = 0)]
    omega
  have h5 : Fc 5 (3675 + 4096*q) = 9305 + 10368*q := by
    rw [show Fc 5 (3675 + 4096*q) = Tc (Fc 4 (3675 + 4096*q)) from rfl, h4]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (6203 + 6912*q) % 2 = 0)]
    omega
  have h6 : Fc 6 (3675 + 4096*q) = 13958 + 15552*q := by
    rw [show Fc 6 (3675 + 4096*q) = Tc (Fc 5 (3675 + 4096*q)) from rfl, h5]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (9305 + 10368*q) % 2 = 0)]
    omega
  have h7 : Fc 7 (3675 + 4096*q) = 6979 + 7776*q := by
    rw [show Fc 7 (3675 + 4096*q) = Tc (Fc 6 (3675 + 4096*q)) from rfl, h6]
    simp only [Tc]
    rw [if_pos (by omega : (13958 + 15552*q) % 2 = 0)]
    omega
  have h8 : Fc 8 (3675 + 4096*q) = 10469 + 11664*q := by
    rw [show Fc 8 (3675 + 4096*q) = Tc (Fc 7 (3675 + 4096*q)) from rfl, h7]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (6979 + 7776*q) % 2 = 0)]
    omega
  have h9 : Fc 9 (3675 + 4096*q) = 15704 + 17496*q := by
    rw [show Fc 9 (3675 + 4096*q) = Tc (Fc 8 (3675 + 4096*q)) from rfl, h8]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (10469 + 11664*q) % 2 = 0)]
    omega
  have h10 : Fc 10 (3675 + 4096*q) = 7852 + 8748*q := by
    rw [show Fc 10 (3675 + 4096*q) = Tc (Fc 9 (3675 + 4096*q)) from rfl, h9]
    simp only [Tc]
    rw [if_pos (by omega : (15704 + 17496*q) % 2 = 0)]
    omega
  have h11 : Fc 11 (3675 + 4096*q) = 3926 + 4374*q := by
    rw [show Fc 11 (3675 + 4096*q) = Tc (Fc 10 (3675 + 4096*q)) from rfl, h10]
    simp only [Tc]
    rw [if_pos (by omega : (7852 + 8748*q) % 2 = 0)]
    omega
  have h12 : Fc 12 (3675 + 4096*q) = 1963 + 2187*q := by
    rw [show Fc 12 (3675 + 4096*q) = Tc (Fc 11 (3675 + 4096*q)) from rfl, h11]
    simp only [Tc]
    rw [if_pos (by omega : (3926 + 4374*q) % 2 = 0)]
    omega
  refine ⟨h12, ?_, ?_⟩
  · rw [h12]; omega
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
