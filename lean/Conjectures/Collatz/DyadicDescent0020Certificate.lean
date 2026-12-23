import Mathlib

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem Conjectures.Collatz.DyadicDescent0020Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 735+1024*q; F 10 n = 524+729*q ∧ F 10 n < n ∧ (∀ i : Nat, i < 10 → n ≤ F i n)) := by
  intro T F q n
  have hn : n = 735 + 1024 * q := rfl
  have h0 : F 0 n = 1024 * q + 735 := by
    show n = _
    omega
  have h1 : F 1 n = 1536 * q + 1103 := by
    rw [show F 1 n = (if F 0 n % 2 = 0 then F 0 n / 2 else (3 * F 0 n + 1) / 2) from rfl, h0]
    rw [if_neg (by omega : ¬ (1024 * q + 735) % 2 = 0)]
    omega
  have h2 : F 2 n = 2304 * q + 1655 := by
    rw [show F 2 n = (if F 1 n % 2 = 0 then F 1 n / 2 else (3 * F 1 n + 1) / 2) from rfl, h1]
    rw [if_neg (by omega : ¬ (1536 * q + 1103) % 2 = 0)]
    omega
  have h3 : F 3 n = 3456 * q + 2483 := by
    rw [show F 3 n = (if F 2 n % 2 = 0 then F 2 n / 2 else (3 * F 2 n + 1) / 2) from rfl, h2]
    rw [if_neg (by omega : ¬ (2304 * q + 1655) % 2 = 0)]
    omega
  have h4 : F 4 n = 5184 * q + 3725 := by
    rw [show F 4 n = (if F 3 n % 2 = 0 then F 3 n / 2 else (3 * F 3 n + 1) / 2) from rfl, h3]
    rw [if_neg (by omega : ¬ (3456 * q + 2483) % 2 = 0)]
    omega
  have h5 : F 5 n = 7776 * q + 5588 := by
    rw [show F 5 n = (if F 4 n % 2 = 0 then F 4 n / 2 else (3 * F 4 n + 1) / 2) from rfl, h4]
    rw [if_neg (by omega : ¬ (5184 * q + 3725) % 2 = 0)]
    omega
  have h6 : F 6 n = 3888 * q + 2794 := by
    rw [show F 6 n = (if F 5 n % 2 = 0 then F 5 n / 2 else (3 * F 5 n + 1) / 2) from rfl, h5]
    rw [if_pos (by omega : (7776 * q + 5588) % 2 = 0)]
    omega
  have h7 : F 7 n = 1944 * q + 1397 := by
    rw [show F 7 n = (if F 6 n % 2 = 0 then F 6 n / 2 else (3 * F 6 n + 1) / 2) from rfl, h6]
    rw [if_pos (by omega : (3888 * q + 2794) % 2 = 0)]
    omega
  have h8 : F 8 n = 2916 * q + 2096 := by
    rw [show F 8 n = (if F 7 n % 2 = 0 then F 7 n / 2 else (3 * F 7 n + 1) / 2) from rfl, h7]
    rw [if_neg (by omega : ¬ (1944 * q + 1397) % 2 = 0)]
    omega
  have h9 : F 9 n = 1458 * q + 1048 := by
    rw [show F 9 n = (if F 8 n % 2 = 0 then F 8 n / 2 else (3 * F 8 n + 1) / 2) from rfl, h8]
    rw [if_pos (by omega : (2916 * q + 2096) % 2 = 0)]
    omega
  have h10 : F 10 n = 729 * q + 524 := by
    rw [show F 10 n = (if F 9 n % 2 = 0 then F 9 n / 2 else (3 * F 9 n + 1) / 2) from rfl, h9]
    rw [if_pos (by omega : (1458 * q + 1048) % 2 = 0)]
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [h10]; omega
  · rw [h10]; omega
  · intro i hi
    interval_cases i
    · rw [h0]; omega
    · rw [h1]; omega
    · rw [h2]; omega
    · rw [h3]; omega
    · rw [h4]; omega
    · rw [h5]; omega
    · rw [h6]; omega
    · rw [h7]; omega
    · rw [h8]; omega
    · rw [h9]; omega
