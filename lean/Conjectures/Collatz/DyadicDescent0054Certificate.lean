def Tc (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def Fc (k x : Nat) : Nat := Nat.rec x (fun _ y => Tc y) k

theorem Conjectures.Collatz.DyadicDescent0054Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 4063+4096*q; F 12 n = 2170+2187*q ∧ F 12 n < n ∧ (∀ i : Nat, i < 12 → n ≤ F i n)) := by
  intro T F q
  change Fc 12 (4063 + 4096*q) = 2170 + 2187*q ∧ Fc 12 (4063 + 4096*q) < (4063 + 4096*q) ∧ (∀ i : Nat, i < 12 → (4063 + 4096*q) ≤ Fc i (4063 + 4096*q))
  have h0 : Fc 0 (4063 + 4096*q) = 4063 + 4096*q := rfl
  have h1 : Fc 1 (4063 + 4096*q) = 6095 + 6144*q := by
    rw [show Fc 1 (4063 + 4096*q) = Tc (Fc 0 (4063 + 4096*q)) from rfl, h0]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (4063 + 4096*q) % 2 = 0)]
    omega
  have h2 : Fc 2 (4063 + 4096*q) = 9143 + 9216*q := by
    rw [show Fc 2 (4063 + 4096*q) = Tc (Fc 1 (4063 + 4096*q)) from rfl, h1]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (6095 + 6144*q) % 2 = 0)]
    omega
  have h3 : Fc 3 (4063 + 4096*q) = 13715 + 13824*q := by
    rw [show Fc 3 (4063 + 4096*q) = Tc (Fc 2 (4063 + 4096*q)) from rfl, h2]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (9143 + 9216*q) % 2 = 0)]
    omega
  have h4 : Fc 4 (4063 + 4096*q) = 20573 + 20736*q := by
    rw [show Fc 4 (4063 + 4096*q) = Tc (Fc 3 (4063 + 4096*q)) from rfl, h3]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (13715 + 13824*q) % 2 = 0)]
    omega
  have h5 : Fc 5 (4063 + 4096*q) = 30860 + 31104*q := by
    rw [show Fc 5 (4063 + 4096*q) = Tc (Fc 4 (4063 + 4096*q)) from rfl, h4]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (20573 + 20736*q) % 2 = 0)]
    omega
  have h6 : Fc 6 (4063 + 4096*q) = 15430 + 15552*q := by
    rw [show Fc 6 (4063 + 4096*q) = Tc (Fc 5 (4063 + 4096*q)) from rfl, h5]
    simp only [Tc]
    rw [if_pos (by omega : (30860 + 31104*q) % 2 = 0)]
    omega
  have h7 : Fc 7 (4063 + 4096*q) = 7715 + 7776*q := by
    rw [show Fc 7 (4063 + 4096*q) = Tc (Fc 6 (4063 + 4096*q)) from rfl, h6]
    simp only [Tc]
    rw [if_pos (by omega : (15430 + 15552*q) % 2 = 0)]
    omega
  have h8 : Fc 8 (4063 + 4096*q) = 11573 + 11664*q := by
    rw [show Fc 8 (4063 + 4096*q) = Tc (Fc 7 (4063 + 4096*q)) from rfl, h7]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (7715 + 7776*q) % 2 = 0)]
    omega
  have h9 : Fc 9 (4063 + 4096*q) = 17360 + 17496*q := by
    rw [show Fc 9 (4063 + 4096*q) = Tc (Fc 8 (4063 + 4096*q)) from rfl, h8]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (11573 + 11664*q) % 2 = 0)]
    omega
  have h10 : Fc 10 (4063 + 4096*q) = 8680 + 8748*q := by
    rw [show Fc 10 (4063 + 4096*q) = Tc (Fc 9 (4063 + 4096*q)) from rfl, h9]
    simp only [Tc]
    rw [if_pos (by omega : (17360 + 17496*q) % 2 = 0)]
    omega
  have h11 : Fc 11 (4063 + 4096*q) = 4340 + 4374*q := by
    rw [show Fc 11 (4063 + 4096*q) = Tc (Fc 10 (4063 + 4096*q)) from rfl, h10]
    simp only [Tc]
    rw [if_pos (by omega : (8680 + 8748*q) % 2 = 0)]
    omega
  have h12 : Fc 12 (4063 + 4096*q) = 2170 + 2187*q := by
    rw [show Fc 12 (4063 + 4096*q) = Tc (Fc 11 (4063 + 4096*q)) from rfl, h11]
    simp only [Tc]
    rw [if_pos (by omega : (4340 + 4374*q) % 2 = 0)]
    omega
  refine ⟨h12, ?_, ?_⟩
  · rw [h12]; omega
  · intro i hi
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · rw [h10]; omega
    · rw [h11]; omega
