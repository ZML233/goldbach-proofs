def Tc (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3*x+1)/2
def Fc (k x : Nat) : Nat := Nat.rec x (fun _ y => Tc y) k

theorem Conjectures.Collatz.DyadicDescent0063Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 719+8192*q; F 13 n = 577+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  intro T F q
  change Fc 13 (719 + 8192*q) = 577 + 6561*q ∧ Fc 13 (719 + 8192*q) < (719 + 8192*q) ∧ (∀ i : Nat, i < 13 → (719 + 8192*q) ≤ Fc i (719 + 8192*q))
  have h0 : Fc 0 (719 + 8192*q) = 719 + 8192*q := rfl
  have h1 : Fc 1 (719 + 8192*q) = 1079 + 12288*q := by
    rw [show Fc 1 (719 + 8192*q) = Tc (Fc 0 (719 + 8192*q)) from rfl, h0]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (719 + 8192*q) % 2 = 0)]
    omega
  have h2 : Fc 2 (719 + 8192*q) = 1619 + 18432*q := by
    rw [show Fc 2 (719 + 8192*q) = Tc (Fc 1 (719 + 8192*q)) from rfl, h1]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (1079 + 12288*q) % 2 = 0)]
    omega
  have h3 : Fc 3 (719 + 8192*q) = 2429 + 27648*q := by
    rw [show Fc 3 (719 + 8192*q) = Tc (Fc 2 (719 + 8192*q)) from rfl, h2]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (1619 + 18432*q) % 2 = 0)]
    omega
  have h4 : Fc 4 (719 + 8192*q) = 3644 + 41472*q := by
    rw [show Fc 4 (719 + 8192*q) = Tc (Fc 3 (719 + 8192*q)) from rfl, h3]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (2429 + 27648*q) % 2 = 0)]
    omega
  have h5 : Fc 5 (719 + 8192*q) = 1822 + 20736*q := by
    rw [show Fc 5 (719 + 8192*q) = Tc (Fc 4 (719 + 8192*q)) from rfl, h4]
    simp only [Tc]
    rw [if_pos (by omega : (3644 + 41472*q) % 2 = 0)]
    omega
  have h6 : Fc 6 (719 + 8192*q) = 911 + 10368*q := by
    rw [show Fc 6 (719 + 8192*q) = Tc (Fc 5 (719 + 8192*q)) from rfl, h5]
    simp only [Tc]
    rw [if_pos (by omega : (1822 + 20736*q) % 2 = 0)]
    omega
  have h7 : Fc 7 (719 + 8192*q) = 1367 + 15552*q := by
    rw [show Fc 7 (719 + 8192*q) = Tc (Fc 6 (719 + 8192*q)) from rfl, h6]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (911 + 10368*q) % 2 = 0)]
    omega
  have h8 : Fc 8 (719 + 8192*q) = 2051 + 23328*q := by
    rw [show Fc 8 (719 + 8192*q) = Tc (Fc 7 (719 + 8192*q)) from rfl, h7]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (1367 + 15552*q) % 2 = 0)]
    omega
  have h9 : Fc 9 (719 + 8192*q) = 3077 + 34992*q := by
    rw [show Fc 9 (719 + 8192*q) = Tc (Fc 8 (719 + 8192*q)) from rfl, h8]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (2051 + 23328*q) % 2 = 0)]
    omega
  have h10 : Fc 10 (719 + 8192*q) = 4616 + 52488*q := by
    rw [show Fc 10 (719 + 8192*q) = Tc (Fc 9 (719 + 8192*q)) from rfl, h9]
    simp only [Tc]
    rw [if_neg (by omega : ¬ (3077 + 34992*q) % 2 = 0)]
    omega
  have h11 : Fc 11 (719 + 8192*q) = 2308 + 26244*q := by
    rw [show Fc 11 (719 + 8192*q) = Tc (Fc 10 (719 + 8192*q)) from rfl, h10]
    simp only [Tc]
    rw [if_pos (by omega : (4616 + 52488*q) % 2 = 0)]
    omega
  have h12 : Fc 12 (719 + 8192*q) = 1154 + 13122*q := by
    rw [show Fc 12 (719 + 8192*q) = Tc (Fc 11 (719 + 8192*q)) from rfl, h11]
    simp only [Tc]
    rw [if_pos (by omega : (2308 + 26244*q) % 2 = 0)]
    omega
  have h13 : Fc 13 (719 + 8192*q) = 577 + 6561*q := by
    rw [show Fc 13 (719 + 8192*q) = Tc (Fc 12 (719 + 8192*q)) from rfl, h12]
    simp only [Tc]
    rw [if_pos (by omega : (1154 + 13122*q) % 2 = 0)]
    omega
  refine ⟨h13, ?_, ?_⟩
  · rw [h13]; omega
  · intro i hi
    have hcase : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    · rw [h12]; omega
