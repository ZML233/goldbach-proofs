theorem Conjectures.Collatz.DyadicDescent0089Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 3551+8192*q; F 13 n = 2845+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  intro T F q n
  have h0 : F 0 n = 3551 + 8192 * q := rfl
  have h1 : F 1 n = 5327 + 12288 * q := by
    change T (F 0 n) = _
    rw [h0]; dsimp only [T]
    have hm : (3551 + 8192 * q) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h2 : F 2 n = 7991 + 18432 * q := by
    change T (F 1 n) = _
    rw [h1]; dsimp only [T]
    have hm : (5327 + 12288 * q) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h3 : F 3 n = 11987 + 27648 * q := by
    change T (F 2 n) = _
    rw [h2]; dsimp only [T]
    have hm : (7991 + 18432 * q) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h4 : F 4 n = 17981 + 41472 * q := by
    change T (F 3 n) = _
    rw [h3]; dsimp only [T]
    have hm : (11987 + 27648 * q) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h5 : F 5 n = 26972 + 62208 * q := by
    change T (F 4 n) = _
    rw [h4]; dsimp only [T]
    have hm : (17981 + 41472 * q) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h6 : F 6 n = 13486 + 31104 * q := by
    change T (F 5 n) = _
    rw [h5]; dsimp only [T]
    have hm : (26972 + 62208 * q) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h7 : F 7 n = 6743 + 15552 * q := by
    change T (F 6 n) = _
    rw [h6]; dsimp only [T]
    have hm : (13486 + 31104 * q) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h8 : F 8 n = 10115 + 23328 * q := by
    change T (F 7 n) = _
    rw [h7]; dsimp only [T]
    have hm : (6743 + 15552 * q) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h9 : F 9 n = 15173 + 34992 * q := by
    change T (F 8 n) = _
    rw [h8]; dsimp only [T]
    have hm : (10115 + 23328 * q) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h10 : F 10 n = 22760 + 52488 * q := by
    change T (F 9 n) = _
    rw [h9]; dsimp only [T]
    have hm : (15173 + 34992 * q) % 2 ≠ 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h11 : F 11 n = 11380 + 26244 * q := by
    change T (F 10 n) = _
    rw [h10]; dsimp only [T]
    have hm : (22760 + 52488 * q) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h12 : F 12 n = 5690 + 13122 * q := by
    change T (F 11 n) = _
    rw [h11]; dsimp only [T]
    have hm : (11380 + 26244 * q) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  have h13 : F 13 n = 2845 + 6561 * q := by
    change T (F 12 n) = _
    rw [h12]; dsimp only [T]
    have hm : (5690 + 13122 * q) % 2 = 0 := by omega
    simp only [hm, ↓reduceIte]; omega
  refine ⟨h13, ?_, ?_⟩
  · rw [h13]; omega
  · intro i hi
    match i with
    | 0 => rw [h0]; omega
    | 1 => rw [h1]; omega
    | 2 => rw [h2]; omega
    | 3 => rw [h3]; omega
    | 4 => rw [h4]; omega
    | 5 => rw [h5]; omega
    | 6 => rw [h6]; omega
    | 7 => rw [h7]; omega
    | 8 => rw [h8]; omega
    | 9 => rw [h9]; omega
    | 10 => rw [h10]; omega
    | 11 => rw [h11]; omega
    | 12 => rw [h12]; omega
    | _ + 13 => omega
