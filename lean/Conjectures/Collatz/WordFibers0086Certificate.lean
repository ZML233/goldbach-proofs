namespace WordFibers0086

def sumNat : List Nat → Nat
  | [] => 0
  | a :: l => a + sumNat l

private theorem sumNat_eq_sum (l : List Nat) : sumNat l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [sumNat, ih]

def checkAll (xs : List Nat) : Bool :=
  let ys := xs.eraseDups
  Nat.beq ys.length 18 &&
  Nat.beq (xs.count 1) 10 &&
  ys.all (fun x => Nat.ble (xs.count x) 10) &&
  Nat.beq (sumNat (ys.map (fun a => (xs.count a) * ((xs.count a) - 1) / 2))) 383

private theorem checkAll_sound (xs : List Nat) (h : checkAll xs = true) :
    let ys := xs.eraseDups
    ys.length = 18 ∧ xs.count 1 = 10 ∧
    (∀ a : Nat, xs.count a ≤ 10) ∧
    (ys.map (fun a => (xs.count a) * ((xs.count a) - 1) / 2)).sum = 383 := by
  dsimp only [checkAll] at h
  simp only [Bool.and_eq_true] at h
  refine ⟨Nat.eq_of_beq_eq_true h.1.1.1, Nat.eq_of_beq_eq_true h.1.1.2, ?_, ?_⟩
  · intro a
    by_cases ha : a ∈ xs
    · have hys : a ∈ xs.eraseDups := List.mem_eraseDups.mpr ha
      have hmem := List.all_eq_true.mp h.1.2 a hys
      exact Nat.le_of_ble_eq_true hmem
    · have h0 : xs.count a = 0 := List.count_eq_zero.mpr ha
      omega
  · rw [← sumNat_eq_sum]
    exact Nat.eq_of_beq_eq_true h.2

end WordFibers0086

set_option maxHeartbeats 2000000 in
theorem Conjectures.Collatz.WordFibers0086Certificate : (by
  exact let ws : Nat → Nat → List Nat := fun k => Nat.rec (motive := fun _ => Nat → List Nat) (fun s => if s=0 then [0] else []) (fun j prev s => (List.range s).flatMap (fun i => (prev (s-(i+1))).map (fun a => (2^(i+1)*a + 3^j) % 27))) k; let xs := ws 4 11; let ys := xs.eraseDups; ys.length = 18 ∧ xs.count 1 = 10 ∧ (∀ a : Nat, xs.count a ≤ 10) ∧ (ys.map (fun a => (xs.count a) * ((xs.count a)-1) / 2)).sum = 383) := by
  intro ws xs ys
  exact WordFibers0086.checkAll_sound xs (by decide)
