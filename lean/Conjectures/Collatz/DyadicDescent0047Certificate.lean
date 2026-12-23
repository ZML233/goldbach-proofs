-- Independently formalized affine dyadic descent certificate
-- inspired by the affine remainder recurrence of Polson and Sokolov.

namespace Conjectures.Collatz

private def ddT (x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

private def ddF (k x : Nat) : Nat :=
  Nat.rec x (fun _ y => ddT y) k

private theorem ddT_even (a b q : Nat) :
    ddT (2 * a + (2 * b) * q) = a + b * q := by
  unfold ddT
  have h1 : 2 * a + (2 * b) * q = 2 * (a + b * q) := by
    rw [Nat.mul_assoc, ← Nat.mul_add]
  rw [h1]
  have hmod : (2 * (a + b * q)) % 2 = 0 := by omega
  simp [hmod]

private theorem ddT_odd (a b q : Nat) :
    ddT (2 * a + 1 + (2 * b) * q) = (3 * a + 2) + (3 * b) * q := by
  unfold ddT
  have h1 : 2 * a + 1 + (2 * b) * q = 2 * (a + b * q) + 1 := by
    rw [Nat.mul_assoc]; omega
  rw [h1]
  simp
  have h2 : 3 * (2 * (a + b * q) + 1) + 1 = 2 * (3 * a + 2 + 3 * b * q) := by
    rw [Nat.mul_assoc]; omega
  rw [h2]
  omega

private theorem ddF_succ (k x : Nat) : ddF (k + 1) x = ddT (ddF k x) := rfl

set_option maxHeartbeats 4000000 in
theorem DyadicDescent0047Certificate :
by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 2975+4096*q; F 12 n = 1589+2187*q ∧ F 12 n < n ∧ (∀ i : Nat, i < 12 → n ≤ F i n) := by
  dsimp only
  intro q
  change ddF 12 (2975 + 4096 * q) = 1589 + 2187 * q ∧
    ddF 12 (2975 + 4096 * q) < 2975 + 4096 * q ∧
    (∀ i : Nat, i < 12 → 2975 + 4096 * q ≤ ddF i (2975 + 4096 * q))
  have h0 : ddF 0 (2975 + 4096 * q) = 2975 + 4096 * q := rfl
  have h1 : ddF 1 (2975 + 4096 * q) = 4463 + 6144 * q := by
    rw [ddF_succ, h0]; exact ddT_odd 1487 2048 q
  have h2 : ddF 2 (2975 + 4096 * q) = 6695 + 9216 * q := by
    rw [ddF_succ, h1]; exact ddT_odd 2231 3072 q
  have h3 : ddF 3 (2975 + 4096 * q) = 10043 + 13824 * q := by
    rw [ddF_succ, h2]; exact ddT_odd 3347 4608 q
  have h4 : ddF 4 (2975 + 4096 * q) = 15065 + 20736 * q := by
    rw [ddF_succ, h3]; exact ddT_odd 5021 6912 q
  have h5 : ddF 5 (2975 + 4096 * q) = 22598 + 31104 * q := by
    rw [ddF_succ, h4]; exact ddT_odd 7532 10368 q
  have h6 : ddF 6 (2975 + 4096 * q) = 11299 + 15552 * q := by
    rw [ddF_succ, h5]; exact ddT_even 11299 15552 q
  have h7 : ddF 7 (2975 + 4096 * q) = 16949 + 23328 * q := by
    rw [ddF_succ, h6]; exact ddT_odd 5649 7776 q
  have h8 : ddF 8 (2975 + 4096 * q) = 25424 + 34992 * q := by
    rw [ddF_succ, h7]; exact ddT_odd 8474 11664 q
  have h9 : ddF 9 (2975 + 4096 * q) = 12712 + 17496 * q := by
    rw [ddF_succ, h8]; exact ddT_even 12712 17496 q
  have h10 : ddF 10 (2975 + 4096 * q) = 6356 + 8748 * q := by
    rw [ddF_succ, h9]; exact ddT_even 6356 8748 q
  have h11 : ddF 11 (2975 + 4096 * q) = 3178 + 4374 * q := by
    rw [ddF_succ, h10]; exact ddT_even 3178 4374 q
  have h12 : ddF 12 (2975 + 4096 * q) = 1589 + 2187 * q := by
    rw [ddF_succ, h11]; exact ddT_even 1589 2187 q
  refine ⟨h12, by omega, ?_⟩
  intro i hi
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
  | _ + 12 => omega

end Conjectures.Collatz
