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
  have hmod : (2 * (a + b * q) + 1) % 2 ≠ 0 := by omega
  simp
  have h2 : 3 * (2 * (a + b * q) + 1) + 1 = 2 * (3 * a + 2 + 3 * b * q) := by
    rw [Nat.mul_assoc]; omega
  rw [h2]
  omega

private theorem ddF_succ (k x : Nat) : ddF (k + 1) x = ddT (ddF k x) := rfl

theorem DyadicDescent0049Certificate :
by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 3143+4096*q; F 12 n = 1679+2187*q ∧ F 12 n < n ∧ (∀ i : Nat, i < 12 → n ≤ F i n) := by
  dsimp only
  intro q
  change ddF 12 (3143 + 4096 * q) = 1679 + 2187 * q ∧
    ddF 12 (3143 + 4096 * q) < 3143 + 4096 * q ∧
    (∀ i : Nat, i < 12 → 3143 + 4096 * q ≤ ddF i (3143 + 4096 * q))
  have h0 : ddF 0 (3143 + 4096 * q) = 3143 + 4096 * q := rfl
  have h1 : ddF 1 (3143 + 4096 * q) = 4715 + 6144 * q := by
    rw [ddF_succ, h0]; exact ddT_odd 1571 2048 q
  have h2 : ddF 2 (3143 + 4096 * q) = 7073 + 9216 * q := by
    rw [ddF_succ, h1]; exact ddT_odd 2357 3072 q
  have h3 : ddF 3 (3143 + 4096 * q) = 10610 + 13824 * q := by
    rw [ddF_succ, h2]; exact ddT_odd 3536 4608 q
  have h4 : ddF 4 (3143 + 4096 * q) = 5305 + 6912 * q := by
    rw [ddF_succ, h3]; exact ddT_even 5305 6912 q
  have h5 : ddF 5 (3143 + 4096 * q) = 7958 + 10368 * q := by
    rw [ddF_succ, h4]; exact ddT_odd 2652 3456 q
  have h6 : ddF 6 (3143 + 4096 * q) = 3979 + 5184 * q := by
    rw [ddF_succ, h5]; exact ddT_even 3979 5184 q
  have h7 : ddF 7 (3143 + 4096 * q) = 5969 + 7776 * q := by
    rw [ddF_succ, h6]; exact ddT_odd 1989 2592 q
  have h8 : ddF 8 (3143 + 4096 * q) = 8954 + 11664 * q := by
    rw [ddF_succ, h7]; exact ddT_odd 2984 3888 q
  have h9 : ddF 9 (3143 + 4096 * q) = 4477 + 5832 * q := by
    rw [ddF_succ, h8]; exact ddT_even 4477 5832 q
  have h10 : ddF 10 (3143 + 4096 * q) = 6716 + 8748 * q := by
    rw [ddF_succ, h9]; exact ddT_odd 2238 2916 q
  have h11 : ddF 11 (3143 + 4096 * q) = 3358 + 4374 * q := by
    rw [ddF_succ, h10]; exact ddT_even 3358 4374 q
  have h12 : ddF 12 (3143 + 4096 * q) = 1679 + 2187 * q := by
    rw [ddF_succ, h11]; exact ddT_even 1679 2187 q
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
