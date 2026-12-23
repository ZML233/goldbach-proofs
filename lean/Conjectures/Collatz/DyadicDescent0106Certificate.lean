-- Compressed Collatz, affine viewpoint: N. Polson and V. Sokolov, CollatzProved.lean.
-- Related coefficient tests: DyadicLift0058.firstIff and CollatzLift.first_drop.
-- Here the test uses two ordinary starting values, without a symbolic parity trace.
namespace TwoOrbitD0106

def step (n : Nat) := if n % 2 = 0 then n / 2 else (3*n+1)/2
def F (k n : Nat) : Nat := Nat.rec n (fun _ x => step x) k

theorem advance (k n : Nat) : F (k+1) n = F k (step n) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg step ih

theorem affine (k a m : Nat) (hm : 2^k ∣ m) :
    ∃ d : Nat, ∀ q : Nat, F k (a + m*q) = F k a + d*q := by
  induction k generalizing a m with
  | zero => exact ⟨m, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := hm
    let s := 2^k*r
    have e : m = 2*s := by
      rw [hr, Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.mul_assoc]
    let b := if a % 2 = 0 then s else 3*s
    have eb : 2^k ∣ b := by
      unfold b s
      split
      · exact Nat.dvd_mul_right _ _
      · rw [Nat.mul_left_comm]; exact Nat.dvd_mul_right _ _
    have trans (q : Nat) : step (a + m*q) = step a + b*q := by
      rw [e, Nat.mul_assoc]
      unfold step b
      by_cases ha : a % 2 = 0
      · rw [ite_eq_left ha, ite_eq_left ha]; split <;> omega
      · rw [ite_eq_right ha, ite_eq_right ha, Nat.mul_assoc 3 s q]; split <;> omega
    obtain ⟨d,hd⟩ := ih (step a) b eb
    refine ⟨d, ?_⟩
    intro q
    rw [advance, trans, advance, hd]

theorem slope (a m b d : Nat) (h : ∀ q : Nat, a + m*q ≤ b + d*q) : m ≤ d := by
  by_cases he : m ≤ d
  · exact he
  · have hq := h (b+1)
    have hmul := Nat.mul_le_mul_right (b+1) (show d+1 ≤ m by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

theorem twoOrbitIff (k a m c d : Nat) (hm : 2^k ∣ m) :
    (F k a = c ∧ F k (a+m) = c+d ∧ c < a ∧ d ≤ m ∧
      (∀ i : Nat, i < k → a ≤ F i a ∧ F i a + m ≤ F i (a+m))) ↔
    (∀ q : Nat, let n := a+m*q; F k n = c+d*q ∧ F k n < n ∧
      (∀ i : Nat, i < k → n ≤ F i n)) := by
  have lines (i : Nat) (hi : i ≤ k) := affine i a m (Nat.dvd_trans (Nat.pow_dvd_pow 2 hi) hm)
  constructor
  · rintro ⟨h0,h1,hc,hd,hp⟩ q
    obtain ⟨t,ht⟩ := lines k (Nat.le_refl _)
    have he := ht 1
    rw [Nat.mul_one, Nat.mul_one, h0, h1] at he
    have et : t = d := by omega
    have last := ht q
    rw [et, h0] at last
    refine ⟨last, ?_, ?_⟩
    · rw [last]; exact Nat.add_lt_add_of_lt_of_le hc (Nat.mul_le_mul_right q hd)
    · intro i hi
      obtain ⟨u,hu⟩ := lines i (Nat.le_of_lt hi)
      have one := hu 1
      rw [Nat.mul_one, Nat.mul_one] at one
      obtain ⟨ha,hb⟩ := hp i hi
      rw [hu]
      exact Nat.add_le_add ha (Nat.mul_le_mul_right q (by omega))
  · intro h
    have h0 := h 0
    have h1 := (h 1).1
    dsimp only [Nat.mul_zero,Nat.add_zero] at h0
    rw [Nat.mul_one, Nat.mul_one] at h1
    refine ⟨h0.1,h1,by omega,?_,?_⟩
    · apply slope c d a m
      intro q
      rw [← (h q).1]; exact Nat.le_of_lt (h q).2.1
    · intro i hi
      obtain ⟨u,hu⟩ := lines i (Nat.le_of_lt hi)
      have le : m ≤ u := by
        apply slope a m (F i a) u
        intro q
        rw [← hu]; exact (h q).2.2 i hi
      have one := hu 1
      rw [Nat.mul_one, Nat.mul_one] at one
      exact ⟨h0.2.2 i hi, by omega⟩

end TwoOrbitD0106

theorem Conjectures.Collatz.DyadicDescent0106Certificate : (by
  exact let T := fun x : Nat => if x % 2 = 0 then x / 2 else (3*x+1)/2; let F := fun k x : Nat => Nat.rec x (fun _ y => T y) k; ∀ q : Nat, let n := 5103+8192*q; F 13 n = 4088+6561*q ∧ F 13 n < n ∧ (∀ i : Nat, i < 13 → n ≤ F i n)) := by
  exact (TwoOrbitD0106.twoOrbitIff 13 5103 8192 4088 6561 (by decide)).mp (by decide +kernel)
