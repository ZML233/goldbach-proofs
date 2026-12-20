import Mathlib

theorem Conjectures.Goldbach.Hpj18aRunBudget : (by
  classical
  exact
    ∀ (L : ℕ) (r : ℕ → ℕ), 0 < r 0 → 0 < r L →
    let Z := ((Finset.range (L+1)).filter (fun i => r i = 0)).card
    let R := ((Finset.range L).filter (fun i => 0 < r i ∧ r (i+1) = 0)).card
    let E := ∑ i ∈ Finset.range L, (Nat.dist (r i) (r (i+1)))^2
    0 < Z → ∀ k : ℕ,
      (2*k+1)*(r 0+r L+2*(R-1)) ≤ E+k*(k+1)*(L-Z+R)) := by
  intro L r h0 _ Z R E hZ k
  have cnt (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
      ((Finset.range (n+1)).filter p).card =
        ((Finset.range n).filter p).card + if p n then 1 else 0 := by
    rw [Finset.range_add_one, Finset.filter_insert]
    split <;> simp [Finset.mem_filter]
  let z (n : ℕ) := ((Finset.range (n+1)).filter (fun i => r i = 0)).card
  let b (n : ℕ) := ((Finset.range n).filter (fun i => 0 < r i ∧ r (i+1) = 0)).card
  let d (n : ℕ) := Nat.dist (r n) (r (n+1))
  let v (n : ℕ) := ∑ i ∈ Finset.range n, d i
  let e (n : ℕ) := ∑ i ∈ Finset.range n, (d i)^2
  have zs (n : ℕ) : z (n+1) = z n + if r (n+1) = 0 then 1 else 0 :=
    cnt (fun i => r i = 0) (n+1)
  have bs (n : ℕ) : b (n+1) = b n + if 0 < r n ∧ r (n+1) = 0 then 1 else 0 :=
    cnt (fun i => 0 < r i ∧ r (i+1) = 0) n
  have vs (n : ℕ) : v (n+1) = v n + d n := Finset.sum_range_succ _ _
  have es (n : ℕ) : e (n+1) = e n + (d n)^2 := Finset.sum_range_succ _ _
  have zz : z 0 = 0 := by simp [z, Nat.ne_of_gt h0]
  have variation (n : ℕ) : z n ≤ n ∧
      (z n = 0 → b n = 0 ∧ 0 < r n ∧ r 0 ≤ v n + r n) ∧
      (0 < z n → 0 < b n ∧ r 0 + r n + 2*(b n-1) ≤ v n) := by
    induction n with
    | zero => simp [zz, b, v, h0]
    | succ n ih =>
      have hd : d n = (r n - r (n+1)) + (r (n+1) - r n) := rfl
      rw [zs, bs, vs]
      by_cases h : r (n+1) = 0
      · by_cases a : 0 < r n <;> simp only [if_pos h, a, h, and_self, false_and,
          if_true, if_false] <;> omega
      · simp only [if_neg h, h, and_false, if_false] <;> omega
  have cost (n : ℕ) : (2*k+1)*v n ≤ e n + k*(k+1)*(n-z n+b n) := by
    induction n with
    | zero => simp [v, e, b]
    | succ n ih =>
      have hz := (variation n).1
      have secant : (2*k+1)*d n ≤ (d n)^2 + k*(k+1) := by
        rcases le_or_gt (d n) k with h|h
        · nlinarith [Nat.sub_add_cancel h]
        · nlinarith [show k+1 ≤ d n by omega]
      rw [vs, es, Nat.mul_add]
      by_cases a : r n = 0 ∧ r (n+1) = 0
      · have w : n+1-z (n+1)+b (n+1) = n-z n+b n := by
          rw [zs, bs]
          simp [a.1, a.2]
        have hd : d n = 0 := by simp [d, a.1, a.2]
        simpa [w, hd] using ih
      · have w : n+1-z (n+1)+b (n+1) = n-z n+b n + 1 := by
          rw [zs, bs]
          split_ifs <;> omega
        rw [w, Nat.mul_add (k*(k+1)), Nat.mul_one]
        omega
  have h : r 0 + r L + 2*(b L-1) ≤ v L := ((variation L).2.2 hZ).2
  exact (Nat.mul_le_mul_left (2*k+1) h).trans (cost L)
