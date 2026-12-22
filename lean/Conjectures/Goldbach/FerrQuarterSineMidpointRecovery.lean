import Mathlib

set_option maxHeartbeats 1500000 in
theorem Conjectures.Goldbach.FerrQuarterSineMidpointRecovery : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let X := Finset.Ico 1 (N / 2)
    let K := Finset.range N
    let P := fun x : ℕ => if x.Prime then (1 : ℝ) else 0
    let d := fun x : ℕ => P x - P (N-x)
    let S := fun (w : ℕ → ℝ) (k : ℕ) => ∑ x ∈ X, w x * d x * Real.sin (2 * Real.pi * (k:ℝ) * (x:ℝ) / (N:ℝ))
    4 ∣ N → ∀ u v : ℕ → ℝ,
    (∀ x ∈ X, Even x → u x = 0) → (∀ x ∈ X, Even x → v x = 0) →
    4 * (∑ k ∈ Finset.Ico 1 (N/4), S u k * S v k) + 2 * S u (N/4) * S v (N/4) =
      ∑ k ∈ K, S u k * S v k) := by
  classical
  intro N hn he X K P d S hd u v hu hv
  let m := N/4
  have eq : N = 2*m + 2*m := by unfold m;omega
  have pn : (N:ℝ) ≠ 0 := by positivity
  have h2 : (↑(2*m) : ℝ) * 2 = N := by exact_mod_cast (show 2*m*2 = N by omega)
  have shift (w : ℕ → ℝ) (hw : ∀ x ∈ X, Even x → w x = 0) (k : ℕ) :
      S w (2*m+k) = -S w k := by
    unfold S
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases ex : Even x
    · simp [hw x hx ex]
    have ox := Nat.not_even_iff_odd.mp ex
    rw [Nat.cast_add,show 2*Real.pi*((↑(2*m):ℝ)+k)*x/N =
      2*Real.pi*k*x/N + x*Real.pi by field_simp;linear_combination (x:ℝ)*h2,
      Real.sin_add_nat_mul_pi,ox.neg_one_pow]
    ring
  have refl (w : ℕ → ℝ) (hw : ∀ x ∈ X, Even x → w x = 0) (k : ℕ) (hk : k ≤ 2*m) :
      S w (2*m-k) = S w k := by
    unfold S
    apply Finset.sum_congr rfl
    intro x hx
    by_cases ex : Even x
    · simp [hw x hx ex]
    have ox := Nat.not_even_iff_odd.mp ex
    rw [Nat.cast_sub hk,show 2*Real.pi*((↑(2*m):ℝ)-k)*x/N =
      x*Real.pi - 2*Real.pi*k*x/N by field_simp;linear_combination (x:ℝ)*h2,
      Real.sin_nat_mul_pi_sub,ox.neg_one_pow]
    ring
  let F := fun k => S u k * S v k
  have h0 : F 0 = 0 := by simp [F,S]
  have full : (∑ k ∈ K, F k) = 2 * ∑ k ∈ Finset.range (2*m), F k := by
    unfold K
    rw [eq,Finset.sum_range_add,two_mul (∑ k ∈ Finset.range (2*m), F k)]
    apply congrArg ((∑ k ∈ Finset.range (2*m), F k) + ·)
    apply Finset.sum_congr rfl
    intro k _
    simp only [F,shift u hu,shift v hv,neg_mul_neg]
  have rev : (∑ k ∈ Finset.Ico 1 m, F k) = ∑ k ∈ Finset.Ico (m+1) (2*m), F k := by
    apply Finset.sum_bij (fun k _ => 2*m-k)
    · simp only [Finset.mem_Ico];intros;omega
    · simp only [Finset.mem_Ico];intros;omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨2*m-k,Finset.mem_Ico.mpr (by omega),by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      unfold F
      rw [refl u hu k (by omega),refl v hv k (by omega)]
  have hp : 1 ≤ m := by omega
  have hhalf : (∑ k ∈ Finset.range (2*m), F k) = 2 * (∑ k ∈ Finset.Ico 1 m, F k) + F m := by
    rw [← Nat.Ico_zero_eq_range,← Finset.sum_Ico_consecutive F (show 0 ≤ 1 by omega) (by omega),
        ← Finset.sum_Ico_consecutive F (show 1 ≤ m+1 by omega) (show m+1 ≤ 2*m by omega),
        Finset.sum_Ico_succ_top hp,← rev,Nat.Ico_zero_eq_range,Finset.sum_range_one,h0]
    ring
  change 4 * (∑ k ∈ Finset.Ico 1 m, F k) + 2 * S u m * S v m = ∑ k ∈ K, F k
  rw [full,hhalf]
  unfold F
  ring
