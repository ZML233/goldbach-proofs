import Mathlib

theorem Conjectures.Bsd.ClosureErSamTally : (by
  classical
  exact
    ∀ {A K : Type} [Fintype A] [Nonempty A] [Fintype K] [Nonempty K]
      (κ : ℕ → K → K → ℝ) (rank : K → ℕ)
      (stock : ℕ → A → K → ℝ) (band : K → K → ℝ) (pay : A → ℝ) (q m : ℕ) (b : ℝ),
      let avgA : (A → ℝ) → ℝ := fun f => (∑ a, f a) / (Fintype.card A : ℝ);
      let R : ℕ → (K → ℝ) → (K → ℝ) := fun n f i => ∑ j, κ n i j * f j;
      let v : ℕ → K → ℝ := fun n i => avgA (fun a => R ((q - n) * m) (stock n a) i);
      (∀ n i, ∑ j, κ n i j = 1) →
      (∀ n i j, 0 ≤ κ n i j) →
      (∀ i j, (j = i → κ 0 i j = 1) ∧ (j ≠ i → κ 0 i j = 0)) →
      (∀ n₁ n₂ i k, κ (n₁ + n₂) i k = ∑ j, κ n₁ i j * κ n₂ j k) →
      (∀ n i j, κ n i j ≠ 0 → rank j ≤ rank i) →
      (∀ a j i, rank j ≤ rank i → band j i ≤ stock 0 a i - stock 0 a j) →
      (∀ a i, stock 0 a i - stock q a i ≤ pay a) →
      (∀ j : Fin q, ∀ i, avgA (fun a => stock (j.val + 1) a i - R m (stock j.val a) i) ≤ b) →
      ∀ i, (v q i - v 0 i ≤ (q : ℝ) * b) ∧
        (avgA (fun a => stock 0 a i) - v q i ≤ avgA pay) ∧
        (R (q * m) (fun j => band j i) i ≤ avgA (fun a => stock 0 a i) - v 0 i) ∧
        (R (q * m) (fun j => band j i) i - avgA pay ≤ (q : ℝ) * b)) := by
  classical
  intro A K _ _ _ _ κ rank stock band pay q m b avg R v hsum hn hid hmul hr hb hp hc i
  let μ : ℕ → K → ℝ := fun n j => avg (fun a => stock n a j)
  have avgl (f g : A → ℝ) (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)
  have avgs (f g : A → ℝ) : avg (fun a => f a - g a) = avg f - avg g := by
    simp only [avg, Finset.sum_sub_distrib, sub_div]
  have average (t n : ℕ) (j : K) :
      avg (fun a => R t (stock n a) j) = R t (μ n) j := by
    simp only [avg,μ,R,← mul_div_assoc,Finset.mul_sum,← Finset.sum_div]
    rw [Finset.sum_comm]
  have lin (t : ℕ) (f g : K → ℝ) (c : ℝ)
      (h : ∀ j, κ t i j ≠ 0 → f j - g j ≤ c) : R t f i - R t g i ≤ c := by
    simp only [R,← Finset.sum_sub_distrib,← mul_sub]
    calc
      _ ≤ ∑ j, κ t i j * c := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hz : κ t i j = 0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (h j hz) (hn _ _ _)
      _ = c := by rw [← Finset.sum_mul,hsum,one_mul]
  have comp (t : ℕ) (f : K → ℝ) : R (t+m) f i = R t (R m f) i := by
    simp only [R,hmul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  have ve (n : ℕ) : v n i = R ((q-n)*m) (μ n) i := average _ _ _
  have hstep (n : ℕ) (hnq : n < q) : v (n+1) i - v n i ≤ b := by
    rw [ve,ve,show (q-n)*m = (q-(n+1))*m + m by
      rw [show q-n=q-(n+1)+1 by omega, Nat.add_mul,Nat.one_mul],comp]
    refine lin _ _ _ _ fun j _ => ?_
    have h := hc ⟨n,hnq⟩ j
    rw [avgs,average] at h
    exact h
  have htel (n : ℕ) (hnq : n ≤ q) : v n i - v 0 i ≤ (n:ℝ) * b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      linarith only [ih (by omega),hstep n hnq]
  have hq : v q i = μ q i := by
    rw [ve,Nat.sub_self,zero_mul]
    dsimp only [R]
    rw [Finset.sum_eq_single i]
    · rw [(hid i i).1 rfl,one_mul]
    · intro j _ hj
      rw [(hid i j).2 hj,zero_mul]
    · simp
  have payout : μ 0 i - v q i ≤ avg pay := by
    rw [hq]
    exact (avgs _ _).symm.le.trans (avgl _ _ (fun a => hp a i))
  have hband : R (q*m) (fun j => band j i) i ≤ μ 0 i - v 0 i := by
    rw [ve,Nat.sub_zero]
    apply le_sub_comm.mpr
    have aux (j : K) (hj : κ (q*m) i j ≠ 0) : μ 0 j ≤ μ 0 i - band j i := by
      apply le_sub_comm.mpr
      have h := avgl (fun _ => band j i) (fun a => stock 0 a i - stock 0 a j)
        (fun a => hb a j i (hr _ _ _ hj))
      rw [avgs] at h
      have hz : avg (fun _ => band j i) = band j i := by
        simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        field_simp
      rw [hz] at h
      exact h
    rw [le_sub_iff_add_le]
    simp only [R,← Finset.sum_add_distrib,← mul_add]
    apply le_trans (b := ∑ j, κ (q*m) i j * μ 0 i)
    · refine Finset.sum_le_sum fun j _ => ?_
      by_cases hz : κ (q*m) i j = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp (aux j hz)) (hn _ _ _)
    · rw [← Finset.sum_mul,hsum,one_mul]
  exact ⟨htel q le_rfl,payout,hband,by linarith only [htel q le_rfl,payout,hband]⟩
