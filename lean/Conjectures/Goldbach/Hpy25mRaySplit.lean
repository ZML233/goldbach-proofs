import Mathlib

theorem Conjectures.Goldbach.Hpy25mRaySplit : (by
  classical
  exact
    ∀ (n d : ℕ) (V : Fin n → Fin d → ℚ) (i j : Fin n), i ≠ j →
      ∀ t : ℚ, 0 < t → t < 1 →
      ∀ P : (Fin d → ℚ) → Prop,
      let good := fun W : Fin n → Fin d → ℚ =>
        ∀ a : Fin n → ℚ, (∀ k, 0 ≤ a k) → P (∑ k, a k • W k)
      let u := t • V i + (1-t) • V j
      (good V ↔ good (Function.update V i u) ∧ good (Function.update V j u))) := by
  classical
  intro n d V i j hij t ht ht₁ P good u
  have split (p q : Fin n) (hpq : p ≠ q) (f : Fin n → ℚ) :
      (∑ k, f k) = f p + f q + ∑ k ∈ ((Finset.univ : Finset (Fin n)).erase p).erase q, f k := by
    rw [← Finset.add_sum_erase _ f (Finset.mem_univ p),
      ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨Ne.symm hpq,Finset.mem_univ q⟩)]
    ring
  have combine (p q : Fin n) (hpq : p ≠ q) (A B : Fin n → Fin d → ℚ)
      (a b : Fin n → ℚ)
      (hpair : ∀ x, a p*A p x + a q*A q x = b p*B p x + b q*B q x)
      (hrest : ∀ k, k ≠ p → k ≠ q → ∀ x, a k*A k x = b k*B k x) :
      (∑ k, a k • A k) = ∑ k, b k • B k := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [split p q hpq, split p q hpq, hpair]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    exact hrest k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1 x
  let mix (p q : Fin n) (z : ℚ) := z • V p + (1-z) • V q
  have forward (p q : Fin n) (hpq : p ≠ q) (z : ℚ) (hz : 0 ≤ z) (hz₁ : z ≤ 1)
      (hV : good V) : good (Function.update V p (mix p q z)) := by
    intro a ha
    let c (k : Fin n) := if k=p then z*a p else if k=q then a q+(1-z)*a p else a k
    have hc (k : Fin n) : 0 ≤ c k := by
      dsimp [c]
      split_ifs
      · exact mul_nonneg hz (ha p)
      · exact add_nonneg (ha q) (mul_nonneg (sub_nonneg.mpr hz₁) (ha p))
      · exact ha k
    have hh : (∑ k, a k • (Function.update V p (mix p q z)) k) = ∑ k, c k • V k := by
      apply combine p q hpq
      · intro x
        simp [c,mix,Function.update_of_ne (Ne.symm hpq), hpq, Ne.symm hpq, smul_eq_mul]
        ring
      · intro k hkP hkQ x
        simp [c,hkP,hkQ,Function.update_of_ne hkP]
    rw [hh]
    exact hV c hc
  have backward (p q : Fin n) (hpq : p ≠ q) (z : ℚ) (hz : 0 < z) (a : Fin n → ℚ)
      (ha : ∀ k, 0 ≤ a k) (hcmp : (1-z)*a p ≤ z*a q)
      (hG : good (Function.update V p (mix p q z))) : P (∑ k, a k • V k) := by
    let c (k : Fin n) := if k=p then a p/z else if k=q then a q-(1-z)*(a p/z) else a k
    have hq : (1-z)*(a p/z) ≤ a q := by
      rw [show (1-z)*(a p/z) = ((1-z)*a p)/z by ring]
      exact (div_le_iff₀ hz).mpr (by simpa [mul_comm] using hcmp)
    have hc (k : Fin n) : 0 ≤ c k := by
      dsimp [c]
      split_ifs
      · exact div_nonneg (ha p) hz.le
      · exact sub_nonneg.mpr hq
      · exact ha k
    have hh : (∑ k, c k • (Function.update V p (mix p q z)) k) = ∑ k, a k • V k := by
      apply combine p q hpq
      · intro x
        simp [c,mix,Function.update_of_ne (Ne.symm hpq), hpq, Ne.symm hpq, smul_eq_mul]
        field_simp [ne_of_gt hz]
        <;> ring
      · intro k hkP hkQ x
        simp [c,hkP,hkQ,Function.update_of_ne hkP]
    rw [← hh]
    exact hG c hc
  have hSwap : mix j i (1-t) = u := by
    funext x
    simp [mix,u,smul_eq_mul,add_comm]
  constructor
  · intro h
    refine ⟨forward i j hij t ht.le ht₁.le h, ?_⟩
    rw [← hSwap]
    exact forward j i hij.symm (1-t) (by linarith) (by linarith) h
  · rintro ⟨hi,hj⟩ a ha
    by_cases hCmp : (1-t)*a i ≤ t*a j
    · exact backward i j hij t ht a ha hCmp hi
    · rw [← hSwap] at hj
      have hh : (1-(1-t))*a j ≤ (1-t)*a i := by simpa using (le_of_not_ge hCmp)
      exact backward j i hij.symm (1-t) (by linarith) a ha hh hj
