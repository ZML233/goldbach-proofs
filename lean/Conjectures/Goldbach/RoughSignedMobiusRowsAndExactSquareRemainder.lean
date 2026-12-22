import Mathlib

theorem Conjectures.Goldbach.RoughSignedMobiusRowsAndExactSquareRemainder : (by
  classical
  exact
    ∀ (N : ℕ) (z : ℝ) (f : ℕ → ℝ) (a : ℝ), 2 ≤ z → 0 < a →
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let D : Finset ℕ := R.filter (fun d : ℕ => (d:ℝ) * z ≤ (N:ℝ))
    let U := fun d : ℕ => ∑ k ∈ R.filter (fun k => d*k < N),
      (ArithmeticFunction.moebius k : ℝ) * f (d*k)
    let r := fun d : ℕ => max 0 (-U d)
    let H := ∑ n ∈ R, (Real.log n - ArithmeticFunction.vonMangoldt n) * f n
    H = -(∑ d ∈ D, Real.log d * U d) ∧
    H + (∑ d ∈ D, ((d:ℝ)/(4*a) * (r d - 2*a*Real.log d/(d:ℝ))^2 +
      Real.log d * max 0 (U d))) =
      ∑ d ∈ D, (a * (Real.log d)^2/(d:ℝ) + (d:ℝ) * (r d)^2/(4*a))) := by
  classical
  intro N z f a hz ha R D U r H
  let P := (D ×ˢ R).filter (fun x => x.1*x.2 < N)
  let w (x : ℕ × ℕ) := Real.log x.1 * (ArithmeticFunction.moebius x.2 : ℝ) * f (x.1*x.2)
  have rough {n : ℕ} (hn : n ∈ R) := (Finset.mem_filter.mp hn).2
  have bounds {n : ℕ} (hn : n ∈ R) := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
  have down {n d : ℕ} (hn : n ∈ R) (hd : d ∣ n) (h : 2 ≤ d) : d ∈ R := by
    have b := bounds hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h,lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) b.2⟩,?_⟩
    intro p hp
    obtain ⟨u,v,_⟩ := Nat.mem_primeFactors.mp hp
    exact rough hn p (u.mem_primeFactors (v.trans hd) (by omega))
  have maps (x : ℕ × ℕ) (hx : x ∈ P) : x.1*x.2 ∈ R := by
    obtain ⟨m,l⟩ := Finset.mem_filter.mp hx
    obtain ⟨u,v⟩ := Finset.mem_product.mp m
    have t := (Finset.mem_filter.mp u).1
    have i := (bounds t).1
    have j := (bounds v).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨i.trans (Nat.le_mul_of_pos_right _ (by omega)),l⟩,?_⟩
    intro p hp
    obtain ⟨q,e,_⟩ := Nat.mem_primeFactors.mp hp
    rcases q.dvd_mul.mp e with g|g
    · exact rough t p (q.mem_primeFactors g (by omega))
    · exact rough v p (q.mem_primeFactors g (by omega))
  have row : (∑ d ∈ D, Real.log d * U d) = ∑ x ∈ P, w x := by
    unfold P
    rw [Finset.sum_filter (fun x : ℕ × ℕ => x.1*x.2 < N) w,Finset.sum_product]
    apply Finset.sum_congr rfl
    intro d _
    unfold U
    rw [Finset.sum_filter,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : d*k<N <;> simp [w,h,mul_assoc]
  have first : H = -(∑ d ∈ D, Real.log d * U d) := by
    rw [row,← Finset.sum_fiberwise_of_maps_to (g:=fun x : ℕ × ℕ => x.1*x.2) maps w, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨b,l⟩ := bounds hn
    have nn : n ≠ 0 := by omega
    have eq : (∑ x ∈ P.filter (fun x => x.1*x.2=n), w x) =
        ∑ x ∈ n.divisorsAntidiagonal.erase (n,1), w x := by
      apply Finset.sum_subset
      · intro x hx
        obtain ⟨m,e⟩ := Finset.mem_filter.mp hx
        have h := (bounds (Finset.mem_product.mp (Finset.mem_filter.mp m).1).2).1
        exact Finset.mem_erase.mpr ⟨fun g => by rw [g] at h; exact (by decide : ¬ 2 ≤ (1 : ℕ)) h,Nat.mem_divisorsAntidiagonal.mpr ⟨e,nn⟩⟩
      intro x hx notin
      obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hx
      have h := (Nat.mem_divisorsAntidiagonal.mp hm).1
      have nz : x.1 ≠ 0 ∧ x.2 ≠ 0 := mul_ne_zero_iff.mp (show x.1*x.2 ≠ 0 by rw [h]; exact nn)
      by_cases u : x.1 = 1
      · simp [w,u]
      have v : x.2 ≠ 1 := by
        intro g
        apply ne
        exact Prod.ext (by simpa [g] using h) g
      have hd := down hn (show x.1 ∣ n from ⟨x.2,h.symm⟩) (by omega)
      have hk := down hn (show x.2 ∣ n from ⟨x.1,by rw [mul_comm,h]⟩) (by omega)
      obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd v
      have zp := rough hk p (hp.mem_primeFactors pd nz.2)
      have zk : z ≤ (x.2 : ℝ) := zp.trans (by exact_mod_cast Nat.le_of_dvd (by omega) pd)
      have cost : (x.1 : ℝ)*z ≤ N := by
        refine (mul_le_mul_of_nonneg_left zk (Nat.cast_nonneg _)).trans ?_
        exact_mod_cast h.le.trans l.le
      exact (notin (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hd,cost⟩,hk⟩,h.trans_lt l⟩,h⟩)).elim
    have tot : (∑ x ∈ n.divisorsAntidiagonal, w x) = ArithmeticFunction.vonMangoldt n * f n := by
      rw [← ArithmeticFunction.log_mul_moebius_eq_vonMangoldt,ArithmeticFunction.mul_apply,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      unfold w
      rw [(Nat.mem_divisorsAntidiagonal.mp hx).1,ArithmeticFunction.log_apply,ArithmeticFunction.intCoe_apply]
    rw [eq,Finset.sum_erase_eq_sub (Nat.mem_divisorsAntidiagonal.mpr (show (n,1).1*(n,1).2=n ∧ n≠0 from ⟨mul_one _,nn⟩)),tot]
    simp [w,sub_mul]
  refine ⟨first,?_⟩
  rw [first,← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have dp := (bounds (Finset.mem_filter.mp hd).1).1
  have dn : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have mx : max 0 (U d) = U d + r d := by
    unfold r
    rcases le_total 0 (U d) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),add_zero]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),add_neg_cancel]
  rw [mx]
  field_simp
  ring
