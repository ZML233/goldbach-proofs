import Mathlib

open scoped BigOperators
open Polynomial Finset

namespace Conjectures.Goldbach

theorem Hpz40vAmbiguity : (by
  classical
  exact
    ∀ M : Finset ℕ, M.Nonempty → (∀ m ∈ M, 0 < m) →
      let D := ∑ d ∈ M.biUnion Nat.divisors, Nat.totient d
      ∃ f g : ℕ → ℕ, f 0 = 0 ∧ g 0 = 1 ∧
        ∀ m ∈ M, ∀ r ∈ Finset.range m,
          (∑ i ∈ (Finset.range (D+1)).filter (fun i => i % m = r), f i) =
          (∑ i ∈ (Finset.range (D+1)).filter (fun i => i % m = r), g i)) := by
  classical
  intro M hM hpos
  dsimp only
  let U : Finset ℕ := M.biUnion Nat.divisors
  let D : ℕ := ∑ d ∈ U, Nat.totient d
  have hUpos : ∀ d ∈ U, 0 < d := by
    intro d hd
    rcases Finset.mem_biUnion.mp hd with ⟨m, hmM, hmd⟩
    exact Nat.pos_of_mem_divisors hmd
  have h1U : 1 ∈ U := by
    obtain ⟨m, hmM⟩ := hM
    have hm0 : m ≠ 0 := Nat.ne_of_gt (hpos m hmM)
    exact Finset.mem_biUnion.mpr ⟨m, hmM, Nat.mem_divisors.mpr ⟨one_dvd m, hm0⟩⟩
  let L : Polynomial ℤ := ∏ d ∈ U, Polynomial.cyclotomic d ℤ
  have hLdeg : L.natDegree = D := by
    dsimp [L, D]
    rw [Polynomial.natDegree_prod_of_monic U (fun d => Polynomial.cyclotomic d ℤ)
        (fun d _ => Polynomial.cyclotomic.monic d ℤ)]
    apply Finset.sum_congr rfl
    intro d _
    exact Polynomial.natDegree_cyclotomic d ℤ
  have hDpos : 0 < D := by
    dsimp [D]
    have hs : Nat.totient 1 ≤ ∑ d ∈ U, Nat.totient d :=
      Finset.single_le_sum (fun d _ => Nat.zero_le (Nat.totient d)) h1U
    exact lt_of_lt_of_le Nat.zero_lt_one hs
  have hL0 : L ≠ 0 := by
    intro hz
    have : L.natDegree = 0 := by simp [hz]
    omega
  have hprod0 : (∏ d ∈ U, (Polynomial.cyclotomic d ℤ).coeff 0) = -1 := by
    have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton (s := U) (i := 1)
      (f := fun d => (Polynomial.cyclotomic d ℤ).coeff 0) (by intro hnot; exact (hnot h1U).elim)
    rw [hsplit]
    have hrest : (∏ x ∈ U \ {1}, (Polynomial.cyclotomic x ℤ).coeff 0) = 1 := by
      apply Finset.prod_eq_one
      intro d hd
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hd
      have hdne : d ≠ 1 := hd.2
      have hdpos : 0 < d := hUpos d hd.1
      have hgt : 1 < d := by omega
      exact Polynomial.cyclotomic_coeff_zero ℤ hgt
    rw [hrest, mul_one]
    rw [Polynomial.cyclotomic_one]
    simp
  have hcoeff0 : L.coeff 0 = -1 := by
    dsimp [L]
    rw [Polynomial.coeff_zero_prod]
    exact hprod0
  let f : ℕ → ℕ := fun i => (L.coeff i).toNat
  let g : ℕ → ℕ := fun i => (-L.coeff i).toNat
  refine ⟨f, g, ?_, ?_, ?_⟩
  · dsimp [f]
    rw [hcoeff0]
    simp
  · dsimp [g]
    rw [hcoeff0]
    norm_num
  intro m hmM r hr
  have hmpos : 0 < m := hpos m hmM
  have hsubdiv : m.divisors ⊆ U := by
    intro d hd
    exact Finset.mem_biUnion.mpr ⟨m, hmM, hd⟩
  have hprod_dvd : (∏ d ∈ m.divisors, Polynomial.cyclotomic d ℤ) ∣ L := by
    dsimp [L]
    exact Finset.prod_dvd_prod_of_subset m.divisors U
      (fun d => Polynomial.cyclotomic d ℤ) hsubdiv
  have hXeq : Polynomial.X ^ m - (1 : Polynomial ℤ) = ∏ d ∈ m.divisors, Polynomial.cyclotomic d ℤ :=
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hmpos ℤ).symm
  have hdiv : (Polynomial.X ^ m - (1 : Polynomial ℤ)) ∣ L := by rwa [hXeq]
  obtain ⟨Q, hQ⟩ := hdiv
  have hm_ne : m ≠ 0 := Nat.ne_of_gt hmpos
  have hX0 : Polynomial.X ^ m - (1 : Polynomial ℤ) ≠ 0 := (Polynomial.monic_X_pow_sub_one hm_ne).ne_zero
  have hQ0 : Q ≠ 0 := by
    intro hQz
    apply hL0
    rw [hQ, hQz, mul_zero]
  have hdegX : (Polynomial.X ^ m - (1 : Polynomial ℤ)).natDegree = m := by
    simpa using (Polynomial.natDegree_X_pow_sub_C (R := ℤ) (n := m) (a := 1))
  have hm_le_D : m ≤ D := by
    calc
      m = ∑ d ∈ m.divisors, Nat.totient d := (Nat.sum_totient m).symm
      _ ≤ ∑ d ∈ U, Nat.totient d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubdiv (fun d _ _ => Nat.zero_le _)
      _ = D := rfl
  have hdegQ : Q.natDegree = D - m := by
    have hmul := Polynomial.natDegree_mul hX0 hQ0
    rw [← hQ, hLdeg, hdegX] at hmul
    omega
  have hcoeff (i : ℕ) : L.coeff i =
      (if m ≤ i then Q.coeff (i - m) else 0) - Q.coeff i := by
    rw [hQ, sub_mul, one_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
  let S : Finset ℕ := (Finset.range (D + 1)).filter (fun i => i % m = r)
  let T : Finset ℕ := S.filter (fun i => m ≤ i)
  let Vset : Finset ℕ := (Finset.range (D - m + 1)).filter (fun j => j % m = r)
  have hTsum : ∑ i ∈ T, Q.coeff (i - m) = ∑ j ∈ Vset, Q.coeff j := by
    refine Finset.sum_bij (fun i _ => i - m) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rcases hi with ⟨hiS, him⟩
      rw [Finset.mem_filter] at hiS
      rw [Finset.mem_filter]
      constructor
      · apply Finset.mem_range.mpr
        have hiD := Finset.mem_range.mp hiS.1
        omega
      · have hmod : (i - m) % m = i % m := by
          calc
            (i - m) % m = (i - m + m) % m := (Nat.add_mod_right (i - m) m).symm
            _ = i % m := by rw [Nat.sub_add_cancel him]
        exact hmod.trans hiS.2
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_filter] at hi₁ hi₂
      omega
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨j + m, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_filter]
      constructor
      · constructor
        · apply Finset.mem_range.mpr
          have hjlt := Finset.mem_range.mp hj.1
          omega
        · rw [Nat.add_mod_right]
          exact hj.2
      · omega
    · intro i _
      rfl
  have hVsubS : Vset ⊆ S := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_range.mpr (by have hjlt := Finset.mem_range.mp hj.1; omega), hj.2⟩
  have hSsum : ∑ j ∈ S, Q.coeff j = ∑ j ∈ Vset, Q.coeff j := by
    symm
    apply Finset.sum_subset hVsubS
    intro j hjS hjV
    rw [Finset.mem_filter] at hjS
    have hjle : j ≤ D := by
      have hjlt := Finset.mem_range.mp hjS.1
      omega
    have hjgt : D - m < j := by
      by_contra hle
      push Not at hle
      apply hjV
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr (by omega), hjS.2⟩
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hfirst : (∑ i ∈ S, (if m ≤ i then Q.coeff (i - m) else 0)) =
      ∑ j ∈ Vset, Q.coeff j := by
    rw [← Finset.sum_filter]
    change (∑ i ∈ T, Q.coeff (i - m)) = _
    exact hTsum
  have hsumQ : (∑ i ∈ S, L.coeff i) = 0 := by
    calc
      ∑ i ∈ S, L.coeff i = ∑ i ∈ S, ((if m ≤ i then Q.coeff (i - m) else 0) - Q.coeff i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcoeff i
      _ = (∑ i ∈ S, (if m ≤ i then Q.coeff (i - m) else 0)) - ∑ i ∈ S, Q.coeff i := by
        rw [Finset.sum_sub_distrib]
      _ = 0 := by rw [hfirst, hSsum, sub_self]
  have hFGcoeff (i : ℕ) : (f i : ℤ) - (g i : ℤ) = L.coeff i := by
    dsimp [f, g]
    by_cases h : 0 ≤ L.coeff i
    · rw [Int.toNat_of_nonneg h]
      have hneg : -L.coeff i ≤ 0 := neg_nonpos.mpr h
      rw [Int.toNat_of_nonpos hneg]
      ring
    · push Not at h
      have hpos : 0 ≤ -L.coeff i := le_of_lt (neg_pos.mpr h)
      have hnonpos : L.coeff i ≤ 0 := le_of_lt h
      rw [Int.toNat_of_nonpos hnonpos, Int.toNat_of_nonneg hpos]
      ring
  have hdiff : (∑ i ∈ S, (f i : ℤ)) = ∑ i ∈ S, (g i : ℤ) := by
    apply sub_eq_zero.mp
    rw [← Finset.sum_sub_distrib]
    have happly : (∑ i ∈ S, ((f i : ℤ) - (g i : ℤ))) = ∑ i ∈ S, L.coeff i := by
      apply Finset.sum_congr rfl
      intro i _
      exact hFGcoeff i
    rw [happly, hsumQ]
  exact_mod_cast hdiff

end Conjectures.Goldbach
