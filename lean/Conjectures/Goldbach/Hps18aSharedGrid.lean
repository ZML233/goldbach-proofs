import Mathlib

namespace Hps18aAux

lemma exists_nonneg_matrix (A B : Finset ℕ) (a b : ℕ → ℕ)
    (hsum : ∑ i∈A, a i = ∑ j∈B, b j) :
    ∃ M : ℕ → ℕ → ℕ,
      (∀ i∈A, ∑ j∈B, M i j = a i) ∧
      (∀ j∈B, ∑ i∈A, M i j = b j) := by
  classical
  have main : ∀ S : ℕ, ∀ (A B : Finset ℕ) (a b : ℕ → ℕ),
      (∑ i∈A, a i) = S → (∑ j∈B, b j) = S →
      ∃ M : ℕ → ℕ → ℕ,
        (∀ i∈A, ∑ j∈B, M i j = a i) ∧
        (∀ j∈B, ∑ i∈A, M i j = b j) := by
    intro S
    induction S using Nat.strong_induction_on with
    | ind S ih =>
        intro A B a b ha hb
        by_cases h0 : S = 0
        · have ha0 : ∑ i∈A, a i = 0 := by simpa [h0] using ha
          have hb0 : ∑ j∈B, b j = 0 := by simpa [h0] using hb
          refine ⟨fun _ _ => 0, ?_, ?_⟩
          · intro i hi
            have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => Nat.zero_le (a j))).mp ha0 i hi
            simp [hzero]
          · intro j hj
            have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => Nat.zero_le (b j))).mp hb0 j hj
            simp [hzero]
        · have hSpos : 0 < S := Nat.pos_of_ne_zero h0
          have hAsum_ne : ∑ i∈A, a i ≠ 0 := by omega
          have hBsum_ne : ∑ j∈B, b j ≠ 0 := by omega
          obtain ⟨i0, hi0A, hi0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hAsum_ne
          obtain ⟨j0, hj0B, hj0ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hBsum_ne
          have hi0pos : 0 < a i0 := Nat.pos_of_ne_zero hi0ne
          have hj0pos : 0 < b j0 := Nat.pos_of_ne_zero hj0ne
          let a' : ℕ → ℕ := fun i => if i = i0 then a i - 1 else a i
          let b' : ℕ → ℕ := fun j => if j = j0 then b j - 1 else b j
          have ha' : ∑ i∈A, a' i = S - 1 := by
            have hsplit := (Finset.add_sum_erase A a' hi0A).symm
            have herase : ∑ i∈A.erase i0, a' i = ∑ i∈A.erase i0, a i := by
              apply Finset.sum_congr rfl
              intro i hi
              have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
              simp [a', hne]
            rw [hsplit, herase]
            have ha0' : a' i0 = a i0 - 1 := by simp [a']
            rw [ha0']
            have hAeq := Finset.add_sum_erase A a hi0A
            rw [ha] at hAeq
            omega
          have hb' : ∑ j∈B, b' j = S - 1 := by
            have hsplit := (Finset.add_sum_erase B b' hj0B).symm
            have herase : ∑ j∈B.erase j0, b' j = ∑ j∈B.erase j0, b j := by
              apply Finset.sum_congr rfl
              intro j hj
              have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
              simp [b', hne]
            rw [hsplit, herase]
            have hb0' : b' j0 = b j0 - 1 := by simp [b']
            rw [hb0']
            have hBeq := Finset.add_sum_erase B b hj0B
            rw [hb] at hBeq
            omega
          obtain ⟨M', hM'row, hM'col⟩ := ih (S - 1) (by omega) A B a' b' ha' hb'
          let M : ℕ → ℕ → ℕ := fun i j => M' i j + if i = i0 ∧ j = j0 then 1 else 0
          refine ⟨M, ?_, ?_⟩
          · intro i hi
            have hsumind : ∑ j∈B, (if i = i0 ∧ j = j0 then (1:ℕ) else 0) = if i = i0 then 1 else 0 := by
              by_cases hii : i = i0
              · subst i
                simp [hj0B]
              · simp [hii]
            have hrow : ∑ j∈B, M i j = ∑ j∈B, M' i j + ∑ j∈B, (if i = i0 ∧ j = j0 then (1:ℕ) else 0) := by
              rw [← Finset.sum_add_distrib]
            rw [hrow, hM'row i hi, hsumind]
            by_cases hii : i = i0
            · have hai : 0 < a i := by rw [hii]; exact hi0pos
              have hval : a' i = a i - 1 := by simp [a', hii]
              rw [hval, if_pos hii]
              omega
            · have hval : a' i = a i := by simp [a', hii]
              rw [hval, if_neg hii]
              simp
          · intro j hj
            have hsumind : ∑ i∈A, (if i = i0 ∧ j = j0 then (1:ℕ) else 0) = if j = j0 then 1 else 0 := by
              by_cases hjj : j = j0
              · subst j
                simp [hi0A]
              · simp [hjj]
            have hcol : ∑ i∈A, M i j = ∑ i∈A, M' i j + ∑ i∈A, (if i = i0 ∧ j = j0 then (1:ℕ) else 0) := by
              rw [← Finset.sum_add_distrib]
            rw [hcol, hM'col j hj, hsumind]
            by_cases hjj : j = j0
            · have hbj : 0 < b j := by rw [hjj]; exact hj0pos
              have hval : b' j = b j - 1 := by simp [b', hjj]
              rw [hval, if_pos hjj]
              omega
            · have hval : b' j = b j := by simp [b', hjj]
              rw [hval, if_neg hjj]
              simp
  exact main (∑ i∈A, a i) A B a b rfl hsum.symm

private lemma exists_of_ge (A B : Finset ℕ) (r c : ℕ → ℤ)
    (hsum : ∑ i∈A, r i = ∑ j∈B, c j) (hA : A.Nonempty) (hB : B.Nonempty)
    (hRC : (∑ j∈B, |c j|) ≤ (∑ i∈A, |r i|)) :
    ∃ f : ℕ → ℕ → ℤ,
      (∀ i∈A, ∑ j∈B, f i j = r i) ∧
      (∀ j∈B, ∑ i∈A, f i j = c j) ∧
      (∑ i∈A, ∑ j∈B, |f i j|) = (∑ i∈A, |r i|) := by
  classical
  let rp : ℕ → ℕ := fun i => (r i).toNat
  let rn : ℕ → ℕ := fun i => (-r i).toNat
  let cp : ℕ → ℕ := fun j => (c j).toNat
  let cn : ℕ → ℕ := fun j => (-c j).toNat
  have hrval : ∀ i, r i = (rp i : ℤ) - (rn i : ℤ) := by
    intro i
    by_cases h : 0 ≤ r i
    · have h1 : (rp i : ℤ) = r i := by
        dsimp only [rp]
        exact Int.toNat_of_nonneg h
      have h2 : (rn i : ℤ) = 0 := by
        dsimp only [rn]
        rw [Int.toNat_of_nonpos (by omega)]
        simp
      rw [h1, h2]
      ring
    · have hlt : r i < 0 := lt_of_not_ge h
      have h1 : (rp i : ℤ) = 0 := by
        dsimp only [rp]
        rw [Int.toNat_of_nonpos (le_of_lt hlt)]
        simp
      have h2 : (rn i : ℤ) = -r i := by
        dsimp only [rn]
        exact Int.toNat_of_nonneg (by omega)
      rw [h1, h2]
      ring
  have hrabs : ∀ i, |r i| = (rp i : ℤ) + (rn i : ℤ) := by
    intro i
    by_cases h : 0 ≤ r i
    · have h1 : (rp i : ℤ) = r i := by
        dsimp only [rp]
        exact Int.toNat_of_nonneg h
      have h2 : (rn i : ℤ) = 0 := by
        dsimp only [rn]
        rw [Int.toNat_of_nonpos (by omega)]
        simp
      rw [abs_of_nonneg h, h1, h2]
      ring
    · have hlt : r i < 0 := lt_of_not_ge h
      have h1 : (rp i : ℤ) = 0 := by
        dsimp only [rp]
        rw [Int.toNat_of_nonpos (le_of_lt hlt)]
        simp
      have h2 : (rn i : ℤ) = -r i := by
        dsimp only [rn]
        exact Int.toNat_of_nonneg (by omega)
      rw [abs_of_neg hlt, h1, h2]
      ring
  have hcval : ∀ j, c j = (cp j : ℤ) - (cn j : ℤ) := by
    intro j
    by_cases h : 0 ≤ c j
    · have h1 : (cp j : ℤ) = c j := by
        dsimp only [cp]
        exact Int.toNat_of_nonneg h
      have h2 : (cn j : ℤ) = 0 := by
        dsimp only [cn]
        rw [Int.toNat_of_nonpos (by omega)]
        simp
      rw [h1, h2]
      ring
    · have hlt : c j < 0 := lt_of_not_ge h
      have h1 : (cp j : ℤ) = 0 := by
        dsimp only [cp]
        rw [Int.toNat_of_nonpos (le_of_lt hlt)]
        simp
      have h2 : (cn j : ℤ) = -c j := by
        dsimp only [cn]
        exact Int.toNat_of_nonneg (by omega)
      rw [h1, h2]
      ring
  have hcabs : ∀ j, |c j| = (cp j : ℤ) + (cn j : ℤ) := by
    intro j
    by_cases h : 0 ≤ c j
    · have h1 : (cp j : ℤ) = c j := by
        dsimp only [cp]
        exact Int.toNat_of_nonneg h
      have h2 : (cn j : ℤ) = 0 := by
        dsimp only [cn]
        rw [Int.toNat_of_nonpos (by omega)]
        simp
      rw [abs_of_nonneg h, h1, h2]
      ring
    · have hlt : c j < 0 := lt_of_not_ge h
      have h1 : (cp j : ℤ) = 0 := by
        dsimp only [cp]
        rw [Int.toNat_of_nonpos (le_of_lt hlt)]
        simp
      have h2 : (cn j : ℤ) = -c j := by
        dsimp only [cn]
        exact Int.toNat_of_nonneg (by omega)
      rw [abs_of_neg hlt, h1, h2]
      ring
  let Pr : ℕ := ∑ i∈A, rp i
  let Nr : ℕ := ∑ i∈A, rn i
  let Pc : ℕ := ∑ j∈B, cp j
  let Nc : ℕ := ∑ j∈B, cn j
  have hR : (∑ i∈A, |r i|) = (Pr : ℤ) + (Nr : ℤ) := by
    calc ∑ i∈A, |r i| = ∑ i∈A, ((rp i : ℤ) + (rn i : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hrabs i
      _ = (∑ i∈A, (rp i : ℤ)) + ∑ i∈A, (rn i : ℤ) := Finset.sum_add_distrib
      _ = (Pr : ℤ) + (Nr : ℤ) := by
          dsimp only [Pr, Nr]
          push_cast
          ring
  have hC : (∑ j∈B, |c j|) = (Pc : ℤ) + (Nc : ℤ) := by
    calc ∑ j∈B, |c j| = ∑ j∈B, ((cp j : ℤ) + (cn j : ℤ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hcabs j
      _ = (∑ j∈B, (cp j : ℤ)) + ∑ j∈B, (cn j : ℤ) := Finset.sum_add_distrib
      _ = (Pc : ℤ) + (Nc : ℤ) := by
          dsimp only [Pc, Nc]
          push_cast
          ring
  have hT : (∑ i∈A, r i) = (Pr : ℤ) - (Nr : ℤ) := by
    calc ∑ i∈A, r i = ∑ i∈A, ((rp i : ℤ) - (rn i : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hrval i
      _ = (∑ i∈A, (rp i : ℤ)) - ∑ i∈A, (rn i : ℤ) := by
          rw [Finset.sum_sub_distrib]
      _ = (Pr : ℤ) - (Nr : ℤ) := by
          dsimp only [Pr, Nr]
          push_cast
          ring
  have hTc : (∑ j∈B, c j) = (Pc : ℤ) - (Nc : ℤ) := by
    calc ∑ j∈B, c j = ∑ j∈B, ((cp j : ℤ) - (cn j : ℤ)) := by
          apply Finset.sum_congr rfl
          intro j hj
          exact hcval j
      _ = (∑ j∈B, (cp j : ℤ)) - ∑ j∈B, (cn j : ℤ) := by
          rw [Finset.sum_sub_distrib]
      _ = (Pc : ℤ) - (Nc : ℤ) := by
          dsimp only [Pc, Nc]
          push_cast
          ring
  have hRCint : (Pc : ℤ) + (Nc : ℤ) ≤ (Pr : ℤ) + (Nr : ℤ) := by
    rw [← hC, ← hR]
    exact hRC
  have hsumint : (Pr : ℤ) - (Nr : ℤ) = (Pc : ℤ) - (Nc : ℤ) := by
    rw [← hT, ← hTc]
    exact hsum
  have hNrge_int : (Nc : ℤ) ≤ (Nr : ℤ) := by omega
  have hNrge : Nc ≤ Nr := by exact_mod_cast hNrge_int
  have hPrNc : Pr + Nc = Pc + Nr := by
    have htmp : (Pr : ℤ) + (Nc : ℤ) = (Pc : ℤ) + (Nr : ℤ) := by omega
    exact_mod_cast htmp
  obtain ⟨b0, hb0B⟩ := hB
  let E : ℕ := Nr - Nc
  let q : ℕ → ℕ := fun j => cp j + if j = b0 then E else 0
  let s : ℕ → ℕ := fun j => cn j + if j = b0 then E else 0
  have hqsum : ∑ j∈B, q j = Pr := by
    have hsplit : ∑ j∈B, q j = (∑ j∈B, cp j) + ∑ j∈B, (if j = b0 then E else 0) := by
      rw [← Finset.sum_add_distrib]
    rw [hsplit]
    have hind : ∑ j∈B, (if j = b0 then E else 0) = E := by simp [hb0B]
    rw [hind]
    dsimp only [Pc, E]
    omega
  have hssum : ∑ j∈B, s j = Nr := by
    have hsplit : ∑ j∈B, s j = (∑ j∈B, cn j) + ∑ j∈B, (if j = b0 then E else 0) := by
      rw [← Finset.sum_add_distrib]
    rw [hsplit]
    have hind : ∑ j∈B, (if j = b0 then E else 0) = E := by simp [hb0B]
    rw [hind]
    dsimp only [Nc, E]
    omega
  obtain ⟨Fp, hFprow, hFpcol⟩ := exists_nonneg_matrix A B rp q (by rw [hqsum])
  obtain ⟨Fn, hFnrow, hFncol⟩ := exists_nonneg_matrix A B rn s (by rw [hssum])
  let f : ℕ → ℕ → ℤ := fun i j => (Fp i j : ℤ) - (Fn i j : ℤ)
  have hrow : ∀ i∈A, ∑ j∈B, f i j = r i := by
    intro i hi
    have h1 : ∑ j∈B, f i j = (∑ j∈B, (Fp i j : ℤ)) - ∑ j∈B, (Fn i j : ℤ) := by
      simp only [f, Finset.sum_sub_distrib]
    rw [h1]
    have h2 : (∑ j∈B, (Fp i j : ℤ)) = ((∑ j∈B, Fp i j : ℕ) : ℤ) := by
      push_cast
      ring
    have h3 : (∑ j∈B, (Fn i j : ℤ)) = ((∑ j∈B, Fn i j : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h2, h3, hFprow i hi, hFnrow i hi]
    exact (hrval i).symm
  have hcol : ∀ j∈B, ∑ i∈A, f i j = c j := by
    intro j hj
    have h1 : ∑ i∈A, f i j = (∑ i∈A, (Fp i j : ℤ)) - ∑ i∈A, (Fn i j : ℤ) := by
      simp only [f, Finset.sum_sub_distrib]
    rw [h1]
    have h2 : (∑ i∈A, (Fp i j : ℤ)) = ((∑ i∈A, Fp i j : ℕ) : ℤ) := by
      push_cast
      ring
    have h3 : (∑ i∈A, (Fn i j : ℤ)) = ((∑ i∈A, Fn i j : ℕ) : ℤ) := by
      push_cast
      ring
    rw [h2, h3, hFpcol j hj, hFncol j hj]
    have hqs : (q j : ℤ) - (s j : ℤ) = (cp j : ℤ) - (cn j : ℤ) := by
      dsimp only [q, s]
      split_ifs with h
      · push_cast
        ring
      · push_cast
        ring
    rw [hqs]
    exact (hcval j).symm
  have hcost_le : (∑ i∈A, ∑ j∈B, |f i j|) ≤ (∑ i∈A, |r i|) := by
    calc ∑ i∈A, ∑ j∈B, |f i j|
        ≤ ∑ i∈A, ((rp i : ℤ) + (rn i : ℤ)) := by
          apply Finset.sum_le_sum
          intro i hi
          calc ∑ j∈B, |f i j|
              ≤ ∑ j∈B, ((Fp i j : ℤ) + (Fn i j : ℤ)) := by
                apply Finset.sum_le_sum
                intro j hj
                dsimp only [f]
                rw [abs_le]
                constructor <;> omega
            _ = ((∑ j∈B, Fp i j : ℕ) : ℤ) + ((∑ j∈B, Fn i j : ℕ) : ℤ) := by
                rw [Finset.sum_add_distrib]
                push_cast
                ring
            _ = (rp i : ℤ) + (rn i : ℤ) := by
                rw [hFprow i hi, hFnrow i hi]
      _ = ∑ i∈A, |r i| := by
          apply Finset.sum_congr rfl
          intro i hi
          exact (hrabs i).symm
  have hcost_ge : (∑ i∈A, |r i|) ≤ ∑ i∈A, ∑ j∈B, |f i j| := by
    have h1 : (∑ i∈A, |r i|) = ∑ i∈A, |∑ j∈B, f i j| := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrow i hi]
    rw [h1]
    apply Finset.sum_le_sum
    intro i hi
    exact Finset.abs_sum_le_sum_abs (fun j => f i j) B
  have hcost : (∑ i∈A, ∑ j∈B, |f i j|) = (∑ i∈A, |r i|) := le_antisymm hcost_le hcost_ge
  exact ⟨f, hrow, hcol, hcost⟩

end Hps18aAux

open Hps18aAux in
theorem Conjectures.Goldbach.Hps18aSharedGrid : (by
  classical
  exact
    ∀ (A B : Finset ℕ) (r c : ℕ → ℤ),
      (∑ i ∈ A, r i) = (∑ j ∈ B, c j) →
      let ok := fun f : ℕ → ℕ → ℤ =>
        (∀ i ∈ A, (∑ j ∈ B, f i j) = r i) ∧ (∀ j ∈ B, (∑ i ∈ A, f i j) = c j)
      let cost := fun f : ℕ → ℕ → ℤ => ∑ i ∈ A, ∑ j ∈ B, |f i j|

      A.Nonempty → B.Nonempty →
      ∃ f, ok f ∧ cost f = max (∑ i ∈ A, |r i|) (∑ j ∈ B, |c j|) ∧
        ∀ g, ok g → cost f ≤ cost g) := by
  classical
  intro A B r c hsum
  dsimp only
  intro hA hB
  let R : ℤ := ∑ i∈A, |r i|
  let C : ℤ := ∑ j∈B, |c j|
  have lower : ∀ g : ℕ → ℕ → ℤ,
      (∀ i∈A, ∑ j∈B, g i j = r i) → (∀ j∈B, ∑ i∈A, g i j = c j) →
      max R C ≤ ∑ i∈A, ∑ j∈B, |g i j| := by
    intro g hr hc
    apply max_le
    · calc R = ∑ i∈A, |r i| := rfl
        _ = ∑ i∈A, |∑ j∈B, g i j| := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hr i hi]
        _ ≤ ∑ i∈A, ∑ j∈B, |g i j| := by
            apply Finset.sum_le_sum
            intro i hi
            exact Finset.abs_sum_le_sum_abs (fun j => g i j) B
    · calc C = ∑ j∈B, |c j| := rfl
        _ = ∑ j∈B, |∑ i∈A, g i j| := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hc j hj]
        _ ≤ ∑ j∈B, ∑ i∈A, |g i j| := by
            apply Finset.sum_le_sum
            intro j hj
            exact Finset.abs_sum_le_sum_abs (fun i => g i j) A
        _ = ∑ i∈A, ∑ j∈B, |g i j| := Finset.sum_comm
  rcases le_total C R with hCR | hRC
  · obtain ⟨f, hrow, hcol, hcost⟩ := exists_of_ge A B r c hsum hA hB hCR
    refine ⟨f, ⟨hrow, hcol⟩, ?_, ?_⟩
    · rw [hcost, max_eq_left hCR]
    · intro g hg
      have hl := lower g hg.1 hg.2
      rw [hcost]
      rwa [max_eq_left hCR] at hl
  · obtain ⟨g, hgrow, hgcol, hgcost⟩ := exists_of_ge B A c r hsum.symm hB hA hRC
    let f : ℕ → ℕ → ℤ := fun i j => g j i
    have hrow : ∀ i∈A, ∑ j∈B, f i j = r i := by
      intro i hi
      exact hgcol i hi
    have hcol : ∀ j∈B, ∑ i∈A, f i j = c j := by
      intro j hj
      exact hgrow j hj
    have hcost : (∑ i∈A, ∑ j∈B, |f i j|) = C := by
      calc ∑ i∈A, ∑ j∈B, |f i j| = ∑ i∈A, ∑ j∈B, |g j i| := rfl
        _ = ∑ j∈B, ∑ i∈A, |g j i| := Finset.sum_comm
        _ = C := hgcost
    refine ⟨f, ⟨hrow, hcol⟩, ?_, ?_⟩
    · rw [hcost, max_eq_right hRC]
    · intro h hh
      have hl := lower h hh.1 hh.2
      rw [hcost]
      rwa [max_eq_right hRC] at hl
