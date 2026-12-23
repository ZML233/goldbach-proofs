import Mathlib

namespace ExplorepEZeroCutRemAux

open Finset

private lemma chi_neg_one_cases {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1 : ZMod N) = 1 ∨ χ (-1 : ZMod N) = -1 := by
  have hsq : χ (-1 : ZMod N) ^ 2 = 1 := by rw [← map_pow]; norm_num
  exact sq_eq_one_iff.mp hsq

private lemma sum_all_chi {N : ℕ} [NeZero N] (a : (ZMod N)ˣ) :
    ∑ χ : DirichletCharacter ℂ N, χ (a : ZMod N) =
      if a = 1 then (N.totient : ℂ) else 0 := by
  have h := DirichletCharacter.sum_characters_eq ℂ (a : ZMod N)
  by_cases ha : a = 1
  · subst ha; simpa using h
  · have hne : (a : ZMod N) ≠ 1 := fun he => ha (Units.ext he)
    simpa [ha, hne] using h

private lemma chi_star_eq_inv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (a : (ZMod N)ˣ) :
    star (χ (a : ZMod N)) = χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  have h1 : χ (a : ZMod N) * χ ((a⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hnorm : ‖χ (a : ZMod N)‖ = 1 := by
    have hpow : χ (a : ZMod N) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hn : ‖χ (a : ZMod N)‖ ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hn
  have h2 : χ (a : ZMod N) * star (χ (a : ZMod N)) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h1) (h2.trans h1.symm)

private lemma sum_odd_chi_orth {N : ℕ} [NeZero N] {m k : ℕ}
    (hmN : m < N) (hkN : k < N) (hmk_lt : m + k < N) (hmk_pos : 0 < m + k)
    (hmc : m.Coprime N) (hkc : k.Coprime N) :
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    ∑ χ ∈ O, (χ (m : ZMod N) * star (χ (k : ZMod N))).re =
      if m = k then (N.totient : ℝ) / 2 else 0 := by
  classical
  intro O
  let um : (ZMod N)ˣ := ZMod.unitOfCoprime m hmc
  let uk : (ZMod N)ˣ := ZMod.unitOfCoprime k hkc
  have hsum_c : (∑ χ ∈ O, χ (m : ZMod N) * star (χ (k : ZMod N))) =
      if m = k then (N.totient : ℂ) / 2 else 0 := by
    have hfilt : (∑ χ ∈ O, χ (m : ZMod N) * star (χ (k : ZMod N))) =
        ∑ χ : DirichletCharacter ℂ N,
          ((1 - χ (-1 : ZMod N)) / 2) * (χ (m : ZMod N) * star (χ (k : ZMod N))) := by
      rw [sum_filter]
      refine sum_congr rfl fun χ _ => ?_
      rcases chi_neg_one_cases χ with h1 | hm1
      · rw [if_neg (by rw [h1]; norm_num), h1]; norm_num
      · rw [if_pos hm1, hm1]; norm_num
    rw [hfilt]
    have hexpand : ∀ χ : DirichletCharacter ℂ N,
        ((1 - χ (-1 : ZMod N)) / 2) * (χ (m : ZMod N) * star (χ (k : ZMod N))) =
        (1 / 2 : ℂ) * (χ ((um * uk⁻¹ : (ZMod N)ˣ) : ZMod N) -
          χ (((-1 : (ZMod N)ˣ) * um * uk⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
      intro χ
      rw [show (m : ZMod N) = (um : ZMod N) from rfl,
        show (k : ZMod N) = (uk : ZMod N) from rfl,
        chi_star_eq_inv χ uk, ← map_mul,
        show (um : ZMod N) * ((uk⁻¹ : (ZMod N)ˣ) : ZMod N) = ((um * uk⁻¹ : (ZMod N)ˣ) : ZMod N) from rfl]
      have hsub : (-1 : ZMod N) * ((um * uk⁻¹ : (ZMod N)ˣ) : ZMod N) =
          (((-1 : (ZMod N)ˣ) * um * uk⁻¹ : (ZMod N)ˣ) : ZMod N) := by
        simp [mul_assoc]
      calc (1 - χ (-1 : ZMod N)) / 2 * χ ((um * uk⁻¹ : (ZMod N)ˣ) : ZMod N)
          = (1 / 2 : ℂ) * (χ ((um * uk⁻¹ : (ZMod N)ˣ) : ZMod N) -
              χ (-1 : ZMod N) * χ ((um * uk⁻¹ : (ZMod N)ˣ) : ZMod N)) := by ring
        _ = (1 / 2 : ℂ) * (χ ((um * uk⁻¹ : (ZMod N)ˣ) : ZMod N) -
              χ (((-1 : (ZMod N)ˣ) * um * uk⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
            rw [← map_mul, hsub]
    simp_rw [hexpand]
    rw [← mul_sum, sum_sub_distrib, sum_all_chi, sum_all_chi]
    have hneq_neg : ((-1 : (ZMod N)ˣ) * um * uk⁻¹ : (ZMod N)ˣ) ≠ 1 := by
      intro heq
      have hz : (-1 : ZMod N) * (m : ZMod N) = (k : ZMod N) := by
        have h1 : ((-1 : (ZMod N)ˣ) * um * uk⁻¹) * uk = uk := by rw [heq, one_mul]
        rw [inv_mul_cancel_right] at h1
        simpa [um, uk] using congr_arg (fun u : (ZMod N)ˣ => (u : ZMod N)) h1
      have hz0 : ((m + k : ℕ) : ZMod N) = 0 := by push_cast; linear_combination -hz
      have hdvd : N ∣ m + k := (ZMod.natCast_eq_zero_iff (m + k) N).mp hz0
      have := Nat.le_of_dvd hmk_pos hdvd
      omega
    have heq_iff : (um * uk⁻¹ : (ZMod N)ˣ) = 1 ↔ m = k := by
      constructor
      · intro h
        have hz : (m : ZMod N) = (k : ZMod N) := by
          have h1 : (um * uk⁻¹) * uk = uk := by rw [h, one_mul]
          rw [inv_mul_cancel_right] at h1
          simpa [um, uk] using congr_arg (fun u : (ZMod N)ˣ => (u : ZMod N)) h1
        have hmod := (ZMod.natCast_eq_natCast_iff m k N).mp hz
        simpa [Nat.ModEq, Nat.mod_eq_of_lt hmN, Nat.mod_eq_of_lt hkN] using hmod
      · rintro rfl; simp [um, uk]
    rw [if_neg hneq_neg, sub_zero]
    by_cases hmk : m = k
    · rw [if_pos (heq_iff.mpr hmk), if_pos hmk]; ring
    · rw [if_neg (mt heq_iff.mp hmk), if_neg hmk]; simp
  have hre := congr_arg Complex.re hsum_c
  rw [Complex.re_sum] at hre
  rw [hre]; split_ifs <;> simp

private lemma main_sum_eq {N : ℕ} [NeZero N] :
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    (∑ χ ∈ O, X χ) = (N.totient : ℝ) / 2 * ∑ m ∈ I, (w m)^2 * v m * v (N-m) := by
  classical
  intro O I w v A B X
  have hexp : ∀ χ : DirichletCharacter ℂ N,
      X χ = ∑ m ∈ I, ∑ k ∈ I,
        (w m * v m) * (w k * v (N - k)) * (χ (m : ZMod N) * star (χ (k : ZMod N))).re := by
    intro χ
    dsimp only [X, A, B]
    rw [star_sum, sum_mul]
    simp_rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun m _ => sum_congr rfl fun k _ => ?_
    rw [show (((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)) *
        star (((w k * v (N - k) : ℝ) : ℂ) * χ (k : ZMod N)) =
        (((w m * v m) * (w k * v (N - k)) : ℝ) : ℂ) * (χ (m : ZMod N) * star (χ (k : ZMod N))) by
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring]
    exact Complex.re_ofReal_mul _ _
  simp_rw [hexp]
  rw [sum_comm]
  trans ∑ m ∈ I, ∑ k ∈ I,
      (w m * v m) * (w k * v (N - k)) *
        ∑ χ ∈ O, (χ (m : ZMod N) * star (χ (k : ZMod N))).re
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
  · rw [mul_sum]
    refine sum_congr rfl fun m hm => ?_
    have hmf := mem_filter.mp hm
    have hmN : m < N := mem_range.mp hmf.1
    have horth : ∀ k ∈ I,
        (∑ χ ∈ O, (χ (m : ZMod N) * star (χ (k : ZMod N))).re) =
        if m = k then (N.totient : ℝ) / 2 else 0 := by
      intro k hk
      have hkf := mem_filter.mp hk
      exact sum_odd_chi_orth hmN (mem_range.mp hkf.1) (by omega) (by omega) hmf.2.2.2 hkf.2.2.2
    rw [sum_congr rfl fun k hk => by rw [horth k hk]]
    simp only [mul_ite, mul_zero, sum_ite_eq, ite_eq_left hm]; ring

private lemma cs_finset {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := s) (f := f)

end ExplorepEZeroCutRemAux

theorem Conjectures.Goldbach.ExplorepEZeroCutRemoval : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let O := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
    let I := (Finset.range N).filter (fun m => 3*m > N ∧ 2*m < N ∧ m.Coprime N)
    let w := fun m : ℕ => (1 - (6*(m:ℝ)/(N:ℝ)-3)^2)^2
    let v := fun m : ℕ => if m.Prime then Real.log (m:ℝ) else 0
    let A := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v m : ℝ) : ℂ) * χ (m : ZMod N)
    let B := fun χ : DirichletCharacter ℂ N => ∑ m ∈ I, ((w m * v (N-m) : ℝ) : ℂ) * χ (m : ZMod N)
    let X := fun χ : DirichletCharacter ℂ N => (A χ * star (B χ)).re
    let M := ∑ χ ∈ O, X χ
    let g := fun χ : DirichletCharacter ℂ N => sInf (insert (1:ℝ) {t : ℝ | ∃ s : ℂ, 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0 ∧ t = |s.im| * Real.log (N:ℝ)})
    let L := fun t : ℝ => O.filter (fun χ => g χ ≤ t)
    let C := fun t : ℝ => ∑ χ ∈ L t, X χ
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p+q=N ∧ N < 3*p) →
    ∀ t : ℝ,
    (O.card:ℝ) * (C t)^2 ≤ ((L t).card:ℝ) * ((O \ L t).card:ℝ) * ∑ χ ∈ O, (X χ)^2) := by
  classical
  intro N _ _ _ O I w v A B X M g L C hno t
  have hM0 : M = 0 := by
    change ∑ χ ∈ O, X χ = 0
    rw [ExplorepEZeroCutRemAux.main_sum_eq]
    have hsum0 : ∑ m ∈ I, (w m) ^ 2 * v m * v (N - m) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      have hmf := Finset.mem_filter.mp hm
      by_cases hp : m.Prime
      · by_cases hq : (N - m).Prime
        · exact (hno ⟨m, N - m, hp, hq, by omega, by omega, hmf.2.1⟩).elim
        · dsimp [v]; rw [if_neg hq]; ring
      · dsimp [v]; rw [if_neg hp]; ring
    rw [hsum0, mul_zero]
  have hLsub : L t ⊆ O := Finset.filter_subset _ _
  have hsum_split : ∑ χ ∈ O, (X χ) ^ 2 = (∑ χ ∈ L t, (X χ) ^ 2) + ∑ χ ∈ O \ L t, (X χ) ^ 2 := by
    rw [← Finset.sum_sdiff hLsub, add_comm]
  have hX_rest : ∑ χ ∈ O \ L t, X χ = -C t := by
    have : M = C t + ∑ χ ∈ O \ L t, X χ := by
      dsimp only [M, C]; rw [← Finset.sum_sdiff hLsub, add_comm]
    linarith
  have hcs1 : (C t) ^ 2 ≤ ((L t).card : ℝ) * ∑ χ ∈ L t, (X χ) ^ 2 :=
    ExplorepEZeroCutRemAux.cs_finset (L t) X
  have hcs2 : (C t) ^ 2 ≤ ((O \ L t).card : ℝ) * ∑ χ ∈ O \ L t, (X χ) ^ 2 := by
    have h := ExplorepEZeroCutRemAux.cs_finset (O \ L t) X
    rw [hX_rest, neg_sq] at h; exact h
  have hcard : (O.card : ℝ) = ((L t).card : ℝ) + ((O \ L t).card : ℝ) := by
    have := Finset.card_sdiff_add_card_eq_card hLsub
    have hr : ((O \ L t).card : ℝ) + ((L t).card : ℝ) = (O.card : ℝ) := by exact_mod_cast this
    linarith
  rw [hcard, hsum_split]
  nlinarith [Nat.cast_nonneg (α := ℝ) (L t).card, Nat.cast_nonneg (α := ℝ) (O \ L t).card]
