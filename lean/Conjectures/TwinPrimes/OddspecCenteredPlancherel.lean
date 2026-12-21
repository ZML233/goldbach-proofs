import Mathlib

open Polynomial Finset

private theorem mkV_eq_zero_iff {F : Type} [Field F] (k : ℕ) (m : Fin k → F) :
    (∑ i : Fin k, Polynomial.C (m i) * Polynomial.X ^ (i : ℕ)) = 0 ↔ m = 0 := by
  constructor
  · intro h
    ext t
    have ht := congrArg (fun p : Polynomial F => p.coeff (t : ℕ)) h
    rw [finsetSum_coeff, coeff_zero] at ht
    rw [Finset.sum_eq_single t] at ht
    · simpa using ht
    · intro j _ hj
      simp only [coeff_C_mul_X_pow]
      split_ifs with htj
      · exact absurd (Fin.ext htj.symm) hj
      · rfl
    · intro htmem
      exact absurd (Finset.mem_univ t) htmem
  · intro h
    subst h
    simp

private theorem addChar_star_eq_neg {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hcard : 0 < Fintype.card F) (x : F) :
    star (ψ x) = ψ (-x) := by
  have hpow : (ψ x) ^ Fintype.card F = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
  have hnormpow : ‖ψ x‖ ^ Fintype.card F = 1 := by
    rw [← norm_pow, hpow, norm_one]
  have hnorm : ‖ψ x‖ = 1 := by
    have hge : 0 ≤ ‖ψ x‖ := norm_nonneg _
    exact (pow_eq_one_iff_of_nonneg hge hcard.ne').mp hnormpow
  have hmul1 : ψ x * star (ψ x) = 1 := by
    have hmc := Complex.mul_conj (ψ x)
    rw [Complex.star_def, hmc, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  have hmul2 : ψ x * ψ (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : ψ x ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmul2
    exact zero_ne_one hmul2
  exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)

private theorem addChar_sum_eq_prod {F : Type} [Field F] {ι : Type}
    (ψ : AddChar F ℂ) (s : Finset ι) (f : ι → F) :
    ψ (∑ t ∈ s, f t) = ∏ t ∈ s, ψ (f t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private theorem addChar_sum_eq_zero {F : Type} [Field F] [Fintype F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) : (∑ x : F, ψ x) = 0 := by
  have hex : ∃ a : F, ψ a ≠ 1 := by
    by_contra h
    push Not at h
    apply hψ
    ext a
    exact h a
  obtain ⟨a, ha⟩ := hex
  have hshift : ψ a * (∑ x : F, ψ x) = ∑ x : F, ψ x := by
    rw [Finset.mul_sum]
    have heq : (∑ x : F, ψ a * ψ x) = ∑ x : F, ψ (a + x) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      exact (AddChar.map_add_eq_mul ψ a x).symm
    rw [heq]
    exact Fintype.sum_equiv (Equiv.addLeft a) _ _ fun _ => rfl
  have h0 : (ψ a - 1) * (∑ x : F, ψ x) = 0 := by
    calc (ψ a - 1) * (∑ x : F, ψ x)
        = ψ a * (∑ x : F, ψ x) - ∑ x : F, ψ x := by ring
      _ = 0 := sub_eq_zero.mpr hshift
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)

private theorem addChar_mul_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (c : F) :
    (∑ x : F, ψ (c * x)) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  split_ifs with hc
  · subst hc
    simp [AddChar.map_zero_eq_one]
  · rw [Fintype.sum_equiv (Equiv.mulLeft₀ c hc) (fun x => ψ (c * x)) ψ fun _ => rfl]
    exact addChar_sum_eq_zero ψ hψ

private theorem addChar_vec_sum {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (i : ℕ) (u : Fin i → F) :
    (∑ m : Fin i → F, ψ (∑ t : Fin i, u t * m t)) =
      if u = 0 then ((Fintype.card F : ℂ) ^ i) else 0 := by
  have hexp : (∑ m : Fin i → F, ψ (∑ t : Fin i, u t * m t)) =
      ∑ m : Fin i → F, ∏ t : Fin i, ψ (u t * m t) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    exact addChar_sum_eq_prod ψ Finset.univ (fun t => u t * m t)
  rw [hexp, ← Fintype.prod_sum (fun t (x : F) => ψ (u t * x))]
  have hfac : (∏ t : Fin i, ∑ x : F, ψ (u t * x)) =
      ∏ t : Fin i, if u t = 0 then (Fintype.card F : ℂ) else 0 := by
    refine Finset.prod_congr rfl fun t _ => addChar_mul_sum ψ hψ (u t)
  rw [hfac]
  split_ifs with hu
  · subst hu
    simp
  · have hex : ∃ t : Fin i, u t ≠ 0 := by
      by_contra h
      push Not at h
      exact hu (funext h)
    obtain ⟨t, ht⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

theorem Conjectures.TwinPrimes.OddspecCenteredPlancherel : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let ft := fun (k : ℕ) (w : (Fin k → F) → ℂ) (x : Fin k → F) =>
        ∑ z : Fin k → F, ψ (∑ t, z t * x t) * w z
      ∀ (i : ℕ) (w : (Fin i → F) → ℂ),
        let mean := (∑ x, w x) / (q : ℂ)^i
        (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
          ‖ft i w m‖^2) = q^i * ∑ x, ‖w x - mean‖^2) := by
  classical
  intro F _ _ ψ hodd hψ q mkV _mkM ft i w mean
  have hcard : 0 < Fintype.card F := Nat.pos_of_ne_zero (Odd.pos hodd).ne'
  have hq0 : (q : ℂ) ≠ 0 := by
    change ((Fintype.card F : ℝ) : ℂ) ≠ 0
    exact_mod_cast hcard.ne'
  have hqi0 : (q : ℂ) ^ i ≠ 0 := pow_ne_zero i hq0
  have hnormSq : ∀ a : ℂ, ((‖a‖ : ℂ) ^ 2) = a * star a := fun a => by
    have h := Complex.mul_conj a
    rw [← Complex.star_def] at h
    rw [h, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hfull : (∑ m : Fin i → F, ‖ft i w m‖ ^ 2) = q ^ i * ∑ z : Fin i → F, ‖w z‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    calc (∑ m : Fin i → F, ((‖ft i w m‖ : ℂ) ^ 2))
        = ∑ m : Fin i → F, ft i w m * star (ft i w m) := by
          refine Finset.sum_congr rfl fun m _ => hnormSq (ft i w m)
      _ = ∑ m : Fin i → F, ∑ z₁ : Fin i → F, ∑ z₂ : Fin i → F,
            (w z₁ * star (w z₂)) * ψ (∑ t : Fin i, (z₁ t - z₂ t) * m t) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          change (∑ z₁ : Fin i → F, ψ (∑ t, z₁ t * m t) * w z₁) *
              star (∑ z₂ : Fin i → F, ψ (∑ t, z₂ t * m t) * w z₂) = _
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [star_mul', addChar_star_eq_neg ψ hcard]
          have hsub : (∑ t : Fin i, (z₁ t - z₂ t) * m t) =
              (∑ t : Fin i, z₁ t * m t) + -(∑ t : Fin i, z₂ t * m t) := by
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun t _ => by ring
          rw [hsub, AddChar.map_add_eq_mul]
          ring
      _ = ∑ z₁ : Fin i → F, ∑ z₂ : Fin i → F,
            (w z₁ * star (w z₂)) * ∑ m : Fin i → F, ψ (∑ t : Fin i, (z₁ t - z₂ t) * m t) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z₂ _ => ?_
          rw [← Finset.mul_sum]
      _ = ∑ z₁ : Fin i → F, ∑ z₂ : Fin i → F,
            (w z₁ * star (w z₂)) *
              (if (fun t => z₁ t - z₂ t) = 0 then (q : ℂ) ^ i else 0) := by
          refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
          rw [addChar_vec_sum ψ hψ i (fun t => z₁ t - z₂ t)]
          rfl
      _ = ∑ z₁ : Fin i → F, (w z₁ * star (w z₁)) * (q : ℂ) ^ i := by
          refine Finset.sum_congr rfl fun z₁ _ => ?_
          rw [Finset.sum_eq_single z₁]
          · have h0 : (fun t => z₁ t - z₁ t) = 0 := funext fun t => sub_self _
            rw [h0]
            simp
          · intro z₂ _ hne
            have hnz : (fun t => z₁ t - z₂ t) ≠ 0 := fun h0 =>
              hne (funext fun t => (sub_eq_zero.mp (congrFun h0 t)).symm)
            simp [hnz]
          · intro hmem
            exact absurd (Finset.mem_univ z₁) hmem
      _ = (q : ℂ) ^ i * ∑ z : Fin i → F, ((‖w z‖ : ℂ) ^ 2) := by
          rw [← Finset.sum_mul, mul_comm]
          congr 1
          refine Finset.sum_congr rfl fun z _ => (hnormSq (w z)).symm
  have hfilt : (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0) =
      Finset.univ.erase 0 := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    rw [not_iff_not]
    exact mkV_eq_zero_iff i m
  have hsplit : (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
      ‖ft i w m‖ ^ 2) + ‖ft i w 0‖ ^ 2 = q ^ i * ∑ z : Fin i → F, ‖w z‖ ^ 2 := by
    rw [hfilt, Finset.sum_erase_add _ _ (Finset.mem_univ 0), hfull]
  have hft0 : ft i w 0 = (q : ℂ) ^ i * mean := by
    change (∑ z : Fin i → F, ψ (∑ t, z t * 0) * w z) = (q : ℂ) ^ i * ((∑ x, w x) / (q : ℂ) ^ i)
    simp only [mul_zero, Finset.sum_const_zero, AddChar.map_zero_eq_one, one_mul]
    exact (mul_div_cancel₀ _ hqi0).symm
  have hrhs : q ^ i * ∑ x : Fin i → F, ‖w x - mean‖ ^ 2 =
      q ^ i * ∑ z : Fin i → F, ‖w z‖ ^ 2 - ‖ft i w 0‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    have hsum_w : (∑ x : Fin i → F, w x) = (q : ℂ) ^ i * mean := by
      change (∑ x : Fin i → F, w x) = (q : ℂ) ^ i * ((∑ x, w x) / (q : ℂ) ^ i)
      exact (mul_div_cancel₀ _ hqi0).symm
    have hsum_star : (∑ x : Fin i → F, star (w x)) = (q : ℂ) ^ i * star mean := by
      rw [← star_sum, hsum_w, star_mul']
      have hsq : star ((q : ℂ) ^ i) = (q : ℂ) ^ i := by
        rw [star_pow]
        have hsq1 : star (q : ℂ) = (q : ℂ) := by simp
        rw [hsq1]
      rw [hsq]
    have hcard_vec : (∑ _x : Fin i → F, (1 : ℂ)) = (q : ℂ) ^ i := by
      simp [q]
    calc (q : ℂ) ^ i * ∑ x : Fin i → F, ((‖w x - mean‖ : ℂ) ^ 2)
        = (q : ℂ) ^ i * ∑ x : Fin i → F, (w x - mean) * star (w x - mean) := by
          congr 1
          refine Finset.sum_congr rfl fun x _ => hnormSq (w x - mean)
      _ = (q : ℂ) ^ i * ((∑ x : Fin i → F, w x * star (w x)) -
            (∑ x : Fin i → F, w x) * star mean -
            mean * (∑ x : Fin i → F, star (w x)) +
            (∑ _x : Fin i → F, (1 : ℂ)) * (mean * star mean)) := by
          congr 1
          have hexp : ∀ x : Fin i → F, (w x - mean) * star (w x - mean) =
              w x * star (w x) - w x * star mean - mean * star (w x) + 1 * (mean * star mean) := by
            intro x
            rw [star_sub]
            ring
          simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
      _ = (q : ℂ) ^ i * (∑ x : Fin i → F, w x * star (w x)) -
            ((q : ℂ) ^ i * mean) * star ((q : ℂ) ^ i * mean) := by
          rw [hsum_w, hsum_star, hcard_vec]
          have hsq : star ((q : ℂ) ^ i) = (q : ℂ) ^ i := by
            rw [star_pow]
            simp
          rw [star_mul', hsq]
          ring
      _ = (q : ℂ) ^ i * ∑ z : Fin i → F, ((‖w z‖ : ℂ) ^ 2) - ((‖ft i w 0‖ : ℂ) ^ 2) := by
          rw [← hft0, hnormSq (ft i w 0)]
          congr 2
          refine Finset.sum_congr rfl fun z _ => (hnormSq (w z)).symm
  linarith
