import Mathlib

namespace OddspecEntryExtractionAux

private lemma mkV_coeff_eq {F : Type*} [Field F] (P : Polynomial F) :
    ∑ i : Fin (P.natDegree + 1), Polynomial.C (P.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) = P := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i)]
  exact (Polynomial.as_sum_range_C_mul_X_pow P).symm

private lemma mkM_coeff_eq {F : Type*} [Field F] {Q : Polynomial F} (hQ : Q.Monic) :
    Polynomial.X ^ Q.natDegree +
      ∑ i : Fin Q.natDegree, Polynomial.C (Q.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) = Q := by
  rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (Q.coeff i) * Polynomial.X ^ i)]
  have hsum := (Polynomial.as_sum_range_C_mul_X_pow Q).symm
  rw [Finset.sum_range_succ] at hsum
  have hlead : Polynomial.C (Q.coeff Q.natDegree) * Polynomial.X ^ Q.natDegree =
      Polynomial.X ^ Q.natDegree := by
    have h1 : Q.coeff Q.natDegree = 1 := hQ.leadingCoeff
    rw [h1, map_one, one_mul]
  rw [hlead, add_comm] at hsum
  exact hsum

open scoped Classical in
private lemma entry_extract_aux {F : Type} [Field F] [Fintype F]
    (Kl : Polynomial F → Polynomial F → Polynomial F → ℂ)
    (hOp : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
        H ≠ 0 →
        IsCoprime (Polynomial.X ^ r + ∑ t : Fin r, Polynomial.C (Q t) * Polynomial.X ^ (t : ℕ)) H →
        r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
        ∀ f : (Fin j → F) → ℂ,
          (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter
              (fun m => (∑ t : Fin i, Polynomial.C (m t) * Polynomial.X ^ (t : ℕ)) ≠ 0),
            ‖∑ l : Fin j → F,
              (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
                  (fun c =>
                    (Polynomial.X ^ r + ∑ t : Fin r, Polynomial.C (Q t) * Polynomial.X ^ (t : ℕ)) ∣
                    (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
                Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))
                  (H * ∑ t : Fin i, Polynomial.C (m t) * Polynomial.X ^ (t : ℕ))
                  (∑ t : Fin j, Polynomial.C (l t) * Polynomial.X ^ (t : ℕ))) * f l‖ ^ 2) ≤
          C * ((Fintype.card F : ℝ)) ^ (2 * ((d : ℝ) +
            (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
            ∑ l : Fin j → F, ‖f l‖ ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (Q a b : Polynomial F) (d : ℕ), Q.Monic → Q.natDegree ≤ d → a ≠ 0 →
        a.natDegree + b.natDegree + 2 ≤ 2 * d →
        ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
            (fun c => Q ∣ (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
            Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ)) a b /
              (((Fintype.card F : ℝ) ^ d : ℂ))‖ ≤
          C * ((Fintype.card F : ℝ)) ^ ((((a.natDegree + 1 - Q.natDegree : ℕ) : ℝ) +
            ((b.natDegree + 1 - Q.natDegree : ℕ) : ℝ)) / 2 + ε * (d : ℝ)) := by
  classical
  intro ε hε
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos (α := F)
  rcases hOp ε hε with ⟨C, hC_pos, hC⟩
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC_pos, ?_⟩
  intro Q a b d hQ_monic hQd ha_ne hdeg
  set r : ℕ := Q.natDegree
  set i : ℕ := a.natDegree + 1
  set j : ℕ := b.natDegree + 1
  let Qv : Fin r → F := fun t => Q.coeff (t : ℕ)
  let mv : Fin i → F := fun t => a.coeff (t : ℕ)
  let lv : Fin j → F := fun t => b.coeff (t : ℕ)
  have hQv : Polynomial.X ^ r + ∑ t : Fin r, Polynomial.C (Qv t) * Polynomial.X ^ (t : ℕ) = Q :=
    mkM_coeff_eq hQ_monic
  have hmv : ∑ t : Fin i, Polynomial.C (mv t) * Polynomial.X ^ (t : ℕ) = a :=
    mkV_coeff_eq a
  have hlv : ∑ t : Fin j, Polynomial.C (lv t) * Polynomial.X ^ (t : ℕ) = b :=
    mkV_coeff_eq b
  let f : (Fin j → F) → ℂ := fun l => if l = lv then 1 else 0
  have hbound := hC r d i j Qv 1 one_ne_zero isCoprime_one_right hQd (by omega)
    (by simp only [Polynomial.natDegree_one]; omega) f
  have hf_norm : ∑ l : Fin j → F, ‖f l‖ ^ 2 = 1 := by
    have hpt : ∀ l : Fin j → F, ‖f l‖ ^ 2 = if l = lv then (1 : ℝ) else 0 := by
      intro l
      dsimp only [f]
      split_ifs <;> simp
    simp_rw [hpt]
    simp
  have hmv_mem : mv ∈ (Finset.univ : Finset (Fin i → F)).filter
      (fun m => (∑ t : Fin i, Polynomial.C (m t) * Polynomial.X ^ (t : ℕ)) ≠ 0) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [hmv]; exact ha_ne⟩
  have hsingle_le :=
    Finset.single_le_sum (f := fun m : Fin i → F =>
      ‖∑ l : Fin j → F,
        (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
            (fun c =>
              (Polynomial.X ^ r + ∑ t : Fin r, Polynomial.C (Qv t) * Polynomial.X ^ (t : ℕ)) ∣
              (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
          Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))
            (1 * ∑ t : Fin i, Polynomial.C (m t) * Polynomial.X ^ (t : ℕ))
            (∑ t : Fin j, Polynomial.C (l t) * Polynomial.X ^ (t : ℕ))) * f l‖ ^ 2)
      (fun _ _ => sq_nonneg _) hmv_mem
  have hinner :
      (∑ l : Fin j → F,
        (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
            (fun c =>
              (Polynomial.X ^ r + ∑ t : Fin r, Polynomial.C (Qv t) * Polynomial.X ^ (t : ℕ)) ∣
              (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
          Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))
            (1 * ∑ t : Fin i, Polynomial.C (mv t) * Polynomial.X ^ (t : ℕ))
            (∑ t : Fin j, Polynomial.C (l t) * Polynomial.X ^ (t : ℕ))) * f l) =
      ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
          (fun c => Q ∣ (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
        Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ)) a b := by
    have hpt : ∀ l : Fin j → F,
        (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
            (fun c =>
              (Polynomial.X ^ r + ∑ t : Fin r, Polynomial.C (Qv t) * Polynomial.X ^ (t : ℕ)) ∣
              (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
          Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))
            (1 * ∑ t : Fin i, Polynomial.C (mv t) * Polynomial.X ^ (t : ℕ))
            (∑ t : Fin j, Polynomial.C (l t) * Polynomial.X ^ (t : ℕ))) * f l =
        if l = lv then
          ∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
              (fun c =>
                (Polynomial.X ^ r + ∑ t : Fin r, Polynomial.C (Qv t) * Polynomial.X ^ (t : ℕ)) ∣
                (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
            Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))
              (1 * ∑ t : Fin i, Polynomial.C (mv t) * Polynomial.X ^ (t : ℕ))
              (∑ t : Fin j, Polynomial.C (l t) * Polynomial.X ^ (t : ℕ))
        else 0 := by
      intro l
      dsimp only [f]
      split_ifs <;> simp
    simp_rw [hpt]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, hQv, hmv, hlv]
  have hsq_le :
      ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
          (fun c => Q ∣ (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
          Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ)) a b‖ ^ 2 ≤
      C * q ^ (2 * ((d : ℝ) +
        (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) := by
    rw [hf_norm, mul_one] at hbound
    rw [← hinner]
    exact hsingle_le.trans hbound
  set E : ℝ := (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ)
  have hsqrt_le :
      ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
          (fun c => Q ∣ (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
          Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ)) a b‖ ≤
      Real.sqrt C * q ^ ((d : ℝ) + E) := by
    have hrhs_eq : C * q ^ (2 * ((d : ℝ) + E)) = (Real.sqrt C * q ^ ((d : ℝ) + E)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      congr 2
      push_cast
      ring
    rw [add_assoc] at hsq_le
    rw [hrhs_eq] at hsq_le
    exact le_of_sq_le_sq hsq_le (by positivity)
  rw [← Finset.sum_div, norm_div]
  have hnorm_qd : ‖(((q : ℂ) ^ d))‖ = q ^ d := by
    rw [show ((q : ℂ) ^ d) = ((q ^ d : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm_qd, div_le_iff₀ (by positivity)]
  calc
    ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter
        (fun c => Q ∣ (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ))),
        Kl (Polynomial.X ^ d + ∑ t : Fin d, Polynomial.C (c t) * Polynomial.X ^ (t : ℕ)) a b‖
        ≤ Real.sqrt C * q ^ ((d : ℝ) + E) := hsqrt_le
    _ = Real.sqrt C * (q ^ (d : ℝ) * q ^ E) := by rw [Real.rpow_add hq_pos]
    _ = Real.sqrt C * q ^ E * q ^ d := by rw [Real.rpow_natCast]; ring

end OddspecEntryExtractionAux

theorem Conjectures.TwinPrimes.OddspecEntryExtraction : (by
  classical
  exact ∀ (F : Type) [Field F] [Fintype F] (ψ : AddChar F ℂ),
      Odd (Fintype.card F) → ψ ≠ 1 →
      let q : ℝ := (Fintype.card F : ℝ)
      let mkV : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      let mkM : ∀ k : ℕ, (Fin k → F) → Polynomial F := fun k c =>
        Polynomial.X ^ k + mkV k c
      let resChar : Polynomial F → Polynomial F → ℂ := fun c A =>
        ψ ((A %ₘ c).coeff (c.natDegree - 1))
      let modInv : Polynomial F → Polynomial F → Polynomial F := fun x c =>
        if h : IsCoprime x c then h.choose else 0
      let Kl : Polynomial F → Polynomial F → Polynomial F → ℂ := fun c a b =>
        ∑ x ∈ (Finset.univ : Finset (Fin c.natDegree → F)).filter
          (fun x => IsCoprime (mkV c.natDegree x) c),
          resChar c (a * mkV c.natDegree x + b * modInv (mkV c.natDegree x) c)
(∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (r d i j : ℕ) (Q : Fin r → F) (H : Polynomial F),
          H ≠ 0 → IsCoprime (mkM r Q) H → r ≤ d → 1 ≤ i → i + j + H.natDegree ≤ 2 * d →
          ∀ f : (Fin j → F) → ℂ,
            (∑ m ∈ (Finset.univ : Finset (Fin i → F)).filter (fun m => mkV i m ≠ 0),
              ‖∑ l : Fin j → F,
                (∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => mkM r Q ∣ mkM d c),
                  Kl (mkM d c) (H * mkV i m) (mkV j l)) * f l‖ ^ 2) ≤
            C * q ^ (2 * ((d : ℝ) +
              (((i - r : ℕ) : ℝ) + ((j - r : ℕ) : ℝ)) / 2 + ε * (d : ℝ))) *
              ∑ l : Fin j → F, ‖f l‖ ^ 2) →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (Q a b : Polynomial F) (d : ℕ), Q.Monic → Q.natDegree ≤ d → a ≠ 0 →
          a.natDegree + b.natDegree + 2 ≤ 2*d →
          ‖∑ c ∈ (Finset.univ : Finset (Fin d → F)).filter (fun c => Q ∣ mkM d c),
              Kl (mkM d c) a b / (q ^ d : ℂ)‖ ≤
            C * q ^ ((((a.natDegree+1-Q.natDegree : ℕ) : ℝ) +
              ((b.natDegree+1-Q.natDegree : ℕ) : ℝ))/2 + ε * (d : ℝ)))) := by
  classical
  intro F _ _ ψ _ _ q mkV mkM resChar modInv Kl hOp
  exact OddspecEntryExtractionAux.entry_extract_aux Kl hOp
