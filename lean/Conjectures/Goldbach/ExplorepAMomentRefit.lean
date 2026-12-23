import Mathlib

theorem Conjectures.Goldbach.ExplorepAMomentRefit : (by
  classical
  exact
    ∀ N : ℕ, 8 ≤ N → Even N →
    let A := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime ∧ (m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b))
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m : ℝ)
    let B := A.filter (fun m => m.Prime)
    let M := fun k : ℕ => ∑ m ∈ A, (x m)^k
    ∀ (d : ℕ) (r w : Fin (d+1) → ℝ), Function.Injective r → (∀ i, 0 ≤ r i ∧ r i ≤ 1/2) → (∀ k : ℕ, k ≤ d → M k - (B.card : ℝ) = ∑ i, w i * (r i)^k) →
    let L := fun i : Fin (d+1) => ∏ j ∈ (Finset.univ.erase i), (1-r j)/(r i-r j)
    ((∃ v : Fin (d+1) → ℝ, (∀ i, 0 ≤ v i) ∧ ∀ k : ℕ, k ≤ d → M k = ∑ i, v i * (r i)^k) ↔ ∀ i, 0 ≤ w i + (B.card : ℝ)*L i)) := by
  classical
  intro N _ _ A x B M d r w hr _ hw L
  -- Lagrange basis polynomials
  let P : Fin (d + 1) → Polynomial ℝ := fun i =>
    ∏ j ∈ Finset.univ.erase i, Polynomial.C (r i - r j)⁻¹ * (Polynomial.X - Polynomial.C (r j))
  have hP_eval_self : ∀ i, (P i).eval (r i) = 1 := by
    intro i
    simp only [P, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : r i - r j ≠ 0 := sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hj).symm (hr h))
    exact inv_mul_cancel₀ hne
  have hP_eval_ne : ∀ i j, j ≠ i → (P i).eval (r j) = 0 := by
    intro i j hji
    simp only [P, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) ?_
    simp
  have hP_eval_one : ∀ i, (P i).eval 1 = L i := by
    intro i
    simp only [P, L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, div_eq_inv_mul]
  have hP_deg : ∀ i, (P i).natDegree ≤ d := by
    intro i
    calc (P i).natDegree
        ≤ ∑ j ∈ Finset.univ.erase i,
            (Polynomial.C (r i - r j)⁻¹ * (Polynomial.X - Polynomial.C (r j))).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          calc (Polynomial.C (r i - r j)⁻¹ * (Polynomial.X - Polynomial.C (r j))).natDegree
              ≤ (Polynomial.C (r i - r j)⁻¹).natDegree + (Polynomial.X - Polynomial.C (r j)).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + 1 := by
                gcongr
                · exact (Polynomial.natDegree_C _).le
                · exact (Polynomial.natDegree_X_sub_C_le _)
            _ = 1 := by norm_num
      _ = (Finset.univ.erase i).card := by simp
      _ = d := by simp [Finset.card_erase_of_mem]
  have eval_sum_coeff : ∀ (p : Polynomial ℝ) (t : ℝ), p.natDegree ≤ d →
      p.eval t = ∑ k ∈ Finset.range (d + 1), p.coeff k * t ^ k := by
    intro p t hp
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  constructor
  · rintro ⟨v, hv_nn, hv⟩ i
    have hdiff : ∀ k ∈ Finset.range (d + 1),
        ∑ j, (v j - w j) * (r j) ^ k = (B.card : ℝ) := by
      intro k hk
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 := hv k hkd
      have h2 := hw k hkd
      have hsum : ∑ j, (v j - w j) * (r j) ^ k = (∑ j, v j * (r j) ^ k) - ∑ j, w j * (r j) ^ k := by
        simp [sub_mul, Finset.sum_sub_distrib]
      rw [hsum, ← h1, ← h2]
      ring
    have heq : v i - w i = (B.card : ℝ) * L i := by
      calc v i - w i
          = ∑ j, (v j - w j) * (P i).eval (r j) := by
            rw [Finset.sum_eq_single i]
            · simp [hP_eval_self]
            · intro j _ hji; simp [hP_eval_ne i j hji]
            · intro hi; exact (hi (Finset.mem_univ i)).elim
        _ = ∑ j, (v j - w j) * ∑ k ∈ Finset.range (d + 1), (P i).coeff k * (r j) ^ k := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [eval_sum_coeff (P i) (r j) (hP_deg i)]
        _ = ∑ k ∈ Finset.range (d + 1), (P i).coeff k * ∑ j, (v j - w j) * (r j) ^ k := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ k ∈ Finset.range (d + 1), (P i).coeff k * (B.card : ℝ) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [hdiff k hk]
        _ = (B.card : ℝ) * ∑ k ∈ Finset.range (d + 1), (P i).coeff k * (1 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
        _ = (B.card : ℝ) * (P i).eval 1 := by
            rw [← eval_sum_coeff (P i) 1 (hP_deg i)]
        _ = (B.card : ℝ) * L i := by
            rw [hP_eval_one i]
    have hvi : v i = w i + (B.card : ℝ) * L i := by linarith
    rw [← hvi]
    exact hv_nn i
  · intro hnn
    refine ⟨fun i => w i + (B.card : ℝ) * L i, hnn, ?_⟩
    intro k hk
    have hL_sum : ∑ i, L i * (r i) ^ k = 1 := by
      let Q : Polynomial ℝ := (∑ i, Polynomial.C ((r i) ^ k) * P i) - Polynomial.X ^ k
      have hQ_deg : Q.natDegree ≤ d := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (Polynomial.natDegree_sum_le _ _).trans ?_
          refine Finset.sup_le fun i _ => ?_
          calc (Polynomial.C ((r i) ^ k) * P i).natDegree
              ≤ (Polynomial.C ((r i) ^ k)).natDegree + (P i).natDegree :=
                Polynomial.natDegree_mul_le
            _ ≤ 0 + d := Nat.add_le_add (Polynomial.natDegree_C _).le (hP_deg i)
            _ = d := zero_add d
        · rw [Polynomial.natDegree_X_pow]
          exact hk
      have hQ_eval : ∀ j, Q.eval (r j) = 0 := by
        intro j
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
        change (Polynomial.evalRingHom (r j)) (∑ i, Polynomial.C ((r i) ^ k) * P i) - (r j) ^ k = 0
        rw [map_sum]
        rw [Finset.sum_eq_single j]
        · simp [hP_eval_self]
        · intro i _ hij; simp [hP_eval_ne i j hij.symm]
        · intro hj; exact (hj (Finset.mem_univ j)).elim
      have hQ_zero : Q = 0 := by
        by_contra hne
        have hcard : (Finset.image r Finset.univ).card ≤ Q.roots.toFinset.card := by
          refine Finset.card_le_card fun t ht => ?_
          rcases Finset.mem_image.mp ht with ⟨j, _, rfl⟩
          exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hQ_eval j))
        have hroots : Q.roots.toFinset.card ≤ d :=
          (Multiset.toFinset_card_le Q.roots).trans ((Polynomial.card_roots' Q).trans hQ_deg)
        have himg : (Finset.image r Finset.univ).card = d + 1 := by
          rw [Finset.card_image_of_injective _ hr]
          simp
        omega
      have h1 : Q.eval 1 = 0 := by rw [hQ_zero]; simp
      have h1' : (∑ i, (r i) ^ k * L i) - 1 = 0 := by
        have := h1
        simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow] at this
        change (Polynomial.evalRingHom 1) (∑ i, Polynomial.C ((r i) ^ k) * P i) - 1 = 0 at this
        rw [map_sum] at this
        simpa [hP_eval_one] using this
      have : ∑ i, L i * (r i) ^ k = ∑ i, (r i) ^ k * L i :=
        Finset.sum_congr rfl fun i _ => mul_comm _ _
      linarith
    have hsum : ∑ i, (w i + (B.card : ℝ) * L i) * (r i) ^ k =
        (∑ i, w i * (r i) ^ k) + (B.card : ℝ) * ∑ i, L i * (r i) ^ k := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hsum, hL_sum, mul_one, ← hw k hk]
    ring
