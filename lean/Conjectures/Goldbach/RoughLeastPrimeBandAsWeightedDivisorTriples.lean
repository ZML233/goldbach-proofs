import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

theorem Conjectures.Goldbach.RoughLeastPrimeBandAsWeightedDivisorTriples : (by
  classical
  exact
    ∀ (n A B U V : ℕ) (w : ℕ → ℝ), 1 ≤ n → 1 ≤ A → A < B → B ≤ U → U ≤ V →
    (∀ k, 0 ≤ w k ∧ w k ≤ 1) → (∀ k, 1 ≤ k → k ≤ U → w k = 1) →
    (∀ k, V < k → w k = 0) →
    let m := n.minFac
    let P := fun r : ℕ => r.primeFactors.sup id
    let D := n.divisors.filter (fun r => Squarefree r ∧ A < P r ∧ P r ≤ B)
    let C := D.filter (fun r => m ∣ r ∧ m < P r ∧ U < r ∧ r ≤ V*m)
    let M := fun r : ℕ => (ArithmeticFunction.moebius r : ℝ)
    (if A < m ∧ m ≤ B then (1:ℝ) else 0) =
      -(∑ r ∈ D, M r * w r) - (∑ r ∈ C, M r * (w (r/m) - w r)) ∧
    ∀ r ∈ C,
      let p := P r
      let u := r/p
      let v := n/r
      p*u*v = n ∧ 1 < u ∧ Squarefree u ∧ P u < p ∧ u.minFac = m ∧
        U < B*u ∧ u < V ∧ n < B*V*v ∧ U*v < n) := by
  intro n A B U V w hn hA hAB hBU hUV _hw01 hw1 hw0 m P D C M
  have hn0 : n ≠ 0 := by omega
  by_cases hn1 : n = 1
  · have hm1 : m = 1 := by
      dsimp only [m]
      rw [hn1]
      exact Nat.minFac_one
    have hD_empty : D = ∅ := by
      ext r
      simp only [D, Finset.mem_filter, Nat.mem_divisors, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hr1, _⟩, _, hAP, _⟩
      rw [hn1] at hr1
      have hr_eq : r = 1 := Nat.eq_one_of_dvd_one hr1
      have hP0 : P r = 0 := by
        dsimp only [P]
        rw [hr_eq, Nat.primeFactors_one]
        rfl
      omega
    have hC_empty : C = ∅ := by
      ext r
      simp only [C, hD_empty, Finset.mem_filter, Finset.notMem_empty, false_and]
    have hcond : ¬ (A < m ∧ m ≤ B) := by omega
    refine ⟨?_, ?_⟩
    · simp only [hcond, ↓reduceIte, hD_empty, hC_empty, Finset.sum_empty]
      ring
    · intro r hr
      rw [hC_empty] at hr
      exact False.elim (Finset.notMem_empty r hr)
  · have hm_prime : m.Prime := Nat.minFac_prime hn1
    have hm_dvd_n : m ∣ n := Nat.minFac_dvd n
    have hm_pos : 0 < m := hm_prime.pos
    have hm_sq : Squarefree m := hm_prime.squarefree
    have hP_pos_mem : ∀ r : ℕ, 0 < P r → P r ∈ r.primeFactors := by
      intro r hPr
      have hne : r.primeFactors.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hP0 : P r = 0 := by
          dsimp only [P]
          rw [h]
          rfl
        omega
      obtain ⟨q, hq_mem, hq_eq⟩ := Finset.exists_mem_eq_sup r.primeFactors hne id
      change P r = q at hq_eq
      rw [hq_eq]
      exact hq_mem
    have hP_m : P m = m := by
      dsimp only [P]
      rw [hm_prime.primeFactors]
      simp only [Finset.sup_singleton, id_eq]
    have hm_le_pf : ∀ r q : ℕ, r ∣ n → q ∈ r.primeFactors → m ≤ q := by
      intro r q hrn hq
      rw [Nat.mem_primeFactors] at hq
      exact Nat.minFac_le_of_dvd hq.1.two_le (dvd_trans hq.2.1 hrn)
    have hD_basic : ∀ r ∈ D, r ∣ n ∧ r ≠ 0 ∧ Squarefree r ∧ A < P r ∧ P r ≤ B ∧
        (P r).Prime ∧ P r ∣ r ∧ m ≤ P r := by
      intro r hr
      simp only [D, Finset.mem_filter, Nat.mem_divisors] at hr
      obtain ⟨⟨hrn, _⟩, hr_sq, hAP, hPB⟩ := hr
      have hr0 : r ≠ 0 := ne_zero_of_dvd_ne_zero hn0 hrn
      have hPmem : P r ∈ r.primeFactors := hP_pos_mem r (by omega)
      have hPpf := (Nat.mem_primeFactors.mp hPmem)
      exact ⟨hrn, hr0, hr_sq, hAP, hPB, hPpf.1, hPpf.2.1, hm_le_pf r (P r) hrn hPmem⟩
    refine ⟨?_, ?_⟩
    · let D_div := D.filter (fun r => m ∣ r)
      let D_not := D.filter (fun r => ¬ m ∣ r)
      let D_mul := D_div.filter (fun r => m < P r)
      let D_eq := D_div.filter (fun r => ¬ m < P r)
      have hsplit1 : ∑ r ∈ D_div, M r * w r + ∑ r ∈ D_not, M r * w r = ∑ r ∈ D, M r * w r :=
        Finset.sum_filter_add_sum_filter_not D (fun r => m ∣ r) (fun r => M r * w r)
      have hsplit2 : ∑ r ∈ D_mul, M r * w r + ∑ r ∈ D_eq, M r * w r = ∑ r ∈ D_div, M r * w r :=
        Finset.sum_filter_add_sum_filter_not D_div (fun r => m < P r) (fun r => M r * w r)
      have hbij : ∑ s ∈ D_not, M s * w s = ∑ r ∈ D_mul, (-M r * w (r / m)) := by
        refine Finset.sum_bij (fun s _ => s * m) ?_ ?_ ?_ ?_
        · intro s hs
          simp only [D_not, Finset.mem_filter] at hs
          obtain ⟨hsD, hm_ndvd_s⟩ := hs
          obtain ⟨hsn, hs0, hs_sq, hAPs, hPsB, hPs_prime, hPs_dvd_s, hm_le_Ps⟩ := hD_basic s hsD
          have hcop : m.Coprime s := hm_prime.coprime_iff_not_dvd.mpr hm_ndvd_s
          have hsm_dvd_n : s * m ∣ n := by
            rw [mul_comm]
            exact hcop.mul_dvd_of_dvd_of_dvd hm_dvd_n hsn
          have hsm0 : s * m ≠ 0 := Nat.mul_ne_zero hs0 hm_prime.ne_zero
          have hsm_sq : Squarefree (s * m) := by
            intro x hx
            by_cases hx1 : x = 1
            · rw [hx1]
              exact isUnit_one
            · have hx0 : x ≠ 0 := by
                intro h0
                rw [h0, zero_mul] at hx
                exact hsm0 (zero_dvd_iff.mp hx)
              let q := x.minFac
              have hq_prime : q.Prime := Nat.minFac_prime hx1
              have hq_dvd_x : q ∣ x := Nat.minFac_dvd x
              have hqq_dvd : q * q ∣ s * m := dvd_trans (mul_dvd_mul hq_dvd_x hq_dvd_x) hx
              have hq_dvd_sm : q ∣ s * m := dvd_trans (dvd_mul_right q q) hqq_dvd
              rcases hq_prime.dvd_mul.mp hq_dvd_sm with hq_dvd_s | hq_dvd_m
              · have hq_ndvd_m : ¬ q ∣ m := by
                  intro hqm
                  rcases (hm_prime.eq_one_or_self_of_dvd q hqm) with h1 | hqm_eq
                  · exact hq_prime.ne_one h1
                  · rw [hqm_eq] at hq_dvd_s
                    exact hm_ndvd_s hq_dvd_s
                have hq_cop_m : q.Coprime m := hq_prime.coprime_iff_not_dvd.mpr hq_ndvd_m
                have hqq_cop_m : (q * q).Coprime m := hq_cop_m.mul_left hq_cop_m
                have hqq_dvd_s : q * q ∣ s := hqq_cop_m.dvd_of_dvd_mul_right hqq_dvd
                exact False.elim (hq_prime.ne_one (Nat.isUnit_iff.mp (hs_sq q hqq_dvd_s)))
              · rcases (hm_prime.eq_one_or_self_of_dvd q hq_dvd_m) with h1 | hqm_eq
                · exact False.elim (hq_prime.ne_one h1)
                · rw [hqm_eq] at hqq_dvd
                  have hm_dvd_s : m ∣ s := (Nat.mul_dvd_mul_iff_right hm_pos).mp hqq_dvd
                  exact False.elim (hm_ndvd_s hm_dvd_s)
          have hP_sm : P (s * m) = P s := by
            apply le_antisymm
            · apply Finset.sup_le
              intro q hq
              rw [Nat.mem_primeFactors] at hq
              rcases hq.1.dvd_mul.mp hq.2.1 with hqs | hqm
              · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq.1, hqs, hs0⟩)
              · rcases hm_prime.eq_one_or_self_of_dvd q hqm with h1 | hqm_eq
                · exact False.elim (hq.1.ne_one h1)
                · rw [hqm_eq]
                  exact hm_le_Ps
            · apply Finset.sup_le
              intro q hq
              rw [Nat.mem_primeFactors] at hq
              exact Finset.le_sup (f := id)
                (Nat.mem_primeFactors.mpr ⟨hq.1, dvd_mul_of_dvd_left hq.2.1 m, hsm0⟩)
          have hm_lt_Ps : m < P s := by
            have hne : P s ≠ m := by
              intro hEq
              rw [hEq] at hPs_dvd_s
              exact hm_ndvd_s hPs_dvd_s
            omega
          simp only [D_mul, D_div, D, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨⟨⟨hsm_dvd_n, hn0⟩, hsm_sq, by rw [hP_sm]; exact hAPs, by rw [hP_sm]; exact hPsB⟩,
            dvd_mul_left m s⟩, by rw [hP_sm]; exact hm_lt_Ps⟩
        · intro s₁ _ s₂ _ h
          exact Nat.eq_of_mul_eq_mul_right hm_pos h
        · intro r hr
          simp only [D_mul, D_div, Finset.mem_filter] at hr
          obtain ⟨⟨hrD, hm_dvd_r⟩, hm_lt_Pr⟩ := hr
          obtain ⟨hrn, hr0, hr_sq, hAPr, hPrB, hPr_prime, hPr_dvd_r, _⟩ := hD_basic r hrD
          refine ⟨r / m, ?_, Nat.div_mul_cancel hm_dvd_r⟩
          have hrm_eq : r / m * m = r := Nat.div_mul_cancel hm_dvd_r
          have hs_dvd_r : r / m ∣ r := ⟨m, hrm_eq.symm⟩
          have hs_dvd_n : r / m ∣ n := dvd_trans hs_dvd_r hrn
          have hs0 : r / m ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at hrm_eq
            exact hr0 hrm_eq.symm
          have hs_sq : Squarefree (r / m) := fun x hx => hr_sq x (dvd_trans hx hs_dvd_r)
          have hm_ndvd_s : ¬ m ∣ r / m := by
            intro hms
            have hmm_dvd_r : m * m ∣ r := by
              rw [← hrm_eq]
              exact mul_dvd_mul_right hms m
            exact hm_prime.ne_one (Nat.isUnit_iff.mp (hr_sq m hmm_dvd_r))
          have hP_s : P (r / m) = P r := by
            apply le_antisymm
            · apply Finset.sup_le
              intro q hq
              rw [Nat.mem_primeFactors] at hq
              exact Finset.le_sup (f := id)
                (Nat.mem_primeFactors.mpr ⟨hq.1, dvd_trans hq.2.1 hs_dvd_r, hr0⟩)
            · have hPr_dvd_sm : P r ∣ r / m * m := by
                rw [hrm_eq]
                exact hPr_dvd_r
              have hPr_dvd_s : P r ∣ r / m := by
                rcases hPr_prime.dvd_mul.mp hPr_dvd_sm with h1 | h2
                · exact h1
                · have hle : P r ≤ m := Nat.le_of_dvd hm_pos h2
                  omega
              exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hPr_prime, hPr_dvd_s, hs0⟩)
          simp only [D_not, D, Finset.mem_filter, Nat.mem_divisors]
          exact ⟨⟨⟨hs_dvd_n, hn0⟩, hs_sq, by rw [hP_s]; exact hAPr, by rw [hP_s]; exact hPrB⟩,
            hm_ndvd_s⟩
        · intro s hs
          simp only [D_not, Finset.mem_filter] at hs
          have hcop : s.Coprime m := (hm_prime.coprime_iff_not_dvd.mpr hs.2).symm
          have hM_sm : M (s * m) = -M s := by
            dsimp only [M]
            rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime hm_prime, Int.cast_mul, Int.cast_neg,
              Int.cast_one]
            ring
          rw [hM_sm, Nat.mul_div_cancel s hm_pos]
          ring
      have hpair : ∑ r ∈ D_not, M r * w r + ∑ r ∈ D_mul, M r * w r =
          -(∑ r ∈ D_mul, M r * (w (r / m) - w r)) := by
        rw [hbij, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        ring
      have hmul_to_C : ∑ r ∈ D_mul, M r * (w (r / m) - w r) =
          ∑ r ∈ C, M r * (w (r / m) - w r) := by
        have hsplit3 := Finset.sum_filter_add_sum_filter_not D_mul
          (fun r => U < r ∧ r ≤ V * m) (fun r => M r * (w (r / m) - w r))
        have hC_eq : D_mul.filter (fun r => U < r ∧ r ≤ V * m) = C := by
          ext r
          simp only [D_mul, D_div, C, Finset.mem_filter]
          constructor
          · rintro ⟨⟨⟨hrD, hmr⟩, hmlt⟩, hUr, hrVm⟩
            exact ⟨hrD, hmr, hmlt, hUr, hrVm⟩
          · rintro ⟨hrD, hmr, hmlt, hUr, hrVm⟩
            exact ⟨⟨⟨hrD, hmr⟩, hmlt⟩, hUr, hrVm⟩
        have hrest_zero : ∑ r ∈ D_mul.filter (fun r => ¬ (U < r ∧ r ≤ V * m)),
            M r * (w (r / m) - w r) = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          simp only [D_mul, D_div, Finset.mem_filter] at hr
          obtain ⟨⟨⟨hrD, hm_dvd_r⟩, _⟩, hnot⟩ := hr
          obtain ⟨_, hr0, _, _, _, _, _, _⟩ := hD_basic r hrD
          have hrm_eq : r / m * m = r := Nat.div_mul_cancel hm_dvd_r
          have hs0 : r / m ≠ 0 := by
            intro h0
            rw [h0, zero_mul] at hrm_eq
            exact hr0 hrm_eq.symm
          by_cases hUr : r ≤ U
          · have hrm_le : r / m ≤ U := le_trans (Nat.div_le_self r m) hUr
            rw [hw1 (r / m) (Nat.pos_of_ne_zero hs0) hrm_le, hw1 r (Nat.pos_of_ne_zero hr0) hUr]
            ring
          · have hVm_lt_r : V * m < r := by omega
            have hV_lt_rm : V < r / m := by
              rw [← hrm_eq] at hVm_lt_r
              exact Nat.lt_of_mul_lt_mul_right hVm_lt_r
            have hV_lt_r : V < r := lt_of_le_of_lt (Nat.le_mul_of_pos_right V hm_pos) hVm_lt_r
            rw [hw0 (r / m) hV_lt_rm, hw0 r hV_lt_r]
            ring
        rw [hC_eq, hrest_zero, add_zero] at hsplit3
        exact hsplit3.symm
      have hDeq_val : -(∑ r ∈ D_eq, M r * w r) = if A < m ∧ m ≤ B then (1 : ℝ) else 0 := by
        by_cases hmAB : A < m ∧ m ≤ B
        · have hDeq_sing : D_eq = {m} := by
            ext r
            simp only [D_eq, D_div, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨⟨hrD, hm_dvd_r⟩, hnot_lt⟩
              obtain ⟨hrn, hr0, hr_sq, _, _, _, _, hm_le_Pr⟩ := hD_basic r hrD
              have hPr_eq : P r = m := by omega
              obtain ⟨k, hk⟩ := hm_dvd_r
              by_cases hk1 : k = 1
              · rw [hk, hk1, mul_one]
              · have hk0 : k ≠ 0 := by
                  intro h0
                  rw [h0, mul_zero] at hk
                  exact hr0 hk
                let q := k.minFac
                have hq_prime : q.Prime := Nat.minFac_prime hk1
                have hq_dvd_k : q ∣ k := Nat.minFac_dvd k
                have hq_dvd_r : q ∣ r := by
                  rw [hk]
                  exact dvd_mul_of_dvd_right hq_dvd_k m
                have hq_mem : q ∈ r.primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_r, hr0⟩
                have hq_le : q ≤ P r := Finset.le_sup (f := id) hq_mem
                have hm_le_q : m ≤ q := hm_le_pf r q hrn hq_mem
                have hqm : q = m := by omega
                rw [hqm] at hq_dvd_k
                have hmm_dvd_r : m * m ∣ r := by
                  rw [hk]
                  exact mul_dvd_mul_left m hq_dvd_k
                exact False.elim (hm_prime.ne_one (Nat.isUnit_iff.mp (hr_sq m hmm_dvd_r)))
            · intro hrm
              rw [hrm]
              refine ⟨⟨?_, dvd_refl m⟩, by rw [hP_m]; omega⟩
              simp only [D, Finset.mem_filter, Nat.mem_divisors]
              exact ⟨⟨hm_dvd_n, hn0⟩, hm_sq, by rw [hP_m]; exact hmAB.1, by rw [hP_m]; exact hmAB.2⟩
          have hMm : M m = -1 := by
            dsimp only [M]
            rw [ArithmeticFunction.moebius_apply_prime hm_prime, Int.cast_neg, Int.cast_one]
          have hwm : w m = 1 := hw1 m (by omega) (by omega)
          simp only [eq_true hmAB, ↓reduceIte, hDeq_sing, Finset.sum_singleton, hMm, hwm]
          ring
        · have hDeq_empty : D_eq = ∅ := by
            ext r
            simp only [D_eq, D_div, Finset.mem_filter, Finset.notMem_empty, iff_false]
            rintro ⟨⟨hrD, _⟩, hnot_lt⟩
            obtain ⟨_, _, _, hAPr, hPrB, _, _, hm_le_Pr⟩ := hD_basic r hrD
            have hPr_eq : P r = m := by omega
            rw [hPr_eq] at hAPr hPrB
            exact hmAB ⟨hAPr, hPrB⟩
          simp only [hmAB, ↓reduceIte, hDeq_empty, Finset.sum_empty]
          ring
      linarith
    · intro r hr
      simp only [C, Finset.mem_filter] at hr
      obtain ⟨hrD, hm_dvd_r, hm_lt_p, hU_lt_r, hr_le_Vm⟩ := hr
      obtain ⟨hrn, hr0, hr_sq, _hAp, hp_le_B, hp_prime, hp_dvd_r, _⟩ := hD_basic r hrD
      dsimp only
      set p := P r
      set u := r / p
      set v := n / r
      have hpu_eq : p * u = r := Nat.mul_div_cancel' hp_dvd_r
      have hrv_eq : r * v = n := Nat.mul_div_cancel' hrn
      have hpuv_eq : p * u * v = n := by
        rw [hpu_eq, hrv_eq]
      have hu_dvd_r : u ∣ r := ⟨p, by rw [mul_comm]; exact hpu_eq.symm⟩
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hpu_eq
        exact hr0 hpu_eq.symm
      have hm_dvd_u : m ∣ u := by
        have hm_dvd_pu : m ∣ p * u := by
          rw [hpu_eq]
          exact hm_dvd_r
        rcases hm_prime.dvd_mul.mp hm_dvd_pu with hmp | hmu
        · rcases hp_prime.eq_one_or_self_of_dvd m hmp with h1 | hmeqp
          · exact False.elim (hm_prime.ne_one h1)
          · omega
        · exact hmu
      have hm_le_u : m ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hm_dvd_u
      have hu_gt_1 : 1 < u := by
        have := hm_prime.one_lt
        omega
      have hu_sq : Squarefree u := fun x hx => hr_sq x (dvd_trans hx hu_dvd_r)
      have hPu_lt_p : P u < p := by
        dsimp only [P]
        rw [Finset.sup_lt_iff hp_prime.pos]
        intro q hq
        rw [Nat.mem_primeFactors] at hq
        have hq_le : q ≤ p := Finset.le_sup (f := id)
          (Nat.mem_primeFactors.mpr ⟨hq.1, dvd_trans hq.2.1 hu_dvd_r, hr0⟩)
        have hq_ne : q ≠ p := by
          intro hqp
          rw [hqp] at hq
          have hpp_dvd_r : p * p ∣ r := by
            rw [← hpu_eq]
            exact mul_dvd_mul_left p hq.2.1
          exact hp_prime.ne_one (Nat.isUnit_iff.mp (hr_sq p hpp_dvd_r))
        exact lt_of_le_of_ne hq_le hq_ne
      have hu_minFac : u.minFac = m := by
        apply le_antisymm
        · exact Nat.minFac_le_of_dvd hm_prime.two_le hm_dvd_u
        · have hu_mf_prime : u.minFac.Prime := Nat.minFac_prime (by omega)
          exact Nat.minFac_le_of_dvd hu_mf_prime.two_le
            (dvd_trans (Nat.minFac_dvd u) (dvd_trans hu_dvd_r hrn))
      have hU_lt_Bu : U < B * u := by
        have hpu_le : p * u ≤ B * u := Nat.mul_le_mul_right u hp_le_B
        omega
      have hu_lt_V : u < V := by
        have hV_pos : 0 < V := by omega
        have hVm_lt_Vp : V * m < V * p := Nat.mul_lt_mul_of_pos_left hm_lt_p hV_pos
        have hpu_lt_pV : p * u < p * V := by
          rw [hpu_eq, mul_comm p V]
          exact lt_of_le_of_lt hr_le_Vm hVm_lt_Vp
        exact Nat.lt_of_mul_lt_mul_left hpu_lt_pV
      have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun hv0 => by
        rw [hv0, mul_zero] at hrv_eq
        exact hn0 hrv_eq.symm)
      have hn_lt_BVv : n < B * V * v := by
        have hB_pos : 0 < B := by omega
        have hpu_lt_BV : p * u < B * V :=
          lt_of_le_of_lt (Nat.mul_le_mul_right u hp_le_B) (Nat.mul_lt_mul_of_pos_left hu_lt_V hB_pos)
        rw [← hpuv_eq]
        exact Nat.mul_lt_mul_of_pos_right hpu_lt_BV hv_pos
      have hUv_lt_n : U * v < n := by
        rw [← hrv_eq]
        exact Nat.mul_lt_mul_of_pos_right hU_lt_r hv_pos
      exact ⟨hpuv_eq, hu_gt_1, hu_sq, hPu_lt_p, hu_minFac, hU_lt_Bu, hu_lt_V, hn_lt_BVv, hUv_lt_n⟩
