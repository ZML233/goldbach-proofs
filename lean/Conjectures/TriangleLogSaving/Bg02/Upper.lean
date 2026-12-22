import Mathlib

namespace Conjectures.TriangleLogSaving.Bg02.Upper

abbrev Edge := (ℕ × ℕ) × (ℕ × ℕ)

/-- Unique factorization helper: two disjoint finite sets of primes have distinct products
whenever at least one of them is nonempty. -/
lemma prod_ne_of_disjoint_primes {S T : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) (hT : ∀ q ∈ T, q.Prime)
    (hdisj : Disjoint S T) (hne : S.Nonempty) :
    (∏ q ∈ S, q) ≠ (∏ q ∈ T, q) := by
  intro heq
  rcases hne with ⟨p, hp⟩
  have hp_prime : p.Prime := hS p hp
  have hdvd : p ∣ ∏ q ∈ T, q := by
    rw [← heq]
    exact Finset.dvd_prod_of_mem _ hp
  have hmem_dvd : ∀ U : Finset ℕ, p ∣ ∏ q ∈ U, q → ∃ q ∈ U, p ∣ q := by
    intro U
    induction U using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; intro h; exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp_prime.two_le; omega)
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      intro h
      rcases hp_prime.dvd_mul.mp h with hd | hd
      · exact ⟨a, Finset.mem_insert_self a s, hd⟩
      · rcases ih hd with ⟨q, hq, hqd⟩
        exact ⟨q, Finset.mem_insert_of_mem hq, hqd⟩
  rcases hmem_dvd T hdvd with ⟨q, hq, hpdvd⟩
  have hq_prime : q.Prime := hT q hq
  have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).mp hpdvd
  subst hpq
  exact Finset.disjoint_left.mp hdisj hp hq

/-- For distinct positive naturals A, B, |log A - log B| ≥ 1 / max A B. -/
lemma abs_log_sub_log_ge_inv_max {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) :
    (1 : ℝ) / (max A B : ℝ) ≤ |Real.log (A : ℝ) - Real.log (B : ℝ)| := by
  wlog hlt : B < A generalizing A B
  · have hlt' : A < B := lt_of_le_of_ne (le_of_not_gt hlt) hne
    rw [abs_sub_comm, max_comm]
    exact this hB hA hne.symm hlt'
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hle : Real.log (B : ℝ) ≤ Real.log (A : ℝ) := Real.log_le_log hB' (by exact_mod_cast hlt.le)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_left (by exact_mod_cast hlt.le)]
  have hdiff : (1 : ℝ) ≤ (A : ℝ) - (B : ℝ) := by
    have : B + 1 ≤ A := hlt
    have : (B : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast this
    linarith
  have h1 : Real.log ((B : ℝ) / (A : ℝ)) ≤ (B : ℝ) / (A : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hB' hA')
  rw [Real.log_div hB'.ne' hA'.ne'] at h1
  have h2 : ((A : ℝ) - (B : ℝ)) / (A : ℝ) ≤ Real.log (A : ℝ) - Real.log (B : ℝ) := by
    have : 1 - (B : ℝ) / (A : ℝ) = ((A : ℝ) - (B : ℝ)) / (A : ℝ) := by field_simp
    linarith
  exact le_trans (div_le_div_of_nonneg_right hdiff hA'.le) h2

/-- In the edge set E, the pair (p, q) uniquely determines (a, b). -/
lemma edge_unique_of_pq {n : ℕ} {e₁ e₂ : Edge}
    (he1_eq : e₁.1.1 * e₁.2.1 + e₁.1.2 * e₁.2.2 = n)
    (he2_eq : e₂.1.1 * e₂.2.1 + e₂.1.2 * e₂.2.2 = n)
    (hp : e₁.2.1.Prime) (hq : e₁.2.2.Prime) (hpq : e₁.2.1 ≠ e₁.2.2)
    (hq2 : n < e₁.2.2 ^ 2)
    (ha1 : e₁.1.1 ^ 1 ≤ n) (hb1 : e₁.1.2 ^ 3 ≤ n)
    (ha2 : e₂.1.1 ^ 1 ≤ n) (hb2 : e₂.1.2 ^ 3 ≤ n)
    (h1p : e₁.1.1 < e₁.1.2) (h2p : e₂.1.1 < e₂.1.2)
    (hpeq : e₁.2.1 = e₂.2.1) (hqeq : e₁.2.2 = e₂.2.2) : e₁ = e₂ := by
  have ha_lt_q : ∀ x : ℕ, x ^ 3 ≤ n → x < e₁.2.2 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; exact hq.pos
    · have hx1 : 1 ≤ x := Nat.pos_of_ne_zero hx0
      have : x ^ 2 ≤ x ^ 3 := Nat.pow_le_pow_right hx1 (by norm_num)
      nlinarith
  have ha1_lt : e₁.1.1 < e₁.2.2 := lt_of_lt_of_le h1p (ha_lt_q e₁.1.2 hb1).le
  have ha2_lt : e₂.1.1 < e₁.2.2 := lt_of_lt_of_le h2p (ha_lt_q e₂.1.2 hb2).le
  have hq_dvd_diff : (e₁.2.2 : ℤ) ∣ ((e₁.1.1 : ℤ) - (e₂.1.1 : ℤ)) * (e₁.2.1 : ℤ) := by
    refine ⟨(e₂.1.2 : ℤ) - (e₁.1.2 : ℤ), ?_⟩
    have h1' : (e₁.1.1 : ℤ) * e₁.2.1 + e₁.1.2 * e₁.2.2 = n := by exact_mod_cast he1_eq
    have h2' : (e₂.1.1 : ℤ) * e₁.2.1 + e₂.1.2 * e₁.2.2 = n := by
      rw [← hpeq, ← hqeq] at he2_eq
      exact_mod_cast he2_eq
    linarith
  have hcop : ¬ ((e₁.2.2 : ℤ) ∣ (e₁.2.1 : ℤ)) := by
    intro hd
    have hd' : e₁.2.2 ∣ e₁.2.1 := Int.natCast_dvd_natCast.mp hd
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hd').symm
  have hq_dvd : (e₁.2.2 : ℤ) ∣ ((e₁.1.1 : ℤ) - (e₂.1.1 : ℤ)) := by
    have hprimeZ : Prime (e₁.2.2 : ℤ) := Nat.prime_iff_prime_int.mp hq
    exact (hprimeZ.dvd_or_dvd hq_dvd_diff).resolve_right hcop
  have ha_eq : e₁.1.1 = e₂.1.1 := by
    rcases hq_dvd with ⟨k, hk⟩
    by_cases hk0 : k = 0
    · rw [hk0, mul_zero] at hk; omega
    · have hkabs : 1 ≤ |k| := Int.one_le_abs hk0
      have habs : (e₁.2.2 : ℤ) ≤ |(e₁.1.1 : ℤ) - (e₂.1.1 : ℤ)| := by
        rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        nlinarith
      have hlt' : |(e₁.1.1 : ℤ) - (e₂.1.1 : ℤ)| < (e₁.2.2 : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      omega
  have hb_eq : e₁.1.2 = e₂.1.2 := by
    rw [← hpeq, ← hqeq, ← ha_eq] at he2_eq
    have hq_pos : 0 < e₁.2.2 := hq.pos
    nlinarith
  rcases e₁ with ⟨⟨a1, b1⟩, ⟨p1, q1⟩⟩
  rcases e₂ with ⟨⟨a2, b2⟩, ⟨p2, q2⟩⟩
  simp only at ha_eq hb_eq hpeq hqeq
  subst ha_eq; subst hb_eq; subst hpeq; subst hqeq
  rfl

/-- For fixed n and prime p > √n, the number of edges in E with row coordinate p
is at most ⌊n^(1/3) * exp(-(1 + log n)^(3/50))⌋. -/
lemma card_row_le (n : ℕ) (hn : 4 ≤ n) (p : ℕ) :
    let L := 1 + Real.log n
    let m := ⌊(n : ℝ) / L ^ 12⌋₊
    let J := Finset.Icc 1 n
    let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e : Edge =>
      let a := e.1.1; let b := e.1.2; let p' := e.2.1; let q := e.2.2
      a * p' + b * q = n ∧ p' ≠ q ∧ p'.Prime ∧ q.Prime ∧ n < p' ^ 2 ∧ n < q ^ 2 ∧
      m < a * p' ∧ a * p' + m < n ∧ n < a ^ 4 ∧ b ^ 3 ≤ n ∧
      (a : ℝ) * Real.exp (L ^ (3 / 50 : ℝ)) < b
    ((E.filter fun e => e.2.1 = p).card : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-(L ^ (3 / 50 : ℝ))) := by
  intro L m J E
  let R := E.filter fun e => e.2.1 = p
  let A_max := ⌊(n : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-(L ^ (3 / 50 : ℝ)))⌋₊
  have hcard : R.card ≤ A_max := by
    have hinj : Set.InjOn (fun e : Edge => e.1.1) (R : Set Edge) := by
      intro e₁ he1 e₂ he2 haeq
      have h1 := (Finset.mem_filter.mp he1)
      have h2 := (Finset.mem_filter.mp he2)
      have hE1 := (Finset.mem_filter.mp h1.1).2
      have hE2 := (Finset.mem_filter.mp h2.1).2
      have hp_eq : e₁.2.1 = e₂.2.1 := h1.2.trans h2.2.symm
      have hprod : e₁.1.2 * e₁.2.2 = e₂.1.2 * e₂.2.2 := by
        have hsum1 : e₁.1.1 * e₁.2.1 + e₁.1.2 * e₁.2.2 = n := hE1.1
        have hsum2 : e₂.1.1 * e₂.2.1 + e₂.1.2 * e₂.2.2 = n := hE2.1
        dsimp only at haeq
        rw [haeq, hp_eq] at hsum1
        omega
      have hq1_dvd : e₁.2.2 ∣ e₂.1.2 * e₂.2.2 := ⟨e₁.1.2, by linarith⟩
      have hq1_p : e₁.2.2.Prime := hE1.2.2.2.1
      have hq2_p : e₂.2.2.Prime := hE2.2.2.2.1
      have hq_eq : e₁.2.2 = e₂.2.2 := by
        rcases hq1_p.dvd_mul.mp hq1_dvd with hd | hd
        · have hb2_le : e₁.2.2 ≤ e₂.1.2 := Nat.le_of_dvd (by
            have := (Finset.mem_filter.mp h2.1).1
            exact (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp this).1).2).1) hd
          have : e₁.2.2 ^ 2 ≤ e₂.1.2 ^ 2 := Nat.pow_le_pow_left hb2_le 2
          have hb3 : e₂.1.2 ^ 3 ≤ n := hE2.2.2.2.2.2.2.2.2.2.1
          have hq1sq : n < e₁.2.2 ^ 2 := hE1.2.2.2.2.2.1
          have hb2_pos : 1 ≤ e₂.1.2 := (Finset.mem_Icc.mp
            (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp h2.1).1).1).2).1
          nlinarith
        · exact (Nat.prime_dvd_prime_iff_eq hq1_p hq2_p).mp hd
      have hb_eq : e₁.1.2 = e₂.1.2 := by
        rw [hq_eq] at hprod
        exact Nat.eq_of_mul_eq_mul_right hq2_p.pos hprod
      rcases e₁ with ⟨⟨a1, b1⟩, ⟨p1, q1⟩⟩
      rcases e₂ with ⟨⟨a2, b2⟩, ⟨p2, q2⟩⟩
      simp only at haeq hb_eq hp_eq hq_eq
      subst haeq; subst hb_eq; subst hp_eq; subst hq_eq; rfl
    have hmap : R.image (fun e : Edge => e.1.1) ⊆ Finset.Icc 1 A_max := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨e, he, rfl⟩
      have hmemE := (Finset.mem_filter.mp he).1
      have hE := (Finset.mem_filter.mp hmemE).2
      have hJ := (Finset.mem_filter.mp hmemE).1
      have ha_pos : 1 ≤ e.1.1 :=
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hJ).1).1).1
      refine Finset.mem_Icc.mpr ⟨ha_pos, Nat.le_floor ?_⟩
      have hb_le : (e.1.2 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
        have hb3 : ((e.1.2 : ℝ)) ^ 3 ≤ (n : ℝ) := by exact_mod_cast hE.2.2.2.2.2.2.2.2.2.1
        have hpos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        have : ((e.1.2 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hb3 (by norm_num)
        rw [← Real.rpow_natCast (e.1.2 : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg _)] at this
        norm_num at this
        exact this
      have hab : (e.1.1 : ℝ) * Real.exp (L ^ (3 / 50 : ℝ)) < (e.1.2 : ℝ) := hE.2.2.2.2.2.2.2.2.2.2
      have hexp_pos : 0 < Real.exp (L ^ (3 / 50 : ℝ)) := Real.exp_pos _
      have ha_le : (e.1.1 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) / Real.exp (L ^ (3 / 50 : ℝ)) := by
        rw [le_div_iff₀ hexp_pos]
        exact le_of_lt (lt_of_lt_of_le hab hb_le)
      rwa [div_eq_mul_inv, ← Real.exp_neg] at ha_le
    calc R.card = (R.image (fun e : Edge => e.1.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 A_max).card := Finset.card_le_card hmap
      _ = A_max := by simp
  calc (R.card : ℝ) ≤ (A_max : ℝ) := by exact_mod_cast hcard
    _ ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-(L ^ (3 / 50 : ℝ))) := Nat.floor_le (by positivity)

/-- Key analytic fact: for large n, n^(1/3) * exp(-(1 + log n)^(3/50)) * log n < n^(1/3) / 2. -/
lemma eventually_exp_mul_log_lt_half :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Real.exp (-((1 + Real.log (n : ℝ)) ^ (3 / 50 : ℝ))) * Real.log (n : ℝ) ≤ 1 / 2 := by
  let X : ℝ := 2 * (Nat.factorial 18 : ℝ)
  have hX_ge1 : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ (Nat.factorial 18 : ℝ) := by exact_mod_cast Nat.factorial_pos 18
    dsimp [X]; linarith
  refine ⟨Nat.ceil (Real.exp (X ^ (50 / 3 : ℝ))), fun n hn => ?_⟩
  have hlog_ge : X ^ (50 / 3 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (X ^ (50 / 3 : ℝ)) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  set x : ℝ := (1 + Real.log (n : ℝ)) ^ (3 / 50 : ℝ)
  have hx_ge : X ≤ x := by
    have h1 : X ^ (50 / 3 : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 3 / 50)
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ X)] at h2
    simpa [show (50 / 3 : ℝ) * (3 / 50 : ℝ) = 1 by norm_num] using h2
  have hx_pos : 0 < x := lt_of_lt_of_le (by linarith) hx_ge
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := le_trans (Real.rpow_nonneg (by linarith) _) hlog_ge
  have hlog_le_x17 : Real.log (n : ℝ) ≤ x ^ 17 := by
    have h1 : Real.log (n : ℝ) ≤ 1 + Real.log (n : ℝ) := by linarith
    have h2 : 1 + Real.log (n : ℝ) = x ^ (50 / 3 : ℝ) := by
      dsimp [x]
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + Real.log (n : ℝ))]
      norm_num
    rw [h2] at h1
    have h3 : x ^ (50 / 3 : ℝ) ≤ x ^ (17 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_trans hX_ge1 hx_ge) (by norm_num)
    have h4 : x ^ (17 : ℝ) = x ^ (17 : ℕ) := Real.rpow_natCast x 17
    exact le_trans h1 (h4 ▸ h3)
  have hexp_ge : x ^ 18 / (Nat.factorial 18 : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx_pos.le 18
  have hmain : 2 * x ^ 17 ≤ Real.exp x := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial 18 : ℝ) := by exact_mod_cast Nat.factorial_pos 18
    have h1 : 2 * x ^ 17 ≤ x ^ 18 / (Nat.factorial 18 : ℝ) := by
      rw [le_div_iff₀ hfac_pos]
      have : x ^ 18 = x ^ 17 * x := by ring
      rw [this]
      have hxX : 2 * (Nat.factorial 18 : ℝ) ≤ x := hx_ge
      nlinarith [pow_pos hx_pos 17]
    exact le_trans h1 hexp_ge
  rw [Real.exp_neg]
  calc (Real.exp x)⁻¹ * Real.log (n : ℝ)
      ≤ (Real.exp x)⁻¹ * x ^ 17 := by
          apply mul_le_mul_of_nonneg_left hlog_le_x17 (inv_nonneg.mpr (Real.exp_pos x).le)
    _ = x ^ 17 / Real.exp x := by rw [div_eq_inv_mul]
    _ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (Real.exp_pos x) (by norm_num)]
          linarith

/-- Main upper-bound theorem: if β ≥ 1/3, the RHS condition fails. -/
theorem not_rhs_of_ge_third {β : ℝ} (hβ : 1 / 3 ≤ β) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, ∃ n ≥ max N 4, Even n ∧
      let L := 1 + Real.log n
      let m := ⌊(n : ℝ) / L ^ 12⌋₊
      let J := Finset.Icc 1 n
      let E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e : Edge =>
        let a := e.1.1; let b := e.1.2; let p := e.2.1; let q := e.2.2
        a * p + b * q = n ∧ p ≠ q ∧ p.Prime ∧ q.Prime ∧ n < p ^ 2 ∧ n < q ^ 2 ∧
        m < a * p ∧ a * p + m < n ∧ n < a ^ 4 ∧ b ^ 3 ≤ n ∧
        (a : ℝ) * Real.exp (L ^ (3 / 50 : ℝ)) < b
      let mass := fun e : Edge => Real.log e.2.1 * Real.log e.2.2
      let row := fun (B : Finset Edge) (t : ℕ) => B.filter fun e => e.2.1 = t
      let col := fun (B : Finset Edge) (t : ℕ) => B.filter fun e => e.2.2 = t
      let tol := Real.exp (-((n : ℝ) ^ β))
      let close := fun (U V : Finset Edge) =>
        U.card = V.card ∧ |(∑ e ∈ U, mass e) - (∑ e ∈ V, mass e)| ≤ tol
      ∃ U V : Finset Edge, U ⊆ E ∧ V ⊆ E ∧ Disjoint U V ∧
        δ * n ≤ (U.card : ℝ) ∧ ∀ t ∈ J, close (row U t) (row V t) ∧ close (col U t) (col V t) := by
  rintro ⟨δ, hδ, hN⟩
  rcases eventually_exp_mul_log_lt_half with ⟨N₀, hN₀⟩
  rcases hN (max N₀ 10) with ⟨n, hn, _heven, hbody⟩
  dsimp only at hbody
  rcases hbody with ⟨U, V, hUE, hVE, hdisj, hcardU, hclose⟩
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hn10 : 10 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hnN0 : N₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hUne : U.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < δ * (n : ℝ) := mul_pos hδ (by exact_mod_cast (by omega : 0 < n))
    have : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le hpos hcardU
    exact_mod_cast this
  rcases hUne with ⟨e0, he0⟩
  set p := e0.2.1
  set L := 1 + Real.log (n : ℝ)
  set m := ⌊(n : ℝ) / L ^ 12⌋₊
  set J := Finset.Icc 1 n
  set E := ((J ×ˢ J) ×ˢ (J ×ˢ J)).filter fun e : Edge =>
    let a := e.1.1; let b := e.1.2; let p' := e.2.1; let q := e.2.2
    a * p' + b * q = n ∧ p' ≠ q ∧ p'.Prime ∧ q.Prime ∧ n < p' ^ 2 ∧ n < q ^ 2 ∧
    m < a * p' ∧ a * p' + m < n ∧ n < a ^ 4 ∧ b ^ 3 ≤ n ∧
    (a : ℝ) * Real.exp (L ^ (3 / 50 : ℝ)) < b
  set mass := fun e : Edge => Real.log e.2.1 * Real.log e.2.2
  set Up := U.filter fun e => e.2.1 = p
  set Vp := V.filter fun e => e.2.1 = p
  have hp_memJ : p ∈ J := (Finset.mem_product.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp (hUE he0)).1).2).1
  have hcl := (hclose p hp_memJ).1
  have hUp_ne : Up.Nonempty := ⟨e0, Finset.mem_filter.mpr ⟨he0, rfl⟩⟩
  have hcard_eq : Up.card = Vp.card := hcl.1
  have hlogp_ge1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    have he0E := (Finset.mem_filter.mp (hUE he0)).2
    have hpsq : n < p ^ 2 := he0E.2.2.2.2.1
    have hp_ge3 : 3 ≤ p := by
      have hp_p : p.Prime := he0E.2.2.1
      by_contra hlt
      have : p ≤ 2 := by omega
      have : p ^ 2 ≤ 4 := by nlinarith
      omega
    have : Real.exp 1 ≤ (p : ℝ) := by
      have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      exact le_of_lt (lt_of_lt_of_le this (by exact_mod_cast hp_ge3))
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hq_inj : ∀ B : Finset Edge, B ⊆ E →
      Set.InjOn (fun e : Edge => e.2.2) ((B.filter fun e => e.2.1 = p) : Set Edge) := by
    intro B hBE e₁ he1 e₂ he2 hqeq
    have h1 := Finset.mem_filter.mp he1
    have h2 := Finset.mem_filter.mp he2
    have hE1 := (Finset.mem_filter.mp (hBE h1.1)).2
    have hE2 := (Finset.mem_filter.mp (hBE h2.1)).2
    have h1_lt : e₁.1.1 < e₁.1.2 := by
      have := hE1.2.2.2.2.2.2.2.2.2.2
      have hexp : (1 : ℝ) ≤ Real.exp (L ^ (3 / 50 : ℝ)) := Real.one_le_exp (by positivity)
      have : (e₁.1.1 : ℝ) < (e₁.1.2 : ℝ) := lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) hexp) this
      exact_mod_cast this
    have h2_lt : e₂.1.1 < e₂.1.2 := by
      have := hE2.2.2.2.2.2.2.2.2.2.2
      have hexp : (1 : ℝ) ≤ Real.exp (L ^ (3 / 50 : ℝ)) := Real.one_le_exp (by positivity)
      have : (e₂.1.1 : ℝ) < (e₂.1.2 : ℝ) := lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) hexp) this
      exact_mod_cast this
    have ha1 : e₁.1.1 ^ 1 ≤ n := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (hBE h1.1)).1).1).1).2
      simpa using this
    have ha2 : e₂.1.1 ^ 1 ≤ n := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (hBE h2.1)).1).1).1).2
      simpa using this
    exact edge_unique_of_pq hE1.1 hE2.1 hE1.2.2.1 hE1.2.2.2.1 hE1.2.1 hE1.2.2.2.2.2.1
      ha1 hE1.2.2.2.2.2.2.2.2.2.1 ha2 hE2.2.2.2.2.2.2.2.2.2.1
      h1_lt h2_lt (h1.2.trans h2.2.symm) hqeq
  set QU := Up.image (fun e : Edge => e.2.2)
  set QV := Vp.image (fun e : Edge => e.2.2)
  have hQU_disj_QV : Disjoint QU QV := by
    rw [Finset.disjoint_left]
    intro q hqU hqV
    rcases Finset.mem_image.mp hqU with ⟨e₁, he1, rfl⟩
    rcases Finset.mem_image.mp hqV with ⟨e₂, he2, hqeq⟩
    have hUV : Up ∪ Vp ⊆ E := Finset.union_subset
      (Finset.Subset.trans (Finset.filter_subset _ _) hUE)
      (Finset.Subset.trans (Finset.filter_subset _ _) hVE)
    have h1 := Finset.mem_filter.mp he1
    have h2 := Finset.mem_filter.mp he2
    have hE1 := (Finset.mem_filter.mp (hUE h1.1)).2
    have hE2 := (Finset.mem_filter.mp (hVE h2.1)).2
    have h1_lt : e₁.1.1 < e₁.1.2 := by
      have := hE1.2.2.2.2.2.2.2.2.2.2
      have hexp : (1 : ℝ) ≤ Real.exp (L ^ (3 / 50 : ℝ)) := Real.one_le_exp (by positivity)
      exact_mod_cast (lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) hexp) this)
    have h2_lt : e₂.1.1 < e₂.1.2 := by
      have := hE2.2.2.2.2.2.2.2.2.2.2
      have hexp : (1 : ℝ) ≤ Real.exp (L ^ (3 / 50 : ℝ)) := Real.one_le_exp (by positivity)
      exact_mod_cast (lt_of_le_of_lt (le_mul_of_one_le_right (Nat.cast_nonneg _) hexp) this)
    have ha1 : e₁.1.1 ^ 1 ≤ n := by
      simpa using (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (hUE h1.1)).1).1).1).2
    have ha2 : e₂.1.1 ^ 1 ≤ n := by
      simpa using (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp (hVE h2.1)).1).1).1).2
    have heeq : e₁ = e₂ := edge_unique_of_pq hE1.1 hE2.1 hE1.2.2.1 hE1.2.2.2.1 hE1.2.1
      hE1.2.2.2.2.2.1 ha1 hE1.2.2.2.2.2.2.2.2.2.1 ha2 hE2.2.2.2.2.2.2.2.2.2.1
      h1_lt h2_lt (h1.2.trans h2.2.symm) hqeq.symm
    exact Finset.disjoint_left.mp hdisj h1.1 (heeq ▸ h2.1)
  have hQU_primes : ∀ q ∈ QU, q.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
    exact (Finset.mem_filter.mp (hUE (Finset.mem_filter.mp he).1)).2.2.2.2.1
  have hQV_primes : ∀ q ∈ QV, q.Prime := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
    exact (Finset.mem_filter.mp (hVE (Finset.mem_filter.mp he).1)).2.2.2.2.1
  set A : ℕ := ∏ q ∈ QU, q
  set B : ℕ := ∏ q ∈ QV, q
  have hA_pos : 0 < A := Finset.prod_pos fun q hq => (hQU_primes q hq).pos
  have hB_pos : 0 < B := Finset.prod_pos fun q hq => (hQV_primes q hq).pos
  have hAB_ne : A ≠ B := prod_ne_of_disjoint_primes hQU_primes hQV_primes hQU_disj_QV (hUp_ne.image _)
  have hsum_eq : ∀ (W : Finset Edge), W ⊆ E →
      (∑ e ∈ W.filter (fun e => e.2.1 = p), mass e) =
      Real.log (p : ℝ) * Real.log ((∏ q ∈ (W.filter (fun e => e.2.1 = p)).image (fun e => e.2.2), q : ℕ) : ℝ) := by
    intro W hWE
    calc (∑ e ∈ W.filter (fun e => e.2.1 = p), mass e)
        = ∑ e ∈ W.filter (fun e => e.2.1 = p), Real.log (p : ℝ) * Real.log (e.2.2 : ℝ) := by
            apply Finset.sum_congr rfl; intro e he
            dsimp [mass]; rw [(Finset.mem_filter.mp he).2]
      _ = Real.log (p : ℝ) * ∑ e ∈ W.filter (fun e => e.2.1 = p), Real.log (e.2.2 : ℝ) := by
            rw [← Finset.mul_sum]
      _ = Real.log (p : ℝ) * ∑ q ∈ (W.filter (fun e => e.2.1 = p)).image (fun e : Edge => e.2.2), Real.log ((q : ℕ) : ℝ) := by
            congr 1
            exact (Finset.sum_image (f := fun q : ℕ => Real.log (q : ℝ)) (g := fun e : Edge => e.2.2) (hq_inj W hWE)).symm
      _ = Real.log (p : ℝ) * Real.log ((∏ q ∈ (W.filter (fun e => e.2.1 = p)).image (fun e : Edge => e.2.2), q : ℕ) : ℝ) := by
            congr 1
            rw [Nat.cast_prod, Real.log_prod]
            intro q hq
            rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
            exact_mod_cast (Finset.mem_filter.mp (hWE (Finset.mem_filter.mp he).1)).2.2.2.2.1.ne_zero
  have hdiff_lb : (1 : ℝ) / (max A B : ℝ) ≤ |(∑ e ∈ Up, mass e) - (∑ e ∈ Vp, mass e)| := by
    rw [hsum_eq U hUE, hsum_eq V hVE, ← mul_sub, abs_mul, abs_of_nonneg (by linarith)]
    calc (1 : ℝ) / (max A B : ℝ)
        ≤ |Real.log (A : ℝ) - Real.log (B : ℝ)| := abs_log_sub_log_ge_inv_max hA_pos hB_pos hAB_ne
      _ ≤ Real.log (p : ℝ) * |Real.log (A : ℝ) - Real.log (B : ℝ)| :=
            le_mul_of_one_le_left (abs_nonneg _) hlogp_ge1
  have hmax_le : (max A B : ℝ) ≤ (n : ℝ) ^ Up.card := by
    have hpow : ∀ (W : Finset Edge), W ⊆ E →
        ((∏ q ∈ (W.filter (fun e => e.2.1 = p)).image (fun e => e.2.2), q : ℕ) : ℝ) ≤
        (n : ℝ) ^ (W.filter (fun e => e.2.1 = p)).card := by
      intro W hWE
      have hcard_img : ((W.filter (fun e => e.2.1 = p)).image (fun e => e.2.2)).card =
          (W.filter (fun e => e.2.1 = p)).card := Finset.card_image_of_injOn (hq_inj W hWE)
      rw [← hcard_img]
      let Q := (W.filter (fun e => e.2.1 = p)).image (fun e => e.2.2)
      have hnat : (∏ q ∈ Q, q) ≤ ∏ _q ∈ Q, n := by
        exact Finset.prod_le_prod (f := id) (g := fun _ => n) (fun q hq => by
          rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
          exact (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp (hWE (Finset.mem_filter.mp he).1)).1).2).2).2)
      have hnat' : (∏ q ∈ Q, q) ≤ n ^ Q.card := by simpa using hnat
      exact_mod_cast hnat'
    exact max_le (hpow U hUE) (by rw [hcard_eq]; exact hpow V hVE)
  have hUp_card_le : (Up.card : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-(L ^ (3 / 50 : ℝ))) := by
    have hsub : Up ⊆ E.filter (fun e => e.2.1 = p) := Finset.filter_subset_filter _ hUE
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (card_row_le n hn4 p)
  have hlog_n_pos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hmax_lt_exp : (max A B : ℝ) < Real.exp ((n : ℝ) ^ β) := by
    calc (max A B : ℝ)
        ≤ (n : ℝ) ^ Up.card := hmax_le
      _ = Real.exp ((Up.card : ℝ) * Real.log (n : ℝ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by exact_mod_cast (by omega : 0 < n))]
            ring_nf
      _ ≤ Real.exp (((n : ℝ) ^ (1 / 3 : ℝ) * Real.exp (-(L ^ (3 / 50 : ℝ)))) * Real.log (n : ℝ)) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul_of_nonneg_right hUp_card_le hlog_n_pos.le
      _ = Real.exp ((n : ℝ) ^ (1 / 3 : ℝ) * (Real.exp (-(L ^ (3 / 50 : ℝ))) * Real.log (n : ℝ))) := by
            ring_nf
      _ < Real.exp ((n : ℝ) ^ (1 / 3 : ℝ)) := by
            apply Real.exp_lt_exp.mpr
            have hhalf := hN₀ n hnN0
            have hn13_pos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
            nlinarith
      _ ≤ Real.exp ((n : ℝ) ^ β) := by
            apply Real.exp_le_exp.mpr
            exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hβ
  have hinv_gt : Real.exp (-((n : ℝ) ^ β)) < (1 : ℝ) / (max A B : ℝ) := by
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ (lt_of_lt_of_le (Nat.cast_pos.mpr hA_pos) (le_max_left (A : ℝ) (B : ℝ))) hmax_lt_exp
  linarith [hcl.2]

end Conjectures.TriangleLogSaving.Bg02.Upper
