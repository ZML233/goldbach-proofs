import Mathlib

theorem Conjectures.Goldbach.Hpz74sEnergy : (by
  classical
  exact
    ∀ u : ℕ, 0 < u →
      let X := {j : ℕ | 0 < j ∧ IsSquare (j*(j+u))}
      let F := fun x : ℕ => (x:ℝ)*Real.sqrt (x:ℝ)
      let D := fun p : ℕ × ℕ => (F (p.1+u) - F p.1) / Real.sqrt (p.2:ℝ)
      X.Finite ∧ IsLeast {c : ℝ | 0 ≤ c ∧
        ∀ (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ),
        (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2) →
        (∑ z ∈ S.image D, (∑ p ∈ S.filter (fun t => D t = z), w p)^2) ≤
          ∑ p ∈ S, (if p.1 ∈ X then c else 1) * (w p)^2}
        (X.ncard:ℝ)) := by
  intro u hu X F D
  have hsq : ∀ x : ℕ, ((x:ℝ) * √(x:ℝ))^2 = (x:ℝ)^3 := by
    intro x; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  have hprod : ∀ x : ℕ, ((x+u : ℕ):ℝ) * √((x+u : ℕ):ℝ) * ((x:ℝ) * √(x:ℝ)) =
      ((x*(x+u) : ℕ) : ℝ) * √((x*(x+u) : ℕ):ℝ) := by
    intro x
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg x)]
    ring
  have hΔ : ∀ x : ℕ, (((x+u:ℕ):ℝ) * √((x+u : ℕ):ℝ) - (x:ℝ) * √(x:ℝ))^2 =
      ((x+u:ℕ):ℝ)^3 + (x:ℝ)^3 - 2*(((x*(x+u) : ℕ) : ℝ) * √((x*(x+u) : ℕ):ℝ)) := by
    intro x
    rw [sub_sq, hsq, hsq, mul_assoc 2, hprod x]
    ring
  have rigid : ∀ j h k l : ℕ, 0 < j → 0 < h → 0 < k → 0 < l → ¬ IsSquare (j*(j+u)) →
      (((j+u:ℕ):ℝ) * √((j+u:ℕ):ℝ) - (j:ℝ)*√(j:ℝ)) / √(h:ℝ) =
        (((k+u:ℕ):ℝ) * √((k+u:ℕ):ℝ) - (k:ℝ)*√(k:ℝ)) / √(l:ℝ) → j = k ∧ h = l := by
    intro j h k l hj hh hk hl hns heq
    have hsh : 0 < √(h:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hh)
    have hsl : 0 < √(l:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hl)
    rw [div_eq_div_iff hsh.ne' hsl.ne'] at heq
    have h2 := congrArg (fun z => z^2) heq
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hΔ, hΔ] at h2
    obtain ⟨m, hm⟩ : ∃ m, m = j*(j+u) := ⟨_, rfl⟩
    obtain ⟨m', hm'⟩ : ∃ m', m' = k*(k+u) := ⟨_, rfl⟩
    rw [← hm, ← hm'] at h2
    have hmpos : 0 < m := by rw [hm]; positivity
    have hm'pos : 0 < m' := by rw [hm']; positivity
    have hsm2 : (√(m:ℝ))^2 = (m:ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have hsm'2 : (√(m':ℝ))^2 = (m':ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    obtain ⟨R, hRdef⟩ : ∃ R : ℚ, R = ((l:ℚ)*(((j+u:ℕ):ℚ)^3 + (j:ℚ)^3) - (h:ℚ)*(((k+u:ℕ):ℚ)^3+(k:ℚ)^3))/2 := ⟨_, rfl⟩
    have hXY : (l:ℝ)*m*√(m:ℝ) - h*m'*√(m':ℝ) = (R:ℝ) := by
      rw [hRdef]
      push_cast
      push_cast at h2
      linarith
    have hR : R = 0 := by
      by_contra hR
      have hRr : (R:ℝ) ≠ 0 := by exact_mod_cast hR
      let q : ℚ := (((l:ℚ)^2*(m:ℚ)^3 - (h:ℚ)^2*(m':ℚ)^3 - R^2)/(2*R) + R)/((l:ℚ)*m)
      have hlm : (l:ℝ)*m ≠ 0 := by positivity
      have hq : (q:ℝ) = √(m:ℝ) := by
        simp only [q]
        push_cast
        rw [div_eq_iff hlm, div_add' _ _ _ (by positivity), div_eq_iff (by positivity)]
        linear_combination ((l:ℝ)*m*√(m:ℝ) - R + h*m'*√(m':ℝ)) * hXY - (l:ℝ)^2*m^2 * hsm2 + (h:ℝ)^2*m'^2 * hsm'2
      have hirr : Irrational (√(m:ℝ)) := irrational_sqrt_natCast_iff.mpr (by rw [hm]; exact hns)
      exact hirr ⟨q, hq⟩
    rw [hR] at hXY
    simp only [Rat.cast_zero] at hXY
    have hL : l*((j+u)^3 + j^3) = h*((k+u)^3+k^3) := by
      have : (l:ℚ)*(((j+u:ℕ):ℚ)^3 + (j:ℚ)^3) = (h:ℚ)*(((k+u:ℕ):ℚ)^3+(k:ℚ)^3) := by
        rw [hRdef] at hR; linarith
      exact_mod_cast this
    have hcube : l^2*m^3 = h^2*m'^3 := by
      have e : ((l:ℝ)*m*√(m:ℝ))^2 = ((h:ℝ)*m'*√(m':ℝ))^2 := by rw [sub_eq_zero.mp hXY]
      rw [mul_pow, mul_pow, hsm2, mul_pow, mul_pow, hsm'2] at e
      have e2 : ((l^2*m^3 : ℕ):ℝ) = ((h^2*m'^3 : ℕ):ℝ) := by push_cast; linarith
      exact_mod_cast e2
    have hAj : (j+u)^3 + j^3 = (2*j+u)*(m+u^2) := by rw [hm]; ring
    have hAk : (k+u)^3 + k^3 = (2*k+u)*(m'+u^2) := by rw [hm']; ring
    have hsj : (2*j+u)^2 = 4*m+u^2 := by rw [hm]; ring
    have hsk : (2*k+u)^2 = 4*m'+u^2 := by rw [hm']; ring
    have hΦ : l^2*((4*m+u^2)*(m+u^2)^2) = h^2*((4*m'+u^2)*(m'+u^2)^2) := by
      rw [← hsj, ← hsk]
      have := congrArg (fun z => z^2) hL
      rw [hAj, hAk] at this
      calc l^2*((2*j+u)^2*(m+u^2)^2) = (l*((2*j+u)*(m+u^2)))^2 := by ring
        _ = (h*((2*k+u)*(m'+u^2)))^2 := this
        _ = _ := by ring
    have hlh : 0 < l^2*h^2 := by positivity
    have hkey : (4*m+u^2)*(m+u^2)^2*m'^3 = (4*m'+u^2)*(m'+u^2)^2*m^3 := by
      apply Nat.eq_of_mul_eq_mul_left hlh
      calc l^2*h^2*((4*m+u^2)*(m+u^2)^2*m'^3) = (l^2*((4*m+u^2)*(m+u^2)^2))*(h^2*m'^3) := by ring
        _ = (h^2*((4*m'+u^2)*(m'+u^2)^2))*(l^2*m^3) := by rw [hΦ, hcube]
        _ = _ := by ring
    have hw : 0 < u^2 := by positivity
    have hmm : m = m' := by
      rcases lt_trichotomy m m' with hlt | heq2 | hgt
      · exfalso
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
        have iden : (4*m+u^2)*(m+u^2)^2*(m+d+1)^3 = (4*(m+d+1)+u^2)*((m+d+1)+u^2)^2*m^3 +
            (d+1)*(9*u^2*m^2*(m+d+1)^2 + 6*(u^2)^2*m*(m+d+1)*((m+d+1)+m) +
              (u^2)^3*((m+d+1)^2+(m+d+1)*m+m^2)) := by ring
        rw [iden] at hkey
        have : 0 < (d+1)*(9*u^2*m^2*(m+d+1)^2 + 6*(u^2)^2*m*(m+d+1)*((m+d+1)+m) +
              (u^2)^3*((m+d+1)^2+(m+d+1)*m+m^2)) := by positivity
        omega
      · exact heq2
      · exfalso
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hgt
        have iden : (4*m'+u^2)*(m'+u^2)^2*(m'+d+1)^3 = (4*(m'+d+1)+u^2)*((m'+d+1)+u^2)^2*m'^3 +
            (d+1)*(9*u^2*m'^2*(m'+d+1)^2 + 6*(u^2)^2*m'*(m'+d+1)*((m'+d+1)+m') +
              (u^2)^3*((m'+d+1)^2+(m'+d+1)*m'+m'^2)) := by ring
        rw [iden] at hkey
        have : 0 < (d+1)*(9*u^2*m'^2*(m'+d+1)^2 + 6*(u^2)^2*m'*(m'+d+1)*((m'+d+1)+m') +
              (u^2)^3*((m'+d+1)^2+(m'+d+1)*m'+m'^2)) := by positivity
        omega
    have hjk : j = k := by
      rw [hm, hm'] at hmm
      rcases lt_trichotomy j k with hlt | heq2 | hgt
      · exfalso
        have : j*(j+u) < k*(k+u) := Nat.mul_lt_mul'' hlt (by omega)
        omega
      · exact heq2
      · exfalso
        have : k*(k+u) < j*(j+u) := Nat.mul_lt_mul'' hgt (by omega)
        omega
    refine ⟨hjk, ?_⟩
    subst hjk
    have hpos : 0 < (j+u)^3 + j^3 := by positivity
    have := Nat.eq_of_mul_eq_mul_right hpos hL
    exact this.symm

  have hΔpos : ∀ j : ℕ, 0 < ((j+u:ℕ):ℝ) * √((j+u:ℕ):ℝ) - (j:ℝ)*√(j:ℝ) := by
    intro j
    have h1 : (j:ℝ) < ((j+u:ℕ):ℝ) := by exact_mod_cast (show j < j + u by omega)
    have h2 : √(j:ℝ) < √((j+u:ℕ):ℝ) := Real.sqrt_lt_sqrt (Nat.cast_nonneg _) h1
    have h3 : 0 ≤ √(j:ℝ) := Real.sqrt_nonneg _
    have h4 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith [mul_pos (show (0:ℝ) < ((j+u:ℕ):ℝ) by linarith) (show 0 < √((j+u:ℕ):ℝ) - √(j:ℝ) by linarith)]
  have hfin : X.Finite := by
    apply (Set.finite_Iic (u*u)).subset
    intro j hj
    obtain ⟨hj0, s, hs⟩ := hj
    simp only [Set.mem_Iic]
    have hsj : j < s := by nlinarith
    obtain ⟨t, rfl⟩ : ∃ t, s = j + t := ⟨s - j, by omega⟩
    have e : j*u = 2*j*t + t*t := by nlinarith
    have ht0 : 0 < t := by omega
    have ht : 2*t < u := by
      by_contra h'
      push Not at h'
      have : j*u ≤ j*(2*t) := Nat.mul_le_mul_left j h'
      have : 0 < t*t := Nat.mul_pos ht0 ht0
      nlinarith
    have : j*(2*t+1) ≤ j*u := Nat.mul_le_mul_left j (by omega)
    have htu : t*t ≤ u*u := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  refine ⟨hfin, ?_, ?_⟩
  · refine ⟨Nat.cast_nonneg _, ?_⟩
    intro S w hS
    rw [← Finset.sum_fiberwise_of_maps_to (g := D) (t := S.image D) (fun p hp => Finset.mem_image_of_mem D hp)]
    apply Finset.sum_le_sum
    intro z _
    by_cases hall : ∀ p ∈ S.filter (fun t => D t = z), p.1 ∈ X
    · have hcard : ((S.filter (fun t => D t = z)).card : ℝ) ≤ (X.ncard : ℝ) := by
        have : (S.filter (fun t => D t = z)).card ≤ hfin.toFinset.card := by
          apply Finset.card_le_card_of_injOn (fun p => p.1)
          · intro p hp
            simp only [Finset.mem_coe, Set.Finite.mem_toFinset]
            exact hall p hp
          · intro p hp q hq hpq
            simp only [Finset.coe_filter, Set.mem_setOf_eq] at hp hq
            simp only at hpq
            have hDp := hp.2
            have hDq := hq.2
            rw [← hDq] at hDp
            simp only [D, F] at hDp
            rw [hpq] at hDp
            have hpos := hΔpos q.1
            have hsp : 0 < √(p.2:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (hS p hp.1).2)
            have hsq' : 0 < √(q.2:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (hS q hq.1).2)
            rw [div_eq_div_iff hsp.ne' hsq'.ne'] at hDp
            have e1 : √(q.2:ℝ) = √(p.2:ℝ) := by
              have := mul_left_cancel₀ hpos.ne' hDp
              exact this
            have e2 : (q.2:ℝ) = (p.2:ℝ) := by
              have := congrArg (fun z => z^2) e1
              simp only [Real.sq_sqrt (Nat.cast_nonneg _)] at this
              exact this
            exact Prod.ext hpq (by exact_mod_cast e2.symm)
        rw [Set.ncard_eq_toFinset_card X hfin]
        exact_mod_cast this
      calc (∑ p ∈ S.filter (fun t => D t = z), w p)^2
          ≤ ((S.filter (fun t => D t = z)).card : ℝ) * ∑ p ∈ S.filter (fun t => D t = z), (w p)^2 :=
            sq_sum_le_card_mul_sum_sq
        _ ≤ (X.ncard : ℝ) * ∑ p ∈ S.filter (fun t => D t = z), (w p)^2 :=
            mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun p _ => sq_nonneg _))
        _ = ∑ p ∈ S.filter (fun t => D t = z), (if p.1 ∈ X then (X.ncard:ℝ) else 1) * (w p)^2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p hp
            rw [if_pos (hall p hp)]
    · push Not at hall
      obtain ⟨p, hp, hpX⟩ := hall
      have hΦ : S.filter (fun t => D t = z) = {p} := by
        ext q
        constructor
        · intro hq
          rw [Finset.mem_singleton]
          simp only [Finset.mem_filter] at hp hq
          have hD : D p = D q := hp.2.trans hq.2.symm
          simp only [D, F] at hD
          have hns : ¬ IsSquare (p.1*(p.1+u)) := by
            intro hsq2; exact hpX ⟨(hS p hp.1).1, hsq2⟩
          have := rigid p.1 p.2 q.1 q.2 (hS p hp.1).1 (hS p hp.1).2 (hS q hq.1).1 (hS q hq.1).2 hns hD
          exact (Prod.ext this.1 this.2).symm
        · intro hq
          rw [Finset.mem_singleton] at hq
          rw [hq]; exact hp
      rw [hΦ, Finset.sum_singleton, Finset.sum_singleton, if_neg hpX, one_mul]
  · intro c hcmem
    obtain ⟨hc0, hc⟩ := hcmem
    rw [Set.ncard_eq_toFinset_card X hfin]
    rcases hfin.toFinset.eq_empty_or_nonempty with hE | hne
    · rw [hE]; simpa using hc0
    · let N : ℕ → ℕ := fun j => (j+u)^3 + j^3 - 2*(j*(j+u))*Nat.sqrt (j*(j+u))
      have hN : ∀ j ∈ hfin.toFinset, ((N j : ℕ) : ℝ) =
          (((j+u:ℕ):ℝ) * √((j+u:ℕ):ℝ) - (j:ℝ)*√(j:ℝ))^2 := by
        intro j hj
        have hjX : j ∈ X := by simpa using hj
        obtain ⟨_, s, hs⟩ := hjX
        have hsq2 : Nat.sqrt (j*(j+u)) = s := by rw [hs, Nat.sqrt_eq]
        have hreal : √((j*(j+u) : ℕ) : ℝ) = (s:ℝ) := by
          rw [hs, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]
        have e := hΔ j
        rw [hreal] at e
        have hle : 2*(j*(j+u))*s ≤ (j+u)^3 + j^3 := by
          have h0 : (0:ℝ) ≤ (((j+u:ℕ):ℝ) * √((j+u:ℕ):ℝ) - (j:ℝ)*√(j:ℝ))^2 := sq_nonneg _
          rw [e] at h0
          have : ((2*(j*(j+u))*s : ℕ) : ℝ) ≤ (((j+u)^3 + j^3 : ℕ) : ℝ) := by
            push_cast at h0 ⊢; linarith
          exact_mod_cast this
        rw [e]
        simp only [N, hsq2]
        rw [Nat.cast_sub hle]
        push_cast; ring
      have hD1 : ∀ j ∈ hfin.toFinset, D (j, N j) = 1 := by
        intro j hj
        simp only [D, F]
        rw [hN j hj, Real.sqrt_sq (hΔpos j).le, div_self (hΔpos j).ne']
      have hNpos : ∀ j ∈ hfin.toFinset, 0 < N j := by
        intro j hj
        have h1 := hN j hj
        have h2 := hΔpos j
        have : (0:ℝ) < (N j : ℝ) := by rw [h1]; positivity
        exact_mod_cast this
      let S := hfin.toFinset.image (fun j => (j, N j))
      have hScard : S.card = hfin.toFinset.card := by
        apply Finset.card_image_of_injective
        intro a b hab
        exact (Prod.mk.inj hab).1
      have hpos : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 := by
        intro p hp
        simp only [S, Finset.mem_image] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        have hjX : j ∈ X := by simpa using hj
        exact ⟨hjX.1, hNpos j hj⟩
      have hDS : ∀ p ∈ S, D p = 1 := by
        intro p hp
        simp only [S, Finset.mem_image] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        exact hD1 j hj
      have hX1 : ∀ p ∈ S, p.1 ∈ X := by
        intro p hp
        simp only [S, Finset.mem_image] at hp
        obtain ⟨j, hj, rfl⟩ := hp
        simpa using hj
      have key := hc S (fun _ => 1) hpos
      have hSne : S.Nonempty := hne.image _
      have himg : S.image D = {1} := by
        ext z
        simp only [Finset.mem_image, Finset.mem_singleton]
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hDS p hp
        · intro hz; obtain ⟨p, hp⟩ := hSne; exact ⟨p, hp, by rw [hDS p hp, hz]⟩
      have hfil : S.filter (fun t => D t = 1) = S := Finset.filter_true_of_mem (fun p hp => hDS p hp)
      rw [himg, Finset.sum_singleton, hfil] at key
      have hrhs : ∑ p ∈ S, (if p.1 ∈ X then c else 1) * ((fun _ => (1:ℝ)) p)^2 = S.card * c := by
        rw [Finset.sum_congr rfl (g := fun _ => c)]
        · rw [Finset.sum_const, nsmul_eq_mul]
        · intro p hp
          simp only [if_pos (hX1 p hp), one_pow, mul_one]
      rw [hrhs] at key
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at key
      rw [← hScard]
      have hSpos : (0:ℝ) < S.card := by exact_mod_cast hSne.card_pos
      nlinarith
