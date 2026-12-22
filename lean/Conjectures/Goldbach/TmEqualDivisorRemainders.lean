import Mathlib

lemma edr_step (D B x : ℕ) (hD : 1 ≤ D) (hx : x.Prime) (hxB : B < x) (hxD : Nat.Coprime x D) :
    ∃ y, y.Prime ∧ B < y ∧ Nat.Coprime y D ∧ x < y ∧
      ∃ q, y - 1 = (x - 1) * q ∧ 1 < q ∧ q ≡ 1 [MOD D] ∧ ∀ p, p.Prime → p ∣ q → x ≤ p := by
  have hx2 := hx.two_le
  obtain ⟨m, hm⟩ : ∃ m, m = D * (x - 1).factorial := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have hN0 : (x - 1) * m ≠ 0 := (Nat.mul_pos (by omega) hm0).ne'
  have hcop : Nat.Coprime x ((x - 1) * m) := by
    rw [hx.coprime_iff_not_dvd]
    intro h
    rcases (Nat.Prime.dvd_mul hx).1 h with h1 | h1
    · have := Nat.le_of_dvd (by omega) h1
      omega
    · rw [hm] at h1
      rcases (Nat.Prime.dvd_mul hx).1 h1 with h2 | h2
      · exact (hx.coprime_iff_not_dvd.1 hxD) h2
      · have := (Nat.Prime.dvd_factorial hx).1 h2
        omega
  obtain ⟨y, hyx, hy, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq x hN0 hcop
  have hdvd : (x - 1) * m ∣ y - x := (Nat.modEq_iff_dvd' hyx.le).1 hmod.symm
  obtain ⟨t, ht⟩ := hdvd
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at ht
      omega
    · exact h
  have hDm : D ∣ m := ⟨(x - 1).factorial, hm⟩
  have hyD : y ≡ x [MOD D] := Nat.ModEq.of_dvd (dvd_mul_of_dvd_right hDm _) hmod
  refine ⟨y, hy, by omega, ?_, hyx, 1 + m * t, ?_, ?_, ?_, ?_⟩
  · unfold Nat.Coprime
    rw [hyD.gcd_eq]
    exact hxD
  · obtain ⟨K, hK⟩ : ∃ K, K = (x - 1) * m * t := ⟨_, rfl⟩
    have e : (x - 1) * (1 + m * t) = (x - 1) + (x - 1) * m * t := by ring
    rw [e, ← hK]
    rw [← hK] at ht
    omega
  · have := Nat.mul_pos hm0 ht0
    omega
  · have h1 : D ∣ 1 + m * t - 1 := by
      rw [Nat.add_sub_cancel_left]
      exact Dvd.dvd.mul_right hDm t
    exact ((Nat.modEq_iff_dvd' (by omega)).2 h1).symm
  · intro p hp hpq
    by_contra hlt
    have hpf : p ∣ (x - 1).factorial := (Nat.Prime.dvd_factorial hp).2 (by omega)
    have hpm : p ∣ m * t := by
      rw [hm]
      exact Dvd.dvd.mul_right (dvd_mul_of_dvd_right hpf D) t
    have h1 := Nat.dvd_sub hpq hpm
    rw [Nat.add_sub_cancel] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)

lemma edr_trans (D x y z : ℕ) (hxy : x < y)
    (h1 : ∃ q, y - 1 = (x - 1) * q ∧ 1 < q ∧ q ≡ 1 [MOD D] ∧ ∀ p, p.Prime → p ∣ q → x ≤ p)
    (h2 : ∃ q, z - 1 = (y - 1) * q ∧ 1 < q ∧ q ≡ 1 [MOD D] ∧ ∀ p, p.Prime → p ∣ q → y ≤ p) :
    ∃ q, z - 1 = (x - 1) * q ∧ 1 < q ∧ q ≡ 1 [MOD D] ∧ ∀ p, p.Prime → p ∣ q → x ≤ p := by
  obtain ⟨q1, e1, l1, m1, p1⟩ := h1
  obtain ⟨q2, e2, l2, m2, p2⟩ := h2
  refine ⟨q1 * q2, ?_, ?_, ?_, ?_⟩
  · rw [e2, e1, mul_assoc]
  · nlinarith
  · simpa using m1.mul m2
  · intro p hp hpq
    rcases (Nat.Prime.dvd_mul hp).1 hpq with h | h
    · exact p1 p hp h
    · have := p2 p hp h
      omega

lemma edr_seq (D B : ℕ) (hD : 1 ≤ D) : ∃ S : ℕ → ℕ,
    (∀ n, (S n).Prime ∧ B < S n ∧ Nat.Coprime (S n) D) ∧
    ∀ j i, i < j → S i < S j ∧
      ∃ q, S j - 1 = (S i - 1) * q ∧ 1 < q ∧ q ≡ 1 [MOD D] ∧
        ∀ p, p.Prime → p ∣ q → S i ≤ p := by
  obtain ⟨x0, hx0B, hx0⟩ := Nat.exists_infinite_primes (B + D + 1)
  have good0 : x0.Prime ∧ B < x0 ∧ Nat.Coprime x0 D := by
    refine ⟨hx0, by omega, (hx0.coprime_iff_not_dvd).2 fun h => ?_⟩
    have := Nat.le_of_dvd (by omega) h
    omega
  have step : ∀ x, ∃ y, (x.Prime ∧ B < x ∧ Nat.Coprime x D) →
      (y.Prime ∧ B < y ∧ Nat.Coprime y D ∧ x < y ∧
        ∃ q, y - 1 = (x - 1) * q ∧ 1 < q ∧ q ≡ 1 [MOD D] ∧ ∀ p, p.Prime → p ∣ q → x ≤ p) := by
    intro x
    by_cases h : x.Prime ∧ B < x ∧ Nat.Coprime x D
    · obtain ⟨y, hy⟩ := edr_step D B x hD h.1 h.2.1 h.2.2
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose nxt hnxt using step
  obtain ⟨S, hS0, hSs⟩ : ∃ S : ℕ → ℕ, S 0 = x0 ∧ ∀ n, S (n + 1) = nxt (S n) :=
    ⟨fun n => Nat.rec x0 (fun _ y => nxt y) n, rfl, fun _ => rfl⟩
  have hS : ∀ n, (S n).Prime ∧ B < S n ∧ Nat.Coprime (S n) D := by
    intro n
    induction n with
    | zero => rw [hS0]; exact good0
    | succ n ih =>
      have h := hnxt (S n) ih
      rw [hSs]
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hstep : ∀ n, S n < S (n + 1) ∧
      ∃ q, S (n + 1) - 1 = (S n - 1) * q ∧ 1 < q ∧ q ≡ 1 [MOD D] ∧
        ∀ p, p.Prime → p ∣ q → S n ≤ p := by
    intro n
    have h := hnxt (S n) (hS n)
    rw [← hSs] at h
    exact ⟨h.2.2.2.1, h.2.2.2.2⟩
  refine ⟨S, hS, ?_⟩
  intro j
  induction j with
  | zero => intro i h; omega
  | succ j ih =>
    intro i h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | h
    · obtain ⟨h1, h2⟩ := ih i h
      obtain ⟨h3, h4⟩ := hstep j
      exact ⟨h1.trans h3, edr_trans D _ _ _ h1 h2 h4⟩
    · subst h
      exact hstep i

lemma edr_point (S F Q k i B D : ℕ) (hSp : (S).Prime) (hS2 : 2 ≤ S) (hF : F.Prime) (hSF : S < F)
    (hQ1 : 1 ≤ Q) (hQ4 : ∀ p, p.Prime → p ∣ Q → S ≤ p) :
    Nat.minFac (S * (F * Q)) = S ∧ ¬ Nat.Prime (S * (F * Q)) ∧
      ∀ d, d < S * (F * Q) → d ∣ S * (F * Q) → d ≤ F * Q := by
  have hFQ : 2 ≤ F * Q := by nlinarith [hF.two_le]
  have hmin : Nat.minFac (S * (F * Q)) = S := by
    apply le_antisymm (Nat.minFac_le_of_dvd hS2 (dvd_mul_right _ _))
    have hN1 : S * (F * Q) ≠ 1 := by nlinarith [hFQ, hS2]
    have hp := Nat.minFac_prime hN1
    have hd := Nat.minFac_dvd (S * (F * Q))
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hSp).1 h]
    · rcases (Nat.Prime.dvd_mul hp).1 h with h' | h'
      · rw [(Nat.prime_dvd_prime_iff_eq hp hF).1 h']
        omega
      · exact hQ4 _ hp h'
  refine ⟨hmin, ?_, ?_⟩
  · intro hP
    rcases hP.eq_one_or_self_of_dvd S (dvd_mul_right _ _) with h | h
    · omega
    · nlinarith [hFQ, hS2]
  · intro d hd hdv
    obtain ⟨e, he⟩ := hdv
    have he0 : e ≠ 0 := by
      rintro rfl
      rw [mul_zero] at he
      nlinarith
    have he1 : e ≠ 1 := by
      rintro rfl
      rw [mul_one] at he
      omega
    have hme := Nat.minFac_prime he1
    have hdvN : Nat.minFac e ∣ S * (F * Q) :=
      dvd_trans (Nat.minFac_dvd e) ⟨d, by rw [he, mul_comm]⟩
    have h1 : S ≤ Nat.minFac e := by
      have := Nat.minFac_le_of_dvd hme.two_le hdvN
      rw [hmin] at this
      exact this
    have h2 : Nat.minFac e ≤ e := Nat.minFac_le (Nat.pos_of_ne_zero he0)
    have h3 : S * d ≤ S * (F * Q) := by
      rw [he]
      nlinarith
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

theorem Conjectures.Goldbach.TmEqualDivisorRemainders : (by
  classical
  exact
    ∀ (k D B : ℕ), 1 ≤ D →
    ∃ (M : ℕ) (s f : Fin (k+1) → ℕ), B < M ∧
      StrictMono s ∧ StrictAnti f ∧
      (∀ i, Nat.Prime (s i) ∧ B < s i ∧ s i < f i ∧
        Nat.Coprime (s i) D ∧ Nat.Coprime (f i) D ∧
        Nat.minFac (M+f i) = s i ∧ M+f i = s i * f i ∧
        ¬ Nat.Prime (M+f i) ∧
        ∀ d, d < M+f i → d ∣ M+f i → d ≤ f i) ∧
      (∀ i j, i < j → f j + B < f i ∧ f j ∣ f i ∧
        D ∣ (f i / f j - 1) ∧
        ∀ p, Nat.Prime p → p ∣ f i / f j → s i ≤ p)) := by
  intro k D B hD
  obtain ⟨S, hS, hR⟩ := edr_seq D B hD
  have hS2 : ∀ n, 2 ≤ S n := fun n => (hS n).1.two_le
  have hle : ∀ i, i ≤ k → S i ≤ S k := by
    intro i hi
    rcases lt_or_eq_of_le hi with h | h
    · exact (hR k i h).1.le
    · rw [h]
  have hQex : ∀ i : ℕ, ∃ Q, i ≤ k → (S k - 1 = (S i - 1) * Q ∧ 1 ≤ Q ∧ Q ≡ 1 [MOD D] ∧
      ∀ p, p.Prime → p ∣ Q → S i ≤ p) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨_, q, hq, hq1, hqm, hqp⟩ := hR k i hi
      exact ⟨q, fun _ => ⟨hq, hq1.le, hqm, hqp⟩⟩
    · refine ⟨1, fun hik => ?_⟩
      have : i = k := by omega
      subst this
      refine ⟨(mul_one _).symm, le_refl _, Nat.ModEq.refl 1, fun p hp hp1 => ?_⟩
      exact absurd (Nat.dvd_one.1 hp1) hp.one_lt.ne'
  choose Q hQ using hQex
  obtain ⟨F, hFge, hF⟩ := Nat.exists_infinite_primes (S k + B + D + 1)
  have hFD : Nat.Coprime F D := (hF.coprime_iff_not_dvd).2 fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have hpair : ∀ i j, i < j → j ≤ k → F * Q j + B < F * Q i ∧
      ∃ q, Q i = q * Q j ∧ 1 < q ∧ q ≡ 1 [MOD D] ∧ ∀ p, p.Prime → p ∣ q → S i ≤ p := by
    intro i j hij hjk
    obtain ⟨_, q, hq, hq1, hqm, hqp⟩ := hR j i hij
    have hQi := hQ i (by omega)
    have hQj := hQ j hjk
    have e : Q i = q * Q j := by
      have hpos : 0 < S i - 1 := by have := hS2 i; omega
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← hQi.1, hQj.1, hq, mul_assoc]
    refine ⟨?_, q, e, hq1, hqm, hqp⟩
    rw [e]
    have h1 : F * Q j * 2 ≤ F * Q j * q := Nat.mul_le_mul_left _ hq1
    have h2 : F ≤ F * Q j := by nlinarith [hQj.2.1]
    nlinarith
  refine ⟨(S k - 1) * F, fun i => S i.val, fun i => F * Q i.val, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hS2 k
    obtain ⟨a, ha⟩ : ∃ a, a = S k - 1 := ⟨_, rfl⟩
    rw [← ha]
    have : 1 ≤ a := by omega
    nlinarith
  · intro i j hij
    exact (hR j.val i.val hij).1
  · intro i j hij
    have := (hpair i.val j.val hij (by omega)).1
    show F * Q j.val < F * Q i.val
    omega
  · intro i
    have hi : i.val ≤ k := by omega
    obtain ⟨hQ1, hQ2, hQ3, hQ4⟩ := hQ i.val hi
    obtain ⟨hSp, hSB, hSD⟩ := hS i.val
    have hSi2 := hS2 i.val
    have hSik := hle i.val hi
    have hQD : Nat.Coprime (Q i.val) D := by
      unfold Nat.Coprime
      rw [hQ3.gcd_eq]
      exact Nat.gcd_one_left D
    have key : (S k - 1) * F + F * Q i.val = S i.val * (F * Q i.val) := by
      rw [hQ1]
      obtain ⟨a, ha⟩ : ∃ a, S i.val = a + 1 := ⟨S i.val - 1, by omega⟩
      rw [ha, Nat.add_sub_cancel]
      ring
    have hfi : S i.val < F * Q i.val := by nlinarith
    obtain ⟨hmin, hnp, hdiv⟩ :=
      edr_point (S i.val) F (Q i.val) k i.val B D hSp hSi2 hF (by omega) hQ2 hQ4
    refine ⟨hSp, hSB, hfi, hSD, Nat.coprime_mul_iff_left.2 ⟨hFD, hQD⟩, ?_, key, ?_, ?_⟩
    · show Nat.minFac ((S k - 1) * F + F * Q i.val) = S i.val
      rw [key, hmin]
    · show ¬ Nat.Prime ((S k - 1) * F + F * Q i.val)
      rw [key]
      exact hnp
    · show ∀ d, d < (S k - 1) * F + F * Q i.val → d ∣ (S k - 1) * F + F * Q i.val →
        d ≤ F * Q i.val
      rw [key]
      exact hdiv
  · intro i j hij
    obtain ⟨hlt, q, e, hq1, hqm, hqp⟩ := hpair i.val j.val hij (by omega)
    have hQj := (hQ j.val (by omega)).2.1
    have hFQ : 0 < F * Q j.val := Nat.mul_pos (by omega) (by omega)
    have hdiv : F * Q i.val / (F * Q j.val) = q := by
      rw [e, show F * (q * Q j.val) = q * (F * Q j.val) by ring]
      exact Nat.mul_div_cancel _ hFQ
    have hdvd : F * Q j.val ∣ F * Q i.val := Dvd.intro q (by rw [e]; ring)
    show F * Q j.val + B < F * Q i.val ∧ F * Q j.val ∣ F * Q i.val ∧
      D ∣ (F * Q i.val / (F * Q j.val) - 1) ∧
      ∀ p, Nat.Prime p → p ∣ F * Q i.val / (F * Q j.val) → S i.val ≤ p
    rw [hdiv]
    exact ⟨hlt, hdvd, (Nat.modEq_iff_dvd' (by omega)).1 hqm.symm, hqp⟩
