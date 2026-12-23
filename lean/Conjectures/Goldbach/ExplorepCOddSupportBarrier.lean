import Mathlib

open Finset

namespace COddDefect

private lemma cast_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [← Complex.normSq_eq_norm_sq, Complex.star_def, ← Complex.mul_conj]

private lemma star_apply_unit {N : ℕ} [NeZero N] (u : (ZMod N)ˣ) (χ : DirichletCharacter ℂ N) :
    star (χ (u : ZMod N)) = χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
  rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
  have h : χ (u : ZMod N) * χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 := by
    rw [← map_mul]
    congr 1
    simp
  exact inv_eq_of_mul_eq_one_right h

private lemma char_neg_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    χ (-1) = 1 ∨ χ (-1) = -1 := by
  have h2 : (χ (-1)) ^ 2 = 1 := by
    rw [sq, ← map_mul]
    have h : ((-1 : ZMod N) * (-1 : ZMod N)) = 1 := by simp
    rw [h, map_one]
  have hfac : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp hfac with h | h
  · left
    exact sub_eq_zero.mp h
  · right
    linear_combination h

private lemma star_one_sub_neg {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    star (1 - χ (-1)) = 1 - χ (-1) := by
  rcases char_neg_one (N := N) χ with h | h <;> rw [h] <;> simp

private lemma one_sub_neg_sq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    (1 - χ (-1)) * (1 - χ (-1)) = 2 * (1 - χ (-1)) := by
  rcases char_neg_one (N := N) χ with h | h <;> rw [h] <;> norm_num

private abbrev Iset (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime)

private abbrev Bset (N : ℕ) : Finset ℕ :=
  (Iset N).filter (fun m => m.Prime)

private noncomputable abbrev Qset (N : ℕ) : Finset ℕ := by
  classical
  exact (Iset N).filter (fun m => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b)

private noncomputable abbrev Aset (N : ℕ) : Finset ℕ :=
  Bset N ∪ Qset N

private noncomputable abbrev Fsum (N : ℕ) (S : Finset ℕ)
    (χ : DirichletCharacter ℂ N) : ℂ :=
  ∑ m ∈ S, χ (m : ZMod N)

private lemma mem_I {N m : ℕ} :
    m ∈ Iset N ↔ m < N ∧ N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime := by
  simp [Iset, and_assoc]

private lemma mem_A_to_I {N m : ℕ} (hm : m ∈ Aset N) : m ∈ Iset N := by
  simp only [Aset, Bset, Qset, Finset.mem_union, Finset.mem_filter] at hm
  rcases hm with ⟨h, _⟩ | ⟨h, _⟩
  · simpa [mem_I, Finset.mem_range] using h
  · simpa [mem_I, Finset.mem_range] using h

private lemma mem_A_to_BorQ {N m : ℕ} (hm : m ∈ Aset N) :
    m ∈ Bset N ∨ m ∈ Qset N := by
  simpa [Aset] using hm

private lemma B_not_Q {N m : ℕ} (hmB : m ∈ Bset N) (hmQ : m ∈ Qset N) : False := by
  classical
  obtain ⟨hBm, hprime⟩ := Finset.mem_filter.mp hmB
  obtain ⟨hQm, a, b, ha, hb, hmab⟩ := Finset.mem_filter.mp hmQ
  have hI := (mem_I).mp hQm
  have hdvd : a ∣ m := ⟨b, hmab⟩
  have haeq : a = m := (Nat.prime_dvd_prime_iff_eq ha hprime).mp hdvd
  rw [hmab] at haeq
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  nlinarith

private lemma A_disjoint_BQ {N : ℕ} : Disjoint (Bset N) (Qset N) := by
  classical
  rw [Finset.disjoint_left]
  intro m hmB hmQ
  exact B_not_Q hmB hmQ

private lemma card_A {N : ℕ} : (Aset N).card = (Bset N).card + (Qset N).card := by
  rw [Aset, Finset.card_union_of_disjoint (A_disjoint_BQ (N := N))]

private lemma B_reflect {N m : ℕ} (hm : m ∈ Bset N) : N - m ∈ Bset N := by
  have hm' := (Finset.mem_filter.mp hm)
  have hI := (mem_I).mp hm'.1
  rcases hI with ⟨hmN, hmlo, hmhi, hmcop, hNmpr⟩
  have hprime : m.Prime := hm'.2
  have hNpos : 0 < N := Nat.pos_of_ne_zero (by
    intro h
    rw [h] at hmN
    omega)
  have hmpos : 0 < m := by omega
  apply Finset.mem_filter.mpr
  refine ⟨(mem_I).mpr ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · omega
  · omega
  · omega
  · -- (N - m).Coprime N
    have h1 : (N - m).Coprime m ↔ m.Coprime N := by
      rw [Nat.coprime_sub_self_left (m := m) (n := N) (by omega)]
      exact Nat.coprime_comm
    have h2 : (N - m).Coprime N ↔ (N - m).Coprime m := by
      have h := (Nat.coprime_add_self_right (m := N - m) (n := m))
      have heq : m + (N - m) = N := by omega
      rwa [heq] at h
    exact h2.mpr (h1.mpr hmcop)
  · -- (N - (N - m)).Prime
    have heq : N - (N - m) = m := by omega
    rw [heq]
    exact hprime
  · -- (N - m).Prime
    exact hNmpr

private lemma reflect_in_A_iff_B {N m : ℕ} (hmA : m ∈ Aset N) :
    (N - m ∈ Aset N) ↔ (m ∈ Bset N) := by
  have hmI := mem_A_to_I hmA
  have hI := (mem_I).mp hmI
  have hmN : m < N := hI.1
  constructor
  · intro hNA
    have hNpI := mem_A_to_I hNA
    have hNp := (mem_I).mp hNpI
    have hmprime : m.Prime := by
      have h := hNp.2.2.2.2
      have heq : N - (N - m) = m := by omega
      rwa [heq] at h
    exact Finset.mem_filter.mpr ⟨hmI, hmprime⟩
  · intro hmB
    exact Finset.mem_union_left _ (B_reflect hmB)

private lemma orth_pair {N : ℕ} [NeZero N] {m n : ℕ}
    (hmI : m ∈ Iset N) (hnI : n ∈ Iset N) :
    (∑ χ : DirichletCharacter ℂ N,
        (1 - χ (-1)) * (χ (m : ZMod N) * star (χ (n : ZMod N))))
      = (N.totient : ℂ) *
          ((if m = n then (1:ℂ) else 0) - (if m + n = N then (1:ℂ) else 0)) := by
  classical
  rcases (mem_I).mp hmI with ⟨hmN, hmlo, hmhi, hmcop, hNmpr⟩
  rcases (mem_I).mp hnI with ⟨hnN, hnlo, hnhi, hncop, hNnpr⟩
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hmpos : 0 < m := by omega
  have hnpos : 0 < n := by omega
  let um : (ZMod N)ˣ := ZMod.unitOfCoprime m hmcop
  let un : (ZMod N)ˣ := ZMod.unitOfCoprime n hncop
  have hcm : (um : ZMod N) = (m : ZMod N) := ZMod.coe_unitOfCoprime m hmcop
  have hcn : (un : ZMod N) = (n : ZMod N) := ZMod.coe_unitOfCoprime n hncop
  let z : ZMod N := ((um * un⁻¹ : (ZMod N)ˣ) : ZMod N)
  have hproduct : ∀ χ : DirichletCharacter ℂ N,
      χ (m : ZMod N) * star (χ (n : ZMod N)) = χ z := by
    intro χ
    have hs : star (χ (n : ZMod N)) = χ ((un⁻¹ : (ZMod N)ˣ) : ZMod N) := by
      rw [← hcn]
      exact star_apply_unit un χ
    rw [hs, ← hcm, ← map_mul]
    congr 1
  have hterm : ∀ χ : DirichletCharacter ℂ N,
      (1 - χ (-1)) * (χ (m : ZMod N) * star (χ (n : ZMod N))) =
        χ z - χ (-z) := by
    intro χ
    rw [hproduct χ]
    have hneg : χ (-1 : ZMod N) * χ z = χ (-z) := by
      rw [← map_mul]
      congr 1
      simp
    calc (1 - χ (-1)) * χ z = χ z - χ (-1) * χ z := by ring
      _ = χ z - χ (-z) := by rw [hneg]
  have hz1 : z = 1 ↔ m = n := by
    constructor
    · intro h
      have hu : um * un⁻¹ = 1 := Units.ext (by simpa [z] using h)
      have hum : um = un := by
        calc um = um * un⁻¹ * un := by group
          _ = 1 * un := by rw [hu]
          _ = un := by simp
      have hval : (m : ZMod N) = (n : ZMod N) := by
        have := congrArg (fun x : (ZMod N)ˣ => ((x : ZMod N))) hum
        simpa [hcm, hcn] using this
      have hv := congrArg ZMod.val hval
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hmN, Nat.mod_eq_of_lt hnN] using hv
    · intro hmn
      have hum : um = un := by
        apply Units.ext
        calc (um : ZMod N) = (m : ZMod N) := hcm
          _ = (n : ZMod N) := by rw [hmn]
          _ = (un : ZMod N) := hcn.symm
      have hu : um * un⁻¹ = 1 := by rw [hum]; group
      show ((um * un⁻¹ : (ZMod N)ˣ) : ZMod N) = 1
      rw [hu]
      simp
  have hz2 : -z = 1 ↔ m + n = N := by
    constructor
    · intro h
      have hzneg : z = -1 := neg_eq_iff_eq_neg.mp h
      have hu : um * un⁻¹ = (-1 : (ZMod N)ˣ) := by
        apply Units.ext
        change ((um * un⁻¹ : (ZMod N)ˣ) : ZMod N) = -1 at hzneg
        change ((um * un⁻¹ : (ZMod N)ˣ) : ZMod N) = ((-1 : (ZMod N)ˣ) : ZMod N)
        rw [hzneg]
        simp
      have hum : um = (-1 : (ZMod N)ˣ) * un := by
        calc um = um * un⁻¹ * un := by group
          _ = (-1 : (ZMod N)ˣ) * un := by rw [hu]
      have hcoeeq : (m : ZMod N) = -(n : ZMod N) := by
        have := congrArg (fun x : (ZMod N)ˣ => ((x : ZMod N))) hum
        simpa [hcm, hcn] using this
      have hsum0 : ((m + n : ℕ) : ZMod N) = 0 := by
        push_cast
        rw [hcoeeq]
        simp
      have hdvd : N ∣ m + n := (ZMod.natCast_eq_zero_iff (m + n) N).mp hsum0
      rcases hdvd with ⟨k, hk⟩
      have hmnlt : m + n < 2 * N := by omega
      have hklt : N * k < N * 2 := by
        rw [← hk]
        omega
      have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left hklt
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk
      exact hk
    · intro hmn
      have hsum0 : ((m + n : ℕ) : ZMod N) = 0 := by rw [hmn]; simp
      push_cast at hsum0
      have hcoeeq : (m : ZMod N) = -(n : ZMod N) := eq_neg_iff_add_eq_zero.mpr hsum0
      have hum : um = (-1 : (ZMod N)ˣ) * un := by
        apply Units.ext
        rw [hcm, Units.val_mul, hcn]
        have hneg1 : ((-1 : (ZMod N)ˣ) : ZMod N) = -1 := by simp
        rw [hneg1]
        simpa using hcoeeq
      have hu : um * un⁻¹ = (-1 : (ZMod N)ˣ) := by
        rw [hum]
        group
      show -z = 1
      show -(((um * un⁻¹ : (ZMod N)ˣ) : ZMod N)) = 1
      rw [hu]
      simp
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  have hsum1 : (∑ χ : DirichletCharacter ℂ N, χ z) =
      if z = 1 then (N.totient : ℂ) else 0 :=
    DirichletCharacter.sum_characters_eq ℂ (n := N) z
  have hsum2 : (∑ χ : DirichletCharacter ℂ N, χ (-z)) =
      if -z = 1 then (N.totient : ℂ) else 0 :=
    DirichletCharacter.sum_characters_eq ℂ (n := N) (-z)
  rw [hsum1, hsum2]
  have hnotboth : ¬ (m = n ∧ m + n = N) := by
    rintro ⟨hmn, hsum⟩
    have hdiv : m ∣ N := ⟨2, by omega⟩
    have hgcd : m.gcd N = m := Nat.gcd_eq_left hdiv
    have hcop1 := hmcop
    rw [Nat.coprime_iff_gcd_eq_one, hgcd] at hcop1
    have hm2 : 2 ≤ m := by
      have hp := hNmpr
      have heq : N - m = m := by omega
      rw [heq] at hp
      exact hp.two_le
    omega
  by_cases hmn : m = n
  · have hz : z = 1 := hz1.mpr hmn
    have hnz : -z ≠ 1 := fun h => hnotboth ⟨hmn, hz2.mp h⟩
    have hnotsum : m + n ≠ N := fun h => hnotboth ⟨hmn, h⟩
    rw [if_pos hz, if_neg hnz, if_pos hmn, if_neg hnotsum]
    ring
  · have hz : z ≠ 1 := fun h => hmn (hz1.mp h)
    by_cases hsum : m + n = N
    · have hnz : -z = 1 := hz2.mpr hsum
      rw [if_neg hz, if_pos hnz, if_neg hmn, if_pos hsum]
      ring
    · have hnz : -z ≠ 1 := fun h => hsum (hz2.mp h)
      rw [if_neg hz, if_neg hnz, if_neg hmn, if_neg hsum]
      ring

end COddDefect

open COddDefect

private lemma defect_identity : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime)
    let B := I.filter (fun m => m.Prime)
    let Q := I.filter (fun m => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b)
    let A := B ∪ Q
    let F := fun (S : Finset ℕ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ S, χ m
    let d := (N.totient : ℝ)
    (∑ χ : DirichletCharacter ℂ N, ‖(1 - χ (-1)) * F A χ‖^2) = 2*d*(Q.card : ℝ)) := by
  classical
  intro N _ hN heven
  dsimp only
  change (∑ χ : DirichletCharacter ℂ N,
      ‖(1 - χ (-1)) * Fsum N (Aset N) χ‖ ^ 2) =
    2 * (N.totient : ℝ) * ((Qset N).card : ℝ)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  have hR : ((2 * (N.totient : ℝ) * ((Qset N).card : ℝ) : ℝ) : ℂ) =
      2 * (N.totient : ℂ) * ((Qset N).card : ℂ) := by push_cast; ring
  rw [hR]
  have hstep1 : (∑ χ : DirichletCharacter ℂ N,
        ((‖(1 - χ (-1)) * Fsum N (Aset N) χ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ χ : DirichletCharacter ℂ N,
        2 * ((1 - χ (-1)) * (Fsum N (Aset N) χ * star (Fsum N (Aset N) χ))) := by
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [cast_norm_sq, star_mul, star_one_sub_neg]
    have ha := one_sub_neg_sq (N := N) χ
    calc (1 - χ (-1)) * Fsum N (Aset N) χ *
          (star (Fsum N (Aset N) χ) * (1 - χ (-1)))
        = ((1 - χ (-1)) * (1 - χ (-1))) *
            (Fsum N (Aset N) χ * star (Fsum N (Aset N) χ)) := by ring
      _ = (2 * (1 - χ (-1))) *
            (Fsum N (Aset N) χ * star (Fsum N (Aset N) χ)) := by rw [ha]
      _ = 2 * ((1 - χ (-1)) *
            (Fsum N (Aset N) χ * star (Fsum N (Aset N) χ))) := by ring
  rw [hstep1, ← Finset.mul_sum]
  have hstarF : ∀ χ : DirichletCharacter ℂ N,
      star (Fsum N (Aset N) χ) = ∑ n ∈ Aset N, star (χ (n : ZMod N)) := by
    intro χ
    rw [Fsum]
    have h := map_sum (starRingEnd ℂ) (fun m : ℕ => χ (m : ZMod N)) (Aset N)
    simpa [Complex.star_def] using h
  have hstep2 : (∑ χ : DirichletCharacter ℂ N,
        (1 - χ (-1)) * (Fsum N (Aset N) χ * star (Fsum N (Aset N) χ))) =
      ∑ χ : DirichletCharacter ℂ N, ∑ m ∈ Aset N, ∑ n ∈ Aset N,
        (1 - χ (-1)) * (χ (m : ZMod N) * star (χ (n : ZMod N))) := by
    apply Finset.sum_congr rfl
    intro χ hχ
    rw [hstarF χ, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum]
  rw [hstep2]
  have hswap : (∑ χ : DirichletCharacter ℂ N, ∑ m ∈ Aset N, ∑ n ∈ Aset N,
        (1 - χ (-1)) * (χ (m : ZMod N) * star (χ (n : ZMod N)))) =
      ∑ m ∈ Aset N, ∑ n ∈ Aset N, ∑ χ : DirichletCharacter ℂ N,
        (1 - χ (-1)) * (χ (m : ZMod N) * star (χ (n : ZMod N))) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_comm]
  rw [hswap]
  have hinner : (∑ m ∈ Aset N, ∑ n ∈ Aset N, ∑ χ : DirichletCharacter ℂ N,
        (1 - χ (-1)) * (χ (m : ZMod N) * star (χ (n : ZMod N)))) =
      ∑ m ∈ Aset N, ∑ n ∈ Aset N, (N.totient : ℂ) *
        ((if m = n then (1:ℂ) else 0) - (if m + n = N then (1:ℂ) else 0)) := by
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    exact orth_pair (mem_A_to_I hm) (mem_A_to_I hn)
  rw [hinner]
  have hpull : (∑ m ∈ Aset N, ∑ n ∈ Aset N, (N.totient : ℂ) *
        ((if m = n then (1:ℂ) else 0) - (if m + n = N then (1:ℂ) else 0))) =
      (N.totient : ℂ) * ∑ m ∈ Aset N, ∑ n ∈ Aset N,
        ((if m = n then (1:ℂ) else 0) - (if m + n = N then (1:ℂ) else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.mul_sum]
  rw [hpull]
  have hsplit : (∑ m ∈ Aset N, ∑ n ∈ Aset N,
        ((if m = n then (1:ℂ) else 0) - (if m + n = N then (1:ℂ) else 0))) =
      (∑ m ∈ Aset N, ∑ n ∈ Aset N, (if m = n then (1:ℂ) else 0)) -
      (∑ m ∈ Aset N, ∑ n ∈ Aset N, (if m + n = N then (1:ℂ) else 0)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_sub_distrib]
  rw [hsplit]
  have hdiag : (∑ m ∈ Aset N, ∑ n ∈ Aset N, (if m = n then (1:ℂ) else 0)) =
      ((Aset N).card : ℂ) := by
    have hinnerd : ∀ m ∈ Aset N,
        (∑ n ∈ Aset N, (if m = n then (1:ℂ) else 0)) = 1 := by
      intro m hm
      rw [Finset.sum_ite_eq (Aset N) m (fun _ => (1:ℂ))]
      simp [hm]
    rw [Finset.sum_congr rfl hinnerd]
    simp
  have hanti : (∑ m ∈ Aset N, ∑ n ∈ Aset N, (if m + n = N then (1:ℂ) else 0)) =
      ((Bset N).card : ℂ) := by
    have hinnera : ∀ m ∈ Aset N,
        (∑ n ∈ Aset N, (if m + n = N then (1:ℂ) else 0)) =
          if N - m ∈ Aset N then 1 else 0 := by
      intro m hm
      have hmI := mem_A_to_I hm
      have hmN : m < N := ((mem_I).mp hmI).1
      have hcond : ∀ n, (if m + n = N then (1:ℂ) else 0) =
          (if N - m = n then (1:ℂ) else 0) := by
        intro n
        by_cases h : m + n = N
        · have hn : N - m = n := by omega
          rw [if_pos h, if_pos hn]
        · have hn : N - m ≠ n := by omega
          rw [if_neg h, if_neg hn]
      rw [Finset.sum_congr rfl (fun n hn => hcond n)]
      rw [Finset.sum_ite_eq (Aset N) (N - m) (fun _ => (1:ℂ))]
    rw [Finset.sum_congr rfl hinnera]
    have hcongr : ∀ m ∈ Aset N,
        (if N - m ∈ Aset N then (1:ℂ) else 0) =
          (if m ∈ Bset N then (1:ℂ) else 0) := by
      intro m hm
      by_cases h : N - m ∈ Aset N
      · have hB : m ∈ Bset N := (reflect_in_A_iff_B hm).mp h
        rw [if_pos h, if_pos hB]
      · have hB : m ∉ Bset N := fun hB => h ((reflect_in_A_iff_B hm).mpr hB)
        rw [if_neg h, if_neg hB]
    rw [Finset.sum_congr rfl hcongr]
    have hfilter : (Aset N).filter (fun m => m ∈ Bset N) = Bset N := by
      ext m
      simp only [Aset, Finset.mem_filter, Finset.mem_union]
      tauto
    rw [← Finset.sum_filter]
    rw [hfilter]
    simp
  rw [hdiag, hanti]
  have hcard := card_A (N := N)
  have hcardc : ((Aset N).card : ℂ) = ((Bset N).card : ℂ) + ((Qset N).card : ℂ) := by
    rw [hcard]; push_cast; ring
  rw [hcardc]
  ring

theorem Conjectures.Goldbach.ExplorepCOddSupportBarrier :
    (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N ∧ (N-m).Prime)
    let B := I.filter (fun m => m.Prime)
    let Q := I.filter (fun m => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b)
    let A := B ∪ Q
    let F := fun (S : Finset ℕ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ S, χ m
    let d := (N.totient : ℝ)
    let U := (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      (fun χ : DirichletCharacter ℂ N => χ (-1) = -1 ∧ F A χ ≠ 0)
    Q.Nonempty → N.totient ≤ 2*Q.card*U.card
    ) := by
  classical
  intro N _ hN heven
  dsimp only
  change (Qset N).Nonempty →
    (N.totient : ℕ) ≤ 2 * (Qset N).card *
      (((Finset.univ : Finset (DirichletCharacter ℂ N)).filter
        (fun χ : DirichletCharacter ℂ N => χ (-1) = -1 ∧ Fsum N (Aset N) χ ≠ 0)).card)
  intro hQne
  let O : Finset (DirichletCharacter ℂ N) :=
    (Finset.univ : Finset (DirichletCharacter ℂ N)).filter (fun χ => χ (-1) = -1)
  let U : Finset (DirichletCharacter ℂ N) :=
    (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      (fun χ => χ (-1) = -1 ∧ Fsum N (Aset N) χ ≠ 0)
  change (N.totient : ℕ) ≤ 2 * (Qset N).card * U.card
  let f : DirichletCharacter ℂ N → ℝ := fun χ =>
    ‖(1 - χ (-1)) * Fsum N (Aset N) χ‖ ^ 2
  have hzero_even : (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
      (fun χ => ¬ (χ (-1) = -1)), f χ) = 0 := by
    apply Finset.sum_eq_zero
    intro χ hχ
    have hne := (Finset.mem_filter.mp hχ).2
    have hval : χ (-1) = 1 := by
      rcases char_neg_one (N := N) χ with h | h
      · exact h
      · exact absurd h hne
    simp [f, hval]
  have hodd4 : (∑ χ ∈ O, f χ) =
      4 * ∑ χ ∈ O, ‖Fsum N (Aset N) χ‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro χ hχ
    have hval : χ (-1) = -1 := (Finset.mem_filter.mp hχ).2
    dsimp only [f]
    rw [hval]
    have h2 : (1 - (-1 : ℂ)) = 2 := by norm_num
    rw [h2, norm_mul]
    have hnorm2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [hnorm2]
    rw [mul_pow]
    norm_num
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (DirichletCharacter ℂ N))
    (fun χ : DirichletCharacter ℂ N => χ (-1) = -1) f
  have hid := defect_identity (N := N) hN heven
  have hsum_univ : (∑ χ : DirichletCharacter ℂ N, f χ) =
      2 * (N.totient : ℝ) * ((Qset N).card : ℝ) := by
    simpa only [f] using hid
  have hodd : (∑ χ ∈ O, ‖Fsum N (Aset N) χ‖ ^ 2) =
      (N.totient : ℝ) * ((Qset N).card : ℝ) / 2 := by
    have h1 : (4 : ℝ) * (∑ χ ∈ O, ‖Fsum N (Aset N) χ‖ ^ 2) =
        2 * (N.totient : ℝ) * ((Qset N).card : ℝ) := by
      calc 4 * ∑ χ ∈ O, ‖Fsum N (Aset N) χ‖ ^ 2 = ∑ χ ∈ O, f χ := hodd4.symm
        _ = (∑ χ ∈ O, f χ) + (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).filter
              (fun χ => ¬ (χ (-1) = -1)), f χ) := by rw [hzero_even, add_zero]
        _ = ∑ χ : DirichletCharacter ℂ N, f χ := hsplit
        _ = 2 * (N.totient : ℝ) * ((Qset N).card : ℝ) := hsum_univ
    linarith
  let uOf : ℕ → (ZMod N)ˣ := fun m =>
    if h : m.Coprime N then ZMod.unitOfCoprime m h else 1
  have huOf_coe : ∀ m (hm : m ∈ Iset N), (uOf m : ZMod N) = (m : ZMod N) := by
    intro m hm
    have hcop := ((mem_I).mp hm).2.2.2.1
    have hdef : uOf m = ZMod.unitOfCoprime m hcop := by
      dsimp only [uOf]
      exact dif_pos hcop
    rw [hdef]
    exact ZMod.coe_unitOfCoprime m hcop
  have hBsum_zero : ∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
      Fsum N (Bset N) χ = 0 := by
    intro χ hoddval
    let φ : ℕ → ℕ := fun b => N - b
    have hφinj : Set.InjOn φ (Bset N : Set ℕ) := by
      intro b1 hb1 b2 hb2 heq
      rw [Finset.mem_coe] at hb1 hb2
      have hb1I := mem_A_to_I (Finset.mem_union_left (Qset N) hb1)
      have hb2I := mem_A_to_I (Finset.mem_union_left (Qset N) hb2)
      have h1N := ((mem_I).mp hb1I).1
      have h2N := ((mem_I).mp hb2I).1
      dsimp only [φ] at heq
      omega
    have hφimage : (Bset N).image φ = Bset N := by
      ext x
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
        exact B_reflect hb
      · intro hx
        refine Finset.mem_image.mpr ⟨φ x, B_reflect hx, ?_⟩
        have hxI := mem_A_to_I (Finset.mem_union_left (Qset N) hx)
        have hxN := ((mem_I).mp hxI).1
        dsimp only [φ]
        omega
    have hterm : ∀ b ∈ Bset N, χ (((φ b : ℕ) : ZMod N)) = - χ (b : ZMod N) := by
      intro b hb
      have hbI := mem_A_to_I (Finset.mem_union_left (Qset N) hb)
      have hbN : b < N := ((mem_I).mp hbI).1
      have hcast : ((N - b : ℕ) : ZMod N) = -(b : ZMod N) := by
        have hsum : ((N - b : ℕ) : ZMod N) + (b : ZMod N) = 0 := by
          rw [← Nat.cast_add]
          have : (N - b) + b = N := by omega
          rw [this]
          simp
        exact eq_neg_of_add_eq_zero_left hsum
      have hcop := ((mem_I).mp hbI).2.2.2.1
      let ub : (ZMod N)ˣ := ZMod.unitOfCoprime b hcop
      have hcoe : (ub : ZMod N) = (b : ZMod N) := ZMod.coe_unitOfCoprime b hcop
      calc χ (((N - b : ℕ) : ZMod N)) = χ (-(b : ZMod N)) := by rw [hcast]
        _ = χ ((-1 : ZMod N) * (b : ZMod N)) := by
              congr 1
              rw [← hcoe]
              simp
        _ = χ (-1 : ZMod N) * χ (b : ZMod N) := by rw [map_mul]
        _ = - χ (b : ZMod N) := by rw [hoddval]; ring
    have hSphi : (∑ b ∈ Bset N, χ (((φ b : ℕ) : ZMod N))) = Fsum N (Bset N) χ := by
      calc (∑ b ∈ Bset N, χ (((φ b : ℕ) : ZMod N)))
          = ∑ x ∈ (Bset N).image φ, χ (x : ZMod N) :=
            (Finset.sum_image (f := fun x : ℕ => χ (x : ZMod N)) (g := φ) hφinj).symm
        _ = ∑ x ∈ Bset N, χ (x : ZMod N) := by rw [hφimage]
    have hSneg : (∑ b ∈ Bset N, χ (((φ b : ℕ) : ZMod N))) = - Fsum N (Bset N) χ := by
      rw [Finset.sum_congr rfl (fun b hb => hterm b hb), Finset.sum_neg_distrib]
    have hEq : Fsum N (Bset N) χ = - Fsum N (Bset N) χ :=
      hSphi.symm.trans hSneg
    have h2S : (2:ℂ) * Fsum N (Bset N) χ = 0 := by
      linear_combination hEq
    rcases mul_eq_zero.mp h2S with h | h
    · norm_num at h
    · exact h
  have hAeqQ : ∀ χ : DirichletCharacter ℂ N, χ (-1) = -1 →
      Fsum N (Aset N) χ = Fsum N (Qset N) χ := by
    intro χ hoddval
    show (∑ m ∈ Aset N, χ (m : ZMod N)) = ∑ m ∈ Qset N, χ (m : ZMod N)
    rw [show Aset N = Bset N ∪ Qset N from rfl, Finset.sum_union (A_disjoint_BQ (N := N))]
    change (∑ m ∈ Bset N, χ (m : ZMod N)) + (∑ m ∈ Qset N, χ (m : ZMod N)) =
      ∑ m ∈ Qset N, χ (m : ZMod N)
    have hB0 : (∑ m ∈ Bset N, χ (m : ZMod N)) = 0 := hBsum_zero χ hoddval
    rw [hB0, zero_add]
  have hUeqOdd : (∑ χ ∈ U, ‖Fsum N (Aset N) χ‖ ^ 2) =
      ∑ χ ∈ O, ‖Fsum N (Aset N) χ‖ ^ 2 := by
    have hsub : U ⊆ O := by
      intro χ hχ
      have hh := Finset.mem_filter.mp hχ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hh.2.1⟩
    apply Finset.sum_subset hsub
    intro χ hχO hχU
    have hoddval := (Finset.mem_filter.mp hχO).2
    have hF0 : Fsum N (Aset N) χ = 0 := by
      by_contra hne
      exact hχU (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hoddval, hne⟩)
    simp [hF0]
  have hbound_term : ∀ χ ∈ O, ‖Fsum N (Aset N) χ‖ ^ 2 ≤
      (((Qset N).card : ℝ)) ^ 2 := by
    intro χ hχO
    have hoddval := (Finset.mem_filter.mp hχO).2
    rw [hAeqQ χ hoddval]
    have hnorm_le : ‖Fsum N (Qset N) χ‖ ≤ ((Qset N).card : ℝ) := by
      rw [Fsum]
      calc ‖∑ m ∈ Qset N, χ (m : ZMod N)‖
          ≤ ∑ m ∈ Qset N, ‖χ (m : ZMod N)‖ := norm_sum_le _ _
        _ = ∑ m ∈ Qset N, (1:ℝ) := by
            apply Finset.sum_congr rfl
            intro m hm
            have hmI := mem_A_to_I (Finset.mem_union_right (Bset N) hm)
            have hcop := ((mem_I).mp hmI).2.2.2.1
            let um : (ZMod N)ˣ := ZMod.unitOfCoprime m hcop
            have hcoe : (um : ZMod N) = (m : ZMod N) := ZMod.coe_unitOfCoprime m hcop
            rw [← hcoe]
            exact χ.unit_norm_eq_one um
        _ = ((Qset N).card : ℝ) := by simp
    have h0 : 0 ≤ ‖Fsum N (Qset N) χ‖ := norm_nonneg _
    have hc0 : 0 ≤ ((Qset N).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hUbound : (∑ χ ∈ U, ‖Fsum N (Aset N) χ‖ ^ 2) ≤
      (U.card : ℝ) * (((Qset N).card : ℝ)) ^ 2 := by
    calc (∑ χ ∈ U, ‖Fsum N (Aset N) χ‖ ^ 2)
        ≤ ∑ χ ∈ U, (((Qset N).card : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro χ hχU
          have hh := Finset.mem_filter.mp hχU
          exact hbound_term χ (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hh.2.1⟩)
      _ = (U.card : ℝ) * (((Qset N).card : ℝ)) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h1 : (N.totient : ℝ) * ((Qset N).card : ℝ) / 2 ≤
      (U.card : ℝ) * (((Qset N).card : ℝ)) ^ 2 := by
    rw [← hodd, ← hUeqOdd]
    exact hUbound
  have hQpos_nat : 0 < (Qset N).card := Finset.card_pos.mpr hQne
  have hQpos : (0:ℝ) < ((Qset N).card : ℝ) := by exact_mod_cast hQpos_nat
  have h2 : (N.totient : ℝ) * ((Qset N).card : ℝ) ≤
      (2 * ((Qset N).card : ℝ) * (U.card : ℝ)) * ((Qset N).card : ℝ) := by
    nlinarith [h1]
  have h3 : (N.totient : ℝ) ≤ 2 * ((Qset N).card : ℝ) * (U.card : ℝ) :=
    le_of_mul_le_mul_right h2 hQpos
  exact_mod_cast h3
