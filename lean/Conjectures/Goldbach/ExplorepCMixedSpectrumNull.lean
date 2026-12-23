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

theorem Conjectures.Goldbach.ExplorepCMixedSpectrumNull :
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
    ∀ η : DirichletCharacter ℂ N,
      (∑ χ : DirichletCharacter ℂ N, F B (χ * η) * star (F Q χ)) = 0 ∧
      (∑ χ : DirichletCharacter ℂ N, χ (-1) * F B (χ * η) * star (F Q χ)) = 0
    ) := by
  classical
  intro N _ hN heven
  dsimp only
  change ∀ η : DirichletCharacter ℂ N,
      (∑ χ : DirichletCharacter ℂ N,
        Fsum N (Bset N) (χ * η) * star (Fsum N (Qset N) χ)) = 0 ∧
      (∑ χ : DirichletCharacter ℂ N,
        χ (-1) * Fsum N (Bset N) (χ * η) * star (Fsum N (Qset N) χ)) = 0
  intro η
  have hBtoI : ∀ b ∈ Bset N, b ∈ Iset N := by
    intro b hb
    exact mem_A_to_I (Finset.mem_union_left (Qset N) hb)
  have hQtoI : ∀ u ∈ Qset N, u ∈ Iset N := by
    intro u hu
    exact mem_A_to_I (Finset.mem_union_right (Bset N) hu)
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
  have hstar_term : ∀ (m : ℕ) (hm : m ∈ Iset N) (χ : DirichletCharacter ℂ N),
      star (χ (m : ZMod N)) = χ (((uOf m)⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    intro m hm χ
    rw [← huOf_coe m hm]
    exact star_apply_unit (uOf m) χ
  have hstarFQ : ∀ χ : DirichletCharacter ℂ N,
      star (Fsum N (Qset N) χ) = ∑ u ∈ Qset N, star (χ (u : ZMod N)) := by
    intro χ
    rw [Fsum]
    have h := map_sum (starRingEnd ℂ) (fun u : ℕ => χ (u : ZMod N)) (Qset N)
    simpa [Complex.star_def] using h
  -- expansion identity for first sum
  have hexp1 : ∀ χ : DirichletCharacter ℂ N,
      Fsum N (Bset N) (χ * η) * star (Fsum N (Qset N) χ) =
        ∑ b ∈ Bset N, ∑ u ∈ Qset N,
          η (b : ZMod N) * χ (((uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
    intro χ
    rw [Fsum, hstarFQ, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro u hu
    rw [MulChar.mul_apply]
    have hst := hstar_term u (hQtoI u hu) χ
    rw [hst]
    have hmul : χ (b : ZMod N) * χ (((uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N) =
        χ (((uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
      rw [← huOf_coe b (hBtoI b hb), ← map_mul]
      congr 1
    rw [← hmul]
    ring
  have hexp2 : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) * Fsum N (Bset N) (χ * η) * star (Fsum N (Qset N) χ) =
        ∑ b ∈ Bset N, ∑ u ∈ Qset N,
          η (b : ZMod N) *
            χ ((((-1 : (ZMod N)ˣ) * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
    intro χ
    rw [Fsum, hstarFQ]
    rw [show χ (-1) * (∑ b ∈ Bset N, (χ * η) (b : ZMod N)) =
        ∑ b ∈ Bset N, χ (-1) * (χ * η) (b : ZMod N) by rw [Finset.mul_sum]]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro u hu
    rw [MulChar.mul_apply]
    have hst := hstar_term u (hQtoI u hu) χ
    rw [hst]
    have hmul : χ (-1 : ZMod N) * (χ (b : ZMod N) * χ (((uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) =
        χ ((((-1 : (ZMod N)ˣ) * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
      rw [show (-1 : ZMod N) = (((-1 : (ZMod N)ˣ)) : ZMod N) from by simp]
      rw [← huOf_coe b (hBtoI b hb), ← map_mul, ← map_mul]
      congr 1
      simp [Units.val_mul]
    calc (χ (-1 : ZMod N) * (χ (b : ZMod N) * η (b : ZMod N))) * χ (((uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)
        = η (b : ZMod N) * (χ (-1 : ZMod N) * (χ (b : ZMod N) * χ (((uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N))) := by ring
      _ = η (b : ZMod N) * χ ((((-1 : (ZMod N)ˣ) * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by rw [hmul]
  -- inner sums vanish
  have hzero1 : ∀ b ∈ Bset N, ∀ u ∈ Qset N,
      (∑ χ : DirichletCharacter ℂ N,
        η (b : ZMod N) * χ (((uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N))) = 0 := by
    intro b hb u hu
    have hbu : b ≠ u := fun h => B_not_Q hb (h ▸ hu)
    have hz : ((uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N) ≠ 1 := by
      intro h
      have hunit : uOf b * (uOf u)⁻¹ = 1 := Units.ext h
      have hbeq : uOf b = uOf u := by
        calc uOf b = uOf b * (uOf u)⁻¹ * uOf u := by group
          _ = 1 * uOf u := by rw [hunit]
          _ = uOf u := by simp
      have hcoeeq : (b : ZMod N) = (u : ZMod N) := by
        have := congrArg (fun x : (ZMod N)ˣ => ((x : ZMod N))) hbeq
        simpa [huOf_coe b (hBtoI b hb), huOf_coe u (hQtoI u hu)] using this
      have hbN : b < N := ((mem_I).mp (hBtoI b hb)).1
      have huN : u < N := ((mem_I).mp (hQtoI u hu)).1
      have hv := congrArg ZMod.val hcoeeq
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hbN, Nat.mod_eq_of_lt huN] at hv
      exact hbu hv
    rw [← Finset.mul_sum]
    have hsum0 : (∑ χ : DirichletCharacter ℂ N,
        χ (((uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N))) = 0 := by
      rw [DirichletCharacter.sum_characters_eq ℂ (n := N), if_neg hz]
    rw [hsum0, mul_zero]
  have hzero2 : ∀ b ∈ Bset N, ∀ u ∈ Qset N,
      (∑ χ : DirichletCharacter ℂ N,
        η (b : ZMod N) *
          χ ((((-1 : (ZMod N)ˣ) * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N))) = 0 := by
    intro b hb u hu
    have hz : ((((-1 : (ZMod N)ˣ) * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) ≠ 1 := by
      intro h
      have hunit : (-1 : (ZMod N)ˣ) * uOf b * (uOf u)⁻¹ = 1 := Units.ext h
      have h2 : (-1 : (ZMod N)ˣ) * uOf b = uOf u := by
        calc (-1 : (ZMod N)ˣ) * uOf b
            = ((-1 : (ZMod N)ˣ) * uOf b * (uOf u)⁻¹) * uOf u := by group
          _ = 1 * uOf u := by rw [hunit]
          _ = uOf u := by simp
      have h3 : uOf b = (-1 : (ZMod N)ˣ) * uOf u := by
        have hc := congrArg (fun x : (ZMod N)ˣ => (-1 : (ZMod N)ˣ) * x) h2
        have hneg1 : (-1 : (ZMod N)ˣ) * (-1 : (ZMod N)ˣ) = 1 := by
          apply Units.ext
          simp
        have hleft : (-1 : (ZMod N)ˣ) * ((-1 : (ZMod N)ˣ) * uOf b) = uOf b := by
          rw [← mul_assoc, hneg1, one_mul]
        rw [hleft] at hc
        exact hc
      have hcoeeq : (b : ZMod N) = -(u : ZMod N) := by
        have := congrArg (fun x : (ZMod N)ˣ => ((x : ZMod N))) h3
        simpa [huOf_coe b (hBtoI b hb), huOf_coe u (hQtoI u hu), Units.val_mul] using this
      have hsum0 : ((b + u : ℕ) : ZMod N) = 0 := by
        push_cast
        rw [hcoeeq]
        simp
      have hdvd : N ∣ b + u := (ZMod.natCast_eq_zero_iff (b + u) N).mp hsum0
      have hbN : b < N := ((mem_I).mp (hBtoI b hb)).1
      have huN : u < N := ((mem_I).mp (hQtoI u hu)).1
      have hbpos : 0 < b := by
        have hmlo := ((mem_I).mp (hBtoI b hb)).2.1
        have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        omega
      have hupos : 0 < u := by
        have hmlo := ((mem_I).mp (hQtoI u hu)).2.1
        have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        omega
      rcases hdvd with ⟨k, hk⟩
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
      have hu_eq : u = N - b := by omega
      have hNB : N - b ∈ Bset N := B_reflect hb
      rw [← hu_eq] at hNB
      exact B_not_Q hNB hu
    rw [← Finset.mul_sum]
    have hsum0 : (∑ χ : DirichletCharacter ℂ N,
        χ ((((-1 : (ZMod N)ˣ) * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N))) = 0 := by
      rw [DirichletCharacter.sum_characters_eq ℂ (n := N), if_neg hz]
    rw [hsum0, mul_zero]
  constructor
  · rw [Finset.sum_congr rfl (fun χ _ => hexp1 χ)]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u hu
    exact hzero1 b hb u hu
  · rw [Finset.sum_congr rfl (fun χ _ => hexp2 χ)]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro b hb
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u hu
    exact hzero2 b hb u hu
