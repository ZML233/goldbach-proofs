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

theorem Conjectures.Goldbach.ExplorepCDilationOverlap :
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
    ∀ t : ℕ, t.Coprime N →
      let H := ∑ χ : DirichletCharacter ℂ N, χ t * F B χ * star (F Q χ)
      H.im = 0 ∧ 0 ≤ H.re ∧ 2 * H.re ≤ d * (B.card : ℝ) ∧ H.re ≤ d * (Q.card : ℝ)
    ) := by
  classical
  intro N _ hN heven
  dsimp only
  change ∀ t : ℕ, t.Coprime N →
    let H := ∑ χ : DirichletCharacter ℂ N,
      χ (t : ZMod N) * Fsum N (Bset N) χ * star (Fsum N (Qset N) χ)
    H.im = 0 ∧ 0 ≤ H.re ∧
      2 * H.re ≤ (N.totient : ℝ) * ((Bset N).card : ℝ) ∧
      H.re ≤ (N.totient : ℝ) * ((Qset N).card : ℝ)
  intro t ht
  let H : ℂ := ∑ χ : DirichletCharacter ℂ N,
    χ (t : ZMod N) * Fsum N (Bset N) χ * star (Fsum N (Qset N) χ)
  change H.im = 0 ∧ 0 ≤ H.re ∧
      2 * H.re ≤ (N.totient : ℝ) * ((Bset N).card : ℝ) ∧
      H.re ≤ (N.totient : ℝ) * ((Qset N).card : ℝ)
  have hBtoI : ∀ b ∈ Bset N, b ∈ Iset N := by
    intro b hb
    exact mem_A_to_I (Finset.mem_union_left (Qset N) hb)
  have hQtoI : ∀ u ∈ Qset N, u ∈ Iset N := by
    intro u hu
    exact mem_A_to_I (Finset.mem_union_right (Bset N) hu)
  let ut : (ZMod N)ˣ := ZMod.unitOfCoprime t ht
  have hut : (ut : ZMod N) = (t : ZMod N) := ZMod.coe_unitOfCoprime t ht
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
  have hstar_term : ∀ (u : ℕ) (hu : u ∈ Iset N) (χ : DirichletCharacter ℂ N),
      star (χ (u : ZMod N)) = χ (((uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N) := by
    intro u hu χ
    rw [← huOf_coe u hu]
    exact star_apply_unit (uOf u) χ
  have hstarFQ : ∀ χ : DirichletCharacter ℂ N,
      star (Fsum N (Qset N) χ) = ∑ u ∈ Qset N, star (χ (u : ZMod N)) := by
    intro χ
    rw [Fsum]
    have h := map_sum (starRingEnd ℂ) (fun u : ℕ => χ (u : ZMod N)) (Qset N)
    simpa [Complex.star_def] using h
  let cond : ℕ → ℕ → Prop := fun b u =>
    ((t : ZMod N) * (b : ZMod N) = (u : ZMod N))
  have hz_iff : ∀ b ∈ Bset N, ∀ u ∈ Qset N,
      (((ut * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N) = 1 ↔ cond b u) := by
    intro b hb u hu
    constructor
    · intro h
      have hunit : ut * uOf b * (uOf u)⁻¹ = 1 := Units.ext h
      have h2 : ut * uOf b = uOf u := by
        calc ut * uOf b = (ut * uOf b * (uOf u)⁻¹) * uOf u := by group
          _ = 1 * uOf u := by rw [hunit]
          _ = uOf u := by simp
      have := congrArg (fun x : (ZMod N)ˣ => ((x : ZMod N))) h2
      simpa [hut, huOf_coe b (hBtoI b hb), huOf_coe u (hQtoI u hu)] using this
    · intro hc
      have h2 : ut * uOf b = uOf u := by
        apply Units.ext
        simpa [hut, huOf_coe b (hBtoI b hb), huOf_coe u (hQtoI u hu)] using hc
      show ((ut * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N) = 1
      rw [h2]
      have huu : uOf u * (uOf u)⁻¹ = 1 := mul_inv_cancel (uOf u)
      rw [huu]
      simp
  have hH_expand : H = ∑ b ∈ Bset N, ∑ u ∈ Qset N,
      (N.totient : ℂ) * (if cond b u then (1:ℂ) else 0) := by
    have hterm : ∀ χ : DirichletCharacter ℂ N,
        χ (t : ZMod N) * Fsum N (Bset N) χ * star (Fsum N (Qset N) χ) =
          ∑ b ∈ Bset N, ∑ u ∈ Qset N,
            χ (((ut * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
      intro χ
      rw [Fsum, hstarFQ]
      rw [show χ (t : ZMod N) * (∑ b ∈ Bset N, χ (b : ZMod N)) =
          ∑ b ∈ Bset N, χ (t : ZMod N) * χ (b : ZMod N) by rw [Finset.mul_sum]]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro u hu
      rw [hstar_term u (hQtoI u hu) χ]
      have hmul : χ (t : ZMod N) * (χ (b : ZMod N) * χ (((uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) =
          χ (((ut * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
        rw [← hut, ← huOf_coe b (hBtoI b hb)]
        rw [← map_mul, ← map_mul]
        congr 1
        simp [Units.val_mul]
        ring
      rw [← hmul]
      ring
    calc H = ∑ χ : DirichletCharacter ℂ N,
          χ (t : ZMod N) * Fsum N (Bset N) χ * star (Fsum N (Qset N) χ) := rfl
      _ = ∑ χ : DirichletCharacter ℂ N, ∑ b ∈ Bset N, ∑ u ∈ Qset N,
            χ (((ut * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
          apply Finset.sum_congr rfl
          intro χ hχ
          exact hterm χ
      _ = ∑ b ∈ Bset N, ∑ u ∈ Qset N, ∑ χ : DirichletCharacter ℂ N,
            χ (((ut * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.sum_comm]
      _ = ∑ b ∈ Bset N, ∑ u ∈ Qset N,
            (N.totient : ℂ) * (if cond b u then (1:ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro u hu
          by_cases hc : cond b u
          · have hz : (((ut * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) = 1 :=
              (hz_iff b hb u hu).mpr hc
            rw [if_pos hc, DirichletCharacter.sum_characters_eq ℂ (n := N),
              if_pos hz]
            simp
          · have hz : (((ut * uOf b * (uOf u)⁻¹ : (ZMod N)ˣ) : ZMod N)) ≠ 1 :=
              fun h => hc ((hz_iff b hb u hu).mp h)
            rw [if_neg hc, DirichletCharacter.sum_characters_eq ℂ (n := N),
              if_neg hz]
            simp
  let SB : Finset ℕ := (Bset N).filter (fun b => ∃ u ∈ Qset N, cond b u)
  have huniq : ∀ b ∈ Bset N, ∀ u1 ∈ Qset N, ∀ u2 ∈ Qset N,
      cond b u1 → cond b u2 → u1 = u2 := by
    intro b hb u1 hu1 u2 hu2 h1 h2
    have hcast : (u1 : ZMod N) = (u2 : ZMod N) := by
      rw [← h1, ← h2]
    have hu1N : u1 < N := ((mem_I).mp (hQtoI u1 hu1)).1
    have hu2N : u2 < N := ((mem_I).mp (hQtoI u2 hu2)).1
    have hv := congrArg ZMod.val hcast
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hu1N, Nat.mod_eq_of_lt hu2N] at hv
    exact hv
  have hH_eq : H = (N.totient : ℂ) * (SB.card : ℂ) := by
    rw [hH_expand]
    have hinnerb : ∀ b ∈ Bset N,
        (∑ u ∈ Qset N, (if cond b u then (1:ℂ) else 0)) =
          if (∃ u ∈ Qset N, cond b u) then 1 else 0 := by
      intro b hb
      by_cases hex : ∃ u ∈ Qset N, cond b u
      · rw [if_pos hex]
        rcases hex with ⟨u0, hu0, hc0⟩
        rw [Finset.sum_eq_single u0]
        · simp [hc0]
        · intro u hu hune
          have hnc : ¬ cond b u := fun h => hune (huniq b hb u hu u0 hu0 h hc0)
          simp [hnc]
        · intro hnot
          exact absurd hu0 hnot
      · rw [if_neg hex]
        apply Finset.sum_eq_zero
        intro u hu
        have hnc : ¬ cond b u := fun h => hex ⟨u, hu, h⟩
        simp [hnc]
    have hstep : (∑ b ∈ Bset N, ∑ u ∈ Qset N,
        (N.totient : ℂ) * (if cond b u then (1:ℂ) else 0)) =
        (N.totient : ℂ) * ∑ b ∈ Bset N,
          (if (∃ u ∈ Qset N, cond b u) then (1:ℂ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      rw [← Finset.mul_sum, hinnerb b hb]
    rw [hstep]
    congr 1
    have hSB := show (∑ b ∈ Bset N, (if (∃ u ∈ Qset N, cond b u) then (1:ℂ) else 0)) =
        (SB.card : ℂ) from by
      rw [show SB = (Bset N).filter (fun b => ∃ u ∈ Qset N, cond b u) from rfl]
      rw [← Finset.sum_filter]
      simp
    exact hSB
  have hHreal : H = (((N.totient : ℝ) * (SB.card : ℝ) : ℝ) : ℂ) := by
    rw [hH_eq]
    push_cast
    ring
  have hHim : H.im = 0 := by
    rw [hHreal]
    simp
  have hHre : H.re = (N.totient : ℝ) * (SB.card : ℝ) := by
    rw [hHreal]
    simp
  -- inject SB into Q
  have hSB_le_Q : SB.card ≤ (Qset N).card := by
    let g : ℕ → ℕ := fun b =>
      if h : ∃ u ∈ Qset N, cond b u then Classical.choose h else 0
    have hg_mem : ∀ b ∈ SB, g b ∈ Qset N := by
      intro b hb
      have hbB := (Finset.mem_filter.mp hb).1
      have hex : ∃ u ∈ Qset N, cond b u := (Finset.mem_filter.mp hb).2
      dsimp only [g]
      rw [dif_pos hex]
      exact (Classical.choose_spec hex).1
    have hg_inj : Set.InjOn g (SB : Set ℕ) := by
      intro b1 hb1 b2 hb2 heq
      rw [Finset.mem_coe] at hb1 hb2
      have hb1B := (Finset.mem_filter.mp hb1).1
      have hb2B := (Finset.mem_filter.mp hb2).1
      have hex1 : ∃ u ∈ Qset N, cond b1 u := (Finset.mem_filter.mp hb1).2
      have hex2 : ∃ u ∈ Qset N, cond b2 u := (Finset.mem_filter.mp hb2).2
      dsimp only [g] at heq
      rw [dif_pos hex1, dif_pos hex2] at heq
      let uc := Classical.choose hex1
      have hucQ : uc ∈ Qset N := (Classical.choose_spec hex1).1
      have hc1 : cond b1 uc := (Classical.choose_spec hex1).2
      have hc2 : cond b2 uc := by
        have hspec2 := Classical.choose_spec hex2
        rw [← heq] at hspec2
        exact hspec2.2
      have h1unit : (((ut * uOf b1 * (uOf uc)⁻¹ : (ZMod N)ˣ) : ZMod N)) = 1 :=
        (hz_iff b1 hb1B uc hucQ).mpr hc1
      have h2unit : (((ut * uOf b2 * (uOf uc)⁻¹ : (ZMod N)ˣ) : ZMod N)) = 1 :=
        (hz_iff b2 hb2B uc hucQ).mpr hc2
      have hu1 : ut * uOf b1 * (uOf uc)⁻¹ = 1 := Units.ext h1unit
      have hu2 : ut * uOf b2 * (uOf uc)⁻¹ = 1 := Units.ext h2unit
      have hbeq1 : ut * uOf b1 = uOf uc := by
        calc ut * uOf b1 = (ut * uOf b1 * (uOf uc)⁻¹) * uOf uc := by group
          _ = 1 * uOf uc := by rw [hu1]
          _ = uOf uc := by simp
      have hbeq2 : ut * uOf b2 = uOf uc := by
        calc ut * uOf b2 = (ut * uOf b2 * (uOf uc)⁻¹) * uOf uc := by group
          _ = 1 * uOf uc := by rw [hu2]
          _ = uOf uc := by simp
      have hbunit : uOf b1 = uOf b2 := by
        calc uOf b1 = ut⁻¹ * (ut * uOf b1) := by group
          _ = ut⁻¹ * (ut * uOf b2) := by rw [hbeq1, hbeq2]
          _ = uOf b2 := by group
      have hcoeeq : (b1 : ZMod N) = (b2 : ZMod N) := by
        have := congrArg (fun x : (ZMod N)ˣ => ((x : ZMod N))) hbunit
        simpa [huOf_coe b1 (hBtoI b1 hb1B), huOf_coe b2 (hBtoI b2 hb2B)] using this
      have hb1N : b1 < N := ((mem_I).mp (hBtoI b1 hb1B)).1
      have hb2N : b2 < N := ((mem_I).mp (hBtoI b2 hb2B)).1
      have hv := congrArg ZMod.val hcoeeq
      simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb1N, Nat.mod_eq_of_lt hb2N] at hv
      exact hv
    exact Finset.card_le_card_of_injOn g hg_mem hg_inj
  -- reflection argument: 2 * SB.card <= B.card
  have h2SB_le_B : 2 * SB.card ≤ (Bset N).card := by
    let refl : ℕ → ℕ := fun b => N - b
    let SB' : Finset ℕ := SB.image refl
    have hSBsubB : SB ⊆ Bset N := by
      intro b hb; exact (Finset.mem_filter.mp hb).1
    have hSB'_subB : SB' ⊆ Bset N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨b, hb, rfl⟩
      exact B_reflect (hSBsubB hb)
    have hrefl_inj : Set.InjOn refl (SB : Set ℕ) := by
      intro b1 hb1 b2 hb2 heq
      rw [Finset.mem_coe] at hb1 hb2
      have hb1N : b1 < N := ((mem_I).mp (hBtoI b1 (hSBsubB hb1))).1
      have hb2N : b2 < N := ((mem_I).mp (hBtoI b2 (hSBsubB hb2))).1
      dsimp only [refl] at heq
      omega
    have hSB'card : SB'.card = SB.card := by
      dsimp only [SB']
      exact Finset.card_image_of_injOn hrefl_inj
    have hdisj : Disjoint SB SB' := by
      rw [Finset.disjoint_left]
      intro x hxSB hxSB'
      rcases Finset.mem_image.mp hxSB' with ⟨b, hbSB, hxb⟩
      have hx_eq : x = N - b := hxb.symm
      have hxB : x ∈ Bset N := hSBsubB hxSB
      have hbB : b ∈ Bset N := hSBsubB hbSB
      have hxI := hBtoI x hxB
      have hbI := hBtoI b hbB
      have hxN : x < N := ((mem_I).mp hxI).1
      have hbN : b < N := ((mem_I).mp hbI).1
      have hbpos : 0 < b := by
        have := ((mem_I).mp hbI).2.1
        have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        omega
      have hex_x : ∃ u ∈ Qset N, cond x u := (Finset.mem_filter.mp hxSB).2
      have hex_b : ∃ v ∈ Qset N, cond b v := (Finset.mem_filter.mp hbSB).2
      rcases hex_x with ⟨u, huQ, hcu⟩
      rcases hex_b with ⟨v, hvQ, hcv⟩
      have huN : u < N := ((mem_I).mp (hQtoI u huQ)).1
      have hvN : v < N := ((mem_I).mp (hQtoI v hvQ)).1
      have hcastx : ((N - b : ℕ) : ZMod N) = -(b : ZMod N) := by
        have hsum : ((N - b : ℕ) : ZMod N) + (b : ZMod N) = 0 := by
          rw [← Nat.cast_add]
          have : (N - b) + b = N := by omega
          rw [this]
          simp
        exact eq_neg_of_add_eq_zero_left hsum
      have hvu : (v : ZMod N) = -(u : ZMod N) := by
        have h1 := hcu
        dsimp only [cond] at h1
        rw [hx_eq, hcastx] at h1
        have h2 := hcv
        dsimp only [cond] at h2
        calc (v : ZMod N) = (t : ZMod N) * (b : ZMod N) := h2.symm
          _ = -((t : ZMod N) * -(b : ZMod N)) := by ring
          _ = -(u : ZMod N) := by rw [h1]
      have hvu_sum : ((u + v : ℕ) : ZMod N) = 0 := by
        push_cast
        rw [hvu]
        simp
      have hdvd : N ∣ u + v := (ZMod.natCast_eq_zero_iff (u + v) N).mp hvu_sum
      have hu_pos : 0 < u := by
        have := ((mem_I).mp (hQtoI u huQ)).2.1
        have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        omega
      have hv_pos : 0 < v := by
        have := ((mem_I).mp (hQtoI v hvQ)).2.1
        have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
        omega
      rcases hdvd with ⟨k, hk⟩
      have hklt : N * k < N * 2 := by rw [← hk]; omega
      have hk2 : k < 2 := Nat.lt_of_mul_lt_mul_left hklt
      have hkpos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk
        omega
      have hk1 : k = 1 := by omega
      rw [hk1, mul_one] at hk
      have hv_eq : v = N - u := by omega
      -- v=N-u in Q subset I => u prime, contradict u semiprime
      have hvI := hQtoI v hvQ
      have hprime_u : u.Prime := by
        have hp := ((mem_I).mp hvI).2.2.2.2
        have heq : N - v = u := by omega
        rwa [heq] at hp
      -- contradiction: u in Q is semiprime
      have hQm := Finset.mem_filter.mp huQ
      rcases hQm.2 with ⟨a, b2, ha, hb2, huab⟩
      have hdvd_a : a ∣ u := ⟨b2, huab⟩
      have haeq : a = u := (Nat.prime_dvd_prime_iff_eq ha hprime_u).mp hdvd_a
      rw [huab] at haeq
      have ha2 := ha.two_le
      have hb22 := hb2.two_le
      nlinarith
    have hcard_union : (SB ∪ SB').card = SB.card + SB'.card :=
      Finset.card_union_of_disjoint hdisj
    have hleB : (SB ∪ SB').card ≤ (Bset N).card := Finset.card_le_card (by
      intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hSBsubB h
      · exact hSB'_subB h)
    rw [hSB'card] at hcard_union
    omega
  refine ⟨hHim, ?_, ?_, ?_⟩
  · rw [hHre]
    positivity
  · rw [hHre]
    have hd : 0 ≤ (N.totient : ℝ) := Nat.cast_nonneg _
    have h2R : 2 * (SB.card : ℝ) ≤ ((Bset N).card : ℝ) := by exact_mod_cast h2SB_le_B
    have hm := mul_le_mul_of_nonneg_left h2R hd
    have hcast2 : (N.totient : ℝ) * (2 * (SB.card : ℝ)) =
        2 * ((N.totient : ℝ) * (SB.card : ℝ)) := by ring
    nlinarith
  · rw [hHre]
    have hd : 0 ≤ (N.totient : ℝ) := Nat.cast_nonneg _
    have hQR : (SB.card : ℝ) ≤ ((Qset N).card : ℝ) := by exact_mod_cast hSB_le_Q
    have hm := mul_le_mul_of_nonneg_left hQR hd
    nlinarith
