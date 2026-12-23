import Mathlib

theorem Conjectures.Goldbach.ExplorepCOddSquareRecovery : (by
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
      (∑ χ : DirichletCharacter ℂ N,
        ((1 - χ (-1)) * F A χ) * ((1 - (χ⁻¹ * η) (-1)) * F A (χ⁻¹ * η))) =
      (N.totient : ℂ) * (1 + η (-1)) * F Q η) := by
  classical
  intro N hN hN8 _hEven I B Q A F _d η
  have hcast_sub : ∀ {m : ℕ}, m ≤ N → ((N - m : ℕ) : ZMod N) = -(m : ZMod N) := by
    intro m hm
    rw [Nat.cast_sub hm, ZMod.natCast_self, zero_sub]
  have hunit_of_coprime : ∀ {m : ℕ}, m.Coprime N → IsUnit (m : ZMod N) := by
    intro m hm
    exact (ZMod.isUnit_iff_coprime m N).mpr hm
  have hchi_sq : ∀ (χ : DirichletCharacter ℂ N), χ (-1) * χ (-1) = 1 := by
    intro χ
    rw [← map_mul, show (-1 : ZMod N) * (-1) = 1 by ring, map_one]
  have hBQ_disj : Disjoint B Q := by
    rw [Finset.disjoint_left]
    intro m hmB hmQ
    have hp : m.Prime := (Finset.mem_filter.mp hmB).2
    rcases (Finset.mem_filter.mp hmQ).2 with ⟨a, b, ha, hb, hmul⟩
    rw [hmul] at hp
    rcases hp.eq_one_or_self_of_dvd a ⟨b, rfl⟩ with h1 | hself
    · exact ha.ne_one h1
    · have hb1 : b = 1 := by
        have hpos : 0 < a := ha.pos
        nlinarith only [hself, hpos]
      exact hb.ne_one hb1
  have hB_vanish : ∀ (χ : DirichletCharacter ℂ N), (1 - χ (-1)) * F B χ = 0 := by
    intro χ
    have hinv : F B χ = χ (-1) * F B χ := by
      change (∑ m ∈ B, χ m) = χ (-1) * ∑ m ∈ B, χ m
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun m => N - m) ?_ ?_ ?_ ?_
      · intro m hm
        have hmI : m ∈ I := (Finset.mem_filter.mp hm).1
        have hmP : m.Prime := (Finset.mem_filter.mp hm).2
        have hspec := Finset.mem_filter.mp hmI
        have hlt : m < N := Finset.mem_range.mp hspec.1
        rcases hspec.2 with ⟨hlo, hhi, hcop, hNmp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_, ?_, ?_⟩, hNmp⟩
        · omega
        · omega
        · omega
        · exact (Nat.coprime_self_sub_left (le_of_lt hlt)).mpr hcop
        · rw [Nat.sub_sub_self (le_of_lt hlt)]
          exact hmP
      · intro m₁ hm₁ m₂ hm₂ hEq
        dsimp only at hEq
        have h1 : m₁ < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₁).1).1
        have h2 : m₂ < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm₂).1).1
        omega
      · intro m hm
        have hmI : m ∈ I := (Finset.mem_filter.mp hm).1
        have hmP : m.Prime := (Finset.mem_filter.mp hm).2
        have hspec := Finset.mem_filter.mp hmI
        have hlt : m < N := Finset.mem_range.mp hspec.1
        rcases hspec.2 with ⟨hlo, hhi, hcop, hNmp⟩
        refine ⟨N - m, ?_, Nat.sub_sub_self (le_of_lt hlt)⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_, ?_, ?_⟩, hNmp⟩
        · omega
        · omega
        · omega
        · exact (Nat.coprime_self_sub_left (le_of_lt hlt)).mpr hcop
        · rw [Nat.sub_sub_self (le_of_lt hlt)]
          exact hmP
      · intro m hm
        have hlt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
        have hsub : ((N - m : ℕ) : ZMod N) = -(m : ZMod N) := hcast_sub (le_of_lt hlt)
        rw [hsub, show -(m : ZMod N) = (-1 : ZMod N) * (m : ZMod N) by ring, map_mul,
          ← mul_assoc, hchi_sq χ, one_mul]
    linear_combination hinv
  have hFA : ∀ (χ : DirichletCharacter ℂ N), (1 - χ (-1)) * F A χ = (1 - χ (-1)) * F Q χ := by
    intro χ
    have hsplit : F A χ = F B χ + F Q χ := by
      change (∑ m ∈ B ∪ Q, χ m) = (∑ m ∈ B, χ m) + ∑ m ∈ Q, χ m
      exact Finset.sum_union hBQ_disj
    rw [hsplit, mul_add, hB_vanish χ, zero_add]
  have hchi_inv_neg1 : ∀ (χ : DirichletCharacter ℂ N), χ⁻¹ (-1) = χ (-1) := by
    intro χ
    have hsq := hchi_sq χ
    have hmul : χ⁻¹ (-1) * χ (-1) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply isUnit_one.neg]
    exact mul_right_cancel₀ (by intro h; rw [h, zero_mul] at hsq; exact zero_ne_one hsq) (hmul.trans hsq.symm)
  have hstep1 :
      (∑ χ : DirichletCharacter ℂ N,
        ((1 - χ (-1)) * F A χ) * ((1 - (χ⁻¹ * η) (-1)) * F A (χ⁻¹ * η))) =
      (1 + η (-1)) * ∑ χ : DirichletCharacter ℂ N,
        (1 - χ (-1)) * (F Q χ * F Q (χ⁻¹ * η)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro χ _
    rw [hFA χ, hFA (χ⁻¹ * η), MulChar.mul_apply, hchi_inv_neg1 χ]
    have hsq := hchi_sq χ
    linear_combination (F Q χ * F Q (χ⁻¹ * η) * η (-1)) * hsq
  rw [hstep1]
  have hstep2 :
      (∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (F Q χ * F Q (χ⁻¹ * η))) =
      ∑ m ∈ Q, ∑ n ∈ Q, η n *
        (∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ m * χ⁻¹ n)) := by
    trans ∑ χ : DirichletCharacter ℂ N, ∑ m ∈ Q, ∑ n ∈ Q,
        η n * ((1 - χ (-1)) * (χ m * χ⁻¹ n))
    · refine Finset.sum_congr rfl ?_
      intro χ _
      change (1 - χ (-1)) * ((∑ m ∈ Q, χ m) * (∑ n ∈ Q, (χ⁻¹ * η) n)) = _
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [MulChar.mul_apply]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro m _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro n _
      rw [← Finset.mul_sum]
  rw [hstep2]
  have hinner : ∀ m ∈ Q, ∀ n ∈ Q,
      (∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ m * χ⁻¹ n)) =
        if m = n then (N.totient : ℂ) else 0 := by
    intro m hm n hn
    have hm_spec := Finset.mem_filter.mp (Finset.mem_filter.mp hm).1
    have hn_spec := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    have hm_lt : m < N := Finset.mem_range.mp hm_spec.1
    have hn_lt : n < N := Finset.mem_range.mp hn_spec.1
    have hm_cop : m.Coprime N := hm_spec.2.2.2.1
    have hn_cop : n.Coprime N := hn_spec.2.2.2.1
    have hn_unit : IsUnit (n : ZMod N) := hunit_of_coprime hn_cop
    have hinv_eq : ∀ (χ : DirichletCharacter ℂ N), χ⁻¹ (n : ZMod N) = χ (n : ZMod N)⁻¹ := by
      intro χ
      have h1 : χ⁻¹ (n : ZMod N) * χ (n : ZMod N) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hn_unit]
      have h2 : χ (n : ZMod N)⁻¹ * χ (n : ZMod N) = 1 := by
        rw [← map_mul, ZMod.inv_mul_of_unit _ hn_unit, map_one]
      have hne : χ (n : ZMod N) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact zero_ne_one h1
      exact mul_right_cancel₀ hne (h1.trans h2.symm)
    have hrew :
        (∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ m * χ⁻¹ n)) =
        (∑ χ : DirichletCharacter ℂ N, χ (n : ZMod N)⁻¹ * χ (m : ZMod N)) -
        (∑ χ : DirichletCharacter ℂ N, χ (n : ZMod N)⁻¹ * χ ((N - m : ℕ) : ZMod N)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro χ _
      rw [hinv_eq χ, hcast_sub (le_of_lt hm_lt),
        show -(m : ZMod N) = (-1 : ZMod N) * (m : ZMod N) by ring, map_mul]
      ring
    rw [hrew,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hn_unit,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hn_unit]
    have hne_sub : (n : ZMod N) ≠ ((N - m : ℕ) : ZMod N) := by
      intro hval
      have hlt_sub : N - m < N := by
        have hlo : N ≤ 4 * m := hm_spec.2.1
        omega
      have heq : n = N - m := by
        have h1 := congrArg ZMod.val hval
        rwa [ZMod.val_natCast_of_lt hn_lt, ZMod.val_natCast_of_lt hlt_sub] at h1
      have hNmp : (N - m).Prime := hm_spec.2.2.2.2
      rw [← heq] at hNmp
      rcases (Finset.mem_filter.mp hn).2 with ⟨a, b, ha, hb, hmul⟩
      rw [hmul] at hNmp
      rcases hNmp.eq_one_or_self_of_dvd a ⟨b, rfl⟩ with h1 | hself
      · exact ha.ne_one h1
      · have hb1 : b = 1 := by
          have hpos : 0 < a := ha.pos
          nlinarith only [hself, hpos]
        exact hb.ne_one hb1
    have heq_iff : (n : ZMod N) = (m : ZMod N) ↔ m = n := by
      constructor
      · intro h
        have h1 := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt hn_lt, ZMod.val_natCast_of_lt hm_lt] at h1
        exact h1.symm
      · intro h
        rw [h]
    rw [if_neg hne_sub, sub_zero]
    by_cases hmn : m = n
    · rw [if_pos (heq_iff.mpr hmn), if_pos hmn]
    · rw [if_neg (mt heq_iff.mp hmn), if_neg hmn]
  have hstep3 :
      (∑ m ∈ Q, ∑ n ∈ Q, η n * ∑ χ : DirichletCharacter ℂ N, (1 - χ (-1)) * (χ m * χ⁻¹ n)) =
      (N.totient : ℂ) * F Q η := by
    change _ = (N.totient : ℂ) * ∑ m ∈ Q, η m
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro m hm
    trans ∑ n ∈ Q, if m = n then η n * (N.totient : ℂ) else 0
    · refine Finset.sum_congr rfl ?_
      intro n hn
      rw [hinner m hm n hn]
      split_ifs <;> ring
    · simp only [Finset.sum_ite_eq, hm, ite_true]
      ring
  rw [hstep3]
  ring
