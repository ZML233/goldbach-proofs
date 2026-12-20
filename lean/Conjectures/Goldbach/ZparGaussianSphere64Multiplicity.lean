import Mathlib

theorem Conjectures.Goldbach.ZparGaussianSphere64Multiplicity : (by
  classical
  exact (
(∀ (N : ℕ), 4 < N → N % 4 = 2 →
    let box : Finset ℤ := Finset.Icc (-(Int.ofNat N)) (Int.ofNat N);
    let coords : Finset (ℤ × ℤ) := box ×ˢ box;
    ((coords ×ˢ coords).filter (fun pair : (ℤ × ℤ) × (ℤ × ℤ) =>
      let n1 : ℕ := (pair.1.1 * pair.1.1 + pair.1.2 * pair.1.2).natAbs;
      let n2 : ℕ := (pair.2.1 * pair.2.1 + pair.2.2 * pair.2.2).natAbs;
      n1 + n2 = N ∧ Nat.Prime n1 ∧ n1 % 4 = 1 ∧ Nat.Prime n2 ∧ n2 % 4 = 1)).card =
    64 * ((Finset.Icc 1 N).filter (fun p =>
      Nat.Prime p ∧ p % 4 = 1 ∧ Nat.Prime (N - p) ∧ (N - p) % 4 = 1)).card)
)) := by
  classical
  have hrep_card : ∀ (N p : ℕ), p.Prime → p % 4 = 1 → p ≤ N →
      let box : Finset ℤ := Finset.Icc (-(Int.ofNat N)) (Int.ofNat N)
      ((box ×ˢ box).filter (fun z : ℤ × ℤ => (z.1 * z.1 + z.2 * z.2).natAbs = p)).card = 8 := by
    intro N p hp hp4 hpN box
    haveI : Fact p.Prime := ⟨hp⟩
    obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (show p % 4 ≠ 3 by omega)
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow (by norm_num), zero_add, sq] at hab
      rcases hp.eq_one_or_self_of_dvd b ⟨b, hab.symm⟩ with hb1 | hbp
      · rw [hb1] at hab
        have := hp.two_le
        omega
      · rw [hbp] at hab
        have hpos := hp.two_le
        nlinarith
    have hb_pos : 0 < b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, zero_pow (by norm_num), add_zero, sq] at hab
      rcases hp.eq_one_or_self_of_dvd a ⟨a, hab.symm⟩ with ha1 | hap
      · rw [ha1] at hab
        have := hp.two_le
        omega
      · rw [hap] at hab
        have hpos := hp.two_le
        nlinarith
    have hab_ne : a ≠ b := by
      intro heq
      rw [heq] at hab
      omega
    let u : ℤ := a
    let v : ℤ := b
    have hu_pos : 0 < u := by dsimp only [u]; omega
    have hv_pos : 0 < v := by dsimp only [v]; omega
    have huv_ne : u ≠ v := by dsimp only [u, v]; omega
    have huv_sq : u * u + v * v = (p : ℤ) := by
      dsimp only [u, v]
      have : ((a ^ 2 + b ^ 2 : ℕ) : ℤ) = (p : ℤ) := by exact_mod_cast hab
      linarith [sq (a : ℤ), sq (b : ℤ), (by push_cast at this; exact this : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 = (p : ℤ))]
    have hu_le : u ≤ (N : ℤ) := by
      have : u * u ≤ (p : ℤ) := by nlinarith
      nlinarith
    have hv_le : v ≤ (N : ℤ) := by
      have : v * v ≤ (p : ℤ) := by nlinarith
      nlinarith
    let S : Finset (ℤ × ℤ) :=
      {(u, v), (u, -v), (-u, v), (-u, -v), (v, u), (v, -u), (-v, u), (-v, -u)}
    have hS_card : S.card = 8 := by
      dsimp only [S]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega)]
      rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_singleton, Prod.mk.injEq]
        rintro ⟨h1, h2⟩
        omega)]
      rw [Finset.card_singleton]
    have hEq : (box ×ˢ box).filter (fun z : ℤ × ℤ => (z.1 * z.1 + z.2 * z.2).natAbs = p) = S := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, box, Finset.mem_Icc, S,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨_, hxy_nat⟩
        have hxy_nn : 0 ≤ x * x + y * y := by nlinarith [mul_self_nonneg x, mul_self_nonneg y]
        have hxy : x * x + y * y = (p : ℤ) := by
          have : ((x * x + y * y).natAbs : ℤ) = (p : ℤ) := by exact_mod_cast hxy_nat
          rwa [Int.natAbs_of_nonneg hxy_nn] at this
        have hmul : (p : ℤ) ∣ (x * v - y * u) * (x * v + y * u) := by
          refine ⟨v * v - y * y, ?_⟩
          linear_combination v * v * hxy - y * y * huv_sq
        have hprime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hsq_le_one : ∀ k : ℤ, k * k ≤ 1 → k = 0 ∨ k = 1 ∨ k = -1 := by
          intro k hk
          have hlo : -1 ≤ k := by
            by_contra h
            have h2 : 2 ≤ -k := by omega
            have h4 : (2 : ℤ) * 2 ≤ (-k) * (-k) := Int.mul_le_mul h2 h2 (by norm_num) (by omega)
            linarith
          have hhi : k ≤ 1 := by
            by_contra h
            have h2 : 2 ≤ k := by omega
            have h4 : (2 : ℤ) * 2 ≤ k * k := Int.mul_le_mul h2 h2 (by norm_num) (by omega)
            linarith
          omega
        have hcase_eq : (x * x = u * u ∧ y * y = v * v) ∨ (x * x = v * v ∧ y * y = u * u) := by
          have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
          rcases hprime_int.dvd_or_dvd hmul with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hbf : (x * u + y * v) ^ 2 + (x * v - y * u) ^ 2 = (p : ℤ) ^ 2 := by
              linear_combination (u * u + v * v) * hxy + (p : ℤ) * huv_sq
            rw [hk] at hbf
            have hk_le : k * k ≤ 1 := by
              have hsqk : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * (k * k) := by ring
              rw [hsqk] at hbf
              have h1 : (p : ℤ) ^ 2 * (k * k) ≤ (p : ℤ) ^ 2 * 1 := by
                rw [mul_one]
                linarith [sq_nonneg (x * u + y * v), hbf]
              exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hp_pos)
            rcases hsq_le_one k hk_le with rfl | rfl | rfl
            · left
              have hrel : x * v = y * u := by linarith
              have hy2 : y * y * (p : ℤ) = v * v * (p : ℤ) := by
                linear_combination -huv_sq * (y * y) + hxy * (v * v) - (x * v + y * u) * hrel
              have hy_eq : y * y = v * v := mul_right_cancel₀ (ne_of_gt hp_pos) hy2
              exact ⟨by linarith, hy_eq⟩
            · right
              have h0 : (x * u + y * v) ^ 2 = 0 := by
                have h1 : ((p : ℤ) * 1) ^ 2 = (p : ℤ) ^ 2 := by ring
                linarith [hbf, h1, sq_nonneg (x * u + y * v)]
              have hrel : x * u = -(y * v) := by
                have := sq_eq_zero_iff.mp h0; linarith
              have hy2 : y * y * (p : ℤ) = u * u * (p : ℤ) := by
                linear_combination -huv_sq * (y * y) + hxy * (u * u) - (x * u - y * v) * hrel
              have hy_eq : y * y = u * u := mul_right_cancel₀ (ne_of_gt hp_pos) hy2
              exact ⟨by linarith, hy_eq⟩
            · right
              have h0 : (x * u + y * v) ^ 2 = 0 := by
                have h1 : ((p : ℤ) * (-1)) ^ 2 = (p : ℤ) ^ 2 := by ring
                linarith [hbf, h1, sq_nonneg (x * u + y * v)]
              have hrel : x * u = -(y * v) := by
                have := sq_eq_zero_iff.mp h0; linarith
              have hy2 : y * y * (p : ℤ) = u * u * (p : ℤ) := by
                linear_combination -huv_sq * (y * y) + hxy * (u * u) - (x * u - y * v) * hrel
              have hy_eq : y * y = u * u := mul_right_cancel₀ (ne_of_gt hp_pos) hy2
              exact ⟨by linarith, hy_eq⟩
          · have hbf : (x * u - y * v) ^ 2 + (x * v + y * u) ^ 2 = (p : ℤ) ^ 2 := by
              linear_combination (u * u + v * v) * hxy + (p : ℤ) * huv_sq
            rw [hk] at hbf
            have hk_le : k * k ≤ 1 := by
              have hsqk : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * (k * k) := by ring
              rw [hsqk] at hbf
              have h1 : (p : ℤ) ^ 2 * (k * k) ≤ (p : ℤ) ^ 2 * 1 := by
                rw [mul_one]
                linarith [sq_nonneg (x * u - y * v), hbf]
              exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hp_pos)
            rcases hsq_le_one k hk_le with rfl | rfl | rfl
            · left
              have hrel : x * v = -(y * u) := by linarith
              have hy2 : y * y * (p : ℤ) = v * v * (p : ℤ) := by
                linear_combination -huv_sq * (y * y) + hxy * (v * v) - (x * v - y * u) * hrel
              have hy_eq : y * y = v * v := mul_right_cancel₀ (ne_of_gt hp_pos) hy2
              exact ⟨by linarith, hy_eq⟩
            · right
              have h0 : (x * u - y * v) ^ 2 = 0 := by
                have h1 : ((p : ℤ) * 1) ^ 2 = (p : ℤ) ^ 2 := by ring
                linarith [hbf, h1, sq_nonneg (x * u - y * v)]
              have hrel : x * u = y * v := by
                have := sq_eq_zero_iff.mp h0; linarith
              have hy2 : y * y * (p : ℤ) = u * u * (p : ℤ) := by
                linear_combination -huv_sq * (y * y) + hxy * (u * u) - (x * u + y * v) * hrel
              have hy_eq : y * y = u * u := mul_right_cancel₀ (ne_of_gt hp_pos) hy2
              exact ⟨by linarith, hy_eq⟩
            · right
              have h0 : (x * u - y * v) ^ 2 = 0 := by
                have h1 : ((p : ℤ) * (-1)) ^ 2 = (p : ℤ) ^ 2 := by ring
                linarith [hbf, h1, sq_nonneg (x * u - y * v)]
              have hrel : x * u = y * v := by
                have := sq_eq_zero_iff.mp h0; linarith
              have hy2 : y * y * (p : ℤ) = u * u * (p : ℤ) := by
                linear_combination -huv_sq * (y * y) + hxy * (u * u) - (x * u + y * v) * hrel
              have hy_eq : y * y = u * u := mul_right_cancel₀ (ne_of_gt hp_pos) hy2
              exact ⟨by linarith, hy_eq⟩
        rcases hcase_eq with ⟨hx2, hy2⟩ | ⟨hx2, hy2⟩
        · have hx_s : x = u ∨ x = -u :=
            sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, sq]; exact hx2)
          have hy_s : y = v ∨ y = -v :=
            sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, sq]; exact hy2)
          rcases hx_s with rfl | rfl <;> rcases hy_s with rfl | rfl
          · left; exact ⟨rfl, rfl⟩
          · right; left; exact ⟨rfl, rfl⟩
          · right; right; left; exact ⟨rfl, rfl⟩
          · right; right; right; left; exact ⟨rfl, rfl⟩
        · have hx_s : x = v ∨ x = -v :=
            sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, sq]; exact hx2)
          have hy_s : y = u ∨ y = -u :=
            sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [sq, sq]; exact hy2)
          rcases hx_s with rfl | rfl <;> rcases hy_s with rfl | rfl
          · right; right; right; right; left; exact ⟨rfl, rfl⟩
          · right; right; right; right; right; left; exact ⟨rfl, rfl⟩
          · right; right; right; right; right; right; left; exact ⟨rfl, rfl⟩
          · right; right; right; right; right; right; right; exact ⟨rfl, rfl⟩
      · simp only [Int.ofNat_eq_natCast]
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [show u * u + v * v = (p : ℤ) by linarith]; exact Int.natAbs_natCast p⟩
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [show u * u + (-v) * (-v) = (p : ℤ) by linarith]; exact Int.natAbs_natCast p⟩
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [show (-u) * (-u) + v * v = (p : ℤ) by linarith]; exact Int.natAbs_natCast p⟩
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [show (-u) * (-u) + (-v) * (-v) = (p : ℤ) by linarith]; exact Int.natAbs_natCast p⟩
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [show v * v + u * u = (p : ℤ) by linarith]; exact Int.natAbs_natCast p⟩
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [show v * v + (-u) * (-u) = (p : ℤ) by linarith]; exact Int.natAbs_natCast p⟩
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [show (-v) * (-v) + u * u = (p : ℤ) by linarith]; exact Int.natAbs_natCast p⟩
        · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by rw [show (-v) * (-v) + (-u) * (-u) = (p : ℤ) by linarith]; exact Int.natAbs_natCast p⟩
    rw [hEq, hS_card]
  intro N _ _ box coords
  let T : Finset ℕ := (Finset.Icc 1 N).filter (fun p =>
    Nat.Prime p ∧ p % 4 = 1 ∧ Nat.Prime (N - p) ∧ (N - p) % 4 = 1)
  let rep : ℕ → Finset (ℤ × ℤ) := fun p =>
    (box ×ˢ box).filter (fun z : ℤ × ℤ => (z.1 * z.1 + z.2 * z.2).natAbs = p)
  let L : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (coords ×ˢ coords).filter (fun pair : (ℤ × ℤ) × (ℤ × ℤ) =>
    let n1 : ℕ := (pair.1.1 * pair.1.1 + pair.1.2 * pair.1.2).natAbs;
    let n2 : ℕ := (pair.2.1 * pair.2.1 + pair.2.2 * pair.2.2).natAbs;
    n1 + n2 = N ∧ Nat.Prime n1 ∧ n1 % 4 = 1 ∧ Nat.Prime n2 ∧ n2 % 4 = 1)
  change L.card = 64 * T.card
  have hL_eq : L = T.biUnion (fun p => rep p ×ˢ rep (N - p)) := by
    ext ⟨z1, z2⟩
    simp only [L, T, rep, coords, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hz1, hz2⟩, hsum, hp1, hm1, hp2, hm2⟩
      refine ⟨(z1.1 * z1.1 + z1.2 * z1.2).natAbs, ⟨⟨hp1.one_le, by omega⟩, hp1, hm1, ?_, ?_⟩,
        ⟨hz1, rfl⟩, ⟨hz2, by omega⟩⟩
      · have : N - (z1.1 * z1.1 + z1.2 * z1.2).natAbs = (z2.1 * z2.1 + z2.2 * z2.2).natAbs := by omega
        rw [this]; exact hp2
      · have : N - (z1.1 * z1.1 + z1.2 * z1.2).natAbs = (z2.1 * z2.1 + z2.2 * z2.2).natAbs := by omega
        rw [this]; exact hm2
    · rintro ⟨p, ⟨⟨_, hpN⟩, hp1, hm1, hp2, hm2⟩, ⟨hz1, hn1⟩, ⟨hz2, hn2⟩⟩
      refine ⟨⟨hz1, hz2⟩, by omega, ?_, ?_, ?_, ?_⟩
      · rw [hn1]; exact hp1
      · rw [hn1]; exact hm1
      · rw [hn2]; exact hp2
      · rw [hn2]; exact hm2
  have hdisj : (T : Set ℕ).PairwiseDisjoint (fun p => rep p ×ˢ rep (N - p)) := by
    intro p _ q _ hpq
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨z1, z2⟩ hp hq
    simp only [rep, Finset.mem_product, Finset.mem_filter] at hp hq
    exact hpq (hp.1.2.symm.trans hq.1.2)
  rw [hL_eq, Finset.card_biUnion hdisj]
  have hterm : ∀ p ∈ T, (rep p ×ˢ rep (N - p)).card = 64 := by
    intro p hp
    simp only [T, Finset.mem_filter, Finset.mem_Icc] at hp
    rw [Finset.card_product, hrep_card N p hp.2.1 hp.2.2.1 hp.1.2,
      hrep_card N (N - p) hp.2.2.2.1 hp.2.2.2.2 (Nat.sub_le N p)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
