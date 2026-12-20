import Mathlib

open Finset

private lemma alt_sum_eq (S : Finset ℕ) (q : ℕ) (hq1 : 1 ≤ q)
    (h3 : ∀ T ⊆ S, (∏ x ∈ T, x)^2 ≤ q → T.card ≤ 3) :
    (∑ T ∈ S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q), (-1 : ℤ)^T.card)
      = 1
        - ((S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card : ℤ)
        + ((S.powerset.filter (fun T => T.card = 2 ∧ (∏ x ∈ T, x)^2 ≤ q)).card : ℤ)
        - ((S.powerset.filter (fun T => T.card = 3 ∧ (∏ x ∈ T, x)^2 ≤ q)).card : ℤ) := by
  classical
  set A : Finset (Finset ℕ) := S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q) with hA
  have hmap : ∀ T ∈ A, T.card ∈ Finset.range 4 := by
    intro T hT
    rw [Finset.mem_range]
    rw [hA, Finset.mem_filter, Finset.mem_powerset] at hT
    have := h3 T hT.1 hT.2
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmap (fun T : Finset ℕ => (-1 : ℤ)^T.card)]
  have hterm : ∀ j ∈ Finset.range 4,
      (∑ T ∈ A.filter (fun T => T.card = j), (-1 : ℤ)^T.card)
        = (A.filter (fun T => T.card = j)).card * (-1 : ℤ)^j := by
    intro j hj
    have h1 : ∀ T ∈ A.filter (fun T => T.card = j), (-1 : ℤ)^T.card = (-1 : ℤ)^j := by
      intro T hT
      rw [Finset.mem_filter] at hT
      rw [hT.2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm]
  have h0 : (A.filter (fun T => T.card = 0)).card = 1 := by
    have hAeq : A.filter (fun T => T.card = 0) = {∅} := by
      ext T
      simp only [Finset.mem_filter, hA, Finset.mem_powerset, Finset.card_eq_zero,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨-, -⟩, hT⟩; exact hT
      · rintro rfl
        exact ⟨⟨Finset.empty_subset S, by simp [hq1]⟩, rfl⟩
    rw [hAeq]; simp
  have h1 : (A.filter (fun T => T.card = 1)).card
      = (S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card := by
    congr 1
    ext T
    simp only [hA, Finset.mem_filter]
    tauto
  have h2 : (A.filter (fun T => T.card = 2)).card
      = (S.powerset.filter (fun T => T.card = 2 ∧ (∏ x ∈ T, x)^2 ≤ q)).card := by
    congr 1
    ext T
    simp only [hA, Finset.mem_filter]
    tauto
  have h3 : (A.filter (fun T => T.card = 3)).card
      = (S.powerset.filter (fun T => T.card = 3 ∧ (∏ x ∈ T, x)^2 ≤ q)).card := by
    congr 1
    ext T
    simp only [hA, Finset.mem_filter]
    tauto
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero]
  rw [h0, h1, h2, h3]
  norm_num
  ring

private lemma card_le_three_of_feasible {a q : ℕ} (ha2 : 2 ≤ a) {S : Finset ℕ}
    (hS : ∀ x ∈ S, a ≤ x) (hq : q < a^8) {T : Finset ℕ} (hTS : T ⊆ S)
    (hT : (∏ x ∈ T, x)^2 ≤ q) : T.card ≤ 3 := by
  by_contra h
  have h4 : 4 ≤ T.card := by omega
  have hprod : a ^ T.card ≤ ∏ x ∈ T, x := by
    calc a ^ T.card = ∏ x ∈ T, a := by rw [Finset.prod_const]
      _ ≤ ∏ x ∈ T, x := by
        apply Finset.prod_le_prod
        intro x hx
        exact hS x (hTS hx)
  have hmul : a ^ (2 * T.card) ≤ (∏ x ∈ T, x)^2 := by
    have h' : (a ^ T.card)^2 ≤ (∏ x ∈ T, x)^2 := pow_le_pow_left' hprod 2
    calc a ^ (2 * T.card) = (a ^ T.card)^2 := by
          rw [← pow_mul]; congr 1; omega
      _ ≤ (∏ x ∈ T, x)^2 := h'
  have hlt : a ^ (2 * T.card) < a ^ 8 := lt_of_le_of_lt hmul (lt_of_le_of_lt hT hq)
  have := (Nat.pow_lt_pow_iff_right (by omega : 1 < a)).mp hlt
  omega

private lemma c1_le_card (S : Finset ℕ) (q : ℕ) :
    (S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card ≤ S.card := by
  have hsub : S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)
      ⊆ S.powersetCard 1 := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rw [Finset.mem_powersetCard]
    exact ⟨hT.1, hT.2.1⟩
  calc (S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card
      ≤ (S.powersetCard 1).card := Finset.card_le_card hsub
    _ = S.card := by rw [Finset.card_powersetCard, Nat.choose_one_right]

private lemma c2_le_choose (S : Finset ℕ) (q : ℕ) (hS1 : ∀ x ∈ S, 1 ≤ x) :
    (S.powerset.filter (fun T => T.card = 2 ∧ (∏ x ∈ T, x)^2 ≤ q)).card
      ≤ Nat.choose (S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card 2 := by
  classical
  set T1 : Finset ℕ := S.filter (fun x => x^2 ≤ q) with hT1
  have hc1 : (S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card = T1.card := by
    have himg : S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)
        = T1.image (fun x => ({x} : Finset ℕ)) := by
      ext T
      constructor
      · intro hT
        rw [Finset.mem_filter, Finset.mem_powerset] at hT
        obtain ⟨hTS, hcard, hF⟩ := hT
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        rw [Finset.mem_image]
        refine ⟨x, ?_, rfl⟩
        rw [hT1, Finset.mem_filter]
        refine ⟨hTS (Finset.mem_singleton_self x), ?_⟩
        simpa using hF
      · intro hT
        rw [Finset.mem_image] at hT
        obtain ⟨x, hx, rfl⟩ := hT
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, by simp, ?_⟩
        · intro y hy
          rw [Finset.mem_singleton] at hy
          rw [hy]
          exact (Finset.mem_filter.mp hx).1
        · rw [hT1, Finset.mem_filter] at hx
          simpa using hx.2
    rw [himg, Finset.card_image_of_injective]
    intro x y hxy
    simpa using hxy
  have hsub : S.powerset.filter (fun T => T.card = 2 ∧ (∏ x ∈ T, x)^2 ≤ q)
      ⊆ T1.powersetCard 2 := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨hTS, hcard, hF⟩ := hT
    rw [Finset.mem_powersetCard]
    refine ⟨?_, hcard⟩
    intro x hx
    rw [hT1, Finset.mem_filter]
    refine ⟨hTS hx, ?_⟩
    have hcard' : (T.erase x).card = 1 := by
      rw [Finset.card_erase_of_mem hx, hcard]
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard'
    have hy_mem : y ∈ T.erase x := by rw [hy]; exact Finset.mem_singleton_self y
    have hyT : y ∈ T := Finset.mem_of_mem_erase hy_mem
    have hy1 : 1 ≤ y := hS1 y (hTS hyT)
    have hprodT : ∏ z ∈ T, z = x * y := by
      rw [← Finset.mul_prod_erase T (fun z => z) hx, hy, Finset.prod_singleton]
    have hxle : x ≤ ∏ z ∈ T, z := by
      rw [hprodT]
      exact Nat.le_mul_of_pos_right x hy1
    calc x^2 ≤ (∏ z ∈ T, z)^2 := by
          have := pow_le_pow_left' hxle 2
          simpa using this
      _ ≤ q := hF
  calc (S.powerset.filter (fun T => T.card = 2 ∧ (∏ x ∈ T, x)^2 ≤ q)).card
      ≤ (T1.powersetCard 2).card := Finset.card_le_card hsub
    _ = Nat.choose T1.card 2 := Finset.card_powersetCard 2 T1
    _ = Nat.choose (S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card 2 := by
        rw [hc1]
private lemma six_distinct_H_eq_zero (S : Finset ℕ) (q : ℕ) (hcard : S.card = 6)
    (hq : q = ∏ x ∈ S, x) (hp : ∀ x ∈ S, Nat.Prime x) :
    (∑ T ∈ S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q), (-1 : ℤ)^T.card) = 0 := by
  classical
  have hne : S.Nonempty := by rw [← Finset.card_pos]; omega
  have hnsq : ∀ A : ℕ, q ≠ A^2 := by
    intro A hA
    obtain ⟨p, hpS⟩ := hne
    have hpprime : Nat.Prime p := hp p hpS
    have hpdvd : p ∣ q := by
      rw [hq]
      exact dvd_prod_of_mem id hpS
    rw [hA] at hpdvd
    have hpA : p ∣ A := hpprime.dvd_of_dvd_pow hpdvd
    have hp2A : p^2 ∣ A^2 := by
      obtain ⟨k, hk⟩ := hpA
      exact ⟨k^2, by rw [hk]; ring⟩
    have hp2q : ¬ p^2 ∣ q := by
      rw [hq]
      rw [← Finset.mul_prod_erase S (fun x => x) hpS]
      intro h
      have h1 : p ∣ ∏ x ∈ S.erase p, x := by
        have h' := Nat.dvd_of_mul_dvd_mul_left (k := p) hpprime.pos (m := p)
          (n := ∏ x ∈ S.erase p, x) (by simpa [pow_two] using h)
        exact h'
      have key : ∀ B : Finset ℕ, p ∣ ∏ x ∈ B, x → ∃ x ∈ B, p ∣ x := by
        intro B
        induction B using Finset.induction_on with
        | empty =>
            intro hd
            rw [Finset.prod_empty] at hd
            exact absurd hd hpprime.not_dvd_one
        | insert a B ha ih =>
            intro hd
            rw [Finset.prod_insert ha] at hd
            rcases hpprime.dvd_mul.mp hd with h2 | h2
            · exact ⟨a, Finset.mem_insert_self a B, h2⟩
            · obtain ⟨x, hx, hpx⟩ := ih h2
              exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩
      obtain ⟨x, hx, hpx⟩ := key _ h1
      have hxS : x ∈ S := Finset.mem_of_mem_erase hx
      have hxne : x ≠ p := Finset.ne_of_mem_erase hx
      have hxp : p = x := (Nat.prime_dvd_prime_iff_eq hpprime (hp x hxS)).mp hpx
      exact hxne hxp.symm
    exact hp2q (by rw [hA]; exact hp2A)
  set ff : Finset ℕ → ℤ := fun T => if (∏ x ∈ T, x)^2 ≤ q then (-1 : ℤ)^T.card else 0 with hff
  have hH : (∑ T ∈ S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q), (-1 : ℤ)^T.card)
      = ∑ T ∈ S.powerset, ff T := by
    rw [hff]
    exact Finset.sum_filter _ _
  have hpair : ∀ T ∈ S.powerset, ff T + ff (S \ T) = (-1 : ℤ)^T.card := by
    intro T hT
    have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have hTle : T.card ≤ 6 := by
      have := Finset.card_le_card hTS
      omega
    have hAB : (∏ x ∈ S \ T, x) * (∏ x ∈ T, x) = q := by
      rw [hq]
      exact Finset.prod_sdiff hTS
    have hApos : 0 < ∏ x ∈ T, x := by
      apply Finset.prod_pos
      intro x hx
      exact (hp x (hTS hx)).pos
    have hBpos : 0 < ∏ x ∈ S \ T, x := by
      apply Finset.prod_pos
      intro x hx
      exact (hp x (Finset.mem_sdiff.mp hx).1).pos
    have hneAB : ∏ x ∈ T, x ≠ ∏ x ∈ S \ T, x := by
      intro heq
      apply hnsq (∏ x ∈ T, x)
      rw [← hAB, heq]
      ring
    have hFT : ((∏ x ∈ T, x)^2 ≤ q) ↔ ∏ x ∈ T, x ≤ ∏ x ∈ S \ T, x := by
      constructor
      · intro h
        rw [pow_two, ← hAB] at h
        rw [mul_comm (∏ x ∈ S \ T, x) (∏ x ∈ T, x)] at h
        exact Nat.le_of_mul_le_mul_left h hApos
      · intro h
        rw [pow_two, ← hAB]
        rw [mul_comm (∏ x ∈ S \ T, x) (∏ x ∈ T, x)]
        exact Nat.mul_le_mul_left _ h
    have hFTc : ((∏ x ∈ S \ T, x)^2 ≤ q) ↔ ∏ x ∈ S \ T, x ≤ ∏ x ∈ T, x := by
      constructor
      · intro h
        rw [pow_two] at h
        rw [← hAB] at h
        exact Nat.le_of_mul_le_mul_left h hBpos
      · intro h
        rw [pow_two, ← hAB]
        exact Nat.mul_le_mul_left _ h
    have hcardsdiff : (S \ T).card = 6 - T.card := by
      rw [Finset.card_sdiff_of_subset hTS, hcard]
    have hpar : (-1 : ℤ)^(S \ T).card = (-1 : ℤ)^T.card := by
      rw [hcardsdiff]
      have hstep : (-1 : ℤ)^(6 - T.card) * (-1)^T.card = 1 := by
        rw [← pow_add, show 6 - T.card + T.card = 6 from by omega]
        norm_num
      rcases neg_one_pow_eq_or ℤ T.card with h | h
      · rw [h] at hstep ⊢
        simpa using hstep
      · rw [h] at hstep ⊢
        omega
    rcases lt_or_gt_of_ne hneAB with hlt | hgt
    · have h1 : (∏ x ∈ T, x)^2 ≤ q := hFT.mpr (le_of_lt hlt)
      have h2 : ¬ ((∏ x ∈ S \ T, x)^2 ≤ q) := by
        intro hc
        have := hFTc.mp hc
        omega
      have hffT : ff T = (-1 : ℤ)^T.card := by simp [hff, h1]
      have hffc : ff (S \ T) = 0 := by simp [hff, h2]
      rw [hffT, hffc, add_zero]
    · have h1 : ¬ ((∏ x ∈ T, x)^2 ≤ q) := by
        intro hc
        have := hFT.mp hc
        omega
      have h2 : (∏ x ∈ S \ T, x)^2 ≤ q := hFTc.mpr (le_of_lt hgt)
      have hffT : ff T = 0 := by simp [hff, h1]
      have hffc : ff (S \ T) = (-1 : ℤ)^(S \ T).card := by simp [hff, h2]
      rw [hffT, hffc, zero_add, hpar]
  have hsum2 : ∑ T ∈ S.powerset, ff (S \ T) = ∑ T ∈ S.powerset, ff T := by
    refine Finset.sum_nbij (fun T : Finset ℕ => S \ T) ?_ ?_ ?_ ?_
    · intro T hT
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro T1 hT1 T2 hT2 h
      have h1 : T1 ⊆ S := Finset.mem_powerset.mp hT1
      have h2 : T2 ⊆ S := Finset.mem_powerset.mp hT2
      calc T1 = S \ (S \ T1) := (Finset.sdiff_sdiff_eq_self h1).symm
        _ = S \ (S \ T2) := by rw [show S \ T1 = S \ T2 from h]
        _ = T2 := Finset.sdiff_sdiff_eq_self h2
    · intro b hb
      refine ⟨S \ b, ?_, ?_⟩
      · exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hb)
    · intro T hT
      rfl
  have h2H : 2 * (∑ T ∈ S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q), (-1 : ℤ)^T.card) = 0 := by
    rw [hH]
    calc 2 * (∑ T ∈ S.powerset, ff T)
        = (∑ T ∈ S.powerset, ff T) + (∑ T ∈ S.powerset, ff T) := by ring
      _ = (∑ T ∈ S.powerset, ff T) + (∑ T ∈ S.powerset, ff (S \ T)) := by rw [hsum2]
      _ = ∑ T ∈ S.powerset, (ff T + ff (S \ T)) := by rw [Finset.sum_add_distrib]
      _ = ∑ T ∈ S.powerset, (-1 : ℤ)^T.card := Finset.sum_congr rfl hpair
      _ = 0 := Finset.sum_powerset_neg_one_pow_card_of_nonempty hne
  omega
set_option maxHeartbeats 800000 in
private lemma six_five_c3_ge_three (S : Finset ℕ) (m : ℕ) (hm : m ∈ S)
    (hcard : S.card = 5) (hS2 : ∀ x ∈ S, 2 ≤ x) :
    3 ≤ (S.powerset.filter (fun T => T.card = 3 ∧
      (∏ x ∈ T, x)^2 ≤ m * (∏ x ∈ S, x))).card := by
  classical
  set P : ℕ := ∏ x ∈ S, x with hP
  let e : Fin 5 ≃o ↥S := Finset.orderIsoOfFin S hcard
  let v : Fin 5 → ℕ := fun i => (e i : ℕ)
  have hvS : ∀ i, v i ∈ S := fun i => (e i).2
  have hvmono : ∀ i j : Fin 5, i < j → v i < v j := by
    intro i j hij
    exact (e.lt_iff_lt).mpr hij
  have hvinj : ∀ i j : Fin 5, v i = v j → i = j := by
    intro i j hij
    exact e.injective (Subtype.ext hij)
  have hmin : ∀ i : Fin 5, v 0 ≤ v i := by
    intro i
    by_cases h : i = 0
    · subst h; exact le_rfl
    · have h0i : (0 : Fin 5) < i := Fin.pos_iff_ne_zero.mpr h
      exact le_of_lt (hvmono 0 i h0i)
  have hSimg : S = Finset.univ.image v := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      have hvi : v i = x := congrArg Subtype.val hi
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hvi⟩
    · intro hx
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hx
      rw [← hi]
      exact hvS i
  have hPv : P = ∏ i : Fin 5, v i := by
    rw [hP, hSimg, Finset.prod_image (f := fun x : ℕ => x)]
    intro i _ j _ hij
    exact hvinj i j hij
  have hPval : P = v 0 * v 1 * v 2 * v 3 * v 4 := by
    rw [hPv, Fin.prod_univ_five]
  obtain ⟨j0, hj0⟩ := e.surjective ⟨m, hm⟩
  have hvm : v j0 = m := congrArg Subtype.val hj0
  have hvm_ge : v 0 ≤ m := by rw [← hvm]; exact hmin j0
  have hv01 : v 0 ≤ v 1 := le_of_lt (hvmono 0 1 (by decide))
  have hv12 : v 1 ≤ v 2 := le_of_lt (hvmono 1 2 (by decide))
  have hv13 : v 1 ≤ v 3 := le_of_lt (hvmono 1 3 (by decide))
  have hv24 : v 2 ≤ v 4 := le_of_lt (hvmono 2 4 (by decide))
  have hv34 : v 3 ≤ v 4 := le_of_lt (hvmono 3 4 (by decide))
  have hgoodA : P ≤ m * (v 2 * v 4)^2 := by
    have hbase : v 0 * v 1 * v 3 ≤ m * v 2 * v 4 := by
      calc v 0 * v 1 * v 3 ≤ m * v 1 * v 3 := by gcongr
        _ ≤ m * v 2 * v 3 := by gcongr
        _ ≤ m * v 2 * v 4 := by gcongr
    rw [hPval]
    calc v 0 * v 1 * v 2 * v 3 * v 4
        = (v 0 * v 1 * v 3) * (v 2 * v 4) := by ring
      _ ≤ (m * v 2 * v 4) * (v 2 * v 4) := by gcongr
      _ = m * (v 2 * v 4)^2 := by ring
  have hgoodB : P ≤ m * (v 3 * v 4)^2 := by
    have hbase : v 0 * v 1 * v 2 ≤ m * v 3 * v 4 := by
      have a1 : v 0 * v 1 * v 2 ≤ m * v 1 * v 2 := by gcongr
      have a2 : m * v 1 * v 2 ≤ m * v 3 * v 2 := by gcongr
      have a3 : m * v 3 * v 2 ≤ m * v 3 * v 4 := by gcongr
      linarith
    rw [hPval]
    calc v 0 * v 1 * v 2 * v 3 * v 4
        = (v 0 * v 1 * v 2) * (v 3 * v 4) := by ring
      _ ≤ (m * v 3 * v 4) * (v 3 * v 4) := by gcongr
      _ = m * (v 3 * v 4)^2 := by ring
  have hgoodC : P ≤ m * (v 1 * v 4)^2 ∨ P ≤ m * (v 2 * v 3)^2 := by
    by_contra h
    push_neg at h
    obtain ⟨h1, h2⟩ := h
    have hlt1 : m * (v 1 * v 4)^2 < P := h1
    have hlt2 : m * (v 2 * v 3)^2 < P := h2
    have k1 : m * v 1 * v 4 < v 0 * v 2 * v 3 := by
      rw [hPval] at hlt1
      have e1 : (v 1 * v 4) * (m * v 1 * v 4) = m * (v 1 * v 4)^2 := by ring
      have e2 : (v 1 * v 4) * (v 0 * v 2 * v 3) = v 0 * v 1 * v 2 * v 3 * v 4 := by ring
      rw [← e1, ← e2] at hlt1
      exact Nat.lt_of_mul_lt_mul_left hlt1
    have k1' : v 1 * v 4 < v 2 * v 3 := by
      have hlt : v 0 * (v 1 * v 4) < v 0 * (v 2 * v 3) := by
        calc v 0 * (v 1 * v 4) ≤ m * (v 1 * v 4) := by gcongr
          _ = m * v 1 * v 4 := by ring
          _ < v 0 * v 2 * v 3 := k1
          _ = v 0 * (v 2 * v 3) := by ring
      exact Nat.lt_of_mul_lt_mul_left hlt
    have k2 : m * v 2 * v 3 < v 0 * v 1 * v 4 := by
      rw [hPval] at hlt2
      have e1 : (v 2 * v 3) * (m * v 2 * v 3) = m * (v 2 * v 3)^2 := by ring
      have e2 : (v 2 * v 3) * (v 0 * v 1 * v 4) = v 0 * v 1 * v 2 * v 3 * v 4 := by ring
      rw [← e1, ← e2] at hlt2
      exact Nat.lt_of_mul_lt_mul_left hlt2
    have k2' : v 2 * v 3 < v 1 * v 4 := by
      have hlt : v 0 * (v 2 * v 3) < v 0 * (v 1 * v 4) := by
        calc v 0 * (v 2 * v 3) ≤ m * (v 2 * v 3) := by gcongr
          _ = m * v 2 * v 3 := by ring
          _ < v 0 * v 1 * v 4 := k2
          _ = v 0 * (v 1 * v 4) := by ring
      exact Nat.lt_of_mul_lt_mul_left hlt
    omega
  set G : Finset (Finset ℕ) := (S.powersetCard 2).filter
    (fun p => P ≤ m * (∏ x ∈ p, x)^2) with hG
  have hmem_pair : ∀ i j : Fin 5, i ≠ j → P ≤ m * (v i * v j)^2 →
      ({v i, v j} : Finset ℕ) ∈ G := by
    intro i j hij hgood
    rw [hG, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hvS i
        · exact hvS j
      · exact Finset.card_pair (by intro heq; exact hij (hvinj i j heq))
    · have hprod : (∏ x ∈ ({v i, v j} : Finset ℕ), x) = v i * v j := by
        exact Finset.prod_pair (by intro heq; exact hij (hvinj i j heq))
      rw [hprod]
      exact hgood
  have h1G : ({v 2, v 4} : Finset ℕ) ∈ G := hmem_pair 2 4 (by decide) hgoodA
  have h2G : ({v 3, v 4} : Finset ℕ) ∈ G := hmem_pair 3 4 (by decide) hgoodB
  have h3G : ({v 1, v 4} : Finset ℕ) ∈ G ∨ ({v 2, v 3} : Finset ℕ) ∈ G := by
    rcases hgoodC with h | h
    · exact Or.inl (hmem_pair 1 4 (by decide) h)
    · exact Or.inr (hmem_pair 2 3 (by decide) h)
  have hcard3_le : 3 ≤ G.card := by
    have hne12 : ({v 2, v 4} : Finset ℕ) ≠ {v 3, v 4} := by
      intro h
      have hmem : v 2 ∈ ({v 3, v 4} : Finset ℕ) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h'
      · exact absurd (hvinj 2 3 h') (by decide)
      · exact absurd (hvinj 2 4 h') (by decide)
    have hne13 : ({v 2, v 4} : Finset ℕ) ≠ {v 1, v 4} := by
      intro h
      have hmem : v 2 ∈ ({v 1, v 4} : Finset ℕ) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h'
      · exact absurd (hvinj 2 1 h') (by decide)
      · exact absurd (hvinj 2 4 h') (by decide)
    have hne23 : ({v 3, v 4} : Finset ℕ) ≠ {v 1, v 4} := by
      intro h
      have hmem : v 3 ∈ ({v 1, v 4} : Finset ℕ) := by rw [← h]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h' | h'
      · exact absurd (hvinj 3 1 h') (by decide)
      · exact absurd (hvinj 3 4 h') (by decide)
    rcases h3G with h3 | h3
    · have hsub : ({({v 2, v 4} : Finset ℕ), ({v 3, v 4} : Finset ℕ),
          ({v 1, v 4} : Finset ℕ)} : Finset (Finset ℕ)) ⊆ G := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact h1G
        · exact h2G
        · exact h3
      have hcard : (#({({v 2, v 4} : Finset ℕ), ({v 3, v 4} : Finset ℕ),
          ({v 1, v 4} : Finset ℕ)} : Finset (Finset ℕ))) = 3 :=
        Finset.card_eq_three.mpr ⟨_, _, _, hne12, hne13, hne23, rfl⟩
      rw [← hcard]
      exact Finset.card_le_card hsub
    · have hne12' : ({v 2, v 4} : Finset ℕ) ≠ {v 2, v 3} := by
        intro h
        have hmem : v 4 ∈ ({v 2, v 3} : Finset ℕ) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h' | h'
        · exact absurd (hvinj 4 2 h') (by decide)
        · exact absurd (hvinj 4 3 h') (by decide)
      have hne13' : ({v 3, v 4} : Finset ℕ) ≠ {v 2, v 3} := by
        intro h
        have hmem : v 4 ∈ ({v 2, v 3} : Finset ℕ) := by rw [← h]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h' | h'
        · exact absurd (hvinj 4 2 h') (by decide)
        · exact absurd (hvinj 4 3 h') (by decide)
      have hsub : ({({v 2, v 4} : Finset ℕ), ({v 3, v 4} : Finset ℕ),
          ({v 2, v 3} : Finset ℕ)} : Finset (Finset ℕ)) ⊆ G := by
        intro p hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact h1G
        · exact h2G
        · exact h3
      have hcard : (#({({v 2, v 4} : Finset ℕ), ({v 3, v 4} : Finset ℕ),
          ({v 2, v 3} : Finset ℕ)} : Finset (Finset ℕ))) = 3 :=
        Finset.card_eq_three.mpr ⟨_, _, _, hne12, hne12', hne13', rfl⟩
      rw [← hcard]
      exact Finset.card_le_card hsub
  have hc3 : (S.powerset.filter (fun T => T.card = 3 ∧
      (∏ x ∈ T, x)^2 ≤ m * P)).card = G.card := by
    refine (Finset.card_bij (fun p hp => S \ p) ?_ ?_ ?_).symm
    · intro p hp
      rw [hG, Finset.mem_filter, Finset.mem_powersetCard] at hp
      obtain ⟨⟨hpsub, hpcard⟩, hpgood⟩ := hp
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.sdiff_subset, ?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset hpsub, hcard, hpcard]
      · set B : ℕ := ∏ x ∈ p, x with hB
        have hBpos : 0 < B := by
          rw [hB]
          apply Finset.prod_pos
          intro x hx
          exact lt_of_lt_of_le (by norm_num) (hS2 x (hpsub hx))
        have hAB : (∏ x ∈ S \ p, x) * B = P := by
          rw [hB, hP]
          exact Finset.prod_sdiff hpsub
        have hleq : (∏ x ∈ S \ p, x) ≤ m * B := by
          have h2' : B * (∏ x ∈ S \ p, x) ≤ B * (m * B) := by
            rw [mul_comm B, hAB]
            calc P ≤ m * B^2 := by simpa [hB] using hpgood
              _ = B * (m * B) := by ring
          exact Nat.le_of_mul_le_mul_left h2' hBpos
        calc (∏ x ∈ S \ p, x)^2 = (∏ x ∈ S \ p, x) * (∏ x ∈ S \ p, x) := by ring
          _ ≤ (∏ x ∈ S \ p, x) * (m * B) := by gcongr
          _ = m * ((∏ x ∈ S \ p, x) * B) := by ring
          _ = m * P := by rw [hAB]
    · intro p1 hp1 p2 hp2 heq
      rw [hG, Finset.mem_filter, Finset.mem_powersetCard] at hp1 hp2
      have h1 : p1 ⊆ S := hp1.1.1
      have h2 : p2 ⊆ S := hp2.1.1
      calc p1 = S \ (S \ p1) := (Finset.sdiff_sdiff_eq_self h1).symm
        _ = S \ (S \ p2) := by rw [show S \ p1 = S \ p2 from heq]
        _ = p2 := Finset.sdiff_sdiff_eq_self h2
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      obtain ⟨hTS, hTcard, hTF⟩ := hT
      refine ⟨S \ T, ?_, ?_⟩
      · rw [hG, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.sdiff_subset, ?_⟩, ?_⟩
        · rw [Finset.card_sdiff_of_subset hTS, hcard, hTcard]
        · set A : ℕ := ∏ x ∈ T, x with hA
          set B : ℕ := ∏ x ∈ S \ T, x with hB
          have hApos : 0 < A := by
            rw [hA]
            apply Finset.prod_pos
            intro x hx
            exact lt_of_lt_of_le (by norm_num) (hS2 x (hTS hx))
          have hAB : A * B = P := by
            rw [hA, hB, hP, mul_comm]
            exact Finset.prod_sdiff hTS
          have hleq : A ≤ m * B := by
            have h2 : A * A ≤ A * (m * B) := by
              calc A * A = A^2 := by ring
                _ ≤ m * P := by simpa [hA, hP] using hTF
                _ = m * (A * B) := by rw [hAB]
                _ = A * (m * B) := by ring
            exact Nat.le_of_mul_le_mul_left h2 hApos
          calc P = A * B := hAB.symm
            _ ≤ (m * B) * B := by gcongr
            _ = m * B^2 := by ring
      · exact Finset.sdiff_sdiff_eq_self hTS
  rw [hc3]
  exact hcard3_le
private lemma seven_all_feasible (f : Fin 7 → ℕ) (a : ℕ)
    (hf : ∀ i, Nat.Prime (f i) ∧ a ≤ f i) (ha : ∃ i, f i = a)
    (hq : (∏ i, f i) < a^8) :
    ∀ T ⊆ Finset.univ.image f, T.card ≤ 3 → (∏ x ∈ T, x)^2 ≤ ∏ i, f i := by
  classical
  intro T hTS ht
  have ha2 : 2 ≤ a := by
    obtain ⟨i0, hi0⟩ := ha
    have hpa : Nat.Prime a := hi0 ▸ (hf i0).1
    exact hpa.two_le
  have hpre : ∀ x ∈ T, ∃ i : Fin 7, f i = x := by
    intro x hx
    have hxS : x ∈ Finset.univ.image f := hTS hx
    rw [Finset.mem_image] at hxS
    obtain ⟨i, -, hi⟩ := hxS
    exact ⟨i, hi⟩
  let g : ↥T → Fin 7 := fun p => Classical.choose (hpre p.1 p.2)
  have hg : ∀ p : ↥T, f (g p) = p.1 := fun p => Classical.choose_spec (hpre p.1 p.2)
  have hginj : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    rw [← hg p, ← hg q, hpq]
  let I : Finset (Fin 7) := T.attach.image g
  have hIcard : I.card = T.card := by
    rw [show I = T.attach.image g from rfl, Finset.card_image_of_injective _ hginj,
      Finset.card_attach]
  have hIprod : ∏ i ∈ I, f i = ∏ x ∈ T, x := by
    rw [show I = T.attach.image g from rfl]
    rw [Finset.prod_image]
    · calc ∏ p : ↥T, f (g p) = ∏ p : ↥T, (p.1 : ℕ) := by
            apply Finset.prod_congr rfl
            intro p hp
            exact hg p
        _ = ∏ x ∈ T, x := Finset.prod_attach T (fun x => x)
    · intro p _ q _ hpq
      exact hginj hpq
  set R : ℕ := ∏ i ∈ Finset.univ \ I, f i with hR
  have hqIR : R * (∏ x ∈ T, x) = ∏ i : Fin 7, f i := by
    rw [hR, ← hIprod]
    simpa using (Finset.prod_sdiff (s₁ := I) (s₂ := Finset.univ) (f := f)
      (Finset.subset_univ I))
  have hRge : a ^ (7 - T.card) ≤ R := by
    rw [hR]
    calc a ^ (7 - T.card)
        = ∏ i ∈ Finset.univ \ I, a := by
          rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ I),
            Finset.card_univ, Fintype.card_fin, hIcard]
      _ ≤ ∏ i ∈ Finset.univ \ I, f i := by
          apply Finset.prod_le_prod
          intro i hi
          exact (hf i).2
  have hprodpos : 0 < ∏ x ∈ T, x := by
    apply Finset.prod_pos
    intro x hx
    obtain ⟨i, hi⟩ := hpre x hx
    have hpx : Nat.Prime x := hi ▸ (hf i).1
    exact hpx.pos
  have hlt : ∏ x ∈ T, x < a ^ (T.card + 1) := by
    by_contra hcon
    push_neg at hcon
    have hmul : a ^ (T.card + 1) * a ^ (7 - T.card)
        ≤ (∏ x ∈ T, x) * a ^ (7 - T.card) := Nat.mul_le_mul_right _ hcon
    have hle2 : (∏ x ∈ T, x) * a ^ (7 - T.card) ≤ (∏ x ∈ T, x) * R := by gcongr
    have hqeq : (∏ x ∈ T, x) * R = ∏ i : Fin 7, f i := by rw [mul_comm]; exact hqIR
    have hpow : a ^ (T.card + 1) * a ^ (7 - T.card) = a^8 := by
      rw [← Nat.pow_add]
      congr 1
      omega
    have : a^8 < a^8 := by
      calc a^8 = a ^ (T.card + 1) * a ^ (7 - T.card) := hpow.symm
        _ ≤ (∏ x ∈ T, x) * a ^ (7 - T.card) := hmul
        _ ≤ (∏ x ∈ T, x) * R := hle2
        _ = ∏ i : Fin 7, f i := hqeq
        _ < a^8 := hq
    exact lt_irrefl _ this
  have hRgt : ∏ x ∈ T, x < R := by
    have hle : a ^ (T.card + 1) ≤ a ^ (7 - T.card) := by
      apply Nat.pow_le_pow_right (by omega : 0 < a)
      omega
    exact lt_of_lt_of_le hlt (le_trans hle hRge)
  calc (∏ x ∈ T, x)^2 = (∏ x ∈ T, x) * (∏ x ∈ T, x) := by ring
    _ ≤ R * (∏ x ∈ T, x) := Nat.mul_le_mul_right _ (le_of_lt hRgt)
    _ = ∏ i : Fin 7, f i := hqIR
private lemma H_le_choose (S : Finset ℕ) (q : ℕ) (hq1 : 1 ≤ q) (hS1 : ∀ x ∈ S, 1 ≤ x)
    (h3 : ∀ T ⊆ S, (∏ x ∈ T, x)^2 ≤ q → T.card ≤ 3) :
    (∑ T ∈ S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q), (-1 : ℤ)^T.card)
      ≤ 1 - ((S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card : ℤ)
        + ((Nat.choose ((S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card) 2 : ℕ) : ℤ) := by
  have h := alt_sum_eq S q hq1 h3
  have hc2 := c2_le_choose S q hS1
  have hc2' : (((S.powerset.filter (fun T => T.card = 2 ∧ (∏ x ∈ T, x)^2 ≤ q)).card : ℕ) : ℤ)
      ≤ ((Nat.choose ((S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card) 2 : ℕ) : ℤ) := by
    exact_mod_cast hc2
  have hc3 : (0 : ℤ) ≤ ((S.powerset.filter (fun T => T.card = 3 ∧ (∏ x ∈ T, x)^2 ≤ q)).card : ℤ) := by
    exact_mod_cast Nat.zero_le _
  linarith

private lemma six_five_q_form (f : Fin 6 → ℕ)
    (hcard0 : (Finset.univ.image f).card = 5) :
    ∃ m ∈ Finset.univ.image f,
      (∏ i : Fin 6, f i) = m * ∏ x ∈ Finset.univ.image f, x := by
  classical
  set S : Finset ℕ := Finset.univ.image f with hS
  set e : ℕ → ℕ := fun x => (Finset.univ.filter (fun i : Fin 6 => f i = x)).card with he
  have hsum : ∑ x ∈ S, e x = 6 := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 6)))
      (f := f) (t := S) (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [e] using h.symm
  have hpos : ∀ x ∈ S, 1 ≤ e x := by
    intro x hx
    rw [hS, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    change 1 ≤ (Finset.univ.filter (fun j : Fin 6 => f j = f i)).card
    have h0 : 0 < (Finset.univ.filter (fun j : Fin 6 => f j = f i)).card :=
      Finset.card_pos.mpr ⟨i, by simp⟩
    omega
  have hprod : (∏ i : Fin 6, f i) = ∏ x ∈ S, x ^ e x := by
    symm
    calc ∏ x ∈ S, x ^ e x
        = ∏ x ∈ S, ∏ i ∈ (Finset.univ.filter (fun i : Fin 6 => f i = x)), f i := by
            apply Finset.prod_congr rfl
            intro x hx
            calc x ^ e x = x ^ (Finset.univ.filter (fun i : Fin 6 => f i = x)).card := rfl
              _ = ∏ i ∈ (Finset.univ.filter (fun i : Fin 6 => f i = x)), x :=
                  (Finset.prod_const (s := Finset.univ.filter (fun i : Fin 6 => f i = x)) x).symm
              _ = ∏ i ∈ (Finset.univ.filter (fun i : Fin 6 => f i = x)), f i := by
                  apply Finset.prod_congr rfl
                  intro i hi
                  exact (Finset.mem_filter.mp hi).2.symm
        _ = ∏ i ∈ Finset.univ with f i ∈ S, f i :=
            Finset.prod_fiberwise_eq_prod_filter _ _ _ _
        _ = ∏ i : Fin 6, f i := by
            rw [Finset.filter_true_of_mem]
            intro i _
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have h2 : ∃ m ∈ S, e m = 2 := by
    by_contra h
    push_neg at h
    have h1 : ∀ x ∈ S, e x = 1 := by
      intro x hx
      have hx1 := hpos x hx
      have hxne := h x hx
      have hle2 : e x ≤ 2 := by
        by_contra hgt
        push_neg at hgt
        have hs := hsum
        rw [← Finset.add_sum_erase S (fun y => e y) hx] at hs
        have hge : ∑ y ∈ S.erase x, e y ≥ ∑ y ∈ S.erase x, 1 := by
          apply Finset.sum_le_sum
          intro y hy
          exact hpos y (Finset.mem_of_mem_erase hy)
        rw [Finset.sum_const, Finset.card_erase_of_mem hx, hcard0] at hge
        simp only [smul_eq_mul, mul_one] at hge
        omega
      omega
    have hcnt : ∑ x ∈ S, e x = S.card := by
      calc ∑ x ∈ S, e x = ∑ x ∈ S, 1 := Finset.sum_congr rfl (fun x hx => h1 x hx)
        _ = S.card := by simp
    omega
  obtain ⟨m, hmS, hme⟩ := h2
  have hother : ∀ x ∈ S, x ≠ m → e x = 1 := by
    intro x hx hxm
    have hx1 := hpos x hx
    by_contra hne
    have hx2 : 2 ≤ e x := by omega
    have hxm_mem : x ∈ S.erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
    have hge1 : ∑ y ∈ S.erase m, e y ≥ e x + 3 := by
      rw [← Finset.add_sum_erase (S.erase m) (fun y => e y) hxm_mem]
      have hge : ∑ y ∈ (S.erase m).erase x, e y ≥ 3 := by
        have hle : ∑ y ∈ (S.erase m).erase x, e y ≥ ∑ y ∈ (S.erase m).erase x, 1 := by
          apply Finset.sum_le_sum
          intro y hy
          exact hpos y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        rw [Finset.sum_const, Finset.card_erase_of_mem hxm_mem,
          Finset.card_erase_of_mem hmS, hcard0] at hle
        simp only [smul_eq_mul, mul_one] at hle
        omega
      omega
    have hs := hsum
    rw [← Finset.add_sum_erase S (fun y => e y) hmS] at hs
    omega
  have hrest : ∏ x ∈ S.erase m, x ^ e x = ∏ x ∈ S.erase m, x := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [hother x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
    simp
  refine ⟨m, hmS, ?_⟩
  rw [hprod]
  rw [← Finset.mul_prod_erase S (fun x => x ^ e x) hmS]
  rw [hme, hrest]
  rw [← Finset.mul_prod_erase S (fun x => x) hmS]
  ring
theorem Conjectures.Goldbach.Hpz71vExcess : ((by
  classical
  exact
    ∀ (n : ℕ) (f : Fin n → ℕ) (a : ℕ),
      (∀ i, Nat.Prime (f i) ∧ a ≤ f i) → (∃ i, f i = a) →
      let q := ∏ i, f i
      let S := Finset.univ.image f
      let H := ∑ T ∈ S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q), (-1 : ℤ)^T.card
      2 ≤ n → q < a^8 →
      H ≤ (if 7 ≤ n ∨ (n = 6 ∧ S.card = 6) then 0
           else if n = 5 ∧ S.card = 5 then 6
           else if 4 ≤ S.card then 3 else if S.card = 3 then 1 else 0))) := by
  classical
  intro n f a hf ha
  dsimp only
  intro hn hq
  set q : ℕ := ∏ i, f i with hqdef
  set S : Finset ℕ := Finset.univ.image f with hSdef
  set H : ℤ := ∑ T ∈ S.powerset.filter (fun T => (∏ x ∈ T, x)^2 ≤ q), (-1 : ℤ)^T.card with hHdef
  have ha2 : 2 ≤ a := by
    obtain ⟨i0, hi0⟩ := ha
    have hpa : Nat.Prime a := by rw [← hi0]; exact (hf i0).1
    exact hpa.two_le
  have hS2 : ∀ x ∈ S, 2 ≤ x := by
    intro x hx
    rw [hSdef, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (hf i).1.two_le
  have hSprime : ∀ x ∈ S, Nat.Prime x := by
    intro x hx
    rw [hSdef, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (hf i).1
  have haS : a ∈ S := by
    obtain ⟨i0, hi0⟩ := ha
    rw [hSdef, Finset.mem_image]
    exact ⟨i0, Finset.mem_univ _, hi0⟩
  have hSle : ∀ x ∈ S, a ≤ x := by
    intro x hx
    rw [hSdef, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (hf i).2
  have hS1 : ∀ x ∈ S, 1 ≤ x := by
    intro x hx
    have := hS2 x hx
    omega
  have hq1 : 1 ≤ q := by
    rw [hqdef]
    have hpos : 0 < ∏ i : Fin n, f i := by
      apply Finset.prod_pos
      intro i _
      exact (hf i).1.pos
    omega
  have hn7 : n ≤ 7 := by
    have hge : a ^ n ≤ q := by
      rw [hqdef]
      calc a ^ n = ∏ i : Fin n, a := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ i : Fin n, f i := Finset.prod_le_prod (fun i _ => (hf i).2)
    by_contra h
    push_neg at h
    have : a ^ 8 ≤ a ^ n := Nat.pow_le_pow_right (by omega : 0 < a) h
    omega
  have hklen : S.card ≤ n := by
    rw [hSdef]
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := f)
    simpa using this
  have h3 : ∀ T ⊆ S, (∏ x ∈ T, x)^2 ≤ q → T.card ≤ 3 :=
    fun T hTS hT => card_le_three_of_feasible ha2 hSle hq hTS hT
  set c1 : ℕ := (S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)).card with hc1
  set c2 : ℕ := (S.powerset.filter (fun T => T.card = 2 ∧ (∏ x ∈ T, x)^2 ≤ q)).card with hc2
  set c3 : ℕ := (S.powerset.filter (fun T => T.card = 3 ∧ (∏ x ∈ T, x)^2 ≤ q)).card with hc3
  have hH : H = 1 - (c1 : ℤ) + (c2 : ℤ) - (c3 : ℤ) := by
    rw [hHdef]
    rw [hc1, hc2, hc3]
    exact alt_sum_eq S q hq1 h3
  have hc1_le : c1 ≤ S.card := by
    rw [hc1]
    exact c1_le_card S q
  have hH_le_choose : H ≤ 1 - (c1 : ℤ) + (Nat.choose c1 2 : ℤ) := by
    have hc2' : (c2 : ℤ) ≤ (Nat.choose c1 2 : ℤ) := by
      have h2n := c2_le_choose S q hS1
      rw [← hc2, ← hc1] at h2n
      exact_mod_cast h2n
    have hc3' : (0 : ℤ) ≤ (c3 : ℤ) := by exact_mod_cast Nat.zero_le c3
    rw [hH]
    linarith
  by_cases hA : 7 ≤ n ∨ (n = 6 ∧ S.card = 6)
  · rw [if_pos hA]
    rcases hA with h7 | ⟨h6, hk6⟩
    · have hn7eq : n = 7 := by omega
      subst hn7eq
      have hq' : (∏ i : Fin 7, f i) < a^8 := by rw [← hqdef]; exact hq
      have hall : ∀ T ⊆ S, T.card ≤ 3 → (∏ x ∈ T, x)^2 ≤ q := by
        intro T hTS ht
        have hTS' : T ⊆ Finset.univ.image f := by rwa [hSdef] at hTS
        have := seven_all_feasible f a hf ha hq' T hTS' ht
        rw [hqdef]
        exact this
      have hc1_eq : c1 = S.card := by
        have hfilt : S.powerset.filter (fun T => T.card = 1 ∧ (∏ x ∈ T, x)^2 ≤ q)
            = S.powersetCard 1 := by
          ext T
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨hT, hc, -⟩
            exact ⟨Finset.mem_powerset.mp hT, hc⟩
          · intro ⟨hTS, hc⟩
            exact ⟨Finset.mem_powerset.mpr hTS, hc, hall T hTS (by omega)⟩
        rw [hc1, hfilt, Finset.card_powersetCard, Nat.choose_one_right]
      have hc2_eq : c2 = Nat.choose S.card 2 := by
        have hfilt : S.powerset.filter (fun T => T.card = 2 ∧ (∏ x ∈ T, x)^2 ≤ q)
            = S.powersetCard 2 := by
          ext T
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨hT, hc, -⟩
            exact ⟨Finset.mem_powerset.mp hT, hc⟩
          · intro ⟨hTS, hc⟩
            exact ⟨Finset.mem_powerset.mpr hTS, hc, hall T hTS (by omega)⟩
        rw [hc2, hfilt, Finset.card_powersetCard]
      have hc3_eq : c3 = Nat.choose S.card 3 := by
        have hfilt : S.powerset.filter (fun T => T.card = 3 ∧ (∏ x ∈ T, x)^2 ≤ q)
            = S.powersetCard 3 := by
          ext T
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          constructor
          · rintro ⟨hT, hc, -⟩
            exact ⟨Finset.mem_powerset.mp hT, hc⟩
          · intro ⟨hTS, hc⟩
            exact ⟨Finset.mem_powerset.mpr hTS, hc, hall T hTS (by omega)⟩
        rw [hc3, hfilt, Finset.card_powersetCard]
      have hHval : H = 1 - (S.card : ℤ) + (Nat.choose S.card 2 : ℤ)
          - (Nat.choose S.card 3 : ℤ) := by
        rw [hH, hc1_eq, hc2_eq, hc3_eq]
      have hk1 : 1 ≤ S.card := by
        have := Finset.card_pos.mpr ⟨a, haS⟩
        omega
      have hbound : (1 : ℤ) - (S.card : ℤ) + (Nat.choose S.card 2 : ℤ)
          - (Nat.choose S.card 3 : ℤ) ≤ 0 := by
        interval_cases S.card <;> norm_num [Nat.choose]
      rw [hHval]
      exact hbound
    · subst h6
      have hinj : Function.Injective f := by
        have h1 : #(Finset.univ.image f) = 6 := by rw [← hSdef]; exact hk6
        have h2 : (#(Finset.univ : Finset (Fin 6))) = 6 := by simp
        have heq : #(Finset.univ.image f) = #(Finset.univ : Finset (Fin 6)) := by
          rw [h1, h2]
        have hinjon := Finset.card_image_iff.mp heq
        intro i j hij
        exact hinjon (Finset.mem_univ i) (Finset.mem_univ j) hij
      have hqS : q = ∏ x ∈ S, x := by
        have himg : ∏ x ∈ (Finset.univ : Finset (Fin 6)).image f, x
            = ∏ i : Fin 6, f i :=
          Finset.prod_image (s := (Finset.univ : Finset (Fin 6))) (g := f)
            (f := fun x : ℕ => x) (fun i _ j _ hij => hinj hij)
        rw [hqdef, hSdef, ← himg]
      have hzero := six_distinct_H_eq_zero S q hk6 hqS hSprime
      rw [hHdef]
      exact le_of_eq hzero
  · rw [if_neg hA]
    by_cases hB : n = 5 ∧ S.card = 5
    · rw [if_pos hB]
      obtain ⟨hn5, hk5⟩ := hB
      have hc1le : c1 ≤ 5 := by
        rw [← hk5]
        exact hc1_le
      have hnum : (1 : ℤ) - (c1 : ℤ) + (Nat.choose c1 2 : ℤ) ≤ 6 := by
        interval_cases c1 <;> norm_num [Nat.choose]
      linarith [hH_le_choose, hnum]
    · rw [if_neg hB]
      by_cases hC : 4 ≤ S.card
      · rw [if_pos hC]
        have hk45 : S.card = 4 ∨ S.card = 5 := by
          have hnle6 : n ≤ 6 := by
            by_contra h
            push_neg at h
            exact hA (Or.inl h)
          by_contra hne
          push_neg at hne
          have hk6 : 6 ≤ S.card := by omega
          have hk_eq6 : S.card = 6 := by omega
          have hn_eq6 : n = 6 := by omega
          exact hA (Or.inr ⟨hn_eq6, hk_eq6⟩)
        rcases hk45 with hk4 | hk5
        · have hc1le : c1 ≤ 4 := by
            rw [← hk4]
            exact hc1_le
          have hnum : (1 : ℤ) - (c1 : ℤ) + (Nat.choose c1 2 : ℤ) ≤ 3 := by
            interval_cases c1 <;> norm_num [Nat.choose]
          linarith [hH_le_choose, hnum]
        · have hn6 : n = 6 := by
            have hnle6 : n ≤ 6 := by
              by_contra h
              push_neg at h
              exact hA (Or.inl h)
            have := hklen
            omega
          subst hn6
          have hcard0 : (Finset.univ.image f).card = 5 := by
            rw [← hSdef]; exact hk5
          obtain ⟨m, hmS, hqm⟩ := six_five_q_form f hcard0
          have hqP : q = m * ∏ x ∈ S, x := by
            rw [hqdef]
            exact hqm
          have hc3ge : 3 ≤ c3 := by
            rw [hc3, hqP]
            exact six_five_c3_ge_three S m hmS hk5 hS2
          have hc2' : (c2 : ℤ) ≤ (Nat.choose c1 2 : ℤ) := by
            have h2n := c2_le_choose S q hS1
            rw [← hc2, ← hc1] at h2n
            exact_mod_cast h2n
          have hc3' : (3 : ℤ) ≤ (c3 : ℤ) := by exact_mod_cast hc3ge
          have hc1le : c1 ≤ 5 := by
            rw [← hk5]
            exact hc1_le
          have hnum : (1 : ℤ) - (c1 : ℤ) + (Nat.choose c1 2 : ℤ) - 3 ≤ 3 := by
            interval_cases c1 <;> norm_num [Nat.choose]
          linarith [hH, hc2', hc3', hnum]
      · rw [if_neg hC]
        by_cases hD : S.card = 3
        · rw [if_pos hD]
          have hc1le : c1 ≤ 3 := by
            rw [← hD]
            exact hc1_le
          have hnum : (1 : ℤ) - (c1 : ℤ) + (Nat.choose c1 2 : ℤ) ≤ 1 := by
            interval_cases c1 <;> norm_num [Nat.choose]
          linarith [hH_le_choose, hnum]
        · rw [if_neg hD]
          have hk2 : S.card ≤ 2 := by omega
          have hq_a2 : a^2 ≤ q := by
            obtain ⟨i0, hi0⟩ := ha
            have hcard : 1 < Fintype.card (Fin n) := by
              rw [Fintype.card_fin]
              omega
            obtain ⟨i1, hi1⟩ := Fintype.exists_ne_of_one_lt_card hcard i0
            have hle : f i0 * f i1 ≤ ∏ i : Fin n, f i := by
              rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) f
                (Finset.mem_univ i0)]
              apply Nat.mul_le_mul_left
              exact Finset.single_le_prod (f := f)
                (s := (Finset.univ : Finset (Fin n)).erase i0)
                (fun j _ => (hf j).1.pos)
                (Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i1⟩)
            calc a^2 = a * a := by ring
              _ ≤ a * f i1 := by
                  have h2 : a ≤ f i1 := (hf i1).2
                  gcongr
              _ = f i0 * f i1 := by rw [hi0]
              _ ≤ ∏ i : Fin n, f i := hle
              _ = q := hqdef.symm
          have hc1ge : 1 ≤ c1 := by
            rw [hc1]
            apply Finset.card_pos.mpr
            refine ⟨{a}, ?_⟩
            rw [Finset.mem_filter, Finset.mem_powerset]
            refine ⟨?_, by simp, ?_⟩
            · simpa using haS
            · simpa using hq_a2
          have hc1le2 : c1 ≤ 2 := by omega
          have hnum : (1 : ℤ) - (c1 : ℤ) + (Nat.choose c1 2 : ℤ) ≤ 0 := by
            interval_cases c1 <;> norm_num [Nat.choose]
          linarith [hH_le_choose, hnum]
