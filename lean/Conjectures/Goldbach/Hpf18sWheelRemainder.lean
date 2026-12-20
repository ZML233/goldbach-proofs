import Mathlib

private lemma card_range_zmod_eq (H d : ℕ) (hd : 0 < d) (a : ZMod d) :
    ((Finset.range H).filter (fun i : ℕ => (i : ZMod d) = a)).card =
    H / d + if a.val < H % d then 1 else 0 := by
  classical
  haveI : NeZero d := ⟨hd.ne'⟩
  have hdiv : d * (H / d) + H % d = H := Nat.div_add_mod H d
  have ha_lt : a.val < d := ZMod.val_lt a
  let m : ℕ := H / d + if a.val < H % d then 1 else 0
  have hcard : ((Finset.range H).filter (fun i : ℕ => (i : ZMod d) = a)).card =
      (Finset.range m).card := by
    refine Finset.card_bij (fun i _ => i / d) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_range]
      have hmod : i % d = a.val := by
        have h1 : ((i % d : ℕ) : ZMod d) = a := by
          rw [ZMod.natCast_mod]
          exact hi.2
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt i hd)] at h2
        exact h2
      have hi_eq : d * (i / d) + a.val = i := by
        rw [← hmod]
        exact Nat.div_add_mod i d
      by_cases hlt : a.val < H % d
      · simp only [m, if_pos hlt]
        by_contra hge
        have hge' : H / d + 1 ≤ i / d := Nat.le_of_not_lt hge
        have : H ≤ i := by
          have h1 : d * (H / d + 1) ≤ d * (i / d) := Nat.mul_le_mul_left d hge'
          rw [Nat.mul_add, mul_one] at h1
          have h2 : H % d < d := Nat.mod_lt H hd
          omega
        omega
      · simp only [m, if_neg hlt]
        by_contra hge
        have hge' : H / d ≤ i / d := Nat.le_of_not_lt hge
        have : H ≤ i := by
          have h1 : d * (H / d) ≤ d * (i / d) := Nat.mul_le_mul_left d hge'
          omega
        omega
    · intro i hi j hj hij
      rw [Finset.mem_filter] at hi hj
      have hmi : i % d = a.val := by
        have h1 : ((i % d : ℕ) : ZMod d) = a := by
          rw [ZMod.natCast_mod]
          exact hi.2
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt i hd)] at h2
        exact h2
      have hmj : j % d = a.val := by
        have h1 : ((j % d : ℕ) : ZMod d) = a := by
          rw [ZMod.natCast_mod]
          exact hj.2
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (Nat.mod_lt j hd)] at h2
        exact h2
      have h1 := Nat.div_add_mod i d
      have h2 := Nat.div_add_mod j d
      rw [hmi, hij] at h1
      rw [hmj] at h2
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨d * k + a.val, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · by_cases hlt : a.val < H % d
          · simp only [m, if_pos hlt] at hk
            have hk' : k ≤ H / d := Nat.lt_succ_iff.mp hk
            have : d * k ≤ d * (H / d) := Nat.mul_le_mul_left d hk'
            omega
          · simp only [m, if_neg hlt] at hk
            have hk' : k + 1 ≤ H / d := hk
            have : d * (k + 1) ≤ d * (H / d) := Nat.mul_le_mul_left d hk'
            have : d * k + d ≤ d * (H / d) := by linarith
            omega
        · push_cast
          rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val]
      · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt ha_lt, add_zero]
  rw [hcard, Finset.card_range]

private lemma pair_mod_count_bound (H d : ℕ) (hd : 0 < d) (u : ZMod d) :
    d * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
      if ((i : ZMod d) - (j : ZMod d) = u) then (1 : ℕ) else 0) ≤
    H ^ 2 + (H % d) * (d - H % d) := by
  classical
  haveI : NeZero d := ⟨hd.ne'⟩
  let cnt : ZMod d → ℕ := fun a => ((Finset.range H).filter (fun i : ℕ => (i : ZMod d) = a)).card
  have hsum_eq :
      (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        if ((i : ZMod d) - (j : ZMod d) = u) then (1 : ℕ) else 0) =
      ∑ a : ZMod d, cnt (a + u) * cnt a := by
    have hinner : ∀ j ∈ Finset.range H,
        (∑ i ∈ Finset.range H, if ((i : ZMod d) - (j : ZMod d) = u) then (1 : ℕ) else 0) =
        cnt ((j : ZMod d) + u) := by
      intro j _
      rw [Finset.sum_boole, Nat.cast_id]
      dsimp only [cnt]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, h⟩
        exact ⟨hi, eq_add_of_sub_eq' h⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, sub_eq_iff_eq_add'.mpr h⟩
    rw [Finset.sum_comm]
    calc
      (∑ j ∈ Finset.range H, ∑ i ∈ Finset.range H,
          if ((i : ZMod d) - (j : ZMod d) = u) then (1 : ℕ) else 0)
        = ∑ j ∈ Finset.range H, cnt ((j : ZMod d) + u) :=
          Finset.sum_congr rfl hinner
      _ = ∑ a : ZMod d, ∑ j ∈ (Finset.range H).filter (fun j : ℕ => (j : ZMod d) = a),
            cnt ((j : ZMod d) + u) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : ℕ => (j : ZMod d)) (fun j _ => Finset.mem_univ (j : ZMod d))]
      _ = ∑ a : ZMod d, cnt (a + u) * cnt a := by
          refine Finset.sum_congr rfl (fun a _ => ?_)
          have hconst : ∀ j ∈ (Finset.range H).filter (fun j : ℕ => (j : ZMod d) = a),
              cnt ((j : ZMod d) + u) = cnt (a + u) := by
            intro j hj
            rw [(Finset.mem_filter.mp hj).2]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcs : ∑ a : ZMod d, cnt (a + u) * cnt a ≤ ∑ a : ZMod d, cnt a ^ 2 := by
    have h2 : 2 * ∑ a : ZMod d, cnt (a + u) * cnt a ≤
        ∑ a : ZMod d, (cnt (a + u) ^ 2 + cnt a ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun a _ => ?_)
      have hsq : 0 ≤ ((cnt (a + u) : ℤ) - (cnt a : ℤ)) ^ 2 := sq_nonneg _
      zify
      nlinarith
    have hshift : ∑ a : ZMod d, cnt (a + u) ^ 2 = ∑ a : ZMod d, cnt a ^ 2 :=
      Equiv.sum_comp (Equiv.addRight u) (fun a => cnt a ^ 2)
    rw [Finset.sum_add_distrib, hshift, ← two_mul] at h2
    omega
  let q := H / d
  let r := H % d
  have hdiv : d * q + r = H := Nat.div_add_mod H d
  have hr_lt : r < d := Nat.mod_lt H hd
  have hsq_sum : ∑ a : ZMod d, cnt a ^ 2 = r * (q + 1) ^ 2 + (d - r) * q ^ 2 := by
    have hcnt : ∀ a : ZMod d, cnt a ^ 2 =
        if a.val < r then (q + 1) ^ 2 else q ^ 2 := by
      intro a
      have hc := card_range_zmod_eq H d hd a
      change cnt a = q + if a.val < r then 1 else 0 at hc
      rw [hc]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl (fun a _ => hcnt a)]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hcard_lt : (Finset.univ.filter (fun a : ZMod d => a.val < r)).card = r := by
      have h1 : (Finset.univ.filter (fun a : ZMod d => a.val < r)).card =
          (Finset.range r).card := by
        refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
        · intro a ha
          rw [Finset.mem_filter] at ha
          exact Finset.mem_range.mpr ha.2
        · intro a _ b _ hab
          exact ZMod.val_injective d hab
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨(k : ZMod d), ?_, ZMod.val_natCast_of_lt (lt_trans hk hr_lt)⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [ZMod.val_natCast_of_lt (lt_trans hk hr_lt)]; exact hk⟩
      rw [h1, Finset.card_range]
    have hcard_ge : (Finset.univ.filter (fun a : ZMod d => ¬ a.val < r)).card = d - r := by
      have hdisj : Disjoint (Finset.univ.filter (fun a : ZMod d => a.val < r))
          (Finset.univ.filter (fun a : ZMod d => ¬ a.val < r)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      have hunion : (Finset.univ.filter (fun a : ZMod d => a.val < r)) ∪
          (Finset.univ.filter (fun a : ZMod d => ¬ a.val < r)) = Finset.univ := by
        ext a
        simp; omega
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, ZMod.card, hcard_lt] at htot
      omega
    rw [hcard_lt, hcard_ge]
  rw [hsum_eq]
  have hmul_le : d * ∑ a : ZMod d, cnt (a + u) * cnt a ≤ d * (r * (q + 1) ^ 2 + (d - r) * q ^ 2) := by
    rw [← hsq_sum]
    exact Nat.mul_le_mul_left d hcs
  have halg : d * (r * (q + 1) ^ 2 + (d - r) * q ^ 2) = H ^ 2 + r * (d - r) := by
    have hle : r ≤ d := le_of_lt hr_lt
    zify [hle]
    zify at hdiv
    nlinarith
  exact le_trans hmul_le (le_of_eq halg)

private lemma crt_unique_mod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (a : (p : ℕ) → p ∈ S → ZMod p) :
    ∃ u : ZMod (∏ p ∈ S, p),
      ∀ i j : ℕ,
        (∀ (p : ℕ) (hp : p ∈ S), (i : ZMod p) - (j : ZMod p) = a p hp) ↔
        (i : ZMod (∏ p ∈ S, p)) - (j : ZMod (∏ p ∈ S, p)) = u := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, fun i j => ?_⟩
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty, true_iff]
    exact Subsingleton.elim _ _
  | @insert p s hp_notin ih =>
    have hp_prime : Nat.Prime p := hS p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨u', hu'⟩ := ih hs_prime (fun q hq => a q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hne : p ≠ q := fun h => hp_notin (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    rw [Finset.prod_insert hp_notin]
    let e := ZMod.chineseRemainder hcop
    let ap : ZMod p := a p (Finset.mem_insert_self p s)
    refine ⟨e.symm (ap, u'), fun i j => ?_⟩
    have he_iff :
        ((i : ZMod (p * ∏ q ∈ s, q)) - (j : ZMod (p * ∏ q ∈ s, q)) = e.symm (ap, u')) ↔
        e ((i : ZMod (p * ∏ q ∈ s, q)) - (j : ZMod (p * ∏ q ∈ s, q))) = (ap, u') := by
      constructor
      · intro h
        rw [h, e.apply_symm_apply]
      · intro h
        rw [← h, e.symm_apply_apply]
    have he_val :
        e ((i : ZMod (p * ∏ q ∈ s, q)) - (j : ZMod (p * ∏ q ∈ s, q))) =
        ((i : ZMod p) - (j : ZMod p), (i : ZMod (∏ q ∈ s, q)) - (j : ZMod (∏ q ∈ s, q))) := by
      rw [map_sub, map_natCast, map_natCast]
      rfl
    rw [he_iff, he_val, Prod.mk.injEq, ← hu' i j]
    constructor
    · intro h
      exact ⟨h p (Finset.mem_insert_self p s),
             fun q hq => h q (Finset.mem_insert_of_mem hq)⟩
    · rintro ⟨hp_eq, hs_eq⟩ q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact hp_eq
      · exact hs_eq q hqs

private def wheelShift (p n : ℕ) (t : Fin 4) : ZMod p :=
  match t with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => -(n : ZMod p)
  | ⟨3, _⟩ => (n : ZMod p)

private lemma delta_eq_sum_fin4 (p n i j : ℕ) :
    ((if i % p = j % p then 2 else 0) +
      (if (i + n) % p = j % p then 1 else 0) +
      (if (j + n) % p = i % p then 1 else 0)) =
    ∑ t : Fin 4, if ((i : ZMod p) - (j : ZMod p) = wheelShift p n t) then (1 : ℕ) else 0 := by
  classical
  rw [Fin.sum_univ_four]
  have h0 : i % p = j % p ↔ (i : ZMod p) - (j : ZMod p) = 0 := by
    rw [sub_eq_zero]
    exact (ZMod.natCast_eq_natCast_iff' i j p).symm
  have h2 : (i + n) % p = j % p ↔ (i : ZMod p) - (j : ZMod p) = -(n : ZMod p) := by
    have h := (ZMod.natCast_eq_natCast_iff' (i + n) j p).symm
    rw [Nat.cast_add] at h
    rw [h]
    constructor
    · intro heq
      rw [← heq]
      ring
    · intro heq
      have h' := congrArg (fun t => t + (j : ZMod p) + (n : ZMod p)) heq
      simpa [add_comm, add_left_comm, add_assoc] using h'
  have h3 : (j + n) % p = i % p ↔ (i : ZMod p) - (j : ZMod p) = (n : ZMod p) := by
    have h := (ZMod.natCast_eq_natCast_iff' (j + n) i p).symm
    rw [Nat.cast_add] at h
    rw [h]
    constructor
    · intro heq
      rw [← heq]
      ring
    · intro heq
      have h' := congrArg (fun t => t + (j : ZMod p)) heq
      simpa [add_comm, add_left_comm, add_assoc] using h'.symm
  simp only [wheelShift, h0, h2, h3]
  by_cases hc0 : (i : ZMod p) - (j : ZMod p) = 0 <;>
  by_cases hc2 : (i : ZMod p) - (j : ZMod p) = -(n : ZMod p) <;>
  by_cases hc3 : (i : ZMod p) - (j : ZMod p) = (n : ZMod p) <;>
  by_cases hnz : (n : ZMod p) = 0 <;>
  simp [hc0, hc2, hc3, hnz]

theorem Conjectures.Goldbach.Hpf18sWheelRemainder : (by
  classical
  exact
    ∀ (P : Finset ℕ) (n : ℕ), (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p ∧ ¬ p ∣ n) →
    let Q := ∏ p ∈ P, p
    let K := fun i j : ℕ => ∏ p ∈ P, (p - 4 +
      (if i % p = j % p then 2 else 0) +
      (if (i + n) % p = j % p then 1 else 0) +
      (if (j + n) % p = i % p then 1 else 0))
    ∀ H : ℕ,
    Q * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, K i j) ≤
      (H * ∏ p ∈ P, (p - 2)) ^ 2 +
      ∑ S ∈ P.powerset.erase ∅,
        let d := ∏ p ∈ S, p
        let r := H % d
        4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * (Q / d) * r * (d - r)) := by
  classical
  intro P n hP Q K H
  dsimp only [Q, K]
  let δ : ℕ → ℕ → ℕ → ℕ := fun p i j =>
    (if i % p = j % p then 2 else 0) +
    (if (i + n) % p = j % p then 1 else 0) +
    (if (j + n) % p = i % p then 1 else 0)
  have hK_expand : ∀ i j : ℕ,
      (∏ p ∈ P, (p - 4 +
        (if i % p = j % p then 2 else 0) +
        (if (i + n) % p = j % p then 1 else 0) +
        (if (j + n) % p = i % p then 1 else 0))) =
      ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) * (∏ p ∈ S, δ p i j) := by
    intro i j
    have h1 : (∏ p ∈ P, (p - 4 +
        (if i % p = j % p then 2 else 0) +
        (if (i + n) % p = j % p then 1 else 0) +
        (if (j + n) % p = i % p then 1 else 0))) =
      ∏ p ∈ P, (δ p i j + (p - 4)) := by
      refine Finset.prod_congr rfl (fun p _ => ?_)
      simp only [δ]
      omega
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl (fun S _ => mul_comm _ _)
  have hsum_K :
      (∏ p ∈ P, p) * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
        ∏ p ∈ P, (p - 4 +
          (if i % p = j % p then 2 else 0) +
          (if (i + n) % p = j % p then 1 else 0) +
          (if (j + n) % p = i % p then 1 else 0))) =
      ∑ S ∈ P.powerset,
        (∏ p ∈ P \ S, (p - 4)) *
        ((∏ p ∈ P, p) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j) := by
    calc
      (∏ p ∈ P, p) * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          ∏ p ∈ P, (p - 4 +
            (if i % p = j % p then 2 else 0) +
            (if (i + n) % p = j % p then 1 else 0) +
            (if (j + n) % p = i % p then 1 else 0)))
        = (∏ p ∈ P, p) * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) * (∏ p ∈ S, δ p i j)) := by
          congr 1
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hK_expand i j))
      _ = (∏ p ∈ P, p) * ∑ S ∈ P.powerset,
            (∏ p ∈ P \ S, (p - 4)) *
            (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j) := by
          congr 1
          calc
            (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
                ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) * (∏ p ∈ S, δ p i j))
              = ∑ i ∈ Finset.range H, ∑ S ∈ P.powerset, ∑ j ∈ Finset.range H,
                  (∏ p ∈ P \ S, (p - 4)) * (∏ p ∈ S, δ p i j) :=
                Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
            _ = ∑ S ∈ P.powerset, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
                  (∏ p ∈ P \ S, (p - 4)) * (∏ p ∈ S, δ p i j) :=
                Finset.sum_comm
            _ = ∑ S ∈ P.powerset, (∏ p ∈ P \ S, (p - 4)) *
                  (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j) := by
                refine Finset.sum_congr rfl (fun S _ => ?_)
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)
      _ = ∑ S ∈ P.powerset,
            (∏ p ∈ P \ S, (p - 4)) *
            ((∏ p ∈ P, p) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => by ring)
  have hS_bound : ∀ S ∈ P.powerset,
      let d := ∏ p ∈ S, p
      let r := H % d
      (∏ p ∈ P, p) * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j) ≤
      4 ^ S.card * ((∏ p ∈ P, p) / d) * (H ^ 2 + r * (d - r)) := by
    intro S hS
    have hSP : S ⊆ P := Finset.mem_powerset.mp hS
    have hS_prime : ∀ p ∈ S, Nat.Prime p := fun p hp => (hP p (hSP hp)).1
    let d := ∏ p ∈ S, p
    have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (hS_prime p hp).pos)
    have hQ_eq : (∏ p ∈ P, p) = ((∏ p ∈ P, p) / d) * d := by
      have hdvd : d ∣ ∏ p ∈ P, p := Finset.prod_dvd_prod_of_subset S P id hSP
      exact (Nat.div_mul_cancel hdvd).symm
    have hprod_delta : ∀ i j : ℕ,
        ∏ p ∈ S, δ p i j =
        ∑ c : S → Fin 4,
          if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0 := by
      intro i j
      calc
        ∏ p ∈ S, δ p i j
          = ∏ p : S, δ p.1 i j := (Finset.prod_coe_sort S (fun p => δ p i j)).symm
        _ = ∏ p : S, ∑ t : Fin 4,
              if ((i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n t) then (1 : ℕ) else 0 := by
            refine Finset.prod_congr rfl (fun p _ => delta_eq_sum_fin4 p.1 n i j)
        _ = ∑ c : S → Fin 4, ∏ p : S,
              if ((i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0 :=
            Fintype.prod_sum (fun (p : S) (t : Fin 4) =>
              if ((i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n t) then (1 : ℕ) else 0)
        _ = ∑ c : S → Fin 4,
              if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl (fun c _ => ?_)
            by_cases hall : ∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)
            · rw [if_pos hall]
              refine Finset.prod_eq_one (fun p _ => if_pos (hall p))
            · rw [if_neg hall]
              push_neg at hall
              rcases hall with ⟨p, hp⟩
              exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
    have hswap :
        (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j) =
        ∑ c : S → Fin 4, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0 := by
      calc
        (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j)
          = ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∑ c : S → Fin 4,
              if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hprod_delta i j))
        _ = ∑ i ∈ Finset.range H, ∑ c : S → Fin 4, ∑ j ∈ Finset.range H,
              if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
        _ = ∑ c : S → Fin 4, ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
              if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0 :=
            Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    have hterm_le : ∀ c : S → Fin 4,
        (∏ p ∈ P, p) * (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0) ≤
        ((∏ p ∈ P, p) / d) * (H ^ 2 + (H % d) * (d - H % d)) := by
      intro c
      obtain ⟨u, hu⟩ := crt_unique_mod S hS_prime (fun p hp => wheelShift p n (c ⟨p, hp⟩))
      have heq_sum :
          (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0) =
          (∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
            if ((i : ZMod d) - (j : ZMod d) = u) then (1 : ℕ) else 0) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        have hiff : (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) ↔
            (i : ZMod d) - (j : ZMod d) = u := by
          rw [← hu i j]
          exact ⟨fun h p hp => h ⟨p, hp⟩, fun h p => h p.1 p.2⟩
        simp only [hiff]
      conv_lhs => rw [heq_sum, hQ_eq, mul_assoc]
      exact Nat.mul_le_mul_left ((∏ p ∈ P, p) / d) (pair_mod_count_bound H d hd_pos u)
    calc
      (∑ c : S → Fin 4, (∏ p ∈ P, p) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H,
          if (∀ p : S, (i : ZMod p.1) - (j : ZMod p.1) = wheelShift p.1 n (c p)) then (1 : ℕ) else 0)
        ≤ ∑ _c : S → Fin 4, ((∏ p ∈ P, p) / d) * (H ^ 2 + (H % d) * (d - H % d)) :=
          Finset.sum_le_sum (fun c _ => hterm_le c)
      _ = 4 ^ S.card * ((∏ p ∈ P, p) / d) * (H ^ 2 + (H % d) * (d - H % d)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_coe, smul_eq_mul, mul_assoc]
  rw [hsum_K]
  have hmain_le :
      (∑ S ∈ P.powerset,
        (∏ p ∈ P \ S, (p - 4)) *
        ((∏ p ∈ P, p) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j)) ≤
      (∑ S ∈ P.powerset,
        (∏ p ∈ P \ S, (p - 4)) *
        (4 ^ S.card * ((∏ p ∈ P, p) / (∏ p ∈ S, p)) * H ^ 2)) +
      (∑ S ∈ P.powerset,
        (∏ p ∈ P \ S, (p - 4)) *
        (4 ^ S.card * ((∏ p ∈ P, p) / (∏ p ∈ S, p)) * ((H % ∏ p ∈ S, p) * ((∏ p ∈ S, p) - H % ∏ p ∈ S, p)))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun S hS => ?_)
    have hb := hS_bound S hS
    dsimp only at hb
    calc
      (∏ p ∈ P \ S, (p - 4)) *
          ((∏ p ∈ P, p) * ∑ i ∈ Finset.range H, ∑ j ∈ Finset.range H, ∏ p ∈ S, δ p i j)
        ≤ (∏ p ∈ P \ S, (p - 4)) *
            (4 ^ S.card * ((∏ p ∈ P, p) / ∏ p ∈ S, p) *
              (H ^ 2 + (H % ∏ p ∈ S, p) * ((∏ p ∈ S, p) - H % ∏ p ∈ S, p))) :=
          Nat.mul_le_mul_left _ hb
      _ = (∏ p ∈ P \ S, (p - 4)) * (4 ^ S.card * ((∏ p ∈ P, p) / ∏ p ∈ S, p) * H ^ 2) +
          (∏ p ∈ P \ S, (p - 4)) * (4 ^ S.card * ((∏ p ∈ P, p) / ∏ p ∈ S, p) *
            ((H % ∏ p ∈ S, p) * ((∏ p ∈ S, p) - H % ∏ p ∈ S, p))) := by
          ring
  have hfirst_eq :
      (∑ S ∈ P.powerset,
        (∏ p ∈ P \ S, (p - 4)) * (4 ^ S.card * ((∏ p ∈ P, p) / ∏ p ∈ S, p) * H ^ 2)) =
      (H * ∏ p ∈ P, (p - 2)) ^ 2 := by
    have hterm : ∀ S ∈ P.powerset,
        (∏ p ∈ P \ S, (p - 4)) * (4 ^ S.card * ((∏ p ∈ P, p) / ∏ p ∈ S, p) * H ^ 2) =
        H ^ 2 * ((∏ _p ∈ S, (4 : ℕ)) * (∏ p ∈ P \ S, (p * (p - 4)))) := by
      intro S hS
      have hSP : S ⊆ P := Finset.mem_powerset.mp hS
      have hd_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp => (hP p (hSP hp)).1.pos)
      have hdiv_eq : (∏ p ∈ P, p) / (∏ p ∈ S, p) = ∏ p ∈ P \ S, p := by
        have hmul : (∏ p ∈ P \ S, p) * (∏ p ∈ S, p) = ∏ p ∈ P, p :=
          Finset.prod_sdiff hSP
        rw [← hmul, Nat.mul_div_cancel _ hd_pos]
      rw [hdiv_eq, Finset.prod_const, Finset.prod_mul_distrib]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.prod_add]
    have hprod_sq : ∏ p ∈ P, (4 + p * (p - 4)) = (∏ p ∈ P, (p - 2)) ^ 2 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      have hp5 : 5 ≤ p := (hP p hp).2.1
      have h4 : 4 ≤ p := by omega
      have h2 : 2 ≤ p := by omega
      zify [h4, h2]
      ring
    rw [hprod_sq, mul_pow]
  have hsecond_eq :
      (∑ S ∈ P.powerset,
        (∏ p ∈ P \ S, (p - 4)) * (4 ^ S.card * ((∏ p ∈ P, p) / ∏ p ∈ S, p) *
          ((H % ∏ p ∈ S, p) * ((∏ p ∈ S, p) - H % ∏ p ∈ S, p)))) =
      ∑ S ∈ P.powerset.erase ∅,
        4 ^ S.card * (∏ p ∈ P \ S, (p - 4)) * ((∏ p ∈ P, p) / ∏ p ∈ S, p) *
          (H % ∏ p ∈ S, p) * ((∏ p ∈ S, p) - H % ∏ p ∈ S, p) := by
    have hzero : (∏ p ∈ P \ ∅, (p - 4)) * (4 ^ (∅ : Finset ℕ).card *
        ((∏ p ∈ P, p) / ∏ p ∈ (∅ : Finset ℕ), p) *
        ((H % ∏ p ∈ (∅ : Finset ℕ), p) * ((∏ p ∈ (∅ : Finset ℕ), p) - H % ∏ p ∈ (∅ : Finset ℕ), p))) = 0 := by
      simp [Nat.mod_one]
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset P), hzero, zero_add]
    refine Finset.sum_congr rfl (fun S _ => by ring)
  rw [hfirst_eq, hsecond_eq] at hmain_le
  exact hmain_le
