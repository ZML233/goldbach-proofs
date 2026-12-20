import Mathlib

private lemma bad_residue_single (p L n : ℕ) (hp : Nat.Prime p) :
    ((Finset.range p).filter (fun i => (L + i) % p = 0 ∨ (L + i) % p = n % p)).card =
    if p ∣ n then 1 else 2 := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := (L : ZMod p)
  let c : ZMod p := (n : ZMod p)
  let F : Finset (ZMod p) := {-a, c - a}
  have hbij :
      ((Finset.range p).filter (fun i => (L + i) % p = 0 ∨ (L + i) % p = n % p)).card =
      F.card := by
    refine Finset.card_bij (fun i _ => (i : ZMod p)) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      simp only [F, Finset.mem_insert, Finset.mem_singleton]
      rcases hi.2 with h0 | hn
      · left
        have hcast : ((L + i : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff (L + i) p).mpr (Nat.dvd_iff_mod_eq_zero.mpr h0)
        push_cast at hcast
        exact eq_neg_of_add_eq_zero_right hcast
      · right
        have hcast : ((L + i : ℕ) : ZMod p) = (n : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff' (L + i) n p).mpr hn
        push_cast at hcast
        exact eq_sub_of_add_eq' hcast
    · intro i hi j hj hij
      rw [Finset.mem_filter, Finset.mem_range] at hi hj
      have hi' := ZMod.val_natCast_of_lt hi.1
      have hj' := ZMod.val_natCast_of_lt hj.1
      rw [← hi', ← hj', hij]
    · intro z hz
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hz
      refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt z, ?_⟩
      rcases hz with rfl | rfl
      · left
        have hcast : ((L + (-a).val : ℕ) : ZMod p) = 0 := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact add_neg_cancel a
        exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ p).mp hcast)
      · right
        have hcast : ((L + (c - a).val : ℕ) : ZMod p) = (n : ZMod p) := by
          push_cast
          rw [ZMod.natCast_zmod_val]
          exact add_sub_cancel a c
        exact (ZMod.natCast_eq_natCast_iff' _ n p).mp hcast
  rw [hbij]
  by_cases hpn : p ∣ n
  · rw [if_pos hpn]
    have hc : c = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    have hF : F = {-a} := by
      ext x
      simp [F, hc]
    rw [hF, Finset.card_singleton]
  · rw [if_neg hpn]
    have hc : c ≠ 0 := fun h => hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
    have hne : -a ≠ c - a := by
      intro h
      apply hc
      have h' := congrArg (fun t => t + a) h
      simpa using h'.symm
    exact Finset.card_pair hne

private lemma card_range_mul_filter (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (Pa Pb : ℕ → Prop) [DecidablePred Pa] [DecidablePred Pb]
    (hPa : ∀ x, Pa x ↔ Pa (x % a)) (hPb : ∀ x, Pb x ↔ Pb (x % b)) :
    ((Finset.range (a * b)).filter (fun x => Pa x ∧ Pb x)).card =
    ((Finset.range a).filter Pa).card * ((Finset.range b).filter Pb).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun x _ => (x % a, x % b)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt x ha, (hPa x).mp hx.2.1⟩, ⟨Nat.mod_lt x hb, (hPb x).mp hx.2.2⟩⟩
  · intro x hx y hy hxy
    rw [Finset.mem_filter, Finset.mem_range] at hx hy
    have hxa : x ≡ y [MOD a] := congrArg Prod.fst hxy
    have hxb : x ≡ y [MOD b] := congrArg Prod.snd hxy
    have hxab : x ≡ y [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hxa, hxb⟩
    have h1 : x % (a * b) = x := Nat.mod_eq_of_lt hx.1
    have h2 : y % (a * b) = y := Nat.mod_eq_of_lt hy.1
    rw [← h1, ← h2]
    exact hxab
  · intro uv huv
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range] at huv
    rcases huv with ⟨⟨hu_lt, hPu⟩, ⟨hv_lt, hPv⟩⟩
    let cr := Nat.chineseRemainder hcop uv.1 uv.2
    let k := cr.val % (a * b)
    have hk_lt : k < a * b := Nat.mod_lt cr.val (Nat.mul_pos ha hb)
    have hk_a : k % a = uv.1 := by
      have h1 : k % a = cr.val % a := Nat.mod_mod_of_dvd cr.val (dvd_mul_right a b)
      rw [h1]
      have h2 : cr.val ≡ uv.1 [MOD a] := cr.property.1
      rw [Nat.ModEq, Nat.mod_eq_of_lt hu_lt] at h2
      exact h2
    have hk_b : k % b = uv.2 := by
      have h1 : k % b = cr.val % b := Nat.mod_mod_of_dvd cr.val (dvd_mul_left b a)
      rw [h1]
      have h2 : cr.val ≡ uv.2 [MOD b] := cr.property.2
      rw [Nat.ModEq, Nat.mod_eq_of_lt hv_lt] at h2
      exact h2
    refine ⟨k, ?_, Prod.ext hk_a hk_b⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hk_lt, (hPa k).mpr (hk_a.symm ▸ hPu), (hPb k).mpr (hk_b.symm ▸ hPv)⟩

private lemma card_Y_eq (n L : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    ((Finset.range (∏ p ∈ P, p)).filter
      (fun i => ∀ p ∈ P, (L + i) % p = 0 ∨ (L + i) % p = n % p)).card =
    2 ^ (P.filter (fun p => ¬ p ∣ n)).card := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hp_notin ih =>
    have hp_prime : Nat.Prime p := hP p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hne : p ≠ q := fun h => hp_notin (h ▸ hq)
      exact (Nat.coprime_primes hp_prime (hs_prime q hq)).mpr hne
    have hp_pos : 0 < p := hp_prime.pos
    have hs_pos : 0 < ∏ q ∈ s, q := Finset.prod_pos (fun q hq => (hs_prime q hq).pos)
    rw [Finset.prod_insert hp_notin]
    let Pa : ℕ → Prop := fun i => (L + i) % p = 0 ∨ (L + i) % p = n % p
    let Pb : ℕ → Prop := fun i => ∀ q ∈ s, (L + i) % q = 0 ∨ (L + i) % q = n % q
    have hfilter_eq :
        (Finset.range (p * ∏ q ∈ s, q)).filter
          (fun i => ∀ q ∈ insert p s, (L + i) % q = 0 ∨ (L + i) % q = n % q) =
        (Finset.range (p * ∏ q ∈ s, q)).filter (fun i => Pa i ∧ Pb i) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, Pa, Pb]
    rw [hfilter_eq]
    have hPa : ∀ x, Pa x ↔ Pa (x % p) := by
      intro x
      simp only [Pa, Nat.add_mod, Nat.mod_mod]
    have hPb : ∀ x, Pb x ↔ Pb (x % ∏ q ∈ s, q) := by
      intro x
      have hmod : ∀ q ∈ s, (x % ∏ r ∈ s, r) % q = x % q :=
        fun q hq => Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem _ hq)
      constructor
      · intro hx q hq
        rw [Nat.add_mod, hmod q hq, ← Nat.add_mod]
        exact hx q hq
      · intro hx q hq
        have h := hx q hq
        rw [Nat.add_mod, hmod q hq, ← Nat.add_mod] at h
        exact h
    rw [card_range_mul_filter p (∏ q ∈ s, q) hp_pos hs_pos hcop Pa Pb hPa hPb]
    rw [bad_residue_single p L n hp_prime, ih hs_prime]
    rw [Finset.filter_insert]
    by_cases hpn : p ∣ n
    · simp [hpn]
    · have hp_notin_f : p ∉ s.filter (fun q => ¬ q ∣ n) :=
        fun h => hp_notin (Finset.mem_filter.mp h).1
      simp only [hpn, ite_false, not_false_eq_true, ite_true,
        Finset.card_insert_of_notMem hp_notin_f, pow_succ']

private lemma card_range_mod_eq (H D y : ℕ) (hD : 0 < D) (hy : y < D) :
    ((Finset.range H).filter (fun i => i % D = y)).card =
    H / D + if y < H % D then 1 else 0 := by
  rw [← Finset.card_range (H / D + if y < H % D then 1 else 0)]
  refine Finset.card_bij (fun i _ => i / D) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_range]
    have hdivH := Nat.div_add_mod H D
    have hdivi := Nat.div_add_mod i D
    have hmod_lt : H % D < D := Nat.mod_lt H hD
    rw [hi.2] at hdivi
    split_ifs with hlt
    · by_contra hge
      push_neg at hge
      have h1 : D * (H / D + 1) ≤ D * (i / D) := Nat.mul_le_mul_left D hge
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
    · by_contra hge
      push_neg at hge
      have h1 : D * (H / D) ≤ D * (i / D) := Nat.mul_le_mul_left D hge
      omega
  · intro i hi j hj hij
    rw [Finset.mem_filter] at hi hj
    have h1 := Nat.div_add_mod i D
    have h2 := Nat.div_add_mod j D
    rw [hi.2, hij] at h1
    rw [hj.2] at h2
    omega
  · intro q hq
    rw [Finset.mem_range] at hq
    refine ⟨D * q + y, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      have hmod : (D * q + y) % D = y := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
      refine ⟨?_, hmod⟩
      have hdivH := Nat.div_add_mod H D
      split_ifs at hq with hlt
      · have hle : q ≤ H / D := Nat.lt_succ_iff.mp hq
        have h1 : D * q ≤ D * (H / D) := Nat.mul_le_mul_left D hle
        omega
      · have hle : q + 1 ≤ H / D := hq
        have h1 : D * (q + 1) ≤ D * (H / D) := Nat.mul_le_mul_left D hle
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
    · rw [Nat.mul_add_div hD, Nat.div_eq_of_lt hy, add_zero]

theorem Conjectures.Goldbach.Hph18sBadResidues : (by
  classical
  exact
    ∀ (n L H : ℕ) (P : Finset ℕ), L + H ≤ n + 1 →
    (∀ p ∈ P, Nat.Prime p ∧ p < L ∧ L + H + p ≤ n) →
    let D : ℕ := ∏ p ∈ P, p
    let Y := (Finset.range D).filter (fun i => ∀ p ∈ P, (L + i) % p = 0 ∨ (L + i) % p = n % p)
    let X := (Finset.range H).filter (fun i => ∀ p ∈ P, p ∣ (L + i) ∨ p ∣ (n - (L + i)))
    Y.card = 2 ^ (P.filter (fun p => ¬ p ∣ n)).card ∧
      X.card = (H / D) * Y.card + (Y.filter (fun i => i < H % D)).card) := by
  classical
  intro n L H P hLH hP D Y X
  have hP_prime : ∀ p ∈ P, Nat.Prime p := fun p hp => (hP p hp).1
  have hD_pos : 0 < D := Finset.prod_pos (fun p hp => (hP_prime p hp).pos)
  refine ⟨card_Y_eq n L P hP_prime, ?_⟩
  have hmod_iff : ∀ i < H,
      (∀ p ∈ P, p ∣ (L + i) ∨ p ∣ (n - (L + i))) ↔ i % D ∈ Y := by
    intro i hi
    have hli : L + i ≤ n := by omega
    have hltD : i % D < D := Nat.mod_lt i hD_pos
    simp only [Y, Finset.mem_filter, Finset.mem_range, hltD, true_and]
    refine forall₂_congr (fun p hp => ?_)
    have hpdvdD : p ∣ D := Finset.dvd_prod_of_mem _ hp
    have himod : (L + i % D) % p = (L + i) % p := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd i hpdvdD, ← Nat.add_mod]
    rw [himod]
    refine or_congr Nat.dvd_iff_mod_eq_zero ?_
    constructor
    · rintro ⟨k, hk⟩
      have hn : n = (L + i) + p * k := by omega
      rw [hn, Nat.add_mul_mod_self_left]
    · intro hmod
      have h1 := Nat.div_add_mod n p
      have h2 := Nat.div_add_mod (L + i) p
      have hle_div : (L + i) / p ≤ n / p := Nat.div_le_div_right hli
      refine ⟨n / p - (L + i) / p, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
  have hX_maps : ∀ i ∈ X, i % D ∈ Y := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    exact (hmod_iff i hi.1).mp hi.2
  rw [Finset.card_eq_sum_card_fiberwise hX_maps]
  have hfiber : ∀ y ∈ Y,
      (X.filter (fun i => i % D = y)).card = H / D + if y < H % D then 1 else 0 := by
    intro y hy
    have hy_lt : y < D := (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
    have hfeq : X.filter (fun i => i % D = y) = (Finset.range H).filter (fun i => i % D = y) := by
      ext i
      simp only [X, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨⟨hi, _⟩, hmod⟩
        exact ⟨hi, hmod⟩
      · rintro ⟨hi, hmod⟩
        exact ⟨⟨hi, (hmod_iff i hi).mpr (hmod.symm ▸ hy)⟩, hmod⟩
    rw [hfeq]
    exact card_range_mod_eq H D y hD_pos hy_lt
  rw [Finset.sum_congr rfl hfiber, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id, mul_comm]
