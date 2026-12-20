import Mathlib

private lemma wheel_overlap_single (p n i j : ℕ)
    (hp : Nat.Prime p) (hp5 : 5 ≤ p) (hpn : ¬ p ∣ n) :
    ((Finset.range p).filter (fun x =>
      ((x + i) % p ≠ 0 ∧ (x + i) % p ≠ n % p) ∧
      ((x + j) % p ≠ 0 ∧ (x + j) % p ≠ n % p))).card =
    p - 4 +
      (if i % p = j % p then 2 else 0) +
      (if (i + n) % p = j % p then 1 else 0) +
      (if (j + n) % p = i % p then 1 else 0) := by
  classical
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  let a : ZMod p := (i : ZMod p)
  let b : ZMod p := (j : ZMod p)
  let c : ZMod p := (n : ZMod p)
  have hc : c ≠ 0 := by
    intro h
    exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
    omega
  have h2c : c + c ≠ 0 := by
    intro h
    have hmul : (2 : ZMod p) * c = 0 := by
      rw [two_mul]
      exact h
    rcases mul_eq_zero.mp hmul with h2z | hcz
    · exact h2 h2z
    · exact hc hcz
  let F : Finset (ZMod p) := {-a, c - a, -b, c - b}
  have hcard_bij :
      ((Finset.range p).filter (fun x =>
        ((x + i) % p ≠ 0 ∧ (x + i) % p ≠ n % p) ∧
        ((x + j) % p ≠ 0 ∧ (x + j) % p ≠ n % p))).card =
      (Finset.univ \ F).card := by
    refine Finset.card_bij (fun x _ => (x : ZMod p)) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases hx with ⟨_, ⟨h1, h2'⟩, ⟨h3, h4⟩⟩
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h | h
      · apply h1
        have hcast : ((x + i : ℕ) : ZMod p) = 0 := by
          push_cast
          rw [h]
          exact neg_add_cancel a
        exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff (x + i) p).mp hcast)
      · apply h2'
        have hcast : ((x + i : ℕ) : ZMod p) = (n : ZMod p) := by
          push_cast
          rw [h]
          exact sub_add_cancel c a
        exact (ZMod.natCast_eq_natCast_iff' (x + i) n p).mp hcast
      · apply h3
        have hcast : ((x + j : ℕ) : ZMod p) = 0 := by
          push_cast
          rw [h]
          exact neg_add_cancel b
        exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff (x + j) p).mp hcast)
      · apply h4
        have hcast : ((x + j : ℕ) : ZMod p) = (n : ZMod p) := by
          push_cast
          rw [h]
          exact sub_add_cancel c b
        exact (ZMod.natCast_eq_natCast_iff' (x + j) n p).mp hcast
    · intro x hx y hy hxy
      rw [Finset.mem_filter, Finset.mem_range] at hx hy
      have hx' := ZMod.val_natCast_of_lt hx.1
      have hy' := ZMod.val_natCast_of_lt hy.1
      rw [← hx', ← hy', hxy]
    · intro z hz
      rw [Finset.mem_sdiff] at hz
      refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨ZMod.val_lt z, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
      · intro h
        apply hz.2
        have hcast : ((z.val + i : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff (z.val + i) p).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
        push_cast at hcast
        rw [ZMod.natCast_zmod_val] at hcast
        have hz' : z = -a := eq_neg_of_add_eq_zero_left hcast
        simp [F, hz']
      · intro h
        apply hz.2
        have hcast : ((z.val + i : ℕ) : ZMod p) = (n : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff' (z.val + i) n p).mpr h
        push_cast at hcast
        rw [ZMod.natCast_zmod_val] at hcast
        have hz' : z = c - a := eq_sub_of_add_eq hcast
        simp [F, hz']
      · intro h
        apply hz.2
        have hcast : ((z.val + j : ℕ) : ZMod p) = 0 :=
          (ZMod.natCast_eq_zero_iff (z.val + j) p).mpr (Nat.dvd_iff_mod_eq_zero.mpr h)
        push_cast at hcast
        rw [ZMod.natCast_zmod_val] at hcast
        have hz' : z = -b := eq_neg_of_add_eq_zero_left hcast
        simp [F, hz']
      · intro h
        apply hz.2
        have hcast : ((z.val + j : ℕ) : ZMod p) = (n : ZMod p) :=
          (ZMod.natCast_eq_natCast_iff' (z.val + j) n p).mpr h
        push_cast at hcast
        rw [ZMod.natCast_zmod_val] at hcast
        have hz' : z = c - b := eq_sub_of_add_eq hcast
        simp [F, hz']
  rw [hcard_bij, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card]
  have h1_iff : i % p = j % p ↔ a = b := by
    simpa [a, b] using (ZMod.natCast_eq_natCast_iff' i j p).symm
  have h2_iff : (i + n) % p = j % p ↔ a + c = b := by
    have h := (ZMod.natCast_eq_natCast_iff' (i + n) j p).symm
    simpa [a, b, c, Nat.cast_add] using h
  have h3_iff : (j + n) % p = i % p ↔ b + c = a := by
    have h := (ZMod.natCast_eq_natCast_iff' (j + n) i p).symm
    simpa [a, b, c, Nat.cast_add] using h
  have hne12 : -a ≠ c - a := by
    intro h
    have : c = 0 := by
      have h' := congrArg (fun t => t + a) h
      simpa using h'.symm
    exact hc this
  have hne34 : -b ≠ c - b := by
    intro h
    have : c = 0 := by
      have h' := congrArg (fun t => t + b) h
      simpa using h'.symm
    exact hc this
  by_cases h1 : a = b
  · have h2f : ¬ (a + c = b) := by
      intro h
      rw [h1] at h
      exact hc (by simpa using h)
    have h3f : ¬ (b + c = a) := by
      intro h
      rw [h1] at h
      exact hc (by simpa using h)
    have hF : F.card = 2 := by
      have hFeq : F = {-a, c - a} := by
        ext x
        simp [F, h1]
      rw [hFeq, Finset.card_pair hne12]
    rw [hF, if_pos (h1_iff.mpr h1), if_neg (mt h2_iff.mp h2f), if_neg (mt h3_iff.mp h3f)]
    omega
  · by_cases h2' : a + c = b
    · have h3f : ¬ (b + c = a) := by
        intro h
        rw [← h2'] at h
        have : c + c = 0 := by
          have h' := congrArg (fun t => t - a) h
          simpa [add_assoc] using h'
        exact h2c this
      have hF : F.card = 3 := by
        have hFeq : F = {-a, c - a, -b} := by
          ext x
          have hcb : c - b = -a := by
            rw [← h2']
            ring
          simp only [F, Finset.mem_insert, Finset.mem_singleton, hcb]; tauto
        rw [hFeq]
        have h13 : -a ≠ -b := fun h => h1 (neg_inj.mp h)
        have h23 : c - a ≠ -b := by
          intro h
          apply h3f
          have h' := congrArg (fun t => t + a + b) h
          simpa [add_comm, add_left_comm, add_assoc] using h'
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [hne12, h13]
      rw [hF, if_neg (mt h1_iff.mp h1), if_pos (h2_iff.mpr h2'), if_neg (mt h3_iff.mp h3f)]
      omega
    · by_cases h3' : b + c = a
      · have hF : F.card = 3 := by
          have hFeq : F = {-a, c - a, c - b} := by
            ext x
            have hnb : -b = c - a := by
              rw [← h3']
              ring
            simp only [F, Finset.mem_insert, Finset.mem_singleton, hnb]; tauto
          rw [hFeq]
          have h14 : -a ≠ c - b := by
            intro h
            apply h2'
            have h' := congrArg (fun t => t + a + b) h
            simpa [add_comm, add_left_comm, add_assoc] using h'.symm
          have h24 : c - a ≠ c - b := by
            intro h
            apply h1
            have h' := congrArg (fun t => c - t) h
            simpa using h'
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h24]
          · simp [hne12, h14]
        rw [hF, if_neg (mt h1_iff.mp h1), if_neg (mt h2_iff.mp h2'), if_pos (h3_iff.mpr h3')]
        omega
      · have hF : F.card = 4 := by
          have h13 : -a ≠ -b := fun h => h1 (neg_inj.mp h)
          have h14 : -a ≠ c - b := by
            intro h
            apply h2'
            have h' := congrArg (fun t => t + a + b) h
            simpa [add_comm, add_left_comm, add_assoc] using h'.symm
          have h23 : c - a ≠ -b := by
            intro h
            apply h3'
            have h' := congrArg (fun t => t + a + b) h
            simpa [add_comm, add_left_comm, add_assoc] using h'
          have h24 : c - a ≠ c - b := by
            intro h
            apply h1
            have h' := congrArg (fun t => c - t) h
            simpa using h'
          simp only [F]
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne34]
          · simp [h23, h24]
          · simp [hne12, h13, h14]
        rw [hF, if_neg (mt h1_iff.mp h1), if_neg (mt h2_iff.mp h2'), if_neg (mt h3_iff.mp h3')]
        omega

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

theorem Conjectures.Goldbach.Hpf18sWheelOverlap : (by
  classical
  exact
    ∀ (P : Finset ℕ) (n : ℕ), (∀ p ∈ P, Nat.Prime p ∧ 5 ≤ p ∧ ¬ p ∣ n) →
    let Q := ∏ p ∈ P, p
    let K := fun i j : ℕ => ∏ p ∈ P, (p - 4 +
      (if i % p = j % p then 2 else 0) +
      (if (i + n) % p = j % p then 1 else 0) +
      (if (j + n) % p = i % p then 1 else 0))
    let W := fun x : ℕ => ∀ p ∈ P, x % p ≠ 0 ∧ x % p ≠ n % p
    ∀ i j : ℕ, ((Finset.range Q).filter (fun x => W (x + i) ∧ W (x + j))).card = K i j) := by
  classical
  intro P n hP Q K W i j
  dsimp only [Q, K, W]
  induction P using Finset.induction_on with
  | empty =>
    simp
  | @insert p s hp_notin ih =>
    have hp_all := hP p (Finset.mem_insert_self p s)
    have hs_all : ∀ q ∈ s, Nat.Prime q ∧ 5 ≤ q ∧ ¬ q ∣ n :=
      fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq_prime := (hs_all q hq).1
      have hne : p ≠ q := fun h => hp_notin (h ▸ hq)
      exact (Nat.coprime_primes hp_all.1 hq_prime).mpr hne
    have hp_pos : 0 < p := hp_all.1.pos
    have hs_pos : 0 < ∏ q ∈ s, q :=
      Finset.prod_pos (fun q hq => (hs_all q hq).1.pos)
    rw [Finset.prod_insert hp_notin, Finset.prod_insert hp_notin]
    let Pa : ℕ → Prop := fun x =>
      ((x + i) % p ≠ 0 ∧ (x + i) % p ≠ n % p) ∧
      ((x + j) % p ≠ 0 ∧ (x + j) % p ≠ n % p)
    let Pb : ℕ → Prop := fun x =>
      (∀ q ∈ s, (x + i) % q ≠ 0 ∧ (x + i) % q ≠ n % q) ∧
      (∀ q ∈ s, (x + j) % q ≠ 0 ∧ (x + j) % q ≠ n % q)
    have hfilter_eq :
        (Finset.range (p * ∏ q ∈ s, q)).filter
          (fun x => (∀ q ∈ insert p s, (x + i) % q ≠ 0 ∧ (x + i) % q ≠ n % q) ∧
                    (∀ q ∈ insert p s, (x + j) % q ≠ 0 ∧ (x + j) % q ≠ n % q)) =
        (Finset.range (p * ∏ q ∈ s, q)).filter (fun x => Pa x ∧ Pb x) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, Pa, Pb]
      tauto
    rw [hfilter_eq]
    have hPa : ∀ x, Pa x ↔ Pa (x % p) := by
      intro x
      simp only [Pa, Nat.add_mod, Nat.mod_mod]
    have hPb : ∀ x, Pb x ↔ Pb (x % ∏ q ∈ s, q) := by
      intro x
      have hmod : ∀ q ∈ s, (x % ∏ r ∈ s, r) % q = x % q :=
        fun q hq => Nat.mod_mod_of_dvd x (Finset.dvd_prod_of_mem _ hq)
      constructor
      · intro hx
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · rw [Nat.add_mod, hmod q hq, ← Nat.add_mod]
          exact hx.1 q hq
        · rw [Nat.add_mod, hmod q hq, ← Nat.add_mod]
          exact hx.2 q hq
      · intro hx
        refine ⟨fun q hq => ?_, fun q hq => ?_⟩
        · have h := hx.1 q hq
          rw [Nat.add_mod, hmod q hq, ← Nat.add_mod] at h
          exact h
        · have h := hx.2 q hq
          rw [Nat.add_mod, hmod q hq, ← Nat.add_mod] at h
          exact h
    have hmul := card_range_mul_filter p (∏ q ∈ s, q) hp_pos hs_pos hcop Pa Pb hPa hPb
    rw [hmul]
    have h1 := wheel_overlap_single p n i j hp_all.1 hp_all.2.1 hp_all.2.2
    have h2 := ih hs_all
    convert congrArg₂ (· * ·) h1 h2
