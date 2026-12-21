import Mathlib

private abbrev hpzP (n k : ℕ) (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ a k = n ∧ ∀ i < k, a i < a (i+1)

private def hpzW (X H : ℕ → ℤ) (k : ℕ) (a : ℕ → ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, (X (a (i+1)) - X (a i)) * H (a (i+1))

private abbrev hpzO (n : ℕ) (X H : ℕ → ℤ) (k : ℕ) (a : ℕ → ℕ) : Prop :=
  hpzP n k a ∧ ∀ b, hpzP n k b → hpzW X H k b ≤ hpzW X H k a

private theorem hpz_edge (X H : ℕ → ℤ) (hX : Monotone X) (hH : Antitone H) (i i' j j' : ℕ) :
    (X j - X i) * H j + (X j' - X i') * H j' ≤
    (X (min j j') - X (min i i')) * H (min j j') +
      (X (max j j') - X (max i i')) * H (max j j') := by
  rcases le_total i i' with h | h <;> rcases le_total j j' with h' | h' <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, h'] <;>
    nlinarith [mul_nonneg (sub_nonneg.2 (hX h)) (sub_nonneg.2 (hH h'))]

private theorem hpz_sumlat (X H : ℕ → ℤ) (hX : Monotone X) (hH : Antitone H) (k : ℕ)
    (p q : ℕ → ℕ) :
    hpzW X H k p + hpzW X H k q ≤
      hpzW X H k (fun i => min (p i) (q i)) + hpzW X H k (fun i => max (p i) (q i)) := by
  simp only [hpzW]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => hpz_edge X H hX hH (p i) (q i) (p (i+1)) (q (i+1)))

private theorem hpz_P_le (n k : ℕ) (a : ℕ → ℕ) (h : hpzP n k a) :
    ∀ d j, j + d = k → a j ≤ n := by
  intro d
  induction d with
  | zero =>
    intro j hj
    have hjk : j = k := by omega
    rw [hjk, h.2.1]
  | succ d ih =>
    intro j hj
    have h1 := h.2.2 j (by omega)
    have h2 := ih (j+1) (by omega)
    omega

private theorem hpz_W_le (n : ℕ) (X H : ℕ → ℤ) (hX : Monotone X) (hH : Antitone H)
    (h0 : 0 ≤ H 0) (k : ℕ) (a : ℕ → ℕ) (h : hpzP n k a) :
    hpzW X H k a ≤ (k : ℤ) * ((X n - X 0) * H 0) := by
  have hb : ∀ i ∈ Finset.range k,
      (X (a (i+1)) - X (a i)) * H (a (i+1)) ≤ (X n - X 0) * H 0 := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    have h1 : a (i+1) ≤ n := hpz_P_le n k a h (k - (i+1)) (i+1) (by omega)
    have h2 : X (a (i+1)) ≤ X n := hX h1
    have h3 : X 0 ≤ X (a i) := hX (Nat.zero_le _)
    have h4 : H (a (i+1)) ≤ H 0 := hH (Nat.zero_le _)
    have h5 : X (a i) ≤ X (a (i+1)) := hX (le_of_lt (h.2.2 i hi'))
    exact le_trans (mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h5))
      (mul_le_mul_of_nonneg_right (by linarith) h0)
  calc hpzW X H k a ≤ ∑ _i ∈ Finset.range k, (X n - X 0) * H 0 := Finset.sum_le_sum hb
    _ = (k : ℤ) * ((X n - X 0) * H 0) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem hpz_P_exists (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : ∃ a, hpzP n k a := by
  refine ⟨fun i => if i < k then i else n, ?_, ?_, ?_⟩
  · show (if 0 < k then 0 else n) = 0
    rw [if_pos hk]
  · show (if k < k then k else n) = n
    rw [if_neg (lt_irrefl k)]
  · intro i hi
    show (if i < k then i else n) < (if i + 1 < k then i + 1 else n)
    split_ifs <;> omega

private theorem hpz_O_exists (n : ℕ) (X H : ℕ → ℤ) (hX : Monotone X) (hH : Antitone H)
    (h0 : 0 ≤ H 0) (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) : ∃ a, hpzO n X H k a := by
  classical
  have hbd : ∃ B : ℤ, ∀ z : ℤ, (∃ a, hpzP n k a ∧ hpzW X H k a = z) → z ≤ B := by
    refine ⟨(k : ℤ) * ((X n - X 0) * H 0), fun z hz => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hz
    exact hpz_W_le n X H hX hH h0 k a ha
  have hne : ∃ z : ℤ, ∃ a, hpzP n k a ∧ hpzW X H k a = z := by
    obtain ⟨a, ha⟩ := hpz_P_exists n k hk hkn
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨z, ⟨a, ha, hz⟩, hmax⟩ := Int.exists_greatest_of_bdd hbd hne
  refine ⟨a, ha, fun b hb => ?_⟩
  rw [hz]
  exact hmax _ ⟨b, hb, rfl⟩

private theorem hpz_O_min (n : ℕ) (X H : ℕ → ℤ) (hX : Monotone X) (hH : Antitone H)
    (h0 : 0 ≤ H 0) (k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    ∃ a, hpzO n X H k a ∧ ∀ b, hpzO n X H k b → ∀ i ≤ k, a i ≤ b i := by
  classical
  have hne : ∃ s : ℕ, ∃ a, hpzO n X H k a ∧ ∑ i ∈ Finset.range (k+1), a i = s := by
    obtain ⟨a, ha⟩ := hpz_O_exists n X H hX hH h0 k hk hkn
    exact ⟨_, a, ha, rfl⟩
  obtain ⟨a, ha, hs⟩ := Nat.find_spec hne
  refine ⟨a, ha, fun b hb => ?_⟩
  have hPc : hpzP n k (fun i => min (a i) (b i)) := by
    refine ⟨?_, ?_, ?_⟩
    · show min (a 0) (b 0) = 0
      rw [ha.1.1, hb.1.1, min_self]
    · show min (a k) (b k) = n
      rw [ha.1.2.1, hb.1.2.1, min_self]
    · intro i hi
      exact min_lt_min (ha.1.2.2 i hi) (hb.1.2.2 i hi)
  have hPd : hpzP n k (fun i => max (a i) (b i)) := by
    refine ⟨?_, ?_, ?_⟩
    · show max (a 0) (b 0) = 0
      rw [ha.1.1, hb.1.1, max_self]
    · show max (a k) (b k) = n
      rw [ha.1.2.1, hb.1.2.1, max_self]
    · intro i hi
      exact max_lt_max (ha.1.2.2 i hi) (hb.1.2.2 i hi)
  have hc : hpzO n X H k (fun i => min (a i) (b i)) := by
    have hl := hpz_sumlat X H hX hH k a b
    have hd := ha.2 _ hPd
    refine ⟨hPc, fun e he => ?_⟩
    have he' := hb.2 e he
    linarith
  have hle : ∑ i ∈ Finset.range (k+1), a i ≤ ∑ i ∈ Finset.range (k+1), min (a i) (b i) := by
    rw [hs]
    exact Nat.find_min' hne ⟨_, hc, rfl⟩
  intro i hi
  by_contra hlt
  have hlt' : b i < a i := not_le.1 hlt
  have hss : ∑ j ∈ Finset.range (k+1), min (a j) (b j) < ∑ j ∈ Finset.range (k+1), a j :=
    Finset.sum_lt_sum (fun j _ => min_le_left _ _)
      ⟨i, Finset.mem_range.2 (by omega), lt_of_le_of_lt (min_le_right _ _) hlt'⟩
  exact absurd hle (not_le.2 hss)

private theorem hpz_interlace (n : ℕ) (X H : ℕ → ℤ) (hX : Monotone X) (hH : Antitone H)
    (k : ℕ) (a b : ℕ → ℕ) (ha : hpzO n X H k a)
    (hamin : ∀ c, hpzO n X H k c → ∀ i ≤ k, a i ≤ c i)
    (hb : hpzO n X H (k+1) b)
    (hbmin : ∀ c, hpzO n X H (k+1) c → ∀ i ≤ k+1, b i ≤ c i) :
    ∀ i ≤ k, b i ≤ a i ∧ a i ≤ b (i+1) := by
  obtain ⟨⟨a0, ak, ainc⟩, aopt⟩ := ha
  obtain ⟨⟨b0, bk, binc⟩, bopt⟩ := hb
  have hbk : b k < n := by
    have := binc k (by omega)
    omega
  have part1 : ∀ i ≤ k, b i ≤ a i := by
    obtain ⟨b', hb'1, hb'2⟩ : ∃ b' : ℕ → ℕ,
        (∀ i ≤ k, b' i = min (a i) (b i)) ∧ b' (k+1) = b (k+1) :=
      ⟨fun i => if i ≤ k then min (a i) (b i) else b i, fun i hi => if_pos hi,
        if_neg (by omega)⟩
    have hPa' : hpzP n k (fun i => max (a i) (b i)) := by
      refine ⟨?_, ?_, ?_⟩
      · show max (a 0) (b 0) = 0
        rw [a0, b0, max_self]
      · show max (a k) (b k) = n
        rw [ak]
        exact max_eq_left (le_of_lt hbk)
      · intro i hi
        exact max_lt_max (ainc i hi) (binc i (by omega))
    have hPb' : hpzP n (k+1) b' := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hb'1 0 (Nat.zero_le _), a0, b0, min_self]
      · rw [hb'2, bk]
      · intro i hi
        rcases Nat.lt_or_ge i k with h | h
        · rw [hb'1 i (by omega), hb'1 (i+1) (by omega)]
          exact min_lt_min (ainc i h) (binc i hi)
        · have h2 : i = k := by omega
          rw [h2, hb'1 k le_rfl, hb'2, ak, min_eq_right (le_of_lt hbk)]
          exact binc k (by omega)
    have hV : hpzW X H k a + hpzW X H (k+1) b ≤
        hpzW X H k (fun i => max (a i) (b i)) + hpzW X H (k+1) b' := by
      have hl := hpz_sumlat X H hX hH k a b
      have e1 : hpzW X H (k+1) b =
          hpzW X H k b + (X (b (k+1)) - X (b k)) * H (b (k+1)) := by
        simp only [hpzW]
        exact Finset.sum_range_succ _ _
      have e2 : hpzW X H (k+1) b' =
          hpzW X H k (fun i => min (a i) (b i)) +
            (X (b (k+1)) - X (b k)) * H (b (k+1)) := by
        simp only [hpzW]
        rw [Finset.sum_range_succ, hb'1 k le_rfl, hb'2, ak, min_eq_right (le_of_lt hbk)]
        congr 1
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have hi' := Finset.mem_range.1 hi
        rw [hb'1 i (by omega), hb'1 (i+1) (by omega)]
      rw [e1, e2]
      linarith
    have hOb' : hpzO n X H (k+1) b' := by
      refine ⟨hPb', fun e he => ?_⟩
      have h1 := aopt _ hPa'
      have h2 := bopt e he
      linarith
    intro i hi
    have h1 := hbmin b' hOb' i (by omega)
    rw [hb'1 i hi] at h1
    exact le_trans h1 (min_le_left _ _)
  have part2 : ∀ i ≤ k, a i ≤ b (i+1) := by
    obtain ⟨b', hb'0, hb'1⟩ : ∃ b' : ℕ → ℕ,
        b' 0 = 0 ∧ ∀ j, b' (j+1) = max (a j) (b (j+1)) :=
      ⟨fun i => match i with
        | 0 => 0
        | j+1 => max (a j) (b (j+1)), rfl, fun j => rfl⟩
    have hPa' : hpzP n k (fun i => min (a i) (b (i+1))) := by
      refine ⟨?_, ?_, ?_⟩
      · show min (a 0) (b (0+1)) = 0
        rw [a0]
        exact min_eq_left (Nat.zero_le _)
      · show min (a k) (b (k+1)) = n
        rw [ak, bk, min_self]
      · intro i hi
        exact min_lt_min (ainc i hi) (binc (i+1) (by omega))
    have hPb' : hpzP n (k+1) b' := by
      refine ⟨hb'0, ?_, ?_⟩
      · rw [hb'1, ak, bk, max_self]
      · intro i hi
        rcases Nat.eq_zero_or_pos i with h | h
        · rw [h, hb'0, hb'1, a0]
          have h3 := binc 0 (Nat.succ_pos k)
          rw [b0] at h3
          exact lt_of_lt_of_le h3 (le_max_right _ _)
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          rw [hb'1, hb'1]
          exact max_lt_max (ainc j (by omega)) (binc (j+1) (by omega))
    have hV : hpzW X H k a + hpzW X H (k+1) b ≤
        hpzW X H k (fun i => min (a i) (b (i+1))) + hpzW X H (k+1) b' := by
      have hl : hpzW X H k a + hpzW X H k (fun i => b (i+1)) ≤
          hpzW X H k (fun i => min (a i) (b (i+1))) +
            hpzW X H k (fun i => max (a i) (b (i+1))) :=
        hpz_sumlat X H hX hH k a (fun i => b (i+1))
      have e1 : hpzW X H (k+1) b =
          hpzW X H k (fun i => b (i+1)) + (X (b (0+1)) - X 0) * H (b (0+1)) := by
        simp only [hpzW]
        rw [Finset.sum_range_succ', b0]
      have e2 : hpzW X H (k+1) b' =
          hpzW X H k (fun i => max (a i) (b (i+1))) +
            (X (b (0+1)) - X 0) * H (b (0+1)) := by
        simp only [hpzW]
        rw [Finset.sum_range_succ', hb'0, hb'1 0, a0, max_eq_right (Nat.zero_le _)]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => by rw [hb'1 i, hb'1 (i+1)])
      rw [e1, e2]
      linarith
    have hOa' : hpzO n X H k (fun i => min (a i) (b (i+1))) := by
      refine ⟨hPa', fun e he => ?_⟩
      have h1 := bopt _ hPb'
      have h2 := aopt e he
      linarith
    intro i hi
    have h1 := hamin _ hOa' i hi
    exact le_trans h1 (min_le_right _ _)
  exact fun i hi => ⟨part1 i hi, part2 i hi⟩

private theorem hpz_key (n : ℕ) (X H : ℕ → ℤ) (hX : StrictMono X) (hH : Antitone H)
    (hpos : ∀ i ≤ n, 0 ≤ H i) :
    ∃ f : ℕ → ℕ → ℕ, ∀ k, 0 < k → k ≤ n →
      hpzO n X H k (f k) ∧ (∀ b, hpzO n X H k b → ∀ i ≤ k, f k i ≤ b i) ∧
      (k < n → ∀ i ≤ k, f (k+1) i ≤ f k i ∧ f k i ≤ f (k+1) (i+1)) := by
  classical
  have hXm := hX.monotone
  have h0 := hpos 0 (Nat.zero_le _)
  have hex : ∀ k, ∃ a : ℕ → ℕ, 0 < k → k ≤ n →
      (hpzO n X H k a ∧ ∀ b, hpzO n X H k b → ∀ i ≤ k, a i ≤ b i) := by
    intro k
    by_cases h : 0 < k ∧ k ≤ n
    · obtain ⟨a, ha⟩ := hpz_O_min n X H hXm hH h0 k h.1 h.2
      exact ⟨a, fun _ _ => ha⟩
    · exact ⟨fun _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using hex
  refine ⟨f, fun k hk hkn => ⟨(hf k hk hkn).1, (hf k hk hkn).2, fun hlt => ?_⟩⟩
  exact hpz_interlace n X H hXm hH k (f k) (f (k+1)) (hf k hk hkn).1 (hf k hk hkn).2
    (hf (k+1) (Nat.succ_pos k) hlt).1 (hf (k+1) (Nat.succ_pos k) hlt).2

theorem Conjectures.Goldbach.Hpz84sFront : (by
  classical
  exact
    ∀ (n : ℕ) (X H : ℕ → ℤ), 0 < n → StrictMono X → Antitone H →
      (∀ i ≤ n, 0 ≤ H i) →
      let path := fun (k : ℕ) (a : ℕ → ℕ) =>
        a 0 = 0 ∧ a k = n ∧ ∀ i < k, a i < a (i+1)
      let V := fun (k : ℕ) (a : ℕ → ℕ) =>
        ∑ i ∈ Finset.range k, (X (a (i+1)) - X (a i)) * H (a (i+1))
      let opt := fun (k : ℕ) (a : ℕ → ℕ) => path k a ∧
        ∀ b, path k b → V k b ≤ V k a
      ∃ f : ℕ → ℕ → ℕ, ∀ k, 0 < k → k ≤ n →
        opt k (f k) ∧ (∀ b, opt k b → ∀ i ≤ k, f k i ≤ b i) ∧
        (k < n → ∀ i ≤ k, f (k+1) i ≤ f k i ∧ f k i ≤ f (k+1) (i+1))) := by
  classical
  intro n X H _hn hX hH hpos
  intro path V opt
  exact hpz_key n X H hX hH hpos
