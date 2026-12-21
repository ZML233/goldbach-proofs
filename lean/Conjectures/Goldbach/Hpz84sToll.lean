import Mathlib

private def hpzR (n : ℕ) (X H : ℕ → ℤ) : ℕ → ℕ → ℤ → Prop
  | 0, i, v => i = n ∧ v = 0
  | m+1, i, v => ∃ j, i < j ∧ j ≤ n ∧ ∃ v', hpzR n X H m j v' ∧ v = (X j - X i) * H j + v'

private theorem hpzR_zero (n : ℕ) (X H : ℕ → ℤ) (i : ℕ) (v : ℤ) :
    hpzR n X H 0 i v ↔ (i = n ∧ v = 0) := by
  first | exact Iff.rfl | simp only [hpzR] | rw [hpzR]

private theorem hpzR_succ (n : ℕ) (X H : ℕ → ℤ) (m i : ℕ) (v : ℤ) :
    hpzR n X H (m+1) i v ↔
      ∃ j, i < j ∧ j ≤ n ∧ ∃ v', hpzR n X H m j v' ∧ v = (X j - X i) * H j + v' := by
  first | exact Iff.rfl | simp only [hpzR] | rw [hpzR]

private theorem hpzR_len (n : ℕ) (X H : ℕ → ℤ) :
    ∀ (m i : ℕ) (v : ℤ), hpzR n X H m i v → i + m ≤ n := by
  intro m
  induction m with
  | zero =>
    intro i v h
    rw [hpzR_zero] at h
    have h0 := h.1
    omega
  | succ m ih =>
    intro i v h
    rw [hpzR_succ] at h
    obtain ⟨j, hij, hjn, v', hv', -⟩ := h
    have h0 := ih j v' hv'
    omega

private theorem hpzR_bdd (n : ℕ) (X H : ℕ → ℤ) (hX : StrictMono X) (hH : Antitone H)
    (hH0 : ∀ i ≤ n, 0 ≤ H i) :
    ∀ (m i : ℕ) (v : ℤ), hpzR n X H m i v → v ≤ (X n - X i) * H i := by
  intro m
  induction m with
  | zero =>
    intro i v h
    rw [hpzR_zero] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, h2]
    simp
  | succ m ih =>
    intro i v h
    rw [hpzR_succ] at h
    obtain ⟨j, hij, hjn, v', hv', rfl⟩ := h
    have h1 := ih j v' hv'
    have h2 : H j ≤ H i := hH hij.le
    have h3 : X i < X j := hX hij
    have h4 : X j ≤ X n := hX.monotone hjn
    have h6 : (X n - X i) * H j ≤ (X n - X i) * H i :=
      mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (le_trans h3.le h4))
    nlinarith [h6, h1]

private theorem hpzR_exists (n : ℕ) (X H : ℕ → ℤ) :
    ∀ (m i : ℕ), i + (m+1) ≤ n → ∃ v, hpzR n X H (m+1) i v := by
  intro m
  induction m with
  | zero =>
    intro i hi
    exact ⟨(X n - X i) * H n + 0, (hpzR_succ n X H 0 i _).mpr
      ⟨n, by omega, le_rfl, 0, (hpzR_zero n X H n 0).mpr ⟨rfl, rfl⟩, rfl⟩⟩
  | succ m ih =>
    intro i hi
    obtain ⟨v, hv⟩ := ih (i+1) (by omega)
    exact ⟨(X (i+1) - X i) * H (i+1) + v, (hpzR_succ n X H (m+1) i _).mpr
      ⟨i+1, by omega, by omega, v, hv, rfl⟩⟩

private theorem hpzR_swap (n : ℕ) (X H : ℕ → ℤ) (hX : StrictMono X) (hH : Antitone H) :
    ∀ (m i i' : ℕ) (u v : ℤ), i ≤ i' → hpzR n X H m i u → hpzR n X H (m+1) i' v →
      ∃ u' v', hpzR n X H (m+1) i u' ∧ hpzR n X H m i' v' ∧ u + v ≤ u' + v' := by
  intro m
  induction m with
  | zero =>
    intro i i' u v hii hu hv
    exfalso
    rw [hpzR_zero] at hu
    have h0 := hu.1
    have h1 := hpzR_len n X H (0+1) i' v hv
    omega
  | succ m ih =>
    intro i i' u v hii hu hv
    rw [hpzR_succ] at hu hv
    obtain ⟨j, hij, hjn, u0, hu0, rfl⟩ := hu
    obtain ⟨j', hij', hjn', v0, hv0, rfl⟩ := hv
    rcases Nat.lt_or_ge j j' with hjj | hjj
    · obtain ⟨u0', v0', hu0', hv0', hle⟩ := ih j j' u0 v0 hjj.le hu0 hv0
      refine ⟨(X j - X i) * H j + u0', (X j' - X i') * H j' + v0', ?_, ?_, ?_⟩
      · exact (hpzR_succ n X H _ _ _).mpr ⟨j, hij, hjn, u0', hu0', rfl⟩
      · exact (hpzR_succ n X H _ _ _).mpr ⟨j', hij', hjn', v0', hv0', rfl⟩
      · linarith
    · refine ⟨(X j' - X i) * H j' + v0, (X j - X i') * H j + u0, ?_, ?_, ?_⟩
      · exact (hpzR_succ n X H _ _ _).mpr ⟨j', by omega, hjn', v0, hv0, rfl⟩
      · exact (hpzR_succ n X H _ _ _).mpr ⟨j, by omega, hjn, u0, hu0, rfl⟩
      · have h1 : X i ≤ X i' := hX.monotone hii
        have h2 : H j ≤ H j' := hH hjj
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

private theorem hpzR_refine (n : ℕ) (X H : ℕ → ℤ) (hX : StrictMono X) (hH : Antitone H) :
    ∀ (m i : ℕ) (u : ℤ), hpzR n X H m i u → i + m < n →
      ∃ u', hpzR n X H (m+1) i u' ∧ u ≤ u' := by
  intro m
  induction m with
  | zero =>
    intro i u hu hlt
    exfalso
    rw [hpzR_zero] at hu
    have h0 := hu.1
    omega
  | succ m ih =>
    intro i u hu hlt
    rw [hpzR_succ] at hu
    obtain ⟨j, hij, hjn, u0, hu0, rfl⟩ := hu
    rcases Nat.lt_or_ge (i+1) j with hj | hj
    · refine ⟨(X (i+1) - X i) * H (i+1) + ((X j - X (i+1)) * H j + u0), ?_, ?_⟩
      · exact (hpzR_succ n X H _ _ _).mpr ⟨i+1, by omega, by omega,
          (X j - X (i+1)) * H j + u0,
          (hpzR_succ n X H _ _ _).mpr ⟨j, hj, hjn, u0, hu0, rfl⟩, rfl⟩
      · have h1 : X i ≤ X (i+1) := hX.monotone (Nat.le_succ i)
        have h2 : H j ≤ H (i+1) := hH hj.le
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    · obtain ⟨u0', hu0', hle⟩ := ih j u0 hu0 (by omega)
      exact ⟨(X j - X i) * H j + u0',
        (hpzR_succ n X H _ _ _).mpr ⟨j, hij, hjn, u0', hu0', rfl⟩, by linarith⟩

private theorem hpzR_path (n : ℕ) (X H : ℕ → ℤ) :
    ∀ (m i : ℕ) (v : ℤ), hpzR n X H m i v →
      ∃ a : ℕ → ℕ, a 0 = i ∧ a m = n ∧ (∀ t < m, a t < a (t+1)) ∧
        ∑ t ∈ Finset.range m, (X (a (t+1)) - X (a t)) * H (a (t+1)) = v := by
  intro m
  induction m with
  | zero =>
    intro i v h
    rw [hpzR_zero] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨fun _ => i, rfl, h1, ?_, ?_⟩
    · intro t ht
      omega
    · rw [Finset.sum_range_zero, h2]
  | succ m ih =>
    intro i v h
    rw [hpzR_succ] at h
    obtain ⟨j, hij, hjn, v', hv', rfl⟩ := h
    obtain ⟨a', ha0, ham, hstep, hsum⟩ := ih j v' hv'
    refine ⟨fun t => @Nat.rec (fun _ => ℕ) i (fun s _ => a' s) t, rfl, ham, ?_, ?_⟩
    · intro t ht
      cases t with
      | zero =>
        show i < a' 0
        rw [ha0]
        exact hij
      | succ s =>
        show a' s < a' (s+1)
        exact hstep s (by omega)
    · rw [Finset.sum_range_succ']
      show ∑ t ∈ Finset.range m, (X (a' (t+1)) - X (a' t)) * H (a' (t+1))
        + (X (a' 0) - X i) * H (a' 0) = (X j - X i) * H j + v'
      rw [hsum, ha0]
      ring

private theorem hpz_conc (h : ℕ → ℤ) (hc : ∀ t, h t + h (t+2) ≤ 2 * h (t+1)) :
    ∀ (r m : ℕ), (r : ℤ) * (h (m+r+1) - h (m+r)) ≤ h (m+r) - h m ∧
      h (m+r) - h m ≤ (r : ℤ) * (h (m+1) - h m) := by
  have anti : ∀ (r m : ℕ), h (m+r+1) - h (m+r) ≤ h (m+1) - h m := by
    intro r
    induction r with
    | zero =>
      intro m
      exact le_refl _
    | succ r ih =>
      intro m
      have h1 := ih m
      have h2 := hc (m+r)
      have e1 : m + (r+1) + 1 = m + r + 2 := by omega
      have e2 : m + (r+1) = m + r + 1 := by omega
      rw [e1, e2]
      linarith
  intro r
  induction r with
  | zero =>
    intro m
    simp
  | succ r ih =>
    intro m
    obtain ⟨h1, h2⟩ := ih m
    have h3 := anti r m
    have h4 := hc (m+r)
    have e1 : m + (r+1) + 1 = m + r + 2 := by omega
    have e2 : m + (r+1) = m + r + 1 := by omega
    rw [e1, e2]
    push_cast
    have h5 : h (m+r+2) - h (m+r+1) ≤ h (m+r+1) - h (m+r) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℤ) ≤ (r:ℤ) + 1)
    constructor
    · nlinarith [h6, h1]
    · nlinarith [h2, h3]

theorem Conjectures.Goldbach.Hpz84sToll : (by
  classical
  exact
    ∀ (n : ℕ) (X H : ℕ → ℤ), 0 < n → StrictMono X → Antitone H →
      (∀ i ≤ n, 0 ≤ H i) →
      let path := fun (k : ℕ) (a : ℕ → ℕ) =>
        a 0 = 0 ∧ a k = n ∧ ∀ i < k, a i < a (i+1)
      let V := fun (k : ℕ) (a : ℕ → ℕ) =>
        ∑ i ∈ Finset.range k, (X (a (i+1)) - X (a i)) * H (a (i+1))
      ∀ k, 0 < k → k ≤ n →
        ∃ (a : ℕ → ℕ) (p : ℤ) (F : ℕ → ℤ), path k a ∧ 0 ≤ p ∧ F n = 0 ∧
          (∀ i j, i < j → j ≤ n → (X j - X i)*H j ≤ p + F i - F j) ∧
          V k a = (k : ℤ)*p + F 0) := by
  classical
  intro n X H hn hX hH hH0
  dsimp only
  intro k hk hkn
  obtain ⟨k0, rfl⟩ : ∃ k0, k = k0 + 1 := ⟨k - 1, by omega⟩
  have hf : ∀ m : ℕ, ∃ y : ℤ, 1 ≤ m → m ≤ n →
      (hpzR n X H m 0 y ∧ ∀ v, hpzR n X H m 0 v → v ≤ y) := by
    intro m
    by_cases hm : 1 ≤ m ∧ m ≤ n
    · obtain ⟨hm1, hm2⟩ := hm
      obtain ⟨v0, hv0⟩ := hpzR_exists n X H (m-1) 0 (by omega)
      have e : m - 1 + 1 = m := by omega
      rw [e] at hv0
      obtain ⟨y, hy1, hy2⟩ := Int.exists_greatest_of_bdd (P := fun z => hpzR n X H m 0 z)
        ⟨(X n - X 0) * H 0, fun z hz => hpzR_bdd n X H hX hH hH0 m 0 z hz⟩ ⟨v0, hv0⟩
      exact ⟨y, fun _ _ => ⟨hy1, hy2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hm⟩
  choose f hf using hf
  have hrange : ∀ m v, hpzR n X H m 0 v → 1 ≤ m ∧ m ≤ n := by
    intro m v h
    have h1 := hpzR_len n X H m 0 v h
    refine ⟨?_, by omega⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      rw [hpzR_zero] at h
      have h2 := h.1
      omega
    · exact h0
  have hfmax : ∀ m v, hpzR n X H m 0 v → v ≤ f m := by
    intro m v h
    obtain ⟨h1, h2⟩ := hrange m v h
    exact (hf m h1 h2).2 v h
  have hfmem : ∀ m, 1 ≤ m → m ≤ n → hpzR n X H m 0 (f m) := fun m h1 h2 => (hf m h1 h2).1
  have hstep : ∀ m, 1 ≤ m → m < n → f m ≤ f (m+1) := by
    intro m h1 h2
    obtain ⟨u', hu', hle⟩ :=
      hpzR_refine n X H hX hH m 0 (f m) (hfmem m h1 h2.le) (by omega)
    exact le_trans hle (hfmax (m+1) u' hu')
  have hmono : ∀ d m, 1 ≤ m → m + d = n → f m ≤ f n := by
    intro d
    induction d with
    | zero =>
      intro m h1 h2
      have e : m = n := by omega
      have e' : f m = f n := by rw [e]
      exact e'.le
    | succ d ih =>
      intro m h1 h2
      exact le_trans (hstep m h1 (by omega)) (ih (m+1) (by omega) (by omega))
  have hconc : ∀ t, t + 3 ≤ n → f (t+1) + f (t+3) ≤ 2 * f (t+2) := by
    intro t ht
    have hu := hfmem (t+1) (by omega) (by omega)
    have hv := (hpzR_succ n X H (t+2) 0 (f (t+3))).mp (hfmem (t+3) (by omega) (by omega))
    obtain ⟨j', hj0, hjn, v0, hv0, hveq⟩ := hv
    obtain ⟨u', v', hu', hv', hle⟩ :=
      hpzR_swap n X H hX hH (t+1) 0 j' (f (t+1)) v0 (Nat.zero_le _) hu hv0
    have h1 : u' ≤ f (t+2) := hfmax (t+2) u' hu'
    have h2 : (X j' - X 0) * H j' + v' ≤ f (t+2) :=
      hfmax (t+2) _ ((hpzR_succ n X H (t+1) 0 _).mpr ⟨j', hj0, hjn, v', hv', rfl⟩)
    linarith
  obtain ⟨g, hg1, hg2⟩ : ∃ g : ℕ → ℤ, (∀ t, t + 1 ≤ n → g t = f (t+1)) ∧
      (∀ t, n ≤ t + 1 → g t = f n) := by
    refine ⟨fun t => if t + 1 ≤ n then f (t+1) else f n, ?_, ?_⟩
    · intro t ht
      exact if_pos ht
    · intro t ht
      by_cases h : t + 1 ≤ n
      · have e : t + 1 = n := by omega
        show (if t + 1 ≤ n then f (t+1) else f n) = f n
        rw [if_pos h, e]
      · exact if_neg h
  have hgc : ∀ t, g t + g (t+2) ≤ 2 * g (t+1) := by
    intro t
    rcases Nat.lt_or_ge (t+2) n with h | h
    · rw [hg1 t (by omega), hg1 (t+2) (by omega), hg1 (t+1) (by omega)]
      exact hconc t (by omega)
    · rw [hg2 (t+2) (by omega), hg2 (t+1) (by omega)]
      have h3 : g t ≤ f n := by
        rcases Nat.lt_or_ge t n with h' | h'
        · exact le_trans (le_of_eq (hg1 t (by omega)))
            (hmono (n - (t+1)) (t+1) (by omega) (by omega))
        · exact le_of_eq (hg2 t (by omega))
      linarith
  have hc := hpz_conc g hgc
  obtain ⟨p, hp⟩ : ∃ p : ℤ, p = g (k0+1) - g k0 := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by
    rw [hp]
    rcases Nat.lt_or_ge (k0+1) n with h | h
    · rw [hg1 (k0+1) (by omega), hg1 k0 (by omega)]
      have h3 := hstep (k0+1) (by omega) h
      linarith
    · rw [hg2 (k0+1) (by omega), hg2 k0 (by omega)]
      linarith
  have hkey : ∀ m v, hpzR n X H m 0 v →
      v - (m:ℤ) * p ≤ f (k0+1) - ((k0:ℤ)+1) * p := by
    intro m v h
    obtain ⟨h1, h2⟩ := hrange m v h
    have hv := hfmax m v h
    obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
    have e1 : g m0 = f (m0+1) := hg1 m0 h2
    have e2 : g k0 = f (k0+1) := hg1 k0 hkn
    have hmain : g m0 - g k0 ≤ ((m0:ℤ) - k0) * p := by
      rcases le_total k0 m0 with hle | hle
      · have hr : k0 + (m0 - k0) = m0 := by omega
        have h3 := (hc (m0 - k0) k0).2
        rw [hr, ← hp] at h3
        have hrz : ((m0 - k0 : ℕ) : ℤ) = (m0:ℤ) - k0 := by omega
        rw [hrz] at h3
        exact h3
      · have hr : m0 + (k0 - m0) = k0 := by omega
        have h3 := (hc (k0 - m0) m0).1
        rw [hr, ← hp] at h3
        have hrz : ((k0 - m0 : ℕ) : ℤ) = (k0:ℤ) - m0 := by omega
        rw [hrz] at h3
        nlinarith [h3]
    push_cast
    nlinarith [hmain, hv, e1, e2]
  have hF : ∀ i : ℕ, ∃ y : ℤ, i ≤ n →
      ((∃ m v, hpzR n X H m i v ∧ y = v - (m:ℤ) * p) ∧
        ∀ m v, hpzR n X H m i v → v - (m:ℤ) * p ≤ y) := by
    intro i
    by_cases hi : i ≤ n
    · have hne : ∃ z : ℤ, ∃ m v, hpzR n X H m i v ∧ z = v - (m:ℤ) * p := by
        rcases Nat.lt_or_ge i n with h | h
        · refine ⟨(X n - X i) * H n + 0 - ((1:ℕ):ℤ) * p, 1, (X n - X i) * H n + 0, ?_, rfl⟩
          exact (hpzR_succ n X H 0 i _).mpr
            ⟨n, h, le_rfl, 0, (hpzR_zero n X H n 0).mpr ⟨rfl, rfl⟩, rfl⟩
        · have e : i = n := by omega
          exact ⟨(0:ℤ) - ((0:ℕ):ℤ) * p, 0, 0, (hpzR_zero n X H i 0).mpr ⟨e, rfl⟩, rfl⟩
      have hbd : ∃ b : ℤ, ∀ z : ℤ,
          (∃ m v, hpzR n X H m i v ∧ z = v - (m:ℤ) * p) → z ≤ b := by
        refine ⟨(X n - X i) * H i, ?_⟩
        rintro z ⟨m, v, hv, rfl⟩
        have h1 := hpzR_bdd n X H hX hH hH0 m i v hv
        have h2 : (0:ℤ) ≤ (m:ℤ) * p := mul_nonneg (Nat.cast_nonneg m) hp0
        linarith
      obtain ⟨y, hy1, hy2⟩ := Int.exists_greatest_of_bdd
        (P := fun z => ∃ m v, hpzR n X H m i v ∧ z = v - (m:ℤ) * p) hbd hne
      exact ⟨y, fun _ => ⟨hy1, fun m v hv => hy2 (v - (m:ℤ) * p) ⟨m, v, hv, rfl⟩⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose F hF using hF
  obtain ⟨a, ha0, hak, hastep, hasum⟩ :=
    hpzR_path n X H (k0+1) 0 (f (k0+1)) (hfmem (k0+1) (by omega) hkn)
  refine ⟨a, p, F, ⟨ha0, hak, hastep⟩, hp0, ?_, ?_, ?_⟩
  · obtain ⟨⟨m, v, hv, hy⟩, -⟩ := hF n le_rfl
    have h1 := hpzR_len n X H m n v hv
    have hm0 : m = 0 := by omega
    subst hm0
    rw [hpzR_zero] at hv
    rw [hy, hv.2]
    simp
  · intro i j hij hjn
    obtain ⟨⟨m, v, hv, hy⟩, -⟩ := hF j hjn
    have h1 := (hF i (by omega)).2 (m+1) ((X j - X i) * H j + v)
      ((hpzR_succ n X H m i _).mpr ⟨j, hij, hjn, v, hv, rfl⟩)
    rw [hy]
    push_cast at h1
    nlinarith [h1]
  · rw [hasum]
    obtain ⟨⟨m, v, hv, hy⟩, hmax⟩ := hF 0 (Nat.zero_le n)
    have h1 := hmax (k0+1) (f (k0+1)) (hfmem (k0+1) (by omega) hkn)
    have h2 := hkey m v hv
    rw [hy] at h1 ⊢
    push_cast at h1 ⊢
    nlinarith [h1, h2]
