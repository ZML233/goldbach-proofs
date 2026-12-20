import Mathlib

theorem Conjectures.Goldbach.Hpz72vSpine : ((by
  classical
  exact
    ∀ (q r : ℕ), 0 < q → q < r →
      let d := Nat.gcd q r
      let n := q / d
      ∀ c < d, ∃ f : ℕ → ℕ,
        Set.InjOn f (Set.Iio n) ∧
        (Finset.range n).image f = (Finset.range q).filter (fun a => a % d = c) ∧
        f 0 = (r-d+c) % q ∧ f (n-1) = q-d+c ∧
        (Finset.range (n-1)).image f = (Finset.range (q-d)).filter (fun a => a % d = c) ∧
        ∀ j < n-1, f (j+1) = (f j + r) % q)) := by
  intro q r hq hqr
  dsimp only
  intro c hc
  set d := Nat.gcd q r with hd_def
  set n := q / d with hn_def
  have hdq : d ∣ q := by rw [hd_def]; exact Nat.gcd_dvd_left q r
  have hdr : d ∣ r := by rw [hd_def]; exact Nat.gcd_dvd_right q r
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdq hq
  have hqnd : n * d = q := by rw [hn_def]; exact Nat.div_mul_cancel hdq
  have hdleq : d ≤ q := Nat.le_of_dvd hq hdq
  have hdler : d ≤ r := Nat.le_of_dvd (by omega) hdr
  have hnpos : 0 < n := by
    rw [hn_def]
    exact Nat.div_pos hdleq hd
  set m := r / d with hm_def
  have hmd : m * d = r := by rw [hm_def]; exact Nat.div_mul_cancel hdr
  have hm1 : 1 ≤ m := by
    have h1 : 1 * d ≤ m * d := by rw [hmd, one_mul]; exact hdler
    exact Nat.le_of_mul_le_mul_right h1 hd
  have hcop : Nat.Coprime n m := by
    have hd' : 0 < Nat.gcd q r := by rwa [← hd_def]
    rw [hn_def, hm_def, hd_def]
    exact Nat.coprime_div_gcd_div_gcd hd'
  let a : ℕ := r - d + c
  let f : ℕ → ℕ := fun j => (a + j * r) % q
  have harith : ∀ j, a + j * r = c + (m - 1 + j * m) * d := by
    intro j
    have hsub : m * d - d = (m - 1) * d := by rw [Nat.sub_mul, one_mul]
    show r - d + c + j * r = c + (m - 1 + j * m) * d
    rw [show r = m * d from hmd.symm, hsub]
    ring
  have hfd : ∀ j, f j % d = c := by
    intro j
    show ((a + j * r) % q) % d = c
    rw [Nat.mod_mod_of_dvd _ hdq, harith j, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hc
  have h0 : f 0 = (r - d + c) % q := by
    show (a + 0 * r) % q = (r - d + c) % q
    simp [a]
  have hE : f (n - 1) = q - d + c := by
    show (a + (n - 1) * r) % q = q - d + c
    have hnr : n * r = q * m := by rw [← hmd, ← hqnd]; ring
    have hrle : r ≤ q * m := by
      rw [← hnr]
      simpa using Nat.mul_le_mul_right r hnpos
    have hqle : q ≤ q * m := by
      calc q = q * 1 := (Nat.mul_one q).symm
        _ ≤ q * m := Nat.mul_le_mul_left q hm1
    have hsub : (n - 1) * r = n * r - r := by rw [Nat.sub_mul, one_mul]
    have heq : a + (n - 1) * r = q * (m - 1) + (q - d + c) := by
      show r - d + c + (n - 1) * r = q * (m - 1) + (q - d + c)
      rw [hsub, hnr, Nat.mul_sub, Nat.mul_one]
      omega
    rw [heq, show q * (m - 1) + (q - d + c) = (q - d + c) + (m - 1) * q by ring,
      Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by omega)
  have hinj : Set.InjOn f (Set.Iio n) := by
    have key : ∀ x y : ℕ, x < n → y < n → x ≤ y → f x = f y → x = y := by
      intro x y hx hy hxy hfeq
      have hk_lt : y - x < n := by omega
      have hyx : y = x + (y - x) := by omega
      have hX : (a + x * r + (y - x) * r) % q = (a + x * r) % q := by
        have hlin : a + x * r + (y - x) * r = a + y * r := by
          have h1 : x * r + (y - x) * r = y * r := by
            rw [← Nat.add_mul]
            congr 1
            omega
          rw [Nat.add_assoc, h1]
        rw [hlin]
        exact hfeq.symm
      have hdiv : q ∣ (y - x) * r := by
        have h2 : ((a + x * r) % q + ((y - x) * r) % q) % q = (a + x * r) % q := by
          rw [← Nat.add_mod]
          exact hX
        have hdm := Nat.div_add_mod ((a + x * r) % q + ((y - x) * r) % q) q
        rw [h2] at hdm
        have ht : (a + x * r) % q < q := Nat.mod_lt _ hq
        have hs : ((y - x) * r) % q < q := Nat.mod_lt _ hq
        have hqmul : q * (((a + x * r) % q + ((y - x) * r) % q) / q)
            = ((y - x) * r) % q := by omega
        have hquot : ((a + x * r) % q + ((y - x) * r) % q) / q = 0 := by
          by_contra hne
          have hpos : 0 < ((a + x * r) % q + ((y - x) * r) % q) / q :=
            Nat.pos_of_ne_zero hne
          have hge : q ≤ q * (((a + x * r) % q + ((y - x) * r) % q) / q) := by
            calc q = q * 1 := (Nat.mul_one q).symm
              _ ≤ q * (((a + x * r) % q + ((y - x) * r) % q) / q) :=
                Nat.mul_le_mul_left q hpos
          omega
        rw [hquot, Nat.mul_zero] at hqmul
        exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      have hdvd : n ∣ (y - x) * m := by
        have h2 : n * d ∣ (y - x) * (m * d) := by
          rwa [hqnd, hmd]
        have h3 : n * d ∣ (y - x) * m * d := by
          rwa [← mul_assoc] at h2
        exact (Nat.mul_dvd_mul_iff_right hd).mp h3
      have hdvd2 : n ∣ y - x := Nat.Coprime.dvd_of_dvd_mul_right hcop hdvd
      have hzero : y - x = 0 := by
        by_contra hne
        have hpos : 0 < y - x := Nat.pos_of_ne_zero hne
        have := Nat.le_of_dvd hpos hdvd2
        omega
      omega
    intro j1 hj1 j2 hj2 hfeq
    rw [Set.mem_Iio] at hj1 hj2
    by_cases hle : j1 ≤ j2
    · exact key j1 j2 hj1 hj2 hle hfeq
    · exact (key j2 j1 hj2 hj1 (by omega) hfeq.symm).symm
  have hsubset : (Finset.range n).image f ⊆ (Finset.range q).filter (fun x => x % d = c) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), hfd j⟩
  have hS : (Finset.range q).filter (fun x => x % d = c)
      = (Finset.range n).image (fun k => c + k * d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxq, hxd⟩
      refine ⟨x / d, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hd, hqnd]
        exact hxq
      · have h := Nat.div_add_mod x d
        rw [hxd] at h
        rw [mul_comm (x / d) d]
        omega
    · rintro ⟨k, hk, rfl⟩
      constructor
      · calc c + k * d < d + k * d := by omega
          _ = (k + 1) * d := by ring
          _ ≤ n * d := Nat.mul_le_mul_right d (by omega)
          _ = q := hqnd
      · rw [Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hc
  have hScard : ((Finset.range q).filter (fun x => x % d = c)).card = n := by
    rw [hS, Finset.card_image_of_injective]
    · simp
    · intro k1 k2 hk
      have hk' : k1 * d = k2 * d := Nat.add_left_cancel hk
      exact Nat.mul_right_cancel hd hk'
  have himgcard : ((Finset.range n).image f).card = n := by
    rw [Finset.card_image_of_injOn]
    · simp
    · simpa [Finset.coe_range] using hinj
  have hC : (Finset.range n).image f = (Finset.range q).filter (fun x => x % d = c) := by
    refine Finset.eq_of_subset_of_card_le hsubset ?_
    rw [hScard, himgcard]
  have hqmd : q - d = (n - 1) * d := by
    have h := Nat.sub_mul n 1 d
    rw [one_mul] at h
    rw [← hqnd]
    exact h.symm
  have hS' : (Finset.range (q - d)).filter (fun x => x % d = c)
      = (Finset.range (n - 1)).image (fun k => c + k * d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hxq, hxd⟩
      refine ⟨x / d, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul hd, ← hqmd]
        exact hxq
      · have h := Nat.div_add_mod x d
        rw [hxd] at h
        rw [mul_comm (x / d) d]
        omega
    · rintro ⟨k, hk, rfl⟩
      constructor
      · rw [hqmd]
        calc c + k * d < d + k * d := by omega
          _ = (k + 1) * d := by ring
          _ ≤ (n - 1) * d := Nat.mul_le_mul_right d (by omega)
      · rw [Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hc
  have hS'card : ((Finset.range (q - d)).filter (fun x => x % d = c)).card = n - 1 := by
    rw [hS', Finset.card_image_of_injective]
    · simp
    · intro k1 k2 hk
      have hk' : k1 * d = k2 * d := Nat.add_left_cancel hk
      exact Nat.mul_right_cancel hd hk'
  have hsubset' : (Finset.range (n - 1)).image f ⊆
      (Finset.range (q - d)).filter (fun x => x % d = c) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨j, hj, rfl⟩ := hy
    rw [Finset.mem_range] at hj
    have hjn : j < n := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hfd j⟩
    have hmem : f j ∈ (Finset.range q).filter (fun x => x % d = c) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq), hfd j⟩
    rw [hS, Finset.mem_image] at hmem
    obtain ⟨k, hk, hkf⟩ := hmem
    rw [Finset.mem_range] at hk
    have hkj : k ≠ n - 1 := by
      intro hkeq
      have hval : f j = q - d + c := by
        rw [← hkf, hkeq, ← hqmd]
        omega
      have hfeq : f j = f (n - 1) := by rw [hval, hE]
      have hm1mem : (n - 1) ∈ Set.Iio n := by rw [Set.mem_Iio]; omega
      have hjmem : j ∈ Set.Iio n := by rw [Set.mem_Iio]; exact hjn
      have := hinj hjmem hm1mem hfeq
      omega
    have hklt : k < n - 1 := by omega
    have hval : f j = c + k * d := hkf.symm
    rw [hval, hqmd]
    calc c + k * d < d + k * d := by omega
      _ = (k + 1) * d := by ring
      _ ≤ (n - 1) * d := Nat.mul_le_mul_right d (by omega)
  have himgcard' : ((Finset.range (n - 1)).image f).card = n - 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · exact hinj.mono (by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_range] at hx
        rw [Set.mem_Iio]
        omega)
  have hF : (Finset.range (n - 1)).image f =
      (Finset.range (q - d)).filter (fun x => x % d = c) := by
    refine Finset.eq_of_subset_of_card_le hsubset' ?_
    rw [hS'card, himgcard']
  have hG : ∀ j < n - 1, f (j + 1) = (f j + r) % q := by
    intro j hj
    have hlt : f j < q := Nat.mod_lt _ hq
    calc f (j + 1) = (a + (j + 1) * r) % q := rfl
      _ = ((a + j * r) + r) % q := by
        rw [show a + (j + 1) * r = (a + j * r) + r by ring]
      _ = ((a + j * r) % q + r % q) % q := Nat.add_mod _ _ _
      _ = (f j + r % q) % q := rfl
      _ = (f j + r) % q := by
        rw [Nat.add_mod (f j) r q, Nat.mod_eq_of_lt hlt]
  exact ⟨f, hinj, hC, h0, hE, hF, hG⟩
