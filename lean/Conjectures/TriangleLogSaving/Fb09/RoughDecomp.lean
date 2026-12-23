import Conjectures.TriangleLogSaving.Fb09.Defs

namespace Fb09

open scoped Classical

theorem rough_mono {n₁ n₂ x : ℕ} (h : n₁ ≤ n₂) (hr : rough n₂ x) : rough n₁ x := by
  intro p hp hprime hp3
  have hp2 : p ∈ Finset.Icc 2 n₂ := by
    rw [Finset.mem_Icc] at hp ⊢
    exact ⟨hp.1, le_trans hp.2 h⟩
  exact hr p hp2 hprime (le_trans hp3 h)

theorem prime_rough_of_gt {n p : ℕ} (hp : Nat.Prime p) (h3 : n < p ^ 3) : rough n p := by
  intro q _ hq hq3 hdiv
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv
  subst heq
  omega

theorem semiprime_rough_of_gt {n p₁ p₂ : ℕ} (hp₁ : Nat.Prime p₁) (hp₂ : Nat.Prime p₂)
    (hle : p₁ ≤ p₂) (h3 : n < p₁ ^ 3) : rough n (p₁ * p₂) := by
  intro p _ hp hp3 hdiv
  rcases hp.dvd_mul.mp hdiv with h1 | h2
  · have heq : p = p₁ := (Nat.prime_dvd_prime_iff_eq hp hp₁).mp h1
    subst heq
    omega
  · have heq : p = p₂ := (Nat.prime_dvd_prime_iff_eq hp hp₂).mp h2
    subst heq
    have hpow : p₁ ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hle 3
    omega

theorem rough_composite_semiprime {n x : ℕ} (hn : 16 ≤ n) (hx1 : 2 ≤ x) (hx2 : x < n)
    (hr : rough n x) (hnp : ¬ Nat.Prime x) :
    ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ ≤ p₂ ∧ n < p₁ ^ 3 ∧ x = p₁ * p₂ := by
  have _ := hn
  set p₁ := x.minFac
  have hp₁ : Nat.Prime p₁ := Nat.minFac_prime (by omega)
  have hdvd₁ : p₁ ∣ x := Nat.minFac_dvd x
  set p₂ := x / p₁
  have hmul : x = p₁ * p₂ := (Nat.mul_div_cancel' hdvd₁).symm
  have hp₁_le_x : p₁ ≤ x := Nat.le_of_dvd (by omega) hdvd₁
  have hp₁_mem : p₁ ∈ Finset.Icc 2 n :=
    Finset.mem_Icc.mpr ⟨hp₁.two_le, le_trans hp₁_le_x (le_of_lt hx2)⟩
  have hgt : n < p₁ ^ 3 := by
    by_contra hle
    exact hr p₁ hp₁_mem hp₁ (Nat.le_of_not_lt hle) hdvd₁
  have hp₂_ge : 2 ≤ p₂ := by
    by_contra hlt
    have h01 : p₂ = 0 ∨ p₂ = 1 := by
      revert hlt
      generalize p₂ = m
      omega
    rcases h01 with h0 | h1
    · rw [h0, mul_zero] at hmul
      omega
    · rw [h1, mul_one] at hmul
      exact hnp (hmul ▸ hp₁)
  set q := p₂.minFac
  have hq : Nat.Prime q := Nat.minFac_prime (by omega)
  have hqdvd : q ∣ p₂ := Nat.minFac_dvd p₂
  have hqdvd_x : q ∣ x := dvd_trans hqdvd ⟨p₁, by rw [hmul, mul_comm]⟩
  have hp₁_le_q : p₁ ≤ q := Nat.minFac_le_of_dvd hq.two_le hqdvd_x
  have hq_le_p₂ : q ≤ p₂ := Nat.le_of_dvd (by omega) hqdvd
  have hp₁_le_p₂ : p₁ ≤ p₂ := le_trans hp₁_le_q hq_le_p₂
  have hp₂ : Nat.Prime p₂ := by
    by_contra hnp₂
    set r := p₂ / q
    have hmul₂ : p₂ = q * r := (Nat.mul_div_cancel' hqdvd).symm
    have hr_ge : 2 ≤ r := by
      by_contra hlt
      have h01 : r = 0 ∨ r = 1 := by
        revert hlt
        generalize r = m
        omega
      rcases h01 with h0 | h1
      · rw [h0, mul_zero] at hmul₂
        omega
      · rw [h1, mul_one] at hmul₂
        exact hnp₂ (hmul₂ ▸ hq)
    set s := r.minFac
    have hs : Nat.Prime s := Nat.minFac_prime (by omega)
    have hsdvd : s ∣ r := Nat.minFac_dvd r
    have hsdvd_p₂ : s ∣ p₂ := dvd_trans hsdvd ⟨q, by rw [hmul₂, mul_comm]⟩
    have hq_le_s : q ≤ s := Nat.minFac_le_of_dvd hs.two_le hsdvd_p₂
    have hs_le_r : s ≤ r := Nat.le_of_dvd (by omega) hsdvd
    have hp₁_le_r : p₁ ≤ r := le_trans hp₁_le_q (le_trans hq_le_s hs_le_r)
    have hcube : p₁ ^ 3 ≤ x := by
      have h1 : p₁ * p₁ ≤ q * r := Nat.mul_le_mul hp₁_le_q hp₁_le_r
      have h2 : p₁ * (p₁ * p₁) ≤ p₁ * (q * r) := Nat.mul_le_mul_left p₁ h1
      calc p₁ ^ 3 = p₁ * (p₁ * p₁) := by ring
        _ ≤ p₁ * (q * r) := h2
        _ = x := by rw [← hmul₂, ← hmul]
    omega
  exact ⟨p₁, p₂, hp₁, hp₂, hp₁_le_p₂, hgt, hmul⟩

theorem win_reflect_mem {n q : ℕ} (hq : q ∈ win n) :
    n ≤ 4 * (n - q) ∧ 2 * (n - q) < n ∧ q < n := by
  simp only [win, Finset.mem_filter, Finset.mem_range] at hq
  omega

theorem hit_not_prime {n q : ℕ} (hn : 1024 ≤ n) (hq : q ∈ win n) (hh : hit n q) :
    ¬ Nat.Prime (n - q) := by
  rcases win_reflect_mem hq with ⟨h4, _, _⟩
  rcases hh with ⟨p, _, hp, _, hp5, hdvd⟩
  intro hprime
  have heq : p = n - q := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hdvd
  rw [← heq] at h4
  have h1 : n ^ 5 ≤ 1024 * p ^ 5 := by
    calc n ^ 5 ≤ (4 * p) ^ 5 := Nat.pow_le_pow_left h4 5
      _ = 1024 * p ^ 5 := by ring
  have h2 : 1024 * p ^ 5 ≤ 1024 * n ^ 2 := Nat.mul_le_mul_left 1024 hp5
  have h3 : n ^ 5 ≤ 1024 * n ^ 2 := le_trans h1 h2
  have h4' : 1024 * n ^ 2 < n ^ 5 := by
    have hn1 : 1024 < n ^ 3 := by
      calc 1024 < 1024 * 1024 * 1024 := by omega
        _ = 1024 ^ 3 := by ring
        _ ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    have hn0 : 0 < n := by omega
    have hpos : 0 < n ^ 2 := pow_pos hn0 2
    calc 1024 * n ^ 2 < n ^ 3 * n ^ 2 := Nat.mul_lt_mul_of_pos_right hn1 hpos
      _ = n ^ 5 := by ring
  omega

private lemma not_sq_of_hit_bounds {n p : ℕ} (hn : 1024 ≤ n) (hp : Nat.Prime p)
    (h4 : n ≤ 4 * (p * p)) (hp5 : p ^ 5 ≤ n ^ 2) : False := by
  by_cases hne : n = 1024
  · subst hne
    have hge : 16 ≤ p := by
      by_contra hlt
      have h15 : p ≤ 15 := by omega
      have hsq : p * p ≤ 15 * 15 := Nat.mul_le_mul h15 h15
      omega
    have hle : p ≤ 16 := by
      by_contra hgt
      have h17 : 17 ≤ p := by omega
      have hpow : 17 ^ 5 ≤ p ^ 5 := Nat.pow_le_pow_left h17 5
      omega
    have hp16 : p = 16 := by omega
    rw [hp16] at hp
    have h2 : 2 = 16 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp ⟨8, rfl⟩
    omega
  · have h1 : n ^ 5 ≤ 1024 * (p ^ 5) ^ 2 := by
      calc n ^ 5 ≤ (4 * (p * p)) ^ 5 := Nat.pow_le_pow_left h4 5
        _ = 1024 * (p ^ 5) ^ 2 := by ring
    have h2 : 1024 * (p ^ 5) ^ 2 ≤ 1024 * (n ^ 2) ^ 2 :=
      Nat.mul_le_mul_left 1024 (Nat.pow_le_pow_left hp5 2)
    have h3 : n ^ 5 ≤ 1024 * n ^ 4 := by
      calc n ^ 5 ≤ 1024 * (n ^ 2) ^ 2 := le_trans h1 h2
        _ = 1024 * n ^ 4 := by ring
    have h4' : 1024 * n ^ 4 < n ^ 5 := by
      have hn0 : 0 < n := by omega
      have hpos : 0 < n ^ 4 := pow_pos hn0 4
      calc 1024 * n ^ 4 < n * n ^ 4 := Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ = n ^ 5 := by ring
    omega

theorem hit_iff_semiprime_bound {n q : ℕ} (hn : 1024 ≤ n) (hq : q ∈ win n)
    (hr : rough n (n - q)) :
    hit n q ↔
      ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧
        n < p₁ ^ 3 ∧ p₁ ^ 5 ≤ n ^ 2 ∧ n - q = p₁ * p₂ := by
  have hmem := win_reflect_mem hq
  constructor
  · intro hh
    have hnp : ¬ Nat.Prime (n - q) := hit_not_prime hn hq hh
    have hx1 : 2 ≤ n - q := by omega
    have hx2 : n - q < n := by omega
    obtain ⟨p₁, p₂, hp₁, hp₂, hle, h3, hmul⟩ :=
      rough_composite_semiprime (by omega) hx1 hx2 hr hnp
    rcases hh with ⟨p, _, hp, _, hp5, hdvd⟩
    rw [hmul] at hdvd
    have hp₁5 : p₁ ^ 5 ≤ n ^ 2 := by
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · have heq : p = p₁ := (Nat.prime_dvd_prime_iff_eq hp hp₁).mp h1
        rwa [← heq]
      · have heq : p = p₂ := (Nat.prime_dvd_prime_iff_eq hp hp₂).mp h2
        rw [heq] at hp5
        exact le_trans (Nat.pow_le_pow_left hle 5) hp5
    have hlt : p₁ < p₂ := by
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        rw [← heq] at hmul
        exact not_sq_of_hit_bounds hn hp₁ (hmul ▸ hmem.1) hp₁5
    exact ⟨p₁, p₂, hp₁, hp₂, hlt, h3, hp₁5, hmul⟩
  · rintro ⟨p₁, p₂, hp₁, hp₂, _, h3, hp₁5, hmul⟩
    have hp₁_le : p₁ ≤ n := by
      have hp₂_pos : 1 ≤ p₂ := hp₂.one_le
      have h1 : p₁ ≤ p₁ * p₂ := Nat.le_mul_of_pos_right p₁ hp₂_pos
      omega
    exact ⟨p₁, Finset.mem_Icc.mpr ⟨hp₁.two_le, hp₁_le⟩, hp₁, h3, hp₁5, ⟨p₂, hmul⟩⟩

private lemma prime_mul_eq_prime_mul {a b c d : ℕ}
    (ha : Nat.Prime a) (hb : Nat.Prime b) (hc : Nat.Prime c) (hd : Nat.Prime d)
    (hab : a ≤ b) (hcd : c ≤ d) (heq : a * b = c * d) :
    a = c ∧ b = d := by
  have _ := hb
  have hdvd : a ∣ c * d := ⟨b, heq.symm⟩
  rcases ha.dvd_mul.mp hdvd with h1 | h2
  · have hac : a = c := (Nat.prime_dvd_prime_iff_eq ha hc).mp h1
    subst hac
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha.pos heq⟩
  · have had : a = d := (Nat.prime_dvd_prime_iff_eq ha hd).mp h2
    subst had
    have hbc : b = c := Nat.eq_of_mul_eq_mul_left ha.pos (heq.trans (mul_comm c a))
    omega

theorem high_semiprime_iff {n q : ℕ} (hn : 1024 ≤ n) (hq : q ∈ win n)
    (hr : rough n (n - q)) :
    (¬ Nat.Prime (n - q) ∧ ¬ hit n q) ↔
      (∃ p : ℕ, Nat.Prime p ∧ n - q = p * p) ∨
        (∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ < p₂ ∧ n ^ 2 < p₁ ^ 5 ∧ n - q = p₁ * p₂) := by
  have hmem := win_reflect_mem hq
  constructor
  · rintro ⟨hnp, hnhit⟩
    have hx1 : 2 ≤ n - q := by omega
    have hx2 : n - q < n := by omega
    obtain ⟨p₁, p₂, hp₁, hp₂, hle, h3, hmul⟩ :=
      rough_composite_semiprime (by omega) hx1 hx2 hr hnp
    rcases lt_or_eq_of_le hle with hlt | heq
    · right
      have h5 : n ^ 2 < p₁ ^ 5 := by
        by_contra hle5
        have hh : hit n q := (hit_iff_semiprime_bound hn hq hr).mpr
          ⟨p₁, p₂, hp₁, hp₂, hlt, h3, Nat.le_of_not_lt hle5, hmul⟩
        exact hnhit hh
      exact ⟨p₁, p₂, hp₁, hp₂, hlt, h5, hmul⟩
    · left
      rw [← heq] at hmul
      exact ⟨p₁, hp₁, hmul⟩
  · intro hdisj
    rcases hdisj with ⟨p, hp, hmul⟩ | ⟨p₁, p₂, hp₁, hp₂, hlt, h5, hmul⟩
    · constructor
      · intro hprime
        rw [hmul] at hprime
        rcases Nat.prime_mul_iff.mp hprime with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact hp.ne_one h1
        · exact hp.ne_one h1
      · intro hh
        obtain ⟨q₁, q₂, hq₁, hq₂, hqlt, _, _, hqmul⟩ :=
          (hit_iff_semiprime_bound hn hq hr).mp hh
        have heq := prime_mul_eq_prime_mul hp hp hq₁ hq₂ le_rfl (le_of_lt hqlt)
          (hmul.symm.trans hqmul)
        omega
    · constructor
      · intro hprime
        rw [hmul] at hprime
        rcases Nat.prime_mul_iff.mp hprime with ⟨_, h1⟩ | ⟨_, h1⟩
        · exact hp₂.ne_one h1
        · exact hp₁.ne_one h1
      · intro hh
        obtain ⟨q₁, q₂, hq₁, hq₂, hqlt, _, hq5, hqmul⟩ :=
          (hit_iff_semiprime_bound hn hq hr).mp hh
        have heq := prime_mul_eq_prime_mul hp₁ hp₂ hq₁ hq₂ (le_of_lt hlt) (le_of_lt hqlt)
          (hmul.symm.trans hqmul)
        rw [heq.1] at h5
        omega

theorem card_prime_squares_le (n : ℕ) :
    ((Finset.range n).filter fun x => ∃ p : ℕ, Nat.Prime p ∧ x = p * p).card ≤
      Nat.sqrt n + 1 := by
  have hsub :
      ((Finset.range n).filter fun x => ∃ p : ℕ, Nat.Prime p ∧ x = p * p) ⊆
        (Finset.range (Nat.sqrt n + 1)).image (fun p => p * p) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    rcases hx with ⟨hxn, p, _, rfl⟩
    refine Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr ?_, rfl⟩
    have hle : p ≤ Nat.sqrt n := Nat.le_sqrt.mpr (le_of_lt hxn)
    omega
  calc ((Finset.range n).filter fun x => ∃ p : ℕ, Nat.Prime p ∧ x = p * p).card
      ≤ ((Finset.range (Nat.sqrt n + 1)).image (fun p => p * p)).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.sqrt n + 1)).card := Finset.card_image_le
    _ = Nat.sqrt n + 1 := Finset.card_range _

private lemma mod_sub_iff {n q m a : ℕ} (hq : q ≤ n) (hm : 0 < m) (ha : a < m) :
    q % m = a ↔ (n - q) % m = (n + m - a) % m := by
  have hqn : q + (n - q) = n := Nat.add_sub_of_le hq
  have hq_div : m * (q / m) + q % m = q := Nat.div_add_mod q m
  have hx_div : m * ((n - q) / m) + (n - q) % m = n - q := Nat.div_add_mod (n - q) m
  have hr_div : m * ((n + m - a) / m) + (n + m - a) % m = n + m - a :=
    Nat.div_add_mod (n + m - a) m
  have hq_lt : q % m < m := Nat.mod_lt q hm
  have hx_lt : (n - q) % m < m := Nat.mod_lt (n - q) hm
  constructor
  · intro hqa
    have hsum : n + m = (m * (q / m + (n - q) / m + 1) + (n - q) % m) + a := by
      calc n + m = q + (n - q) + m := by rw [hqn]
        _ = (m * (q / m) + q % m) + (m * ((n - q) / m) + (n - q) % m) + m := by
          rw [hq_div, hx_div]
        _ = (m * (q / m + (n - q) / m + 1) + (n - q) % m) + a := by
          rw [hqa]
          ring
    have heq : n + m - a = m * (q / m + (n - q) / m + 1) + (n - q) % m :=
      Nat.sub_eq_of_eq_add hsum
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hx_lt]
  · intro hxr
    have ha_le : a ≤ n + m := by omega
    have hmid :
        m * ((n + m - a) / m) + a + (n - q) % m =
          m * (q / m + (n - q) / m + 1) + q % m + (n - q) % m := by
      have hlhs : m * ((n + m - a) / m) + a + (n - q) % m = n + m := by
        calc m * ((n + m - a) / m) + a + (n - q) % m
            = m * ((n + m - a) / m) + (n + m - a) % m + a := by
              rw [hxr]
              ring
          _ = (n + m - a) + a := by rw [hr_div]
          _ = n + m := Nat.sub_add_cancel ha_le
      have hrhs : m * (q / m + (n - q) / m + 1) + q % m + (n - q) % m = n + m := by
        calc m * (q / m + (n - q) / m + 1) + q % m + (n - q) % m
            = (m * (q / m) + q % m) + (m * ((n - q) / m) + (n - q) % m) + m := by ring
          _ = q + (n - q) + m := by rw [hq_div, hx_div]
          _ = n + m := by rw [hqn]
      exact hlhs.trans hrhs.symm
    have hcancel : m * ((n + m - a) / m) + a = m * (q / m + (n - q) / m + 1) + q % m :=
      Nat.add_right_cancel hmid
    have hmod := congrArg (fun t => t % m) hcancel
    simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hq_lt] using hmod.symm

theorem mem_win_iff_sub_mem_Ico {n q : ℕ} :
    q ∈ win n ↔ q ≤ n ∧ n - q ∈ Finset.Ico ((n + 3) / 4) ((n + 1) / 2) := by
  simp only [win, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem win_bij_pred (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((win n).filter fun q => P (n - q)).card =
      ((Finset.Ico ((n + 3) / 4) ((n + 1) / 2)).filter P).card := by
  refine Finset.card_bij (fun q _ => n - q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    exact ⟨(mem_win_iff_sub_mem_Ico.mp hq.1).2, hq.2⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 := (win_reflect_mem (Finset.mem_filter.mp hq₁).1).2.2
    have h2 := (win_reflect_mem (Finset.mem_filter.mp hq₂).1).2.2
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    refine ⟨n - x, ?_, by omega⟩
    have hsub : n - (n - x) = x := by omega
    simp only [Finset.mem_filter]
    refine ⟨mem_win_iff_sub_mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
    · rw [hsub, Finset.mem_Ico]
      exact hx.1
    · rw [hsub]
      exact hx.2

theorem win_bij_x_pred (n m a : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hm : 0 < m) (ha : a < m) (hmn : m ≤ n) :
    ((win n).filter fun q => q % m = a ∧ P (n - q)).card =
      ((Finset.Ico ((n + 3) / 4) ((n + 1) / 2)).filter fun x =>
        x % m = (n + m - a) % m ∧ P x).card := by
  have _ := hmn
  refine Finset.card_bij (fun q _ => n - q) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter] at hq ⊢
    have hmem := mem_win_iff_sub_mem_Ico.mp hq.1
    exact ⟨hmem.2, (mod_sub_iff hmem.1 hm ha).mp hq.2.1, hq.2.2⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    have h1 := (win_reflect_mem (Finset.mem_filter.mp hq₁).1).2.2
    have h2 := (win_reflect_mem (Finset.mem_filter.mp hq₂).1).2.2
    omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Ico] at hx
    refine ⟨n - x, ?_, by omega⟩
    have hsub : n - (n - x) = x := by omega
    simp only [Finset.mem_filter]
    refine ⟨mem_win_iff_sub_mem_Ico.mpr ⟨by omega, ?_⟩, ?_, ?_⟩
    · rw [hsub, Finset.mem_Ico]
      exact hx.1
    · rw [mod_sub_iff (Nat.sub_le n x) hm ha, hsub]
      exact hx.2.1
    · rw [hsub]
      exact hx.2.2

theorem win_bij_x (n : ℕ) (m a : ℕ) (hm : 0 < m) (ha : a < m) (hmn : m ≤ n) :
    ((win n).filter fun q => q % m = a).card =
      ((Finset.Ico ((n + 3) / 4) ((n + 1) / 2)).filter fun x =>
        x % m = (n + m - a) % m).card := by
  have h := win_bij_x_pred n m a (fun _ => True) hm ha hmn
  have h1 :
      ((win n).filter fun q => q % m = a) =
        ((win n).filter fun q => q % m = a ∧ True) := by
    ext q
    simp only [Finset.mem_filter, and_true]
  have h2 :
      ((Finset.Ico ((n + 3) / 4) ((n + 1) / 2)).filter fun x => x % m = (n + m - a) % m) =
        ((Finset.Ico ((n + 3) / 4) ((n + 1) / 2)).filter fun x =>
          x % m = (n + m - a) % m ∧ True) := by
    ext x
    simp only [Finset.mem_filter, and_true]
  rw [h1, h2]
  exact h

theorem win_bij_x_pred_even {n : ℕ} (hn : Even n) (m a : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hm : 0 < m) (ha : a < m) (hmn : m ≤ n) :
    ((win n).filter fun q => q % m = a ∧ P (n - q)).card =
      ((Finset.Ico ((n + 3) / 4) (n / 2)).filter fun x =>
        x % m = (n + m - a) % m ∧ P x).card := by
  rcases hn with ⟨t, ht⟩
  have hhalf : (n + 1) / 2 = n / 2 := by omega
  rw [← hhalf]
  exact win_bij_x_pred n m a P hm ha hmn

theorem win_bij_x_even {n : ℕ} (hn : Even n) (m a : ℕ)
    (hm : 0 < m) (ha : a < m) (hmn : m ≤ n) :
    ((win n).filter fun q => q % m = a).card =
      ((Finset.Ico ((n + 3) / 4) (n / 2)).filter fun x =>
        x % m = (n + m - a) % m).card := by
  rcases hn with ⟨t, ht⟩
  have hhalf : (n + 1) / 2 = n / 2 := by omega
  rw [← hhalf]
  exact win_bij_x n m a hm ha hmn

theorem win_eq_Ioc (n : ℕ) : win n = Finset.Ioc (n / 2) (3 * n / 4) := by
  ext q
  simp only [win, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  omega

theorem win_symmDiff_card_le (X h : ℕ) :
    ((win (X + 2 * h) \ win X).card + (win X \ win (X + 2 * h)).card) ≤ 4 * h + 4 := by
  have hsub1 : win (X + 2 * h) \ win X ⊆ Finset.Ioc (3 * X / 4) (3 * (X + 2 * h) / 4) := by
    intro q hq
    rw [Finset.mem_sdiff, win_eq_Ioc, win_eq_Ioc, Finset.mem_Ioc, Finset.mem_Ioc] at hq
    rw [Finset.mem_Ioc]
    omega
  have hsub2 : win X \ win (X + 2 * h) ⊆ Finset.Ioc (X / 2) ((X + 2 * h) / 2) := by
    intro q hq
    rw [Finset.mem_sdiff, win_eq_Ioc, win_eq_Ioc, Finset.mem_Ioc, Finset.mem_Ioc] at hq
    rw [Finset.mem_Ioc]
    omega
  have hc1 : (win (X + 2 * h) \ win X).card ≤ 3 * (X + 2 * h) / 4 - 3 * X / 4 := by
    calc (win (X + 2 * h) \ win X).card
        ≤ (Finset.Ioc (3 * X / 4) (3 * (X + 2 * h) / 4)).card := Finset.card_le_card hsub1
      _ = 3 * (X + 2 * h) / 4 - 3 * X / 4 := Nat.card_Ioc _ _
  have hc2 : (win X \ win (X + 2 * h)).card ≤ (X + 2 * h) / 2 - X / 2 := by
    calc (win X \ win (X + 2 * h)).card
        ≤ (Finset.Ioc (X / 2) ((X + 2 * h) / 2)).card := Finset.card_le_card hsub2
      _ = (X + 2 * h) / 2 - X / 2 := Nat.card_Ioc _ _
  omega

theorem win_subset_J_odd {k h : ℕ} (hk : 11 ≤ k) (hh : h ≤ H k) (q : ℕ)
    (hq : q ∈ win (center k h)) (hodd : Odd q) : q ∈ J k := by
  have _ := hk
  unfold win center at hq
  rw [Finset.mem_filter, Finset.mem_range] at hq
  unfold J lo hi
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, hodd, ?_, ?_⟩
  · have h1 : (X k : ℝ) < 2 * (q : ℝ) := by
      exact_mod_cast (show X k < 2 * q by omega)
    linarith only [h1]
  · have h2 : (4 * q : ℕ) ≤ 3 * (X k + 2 * H k) := by omega
    have h2r : 4 * (q : ℝ) ≤ 3 * ((X k : ℝ) + 2 * (H k : ℝ)) := by
      exact_mod_cast h2
    linarith only [h2r]

theorem keep_prime_disjoint_hits {n : ℕ} {S : Finset ℕ} (hn : 1024 ≤ n) (hS : S ⊆ win n) :
    Disjoint ((keep n S).filter fun q => Nat.Prime (n - q)) (hits n S) := by
  rw [Finset.disjoint_left]
  intro q hqp hqh
  have hp : Nat.Prime (n - q) := (Finset.mem_filter.mp hqp).2
  have hh : hit n q := (Finset.mem_filter.mp hqh).2
  have hqS : q ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hqp).1).1
  exact hit_not_prime hn (hS hqS) hh hp

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun a => ¬ p a).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  · rw [Finset.disjoint_left]
    intro a h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2

theorem card_keep_decomp {n : ℕ} {S : Finset ℕ} (hn : 1024 ≤ n) (hS : S ⊆ win n) :
    (keep n S).card =
      ((keep n S).filter fun q => Nat.Prime (n - q)).card +
        (hits n S).card +
        ((keep n S).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q).card := by
  have h1 : (keep n S).card =
      ((keep n S).filter fun q => Nat.Prime (n - q)).card +
        ((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card :=
    (card_filter_add_not (keep n S) (fun q => Nat.Prime (n - q))).symm
  have h2 : ((keep n S).filter fun q => ¬ Nat.Prime (n - q)).card =
      (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).filter (hit n)).card +
        (((keep n S).filter fun q => ¬ Nat.Prime (n - q)).filter fun q => ¬ hit n q).card :=
    (card_filter_add_not ((keep n S).filter fun q => ¬ Nat.Prime (n - q)) (hit n)).symm
  have hhits : ((keep n S).filter fun q => ¬ Nat.Prime (n - q)).filter (hit n) = hits n S := by
    ext q
    simp only [hits, keep, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨hqS, hr⟩, _⟩, hh⟩
      exact ⟨⟨hqS, hr⟩, hh⟩
    · rintro ⟨⟨hqS, hr⟩, hh⟩
      exact ⟨⟨⟨hqS, hr⟩, hit_not_prime hn (hS hqS) hh⟩, hh⟩
  have hcomp :
      ((keep n S).filter fun q => ¬ Nat.Prime (n - q)).filter (fun q => ¬ hit n q) =
        (keep n S).filter fun q => ¬ Nat.Prime (n - q) ∧ ¬ hit n q := by
    ext q
    simp only [Finset.mem_filter, and_assoc]
  rw [hhits, hcomp] at h2
  omega

end Fb09
