import Mathlib.Algebra.Group.Even
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
private lemma isSquare_of_coprime_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a.Coprime b) (h : IsSquare (a * b)) :
    IsSquare a ∧ IsSquare b := by
  have hEven : ∀ p, Nat.Prime p → Even ((a * b).factorization p) :=
    Nat.isSquare_iff_even_factorization.mp h
  have hfac : ∀ p, Nat.Prime p → Even (a.factorization p) ∧ Even (b.factorization p) := by
    intro p hp
    have hsum := hEven p hp
    rw [Nat.factorization_mul ha hb] at hsum
    rw [Finsupp.add_apply] at hsum
    by_cases hpa : p ∣ a
    · have hpb : ¬ p ∣ b := by
        intro hpb
        have hpgcd : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
        rw [Nat.coprime_iff_gcd_eq_one.mp hab] at hpgcd
        exact hp.not_dvd_one hpgcd
      have hbf : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb
      rw [hbf, add_zero] at hsum
      exact ⟨hsum, by rw [hbf]; exact Even.zero⟩
    · have haf : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
      rw [haf, zero_add] at hsum
      exact ⟨by rw [haf]; exact Even.zero, hsum⟩
  constructor
  · apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    exact (hfac p hp).1
  · apply Nat.isSquare_iff_even_factorization.mpr
    intro p hp
    exact (hfac p hp).2

private lemma half_diff_sum {a b : ℕ} (ha : 0 < a) (hlt : a < b) (hpar : a % 2 = b % 2) :
    let s1 := (b - a) / 2
    let s2 := (b + a) / 2
    b = s2 + s1 ∧ a = s2 - s1 ∧ 0 < s1 ∧ s1 < s2 := by
  have hdiff : (b - a) % 2 = 0 := by
    have h := Nat.add_mod a (b - a) 2
    rw [Nat.add_sub_of_le (le_of_lt hlt)] at h
    omega
  have hsum : (b + a) % 2 = 0 := by
    have h := Nat.add_mod b a 2
    omega
  have h1 : 2 * ((b - a) / 2) = b - a := by
    have h := Nat.mod_add_div (b - a) 2
    rw [hdiff, zero_add] at h
    exact h
  have h2 : 2 * ((b + a) / 2) = b + a := by
    have h := Nat.mod_add_div (b + a) 2
    rw [hsum, zero_add] at h
    exact h
  have hb : b = (b - a) / 2 + (b + a) / 2 := by
    have h : 2 * b = 2 * ((b - a) / 2 + (b + a) / 2) := by omega
    exact Nat.mul_left_cancel (by decide : 0 < 2) h
  have hsa : (b + a) / 2 = (b - a) / 2 + a := by
    have h : 2 * ((b + a) / 2) = 2 * ((b - a) / 2 + a) := by omega
    exact Nat.mul_left_cancel (by decide : 0 < 2) h
  refine ⟨?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega

theorem Conjectures.Goldbach.Hpz74sSquare : (by
  classical
  exact
    ∀ u : ℕ, 0 < u →
      let P := (u.divisors ×ˢ u.divisors).filter fun p =>
        let g := p.1
        let a := p.2
        let b := u/g/a
        a ∣ u/g ∧ a < b ∧ a % 2 = b % 2 ∧ Nat.Coprime ((b-a)/2) ((b+a)/2)
      let J := fun p : ℕ × ℕ => p.1 * (((u/p.1/p.2-p.2)/2)^2)
      Set.BijOn J (↑P : Set (ℕ × ℕ)) {j : ℕ | 0 < j ∧ IsSquare (j*(j+u))}) := by
  classical
  intro u hu
  let P : Finset (ℕ × ℕ) := (u.divisors ×ˢ u.divisors).filter fun p =>
    let g := p.1
    let a := p.2
    let b := u / g / a
    a ∣ u / g ∧ a < b ∧ a % 2 = b % 2 ∧ Nat.Coprime ((b - a) / 2) ((b + a) / 2)
  let J : ℕ × ℕ → ℕ := fun p => p.1 * (((u / p.1 / p.2 - p.2) / 2) ^ 2)
  show Set.BijOn J (↑P : Set (ℕ × ℕ)) {j : ℕ | 0 < j ∧ IsSquare (j * (j + u))}
  have hmemP : ∀ p : ℕ × ℕ, p ∈ P ↔
      p.1 ∈ u.divisors ∧ p.2 ∈ u.divisors ∧
        (let g := p.1
         let a := p.2
         let b := u / g / a
         a ∣ u / g ∧ a < b ∧ a % 2 = b % 2 ∧
           Nat.Coprime ((b - a) / 2) ((b + a) / 2)) := by
    intro p
    simp only [P, Finset.mem_filter, Finset.mem_product]
    simp only [and_assoc]
  have hforward : Set.MapsTo J (↑P : Set (ℕ × ℕ))
      {j : ℕ | 0 < j ∧ IsSquare (j * (j + u))} := by
    intro p hp
    have hpP := (hmemP p).mp hp
    dsimp only at hpP
    rcases hpP with ⟨hgmem, hamem, ha_dvd, halt, hpar, hcop⟩
    let g := p.1
    let a := p.2
    let b := u / g / a
    have hg_dvd : g ∣ u := (Nat.mem_divisors.mp hgmem).1
    have hgpos : 0 < g := Nat.pos_of_mem_divisors hgmem
    have hapos : 0 < a := Nat.pos_of_mem_divisors hamem
    have hgab : g * (a * b) = u := by
      have hgU : g * (u / g) = u := Nat.mul_div_cancel' hg_dvd
      have haU : a * b = u / g := Nat.mul_div_cancel' ha_dvd
      calc
        g * (a * b) = g * (u / g) := by rw [haU]
        _ = u := hgU
    let s1 := (b - a) / 2
    let s2 := (b + a) / 2
    have hhalf : b = s2 + s1 ∧ a = s2 - s1 ∧ 0 < s1 ∧ s1 < s2 := by
      simpa only [s1, s2] using half_diff_sum (a := a) (b := b) hapos halt hpar
    have hb_sum : b = s2 + s1 := hhalf.1
    have ha_sub : a = s2 - s1 := hhalf.2.1
    have hs1pos : 0 < s1 := hhalf.2.2.1
    have hs1lt2 : s1 < s2 := hhalf.2.2.2
    have hJ_eq : J p = g * s1 ^ 2 := by
      dsimp only [J, g, a, b, s1]
    have hu_eq : u = g * (s2 ^ 2 - s1 ^ 2) := by
      calc
        u = g * (a * b) := hgab.symm
        _ = g * ((s2 - s1) * (s2 + s1)) := by rw [ha_sub, hb_sum]
        _ = g * (s2 ^ 2 - s1 ^ 2) := by
          rw [Nat.sq_sub_sq]
          ring
    have hJplus : J p + u = g * s2 ^ 2 := by
      have hsqle : s1 ^ 2 ≤ s2 ^ 2 := by
        exact Nat.pow_le_pow_left hs1lt2.le 2
      calc
        J p + u = g * s1 ^ 2 + g * (s2 ^ 2 - s1 ^ 2) := by rw [hJ_eq, hu_eq]
        _ = g * (s1 ^ 2 + (s2 ^ 2 - s1 ^ 2)) := by rw [← mul_add]
        _ = g * s2 ^ 2 := by rw [Nat.add_sub_of_le hsqle]
    refine ⟨?_, ?_⟩
    · have hpos : 0 < g * s1 ^ 2 := Nat.mul_pos hgpos (pow_pos hs1pos 2)
      simpa [hJ_eq] using hpos
    · rw [isSquare_iff_exists_sq]
      refine ⟨g * s1 * s2, ?_⟩
      rw [hJ_eq, hJplus]
      ring
  have hP_gcd : ∀ p ∈ P, Nat.gcd (J p) u = p.1 := by
    intro p hp
    have hpP := (hmemP p).mp hp
    dsimp only at hpP
    rcases hpP with ⟨hgmem, hamem, ha_dvd, halt, hpar, hcop⟩
    let g := p.1
    let a := p.2
    let b := u / g / a
    have hg_dvd : g ∣ u := (Nat.mem_divisors.mp hgmem).1
    have hapos : 0 < a := Nat.pos_of_mem_divisors hamem
    have hgab : g * (a * b) = u := by
      have hgU : g * (u / g) = u := Nat.mul_div_cancel' hg_dvd
      have haU : a * b = u / g := Nat.mul_div_cancel' ha_dvd
      calc
        g * (a * b) = g * (u / g) := by rw [haU]
        _ = u := hgU
    let s1 := (b - a) / 2
    let s2 := (b + a) / 2
    have hhalf : b = s2 + s1 ∧ a = s2 - s1 ∧ 0 < s1 ∧ s1 < s2 := by
      simpa only [s1, s2] using half_diff_sum (a := a) (b := b) hapos halt hpar
    have hb_sum : b = s2 + s1 := hhalf.1
    have ha_sub : a = s2 - s1 := hhalf.2.1
    have hs1lt2 : s1 < s2 := hhalf.2.2.2
    have hJ_eq : J p = g * s1 ^ 2 := by
      dsimp only [J, g, a, b, s1]
    have hca : Nat.Coprime s1 a := by
      rw [ha_sub]
      exact (Nat.coprime_sub_self_right hs1lt2.le).mpr hcop
    have hcb : Nat.Coprime s1 b := by
      rw [hb_sum]
      exact (Nat.coprime_add_self_right (m := s1) (n := s2)).mpr hcop
    have hcop_ab : Nat.Coprime s1 (a * b) := hca.mul_right hcb
    have hcop_sq : Nat.Coprime (s1 ^ 2) (a * b) := hcop_ab.pow_left 2
    have hgcd1 : Nat.gcd (s1 ^ 2) (a * b) = 1 := Nat.coprime_iff_gcd_eq_one.mp hcop_sq
    have hu_eq : u = g * (a * b) := hgab.symm
    calc
      Nat.gcd (J p) u = Nat.gcd (g * s1 ^ 2) (g * (a * b)) := by rw [hJ_eq, hu_eq]
      _ = g * Nat.gcd (s1 ^ 2) (a * b) := Nat.gcd_mul_left g (s1 ^ 2) (a * b)
      _ = g := by rw [hgcd1, mul_one]
  have hP_data : ∀ p ∈ P,
      let g := p.1
      let a := p.2
      let b := u / g / a
      let s1 := (b - a) / 2
      let s2 := (b + a) / 2
      0 < g ∧ a = s2 - s1 ∧ J p = g * s1 ^ 2 ∧ J p + u = g * s2 ^ 2 := by
    intro p hp
    have hpP := (hmemP p).mp hp
    dsimp only at hpP
    rcases hpP with ⟨hgmem, hamem, ha_dvd, halt, hpar, hcop⟩
    let g := p.1
    let a := p.2
    let b := u / g / a
    have hg_dvd : g ∣ u := (Nat.mem_divisors.mp hgmem).1
    have hgpos : 0 < g := Nat.pos_of_mem_divisors hgmem
    have hapos : 0 < a := Nat.pos_of_mem_divisors hamem
    have hgab : g * (a * b) = u := by
      have hgU : g * (u / g) = u := Nat.mul_div_cancel' hg_dvd
      have haU : a * b = u / g := Nat.mul_div_cancel' ha_dvd
      calc
        g * (a * b) = g * (u / g) := by rw [haU]
        _ = u := hgU
    let s1 := (b - a) / 2
    let s2 := (b + a) / 2
    have hhalf : b = s2 + s1 ∧ a = s2 - s1 ∧ 0 < s1 ∧ s1 < s2 := by
      simpa only [s1, s2] using half_diff_sum (a := a) (b := b) hapos halt hpar
    have hb_sum : b = s2 + s1 := hhalf.1
    have ha_sub : a = s2 - s1 := hhalf.2.1
    have hs1lt2 : s1 < s2 := hhalf.2.2.2
    have hJ_eq : J p = g * s1 ^ 2 := by
      dsimp only [J, g, a, b, s1]
    have hu_eq : u = g * (s2 ^ 2 - s1 ^ 2) := by
      calc
        u = g * (a * b) := hgab.symm
        _ = g * ((s2 - s1) * (s2 + s1)) := by rw [ha_sub, hb_sum]
        _ = g * (s2 ^ 2 - s1 ^ 2) := by
          rw [Nat.sq_sub_sq]
          ring
    have hsqle : s1 ^ 2 ≤ s2 ^ 2 := Nat.pow_le_pow_left hs1lt2.le 2
    have hJplus : J p + u = g * s2 ^ 2 := by
      calc
        J p + u = g * s1 ^ 2 + g * (s2 ^ 2 - s1 ^ 2) := by rw [hJ_eq, hu_eq]
        _ = g * (s1 ^ 2 + (s2 ^ 2 - s1 ^ 2)) := by rw [← mul_add]
        _ = g * s2 ^ 2 := by rw [Nat.add_sub_of_le hsqle]
    exact ⟨hgpos, ha_sub, hJ_eq, hJplus⟩
  have hinj : Set.InjOn J (↑P : Set (ℕ × ℕ)) := by
    intro p hp q hq hJ
    have hpg := hP_gcd p hp
    have hqg := hP_gcd q hq
    have hgg : p.1 = q.1 := by
      rw [← hpg, ← hqg, hJ]
    let gp := p.1
    let ap := p.2
    let bp := u / gp / ap
    let s1p := (bp - ap) / 2
    let s2p := (bp + ap) / 2
    let gq := q.1
    let aq := q.2
    let bq := u / gq / aq
    let s1q := (bq - aq) / 2
    let s2q := (bq + aq) / 2
    have hpdat : 0 < gp ∧ ap = s2p - s1p ∧ J p = gp * s1p ^ 2 ∧ J p + u = gp * s2p ^ 2 := by
      simpa only [gp, ap, bp, s1p, s2p] using hP_data p hp
    have hqdat : 0 < gq ∧ aq = s2q - s1q ∧ J q = gq * s1q ^ 2 ∧ J q + u = gq * s2q ^ 2 := by
      simpa only [gq, aq, bq, s1q, s2q] using hP_data q hq
    have hgpq : gp = gq := hgg
    have hs1_sq : s1p ^ 2 = s1q ^ 2 := by
      have h1 : gp * s1p ^ 2 = gp * s1q ^ 2 := by
        calc
          gp * s1p ^ 2 = J p := hpdat.2.2.1.symm
          _ = J q := hJ
          _ = gq * s1q ^ 2 := hqdat.2.2.1
          _ = gp * s1q ^ 2 := by rw [hgpq]
      exact Nat.mul_left_cancel hpdat.1 h1
    have hs1 : s1p = s1q :=
      (Nat.pow_left_injective (n := 2) (by decide : (2 : ℕ) ≠ 0)) hs1_sq
    have hs2_sq : s2p ^ 2 = s2q ^ 2 := by
      have h2 : gp * s2p ^ 2 = gp * s2q ^ 2 := by
        calc
          gp * s2p ^ 2 = J p + u := hpdat.2.2.2.symm
          _ = J q + u := by rw [hJ]
          _ = gq * s2q ^ 2 := hqdat.2.2.2
          _ = gp * s2q ^ 2 := by rw [hgpq]
      exact Nat.mul_left_cancel hpdat.1 h2
    have hs2 : s2p = s2q :=
      (Nat.pow_left_injective (n := 2) (by decide : (2 : ℕ) ≠ 0)) hs2_sq
    have ha_eq : ap = aq := by
      rw [hpdat.2.1, hqdat.2.1, hs1, hs2]
    exact Prod.ext hgg ha_eq
  have hsurj : Set.SurjOn J (↑P : Set (ℕ × ℕ))
      {j : ℕ | 0 < j ∧ IsSquare (j * (j + u))} := by
    intro j hj
    rcases hj with ⟨hjpos, hjsq⟩
    rw [isSquare_iff_exists_sq] at hjsq
    rcases hjsq with ⟨m, hm⟩
    let r := Nat.gcd j u
    have hrpos : 0 < r := Nat.gcd_pos_of_pos_left u hjpos
    have hrdj : r ∣ j := Nat.gcd_dvd_left j u
    have hrdu : r ∣ u := Nat.gcd_dvd_right j u
    let j' := j / r
    let u' := u / r
    have hj_eq : r * j' = j := Nat.mul_div_cancel' hrdj
    have hu_eq_r : r * u' = u := Nat.mul_div_cancel' hrdu
    have hcop_ju' : j'.Coprime u' := by
      simpa only [r, j', u'] using
        Nat.coprime_div_gcd_div_gcd (m := j) (n := u) hrpos
    have hjpos' : 0 < j' := by
      by_contra h
      have h0 : j' = 0 := Nat.eq_zero_of_not_pos h
      have : j = 0 := by rw [← hj_eq, h0, mul_zero]
      exact (Nat.ne_of_gt hjpos) this
    have hupos' : 0 < u' := by
      by_contra h
      have h0 : u' = 0 := Nat.eq_zero_of_not_pos h
      have : u = 0 := by rw [← hu_eq_r, h0, mul_zero]
      exact (Nat.ne_of_gt hu) this
    have hmsq : m ^ 2 = r ^ 2 * (j' * (j' + u')) := by
      rw [← hm, ← hj_eq, ← hu_eq_r]
      ring
    have hdvd : r ^ 2 ∣ m ^ 2 := ⟨j' * (j' + u'), hmsq⟩
    have hr_m : r ∣ m :=
      (Nat.pow_dvd_pow_iff (a := r) (b := m) (n := 2) (by decide : (2 : ℕ) ≠ 0)).mp hdvd
    rcases hr_m with ⟨m', hm'⟩
    have hsquare' : j' * (j' + u') = m' ^ 2 := by
      have h : r ^ 2 * (j' * (j' + u')) = r ^ 2 * m' ^ 2 := by
        rw [← hmsq, hm']
        ring
      exact Nat.mul_left_cancel (pow_pos hrpos 2) h
    have hcop_js : j'.Coprime (j' + u') := by
      rw [add_comm]
      exact (Nat.coprime_add_self_right (m := j') (n := u')).mpr hcop_ju'
    have hjsq' : IsSquare (j' * (j' + u')) := by
      rw [isSquare_iff_exists_sq]
      exact ⟨m', hsquare'⟩
    have hsumpos : 0 < j' + u' := by omega
    have hpair := isSquare_of_coprime_mul (a := j') (b := j' + u')
      (Nat.ne_of_gt hjpos') (Nat.ne_of_gt hsumpos) hcop_js hjsq'
    rcases hpair with ⟨hsq1, hsq2⟩
    rw [isSquare_iff_exists_sq] at hsq1 hsq2
    rcases hsq1 with ⟨s1, hs1⟩
    rcases hsq2 with ⟨s2, hs2⟩
    have hs1pos : 0 < s1 := by
      by_contra h
      have h0 : s1 = 0 := Nat.eq_zero_of_not_pos h
      have : j' = 0 := by rw [hs1, h0]; simp
      exact (Nat.ne_of_gt hjpos') this
    have hs2gt : s1 < s2 := by
      by_contra h
      have hle : s2 ≤ s1 := le_of_not_gt h
      have hpowle : s2 ^ 2 ≤ s1 ^ 2 := Nat.pow_le_pow_left hle 2
      have hlt : s1 ^ 2 < s2 ^ 2 := by
        rw [← hs1, ← hs2]
        omega
      omega
    have hu'eq : u' = s2 ^ 2 - s1 ^ 2 := by omega
    let g := r
    let a := s2 - s1
    let b := s2 + s1
    have hg_u : g ∣ u := hrdu
    have hg_pos : 0 < g := hrpos
    have ha_pos : 0 < a := by omega
    have hu_fac : u = g * (a * b) := by
      dsimp only [g, a, b]
      calc
        u = r * u' := hu_eq_r.symm
        _ = r * (s2 ^ 2 - s1 ^ 2) := by rw [hu'eq]
        _ = r * ((s2 + s1) * (s2 - s1)) := by rw [Nat.sq_sub_sq]
        _ = r * ((s2 - s1) * (s2 + s1)) := by ring
    have ha_dvd_u : a ∣ u := by
      refine ⟨g * b, ?_⟩
      rw [hu_fac]
      ring
    have hdiv_g : u / g = a * b := by
      rw [hu_fac]
      exact Nat.mul_div_cancel_left (a * b) hg_pos
    have hb_div : u / g / a = b := by
      rw [hdiv_g]
      exact Nat.mul_div_cancel_left b ha_pos
    have hb_minus : b - a = 2 * s1 := by omega
    have hb_plus : b + a = 2 * s2 := by omega
    have hdiv_s1 : (b - a) / 2 = s1 := by
      rw [hb_minus, Nat.mul_div_cancel_left s1 (by decide : 0 < (2 : ℕ))]
    have hdiv_s2 : (b + a) / 2 = s2 := by
      rw [hb_plus, Nat.mul_div_cancel_left s2 (by decide : 0 < (2 : ℕ))]
    have hpar_ab : a % 2 = b % 2 := by omega
    have hcop_sq : Nat.Coprime (s1 ^ 2) (s2 ^ 2) := by
      rw [← hs1, ← hs2]
      exact hcop_js
    have hcop_s1s2 : Nat.Coprime s1 s2 := by
      have h1 : Nat.Coprime s1 (s2 ^ 2) :=
        (Nat.coprime_pow_left_iff (by decide : 0 < 2) s1 (s2 ^ 2)).mp hcop_sq
      exact (Nat.coprime_pow_right_iff (by decide : 0 < 2) s1 s2).mp h1
    have hg_mem : g ∈ u.divisors :=
      Nat.mem_divisors.mpr ⟨hg_u, Nat.ne_of_gt hu⟩
    have ha_mem : a ∈ u.divisors :=
      Nat.mem_divisors.mpr ⟨ha_dvd_u, Nat.ne_of_gt hu⟩
    have hp_mem : (g, a) ∈ P := by
      rw [hmemP]
      dsimp only
      rw [hb_div]
      refine ⟨hg_mem, ha_mem, ?_, ?_, ?_, ?_⟩
      · exact ⟨b, hdiv_g⟩
      · omega
      · exact hpar_ab
      · simpa [hdiv_s1, hdiv_s2] using hcop_s1s2
    have hJ_eq : J (g, a) = j := by
      dsimp only [J, g]
      rw [hb_div, hdiv_s1, ← hs1, ← hj_eq]
    refine ⟨(g, a), ?_, hJ_eq⟩
    exact hp_mem
  exact ⟨hforward, hinj, hsurj⟩