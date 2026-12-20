import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring

private lemma mod_mul_cancel_left {a m x y : ℕ} (ha : 0 < a)
    (h : (a * x) % (a * m) = (a * y) % (a * m)) : x % m = y % m := by
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h
  exact Nat.eq_of_mul_eq_mul_left ha h

private lemma mod_mul_left_of_mod {a m x y : ℕ} (h : x % m = y % m) :
    (a * x) % (a * m) = (a * y) % (a * m) := by
  rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, h]

private lemma cong_iff_quot {d e b w L x y : ℕ}
    (hL : 0 < L) (hdL : d ∣ L) (heL : e ∣ L) (hbL : b ∣ L) :
    (x * e * b) % (d * e * b) = (y * d * b + w * d * e) % (d * e * b) ↔
      (x * (L / d)) % L = (y * (L / e) + w * (L / b)) % L := by
  set qd := L / d
  set qe := L / e
  set qb := L / b
  have hqd : d * qd = L := Nat.mul_div_cancel' hdL
  have hqe : e * qe = L := Nat.mul_div_cancel' heL
  have hqb : b * qb = L := Nat.mul_div_cancel' hbL
  have hqd_pos : 0 < qd := Nat.pos_of_mul_pos_left (hqd.symm ▸ hL)
  have hqe_pos : 0 < qe := Nat.pos_of_mul_pos_left (hqe.symm ▸ hL)
  have hqb_pos : 0 < qb := Nat.pos_of_mul_pos_left (hqb.symm ▸ hL)
  set c := qd * qe * qb
  have hc : 0 < c := Nat.mul_pos (Nat.mul_pos hqd_pos hqe_pos) hqb_pos
  have h1 : c * (d * e * b) = (L * L) * L := by
    calc c * (d * e * b)
        = (d * qd) * (e * qe) * (b * qb) := by ring
      _ = (L * L) * L := by rw [hqd, hqe, hqb]
  have h2 : c * (x * e * b) = (L * L) * (x * qd) := by
    calc c * (x * e * b)
        = (e * qe) * (b * qb) * (x * qd) := by ring
      _ = (L * L) * (x * qd) := by rw [hqe, hqb]
  have h3 : c * (y * d * b + w * d * e) = (L * L) * (y * qe + w * qb) := by
    calc c * (y * d * b + w * d * e)
        = (d * qd) * (b * qb) * (y * qe) + (d * qd) * (e * qe) * (w * qb) := by ring
      _ = (L * L) * (y * qe + w * qb) := by rw [hqd, hqe, hqb]; ring
  constructor
  · intro h
    have hm := mod_mul_left_of_mod (a := c) h
    rw [h1, h2, h3] at hm
    exact mod_mul_cancel_left (Nat.mul_pos hL hL) hm
  · intro h
    have hm := mod_mul_left_of_mod (a := L * L) h
    rw [← h1, ← h2, ← h3] at hm
    exact mod_mul_cancel_left hc hm

private lemma exists_mod_inv {a m : ℕ} (hm : 0 < m) (hcop : Nat.Coprime a m) :
    ∃ u : ℕ, (u * a) % m = 1 % m := by
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a m + (m : ℤ) * Nat.gcdB a m := by
    have h := Nat.gcd_eq_gcd_ab a m
    rw [hcop.gcd_eq_one] at h
    simpa using h
  have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  set r : ℤ := Nat.gcdA a m % (m : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hmZ)
  refine ⟨r.toNat, ?_⟩
  have hto : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hdiv : r + (m : ℤ) * (Nat.gcdA a m / (m : ℤ)) = Nat.gcdA a m :=
    Int.emod_add_mul_ediv (Nat.gcdA a m) (m : ℤ)
  have heq : ((r.toNat * a : ℕ) : ℤ) =
      (1 : ℤ) + (m : ℤ) * (-(Nat.gcdB a m + (Nat.gcdA a m / (m : ℤ)) * (a : ℤ))) := by
    push_cast
    rw [hto]
    have hsub : r = Nat.gcdA a m - (m : ℤ) * (Nat.gcdA a m / (m : ℤ)) := by omega
    rw [hsub]
    calc (Nat.gcdA a m - (m : ℤ) * (Nat.gcdA a m / (m : ℤ))) * (a : ℤ)
        = ((a : ℤ) * Nat.gcdA a m + (m : ℤ) * Nat.gcdB a m) +
            (m : ℤ) * (-(Nat.gcdB a m + (Nat.gcdA a m / (m : ℤ)) * (a : ℤ))) := by ring
      _ = (1 : ℤ) + (m : ℤ) * (-(Nat.gcdB a m + (Nat.gcdA a m / (m : ℤ)) * (a : ℤ))) := by
          rw [← hbez]
  exact Int.ofNat.inj <| by
    change ((r.toNat * a % m : ℕ) : ℤ) = ((1 % m : ℕ) : ℤ)
    rw [Int.natCast_emod, Int.natCast_emod, heq]
    exact Int.add_mul_emod_self_left 1 (m : ℤ) _

private lemma split_prime_pow (m : ℕ) (hm : 0 < m) (p : ℕ) (hp : Nat.Prime p) :
    ∃ k m', m = p ^ k * m' ∧ ¬ p ∣ m' := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpn : p ∣ n
    · rcases hpn with ⟨t, ht⟩
      have ht_pos : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hm)
      have ht_lt : t < n := by
        rw [ht]
        calc t = 1 * t := (one_mul t).symm
          _ < p * t := Nat.mul_lt_mul_of_pos_right hp.one_lt ht_pos
      rcases ih t ht_lt ht_pos with ⟨k, m', htm', hnd⟩
      refine ⟨k + 1, m', ?_, hnd⟩
      rw [ht, htm', pow_succ']
      ring
    · exact ⟨0, n, by simp, hpn⟩

private lemma not_dvd_both {a c L p : ℕ} (hL : 0 < L) (hp : Nat.Prime p) (hpL : p ∣ L)
    (h_lcm : Nat.lcm a c = L) (ha : a ∣ L) (hc : c ∣ L)
    (h1 : p ∣ L / a) (h2 : p ∣ L / c) : False := by
  have hpa : a ∣ L / p := by
    rcases h1 with ⟨u, hu⟩
    have hmul : L = p * (a * u) := by
      have := Nat.mul_div_cancel' ha
      rw [hu] at this
      calc L = a * (p * u) := this.symm
        _ = p * (a * u) := by ring
    exact ⟨u, by rw [hmul, Nat.mul_div_cancel_left _ hp.pos]⟩
  have hpc : c ∣ L / p := by
    rcases h2 with ⟨u, hu⟩
    have hmul : L = p * (c * u) := by
      have := Nat.mul_div_cancel' hc
      rw [hu] at this
      calc L = c * (p * u) := this.symm
        _ = p * (c * u) := by ring
    exact ⟨u, by rw [hmul, Nat.mul_div_cancel_left _ hp.pos]⟩
  have hlcm_dvd : L ∣ L / p := by
    have h0 : Nat.lcm a c ∣ L / p := Nat.lcm_dvd hpa hpc
    rwa [h_lcm] at h0
  have hdiv_pos : 0 < L / p := by
    have := Nat.mul_div_cancel' hpL
    exact Nat.pos_of_mul_pos_left (this.symm ▸ hL)
  have hle : L ≤ L / p := Nat.le_of_dvd hdiv_pos hlcm_dvd
  have hlt : L / p < L := Nat.div_lt_self hL hp.one_lt
  omega

private lemma dvd_of_mod_eq {p m a c : ℕ} (hpm : p ∣ m) (hmod : a % m = c % m)
    (ha : p ∣ a) : p ∣ c := by
  have h1 : a % p = c % p := by
    rw [← Nat.mod_mod_of_dvd a hpm, ← Nat.mod_mod_of_dvd c hpm, hmod]
  rw [Nat.dvd_iff_mod_eq_zero] at ha ⊢
  omega

private lemma local_prime_pow {d e b w L p k : ℕ}
    (hd : 0 < d) (he : 0 < e) (hwb : Nat.Coprime w b)
    (hL : L = Nat.lcm d e) (hdb : Nat.lcm d b = L) (heb : Nat.lcm e b = L)
    (h2 : 2 ∣ L → 2 ∣ (L / d) ∨ 2 ∣ (L / e) ∨ 2 ∣ (L / b))
    (hp : Nat.Prime p) (hk : 0 < k) (hpk : p ^ k ∣ L) :
    ∃ x y : ℕ, ¬ p ∣ x ∧ ¬ p ∣ y ∧
      (x * (L / d)) % (p ^ k) = (y * (L / e) + w * (L / b)) % (p ^ k) := by
  have hL_pos : 0 < L := by rw [hL]; exact Nat.lcm_pos hd he
  have hdL : d ∣ L := by rw [hL]; exact Nat.dvd_lcm_left d e
  have heL : e ∣ L := by rw [hL]; exact Nat.dvd_lcm_right d e
  have hbL : b ∣ L := by rw [← hdb]; exact Nat.dvd_lcm_right d b
  have hppk : p ∣ p ^ k := dvd_pow_self p (Nat.ne_of_gt hk)
  have hpL : p ∣ L := dvd_trans hppk hpk
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  set qd := L / d
  set qe := L / e
  set qb := L / b
  have hqb_mul : b * qb = L := Nat.mul_div_cancel' hbL
  have h_not_wqb : ¬ p ∣ qb → ¬ p ∣ w * qb := by
    intro hnqb
    have hpb : p ∣ b := by
      have h1 : p ∣ b * qb := hqb_mul.symm ▸ hpL
      rcases hp.dvd_mul.mp h1 with h | h
      · exact h
      · exact (hnqb h).elim
    have hnw : ¬ p ∣ w := by
      intro hpw
      have := Nat.dvd_gcd hpw hpb
      rw [hwb.gcd_eq_one] at this
      exact hp.not_dvd_one this
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact hnw h
    · exact hnqb h
  by_cases hqd : p ∣ qd
  · have hnqe : ¬ p ∣ qe := fun h => not_dvd_both hL_pos hp hpL hL.symm hdL heL hqd h
    have hnqb : ¬ p ∣ qb := fun h => not_dvd_both hL_pos hp hpL hdb hdL hbL hqd h
    have hcop : Nat.Coprime qe (p ^ k) := (hp.coprime_iff_not_dvd.mpr hnqe).symm.pow_right k
    rcases exists_mod_inv hpk_pos hcop with ⟨u, hu⟩
    set r := (w * qb) % (p ^ k)
    have hr_lt : r < p ^ k := Nat.mod_lt _ hpk_pos
    set y := u * (qd + (p ^ k - r))
    have hcong : (1 * qd) % (p ^ k) = (y * qe + w * qb) % (p ^ k) := by
      have h1 : (y * qe) % (p ^ k) = (qd + (p ^ k - r)) % (p ^ k) := by
        calc (y * qe) % (p ^ k)
            = ((u * qe) * (qd + (p ^ k - r))) % (p ^ k) := by
                congr 1; dsimp only [y]; ring
          _ = (((u * qe) % (p ^ k)) * ((qd + (p ^ k - r)) % (p ^ k))) % (p ^ k) :=
              Nat.mul_mod _ _ _
          _ = ((1 % (p ^ k)) * ((qd + (p ^ k - r)) % (p ^ k))) % (p ^ k) := by rw [hu]
          _ = (1 * (qd + (p ^ k - r))) % (p ^ k) := (Nat.mul_mod _ _ _).symm
          _ = (qd + (p ^ k - r)) % (p ^ k) := by rw [one_mul]
      symm
      calc (y * qe + w * qb) % (p ^ k)
          = ((y * qe) % (p ^ k) + r) % (p ^ k) := Nat.add_mod _ _ _
        _ = ((qd + (p ^ k - r)) % (p ^ k) + r % (p ^ k)) % (p ^ k) := by
            rw [h1, Nat.mod_eq_of_lt hr_lt]
        _ = (qd + (p ^ k - r) + r) % (p ^ k) := (Nat.add_mod _ _ _).symm
        _ = (qd + p ^ k) % (p ^ k) := by congr 1; omega
        _ = qd % (p ^ k) := Nat.add_mod_right qd (p ^ k)
        _ = (1 * qd) % (p ^ k) := by rw [one_mul]
    have hny : ¬ p ∣ y := by
      intro hpy
      have h1 : p ∣ y * qe + w * qb := dvd_of_mod_eq hppk hcong (by simpa using hqd)
      have h2 : p ∣ y * qe := dvd_mul_of_dvd_left hpy qe
      have h3 : p ∣ w * qb := (Nat.dvd_add_right h2).mp h1
      exact h_not_wqb hnqb h3
    exact ⟨1, y, hp.not_dvd_one, hny, hcong⟩
  · have hcop : Nat.Coprime qd (p ^ k) := (hp.coprime_iff_not_dvd.mpr hqd).symm.pow_right k
    rcases exists_mod_inv hpk_pos hcop with ⟨u, hu⟩
    have solve_for_y : ∀ y : ℕ, ¬ p ∣ y → ¬ p ∣ (y * qe + w * qb) →
        ∃ x : ℕ, ¬ p ∣ x ∧ (x * qd) % (p ^ k) = (y * qe + w * qb) % (p ^ k) := by
      intro y _ hnsum
      refine ⟨u * (y * qe + w * qb), ?_, ?_⟩
      · intro hpx
        have hcong : ((u * (y * qe + w * qb)) * qd) % (p ^ k) = (y * qe + w * qb) % (p ^ k) := by
          calc ((u * (y * qe + w * qb)) * qd) % (p ^ k)
              = ((u * qd) * (y * qe + w * qb)) % (p ^ k) := by ring_nf
            _ = (((u * qd) % (p ^ k)) * ((y * qe + w * qb) % (p ^ k))) % (p ^ k) :=
                Nat.mul_mod _ _ _
            _ = ((1 % (p ^ k)) * ((y * qe + w * qb) % (p ^ k))) % (p ^ k) := by rw [hu]
            _ = (1 * (y * qe + w * qb)) % (p ^ k) := (Nat.mul_mod _ _ _).symm
            _ = (y * qe + w * qb) % (p ^ k) := by rw [one_mul]
        have hdvd := dvd_of_mod_eq hppk hcong (dvd_mul_of_dvd_left hpx qd)
        exact hnsum hdvd
      · calc ((u * (y * qe + w * qb)) * qd) % (p ^ k)
            = ((u * qd) * (y * qe + w * qb)) % (p ^ k) := by ring_nf
          _ = (((u * qd) % (p ^ k)) * ((y * qe + w * qb) % (p ^ k))) % (p ^ k) :=
              Nat.mul_mod _ _ _
          _ = ((1 % (p ^ k)) * ((y * qe + w * qb) % (p ^ k))) % (p ^ k) := by rw [hu]
          _ = (1 * (y * qe + w * qb)) % (p ^ k) := (Nat.mul_mod _ _ _).symm
          _ = (y * qe + w * qb) % (p ^ k) := by rw [one_mul]
    by_cases hqe : p ∣ qe
    · have hnqb : ¬ p ∣ qb := fun h => not_dvd_both hL_pos hp hpL heb heL hbL hqe h
      have hnsum : ¬ p ∣ (1 * qe + w * qb) := by
        intro hsum
        rw [one_mul] at hsum
        exact h_not_wqb hnqb ((Nat.dvd_add_right hqe).mp hsum)
      rcases solve_for_y 1 hp.not_dvd_one hnsum with ⟨x, hnx, hcong⟩
      exact ⟨x, 1, hnx, hp.not_dvd_one, hcong⟩
    · by_cases hqb : p ∣ qb
      · have hnsum : ¬ p ∣ (1 * qe + w * qb) := by
          intro hsum
          rw [one_mul] at hsum
          exact hqe ((Nat.dvd_add_left (dvd_mul_of_dvd_right hqb w)).mp hsum)
        rcases solve_for_y 1 hp.not_dvd_one hnsum with ⟨x, hnx, hcong⟩
        exact ⟨x, 1, hnx, hp.not_dvd_one, hcong⟩
      · have hp2 : p ≠ 2 := by
          intro hp2eq
          subst hp2eq
          rcases h2 hpL with h | h | h
          · exact hqd h
          · exact hqe h
          · exact hqb h
        have hp_gt2 : 2 < p := by
          have := hp.two_le
          omega
        by_cases hsum1 : p ∣ (1 * qe + w * qb)
        · have hn2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by omega) hp_gt2
          have hnsum2 : ¬ p ∣ (2 * qe + w * qb) := by
            intro hsum2
            have heq : 2 * qe + w * qb = (1 * qe + w * qb) + qe := by ring
            rw [heq] at hsum2
            exact hqe ((Nat.dvd_add_right hsum1).mp hsum2)
          rcases solve_for_y 2 hn2 hnsum2 with ⟨x, hnx, hcong⟩
          exact ⟨x, 2, hnx, hn2, hcong⟩
        · rcases solve_for_y 1 hp.not_dvd_one hsum1 with ⟨x, hnx, hcong⟩
          exact ⟨x, 1, hnx, hp.not_dvd_one, hcong⟩

private lemma crt_lift {d e b w L : ℕ}
    (hd : 0 < d) (he : 0 < e) (hwb : Nat.Coprime w b)
    (hL : L = Nat.lcm d e) (hdb : Nat.lcm d b = L) (heb : Nat.lcm e b = L)
    (h2 : 2 ∣ L → 2 ∣ (L / d) ∨ 2 ∣ (L / e) ∨ 2 ∣ (L / b)) :
    ∀ M : ℕ, 0 < M → M ∣ L →
      ∃ x y : ℕ, (∀ p, Nat.Prime p → p ∣ M → ¬ p ∣ x ∧ ¬ p ∣ y) ∧
        (x * (L / d)) % M = (y * (L / e) + w * (L / b)) % M := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind m ih =>
    intro hm hmL
    by_cases hm1 : m = 1
    · subst hm1
      refine ⟨1, 1, ?_, by simp [Nat.mod_one]⟩
      intro p hp hp1
      exact (hp.not_dvd_one hp1).elim
    · have hm_gt1 : 1 < m := by omega
      set p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      have hpm : p ∣ m := Nat.minFac_dvd m
      rcases split_prime_pow m hm p hp with ⟨k, m', hmm', hnd⟩
      have hk : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        rw [hk_eq, pow_zero, one_mul] at hmm'
        rw [hmm'] at hpm
        exact hnd hpm
      have hm'_pos : 0 < m' := Nat.pos_of_mul_pos_left (hmm' ▸ hm)
      have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk)
      have hm'_lt : m' < m := by
        rw [hmm']
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ k * m' := Nat.mul_lt_mul_of_pos_right hpk_gt1 hm'_pos
      have hpkL : p ^ k ∣ L := dvd_trans (hmm' ▸ dvd_mul_right (p ^ k) m') hmL
      have hm'L : m' ∣ L := dvd_trans (hmm' ▸ dvd_mul_left m' (p ^ k)) hmL
      rcases local_prime_pow hd he hwb hL hdb heb h2 hp hk hpkL with ⟨x1, y1, hnx1, hny1, hcong1⟩
      rcases ih m' hm'_lt hm'_pos hm'L with ⟨x2, y2, hn2, hcong2⟩
      have hcop : Nat.Coprime (p ^ k) m' := (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
      set cx := Nat.chineseRemainder hcop x1 x2
      set cy := Nat.chineseRemainder hcop y1 y2
      refine ⟨cx.1, cy.1, ?_, ?_⟩
      · intro r hr hrm
        rw [hmm'] at hrm
        rcases hr.dvd_mul.mp hrm with hrpk | hrm'
        · have hrp : r = p := by
            have := hr.dvd_of_dvd_pow hrpk
            exact (hp.eq_one_or_self_of_dvd r this).resolve_left hr.ne_one
          subst hrp
          have hppk : p ∣ p ^ k := dvd_pow_self p (Nat.ne_of_gt hk)
          refine ⟨?_, ?_⟩
          · intro hpx
            exact hnx1 (dvd_of_mod_eq hppk cx.2.1 hpx)
          · intro hpy
            exact hny1 (dvd_of_mod_eq hppk cy.2.1 hpy)
        · rcases hn2 r hr hrm' with ⟨hnx2, hny2⟩
          refine ⟨?_, ?_⟩
          · intro hrx
            exact hnx2 (dvd_of_mod_eq hrm' cx.2.2 hrx)
          · intro hry
            exact hny2 (dvd_of_mod_eq hrm' cy.2.2 hry)
      · have hmod1 : (cx.1 * (L / d)) % (p ^ k) = (cy.1 * (L / e) + w * (L / b)) % (p ^ k) := by
          have hL1 : (cx.1 * (L / d)) % (p ^ k) = (x1 * (L / d)) % (p ^ k) := by
            rw [Nat.mul_mod, cx.2.1, ← Nat.mul_mod]
          have hR1 : (cy.1 * (L / e) + w * (L / b)) % (p ^ k) =
              (y1 * (L / e) + w * (L / b)) % (p ^ k) := by
            rw [Nat.add_mod, Nat.mul_mod, cy.2.1, ← Nat.mul_mod, ← Nat.add_mod]
          rw [hL1, hR1, hcong1]
        have hmod2 : (cx.1 * (L / d)) % m' = (cy.1 * (L / e) + w * (L / b)) % m' := by
          have hL2 : (cx.1 * (L / d)) % m' = (x2 * (L / d)) % m' := by
            rw [Nat.mul_mod, cx.2.2, ← Nat.mul_mod]
          have hR2 : (cy.1 * (L / e) + w * (L / b)) % m' =
              (y2 * (L / e) + w * (L / b)) % m' := by
            rw [Nat.add_mod, Nat.mul_mod, cy.2.2, ← Nat.mul_mod, ← Nat.add_mod]
          rw [hL2, hR2, hcong2]
        rw [hmm']
        exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod1, hmod2⟩

private lemma coprime_of_no_prime_dvd {a n : ℕ}
    (h : ∀ p, Nat.Prime p → p ∣ n → ¬ p ∣ a) : Nat.Coprime a n := by
  by_contra hnc
  have hg : Nat.gcd a n ≠ 1 := hnc
  set p := (Nat.gcd a n).minFac
  have hp : Nat.Prime p := Nat.minFac_prime hg
  have hpg : p ∣ Nat.gcd a n := Nat.minFac_dvd _
  exact h p hp (dvd_trans hpg (Nat.gcd_dvd_right a n)) (dvd_trans hpg (Nat.gcd_dvd_left a n))

theorem Conjectures.Goldbach.Hpz56aSupport : (by
  classical
  exact
    ∀ (d e b w : ℕ), 0 < d → 0 < e → 0 < b → Nat.Coprime w b →
      let P := (Finset.range d).product (Finset.range e)
      let S := P.filter (fun p => Nat.Coprime p.1 d ∧ Nat.Coprime p.2 e ∧
        (p.1 * e * b) % (d*e*b) = (p.2 * d * b + w*d*e) % (d*e*b))
      let L := Nat.lcm d e
      (S.Nonempty ↔ Nat.lcm d b = L ∧ Nat.lcm e b = L ∧
        (2 ∣ L → 2 ∣ (L/d) ∨ 2 ∣ (L/e) ∨ 2 ∣ (L/b)))) := by
  classical
  intro d e b w hd he hb hwb
  dsimp only
  set L := Nat.lcm d e
  have hL_pos : 0 < L := Nat.lcm_pos hd he
  have hdL : d ∣ L := Nat.dvd_lcm_left d e
  have heL : e ∣ L := Nat.dvd_lcm_right d e
  constructor
  · rintro ⟨⟨x, y⟩, hmem⟩
    rw [Finset.mem_filter] at hmem
    rcases hmem with ⟨_, hxd, hye, hcong⟩
    dsimp only at hxd hye hcong
    have hbL : b ∣ L := by
      set g := Nat.gcd d e
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e hd
      rcases Nat.gcd_dvd_left d e with ⟨d', hd'⟩
      rcases Nat.gcd_dvd_right d e with ⟨e', he'⟩
      have hgl : g * L = d * e := Nat.gcd_mul_lcm d e
      have h1 : x * e * b = g * (x * e' * b) := by rw [he']; ring
      have h2 : y * d * b + w * d * e = g * (y * d' * b + w * L) := by
        calc y * d * b + w * d * e
            = y * (g * d') * b + w * (d * e) := by rw [← hd']; ring
          _ = y * (g * d') * b + w * (g * L) := by rw [← hgl]
          _ = g * (y * d' * b + w * L) := by ring
      have h3 : d * e * b = g * (L * b) := by
        calc d * e * b = (g * L) * b := by rw [hgl]
          _ = g * (L * b) := by ring
      have hc0 := hcong
      rw [h1, h2, h3] at hc0
      have hm := mod_mul_cancel_left hg_pos hc0
      have hmodb : (x * e' * b) % b = (y * d' * b + w * L) % b := by
        rw [← Nat.mod_mod_of_dvd (x * e' * b) (dvd_mul_left b L),
            ← Nat.mod_mod_of_dvd (y * d' * b + w * L) (dvd_mul_left b L), hm]
      have hbdvd : b ∣ w * L := by
        rw [Nat.mul_mod_left, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod] at hmodb
        exact Nat.dvd_of_mod_eq_zero hmodb.symm
      exact hwb.symm.dvd_of_dvd_mul_left hbdvd
    have hdb : Nat.lcm d b = L := by
      set g1 := Nat.gcd d b
      set L1 := Nat.lcm d b
      have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left b hd
      rcases Nat.gcd_dvd_left d b with ⟨d1, hd1⟩
      rcases Nat.gcd_dvd_right d b with ⟨b1, hb1⟩
      have hg1l : g1 * L1 = d * b := Nat.gcd_mul_lcm d b
      have h1 : x * e * b = g1 * (x * e * b1) := by rw [hb1]; ring
      have h2 : y * d * b + w * d * e = g1 * (y * L1 + w * d1 * e) := by
        calc y * d * b + w * d * e
            = y * (d * b) + w * (g1 * d1) * e := by rw [← hd1]; ring
          _ = y * (g1 * L1) + w * (g1 * d1) * e := by rw [← hg1l]
          _ = g1 * (y * L1 + w * d1 * e) := by ring
      have h3 : d * e * b = g1 * (e * L1) := by
        calc d * e * b = e * (d * b) := by ring
          _ = e * (g1 * L1) := by rw [hg1l]
          _ = g1 * (e * L1) := by ring
      have hc1 := hcong
      rw [h1, h2, h3] at hc1
      have hm := mod_mul_cancel_left hg1_pos hc1
      have hmode : (x * e * b1) % e = (y * L1 + w * d1 * e) % e := by
        rw [← Nat.mod_mod_of_dvd (x * e * b1) (dvd_mul_right e L1),
            ← Nat.mod_mod_of_dvd (y * L1 + w * d1 * e) (dvd_mul_right e L1), hm]
      have hedvd : e ∣ y * L1 := by
        have hlhs : (x * e * b1) % e = 0 := by
          have : x * e * b1 = (x * b1) * e := by ring
          rw [this, Nat.mul_mod_left]
        rw [hlhs, Nat.add_mod, Nat.mul_mod_left, add_zero, Nat.mod_mod] at hmode
        exact Nat.dvd_of_mod_eq_zero hmode.symm
      have heL1 : e ∣ L1 := hye.symm.dvd_of_dvd_mul_left hedvd
      exact Nat.dvd_antisymm (Nat.lcm_dvd hdL hbL) (Nat.lcm_dvd (Nat.dvd_lcm_left d b) heL1)
    have heb : Nat.lcm e b = L := by
      set g2 := Nat.gcd e b
      set L2 := Nat.lcm e b
      have hg2_pos : 0 < g2 := Nat.gcd_pos_of_pos_left b he
      rcases Nat.gcd_dvd_left e b with ⟨e2, he2⟩
      rcases Nat.gcd_dvd_right e b with ⟨b2, hb2⟩
      have hg2l : g2 * L2 = e * b := Nat.gcd_mul_lcm e b
      have h1 : x * e * b = g2 * (x * L2) := by
        calc x * e * b = x * (e * b) := by ring
          _ = x * (g2 * L2) := by rw [hg2l]
          _ = g2 * (x * L2) := by ring
      have h2 : y * d * b + w * d * e = g2 * (y * d * b2 + w * d * e2) := by
        calc y * d * b + w * d * e
            = y * d * (g2 * b2) + w * d * (g2 * e2) := by rw [← hb2, ← he2]
          _ = g2 * (y * d * b2 + w * d * e2) := by ring
      have h3 : d * e * b = g2 * (d * L2) := by
        calc d * e * b = d * (e * b) := by ring
          _ = d * (g2 * L2) := by rw [hg2l]
          _ = g2 * (d * L2) := by ring
      have hc2 := hcong
      rw [h1, h2, h3] at hc2
      have hm := mod_mul_cancel_left hg2_pos hc2
      have hmodd : (x * L2) % d = (y * d * b2 + w * d * e2) % d := by
        rw [← Nat.mod_mod_of_dvd (x * L2) (dvd_mul_right d L2),
            ← Nat.mod_mod_of_dvd (y * d * b2 + w * d * e2) (dvd_mul_right d L2), hm]
      have hddvd : d ∣ x * L2 := by
        have hrhs : (y * d * b2 + w * d * e2) % d = 0 := by
          have : y * d * b2 + w * d * e2 = (y * b2 + w * e2) * d := by ring
          rw [this, Nat.mul_mod_left]
        rw [hrhs] at hmodd
        exact Nat.dvd_of_mod_eq_zero hmodd
      have hdL2 : d ∣ L2 := hxd.symm.dvd_of_dvd_mul_left hddvd
      exact Nat.dvd_antisymm (Nat.lcm_dvd heL hbL) (Nat.lcm_dvd hdL2 (Nat.dvd_lcm_left e b))
    refine ⟨hdb, heb, ?_⟩
    intro h2L
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨hnqd, hnqe, hnqb⟩
    have hqcong := (cong_iff_quot hL_pos hdL heL hbL).mp hcong
    have hmod2 : (x * (L / d)) % 2 = (y * (L / e) + w * (L / b)) % 2 := by
      rw [← Nat.mod_mod_of_dvd (x * (L / d)) h2L, hqcong, Nat.mod_mod_of_dvd _ h2L]
    have hodd_from : ∀ a c : ℕ, a * (L / a) = L → ¬ 2 ∣ (L / a) → Nat.Coprime c a → c % 2 = 1 := by
      intro a c hmul hnqa hca
      have h2a : 2 ∣ a := by
        rcases Nat.prime_two.dvd_mul.mp (hmul.symm ▸ h2L) with h | h
        · exact h
        · exact (hnqa h).elim
      have hn2c : ¬ 2 ∣ c := by
        intro h2c
        have := Nat.dvd_gcd h2c h2a
        rw [hca.gcd_eq_one] at this
        exact Nat.prime_two.not_dvd_one this
      omega
    have hx2 : x % 2 = 1 := hodd_from d x (Nat.mul_div_cancel' hdL) hnqd hxd
    have hy2 : y % 2 = 1 := hodd_from e y (Nat.mul_div_cancel' heL) hnqe hye
    have hw2 : w % 2 = 1 := hodd_from b w (Nat.mul_div_cancel' hbL) hnqb hwb
    have hqd2 : (L / d) % 2 = 1 := by omega
    have hqe2 : (L / e) % 2 = 1 := by omega
    have hqb2 : (L / b) % 2 = 1 := by omega
    rw [Nat.mul_mod x, hx2, hqd2, Nat.add_mod, Nat.mul_mod y, hy2, hqe2,
        Nat.mul_mod w, hw2, hqb2] at hmod2
    omega
  · rintro ⟨hdb, heb, h2⟩
    have hbL : b ∣ L := by rw [← hdb]; exact Nat.dvd_lcm_right d b
    rcases crt_lift hd he hwb rfl hdb heb h2 L hL_pos dvd_rfl with ⟨x, y, hnxy, hqcong⟩
    have hxd : Nat.Coprime x d := coprime_of_no_prime_dvd fun p hp hpd =>
      (hnxy p hp (dvd_trans hpd hdL)).1
    have hye : Nat.Coprime y e := coprime_of_no_prime_dvd fun p hp hpe =>
      (hnxy p hp (dvd_trans hpe heL)).2
    have hcong := (cong_iff_quot hL_pos hdL heL hbL).mpr hqcong
    refine ⟨(x % d, y % e), ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt x hd),
        Finset.mem_range.mpr (Nat.mod_lt y he)⟩, ?_, ?_, ?_⟩
    · show Nat.gcd (x % d) d = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hxd
    · show Nat.gcd (y % e) e = 1
      rw [← Nat.gcd_rec, Nat.gcd_comm]
      exact hye
    · have hxmod : ((x % d) * e * b) % (d * e * b) = (x * e * b) % (d * e * b) := by
        have hmul : x * e * b = (x % d) * e * b + (x / d) * (d * e * b) := by
          have := Nat.mod_add_div x d
          calc x * e * b = (x % d + d * (x / d)) * e * b := by rw [this]
            _ = (x % d) * e * b + (x / d) * (d * e * b) := by ring
        rw [hmul, Nat.add_mul_mod_self_right]
      have hymod : ((y % e) * d * b + w * d * e) % (d * e * b) =
          (y * d * b + w * d * e) % (d * e * b) := by
        have hmul : y * d * b + w * d * e =
            ((y % e) * d * b + w * d * e) + (y / e) * (d * e * b) := by
          have := Nat.mod_add_div y e
          calc y * d * b + w * d * e
              = (y % e + e * (y / e)) * d * b + w * d * e := by rw [this]
            _ = ((y % e) * d * b + w * d * e) + (y / e) * (d * e * b) := by ring
        rw [hmul, Nat.add_mul_mod_self_right]
      rw [hxmod, hymod, hcong]
