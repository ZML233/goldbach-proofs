import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.Hpz52vRough : (by
  classical
  exact
    ∀ q z : ℕ, 1 < q → q < z^3 → (∀ p : ℕ, p.Prime → p ∣ q → z ≤ p) →
      ¬ q.Prime →
      ∃! a : ℕ × ℕ, a.1.Prime ∧ a.2.Prime ∧ a.1 ≤ a.2 ∧ a.1*a.2 = q ∧
        (∀ D : ℕ, q ≤ D^2 → a.1 ≤ D)) := by
  intro q z hq hz hdiv hnp
  let p := q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, e⟩ := Nat.minFac_dvd q
  change q = p*m at e
  have pm : p < q := (Nat.not_prime_iff_minFac_lt hq).mp hnp
  have hm : 2 ≤ m := by
    by_contra! h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl|rfl <;> simp at e <;> omega
  have low (b : ℕ) (hb : b ≠ 1) (h : b ∣ q) : z ≤ b := by
    have hpos := Nat.pos_of_dvd_of_pos h (show 0 < q by omega)
    exact (hdiv _ (Nat.minFac_prime hb) ((Nat.minFac_dvd b).trans h)).trans
      (Nat.minFac_le_of_dvd (by omega) (dvd_refl b))
  have hm' : m.Prime := by
    by_contra hn
    obtain ⟨a,b,ha,hb,he⟩ := (Nat.not_prime_iff_exists_mul_eq hm).mp hn
    have da : a ∣ m := ⟨b,he.symm⟩
    have db : b ∣ m := ⟨a, by rw [mul_comm,he]⟩
    have dm : m ∣ q := e ▸ dvd_mul_left _ _
    have za := low a (by rintro rfl; simp at he; omega) (da.trans dm)
    have zb := low b (by rintro rfl; simp at he; omega) (db.trans dm)
    have zp := hdiv p hp (Nat.minFac_dvd q)
    apply Nat.not_le_of_gt hz
    rw [e, ← he, show z^3 = z*(z*z) by rw [pow_succ, pow_two, mul_comm]]
    exact Nat.mul_le_mul zp (Nat.mul_le_mul za zb)
  have le : p ≤ m := Nat.minFac_le_of_dvd hm (by rw [e]; exact dvd_mul_left _ _)
  refine ⟨(p,m), ⟨hp,hm',le,e.symm,?_⟩, ?_⟩
  · intro D h
    change p ≤ D
    by_contra! h'
    rw [e,pow_two] at h
    exact Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_lt_of_lt h' (h'.trans_le le))
  · rintro ⟨a,b⟩ ⟨ha,hb,hab,he,_⟩
    change a*b = q at he
    have pa : p ≤ a := Nat.minFac_le_of_dvd ha.two_le ⟨b,he.symm⟩
    have eq : a = p := by
      have dvd : p ∣ a*b := he.symm ▸ Nat.minFac_dvd q
      rcases hp.dvd_mul.mp dvd with l|l
      · exact ((Nat.prime_dvd_prime_iff_eq hp ha).mp l).symm
      · have := (Nat.prime_dvd_prime_iff_eq hp hb).mp l
        change a ≤ b at hab
        omega
    subst a
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hp.pos (he.trans e))
