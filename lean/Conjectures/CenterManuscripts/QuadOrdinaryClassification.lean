import Mathlib

namespace Conjectures.CenterManuscripts.QuadOrdinaryClassificationAux

private theorem int_dvd_of_sq_dvd_sq {a b : ℤ} (h : a ^ 2 ∣ b ^ 2) : a ∣ b := by
  rw [← Int.natAbs_dvd_natAbs] at h ⊢
  rw [Int.natAbs_pow, Int.natAbs_pow] at h
  exact (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).1 h

private theorem dvd_two_mul_of_dvd_mul_gcd_dvd_two {a b N : ℤ}
    (ha : 0 < a) (h : a ∣ b * N) (hg : (Int.gcd a b : ℤ) ∣ 2) : a ∣ 2 * N := by
  set g : ℕ := Int.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.2 (ne_of_gt ha))
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
  rcases hga with ⟨a', ha'⟩
  rcases hgb with ⟨b', hb'⟩
  have hcop_nat : Nat.Coprime a'.natAbs b'.natAbs := by
    have h1 : a.natAbs = g * a'.natAbs := by rw [ha', Int.natAbs_mul, Int.natAbs_natCast]
    have h2 : b.natAbs = g * b'.natAbs := by rw [hb', Int.natAbs_mul, Int.natAbs_natCast]
    have hgcd : g = g * Nat.gcd a'.natAbs b'.natAbs := by
      calc g = Nat.gcd a.natAbs b.natAbs := rfl
        _ = Nat.gcd (g * a'.natAbs) (g * b'.natAbs) := by rw [h1, h2]
        _ = g * Nat.gcd a'.natAbs b'.natAbs := Nat.gcd_mul_left g a'.natAbs b'.natAbs
    have : Nat.gcd a'.natAbs b'.natAbs = 1 := by
      nlinarith
    exact this
  have hcop : IsCoprime a' b' := Int.isCoprime_iff_nat_coprime.2 hcop_nat
  have ha'dvd : a' ∣ b' * N := by
    rw [ha', hb', mul_assoc] at h
    exact (mul_dvd_mul_iff_left (by positivity : (g : ℤ) ≠ 0)).1 h
  have ha'N : a' ∣ N := hcop.dvd_of_dvd_mul_left ha'dvd
  rw [ha']
  exact mul_dvd_mul hg ha'N

private theorem quad_eq_sq_coeffs {a1 b1 a2 b2 c d : ℤ} (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0)
    (R : Polynomial ℤ)
    (hR : (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
          (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) +
          (Polynomial.C c * Polynomial.X + Polynomial.C d) = R ^ 2) :
    ∃ r s : ℤ, a1 * a2 = r ^ 2 ∧ a1 * b2 + a2 * b1 + c = 2 * r * s ∧ b1 * b2 + d = s ^ 2 := by
  let P : Polynomial ℤ :=
    Polynomial.C (a1 * a2) * Polynomial.X ^ 2 +
    Polynomial.C (a1 * b2 + a2 * b1 + c) * Polynomial.X +
    Polynomial.C (b1 * b2 + d)
  have hP_eq : (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
      (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) +
      (Polynomial.C c * Polynomial.X + Polynomial.C d) = P := by
    simp only [P, map_add, map_mul]
    ring
  rw [hP_eq] at hR
  have hcoeff_quad : ∀ (u v w : ℤ) (n : ℕ),
      (Polynomial.C u * Polynomial.X ^ 2 + Polynomial.C v * Polynomial.X + Polynomial.C w).coeff n =
      match n with
      | 0 => w
      | 1 => v
      | 2 => u
      | _ + 3 => 0 := by
    intro u v w n
    match n with
    | 0 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    | 1 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    | 2 => simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]; norm_num
    | k + 3 =>
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C]
      have h1 : (k + 3 : ℕ) ≠ 2 := by omega
      simp [h1]
  have hcoeffP : ∀ n, P.coeff n =
      match n with
      | 0 => b1 * b2 + d
      | 1 => a1 * b2 + a2 * b1 + c
      | 2 => a1 * a2
      | _ + 3 => 0 := hcoeff_quad _ _ _
  have hPdeg_le : P.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    match n with
    | 0 | 1 | 2 => omega
    | k + 3 => exact hcoeffP (k + 3)
  have hPdeg_ge : 2 ≤ P.natDegree := by
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hcoeffP 2]
    exact mul_ne_zero ha1 ha2
  have hPdeg : P.natDegree = 2 := le_antisymm hPdeg_le hPdeg_ge
  have hRdeg : R.natDegree = 1 := by
    have hsq : (R ^ 2).natDegree = 2 * R.natDegree := Polynomial.natDegree_pow R 2
    rw [← hR, hPdeg] at hsq
    omega
  let r : ℤ := R.coeff 1
  let s : ℤ := R.coeff 0
  have hR_form : R = Polynomial.C r * Polynomial.X + Polynomial.C s := by
    ext n
    match n with
    | 0 =>
      simp only [r, s, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C]
      norm_num
    | 1 =>
      simp only [r, s, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C]
      norm_num
    | k + 2 =>
      have hlt : R.natDegree < k + 2 := by omega
      have h1 : (1 : ℕ) ≠ k + 2 := by omega
      have h2 : (k + 2 : ℕ) ≠ 0 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        Polynomial.coeff_C, h1, h2, ↓reduceIte, mul_zero, add_zero]
  rw [hR_form] at hR
  have hsq_expand : (Polynomial.C r * Polynomial.X + Polynomial.C s) ^ 2 =
      Polynomial.C (r ^ 2) * Polynomial.X ^ 2 + Polynomial.C (2 * r * s) * Polynomial.X +
      Polynomial.C (s ^ 2) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hsq_expand] at hR
  refine ⟨r, s, ?_, ?_, ?_⟩
  · have h2 := congr_arg (fun p => p.coeff 2) hR
    rw [hcoeffP 2, hcoeff_quad _ _ _ 2] at h2
    exact h2
  · have h1 := congr_arg (fun p => p.coeff 1) hR
    rw [hcoeffP 1, hcoeff_quad _ _ _ 1] at h1
    exact h1
  · have h0 := congr_arg (fun p => p.coeff 0) hR
    rw [hcoeffP 0, hcoeff_quad _ _ _ 0] at h0
    exact h0

private theorem coeffs_to_quad_eq_sq {a1 b1 a2 b2 c d r s : ℤ}
    (h2 : a1 * a2 = r ^ 2)
    (h1 : a1 * b2 + a2 * b1 + c = 2 * r * s)
    (h0 : b1 * b2 + d = s ^ 2) :
    (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
    (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) +
    (Polynomial.C c * Polynomial.X + Polynomial.C d) =
    (Polynomial.C r * Polynomial.X + Polynomial.C s) ^ 2 := by
  have hL : (Polynomial.C a1 * Polynomial.X + Polynomial.C b1) *
      (Polynomial.C a2 * Polynomial.X + Polynomial.C b2) +
      (Polynomial.C c * Polynomial.X + Polynomial.C d) =
      Polynomial.C (a1 * a2) * Polynomial.X ^ 2 +
      Polynomial.C (a1 * b2 + a2 * b1 + c) * Polynomial.X +
      Polynomial.C (b1 * b2 + d) := by
    simp only [map_add, map_mul]
    ring
  have hR : (Polynomial.C r * Polynomial.X + Polynomial.C s) ^ 2 =
      Polynomial.C (r ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (2 * r * s) * Polynomial.X +
      Polynomial.C (s ^ 2) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hL, hR, h2, h1, h0]

private theorem from_row_to_quad {m : ℕ} {b q d : ℤ}
    (hd : 0 < d) (hq : 0 < q) (hdq : d * q = 2 * (m : ℤ))
    (a k : Fin 4 → ℤ)
    (ha_pos : ∀ i, 0 < a i)
    (ha_inj : Function.Injective a)
    (hmod : ∀ i, q ∣ a i ^ 2 * b - k i ^ 2)
    (hdet : ∀ i j, i ≠ j → ∃ sig : ℤ, (sig = 1 ∨ sig = -1) ∧ (a i * k j - sig * a j * k i) ^ 2 = q ^ 2) :
    ∃ A B : Fin 4 → ℤ,
      (∀ i, A i ≠ 0) ∧
      Function.Injective (fun i => (A i, B i)) ∧
      (∀ i j, i ≠ j → ∃ R : Polynomial ℤ,
        (Polynomial.C (A i) * Polynomial.X + Polynomial.C (B i)) *
        (Polynomial.C (A j) * Polynomial.X + Polynomial.C (B j)) +
        (Polynomial.C (2 * (m : ℤ)) * Polynomial.X + Polynomial.C b) = R ^ 2) := by
  let A : Fin 4 → ℤ := fun i => d * a i ^ 2
  let B : Fin 4 → ℤ := fun i => (a i ^ 2 * b - k i ^ 2) / q
  have hqB : ∀ i, q * B i = a i ^ 2 * b - k i ^ 2 := fun i => Int.mul_ediv_cancel' (hmod i)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i
    have := ha_pos i
    positivity
  · intro i j hij
    have hAeq : d * a i ^ 2 = d * a j ^ 2 := congr_arg Prod.fst hij
    have hsq : a i ^ 2 = a j ^ 2 := mul_left_cancel₀ (ne_of_gt hd) hAeq
    have hai := ha_pos i
    have haj := ha_pos j
    have haeq : a i = a j := by nlinarith
    exact ha_inj haeq
  · intro i j hij
    obtain ⟨sig, hsig, hdet_ij⟩ := hdet i j hij
    have hsig2 : sig ^ 2 = 1 := by rcases hsig with rfl | rfl <;> norm_num
    have hcross : a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 - q ^ 2 = 2 * sig * a i * a j * k i * k j := by
      have h1 : (a i * k j - sig * a j * k i) ^ 2 =
          a i ^ 2 * k j ^ 2 - 2 * sig * a i * a j * k i * k j + sig ^ 2 * a j ^ 2 * k i ^ 2 := by
        ring
      rw [hsig2, one_mul] at h1
      linarith
    have hq2_id : q ^ 2 * (B i * B j + b) = (a i * a j * b - sig * k i * k j) ^ 2 := by
      calc q ^ 2 * (B i * B j + b)
          = (q * B i) * (q * B j) + q ^ 2 * b := by ring
        _ = (a i ^ 2 * b - k i ^ 2) * (a j ^ 2 * b - k j ^ 2) + q ^ 2 * b := by rw [hqB i, hqB j]
        _ = a i ^ 2 * a j ^ 2 * b ^ 2 - (a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 - q ^ 2) * b +
            k i ^ 2 * k j ^ 2 := by ring
        _ = a i ^ 2 * a j ^ 2 * b ^ 2 - (2 * sig * a i * a j * k i * k j) * b +
            sig ^ 2 * k i ^ 2 * k j ^ 2 := by rw [hcross, hsig2]; ring
        _ = (a i * a j * b - sig * k i * k j) ^ 2 := by ring
    have hq_dvd_s : q ∣ a i * a j * b - sig * k i * k j := by
      apply int_dvd_of_sq_dvd_sq
      exact ⟨B i * B j + b, hq2_id.symm⟩
    let s : ℤ := (a i * a j * b - sig * k i * k j) / q
    have hqs : q * s = a i * a j * b - sig * k i * k j := Int.mul_ediv_cancel' hq_dvd_s
    let r : ℤ := d * a i * a j
    refine ⟨Polynomial.C r * Polynomial.X + Polynomial.C s, coeffs_to_quad_eq_sq ?_ ?_ ?_⟩
    · simp only [A, r]; ring
    · apply mul_left_cancel₀ (ne_of_gt hq)
      calc q * (A i * B j + A j * B i + 2 * (m : ℤ))
          = q * (d * a i ^ 2 * B j + d * a j ^ 2 * B i + d * q) := by rw [← hdq]
        _ = d * (a i ^ 2 * (q * B j) + a j ^ 2 * (q * B i) + q ^ 2) := by ring
        _ = d * (a i ^ 2 * (a j ^ 2 * b - k j ^ 2) + a j ^ 2 * (a i ^ 2 * b - k i ^ 2) + q ^ 2) := by
              rw [hqB i, hqB j]
        _ = d * (2 * a i ^ 2 * a j ^ 2 * b - (a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 - q ^ 2)) := by
              ring
        _ = d * (2 * a i ^ 2 * a j ^ 2 * b - 2 * sig * a i * a j * k i * k j) := by rw [hcross]
        _ = 2 * d * a i * a j * (a i * a j * b - sig * k i * k j) := by ring
        _ = 2 * d * a i * a j * (q * s) := by rw [← hqs]
        _ = q * (2 * r * s) := by simp only [r]; ring
    · apply mul_left_cancel₀ (ne_of_gt (pow_pos hq 2))
      calc q ^ 2 * (B i * B j + b)
          = (a i * a j * b - sig * k i * k j) ^ 2 := hq2_id
        _ = (q * s) ^ 2 := by rw [← hqs]
        _ = q ^ 2 * s ^ 2 := by ring

private theorem from_concrete_row {m : ℕ} {b q d r : ℤ}
    (hd : 0 < d) (hq : 0 < q) (hdq : d * q = 2 * (m : ℤ))
    (hbr : b % q = r)
    (a k : Fin 4 → ℤ)
    (ha_pos : ∀ i, 0 < a i)
    (ha_inj : ∀ i j, a i = a j → i = j)
    (hmod_r : ∀ i, (a i ^ 2 * r - k i ^ 2) % q = 0)
    (hdet_ok : ∀ i j, i ≠ j →
      (a i * k j - a j * k i) ^ 2 = q ^ 2 ∨ (a i * k j + a j * k i) ^ 2 = q ^ 2) :
    ∃ A B : Fin 4 → ℤ,
      (∀ i, A i ≠ 0) ∧
      Function.Injective (fun i => (A i, B i)) ∧
      (∀ i j, i ≠ j → ∃ R : Polynomial ℤ,
        (Polynomial.C (A i) * Polynomial.X + Polynomial.C (B i)) *
        (Polynomial.C (A j) * Polynomial.X + Polynomial.C (B j)) +
        (Polynomial.C (2 * (m : ℤ)) * Polynomial.X + Polynomial.C b) = R ^ 2) := by
  apply from_row_to_quad hd hq hdq a k ha_pos ha_inj
  · intro i
    have hq_dvd_br : q ∣ b - r :=
      Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, ← hbr, Int.emod_emod, sub_self, Int.zero_emod])
    have hq_dvd_r : q ∣ a i ^ 2 * r - k i ^ 2 := Int.dvd_of_emod_eq_zero (hmod_r i)
    have hdiff : a i ^ 2 * b - k i ^ 2 = a i ^ 2 * (b - r) + (a i ^ 2 * r - k i ^ 2) := by ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_right hq_dvd_br _) hq_dvd_r
  · intro i j hij
    rcases hdet_ok i j hij with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa [neg_mul, sub_neg_eq_add] using h⟩

private theorem backward_dir {m : ℕ} (hm : 0 < m) (hdiv : 3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m ∨ 8 ∣ m) :
    ∀ b : ℤ, Int.gcd (2 * (m : ℤ)) b = 1 → (∃ z : ℤ, (2 * (m : ℤ)) ∣ b - z ^ 2) →
      ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i, B i)) ∧
        (∀ i j, i ≠ j → ∃ R : Polynomial ℤ,
          (Polynomial.C (A i) * Polynomial.X + Polynomial.C (B i)) *
          (Polynomial.C (A j) * Polynomial.X + Polynomial.C (B j)) +
          (Polynomial.C (2 * (m : ℤ)) * Polynomial.X + Polynomial.C b) = R ^ 2) := by
  intro b hgcd ⟨z, hz⟩
  have hprime_ndvd : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ 2 * (m : ℤ) → ¬ ((p : ℤ) ∣ b) := by
    intro p hp hp2m hpb
    have hdvd : p ∣ Int.gcd (2 * (m : ℤ)) b := by
      apply Nat.dvd_gcd
      · exact Int.natCast_dvd.1 hp2m
      · exact Int.natCast_dvd.1 hpb
    rw [hgcd] at hdvd
    exact hp.not_dvd_one hdvd
  rcases hdiv with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have ht : 0 < (t : ℤ) := by omega
    have h6 : (6 : ℤ) ∣ b - z ^ 2 := dvd_trans ⟨(t : ℤ), by push_cast; ring⟩ hz
    have h2b : ¬ ((2 : ℤ) ∣ b) := hprime_ndvd 2 Nat.prime_two ⟨3 * (t : ℤ), by push_cast; ring⟩
    have h3b : ¬ ((3 : ℤ) ∣ b) := hprime_ndvd 3 Nat.prime_three ⟨2 * (t : ℤ), by push_cast; ring⟩
    have hb6 : b % 6 = 1 := by
      rcases h6 with ⟨w, hw⟩
      have hsq : z ^ 2 % 6 = (z % 6) ^ 2 % 6 := by rw [pow_two, pow_two, Int.mul_emod]
      have hz6 : z % 6 = 0 ∨ z % 6 = 1 ∨ z % 6 = 2 ∨ z % 6 = 3 ∨ z % 6 = 4 ∨ z % 6 = 5 := by omega
      rcases hz6 with h | h | h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega
    exact from_concrete_row ht (by norm_num) (by push_cast; ring) hb6 ![4, 5, 1, 9] ![2, -1, 1, 3]
      (by decide) (by decide) (by decide) (by decide)
  · have ht : 0 < (t : ℤ) := by omega
    have h10 : (10 : ℤ) ∣ b - z ^ 2 := dvd_trans ⟨(t : ℤ), by push_cast; ring⟩ hz
    have h2b : ¬ ((2 : ℤ) ∣ b) := hprime_ndvd 2 Nat.prime_two ⟨5 * (t : ℤ), by push_cast; ring⟩
    have h5b : ¬ ((5 : ℤ) ∣ b) := hprime_ndvd 5 Nat.prime_five ⟨2 * (t : ℤ), by push_cast; ring⟩
    have hb10 : b % 10 = 1 ∨ b % 10 = 9 := by
      rcases h10 with ⟨w, hw⟩
      have hsq : z ^ 2 % 10 = (z % 10) ^ 2 % 10 := by rw [pow_two, pow_two, Int.mul_emod]
      have hz10 : z % 10 = 0 ∨ z % 10 = 1 ∨ z % 10 = 2 ∨ z % 10 = 3 ∨ z % 10 = 4 ∨
          z % 10 = 5 ∨ z % 10 = 6 ∨ z % 10 = 7 ∨ z % 10 = 8 ∨ z % 10 = 9 := by omega
      rcases hz10 with h | h | h | h | h | h | h | h | h | h <;>
        rw [h] at hsq <;> norm_num at hsq <;> omega
    rcases hb10 with hb1 | hb9
    · exact from_concrete_row ht (by norm_num) (by push_cast; ring) hb1 ![7, 8, 1, 15] ![3, -2, 1, 5]
        (by decide) (by decide) (by decide) (by decide)
    · exact from_concrete_row ht (by norm_num) (by push_cast; ring) hb9 ![2, 3, 1, 5] ![4, -1, 3, 5]
        (by decide) (by decide) (by decide) (by decide)
  · have ht : 0 < (t : ℤ) := by omega
    have h14 : (14 : ℤ) ∣ b - z ^ 2 := dvd_trans ⟨(t : ℤ), by push_cast; ring⟩ hz
    have h2b : ¬ ((2 : ℤ) ∣ b) := hprime_ndvd 2 Nat.prime_two ⟨7 * (t : ℤ), by push_cast; ring⟩
    have h7b : ¬ ((7 : ℤ) ∣ b) := hprime_ndvd 7 (by norm_num) ⟨2 * (t : ℤ), by push_cast; ring⟩
    have hb14 : b % 14 = 1 ∨ b % 14 = 9 ∨ b % 14 = 11 := by
      rcases h14 with ⟨w, hw⟩
      have hsq : z ^ 2 % 14 = (z % 14) ^ 2 % 14 := by rw [pow_two, pow_two, Int.mul_emod]
      have hz14 : z % 14 = 0 ∨ z % 14 = 1 ∨ z % 14 = 2 ∨ z % 14 = 3 ∨ z % 14 = 4 ∨
          z % 14 = 5 ∨ z % 14 = 6 ∨ z % 14 = 7 ∨ z % 14 = 8 ∨ z % 14 = 9 ∨
          z % 14 = 10 ∨ z % 14 = 11 ∨ z % 14 = 12 ∨ z % 14 = 13 := by omega
      rcases hz14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h] at hsq <;> norm_num at hsq <;> omega
    rcases hb14 with hb1 | hb9 | hb11
    · exact from_concrete_row ht (by norm_num) (by push_cast; ring) hb1 ![10, 11, 1, 21] ![4, -3, 1, 7]
        (by decide) (by decide) (by decide) (by decide)
    · exact from_concrete_row ht (by norm_num) (by push_cast; ring) hb9 ![3, 4, 1, 7] ![5, -2, 3, 7]
        (by decide) (by decide) (by decide) (by decide)
    · exact from_concrete_row ht (by norm_num) (by push_cast; ring) hb11 ![2, 5, 3, 7] ![4, 3, 1, 7]
        (by decide) (by decide) (by decide) (by decide)
  · have ht : 0 < (t : ℤ) := by omega
    have h16 : (16 : ℤ) ∣ b - z ^ 2 := dvd_trans ⟨(t : ℤ), by push_cast; ring⟩ hz
    have h2b : ¬ ((2 : ℤ) ∣ b) := hprime_ndvd 2 Nat.prime_two ⟨8 * (t : ℤ), by push_cast; ring⟩
    have hb16 : b % 16 = 1 ∨ b % 16 = 9 := by
      rcases h16 with ⟨w, hw⟩
      have hsq : z ^ 2 % 16 = (z % 16) ^ 2 % 16 := by rw [pow_two, pow_two, Int.mul_emod]
      have hz16 : z % 16 = 0 ∨ z % 16 = 1 ∨ z % 16 = 2 ∨ z % 16 = 3 ∨ z % 16 = 4 ∨
          z % 16 = 5 ∨ z % 16 = 6 ∨ z % 16 = 7 ∨ z % 16 = 8 ∨ z % 16 = 9 ∨
          z % 16 = 10 ∨ z % 16 = 11 ∨ z % 16 = 12 ∨ z % 16 = 13 ∨ z % 16 = 14 ∨
          z % 16 = 15 := by omega
      rcases hz16 with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
        rw [h] at hsq <;> norm_num at hsq <;> omega
    rcases hb16 with hb1 | hb9
    · exact from_concrete_row ht (by norm_num) (by push_cast; ring) hb1 ![5, 7, 2, 12] ![3, -1, 2, 4]
        (by decide) (by decide) (by decide) (by decide)
    · exact from_concrete_row ht (by norm_num) (by push_cast; ring) hb9 ![1, 3, 2, 4] ![5, 1, 6, 4]
        (by decide) (by decide) (by decide) (by decide)

private theorem quad_to_row {m : ℕ} (hm : 0 < m) {b : ℤ}
    {A B : Fin 4 → ℤ}
    (hA0 : ∀ i, A i ≠ 0)
    (hAB_inj : Function.Injective (fun i => (A i, B i)))
    (hsq : ∀ i j, i ≠ j → ∃ R : Polynomial ℤ,
      (Polynomial.C (A i) * Polynomial.X + Polynomial.C (B i)) *
      (Polynomial.C (A j) * Polynomial.X + Polynomial.C (B j)) +
      (Polynomial.C (2 * (m : ℤ)) * Polynomial.X + Polynomial.C b) = R ^ 2) :
    ∃ (q : ℤ) (a k : Fin 4 → ℤ),
      0 < q ∧ q ∣ 2 * (m : ℤ) ∧
      (∀ i, 0 < a i) ∧
      (∀ i, 0 ≤ k i) ∧
      (∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ a i) → False) ∧
      (∀ i, q ∣ a i ^ 2 * b - k i ^ 2) ∧
      (∀ i j, i ≠ j → (a i, k i ^ 2) ≠ (a j, k j ^ 2)) ∧
      (∀ i j, i ≠ j → (a i * k j - a j * k i) ^ 2 = q ^ 2 ∨ (a i * k j + a j * k i) ^ 2 = q ^ 2) := by
  have hcoeffs : ∀ i j, i ≠ j → ∃ r s : ℤ,
      A i * A j = r ^ 2 ∧ A i * B j + A j * B i + 2 * (m : ℤ) = 2 * r * s ∧ B i * B j + b = s ^ 2 := by
    intro i j hij
    obtain ⟨R, hR⟩ := hsq i j hij
    exact quad_eq_sq_coeffs (hA0 i) (hA0 j) R hR
  have hpos_sign : ∃ (A' B' : Fin 4 → ℤ),
      (∀ i, 0 < A' i) ∧
      Function.Injective (fun i => (A' i, B' i)) ∧
      (∀ i j, i ≠ j → ∃ r s : ℤ,
        A' i * A' j = r ^ 2 ∧ A' i * B' j + A' j * B' i + 2 * (m : ℤ) = 2 * r * s ∧
        B' i * B' j + b = s ^ 2) := by
    by_cases h0 : 0 < A 0
    · refine ⟨A, B, ?_, hAB_inj, hcoeffs⟩
      intro i
      by_cases hi : i = 0
      · simpa [hi] using h0
      · obtain ⟨r, _, hr, _⟩ := hcoeffs 0 i (Ne.symm hi)
        have hmul : 0 < A 0 * A i := by
          have hne : A 0 * A i ≠ 0 := mul_ne_zero (hA0 0) (hA0 i)
          have hnn : 0 ≤ A 0 * A i := by rw [hr]; exact sq_nonneg r
          exact lt_of_le_of_ne hnn hne.symm
        nlinarith
    · have h0neg : A 0 < 0 := lt_of_le_of_ne (le_of_not_gt h0) (hA0 0)
      refine ⟨fun i => -A i, fun i => -B i, ?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = 0
        · simp [hi]; linarith
        · obtain ⟨r, _, hr, _⟩ := hcoeffs 0 i (Ne.symm hi)
          have hmul : 0 < A 0 * A i := by
            have hne : A 0 * A i ≠ 0 := mul_ne_zero (hA0 0) (hA0 i)
            have hnn : 0 ≤ A 0 * A i := by rw [hr]; exact sq_nonneg r
            exact lt_of_le_of_ne hnn hne.symm
          nlinarith
      · intro i j hij
        apply hAB_inj
        simp only [Prod.mk.injEq, neg_inj] at hij ⊢
        exact hij
      · intro i j hij
        obtain ⟨r, s, h1, h2, h3⟩ := hcoeffs i j hij
        exact ⟨r, s, by linarith, by linarith, by linarith⟩
  clear hA0 hAB_inj hsq hcoeffs A B
  rcases hpos_sign with ⟨A, B, hA_pos, hAB_inj, hcoeffs⟩
  have hu_ex : ∀ i : Fin 4, ∃ u : ℤ, 0 < u ∧ A 0 * A i = u ^ 2 := by
    intro i
    by_cases hi : i = 0
    · exact ⟨A 0, hA_pos 0, by rw [hi]; ring⟩
    · obtain ⟨r, _, hr, _⟩ := hcoeffs 0 i (Ne.symm hi)
      have hr0 : r ≠ 0 := by
        intro h
        rw [h] at hr
        have := hA_pos 0
        have := hA_pos i
        nlinarith
      exact ⟨|r|, abs_pos.2 hr0, by rw [sq_abs]; exact hr⟩
  choose u hu_pos hu_sq using hu_ex
  let g : ℕ := Nat.gcd (Nat.gcd (u 0).natAbs (u 1).natAbs) (Nat.gcd (u 2).natAbs (u 3).natAbs)
  have hg_pos : 0 < g := by
    have h0 : 0 < (u 0).natAbs := Int.natAbs_pos.2 (ne_of_gt (hu_pos 0))
    have h1 : 0 < (u 1).natAbs := Int.natAbs_pos.2 (ne_of_gt (hu_pos 1))
    have h2 : 0 < (u 2).natAbs := Int.natAbs_pos.2 (ne_of_gt (hu_pos 2))
    have h3 : 0 < (u 3).natAbs := Int.natAbs_pos.2 (ne_of_gt (hu_pos 3))
    exact Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ h0)
  have hg_dvd : ∀ i : Fin 4, (g : ℤ) ∣ u i := by
    intro i
    have hnat : g ∣ (u i).natAbs := by
      fin_cases i
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    exact Int.natCast_dvd.2 hnat
  let a : Fin 4 → ℤ := fun i => u i / (g : ℤ)
  have hga : ∀ i, (g : ℤ) * a i = u i := fun i => Int.mul_ediv_cancel' (hg_dvd i)
  have ha_pos : ∀ i, 0 < a i := by
    intro i
    have h1 := hga i
    have h2 := hu_pos i
    have h3 : (0 : ℤ) < g := Nat.cast_pos.2 hg_pos
    nlinarith
  have ha_cop : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ a i) → False := by
    intro p hp hpa
    have hpu : ∀ i, p * g ∣ (u i).natAbs := by
      intro i
      have h1 : (p : ℤ) * (g : ℤ) ∣ u i := by
        rw [← hga i, mul_comm (p : ℤ) (g : ℤ)]
        exact mul_dvd_mul_left (g : ℤ) (hpa i)
      exact Int.natCast_dvd.1 (by simpa [Nat.cast_mul] using h1)
    have hpg : p * g ∣ g := by
      apply Nat.dvd_gcd
      · exact Nat.dvd_gcd (hpu 0) (hpu 1)
      · exact Nat.dvd_gcd (hpu 2) (hpu 3)
    rcases hpg with ⟨c, hc⟩
    have hp1 : p * c = 1 := by nlinarith
    have : p = 1 := Nat.eq_one_of_mul_eq_one_right hp1
    exact hp.ne_one this
  have hA0_dvd_g2 : A 0 ∣ (g : ℤ) ^ 2 := by
    have hdiv_all : ∀ i : Fin 4, A 0 ∣ (g : ℤ) ^ 2 * a i ^ 2 := by
      intro i
      refine ⟨A i, ?_⟩
      calc (g : ℤ) ^ 2 * a i ^ 2 = ((g : ℤ) * a i) ^ 2 := by ring
        _ = u i ^ 2 := by rw [hga i]
        _ = A 0 * A i := (hu_sq i).symm
    have hnat_div : ∀ i : Fin 4, (A 0).natAbs ∣ g ^ 2 * (a i).natAbs ^ 2 := by
      intro i
      have := Int.natAbs_dvd_natAbs.2 (hdiv_all i)
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hgcd_sq : Nat.gcd (Nat.gcd ((a 0).natAbs ^ 2) ((a 1).natAbs ^ 2))
        (Nat.gcd ((a 2).natAbs ^ 2) ((a 3).natAbs ^ 2)) = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      apply ha_cop p hp
      intro i
      have hpi2 : p ∣ (a i).natAbs ^ 2 := by
        fin_cases i
        · exact dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
        · exact dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
        · exact dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
        · exact dvd_trans hpdvd (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
      exact Int.natCast_dvd.2 (hp.dvd_of_dvd_pow hpi2)
    have hA0_nat : (A 0).natAbs ∣ g ^ 2 := by
      have h1 : (A 0).natAbs ∣ Nat.gcd (Nat.gcd (g ^ 2 * (a 0).natAbs ^ 2) (g ^ 2 * (a 1).natAbs ^ 2))
          (Nat.gcd (g ^ 2 * (a 2).natAbs ^ 2) (g ^ 2 * (a 3).natAbs ^ 2)) :=
        Nat.dvd_gcd (Nat.dvd_gcd (hnat_div 0) (hnat_div 1)) (Nat.dvd_gcd (hnat_div 2) (hnat_div 3))
      rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left, hgcd_sq, mul_one] at h1
      exact h1
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
    exact hA0_nat
  let d : ℤ := (g : ℤ) ^ 2 / A 0
  have hA0d : A 0 * d = (g : ℤ) ^ 2 := Int.mul_ediv_cancel' hA0_dvd_g2
  have hd_pos : 0 < d := by
    have h1 := hA_pos 0
    have h2 : (0 : ℤ) < (g : ℤ) ^ 2 := pow_pos (Nat.cast_pos.2 hg_pos) 2
    nlinarith
  have hAi_eq : ∀ i, A i = d * a i ^ 2 := by
    intro i
    apply mul_left_cancel₀ (ne_of_gt (hA_pos 0))
    calc A 0 * A i = u i ^ 2 := hu_sq i
      _ = ((g : ℤ) * a i) ^ 2 := by rw [hga i]
      _ = (g : ℤ) ^ 2 * a i ^ 2 := by ring
      _ = (A 0 * d) * a i ^ 2 := by rw [← hA0d]
      _ = A 0 * (d * a i ^ 2) := by ring
  have hpair_s : ∀ i j, i ≠ j → ∃ s : ℤ,
      d * a i ^ 2 * B j + d * a j ^ 2 * B i + 2 * (m : ℤ) = 2 * d * a i * a j * s ∧
      B i * B j + b = s ^ 2 := by
    intro i j hij
    obtain ⟨r, s, hr, hmid, hconst⟩ := hcoeffs i j hij
    rw [hAi_eq i, hAi_eq j] at hr hmid
    have hr_sq : r ^ 2 = (d * a i * a j) ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hr_sq with rfl | rfl
    · exact ⟨s, by linarith, hconst⟩
    · exact ⟨-s, by linarith, by linarith⟩
  have hd_dvd_2m : d ∣ 2 * (m : ℤ) := by
    obtain ⟨s, hmid, _⟩ := hpair_s 0 1 (by decide)
    refine ⟨2 * a 0 * a 1 * s - a 0 ^ 2 * B 1 - a 1 ^ 2 * B 0, ?_⟩
    linarith
  let q : ℤ := 2 * (m : ℤ) / d
  have hdq : d * q = 2 * (m : ℤ) := Int.mul_ediv_cancel' hd_dvd_2m
  have hq_pos : 0 < q := by
    have : (0 : ℤ) < 2 * (m : ℤ) := by omega
    nlinarith
  have hdisc : ∀ i j, i ≠ j →
      (a i ^ 2 * B j - a j ^ 2 * B i + q) ^ 2 = (2 * a j) ^ 2 * (a i ^ 2 * b - q * B i) := by
    intro i j hij
    obtain ⟨s, hmid, hconst⟩ := hpair_s i j hij
    have hmid' : a i ^ 2 * B j + a j ^ 2 * B i + q = 2 * a i * a j * s := by
      apply mul_left_cancel₀ (ne_of_gt hd_pos)
      linarith
    have hsq1 : (a i ^ 2 * B j + a j ^ 2 * B i + q) ^ 2 = 4 * a i ^ 2 * a j ^ 2 * (B i * B j + b) := by
      rw [hmid', hconst]; ring
    linarith
  have hk_ex : ∀ i : Fin 4, ∃ k : ℤ, 0 ≤ k ∧ k ^ 2 = a i ^ 2 * b - q * B i := by
    intro i
    let j : Fin 4 := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      by_cases h : i = 0
      · simp [j, h]
      · simp [j, h]
    have hd := hdisc i j hij
    have hdvd2 : (2 * a j) ∣ (a i ^ 2 * B j - a j ^ 2 * B i + q) := by
      apply int_dvd_of_sq_dvd_sq
      exact ⟨a i ^ 2 * b - q * B i, hd⟩
    rcases hdvd2 with ⟨t, ht⟩
    refine ⟨|t|, abs_nonneg t, ?_⟩
    rw [sq_abs]
    have h2aj : (2 * a j) ^ 2 ≠ 0 := by
      have := ha_pos j
      positivity
    apply mul_left_cancel₀ h2aj
    calc (2 * a j) ^ 2 * t ^ 2 = (2 * a j * t) ^ 2 := by ring
      _ = (a i ^ 2 * B j - a j ^ 2 * B i + q) ^ 2 := by rw [← ht]
      _ = (2 * a j) ^ 2 * (a i ^ 2 * b - q * B i) := hd
  choose k hk_nn hk_sq using hk_ex
  refine ⟨q, a, k, hq_pos, ⟨d, by linarith⟩, ha_pos, hk_nn, ha_cop, ?_, ?_, ?_⟩
  · intro i
    exact ⟨B i, by linarith [hk_sq i]⟩
  · intro i j hij heq
    have haeq : a i = a j := congr_arg Prod.fst heq
    have hkeq : k i ^ 2 = k j ^ 2 := congr_arg Prod.snd heq
    have hAeq : A i = A j := by rw [hAi_eq i, hAi_eq j, haeq]
    have hBeq : B i = B j := by
      apply mul_left_cancel₀ (ne_of_gt hq_pos)
      have h1 := hk_sq i
      have h2 := hk_sq j
      rw [haeq, hkeq] at h1
      linarith
    exact hij (hAB_inj (Prod.ext hAeq hBeq))
  · intro i j hij
    have hd := hdisc i j hij
    have hqBi : q * B i = a i ^ 2 * b - k i ^ 2 := by linarith [hk_sq i]
    have hqBj : q * B j = a j ^ 2 * b - k j ^ 2 := by linarith [hk_sq j]
    have hmulq2 : (-a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 + q ^ 2) ^ 2 =
        4 * a j ^ 2 * q ^ 2 * k i ^ 2 := by
      calc (-a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 + q ^ 2) ^ 2
          = (a i ^ 2 * (a j ^ 2 * b - k j ^ 2) - a j ^ 2 * (a i ^ 2 * b - k i ^ 2) + q ^ 2) ^ 2 := by ring
        _ = (a i ^ 2 * (q * B j) - a j ^ 2 * (q * B i) + q ^ 2) ^ 2 := by rw [hqBi, hqBj]
        _ = q ^ 2 * (a i ^ 2 * B j - a j ^ 2 * B i + q) ^ 2 := by ring
        _ = q ^ 2 * ((2 * a j) ^ 2 * (a i ^ 2 * b - q * B i)) := by rw [hd]
        _ = q ^ 2 * ((2 * a j) ^ 2 * k i ^ 2) := by rw [← hk_sq i]
        _ = 4 * a j ^ 2 * q ^ 2 * k i ^ 2 := by ring
    have hfac : ((a i * k j - a j * k i) ^ 2 - q ^ 2) * ((a i * k j + a j * k i) ^ 2 - q ^ 2) = 0 := by
      have hid : ((a i * k j - a j * k i) ^ 2 - q ^ 2) * ((a i * k j + a j * k i) ^ 2 - q ^ 2) =
          (-a i ^ 2 * k j ^ 2 + a j ^ 2 * k i ^ 2 + q ^ 2) ^ 2 - 4 * a j ^ 2 * q ^ 2 * k i ^ 2 := by ring
      rw [hid, hmulq2, sub_self]
    rcases mul_eq_zero.1 hfac with h1 | h2
    · exact Or.inl (sub_eq_zero.1 h1)
    · exact Or.inr (sub_eq_zero.1 h2)

private theorem case1_impossible {q a0 a1 a2 a3 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : ℤ}
    (hq : 0 < q) (ha0 : 0 < a0)
    (he01 : e01 = 1 ∨ e01 = -1) (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1) (he23 : e23 = 1 ∨ e23 = -1)
    (h01 : a0 * c1 - a1 * c0 = e01 * q)
    (h02 : a0 * c2 - a2 * c0 = e02 * q)
    (h03 : a0 * c3 - a3 * c0 = e03 * q)
    (h12 : a1 * c2 - a2 * c1 = e12 * q)
    (h13 : a1 * c3 - a3 * c1 = e13 * q)
    (h23 : a2 * c3 - a3 * c2 = e23 * q) : False := by
  have hA : e12 * a0 = e02 * a1 - e01 * a2 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e12 * a0) = a0 * (e12 * q) := by ring
      _ = a0 * (a1 * c2 - a2 * c1) := by rw [← h12]
      _ = a1 * (a0 * c2 - a2 * c0) - a2 * (a0 * c1 - a1 * c0) := by ring
      _ = a1 * (e02 * q) - a2 * (e01 * q) := by rw [h02, h01]
      _ = q * (e02 * a1 - e01 * a2) := by ring
  have hB : e13 * a0 = e03 * a1 - e01 * a3 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e13 * a0) = a0 * (e13 * q) := by ring
      _ = a0 * (a1 * c3 - a3 * c1) := by rw [← h13]
      _ = a1 * (a0 * c3 - a3 * c0) - a3 * (a0 * c1 - a1 * c0) := by ring
      _ = a1 * (e03 * q) - a3 * (e01 * q) := by rw [h03, h01]
      _ = q * (e03 * a1 - e01 * a3) := by ring
  have hC : e23 * a0 = e03 * a2 - e02 * a3 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e23 * a0) = a0 * (e23 * q) := by ring
      _ = a0 * (a2 * c3 - a3 * c2) := by rw [← h23]
      _ = a2 * (a0 * c3 - a3 * c0) - a3 * (a0 * c2 - a2 * c0) := by ring
      _ = a2 * (e03 * q) - a3 * (e02 * q) := by rw [h03, h02]
      _ = q * (e03 * a2 - e02 * a3) := by ring
  have hsum : (e03 * e12 - e02 * e13 + e01 * e23) * a0 = 0 := by
    calc (e03 * e12 - e02 * e13 + e01 * e23) * a0
        = e03 * (e12 * a0) - e02 * (e13 * a0) + e01 * (e23 * a0) := by ring
      _ = e03 * (e02 * a1 - e01 * a2) - e02 * (e03 * a1 - e01 * a3) +
          e01 * (e03 * a2 - e02 * a3) := by rw [hA, hB, hC]
      _ = 0 := by ring
  have hzero : e03 * e12 - e02 * e13 + e01 * e23 = 0 :=
    (mul_eq_zero.1 hsum).resolve_right (ne_of_gt ha0)
  rcases he01 with rfl | rfl <;> rcases he02 with rfl | rfl <;> rcases he03 with rfl | rfl <;>
    rcases he12 with rfl | rfl <;> rcases he13 with rfl | rfl <;> rcases he23 with rfl | rfl <;>
    omega

private theorem case3_eq_impossible {q a0 a1 a2 a3 c0 c1 c2 c3 e01 e02 e03 e12 e13 : ℤ}
    (_hq : 0 < q) (ha0 : 0 < a0) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (_he01 : e01 = 1 ∨ e01 = -1) (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1)
    (heq : a0 = a1)
    (hneq01 : (a0, c0 ^ 2) ≠ (a1, c1 ^ 2))
    (hneq23 : (a2, c2 ^ 2) ≠ (a3, c3 ^ 2))
    (h01 : a0 * c1 + a1 * c0 = e01 * q)
    (h02 : a0 * c2 + a2 * c0 = e02 * q)
    (h03 : a0 * c3 + a3 * c0 = e03 * q)
    (h12 : a1 * c2 + a2 * c1 = e12 * q)
    (h13 : a1 * c3 + a3 * c1 = e13 * q) : False := by
  subst heq
  have hc01 : c0 ≠ c1 := by
    intro h; exact hneq01 (by rw [h])
  have hsub2 : a2 * (c0 - c1) = (e02 - e12) * q := by linarith
  have hsub3 : a3 * (c0 - c1) = (e03 - e13) * q := by linarith
  have he2 : e12 = -e02 := by
    rcases he02 with rfl | rfl <;> rcases he12 with rfl | rfl
    · exfalso
      have h0 : a2 * (c0 - c1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> omega
    · rfl
    · rfl
    · exfalso
      have h0 : a2 * (c0 - c1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> omega
  have he3 : e13 = -e03 := by
    rcases he03 with rfl | rfl <;> rcases he13 with rfl | rfl
    · exfalso
      have h0 : a3 * (c0 - c1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> omega
    · rfl
    · rfl
    · exfalso
      have h0 : a3 * (c0 - c1) = 0 := by linarith
      rcases mul_eq_zero.1 h0 with h | h <;> omega
  have hsq2 : a2 ^ 2 * (c0 - c1) ^ 2 = 4 * q ^ 2 := by
    have : (e02 - e12) ^ 2 = 4 := by subst he2; rcases he02 with rfl | rfl <;> norm_num
    calc a2 ^ 2 * (c0 - c1) ^ 2 = (a2 * (c0 - c1)) ^ 2 := by ring
      _ = ((e02 - e12) * q) ^ 2 := by rw [hsub2]
      _ = (e02 - e12) ^ 2 * q ^ 2 := by ring
      _ = 4 * q ^ 2 := by rw [this]
  have hsq3 : a3 ^ 2 * (c0 - c1) ^ 2 = 4 * q ^ 2 := by
    have : (e03 - e13) ^ 2 = 4 := by subst he3; rcases he03 with rfl | rfl <;> norm_num
    calc a3 ^ 2 * (c0 - c1) ^ 2 = (a3 * (c0 - c1)) ^ 2 := by ring
      _ = ((e03 - e13) * q) ^ 2 := by rw [hsub3]
      _ = (e03 - e13) ^ 2 * q ^ 2 := by ring
      _ = 4 * q ^ 2 := by rw [this]
  have ha23 : a2 = a3 := by
    have hcpos : 0 < (c0 - c1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 hc01)
    have hsq_eq : a2 ^ 2 = a3 ^ 2 := by nlinarith
    nlinarith
  have hadd2 : 2 * a0 * c2 + a2 * (c0 + c1) = 0 := by rw [he2] at h12; linarith
  have hadd3 : 2 * a0 * c3 + a3 * (c0 + c1) = 0 := by rw [he3] at h13; linarith
  have hc23 : c2 = c3 := by
    rw [ha23] at hadd2
    nlinarith
  exact hneq23 (Prod.ext ha23 (by rw [hc23]))

private theorem case3_impossible {q a0 a1 a2 a3 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : ℤ}
    (hq : 0 < q) (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (he01 : e01 = 1 ∨ e01 = -1) (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1) (he23 : e23 = 1 ∨ e23 = -1)
    (hneq01 : (a0, c0 ^ 2) ≠ (a1, c1 ^ 2)) (hneq02 : (a0, c0 ^ 2) ≠ (a2, c2 ^ 2))
    (hneq03 : (a0, c0 ^ 2) ≠ (a3, c3 ^ 2)) (hneq12 : (a1, c1 ^ 2) ≠ (a2, c2 ^ 2))
    (hneq13 : (a1, c1 ^ 2) ≠ (a3, c3 ^ 2)) (hneq23 : (a2, c2 ^ 2) ≠ (a3, c3 ^ 2))
    (h01 : a0 * c1 + a1 * c0 = e01 * q)
    (h02 : a0 * c2 + a2 * c0 = e02 * q)
    (h03 : a0 * c3 + a3 * c0 = e03 * q)
    (h12 : a1 * c2 + a2 * c1 = e12 * q)
    (h13 : a1 * c3 + a3 * c1 = e13 * q)
    (h23 : a2 * c3 + a3 * c2 = e23 * q) : False := by
  have hS12 : e01 * a2 * a3 + e23 * a0 * a1 = e02 * a1 * a3 + e13 * a0 * a2 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e01 * a2 * a3 + e23 * a0 * a1)
        = a2 * a3 * (e01 * q) + a0 * a1 * (e23 * q) := by ring
      _ = a2 * a3 * (a0 * c1 + a1 * c0) + a0 * a1 * (a2 * c3 + a3 * c2) := by rw [← h01, ← h23]
      _ = a1 * a3 * (a0 * c2 + a2 * c0) + a0 * a2 * (a1 * c3 + a3 * c1) := by ring
      _ = a1 * a3 * (e02 * q) + a0 * a2 * (e13 * q) := by rw [h02, h13]
      _ = q * (e02 * a1 * a3 + e13 * a0 * a2) := by ring
  have hS13 : e01 * a2 * a3 + e23 * a0 * a1 = e03 * a1 * a2 + e12 * a0 * a3 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * (e01 * a2 * a3 + e23 * a0 * a1)
        = a2 * a3 * (e01 * q) + a0 * a1 * (e23 * q) := by ring
      _ = a2 * a3 * (a0 * c1 + a1 * c0) + a0 * a1 * (a2 * c3 + a3 * c2) := by rw [← h01, ← h23]
      _ = a1 * a2 * (a0 * c3 + a3 * c0) + a0 * a3 * (a1 * c2 + a2 * c1) := by ring
      _ = a1 * a2 * (e03 * q) + a0 * a3 * (e12 * q) := by rw [h03, h12]
      _ = q * (e03 * a1 * a2 + e12 * a0 * a3) := by ring
  have hS23 : e02 * a1 * a3 + e13 * a0 * a2 = e03 * a1 * a2 + e12 * a0 * a3 :=
    hS12.symm.trans hS13
  have hex_eq : a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a1 = a2 ∨ a1 = a3 ∨ a2 = a3 := by
    have hmul_pm : ∀ x y : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x * y = 1 ∨ x * y = -1) := by
      intro x y hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
    have hp1 := hmul_pm _ _ he01 he23
    have hp2 := hmul_pm _ _ he02 he13
    have hp3 := hmul_pm _ _ he03 he12
    have hpig : e01 * e23 = e02 * e13 ∨ e01 * e23 = e03 * e12 ∨ e02 * e13 = e03 * e12 := by
      rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;> rcases hp3 with h3 | h3 <;> omega
    have hfac_eq : ∀ {x y z w p1 p2 p3 p4 : ℤ},
        0 < x → 0 < y → 0 < z → 0 < w →
        (p1 = 1 ∨ p1 = -1) → (p2 = 1 ∨ p2 = -1) → (p3 = 1 ∨ p3 = -1) → (p4 = 1 ∨ p4 = -1) →
        p1 * p2 = p3 * p4 →
        p1 * x * y + p2 * z * w = p3 * z * y + p4 * x * w →
        x = z ∨ y = w := by
      intro x y z w p1 p2 p3 p4 hx hy hz hw h1 h2 h3 h4 hprod heq
      have h1sq : p1 ^ 2 = 1 := by rcases h1 with rfl | rfl <;> norm_num
      have hzero : (x - p1 * p3 * z) * (y - p1 * p4 * w) = 0 := by
        calc (x - p1 * p3 * z) * (y - p1 * p4 * w)
            = x * y - p1 * p4 * x * w - p1 * p3 * z * y + p1 ^ 2 * (p3 * p4) * z * w := by ring
          _ = p1 ^ 2 * x * y - p1 * p4 * x * w - p1 * p3 * z * y + p1 ^ 2 * (p1 * p2) * z * w := by
                rw [h1sq, ← hprod]; ring
          _ = p1 * (p1 * x * y + p2 * z * w - (p3 * z * y + p4 * x * w)) := by
                linear_combination (p1 * p2 * z * w) * h1sq
          _ = 0 := by rw [heq, sub_self, mul_zero]
      rcases mul_eq_zero.1 hzero with hL | hR
      · left
        rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;> linarith
      · right
        rcases h1 with rfl | rfl <;> rcases h4 with rfl | rfl <;> linarith
    rcases hpig with h | h | h
    · rcases hfac_eq ha2 ha3 ha1 ha0 he01 he23 he02 he13 h (by linarith) with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inl h1.symm)))
      · exact Or.inr (Or.inr (Or.inl h2.symm))
    · rcases hfac_eq ha3 ha2 ha1 ha0 he01 he23 he03 he12 h (by linarith) with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1.symm))))
      · exact Or.inr (Or.inl h2.symm)
    · rcases hfac_eq ha3 ha1 ha2 ha0 he02 he13 he03 he12 h (by linarith) with h1 | h2
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h1.symm))))
      · exact Or.inl h2.symm
  rcases hex_eq with h | h | h | h | h | h
  · exact case3_eq_impossible hq ha0 ha2 ha3 he01 he02 he03 he12 he13 h hneq01 hneq23 h01 h02 h03 h12 h13
  · exact case3_eq_impossible hq ha0 ha1 ha3 he02 he01 he03 he12 he23 h hneq02 hneq13
      h02 h01 h03 (by linarith) h23
  · exact case3_eq_impossible hq ha0 ha1 ha2 he03 he01 he02 he13 he23 h hneq03 hneq12
      h03 h01 h02 (by linarith) (by linarith)
  · exact case3_eq_impossible hq ha1 ha0 ha3 he12 he01 he13 he02 he23 h hneq12 hneq03
      h12 (by linarith) h13 (by linarith) h23
  · exact case3_eq_impossible hq ha1 ha0 ha2 he13 he01 he12 he03 he23 h hneq13 hneq02
      h13 (by linarith) h12 (by linarith) (by linarith)
  · exact case3_eq_impossible hq ha2 ha0 ha1 he23 he02 he12 he03 he13 h hneq23 hneq01
      h23 (by linarith) (by linarith) (by linarith) (by linarith)

private theorem case2_classify_ordered {q b a0 a1 a2 a3 c0 c1 c2 c3 e02 e03 e12 e13 e23 : ℤ}
    (hq : 0 < q) (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (ha01 : a0 ≤ a1) (ha23 : a2 ≤ a3)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a0 → (p : ℤ) ∣ a1 → (p : ℤ) ∣ a2 → (p : ℤ) ∣ a3 → False)
    (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1) (he23 : e23 = 1 ∨ e23 = -1)
    (hneq02 : (a0, c0 ^ 2) ≠ (a2, c2 ^ 2))
    (hneq23 : (a2, c2 ^ 2) ≠ (a3, c3 ^ 2))
    (hmod0 : q ∣ a0 ^ 2 * b - c0 ^ 2) (hmod1 : q ∣ a1 ^ 2 * b - c1 ^ 2)
    (hmod2 : q ∣ a2 ^ 2 * b - c2 ^ 2) (hmod3 : q ∣ a3 ^ 2 * b - c3 ^ 2)
    (h01 : a0 * c1 - a1 * c0 = q)
    (h02 : a0 * c2 - a2 * c0 = e02 * q)
    (h03 : a0 * c3 - a3 * c0 = e03 * q)
    (h12 : a1 * c2 - a2 * c1 = e12 * q)
    (h13 : a1 * c3 - a3 * c1 = e13 * q)
    (h23 : a2 * c3 + a3 * c2 = e23 * q) :
    ∃ (u v k0 k1 k2 k3 e : ℤ),
      0 < u ∧ u < v ∧ Int.gcd u v = 1 ∧ (e = 1 ∨ e = -1) ∧ (e = 1 → v ≠ 2 * u) ∧
      q ∣ u ^ 2 * b - k0 ^ 2 ∧ q ∣ v ^ 2 * b - k1 ^ 2 ∧
      q ∣ (v - u) ^ 2 * b - k2 ^ 2 ∧ q ∣ (v + u) ^ 2 * b - k3 ^ 2 ∧
      2 * (v ^ 2 - u ^ 2) * k0 = (e * u - 2 * v) * q ∧
      2 * (v ^ 2 - u ^ 2) * k1 = (e * v - 2 * u) * q ∧
      2 * (v + u) * k2 = (e + 2) * q ∧
      2 * (v - u) * k3 = (e - 2) * q := by
  have ha2_eq : a2 = e02 * a1 - e12 * a0 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * a2 = a2 * (a0 * c1 - a1 * c0) := by rw [h01]; ring
      _ = a1 * (a0 * c2 - a2 * c0) - a0 * (a1 * c2 - a2 * c1) := by ring
      _ = a1 * (e02 * q) - a0 * (e12 * q) := by rw [h02, h12]
      _ = q * (e02 * a1 - e12 * a0) := by ring
  have ha3_eq : a3 = e03 * a1 - e13 * a0 := by
    apply mul_left_cancel₀ (ne_of_gt hq)
    calc q * a3 = a3 * (a0 * c1 - a1 * c0) := by rw [h01]; ring
      _ = a1 * (a0 * c3 - a3 * c0) - a0 * (a1 * c3 - a3 * c1) := by ring
      _ = a1 * (e03 * q) - a0 * (e13 * q) := by rw [h03, h13]
      _ = q * (e03 * a1 - e13 * a0) := by ring
  have ha2_ne_a3 : a2 ≠ a3 := by
    intro h
    by_cases he : e02 = e03
    · have hc23 : c2 = c3 := by
        have : a0 * c2 = a0 * c3 := by rw [h, he] at h02; linarith
        exact mul_left_cancel₀ (ne_of_gt ha0) this
      exact hneq23 (Prod.ext h (by rw [hc23]))
    · rcases he02 with rfl | rfl <;> rcases he03 with rfl | rfl <;>
        rcases he12 with rfl | rfl <;> rcases he13 with rfl | rfl <;>
        first | exact he rfl | omega
  have hsigns : a0 < a1 ∧ e02 = 1 ∧ e12 = 1 ∧ e03 = 1 ∧ e13 = -1 := by
    rcases he02 with rfl | rfl <;> rcases he03 with rfl | rfl <;>
      rcases he12 with rfl | rfl <;> rcases he13 with rfl | rfl <;>
      omega
  rcases hsigns with ⟨hlt, rfl, rfl, rfl, rfl⟩
  have ha2_v : a2 = a1 - a0 := by linarith
  have ha3_v : a3 = a1 + a0 := by linarith
  have hgcd_uv : Int.gcd a0 a1 = 1 := by
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hp0 : (p : ℤ) ∣ a0 := dvd_trans (Int.natCast_dvd_natCast.2 hpdvd) (Int.gcd_dvd_left a0 a1)
    have hp1 : (p : ℤ) ∣ a1 := dvd_trans (Int.natCast_dvd_natCast.2 hpdvd) (Int.gcd_dvd_right a0 a1)
    have hp2 : (p : ℤ) ∣ a2 := by rw [ha2_v]; exact dvd_sub hp1 hp0
    have hp3 : (p : ℤ) ∣ a3 := by rw [ha3_v]; exact dvd_add hp1 hp0
    exact hcop p hp hp0 hp1 hp2 hp3
  have hc0_eq : 2 * (a1 ^ 2 - a0 ^ 2) * c0 = (e23 * a0 - 2 * a1) * q := by
    have hmul : (a1 - a0) * (a0 * c3) + (a1 + a0) * (a0 * c2) = a0 * (e23 * q) := by
      rw [← h23, ha2_v, ha3_v]; ring
    have hc2_e : a0 * c2 = (a1 - a0) * c0 + q := by rw [ha2_v] at h02; linarith
    have hc3_e : a0 * c3 = (a1 + a0) * c0 + q := by rw [ha3_v] at h03; linarith
    rw [hc2_e, hc3_e] at hmul
    linarith
  have hc1_eq : 2 * (a1 ^ 2 - a0 ^ 2) * c1 = (e23 * a1 - 2 * a0) * q := by
    apply mul_left_cancel₀ (ne_of_gt ha0)
    have h1 : a0 * c1 = a1 * c0 + q := by linarith
    calc a0 * (2 * (a1 ^ 2 - a0 ^ 2) * c1)
        = 2 * (a1 ^ 2 - a0 ^ 2) * (a0 * c1) := by ring
      _ = 2 * (a1 ^ 2 - a0 ^ 2) * (a1 * c0 + q) := by rw [h1]
      _ = a1 * (2 * (a1 ^ 2 - a0 ^ 2) * c0) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by ring
      _ = a1 * ((e23 * a0 - 2 * a1) * q) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by rw [hc0_eq]
      _ = a0 * ((e23 * a1 - 2 * a0) * q) := by ring
  have hc2_eq : 2 * (a1 + a0) * c2 = (e23 + 2) * q := by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos ha0 (sub_pos.2 hlt)))
    have h1 : a0 * c2 = (a1 - a0) * c0 + q := by rw [ha2_v] at h02; linarith
    calc a0 * (a1 - a0) * (2 * (a1 + a0) * c2)
        = 2 * (a1 ^ 2 - a0 ^ 2) * (a0 * c2) := by ring
      _ = 2 * (a1 ^ 2 - a0 ^ 2) * ((a1 - a0) * c0 + q) := by rw [h1]
      _ = (a1 - a0) * (2 * (a1 ^ 2 - a0 ^ 2) * c0) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by ring
      _ = (a1 - a0) * ((e23 * a0 - 2 * a1) * q) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by rw [hc0_eq]
      _ = a0 * (a1 - a0) * ((e23 + 2) * q) := by ring
  have hc3_eq : 2 * (a1 - a0) * c3 = (e23 - 2) * q := by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos ha0 (add_pos ha1 ha0)))
    have h1 : a0 * c3 = (a1 + a0) * c0 + q := by rw [ha3_v] at h03; linarith
    calc a0 * (a1 + a0) * (2 * (a1 - a0) * c3)
        = 2 * (a1 ^ 2 - a0 ^ 2) * (a0 * c3) := by ring
      _ = 2 * (a1 ^ 2 - a0 ^ 2) * ((a1 + a0) * c0 + q) := by rw [h1]
      _ = (a1 + a0) * (2 * (a1 ^ 2 - a0 ^ 2) * c0) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by ring
      _ = (a1 + a0) * ((e23 * a0 - 2 * a1) * q) + 2 * (a1 ^ 2 - a0 ^ 2) * q := by rw [hc0_eq]
      _ = a0 * (a1 + a0) * ((e23 - 2) * q) := by ring
  have hv_ne : e23 = 1 → a1 ≠ 2 * a0 := by
    intro he1 hv2
    rw [he1, hv2] at hc0_eq hc2_eq
    have h1 : 2 * a0 * c0 = -q := by nlinarith
    have h2 : 2 * a0 * c2 = q := by nlinarith
    have hc_neg : c0 = -c2 := by nlinarith
    have ha02 : a0 = a2 := by linarith
    exact hneq02 (Prod.ext ha02 (by rw [hc_neg]; ring))
  exact ⟨a0, a1, c0, c1, c2, c3, e23, ha0, hlt, hgcd_uv, he23, hv_ne,
    hmod0, hmod1, ha2_v ▸ hmod2, ha3_v ▸ hmod3, hc0_eq, hc1_eq, hc2_eq, hc3_eq⟩

private theorem case2_classify {q b a0 a1 a2 a3 c0 c1 c2 c3 e01 e02 e03 e12 e13 e23 : ℤ}
    (hq : 0 < q) (ha0 : 0 < a0) (ha1 : 0 < a1) (ha2 : 0 < a2) (ha3 : 0 < a3)
    (hcop : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a0 → (p : ℤ) ∣ a1 → (p : ℤ) ∣ a2 → (p : ℤ) ∣ a3 → False)
    (he01 : e01 = 1 ∨ e01 = -1) (he02 : e02 = 1 ∨ e02 = -1) (he03 : e03 = 1 ∨ e03 = -1)
    (he12 : e12 = 1 ∨ e12 = -1) (he13 : e13 = 1 ∨ e13 = -1) (he23 : e23 = 1 ∨ e23 = -1)
    (hneq02 : (a0, c0 ^ 2) ≠ (a2, c2 ^ 2)) (hneq03 : (a0, c0 ^ 2) ≠ (a3, c3 ^ 2))
    (hneq12 : (a1, c1 ^ 2) ≠ (a2, c2 ^ 2)) (hneq13 : (a1, c1 ^ 2) ≠ (a3, c3 ^ 2))
    (hneq23 : (a2, c2 ^ 2) ≠ (a3, c3 ^ 2))
    (hmod0 : q ∣ a0 ^ 2 * b - c0 ^ 2) (hmod1 : q ∣ a1 ^ 2 * b - c1 ^ 2)
    (hmod2 : q ∣ a2 ^ 2 * b - c2 ^ 2) (hmod3 : q ∣ a3 ^ 2 * b - c3 ^ 2)
    (h01 : a0 * c1 - a1 * c0 = e01 * q)
    (h02 : a0 * c2 - a2 * c0 = e02 * q)
    (h03 : a0 * c3 - a3 * c0 = e03 * q)
    (h12 : a1 * c2 - a2 * c1 = e12 * q)
    (h13 : a1 * c3 - a3 * c1 = e13 * q)
    (h23 : a2 * c3 + a3 * c2 = e23 * q) :
    ∃ (u v k0 k1 k2 k3 e : ℤ),
      0 < u ∧ u < v ∧ Int.gcd u v = 1 ∧ (e = 1 ∨ e = -1) ∧ (e = 1 → v ≠ 2 * u) ∧
      q ∣ u ^ 2 * b - k0 ^ 2 ∧ q ∣ v ^ 2 * b - k1 ^ 2 ∧
      q ∣ (v - u) ^ 2 * b - k2 ^ 2 ∧ q ∣ (v + u) ^ 2 * b - k3 ^ 2 ∧
      2 * (v ^ 2 - u ^ 2) * k0 = (e * u - 2 * v) * q ∧
      2 * (v ^ 2 - u ^ 2) * k1 = (e * v - 2 * u) * q ∧
      2 * (v + u) * k2 = (e + 2) * q ∧
      2 * (v - u) * k3 = (e - 2) * q := by
  have hneg : ∀ (e : ℤ), (e = 1 ∨ e = -1) → (-e = 1 ∨ -e = -1) := by
    intro e h; rcases h with rfl | rfl <;> omega
  -- First normalize e01 = 1 by multiplying all c by e01
  let c0' := e01 * c0; let c1' := e01 * c1; let c2' := e01 * c2; let c3' := e01 * c3
  have he01_sq : e01 ^ 2 = 1 := by rcases he01 with rfl | rfl <;> norm_num
  have hcsq : ∀ x : ℤ, (e01 * x) ^ 2 = x ^ 2 := fun x => by
    calc (e01 * x) ^ 2 = e01 ^ 2 * x ^ 2 := by ring
      _ = x ^ 2 := by rw [he01_sq, one_mul]
  have hmul_sign : ∀ x : ℤ, (x = 1 ∨ x = -1) → (e01 * x = 1 ∨ e01 * x = -1) := by
    intro x hx; rcases he01 with rfl | rfl <;> rcases hx with rfl | rfl <;> norm_num
  have h01' : a0 * c1' - a1 * c0' = q := by
    calc a0 * c1' - a1 * c0' = e01 * (a0 * c1 - a1 * c0) := by simp only [c0', c1']; ring
      _ = e01 * (e01 * q) := by rw [h01]
      _ = e01 ^ 2 * q := by ring
      _ = q := by rw [he01_sq, one_mul]
  have h02' : a0 * c2' - a2 * c0' = (e01 * e02) * q := by
    calc a0 * c2' - a2 * c0' = e01 * (a0 * c2 - a2 * c0) := by simp only [c0', c2']; ring
      _ = (e01 * e02) * q := by rw [h02]; ring
  have h03' : a0 * c3' - a3 * c0' = (e01 * e03) * q := by
    calc a0 * c3' - a3 * c0' = e01 * (a0 * c3 - a3 * c0) := by simp only [c0', c3']; ring
      _ = (e01 * e03) * q := by rw [h03]; ring
  have h12' : a1 * c2' - a2 * c1' = (e01 * e12) * q := by
    calc a1 * c2' - a2 * c1' = e01 * (a1 * c2 - a2 * c1) := by simp only [c1', c2']; ring
      _ = (e01 * e12) * q := by rw [h12]; ring
  have h13' : a1 * c3' - a3 * c1' = (e01 * e13) * q := by
    calc a1 * c3' - a3 * c1' = e01 * (a1 * c3 - a3 * c1) := by simp only [c1', c3']; ring
      _ = (e01 * e13) * q := by rw [h13]; ring
  have h23' : a2 * c3' + a3 * c2' = (e01 * e23) * q := by
    calc a2 * c3' + a3 * c2' = e01 * (a2 * c3 + a3 * c2) := by simp only [c2', c3']; ring
      _ = (e01 * e23) * q := by rw [h23]; ring
  have hm0 : q ∣ a0 ^ 2 * b - c0' ^ 2 := by simpa [c0', hcsq] using hmod0
  have hm1 : q ∣ a1 ^ 2 * b - c1' ^ 2 := by simpa [c1', hcsq] using hmod1
  have hm2 : q ∣ a2 ^ 2 * b - c2' ^ 2 := by simpa [c2', hcsq] using hmod2
  have hm3 : q ∣ a3 ^ 2 * b - c3' ^ 2 := by simpa [c3', hcsq] using hmod3
  have hn02 : (a0, c0' ^ 2) ≠ (a2, c2' ^ 2) := by simpa [c0', c2', hcsq] using hneq02
  have hn03 : (a0, c0' ^ 2) ≠ (a3, c3' ^ 2) := by simpa [c0', c3', hcsq] using hneq03
  have hn12 : (a1, c1' ^ 2) ≠ (a2, c2' ^ 2) := by simpa [c1', c2', hcsq] using hneq12
  have hn13 : (a1, c1' ^ 2) ≠ (a3, c3' ^ 2) := by simpa [c1', c3', hcsq] using hneq13
  have hn23 : (a2, c2' ^ 2) ≠ (a3, c3' ^ 2) := by simpa [c2', c3', hcsq] using hneq23
  rcases le_total a0 a1 with h01_le | h10_le <;> rcases le_total a2 a3 with h23_le | h32_le
  · exact case2_classify_ordered hq ha0 ha1 ha2 ha3 h01_le h23_le hcop
      (hmul_sign _ he02) (hmul_sign _ he03) (hmul_sign _ he12) (hmul_sign _ he13)
      (hmul_sign _ he23) hn02 hn23 hm0 hm1 hm2 hm3 h01' h02' h03' h12' h13' h23'
  · exact case2_classify_ordered hq ha0 ha1 ha3 ha2 h01_le h32_le
      (fun p hp p0 p1 p3 p2 => hcop p hp p0 p1 p2 p3)
      (hmul_sign _ he03) (hmul_sign _ he02) (hmul_sign _ he13) (hmul_sign _ he12)
      (hmul_sign _ he23) hn03 hn23.symm hm0 hm1 hm3 hm2 h01' h03' h02' h13' h12' (by linarith)
  · exact case2_classify_ordered (c0 := -c1') (c1 := -c0') (c2 := -c2') (c3 := -c3')
      hq ha1 ha0 ha2 ha3 h10_le h23_le
      (fun p hp p1 p0 p2 p3 => hcop p hp p0 p1 p2 p3)
      (hneg _ (hmul_sign _ he12)) (hneg _ (hmul_sign _ he13))
      (hneg _ (hmul_sign _ he02)) (hneg _ (hmul_sign _ he03))
      (hneg _ (hmul_sign _ he23))
      (by simpa [neg_sq] using hn12) (by simpa [neg_sq] using hn23)
      (by simpa [neg_sq] using hm1) (by simpa [neg_sq] using hm0)
      (by simpa [neg_sq] using hm2) (by simpa [neg_sq] using hm3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · exact case2_classify_ordered (c0 := -c1') (c1 := -c0') (c2 := -c3') (c3 := -c2')
      hq ha1 ha0 ha3 ha2 h10_le h32_le
      (fun p hp p1 p0 p3 p2 => hcop p hp p0 p1 p2 p3)
      (hneg _ (hmul_sign _ he13)) (hneg _ (hmul_sign _ he12))
      (hneg _ (hmul_sign _ he03)) (hneg _ (hmul_sign _ he02))
      (hneg _ (hmul_sign _ he23))
      (by simpa [neg_sq] using hn13) (by simpa [neg_sq] using hn23.symm)
      (by simpa [neg_sq] using hm1) (by simpa [neg_sq] using hm0)
      (by simpa [neg_sq] using hm3) (by simpa [neg_sq] using hm2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)

private theorem row_criterion {q b : ℤ} {a k : Fin 4 → ℤ}
    (hq : 0 < q)
    (ha_pos : ∀ i, 0 < a i)
    (ha_cop : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ a i) → False)
    (hmod : ∀ i, q ∣ a i ^ 2 * b - k i ^ 2)
    (hneq : ∀ i j, i ≠ j → (a i, k i ^ 2) ≠ (a j, k j ^ 2))
    (hdet : ∀ i j, i ≠ j → (a i * k j - a j * k i) ^ 2 = q ^ 2 ∨ (a i * k j + a j * k i) ^ 2 = q ^ 2) :
    ∃ (u v k0 k1 k2 k3 e : ℤ),
      0 < u ∧ u < v ∧ Int.gcd u v = 1 ∧ (e = 1 ∨ e = -1) ∧ (e = 1 → v ≠ 2 * u) ∧
      q ∣ u ^ 2 * b - k0 ^ 2 ∧ q ∣ v ^ 2 * b - k1 ^ 2 ∧
      q ∣ (v - u) ^ 2 * b - k2 ^ 2 ∧ q ∣ (v + u) ^ 2 * b - k3 ^ 2 ∧
      2 * (v ^ 2 - u ^ 2) * k0 = (e * u - 2 * v) * q ∧
      2 * (v ^ 2 - u ^ 2) * k1 = (e * v - 2 * u) * q ∧
      2 * (v + u) * k2 = (e + 2) * q ∧
      2 * (v - u) * k3 = (e - 2) * q := by
  have hex_se : ∀ i j : Fin 4, i ≠ j → ∃ s e : ℤ,
      (s = 1 ∨ s = -1) ∧ (e = 1 ∨ e = -1) ∧ a i * k j - s * a j * k i = e * q := by
    intro i j hij
    rcases hdet i j hij with h | h
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
      · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by linarith⟩
      · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by linarith⟩
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h1 | h1
      · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by linarith⟩
      · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by linarith⟩
  obtain ⟨s01, e01, hs01, he01, h01⟩ := hex_se 0 1 (by decide)
  obtain ⟨s02, e02, hs02, he02, h02⟩ := hex_se 0 2 (by decide)
  obtain ⟨s03, e03, hs03, he03, h03⟩ := hex_se 0 3 (by decide)
  obtain ⟨s12, e12, hs12, he12, h12⟩ := hex_se 1 2 (by decide)
  obtain ⟨s13, e13, hs13, he13, h13⟩ := hex_se 1 3 (by decide)
  obtain ⟨s23, e23, hs23, he23, h23⟩ := hex_se 2 3 (by decide)
  let c0 : ℤ := k 0
  let c1 : ℤ := s01 * k 1
  let c2 : ℤ := s02 * k 2
  let c3 : ℤ := s03 * k 3
  have hs01_sq : s01 ^ 2 = 1 := by rcases hs01 with rfl | rfl <;> norm_num
  have hs02_sq : s02 ^ 2 = 1 := by rcases hs02 with rfl | rfl <;> norm_num
  have hs03_sq : s03 ^ 2 = 1 := by rcases hs03 with rfl | rfl <;> norm_num
  have hc1_sq : c1 ^ 2 = k 1 ^ 2 := by simp only [c1]; rw [mul_pow, hs01_sq, one_mul]
  have hc2_sq : c2 ^ 2 = k 2 ^ 2 := by simp only [c2]; rw [mul_pow, hs02_sq, one_mul]
  have hc3_sq : c3 ^ 2 = k 3 ^ 2 := by simp only [c3]; rw [mul_pow, hs03_sq, one_mul]
  have hmul_s : ∀ x y : ℤ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → (x * y = 1 ∨ x * y = -1) := by
    intro x y hx hy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num
  have hneg_s : ∀ x : ℤ, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
    intro x hx; rcases hx with rfl | rfl <;> norm_num
  let f01 := s01 * e01; let f02 := s02 * e02; let f03 := s03 * e03
  let f12 := s02 * e12; let f13 := s03 * e13; let f23 := s03 * e23
  have hf01 : f01 = 1 ∨ f01 = -1 := hmul_s _ _ hs01 he01
  have hf02 : f02 = 1 ∨ f02 = -1 := hmul_s _ _ hs02 he02
  have hf03 : f03 = 1 ∨ f03 = -1 := hmul_s _ _ hs03 he03
  have hf12 : f12 = 1 ∨ f12 = -1 := hmul_s _ _ hs02 he12
  have hf13 : f13 = 1 ∨ f13 = -1 := hmul_s _ _ hs03 he13
  have hf23 : f23 = 1 ∨ f23 = -1 := hmul_s _ _ hs03 he23
  let t12 := s01 * s02 * s12
  let t13 := s01 * s03 * s13
  let t23 := s02 * s03 * s23
  have ht12 : t12 = 1 ∨ t12 = -1 := hmul_s _ _ (hmul_s _ _ hs01 hs02) hs12
  have ht13 : t13 = 1 ∨ t13 = -1 := hmul_s _ _ (hmul_s _ _ hs01 hs03) hs13
  have ht23 : t23 = 1 ∨ t23 = -1 := hmul_s _ _ (hmul_s _ _ hs02 hs03) hs23
  have g01 : a 0 * c1 - a 1 * c0 = f01 * q := by
    calc a 0 * c1 - a 1 * c0 = s01 * (a 0 * k 1 - s01 * a 1 * k 0) := by
          simp only [c0, c1]; rcases hs01 with rfl | rfl <;> ring
      _ = f01 * q := by rw [h01]; simp only [f01]; ring
  have g02 : a 0 * c2 - a 2 * c0 = f02 * q := by
    calc a 0 * c2 - a 2 * c0 = s02 * (a 0 * k 2 - s02 * a 2 * k 0) := by
          simp only [c0, c2]; rcases hs02 with rfl | rfl <;> ring
      _ = f02 * q := by rw [h02]; simp only [f02]; ring
  have g03 : a 0 * c3 - a 3 * c0 = f03 * q := by
    calc a 0 * c3 - a 3 * c0 = s03 * (a 0 * k 3 - s03 * a 3 * k 0) := by
          simp only [c0, c3]; rcases hs03 with rfl | rfl <;> ring
      _ = f03 * q := by rw [h03]; simp only [f03]; ring
  have g12 : a 1 * c2 - t12 * a 2 * c1 = f12 * q := by
    calc a 1 * c2 - t12 * a 2 * c1 = s02 * (a 1 * k 2 - s12 * a 2 * k 1) := by
          simp only [c1, c2, t12]; rcases hs01 with rfl | rfl <;> ring
      _ = f12 * q := by rw [h12]; simp only [f12]; ring
  have g13 : a 1 * c3 - t13 * a 3 * c1 = f13 * q := by
    calc a 1 * c3 - t13 * a 3 * c1 = s03 * (a 1 * k 3 - s13 * a 3 * k 1) := by
          simp only [c1, c3, t13]; rcases hs01 with rfl | rfl <;> ring
      _ = f13 * q := by rw [h13]; simp only [f13]; ring
  have g23 : a 2 * c3 - t23 * a 3 * c2 = f23 * q := by
    calc a 2 * c3 - t23 * a 3 * c2 = s03 * (a 2 * k 3 - s23 * a 3 * k 2) := by
          simp only [c2, c3, t23]; rcases hs02 with rfl | rfl <;> ring
      _ = f23 * q := by rw [h23]; simp only [f23]; ring
  have hcop4 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ a 0 → (p : ℤ) ∣ a 1 → (p : ℤ) ∣ a 2 → (p : ℤ) ∣ a 3 → False := by
    intro p hp p0 p1 p2 p3
    apply ha_cop p hp
    intro i; fin_cases i <;> assumption
  have hm0 : q ∣ a 0 ^ 2 * b - c0 ^ 2 := hmod 0
  have hm1 : q ∣ a 1 ^ 2 * b - c1 ^ 2 := by rw [hc1_sq]; exact hmod 1
  have hm2 : q ∣ a 2 ^ 2 * b - c2 ^ 2 := by rw [hc2_sq]; exact hmod 2
  have hm3 : q ∣ a 3 ^ 2 * b - c3 ^ 2 := by rw [hc3_sq]; exact hmod 3
  have hn01 : (a 0, c0 ^ 2) ≠ (a 1, c1 ^ 2) := by rw [hc1_sq]; exact hneq 0 1 (by decide)
  have hn02 : (a 0, c0 ^ 2) ≠ (a 2, c2 ^ 2) := by rw [hc2_sq]; exact hneq 0 2 (by decide)
  have hn03 : (a 0, c0 ^ 2) ≠ (a 3, c3 ^ 2) := by rw [hc3_sq]; exact hneq 0 3 (by decide)
  have hn12 : (a 1, c1 ^ 2) ≠ (a 2, c2 ^ 2) := by rw [hc1_sq, hc2_sq]; exact hneq 1 2 (by decide)
  have hn13 : (a 1, c1 ^ 2) ≠ (a 3, c3 ^ 2) := by rw [hc1_sq, hc3_sq]; exact hneq 1 3 (by decide)
  have hn23 : (a 2, c2 ^ 2) ≠ (a 3, c3 ^ 2) := by rw [hc2_sq, hc3_sq]; exact hneq 2 3 (by decide)
  rcases ht12 with ht12 | ht12 <;> rcases ht13 with ht13 | ht13 <;> rcases ht23 with ht23 | ht23
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact False.elim (case1_impossible hq (ha_pos 0) hf01 hf02 hf03 hf12 hf13 hf23
      g01 g02 g03 (by linarith) (by linarith) (by linarith))
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify hq (ha_pos 0) (ha_pos 1) (ha_pos 2) (ha_pos 3) hcop4
      hf01 hf02 hf03 hf12 hf13 hf23 hn02 hn03 hn12 hn13 hn23 hm0 hm1 hm2 hm3
      g01 g02 g03 (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify hq (ha_pos 0) (ha_pos 2) (ha_pos 1) (ha_pos 3)
      (fun p hp p0 p2 p1 p3 => hcop4 p hp p0 p1 p2 p3)
      hf02 hf01 hf03 (hneg_s _ hf12) hf23 hf13 hn01 hn03 hn12.symm hn23 hn13 hm0 hm2 hm1 hm3
      g02 g01 g03 (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify (c0 := c1) (c1 := c2) (c2 := c0) (c3 := -c3)
      hq (ha_pos 1) (ha_pos 2) (ha_pos 0) (ha_pos 3)
      (fun p hp p1 p2 p0 p3 => hcop4 p hp p0 p1 p2 p3)
      hf12 (hneg_s _ hf01) (hneg_s _ hf13) (hneg_s _ hf02) (hneg_s _ hf23) (hneg_s _ hf03)
      hn01.symm (by simpa [neg_sq] using hn13) hn02.symm (by simpa [neg_sq] using hn23)
      (by simpa [neg_sq] using hn03)
      hm1 hm2 hm0 (by simpa [neg_sq] using hm3)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify (c0 := c0) (c1 := c3) (c2 := c1) (c3 := c2)
      hq (ha_pos 0) (ha_pos 3) (ha_pos 1) (ha_pos 2)
      (fun p hp p0 p3 p1 p2 => hcop4 p hp p0 p1 p2 p3)
      hf03 hf01 hf02 (hneg_s _ hf13) (hneg_s _ hf23) hf12 hn01 hn02 hn13.symm hn23.symm hn12
      hm0 hm3 hm1 hm2
      g03 g01 g02 (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify (c0 := c1) (c1 := c3) (c2 := c0) (c3 := -c2)
      hq (ha_pos 1) (ha_pos 3) (ha_pos 0) (ha_pos 2)
      (fun p hp p1 p3 p0 p2 => hcop4 p hp p0 p1 p2 p3)
      hf13 (hneg_s _ hf01) (hneg_s _ hf12) (hneg_s _ hf03) (hneg_s _ hf23) (hneg_s _ hf02)
      hn01.symm (by simpa [neg_sq] using hn12) hn03.symm (by simpa [neg_sq] using hn23.symm)
      (by simpa [neg_sq] using hn02)
      hm1 hm3 hm0 (by simpa [neg_sq] using hm2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact case2_classify (c0 := c2) (c1 := c3) (c2 := c0) (c3 := -c1)
      hq (ha_pos 2) (ha_pos 3) (ha_pos 0) (ha_pos 1)
      (fun p hp p2 p3 p0 p1 => hcop4 p hp p0 p1 p2 p3)
      hf23 (hneg_s _ hf02) (hneg_s _ hf12) (hneg_s _ hf03) (hneg_s _ hf13) (hneg_s _ hf01)
      hn02.symm (by simpa [neg_sq] using hn12.symm) hn03.symm (by simpa [neg_sq] using hn13.symm)
      (by simpa [neg_sq] using hn01)
      hm2 hm3 hm0 (by simpa [neg_sq] using hm1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · rw [ht12] at g12; rw [ht13] at g13; rw [ht23] at g23
    exact False.elim (case3_impossible (c0 := -c0) (c1 := c1) (c2 := c2) (c3 := c3)
      hq (ha_pos 0) (ha_pos 1) (ha_pos 2) (ha_pos 3)
      hf01 hf02 hf03 hf12 hf13 hf23
      (by simpa [neg_sq] using hn01) (by simpa [neg_sq] using hn02) (by simpa [neg_sq] using hn03)
      hn12 hn13 hn23
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))

private theorem dvd_25_not_5 {c : ℤ} (hc : 0 < c) (h25 : c ∣ 25) (h5 : ¬ ((5 : ℤ) ∣ c)) : c = 1 := by
  rcases h25 with ⟨r, hr⟩
  have hr1 : 1 ≤ r := by nlinarith
  have hle : c ≤ 25 := by nlinarith
  interval_cases c <;> omega

private theorem dvd_24_not_3_ge_2 {w : ℤ} (hw : 2 ≤ w) (h24 : w ∣ 24) (h3 : ¬ ((3 : ℤ) ∣ w)) :
    w = 2 ∨ w = 4 ∨ w = 8 := by
  rcases h24 with ⟨r, hr⟩
  have hr1 : 1 ≤ r := by nlinarith
  have hle : w ≤ 24 := by nlinarith
  interval_cases w <;> omega

private theorem dvd_32_ge_5 {x : ℤ} (hx : 5 ≤ x) (h32 : x ∣ 32) : (8 : ℤ) ∣ x := by
  rcases h32 with ⟨r, hr⟩
  have hr1 : 1 ≤ r := by nlinarith
  have hle : x ≤ 32 := by nlinarith
  interval_cases x <;> omega

private theorem dvd_16_ge_3 {x : ℤ} (hx : 3 ≤ x) (h16 : x ∣ 16) : (4 : ℤ) ∣ x := by
  rcases h16 with ⟨r, hr⟩
  have hr1 : 1 ≤ r := by nlinarith
  have hle : x ≤ 16 := by nlinarith
  interval_cases x <;> omega

private theorem dvd_24_not_3_ge_3 {x : ℤ} (hx : 3 ≤ x) (h24 : x ∣ 24) (h3 : ¬ ((3 : ℤ) ∣ x)) :
    (4 : ℤ) ∣ x := by
  rcases h24 with ⟨r, hr⟩
  have hr1 : 1 ≤ r := by nlinarith
  have hle : x ≤ 24 := by nlinarith
  interval_cases x <;> omega

private theorem forward_25_contradiction {m : ℕ} {q u v k0 k1 k2 k3 e : ℤ}
    (hm3 : ¬ (3 ∣ m)) (hm5 : ¬ (5 ∣ m)) (hm7 : ¬ (7 ∣ m)) (hm8 : ¬ (8 ∣ m))
    (hq_pos : 0 < q) (hq_dvd : q ∣ 2 * (m : ℤ))
    (hu : 0 < u) (huv : u < v) (hcop : Int.gcd u v = 1)
    (he : e = 1 ∨ e = -1) (hv_ne : e = 1 → v ≠ 2 * u)
    (hm0 : q ∣ u ^ 2 * 25 - k0 ^ 2) (hm1 : q ∣ v ^ 2 * 25 - k1 ^ 2)
    (hm2 : q ∣ (v - u) ^ 2 * 25 - k2 ^ 2) (_hm3' : q ∣ (v + u) ^ 2 * 25 - k3 ^ 2)
    (hk0 : 2 * (v ^ 2 - u ^ 2) * k0 = (e * u - 2 * v) * q)
    (hk1 : 2 * (v ^ 2 - u ^ 2) * k1 = (e * v - 2 * u) * q)
    (hk2 : 2 * (v + u) * k2 = (e + 2) * q)
    (_hk3 : 2 * (v - u) * k3 = (e - 2) * q) : False := by
  have hq3 : ¬ ((3 : ℤ) ∣ q) := by
    intro h
    have h1 : (3 : ℤ) ∣ 2 * (m : ℤ) := dvd_trans h hq_dvd
    have h2 : 3 ∣ 2 * m := Int.natCast_dvd_natCast.1 (by simpa using h1)
    exact hm3 ((by norm_num : Nat.Coprime 3 2).dvd_of_dvd_mul_left h2)
  have hq5 : ¬ ((5 : ℤ) ∣ q) := by
    intro h
    have h1 : (5 : ℤ) ∣ 2 * (m : ℤ) := dvd_trans h hq_dvd
    have h2 : 5 ∣ 2 * m := Int.natCast_dvd_natCast.1 (by simpa using h1)
    exact hm5 ((by norm_num : Nat.Coprime 5 2).dvd_of_dvd_mul_left h2)
  have hq7 : ¬ ((7 : ℤ) ∣ q) := by
    intro h
    have h1 : (7 : ℤ) ∣ 2 * (m : ℤ) := dvd_trans h hq_dvd
    have h2 : 7 ∣ 2 * m := Int.natCast_dvd_natCast.1 (by simpa using h1)
    exact hm7 ((by norm_num : Nat.Coprime 7 2).dvd_of_dvd_mul_left h2)
  have hq16 : ¬ ((16 : ℤ) ∣ q) := by
    intro h
    have h1 : (16 : ℤ) ∣ 2 * (m : ℤ) := dvd_trans h hq_dvd
    have h2 : (8 : ℤ) ∣ (m : ℤ) := by
      rcases h1 with ⟨c, hc⟩
      exact ⟨c, by linarith⟩
    exact hm8 (Int.natCast_dvd_natCast.1 h2)
  set D : ℤ := 2 * (v ^ 2 - u ^ 2)
  have hD_pos : 0 < D := by nlinarith
  have hD_dvd_3q : D ∣ 3 * q := by
    have hDu : D ∣ 3 * q * u := by
      refine ⟨-(e * k0 + 2 * k1), ?_⟩
      calc 3 * q * u = -(e * ((e * u - 2 * v) * q) + 2 * ((e * v - 2 * u) * q)) := by
            rcases he with rfl | rfl <;> ring
        _ = -(e * (D * k0) + 2 * (D * k1)) := by rw [← hk0, ← hk1]
        _ = D * -(e * k0 + 2 * k1) := by ring
    have hDv : D ∣ 3 * q * v := by
      refine ⟨-(e * k1 + 2 * k0), ?_⟩
      calc 3 * q * v = -(e * ((e * v - 2 * u) * q) + 2 * ((e * u - 2 * v) * q)) := by
            rcases he with rfl | rfl <;> ring
        _ = -(e * (D * k1) + 2 * (D * k0)) := by rw [← hk0, ← hk1]
        _ = D * -(e * k1 + 2 * k0) := by ring
    have hcop_is : IsCoprime u v := Int.isCoprime_iff_nat_coprime.2 hcop
    rcases hcop_is with ⟨x, y, hxy⟩
    have : D ∣ (3 * q * u) * x + (3 * q * v) * y :=
      dvd_add (dvd_mul_of_dvd_left hDu x) (dvd_mul_of_dvd_left hDv y)
    have hlin : (3 * q * u) * x + (3 * q * v) * y = 3 * q := by
      calc (3 * q * u) * x + (3 * q * v) * y = 3 * q * (x * u + y * v) := by ring
        _ = 3 * q * 1 := by rw [hxy]
        _ = 3 * q := mul_one _
    rwa [hlin] at this
  have hc_one : ∀ c : ℤ, 0 < c → c ∣ q → c ∣ k0 → c ∣ k1 → c = 1 := by
    intro c hc_pos hcq hck0 hck1
    have hcu2 : c ∣ u ^ 2 * 25 := by
      have h1 : c ∣ u ^ 2 * 25 - k0 ^ 2 := dvd_trans hcq hm0
      have h2 : c ∣ k0 ^ 2 := dvd_pow hck0 (by norm_num)
      simpa using dvd_add h1 h2
    have hcv2 : c ∣ v ^ 2 * 25 := by
      have h1 : c ∣ v ^ 2 * 25 - k1 ^ 2 := dvd_trans hcq hm1
      have h2 : c ∣ k1 ^ 2 := dvd_pow hck1 (by norm_num)
      simpa using dvd_add h1 h2
    have hcop2 : IsCoprime (u ^ 2) (v ^ 2) := (Int.isCoprime_iff_nat_coprime.2 hcop).pow
    rcases hcop2 with ⟨x, y, hxy⟩
    have hc25 : c ∣ 25 := by
      have h1 : c ∣ (u ^ 2 * 25) * x + (v ^ 2 * 25) * y :=
        dvd_add (dvd_mul_of_dvd_left hcu2 x) (dvd_mul_of_dvd_left hcv2 y)
      have hlin : (u ^ 2 * 25) * x + (v ^ 2 * 25) * y = 25 := by
        calc (u ^ 2 * 25) * x + (v ^ 2 * 25) * y = 25 * (x * u ^ 2 + y * v ^ 2) := by ring
          _ = 25 * 1 := by rw [hxy]
          _ = 25 := mul_one _
      rwa [hlin] at h1
    exact dvd_25_not_5 hc_pos hc25 (fun h => hq5 (dvd_trans h hcq))
  have hgcd_pm : (Int.gcd (v + u) (v - u) : ℤ) ∣ 2 := by
    set g := Int.gcd (v + u) (v - u)
    have hgp : (g : ℤ) ∣ v + u := Int.gcd_dvd_left (v + u) (v - u)
    have hgm : (g : ℤ) ∣ v - u := Int.gcd_dvd_right (v + u) (v - u)
    have h2v : (g : ℤ) ∣ 2 * v := by
      simpa [two_mul] using dvd_add hgp hgm
    have h2u : (g : ℤ) ∣ 2 * u := by
      have : (v + u) - (v - u) = 2 * u := by ring
      rw [← this]
      exact dvd_sub hgp hgm
    have hcop_is : IsCoprime u v := Int.isCoprime_iff_nat_coprime.2 hcop
    rcases hcop_is with ⟨x, y, hxy⟩
    have h1 : (g : ℤ) ∣ (2 * u) * x + (2 * v) * y :=
      dvd_add (dvd_mul_of_dvd_left h2u x) (dvd_mul_of_dvd_left h2v y)
    have hlin : (2 * u) * x + (2 * v) * y = 2 := by
      calc (2 * u) * x + (2 * v) * y = 2 * (x * u + y * v) := by ring
        _ = 2 * 1 := by rw [hxy]
        _ = 2 := mul_one _
    rwa [hlin] at h1
  by_cases h3D : (3 : ℤ) ∣ D
  · -- Case β: 3 ∣ D
    have h3_eu : (3 : ℤ) ∣ e * u - 2 * v := by
      have h1 : (3 : ℤ) ∣ (e * u - 2 * v) * q := by
        rw [← hk0]
        exact dvd_mul_of_dvd_left h3D k0
      have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
      exact (h3p.dvd_or_dvd h1).resolve_right hq3
    have h3_ev : (3 : ℤ) ∣ e * v - 2 * u := by
      have h1 : (3 : ℤ) ∣ (e * v - 2 * u) * q := by
        rw [← hk1]
        exact dvd_mul_of_dvd_left h3D k1
      have h3p : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
      exact (h3p.dvd_or_dvd h1).resolve_right hq3
    rcases h3D with ⟨D', hD'⟩
    have hD'_pos : 0 < D' := by nlinarith
    have hD'_dvd_q : D' ∣ q := by
      rcases hD_dvd_3q with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      nlinarith
    rcases hD'_dvd_q with ⟨c, hqc⟩
    have hc_pos : 0 < c := by nlinarith
    rcases h3_eu with ⟨r0, hr0⟩
    rcases h3_ev with ⟨r1, hr1⟩
    have hck0 : c ∣ k0 := by
      refine ⟨r0, ?_⟩
      apply mul_left_cancel₀ (ne_of_gt (by positivity : (0 : ℤ) < 3 * D'))
      calc 3 * D' * k0 = D * k0 := by rw [hD']
        _ = (e * u - 2 * v) * q := hk0
        _ = (3 * r0) * (D' * c) := by rw [hr0, hqc]
        _ = 3 * D' * (c * r0) := by ring
    have hck1 : c ∣ k1 := by
      refine ⟨r1, ?_⟩
      apply mul_left_cancel₀ (ne_of_gt (by positivity : (0 : ℤ) < 3 * D'))
      calc 3 * D' * k1 = D * k1 := by rw [hD']
        _ = (e * v - 2 * u) * q := hk1
        _ = (3 * r1) * (D' * c) := by rw [hr1, hqc]
        _ = 3 * D' * (c * r1) := by ring
    have hc1 : c = 1 := hc_one c hc_pos ⟨D', by linarith⟩ hck0 hck1
    have hq_eq : q = D' := by rw [hqc, hc1, mul_one]
    have h3q_eq : 3 * q = 2 * (v ^ 2 - u ^ 2) := by
      have : D = 3 * q := by rw [hD', hq_eq]
      simpa [D] using this.symm
    rcases he with rfl | rfl
    · -- Subcase β1: e = 1, 3 ∣ v + u
      have h3vu : (3 : ℤ) ∣ v + u := ⟨r0 + v, by linarith⟩
      rcases h3vu with ⟨w, hw⟩
      have hw_pos : 0 < w := by nlinarith
      have hw_ge2 : 2 ≤ w := by
        by_contra hlt
        have hw1 : w = 1 := by omega
        have : v = 2 * u := by omega
        exact hv_ne rfl this
      have hq_w : q = 2 * (v - u) * w := by
        have h3 : 3 * q = 3 * (2 * (v - u) * w) := by
          calc 3 * q = 2 * (v ^ 2 - u ^ 2) := h3q_eq
            _ = 2 * (v - u) * (v + u) := by ring
            _ = 2 * (v - u) * (3 * w) := by rw [hw]
            _ = 3 * (2 * (v - u) * w) := by ring
        linarith
      have hk2_val : k2 = v - u := by
        apply mul_left_cancel₀ (ne_of_gt (by omega : (0 : ℤ) < 2 * (v + u)))
        calc 2 * (v + u) * k2 = (1 + 2) * q := hk2
          _ = 3 * (2 * (v - u) * w) := by rw [hq_w]; ring
          _ = 2 * (3 * w) * (v - u) := by ring
          _ = 2 * (v + u) * (v - u) := by rw [← hw]
      have hw_dvd : w ∣ (v - u) * 12 := by
        rw [hq_w, hk2_val] at hm2
        rcases hm2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        apply mul_left_cancel₀ (ne_of_gt (by omega : (0 : ℤ) < 2 * (v - u)))
        linarith
      have hgcd_w : (Int.gcd w (v - u) : ℤ) ∣ 2 := by
        apply dvd_trans _ hgcd_pm
        exact Int.natCast_dvd_natCast.2 (Nat.dvd_gcd
          (dvd_trans (Nat.gcd_dvd_left _ _) (Int.natAbs_dvd_natAbs.2 ⟨3, by linarith⟩))
          (Nat.gcd_dvd_right _ _))
      have hw24 : w ∣ 24 := dvd_two_mul_of_dvd_mul_gcd_dvd_two hw_pos hw_dvd hgcd_w
      have h3nw : ¬ ((3 : ℤ) ∣ w) := fun h => hq3 (dvd_trans h ⟨2 * (v - u), by linarith⟩)
      rcases dvd_24_not_3_ge_2 hw_ge2 hw24 h3nw with rfl | rfl | rfl
      · have h15 : u = 1 ∧ v = 5 := by
          have : u + v = 6 := by linarith
          have hu_le : u ≤ 2 := by omega
          interval_cases u
          · exact ⟨rfl, by omega⟩
          · exfalso
            have hv4 : v = 4 := by omega
            subst hv4
            norm_num at hcop
        rcases h15 with ⟨rfl, rfl⟩
        exact hq16 ⟨1, by linarith⟩
      · have heven : (2 : ℤ) ∣ v - u := by omega
        rcases heven with ⟨s, hs⟩
        exact hq16 ⟨s, by linarith⟩
      · exact hq16 ⟨v - u, by linarith⟩
    · -- Subcase β2: e = -1, 3 ∣ v - u
      have h3vmu : (3 : ℤ) ∣ v - u := ⟨r0 + v, by linarith⟩
      rcases h3vmu with ⟨w, hw⟩
      have hw_pos : 0 < w := by omega
      have hq_w : q = 2 * w * (v + u) := by
        have h3 : 3 * q = 3 * (2 * w * (v + u)) := by
          calc 3 * q = 2 * (v ^ 2 - u ^ 2) := h3q_eq
            _ = 2 * (v - u) * (v + u) := by ring
            _ = 2 * (3 * w) * (v + u) := by rw [hw]
            _ = 3 * (2 * w * (v + u)) := by ring
        linarith
      have hk2_val : k2 = w := by
        apply mul_left_cancel₀ (ne_of_gt (by omega : (0 : ℤ) < 2 * (v + u)))
        calc 2 * (v + u) * k2 = (-1 + 2) * q := hk2
          _ = 2 * (v + u) * w := by rw [hq_w]; ring
      have hvu_dvd : (v + u) ∣ w * 112 := by
        rw [hq_w, hk2_val, hw] at hm2
        rcases hm2 with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        apply mul_left_cancel₀ (ne_of_gt (by omega : (0 : ℤ) < 2 * w))
        linarith
      have hgcd_w : (Int.gcd (v + u) w : ℤ) ∣ 2 := by
        apply dvd_trans _ hgcd_pm
        exact Int.natCast_dvd_natCast.2 (Nat.dvd_gcd
          (Nat.gcd_dvd_left _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Int.natAbs_dvd_natAbs.2 ⟨3, by linarith⟩)))
      have hvu224 : (v + u) ∣ 224 :=
        dvd_two_mul_of_dvd_mul_gcd_dvd_two (by omega) hvu_dvd hgcd_w
      have h7n : ¬ ((7 : ℤ) ∣ v + u) := fun h => hq7 (dvd_trans h ⟨2 * w, by linarith⟩)
      have h32 : (v + u) ∣ 32 := by
        have hcop7 : IsCoprime (v + u) 7 := by
          have h7p : Nat.Prime 7 := by norm_num
          rw [Int.isCoprime_iff_nat_coprime]
          exact (h7p.coprime_iff_not_dvd.2 (fun h => h7n (Int.natCast_dvd.2 h))).symm
        rcases hvu224 with ⟨t, ht⟩
        exact hcop7.dvd_of_dvd_mul_right ⟨t, by linarith⟩
      have hvu8 : (8 : ℤ) ∣ v + u := dvd_32_ge_5 (by omega) h32
      rcases hvu8 with ⟨s, hs⟩
      exact hq16 ⟨w * s, by rw [hq_w, hs]; ring⟩
  · -- Case α: ¬ 3 ∣ D
    have hD_dvd_q : D ∣ q := by
      have hcop3 : IsCoprime D 3 := by
        have h3p : Nat.Prime 3 := Nat.prime_three
        rw [Int.isCoprime_iff_nat_coprime]
        exact (h3p.coprime_iff_not_dvd.2 (fun h => h3D (Int.natCast_dvd.2 h))).symm
      exact hcop3.dvd_of_dvd_mul_left hD_dvd_3q
    rcases hD_dvd_q with ⟨c, hqc⟩
    have hc_pos : 0 < c := by nlinarith
    have hck0 : c ∣ k0 := by
      refine ⟨e * u - 2 * v, ?_⟩
      apply mul_left_cancel₀ (ne_of_gt hD_pos)
      calc D * k0 = (e * u - 2 * v) * q := hk0
        _ = (e * u - 2 * v) * (D * c) := by rw [hqc]
        _ = D * (c * (e * u - 2 * v)) := by ring
    have hck1 : c ∣ k1 := by
      refine ⟨e * v - 2 * u, ?_⟩
      apply mul_left_cancel₀ (ne_of_gt hD_pos)
      calc D * k1 = (e * v - 2 * u) * q := hk1
        _ = (e * v - 2 * u) * (D * c) := by rw [hqc]
        _ = D * (c * (e * v - 2 * u)) := by ring
    have hc1 : c = 1 := hc_one c hc_pos ⟨D, by linarith⟩ hck0 hck1
    have hq_eq : q = 2 * (v - u) * (v + u) := by
      rw [hqc, hc1, mul_one]
      simp only [D]
      ring
    have hk2_val : k2 = (e + 2) * (v - u) := by
      apply mul_left_cancel₀ (ne_of_gt (by omega : (0 : ℤ) < 2 * (v + u)))
      calc 2 * (v + u) * k2 = (e + 2) * q := hk2
        _ = (e + 2) * (2 * (v - u) * (v + u)) := by rw [hq_eq]
        _ = 2 * (v + u) * ((e + 2) * (v - u)) := by ring
    have h3nvu : ¬ ((3 : ℤ) ∣ v + u) := fun h => hq3 (dvd_trans h ⟨2 * (v - u), by linarith⟩)
    have hvu4 : (4 : ℤ) ∣ v + u := by
      rcases he with rfl | rfl
      · have hdvd : (v + u) ∣ (v - u) * 8 := by
          rw [hq_eq, hk2_val] at hm2
          rcases hm2 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          apply mul_left_cancel₀ (ne_of_gt (by omega : (0 : ℤ) < 2 * (v - u)))
          linarith
        exact dvd_16_ge_3 (by omega) (dvd_two_mul_of_dvd_mul_gcd_dvd_two (by omega) hdvd hgcd_pm)
      · have hdvd : (v + u) ∣ (v - u) * 12 := by
          rw [hq_eq, hk2_val] at hm2
          rcases hm2 with ⟨t, ht⟩
          refine ⟨t, ?_⟩
          apply mul_left_cancel₀ (ne_of_gt (by omega : (0 : ℤ) < 2 * (v - u)))
          linarith
        exact dvd_24_not_3_ge_3 (by omega)
          (dvd_two_mul_of_dvd_mul_gcd_dvd_two (by omega) hdvd hgcd_pm) h3nvu
    rcases hvu4 with ⟨s, hs⟩
    have heven : (2 : ℤ) ∣ v - u := by omega
    rcases heven with ⟨t, ht⟩
    exact hq16 ⟨t * s, by rw [hq_eq, ht, hs]; ring⟩

private theorem forward_dir {m : ℕ} (hm : 0 < m)
    (hall : ∀ b : ℤ, Int.gcd (2 * (m : ℤ)) b = 1 → (∃ z : ℤ, (2 * (m : ℤ)) ∣ b - z ^ 2) →
      ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i, B i)) ∧
        (∀ i j, i ≠ j → ∃ R : Polynomial ℤ,
          (Polynomial.C (A i) * Polynomial.X + Polynomial.C (B i)) *
          (Polynomial.C (A j) * Polynomial.X + Polynomial.C (B j)) +
          (Polynomial.C (2 * (m : ℤ)) * Polynomial.X + Polynomial.C b) = R ^ 2)) :
    3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m ∨ 8 ∣ m := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hm3, hm5, hm7, hm8⟩
  have hgcd25 : Int.gcd (2 * (m : ℤ)) 25 = 1 := by
    have hcop5 : Nat.Coprime (2 * m) 5 := by
      refine (Nat.prime_five.coprime_iff_not_dvd.2 ?_).symm
      intro h5
      exact hm5 ((by norm_num : Nat.Coprime 5 2).dvd_of_dvd_mul_left h5)
    have hcop25 : Nat.Coprime (2 * m) 25 := by
      simpa using hcop5.pow_right 2
    simpa [Int.gcd, Int.natAbs_mul] using hcop25
  obtain ⟨A, B, hA0, hAB_inj, hsq⟩ := hall 25 hgcd25 ⟨5, by norm_num⟩
  obtain ⟨q, a, k, hq_pos, hq_dvd, ha_pos, _, ha_cop, hmod, hneq, hdet⟩ :=
    quad_to_row hm hA0 hAB_inj hsq
  obtain ⟨u, v, k0, k1, k2, k3, e, hu, huv, hcop, he, hv_ne, hm0, hm1, hm2, hm3',
      hk0, hk1, hk2, hk3⟩ :=
    row_criterion hq_pos ha_pos ha_cop hmod hneq hdet
  exact forward_25_contradiction hm3 hm5 hm7 hm8 hq_pos hq_dvd hu huv hcop he hv_ne
    hm0 hm1 hm2 hm3' hk0 hk1 hk2 hk3

end Conjectures.CenterManuscripts.QuadOrdinaryClassificationAux

theorem Conjectures.CenterManuscripts.QuadOrdinaryClassification : (by
  classical
  exact ∀ m : ℕ, 0 < m → ((∀ b : ℤ, Int.gcd (2*(m:ℤ)) b = 1 → (∃ z : ℤ, (2*(m:ℤ)) ∣ b-z^2) → ∃ A B : Fin 4 → ℤ, (∀ i, A i ≠ 0) ∧ Function.Injective (fun i => (A i,B i)) ∧ (∀ i j, i ≠ j → ∃ R : Polynomial ℤ, (Polynomial.C (A i)*Polynomial.X + Polynomial.C (B i)) * (Polynomial.C (A j)*Polynomial.X + Polynomial.C (B j)) + (Polynomial.C (2*(m:ℤ))*Polynomial.X + Polynomial.C b) = R^2)) ↔ (3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m ∨ 8 ∣ m))) := by
  intro m hm
  exact ⟨Conjectures.CenterManuscripts.QuadOrdinaryClassificationAux.forward_dir hm,
    Conjectures.CenterManuscripts.QuadOrdinaryClassificationAux.backward_dir hm⟩
