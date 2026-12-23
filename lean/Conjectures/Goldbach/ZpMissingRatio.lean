import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private lemma coprime_sub_of_coprime {N m : ℕ} (hm_le : m ≤ N) (hcop : m.Coprime N) :
    (N - m).Coprime N := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  rw [← hcop.gcd_eq_one]
  apply Nat.dvd_gcd
  · have hd1 : Nat.gcd (N - m) N ∣ N - m := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (N - m) N ∣ N := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (N - m) N ∣ N - (N - m) := Nat.dvd_sub hd2 hd1
    rwa [Nat.sub_sub_self hm_le] at hd3
  · exact Nat.gcd_dvd_right _ _

private lemma zmod_eq_neg_iff_add_eq {N m n : ℕ}
    (hm0 : 0 < m) (hmN : m < N) (hn0 : 0 < n) (hnN : n < N) :
    ((m : ZMod N) = -(n : ZMod N)) ↔ m + n = N := by
  constructor
  · intro h
    have h0 : ((m + n : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_add, h, neg_add_cancel]
    have hdvd : N ∣ m + n := (ZMod.natCast_eq_zero_iff (m + n) N).mp h0
    rcases hdvd with ⟨k, hk⟩
    have hk1 : k = 1 := by nlinarith
    rw [hk1, mul_one] at hk
    exact hk
  · intro h
    have h0 : ((m + n : ℕ) : ZMod N) = 0 := by
      rw [h, ZMod.natCast_self]
    rw [Nat.cast_add] at h0
    exact eq_neg_of_add_eq_zero_left h0

private lemma char_orth_reflect (N : ℕ) [NeZero N] {m n : ℕ}
    (hm_cop : m.Coprime N) (hm0 : 0 < m) (hmN : m < N) (hn0 : 0 < n) (hnN : n < N) :
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ n) =
      if m + n = N then (N.totient : ℂ) else 0 := by
  have hu : IsUnit (m : ZMod N) := (ZMod.isUnit_iff_coprime m N).mpr hm_cop
  have hinv : Ring.inverse (m : ZMod N) = (m : ZMod N)⁻¹ := by
    obtain ⟨u, hu'⟩ := hu
    have h2 : (u : ZMod N) * (u : ZMod N)⁻¹ = 1 := ZMod.mul_inv_of_unit _ u.isUnit
    rw [← hu', Ring.inverse_unit]
    calc (↑u⁻¹ : ZMod N)
        = (↑u⁻¹ : ZMod N) * ((u : ZMod N) * (u : ZMod N)⁻¹) := by rw [h2, mul_one]
      _ = ((↑u⁻¹ : ZMod N) * (u : ZMod N)) * (u : ZMod N)⁻¹ := by rw [mul_assoc]
      _ = (u : ZMod N)⁻¹ := by rw [Units.inv_mul, one_mul]
  have hterm : ∀ χ : DirichletCharacter ℂ N,
      χ (-1) * star (χ m) * χ n = χ (m : ZMod N)⁻¹ * χ (-(n : ZMod N)) := by
    intro χ
    rw [MulChar.star_apply' χ (m : ZMod N), MulChar.inv_apply χ (m : ZMod N), hinv]
    calc χ (-1) * χ (m : ZMod N)⁻¹ * χ n
        = χ (m : ZMod N)⁻¹ * (χ (-1) * χ (n : ZMod N)) := by ring
      _ = χ (m : ZMod N)⁻¹ * χ ((-1 : ZMod N) * (n : ZMod N)) := by rw [map_mul]
      _ = χ (m : ZMod N)⁻¹ * χ (-(n : ZMod N)) := by rw [neg_one_mul]
  simp_rw [hterm]
  have h_exp_ne : Monoid.exponent (ZMod N)ˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have : NeZero (Monoid.exponent (ZMod N)ˣ) := ⟨h_exp_ne⟩
  have : NeZero ((Monoid.exponent (ZMod N)ˣ : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr h_exp_ne⟩
  rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (-(n : ZMod N))]
  by_cases hmn : m + n = N
  · have hz : (m : ZMod N) = -(n : ZMod N) :=
      (zmod_eq_neg_iff_add_eq hm0 hmN hn0 hnN).mpr hmn
    simp [hmn, hz]
  · have hz : (m : ZMod N) ≠ -(n : ZMod N) := fun h =>
      hmn ((zmod_eq_neg_iff_add_eq hm0 hmN hn0 hnN).mp h)
    simp [hmn, hz]

private lemma cross_moment_eq_sum (N : ℕ) [NeZero N] (hN : 8 ≤ N) (g d : ℕ → ℝ) :
    let I := (Finset.range N).filter (fun m => N ≤ 4 * m ∧ 4 * m ≤ 3 * N ∧ m.Coprime N)
    let W := fun (f : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (f m : ℂ) * star (χ m)
    (∑ χ : DirichletCharacter ℂ N, χ (-1) * W g χ * star (W d χ)).re / (N.totient : ℝ) =
      ∑ m ∈ I, g m * d (N - m) := by
  intro I W
  have hstar : ∀ χ : DirichletCharacter ℂ N,
      star (W d χ) = ∑ n ∈ I, (d n : ℂ) * χ n := by
    intro χ
    dsimp only [W]
    rw [star_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_comm]
  have hsum_eq :
      (∑ χ : DirichletCharacter ℂ N, χ (-1) * W g χ * star (W d χ)) =
        ∑ m ∈ I, ∑ n ∈ I, ((g m * d n : ℝ) : ℂ) *
          (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ n) := by
    calc (∑ χ : DirichletCharacter ℂ N, χ (-1) * W g χ * star (W d χ))
        = ∑ χ : DirichletCharacter ℂ N,
            ∑ m ∈ I, ∑ n ∈ I,
              ((g m * d n : ℝ) : ℂ) * (χ (-1) * star (χ m) * χ n) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [hstar χ]
          dsimp only [W]
          rw [Finset.mul_sum (s := I) (a := χ (-1)), Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          push_cast
          ring
      _ = ∑ m ∈ I, ∑ χ : DirichletCharacter ℂ N, ∑ n ∈ I,
            ((g m * d n : ℝ) : ℂ) * (χ (-1) * star (χ m) * χ n) := Finset.sum_comm
      _ = ∑ m ∈ I, ∑ n ∈ I, ∑ χ : DirichletCharacter ℂ N,
            ((g m * d n : ℝ) : ℂ) * (χ (-1) * star (χ m) * χ n) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m ∈ I, ∑ n ∈ I, ((g m * d n : ℝ) : ℂ) *
            (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ n) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          rw [← Finset.mul_sum]
  have hinner : ∀ m ∈ I,
      (∑ n ∈ I, ((g m * d n : ℝ) : ℂ) *
        (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ n)) =
        ((g m * d (N - m) : ℝ) : ℂ) * (N.totient : ℂ) := by
    intro m hm
    have hm' := Finset.mem_filter.mp hm
    have hmN : m < N := Finset.mem_range.mp hm'.1
    have hm1 : N ≤ 4 * m := hm'.2.1
    have hm2 : 4 * m ≤ 3 * N := hm'.2.2.1
    have hm_cop : m.Coprime N := hm'.2.2.2
    have hm0 : 0 < m := by omega
    have hNm_mem : N - m ∈ I := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, ?_, ?_⟩
      · omega
      · omega
      · exact coprime_sub_of_coprime (le_of_lt hmN) hm_cop
    have hstep : ∀ n ∈ I,
        ((g m * d n : ℝ) : ℂ) *
          (∑ χ : DirichletCharacter ℂ N, χ (-1) * star (χ m) * χ n) =
          if n = N - m then ((g m * d n : ℝ) : ℂ) * (N.totient : ℂ) else 0 := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnN : n < N := Finset.mem_range.mp hn'.1
      have hn1 : N ≤ 4 * n := hn'.2.1
      have hn0 : 0 < n := by omega
      rw [char_orth_reflect N hm_cop hm0 hmN hn0 hnN]
      split_ifs with h1 h2 <;> first | rfl | omega | simp
    rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' I (N - m)]
    simp [hNm_mem]
  rw [hsum_eq, Finset.sum_congr rfl hinner, ← Finset.sum_mul]
  have hcast :
      (∑ m ∈ I, ((g m * d (N - m) : ℝ) : ℂ)) * (N.totient : ℂ) =
        (((∑ m ∈ I, g m * d (N - m)) * (N.totient : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]
  have htot_pos : (0 : ℝ) < (N.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  exact mul_div_cancel_right₀ _ (ne_of_gt htot_pos)

private lemma log_ratio_bounds_of_semiprime {m a b : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hm : m = a * b) :
    0 ≤ Real.log (m.minFac : ℝ) / Real.log (m : ℝ) ∧
    2 * (Real.log (m.minFac : ℝ) / Real.log (m : ℝ)) ≤ 1 := by
  have ha2 : 2 ≤ a := ha.two_le
  have hb2 : 2 ≤ b := hb.two_le
  have hm4 : 4 ≤ m := by rw [hm]; nlinarith
  have hmf_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf2 : 2 ≤ m.minFac := hmf_prime.two_le
  have hmf_le_a : m.minFac ≤ a := Nat.minFac_le_of_dvd ha2 ⟨b, hm⟩
  have hmf_le_b : m.minFac ≤ b := Nat.minFac_le_of_dvd hb2 ⟨a, by rw [hm, mul_comm]⟩
  have hsq_nat : m.minFac * m.minFac ≤ m := by
    calc m.minFac * m.minFac ≤ a * b := Nat.mul_le_mul hmf_le_a hmf_le_b
      _ = m := hm.symm
  have hsq_real : (m.minFac : ℝ) ^ 2 ≤ (m : ℝ) := by
    have : ((m.minFac * m.minFac : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsq_nat
    simpa [pow_two] using this
  have hmf_pos : (0 : ℝ) < (m.minFac : ℝ) := by exact_mod_cast (by omega : 0 < m.minFac)
  have hlog_mf_pos : 0 < Real.log (m.minFac : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m.minFac))
  have hlog_m_pos : 0 < Real.log (m : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlog_sq : 2 * Real.log (m.minFac : ℝ) ≤ Real.log (m : ℝ) := by
    have h1 : Real.log ((m.minFac : ℝ) ^ 2) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (pow_pos hmf_pos 2) hsq_real
    rw [Real.log_pow] at h1
    simpa using h1
  constructor
  · exact div_nonneg (le_of_lt hlog_mf_pos) (le_of_lt hlog_m_pos)
  · rw [mul_div_assoc', div_le_one hlog_m_pos]
    exact hlog_sq

theorem Conjectures.Goldbach.ZpMissingRatio : (by
  classical
  exact
    ∀ (N : ℕ) [NeZero N], 8 ≤ N → Even N →
    let I := (Finset.range N).filter (fun m => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let ok := fun m : ℕ => m.Prime ∨ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a*b
    let x := fun m : ℕ => Real.log (m.minFac : ℝ) / Real.log (m:ℝ)
    let D := fun m : ℕ => if m.Prime then (1:ℝ) else 0
    let J := fun (k m : ℕ) => if ok m then (x m)^k else (0:ℝ)
    let W := fun (g : ℕ → ℝ) (χ : DirichletCharacter ℂ N) => ∑ m ∈ I, (g m : ℂ) * star (χ m)
    let C := fun k : ℕ => (∑ χ : DirichletCharacter ℂ N, χ (-1) * W (J k) χ * star (W D χ)).re / (N.totient : ℝ)
    let A := I.filter (fun m => ok m ∧ (N-m).Prime)
    let B := A.filter (fun m => m.Prime)
    let Q := A.filter (fun m => ¬ m.Prime)
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) → ∀ k h : ℕ, (2:ℝ)^h * C (k+h) ≤ C k) := by
  classical
  intro N _ hN _ I ok x D J W C _ _ _ hno k h
  have hCkh : C (k + h) = ∑ m ∈ I, J (k + h) m * D (N - m) :=
    cross_moment_eq_sum N hN (J (k + h)) D
  have hCk : C k = ∑ m ∈ I, J k m * D (N - m) :=
    cross_moment_eq_sum N hN (J k) D
  rw [hCkh, hCk, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hmN : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
  by_cases hNm : (N - m).Prime
  · by_cases hok : ok m
    · have hm_not_prime : ¬ m.Prime := by
        intro hmp
        exact hno ⟨m, N - m, hmp, hNm, by omega⟩
      have hsemi : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ m = a * b := by
        rcases hok with hmp | hsp
        · exact False.elim (hm_not_prime hmp)
        · exact hsp
      rcases hsemi with ⟨a, b, ha, hb, hm_eq⟩
      obtain ⟨hx0, h2x⟩ := log_ratio_bounds_of_semiprime ha hb hm_eq
      simp only [J, D, hok, hNm, ↓reduceIte, mul_one]
      have h2xh : (2 * x m) ^ h ≤ 1 := by
        calc (2 * x m) ^ h ≤ (1 : ℝ) ^ h := pow_le_pow_left₀ (by linarith) h2x h
          _ = 1 := one_pow h
      have hrew : (2 : ℝ) ^ h * (x m) ^ (k + h) = (2 * x m) ^ h * (x m) ^ k := by
        rw [pow_add, mul_pow]
        ring
      rw [hrew]
      calc (2 * x m) ^ h * (x m) ^ k
          ≤ 1 * (x m) ^ k := mul_le_mul_of_nonneg_right h2xh (pow_nonneg hx0 k)
        _ = (x m) ^ k := one_mul _
    · simp only [J, hok, ↓reduceIte, zero_mul, mul_zero, le_rfl]
  · simp only [D, hNm, ↓reduceIte, mul_zero, le_rfl]
