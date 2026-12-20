import Mathlib.Data.Rat.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

private def D3 (u1 u2 u3 v1 v2 v3 w1 w2 w3 : ℚ) : ℚ :=
  u1 * (v2 * w3 - v3 * w2) - u2 * (v1 * w3 - v3 * w1) + u3 * (v1 * w2 - v2 * w1)

private def F4 (u0 u1 u2 u3 v0 v1 v2 v3 w0 w1 w2 w3 : ℚ) : ℚ :=
  D3 (u1 - u0) (u2 - u1) (u3 - u2)
     (v1 - v0) (v2 - v1) (v3 - v2)
     (w1 - w0) (w2 - w1) (w3 - w2)

private lemma pow_sub_pow_eq_mul_sum_Ico (t : ℚ) {p q : ℕ} (hpq : p ≤ q) :
    t ^ q - t ^ p = (t - 1) * ∑ m ∈ Finset.Ico p q, t ^ m := by
  induction q, hpq using Nat.le_induction with
  | base =>
    simp
  | succ q hpq ih =>
    rw [Finset.sum_Ico_succ_top hpq, mul_add, ← ih, pow_succ]
    ring

private lemma nat_sub_eq_sum_Ico {p q : ℕ} (hpq : p ≤ q) :
    (q : ℚ) - (p : ℚ) = ∑ _m ∈ Finset.Ico p q, (1 : ℚ) := by
  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub hpq]

private lemma D3_sum_expand (I1 I2 I3 : Finset ℕ) (a b : ℚ) :
    D3 (∑ _m ∈ I1, (1 : ℚ)) (∑ _m ∈ I2, (1 : ℚ)) (∑ _m ∈ I3, (1 : ℚ))
       ((a - 1) * ∑ m ∈ I1, a ^ m) ((a - 1) * ∑ m ∈ I2, a ^ m) ((a - 1) * ∑ m ∈ I3, a ^ m)
       ((b - 1) * ∑ m ∈ I1, b ^ m) ((b - 1) * ∑ m ∈ I2, b ^ m) ((b - 1) * ∑ m ∈ I3, b ^ m) =
      (a - 1) * (b - 1) *
        ∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3,
          D3 1 1 1 (a ^ m1) (a ^ m2) (a ^ m3) (b ^ m1) (b ^ m2) (b ^ m3) := by
  dsimp only [D3]
  have hterm :
      ∀ (f1 f2 f3 : ℕ → ℚ),
        (∑ m1 ∈ I1, f1 m1) * ((∑ m2 ∈ I2, f2 m2) * (∑ m3 ∈ I3, f3 m3)) =
          ∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3, f1 m1 * (f2 m2 * f3 m3) := by
    intro f1 f2 f3
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun m1 _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
  have h1 := hterm (fun _ => (1 : ℚ)) (fun m => a ^ m) (fun m => b ^ m)
  have h2 := hterm (fun _ => (1 : ℚ)) (fun m => b ^ m) (fun m => a ^ m)
  have h3 := hterm (fun m => a ^ m) (fun _ => (1 : ℚ)) (fun m => b ^ m)
  have h4 := hterm (fun m => b ^ m) (fun _ => (1 : ℚ)) (fun m => a ^ m)
  have h5 := hterm (fun m => a ^ m) (fun m => b ^ m) (fun _ => (1 : ℚ))
  have h6 := hterm (fun m => b ^ m) (fun m => a ^ m) (fun _ => (1 : ℚ))
  have hR :
      ∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3,
          (1 * (a ^ m2 * b ^ m3 - a ^ m3 * b ^ m2) -
            1 * (a ^ m1 * b ^ m3 - a ^ m3 * b ^ m1) +
            1 * (a ^ m1 * b ^ m2 - a ^ m2 * b ^ m1)) =
        (∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3, (1 : ℚ) * (a ^ m2 * b ^ m3)) -
        (∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3, (1 : ℚ) * (b ^ m2 * a ^ m3)) -
        (∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3, a ^ m1 * ((1 : ℚ) * b ^ m3)) +
        (∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3, b ^ m1 * ((1 : ℚ) * a ^ m3)) +
        (∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3, a ^ m1 * (b ^ m2 * (1 : ℚ))) -
        (∑ m1 ∈ I1, ∑ m2 ∈ I2, ∑ m3 ∈ I3, b ^ m1 * (a ^ m2 * (1 : ℚ))) := by
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun m1 _ => Finset.sum_congr rfl (fun m2 _ =>
      Finset.sum_congr rfl (fun m3 _ => by ring)))
  rw [hR, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6]
  ring

private lemma D3_ones_pos {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {m1 m2 m3 : ℕ} (h12 : m1 < m2) (h23 : m2 < m3) :
    0 < D3 1 1 1 (a ^ m1) (a ^ m2) (a ^ m3) (b ^ m1) (b ^ m2) (b ^ m3) := by
  have hdiff :
      D3 1 1 1 (a ^ m1) (a ^ m2) (a ^ m3) (b ^ m1) (b ^ m2) (b ^ m3) =
        (a ^ m2 - a ^ m1) * (b ^ m3 - b ^ m2) - (a ^ m3 - a ^ m2) * (b ^ m2 - b ^ m1) := by
    dsimp only [D3]
    ring
  rw [hdiff,
    pow_sub_pow_eq_mul_sum_Ico a (le_of_lt h12),
    pow_sub_pow_eq_mul_sum_Ico b (le_of_lt h23),
    pow_sub_pow_eq_mul_sum_Ico a (le_of_lt h23),
    pow_sub_pow_eq_mul_sum_Ico b (le_of_lt h12)]
  have hprod :
      ((a - 1) * ∑ u ∈ Finset.Ico m1 m2, a ^ u) * ((b - 1) * ∑ v ∈ Finset.Ico m2 m3, b ^ v) -
          ((a - 1) * ∑ v ∈ Finset.Ico m2 m3, a ^ v) * ((b - 1) * ∑ u ∈ Finset.Ico m1 m2, b ^ u) =
        (a - 1) * (b - 1) *
          ∑ u ∈ Finset.Ico m1 m2, ∑ v ∈ Finset.Ico m2 m3, (a ^ u * b ^ v - a ^ v * b ^ u) := by
    have h1 :
        (∑ u ∈ Finset.Ico m1 m2, a ^ u) * (∑ v ∈ Finset.Ico m2 m3, b ^ v) =
          ∑ u ∈ Finset.Ico m1 m2, ∑ v ∈ Finset.Ico m2 m3, a ^ u * b ^ v := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun u _ => Finset.mul_sum _ _ _)
    have h2 :
        (∑ v ∈ Finset.Ico m2 m3, a ^ v) * (∑ u ∈ Finset.Ico m1 m2, b ^ u) =
          ∑ u ∈ Finset.Ico m1 m2, ∑ v ∈ Finset.Ico m2 m3, a ^ v * b ^ u := by
      rw [mul_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => mul_comm _ _)
    have hsub :
        (∑ u ∈ Finset.Ico m1 m2, ∑ v ∈ Finset.Ico m2 m3, a ^ u * b ^ v) -
            (∑ u ∈ Finset.Ico m1 m2, ∑ v ∈ Finset.Ico m2 m3, a ^ v * b ^ u) =
          ∑ u ∈ Finset.Ico m1 m2, ∑ v ∈ Finset.Ico m2 m3, (a ^ u * b ^ v - a ^ v * b ^ u) := by
      simp only [← Finset.sum_sub_distrib]
    rw [← hsub, ← h1, ← h2]
    ring
  rw [hprod]
  have hab1 : 0 < (a - 1) * (b - 1) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr (lt_trans hab hb)) (sub_neg.mpr hb)
  refine mul_pos hab1 ?_
  have hne1 : (Finset.Ico m1 m2).Nonempty := Finset.nonempty_Ico.mpr h12
  have hne2 : (Finset.Ico m2 m3).Nonempty := Finset.nonempty_Ico.mpr h23
  refine Finset.sum_pos (fun u hu => Finset.sum_pos (fun v hv => ?_) hne2) hne1
  have huv : u < v := lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 (Finset.mem_Ico.mp hv).1
  have hsplit : v = u + (v - u) := (Nat.add_sub_of_le (le_of_lt huv)).symm
  have hpos_d : v - u ≠ 0 := Nat.sub_ne_zero_of_lt huv
  have hpow : a ^ (v - u) < b ^ (v - u) := pow_lt_pow_left₀ hab (le_of_lt ha) hpos_d
  have hfact : a ^ u * b ^ v - a ^ v * b ^ u = a ^ u * b ^ u * (b ^ (v - u) - a ^ (v - u)) := by
    conv_lhs => rw [hsplit]
    rw [pow_add, pow_add]
    ring
  rw [hfact]
  exact mul_pos (mul_pos (pow_pos ha u) (pow_pos (lt_trans ha hab) u)) (sub_pos.mpr hpow)

private lemma F4_pos {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {k0 k1 k2 k3 : ℕ} (h01 : k0 < k1) (h12 : k1 < k2) (h23 : k2 < k3) :
    0 < F4 (k0 : ℚ) (k1 : ℚ) (k2 : ℚ) (k3 : ℚ)
           (a ^ k0) (a ^ k1) (a ^ k2) (a ^ k3)
           (b ^ k0) (b ^ k1) (b ^ k2) (b ^ k3) := by
  dsimp only [F4]
  rw [nat_sub_eq_sum_Ico (le_of_lt h01),
    nat_sub_eq_sum_Ico (le_of_lt h12),
    nat_sub_eq_sum_Ico (le_of_lt h23),
    pow_sub_pow_eq_mul_sum_Ico a (le_of_lt h01),
    pow_sub_pow_eq_mul_sum_Ico a (le_of_lt h12),
    pow_sub_pow_eq_mul_sum_Ico a (le_of_lt h23),
    pow_sub_pow_eq_mul_sum_Ico b (le_of_lt h01),
    pow_sub_pow_eq_mul_sum_Ico b (le_of_lt h12),
    pow_sub_pow_eq_mul_sum_Ico b (le_of_lt h23),
    D3_sum_expand]
  have hab1 : 0 < (a - 1) * (b - 1) :=
    mul_pos_of_neg_of_neg (sub_neg.mpr (lt_trans hab hb)) (sub_neg.mpr hb)
  refine mul_pos hab1 ?_
  have hne1 : (Finset.Ico k0 k1).Nonempty := Finset.nonempty_Ico.mpr h01
  have hne2 : (Finset.Ico k1 k2).Nonempty := Finset.nonempty_Ico.mpr h12
  have hne3 : (Finset.Ico k2 k3).Nonempty := Finset.nonempty_Ico.mpr h23
  refine Finset.sum_pos (fun m1 hm1 => Finset.sum_pos (fun m2 hm2 =>
    Finset.sum_pos (fun m3 hm3 => ?_) hne3) hne2) hne1
  have hm12 : m1 < m2 := lt_of_lt_of_le (Finset.mem_Ico.mp hm1).2 (Finset.mem_Ico.mp hm2).1
  have hm23 : m2 < m3 := lt_of_lt_of_le (Finset.mem_Ico.mp hm2).2 (Finset.mem_Ico.mp hm3).1
  exact D3_ones_pos ha hab hb hm12 hm23

private lemma cramer5 (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 w0 w1 w2 w3 w4 : ℚ) :
    let d0 := F4 u1 u2 u3 u4 v1 v2 v3 v4 w1 w2 w3 w4
    let d1 := -F4 u0 u2 u3 u4 v0 v2 v3 v4 w0 w2 w3 w4
    let d2 := F4 u0 u1 u3 u4 v0 v1 v3 v4 w0 w1 w3 w4
    let d3 := -F4 u0 u1 u2 u4 v0 v1 v2 v4 w0 w1 w2 w4
    let d4 := F4 u0 u1 u2 u3 v0 v1 v2 v3 w0 w1 w2 w3
    d0 + d1 + d2 + d3 + d4 = 0 ∧
    d0 * u0 + d1 * u1 + d2 * u2 + d3 * u3 + d4 * u4 = 0 ∧
    d0 * v0 + d1 * v1 + d2 * v2 + d3 * v3 + d4 * v4 = 0 ∧
    d0 * w0 + d1 * w1 + d2 * w2 + d3 * w3 + d4 * w4 = 0 := by
  dsimp only [F4, D3]
  refine ⟨by ring, by ring, by ring, by ring⟩

theorem Conjectures.Goldbach.Hpz63vCompress : (by
  classical
  exact
    ∀ a b : ℚ, 0 < a → a < b → b < 1 →
      ∀ N : ℕ, 4 ≤ N →
      let I := Finset.range (N + 1)
      let H := fun (x : ℕ → ℚ) (t : ℚ) => ∑ i ∈ I, x i * t^i
      let V := fun (x : ℕ → ℚ) => ∑ i ∈ I, x i * (i : ℚ)
      ∀ x : ℕ → ℚ, (∀ i ∈ I, 0 ≤ x i) →
        ∃ (j : ℕ) (y : ℕ → ℚ), 1 ≤ j ∧ j+1 < N ∧
          (∀ i ∈ I, 0 ≤ y i) ∧
          (∀ i ∈ I, y i ≠ 0 → i = 0 ∨ i = j ∨ i = j+1 ∨ i = N) ∧
          x 0 ≤ y 0 ∧ H y 1 = H x 1 ∧ V y = V x ∧ H y a = H x a ∧ H y b = H x b) := by
  classical
  intro a b ha hab hb N hN
  dsimp only
  let I : Finset ℕ := Finset.range (N + 1)
  let IntSupp : (ℕ → ℚ) → Finset ℕ := fun x => (Finset.Ioo 0 N).filter (fun i => x i ≠ 0)
  have hmain : ∀ D : ℕ, ∀ x : ℕ → ℚ, (∀ i ∈ I, 0 ≤ x i) →
      (∀ i ∈ IntSupp x, ∀ k ∈ IntSupp x, k - i ≤ D) →
      ∃ (j : ℕ) (y : ℕ → ℚ), 1 ≤ j ∧ j + 1 < N ∧
        (∀ i ∈ I, 0 ≤ y i) ∧
        (∀ i ∈ I, y i ≠ 0 → i = 0 ∨ i = j ∨ i = j + 1 ∨ i = N) ∧
        x 0 ≤ y 0 ∧
        (∑ i ∈ I, y i * (1 : ℚ) ^ i) = (∑ i ∈ I, x i * (1 : ℚ) ^ i) ∧
        (∑ i ∈ I, y i * (i : ℚ)) = (∑ i ∈ I, x i * (i : ℚ)) ∧
        (∑ i ∈ I, y i * a ^ i) = (∑ i ∈ I, x i * a ^ i) ∧
        (∑ i ∈ I, y i * b ^ i) = (∑ i ∈ I, x i * b ^ i) := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro x hx0 hdiam
      by_cases hD1 : D ≤ 1
      · by_cases hne : (IntSupp x).Nonempty
        · let m : ℕ := (IntSupp x).min' hne
          have hm_mem : m ∈ IntSupp x := Finset.min'_mem (IntSupp x) hne
          have hm_Ioo : 0 < m ∧ m < N := Finset.mem_Ioo.mp (Finset.mem_filter.mp hm_mem).1
          have hsupp_m : ∀ k ∈ IntSupp x, k = m ∨ k = m + 1 := by
            intro k hk
            have h1 : m ≤ k := Finset.min'_le (IntSupp x) k hk
            have h2 : k - m ≤ D := hdiam m hm_mem k hk
            omega
          by_cases hmN : m + 1 < N
          · refine ⟨m, x, by omega, hmN, hx0, ?_, le_rfl, rfl, rfl, rfl, rfl⟩
            intro i hi hxi
            have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases hi0 : i = 0
            · left; exact hi0
            · by_cases hiN : i = N
              · right; right; right; exact hiN
              · have hi_in : i ∈ IntSupp x :=
                  Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hxi⟩
                rcases hsupp_m i hi_in with h1 | h2
                · right; left; exact h1
                · right; right; left; exact h2
          · refine ⟨N - 2, x, by omega, by omega, hx0, ?_, le_rfl, rfl, rfl, rfl, rfl⟩
            intro i hi hxi
            have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            by_cases hi0 : i = 0
            · left; exact hi0
            · by_cases hiN : i = N
              · right; right; right; exact hiN
              · have hi_in : i ∈ IntSupp x :=
                  Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hxi⟩
                have hi_ge : m ≤ i := Finset.min'_le (IntSupp x) i hi_in
                right; right; left
                omega
        · refine ⟨1, x, le_rfl, by omega, hx0, ?_, le_rfl, rfl, rfl, rfl, rfl⟩
          intro i hi hxi
          have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          by_cases hi0 : i = 0
          · left; exact hi0
          · by_cases hiN : i = N
            · right; right; right; exact hiN
            · exfalso
              exact hne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, hxi⟩⟩
      · by_cases hsmall : ∀ i ∈ IntSupp x, ∀ k ∈ IntSupp x, k - i ≤ D - 1
        · exact ih (D - 1) (by omega) x hx0 hsmall
        · push Not at hsmall
          rcases hsmall with ⟨i0, hi0, k0, hk0, hgt⟩
          have hne : (IntSupp x).Nonempty := ⟨i0, hi0⟩
          let p : ℕ := (IntSupp x).min' hne
          let q : ℕ := (IntSupp x).max' hne
          have hp_mem : p ∈ IntSupp x := Finset.min'_mem (IntSupp x) hne
          have hq_mem : q ∈ IntSupp x := Finset.max'_mem (IntSupp x) hne
          have hp_Ioo : 0 < p ∧ p < N := Finset.mem_Ioo.mp (Finset.mem_filter.mp hp_mem).1
          have hq_Ioo : 0 < q ∧ q < N := Finset.mem_Ioo.mp (Finset.mem_filter.mp hq_mem).1
          have hpi0 : p ≤ i0 := Finset.min'_le (IntSupp x) i0 hi0
          have hk0q : k0 ≤ q := Finset.le_max' (IntSupp x) k0 hk0
          have hqp_le : q - p ≤ D := hdiam p hp_mem q hq_mem
          have hqp_eq : q - p = D := by omega
          let r : ℕ := p + 1
          have h0p : 0 < p := hp_Ioo.1
          have hpr : p < r := by omega
          have hrq : r < q := by omega
          have hqN : q < N := hq_Ioo.2
          have hp_I : p ∈ I := Finset.mem_range.mpr (by omega)
          have hq_I : q ∈ I := Finset.mem_range.mpr (by omega)
          have hr_I : r ∈ I := Finset.mem_range.mpr (by omega)
          have h0_I : 0 ∈ I := Finset.mem_range.mpr (by omega)
          have hN_I : N ∈ I := Finset.mem_range.mpr (by omega)
          have hxp_pos : 0 < x p :=
            lt_of_le_of_ne (hx0 p hp_I) (Ne.symm (Finset.mem_filter.mp hp_mem).2)
          have hxq_pos : 0 < x q :=
            lt_of_le_of_ne (hx0 q hq_I) (Ne.symm (Finset.mem_filter.mp hq_mem).2)
          let d0 : ℚ := F4 (p : ℚ) (r : ℚ) (q : ℚ) (N : ℚ)
            (a ^ p) (a ^ r) (a ^ q) (a ^ N) (b ^ p) (b ^ r) (b ^ q) (b ^ N)
          let dp : ℚ := -F4 (0 : ℚ) (r : ℚ) (q : ℚ) (N : ℚ)
            (a ^ 0) (a ^ r) (a ^ q) (a ^ N) (b ^ 0) (b ^ r) (b ^ q) (b ^ N)
          let dr : ℚ := F4 (0 : ℚ) (p : ℚ) (q : ℚ) (N : ℚ)
            (a ^ 0) (a ^ p) (a ^ q) (a ^ N) (b ^ 0) (b ^ p) (b ^ q) (b ^ N)
          let dq : ℚ := -F4 (0 : ℚ) (p : ℚ) (r : ℚ) (N : ℚ)
            (a ^ 0) (a ^ p) (a ^ r) (a ^ N) (b ^ 0) (b ^ p) (b ^ r) (b ^ N)
          let dN : ℚ := F4 (0 : ℚ) (p : ℚ) (r : ℚ) (q : ℚ)
            (a ^ 0) (a ^ p) (a ^ r) (a ^ q) (b ^ 0) (b ^ p) (b ^ r) (b ^ q)
          have hd0_pos : 0 < d0 := F4_pos ha hab hb hpr hrq hqN
          have hdp_neg : dp < 0 := by
            have h := F4_pos ha hab hb (lt_trans h0p hpr) hrq hqN
            rw [Nat.cast_zero] at h
            dsimp only [dp]
            linarith
          have hdr_pos : 0 < dr := by
            have h := F4_pos ha hab hb h0p (lt_trans hpr hrq) hqN
            rw [Nat.cast_zero] at h
            exact h
          have hdq_neg : dq < 0 := by
            have h := F4_pos ha hab hb h0p hpr (lt_trans hrq hqN)
            rw [Nat.cast_zero] at h
            dsimp only [dq]
            linarith
          have hdN_pos : 0 < dN := by
            have h := F4_pos ha hab hb h0p hpr hrq
            rw [Nat.cast_zero] at h
            exact h
          have hcram := cramer5 (0 : ℚ) (p : ℚ) (r : ℚ) (q : ℚ) (N : ℚ)
            (a ^ 0) (a ^ p) (a ^ r) (a ^ q) (a ^ N)
            (b ^ 0) (b ^ p) (b ^ r) (b ^ q) (b ^ N)
          let δ : ℕ → ℚ := fun i =>
            (if i = 0 then d0 else 0) + (if i = p then dp else 0) +
            (if i = r then dr else 0) + (if i = q then dq else 0) +
            (if i = N then dN else 0)
          have hδ_sum : ∀ g : ℕ → ℚ,
              ∑ i ∈ I, δ i * g i =
                d0 * g 0 + dp * g p + dr * g r + dq * g q + dN * g N := by
            intro g
            have hexp : ∑ i ∈ I, δ i * g i =
                (∑ i ∈ I, if i = 0 then d0 * g i else 0) +
                (∑ i ∈ I, if i = p then dp * g i else 0) +
                (∑ i ∈ I, if i = r then dr * g i else 0) +
                (∑ i ∈ I, if i = q then dq * g i else 0) +
                (∑ i ∈ I, if i = N then dN * g i else 0) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              dsimp only [δ]
              split_ifs <;> ring
            rw [hexp]
            simp only [Finset.sum_ite_eq', h0_I, hp_I, hr_I, hq_I, hN_I, ite_true]
          let t : ℚ := min (x p / (-dp)) (x q / (-dq))
          have ht_pos : 0 < t :=
            lt_min (div_pos hxp_pos (by linarith)) (div_pos hxq_pos (by linarith))
          let x' : ℕ → ℚ := fun i => x i + t * δ i
          have hδ0 : δ 0 = d0 := by
            dsimp only [δ]
            have h1 : (0 : ℕ) ≠ p := by omega
            have h2 : (0 : ℕ) ≠ r := by omega
            have h3 : (0 : ℕ) ≠ q := by omega
            have h4 : (0 : ℕ) ≠ N := by omega
            simp only [ite_true, h1, h2, h3, h4, ite_false, add_zero]
          have hδp : δ p = dp := by
            dsimp only [δ]
            have h1 : p ≠ 0 := by omega
            have h2 : p ≠ r := by omega
            have h3 : p ≠ q := by omega
            have h4 : p ≠ N := by omega
            simp only [ite_true, h1, h2, h3, h4, ite_false, zero_add, add_zero]
          have hδq : δ q = dq := by
            dsimp only [δ]
            have h1 : q ≠ 0 := by omega
            have h2 : q ≠ p := by omega
            have h3 : q ≠ r := by omega
            have h4 : q ≠ N := by omega
            simp only [ite_true, h1, h2, h3, h4, ite_false, zero_add, add_zero]
          have hx'0 : ∀ i ∈ I, 0 ≤ x' i := by
            intro i hi
            dsimp only [x']
            by_cases hip : i = p
            · subst hip
              rw [hδp]
              have htp : t ≤ x p / (-dp) := min_le_left _ _
              have hmul : t * (-dp) ≤ x p := (le_div_iff₀ (by linarith)).mp htp
              linarith
            · by_cases hiq : i = q
              · subst hiq
                rw [hδq]
                have htq : t ≤ x q / (-dq) := min_le_right _ _
                have hmul : t * (-dq) ≤ x q := (le_div_iff₀ (by linarith)).mp htq
                linarith
              · have hδnn : 0 ≤ δ i := by
                  dsimp only [δ]
                  simp only [hip, hiq, ite_false]
                  split_ifs <;> linarith
                have hxi := hx0 i hi
                have hprod := mul_nonneg (le_of_lt ht_pos) hδnn
                linarith
          have hx'0_ge : x 0 ≤ x' 0 := by
            dsimp only [x']
            rw [hδ0]
            have hprod := mul_nonneg (le_of_lt ht_pos) (le_of_lt hd0_pos)
            linarith
          have hmom : ∀ g : ℕ → ℚ,
              d0 * g 0 + dp * g p + dr * g r + dq * g q + dN * g N = 0 →
              (∑ i ∈ I, x' i * g i) = ∑ i ∈ I, x i * g i := by
            intro g hg
            have hsplit : ∑ i ∈ I, x' i * g i =
                (∑ i ∈ I, x i * g i) + t * (∑ i ∈ I, δ i * g i) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              dsimp only [x']
              ring
            rw [hsplit, hδ_sum g, hg, mul_zero, add_zero]
          have hH1 : (∑ i ∈ I, x' i * (1 : ℚ) ^ i) = ∑ i ∈ I, x i * (1 : ℚ) ^ i := by
            refine hmom (fun i => (1 : ℚ) ^ i) ?_
            simp only [one_pow, mul_one]
            exact hcram.1
          have hV : (∑ i ∈ I, x' i * (i : ℚ)) = ∑ i ∈ I, x i * (i : ℚ) :=
            hmom (fun i => (i : ℚ)) hcram.2.1
          have hHa : (∑ i ∈ I, x' i * a ^ i) = ∑ i ∈ I, x i * a ^ i :=
            hmom (fun i => a ^ i) hcram.2.2.1
          have hHb : (∑ i ∈ I, x' i * b ^ i) = ∑ i ∈ I, x i * b ^ i :=
            hmom (fun i => b ^ i) hcram.2.2.2
          have hrange' : ∀ i ∈ IntSupp x', p ≤ i ∧ i ≤ q := by
            intro i hi
            have hi_Ioo : 0 < i ∧ i < N := Finset.mem_Ioo.mp (Finset.mem_filter.mp hi).1
            have hi_ne : x' i ≠ 0 := (Finset.mem_filter.mp hi).2
            by_cases hxi : x i ≠ 0
            · have hi_old : i ∈ IntSupp x :=
                Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr hi_Ioo, hxi⟩
              exact ⟨Finset.min'_le (IntSupp x) i hi_old, Finset.le_max' (IntSupp x) i hi_old⟩
            · push Not at hxi
              have hδne : δ i ≠ 0 := by
                intro h0
                apply hi_ne
                dsimp only [x']
                rw [hxi, h0, mul_zero, add_zero]
              dsimp only [δ] at hδne
              have hi0 : i ≠ 0 := by omega
              have hiN : i ≠ N := by omega
              simp only [hi0, hiN, ite_false, zero_add, add_zero] at hδne
              by_cases hip : i = p
              · omega
              · by_cases hir : i = r
                · omega
                · by_cases hiq : i = q
                  · omega
                  · simp only [hip, hir, hiq, ite_false, add_zero] at hδne
                    exact absurd rfl hδne
          have hdiam' : ∀ i ∈ IntSupp x', ∀ k ∈ IntSupp x', k - i ≤ D - 1 := by
            rcases le_total (x p / (-dp)) (x q / (-dq)) with hle_pq | hle_qp
            · have ht_eq : t = x p / (-dp) := min_eq_left hle_pq
              have hxp0 : x' p = 0 := by
                dsimp only [x']
                rw [hδp, ht_eq]
                have hne_dp : -dp ≠ 0 := by linarith
                have hc : x p / (-dp) * (-dp) = x p := div_mul_cancel₀ (x p) hne_dp
                linarith
              intro i hi k hk
              have hri := hrange' i hi
              have hrk := hrange' k hk
              have hip : i ≠ p := by
                intro heq
                subst heq
                exact (Finset.mem_filter.mp hi).2 hxp0
              omega
            · have ht_eq : t = x q / (-dq) := min_eq_right hle_qp
              have hxq0 : x' q = 0 := by
                dsimp only [x']
                rw [hδq, ht_eq]
                have hne_dq : -dq ≠ 0 := by linarith
                have hc : x q / (-dq) * (-dq) = x q := div_mul_cancel₀ (x q) hne_dq
                linarith
              intro i hi k hk
              have hri := hrange' i hi
              have hrk := hrange' k hk
              have hkq : k ≠ q := by
                intro heq
                subst heq
                exact (Finset.mem_filter.mp hk).2 hxq0
              omega
          rcases ih (D - 1) (by omega) x' hx'0 hdiam' with
            ⟨j, y, hj1, hjN, hy0, hysupp, hyx0, hyH1, hyV, hyHa, hyHb⟩
          exact ⟨j, y, hj1, hjN, hy0, hysupp, le_trans hx'0_ge hyx0,
            hyH1.trans hH1, hyV.trans hV, hyHa.trans hHa, hyHb.trans hHb⟩
  intro x hx0
  refine hmain N x hx0 ?_
  intro i hi k hk
  have hk_lt : k < N := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hk).1).2
  omega
