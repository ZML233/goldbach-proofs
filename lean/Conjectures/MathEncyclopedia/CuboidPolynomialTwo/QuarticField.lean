import Conjectures.MathEncyclopedia.CuboidPolynomialTwo.QuarticFieldLocal
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Quartic Number Field Entry Point and 2-adic Local Obstruction

Exports the full quartic field theory (via QuarticFieldLocal, QuarticFieldSelmer,
QuarticFieldInvariants, QuarticFieldBase) and proves chi1_mumford_zero and
mumford_local_obstructions.
-/

namespace Conjectures.MathEncyclopedia.CuboidPolynomialTwo

open Polynomial NumberField


/-! ### Part 5D: 2-adic `chi1` Obstruction `chi1_mumford_zero` -/

private lemma padicValRat_2_two : padicValRat 2 (2 : ℚ) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, padicValRat.self (by decide)]

private lemma padicValRat_2_three : padicValRat 2 (3 : ℚ) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (3 : ℚ) = ((3 : ℤ) : ℚ) by norm_num, padicValRat.of_int]
  have h0 : padicValInt 2 3 = 0 := by
    by_contra hne
    have hge : 1 ≤ padicValInt 2 3 := by omega
    have hdvd : (2 : ℤ) ^ 1 ∣ 3 := (padicValInt_dvd_iff (p := 2) 1 3).mpr (Or.inr hge)
    revert hdvd
    decide
  simp [h0]

private lemma padicValRat_2_four : padicValRat 2 (4 : ℚ) = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, padicValRat.pow (2 : ℚ), padicValRat_2_two]
  norm_num

private lemma padicValRat_2_sixteen : padicValRat 2 (16 : ℚ) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num, padicValRat.pow (2 : ℚ), padicValRat_2_two]
  norm_num

private lemma padicValRat_2_thirtytwo : padicValRat 2 (32 : ℚ) = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (32 : ℚ) = (2 : ℚ) ^ 5 by norm_num, padicValRat.pow (2 : ℚ), padicValRat_2_two]
  norm_num

private lemma padicValRat_2_fortyeight : padicValRat 2 (48 : ℚ) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show (48 : ℚ) = 16 * 3 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
    padicValRat_2_sixteen, padicValRat_2_three, add_zero]

private lemma vPi2_neg (x : K) : vPi2 (-x) = vPi2 x :=
  vPi_neg prime_pi2O x

private lemma vPi2_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    vPi2 (x * y) = vPi2 x + vPi2 y :=
  vPi_mul prime_pi2O hx hy

private lemma vPi2_pow {x : K} (hx : x ≠ 0) (n : ℕ) :
    vPi2 (x ^ n) = (n : ℤ) * vPi2 x :=
  vPi_pow prime_pi2O hx n

private lemma vPi2_add_eq_left {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hlt : vPi2 x < vPi2 y) :
    x + y ≠ 0 ∧ vPi2 (x + y) = vPi2 x :=
  vPi_add_eq_left prime_pi2O hx hy hlt

private lemma vPi2_add_ge {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (vPi2 x) (vPi2 y) ≤ vPi2 (x + y) :=
  vPi_add_ge prime_pi2O hx hy hxy

private lemma padicValRat_2_sub_one_ge_one {t : ℚ} (ht : t ≠ 0) (hv : padicValRat 2 t = 0) :
    t - 1 = 0 ∨ 1 ≤ padicValRat 2 (t - 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases h1 : t = 1
  · exact Or.inl (by simp [h1])
  · right
    set tn : ℤ := t.num
    set td : ℕ := t.den
    have hnum0 : tn ≠ 0 := Rat.num_ne_zero.mpr ht
    have hden0 : (td : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr t.den_nz
    have ht_eq : t = (tn : ℚ) / ((td : ℤ) : ℚ) := by
      dsimp only [tn, td]; simpa using (Rat.num_div_den t).symm
    have hcop : Nat.Coprime tn.natAbs td := t.reduced
    have hv_diff : (padicValInt 2 tn : ℤ) - (padicValInt 2 (td : ℤ) : ℤ) = 0 := by
      have h := hv
      rw [ht_eq, padicValRat.div (Int.cast_ne_zero.mpr hnum0) (Int.cast_ne_zero.mpr hden0),
        padicValRat.of_int, padicValRat.of_int] at h
      exact h
    have hndvd_den : ¬ (2 : ℤ) ∣ (td : ℤ) := by
      intro hd2
      have hden_ge1 : 1 ≤ padicValInt 2 (td : ℤ) :=
        ((padicValInt_dvd_iff (p := 2) 1 (td : ℤ)).mp (by simpa using hd2)).resolve_left hden0
      have hnum_ge1 : 1 ≤ padicValInt 2 tn := by omega
      have hnum_dvdZ : (2 : ℤ) ∣ tn := by
        simpa using (padicValInt_dvd_iff (p := 2) 1 tn).mpr (Or.inr hnum_ge1)
      have hnum_dvd : 2 ∣ tn.natAbs := Int.natCast_dvd.mp hnum_dvdZ
      have hden_dvd : 2 ∣ td := Int.ofNat_dvd.mp hd2
      have h2dvd1 : 2 ∣ Nat.gcd tn.natAbs td := Nat.dvd_gcd hnum_dvd hden_dvd
      rw [hcop.gcd_eq_one] at h2dvd1
      omega
    have hndvd_num : ¬ (2 : ℤ) ∣ tn := by
      intro hd2
      have hnum_ge1 : 1 ≤ padicValInt 2 tn :=
        ((padicValInt_dvd_iff (p := 2) 1 tn).mp (by simpa using hd2)).resolve_left hnum0
      have hden_ge1 : 1 ≤ padicValInt 2 (td : ℤ) := by omega
      have hden_dvd : (2 : ℤ) ∣ (td : ℤ) := by
        simpa using (padicValInt_dvd_iff (p := 2) 1 (td : ℤ)).mpr (Or.inr hden_ge1)
      exact hndvd_den hden_dvd
    have hsub_dvd : (2 : ℤ) ∣ tn - (td : ℤ) := by omega
    have hsub_ne : tn - (td : ℤ) ≠ 0 := by
      intro h0
      apply h1
      rw [ht_eq]
      have heq : (tn : ℚ) = ((td : ℤ) : ℚ) := by
        exact_mod_cast (sub_eq_zero.mp h0)
      rw [heq, div_self (Int.cast_ne_zero.mpr hden0)]
    have ht1_eq : t - 1 = ((tn - (td : ℤ) : ℤ) : ℚ) / ((td : ℤ) : ℚ) := by
      rw [ht_eq]
      have hdQ : (td : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.den_nz
      push_cast
      rw [sub_div, div_self hdQ]
    rw [ht1_eq, padicValRat.div (Int.cast_ne_zero.mpr hsub_ne) (Int.cast_ne_zero.mpr hden0),
      padicValRat.of_int, padicValRat.of_int]
    have h1ge : 1 ≤ padicValInt 2 (tn - (td : ℤ)) :=
      ((padicValInt_dvd_iff (p := 2) 1 _).mp (by simpa using hsub_dvd)).resolve_left hsub_ne
    have hden0v : padicValInt 2 (td : ℤ) = 0 := by
      by_contra hne
      have hge : 1 ≤ padicValInt 2 (td : ℤ) := by omega
      have hdvd : (2 : ℤ) ∣ (td : ℤ) := by
        simpa using (padicValInt_dvd_iff (p := 2) 1 (td : ℤ)).mpr (Or.inr hge)
      exact hndvd_den hdvd
    omega

private lemma vPi2_and_chi1_theta_cube_sub_odd {t : ℚ} (ht : t ≠ 0) (hv : padicValRat 2 t = 0) :
    theta ^ 3 - algebraMap ℚ K t ≠ 0 ∧ vPi2 (theta ^ 3 - algebraMap ℚ K t) = 1 ∧
      chi1 (theta ^ 3 - algebraMap ℚ K t) = 1 := by
  set uO : 𝓞 K := ((3 : ℤ) : 𝓞 K) + ((3 : ℤ) : 𝓞 K) * pi2O + ((1 : ℤ) : 𝓞 K) * pi2O ^ 2
      + ((0 : ℤ) : 𝓞 K) * pi2O ^ 3
  have hu_ndvd : ¬ pi2O ∣ uO := by
    rw [pi2O_dvd_iff_bit0O_eq_zero, bit0O_linear]
    decide
  have hu0 : uO ≠ 0 := fun h0 => hu_ndvd (h0 ▸ dvd_zero _)
  have hbase : theta ^ 3 - 1 = ((pi2O * uO : 𝓞 K) : K) := by
    dsimp only [uO]
    simp only [map_mul, map_add, map_pow, map_intCast, coe_pi2O, pi2]
    push_cast
    ring
  have hbase0 : theta ^ 3 - 1 ≠ 0 := by
    rw [hbase]
    exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mul_ne_zero prime_pi2O.ne_zero hu0)
  have hbase_v : vPi2 (theta ^ 3 - 1) = 1 := by
    rw [hbase, vPi2, vPi_coe prime_pi2O (mul_ne_zero prime_pi2O.ne_zero hu0),
      vPiO_mul prime_pi2O prime_pi2O.ne_zero hu0, vPiO_self prime_pi2O,
      (vPiO_eq_zero_iff prime_pi2O hu0).mpr hu_ndvd]
    rfl
  have hbase_chi : chi1 (theta ^ 3 - 1) = 1 := by
    rw [hbase, chi1_coe (mul_ne_zero prime_pi2O.ne_zero hu0),
      chi1O_eq_bit1O_of_eq_pow_mul (v := 1) hu_ndvd (by simp), bit1O_linear]
    decide
  have hsplit : theta ^ 3 - algebraMap ℚ K t = (theta ^ 3 - 1) + (-(algebraMap ℚ K (t - 1))) := by
    simp only [map_sub, map_one]; ring
  rw [hsplit]
  rcases padicValRat_2_sub_one_ge_one ht hv with ht10 | ht1ge
  · rw [ht10, map_zero, neg_zero, add_zero]
    exact ⟨hbase0, hbase_v, hbase_chi⟩
  · have ht1_ne : t - 1 ≠ 0 := by
      intro h0; rw [h0, padicValRat.zero] at ht1ge; omega
    have hK_ne : -(algebraMap ℚ K (t - 1)) ≠ 0 :=
      neg_ne_zero.mpr (algMap_ne_zero ht1_ne)
    have hK_v : 4 ≤ vPi2 (-(algebraMap ℚ K (t - 1))) := by
      rw [vPi2_neg, vPi2_rat ht1_ne]
      omega
    have hv_res := vPi2_add_eq_left hbase0 hK_ne (by linarith)
    have hchi_res := chi1_add_eq_left hbase0 hK_ne (by linarith)
    exact ⟨hv_res.1, by rw [hv_res.2, hbase_v], by rw [hchi_res, hbase_chi]⟩

private lemma vPi2_and_chi1_theta_pow6_add_odd {c : ℚ} (hc : c ≠ 0) (hv : padicValRat 2 c = 0) :
    theta ^ 6 + algebraMap ℚ K c ≠ 0 ∧ vPi2 (theta ^ 6 + algebraMap ℚ K c) = 2 ∧
      chi1 (theta ^ 6 + algebraMap ℚ K c) = 0 := by
  set uO : 𝓞 K := ((15 : ℤ) : 𝓞 K) + ((20 : ℤ) : 𝓞 K) * pi2O + ((15 : ℤ) : 𝓞 K) * pi2O ^ 2
      + ((6 : ℤ) : 𝓞 K) * pi2O ^ 3
  set ufull : 𝓞 K := uO + pi2O ^ 4
  have hu_ndvd : ¬ pi2O ∣ ufull := by
    rw [pi2O_dvd_iff_bit0O_eq_zero, bit0O_add, bit0O_linear, bit0O_pi2O_pow_ge_two (by decide)]
    decide
  have hu0 : ufull ≠ 0 := fun h0 => hu_ndvd (h0 ▸ dvd_zero _)
  have hu_bit1 : bit1O ufull = 0 := by
    rw [bit1O_add, bit1O_linear, bit1O_pi2O_pow_ge_two (by decide)]
    decide
  set main : K := ((pi2O ^ 2 * ufull : 𝓞 K) : K)
  have hmain0 : main ≠ 0 :=
    NumberField.RingOfIntegers.coe_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero 2 prime_pi2O.ne_zero) hu0)
  have hmain_v : vPi2 main = 2 := by
    rw [vPi2, vPi_coe prime_pi2O (mul_ne_zero (pow_ne_zero 2 prime_pi2O.ne_zero) hu0),
      vPiO_mul prime_pi2O (pow_ne_zero 2 prime_pi2O.ne_zero) hu0,
      vPiO_pow prime_pi2O prime_pi2O.ne_zero, vPiO_self prime_pi2O,
      (vPiO_eq_zero_iff prime_pi2O hu0).mpr hu_ndvd]
    rfl
  have hmain_chi : chi1 main = 0 := by
    rw [chi1_coe (mul_ne_zero (pow_ne_zero 2 prime_pi2O.ne_zero) hu0),
      chi1O_eq_bit1O_of_eq_pow_mul (v := 2) hu_ndvd rfl, hu_bit1]
  have hsplit : theta ^ 6 + algebraMap ℚ K c = main + (2 + 6 * pi2 + algebraMap ℚ K (c - 1)) := by
    dsimp only [main, ufull, uO]
    simp only [map_mul, map_add, map_sub, map_pow, map_intCast, map_one, coe_pi2O, pi2]
    push_cast
    ring
  set rem : K := 2 + 6 * pi2 + algebraMap ℚ K (c - 1)
  have h26 : vPi2 (2 + 6 * pi2) = 4 ∧ 2 + 6 * pi2 ≠ 0 := by
    have hpi0 : pi2 ≠ 0 := by
      rw [← coe_pi2O]
      exact NumberField.RingOfIntegers.coe_ne_zero_iff.mpr prime_pi2O.ne_zero
    have h6pi : 6 * pi2 ≠ 0 := mul_ne_zero (by norm_num) hpi0
    have hv6pi : vPi2 (6 * pi2) = 5 := by
      have h6 : vPi2 (6 : K) = 4 := by
        have h := vPi2_rat (q := 6) (by norm_num)
        have h6v : padicValRat 2 (6 : ℚ) = 1 := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          rw [show (6 : ℚ) = 2 * 3 by norm_num, padicValRat.mul (by norm_num) (by norm_num),
            padicValRat_2_two, padicValRat_2_three, add_zero]
        rw [map_ofNat, h6v] at h
        linarith
      have hvpi : vPi2 pi2 = 1 := by
        have h := vPi_coe prime_pi2O prime_pi2O.ne_zero
        rw [vPiO_self prime_pi2O] at h
        simpa [vPi2, coe_pi2O] using h
      rw [vPi2_mul (by norm_num) hpi0, h6, hvpi]
      norm_num
    have hres := vPi2_add_eq_left (by norm_num : (2 : K) ≠ 0) h6pi (by rw [vPi2_two, hv6pi]; omega)
    exact ⟨by rw [hres.2, vPi2_two], hres.1⟩
  have hrem_ge4 : rem = 0 ∨ 4 ≤ vPi2 rem := by
    by_cases hrem0 : rem = 0
    · exact Or.inl hrem0
    · right
      rcases padicValRat_2_sub_one_ge_one hc hv with hc10 | hc1ge
      · have heq : rem = 2 + 6 * pi2 := by dsimp only [rem]; rw [hc10, map_zero, add_zero]
        rw [heq, h26.1]
      · have hc1_ne : c - 1 ≠ 0 := by intro h0; rw [h0, padicValRat.zero] at hc1ge; omega
        have hge := vPi2_add_ge h26.2 (algMap_ne_zero hc1_ne) hrem0
        change min (vPi2 (2 + 6 * pi2)) (vPi2 (algebraMap ℚ K (c - 1))) ≤ vPi2 rem at hge
        rw [h26.1, vPi2_rat hc1_ne] at hge
        omega
  rw [hsplit]
  rcases hrem_ge4 with h0 | hge4
  · rw [h0, add_zero]
    exact ⟨hmain0, hmain_v, hmain_chi⟩
  · have hrem_ne : rem ≠ 0 := by intro h0; rw [h0] at hge4; simp [vPi2, vPi] at hge4
    have hv_res := vPi2_add_eq_left hmain0 hrem_ne (by linarith)
    have hchi_res := chi1_add_eq_left hmain0 hrem_ne (by linarith)
    exact ⟨hv_res.1, by rw [hv_res.2, hmain_v], by rw [hchi_res, hmain_chi]⟩

private lemma padicValRat_2_FEval_neg {u : ℚ} (hu : u ≠ 0) (hlt : padicValRat 2 u < 0) :
    FEval u ≠ 0 ∧ padicValRat 2 (FEval u) = 5 * padicValRat 2 u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set k := padicValRat 2 u
  have hge_rest : ∀ a b : ℚ, (a = 0 ∨ 4 * k + 1 ≤ padicValRat 2 a) →
      (b = 0 ∨ 4 * k + 1 ≤ padicValRat 2 b) →
      a + b = 0 ∨ 4 * k + 1 ≤ padicValRat 2 (a + b) := by
    intro a b ha hb
    by_cases hab : a + b = 0
    · exact Or.inl hab
    · right
      rcases ha with rfl | ha1
      · rcases hb with rfl | hb1
        · exact (hab (by ring)).elim
        · simpa using hb1
      · rcases hb with rfl | hb1
        · simpa using ha1
        · exact le_trans (le_min ha1 hb1) (padicValRat.min_le_padicValRat_add hab)
  have h16 : padicValRat 2 (16 : ℚ) = 4 := padicValRat_2_sixteen
  have h48 : padicValRat 2 (48 : ℚ) = 4 := padicValRat_2_fortyeight
  have ht3 : 16 * u ^ 3 = 0 ∨ 4 * k + 1 ≤ padicValRat 2 (16 * u ^ 3) := by
    right; rw [padicValRat.mul (by norm_num) (pow_ne_zero 3 hu), padicValRat.pow u, h16]; omega
  have ht2 : -(48 * u ^ 2) = 0 ∨ 4 * k + 1 ≤ padicValRat 2 (-(48 * u ^ 2)) := by
    right; rw [padicValRat.neg, padicValRat.mul (by norm_num) (pow_ne_zero 2 hu),
      padicValRat.pow u, h48]; omega
  have ht1 : 48 * u = 0 ∨ 4 * k + 1 ≤ padicValRat 2 (48 * u) := by
    right; rw [padicValRat.mul (by norm_num) hu, h48]; omega
  have ht0 : (-16 : ℚ) = 0 ∨ 4 * k + 1 ≤ padicValRat 2 (-16 : ℚ) := by
    right; rw [padicValRat.neg, h16]; omega
  set rest : ℚ := 16 * u ^ 3 + -(48 * u ^ 2) + 48 * u + (-16)
  have hrest : rest = 0 ∨ 4 * k + 1 ≤ padicValRat 2 rest :=
    hge_rest _ _ (hge_rest _ _ (hge_rest _ _ ht3 ht2) ht1) ht0
  have hqU : u ^ 4 + 16 * u ^ 3 - 48 * u ^ 2 + 48 * u - 16 = u ^ 4 + rest := by
    dsimp only [rest]; ring
  have hqU_res : u ^ 4 + rest ≠ 0 ∧ padicValRat 2 (u ^ 4 + rest) = 4 * k := by
    have hu4v : padicValRat 2 (u ^ 4) = 4 * k := by rw [padicValRat.pow u]; norm_num; rfl
    rcases hrest with h0 | hge
    · rw [h0, add_zero]; exact ⟨pow_ne_zero 4 hu, hu4v⟩
    · by_cases h0 : rest = 0
      · rw [h0, add_zero]; exact ⟨pow_ne_zero 4 hu, hu4v⟩
      · have hres := padicValRat_add_eq_left (pow_ne_zero 4 hu) h0 (by linarith)
        exact ⟨hres.1, by rw [hres.2, hu4v]⟩
  rw [FEval, hqU]
  refine ⟨mul_ne_zero hu hqU_res.1, ?_⟩
  rw [padicValRat.mul hu hqU_res.1, hqU_res.2]
  ring

private lemma padicValRat_2_add_ge_helper {M : ℤ} {a b : ℚ}
    (ha : a = 0 ∨ M ≤ padicValRat 2 a) (hb : b = 0 ∨ M ≤ padicValRat 2 b) :
    a + b = 0 ∨ M ≤ padicValRat 2 (a + b) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · right
    rcases ha with rfl | ha1
    · rcases hb with rfl | hb1
      · exact (hab (by ring)).elim
      · simpa using hb1
    · rcases hb with rfl | hb1
      · simpa using ha1
      · exact le_trans (le_min ha1 hb1) (padicValRat.min_le_padicValRat_add hab)

private lemma padicValRat_2_neg_ge {M : ℤ} {a : ℚ} (ha : a = 0 ∨ M ≤ padicValRat 2 a) :
    -a = 0 ∨ M ≤ padicValRat 2 (-a) := by
  rcases ha with rfl | h
  · exact Or.inl (by simp)
  · exact Or.inr (by simpa using h)

private lemma padicValRat_2_const_mul_ge {M : ℤ} {c a : ℚ}
    (hc : c ≠ 0) (ha : a = 0 ∨ M - padicValRat 2 c ≤ padicValRat 2 a) :
    c * a = 0 ∨ M ≤ padicValRat 2 (c * a) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases ha with rfl | h
  · exact Or.inl (by simp)
  · by_cases ha0 : a = 0
    · exact Or.inl (by simp [ha0])
    · right; rw [padicValRat.mul hc ha0]; linarith

/-- Impossible Case 1 (`a = 1, b = 2`) for degree-2 Mumford divisors of `FCurve`. -/
private lemma mumford_deg2_impossible_a1_b2 {s1 s2 v1 v0 : ℚ}
    (hs1 : s1 ≠ 0) (hs2 : s2 ≠ 0)
    (ha : padicValRat 2 s1 = 1) (hb : padicValRat 2 s2 = 2)
    (hA : v0 ^ 2 - s2 * v1 ^ 2 = mumfordRemA s1 s2)
    (hB : 2 * v0 * v1 + s1 * v1 ^ 2 = mumfordRemB s1 s2) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set c1 : ℚ := s1 / 2
  set c2 : ℚ := s2 / 4
  have hc10 : c1 ≠ 0 := div_ne_zero hs1 (by norm_num)
  have hc20 : c2 ≠ 0 := div_ne_zero hs2 (by norm_num)
  have hvc1 : padicValRat 2 c1 = 0 := by
    dsimp only [c1]; rw [padicValRat.div hs1 (by norm_num), ha, padicValRat_2_two]; ring
  have hvc2 : padicValRat 2 c2 = 0 := by
    dsimp only [c2]
    rw [padicValRat.div hs2 (by norm_num), hb, padicValRat_2_four]
    ring
  have hs1eq : s1 = 2 * c1 := by dsimp only [c1]; ring
  have hs2eq : s2 = 4 * c2 := by dsimp only [c2]; ring
  -- Show v_2(mumfordRemA s1 s2) = 5
  have hvA : mumfordRemA s1 s2 ≠ 0 ∧ padicValRat 2 (mumfordRemA s1 s2) = 5 := by
    have hA_eq : mumfordRemA s1 s2 =
        32 * (-c1 ^ 3 * c2) + 32 * (2 * (-4 * c1 ^ 2 * c2 + c1 * c2 ^ 2 + 6 * c1 * c2 + 4 * c2 ^ 2 - 3 * c2)) := by
      rw [hs1eq, hs2eq, mumfordRemA]; ring
    have hmain0 : 32 * (-c1 ^ 3 * c2) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hc10)) hc20)
    have hmain_v : padicValRat 2 (32 * (-c1 ^ 3 * c2)) = 5 := by
      rw [padicValRat.mul (by norm_num) (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 3 hc10)) hc20),
        padicValRat.mul (neg_ne_zero.mpr (pow_ne_zero 3 hc10)) hc20, padicValRat.neg,
        padicValRat.pow c1, hvc1, hvc2, padicValRat_2_thirtytwo]
      ring
    set expr := -4 * c1 ^ 2 * c2 + c1 * c2 ^ 2 + 6 * c1 * c2 + 4 * c2 ^ 2 - 3 * c2
    have hexpr_nn : expr = 0 ∨ 0 ≤ padicValRat 2 expr := by
      have hm : ∀ (m : ℤ) (i j : ℕ),
          (m : ℚ) * c1 ^ i * c2 ^ j = 0 ∨ 0 ≤ padicValRat 2 ((m : ℚ) * c1 ^ i * c2 ^ j) := by
        intro m i j
        by_cases hm0 : (m : ℚ) = 0
        · exact Or.inl (by simp [hm0])
        · right
          rw [padicValRat.mul (mul_ne_zero hm0 (pow_ne_zero i hc10)) (pow_ne_zero j hc20),
            padicValRat.mul hm0 (pow_ne_zero i hc10), padicValRat.pow c1, padicValRat.pow c2,
            padicValRat.of_int, hvc1, hvc2]
          simp
      have heq : expr = ((-4 : ℤ) : ℚ) * c1 ^ 2 * c2 ^ 1 + ((1 : ℤ) : ℚ) * c1 ^ 1 * c2 ^ 2
          + ((6 : ℤ) : ℚ) * c1 ^ 1 * c2 ^ 1 + ((4 : ℤ) : ℚ) * c1 ^ 0 * c2 ^ 2
          + ((-3 : ℤ) : ℚ) * c1 ^ 0 * c2 ^ 1 := by
        dsimp only [expr]; push_cast; ring
      rw [heq]
      exact padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper
        (padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper (hm (-4) 2 1) (hm 1 1 2))
          (hm 6 1 1)) (hm 4 0 2)) (hm (-3) 0 1)
    rw [hA_eq]
    rcases hexpr_nn with h0 | hnn
    · rw [h0, mul_zero, mul_zero, add_zero]; exact ⟨hmain0, hmain_v⟩
    · by_cases h0 : expr = 0
      · rw [h0, mul_zero, mul_zero, add_zero]; exact ⟨hmain0, hmain_v⟩
      · have h2ne : 32 * (2 * expr) ≠ 0 := mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) h0)
        have h2v : 6 ≤ padicValRat 2 (32 * (2 * expr)) := by
          rw [padicValRat.mul (by norm_num) (mul_ne_zero (by norm_num) h0),
            padicValRat.mul (by norm_num) h0, padicValRat_2_thirtytwo, padicValRat_2_two]
          linarith
        have hres := padicValRat_add_eq_left hmain0 h2ne (by linarith)
        exact ⟨hres.1, by rw [hres.2, hmain_v]⟩
  -- Show v_2(mumfordRemB s1 s2) >= 5 (or = 0)
  have hvB : mumfordRemB s1 s2 = 0 ∨ 5 ≤ padicValRat 2 (mumfordRemB s1 s2) := by
    have hB_eq : mumfordRemB s1 s2 =
        16 * ((c1 - 1) * (c1 ^ 3 + c1 ^ 2 + c1 + 1)
          + c2 * ((c2 - 1) - 3 * (c1 - 1) * (c1 + 1) - 2)
          + 2 * (4 * c1 ^ 3 - 6 * c1 ^ 2 - 8 * c1 * c2 + 3 * c1 + 6 * c2)) := by
      rw [hs1eq, hs2eq, mumfordRemB]; ring
    have hc1sub := padicValRat_2_sub_one_ge_one hc10 hvc1
    have hc2sub := padicValRat_2_sub_one_ge_one hc20 hvc2
    have hnn_poly : ∀ (x : ℚ), (x = 0 ∨ 0 ≤ padicValRat 2 x) →
        ∀ (y : ℚ), (y = 0 ∨ 0 ≤ padicValRat 2 y) → x * y = 0 ∨ 0 ≤ padicValRat 2 (x * y) := by
      intro x hx y hy
      by_cases hx0 : x = 0
      · exact Or.inl (by simp [hx0])
      · by_cases hy0 : y = 0
        · exact Or.inl (by simp [hy0])
        · right; rw [padicValRat.mul hx0 hy0]; linarith [hx.resolve_left hx0, hy.resolve_left hy0]
    have hge1_mul_nn : ∀ (x y : ℚ), (x = 0 ∨ 1 ≤ padicValRat 2 x) → (y = 0 ∨ 0 ≤ padicValRat 2 y) →
        x * y = 0 ∨ 1 ≤ padicValRat 2 (x * y) := by
      intro x y hx hy
      by_cases hx0 : x = 0
      · exact Or.inl (by simp [hx0])
      · by_cases hy0 : y = 0
        · exact Or.inl (by simp [hy0])
        · right; rw [padicValRat.mul hx0 hy0]; linarith [hx.resolve_left hx0, hy.resolve_left hy0]
    have hint : ∀ z : ℤ, (z : ℚ) = 0 ∨ 0 ≤ padicValRat 2 (z : ℚ) := fun z =>
      Or.inr (by rw [padicValRat.of_int]; exact Int.natCast_nonneg _)
    have hc1nn : c1 = 0 ∨ 0 ≤ padicValRat 2 c1 := Or.inr (by omega)
    have hc2nn : c2 = 0 ∨ 0 ≤ padicValRat 2 c2 := Or.inr (by omega)
    have ht1 : (c1 - 1) * (c1 ^ 3 + c1 ^ 2 + c1 + 1) = 0 ∨
        1 ≤ padicValRat 2 ((c1 - 1) * (c1 ^ 3 + c1 ^ 2 + c1 + 1)) := by
      apply hge1_mul_nn _ _ hc1sub
      have h1 : c1 ^ 3 + c1 ^ 2 + c1 + 1 = c1 * (c1 * c1) + c1 * c1 + c1 + ((1 : ℤ) : ℚ) := by
        push_cast; ring
      rw [h1]
      exact padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper
        (padicValRat_2_add_ge_helper (hnn_poly _ hc1nn _ (hnn_poly _ hc1nn _ hc1nn))
          (hnn_poly _ hc1nn _ hc1nn)) hc1nn) (hint 1)
    have ht2 : c2 * ((c2 - 1) - 3 * (c1 - 1) * (c1 + 1) - 2) = 0 ∨
        1 ≤ padicValRat 2 (c2 * ((c2 - 1) - 3 * (c1 - 1) * (c1 + 1) - 2)) := by
      rw [mul_comm]
      apply hge1_mul_nn _ _ _ hc2nn
      have h1 : (c2 - 1) - 3 * (c1 - 1) * (c1 + 1) - 2 =
          (c2 - 1) + (c1 - 1) * (((-3 : ℤ) : ℚ) * (c1 + ((1 : ℤ) : ℚ))) + ((-2 : ℤ) : ℚ) := by
        push_cast; ring
      rw [h1]
      have h2ge : ((-2 : ℤ) : ℚ) = 0 ∨ 1 ≤ padicValRat 2 ((-2 : ℤ) : ℚ) := by
        right; push_cast; rw [padicValRat.neg, padicValRat_2_two]
      exact padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper hc2sub
        (hge1_mul_nn _ _ hc1sub (hnn_poly _ (hint (-3)) _ (padicValRat_2_add_ge_helper hc1nn (hint 1))))) h2ge
    have ht3 : 2 * (4 * c1 ^ 3 - 6 * c1 ^ 2 - 8 * c1 * c2 + 3 * c1 + 6 * c2) = 0 ∨
        1 ≤ padicValRat 2 (2 * (4 * c1 ^ 3 - 6 * c1 ^ 2 - 8 * c1 * c2 + 3 * c1 + 6 * c2)) := by
      apply hge1_mul_nn 2 _ (Or.inr (by rw [padicValRat_2_two]))
      have h1 : 4 * c1 ^ 3 - 6 * c1 ^ 2 - 8 * c1 * c2 + 3 * c1 + 6 * c2 =
          ((4 : ℤ) : ℚ) * (c1 * (c1 * c1)) + ((-6 : ℤ) : ℚ) * (c1 * c1) + ((-8 : ℤ) : ℚ) * (c1 * c2)
            + ((3 : ℤ) : ℚ) * c1 + ((6 : ℤ) : ℚ) * c2 := by push_cast; ring
      rw [h1]
      exact padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper
        (padicValRat_2_add_ge_helper (hnn_poly _ (hint 4) _ (hnn_poly _ hc1nn _ (hnn_poly _ hc1nn _ hc1nn)))
          (hnn_poly _ (hint (-6)) _ (hnn_poly _ hc1nn _ hc1nn)))
        (hnn_poly _ (hint (-8)) _ (hnn_poly _ hc1nn _ hc2nn)))
        (hnn_poly _ (hint 3) _ hc1nn)) (hnn_poly _ (hint 6) _ hc2nn)
    have hinner := padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper ht1 ht2) ht3
    rw [hB_eq]
    rcases hinner with h0 | hge1
    · exact Or.inl (by rw [h0, mul_zero])
    · by_cases h0 : (c1 - 1) * (c1 ^ 3 + c1 ^ 2 + c1 + 1)
          + c2 * ((c2 - 1) - 3 * (c1 - 1) * (c1 + 1) - 2)
          + 2 * (4 * c1 ^ 3 - 6 * c1 ^ 2 - 8 * c1 * c2 + 3 * c1 + 6 * c2) = 0
      · exact Or.inl (by rw [h0, mul_zero])
      · right
        rw [padicValRat.mul (by norm_num) h0, padicValRat_2_sixteen]
        linarith
  -- Now derive contradiction from v0^2 - 4*c2*v1^2 = A (v_2 = 5) and 2*v0*v1 + 2*c1*v1^2 = B (v_2 >= 5)
  by_cases hv0 : v0 = 0
  · rw [hv0, zero_pow (by decide), zero_sub] at hA
    have hv1 : v1 ≠ 0 := by rintro rfl; simp at hA; exact hvA.1 hA.symm
    have h := congrArg (padicValRat 2) hA
    rw [padicValRat.neg, padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1, hb, hvA.2] at h
    omega
  · by_cases hv1 : v1 = 0
    · rw [hv1, zero_pow (by decide), mul_zero, sub_zero] at hA
      have h := congrArg (padicValRat 2) hA
      rw [padicValRat.pow v0, hvA.2] at h
      omega
    · rcases lt_trichotomy (padicValRat 2 v0) (padicValRat 2 v1 + 1) with hlt | heq | hgt
      · have hlt2 : padicValRat 2 (v0 ^ 2) < padicValRat 2 (s2 * v1 ^ 2) := by
          rw [padicValRat.pow v0, padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1, hb]
          omega
        have hres := padicValRat_sub_eq_left (pow_ne_zero 2 hv0) (mul_ne_zero hs2 (pow_ne_zero 2 hv1)) hlt2
        rw [hA, hvA.2, padicValRat.pow v0] at hres
        omega
      · -- v_2(v0) = v_2(v1) + 1: look at B = 2*v1*(v0 + c1*v1)!
        have hBfac : 2 * v0 * v1 + s1 * v1 ^ 2 = 2 * v1 * (c1 * v1 + v0) := by
          rw [hs1eq]; ring
        have hlt_c : padicValRat 2 (c1 * v1) < padicValRat 2 v0 := by
          rw [padicValRat.mul hc10 hv1, hvc1]; omega
        have hsum_res := padicValRat_add_eq_left (mul_ne_zero hc10 hv1) hv0 hlt_c
        have hBne : mumfordRemB s1 s2 ≠ 0 := by
          rw [← hB, hBfac]; exact mul_ne_zero (mul_ne_zero (by norm_num) hv1) hsum_res.1
        have hBge5 : 5 ≤ padicValRat 2 (mumfordRemB s1 s2) := hvB.resolve_left hBne
        have hBv : padicValRat 2 (mumfordRemB s1 s2) = 1 + 2 * padicValRat 2 v1 := by
          rw [← hB, hBfac, padicValRat.mul (mul_ne_zero (by norm_num) hv1) hsum_res.1,
            padicValRat.mul (by norm_num) hv1, padicValRat_2_two, hsum_res.2,
            padicValRat.mul hc10 hv1, hvc1]
          ring
        have hv1_ge2 : 2 ≤ padicValRat 2 v1 := by omega
        have hv0_ge3 : 3 ≤ padicValRat 2 v0 := by omega
        have hAge6 : 6 ≤ padicValRat 2 (mumfordRemA s1 s2) := by
          rw [← hA]
          have hge := padicValRat.min_le_padicValRat_add (p := 2) (q := v0 ^ 2) (r := -(s2 * v1 ^ 2))
            (by rw [← sub_eq_add_neg, hA]; exact hvA.1)
          rw [← sub_eq_add_neg, padicValRat.neg, padicValRat.pow v0,
            padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1, hb] at hge
          omega
        omega
      · have hlt2 : padicValRat 2 (s2 * v1 ^ 2) < padicValRat 2 (v0 ^ 2) := by
          rw [padicValRat.pow v0, padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1, hb]
          omega
        have hres := padicValRat_add_eq_left (neg_ne_zero.mpr (mul_ne_zero hs2 (pow_ne_zero 2 hv1)))
          (pow_ne_zero 2 hv0) (by rwa [padicValRat.neg])
        have hrew : -(s2 * v1 ^ 2) + v0 ^ 2 = mumfordRemA s1 s2 := by linarith
        rw [hrew, hvA.2, padicValRat.neg, padicValRat.mul hs2 (pow_ne_zero 2 hv1),
          padicValRat.pow v1, hb] at hres
        omega

/-- Unified Impossible Cases 2 and 3-ramified: `v_2(s2) = b` is odd (`b = 1` or `b ≤ -1`)
    and `2 * v_2(s1) ≥ b + 1` (or `s1 = 0`). -/
private lemma mumford_deg2_impossible_odd_b_ramified {s1 s2 v1 v0 : ℚ}
    (hs2 : s2 ≠ 0) (hb_odd : Odd (padicValRat 2 s2)) (hb_le1 : padicValRat 2 s2 ≤ 1)
    (ha_ge : s1 = 0 ∨ padicValRat 2 s2 + 1 ≤ 2 * padicValRat 2 s1)
    (hA : v0 ^ 2 - s2 * v1 ^ 2 = mumfordRemA s1 s2)
    (hB : 2 * v0 * v1 + s1 * v1 ^ 2 = mumfordRemB s1 s2) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set b := padicValRat 2 s2
  obtain ⟨j, hj⟩ := hb_odd
  -- Note b = 2*j + 1 <= 1, so j <= 0; set k = -j >= 0, so b = 1 - 2*k (k = 0 gives b = 1, k >= 1 gives b = -(2*(k-1)+1))
  -- Even better: express directly in terms of j (where j <= 0)!
  -- Check:
  -- b = 2*j + 1, and if s1 != 0 then 2*v_2(s1) >= 2*j + 2, so v_2(s1) >= j + 1!
  -- Wait: for j = 0 (b = 1): v_2(s1) >= 1, v_2(A) >= 4, v_2(B) = 2 = 4*j + 2!
  -- For j <= -1 (b = 2*j + 1 <= -1): v_2(s1) >= j + 1, v_2(A) >= 5*j + 4!
  -- CHECK 5*j + 4:
  --   j = 0: 5*0 + 4 = 4 (EXACT!)
  --   j = -1 (b = -1, k = 0): 5*(-1) + 4 = -1 (EXACT!)
  --   j = -2 (b = -3, k = 1): 5*(-2) + 4 = -6 (EXACT!)
  --   j = -3 (b = -5, k = 2): 5*(-3) + 4 = -11 (EXACT!)
  -- AND v_2(B) = 2*b = 4*j + 2 (EXACT FOR ALL j <= 0!!)
  --   j = 0: 4*0 + 2 = 2!
  --   j = -1: -2!
  --   j = -2: -6!
  --   j = -3: -10!
  have hj_le0 : j ≤ 0 := by omega
  have ha_ge' : s1 = 0 ∨ j + 1 ≤ padicValRat 2 s1 := ha_ge.imp_right (by omega)
  have h16 : padicValRat 2 (16 : ℚ) = 4 := padicValRat_2_sixteen
  have h32 : padicValRat 2 (32 : ℚ) = 5 := padicValRat_2_thirtytwo
  have h48 : padicValRat 2 (48 : ℚ) = 4 := padicValRat_2_fortyeight
  have h3v : padicValRat 2 (3 : ℚ) = 0 := padicValRat_2_three
  have hterm : ∀ (c : ℚ) (p1 p2 : ℕ) (M : ℤ), c ≠ 0 →
      (p1 = 0 → M ≤ padicValRat 2 c + (p2 : ℤ) * b) →
      (M ≤ padicValRat 2 c + (p1 : ℤ) * (j + 1) + (p2 : ℤ) * b) →
      c * s1 ^ p1 * s2 ^ p2 = 0 ∨ M ≤ padicValRat 2 (c * s1 ^ p1 * s2 ^ p2) := by
    intro c p1 p2 M hc hzero hgen
    by_cases hs1 : s1 = 0
    · rcases p1 with _ | p1
      · right
        rw [pow_zero, mul_one, padicValRat.mul hc (pow_ne_zero p2 hs2), padicValRat.pow s2]
        exact hzero rfl
      · exact Or.inl (by simp [hs1])
    · right
      have ha1 := ha_ge'.resolve_left hs1
      rw [padicValRat.mul (mul_ne_zero hc (pow_ne_zero p1 hs1)) (pow_ne_zero p2 hs2),
        padicValRat.mul hc (pow_ne_zero p1 hs1), padicValRat.pow s1, padicValRat.pow s2]
      have hmul : (p1 : ℤ) * (j + 1) ≤ (p1 : ℤ) * padicValRat 2 s1 :=
        mul_le_mul_of_nonneg_left ha1 (Int.natCast_nonneg p1)
      linarith
  -- Step 1: v_2(A) >= 5*j + 4 (or A = 0)
  have hvA : mumfordRemA s1 s2 = 0 ∨ 5 * j + 4 ≤ padicValRat 2 (mumfordRemA s1 s2) := by
    have hA_eq : mumfordRemA s1 s2 =
        (-1) * s1 ^ 3 * s2 ^ 1 + (-16) * s1 ^ 2 * s2 ^ 1 + 2 * s1 ^ 1 * s2 ^ 2
          + 48 * s1 ^ 1 * s2 ^ 1 + 16 * s1 ^ 0 * s2 ^ 2 + (-48) * s1 ^ 0 * s2 ^ 1 := by
      rw [mumfordRemA]; ring
    rw [hA_eq]
    have t1 := hterm (-1) 3 1 (5 * j + 4) (by norm_num) (by intro h; omega)
      (by rw [padicValRat.neg, padicValRat.one]; omega)
    have t2 := hterm (-16) 2 1 (5 * j + 4) (by norm_num) (by intro h; omega)
      (by rw [padicValRat.neg, h16]; omega)
    have t3 := hterm 2 1 2 (5 * j + 4) (by norm_num) (by intro h; omega)
      (by rw [padicValRat_2_two]; omega)
    have t4 := hterm 48 1 1 (5 * j + 4) (by norm_num) (by intro h; omega)
      (by rw [h48]; omega)
    have t5 := hterm 16 0 2 (5 * j + 4) (by norm_num) (by intro _; rw [h16]; omega)
      (by rw [h16]; omega)
    have t6 := hterm (-48) 0 1 (5 * j + 4) (by norm_num) (by intro _; rw [padicValRat.neg, h48]; omega)
      (by rw [padicValRat.neg, h48]; omega)
    exact padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper
      (padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper t1 t2) t3) t4) t5) t6
  -- Step 2: v_2(B) = 4*j + 2 (exact, dominated by s2^2!)
  have hvB : mumfordRemB s1 s2 ≠ 0 ∧ padicValRat 2 (mumfordRemB s1 s2) = 4 * j + 2 := by
    have hB_eq : mumfordRemB s1 s2 = s2 ^ 2 +
        (1 * s1 ^ 4 * s2 ^ 0 + 16 * s1 ^ 3 * s2 ^ 0 + (-3) * s1 ^ 2 * s2 ^ 1
          + (-48) * s1 ^ 2 * s2 ^ 0 + (-32) * s1 ^ 1 * s2 ^ 1 + 48 * s1 ^ 1 * s2 ^ 0
          + 48 * s1 ^ 0 * s2 ^ 1 + (-16) * s1 ^ 0 * s2 ^ 0) := by
      rw [mumfordRemB]; ring
    have r1 := hterm 1 4 0 (4 * j + 3) (by norm_num) (by intro h; omega)
      (by rw [padicValRat.one]; omega)
    have r2 := hterm 16 3 0 (4 * j + 3) (by norm_num) (by intro h; omega) (by rw [h16]; omega)
    have r3 := hterm (-3) 2 1 (4 * j + 3) (by norm_num) (by intro h; omega)
      (by rw [padicValRat.neg, h3v]; omega)
    have r4 := hterm (-48) 2 0 (4 * j + 3) (by norm_num) (by intro h; omega)
      (by rw [padicValRat.neg, h48]; omega)
    have r5 := hterm (-32) 1 1 (4 * j + 3) (by norm_num) (by intro h; omega)
      (by rw [padicValRat.neg, h32]; omega)
    have r6 := hterm 48 1 0 (4 * j + 3) (by norm_num) (by intro h; omega) (by rw [h48]; omega)
    have r7 := hterm 48 0 1 (4 * j + 3) (by norm_num) (by intro _; rw [h48]; omega)
      (by rw [h48]; omega)
    have r8 := hterm (-16) 0 0 (4 * j + 3) (by norm_num) (by intro _; rw [padicValRat.neg, h16]; omega)
      (by rw [padicValRat.neg, h16]; omega)
    set restB := 1 * s1 ^ 4 * s2 ^ 0 + 16 * s1 ^ 3 * s2 ^ 0 + (-3) * s1 ^ 2 * s2 ^ 1
      + (-48) * s1 ^ 2 * s2 ^ 0 + (-32) * s1 ^ 1 * s2 ^ 1 + 48 * s1 ^ 1 * s2 ^ 0
      + 48 * s1 ^ 0 * s2 ^ 1 + (-16) * s1 ^ 0 * s2 ^ 0
    have hrestB : restB = 0 ∨ 4 * j + 3 ≤ padicValRat 2 restB :=
      padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper
        (padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper (padicValRat_2_add_ge_helper
          (padicValRat_2_add_ge_helper r1 r2) r3) r4) r5) r6) r7) r8
    have hs2sq_v : padicValRat 2 (s2 ^ 2) = 4 * j + 2 := by
      rw [padicValRat.pow s2]; omega
    rw [hB_eq]
    rcases hrestB with h0 | hge
    · rw [h0, add_zero]; exact ⟨pow_ne_zero 2 hs2, hs2sq_v⟩
    · by_cases h0 : restB = 0
      · rw [h0, add_zero]; exact ⟨pow_ne_zero 2 hs2, hs2sq_v⟩
      · have hres := padicValRat_add_eq_left (pow_ne_zero 2 hs2) h0 (by linarith)
        exact ⟨hres.1, by rw [hres.2, hs2sq_v]⟩
  -- Step 3: From v0^2 - s2*v1^2 = A (v_2 >= 5*j + 4), parity prevents cancellation!
  have hv0_bd : v0 = 0 ∨ 5 * j + 4 ≤ 2 * padicValRat 2 v0 := by
    by_cases hv0 : v0 = 0
    · exact Or.inl hv0
    · right
      by_contra hlt
      push Not at hlt
      by_cases hv1 : v1 = 0
      · rw [hv1, zero_pow (by decide), mul_zero, sub_zero] at hA
        have hAne : mumfordRemA s1 s2 ≠ 0 := hA ▸ pow_ne_zero 2 hv0
        have hAge := hvA.resolve_left hAne
        rw [← hA, padicValRat.pow v0] at hAge
        omega
      · have hne_par : padicValRat 2 (v0 ^ 2) ≠ padicValRat 2 (s2 * v1 ^ 2) := by
          rw [padicValRat.pow v0, padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1]
          omega
        rcases lt_or_gt_of_ne hne_par with h1 | h2
        · have hres := padicValRat_sub_eq_left (pow_ne_zero 2 hv0)
            (mul_ne_zero hs2 (pow_ne_zero 2 hv1)) h1
          rw [hA] at hres
          have hAge := hvA.resolve_left hres.1
          rw [hres.2, padicValRat.pow v0] at hAge
          omega
        · have hres := padicValRat_add_eq_left (neg_ne_zero.mpr (mul_ne_zero hs2 (pow_ne_zero 2 hv1)))
            (pow_ne_zero 2 hv0) (by rwa [padicValRat.neg])
          have hrew : -(s2 * v1 ^ 2) + v0 ^ 2 = mumfordRemA s1 s2 := by linarith
          rw [hrew] at hres
          have hAge := hvA.resolve_left hres.1
          rw [hres.2, padicValRat.neg] at hAge
          rw [padicValRat.pow v0] at h2
          omega
  have hv1_bd : v1 = 0 ∨ 3 * j + 3 ≤ 2 * padicValRat 2 v1 := by
    by_cases hv1 : v1 = 0
    · exact Or.inl hv1
    · right
      by_contra hlt
      push Not at hlt
      by_cases hv0 : v0 = 0
      · rw [hv0, zero_pow (by decide), zero_sub] at hA
        have hAne : mumfordRemA s1 s2 ≠ 0 := hA ▸ neg_ne_zero.mpr (mul_ne_zero hs2 (pow_ne_zero 2 hv1))
        have hAge := hvA.resolve_left hAne
        rw [← hA, padicValRat.neg, padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1] at hAge
        omega
      · have hne_par : padicValRat 2 (v0 ^ 2) ≠ padicValRat 2 (s2 * v1 ^ 2) := by
          rw [padicValRat.pow v0, padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1]
          omega
        rcases lt_or_gt_of_ne hne_par with h1 | h2
        · have hres := padicValRat_sub_eq_left (pow_ne_zero 2 hv0)
            (mul_ne_zero hs2 (pow_ne_zero 2 hv1)) h1
          rw [hA] at hres
          have hAge := hvA.resolve_left hres.1
          rw [hres.2] at hAge
          rw [padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1] at h1
          omega
        · have hres := padicValRat_add_eq_left (neg_ne_zero.mpr (mul_ne_zero hs2 (pow_ne_zero 2 hv1)))
            (pow_ne_zero 2 hv0) (by rwa [padicValRat.neg])
          have hrew : -(s2 * v1 ^ 2) + v0 ^ 2 = mumfordRemA s1 s2 := by linarith
          rw [hrew] at hres
          have hAge := hvA.resolve_left hres.1
          rw [hres.2, padicValRat.neg, padicValRat.mul hs2 (pow_ne_zero 2 hv1), padicValRat.pow v1] at hAge
          omega
  -- Step 4: Now B = 2*v0*v1 + s1*v1^2 has v_2 >= 4*j + 3, contradicting v_2(B) = 4*j + 2!
  have hterm1 : 2 * v0 * v1 = 0 ∨ 4 * j + 3 ≤ padicValRat 2 (2 * v0 * v1) := by
    rcases hv0_bd with rfl | h0
    · exact Or.inl (by simp)
    · rcases hv1_bd with rfl | h1
      · exact Or.inl (by simp)
      · by_cases hv0 : v0 = 0
        · exact Or.inl (by simp [hv0])
        · by_cases hv1 : v1 = 0
          · exact Or.inl (by simp [hv1])
          · right
            rw [padicValRat.mul (mul_ne_zero (by norm_num) hv0) hv1,
              padicValRat.mul (by norm_num) hv0, padicValRat_2_two]
            omega
  have hterm2 : s1 * v1 ^ 2 = 0 ∨ 4 * j + 3 ≤ padicValRat 2 (s1 * v1 ^ 2) := by
    rcases ha_ge' with rfl | ha1
    · exact Or.inl (by simp)
    · rcases hv1_bd with rfl | h1
      · exact Or.inl (by simp)
      · by_cases hs1 : s1 = 0
        · exact Or.inl (by simp [hs1])
        · by_cases hv1 : v1 = 0
          · exact Or.inl (by simp [hv1])
          · right
            rw [padicValRat.mul hs1 (pow_ne_zero 2 hv1), padicValRat.pow v1]
            omega
  have hBge := padicValRat_2_add_ge_helper hterm1 hterm2
  rw [hB] at hBge
  have hcontra := hBge.resolve_left hvB.1
  omega

/-- Helper: if `U = X^2 - s1*X + s2` divides `FCurve - V^2` and Newton gives a `ℚ`-approximation `t`
    with `v_2(t) = r < 0` odd, derive a contradiction. -/
private lemma mumford_deg2_impossible_split_odd_root {s1 s2 v1 v0 : ℚ}
    (hFdiv : FCurve - (Polynomial.C v1 * Polynomial.X + Polynomial.C v0) ^ 2 =
      (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2) *
        (mumfordQF s1 s2 - Polynomial.C (v1 ^ 2)))
    (t0 : ℚ) (ht0 : t0 ≠ 0) (hr_neg : padicValRat 2 t0 < 0) (hr_odd : Odd (padicValRat 2 t0))
    (hd0 : 2 * t0 + (-s1) ≠ 0)
    (hinit : t0 ^ 2 + (-s1) * t0 + s2 = 0 ∨
      2 * padicValRat 2 (2 * t0 + (-s1)) + 1 ≤ padicValRat 2 (t0 ^ 2 + (-s1) * t0 + s2))
    (hm_le : padicValRat 2 (2 * t0 + (-s1)) + 1 ≤ padicValRat 2 t0 + 1)
    (hm_init : t0 ^ 2 + (-s1) * t0 + s2 = 0 ∨
      (padicValRat 2 t0 + 1) + padicValRat 2 (2 * t0 + (-s1)) ≤
        padicValRat 2 (t0 ^ 2 + (-s1) * t0 + s2)) : False := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := padicValRat 2 t0
  set Q : Polynomial ℚ := mumfordQF s1 s2 - Polynomial.C (v1 ^ 2)
  obtain ⟨B, hB⟩ := padicValRat_poly_lower_bound 2 Q r
  obtain ⟨t, ht_close, ht_U⟩ := quadratic_newton_approx 2 (-s1) s2 t0 hd0 hinit (r + 1)
    hm_le hm_init (5 * r + 1 - B)
  have ht_val : t ≠ 0 ∧ padicValRat 2 t = r := by
    rcases ht_close with rfl | hge
    · exact ⟨ht0, rfl⟩
    · by_cases htt0 : t - t0 = 0
      · have hteq : t = t0 := sub_eq_zero.mp htt0
        rw [hteq]; exact ⟨ht0, rfl⟩
      · have hlt : padicValRat 2 t0 < padicValRat 2 (t - t0) := by linarith
        have hres := padicValRat_add_eq_left ht0 htt0 hlt
        rw [show t0 + (t - t0) = t by ring] at hres
        exact hres
  have hFt := padicValRat_2_FEval_neg ht_val.1 (by omega)
  have hev := congrArg (Polynomial.eval t) hFdiv
  rw [eval_sub, eval_pow, eval_FCurve, eval_mul] at hev
  have hUt : (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C s2).eval t =
      t ^ 2 + (-s1) * t + s2 := by simp; ring
  rw [hUt] at hev
  have hUQ : (t ^ 2 + (-s1) * t + s2) * Q.eval t = 0 ∨
      5 * r + 1 ≤ padicValRat 2 ((t ^ 2 + (-s1) * t + s2) * Q.eval t) := by
    rcases ht_U with hU0 | hUge
    · exact Or.inl (by rw [hU0, zero_mul])
    · rcases hB t (Or.inr (by omega)) with hQ0 | hQge
      · exact Or.inl (by rw [hQ0, mul_zero])
      · by_cases hP0 : t ^ 2 + (-s1) * t + s2 = 0
        · exact Or.inl (by rw [hP0, zero_mul])
        · by_cases hQ0' : Q.eval t = 0
          · exact Or.inl (by simp [hQ0'])
          · right; rw [padicValRat.mul hP0 hQ0']; linarith
  set Vt : ℚ := (Polynomial.C v1 * Polynomial.X + Polynomial.C v0).eval t
  have hV2 : Vt ^ 2 = FEval t - (t ^ 2 + (-s1) * t + s2) * Q.eval t := by
    linarith
  have hVval : Vt ^ 2 ≠ 0 ∧ padicValRat 2 (Vt ^ 2) = 5 * r := by
    rw [hV2]
    rcases hUQ with h0 | hge
    · rw [h0, sub_zero]; exact ⟨hFt.1, by rw [hFt.2, ht_val.2]⟩
    · by_cases h0 : (t ^ 2 + (-s1) * t + s2) * Q.eval t = 0
      · rw [h0, sub_zero]; exact ⟨hFt.1, by rw [hFt.2, ht_val.2]⟩
      · have hlt : padicValRat 2 (FEval t) < padicValRat 2 ((t ^ 2 + (-s1) * t + s2) * Q.eval t) := by
          rw [hFt.2, ht_val.2]; linarith
        have hres := padicValRat_sub_eq_left hFt.1 h0 hlt
        exact ⟨hres.1, by rw [hres.2, hFt.2, ht_val.2]⟩
  have hVne : Vt ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hVval; exact hVval.1 rfl
  obtain ⟨k, hk⟩ := padicValRat_sq_even (p := 2) hVne
  rw [hVval.2] at hk
  obtain ⟨j, hj⟩ := hr_odd
  omega

/-- 2-adic `chi1` obstruction: for every Mumford divisor `m` of `FCurve` with `U(α) ≠ 0`,
    `chi1 (U(α)) = 0`. -/
theorem chi1_mumford_zero (m : Mumford FCurve) (_hU : Polynomial.aeval alpha m.U ≠ 0) :
    chi1 (Polynomial.aeval alpha m.U) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha0 : alpha ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 (NumberField.Units.coe_ne_zero u1))
  have hva : vPi2 alpha = 4 := by
    have hth0 : theta ≠ 0 := NumberField.Units.coe_ne_zero u1
    have hvth : vPi2 theta = 0 := by
      have hth : thetaO = ((1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * pi2O + ((0 : ℤ) : 𝓞 K) * pi2O ^ 2
          + ((0 : ℤ) : 𝓞 K) * pi2O ^ 3 := by rw [pi2O_eq]; push_cast; ring
      have hndvd : ¬ pi2O ∣ thetaO := by
        rw [pi2O_dvd_iff_bit0O_eq_zero, hth, bit0O_linear]; decide
      have hthO0 : thetaO ≠ 0 := u1.ne_zero
      have h := vPi_coe prime_pi2O (a := thetaO) hthO0
      rw [(vPiO_eq_zero_iff prime_pi2O hthO0).mpr hndvd] at h
      simpa [vPi2, coe_thetaO] using h
    rw [alpha, vPi2_mul (by norm_num) (pow_ne_zero 3 hth0), vPi2_pow hth0 3, vPi2_two, hvth]
    norm_num
  have hva2 : vPi2 (alpha ^ 2) = 8 := by
    rw [vPi2_pow ha0 2, hva]; norm_num
  have hchia2 : chi1 (alpha ^ 2) = 0 := chi1_sq ha0
  have hdeg := m.degU
  interval_cases hd : m.U.natDegree
  · rw [mumford_deg0_eq_one m hd, map_one, chi1_one]
  · obtain ⟨u0, v0, hUeq, _, hFeq⟩ := mumford_deg1_spec m hd
    rw [hUeq, map_sub, aeval_X, aeval_C]
    by_cases hu0 : u0 = 0
    · rw [hu0, map_zero, sub_zero, chi1_alpha]
    · set k := padicValRat 2 u0
      have huK0 : algebraMap ℚ K u0 ≠ 0 := algMap_ne_zero hu0
      by_cases hk2 : 2 ≤ k
      · rw [sub_eq_add_neg]
        have hge : vPi2 alpha + 2 ≤ vPi2 (-algebraMap ℚ K u0) := by
          rw [vPi2_neg, hva, vPi2_rat hu0]; omega
        rw [chi1_add_eq_left ha0 (neg_ne_zero.mpr huK0) hge, chi1_alpha]
      · by_cases hk1 : k = 1
        · set t : ℚ := u0 / 2
          have ht0 : t ≠ 0 := div_ne_zero hu0 (by norm_num)
          have hvt : padicValRat 2 t = 0 := by
            dsimp only [t]; rw [padicValRat.div hu0 (by norm_num), padicValRat_2_two]; omega
          have hfac : alpha - algebraMap ℚ K u0 = 2 * (theta ^ 3 - algebraMap ℚ K t) := by
            rw [alpha, show u0 = 2 * t by dsimp only [t]; ring, map_mul, map_ofNat]; ring
          have hres := vPi2_and_chi1_theta_cube_sub_odd ht0 hvt
          rw [hfac, chi1_mul (by norm_num) hres.1, chi1_two, hres.2.2]
          decide
        · have hk0 : k ≤ 0 := by omega
          have hk_even : Even k := by
            by_cases hkzero : k = 0
            · exact ⟨0, by omega⟩
            · have hkneg : k < 0 := by omega
              have hF := padicValRat_2_FEval_neg hu0 hkneg
              rw [hFeq] at hF
              have hv0 : v0 ≠ 0 := by rintro rfl; simp at hF
              obtain ⟨j, hj⟩ := padicValRat_sq_even (p := 2) hv0
              rw [hF.2] at hj
              exact ⟨j - 2 * k, by omega⟩
          rw [show alpha - algebraMap ℚ K u0 = (-algebraMap ℚ K u0) + alpha by ring]
          have hge : vPi2 (-algebraMap ℚ K u0) + 2 ≤ vPi2 alpha := by
            rw [vPi2_neg, vPi2_rat hu0, hva]; omega
          rw [chi1_add_eq_left (neg_ne_zero.mpr huK0) ha0 hge, chi1_neg, chi1_rat hu0]
          obtain ⟨j, hj⟩ := hk_even
          change (k : ZMod 2) = 0
          rw [hj]; push_cast
          exact zmod2_add_self _
  · obtain ⟨s1, s2, v1, v0, hUeq, hVeq, hFdiv, hA, hB⟩ := mumford_deg2_spec m hd
    rw [hUeq, hVeq] at hFdiv
    have hUalpha : Polynomial.aeval alpha m.U =
        alpha ^ 2 - algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 := by
      rw [hUeq, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, aeval_C]
    rw [hUalpha]
    -- Helper: even integer casts to 0 in ZMod 2
    have heven_zmod2 : ∀ n : ℤ, Even n → (n : ZMod 2) = 0 := by
      rintro n ⟨j, rfl⟩; push_cast; exact zmod2_add_self _
    -- Helper: vPi2 and chi1 of alpha - s1 when v_2(s1) = 1
    have h_a1_sub : ∀ s : ℚ, s ≠ 0 → padicValRat 2 s = 1 →
        alpha - algebraMap ℚ K s ≠ 0 ∧ vPi2 (alpha - algebraMap ℚ K s) = 5 ∧
          chi1 (alpha - algebraMap ℚ K s) = 0 := by
      intro s hs hvs
      set t : ℚ := s / 2
      have ht0 : t ≠ 0 := div_ne_zero hs (by norm_num)
      have hvt : padicValRat 2 t = 0 := by
        dsimp only [t]; rw [padicValRat.div hs (by norm_num), hvs, padicValRat_2_two]; ring
      have hfac : alpha - algebraMap ℚ K s = 2 * (theta ^ 3 - algebraMap ℚ K t) := by
        rw [alpha, show s = 2 * t by dsimp only [t]; ring, map_mul, map_ofNat]; ring
      have hres := vPi2_and_chi1_theta_cube_sub_odd ht0 hvt
      refine ⟨by rw [hfac]; exact mul_ne_zero (by norm_num) hres.1, ?_, ?_⟩
      · rw [hfac, vPi2_mul (by norm_num) hres.1, vPi2_two, hres.2.1]; norm_num
      · rw [hfac, chi1_mul (by norm_num) hres.1, chi1_two, hres.2.2]
        exact zmod2_add_self 1
    -- Helper: vPi2 and chi1 of alpha^2 + s2 when v_2(s2) = 2
    have h_b2_add : ∀ s : ℚ, s ≠ 0 → padicValRat 2 s = 2 →
        alpha ^ 2 + algebraMap ℚ K s ≠ 0 ∧ vPi2 (alpha ^ 2 + algebraMap ℚ K s) = 10 ∧
          chi1 (alpha ^ 2 + algebraMap ℚ K s) = 0 := by
      intro s hs hvs
      set c : ℚ := s / 4
      have hc0 : c ≠ 0 := div_ne_zero hs (by norm_num)
      have hvc : padicValRat 2 c = 0 := by
        dsimp only [c]; rw [padicValRat.div hs (by norm_num), hvs, padicValRat_2_four]; ring
      have hfac : alpha ^ 2 + algebraMap ℚ K s = 4 * (theta ^ 6 + algebraMap ℚ K c) := by
        rw [alpha, show s = 4 * c by dsimp only [c]; ring, map_mul, map_ofNat]; ring
      have hres := vPi2_and_chi1_theta_pow6_add_odd hc0 hvc
      have hv4 : vPi2 (4 : K) = 8 := by
        rw [show (4 : K) = 2 ^ 2 by norm_num, vPi2_pow (by norm_num) 2, vPi2_two]; norm_num
      have hchi4 : chi1 (4 : K) = 0 := by
        rw [show (4 : K) = 2 ^ 2 by norm_num]; exact chi1_sq (by norm_num)
      refine ⟨by rw [hfac]; exact mul_ne_zero (by norm_num) hres.1, ?_, ?_⟩
      · rw [hfac, vPi2_mul (by norm_num) hres.1, hv4, hres.2.1]; norm_num
      · rw [hfac, chi1_mul (by norm_num) hres.1, hchi4, hres.2.2, zero_add]
    by_cases hs1 : s1 = 0
    · simp only [hs1, map_zero, zero_mul, sub_zero]
      by_cases hs2 : s2 = 0
      · rw [hs2, map_zero, add_zero, hchia2]
      · set b := padicValRat 2 s2
        have hs2K : algebraMap ℚ K s2 ≠ 0 := algMap_ne_zero hs2
        by_cases hb3 : 3 ≤ b
        · rw [chi1_add_eq_left (pow_ne_zero 2 ha0) hs2K (by rw [hva2, vPi2_rat hs2]; omega), hchia2]
        · by_cases hb2 : b = 2
          · exact (h_b2_add s2 hs2 hb2).2.2
          · have hb1 : b ≤ 1 := by omega
            by_cases hbeven : Even b
            · rw [add_comm, chi1_add_eq_left hs2K (pow_ne_zero 2 ha0)
                (by rw [hva2, vPi2_rat hs2]; omega), chi1_rat hs2, heven_zmod2 b hbeven]
            · exfalso
              exact mumford_deg2_impossible_odd_b_ramified hs2 (Int.not_even_iff_odd.mp hbeven)
                hb1 (Or.inl hs1) hA hB
    · by_cases hs2 : s2 = 0
      · simp only [hs2, map_zero, add_zero]
        have hfac : alpha ^ 2 - algebraMap ℚ K s1 * alpha = alpha * (alpha - algebraMap ℚ K s1) := by ring
        rw [hfac]
        set a := padicValRat 2 s1
        have hs1K : algebraMap ℚ K s1 ≠ 0 := algMap_ne_zero hs1
        by_cases ha2 : 2 ≤ a
        · have hge : vPi2 alpha + 2 ≤ vPi2 (-algebraMap ℚ K s1) := by
            rw [vPi2_neg, hva, vPi2_rat hs1]; omega
          have hne : alpha - algebraMap ℚ K s1 ≠ 0 := by
            rw [sub_eq_add_neg]; exact (vPi2_add_eq_left ha0 (neg_ne_zero.mpr hs1K) (by omega)).1
          rw [chi1_mul ha0 hne, chi1_alpha, zero_add, sub_eq_add_neg,
            chi1_add_eq_left ha0 (neg_ne_zero.mpr hs1K) hge, chi1_alpha]
        · by_cases ha1 : a = 1
          · have hres := h_a1_sub s1 hs1 ha1
            rw [chi1_mul ha0 hres.1, chi1_alpha, hres.2.2, zero_add]
          · have ha0le : a ≤ 0 := by omega
            by_cases haeven : Even a
            · have hge : vPi2 (-algebraMap ℚ K s1) + 2 ≤ vPi2 alpha := by
                rw [vPi2_neg, vPi2_rat hs1, hva]; omega
              have hne : alpha - algebraMap ℚ K s1 ≠ 0 := by
                rw [show alpha - algebraMap ℚ K s1 = (-algebraMap ℚ K s1) + alpha by ring]
                exact (vPi2_add_eq_left (neg_ne_zero.mpr hs1K) ha0 (by omega)).1
              rw [chi1_mul ha0 hne, chi1_alpha, zero_add,
                show alpha - algebraMap ℚ K s1 = (-algebraMap ℚ K s1) + alpha by ring,
                chi1_add_eq_left (neg_ne_zero.mpr hs1K) ha0 hge, chi1_neg, chi1_rat hs1,
                heven_zmod2 a haeven]
            · exfalso
              have haodd : Odd a := Int.not_even_iff_odd.mp haeven
              have haneg : a < 0 := by obtain ⟨j, hj⟩ := haodd; omega
              have hev := congrArg (Polynomial.eval s1) hFdiv
              rw [eval_sub, eval_pow, eval_FCurve, eval_mul] at hev
              have hUs1 : (Polynomial.X ^ 2 - Polynomial.C s1 * Polynomial.X + Polynomial.C (0 : ℚ)).eval s1 = 0 := by
                simp; ring
              rw [hs2, hUs1, zero_mul] at hev
              have hFs1 := padicValRat_2_FEval_neg hs1 haneg
              set Vs1 := (Polynomial.C v1 * Polynomial.X + Polynomial.C v0).eval s1
              have hV2 : Vs1 ^ 2 = FEval s1 := by linarith
              have hVne : Vs1 ≠ 0 := by intro h0; rw [h0, zero_pow (by decide)] at hV2; exact hFs1.1 hV2.symm
              obtain ⟨k, hk⟩ := padicValRat_sq_even (p := 2) hVne
              rw [hV2, hFs1.2] at hk
              obtain ⟨j, hj⟩ := haodd
              omega
      · -- Both s1 ≠ 0 and s2 ≠ 0
        set a := padicValRat 2 s1
        set b := padicValRat 2 s2
        have hs1K : algebraMap ℚ K s1 ≠ 0 := algMap_ne_zero hs1
        have hs2K : algebraMap ℚ K s2 ≠ 0 := algMap_ne_zero hs2
        have hvs1a : vPi2 (-algebraMap ℚ K s1 * alpha) = 4 * a + 4 := by
          rw [vPi2_mul (neg_ne_zero.mpr hs1K) ha0, vPi2_neg, vPi2_rat hs1, hva]
        have hvs2 : vPi2 (algebraMap ℚ K s2) = 4 * b := vPi2_rat hs2
        -- Case A: a >= 2 and b >= 3
        by_cases hAB1 : 2 ≤ a ∧ 3 ≤ b
        · have hrest_ge12 : (-algebraMap ℚ K s1 * alpha) + algebraMap ℚ K s2 = 0 ∨
              ((-algebraMap ℚ K s1 * alpha) + algebraMap ℚ K s2 ≠ 0 ∧
                12 ≤ vPi2 ((-algebraMap ℚ K s1 * alpha) + algebraMap ℚ K s2)) := by
            by_cases h0 : (-algebraMap ℚ K s1 * alpha) + algebraMap ℚ K s2 = 0
            · exact Or.inl h0
            · right
              refine ⟨h0, ?_⟩
              have hge := vPi2_add_ge (mul_ne_zero (neg_ne_zero.mpr hs1K) ha0) hs2K h0
              rw [hvs1a, hvs2] at hge
              omega
          rw [show alpha ^ 2 - algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 =
              alpha ^ 2 + ((-algebraMap ℚ K s1 * alpha) + algebraMap ℚ K s2) by ring]
          rcases hrest_ge12 with h0 | ⟨hne, hge12⟩
          · rw [h0, add_zero, hchia2]
          · rw [chi1_add_eq_left (pow_ne_zero 2 ha0) hne (by omega), hchia2]
        -- Case B: a = 1 and b >= 3
        · by_cases hAB2 : a = 1 ∧ 3 ≤ b
          · have hres := h_a1_sub s1 hs1 hAB2.1
            have hprod_ne : alpha * (alpha - algebraMap ℚ K s1) ≠ 0 := mul_ne_zero ha0 hres.1
            have hprod_v : vPi2 (alpha * (alpha - algebraMap ℚ K s1)) = 9 := by
              rw [vPi2_mul ha0 hres.1, hva, hres.2.1]; norm_num
            have hprod_chi : chi1 (alpha * (alpha - algebraMap ℚ K s1)) = 0 := by
              rw [chi1_mul ha0 hres.1, chi1_alpha, hres.2.2, zero_add]
            rw [show alpha ^ 2 - algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 =
                alpha * (alpha - algebraMap ℚ K s1) + algebraMap ℚ K s2 by ring]
            rw [chi1_add_eq_left hprod_ne hs2K (by omega), hprod_chi]
          -- Case C: a >= 2 and b = 2
          · by_cases hAB3 : 2 ≤ a ∧ b = 2
            · have hres := h_b2_add s2 hs2 hAB3.2
              rw [show alpha ^ 2 - algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 =
                  (alpha ^ 2 + algebraMap ℚ K s2) + (-algebraMap ℚ K s1 * alpha) by ring]
              rw [chi1_add_eq_left hres.1 (mul_ne_zero (neg_ne_zero.mpr hs1K) ha0) (by omega), hres.2.2]
            -- Case D: a = 1 and b = 2 (IMPOSSIBLE)
            · by_cases hAB4 : a = 1 ∧ b = 2
              · exfalso
                exact mumford_deg2_impossible_a1_b2 hs1 hs2 hAB4.1 hAB4.2 hA hB
              -- Case E: b <= 1 and b <= a
              · by_cases hE : b ≤ 1 ∧ b ≤ a
                · by_cases hbeven : Even b
                  · have hrest_ge : alpha ^ 2 + (-algebraMap ℚ K s1 * alpha) = 0 ∨
                        (alpha ^ 2 + (-algebraMap ℚ K s1 * alpha) ≠ 0 ∧
                          4 * b + 4 ≤ vPi2 (alpha ^ 2 + (-algebraMap ℚ K s1 * alpha))) := by
                      by_cases h0 : alpha ^ 2 + (-algebraMap ℚ K s1 * alpha) = 0
                      · exact Or.inl h0
                      · right
                        refine ⟨h0, ?_⟩
                        have hge := vPi2_add_ge (pow_ne_zero 2 ha0)
                          (mul_ne_zero (neg_ne_zero.mpr hs1K) ha0) h0
                        rw [hva2, hvs1a] at hge
                        omega
                    rw [show alpha ^ 2 - algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 =
                        algebraMap ℚ K s2 + (alpha ^ 2 + (-algebraMap ℚ K s1 * alpha)) by ring]
                    rcases hrest_ge with h0 | ⟨hne, hge⟩
                    · rw [h0, add_zero, chi1_rat hs2, heven_zmod2 b hbeven]
                    · rw [chi1_add_eq_left hs2K hne (by omega), chi1_rat hs2, heven_zmod2 b hbeven]
                  · exfalso
                    have hbodd : Odd b := Int.not_even_iff_odd.mp hbeven
                    by_cases hram : b + 1 ≤ 2 * a
                    · exact mumford_deg2_impossible_odd_b_ramified hs2 hbodd hE.1 (Or.inr hram) hA hB
                    · -- Split case: 2 * a < b <= -1, b <= a
                      have h2altb : 2 * a < b := by obtain ⟨jb, hjb⟩ := hbodd; omega
                      have haneg : a < 0 := by omega
                      by_cases haeven : Even a
                      · -- Small root t0 = s2 / s1 has v_2(t0) = b - a < 0 and ODD!
                        set t0 : ℚ := s2 / s1
                        have ht0 : t0 ≠ 0 := div_ne_zero hs2 hs1
                        have hvt0 : padicValRat 2 t0 = b - a := by
                          dsimp only [t0]; rw [padicValRat.div hs2 hs1]
                        have ht0_neg : padicValRat 2 t0 < 0 := by
                          rw [hvt0]
                          obtain ⟨j1, hj1⟩ := haeven
                          obtain ⟨j2, hj2⟩ := hbodd
                          omega
                        have ht0_odd : Odd (padicValRat 2 t0) := by
                          rw [hvt0]
                          obtain ⟨j1, hj1⟩ := haeven
                          obtain ⟨j2, hj2⟩ := hbodd
                          exact ⟨j2 - j1, by omega⟩
                        have hd_res : 2 * t0 + (-s1) ≠ 0 ∧ padicValRat 2 (2 * t0 + (-s1)) = a := by
                          have hlt : padicValRat 2 (-s1) < padicValRat 2 (2 * t0) := by
                            rw [padicValRat.neg, padicValRat.mul (by norm_num) ht0,
                              padicValRat_2_two, hvt0]
                            omega
                          have h := padicValRat_add_eq_left (neg_ne_zero.mpr hs1)
                            (mul_ne_zero (by norm_num) ht0) hlt
                          rw [add_comm, padicValRat.neg] at h
                          exact h
                        have hPt0 : t0 ^ 2 + (-s1) * t0 + s2 = t0 ^ 2 := by
                          dsimp only [t0]; field_simp [hs1]; ring
                        have hvPt0 : padicValRat 2 (t0 ^ 2 + (-s1) * t0 + s2) = 2 * (b - a) := by
                          rw [hPt0, padicValRat.pow t0, hvt0]; norm_num
                        exact mumford_deg2_impossible_split_odd_root hFdiv t0 ht0 ht0_neg ht0_odd
                          hd_res.1 (Or.inr (by rw [hd_res.2, hvPt0]; omega))
                          (by rw [hd_res.2, hvt0]; omega)
                          (Or.inr (by rw [hd_res.2, hvt0, hvPt0]; omega))
                      · -- Large root t0 = s1 has v_2(t0) = a < 0 and ODD!
                        have haodd : Odd a := Int.not_even_iff_odd.mp haeven
                        have hd0 : 2 * s1 + (-s1) ≠ 0 := by simpa [show 2 * s1 + (-s1) = s1 by ring] using hs1
                        have hvd0 : padicValRat 2 (2 * s1 + (-s1)) = a := by
                          rw [show 2 * s1 + (-s1) = s1 by ring]
                        have hPs1 : s1 ^ 2 + (-s1) * s1 + s2 = s2 := by ring
                        exact mumford_deg2_impossible_split_odd_root hFdiv s1 hs1 haneg haodd
                          hd0 (Or.inr (by rw [hvd0, hPs1]; omega))
                          (by rw [hvd0])
                          (Or.inr (by rw [hvd0, hPs1]; omega))
                -- Case F: Remaining region is a <= 0 and a + 1 <= b!
                · have hF : a ≤ 0 ∧ a + 1 ≤ b := by omega
                  by_cases haeven : Even a
                  · by_cases hb_ge2 : a + 2 ≤ b
                    · have hrest_ge : alpha ^ 2 + algebraMap ℚ K s2 = 0 ∨
                          (alpha ^ 2 + algebraMap ℚ K s2 ≠ 0 ∧
                            4 * a + 8 ≤ vPi2 (alpha ^ 2 + algebraMap ℚ K s2)) := by
                        by_cases h0 : alpha ^ 2 + algebraMap ℚ K s2 = 0
                        · exact Or.inl h0
                        · right
                          refine ⟨h0, ?_⟩
                          have hge := vPi2_add_ge (pow_ne_zero 2 ha0) hs2K h0
                          rw [hva2, hvs2] at hge
                          omega
                      rw [show alpha ^ 2 - algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 =
                          (-algebraMap ℚ K s1 * alpha) + (alpha ^ 2 + algebraMap ℚ K s2) by ring]
                      have hchi_m : chi1 (-algebraMap ℚ K s1 * alpha) = 0 := by
                        rw [chi1_mul (neg_ne_zero.mpr hs1K) ha0, chi1_neg, chi1_rat hs1,
                          chi1_alpha, add_zero, heven_zmod2 a haeven]
                      rcases hrest_ge with h0 | ⟨hne, hge⟩
                      · rw [h0, add_zero, hchi_m]
                      · rw [chi1_add_eq_left (mul_ne_zero (neg_ne_zero.mpr hs1K) ha0) hne (by omega),
                          hchi_m]
                    · -- Subcase b = a + 1 with a <= 0 even!
                      have hba1 : b = a + 1 := by omega
                      -- Write -s1*alpha + s2 = -s1 * 2 * (theta^3 - s2 / (2*s1))!
                      set t : ℚ := s2 / (2 * s1)
                      have ht0 : t ≠ 0 := div_ne_zero hs2 (mul_ne_zero (by norm_num) hs1)
                      have hvt : padicValRat 2 t = 0 := by
                        dsimp only [t]
                        rw [padicValRat.div hs2 (mul_ne_zero (by norm_num) hs1),
                          padicValRat.mul (by norm_num) hs1, padicValRat_2_two]
                        omega
                      have hres := vPi2_and_chi1_theta_cube_sub_odd ht0 hvt
                      have hfac : -algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 =
                          (-algebraMap ℚ K (2 * s1)) * (theta ^ 3 - algebraMap ℚ K t) := by
                        have h2s1t : 2 * s1 * t = s2 := by
                          dsimp only [t]; field_simp [hs1]
                        rw [alpha, ← h2s1t]
                        simp only [map_mul, map_ofNat]
                        ring
                      have h2s1K : -algebraMap ℚ K (2 * s1) ≠ 0 :=
                        neg_ne_zero.mpr (algMap_ne_zero (mul_ne_zero (by norm_num) hs1))
                      have hmain_ne : -algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 ≠ 0 := by
                        rw [hfac]; exact mul_ne_zero h2s1K hres.1
                      have hmain_v : vPi2 (-algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2) = 4 * a + 5 := by
                        rw [hfac, vPi2_mul h2s1K hres.1, vPi2_neg,
                          vPi2_rat (mul_ne_zero (by norm_num) hs1),
                          padicValRat.mul (by norm_num) hs1, padicValRat_2_two, hres.2.1]
                        ring
                      have hmain_chi : chi1 (-algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2) = 0 := by
                        rw [hfac, chi1_mul h2s1K hres.1, chi1_neg,
                          chi1_rat (mul_ne_zero (by norm_num) hs1),
                          padicValRat.mul (by norm_num) hs1, padicValRat_2_two, hres.2.2]
                        obtain ⟨j, hj⟩ := haeven
                        rw [show padicValRat 2 s1 = a from rfl, hj]
                        push_cast
                        calc
                          (1 : ZMod 2) + ((j : ZMod 2) + (j : ZMod 2)) + 1
                              = ((1 : ZMod 2) + 1) + ((j : ZMod 2) + (j : ZMod 2)) := by ring
                          _ = 0 := by rw [zmod2_add_self, zmod2_add_self, add_zero]
                      rw [show alpha ^ 2 - algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2 =
                          (-algebraMap ℚ K s1 * alpha + algebraMap ℚ K s2) + alpha ^ 2 by ring]
                      rw [chi1_add_eq_left hmain_ne (pow_ne_zero 2 ha0) (by omega), hmain_chi]
                  · -- a <= -1 odd and b >= a + 1: IMPOSSIBLE CASE 4 (large root t0 = s1)!
                    exfalso
                    have haodd : Odd a := Int.not_even_iff_odd.mp haeven
                    have haneg : a < 0 := by obtain ⟨j, hj⟩ := haodd; omega
                    have hd0 : 2 * s1 + (-s1) ≠ 0 := by simpa [show 2 * s1 + (-s1) = s1 by ring] using hs1
                    have hvd0 : padicValRat 2 (2 * s1 + (-s1)) = a := by
                      rw [show 2 * s1 + (-s1) = s1 by ring]
                    have hPs1 : s1 ^ 2 + (-s1) * s1 + s2 = s2 := by ring
                    exact mumford_deg2_impossible_split_odd_root hFdiv s1 hs1 haneg haodd
                      hd0 (Or.inr (by rw [hvd0, hPs1]; omega))
                      (by rw [hvd0])
                      (Or.inr (by rw [hvd0, hPs1]; omega))

/-- Combined local obstructions on `(-1) ^ deg U * U(α)` for every Mumford divisor of `FCurve`. -/
theorem mumford_local_obstructions (m : Mumford FCurve) (hU : Polynomial.aeval alpha m.U ≠ 0) :
    let x : K := (-1 : K) ^ m.U.natDegree * Polynomial.aeval alpha m.U
    0 < embR1 x ∧ v_pi43_even x ∧ chi1 x = 0 := by
  intro x
  have h1 : 0 < embR1 x := by
    have h := embR1_mumford_pos m hU
    simpa only [x, map_mul, map_pow, map_neg, map_one] using h
  have h2 : v_pi43_even x := by
    have h := v_pi43_even_mumford m hU
    have hne : (-1 : K) ^ m.U.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
    have hv1 : vPi43 ((-1 : K) ^ m.U.natDegree) = 0 := by
      rw [vPi43, vPi_pow prime_pi43O (by norm_num), vPi_neg prime_pi43O, vPi_one prime_pi43O, mul_zero]
    rw [v_pi43_even, show x = (-1 : K) ^ m.U.natDegree * Polynomial.aeval alpha m.U from rfl,
      vPi43, vPi_mul prime_pi43O hne hU]
    change Even (vPi43 ((-1 : K) ^ m.U.natDegree) + vPi43 (Polynomial.aeval alpha m.U))
    rw [hv1, zero_add]
    exact h
  have h3 : chi1 x = 0 := by
    have h := chi1_mumford_zero m hU
    have hne : (-1 : K) ^ m.U.natDegree ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [show x = (-1 : K) ^ m.U.natDegree * Polynomial.aeval alpha m.U from rfl,
      chi1_mul hne hU, chi1_pow (by norm_num), chi1_neg_one, mul_zero, zero_add, h]
  exact ⟨h1, h2, h3⟩

end Conjectures.MathEncyclopedia.CuboidPolynomialTwo
