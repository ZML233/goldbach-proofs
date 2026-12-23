import Conjectures.TriangleLogSaving.Fb13.RamEnergy
import Conjectures.TriangleLogSaving.Fb13.RamMean
import Conjectures.TriangleLogSaving.Fb13.PrimeProduct

noncomputable section
namespace FB
open scoped Classical
open Finset Filter Real

private def bigWheel (U : ℕ) := ∏ p ∈ Nat.primesLE U, p
private theorem wheel_pos (U : ℕ) : 0 < bigWheel U :=
  prod_pos fun _ hp => (Nat.mem_primesLE.mp hp).2.pos

private theorem wheel_dvd {q U : ℕ} (h : Squarefree q) (hq : q ≤ U) :
    q ∣ bigWheel U := by
  have he : q.primeFactors ⊆ Nat.primesLE U := by
    intro p hp
    obtain ⟨hp', hd, hn⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd).trans hq, hp'⟩
  exact (Nat.prod_primeFactors_of_squarefree h) ▸
    prod_dvd_prod_of_subset q.primeFactors (Nat.primesLE U) id he

private theorem fourth_tiny {q : ℕ} (hq : 1 ≤ q) :
    (q.totient:ℝ) * ‖wt q ^ 2‖^2 ≤ 4 * (1/(q:ℝ)^((3:ℝ)/2)) := by
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨h,_,h'⟩ := weight_small hq
  have hs : (1/(q.totient:ℝ))^2 ≤ 2/q := by
    rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hq', one_mul]
    exact phi_bound q hq
  rw [norm_pow]
  calc
    _ ≤ (q.totient:ℝ)*((1/(q.totient:ℝ))^2)^2 := by gcongr
    _ = (1/(q.totient:ℝ))^2 * (1/(q.totient:ℝ)) := by field_simp
    _ ≤ 2/(q:ℝ) * (2 / √(q:ℝ)) := mul_le_mul hs h' (by positivity) (by positivity)
    _ = _ := by
      rw [show (3:ℝ)/2 = 1+1/2 by norm_num, Real.rpow_add hq', Real.rpow_one, ← sqrt_eq_rpow]
      ring

private theorem wheel_tail {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : ℕ, 2 ≤ U ∧ ∀ H : ℕ,
      (∑ q ∈ Icc 1 H \ (bigWheel U).divisors, (q.totient:ℝ) * ‖wt q ^ 2‖^2) ≤ δ := by
  have hh := ((Real.summable_one_div_nat_rpow (p := (3:ℝ)/2)).mpr
    (by norm_num)).mul_left (4:ℝ)
  obtain ⟨s,hs⟩ := summable_iff_vanishing_norm.mp hh δ hδ
  let U := max 2 (s.sup id)
  refine ⟨U,le_max_left _ _,fun H => ?_⟩
  let t := Icc 1 H \ (bigWheel U).divisors
  let good := t.filter fun q => U < q
  have hd : Disjoint good s := by
    apply disjoint_left.mpr
    intro q hq hi
    have hx : q ≤ s.sup id := le_sup (f := id) hi
    exact (mem_filter.mp hq).2.not_ge (hx.trans (le_max_right _ _))
  let f := fun q : ℕ => (q.totient:ℝ)*‖wt q ^ 2‖^2
  have he : (∑ q ∈ good, f q) = ∑ q ∈ t, f q := by
    refine sum_subset (filter_subset _ _) fun q hqt hqg => ?_
    have hq : q ≤ U := not_lt.mp (fun h => hqg (mem_filter.mpr ⟨hqt,h⟩))
    have hns : ¬ Squarefree q := fun h => (mem_sdiff.mp hqt).2
      (Nat.mem_divisors.mpr ⟨wheel_dvd h hq,(wheel_pos U).ne'⟩)
    simp [f,wt,mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]
  change ∑ q ∈ t, f q ≤ δ
  rw [← he]
  exact (sum_le_sum (fun q hq => fourth_tiny
    (mem_Icc.mp (mem_sdiff.mp (mem_filter.mp hq).1).1).1)).trans
    ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hs good hd).le))

private theorem diag_eq (H n : ℕ) :
    diag H n = ∑ q ∈ Icc 1 H, (wt q)^2 * clockSum q n := by
  simp only [diag, packet, sum_sigma, clockSum, freq, mul_sum]

private theorem cap_grows : Tendsto cap atTop atTop := by
  exact tendsto_nat_floor_atTop.comp
    ((tendsto_pow_atTop (by decide : 240 ≠ 0)).comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private theorem floor_defect {U H : ℕ} (hU : 2 ≤ U) (hH : bigWheel U ≤ H)
    {n : ℕ} (hn : Even n) (hd : (diag H n).re < 1/2) :
    1/4 ≤ ‖∑ q ∈ Icc 1 H \ (bigWheel U).divisors, (wt q)^2 * clockSum q n‖^2 := by
  have hs : (bigWheel U).divisors ⊆ Icc 1 H := by
    intro i hi
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi, (Nat.le_of_dvd (wheel_pos U) (Nat.mem_divisors.mp hi).1).trans hH⟩
  have hh := prime_product clock_prime clock_mul U hU n hn
  change 1 ≤ (∑ q ∈ (bigWheel U).divisors, (wt q)^2 * clockSum q n).re at hh
  rw [diag_eq] at hd
  have he := sum_sdiff hs (f := fun q => (wt q)^2 * clockSum q n)
  rw [← he,Complex.add_re] at hd
  have hm := (neg_le_abs _).trans (Complex.abs_re_le_norm (∑ q ∈ Icc 1 H \ (bigWheel U).divisors,
    (wt q)^2 * clockSum q n))
  have hhalf : (1:ℝ)/2 ≤ ‖∑ q ∈ Icc 1 H \ (bigWheel U).divisors,
    (wt q)^2 * clockSum q n‖ := by linarith
  nlinarith only [hhalf]

theorem main_floor : FloorGold sig := by
  intro η hη
  obtain ⟨U,hU,h⟩ := wheel_tail (by positivity : 0 < η/16)
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [cap_grows.eventually (eventually_ge_atTop (bigWheel U)),
    cap_small 6 1, eventually_ge_atTop 1, ht.eventually (eventually_gt_atTop (16/η))]
    with X hu hc hx hl
  change bigWheel U ≤ cap X at hu
  change 16/η < log X at hl
  have hX : 0 < (X:ℝ) := Nat.cast_pos.mpr hx
  have hlog : 0 < log X := (by positivity : 0 < 16/η).trans hl
  let s := Icc 1 (cap X) \ (bigWheel U).divisors
  let B := (ev X).filter fun n => sig X n < 1/2
  have hsub : B ⊆ range (2*X) := by
    intro n hn
    exact mem_range.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1).2
  let z := fun q => wt q ^ 2
  have hw (q) (hq : q ∈ s) : ‖z q‖ ≤ 1 := by
    have hm := weight_small (mem_Icc.mp (mem_sdiff.mp hq).1).1
    rw [show z q = wt q ^ 2 by rfl, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hm.1.trans hm.2.1)
  have he := second gap geometric (cap X) (2*X) s sdiff_subset z hw
  have hc' : (cap X:ℝ)^6 < (X:ℝ)*η/16 := by
    rw [PF.save, pow_one] at hc
    refine (le_trans (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr
      (cap_mono hx (show X ≤ 2*X by omega))) _) hc).trans_lt ?_
    have hh := (div_lt_iff₀ hη).mp hl
    field_simp
    nlinarith only [hh]
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  have hh : (B.card:ℝ)*(1/4) <
      2 * (X:ℝ) * (η/16) + X*η/16 := by
    calc
      _ = ∑ _n ∈ B, (1/4:ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ B, ‖∑ q ∈ s, z q * clockSum q n‖^2 := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h1,h2⟩ := mem_filter.mp hn
        exact floor_defect hU hu (mem_filter.mp h1).2 h2
      _ ≤ ∑ n ∈ range (2*X), ‖∑ q ∈ s, z q * clockSum q n‖^2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ < _ := he.trans_lt (add_lt_add_of_le_of_lt
          (mul_le_mul_of_nonneg_left (h (cap X)) (by positivity)) hc')
  change (B.card:ℝ) < η*X
  nlinarith only [hh, mul_pos hη hX]

end FB
end
