import Conjectures.TriangleLogSaving.Fb05.LocalProduct
import Conjectures.TriangleLogSaving.Fb05.Coeff
import Conjectures.TriangleLogSaving.Fb05.APFinite
import Conjectures.TriangleLogSaving.Fb05.Strong

noncomputable section
namespace Band
open scoped Classical
open Finset Filter Real
variable {d n : ℕ}

private def err (n d k : ℕ) := (n:ℝ) / (d * (log n)^k)

private theorem small_size (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d^50 ≤ n^49 →
      ∀ y : ℕ, y^100 ≤ n → (y:ℝ) ≤ err n d k := by
  have hs := (isLittleO_log_rpow_rpow_atTop ((k*100:ℕ):ℝ)
    (show (0:ℝ) < 1 by norm_num)).def (show (0:ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually hs] with n hn hl
  intro d hd hdn y hy
  have hp : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [rpow_natCast, rpow_one, one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hl
  rw [err,le_div_iff₀ (by positivity)]
  apply le_of_pow_le_pow_left₀ (show 100 ≠ 0 by decide) (by positivity)
  have h1 : (d:ℝ)^100 ≤ (n:ℝ)^98 := by
    have hh := pow_le_pow_left₀ (by positivity) (show (d:ℝ)^50 ≤ (n:ℝ)^49 by exact_mod_cast hdn) 2
    simpa only [← pow_mul] using hh
  rw [mul_pow, mul_pow, ← pow_mul]
  calc
    _ ≤ (n:ℝ) * ((n:ℝ)^98 * n) := by
      exact mul_le_mul (by exact_mod_cast hy) (mul_le_mul h1 hl (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

private theorem uniform_lam (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d^50 ≤ n^49 →
      ∀ y : ℕ, y ≤ n/d → |L y| ≤ err n d k := by
  have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp ((strong_L (k+1)).and
    (hl.eventually (eventually_ge_atTop ((100:ℝ)^k))))
  filter_upwards [small_size k,eventually_ge_atTop (T^100),eventually_ge_atTop 2]
    with n hs hn h2
  intro d hd hdn y hy
  by_cases h : y^100 ≤ n
  · exact (L_crude y).trans (hs d hd hdn y h)
  have hyt : T ≤ y := le_of_not_gt fun he => h ((Nat.pow_le_pow_left he.le _).trans hn)
  obtain ⟨hu,hv⟩ := hT y hyt
  change (100:ℝ)^k ≤ log y at hv
  have hp : 0 < log y := (by positivity : (0:ℝ) < 100^k).trans_le hv
  have hq : 0 < log n := log_pos (by exact_mod_cast h2)
  have he : log n ≤ 100*log y := by
    have h0 : log n ≤ log ((y:ℝ)^100) :=
      log_le_log (by positivity) (by exact_mod_cast (not_le.mp h).le)
    simpa only [Real.log_pow, Nat.cast_ofNat] using h0
  have hh : (log n)^k ≤ (log y)^(k+1) := by
    apply (pow_le_pow_left₀ hq.le he k).trans
    rw [mul_pow,pow_succ']
    exact mul_le_mul_of_nonneg_right hv (by positivity)
  have hmul : (y:ℝ)*d ≤ n := by exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hy
  refine hu.trans ?_
  rw [err,div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc]
  exact mul_le_mul hmul hh (by positivity) (by positivity)

private theorem odd_mod {s : Finset ℕ} (hd : Odd d) (hs : s ⊆ primes n) :
    Odd (Nat.lcm d (mulset s)) := by
  have ha : Nat.Coprime 2 (mulset s) := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hm,hq⟩ := mem_filter.mp (hs hp)
    exact Nat.coprime_two_left.mpr (hq.odd_of_ne_two (by have := (mem_Icc.mp hm).1; omega))
  apply Nat.coprime_two_left.mp
  exact ((Nat.coprime_two_left.mpr hd).mul_right ha).of_dvd_right
    (Nat.lcm_dvd_iff.mpr ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩)

private theorem ap_expand (n d : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ AP n d, g n x * f x) =
    ∑ s ∈ (primes n).powerset, coeff s * ∑ x ∈ AP n (Nat.lcm d (mulset s)), f x := by
  simp_rw [g_expand, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have h : AP n (Nat.lcm d (mulset s)) = (AP n d).filter (mulset s ∣ ·) := by
    ext x
    simp only [AP, mem_filter, Nat.lcm_dvd_iff, and_assoc]
  rw [h,mul_sum,sum_filter]
  exact sum_congr rfl fun x _ => by split <;> simp_all only [zero_mul]

private theorem ap_model (n d : ℕ) (hd : Odd d) (hle : d ≤ n) :
    ((∑ x ∈ AP n d, g n x) - aim n d) =
    ∑ s ∈ (primes n).powerset, coeff s * (((AP n (Nat.lcm d (mulset s))).card:ℝ)
      - n / (8 * (Nat.lcm d (mulset s):ℝ))) := by
  have ha := ap_expand n d (fun _ => 1)
  simp only [mul_one,sum_const,nsmul_eq_mul] at ha
  have he : aim n d = (n:ℝ)/8 * ∑ s ∈ (primes n).powerset,
      coeff s / (Nat.lcm d (mulset s) : ℝ) := by
    rw [expected n d hd hle, aim]; ring
  rw [ha, he, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem pay_cost {k : ℕ} (hx : 8 ≤ log n) (hd : 1 ≤ d) :
    (log n)^20 * (8 * err n d (k+21)) ≤ err n d k := by
  have ht : 0 < log n := by linarith
  unfold err
  rw [pow_add, pow_succ (log n) 20]
  field_simp
  nlinarith only [hx, Nat.cast_nonneg (α := ℝ) n]

theorem good_base : GoodBase := by
  intro k
  have hl := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [coeff_total,small_size (k+21),uniform_lam (k+21),eventually_ge_atTop 2,
      hl.eventually (eventually_ge_atTop 8)] with n hco hsm hu hn hx
  intro d hd hdn
  change 8 ≤ log n at hx
  have hpos : 1 ≤ d := hd.pos
  have hle : d ≤ n := le_of_pow_le_pow_left₀ (show 50 ≠ 0 by decide) (Nat.zero_le _)
    (hdn.trans (Nat.pow_le_pow_right (by omega) (by decide)))
  have hem : (1:ℝ) ≤ err n d (k+21) := by
    simpa using hsm d hpos hdn 1 (by simp; omega)
  have hsum (f : Finset ℕ → ℝ)
      (hb : ∀ s ∈ (primes n).powerset, |f s| ≤ 8 * err n d (k+21)) :
      |∑ s ∈ (primes n).powerset, coeff s * f s| ≤ n/((d:ℝ)*(log n)^k) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ s ∈ (primes n).powerset, coeff s * (8*err n d (k+21)) := by
        refine sum_le_sum fun s hs => ?_
        have hp := coeff_nonneg (mem_powerset.mp hs)
        rw [abs_mul, abs_of_nonneg hp]
        exact mul_le_mul_of_nonneg_left (hb s hs) hp
      _ ≤ _ := by
        rw [← sum_mul]
        exact (mul_le_mul_of_nonneg_right hco (by linarith only [hem])).trans (pay_cost hx hpos)
  constructor
  · rw [ap_model n d hd hle]
    refine hsum _ fun s hs => ?_
    exact (ap_count (n := n) (odd_mod hd (mem_powerset.mp hs))).trans (by linarith only [hem])
  rw [ap_expand]
  refine hsum _ fun s hs => ?_
  let m := Nat.lcm d (mulset s)
  have ho : Odd m := odd_mod hd (mem_powerset.mp hs)
  have hd' : d ≤ m := Nat.le_of_dvd ho.pos (Nat.dvd_lcm_left d _)
  have main (x v : ℕ) (ht : x ≤ n) (hy : d ≤ v) : |L (x/v)| ≤ err n d (k+21) :=
    hu d hpos hdn _ ((Nat.div_le_div_right (c := v) ht).trans (Nat.div_le_div_left hy hpos))
  have h2 : d ≤ 2*m := by omega
  refine (ap_lam (n := n) ho).trans ?_
  linarith only [hem,
    main ((n-1)/2) m (by omega) hd', main ((n-1)/4) m (by omega) hd',
    main ((n-1)/2) (2*m) (by omega) h2, main ((n-1)/4) (2*m) (by omega) h2]

end Band
end
