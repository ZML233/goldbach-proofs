import Conjectures.Erdos.P334.Sieve

/- Finite divisor weights. No primality or roughness assumption on the target N. -/
noncomputable section
open Finset
open scoped Classical

namespace PD334

def smooth (x y : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ x → p ≤ y

def pool (N y : ℕ) (T upper : ℝ) : Finset ℕ :=
  (Icc 1 N).filter fun d => (N : ℝ) < d * T ∧ (d : ℝ) ≤ upper ∧
    d.Coprime N ∧ ∀ p : ℕ, Nat.Prime p → p ∣ d → T < (p : ℝ) ∧ p ≤ y

def mass (D : Finset ℕ) : ℝ := ∑ d ∈ D, 1 / (d : ℝ)

def wt (D : Finset ℕ) (x : ℕ) : ℝ := ((D.filter (fun d => d ∣ x)).card : ℝ)

def kernel (N : ℕ) (D : Finset ℕ) (x : ℕ) : ℝ :=
  if x ∈ Icc 1 N then wt D x else 0

def centered (S D : Finset ℕ) (M m : ℕ) : ℝ :=
  if m ∈ Ioc M (2*M) ∧ clean S m then wt D m - mass D else 0

def alpha (S D : Finset ℕ) (M m : ℕ) : ℂ := (centered S D M m : ℂ)

def beta (S : Finset ℕ) (B n : ℕ) : ℂ :=
  if n ∈ Ioc B (2*B) ∧ clean S n then 1 else 0

lemma mass_nonneg (D : Finset ℕ) : 0 ≤ mass D := sum_nonneg fun _ _ => by positivity

lemma wt_sum (D : Finset ℕ) (x : ℕ) :
    wt D x = ∑ d ∈ D, if d ∣ x then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole, wt]

lemma wt_sum_comm (D X : Finset ℕ) :
    ∑ m ∈ X, wt D m = ∑ d ∈ D, ((X.filter (fun m => d ∣ m)).card : ℝ) := by
  simp only [wt_sum, Finset.natCast_card_filter]
  exact sum_comm

lemma smooth_mul {a b y : ℕ} (ha : smooth a y) (hb : smooth b y) : smooth (a*b) y := by
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (ha p hp) (hb p hp)

variable {N y x d e : ℕ} {T upper : ℝ}

lemma small_quotient (hd : d ∈ pool N y T upper) (hx : x ∈ Icc 1 N) (hdx : d ∣ x) :
    0 < x / d ∧ ((x / d : ℕ) : ℝ) < T := by
  have hd' := mem_filter.mp hd
  have hd0 : 0 < d := (mem_Icc.mp hd'.1).1
  have hx' := mem_Icc.mp hx
  have hxe : d * (x / d) = x := Nat.mul_div_cancel' hdx
  have hxd : 0 < x / d := Nat.div_pos (Nat.le_of_dvd hx'.1 hdx) hd0
  refine ⟨hxd, (mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hd0 : (0 : ℝ) < d)).mp ?_⟩
  rw [← Nat.cast_mul, hxe]
  exact (Nat.cast_le.mpr hx'.2).trans_lt hd'.2.1

lemma pool_divides (hd : d ∈ pool N y T upper) (he : e ∈ pool N y T upper)
    (hx : x ∈ Icc 1 N) (hdx : d ∣ x) (hex : e ∣ x) : e ∣ d := by
  obtain ⟨hq, hqT⟩ := small_quotient hd hx hdx
  have hcop : e.Coprime (x / d) := by
    refine Nat.coprime_of_dvd fun p hp hpe hpq => ?_
    have h1 := ((mem_filter.mp he).2.2.2.2 p hp hpe).1
    have h2 : (p : ℝ) ≤ ((x / d : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_of_dvd hq hpq)
    exact (not_lt_of_ge h2) (hqT.trans h1)
  apply hcop.dvd_mul_right.mp
  rwa [Nat.mul_div_cancel' hdx]

theorem wt_le_one (hx : x ∈ Icc 1 N) : wt (pool N y T upper) x ≤ 1 := by
  unfold wt
  norm_cast
  refine Finset.card_le_one.mpr fun d hd e he => ?_
  obtain ⟨hd, hdx⟩ := mem_filter.mp hd
  obtain ⟨he, hex⟩ := mem_filter.mp he
  exact Nat.dvd_antisymm (pool_divides he hd hx hex hdx) (pool_divides hd he hx hdx hex)

lemma kernel_bound (N y : ℕ) (T upper : ℝ) (x : ℕ) :
    ‖(kernel N (pool N y T upper) x : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, kernel]
  split
  · next hx =>
      rw [abs_of_nonneg (show 0 ≤ wt (pool N y T upper) x from Nat.cast_nonneg _)]
      exact wt_le_one hx
  · simp

theorem smooth_of_weight (hT : T ≤ (y : ℝ) + 1) (hx : x ∈ Icc 1 N)
    (hw : wt (pool N y T upper) x ≠ 0) : smooth x y := by
  have hc : ((pool N y T upper).filter (fun d => d ∣ x)).card ≠ 0 := by
    intro he
    exact hw (by rw [wt, he, Nat.cast_zero])
  obtain ⟨d, hd⟩ := card_pos.mp (Nat.pos_of_ne_zero hc)
  obtain ⟨hd, hdx⟩ := mem_filter.mp hd
  obtain ⟨hq, hqT⟩ := small_quotient hd hx hdx
  have hq' : x / d < y + 1 := by exact_mod_cast (hqT.trans_le hT)
  have hsm : smooth d y := fun p hp hpd => ((mem_filter.mp hd).2.2.2.2 p hp hpd).2
  have hsq : smooth (x / d) y := fun p _ hpq =>
    (Nat.le_of_dvd hq hpq).trans (Nat.le_of_lt_succ hq')
  simpa only [Nat.mul_div_cancel' hdx] using smooth_mul hsm hsq

/-- The total harmonic mass is bounded using the disjoint sets of multiples. -/
theorem pool_mass_le (hN : 0 < N) : mass (pool N y T upper) ≤ 2 := by
  let D := pool N y T upper
  let X := Icc 1 N
  have h1 : ∑ d ∈ D, ((X.filter (fun m => d ∣ m)).card : ℝ) ≤ (N : ℝ) := by
    rw [← wt_sum_comm]
    calc
      _ ≤ ∑ _m ∈ X, (1 : ℝ) := sum_le_sum fun _ h => wt_le_one h
      _ = (N : ℝ) := by simp [X, Nat.card_Icc]
  have h2 : ∀ d ∈ D, (N : ℝ) * (1 / (d : ℝ)) ≤
      ((X.filter (fun m => d ∣ m)).card : ℝ) + 1 := by
    intro d hd
    have hd0 : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have he := KcSieveInterior.sieveM_count_class d 0 1 N hd0 (by omega)
    have hset : (Icc 1 N).filter (fun m => m % d = 0 % d) = X.filter (fun m => d ∣ m) := by
      ext m
      rw [mem_filter, mem_filter, Nat.zero_mod, Nat.dvd_iff_mod_eq_zero]
    rw [hset, show N + 1 - 1 = N by omega, abs_le] at he
    rw [mul_one_div]
    linarith [he.1]
  have hc : (D.card : ℝ) ≤ (N : ℝ) := by
    have hsub : D ⊆ Icc 1 N := filter_subset _ _
    exact_mod_cast (show D.card ≤ N by simpa [Nat.card_Icc] using card_le_card hsub)
  have ht := sum_le_sum h2
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one] at ht
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mp
  change (N : ℝ) * (∑ d ∈ D, 1 / (d : ℝ)) ≤ (N : ℝ) * 2
  linarith

/-- A marked quotient expands exactly into the divisibility test needed by the sieve. -/
theorem kernel_expand (D A : Finset ℕ) (hA : ∀ a ∈ A, 0 < a) (hx : x ∈ Icc 1 N) :
    ∑ a ∈ A.filter (fun a => a ∣ x), kernel N D (x / a) =
    ∑ a ∈ A, ∑ d ∈ D, if a * d ∣ x then (1 : ℝ) else 0 := by
  rw [Finset.sum_filter]
  refine sum_congr rfl fun a ha => ?_
  by_cases hax : a ∣ x
  · have hq : x / a ∈ Icc 1 N := mem_Icc.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hx).1 hax) (hA a ha),
       (Nat.div_le_self x a).trans (mem_Icc.mp hx).2⟩
    rw [ite_eq_left hax, kernel, ite_eq_left hq, wt_sum]
    refine sum_congr rfl fun d _ => ?_
    simp only [Nat.dvd_div_iff_mul_dvd hax]
  · rw [ite_eq_right hax]
    exact (sum_eq_zero fun d _ => ite_eq_right (fun h => hax (dvd_trans (dvd_mul_right a d) h))).symm

end PD334

