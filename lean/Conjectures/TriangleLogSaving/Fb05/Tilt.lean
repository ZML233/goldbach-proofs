import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Finset Filter
open scoped Classical
open Real (log)

private def inBand (n p : ℕ) : Prop := p.Prime ∧ n < p^3 ∧ p^25 ≤ n^12

private theorem in_left {n p : ℕ} (hn : 8 ≤ n) (hp : p ∈ left n) : inBand n p := by
  obtain ⟨hI,h⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Ico.mp hI
  unfold A at ha
  unfold B at hb
  have hp₅ : p^5 ≤ n^2 := (Nat.le_nthRoot_iff (by decide)).mp (by omega)
  refine ⟨h, lt_of_not_ge (fun hh => ?_), ?_⟩
  · have := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr hh
    omega
  · calc
      p^25 = (p^5)^5 := pow_mul p 5 5
      _ ≤ (n^2)^5 := Nat.pow_le_pow_left hp₅ 5
      _ ≤ n^12 := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by omega) (by decide)

private theorem in_right {n p : ℕ} (hp : p ∈ right n) : inBand n p := by
  obtain ⟨hI,h⟩ := mem_filter.mp hp
  obtain ⟨hb,hc⟩ := mem_Ico.mp hI
  unfold B at hb
  unfold C at hc
  refine ⟨h, lt_of_not_ge (fun hh => ?_), (Nat.le_nthRoot_iff (by decide)).mp (by omega)⟩
  have hp₅ : p^5 ≤ n^2 := by
    calc
      p^5 ≤ p^(3*2) := Nat.pow_le_pow_right h.pos (by decide)
      _ = (p^3)^2 := pow_mul p 3 2
      _ ≤ n^2 := Nat.pow_le_pow_left hh 2
  have := (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr hp₅
  omega

private theorem band_le {n p : ℕ} (hn : 8 ≤ n) (hp : inBand n p) : p ≤ n := by
  apply le_of_not_gt
  intro h
  exact (Nat.pow_lt_pow_left h (by decide : 25 ≠ 0)).not_ge
    (hp.2.2.trans (Nat.pow_le_pow_right (by omega) (by decide)))

private def stride (d p : ℕ) := if p ∣ d then d else d*p

private theorem stride_dvd {p : ℕ} (hp : p.Prime) (d x : ℕ) :
    stride d p ∣ x ↔ d ∣ x ∧ p ∣ x := by
  unfold stride
  split
  next h => exact ⟨fun hx => ⟨hx,h.trans hx⟩, fun hx => hx.1⟩
  next h =>
    have hc := (hp.coprime_iff_not_dvd.mpr h).symm
    exact ⟨fun hx => ⟨dvd_of_mul_right_dvd hx, dvd_of_mul_left_dvd hx⟩,
      fun hx => hc.mul_dvd_of_dvd_of_dvd hx.1 hx.2⟩

private theorem mod_bound {n d : ℕ} (hn : 8 ≤ n) (hd : d^2 ≤ n) : d^50 ≤ n^49 := by
  calc
    d^50 = (d^2)^25 := pow_mul d 2 25
    _ ≤ n^25 := Nat.pow_le_pow_left hd 25
    _ ≤ n^49 := Nat.pow_le_pow_right (by omega) (by decide)

private theorem stride_ok {n d p : ℕ} (hn : 8 ≤ n) (ho : Odd d) (hd : d^2 ≤ n)
    (hp : inBand n p) : Odd (stride d p) ∧ (stride d p)^50 ≤ n^49 := by
  have hodd : Odd p := hp.1.odd_of_ne_two (by
    intro he
    have hh := hp.2.1
    rw [he] at hh
    omega)
  unfold stride
  split
  · exact ⟨ho,mod_bound hn hd⟩
  refine ⟨ho.mul hodd, ?_⟩
  calc
    (d*p)^50 = (d^2)^25 * (p^25)^2 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ n^25 * (n^12)^2 := Nat.mul_le_mul (Nat.pow_le_pow_left hd 25)
      (Nat.pow_le_pow_left hp.2.2 2)
    _ = n^49 := by rw [← pow_mul, ← pow_add]

private theorem cube_le_prod_sq {p q : ℕ} (h : p ≤ q) (hp : p.Prime) :
    p^3 ≤ (p*q)^2 := by
  calc
    p^3 ≤ p^(2*2) := Nat.pow_le_pow_right hp.pos (by decide)
    _ = (p*p)^2 := by rw [pow_mul, sq p]
    _ ≤ (p*q)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ h) 2

private theorem band_card {n d : ℕ} (ho : Odd d) (hd : d^2 ≤ n)
    {s : Finset ℕ} (hs : ∀ p ∈ s, inBand n p) :
    (s.filter (· ∣ d)).card ≤ 1 := by
  apply card_le_one_iff.mpr
  intro p q hp hq
  obtain ⟨hps,hpd⟩ := mem_filter.mp hp
  obtain ⟨hqs,hqd⟩ := mem_filter.mp hq
  have hp' := hs p hps
  have hq' := hs q hqs
  by_contra h
  have hc := (Nat.coprime_primes hp'.1 hq'.1).mpr h
  have hm := Nat.le_of_dvd ho.pos (hc.mul_dvd_of_dvd_of_dvd hpd hqd)
  have hm' := (Nat.pow_le_pow_left hm 2).trans hd
  rcases le_total p q with he|he
  · exact hp'.2.1.not_ge ((cube_le_prod_sq he hp'.1).trans hm')
  · rw [mul_comm p q] at hm'
    exact hq'.2.1.not_ge ((cube_le_prod_sq he hq'.1).trans hm')

private def loss (n k d : ℕ) : ℝ := n / ((d:ℝ) * (log n)^k)

private theorem loss_nonneg {n : ℕ} (hn : 8 ≤ n) (k d : ℕ) : 0 ≤ loss n k d := by
  have hl : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  unfold loss
  positivity

private theorem loss_stride {n : ℕ} (hn : 8 ≤ n) (k d p : ℕ) :
    loss n k (stride d p) ≤ loss n k d * ((if p ∣ d then (1:ℝ) else 0) + 1/p) := by
  by_cases h : p ∣ d
  · rw [stride, ite_eq_left h, ite_eq_left h]
    exact le_mul_of_one_le_right (loss_nonneg hn k d) (le_add_of_nonneg_right (by positivity))
  rw [stride, ite_eq_right h, ite_eq_right h, zero_add, mul_one_div]
  unfold loss
  rw [Nat.cast_mul, mul_right_comm (d:ℝ) (p:ℝ), div_mul_eq_div_div]

private theorem band_loss {n d : ℕ} (hn : 8 ≤ n) (ho : Odd d) (hd : d^2 ≤ n)
    {s : Finset ℕ} (hs : ∀ p ∈ s, inBand n p) (k : ℕ) :
    (∑ p ∈ s, loss n k (stride d p)) ≤ loss n k d * (2+log n) := by
  have hsub : s ⊆ Icc 1 n :=
    fun p hp => mem_Icc.mpr ⟨(hs p hp).1.one_le,band_le hn (hs p hp)⟩
  have hsum : (∑ p ∈ s, 1/(p:ℝ)) ≤ 1+log n := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    have h := harmonic_le_one_add_log n
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa only [one_div] using h
  have hc : ((s.filter (· ∣ d)).card:ℝ) ≤ 1 := by exact_mod_cast band_card ho hd hs
  refine (sum_le_sum fun p _ => loss_stride hn k d p).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, sum_boole]
  exact mul_le_mul_of_nonneg_left (by linarith only [hsum,hc]) (loss_nonneg hn k d)

private def mass (n d : ℕ) (u : ℕ → ℝ) := ∑ x ∈ AP n d, u x

private theorem band_swap {n : ℕ} (d : ℕ) (u : ℕ → ℝ) {s : Finset ℕ}
    (hs : ∀ p ∈ s, inBand n p) :
    (∑ x ∈ AP n d, u x * ((s.filter (· ∣ x)).card:ℝ)) =
      ∑ p ∈ s, mass n (stride d p) u := by
  simp only [← sum_boole, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  have he : (AP n d).filter (p ∣ ·) = AP n (stride d p) := by
    ext x
    simp only [AP, mem_filter, stride_dvd (hs p hp).1, and_assoc]
  rw [← sum_filter, he, mass]

private def bandDiff (n d : ℕ) (u μ : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  ∑ p ∈ s, (mass n (stride d p) u - μ (stride d p))

private theorem band_split {n d : ℕ} (u μ : ℕ → ℝ)
    (hμ : ∀ p : ℕ, inBand n p → μ (stride d p) = μ d * (1/((p:ℝ)-1)))
    {s : Finset ℕ} (hs : ∀ p ∈ s, inBand n p) :
    (∑ x ∈ AP n d, u x * ((s.filter (· ∣ x)).card:ℝ)) =
      bandDiff n d u μ s + μ d * (∑ p ∈ s, 1/((p:ℝ)-1)) := by
  rw [band_swap d u hs, bandDiff, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [hμ p (hs p hp), sub_add_cancel]

private theorem center_split {n d : ℕ} (hn : 8 ≤ n) (u μ : ℕ → ℝ)
    (hμ : ∀ p : ℕ, inBand n p → μ (stride d p) = μ d * (1/((p:ℝ)-1))) :
    (∑ x ∈ AP n d, u x * bias n x) =
      bandDiff n d u μ (left n) - bandDiff n d u μ (right n) -
      (mass n d u - μ d) * offset n := by
  simp only [bias, tag, mul_sub, sum_sub_distrib]
  rw [band_split u μ hμ (fun _ h => in_left hn h),
    band_split u μ hμ (fun _ h => in_right h), ← Finset.sum_mul]
  unfold offset mass
  ring

private def baseAt (n k : ℕ) (u μ : ℕ → ℝ) :=
  ∀ m : ℕ, Odd m → m^50 ≤ n^49 → |mass n m u - μ m| ≤ loss n k m

private theorem band_bound {n d k : ℕ} (hn : 8 ≤ n) (ho : Odd d) (hd : d^2 ≤ n)
    {u μ : ℕ → ℝ} (hu : baseAt n k u μ)
    {s : Finset ℕ} (hs : ∀ p ∈ s, inBand n p) :
    |bandDiff n d u μ s| ≤ loss n k d * (2+log n) := by
  unfold bandDiff
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (band_loss hn ho hd hs k))
  intro p hp
  obtain ⟨ho',hd'⟩ := stride_ok hn ho hd (hs p hp)
  exact hu _ ho' hd'

private theorem center_bound {n d k : ℕ} (hn : 8 ≤ n) (hf : |offset n| ≤ 1)
    (ho : Odd d) (hd : d^2 ≤ n) {u μ : ℕ → ℝ} (hu : baseAt n k u μ)
    (hμ : ∀ p : ℕ, inBand n p → μ (stride d p) = μ d * (1/((p:ℝ)-1))) :
    |∑ x ∈ AP n d, u x * bias n x| ≤ loss n k d * (5+2*log n) := by
  rw [center_split hn u μ hμ]
  have hl := band_bound hn ho hd hu (fun _ h => in_left hn h)
  have hr := band_bound hn ho hd hu (fun _ h => in_right h)
  have hfm : |(mass n d u - μ d) * offset n| ≤ loss n k d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hf).trans (hu _ ho (mod_bound hn hd))
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_sub _ _).trans (add_le_add hl hr)) hfm).trans_eq ?_
  ring

private theorem aim_compatible {n d : ℕ} (ho : Odd d) (hd : d^3 ≤ n)
    (p : ℕ) (hp : inBand n p) :
    aim n (stride d p) = aim n d * (1/((p:ℝ)-1)) := by
  have hpd : ¬ p ∣ d := fun h =>
    hp.2.1.not_ge ((Nat.pow_le_pow_left (Nat.le_of_dvd ho.pos h) 3).trans hd)
  rw [stride, ite_eq_right hpd]
  unfold aim
  rw [Nat.totient_mul (hp.1.coprime_iff_not_dvd.mpr hpd).symm,
    Nat.totient_prime hp.1, Nat.cast_mul, Nat.cast_sub hp.1.one_le, Nat.cast_one,
    ← mul_assoc (8:ℝ), div_mul_eq_div_div, mul_one_div]

private theorem tilt_cost {n k d : ℕ} (hn : 8 ≤ n) (hl : 8 ≤ log n)
    {a b : ℝ} (ha : |a| ≤ loss n (k+2) d) (hb : |b| ≤ loss n (k+2) d * (5+2*log n)) :
    |a+t*b| ≤ loss n k d := by
  have ht : |t| ≤ 1 := by norm_num [t]
  have hm : |t*b| ≤ |b| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ht
  have hp : 0 < log n := by linarith
  calc
    _ ≤ loss n (k+2) d + loss n (k+2) d * (5+2*log n) :=
      (abs_add_le _ _).trans (add_le_add ha (hm.trans hb))
    _ = loss n (k+2) d * (6+2*log n) := by ring
    _ ≤ loss n (k+2) d * (log n)^2 :=
      mul_le_mul_of_nonneg_left (by nlinarith only [hl]) (loss_nonneg hn _ _)
    _ = _ := by
      unfold loss
      rw [pow_add, ← mul_assoc, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero 2 hp.ne')]

private def twist (n x : ℕ) := g n x * lam x

private theorem plain_split (n d : ℕ) :
    (∑ x ∈ AP n d, wt n x) - aim n d =
    (mass n d (g n) - aim n d) + t * (∑ x ∈ AP n d, twist n x * bias n x) := by
  have he (x : ℕ) : wt n x = g n x + t * (twist n x * bias n x) := by
    unfold wt twist
    ring
  simp only [he, mass, sum_add_distrib, Finset.mul_sum]
  ring

private theorem signed_split (n d : ℕ) :
    (∑ x ∈ AP n d, wt n x * lam x) =
    mass n d (twist n) + t * (∑ x ∈ AP n d, g n x * bias n x) := by
  have he (x : ℕ) : wt n x * lam x = twist n x + t * (g n x * bias n x) := by
    calc
      _ = twist n x + t * (g n x * bias n x) * (lam x)^2 := by
        unfold wt twist
        ring
      _ = _ := by rw [lam_sq, mul_one]
  simp only [he, mass, sum_add_distrib, Finset.mul_sum]

theorem good_wt (h : GoodBase) (ho : Vanish offset) : GoodWt := by
  intro k
  filter_upwards [h (k+2), ho 1 (by norm_num), eventually_ge_atTop 8,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 8)]
    with n hbase hoff hn hl
  have hl' : 8 ≤ log n := hl
  have hg : baseAt n (k+2) (g n) (aim n) :=
    fun m hm hmn => (hbase m hm hmn).1
  have ht : baseAt n (k+2) (twist n) (fun _ => 0) := by
    intro m hm hmn
    rw [sub_zero]
    exact (hbase m hm hmn).2
  constructor
  · intro d hod hd
    rw [plain_split]
    exact tilt_cost hn hl' (hg d hod (mod_bound hn hd))
      (center_bound hn hoff hod hd ht (fun _ _ => (zero_mul _).symm))
  · intro d hod hd
    have hd' : d^2 ≤ n := (Nat.pow_le_pow_right hod.pos (by decide : 2 ≤ 3)).trans hd
    have he := ht d hod (mod_bound hn hd')
    rw [sub_zero] at he
    rw [signed_split]
    exact tilt_cost hn hl' he (center_bound hn hoff hod hd' hg (aim_compatible hod hd))

end Band
end
