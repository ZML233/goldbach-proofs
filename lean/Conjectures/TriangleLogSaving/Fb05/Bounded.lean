import Conjectures.TriangleLogSaving.Fb05.Model

noncomputable section
namespace Band
open Finset Filter
open scoped Classical
open Real (log)

private theorem bd_power {x n a : ℕ} {s : Finset ℕ} (hx : 0 < x) (hxn : x ≤ n)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ∣ x ∧ a ≤ p) : a ^ s.card ≤ n := by
  have hsub : s ⊆ x.primeFactors := by
    intro p hp
    obtain ⟨hpr, hd, _⟩ := hs p hp
    exact Nat.mem_primeFactors.mpr ⟨hpr, hd, hx.ne'⟩
  calc
    _ = ∏ _p ∈ s, a := by rw [prod_const]
    _ ≤ ∏ p ∈ s, p := prod_le_prod (fun p hp => (hs p hp).2.2)
    _ ≤ x := Nat.le_of_dvd hx ((prod_dvd_prod_of_subset _ _ (fun p => p) hsub).trans
      (Nat.prod_primeFactors_dvd x))
    _ ≤ n := hxn

private theorem bd_le_AB (n : ℕ) : A n ≤ B n := by
  unfold A B
  apply Nat.add_le_add_right
  apply (Nat.le_nthRoot_iff (by decide : 5 ≠ 0)).mpr
  by_cases hz : Nat.nthRoot 3 n = 0
  · simp [hz]
  calc
    _ ≤ (Nat.nthRoot 3 n)^6 :=
      Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) (by decide)
    _ = ((Nat.nthRoot 3 n)^3)^2 := by rw [← pow_mul]
    _ ≤ n^2 := Nat.pow_le_pow_left (Nat.pow_nthRoot_le (.inl (by decide))) _

private theorem bd_tag {x n : ℕ} (hx : 0 < x) (hxn : x ≤ n) : |tag n x| ≤ 2 := by
  have hc (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p ∧ A n ≤ p) :
      (((s.filter (· ∣ x)).card : ℕ) : ℝ) ≤ 2 := by
    have ha : A n ^ (s.filter (· ∣ x)).card ≤ n := by
      apply bd_power hx hxn
      intro p hp
      obtain ⟨hps, hd⟩ := mem_filter.mp hp
      exact ⟨(hs p hps).1, hd, (hs p hps).2⟩
    suffices (s.filter (· ∣ x)).card ≤ 2 by exact_mod_cast this
    by_contra! hh
    exact (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) n).not_ge
      ((Nat.pow_le_pow_right (Nat.succ_pos _) hh).trans ha)
  have hl := hc (left n) (by
    intro p hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    exact ⟨hpr, (mem_Ico.mp hi).1⟩)
  have hr := hc (right n) (by
    intro p hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hp
    exact ⟨hpr, (bd_le_AB n).trans (mem_Ico.mp hi).1⟩)
  unfold tag
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((left n).filter (· ∣ x)).card,
    Nat.cast_nonneg (α := ℝ) ((right n).filter (· ∣ x)).card]

private theorem bd_card_odd {s : Finset ℕ} {p : ℕ} (hp : 3 ≤ p) (ho : Odd p)
    (hs : ∀ q ∈ s, 3 ≤ q ∧ Odd q) (hl : ∀ q ∈ s, q < p) : 2*s.card+3 ≤ p := by
  obtain ⟨a, ha⟩ := ho
  have hc : s.card ≤ (Ico 1 (p/2)).card := by
    refine card_le_card_of_injOn (fun q => q / 2) ?_ ?_
    · intro q hq
      obtain ⟨hq3, ⟨m, hm⟩⟩ := hs q hq
      have hqp := hl q hq
      change q / 2 ∈ Ico 1 (p / 2)
      rw [mem_Ico]
      constructor <;> omega
    · intro q hq r hr he
      obtain ⟨m, hm⟩ := (hs q hq).2
      obtain ⟨k, hk⟩ := (hs r hr).2
      change q/2 = r/2 at he
      omega
  rw [Nat.card_Ico] at hc
  omega

-- The upper bound 4m+1 starts at the empty product and propagates at each odd factor.
private theorem bd_step {m p : ℝ} (hm : 0 ≤ m) (hp : 2*m + 3 ≤ p) :
    (1+1/(p-2))^2 * (4*m+1) ≤ 4*(m+1)+1 := by
  have hpos : 0 < 2*m+1 := by linarith
  have hb : 0 < p-2 := by linarith
  calc
    _ ≤ (1+1/(2*m+1))^2 * (4*m+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (sq_le_sq₀ (by positivity) (by positivity)).mpr
        (add_le_add_right (one_div_le_one_div_of_le hpos (by linarith)) _)
    _ ≤ 4*(m+1)+1 := by
      field_simp
      linarith

private theorem bd_prod (s : Finset ℕ) (hs : ∀ p ∈ s, 3 ≤ p ∧ Odd p) :
    (∏ p ∈ s, (1 + 1/((p:ℝ)-2)))^2 ≤ 4*(s.card:ℝ)+1 := by
  induction s using induction_on_max with
  | empty => simp
  | insert p s hl ih =>
    have hnp : p ∉ s := fun hp => (hl p hp).false
    have hp := hs p (mem_insert_self _ _)
    have hs' (q) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hcard := bd_card_odd hp.1 hp.2 hs' hl
    rw [prod_insert hnp, mul_pow, card_insert_of_notMem hnp, Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left (ih hs') (sq_nonneg _)).trans
      (bd_step (Nat.cast_nonneg _) (by exact_mod_cast hcard))

private theorem bd_g {x n : ℕ} (hx : 0 < x) (hxn : x ≤ n) (hl : 576 ≤ log n) :
    0 ≤ g n x ∧ g n x ≤ log n / 8 := by
  let s := (primes n).filter (· ∣ x)
  have hs (p : ℕ) (hp : p ∈ s) : 3 ≤ p ∧ Nat.Prime p ∧ p ∣ x := by
    obtain ⟨hi, hd⟩ := mem_filter.mp hp
    obtain ⟨hi, hpr⟩ := mem_filter.mp hi
    exact ⟨(mem_Icc.mp hi).1, hpr, hd⟩
  have hpos : 0 ≤ g n x := by
    apply prod_nonneg
    intro p hp
    have hb : (3:ℝ) ≤ p := by exact_mod_cast (hs p hp).1
    have hd : 0 < (p:ℝ)-2 := by linarith
    positivity
  have hpow : 2^s.card ≤ n := by
    apply bd_power hx hxn
    intro p hp
    obtain ⟨_, hpr, hd⟩ := hs p hp
    exact ⟨hpr, hd, hpr.two_le⟩
  have hc : (s.card:ℝ) ≤ 2 * log n := by
    have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^s.card)
      (by exact_mod_cast hpow : (2:ℝ)^s.card ≤ n)
    rw [Real.log_pow] at hlog
    have ht : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg s.card)]
  have hg : (g n x)^2 ≤ 4*(s.card:ℝ)+1 := by
    apply bd_prod s
    intro p hp
    obtain ⟨h3, hpr, _⟩ := hs p hp
    exact ⟨h3, hpr.odd_of_ne_two (by omega)⟩
  refine ⟨hpos, (sq_le_sq₀ hpos (by linarith : 0 ≤ log n / 8)).mp ?_⟩
  have hl0 : 0 ≤ log n := by linarith
  linarith [mul_le_mul_of_nonneg_left hl hl0]

private theorem bd_tilt {n x : ℕ} (hx : 0 < x) (hxn : x ≤ n) (ho : |offset n| ≤ 1/100) :
    0 ≤ 1 + t * lam x * bias n x ∧ 1 + t * lam x * bias n x ≤ 2 := by
  have hb : |bias n x| ≤ 201/100 :=
    (abs_sub _ _).trans (by linarith [bd_tag hx hxn])
  have ht : |t * lam x * bias n x| ≤ 1 := by
    rw [abs_mul, abs_mul, lam_abs, abs_of_nonneg (by unfold t; norm_num : 0 ≤ t)]
    unfold t
    linarith
  rw [abs_le] at ht
  constructor <;> linarith

theorem bounded (h : Normal) (ho : Vanish offset) : Bounded := by
  have hl : ∀ᶠ n : ℕ in atTop, 576 ≤ log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  filter_upwards [h, ho (1/100) (by norm_num), hl] with n hn hoff hlog
  intro x hx
  have hbox := mem_Ioc.mp (mem_filter.mp hx).1
  have hxp : 0 < x := by omega
  have hxn : x ≤ n := by omega
  have hl0 : 0 < log n := by linarith
  have hs : 0 ≤ scal n := le_trans (by positivity) hn.1
  obtain ⟨hg0, hg1⟩ := bd_g hxp hxn hlog
  obtain ⟨ht0, ht1⟩ := bd_tilt hxp hxn hoff
  unfold prob wt
  constructor
  · exact mul_nonneg hs (mul_nonneg hg0 ht0)
  · calc
      _ ≤ (4/log n) * (log n / 8 * 2) :=
        mul_le_mul hn.2.1 (mul_le_mul hg1 ht1 ht0 (by positivity))
          (mul_nonneg hg0 ht0) (by positivity)
      _ = 1 := by field_simp; ring

end Band
end
