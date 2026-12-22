import Mathlib.Tactic

/- The gap between a low and a high power makes divisibility
incompatible with cancellation. The two positions are arbitrary,
and the threshold is independent of both. -/
namespace JFive
open Filter

lemma int_small {x y : ℤ} (h : y ∣ x) (hy : |x| < y) : x = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by rw [← Nat.cast_lt (α:=ℤ),Int.natCast_natAbs,Int.natCast_natAbs]; exact hy.trans_le (le_abs_self _))

lemma abs_ge {x : ℤ} (h : x ≠ 0) : 1 ≤ |x| := by have := abs_pos.mpr h; omega

lemma grow16 (k : ℕ) : ((k : ℤ)+1)^2 ≤ (16:ℤ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ (16:ℤ),Nat.cast_succ]
    nlinarith [Int.natCast_nonneg k]

lemma affine_bound (a b : ℤ) (t : ℕ) :
    |a+b*t| ≤ (|a|+|b|)*((t:ℤ)+1) := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg t)]
  nlinarith [abs_nonneg a,abs_nonneg b, mul_nonneg (abs_nonneg a) (Int.natCast_nonneg t)]

lemma affine_small (a b d e f g : ℤ) :
    ∀ᶠ t : ℕ in atTop, |a+b*t|+|d+e*t|+|f+g*t| < (16 : ℤ)^(t/3) := by
  let M := |a| + |b| + (|d|+|e|) + (|f|+|g|)
  filter_upwards [eventually_ge_atTop (9*M.toNat+3)] with t ht
  have hm : 0 ≤ M := by unfold M; positivity
  have lk : 3*M < (↑(t/3) : ℤ)+1 := by omega
  have tk : (t : ℤ)+1 ≤ 3*((↑(t/3) : ℤ)+1) := by omega
  calc
    _ ≤ M * (t+1:ℤ) := by
      unfold M
      linarith [affine_bound a b t,affine_bound d e t,affine_bound f g t]
    _ ≤ M * (3*((↑(t/3) : ℤ)+1)) := mul_le_mul_of_nonneg_left tk hm
    _ < ((↑(t/3) : ℤ)+1)^2 := by
      nlinarith [mul_lt_mul_of_pos_right lk (show (0:ℤ) < ↑(t/3)+1 by omega)]
    _ ≤ _ := grow16 _

lemma affine_ne (a b : ℤ) (hb : b ≠ 0) :
    ∀ᶠ t : ℕ in atTop, a + b*t ≠ 0 := by
  filter_upwards [eventually_ge_atTop (|a|.toNat+1)] with t ht h
  have he : b * (t:ℤ) = -a := by linarith
  have hh := congrArg abs he
  rw [abs_mul,abs_neg,abs_of_nonneg (Int.natCast_nonneg t)] at hh
  have : |b| * (t:ℤ) ≥ t := by
    simpa using mul_le_mul_of_nonneg_right (abs_ge hb) (Int.natCast_nonneg t)
  have lt : |a| < (t:ℤ) := by omega
  linarith

lemma low_ne (a b d e : ℤ) :
    ∀ᶠ t : ℕ in atTop, ∀ u : ℕ,
      (e ≠ 0 ∨ d = 0 ∨ u = 0) → b + e*16^u ≠ 0 →
      a + b*t + (d + e*t)*16^u ≠ 0 := by
  let C := |a| + |d| * (1+|b|)
  filter_upwards [eventually_ge_atTop (C.toNat+1)] with t ht u cond nonzero eq
  let R := b+e*16^u
  have hr : 1 ≤ |R| := abs_ge nonzero
  have hd : |d * (16:ℤ)^u| ≤ |d| * ((1+|b|)*|R|) := by
    rcases cond with ne|rfl|rfl
    · rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<16^u)]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have he : (16:ℤ)^u ≤ |e*16^u| := by
        rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<16^u)]
        simpa using mul_le_mul_of_nonneg_right (abs_ge ne)
          (by positivity : (0:ℤ)≤16^u)
      have hm : |e*16^u| ≤ |R|+|b| := by
        rw [show e*16^u = R-b by unfold R;ring]
        exact abs_sub _ _
      nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg b)]
    · simp
    · rw [pow_zero,mul_one]
      exact le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (by have := abs_nonneg b; omega) hr)
  have hA : |a+d*16^u| ≤ C*|R| := by
    refine (abs_add_le ..).trans ?_
    unfold C
    linarith [mul_le_mul_of_nonneg_left hr (abs_nonneg a)]
  have he : a+d*16^u = -R*(t:ℤ) := by
    unfold R
    linear_combination eq
  rw [he,abs_mul,abs_neg,abs_of_nonneg (Int.natCast_nonneg t),mul_comm |R|] at hA
  exact (not_lt_of_ge hA) (mul_lt_mul_of_pos_right (by omega : C < (t:ℤ)) (by omega))

lemma scale_small {A B C : ℤ} {i j k l : ℕ} (h : |A|+|B|+|C| < (16:ℤ)^k)
    (u : i ≤ l) (v : j ≤ l) :
    |A+B*(16:ℤ)^i+C*(16:ℤ)^j| < 16^(k+l) := by
  have sa : |A| ≤ |A| * (16:ℤ)^l :=
    le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by decide))
  have s (x : ℤ) (r : ℕ) (hr : r ≤ l) : |x*(16:ℤ)^r| ≤ |x| * (16:ℤ)^l := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℤ)<16^r)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) hr) (abs_nonneg x)
  rw [pow_add]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h (by positivity))
  linarith [abs_add_le (A+B*16^i) (C*16^j),abs_add_le A (B*16^i),s B i u,s C j v]

def avoid (b d e : ℤ) (u : ℕ) := (e ≠ 0 ∨ d = 0 ∨ u = 0) ∧ b + e*16^u ≠ 0

theorem gap_aux (a b c d e f g : ℤ) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∀ᶠ t : ℕ in atTop, ∀ u v : ℕ, u ≤ v → avoid b d e u →
    a+b*t+c*16^t+(d+e*t)*16^u+(f+g*t)*16^v ≠ 0 := by
  filter_upwards [affine_small a b d e f g,affine_ne a b hb,low_ne a b d e]
    with t bound ne nl u v uv safe heq
  let k := t/3
  have kt : 3*k ≤ t := by unfold k;omega
  by_cases low : v ≤ 2*k
  · have small := scale_small (k:=k) bound (uv.trans low) low
    have eq : a+b*t+(d+e*t)*16^u+(f+g*t)*16^v = -(c*16^t) := by linarith
    rw [eq,abs_neg,abs_mul,abs_of_pos (by positivity : (0:ℤ)<16^t)] at small
    have le : (16:ℤ)^(k+2*k) ≤ |c| * 16^t :=
      (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 16) (by omega : k+2*k ≤ t)).trans
        (le_mul_of_one_le_left (by positivity) (abs_ge hc))
    exact (not_lt_of_ge le) small
  by_cases mid : k ≤ u
  · have dv1 : (16:ℤ)^k ∣ c*16^t :=
      dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have dv2 : (16:ℤ)^k ∣ (d+e*t)*16^u := dvd_mul_of_dvd_right (pow_dvd_pow _ mid) _
    have dv3 : (16:ℤ)^k ∣ (f+g*t)*16^v := dvd_mul_of_dvd_right (pow_dvd_pow _ (mid.trans uv)) _
    have dv : (16:ℤ)^k ∣ a+b*t := by
      rw [show a+b*t = -((c*16^t + (d+e*t)*16^u)+(f+g*t)*16^v) by linarith]
      exact dvd_neg.mpr (dvd_add (dvd_add dv1 dv2) dv3)
    exact ne (int_small dv (by unfold k; linarith [abs_nonneg (d+e*t), abs_nonneg (f+g*t)]))
  · have dv1 : (16:ℤ)^(k+k) ∣ c*16^t :=
      dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have dv3 : (16:ℤ)^(k+k) ∣ (f+g*t)*16^v :=
      dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have dv : (16:ℤ)^(k+k) ∣ a+b*t+(d+e*t)*16^u := by
      rw [show a+b*t+(d+e*t)*16^u = -(c*16^t + (f+g*t)*16^v) by linarith]
      exact dvd_neg.mpr (dvd_add dv1 dv3)
    have sml : |a+b*t|+|d+e*t|+|0| < (16:ℤ)^k := by unfold k;rw [abs_zero];linarith [abs_nonneg (f+g*t)]
    have sl := scale_small sml (by omega : u ≤ k) (le_rfl : k ≤ k)
    exact nl u safe.1 safe.2 (int_small dv (by simpa only [zero_mul,add_zero] using sl))

theorem gap (a b c d e f g : ℤ) (hb : b ≠ 0) (hc : c ≠ 0) :
    ∀ᶠ t : ℕ in atTop, ∀ u v : ℕ, avoid b d e u → avoid b f g v →
    a+b*t+c*16^t+(d+e*t)*16^u+(f+g*t)*16^v ≠ 0 := by
  filter_upwards [gap_aux a b c d e f g hb hc,gap_aux a b c f g d e hb hc]
    with t h h' u v au av
  rcases le_total u v with huv|hvu
  · exact h u v huv au
  rw [add_right_comm (a+b*t+c*16^t)]
  exact h' v u hvu av
end JFive
