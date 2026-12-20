import Mathlib

/-! The integer scales and estimates for their growth. -/

noncomputable section
namespace TLSJoin
open Real Filter Topology

def pn (n : ℕ) : ℕ := 2^(n+2) - 1
def unitL : ℝ := 4 * log 2
def L (n : ℕ) : ℝ := (pn n:ℝ) * unitL
def halfX (n : ℕ) : ℝ := exp (L n)
def T (n : ℕ) : ℝ := exp (L n/2)
def R (n : ℕ) : ℝ := exp (L n/4)
def X (n : ℕ) : ℕ := 2 * 2^(4*pn n)

theorem pn_ge (n : ℕ) : 3 ≤ pn n := by
  have h : 2^2 ≤ (2:ℕ)^(n+2) := Nat.pow_le_pow_right (by decide) (by omega)
  unfold pn
  omega

theorem pn_pos (n : ℕ) : 0 < pn n := lt_of_lt_of_le (by decide) (pn_ge n)

theorem pn_real (n : ℕ) : 3 ≤ (pn n:ℝ) := by exact_mod_cast pn_ge n

theorem pn_succ (n : ℕ) : pn (n+1) = 2*pn n+1 := by
  have h : 0 < (2:ℕ)^(n+2) := by positivity
  unfold pn
  rw [show n+1+2 = n+2+1 by omega, pow_succ]
  omega

theorem pn_grow (n : ℕ) : (2:ℝ)*pn n ≤ pn (n+1) ∧ (pn (n+1):ℝ) ≤ 3*pn n := by
  rw [pn_succ]
  push_cast
  constructor <;> linarith [pn_real n]

theorem pn_mono : StrictMono pn :=
  strictMono_nat_of_lt_succ fun n => by rw [pn_succ]; omega

theorem unitL_bounds : 2 ≤ unitL ∧ unitL ≤ 3 := by
  unfold unitL
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

theorem unitL_pos : 0 < unitL := lt_of_lt_of_le (by norm_num) unitL_bounds.1

theorem L_bounds (n : ℕ) : 2 * (pn n:ℝ) ≤ L n ∧ L n ≤ 3 * (pn n:ℝ) := by
  rw [L, mul_comm (pn n:ℝ)]
  exact ⟨mul_le_mul_of_nonneg_right unitL_bounds.1 (by positivity),
    mul_le_mul_of_nonneg_right unitL_bounds.2 (by positivity)⟩

theorem L_ge (n : ℕ) : 6 ≤ L n := by linarith [(L_bounds n).1,pn_real n]
theorem L_pos (n : ℕ) : 0 < L n := by linarith [L_ge n]

theorem L_succ (n : ℕ) : L (n+1) = 2*L n+unitL := by
  rw [L,L,pn_succ]
  push_cast
  ring

theorem L_grow (n : ℕ) : 2*L n ≤ L (n+1) ∧ L (n+1) ≤ 3*L n := by
  rw [L_succ]
  constructor <;> linarith [unitL_bounds.1,unitL_bounds.2,L_ge n]

theorem L_mono : StrictMono L :=
  strictMono_nat_of_lt_succ fun n => by linarith [L_pos n,(L_grow n).1]

theorem L_ge_n (n : ℕ) : (n:ℝ)+1 ≤ L n := by
  have h : n + 1 ≤ pn n := by
    have ht : n+2 < (2:ℕ)^(n+2) := Nat.lt_two_pow_self
    unfold pn
    omega
  have hr : (n:ℝ) + 1 ≤ pn n := by exact_mod_cast h
  linarith [(L_bounds n).1]

theorem L_ge_pow (n : ℕ) : (2:ℝ)^n ≤ L n := by
  induction n with
  | zero => rw [pow_zero]; linarith [L_ge 0]
  | succ n ih => rw [pow_succ]; linarith [(L_grow n).1]

theorem L_top : Tendsto L atTop atTop :=
  tendsto_atTop_mono L_ge_pow (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem T_pos (n : ℕ) : 0 < T n := exp_pos _
theorem R_pos (n : ℕ) : 0 < R n := exp_pos _
theorem halfX_pos (n : ℕ) : 0 < halfX n := exp_pos _
theorem T_mono : StrictMono T := fun _ _ h =>
  Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (L_mono h) (by norm_num))

theorem T_sq (n : ℕ) : T n ^ 2 = halfX n := by
  rw [T,halfX,sq,← exp_add]
  congr 1
  ring

theorem R_sq (n : ℕ) : R n ^ 2 = T n := by
  rw [R,T,sq,← exp_add]
  congr 1
  ring

theorem R_succ (n : ℕ) : R (n+1) = 2*T n := by
  rw [R, L_succ, unitL, show (2*L n+4*log 2)/4 = log 2+L n/2 by ring,
    exp_add, exp_log (by norm_num), T]

theorem X_eq (n : ℕ) : (X n : ℝ) = 2*halfX n := by
  rw [X,halfX,L,unitL,show (pn n:ℝ)*(4*log 2) = (↑(4 * pn n : ℕ) : ℝ)*log 2 by
    push_cast; ring, exp_nat_mul, exp_log (by norm_num)]
  push_cast
  rfl

theorem X_log (n : ℕ) : log (X n) = L n + log 2 := by
  rw [X_eq, halfX, log_mul (by norm_num) (exp_pos _).ne', log_exp, add_comm]

theorem X_mono : StrictMono X := by
  intro m n h
  rw [← Nat.cast_lt (α := ℝ), X_eq, X_eq, halfX, halfX]
  gcongr
  exact L_mono h

theorem X_ge (n : ℕ) : 16 ≤ X n := by
  have hx := X_mono.monotone (Nat.zero_le n)
  exact le_trans (by norm_num [X,pn] : 16 ≤ X 0) hx

theorem halfX_top : Tendsto halfX atTop atTop := Real.tendsto_exp_atTop.comp L_top
theorem T_top : Tendsto T atTop atTop :=
  Real.tendsto_exp_atTop.comp (L_top.atTop_div_const (by norm_num : (0:ℝ)<2))
theorem R_top : Tendsto R atTop atTop :=
  Real.tendsto_exp_atTop.comp (L_top.atTop_div_const (by norm_num : (0:ℝ)<4))

theorem index_div_L (k : ℕ) :
    Tendsto (fun n : ℕ => (n+1:ℝ)^k / L n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).comp
    (tendsto_add_atTop_nat 1)
  have h' : Tendsto (fun n : ℕ => (n+1:ℝ)^k / (2:ℝ)^n) atTop (𝓝 0) := by
    convert h.mul_const 2 using 1
    · funext n
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp
    · simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
    (fun i => div_nonneg (by positivity) (L_pos i).le)
    (fun i => div_le_div_of_nonneg_left (by positivity) (by positivity) (L_ge_pow i))

theorem power_div_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n => L n ^ k / exp (L n/c)) atTop (𝓝 0) := by
  have h := (Real.isLittleO_pow_exp_atTop (n := k)).tendsto_div_nhds_zero.comp
    (L_top.atTop_div_const hc)
  convert h.mul_const (c^k) using 1
  · funext i
    simp only [Function.comp_apply,div_pow]
    field_simp
  · simp

theorem exp_dominates (a : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, a * L n ^ k ≤ exp (L n/c) := by
  have h := (power_div_exp k hc).const_mul a
  rw [mul_zero] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn
  rw [← mul_div_assoc, div_le_iff₀ (exp_pos _), one_mul] at hn
  exact hn

def budget (n : ℕ) := (n+1:ℝ)^3 * L n^2

theorem budget_large (n : ℕ) : L n^2 ≤ budget n :=
  le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by simp))

theorem budget_pos (n : ℕ) : 0 < budget n :=
  lt_of_lt_of_le (pow_pos (L_pos n) 2) (budget_large n)

theorem budget_div : Tendsto (fun n => budget n / L n^3) atTop (𝓝 0) := by
  convert index_div_L 3 using 1
  funext n
  have := L_pos n
  unfold budget
  field_simp

theorem budget_small : ∀ᶠ n in atTop, budget n ≤ L n^3 := by
  filter_upwards [budget_div.eventually_le_const (by norm_num : (0:ℝ)<1)] with n hn
  rwa [div_le_iff₀ (pow_pos (L_pos n) _), one_mul] at hn

theorem summable_power_div_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n => L n ^ k / exp (L n/c)) := by
  apply summable_of_isBigO_nat (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [exp_dominates 1 (k+2) hc, eventually_ge_atTop 1] with n hn hn1
  have hx : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hl := L_pos n
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
    one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [one_mul, pow_add] at hn
  exact le_trans (by gcongr; linarith [L_ge_n n]) hn

end TLSJoin
