import Conjectures.Goldbach.RoughSignedMixturesLeastPrimeSieve.Defs

noncomputable section
open Finset Filter
open scoped Classical
namespace QMix


open Real
open SelTr (S Z)

structure Good (N : ℕ) : Prop where
  big : 4 ≤ N
  even : Even N
  one : 1 ≤ L N

variable {N p m d : ℕ} {s : ℝ}

theorem Good.pos (g : Good N) : 0 < N := by have := g.big; omega
theorem Good.logpos (g : Good N) : 0 < L N := zero_lt_one.trans_le g.one
theorem Good.A1 (g : Good N) : 1 ≤ A N :=
  le_add_of_nonneg_right (log_nonneg g.one)

theorem PP (hp : p ∈ P N) :
    3 ≤ p ∧ p < N ∧ p.Prime ∧ ¬p ∣ N ∧ p^2 ≤ N :=
  ⟨(mem_Ico.mp (mem_filter.mp hp).1).1, (mem_Ico.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩

theorem adm.le (g : Good N) (hs : adm N p s) : s ≤ 1 := by
  have hh := div_nonneg (log_natCast_nonneg p) g.logpos.le
  linarith [hs.2]

theorem rad_le (g : Good N) (hs : s ≤ 1) : rad N s ≤ N := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast g.pos
  have hn : (0:ℝ) < N := zero_lt_one.trans_le h
  have hL := g.logpos
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (Nat.floor_le (by positivity)).trans ?_
  exact (div_le_self (by positivity) (one_le_pow₀ g.one)).trans
    ((rpow_le_rpow_of_exponent_le h hs).trans_eq (rpow_one _))

theorem rad_pair (g : Good N) (hp : p ∈ P N) {t : ℝ} (hs : adm N p s) (ht : adm N p t) :
    (p:ℝ) * rad N s * rad N t ≤ Real.sqrt N / L N ^ 24 := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast g.pos
  have hn0 := zero_lt_one.trans_le hn
  have hu : 0 < (p:ℝ) := by exact_mod_cast (PP hp).2.2.1.pos
  have hl := g.logpos
  have hpw : (N:ℝ)^(log p / L N) = p := by
    rw [Real.rpow_def_of_pos hn0]
    change exp (L N * (log p / L N)) = p
    rw [mul_div_cancel₀ _ hl.ne',exp_log hu]
  have he : log p / L N + s + t ≤ 1/2 := by linarith [hs.2,ht.2]
  calc
    _ ≤ (p:ℝ) * ((N:ℝ)^s / L N^12) * ((N:ℝ)^t / L N^12) := by
      unfold rad
      gcongr <;> exact Nat.floor_le (by positivity)
    _ = (N:ℝ)^(log p / L N + s + t) / L N^24 := by
      rw [rpow_add hn0,rpow_add hn0,hpw]; ring
    _ ≤ _ := by rw [Real.sqrt_eq_rpow];gcongr

theorem rad_min (g : Good N) (s t : ℝ) : min (rad N s) (rad N t) = rad N (min s t) := by
  have ha : Monotone (rad N) := by
    intro x y h
    have hn : (1:ℝ) ≤ N := by exact_mod_cast g.pos
    unfold rad
    exact Nat.floor_mono (div_le_div_of_nonneg_right
      (rpow_le_rpow_of_exponent_le hn h) (pow_nonneg g.logpos.le _))
  exact ha.map_min.symm

theorem log_lim : Tendsto L atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

end QMix
