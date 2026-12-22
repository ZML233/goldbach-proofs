import Conjectures.Goldbach.ZwsAllSpectral.LoghatPositiveFinal
import Conjectures.Goldbach.ZwsEffective.Amend17
import Conjectures.Goldbach.ZwsEffective.Amend18
import Conjectures.Goldbach.ZwsEffective.Amend19

/- Central Chen bound. Finite coverage and interval estimates.
Adapted from Zhe Wei, Higgsinos/goldbach. See ZwsEffective.lean. Apache-2.0. -/

/- LoghatSettle29 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y29 z50)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts29 : (List.range 16).all (fun j =>
    decide (bounds29Q j ≤ 344820 ∧
      178338000000*prec ≤ (344820-bounds29Q j)*lower (448+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price29 (hi : i < 16) (hl : 28+(i:ℝ)/16 ≤ log N) :
    29723 * rho N + (bounds29Q i:ℝ)/1000000 ≤ 0.34482 := by
  have hh := List.all_eq_true.mp accounts29 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=448+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(448+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 178338000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective29 (N : ℕ) (he : Even N) (hl : 28 ≤ log N) (hu : log N ≤ 29) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 28 hl (by linarith only [hu])
  have hA := Wide.gross50 he (by linarith only [hl])
  have hB := Wide.ordinary29 Wide.Allowance.good29 hn he hl hu
  have hC := reflected29Q hn hi h₁ h₂
  have hD := closing_price29 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z50).le
  have hcut : 1 ≤ z50 ∧ z50 ≤ y29 ∧ (N:ℝ) ≤ z50*y29^3 := by
    refine ⟨by linarith only [Wide.z50_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z50,y29,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.00885) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density50 N) (by linarith only [hl])
  change hTriple N z50 y29 ≤ ((bounds29Q i:ℝ)/1000000)*B .first N z50 at hC
  change hDebit N z50 y29 ≤ B .first N z50 * (0.64629 + rho N * 29296) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle30 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y30 z52)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts30 : (List.range 16).all (fun j =>
    decide (bounds30Q j ≤ 347301 ∧
      289290000000*prec ≤ (347301-bounds30Q j)*lower (464+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price30 (hi : i < 16) (hl : 29+(i:ℝ)/16 ≤ log N) :
    48215 * rho N + (bounds30Q i:ℝ)/1000000 ≤ 0.347301 := by
  have hh := List.all_eq_true.mp accounts30 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=464+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(464+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 289290000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective30 (N : ℕ) (he : Even N) (hl : 29 ≤ log N) (hu : log N ≤ 30) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 29 hl (by linarith only [hu])
  have hA := Wide.gross52 he (by linarith only [hl])
  have hB := Wide.ordinary30 Wide.Allowance.good30 hn he hl hu
  have hC := reflected30Q hn hi h₁ h₂
  have hD := closing_price30 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
  have hcut : 1 ≤ z52 ∧ z52 ≤ y30 ∧ (N:ℝ) ≤ z52*y30^3 := by
    refine ⟨by linarith only [Wide.z52_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z52,y30,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.008944) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density52 N) (by linarith only [hl])
  change hTriple N z52 y30 ≤ ((bounds30Q i:ℝ)/1000000)*B .first N z52 at hC
  change hDebit N z52 y30 ≤ B .first N z52 * (0.643605 + rho N * 47357) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle31 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y31 z52)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts31 : (List.range 32).all (fun j =>
    decide (bounds31Q j ≤ 340132 ∧
      443580000000*prec ≤ (340132-bounds31Q j)*lower (960+j) 64)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price31 (hi : i < 32) (hl : 30+(i:ℝ)/32 ≤ log N) :
    73930 * rho N + (bounds31Q i:ℝ)/1000000 ≤ 0.340132 := by
  have hh := List.all_eq_true.mp accounts31 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=960+i) (b:=64) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(960+i:ℕ):ℝ)/64)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 443580000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective31 (N : ℕ) (he : Even N) (hl : 30 ≤ log N) (hu : log N ≤ 31) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index32 30 hl (by linarith only [hu])
  have hA := Wide.gross52 he (by linarith only [hl])
  have hB := Wide.ordinary31 Wide.Allowance.good30 hn he hl hu
  have hC := reflected31Q ChenTent.lines hn hi h₁ h₂
  have hD := closing_price31 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
  have hcut : 1 ≤ z52 ∧ z52 ≤ y31 ∧ (N:ℝ) ≤ z52*y31^3 := by
    refine ⟨by linarith only [Wide.z52_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z52,y31,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.008646) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density52 N) (by linarith only [hl])
  change hTriple N z52 y31 ≤ ((bounds31Q i:ℝ)/1000000)*B .first N z52 at hC
  change hDebit N z52 y31 ≤ B .first N z52 * (0.651072 + rho N * 73072) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle32 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y32 z52)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts32 : (List.range 64).all (fun j =>
    if j < 47 then
      decide (bounds32Q j ≤ 317801 ∧
        688020000000*prec ≤ (317801-bounds32Q j)*lower (1984+j) 128)
    else
      decide (bounds32Q j ≤ 328763 ∧
        772734000000*prec ≤ (328763-bounds32Q j)*lower (1984+j) 128)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price32A (hi : i < 64) (h : i < 47) (hl : 31+(i:ℝ)/64 ≤ log N) :
    114670 * rho N + (bounds32Q i:ℝ)/1000000 ≤ 0.317801 := by
  have hh := List.all_eq_true.mp accounts32 i (List.mem_range.mpr hi)
  rw [ite_eq_left h] at hh
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=1984+i) (b:=128) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(1984+i:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 688020000000),h₁]
set_option maxHeartbeats 1200000 in
lemma closing_price32B (hi : i < 64) (h : ¬ i < 47) (hl : 31+(i:ℝ)/64 ≤ log N) :
    128789 * rho N + (bounds32Q i:ℝ)/1000000 ≤ 0.328763 := by
  have hh := List.all_eq_true.mp accounts32 i (List.mem_range.mpr hi)
  rw [ite_eq_right h] at hh
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=1984+i) (b:=128) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(1984+i:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 772734000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective32 (N : ℕ) (he : Even N) (hl : 31 ≤ log N) (hu : log N ≤ 32) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index64 31 hl (by linarith only [hu])
  have hA := Wide.gross52 he (by linarith only [hl])
  have hC := reflected32Q ChenTent.lines hn hi h₁ h₂
  have hcut : 1 ≤ z52 ∧ z52 ≤ y32 ∧ (N:ℝ) ≤ z52*y32^3 := by
    refine ⟨by linarith only [Wide.z52_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z52,y32,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  change hTriple N z52 y32 ≤ ((bounds32Q i:ℝ)/1000000)*B .first N z52 at hC
  by_cases h : i < 47
  · have hB := Wide.ordinary32A Wide.Allowance.good30 hn he hl hu
    have hD := closing_price32A hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
    apply of_net (δ:=0.008367) (by omega) (by linarith only [hl]) hcut _
      (by norm_num) (Wide.density52 N) (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
  · have hB := Wide.ordinary32B Wide.Allowance.good30 hn he hl hu
    have hD := closing_price32B hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
    apply of_net (δ:=0.008367) (by omega) (by linarith only [hl]) hcut _
      (by norm_num) (Wide.density52 N) (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle33 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y33 z52)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts33 : (List.range 64).all (fun j =>
    if j < 39 then
      decide (bounds33Q j ≤ 298686 ∧
        1012158000000*prec ≤ (298686-bounds33Q j)*lower (2048+j) 128)
    else
      decide (bounds33Q j ≤ 314775 ∧
        1202694000000*prec ≤ (314775-bounds33Q j)*lower (2048+j) 128)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price33A (hi : i < 64) (h : i < 39) (hl : 32+(i:ℝ)/64 ≤ log N) :
    168693 * rho N + (bounds33Q i:ℝ)/1000000 ≤ 0.298686 := by
  have hh := List.all_eq_true.mp accounts33 i (List.mem_range.mpr hi)
  rw [ite_eq_left h] at hh
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=2048+i) (b:=128) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(2048+i:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1012158000000),h₁]
set_option maxHeartbeats 1200000 in
lemma closing_price33B (hi : i < 64) (h : ¬ i < 39) (hl : 32+(i:ℝ)/64 ≤ log N) :
    200449 * rho N + (bounds33Q i:ℝ)/1000000 ≤ 0.314775 := by
  have hh := List.all_eq_true.mp accounts33 i (List.mem_range.mpr hi)
  rw [ite_eq_right h] at hh
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=2048+i) (b:=128) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(2048+i:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1202694000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective33 (N : ℕ) (he : Even N) (hl : 32 ≤ log N) (hu : log N ≤ 33) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index64 32 hl (by linarith only [hu])
  have hA := Wide.gross52 he (by linarith only [hl])
  have hC := reflected33Q ChenTent.lines hn hi h₁ h₂
  have hcut : 1 ≤ z52 ∧ z52 ≤ y33 ∧ (N:ℝ) ≤ z52*y33^3 := by
    refine ⟨by linarith only [Wide.z52_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z52,y33,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  change hTriple N z52 y33 ≤ ((bounds33Q i:ℝ)/1000000 + inactiveMark N {29} / 2)*B .first N z52 at hC
  by_cases h : i < 39
  · have hB := Wide.ordinary33A Wide.Allowance.good30 hn he hl hu
    have hD := closing_price33A hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
    apply Smaller.of_net (δ:=0.007910) (κ:=0.6788) (by omega) (by linarith only [hl])
      (by norm_num) (by linarith only [hu]) hcut _ (by norm_num) (Wide.density52 N)
      (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
  · have hB := Wide.ordinary33B Wide.Allowance.good30 hn he hl hu
    have hD := closing_price33B hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
    have hl₂ : 32+39/64 ≤ log N := by
      have he : (39:ℝ) ≤ i := by exact_mod_cast not_lt.mp h
      linarith only [he,h₁]
    apply Smaller.of_net (δ:=0.007800) (κ:=0.6788) (by omega) (by linarith only [hl])
      (by norm_num) (by linarith only [hu]) hcut _ (by norm_num) (Wide.density52 N)
      (by linarith only [hl₂])
    linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle34 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y34 z53)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts34 : (List.range 64).all (fun j =>
    if j < 33 then
      decide (bounds34Q j ≤ 281828 ∧
        1516572000000*prec ≤ (281828-bounds34Q j)*lower (2112+j) 128)
    else if j < 62 then
      decide (bounds34Q j ≤ 300942 ∧
        1874388000000*prec ≤ (300942-bounds34Q j)*lower (2112+j) 128)
    else
      decide (bounds34Q j ≤ 301048 ∧
        1874388000000*prec ≤ (301048-bounds34Q j)*lower (2112+j) 128)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price34A (hi : i < 64) (h : i < 33) (hl : 33+(i:ℝ)/64 ≤ log N) :
    252762 * rho N + (bounds34Q i:ℝ)/1000000 ≤ 0.281828 := by
  have hh := List.all_eq_true.mp accounts34 i (List.mem_range.mpr hi)
  rw [ite_eq_left h] at hh
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=2112+i) (b:=128) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(2112+i:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1516572000000),h₁]
set_option maxHeartbeats 1200000 in
lemma closing_price34B (hi : i < 64) (h : ¬ i < 33) (h₂ : i < 62) (hl : 33+(i:ℝ)/64 ≤ log N) :
    312398 * rho N + (bounds34Q i:ℝ)/1000000 ≤ 0.300942 := by
  have hh := List.all_eq_true.mp accounts34 i (List.mem_range.mpr hi)
  rw [ite_eq_right h,ite_eq_left h₂] at hh
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=2112+i) (b:=128) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(2112+i:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1874388000000),h₁]
set_option maxHeartbeats 1200000 in
lemma closing_price34C (hi : i < 64) (h : ¬ i < 33) (h₂ : ¬ i < 62) (hl : 33+(i:ℝ)/64 ≤ log N) :
    312398 * rho N + (bounds34Q i:ℝ)/1000000 ≤ 0.301048 := by
  have hh := List.all_eq_true.mp accounts34 i (List.mem_range.mpr hi)
  rw [ite_eq_right h,ite_eq_right h₂] at hh
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=2112+i) (b:=128) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(2112+i:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1874388000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective34 (N : ℕ) (he : Even N) (hl : 33 ≤ log N) (hu : log N ≤ 34) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index64 33 hl (by linarith only [hu])
  have hA := Wide.gross53 he (by linarith only [hl])
  have hC := reflected34Q ChenTent.lines hn hi h₁ h₂
  have hcut : 1 ≤ z53 ∧ z53 ≤ y34 ∧ (N:ℝ) ≤ z53*y34^3 := by
    refine ⟨by linarith only [Wide.z53_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z53,y34,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  change hTriple N z53 y34 ≤ ((bounds34Q i:ℝ)/1000000 + inactiveMark N {29,31} / 2)*B .first N z53 at hC
  by_cases h : i < 33
  · have hB := Wide.ordinary34A Wide.Allowance.good34 hn he hl hu
    have hD := closing_price34A hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z53).le
    apply Smaller.of_net (δ:=0.007680) (κ:=0.6793) (by omega) (by linarith only [hl])
      (by norm_num) (by linarith only [hu]) hcut _ (by norm_num) (Wide.density53 N)
      (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
  · by_cases ht : i < 62
    · have hB := Wide.ordinary34B Wide.Allowance.good34 hn he hl hu
      have hD := closing_price34B hi h ht h₁
      have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z53).le
      have hl₂ : 33+33/64 ≤ log N := by
        have he : (33:ℝ) ≤ i := by exact_mod_cast not_lt.mp h
        linarith only [he,h₁]
      apply Smaller.of_net (δ:=0.007550) (κ:=0.6793) (by omega) (by linarith only [hl])
        (by norm_num) (by linarith only [hu]) hcut _ (by norm_num) (Wide.density53 N)
        (by linarith only [hl₂])
      linarith only [hA,hB,hC,hE]
    · have hB := Wide.ordinary34B Wide.Allowance.good34 hn he hl hu
      have hD := closing_price34C hi h ht h₁
      have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z53).le
      have hl₂ : 33+62/64 ≤ log N := by
        have he : (62:ℝ) ≤ i := by exact_mod_cast not_lt.mp ht
        linarith only [he,h₁]
      apply Smaller.of_net (δ:=0.007444) (κ:=0.6793) (by omega) (by linarith only [hl])
        (by norm_num) (by linarith only [hu]) hcut _ (by norm_num) (Wide.density53 N)
        (by linarith only [hl₂])
      linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle35 -/
section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open SignedReflection.Targets
open Real Finset
open scoped Classical
variable {N q m d p n : ℕ} {z : ℝ} {E : Finset ℕ}
open SpectralChen.Resolvent.Finite
open Wide (y35 z53)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts35 : (List.range 48).all (fun j =>
    decide (bounds35Q j ≤ 281898 ∧
      2506374000000*prec ≤ (281898-bounds35Q j)*lower (2176+j) 128)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price35A (h : i < 48) (hl : 34+(i:ℝ)/64 ≤ log N) :
    417729 * rho N + (bounds35Q i:ℝ)/1000000 ≤ 0.281898 := by
  have hh := List.all_eq_true.mp accounts35 i (List.mem_range.mpr h)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=2176+i) (b:=128) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(2176+i:ℕ):ℝ)/128)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2506374000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective35 (N : ℕ) (he : Even N) (hl : 34 ≤ log N) (hu : log N ≤ 35) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index64 34 hl (by linarith only [hu])
  have hA := Wide.gross53 he (by linarith only [hl])
  have hcut : 1 ≤ z53 ∧ z53 ≤ y35 ∧ (N:ℝ) ≤ z53*y35^3 := by
    refine ⟨by linarith only [Wide.z53_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z53,y35,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  by_cases h : i < 48
  · have hC := reflected35Q ChenTent.lines hn h h₁ h₂
    change hTriple N z53 y35 ≤ ((bounds35Q i:ℝ)/1000000 + inactiveMark N {29,31,37,41} / 2)*B .first N z53 at hC
    have hB := Wide.ordinary35A Wide.Allowance.good34 hn he hl hu
    have hD := closing_price35A h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z53).le
    apply Smaller.of_net (δ:=0.007500) (κ:=0.6800) (by omega) (by linarith only [hl])
      (by norm_num) (by linarith only [hu]) hcut _ (by norm_num) (Wide.density53 N)
      (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
  · have hh : (48:ℝ) ≤ i := by exact_mod_cast not_lt.mp h
    exact effective35top N he (by linarith only [h₁,hh]) hu
end ChenLoghat
end
end

/- LoghatPositiveFinal -/
section
namespace ChenLoghat
open Real ChenMiddle
theorem side21 (N : ℕ) (he : Even N) (hl : 21 ≤ log N) (hu : log N ≤ 46) :
    (N:ℝ)/(74 * log N ^ 2) < (count N:ℝ) := by
  rcases le_total (log N) 22 with h22|h22
  · exact effective22 N he hl h22
  rcases le_total (log N) 23 with h23|h23
  · exact effective23 N he h22 h23
  rcases le_total (log N) 24 with h24|h24
  · exact effective24 N he h23 h24
  rcases le_total (log N) 25 with h25|h25
  · exact effective25 N he h24 h25
  rcases le_total (log N) 26 with h26|h26
  · exact effective26 N he h25 h26
  rcases le_total (log N) 27 with h27|h27
  · exact effective27 N he h26 h27
  rcases le_total (log N) 28 with h28|h28
  · exact effective28 N he h27 h28
  rcases le_total (log N) 29 with h29|h29
  · exact effective29 N he h28 h29
  rcases le_total (log N) 30 with h30|h30
  · exact effective30 N he h29 h30
  rcases le_total (log N) 31 with h31|h31
  · exact effective31 N he h30 h31
  rcases le_total (log N) 32 with h32|h32
  · exact effective32 N he h31 h32
  rcases le_total (log N) 33 with h33|h33
  · exact effective33 N he h32 h33
  rcases le_total (log N) 34 with h34|h34
  · exact effective34 N he h33 h34
  rcases le_total (log N) 35 with h35|h35
  · exact effective35 N he h34 h35
  exact effective46top N he (by linarith only [h35]) hu
end ChenLoghat
end
