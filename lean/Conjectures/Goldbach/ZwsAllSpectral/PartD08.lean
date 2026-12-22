import Conjectures.Goldbach.ZwsAllSpectral.PartC10
import Conjectures.Goldbach.ZwsAllSpectral.PartB11
import Conjectures.Goldbach.ZwsAllSpectral.Reflect40
import Conjectures.Goldbach.ZwsAllSpectral.PartB12
import Conjectures.Goldbach.ZwsAllSpectral.PartB01
import Conjectures.Goldbach.ZwsAllSpectral.PartB04
import Conjectures.Goldbach.ZwsAllSpectral.PartB05
import Conjectures.Goldbach.ZwsAllSpectral.Reflect41
import Conjectures.Goldbach.ZwsAllSpectral.PartB06
import Conjectures.Goldbach.ZwsAllSpectral.Reflect42
import Conjectures.Goldbach.ZwsAllSpectral.PartB13
import Conjectures.Goldbach.ZwsAllSpectral.Common01
import Conjectures.Goldbach.ZwsAllSpectral.PartB09
import Conjectures.Goldbach.ZwsAllSpectral.Reflect43
import Conjectures.Goldbach.ZwsAllSpectral.PartB14
import Conjectures.Goldbach.ZwsAllSpectral.Blend01
import Conjectures.Goldbach.ZwsAllSpectral.PartB15
import Conjectures.Goldbach.ZwsAllSpectral.Reflect44

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatSettle25 -/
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
open Wide (y25 z45)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts25 : (List.range 16).all (fun j =>
    decide (bounds25 j ≤ 381900 ∧
      28140000000*prec ≤ (381900-bounds25 j)*lower (384+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price25 (hi : i < 16) (hl : 24+(i:ℝ)/16 ≤ log N) :
    4690 * rho N + (bounds25 i:ℝ)/1000000 ≤ 0.3819 := by
  have hh := List.all_eq_true.mp accounts25 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=384+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(384+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 28140000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective25 (N : ℕ) (he : Even N) (hl : 24 ≤ log N) (hu : log N ≤ 25) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 24 hl (by linarith only [hu])
  have hA := Wide.gross45 he (by linarith only [hl])
  have hB := Wide.ordinary25 hn he hl hu
  have hC := reflected25 hn hi h₁ h₂
  have hD := closing_price25 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z45).le
  have hcut : 1 ≤ z45 ∧ z45 ≤ y25 ∧ (N:ℝ) ≤ z45*y25^3 := by
    refine ⟨by linarith only [Wide.z45_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z45,y25,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.0092) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density45 N) (by linarith only [hl])
  change hTriple N z45 y25 ≤ ((bounds25 i:ℝ)/1000000)*B .first N z45 at hC
  change hDebit N z45 y25 ≤ B .first N z45 * (0.6089 + rho N * 4613) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle26 -/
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
open Wide (y26 z45)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts26 : (List.range 16).all (fun j =>
    decide (bounds26 j ≤ 361980 ∧
      43242000000*prec ≤ (361980-bounds26 j)*lower (400+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price26 (hi : i < 16) (hl : 25+(i:ℝ)/16 ≤ log N) :
    7207 * rho N + (bounds26 i:ℝ)/1000000 ≤ 0.36198 := by
  have hh := List.all_eq_true.mp accounts26 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=400+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(400+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 43242000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective26 (N : ℕ) (he : Even N) (hl : 25 ≤ log N) (hu : log N ≤ 26) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 25 hl (by linarith only [hu])
  have hA := Wide.gross45 he (by linarith only [hl])
  have hB := Wide.ordinary26 hn he hl hu
  have hC := reflected26 hn hi h₁ h₂
  have hD := closing_price26 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z45).le
  have hcut : 1 ≤ z45 ∧ z45 ≤ y26 ∧ (N:ℝ) ≤ z45*y26^3 := by
    refine ⟨by linarith only [Wide.z45_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z45,y26,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.0088) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density45 N) (by linarith only [hl])
  change hTriple N z45 y26 ≤ ((bounds26 i:ℝ)/1000000)*B .first N z45 at hC
  change hDebit N z45 y26 ≤ B .first N z45 * (0.62922 + rho N * 7130) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle27 -/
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
open Wide (y27 z45)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts27 : (List.range 16).all (fun j =>
    decide (bounds27 j ≤ 357610 ∧
      69480000000*prec ≤ (357610-bounds27 j)*lower (416+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price27 (hi : i < 16) (hl : 26+(i:ℝ)/16 ≤ log N) :
    11580 * rho N + (bounds27 i:ℝ)/1000000 ≤ 0.35761 := by
  have hh := List.all_eq_true.mp accounts27 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=416+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(416+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 69480000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective27 (N : ℕ) (he : Even N) (hl : 26 ≤ log N) (hu : log N ≤ 27) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 26 hl (by linarith only [hu])
  have hA := Wide.gross45 he (by linarith only [hl])
  have hB := Wide.ordinary27 hn he hl hu
  have hC := reflected27 hn hi h₁ h₂
  have hD := closing_price27 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z45).le
  have hcut : 1 ≤ z45 ∧ z45 ≤ y27 ∧ (N:ℝ) ≤ z45*y27^3 := by
    refine ⟨by linarith only [Wide.z45_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z45,y27,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.00845) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density45 N) (by linarith only [hl])
  change hTriple N z45 y27 ≤ ((bounds27 i:ℝ)/1000000)*B .first N z45 at hC
  change hDebit N z45 y27 ≤ B .first N z45 * (0.63394 + rho N * 11503) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

/- LoghatSettle28 -/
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
open Wide (y28 z47)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accounts28 : (List.range 16).all (fun j =>
    decide (bounds28 j ≤ 361340 ∧
      115542000000*prec ≤ (361340-bounds28 j)*lower (432+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_price28 (hi : i < 16) (hl : 27+(i:ℝ)/16 ≤ log N) :
    19257 * rho N + (bounds28 i:ℝ)/1000000 ≤ 0.36134 := by
  have hh := List.all_eq_true.mp accounts28 i (List.mem_range.mpr hi)
  simp only [decide_eq_true_eq] at hh
  have h₁ := inverse_bound (a:=432+i) (b:=32) (by decide) hh.2
  have he : exp (-(log N/2)) ≤ exp (-((↑(432+i:ℕ):ℝ)/32)) := by
    apply exp_le_exp.mpr; push_cast; linarith only [hl]
  have hn : 0 < N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,log_zero] at hl
    linarith only [hl,Nat.cast_nonneg (α:=ℝ) i]
  rw [exp_neg,exp_half,exp_log (by positivity)] at he
  rw [Nat.cast_sub hh.1] at h₁
  norm_num only [Nat.cast_ofNat] at h₁
  rw [rho,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 115542000000),h₁]
set_option maxHeartbeats 1200000 in
theorem effective28 (N : ℕ) (he : Even N) (hl : 27 ≤ log N) (hu : log N ≤ 28) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 27 hl (by linarith only [hu])
  have hA := Wide.gross47 he (by linarith only [hl])
  have hB := Wide.ordinary28 Wide.Allowance.good28 hn he hl hu
  have hC := reflected28 hn hi h₁ h₂
  have hD := closing_price28 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z47).le
  have hcut : 1 ≤ z47 ∧ z47 ≤ y28 ∧ (N:ℝ) ≤ z47*y28^3 := by
    refine ⟨by linarith only [Wide.z47_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z47,y28,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net (δ:=0.00867) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density47 N) (by linarith only [hl])
  change hTriple N z47 y28 ≤ ((bounds28 i:ℝ)/1000000)*B .first N z47 at hC
  change hDebit N z47 y28 ≤ B .first N z47 * (0.62999 + rho N * 19065) at hB
  linarith only [hA,hB,hC,hE]
end ChenLoghat
end
end

section
noncomputable section
namespace ChenLoghat
open SpectralChen.Intervals.Rows
open SpectralChen.Intervals.Rows.Quadratic
open Real
variable {N : ℕ} {z y : ℝ}
set_option maxHeartbeats 1200000 in
theorem of_net_light {δ v : ℝ} (hn : 0 < N) (hL : 0 < log N)
    (hc : 1 ≤ z ∧ z ≤ y ∧ (N:ℝ) ≤ z*y^3)
    (hnet : δ * B .first N z ≤ hS N z 1 - hDebit N z y - hTriple N z y)
    (hd : 0 ≤ δ) (hv : v ≤ V N z)
    (hcost : 6*0.697 < 13800*log N*(δ*v)) :
    (N:ℝ)/(13800*log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have h := hnet.trans (net_count hc)
  rw [B] at h
  have hp : (0:ℝ) < N := by positivity
  rw [div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hcost hp,
    mul_le_mul_of_nonneg_right h hL.le,
    mul_le_mul_of_nonneg_right hv (mul_nonneg (mul_nonneg hp.le hL.le) hd)]
theorem of74 {N : ℕ} (hl : 0 < log N)
    (h : (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ)) :
    (N:ℝ)/(13800 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  refine lt_of_le_of_lt ?_ h
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
end ChenLoghat
end
end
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
theorem accountsLight29 : (List.range 16).all (fun j =>
    decide (bounds29 j ≤ 353620 ∧
      178338000000*prec ≤ (353620-bounds29 j)*lower (448+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_priceLight29 (hi : i < 16) (hl : 28+(i:ℝ)/16 ≤ log N) :
    29723 * rho N + (bounds29 i:ℝ)/1000000 ≤ 0.353620 := by
  have hh := List.all_eq_true.mp accountsLight29 i (List.mem_range.mpr hi)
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
theorem effectiveLight29 (N : ℕ) (he : Even N) (hl : 28 ≤ log N) (hu : log N ≤ 29) :
    (N:ℝ)/(13800 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 28 hl (by linarith only [hu])
  have hA := Wide.gross50 he (by linarith only [hl])
  have hB := Wide.ordinary29 Wide.Allowance.good29 hn he hl hu
  have hC := reflected29 hn hi h₁ h₂
  have hD := closing_priceLight29 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z50).le
  have hcut : 1 ≤ z50 ∧ z50 ≤ y29 ∧ (N:ℝ) ≤ z50*y29^3 := by
    refine ⟨by linarith only [Wide.z50_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z50,y29,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density50 N) (by linarith only [hl])
  change hTriple N z50 y29 ≤ ((bounds29 i:ℝ)/1000000)*B .first N z50 at hC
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
theorem accountsLight30 : (List.range 16).all (fun j =>
    decide (bounds30 j ≤ 356195 ∧
      289290000000*prec ≤ (356195-bounds30 j)*lower (464+j) 32)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_priceLight30 (hi : i < 16) (hl : 29+(i:ℝ)/16 ≤ log N) :
    48215 * rho N + (bounds30 i:ℝ)/1000000 ≤ 0.356195 := by
  have hh := List.all_eq_true.mp accountsLight30 i (List.mem_range.mpr hi)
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
theorem effectiveLight30 (N : ℕ) (he : Even N) (hl : 29 ≤ log N) (hu : log N ≤ 30) :
    (N:ℝ)/(13800 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index16 29 hl (by linarith only [hu])
  have hA := Wide.gross52 he (by linarith only [hl])
  have hB := Wide.ordinary30 Wide.Allowance.good30 hn he hl hu
  have hC := reflected30 hn hi h₁ h₂
  have hD := closing_priceLight30 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
  have hcut : 1 ≤ z52 ∧ z52 ≤ y30 ∧ (N:ℝ) ≤ z52*y30^3 := by
    refine ⟨by linarith only [Wide.z52_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z52,y30,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density52 N) (by linarith only [hl])
  change hTriple N z52 y30 ≤ ((bounds30 i:ℝ)/1000000)*B .first N z52 at hC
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
set_option maxHeartbeats 1200000 in
lemma index32 {x : ℝ} (x₀ : ℝ) (hl : x₀ ≤ x) (hu : x ≤ x₀ + 1) :
    ∃ i : ℕ, i < 32 ∧ x₀ + (i:ℝ)/32 ≤ x ∧ x ≤ x₀ + ((i:ℝ)+1)/32 := by
  let j := ⌊32*(x-x₀)⌋₊
  have h₁ : (j:ℝ) ≤ 32*(x-x₀) := Nat.floor_le (by linarith)
  have h₂ : 32*(x-x₀) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases h : j < 32
  · exact ⟨j,h,by linarith,by linarith⟩
  · have h₃ : (32:ℝ) ≤ j := by exact_mod_cast not_lt.mp h
    exact ⟨31,by decide,by norm_num;linarith,by norm_num;linarith⟩
open SpectralChen.Resolvent.Finite
open Wide (y31 z52)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accountsLight31 : (List.range 32).all (fun j =>
    decide (bounds31 j ≤ 348728 ∧
      443580000000*prec ≤ (348728-bounds31 j)*lower (960+j) 64)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_priceLight31 (hi : i < 32) (hl : 30+(i:ℝ)/32 ≤ log N) :
    73930 * rho N + (bounds31 i:ℝ)/1000000 ≤ 0.348728 := by
  have hh := List.all_eq_true.mp accountsLight31 i (List.mem_range.mpr hi)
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
theorem effectiveLight31 (N : ℕ) (he : Even N) (hl : 30 ≤ log N) (hu : log N ≤ 31) :
    (N:ℝ)/(13800 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index32 30 hl (by linarith only [hu])
  have hA := Wide.gross52 he (by linarith only [hl])
  have hB := Wide.ordinary31 Wide.Allowance.good30 hn he hl hu
  have hC := reflected31 ChenTent.lines hn hi h₁ h₂
  have hD := closing_priceLight31 hi h₁
  have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
  have hcut : 1 ≤ z52 ∧ z52 ≤ y31 ∧ (N:ℝ) ≤ z52*y31^3 := by
    refine ⟨by linarith only [Wide.z52_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z52,y31,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
    (by norm_num) (Wide.density52 N) (by linarith only [hl])
  change hTriple N z52 y31 ≤ ((bounds31 i:ℝ)/1000000)*B .first N z52 at hC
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
set_option maxHeartbeats 1200000 in
lemma index64 {x : ℝ} (x₀ : ℝ) (hl : x₀ ≤ x) (hu : x ≤ x₀ + 1) :
    ∃ i : ℕ, i < 64 ∧ x₀ + (i:ℝ)/64 ≤ x ∧ x ≤ x₀ + ((i:ℝ)+1)/64 := by
  let j := ⌊64*(x-x₀)⌋₊
  have h₁ : (j:ℝ) ≤ 64*(x-x₀) := Nat.floor_le (by linarith)
  have h₂ : 64*(x-x₀) < (j:ℝ)+1 := Nat.lt_floor_add_one _
  by_cases h : j < 64
  · exact ⟨j,h,by linarith,by linarith⟩
  · have h₃ : (64:ℝ) ≤ j := by exact_mod_cast not_lt.mp h
    exact ⟨63,by decide,by norm_num;linarith,by norm_num;linarith⟩
open SpectralChen.Resolvent.Finite
open Wide (y32 z52)
variable {i : ℕ}
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 65536 in
theorem accountsLight32 : (List.range 64).all (fun j =>
    if j < 47 then
      decide (bounds32 j ≤ 326118 ∧
        688020000000*prec ≤ (326118-bounds32 j)*lower (1984+j) 128)
    else
      decide (bounds32 j ≤ 337080 ∧
        772734000000*prec ≤ (337080-bounds32 j)*lower (1984+j) 128)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_priceLight32A (hi : i < 64) (h : i < 47) (hl : 31+(i:ℝ)/64 ≤ log N) :
    114670 * rho N + (bounds32 i:ℝ)/1000000 ≤ 0.326118 := by
  have hh := List.all_eq_true.mp accountsLight32 i (List.mem_range.mpr hi)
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
lemma closing_priceLight32B (hi : i < 64) (h : ¬ i < 47) (hl : 31+(i:ℝ)/64 ≤ log N) :
    128789 * rho N + (bounds32 i:ℝ)/1000000 ≤ 0.337080 := by
  have hh := List.all_eq_true.mp accountsLight32 i (List.mem_range.mpr hi)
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
theorem effectiveLight32 (N : ℕ) (he : Even N) (hl : 31 ≤ log N) (hu : log N ≤ 32) :
    (N:ℝ)/(13800 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index64 31 hl (by linarith only [hu])
  have hA := Wide.gross52 he (by linarith only [hl])
  have hC := reflected32 ChenTent.lines hn hi h₁ h₂
  have hcut : 1 ≤ z52 ∧ z52 ≤ y32 ∧ (N:ℝ) ≤ z52*y32^3 := by
    refine ⟨by linarith only [Wide.z52_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z52,y32,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  change hTriple N z52 y32 ≤ ((bounds32 i:ℝ)/1000000)*B .first N z52 at hC
  by_cases h : i < 47
  · have hB := Wide.ordinary32A Wide.Allowance.good30 hn he hl hu
    have hD := closing_priceLight32A hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
    apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
      (by norm_num) (Wide.density52 N) (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
  · have hB := Wide.ordinary32B Wide.Allowance.good30 hn he hl hu
    have hD := closing_priceLight32B hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
    apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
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
theorem accountsLight33 : (List.range 64).all (fun j =>
    if j < 39 then
      decide (bounds33 j ≤ 306546 ∧
        1012158000000*prec ≤ (306546-bounds33 j)*lower (2048+j) 128)
    else
      decide (bounds33 j ≤ 322525 ∧
        1202694000000*prec ≤ (322525-bounds33 j)*lower (2048+j) 128)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_priceLight33A (hi : i < 64) (h : i < 39) (hl : 32+(i:ℝ)/64 ≤ log N) :
    168693 * rho N + (bounds33 i:ℝ)/1000000 ≤ 0.306546 := by
  have hh := List.all_eq_true.mp accountsLight33 i (List.mem_range.mpr hi)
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
lemma closing_priceLight33B (hi : i < 64) (h : ¬ i < 39) (hl : 32+(i:ℝ)/64 ≤ log N) :
    200449 * rho N + (bounds33 i:ℝ)/1000000 ≤ 0.322525 := by
  have hh := List.all_eq_true.mp accountsLight33 i (List.mem_range.mpr hi)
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
theorem effectiveLight33 (N : ℕ) (he : Even N) (hl : 32 ≤ log N) (hu : log N ≤ 33) :
    (N:ℝ)/(13800 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index64 32 hl (by linarith only [hu])
  have hA := Wide.gross52 he (by linarith only [hl])
  have hC := reflected33 ChenTent.lines hn hi h₁ h₂
  have hcut : 1 ≤ z52 ∧ z52 ≤ y33 ∧ (N:ℝ) ≤ z52*y33^3 := by
    refine ⟨by linarith only [Wide.z52_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z52,y33,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  change hTriple N z52 y33 ≤ ((bounds33 i:ℝ)/1000000 + inactiveMark N {29} / 2)*B .first N z52 at hC
  by_cases h : i < 39
  · have hB := Wide.ordinary33A Wide.Allowance.good30 hn he hl hu
    have hD := closing_priceLight33A hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
    apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
      (by norm_num) (Wide.density52 N) (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
  · have hB := Wide.ordinary33B Wide.Allowance.good30 hn he hl hu
    have hD := closing_priceLight33B hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z52).le
    have hl₂ : 32+39/64 ≤ log N := by
      have he : (39:ℝ) ≤ i := by exact_mod_cast not_lt.mp h
      linarith only [he,h₁]
    apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
      (by norm_num) (Wide.density52 N) (by linarith only [hl])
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
theorem accountsLight34 : (List.range 64).all (fun j =>
    if j < 33 then
      decide (bounds34 j ≤ 289458 ∧
        1516572000000*prec ≤ (289458-bounds34 j)*lower (2112+j) 128)
    else if j < 62 then
      decide (bounds34 j ≤ 308442 ∧
        1874388000000*prec ≤ (308442-bounds34 j)*lower (2112+j) 128)
    else
      decide (bounds34 j ≤ 308442 ∧
        1874388000000*prec ≤ (308442-bounds34 j)*lower (2112+j) 128)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_priceLight34A (hi : i < 64) (h : i < 33) (hl : 33+(i:ℝ)/64 ≤ log N) :
    252762 * rho N + (bounds34 i:ℝ)/1000000 ≤ 0.289458 := by
  have hh := List.all_eq_true.mp accountsLight34 i (List.mem_range.mpr hi)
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
lemma closing_priceLight34B (hi : i < 64) (h : ¬ i < 33) (h₂ : i < 62) (hl : 33+(i:ℝ)/64 ≤ log N) :
    312398 * rho N + (bounds34 i:ℝ)/1000000 ≤ 0.308442 := by
  have hh := List.all_eq_true.mp accountsLight34 i (List.mem_range.mpr hi)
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
lemma closing_priceLight34C (hi : i < 64) (h : ¬ i < 33) (h₂ : ¬ i < 62) (hl : 33+(i:ℝ)/64 ≤ log N) :
    312398 * rho N + (bounds34 i:ℝ)/1000000 ≤ 0.308442 := by
  have hh := List.all_eq_true.mp accountsLight34 i (List.mem_range.mpr hi)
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
theorem effectiveLight34 (N : ℕ) (he : Even N) (hl : 33 ≤ log N) (hu : log N ≤ 34) :
    (N:ℝ)/(13800 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hL : 21 ≤ log N := by linarith only [hl]
  have hn : 4 ≤ N := le_trans (by decide) (start_size hL)
  have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨i,hi,h₁,h₂⟩ := index64 33 hl (by linarith only [hu])
  have hA := Wide.gross53 he (by linarith only [hl])
  have hC := reflected34 ChenTent.lines hn hi h₁ h₂
  have hcut : 1 ≤ z53 ∧ z53 ≤ y34 ∧ (N:ℝ) ≤ z53*y34^3 := by
    refine ⟨by linarith only [Wide.z53_range.1],exp_le_exp.mpr (by norm_num),?_⟩
    rw [z53,y34,←exp_nat_mul,←exp_add,←log_le_iff_le_exp hp]
    norm_num
    linarith only [hu]
  change hTriple N z53 y34 ≤ ((bounds34 i:ℝ)/1000000 + inactiveMark N {29,31} / 2)*B .first N z53 at hC
  by_cases h : i < 33
  · have hB := Wide.ordinary34A Wide.Allowance.good34 hn he hl hu
    have hD := closing_priceLight34A hi h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z53).le
    apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
      (by norm_num) (Wide.density53 N) (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
  · by_cases ht : i < 62
    · have hB := Wide.ordinary34B Wide.Allowance.good34 hn he hl hu
      have hD := closing_priceLight34B hi h ht h₁
      have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z53).le
      have hl₂ : 33+33/64 ≤ log N := by
        have he : (33:ℝ) ≤ i := by exact_mod_cast not_lt.mp h
        linarith only [he,h₁]
      apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
        (by norm_num) (Wide.density53 N) (by linarith only [hl])
      linarith only [hA,hB,hC,hE]
    · have hB := Wide.ordinary34B Wide.Allowance.good34 hn he hl hu
      have hD := closing_priceLight34C hi h ht h₁
      have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z53).le
      have hl₂ : 33+62/64 ≤ log N := by
        have he : (62:ℝ) ≤ i := by exact_mod_cast not_lt.mp ht
        linarith only [he,h₁]
      apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
        (by norm_num) (Wide.density53 N) (by linarith only [hl])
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
theorem accountsLight35 : (List.range 48).all (fun j =>
    decide (bounds35 j ≤ 289348 ∧
      2506374000000*prec ≤ (289348-bounds35 j)*lower (2176+j) 128)) = true := by decide +kernel
set_option maxHeartbeats 1200000 in
lemma closing_priceLight35A (h : i < 48) (hl : 34+(i:ℝ)/64 ≤ log N) :
    417729 * rho N + (bounds35 i:ℝ)/1000000 ≤ 0.289348 := by
  have hh := List.all_eq_true.mp accountsLight35 i (List.mem_range.mpr h)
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
theorem effectiveLight35 (N : ℕ) (he : Even N) (hl : 34 ≤ log N) (hu : log N ≤ 35) :
    (N:ℝ)/(13800 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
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
  · have hC := reflected35 ChenTent.lines hn h h₁ h₂
    change hTriple N z53 y35 ≤ ((bounds35 i:ℝ)/1000000 + inactiveMark N {29,31,37,41} / 2)*B .first N z53 at hC
    have hB := Wide.ordinary35A Wide.Allowance.good34 hn he hl hu
    have hD := closing_priceLight35A h h₁
    have hE := mul_le_mul_of_nonneg_right hD (B_pos hn .first z53).le
    apply of_net_light (δ:=0.000050) (by omega) (by linarith only [hl]) hcut _
      (by norm_num) (Wide.density53 N) (by linarith only [hl])
    linarith only [hA,hB,hC,hE]
  · have hh : (48:ℝ) ≤ i := by exact_mod_cast not_lt.mp h
    exact of74 (by linarith only [hl]) (effective35top N he (by linarith only [h₁,hh]) hu)
end ChenLoghat
end
end
