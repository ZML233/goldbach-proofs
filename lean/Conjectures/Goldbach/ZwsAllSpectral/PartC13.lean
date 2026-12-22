import Conjectures.Goldbach.ZwsAllSpectral.PartC12
import Conjectures.Goldbach.ZwsAllSpectral.PartC11
import Conjectures.Goldbach.ZwsAllSpectral.PartC01
import Conjectures.Goldbach.ZwsAllSpectral.PartC02
import Conjectures.Goldbach.ZwsAllSpectral.PartB16
import Conjectures.Goldbach.ZwsAllSpectral.Common01
import Conjectures.Goldbach.ZwsAllSpectral.PartC03
import Conjectures.Goldbach.ZwsAllSpectral.PartB07
import Conjectures.Goldbach.ZwsAllSpectral.PartB03
import Conjectures.Goldbach.ZwsAllSpectral.PartB17
import Conjectures.Goldbach.ZwsAllSpectral.PartC10

/- Central Chen intervals. Adapted and extended from Zhe Wei,
Higgsinos/goldbach. Apache-2.0. See ZwsAllSpectral.lean for credits. -/

/- LoghatWheel58 -/
section
noncomputable section
namespace ChenLoghat.Wide
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (log_bound)
open Allowance.MenuProof
open Second.Frames (exp_lt_integer)
variable {N : ℕ}
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def z58 := exp (58/16)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def sieve58 : List ℕ := [37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem z58_range : 37 ≤ z58 ∧ z58 < 38 := by
  have a := log_bound (a:=58) (b:=16) (x:=37) (by decide) (by decide) (by decide +kernel)
  have b := exp_lt_integer (a:=58) (b:=16) (n:=38) (by decide) (by decide +kernel)
  norm_num at a b
  constructor
  · exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<37)).mp (by linarith only [a])
  unfold z58
  norm_num
  exact b
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem frame58 : Cover z58 sieve58 :=
  from_test (cut:=38) (by norm_num; exact z58_range.1) z58_range.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem density58 (N : ℕ) : 197467803955/1000000000000 ≤ V N z58 := by
  have h := Allowance.MenuProof.density frame58 N (u:=(197467803955:ℚ)/1000000000000) (by decide +kernel)
  push_cast at h
  exact h
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem below58 (hl : 29 ≤ log N) : z58 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem gross58 (he : Even N) (hl : 29 ≤ log N) :
    B .first N z58 * (999937/1000000 - rho N * 8189) ≤ hS N z58 1 := by
  exact Allowance.MenuProof.gross (G:=999937) (R:=8189) (I:=[13, 11, 7, 5, 3]) (J:=[37, 31, 29, 23, 19, 17]) frame58 rfl
    (by unfold Allowance.MenuProof.covers Allowance.MenuProof.valid; decide +kernel) he
    (by linarith only [hl]) (below58 hl)
namespace Allowance
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem good58 : Good boxPlan58 z58 := by
  refine ⟨by decide,(by change z58 < (41:ℝ); linarith only [z58_range.2]),?_⟩
  intro i
  match i with
  | 0 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 0) (I:=[3]) (J:=[11, 7, 5]) (K:=[37, 31, 29, 23, 19, 17, 13]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 1 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 1) (I:=[3]) (J:=[13, 11, 7, 5]) (K:=[37, 31, 29, 23, 19, 17]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 2 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 2) (I:=[3]) (J:=[17, 13, 11, 7, 5]) (K:=[37, 31, 29, 23, 19]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 3 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 3) (I:=[5, 3]) (J:=[]) (K:=[37, 31, 29, 23, 19, 17, 13, 11, 7]) (k:=0)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 4 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 4) (I:=[5, 3]) (J:=[13, 11, 7]) (K:=[37, 31, 29, 23, 19, 17]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 5 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 5) (I:=[5, 3]) (J:=[17, 13, 11, 7]) (K:=[37, 31, 29, 23, 19]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 6 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 6) (I:=[5, 3]) (J:=[19, 17, 13, 11, 7]) (K:=[37, 31, 29, 23]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 7 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 7) (I:=[5, 3]) (J:=[23, 19, 17, 13, 11, 7]) (K:=[37, 31, 29]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 8 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 8) (I:=[5, 3]) (J:=[29, 23, 19, 17, 13, 11, 7]) (K:=[37, 31]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 9 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 9) (I:=[5, 3]) (J:=[31, 29, 23, 19, 17, 13, 11, 7]) (K:=[37]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 10 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 10) (I:=[5, 3]) (J:=[37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 11 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 11) (I:=[7, 5, 3]) (J:=[]) (K:=[37, 31, 29, 23, 19, 17, 13, 11]) (k:=0)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 12 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 12) (I:=[7, 5, 3]) (J:=[37, 31, 29, 23, 19, 17, 13, 11]) (K:=[]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 13 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 13) (I:=[11, 7, 5, 3]) (J:=[37, 31, 29, 23, 19, 17, 13]) (K:=[]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 14 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 14) (I:=[13, 11, 7, 5, 3]) (J:=[37, 31, 29, 23, 19, 17]) (K:=[]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | j+15 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan58.menu 15) (I:=[17, 13, 11, 7, 5, 3]) (J:=[37, 31, 29, 23, 19]) (K:=[]) (k:=2)
      frame58 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
end Allowance
end ChenLoghat.Wide
end
end

/- LoghatWheel61 -/
section
noncomputable section
namespace ChenLoghat.Wide
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (log_bound)
open Allowance.MenuProof
open Second.Frames (exp_lt_integer)
variable {N : ℕ}
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def z61 := exp (61/16)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def sieve61 : List ℕ := [43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem z61_range : 45 ≤ z61 ∧ z61 < 46 := by
  have a := log_bound (a:=61) (b:=16) (x:=45) (by decide) (by decide) (by decide +kernel)
  have b := exp_lt_integer (a:=61) (b:=16) (n:=46) (by decide) (by decide +kernel)
  norm_num at a b
  constructor
  · exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<45)).mp (by linarith only [a])
  unfold z61
  norm_num
  exact b
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem frame61 : Cover z61 sieve61 :=
  from_test (cut:=46) (by norm_num; exact z61_range.1) z61_range.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem density61 (N : ℕ) : 187947034835/1000000000000 ≤ V N z61 := by
  have h := Allowance.MenuProof.density frame61 N (u:=(187947034835:ℚ)/1000000000000) (by decide +kernel)
  push_cast at h
  exact h
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem below61 (hl : 31 ≤ log N) : z61 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem gross61 (he : Even N) (hl : 31 ≤ log N) :
    B .first N z61 * (999936/1000000 - rho N * 30004) ≤ hS N z61 1 := by
  exact Allowance.MenuProof.gross (G:=999936) (R:=30004) (I:=[17, 13, 11, 7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19]) frame61 rfl
    (by unfold Allowance.MenuProof.covers Allowance.MenuProof.valid; decide +kernel) he
    (by linarith only [hl]) (below61 hl)
namespace Allowance
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem good61 : Good boxPlan61 z61 := by
  refine ⟨by decide,(by change z61 < (47:ℝ); linarith only [z61_range.2]),?_⟩
  intro i
  match i with
  | 0 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 0) (I:=[3]) (J:=[11, 7, 5]) (K:=[43, 41, 37, 31, 29, 23, 19, 17, 13]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 1 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 1) (I:=[3]) (J:=[13, 11, 7, 5]) (K:=[43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 2 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 2) (I:=[5, 3]) (J:=[]) (K:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (k:=0)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 3 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 3) (I:=[5, 3]) (J:=[13, 11, 7]) (K:=[43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 4 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 4) (I:=[5, 3]) (J:=[17, 13, 11, 7]) (K:=[43, 41, 37, 31, 29, 23, 19]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 5 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 5) (I:=[5, 3]) (J:=[19, 17, 13, 11, 7]) (K:=[43, 41, 37, 31, 29, 23]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 6 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 6) (I:=[5, 3]) (J:=[23, 19, 17, 13, 11, 7]) (K:=[43, 41, 37, 31, 29]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 7 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 7) (I:=[5, 3]) (J:=[29, 23, 19, 17, 13, 11, 7]) (K:=[43, 41, 37, 31]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 8 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 8) (I:=[5, 3]) (J:=[31, 29, 23, 19, 17, 13, 11, 7]) (K:=[43, 41, 37]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 9 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 9) (I:=[5, 3]) (J:=[37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[43, 41]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 10 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 10) (I:=[5, 3]) (J:=[41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[43]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 11 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 11) (I:=[5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 12 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 12) (I:=[7, 5, 3]) (J:=[]) (K:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (k:=0)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 13 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 13) (I:=[7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 14 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 14) (I:=[11, 7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 15 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 15) (I:=[13, 11, 7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17]) (K:=[]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 16 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 16) (I:=[17, 13, 11, 7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19]) (K:=[]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | j+17 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan61.menu 17) (I:=[19, 17, 13, 11, 7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23]) (K:=[]) (k:=2)
      frame61 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
end Allowance
end ChenLoghat.Wide
end
end

/- LoghatWheel64 -/
section
noncomputable section
namespace ChenLoghat.Wide
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (log_bound)
open Allowance.MenuProof
open Second.Frames (exp_lt_integer)
variable {N : ℕ}
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def z64 := exp (64/16)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def sieve64 : List ℕ := [53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem z64_range : 54 ≤ z64 ∧ z64 < 55 := by
  have a := log_bound (a:=64) (b:=16) (x:=54) (by decide) (by decide) (by decide +kernel)
  have b := exp_lt_integer (a:=64) (b:=16) (n:=55) (by decide) (by decide +kernel)
  norm_num at a b
  constructor
  · exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<54)).mp (by linarith only [a])
  unfold z64
  norm_num
  exact b
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem frame64 : Cover z64 sieve64 :=
  from_test (cut:=55) (by norm_num; exact z64_range.1) z64_range.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem density64 (N : ℕ) : 180325436851/1000000000000 ≤ V N z64 := by
  have h := Allowance.MenuProof.density frame64 N (u:=(180325436851:ℚ)/1000000000000) (by decide +kernel)
  push_cast at h
  exact h
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem below64 (hl : 32 ≤ log N) : z64 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem gross64 (he : Even N) (hl : 32 ≤ log N) :
    B .first N z64 * (999941/1000000 - rho N * 101365) ≤ hS N z64 1 := by
  exact Allowance.MenuProof.gross (G:=999941) (R:=101365) (I:=[19, 17, 13, 11, 7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23]) frame64 rfl
    (by unfold Allowance.MenuProof.covers Allowance.MenuProof.valid; decide +kernel) he
    (by linarith only [hl]) (below64 hl)
namespace Allowance
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem good64 : Good boxPlan64 z64 := by
  refine ⟨by decide,(by change z64 < (59:ℝ); linarith only [z64_range.2]),?_⟩
  intro i
  match i with
  | 0 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 0) (I:=[3]) (J:=[11, 7, 5]) (K:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 1 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 1) (I:=[3]) (J:=[13, 11, 7, 5]) (K:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 2 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 2) (I:=[5, 3]) (J:=[13, 11, 7]) (K:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 3 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 3) (I:=[5, 3]) (J:=[17, 13, 11, 7]) (K:=[53, 47, 43, 41, 37, 31, 29, 23, 19]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 4 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 4) (I:=[5, 3]) (J:=[19, 17, 13, 11, 7]) (K:=[53, 47, 43, 41, 37, 31, 29, 23]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 5 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 5) (I:=[5, 3]) (J:=[23, 19, 17, 13, 11, 7]) (K:=[53, 47, 43, 41, 37, 31, 29]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 6 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 6) (I:=[5, 3]) (J:=[29, 23, 19, 17, 13, 11, 7]) (K:=[53, 47, 43, 41, 37, 31]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 7 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 7) (I:=[5, 3]) (J:=[31, 29, 23, 19, 17, 13, 11, 7]) (K:=[53, 47, 43, 41, 37]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 8 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 8) (I:=[5, 3]) (J:=[37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[53, 47, 43, 41]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 9 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 9) (I:=[5, 3]) (J:=[41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[53, 47, 43]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 10 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 10) (I:=[5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[53, 47]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 11 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 11) (I:=[5, 3]) (J:=[47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[53]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 12 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 12) (I:=[7, 5, 3]) (J:=[]) (K:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (k:=0)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 13 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 13) (I:=[7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[53, 47]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 14 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 14) (I:=[7, 5, 3]) (J:=[47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[53]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 15 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 15) (I:=[7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 16 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 16) (I:=[11, 7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 17 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 17) (I:=[13, 11, 7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (K:=[]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 18 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 18) (I:=[17, 13, 11, 7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23, 19]) (K:=[]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | j+19 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan64.menu 19) (I:=[19, 17, 13, 11, 7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23]) (K:=[]) (k:=2)
      frame64 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
end Allowance
end ChenLoghat.Wide
end
end

/- LoghatWheel67 -/
section
noncomputable section
namespace ChenLoghat.Wide
open Real Finset SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent.Finite (log_bound)
open Allowance.MenuProof
open Second.Frames (exp_lt_integer)
variable {N : ℕ}
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def z67 := exp (67/16)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
def sieve67 : List ℕ := [61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3]
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem z67_range : 65 ≤ z67 ∧ z67 < 66 := by
  have a := log_bound (a:=67) (b:=16) (x:=65) (by decide) (by decide) (by decide +kernel)
  have b := exp_lt_integer (a:=67) (b:=16) (n:=66) (by decide) (by decide +kernel)
  norm_num at a b
  constructor
  · exact (log_le_iff_le_exp (by norm_num : (0:ℝ)<65)).mp (by linarith only [a])
  unfold z67
  norm_num
  exact b
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem frame67 : Cover z67 sieve67 :=
  from_test (cut:=66) (by norm_num; exact z67_range.1) z67_range.2
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem density67 (N : ℕ) : 174262771301/1000000000000 ≤ V N z67 := by
  have h := Allowance.MenuProof.density frame67 N (u:=(174262771301:ℚ)/1000000000000) (by decide +kernel)
  push_cast at h
  exact h
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem below67 (hl : 34 ≤ log N) : z67 ≤ exp (log N/8) :=
  exp_le_exp.mpr (by linarith only [hl])
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem gross67 (he : Even N) (hl : 34 ≤ log N) :
    B .first N z67 * (999874/1000000 - rho N * 208000) ≤ hS N z67 1 := by
  exact Allowance.MenuProof.gross (G:=999874) (R:=208000) (I:=[19, 17, 13, 11, 7, 5, 3]) (J:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23]) frame67 rfl
    (by unfold Allowance.MenuProof.covers Allowance.MenuProof.valid; decide +kernel) he
    (by linarith only [hl]) (below67 hl)
namespace Allowance
set_option maxHeartbeats 55000000 in
set_option maxRecDepth 65536 in
theorem good67 : Good boxPlan67 z67 := by
  refine ⟨by decide,(by change z67 < (67:ℝ); linarith only [z67_range.2]),?_⟩
  intro i
  match i with
  | 0 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 0) (I:=[3]) (J:=[11, 7, 5]) (K:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 1 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 1) (I:=[3]) (J:=[13, 11, 7, 5]) (K:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 2 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 2) (I:=[5, 3]) (J:=[13, 11, 7]) (K:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 3 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 3) (I:=[5, 3]) (J:=[17, 13, 11, 7]) (K:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 4 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 4) (I:=[5, 3]) (J:=[19, 17, 13, 11, 7]) (K:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 5 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 5) (I:=[5, 3]) (J:=[23, 19, 17, 13, 11, 7]) (K:=[61, 59, 53, 47, 43, 41, 37, 31, 29]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 6 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 6) (I:=[5, 3]) (J:=[29, 23, 19, 17, 13, 11, 7]) (K:=[61, 59, 53, 47, 43, 41, 37, 31]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 7 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 7) (I:=[5, 3]) (J:=[31, 29, 23, 19, 17, 13, 11, 7]) (K:=[61, 59, 53, 47, 43, 41, 37]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 8 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 8) (I:=[5, 3]) (J:=[37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[61, 59, 53, 47, 43, 41]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 9 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 9) (I:=[5, 3]) (J:=[41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[61, 59, 53, 47, 43]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 10 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 10) (I:=[5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[61, 59, 53, 47]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 11 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 11) (I:=[5, 3]) (J:=[47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7]) (K:=[61, 59, 53]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 12 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 12) (I:=[7, 5, 3]) (J:=[]) (K:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (k:=0)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 13 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 13) (I:=[7, 5, 3]) (J:=[43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[61, 59, 53, 47]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 14 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 14) (I:=[7, 5, 3]) (J:=[47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[61, 59, 53]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 15 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 15) (I:=[7, 5, 3]) (J:=[53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[61, 59]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 16 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 16) (I:=[7, 5, 3]) (J:=[59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[61]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 17 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 17) (I:=[7, 5, 3]) (J:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11]) (K:=[]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 18 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 18) (I:=[11, 7, 5, 3]) (J:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13]) (K:=[]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 19 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 19) (I:=[13, 11, 7, 5, 3]) (J:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17]) (K:=[]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | 20 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 20) (I:=[17, 13, 11, 7, 5, 3]) (J:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19]) (K:=[]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
  | j+21 =>
    intro N q m hL hz hp hq hzq ha he
    exact MenuProof.line (t:=boxPlan67.menu 21) (I:=[19, 17, 13, 11, 7, 5, 3]) (J:=[61, 59, 53, 47, 43, 41, 37, 31, 29, 23]) (K:=[]) (k:=2)
      frame67 (by unfold MenuProof.accepts MenuProof.valid; decide +kernel) (by decide) rfl hL hz hp hq hzq ha he
end Allowance
end ChenLoghat.Wide
end
end

/- LoghatWingFor38b -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch.For38b
open Rates38
open Real ChenLoghat.Blend SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
local instance panel : Panel 139 :=
  ⟨Beam.sheet38b, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def roof : ℕ := 0x126758b349aadce0000000122f886d67be721000000011f798a2e2d67af000000011bf8883a0cdde2000000011875845a3690e90000000114f0971a5dea8a000000011169ac5dfdd4a4000000010de0dc8ab3e38f000000010a562320792d880000000106c97cb47ea64d00000001033aed3e9d572600000000ffaa724e66a01300000000fc1828b19eccfb00000000f884062d28b03b00000000f4ee1e779d1e8a00000000f1567858d1801c00000000edbd1125a2c93500000000ea21f65e408a1b00000000e6852f7c5cb37e00000000e2e6c6cdd8d98b00000000df46d425d6e56300000000dba563174ed87d00000000d80287af3e0fa400000000d45e6a9a3d63b600000000d0b9269537c7bd00000000cd12aff064784500000000c96b24aeded3fd00000000c5c2c07009aa2200000000c219911fa91d2200000000be6fc98ef9ee8600000000bac58f6a7c993800000000b71af9b1e504b300000000b37037a4051b7300000000afc57ec6a4771800000000ac1af1fc28210e00000000a870c9a6ac714200000000a4c741d330eab600000000a11e8dae967554000000009d76f2dac16d770000000099d0b3b71bd03d00000000962c1752da670d0000000092897382d47bd6000000008ee91f501f3518000000008b4b6bc587023e0000000087b0b1b424eaa400000000841963ade439b8000000008085d51f48d5da000000007cf66e2a6004eb00000000796ba272a460380000000075e5f8eabcdeba000000007265e61b79ece7000000006eebe11767c807000000006b78888dc6542700000000680c59f7d510ff0000000064a7e0486e097900000000614ba0eb4bc1c9000000005df82ba195fe0b000000005aae0af7b3b6d500000000576dcd7d9ca89500000000543809bacb13a600000000510d59efdd609b000000004dee455dcd7943000000004adb632b0889130000000047d53d7e957a740000000044dc47722b6b180000000041f10a0bb11956000000003f13fd488103be000000003c4585e72a593f00000000398621030213e90000000036d6500c65acca00000000343667a730e3980000000031a6d8832ac472000000002f27f59d913fef000000002cba1a7ef61d91000000002a5da87cc1947b000000002812e11f7fa33d0000000025d9fe79b0b9a60000000023b34a584113f200000000219ef119671a14000000001f9d15c2470bd5000000001dade409b9668c000000001bd1662c602891000000001a07a8b3ff838d000000001850b209ad0b080000000016ac765a128c7400000000151ae114c78b0000000000139bcacb7edb0e00000000122f0de2bc139c0000000010d46587123703000000000f8b8e2f7b9a69000000000e5438853cd32b000000000d2e0c2333af68000000000c18a55cf1f455000000000b139a3c3b24e3000000000a1e75e687d0c3000000000938bcb02a5742000000000861edd9809bef00000000079986256e50ec0000000006def50d060727000000000631ab129761e300000000059116f2b907970000000004fca991690393000000000473d08eb9063d0000000003f5faea717a510000000003829c4757aa8d0000000003192cc2857f030000000002b92071ee68a7000000000261f001c4ebdf0000000002131aa8166a1f0000000001cc19f122029b00000000018c6d35f6017f0000000001539592a502f100000000012115bc993a650000000000f474ff578cdf0000000000cd3ccc05644a0000000000aafbff27a00300000000008d43612fd0ed000000000073a7cb6dec7b00000000005dc11d106b4700000000004b2e9d96ca2700000000003b92b9f9088600000000002e96b14d35f3000000000023e80b6831b800000000001b39cf9b251800000000001444bda8416900000000000ec750e969c100000000000a85df07bcaf0000000000074ab466b868000000000004e5340590bc0000000000032aa13e6cfb000000000001f59692c15600000000000125f7ae226b000000000000a0df4ea95600000000000050a05363e900000000000023d35b4dbf0000000000000d4c994d0300000000000003ad3ba07a00000000000000901a03cf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def toll (i : ℕ) := lane32 0x57b7fd0055bb880053c4c40051d3b8004fe868004e02db004c2316004a491e004874f80046a6ac0044de3d00431bb100415f0e003fa859003df798003c4cd0003aa8060039093e003770800035ddcf003451300032caaa00314a3f002fcff6002e5bd2002cedd8002b860d002a24730028c90f002773e5002624f80024dc4b i
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem paid : ∀ i : Fin 32, billed roof (2401+i.val) (toll i.val) := by
  unfold billed
  decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers Rates38.fee roof t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers Rates38.fee roof (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers Rates38.fee roof (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem accepted : Sieve Rates38.fee (139+18) roof :=
  combine (by decide +kernel) (by decide +kernel) auditA auditB auditC
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem high_cell {c : Cell} {Z v : ℝ} {d N : ℕ} (hn : 28 ≤ N) (hlo : 64*log N ≤ d)
    (hhi : (d:ℝ) ≤ 64*log N+1) (hd₀ : 2401 ≤ d) (hd : d ≤ 2432) (hz : Z ≤ 53/16)
    (hy : c.Y = 842/64) (ht : c.h = 40/64) (hb : c.b ≤ 38) :
    moment c N (wing N Z (672/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
      ((toll (d-2401):ℝ)/1000000000) * B .first N (exp Z) := by
  have hpf : Profile c := by
    constructor
    · constructor
      · change c.Y = ((802+40:ℕ):ℝ)/64
        norm_num [hy]
      · change c.h = ((40:ℕ):ℝ)/64
        norm_num [ht]
    change c.b ≤ ((38:ℕ):ℝ)
    simpa using hb
  have hm := paid ⟨d-2401, by omega⟩
  dsimp only at hm
  rw [Nat.add_sub_of_le hd₀] at hm
  have gg : Control c d Rates38.fee Rates38.coeff roof := ⟨hd,hpf,accepted,Rates38.verified⟩
  exact pay gg ⟨by linarith,hlo,by omega⟩ hhi hz hm
end SignedReflection.Reciprocal.Micro.Joint.Stretch.For38b
end
end

/- LoghatWingFor38a -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Stretch.For38a
open Rates38
open Real ChenLoghat.Blend SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
local instance panel : Panel 133 :=
  ⟨Beam.sheet38a, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide +kernel⟩
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def roof : ℕ := 0x119d4cced4e5e4f000000011630fe6731ba3400000001128b191944ac63000000010ee32aee3b0dc6000000010b3937295addc700000001078d417ef9af450000000103df56fcfc28df00000001002f8b8237dead00000000fc7ddee64974a300000000f8ca6881fd0b3800000000f515240dfa5a0300000000f15e164f6a0eb000000000eda559b09f2fb700000000e9eb02db3afe7900000000e62f1f7b5d4d9300000000e271a728b7f47300000000deb2b581d4624900000000daf2683a7d756c00000000d730c74416b0d700000000d36df978ddcaf100000000cfaa18d5180aef00000000cbe547cfa0ab6800000000c81fbc55f3de6300000000c459735d91087800000000c092a4fa6f7efe00000000bccb7e5d7ac8c600000000b904279f0b40ac00000000b53caa24335c5700000000b17547952f165b00000000adae2eb9c59fa000000000a9e7b5570b849a00000000a622183459196100000000a25d867cc50530000000009e9a678c4aca31000000009ad90149df2d5a000000009719873e4f01f800000000935c6f8bb84590000000008fa20deeaaa2ff000000008beab01c8d6118000000008836d815f2f957000000008486e2c004de100000000080db54bfcb7fbb000000007d34af997026b000000000799349e79220fc0000000075f7b400e50c1e0000000072627e1f0b6fa5000000006ed42192edf1c6000000006b4d201ab7ce780000000067ce10ce5c5c030000000064577985be87eb0000000060e9ef0646bb68000000005d86090d9c4b72000000005a2c536f03187c0000000056dd6d6219efd1000000005399eb5f37c69c00000000506250b9c6ff23000000004d37281ea740f5000000004a18ff088ee329000000004708608307e7bd000000004405d1af9e5d4a000000004111d76d381f77000000003e2ceb0961ce8d000000003b578362131fe10000000038921392ef53270000000035dd0bf6109ebb000000003338e0fe4528fa0000000030a5e8fd4bb194000000002e2477e2dfb154000000002bb502e80bfc15000000002957ca89c72c4e00000000270d10c528c0f70000000024d5150e2136310000000022b01507548b0b00000000209e3b3bc1dbe1000000001e9fa20395c1b5000000001cb4603a920a8b000000001adc7a97ea5c62000000001917edda64574b000000001766b03c68dadd0000000015c89e58abf79200000000143da3f6b3edd80000000012c57fd74423df00000000115ff277c99e5e00000000100cbad020c5ae000000000ecb7bd7d65a89000000000d9bdcc4678f85000000000c7d7e2ae75853000000000b6ff85a1360d6000000000a72d6a2a3f22d000000000985988d0714250000000008a7b9e941e3630000000007d8b1a921ab82000000000717e99e3cc602000000000664d043ad00930000000005bed75db7c91d000000000525708931e63600000000049800e56da071000000000415f6493cee9600000000039ec12446af26000000000331cf3b7aa3b90000000002ce97c65c47bf0000000002748f6ed869c80000000002232f1112f9040000000001d9ec9842df06000000000198434150572d00000000015db218ed70f4000000000129b0d77c088e0000000000fbc33a673eb30000000000d36df9b72c8e0000000000b03ace85bf42000000000091b1a0e7b1ee000000000077621dc6c4c6000000000060e0f41a778e00000000004dc8dfd7cf2e00000000003db91737f08800000000003057341ff8490000000000254f7e56b9f400000000001c54ad9abc150000000000151fa25fd4ff00000000000f6ddc5406df00000000000b012c0d8d47000000000007a395fa9f3d00000000000522e2fbfbe5000000000003532cc3185b0000000000020e1d3914f0000000000001336708ec5e000000000000a789a0c6ba000000000000538d7db25d00000000000024ffa410120000000000000dc582f1b200000000000003dec54a2a000000000000009e58ad7d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
def toll (i : ℕ) := lane32 0x4e813f004c98b2004ab6230048d9990047031b004532ac004368540041a418003fe5fd003e2e09003c7c42003ad0ac00392b4d00378c2b0035f34a003460b00032d46100314e63002fceb9002e556a002ce278002b75e8002a0fbf0028afff002756ad002603cb0024b75d00237165002231e50020f8e1001fc658001e9a4d i
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem paid : ∀ i : Fin 32, billed roof (2369+i.val) (toll i.val) := by
  unfold billed
  decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditA : ∀ t : Fin 35, covers Rates38.fee roof t.val = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditB : ∀ t : Fin 35, covers Rates38.fee roof (t.val+35) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem auditC : ∀ t : Fin 35, covers Rates38.fee roof (t.val+70) = true := by decide +kernel
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem accepted : Sieve Rates38.fee (133+18) roof :=
  combine (by decide +kernel) (by decide +kernel) auditA auditB auditC
set_option maxHeartbeats 300000000 in
set_option maxRecDepth 65536 in
theorem high_cell {c : Cell} {Z v : ℝ} {d N : ℕ} (hn : 28 ≤ N) (hlo : 64*log N ≤ d)
    (hhi : (d:ℝ) ≤ 64*log N+1) (hd₀ : 2369 ≤ d) (hd : d ≤ 2400) (hz : Z ≤ 53/16)
    (hy : c.Y = 829/64) (ht : c.h = 40/64) (hb : c.b ≤ 38) :
    moment c N (wing N Z (672/64) v) (SignedReflection.Reciprocal.Micro.test N) ≤
      ((toll (d-2369):ℝ)/1000000000) * B .first N (exp Z) := by
  have hpf : Profile c := by
    constructor
    · constructor
      · change c.Y = ((789+40:ℕ):ℝ)/64
        norm_num [hy]
      · change c.h = ((40:ℕ):ℝ)/64
        norm_num [ht]
    change c.b ≤ ((38:ℕ):ℝ)
    simpa using hb
  have hm := paid ⟨d-2369, by omega⟩
  dsimp only at hm
  rw [Nat.add_sub_of_le hd₀] at hm
  have gg : Control c d Rates38.fee Rates38.coeff roof := ⟨hd,hpf,accepted,Rates38.verified⟩
  exact pay gg ⟨by linarith,hlo,by omega⟩ hhi hz hm
end SignedReflection.Reciprocal.Micro.Joint.Stretch.For38a
end
end

/- LoghatBoundsClose38b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open SignedReflection.Reciprocal.Micro.Joint.Stretch
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case38b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun d => For38b.toll (d-2401),1529842,26079172930⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 37 ≤ log N ∧ log N ≤ 38 :=
  x.logs (by change (37:ℝ)*64+1 ≤ 2401; norm_num)
    (by change (2432:ℝ) ≤ 38*64; norm_num)
set_option maxHeartbeats 2250000 in
lemma base : x.pane.Y = 842/64 ∧ x.pane.h = 40/64 := by
  change panel.y = _ ∧ panel.h = _
  norm_num [Band.y,Band.h,panel,sheet38b]
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z53 (ramp x.pane) + B .first N z53 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z53 * (7321902707/10000000000 + rho N * (15288203055340261/10000000000)) := by
  have hl := logs x
  have ht := (base x).2
  have hy := (base x).1
  have h₃ := ChenLoghat.Rough.price1021_38 (z:=z53) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z53_range.2
  exact x.ordinary (aq:=14530686029) (dq:=30361304001144809) exact_panel Allowance.good34
    (below53 (by linarith only [hl.1])) Ticks.Rates38b.ledger_ok Ticks.Rates38b.squares
    (by decide +kernel) hy ht (by decide +kernel) (by decide +kernel) h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z53 (ramp x.pane) ≤ B .first N z53 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  have hb : x.pane.b ≤ 38 := by
    change (d:ℝ)/64 ≤ 38
    have ht : (d:ℝ) ≤ 2432 := x.ceiling
    linarith only [ht]
  apply x.charged complete ChenTent.lines checked (t:=100)
    (by change (672:ℝ)/64 ≤ 100; norm_num)
    (by change (2432:ℝ)/64 - _ - 2*((802:ℝ)/64) ≤ _; norm_num)
  exact For38b.high_cell (c:=x.pane) (Z:=53/16) (v:=100) (le_trans (by decide) x.size)
    x.hi x.lo x.start x.stop le_rfl (base x).1 (base x).2 hb
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross53 he (by linarith only [hl.1])
  refine x.combined (κ:=6812/10000) (δ:=7000/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density53 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (1529842:ℝ)
    norm_num
  · change (26079172930:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · linarith only [hl.2]
  linarith only [hl.1]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2401:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2432) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case38b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose38a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open SignedReflection.Reciprocal.Micro.Joint.Stretch
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case38a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun d => For38a.toll (d-2369),1245518,26715533560⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 37 ≤ log N ∧ log N ≤ 38 :=
  x.logs (by change (37:ℝ)*64+1 ≤ 2369; norm_num)
    (by change (2400:ℝ) ≤ 38*64; norm_num)
set_option maxHeartbeats 2250000 in
lemma base : x.pane.Y = 829/64 ∧ x.pane.h = 40/64 := by
  change panel.y = _ ∧ panel.h = _
  norm_num [Band.y,Band.h,panel,sheet38a]
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z53 (ramp x.pane) + B .first N z53 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z53 * (7258266644/10000000000 + rho N * (12444969300834028/10000000000)) := by
  have hl := logs x
  have ht := (base x).2
  have hy := (base x).1
  have h₃ := ChenLoghat.Rough.price1021_38 (z:=z53) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z53_range.2
  exact x.ordinary (aq:=14402319979) (dq:=24700113804659124) exact_panel Allowance.good34
    (below53 (by linarith only [hl.1])) Ticks.Rates38a.ledger_ok Ticks.Rates38a.squares
    (by decide +kernel) hy ht (by decide +kernel) (by decide +kernel) h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z53 (ramp x.pane) ≤ B .first N z53 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  have hb : x.pane.b ≤ 38 := by
    change (d:ℝ)/64 ≤ 38
    have ht : (d:ℝ) ≤ 2400 := x.ceiling
    linarith only [ht]
  apply x.charged complete ChenTent.lines checked (t:=100)
    (by change (672:ℝ)/64 ≤ 100; norm_num)
    (by change (2400:ℝ)/64 - _ - 2*((789:ℝ)/64) ≤ _; norm_num)
  exact For38a.high_cell (c:=x.pane) (Z:=53/16) (v:=100) (le_trans (by decide) x.size)
    x.hi x.lo x.start x.stop le_rfl (base x).1 (base x).2 hb
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross53 he (by linarith only [hl.1])
  refine x.combined (κ:=6812/10000) (δ:=7000/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density53 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (1245518:ℝ)
    norm_num
  · change (26715533560:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · linarith only [hl.2]
  linarith only [hl.1]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2369:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2400) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case38a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose37a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open SignedReflection.Reciprocal.Micro.Joint.Stretch
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case37a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun d => For37a.toll (d-2305),812652,27597430280⟩
set_option maxHeartbeats 32000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 36 ≤ log N ∧ log N ≤ 37 :=
  x.logs (by change (36:ℝ)*64+1 ≤ 2305; norm_num)
    (by change (2336:ℝ) ≤ 37*64; norm_num)
set_option maxHeartbeats 2250000 in
lemma base : x.pane.Y = 806/64 ∧ x.pane.h = 42/64 := by
  change panel.y = _ ∧ panel.h = _
  norm_num [Band.y,Band.h,panel,sheet37a]
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z53 (ramp x.pane) + B .first N z53 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z53 * (7169076972/10000000000 + rho N * (8116309264512230/10000000000)) := by
  have hl := logs x
  have ht := (base x).2
  have hy := (base x).1
  have h₃ := ChenLoghat.Rough.price1021_37 (z:=z53) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z53_range.2
  exact x.ordinary (aq:=14221670885) (dq:=16087577762787380) exact_panel Allowance.good34
    (below53 (by linarith only [hl.1])) Ticks.Rates37a.ledger_ok Ticks.Rates37a.squares
    (by decide +kernel) hy ht (by decide +kernel) (by decide +kernel) h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z53 (ramp x.pane) ≤ B .first N z53 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  have hb : x.pane.b ≤ 37 := by
    change (d:ℝ)/64 ≤ 37
    have ht : (d:ℝ) ≤ 2336 := x.ceiling
    linarith only [ht]
  apply x.charged complete ChenTent.lines checked (t:=100)
    (by change (632:ℝ)/64 ≤ 100; norm_num)
    (by change (2336:ℝ)/64 - _ - 2*((764:ℝ)/64) ≤ _; norm_num)
  exact For37a.high_cell (c:=x.pane) (Z:=53/16) (v:=100) (le_trans (by decide) x.size)
    x.hi x.lo x.start x.stop le_rfl (base x).1 (base x).2 hb
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross53 he (by linarith only [hl.1])
  refine x.combined (κ:=6808/10000) (δ:=7100/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density53 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (812652:ℝ)
    norm_num
  · change (27597430280:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · linarith only [hl.2]
  linarith only [hl.1]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2305:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2336) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case37a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsSq58 -/
section
namespace ChenLoghat.Wide.Allowance
open SquareList
private def log58 : ℕ := 0x548d92a3d8f51bb0a892bd4367ea0e9550282a7ed953e9e29de274ea24a7296d387669b64d4d2b2a65eed321b696e034b37aa58da52b89a9432749df2a4e105261e2917174822da4024d1f2028f53347106a378c518dae8b31d44b88a23bdd0fd3e87663434faa164e50a1928440d41b9aa097ad020127fe4d3f3ec9f569cf8fbe7be9d3d13f9e770cf1ef27810d3bbad9dc9f4eb3da73bed39b6e9cb2cce3aaa70dcf3844d9be37cdd1f66ce2335ee69ae14cd4f826970533d5a99a5e4c693662e9f3051a97debcbd66a5d1f32e29596ad2cb074a576352b7b895874ca8c765313529184943624a0c9a4e19f26d1792d1c492b26485e92330c91373c87ad242479205918fa2cc79cba3bc8f1d9c98e178c6d3a23264b189398c21bc5e86a2ab4713a8289a7bc4a71223151112df8809fc3bce21b9870bd0085b3ec28a8212a3308e3f8402dc1549204ecb01f81807bdc01d5dfbaa8fd4a67dd01be79bdf16fef6e327a7e03d1559e1e1ef03bd770603b2219cda8ce511e72153389389c2b22df5ff6d96035f0e5aab44d17ec6811c3353ad9173ec719460ee5aeffb96f4e2b553b
private def sqMenu39a : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb0000000000000000000000010410410410411041041451451461861871c71c820928a
private def sqMenu39b : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2c00000000000000000000000010410410410411041041051451451861861c71c720824928a
private def sqMenu39c : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb0000000000000000000000000410410410410441041041451451861861871c71c720824928a
private def sqMenu39d : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2c00000000000000000000000010410410410411041041451451461861861871c71c820924a28a
private def sqMenu39e : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2c00000000000000000000000000410410410410411041041451451451861861861c71c720824924a28a
private def sqMenu40a : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2c00000000000000000000000000010410410410410411041041051451451461861861871c71c820924928a28a
private def sqMenu40b : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb0000000000000000000000000000000410410410410411041041041451451451461861861c71c71c820824924a28a30c
private def sqMenu40c : ℕ := 0x30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c32cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb0000000000000000000000000000010410410410410410410441041041451451451461861861c71c71c720820924928a28c30c
private def sqMenu41a : ℕ := 0x30c30c30c30c30c30c30c30c30c30c32cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb0000000000000000000000000000000000410410410410410410441041041041451451451451861861861871c71c71c820924928a28a28c30c
private def sqMenu41b : ℕ := 0x30c30c30cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2c00000000000000000000000000000000000000410410410410410410411041041041051451451451451861861861861c71c71c820820924928a28a28c30c30c
private def sqMenu42a : ℕ := 0xb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb0000000000000000000000000000000000000000010410410410410410410410441041041041451451451451451861861861861c71c71c71c720924924928a28a28a30c30c30c
private def sqMenu42b : ℕ := 0xb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2c00000000000000000000000000000000000000000000000410410410410410410410410411041041041041451451451451451461861861861861c71c71c71c720820824924928a28a28c30c30c30c30c
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
private theorem funds58 :
    know boxPlan58.first (roster 41 1021) log58 = true ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu39a = (64510544,252683676962842) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu39b = (63976916,269585579457213) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu39c = (63665650,280311320890214) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu39d = (63175213,298973284937985) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu39e = (62658059,321053495485583) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu40a = (62152301,345979507644195) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu40b = (61172109,402199924012350) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu40c = (60543385,444657672675121) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu41a = (59940225,494127740347169) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu41b = (59084150,582570786587911) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu42a = (58488994,661017188327358) ∧
    SquareList.paid boxPlan58 41 1021 log58 sqMenu42b = (57884457,764385093981122) := by decide +kernel
theorem squares39a : FarSpan boxPlan58 true 41 1021 64510544 252683676962842 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu39a) (by decide) (by decide) funds58.1 funds58.2.1
theorem squares39b : FarSpan boxPlan58 true 41 1021 63976916 269585579457213 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu39b) (by decide) (by decide) funds58.1 funds58.2.2.1
theorem squares39c : FarSpan boxPlan58 true 41 1021 63665650 280311320890214 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu39c) (by decide) (by decide) funds58.1 funds58.2.2.2.1
theorem squares39d : FarSpan boxPlan58 true 41 1021 63175213 298973284937985 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu39d) (by decide) (by decide) funds58.1 funds58.2.2.2.2.1
theorem squares39e : FarSpan boxPlan58 true 41 1021 62658059 321053495485583 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu39e) (by decide) (by decide) funds58.1 funds58.2.2.2.2.2.1
theorem squares40a : FarSpan boxPlan58 true 41 1021 62152301 345979507644195 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu40a) (by decide) (by decide) funds58.1 funds58.2.2.2.2.2.2.1
theorem squares40b : FarSpan boxPlan58 true 41 1021 61172109 402199924012350 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu40b) (by decide) (by decide) funds58.1 funds58.2.2.2.2.2.2.2.1
theorem squares40c : FarSpan boxPlan58 true 41 1021 60543385 444657672675121 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu40c) (by decide) (by decide) funds58.1 funds58.2.2.2.2.2.2.2.2.1
theorem squares41a : FarSpan boxPlan58 true 41 1021 59940225 494127740347169 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu41a) (by decide) (by decide) funds58.1 funds58.2.2.2.2.2.2.2.2.2.1
theorem squares41b : FarSpan boxPlan58 true 41 1021 59084150 582570786587911 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu41b) (by decide) (by decide) funds58.1 funds58.2.2.2.2.2.2.2.2.2.2.1
theorem squares42a : FarSpan boxPlan58 true 41 1021 58488994 661017188327358 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu42a) (by decide) (by decide) funds58.1 funds58.2.2.2.2.2.2.2.2.2.2.2.1
theorem squares42b : FarSpan boxPlan58 true 41 1021 57884457 764385093981122 :=
  SquareList.priced (logs:=log58) (codes:=sqMenu42b) (by decide) (by decide) funds58.1 funds58.2.2.2.2.2.2.2.2.2.2.2.2
end ChenLoghat.Wide.Allowance
end

/- LoghatBoundsSq61 -/
section
namespace ChenLoghat.Wide.Allowance
open SquareList
private def log61 : ℕ := 0x152364a8f63d46ec2a24af50d9fa83a5540a0a9fb654fa78a7789d3a8929ca5b4e1d9a6d93534aca997bb4c86da5b80d2cdea963694ae26a50c9d277ca9384149878a45c5d208b69009347c80a3d4cd1c41a8de314636ba2cc7512e2288ef743f4fa1d98d0d3ea8593942864a1103506e6a825eb408049ff934fcfb27d5a73e3ef9efa74f44fe79dc33c7bc9e0434eeeb67727d3acf69cefb4e6dba72cb338eaa9c373ce11366f8df3747d9b388cd7b9a6b853353e09a5c14cf56a6697931a4d98ba7cc146a5f7af2f59a9747ccb8a565ab4b2c1d295d8d4adee2561d32a31d94c4d4a461250d892832693867c9b45e4b47124ac99217a48cc3244dcf21eb49091e4816463e8b31e72e8ef23c76726385e31b4e88c992c624e63086f17a1a8aad1c4ea0a269ef129c488c54444b7e2027f0ef3886e61c2f40216cfb0a2a084a8cc238fe100b705524813b2c07e0601ef7007577eeaa3f5299f7406f9e6f7c5bfbdb8c9e9f80f455678787bc0ef5dc180ec886736a3394479c854ce24e270ac8b7d7fdb6580d7c396aad1345fb1a0470cd4eb645cfb1c65183b96bbfee
private def sqMenu43a : ℕ := 0xc30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c30c0000000000000000000000000000000000000000000000000010410410410410410410410410410430c30c30c30c30c41041041041041041451451451451451861861861861871c71c820824924924a28b2cd34d34d34d
private def sqMenu43b : ℕ := 0xc30c30c30c30c30c30c30c30c30c30c30c30c30c0000000000000000000000000000000000000000000000000000000000410410410410410410410410410410c30c30c30c30c30c31041041041041041041451451451451451451861861861861871c71c720820820924a28a28b2cd34d34d34d34d
private def sqMenu44a : ℕ := 0xc30c30c30c30c30c30c0000000000000000000000000000000000000000000000000000000000000410410410410410410410410410410410430c30c30c30c30c30c31041041041041041041041051451451451451451461861861861861c71c71c720820820824924928b2cb2cb34d34d34d34d34d
private def sqMenu44b : ℕ := 0x410410410410410410410410410410410410410410c30c30c30c30c30c41041041041041041041041051451451451451451451861861861861861861871c71c820820820820924928a28a2cb2cd34d34d34d34d34d34d
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
private theorem funds61 :
    know boxPlan61.first (roster 47 1021) log61 = true ∧
    SquareList.paid boxPlan61 47 1021 log61 sqMenu43a = (46973845,985709910730707) ∧
    SquareList.paid boxPlan61 47 1021 log61 sqMenu43b = (46431889,1140753049314447) ∧
    SquareList.paid boxPlan61 47 1021 log61 sqMenu44a = (45990780,1299060595300543) ∧
    SquareList.paid boxPlan61 47 1021 log61 sqMenu44b = (45555613,1501999006226511) := by decide +kernel
theorem squares43a : FarSpan boxPlan61 true 47 1021 46973845 985709910730707 :=
  SquareList.priced (logs:=log61) (codes:=sqMenu43a) (by decide) (by decide) funds61.1 funds61.2.1
theorem squares43b : FarSpan boxPlan61 true 47 1021 46431889 1140753049314447 :=
  SquareList.priced (logs:=log61) (codes:=sqMenu43b) (by decide) (by decide) funds61.1 funds61.2.2.1
theorem squares44a : FarSpan boxPlan61 true 47 1021 45990780 1299060595300543 :=
  SquareList.priced (logs:=log61) (codes:=sqMenu44a) (by decide) (by decide) funds61.1 funds61.2.2.2.1
theorem squares44b : FarSpan boxPlan61 true 47 1021 45555613 1501999006226511 :=
  SquareList.priced (logs:=log61) (codes:=sqMenu44b) (by decide) (by decide) funds61.1 funds61.2.2.2.2
end ChenLoghat.Wide.Allowance
end

/- LoghatBoundsSq64 -/
section
namespace ChenLoghat.Wide.Allowance
open SquareList
private def log64 : ℕ := 0x548d92a3d8f51bb0a892bd4367ea0e9550282a7ed953e9e29de274ea24a7296d387669b64d4d2b2a65eed321b696e034b37aa58da52b89a9432749df2a4e105261e2917174822da4024d1f2028f53347106a378c518dae8b31d44b88a23bdd0fd3e87663434faa164e50a1928440d41b9aa097ad020127fe4d3f3ec9f569cf8fbe7be9d3d13f9e770cf1ef27810d3bbad9dc9f4eb3da73bed39b6e9cb2cce3aaa70dcf3844d9be37cdd1f66ce2335ee69ae14cd4f826970533d5a99a5e4c693662e9f3051a97debcbd66a5d1f32e29596ad2cb074a576352b7b895874ca8c765313529184943624a0c9a4e19f26d1792d1c492b26485e92330c91373c87ad242479205918fa2cc79cba3bc8f1d9c98e178c6d3a23264b189398c21bc5e86a2ab4713a8289a7bc4a71223151112df8809fc3bce21b9870bd0085b3ec28a8212a3308e3f8402dc1549204ecb01f81807bdc01d5dfbaa8fd4a67dd01be79bdf16fef6e327a7e03d1559e1e1ef03bd770603b2219cda8ce511e72153389389c2b22df5ff6d96035f0e5aab44d17ec6811c3353ad9173ec7194
private def sqMenu45a : ℕ := 0x10410410410410410410410410410410410410410420820820820820820820820830c30c30c30c30c30c30c30c31041041041041041041041051451451451451451461861861861871c71c720820820924928a28a34e38e38e3cf3cf3cf3cf
private def sqMenu45b : ℕ := 0x410410410410410410410410410410410410410410410420820820820820820820820820c30c30c30c30c30c30c30c30c31041041041041041041041041041051451451451451451461861861861871c71c71c720820820824924a28a2cb2cd38e3cf3cf3cf3cf3cf3cf
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
private theorem funds64 :
    know boxPlan64.first (roster 59 1021) log64 = true ∧
    SquareList.paid boxPlan64 59 1021 log64 sqMenu45a = (37672259,1922382016174248) ∧
    SquareList.paid boxPlan64 59 1021 log64 sqMenu45b = (37295252,2211184094739450) := by decide +kernel
theorem squares45a : FarSpan boxPlan64 true 59 1021 37672259 1922382016174248 :=
  SquareList.priced (logs:=log64) (codes:=sqMenu45a) (by decide) (by decide) funds64.1 funds64.2.1
theorem squares45b : FarSpan boxPlan64 true 59 1021 37295252 2211184094739450 :=
  SquareList.priced (logs:=log64) (codes:=sqMenu45b) (by decide) (by decide) funds64.1 funds64.2.2
end ChenLoghat.Wide.Allowance
end

/- LoghatBoundsSq67 -/
section
namespace ChenLoghat.Wide.Allowance
open SquareList
private def log67 : ℕ := 0x152364a8f63d46ec2a24af50d9fa83a5540a0a9fb654fa78a7789d3a8929ca5b4e1d9a6d93534aca997bb4c86da5b80d2cdea963694ae26a50c9d277ca9384149878a45c5d208b69009347c80a3d4cd1c41a8de314636ba2cc7512e2288ef743f4fa1d98d0d3ea8593942864a1103506e6a825eb408049ff934fcfb27d5a73e3ef9efa74f44fe79dc33c7bc9e0434eeeb67727d3acf69cefb4e6dba72cb338eaa9c373ce11366f8df3747d9b388cd7b9a6b853353e09a5c14cf56a6697931a4d98ba7cc146a5f7af2f59a9747ccb8a565ab4b2c1d295d8d4adee2561d32a31d94c4d4a461250d892832693867c9b45e4b47124ac99217a48cc3244dcf21eb49091e4816463e8b31e72e8ef23c76726385e31b4e88c992c624e63086f17a1a8aad1c4ea0a269ef129c488c54444b7e2027f0ef3886e61c2f40216cfb0a2a084a8cc238fe100b705524813b2c07e0601ef7007577eeaa3f5299f7406f9e6f7c5bfbdb8c9e9f80f455678787bc0ef5dc180ec886736a3394479c854ce24e270ac8b7d7fdb6580d7c396aad1345fb1a0470cd4eb
private def sqMenu46a : ℕ := 0x10410410410410410410410410410410410410410410410420820820820820820820820830c30c30c30c30c30c30c30c30c30c30c30c41041041041041041041041041051451451451451451451451861861861c71c71c71c71c720820824924924a28a28b2cb34e38e3cf410411451451451
private def sqMenu46b : ℕ := 0x10410410410410410410410410820820820820820820820820820830c30c30c30c30c30c30c30c30c30c30c30c41041041041041041041041041041051451451451451451451451451451861861861c71c71c71c71c71c820820820824928a28a28a2cb2cd38e38f3cf451451451451451451
set_option maxHeartbeats 250000000 in
set_option maxRecDepth 65536 in
private theorem funds67 :
    know boxPlan67.first (roster 67 1021) log67 = true ∧
    SquareList.paid boxPlan67 67 1021 log67 sqMenu46a = (31864618,2726032738974681) ∧
    SquareList.paid boxPlan67 67 1021 log67 sqMenu46b = (31504555,3179641816786481) := by decide +kernel
theorem squares46a : FarSpan boxPlan67 true 67 1021 31864618 2726032738974681 :=
  SquareList.priced (logs:=log67) (codes:=sqMenu46a) (by decide) (by decide) funds67.1 funds67.2.1
theorem squares46b : FarSpan boxPlan67 true 67 1021 31504555 3179641816786481 :=
  SquareList.priced (logs:=log67) (codes:=sqMenu46b) (by decide) (by decide) funds67.1 funds67.2.2
end ChenLoghat.Wide.Allowance
end

/- Wide36Cuts -/
section
noncomputable section
namespace ChenLoghat.WindowWide
open Real SpectralChen.Intervals.Fourier
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc812 : Space.Arc.Bill 58 812 1209550 207047 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short39_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (58/16) (812/64)) ≤ 1.209550 := by
  have h := (arc812.apply N).1
  norm_num at h ⊢
  exact h
theorem short39_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (58/16) (812/64)) ⌊exp (812/64)⌋₊ ≤
    0.207047 * exp (812/64) := by
  have h := (arc812.apply N).2
  norm_num at h ⊢
  exact h
theorem short39_ceiling : exp (812/64) ≤ 323677 := by
  have h := Second.Frames.exp_lt_integer (a:=812) (b:=64) (n:=323677)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc836 : Space.Arc.Bill 58 836 1238629 200737 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short40_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (58/16) (836/64)) ≤ 1.238629 := by
  have h := (arc836.apply N).1
  norm_num at h ⊢
  exact h
theorem short40_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (58/16) (836/64)) ⌊exp (836/64)⌋₊ ≤
    0.200737 * exp (836/64) := by
  have h := (arc836.apply N).2
  norm_num at h ⊢
  exact h
theorem short40_ceiling : exp (836/64) ≤ 470947 := by
  have h := Second.Frames.exp_lt_integer (a:=836) (b:=64) (n:=470947)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc856 : Space.Arc.Bill 58 856 1262240 195619 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short41_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (58/16) (856/64)) ≤ 1.262240 := by
  have h := (arc856.apply N).1
  norm_num at h ⊢
  exact h
theorem short41_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (58/16) (856/64)) ⌊exp (856/64)⌋₊ ≤
    0.195619 * exp (856/64) := by
  have h := (arc856.apply N).2
  norm_num at h ⊢
  exact h
theorem short41_ceiling : exp (856/64) ≤ 643708 := by
  have h := Second.Frames.exp_lt_integer (a:=856) (b:=64) (n:=643708)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc876 : Space.Arc.Bill 58 876 1285378 190641 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short42_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (58/16) (876/64)) ≤ 1.285378 := by
  have h := (arc876.apply N).1
  norm_num at h ⊢
  exact h
theorem short42_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (58/16) (876/64)) ⌊exp (876/64)⌋₊ ≤
    0.190641 * exp (876/64) := by
  have h := (arc876.apply N).2
  norm_num at h ⊢
  exact h
theorem short42_ceiling : exp (876/64) ≤ 879845 := by
  have h := Second.Frames.exp_lt_integer (a:=876) (b:=64) (n:=879845)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc900 : Space.Arc.Bill 61 900 1264741 184321 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short43_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (61/16) (900/64)) ≤ 1.264741 := by
  have h := (arc900.apply N).1
  norm_num at h ⊢
  exact h
theorem short43_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (61/16) (900/64)) ⌊exp (900/64)⌋₊ ≤
    0.184321 * exp (900/64) := by
  have h := (arc900.apply N).2
  norm_num at h ⊢
  exact h
theorem short43_ceiling : exp (900/64) ≤ 1280166 := by
  have h := Second.Frames.exp_lt_integer (a:=900) (b:=64) (n:=1280166)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc912 : Space.Arc.Bill 61 912 1277976 181565 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short44_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (61/16) (912/64)) ≤ 1.277976 := by
  have h := (arc912.apply N).1
  norm_num at h ⊢
  exact h
theorem short44_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (61/16) (912/64)) ⌊exp (912/64)⌋₊ ≤
    0.181565 * exp (912/64) := by
  have h := (arc912.apply N).2
  norm_num at h ⊢
  exact h
theorem short44_ceiling : exp (912/64) ≤ 1544175 := by
  have h := Second.Frames.exp_lt_integer (a:=912) (b:=64) (n:=1544175)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc928 : Space.Arc.Bill 64 928 1255212 177567 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short45_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (64/16) (928/64)) ≤ 1.255212 := by
  have h := (arc928.apply N).1
  norm_num at h ⊢
  exact h
theorem short45_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (64/16) (928/64)) ⌊exp (928/64)⌋₊ ≤
    0.177567 * exp (928/64) := by
  have h := (arc928.apply N).2
  norm_num at h ⊢
  exact h
theorem short45_ceiling : exp (928/64) ≤ 1982760 := by
  have h := Second.Frames.exp_lt_integer (a:=928) (b:=64) (n:=1982760)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem arc956 : Space.Arc.Bill 67 956 1251584 171290 := by
  unfold Space.Arc.Bill
  decide +kernel
theorem short46_mass (N : ℕ) :
    SpectralChen.Intervals.Fourier.mass (Blend.shortPrimes N (67/16) (956/64)) ≤ 1.251584 := by
  have h := (arc956.apply N).1
  norm_num at h ⊢
  exact h
theorem short46_spacing (N : ℕ) :
    spacing (Blend.shortPrimes N (67/16) (956/64)) ⌊exp (956/64)⌋₊ ≤
    0.171290 * exp (956/64) := by
  have h := (arc956.apply N).2
  norm_num at h ⊢
  exact h
theorem short46_ceiling : exp (956/64) ≤ 3070958 := by
  have h := Second.Frames.exp_lt_integer (a:=956) (b:=64) (n:=3070958)
    (by decide) (by decide +kernel)
  norm_num at h ⊢
  exact h.le
end ChenLoghat.WindowWide
end
end

/- Wide39Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet39a : Sheet :=
  ⟨58,812,805,42,67,2433,2440,39,lo39,hi39,
    0x342cb0003404b00033dcc00033b4e000338d000033652000333d500033158⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified39a : sheet39a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet39b : Sheet :=
  ⟨58,812,810,42,67,2441,2450,39,lo39,hi39,
    0x33e1100033b950003391a0003369f00033424000331aa00032f3100032cb700032a3f000327c6⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified39b : sheet39b.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet39c : Sheet :=
  ⟨58,812,816,40,71,2451,2462,39,lo39,hi39,
    0x33e8200033c0900033990000337170003349f0003322800032fb000032d3a00032ac30003284d000325d800032363⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified39c : sheet39c.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet39d : Sheet :=
  ⟨58,812,824,40,73,2463,2478,39,lo39,hi39,
    0x33762000334ee0003327a0003300700032d9400032b22000328b00003263f000323ce0003215d00031eed00031c7e00031a0f000317a000031532000312c4⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified39d : sheet39d.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet39e : Sheet :=
  ⟨58,812,833,40,73,2479,2496,39,lo39,hi39,
    0x32f3f00032cd100032a63000327f60003258a0003231d000320b200031e4600031bdb00031971000317070003149d0003123400030fcc00030d6400030afc000308950003062e⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified39e : sheet39e.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

section
namespace Second.Frames.Window.Bounds
open Second.Early ShortBesselRow
open Band (vQ)
open RatFee (sigma principal gQ cross total)

structure CostChart where
  m : ℕ
  n : ℕ
  data : ℕ
namespace CostChart
variable {P : List ℕ} {d i : ℕ} {b : Band} {r : ShortBesselRow} {c : CostChart}

def cell (c : CostChart) (d : ℕ) := c.m * middleLog d / shortScale - (5*c.m/2 - 1)
def cut (c : CostChart) (i : ℕ) := c.data >>> (80*i)
def bot (c : CostChart) (i : ℕ) := c.cut i % 65536
def height (c : CostChart) (i : ℕ) := (c.cut i >>> 16) % 17592186044416
def price (c : CostChart) (i : ℕ) : ℚ := (((c.cut i >>> 60) % 1048576 : ℕ):ℚ)/100
def invoice (c : CostChart) (d : ℕ) : ℚ := c.price (c.cell d)

def bracket (c : CostChart) (r : ShortBesselRow) (i : ℕ) (j : Fin 8) : ℚ :=
  let s := shortBlockAt j
  let x := r.H*((c.height i:ℚ)/shortScale)
  let q := (259*(r.R4 j+2*r.R2 j*x+x^2)+1296*r.H*(r.R2 j+x)+1884*r.H^2)/1000
  s.weight*shortRootUp (r.S+r.T*r.wave/(c.bot i*s.k))*q

def products : List ℕ → List ℕ
  | [] => []
  | p::ps => ps.map (p * ·) ++ products ps
def points (P : List ℕ) := 1::(P++products P)

def covers (c : CostChart) (d : ℕ) : Prop :=
  c.cell d < c.n ∧ 0 < c.bot (c.cell d) ∧ c.bot (c.cell d) ≤ d ∧
    middleLog d ≤ c.height (c.cell d)

def check (c : CostChart) (b : Band) : Prop :=
  b.r.good ∧ b.r.tick = b.x.k ∧ sigma b.P ≤ 1 ∧ 0 ≤ principal b.P ∧
  0 ≤ b.gainQ ∧ principal b.P ≤ vQ b.inside * ((b.coeff:ℚ)/100000) ∧
  (∀ d ∈ points b.P, c.covers d) ∧
  (∀ i : Fin c.n, 0 < c.bot i → shortUp ((List.finRange 8).map (c.bracket b.r i)).sum ≤ c.price i) ∧
  b.gainQ * ((3*((b.x.hi:ℚ)/64)/2) * (1/6) * 2.42) * total b.P c.invoice ≤
    vQ b.inside * b.error

set_option maxHeartbeats 2400000 in
lemma add_up {α : Type} {P : List α} {x y : α → ℚ} (h : ∀ i ∈ P, x i ≤ y i) :
    (P.map x).sum ≤ (P.map y).sum := by
  induction P with
  | nil => exact le_refl _
  | cons a P ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih (fun i hi => h i (List.mem_cons_of_mem _ hi)))

set_option maxHeartbeats 2400000 in
lemma cross_sum (P : List ℕ) (x : ℕ → ℚ) :
    cross x P = ((products P).map x).sum := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [cross,products,List.map_append,List.sum_append,ih,List.map_map]
    rfl

set_option maxHeartbeats 2400000 in
lemma total_le (hp : 0 ≤ principal P) (hs : sigma P ≤ 1) (hpos : ∀ p ∈ P, 0 < p)
    {x y : ℕ → ℚ} (h : ∀ d ∈ points P, x d ≤ y d) : total P x ≤ total P y := by
  rw [total,total,cross_sum,cross_sum]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h _ List.mem_cons_self) hp) ?_) ?_
  · refine add_up fun p hmem => ?_
    have hgp : 0 ≤ gQ p := by
      have h0 := hpos p hmem
      unfold gQ
      have h₁ : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      exact div_nonneg zero_le_one (sub_nonneg.mpr h₁)
    exact mul_le_mul_of_nonneg_left
      (h p (List.mem_cons_of_mem _ (List.mem_append_left _ hmem)))
      (add_nonneg (sub_nonneg.mpr hs) hgp)
  exact add_up fun d hd => h d (List.mem_cons_of_mem _ (List.mem_append_right _ hd))

set_option maxHeartbeats 2400000 in
lemma price_le (h : c.covers d) (j : Fin 8) :
    r.costTerm d j ≤ c.bracket r (c.cell d) j := by
  obtain ⟨_,h₁,h₂,h₃⟩ := h
  have hw : 0 ≤ (shortBlockAt j).weight := by unfold ShortBlock.weight; positivity
  have hk : (0:ℚ) < (shortBlockAt j).k := by
    exact_mod_cast (show 0 < (shortBlockAt j).k by fin_cases j <;> decide +kernel)
  have ht : 0 ≤ r.T * r.wave := by unfold T wave; positivity
  have hJ : 0 ≤ r.H := by unfold H; positivity
  have ha : 0 ≤ r.R2 j := by unfold R2; positivity
  have hb : 0 ≤ r.R4 j := by unfold R4; positivity
  have hx : 0 ≤ r.H * shortLog d := mul_nonneg hJ (by unfold shortLog; positivity)
  have hy : r.H * shortLog d ≤ r.H * ((c.height (c.cell d):ℚ)/shortScale) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast h₃) (by positivity)) hJ
  have hr : r.S + r.T*r.wave/(d*(shortBlockAt j).k) ≤
      r.S+r.T*r.wave/(c.bot (c.cell d)*(shortBlockAt j).k) := by
    refine add_le_add le_rfl (div_le_div_of_nonneg_left ht ?_ ?_)
    · exact mul_pos (by exact_mod_cast h₁) hk
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hk.le
  unfold costTerm bracket
  dsimp only
  refine mul_le_mul ?_ ?_ (by positivity) ?_
  · apply mul_le_mul_of_nonneg_left _ hw
    unfold shortRootUp
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right ?_ _)) (by positivity)
    exact Nat.sqrt_le_sqrt (Nat.floor_mono (mul_le_mul_of_nonneg_right hr (by positivity)))
  · gcongr
  unfold shortRootUp
  positivity

set_option maxHeartbeats 2400000 in
theorem sound (h : c.check b) : b.balanced := by
  obtain ⟨hg,ht,hs,hp,hgq,hc,hd,hv,hw⟩ := h
  have hpos : ∀ p ∈ b.P, 0 < p := by
    intro p hmem
    have hf := hd p (List.mem_cons_of_mem _ (List.mem_append_left _ hmem))
    exact hf.2.1.trans_le hf.2.2.1
  refine ⟨hg,ht,hs,?_,hc,?_⟩
  · have h₀ := total_le (P:=b.P) (x:=fun _ => 0) (y:=b.r.cost) hp hs hpos
        (fun i _ => by unfold cost shortUp; positivity)
    simpa [total,cross_sum] using h₀
  refine le_trans (mul_le_mul_of_nonneg_left (total_le hp hs hpos ?_) (by positivity)) hw
  intro d hm
  have he := hd d hm
  refine le_trans ?_ (hv ⟨_,he.1⟩ he.2.1)
  unfold cost shortUp
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (add_up (fun j _ => price_le he j)) (by positivity)))) (by positivity)
end CostChart
end Second.Frames.Window.Bounds
end

/- LoghatBoundsPanel39e -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case39e
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet39e
  r := ⟨812,323677,1209550000,207047000,283270000,862970000,
    #[1030389294771, 1383529577719, 1500223257859, 1649945376299, 1848581829506, 1998208332479, 2114927242533, 2461212630219],
    #[1108012075454, 2022189238997, 2358786532733, 2824666362200, 3594206882305, 4165542955942, 4648276830463, 6305771749607]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 86671
  error := 699731
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (38:ℝ)-1 ≤ z58
    norm_num
    exact z58_range.1
  change exp (58/16) < (38:ℝ)
  exact z58_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2479)
  · exact (by decide : 700 ≤ 833)
  · exact (by decide : 0 < 40)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet39e]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨3,20,0x34237c771a01507105d034c7790212caed20bb1035197412039d9e0087d0363b6f6f858284f06010377a6a95ff427470461039a065a7b0720bc031903bc260e327b650c024d03e6b5c0edfcf03c01b504384574be59f890012b04626502c2e9628b00dd0000000000000000000000000000000000000000000000000000000000000643e3e6f4b54b24003b0703e39c69049726002907c36348bca4d592001d07fc22da0af382fe001708eb42ad8f2bc1dd0011097ae255339aabf5000d13c36000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified39e,⟨_,checked39⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 873/64 := by rw [hy]; norm_num [Band.y,panel,sheet39e]
    have h₂ : c.h = 40/64 := by rw [hh]; norm_num [Band.h,panel,sheet39e]
    have h₃ : c.hi ≤ 22.697375 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet39e])
    have h₄ := c.wide_T5_39e g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short39_mass N
    norm_num [panel,sheet39e,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short39_spacing N
  norm_num [panel,sheet39e,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case39e
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel39d -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case39d
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet39d
  r := ⟨812,323677,1209550000,207047000,286510000,868790000,
    #[1038170844378, 1395371267536, 1513392434488, 1664816006094, 1865738192532, 2017066589765, 2135116206260, 2485362589812],
    #[1125158098422, 2057516360214, 2400887581038, 2876241165313, 3661917271794, 4245156722278, 4738032964743, 6430858428071]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 86671
  error := 699023
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (38:ℝ)-1 ≤ z58
    norm_num
    exact z58_range.1
  change exp (58/16) < (38:ℝ)
  exact z58_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2463)
  · exact (by decide : 700 ≤ 824)
  · exact (by decide : 0 < 40)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet39d]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨4,26,0x34277c771a01507143f0355b7b9f150bedc0f1d0356577ce5fec8c70bb10355c7412039d9e009730362d7082365cbae0725036be6cd2801927d05b10381c6972f8639bd04610398465a7b0720bc036703bad622c79c1063029b03d3c5dc66401686020f03eac5a3ad2713fd01b50432b574be59f8900143046b152f3ec6fb7200f70467e4e8dd3ab49000dd00000000000000000000000000000000000000000000000000000000000005e513e6f4b54b240047064f13d2fc9b73a5003b0701939c69049726002b07327360a34eec87002507b0d31f8aac8079001d082612da0af382fe0017091a02ad8f2bc1dd001109ac6255339aabf5000d1426b000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified39d,⟨_,checked39⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 864/64 := by rw [hy]; norm_num [Band.y,panel,sheet39d]
    have h₂ : c.h = 40/64 := by rw [hh]; norm_num [Band.h,panel,sheet39d]
    have h₃ : c.hi ≤ 22.556750 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet39d])
    have h₄ := c.wide_T5_39d g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short39_mass N
    norm_num [panel,sheet39d,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short39_spacing N
  norm_num [panel,sheet39d,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case39d
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel39c -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case39c
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet39c
  r := ⟨812,323677,1209550000,207047000,289460000,876780000,
    #[1047915895874, 1408799121511, 1528033755598, 1681013816208, 1884008012739, 2036892284524, 2156156358291, 2510009044133],
    #[1146463556351, 2097441015735, 2447688425618, 2932584651357, 3734149357864, 4329165362446, 4832013860458, 6559210721151]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 87666
  error := 634412
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (38:ℝ)-1 ≤ z58
    norm_num
    exact z58_range.1
  change exp (58/16) < (38:ℝ)
  exact z58_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2451)
  · exact (by decide : 700 ≤ 816)
  · exact (by decide : 0 < 40)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet39c]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨4,25,0x36247b379863c800f710365777ce5fec8c70bed036727412039d9e00973037467082365cbae0725037da6cd2801927d05b10393f6972f8639bd046103aae65a7b0720bc036703ce2622c79c1063029b03e7a5dc66401686020f03ff15a3ad2713fd01b504487574be59f89001430481f52f3ec6fb7200f7047eb4e8dd3ab49000dd00000000000000000000000000000000000000000000000000000000000005fcd3e07ceac8d80047066fa3d2fc9b73a5003b0725c39c69049726002b07579360a34eec87002507d8731f8aac8079001d085012da0af382fe00170948d2ad8f2bc1dd001109de2255339aabf5000d148d7000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified39c,⟨_,checked39⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 856/64 := by rw [hy]; norm_num [Band.y,panel,sheet39c]
    have h₂ : c.h = 40/64 := by rw [hh]; norm_num [Band.h,panel,sheet39c]
    have h₃ : c.hi ≤ 22.431750 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet39c])
    have h₄ := c.wide_T5_39c g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short39_mass N
    norm_num [panel,sheet39c,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short39_spacing N
  norm_num [panel,sheet39c,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case39c
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel39b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case39b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet39b
  r := ⟨812,323677,1209550000,207047000,288660000,878690000,
    #[1049302950501, 1409166334855, 1528079190278, 1680648284461, 1883066725742, 2035538648766, 2154477718110, 2507352191395],
    #[1149123000729, 2097924016941, 2447283587362, 2930844593350, 3729675713492, 4322744941284, 4823856417819, 6544540083307]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 88719
  error := 555390
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (38:ℝ)-1 ≤ z58
    norm_num
    exact z58_range.1
  change exp (58/16) < (38:ℝ)
  exact z58_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2441)
  · exact (by decide : 700 ≤ 810)
  · exact (by decide : 0 < 42)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet39b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨5,31,0x3502790212caed20f71035b177285f27b9b0c37035fb73eb6c4d61b09af0368d71604e05e4e07e50371b6e525c7af61066b037b06b476cf36f9054d038ad68b44e9c2f2046103a0765a7b0720bc038303adf62dff0ca7a602ff03ce85ff63c4b096026303eed5cd19ec3c9f01ed03f8159df0570f4001b5040ed574be59f8900179043fa54138c70365012b045f6502c2e9628b00f7047ac4e8dd3ab49000dd000000000000000000000000000000000000000000000000000000000000000000000000000000000610d3d2fc9b73a50043065213bd247723eb003b06d7c39c69049726002f0760936bba294d4a00250795031f8aac8079001f07bbd3100376e56f001d0849d2da0af382fe00170941f2ad8f2bc1dd00110000000000000000000009d70255339aabf5000d1482c000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified39b,⟨_,checked39⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 852/64 := by rw [hy]; norm_num [Band.y,panel,sheet39b]
    have h₂ : c.h = 42/64 := by rw [hh]; norm_num [Band.h,panel,sheet39b]
    have h₃ : c.hi ≤ 22.369250 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet39b])
    have h₄ := c.wide_T5_39b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short39_mass N
    norm_num [panel,sheet39b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short39_spacing N
  norm_num [panel,sheet39b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case39b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel39a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case39a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet39a
  r := ⟨812,323677,1209550000,207047000,290090000,881040000,
    #[1052521198828, 1414177689986, 1533676054434, 1686995505659, 1890423515159, 2043646071755, 2163172227686, 2517794932054],
    #[1156356795441, 2113154291345, 2465498179510, 2953239000310, 3759218934373, 4357557378039, 4863163608772, 6599534559288]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 88719
  error := 558102
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (38:ℝ)-1 ≤ z58
    norm_num
    exact z58_range.1
  change exp (58/16) < (38:ℝ)
  exact z58_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2433)
  · exact (by decide : 700 ≤ 805)
  · exact (by decide : 0 < 42)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet39a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨5,31,0x357e790212caed20f710362f77285f27b9b0c370367973eb6c4d61b09af0370c71604e05e4e07e50379b6e525c7af61066b038326b476cf36f9054d0393068b44e9c2f2046103a8e65a7b0720bc038303b6862dff0ca7a602ff03d755ff63c4b096026303f7e5cd19ec3c9f01ed0401359df0570f4001b504183574be59f89001790449654138c70365012b04696502c2e9628b00f7048504e8dd3ab49000dd00000000000000000000000000000000000000000000000000000000000000000000000000000000061e93d2fc9b73a50043066063bd247723eb003b06e7339c69049726002f0771336bba294d4a002507a6031f8aac8079001f07cd33100376e56f001d085c52da0af382fe0017095692ad8f2bc1dd00110000000000000000000009ece255339aabf5000d14ae6000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified39a,⟨_,checked39⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 847/64 := by rw [hy]; norm_num [Band.y,panel,sheet39a]
    have h₂ : c.h = 42/64 := by rw [hh]; norm_num [Band.h,panel,sheet39a]
    have h₃ : c.hi ≤ 22.291125 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet39a])
    have h₄ := c.wide_T5_39a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short39_mass N
    norm_num [panel,sheet39a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short39_spacing N
  norm_num [panel,sheet39a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case39a
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose39e -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case39e
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,3142393,26212141520⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 38 ≤ log N ∧ log N ≤ 39 :=
  x.logs (by change (38:ℝ)*64+1 ≤ 2479; norm_num)
    (by change (2496:ℝ) ≤ 39*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (73058558480/100000000000 + rho N * (62684065400034224/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 873/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet39e]
  have ht : x.pane.h = 40/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet39e]
  have h₃ := ChenLoghat.Rough.price1021_39 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box39e.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares39e h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2496:ℝ)/64 - _ - 2*((833:ℝ)/64) ≤ 812/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=681474/1000000) (δ:=7230/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (3142393:ℝ)
    norm_num
  · change (26212141520:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2496 := x.ceiling
    linarith only [x.hi,h]
  have h : (2479:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2479:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2496) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case39e
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose39d -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case39d
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,2760956,26674896465⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 38 ≤ log N ∧ log N ≤ 39 :=
  x.logs (by change (38:ℝ)*64+1 ≤ 2463; norm_num)
    (by change (2478:ℝ) ≤ 39*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (72591203535/100000000000 + rho N * (55055335564298362/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 864/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet39d]
  have ht : x.pane.h = 40/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet39d]
  have h₃ := ChenLoghat.Rough.price1021_39 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box39d.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares39d h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2478:ℝ)/64 - _ - 2*((824:ℝ)/64) ≤ 812/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=681365/1000000) (δ:=7276/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (2760956:ℝ)
    norm_num
  · change (26674896465:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2478 := x.ceiling
    linarith only [x.hi,h]
  have h : (2463:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2463:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2478) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case39d
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose39c -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case39c
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,2485829,27158743045⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 38 ≤ log N ∧ log N ≤ 39 :=
  x.logs (by change (38:ℝ)*64+1 ≤ 2451; norm_num)
    (by change (2462:ℝ) ≤ 39*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (72103856955/100000000000 + rho N * (49552787338631677/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 856/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet39c]
  have ht : x.pane.h = 40/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet39c]
  have h₃ := ChenLoghat.Rough.price1021_39 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box39c.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares39c h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2462:ℝ)/64 - _ - 2*((816:ℝ)/64) ≤ 812/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=681267/1000000) (δ:=7311/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (2485829:ℝ)
    norm_num
  · change (27158743045:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2462 := x.ceiling
    linarith only [x.hi,h]
  have h : (2451:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2451:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2462) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case39c
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose39b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case39b
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,2293310,27354740690⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 38 ≤ log N ∧ log N ≤ 39 :=
  x.logs (by change (38:ℝ)*64+1 ≤ 2441; norm_num)
    (by change (2450:ℝ) ≤ 39*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (71904959310/100000000000 + rho N * (45702406877339367/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 852/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet39b]
  have ht : x.pane.h = 42/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet39b]
  have h₃ := ChenLoghat.Rough.price1021_39 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box39b.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares39b h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2450:ℝ)/64 - _ - 2*((810:ℝ)/64) ≤ 812/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=681193/1000000) (δ:=7340/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (2293310:ℝ)
    norm_num
  · change (27354740690:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2450 := x.ceiling
    linarith only [x.hi,h]
  have h : (2441:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2441:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2450) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case39b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsClose39a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.Wide
open ChenLoghat.Blend (ramp)
namespace Case39a
set_option maxHeartbeats 2250000 in
def wallet : Band.Budget := ⟨fun _ => 0,2142161,27643205340⟩
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 65536 in
theorem checked : wallet.check panel = true := by decide +kernel
variable (x : panel.Step N d)
include x in
set_option maxHeartbeats 2250000 in
lemma logs : 38 ≤ log N ∧ log N ≤ 39 :=
  x.logs (by change (38:ℝ)*64+1 ≤ 2433; norm_num)
    (by change (2440:ℝ) ≤ 39*64; norm_num)
set_option maxHeartbeats 2250000 in
theorem ordinary :
    ChenLoghat.Blend.debit N z58 (ramp x.pane) + B .first N z58 * inactiveMark N panel.outside.toFinset/2 ≤
      B .first N z58 * (71614194660/100000000000 + rho N * (42679433396257246/20000000000)) := by
  have hl := logs x
  have hy : x.pane.Y = 847/64 := by
    change panel.y = _
    norm_num [Band.y,panel,sheet39a]
  have ht : x.pane.h = 42/64 := by
    change panel.h = _
    norm_num [Band.h,panel,sheet39a]
  have h₃ := ChenLoghat.Rough.price1021_39 (z:=z58) (y:=exp (x.pane.Y-x.pane.h))
    hl.1 hl.2 (exp_le_exp.mpr (by norm_num)) (exp_le_exp.mpr (by rw [hy,ht]; norm_num)) z58_range.2
  have hz := below58 (N:=N) (by linarith only [hl.1])
  have hm := x.marks exact_panel
  have h₁ := Allowance.box39a.full Allowance.good58 (le_trans (by decide) x.size)
    (by linarith only [hl.1]) (by linarith only [z58_range.1]) hz x.pane hy ht
    (by linarith only [hy,hl.1]) panel.outside.toFinset
    (exp_le_exp.mpr (by norm_num)) hm.1 hm.2
  exact x.boxed exact_panel Allowance.good58 hz h₁ Allowance.squares39a h₃ (by norm_num) (by norm_num)
set_option maxHeartbeats 2250000 in
theorem reflected :
    ChenLoghat.Blend.charge N z58 (ramp x.pane) ≤ B .first N z58 *
      (wallet.reflected panel N d + inactiveMark N panel.outside.toFinset/2) := by
  exact x.direct complete ChenTent.lines checked
    (by change (2440:ℝ)/64 - _ - 2*((805:ℝ)/64) ≤ 812/64; norm_num)
include x in
set_option maxHeartbeats 2250000 in
theorem effective (he : Even N) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  have hl := logs x
  have hg := gross58 he (by linarith only [hl.1])
  refine x.combined (κ:=681131/1000000) (δ:=7363/1000000) exact_panel checked
    hg (ordinary x) (reflected x) (density58 N) ?_ ?_ (by norm_num) (by norm_num) ?_ ?_
  · change _ ≤ (2142161:ℝ)
    norm_num
  · change (27643205340:ℝ)/100000000000+_+_ ≤ _
    norm_num
  · have h : (d:ℝ) ≤ 2440 := x.ceiling
    linarith only [x.hi,h]
  have h : (2433:ℝ) ≤ d := x.floor
  linarith only [x.lo,h]
set_option maxHeartbeats 2250000 in
theorem full (he : Even N) (hl : (2433:ℝ) ≤ 64*log N + 1)
    (hu : 64*log N ≤ 2440) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  obtain ⟨d,x⟩ := Band.choose regular (by decide) hl hu
  exact effective x he
end Case39a
end Second.Frames.Window.Bounds
end
end

/- Wide40Bills -/
section
noncomputable section
namespace SignedReflection.Reciprocal.Micro.Joint.Beam
def sheet40a : Sheet :=
  ⟨58,836,831,40,79,2497,2516,40,lo40,hi40,
    0x36c9d00036a23000367a900036530000362b70003603f00035dc700035b4f000358d800035661000353eb0003517500034f0000034c8b00034a16000347a20003452e000342bb0003404800033dd6⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified40a : sheet40a.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet40b : Sheet :=
  ⟨58,836,842,40,83,2517,2538,40,lo40,hi40,
    0x3624d00035fdb00035d6800035af60003588500035614000353a30003513300034ec300034c53000349e400034776000345080003429a0003402c00033dc000033b53000338e70003367c00033410000331a600032f3b⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified40b : sheet40b.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
def sheet40c : Sheet :=
  ⟨58,836,853,40,89,2539,2560,40,lo40,hi40,
    0x35846000355db0003536f0003510500034e9a00034c30000349c60003475d000344f40003428c0003402400033dbd00033b56000338ef0003368900033423000331bd00032f5800032cf400032a900003282c000325c9⟩
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem certified40c : sheet40c.Certified := by
  constructor
  · unfold Sheet.Legal
    decide +kernel
  · unfold Sheet.Suitable Grid.Ready
    decide +kernel
  · unfold Sheet.Prices
    decide +kernel
end SignedReflection.Reciprocal.Micro.Joint.Beam
end
end

/- LoghatBoundsPanel40c -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case40c
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet40c
  r := ⟨836,470947,1238629000,200737000,284620000,868700000,
    #[1036898658147, 1391713560084, 1508966246544, 1659406293897, 1858983918577, 2009327288714, 2126604166295, 2474539769883],
    #[1121917564353, 2045959752728, 2386157734207, 2856982346541, 3634497520743, 4211784567849, 4699512839672, 6373955551692]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 84198
  error := 1103914
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (38:ℝ)-1 ≤ z58
    norm_num
    exact z58_range.1
  change exp (58/16) < (38:ℝ)
  exact z58_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2539)
  · exact (by decide : 700 ≤ 853)
  · exact (by decide : 0 < 40)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet40c]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨2,14,0x3840819f1da362213c7039a67ba3a63e2d90bb103b58742156dccc2071903e3e6cd2801927d04610436c65a7b0720bc029b047d95dc6640168601b50530c574be59f89000f704fa74e8dd3ab49000dd0000000000000000000007a2641518f953f0003b08bb039c6904972600250a03831f8aac807900170c20e2ad8f2bc1dd000d17b80000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified40c,⟨_,checked40⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 893/64 := by rw [hy]; norm_num [Band.y,panel,sheet40c]
    have h₂ : c.h = 40/64 := by rw [hh]; norm_num [Band.h,panel,sheet40c]
    have h₃ : c.hi ≤ 23.384875 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet40c])
    have h₄ := c.wide_T5_40c g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short40_mass N
    norm_num [panel,sheet40c,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short40_spacing N
  norm_num [panel,sheet40c,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case40c
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel40b -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case40b
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet40b
  r := ⟨836,470947,1238629000,200737000,287580000,876230000,
    #[1046195119053, 1404707818431, 1523177243018, 1675177760840, 1876836060347, 2028739459126, 2147234404267, 2498788573565],
    #[1142254664598, 2084553849603, 2431503026138, 2911707606222, 3704894098478, 4293788293785, 4791354662467, 6499761539397]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 84950
  error := 1017442
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (38:ℝ)-1 ≤ z58
    norm_num
    exact z58_range.1
  change exp (58/16) < (38:ℝ)
  exact z58_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2517)
  · exact (by decide : 700 ≤ 842)
  · exact (by decide : 0 < 40)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet40b]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨2,14,0x38a37fe319d387c13c703ad27ba3a63e2d90bb103c8c742156dccc2071903f816cd2801927d0461044c965a7b0720bc029b0494c5dc6640168601b5054b9574be59f89000f7051424e8dd3ab49000dd0000000000000000000007b41404d8d271ec003b08e7d39c6904972600250a36d31f8aac807900170c5ee2ad8f2bc1dd000d182f6000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified40b,⟨_,checked40⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 882/64 := by rw [hy]; norm_num [Band.y,panel,sheet40b]
    have h₂ : c.h = 40/64 := by rw [hh]; norm_num [Band.h,panel,sheet40b]
    have h₃ : c.hi ≤ 23.213000 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet40b])
    have h₄ := c.wide_T5_40b g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short40_mass N
    norm_num [panel,sheet40b,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short40_spacing N
  norm_num [panel,sheet40b,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case40b
end Second.Frames.Window.Bounds
end
end

/- LoghatBoundsPanel40a -/
section
noncomputable section
namespace Second.Frames.Window.Bounds
open Finset Real
open SpectralChen.Intervals.Rows SpectralChen.Intervals.Rows.Ordered
open SpectralChen.Resolvent (v g prob g_pos)
open SignedReflection.Reciprocal.Micro.Joint.Beam (Sheet)
open ChenLoghat (inactiveMark rho hS)
open ChenLoghat.Blend (flow1)
open Second.Early
open scoped Classical
variable {N d p q : ℕ} {c : Cell} {I K J D : List ℕ} {z : ℝ}
open SignedReflection.Reciprocal.Micro.Joint.Beam
open ChenLoghat.WindowWide
open ChenLoghat.Wide
namespace Case40a
set_option maxHeartbeats 2250000 in
def panel : Band where
  x := sheet40a
  r := ⟨836,470947,1238629000,200737000,290600000,883150000,
    #[1054926211671, 1417215616439, 1536925071446, 1690515600886, 1894299345808, 2047792597380, 2167529486219, 2522775611659],
    #[1161598365338, 2122163606116, 2475883757547, 2965515903141, 3774552692264, 4375171197114, 4882692166664, 6625567581520]⟩
  inside := [37, 31, 29, 23, 19, 17, 13]
  outside := [79, 73, 71, 67, 61, 59, 53, 47, 43, 41]
  top := 38
  first := 41
  coeff := 85777
  error := 904920
set_option maxHeartbeats 2250000 in
set_option maxRecDepth 65536 in
theorem exact_panel : panel.Exact := by
  apply Band.exact_of
  · apply Deep.Clipped.correct
    decide +kernel
  · change (38:ℝ)-1 ≤ z58
    norm_num
    exact z58_range.1
  change exp (58/16) < (38:ℝ)
  exact z58_range.2
set_option maxHeartbeats 2250000 in
theorem regular : panel.Regular := by
  constructor
  · exact (by decide : 2241 ≤ 2497)
  · exact (by decide : 700 ≤ 831)
  · exact (by decide : 0 < 40)
  all_goals norm_num [Band.aux,Band.Z,Band.y,Band.h,panel,sheet40a]
set_option maxHeartbeats 175000000 in
set_option maxRecDepth 65536 in
theorem balance : panel.balanced := by
  apply CostChart.sound (c:=⟨3,20,0x3a497e04d7e35e5105b03ac7790212caed20bb103bad742156dccc2087d03d8b6f6f858284f060103f916a95ff427470461042be65a7b0720bc0319045d960e327b650c024d0499a5c0edfcf03c01b505074574be59f890012b05436502c2e9628b00dd000000000000000000000000000000000000000006d573f958c8cd3c004f07b313e6f4b54b24003b08a7b39c690497260029099b1348bca4d592001d09e512da0af382fe00170b1232ad8f2bc1dd00110bc7f255339aabf5000d18a68000000000010001⟩)
  unfold CostChart.check CostChart.covers
  decide +kernel
set_option maxHeartbeats 2250000 in
theorem complete : panel.Certified := by
  refine ⟨exact_panel,balance,certified40a,⟨_,checked40⟩,?_,?_,?_⟩
  · intro c g hy hh hv hc d
    have h₁ : c.Y = 871/64 := by rw [hy]; norm_num [Band.y,panel,sheet40a]
    have h₂ : c.h = 40/64 := by rw [hh]; norm_num [Band.h,panel,sheet40a]
    have h₃ : c.hi ≤ 23.041125 := hv.trans (by
      norm_num [Band.peak,Band.aux,Band.Z,Band.h,panel,sheet40a])
    have h₄ := c.wide_T5_40a g h₁ h₂ h₃ hc d
    norm_num [panel,ShortBesselRow.H,ShortBesselRow.C] at h₄ ⊢
    exact h₄
  · intro N
    have hN := short40_mass N
    norm_num [panel,sheet40a,Band.Z,Band.stop,ShortBesselRow.S] at hN ⊢
    exact hN
  intro N
  have hN := short40_spacing N
  norm_num [panel,sheet40a,Band.Z,Band.stop,ShortBesselRow.T] at hN ⊢
  exact hN
end Case40a
end Second.Frames.Window.Bounds
end
end

/- LoghatPost36 -/
section
namespace ChenLoghat
open Second.Frames.Window.Bounds Real
theorem effective36 (N : ℕ) (he : Even N) (hl : 35 ≤ log N) (hu : log N ≤ 36) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (64*log N) 2267 with h0|h0
  · exact Case36a.full he (by linarith only [hl]) h0
  exact Case36b.full he (by linarith only [h0]) (by linarith only [hu])
theorem effective36top (N : ℕ) (he : Even N) (hl : 34.75 ≤ log N) (hu : log N ≤ 36) :
    (N:ℝ)/(74 * log N ^ 2) < (ChenMiddle.count N:ℝ) := by
  rcases le_total (log N) 35 with h|h
  · exact effective35top N he hl h
  exact effective36 N he h hu
end ChenLoghat
end
